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

public import PaperLib.Analysis.FixedPoint.BaillonBruckReich
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.Topology.ContinuousMap.Algebra

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Core Definitions for Optimal Multivariate Spline Recovery on a Simplex

This module defines the geometric objects, function classes, recovery problems, optimal spline
operator, error function, and Voronoi/well-centered partition objects from Borodachov
(`arXiv:2212.11070`), using canonical shared carriers from `Mathlib` and `PaperLib`:

- Ambient Euclidean space `E d := EuclideanSpace ℝ (Fin d)` and non-degenerate `d`-simplices
  `SimplexD d := Affine.Simplex ℝ (E d) d`.
- Half-simplex `U = (c + T) / 2` (`halfSimplex`, `halfSimplexSet`), barycentric coordinates
  (`baryCoord`, `halfBaryCoord`), relative face interiors (`openFaceT`, `openFaceU`), affine spans
  (`faceAffineSpan`, `halfFaceAffineSpan`), equidistant subspaces (`equidistantSet`), face
  circumcenters/circumradii (`faceSimplex`, `faceCircumcenter`, `faceCircumradius`), and
  completely well-centered simplices (`IsCompletelyWellCentered`).
- Metric projection `projU` onto `U` (reusing `convexProjection`) and admissible domains
  (`IsAdmissibleDomain`).
- Function classes `W1Infty`, `W2Infty`, `W1Class`, `W2Class`, information vector `infoVec`,
  pointwise and global recovery errors (`pointwiseError`, `optPointwiseError`, `globalError`,
  `optGlobalError`), monotone seminorms (`IsMonotoneSeminorm`), the optimal recovery spline
  (`optimalSpline`, `optimalPointwiseAlg`), and the multivariate Euler-spline error function
  (`errorFn`).
- Mutual orthogonality (`AreMutuallyOrthogonal`), Voronoi cells (`voronoiCellV`, `voronoiFace`,
  `voronoiFaceInterior`, reusing `Metric.voronoiCell`), and well-centered cells
  (`wellCenteredCell`).

## Main declarations

- `E`, `SimplexD`, `simplexSet`, `halfSimplex`, `halfSimplexSet`, `simplexAffineBasis`,
  `baryCoord`, `halfBaryCoord`
- `openFaceT`, `openFaceU`, `faceAffineSpan`, `halfFaceAffineSpan`, `equidistantSet`,
  `faceSimplex`, `faceCircumcenter`, `faceCircumradius`, `faceHalfVertex`,
  `IsCompletelyWellCentered`
- `projU`, `IsAdmissibleDomain`
- `W1Infty`, `W2Infty`, `W1Class`, `W2Class`, `InfoVec`, `infoVec`
- `pointwiseError`, `optPointwiseError`, `IsPointwiseOptimalAlg`, `IsMonotoneSeminorm`,
  `restrictContinuous`, `globalError`, `optGlobalError`, `IsGlobalOptimalAlg`,
  `IsPointwiseOptimalGlobalAlg`
- `optimalSplineOfInfo`, `optimalSpline`, `optimalPointwiseAlg`, `errorFn`
- `AreMutuallyOrthogonal`, `voronoiCellV`, `voronoiFace`, `voronoiFaceInterior`,
  `wellCenteredCell`
-/

public section

namespace Papers.arxiv_2212_11070

noncomputable section

open scoped RealInnerProductSpace ENNReal

/-- The ambient `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A non-degenerate `d`-dimensional simplex in `ℝ^d` (having `d + 1` affinely independent
vertices). -/
abbrev SimplexD (d : ℕ) := Affine.Simplex ℝ (E d) d

variable {d : ℕ}

/-! ### Simplex, half-simplex `U`, and barycentric coordinates -/

/-- The closed simplex `T ⊂ ℝ^d` as the closed interior (convex hull) of its vertices. -/
def simplexSet (T : SimplexD d) : Set (E d) :=
  T.closedInterior

/-- Definitional unfolding of `simplexSet`. -/
lemma simplexSet_def (T : SimplexD d) : simplexSet T = T.closedInterior := by rfl

/-- The affine homothety `x ↦ (1 / 2) • (c + x)` mapping `T` onto `U`. -/
def halfMap (c : E d) : E d →ᵃ[ℝ] E d where
  toFun x := (1 / 2 : ℝ) • (c + x)
  linear := (1 / 2 : ℝ) • LinearMap.id
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_add]
    abel

/-- Definitional evaluation of `halfMap`. -/
lemma halfMap_apply (c x : E d) : halfMap c x = (1 / 2 : ℝ) • (c + x) := by rfl

/-- The homothety `halfMap c` is injective. -/
lemma halfMap_injective (c : E d) : Function.Injective (halfMap c) := by
  intro x y hxy
  simp only [halfMap_apply] at hxy
  have h1 : c + x = c + y := smul_right_injective (E d) (by norm_num : (1 / 2 : ℝ) ≠ 0) hxy
  exact add_left_cancel h1

/-- The simplex `U = (1 / 2) (c + T)` with vertices `u_i = (1 / 2) (c + v_i)`. -/
def halfSimplex (T : SimplexD d) : SimplexD d :=
  T.map (halfMap T.circumcenter) (halfMap_injective T.circumcenter)

/-- Definitional unfolding of `halfSimplex`. -/
lemma halfSimplex_def (T : SimplexD d) :
    halfSimplex T = T.map (halfMap T.circumcenter) (halfMap_injective T.circumcenter) := by rfl

/-- The vertices of `U` are `u_i = (1 / 2) • (c + v_i)`. -/
lemma halfSimplex_points (T : SimplexD d) (i : Fin (d + 1)) :
    (halfSimplex T).points i = (1 / 2 : ℝ) • (T.circumcenter + T.points i) := by rfl

/-- The closed half-simplex `U ⊂ ℝ^d`. -/
def halfSimplexSet (T : SimplexD d) : Set (E d) :=
  (halfSimplex T).closedInterior

/-- Definitional unfolding of `halfSimplexSet`. -/
lemma halfSimplexSet_def (T : SimplexD d) :
    halfSimplexSet T = (halfSimplex T).closedInterior := by rfl

/-- The vertices of a non-degenerate `d`-simplex in `ℝ^d` span all of `ℝ^d`. -/
theorem affineSpan_simplex_eq_top (T : SimplexD d) :
    affineSpan ℝ (Set.range T.points) = ⊤ := by
  have hfin : Module.finrank ℝ (vectorSpan ℝ (Set.range T.points)) = d :=
    T.independent.finrank_vectorSpan (Fintype.card_fin (d + 1))
  have hdir : (affineSpan ℝ (Set.range T.points)).direction = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [direction_affineSpan, hfin, finrank_euclideanSpace_fin]
  ext x
  simp only [AffineSubspace.mem_top, iff_true]
  have hp : T.points 0 ∈ affineSpan ℝ (Set.range T.points) :=
    mem_affineSpan ℝ (Set.mem_range_self 0)
  have hv : x -ᵥ T.points 0 ∈ (affineSpan ℝ (Set.range T.points)).direction :=
    hdir ▸ Submodule.mem_top
  simpa using AffineSubspace.vadd_mem_of_mem_direction hv hp

/-- The `AffineBasis` of `ℝ^d` formed by the vertices of a non-degenerate `d`-simplex `T`. -/
def simplexAffineBasis (T : SimplexD d) : AffineBasis (Fin (d + 1)) ℝ (E d) :=
  ⟨T.points, T.independent, affineSpan_simplex_eq_top T⟩

/-- The points of `simplexAffineBasis T` are the vertices `T.points`. -/
@[simp]
lemma coe_simplexAffineBasis (T : SimplexD d) :
    (simplexAffineBasis T : Fin (d + 1) → E d) = T.points := by rfl

/-- The `i`-th barycentric coordinate `β_i : ℝ^d →ᵃ[ℝ] ℝ` relative to the simplex `T`. -/
def baryCoord (T : SimplexD d) (i : Fin (d + 1)) : E d →ᵃ[ℝ] ℝ :=
  (simplexAffineBasis T).coord i

/-- Definitional unfolding of `baryCoord`. -/
lemma baryCoord_def (T : SimplexD d) (i : Fin (d + 1)) :
    baryCoord T i = (simplexAffineBasis T).coord i := by rfl

/-- `β_i(v_i) = 1`. -/
@[simp]
lemma baryCoord_apply_self (T : SimplexD d) (i : Fin (d + 1)) :
    baryCoord T i (T.points i) = 1 := by
  rw [baryCoord_def]
  exact (simplexAffineBasis T).coord_apply_eq i

/-- `β_i(v_j) = 0` for `i ≠ j`. -/
@[simp]
lemma baryCoord_apply_ne (T : SimplexD d) {i j : Fin (d + 1)} (h : i ≠ j) :
    baryCoord T i (T.points j) = 0 := by
  rw [baryCoord_def]
  exact (simplexAffineBasis T).coord_apply_ne h

/-- The barycentric coordinates of any point sum to `1`. -/
@[simp]
lemma sum_baryCoord (T : SimplexD d) (x : E d) :
    ∑ i : Fin (d + 1), baryCoord T i x = 1 := by
  simp only [baryCoord_def]
  exact (simplexAffineBasis T).sum_coord_apply_eq_one x

/-- Every point `x ∈ ℝ^d` equals `∑ i, β_i(x) • v_i`. -/
@[simp]
lemma sum_baryCoord_smul (T : SimplexD d) (x : E d) :
    ∑ i : Fin (d + 1), baryCoord T i x • T.points i = x := by
  simp only [baryCoord_def]
  exact (simplexAffineBasis T).linear_combination_coord_eq_self x

/-- Barycentric coordinate evaluation on an affine combination of vertices. -/
lemma baryCoord_sum_smul (T : SimplexD d) {w : Fin (d + 1) → ℝ} (hw : ∑ i, w i = 1)
    (i : Fin (d + 1)) :
    baryCoord T i (∑ j, w j • T.points j) = w i := by
  have h1 : ∑ j, w j • T.points j = Finset.univ.affineCombination ℝ T.points w :=
    (Finset.univ.affineCombination_eq_linear_combination T.points w hw).symm
  rw [h1, baryCoord_def]
  exact (simplexAffineBasis T).coord_apply_combination_of_mem (Finset.mem_univ i) hw

/-- The `i`-th barycentric coordinate `b_i : ℝ^d →ᵃ[ℝ] ℝ` relative to the half-simplex `U`. -/
def halfBaryCoord (T : SimplexD d) (i : Fin (d + 1)) : E d →ᵃ[ℝ] ℝ :=
  baryCoord (halfSimplex T) i

/-- Definitional unfolding of `halfBaryCoord`. -/
lemma halfBaryCoord_def (T : SimplexD d) (i : Fin (d + 1)) :
    halfBaryCoord T i = baryCoord (halfSimplex T) i := by rfl

/-- `b_i(u_i) = 1`. -/
@[simp]
lemma halfBaryCoord_apply_self (T : SimplexD d) (i : Fin (d + 1)) :
    halfBaryCoord T i ((halfSimplex T).points i) = 1 :=
  baryCoord_apply_self (halfSimplex T) i

/-- `b_i(u_j) = 0` for `i ≠ j`. -/
@[simp]
lemma halfBaryCoord_apply_ne (T : SimplexD d) {i j : Fin (d + 1)} (h : i ≠ j) :
    halfBaryCoord T i ((halfSimplex T).points j) = 0 :=
  baryCoord_apply_ne (halfSimplex T) h

/-- The barycentric coordinates relative to `U` sum to `1`. -/
@[simp]
lemma sum_halfBaryCoord (T : SimplexD d) (x : E d) :
    ∑ i : Fin (d + 1), halfBaryCoord T i x = 1 :=
  sum_baryCoord (halfSimplex T) x

/-- Every point `x ∈ ℝ^d` equals `∑ i, b_i(x) • u_i`. -/
@[simp]
lemma sum_halfBaryCoord_smul (T : SimplexD d) (x : E d) :
    ∑ i : Fin (d + 1), halfBaryCoord T i x • (halfSimplex T).points i = x :=
  sum_baryCoord_smul (halfSimplex T) x

/-- Barycentric coordinates are preserved by the homothety `halfMap T.circumcenter`. -/
@[simp]
lemma halfBaryCoord_halfMap (T : SimplexD d) (i : Fin (d + 1)) (x : E d) :
    halfBaryCoord T i (halfMap T.circumcenter x) = baryCoord T i x := by
  have hx : halfMap T.circumcenter x =
      ∑ j : Fin (d + 1), baryCoord T j x • (halfSimplex T).points j := by
    simp only [halfSimplex_points, smul_add, Finset.sum_add_distrib, halfMap_apply]
    have h1 : ∑ j : Fin (d + 1), baryCoord T j x • (1 / 2 : ℝ) • T.circumcenter =
        (1 / 2 : ℝ) • T.circumcenter := by
      simp only [smul_comm (baryCoord T _ x) (1 / 2 : ℝ), ← Finset.smul_sum, ← Finset.sum_smul,
        sum_baryCoord, one_smul]
    have h2 : ∑ j : Fin (d + 1), baryCoord T j x • (1 / 2 : ℝ) • T.points j =
        (1 / 2 : ℝ) • x := by
      simp only [smul_comm (baryCoord T _ x) (1 / 2 : ℝ), ← Finset.smul_sum, sum_baryCoord_smul]
    rw [h1, h2]
  rw [hx, halfBaryCoord_def]
  exact baryCoord_sum_smul (halfSimplex T) (sum_baryCoord T x) i

/-- A point belongs to `simplexSet T` iff all its barycentric coordinates are nonnegative. -/
theorem mem_simplexSet_iff (T : SimplexD d) {x : E d} :
    x ∈ simplexSet T ↔ ∀ i : Fin (d + 1), 0 ≤ baryCoord T i x := by
  rw [simplexSet_def]
  constructor
  · rintro ⟨w, hw, hw01, hwx⟩ i
    have hx : x = ∑ j, w j • T.points j := by
      rw [← hwx, Finset.univ.affineCombination_eq_linear_combination T.points w hw]
    rw [hx, baryCoord_sum_smul T hw i]
    exact (hw01 i).1
  · intro hnonneg
    refine ⟨fun i ↦ baryCoord T i x, sum_baryCoord T x, fun i ↦ ⟨hnonneg i, ?_⟩, ?_⟩
    · rw [← sum_baryCoord T x]
      exact Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)
    · rw [Finset.univ.affineCombination_eq_linear_combination _ _ (sum_baryCoord T x)]
      exact sum_baryCoord_smul T x

/-- A point belongs to `halfSimplexSet T` iff all its `U`-barycentric coordinates are
nonnegative. -/
theorem mem_halfSimplexSet_iff (T : SimplexD d) {x : E d} :
    x ∈ halfSimplexSet T ↔ ∀ i : Fin (d + 1), 0 ≤ halfBaryCoord T i x :=
  mem_simplexSet_iff (halfSimplex T)

/-- `simplexSet T` equals the convex hull of the vertices of `T`. -/
theorem simplexSet_eq_convexHull (T : SimplexD d) :
    simplexSet T = convexHull ℝ (Set.range T.points) := by
  ext x
  rw [mem_simplexSet_iff, convexHull_range_eq_exists_affineCombination]
  constructor
  · intro h
    refine ⟨Finset.univ, fun i ↦ baryCoord T i x, fun i _ ↦ h i, sum_baryCoord T x, ?_⟩
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ (sum_baryCoord T x)]
    exact sum_baryCoord_smul T x
  · rintro ⟨s, w, hw0, hw1, rfl⟩ i
    let w' : Fin (d + 1) → ℝ := fun j ↦ if j ∈ s then w j else 0
    have hw'1 : ∑ j : Fin (d + 1), w' j = 1 := by
      simpa [w', Finset.sum_ite_mem] using hw1
    have hcomb : s.affineCombination ℝ T.points w = ∑ j : Fin (d + 1), w' j • T.points j := by
      rw [s.affineCombination_eq_linear_combination T.points w hw1]
      simp [w', Finset.sum_ite_mem]
    rw [hcomb, baryCoord_sum_smul T hw'1 i]
    by_cases hi : i ∈ s
    · simpa [w', hi] using hw0 i hi
    · simp [w', hi]

/-- `halfSimplexSet T` equals the convex hull of the vertices of `U`. -/
theorem halfSimplexSet_eq_convexHull (T : SimplexD d) :
    halfSimplexSet T = convexHull ℝ (Set.range (halfSimplex T).points) :=
  simplexSet_eq_convexHull (halfSimplex T)

/-- `simplexSet T` is nonempty. -/
theorem nonempty_simplexSet (T : SimplexD d) : (simplexSet T).Nonempty :=
  T.nonempty_closedInterior

/-- `simplexSet T` is convex. -/
theorem convex_simplexSet (T : SimplexD d) : Convex ℝ (simplexSet T) := by
  rw [simplexSet_eq_convexHull]
  exact convex_convexHull ℝ _

/-- `simplexSet T` is compact. -/
theorem isCompact_simplexSet (T : SimplexD d) : IsCompact (simplexSet T) := by
  rw [simplexSet_eq_convexHull]
  exact (Set.finite_range T.points).isCompact_convexHull ℝ

/-- `simplexSet T` is closed. -/
theorem isClosed_simplexSet (T : SimplexD d) : IsClosed (simplexSet T) :=
  (isCompact_simplexSet T).isClosed

/-- `halfSimplexSet T` is nonempty. -/
theorem nonempty_halfSimplexSet (T : SimplexD d) : (halfSimplexSet T).Nonempty :=
  nonempty_simplexSet (halfSimplex T)

/-- `halfSimplexSet T` is convex. -/
theorem convex_halfSimplexSet (T : SimplexD d) : Convex ℝ (halfSimplexSet T) :=
  convex_simplexSet (halfSimplex T)

/-- `halfSimplexSet T` is compact. -/
theorem isCompact_halfSimplexSet (T : SimplexD d) : IsCompact (halfSimplexSet T) :=
  isCompact_simplexSet (halfSimplex T)

/-- `halfSimplexSet T` is closed. -/
theorem isClosed_halfSimplexSet (T : SimplexD d) : IsClosed (halfSimplexSet T) :=
  isClosed_simplexSet (halfSimplex T)

/-! ### Faces, affine spans, equidistant sets, and completely well-centered simplices -/

/-- The relative interior `D_I` of the face of `T` indexed by `I ⊆ Σ`. -/
def openFaceT (T : SimplexD d) (I : Finset (Fin (d + 1))) : Set (E d) :=
  {x | (∀ i ∈ I, 0 < baryCoord T i x) ∧ (∀ i ∉ I, baryCoord T i x = 0)}

/-- Definitional unfolding of `openFaceT`. -/
lemma openFaceT_def (T : SimplexD d) (I : Finset (Fin (d + 1))) :
    openFaceT T I = {x | (∀ i ∈ I, 0 < baryCoord T i x) ∧ (∀ i ∉ I, baryCoord T i x = 0)} := by
  rfl

/-- Membership characterization for `openFaceT`. -/
@[simp]
lemma mem_openFaceT_iff (T : SimplexD d) (I : Finset (Fin (d + 1))) (x : E d) :
    x ∈ openFaceT T I ↔ (∀ i ∈ I, 0 < baryCoord T i x) ∧ (∀ i ∉ I, baryCoord T i x = 0) := by
  rfl

/-- The relative interior `G_I` of the face of `U` indexed by `I ⊆ Σ`. -/
def openFaceU (T : SimplexD d) (I : Finset (Fin (d + 1))) : Set (E d) :=
  openFaceT (halfSimplex T) I

/-- Definitional unfolding of `openFaceU`. -/
lemma openFaceU_def (T : SimplexD d) (I : Finset (Fin (d + 1))) :
    openFaceU T I =
      {x | (∀ i ∈ I, 0 < halfBaryCoord T i x) ∧ (∀ i ∉ I, halfBaryCoord T i x = 0)} := by
  rfl

/-- Membership characterization for `openFaceU`. -/
@[simp]
lemma mem_openFaceU_iff (T : SimplexD d) (I : Finset (Fin (d + 1))) (x : E d) :
    x ∈ openFaceU T I ↔
      (∀ i ∈ I, 0 < halfBaryCoord T i x) ∧ (∀ i ∉ I, halfBaryCoord T i x = 0) := by
  rfl

/-- The affine subspace `Q_I` spanned by `{v_i : i ∈ I}`. -/
def faceAffineSpan (T : SimplexD d) (I : Finset (Fin (d + 1))) : AffineSubspace ℝ (E d) :=
  affineSpan ℝ (T.points '' (I : Set (Fin (d + 1))))

/-- Definitional unfolding of `faceAffineSpan`. -/
lemma faceAffineSpan_def (T : SimplexD d) (I : Finset (Fin (d + 1))) :
    faceAffineSpan T I = affineSpan ℝ (T.points '' (I : Set (Fin (d + 1)))) := by rfl

/-- The affine subspace `Q̃_I` spanned by `{u_i : i ∈ I}`. -/
def halfFaceAffineSpan (T : SimplexD d) (I : Finset (Fin (d + 1))) : AffineSubspace ℝ (E d) :=
  faceAffineSpan (halfSimplex T) I

/-- Definitional unfolding of `halfFaceAffineSpan`. -/
lemma halfFaceAffineSpan_def (T : SimplexD d) (I : Finset (Fin (d + 1))) :
    halfFaceAffineSpan T I =
      affineSpan ℝ ((halfSimplex T).points '' (I : Set (Fin (d + 1)))) := by rfl

/-- The set `H_I` of points in `ℝ^d` equidistant from all vertices `v_i`, `i ∈ I`. -/
def equidistantSet (T : SimplexD d) (I : Finset (Fin (d + 1))) : Set (E d) :=
  {x | ∀ i ∈ I, ∀ j ∈ I, dist x (T.points i) = dist x (T.points j)}

/-- Definitional unfolding of `equidistantSet`. -/
lemma equidistantSet_def (T : SimplexD d) (I : Finset (Fin (d + 1))) :
    equidistantSet T I = {x | ∀ i ∈ I, ∀ j ∈ I, dist x (T.points i) = dist x (T.points j)} := by
  rfl

/-- Membership characterization for `equidistantSet`. -/
@[simp]
lemma mem_equidistantSet_iff (T : SimplexD d) (I : Finset (Fin (d + 1))) (x : E d) :
    x ∈ equidistantSet T I ↔ ∀ i ∈ I, ∀ j ∈ I, dist x (T.points i) = dist x (T.points j) := by
  rfl

/-- The face `T_I` of `T` spanned by a nonempty subset of indices `I ⊆ Σ`. -/
def faceSimplex (T : SimplexD d) {I : Finset (Fin (d + 1))} (hI : I.Nonempty) :
    Affine.Simplex ℝ (E d) (I.card - 1) :=
  T.face (fs := I) (Nat.sub_add_cancel hI.card_pos).symm

/-- Definitional unfolding of `faceSimplex`. -/
lemma faceSimplex_def (T : SimplexD d) {I : Finset (Fin (d + 1))} (hI : I.Nonempty) :
    faceSimplex T hI = T.face (fs := I) (Nat.sub_add_cancel hI.card_pos).symm := by rfl

/-- The circumcenter `c_I` of the face `T_I`. -/
def faceCircumcenter (T : SimplexD d) {I : Finset (Fin (d + 1))} (hI : I.Nonempty) : E d :=
  (faceSimplex T hI).circumcenter

/-- Definitional unfolding of `faceCircumcenter`. -/
lemma faceCircumcenter_def (T : SimplexD d) {I : Finset (Fin (d + 1))} (hI : I.Nonempty) :
    faceCircumcenter T hI = (faceSimplex T hI).circumcenter := by rfl

/-- The circumradius `R_I` of the face `T_I`. -/
def faceCircumradius (T : SimplexD d) {I : Finset (Fin (d + 1))} (hI : I.Nonempty) : ℝ :=
  (faceSimplex T hI).circumradius

/-- Definitional unfolding of `faceCircumradius`. -/
lemma faceCircumradius_def (T : SimplexD d) {I : Finset (Fin (d + 1))} (hI : I.Nonempty) :
    faceCircumradius T hI = (faceSimplex T hI).circumradius := by rfl

/-- The midpoint `u_i^M = (1 / 2) • (c_M + v_i)` associated with a nonempty face `M`. -/
def faceHalfVertex (T : SimplexD d) {M : Finset (Fin (d + 1))} (hM : M.Nonempty)
    (i : Fin (d + 1)) : E d :=
  (1 / 2 : ℝ) • (faceCircumcenter T hM + T.points i)

/-- Definitional unfolding of `faceHalfVertex`. -/
lemma faceHalfVertex_def (T : SimplexD d) {M : Finset (Fin (d + 1))} (hM : M.Nonempty)
    (i : Fin (d + 1)) :
    faceHalfVertex T hM i = (1 / 2 : ℝ) • (faceCircumcenter T hM + T.points i) := by rfl

/-- Definition `cwc` (`main.tex:272`): a simplex `T` is completely well-centered if `T` and every
face of `T` (of any dimension) contain their circumcenters. -/
def IsCompletelyWellCentered (T : SimplexD d) : Prop :=
  ∀ (I : Finset (Fin (d + 1))) (hI : I.Nonempty),
    faceCircumcenter T hI ∈ (faceSimplex T hI).closedInterior

/-- Definitional unfolding of `IsCompletelyWellCentered`. -/
lemma isCompletelyWellCentered_def (T : SimplexD d) :
    IsCompletelyWellCentered T =
      ∀ (I : Finset (Fin (d + 1))) (hI : I.Nonempty),
        faceCircumcenter T hI ∈ (faceSimplex T hI).closedInterior := by rfl

/-! ### Metric projection `φ` onto `U` and admissible domains -/

/-- The unique closest point `φ(x) ∈ U` to `x ∈ ℝ^d`, defined via the canonical Hilbert metric
projection `convexProjection`. -/
def projU (T : SimplexD d) (x : E d) : E d :=
  convexProjection (halfSimplexSet T) x

/-- Definitional unfolding of `projU`. -/
lemma projU_def (T : SimplexD d) (x : E d) :
    projU T x = convexProjection (halfSimplexSet T) x := by rfl

/-- `φ(x) ∈ U` for every `x ∈ ℝ^d`. -/
@[simp]
lemma projU_mem (T : SimplexD d) (x : E d) : projU T x ∈ halfSimplexSet T :=
  convexProjection_mem (nonempty_halfSimplexSet T) (isClosed_halfSimplexSet T)
    (convex_halfSimplexSet T) x

/-- Variational inequality for `φ`: `⟪x - φ(x), z - φ(x)⟫ ≤ 0` for all `z ∈ U`. -/
lemma projU_inner_le_zero (T : SimplexD d) (x : E d) {z : E d} (hz : z ∈ halfSimplexSet T) :
    ⟪x - projU T x, z - projU T x⟫ ≤ 0 :=
  convexProjection_inner_le_zero (nonempty_halfSimplexSet T) (isClosed_halfSimplexSet T)
    (convex_halfSimplexSet T) x hz

/-- Variational characterization of `φ(x)`. -/
lemma projU_eq_iff (T : SimplexD d) (x y : E d) :
    projU T x = y ↔ y ∈ halfSimplexSet T ∧ ∀ z ∈ halfSimplexSet T, ⟪x - y, z - y⟫ ≤ 0 :=
  convexProjection_eq_iff_inner_le_zero (nonempty_halfSimplexSet T) (isClosed_halfSimplexSet T)
    (convex_halfSimplexSet T) x y

/-- `φ(x)` minimizes distance to `x` over `U`. -/
lemma projU_norm_sub_eq_iInf (T : SimplexD d) (x : E d) :
    ‖x - projU T x‖ = ⨅ w : halfSimplexSet T, ‖x - (w : E d)‖ :=
  convexProjection_norm_sub_eq_iInf (nonempty_halfSimplexSet T) (isClosed_halfSimplexSet T)
    (convex_halfSimplexSet T) x

/-- Definition `D3.1` (`main.tex:229`): a convex set `P ⊆ ℝ^d` containing `T` is an admissible
domain for `T` if for every `x ∈ P` and `I ⊆ Σ` with `φ(x) ∈ G_I`, all key points
`x - φ(x) + u_i` (`i ∈ I`) belong to `P`. -/
def IsAdmissibleDomain (T : SimplexD d) (P : Set (E d)) : Prop :=
  Convex ℝ P ∧ simplexSet T ⊆ P ∧
    ∀ x ∈ P, ∀ I : Finset (Fin (d + 1)), projU T x ∈ openFaceU T I →
      ∀ i ∈ I, x - projU T x + (halfSimplex T).points i ∈ P

/-- Definitional unfolding of `IsAdmissibleDomain`. -/
lemma isAdmissibleDomain_def (T : SimplexD d) (P : Set (E d)) :
    IsAdmissibleDomain T P =
      (Convex ℝ P ∧ simplexSet T ⊆ P ∧
        ∀ x ∈ P, ∀ I : Finset (Fin (d + 1)), projU T x ∈ openFaceU T I →
          ∀ i ∈ I, x - projU T x + (halfSimplex T).points i ∈ P) := by rfl

/-! ### Function classes `W^1_∞[a,b]`, `W^2_∞[a,b]`, `W^1(P)`, `W^2(P)` -/

/-- The univariate class `W^1_∞[a, b]` of 1-Lipschitz functions on `[a, b]` (`main.tex:127`). -/
def W1Infty (a b : ℝ) : Set (ℝ → ℝ) :=
  {g | ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b, |g t₁ - g t₂| ≤ |t₁ - t₂|}

/-- Definitional unfolding of `W1Infty`. -/
lemma W1Infty_def (a b : ℝ) :
    W1Infty a b = {g | ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b, |g t₁ - g t₂| ≤ |t₁ - t₂|} := by
  rfl

/-- Membership characterization for `W1Infty`. -/
@[simp]
lemma mem_W1Infty_iff (a b : ℝ) (g : ℝ → ℝ) :
    g ∈ W1Infty a b ↔ ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b, |g t₁ - g t₂| ≤ |t₁ - t₂| := by
  rfl

/-- The univariate class `W^2_∞[a, b]` of functions differentiable on `[a, b]` whose derivative
within `[a, b]` is 1-Lipschitz (`main.tex:127`). -/
def W2Infty (a b : ℝ) : Set (ℝ → ℝ) :=
  {g | DifferentiableOn ℝ g (Set.Icc a b) ∧
    ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b,
      |derivWithin g (Set.Icc a b) t₁ - derivWithin g (Set.Icc a b) t₂| ≤ |t₁ - t₂|}

/-- Definitional unfolding of `W2Infty`. -/
lemma W2Infty_def (a b : ℝ) :
    W2Infty a b =
      {g | DifferentiableOn ℝ g (Set.Icc a b) ∧
        ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b,
          |derivWithin g (Set.Icc a b) t₁ - derivWithin g (Set.Icc a b) t₂| ≤ |t₁ - t₂|} := by
  rfl

/-- Membership characterization for `W2Infty`. -/
@[simp]
lemma mem_W2Infty_iff (a b : ℝ) (g : ℝ → ℝ) :
    g ∈ W2Infty a b ↔ DifferentiableOn ℝ g (Set.Icc a b) ∧
      ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b,
        |derivWithin g (Set.Icc a b) t₁ - derivWithin g (Set.Icc a b) t₂| ≤ |t₁ - t₂| := by
  rfl

/-- The multivariate class `W^1(P)` (`main.tex:129`, `r = 1`). -/
def W1Class (P : Set (E d)) : Set (E d → ℝ) :=
  {f | ContinuousOn f P ∧
    ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
      (fun t : ℝ ↦ f (x + (t / ‖y - x‖) • (y - x))) ∈ W1Infty 0 ‖y - x‖}

/-- Definitional unfolding of `W1Class`. -/
lemma W1Class_def (P : Set (E d)) :
    W1Class P = {f | ContinuousOn f P ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
        (fun t : ℝ ↦ f (x + (t / ‖y - x‖) • (y - x))) ∈ W1Infty 0 ‖y - x‖} := by rfl

/-- Membership characterization for `W1Class`. -/
@[simp]
lemma mem_W1Class_iff (P : Set (E d)) (f : E d → ℝ) :
    f ∈ W1Class P ↔ ContinuousOn f P ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
        (fun t : ℝ ↦ f (x + (t / ‖y - x‖) • (y - x))) ∈ W1Infty 0 ‖y - x‖ := by rfl

/-- The multivariate class `W^2(P)` (`main.tex:129`, `r = 2`): functions in `C^1(P)` whose
unit-speed restriction to every segment `[x, y] ⊂ P` belongs to `W^2_∞[0, ‖y - x‖]`. -/
def W2Class (P : Set (E d)) : Set (E d → ℝ) :=
  {f | ContDiffOn ℝ 1 f P ∧
    ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
      (fun t : ℝ ↦ f (x + (t / ‖y - x‖) • (y - x))) ∈ W2Infty 0 ‖y - x‖}

/-- Definitional unfolding of `W2Class`. -/
lemma W2Class_def (P : Set (E d)) :
    W2Class P = {f | ContDiffOn ℝ 1 f P ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
        (fun t : ℝ ↦ f (x + (t / ‖y - x‖) • (y - x))) ∈ W2Infty 0 ‖y - x‖} := by rfl

/-- Membership characterization for `W2Class`. -/
@[simp]
lemma mem_W2Class_iff (P : Set (E d)) (f : E d → ℝ) :
    f ∈ W2Class P ↔ ContDiffOn ℝ 1 f P ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
        (fun t : ℝ ↦ f (x + (t / ‖y - x‖) • (y - x))) ∈ W2Infty 0 ‖y - x‖ := by rfl

/-! ### Information vector, optimal recovery problems, spline `p_f`, and error function `E` -/

/-- The information vector space `ℝ^{(d+1)^2}`, represented canonically as pairs of vertex values
and vertex gradients `(f(v_i), ∇f(v_i))_{i=0}^d`. -/
abbrev InfoVec (d : ℕ) := (Fin (d + 1) → ℝ) × (Fin (d + 1) → E d)

/-- The information operator `I(f) = (f(v_0), ..., f(v_d), ∇f(v_0), ..., ∇f(v_d))` on domain `P`
(`main.tex:64`). -/
def infoVec (T : SimplexD d) (P : Set (E d)) (f : E d → ℝ) : InfoVec d :=
  (fun i ↦ f (T.points i), fun i ↦ gradientWithin f P (T.points i))

/-- Definitional unfolding of `infoVec`. -/
lemma infoVec_def (T : SimplexD d) (P : Set (E d)) (f : E d → ℝ) :
    infoVec T P f = (fun i ↦ f (T.points i), fun i ↦ gradientWithin f P (T.points i)) := by rfl

/-- First component of `infoVec` gives vertex values. -/
@[simp]
lemma infoVec_fst (T : SimplexD d) (P : Set (E d)) (f : E d → ℝ) (i : Fin (d + 1)) :
    (infoVec T P f).1 i = f (T.points i) := by rfl

/-- Second component of `infoVec` gives vertex gradients within `P`. -/
@[simp]
lemma infoVec_snd (T : SimplexD d) (P : Set (E d)) (f : E d → ℝ) (i : Fin (d + 1)) :
    (infoVec T P f).2 i = gradientWithin f P (T.points i) := by rfl

/-- Worst-case pointwise recovery error `e_w(F; Ψ)` in `ℝ≥0∞` (`main.tex:88`). -/
def pointwiseError (T : SimplexD d) (P : Set (E d)) (F : Set (E d → ℝ))
    (w : E d) (Ψ : InfoVec d → ℝ) : ℝ≥0∞ :=
  ⨆ f ∈ F, ENNReal.ofReal |f w - Ψ (infoVec T P f)|

/-- Definitional unfolding of `pointwiseError`. -/
lemma pointwiseError_def (T : SimplexD d) (P : Set (E d)) (F : Set (E d → ℝ))
    (w : E d) (Ψ : InfoVec d → ℝ) :
    pointwiseError T P F w Ψ = ⨆ f ∈ F, ENNReal.ofReal |f w - Ψ (infoVec T P f)| := by rfl

/-- Optimal pointwise recovery error `e_w(F) = inf_Ψ e_w(F; Ψ)` (Problem `P1`, `main.tex:94`). -/
def optPointwiseError (T : SimplexD d) (P : Set (E d)) (F : Set (E d → ℝ))
    (w : E d) : ℝ≥0∞ :=
  ⨅ Ψ : InfoVec d → ℝ, pointwiseError T P F w Ψ

/-- Definitional unfolding of `optPointwiseError`. -/
lemma optPointwiseError_def (T : SimplexD d) (P : Set (E d)) (F : Set (E d → ℝ)) (w : E d) :
    optPointwiseError T P F w = ⨅ Ψ : InfoVec d → ℝ, pointwiseError T P F w Ψ := by rfl

/-- Optimality of a pointwise recovery algorithm `Ψ` at `w` (Problem `P1`, `main.tex:96`). -/
def IsPointwiseOptimalAlg (T : SimplexD d) (P : Set (E d)) (F : Set (E d → ℝ))
    (w : E d) (Ψ : InfoVec d → ℝ) : Prop :=
  pointwiseError T P F w Ψ = optPointwiseError T P F w

/-- Definitional unfolding of `IsPointwiseOptimalAlg`. -/
lemma isPointwiseOptimalAlg_def (T : SimplexD d) (P : Set (E d)) (F : Set (E d → ℝ))
    (w : E d) (Ψ : InfoVec d → ℝ) :
    IsPointwiseOptimalAlg T P F w Ψ =
      (pointwiseError T P F w Ψ = optPointwiseError T P F w) := by rfl

/-- A seminorm `s` on `C(P, ℝ)` is monotone if `|f₁(x)| ≤ |f₂(x)|` for all `x ∈ P` implies
`s f₁ ≤ s f₂` (`main.tex:100`). -/
def IsMonotoneSeminorm {P : Set (E d)} (s : Seminorm ℝ C(P, ℝ)) : Prop :=
  ∀ f₁ f₂ : C(P, ℝ), (∀ x : P, |f₁ x| ≤ |f₂ x|) → s f₁ ≤ s f₂

/-- Definitional unfolding of `IsMonotoneSeminorm`. -/
lemma isMonotoneSeminorm_def {P : Set (E d)} (s : Seminorm ℝ C(P, ℝ)) :
    IsMonotoneSeminorm s =
      ∀ f₁ f₂ : C(P, ℝ), (∀ x : P, |f₁ x| ≤ |f₂ x|) → s f₁ ≤ s f₂ := by rfl

/-- Restriction of a function continuous on `P` to `C(P, ℝ)` (returning `0` off continuous
functions; only evaluated on `ContinuousOn f P`). -/
def restrictContinuous (P : Set (E d)) (f : E d → ℝ) : C(P, ℝ) := by
  classical
  exact if hf : ContinuousOn f P then ⟨fun x : P ↦ f x, hf.domRestrict⟩ else 0

/-- Definitional unfolding of `restrictContinuous`. -/
lemma restrictContinuous_def (P : Set (E d)) (f : E d → ℝ) :
    restrictContinuous P f =
      by classical exact if hf : ContinuousOn f P then ⟨fun x : P ↦ f x, hf.domRestrict⟩ else 0 :=
  by rfl

/-- Evaluation of `restrictContinuous` on a function continuous on `P`. -/
@[simp]
lemma restrictContinuous_apply {P : Set (E d)} {f : E d → ℝ} (hf : ContinuousOn f P) (x : P) :
    restrictContinuous P f x = f x := by
  classical
  change (if h : ContinuousOn f P then (⟨fun y : P ↦ f y, h.domRestrict⟩ : C(P, ℝ)) else 0) x = f x
  rw [dite_eq_left hf]
  rfl

/-- Worst-case global recovery error `R(F; Φ, ‖·‖)` in `ℝ≥0∞` (`main.tex:108`). -/
def globalError (T : SimplexD d) (P : Set (E d)) (F : Set (E d → ℝ))
    (s : Seminorm ℝ C(P, ℝ)) (Φ : InfoVec d → C(P, ℝ)) : ℝ≥0∞ :=
  ⨆ f ∈ F, ENNReal.ofReal (s (restrictContinuous P f - Φ (infoVec T P f)))

/-- Definitional unfolding of `globalError`. -/
lemma globalError_def (T : SimplexD d) (P : Set (E d)) (F : Set (E d → ℝ))
    (s : Seminorm ℝ C(P, ℝ)) (Φ : InfoVec d → C(P, ℝ)) :
    globalError T P F s Φ =
      ⨆ f ∈ F, ENNReal.ofReal (s (restrictContinuous P f - Φ (infoVec T P f))) := by rfl

/-- Optimal global recovery error `R(F; ‖·‖) = inf_Φ R(F; Φ, ‖·‖)` (Problem `P2`,
`main.tex:114`). -/
def optGlobalError (T : SimplexD d) (P : Set (E d)) (F : Set (E d → ℝ))
    (s : Seminorm ℝ C(P, ℝ)) : ℝ≥0∞ :=
  ⨅ Φ : InfoVec d → C(P, ℝ), globalError T P F s Φ

/-- Definitional unfolding of `optGlobalError`. -/
lemma optGlobalError_def (T : SimplexD d) (P : Set (E d)) (F : Set (E d → ℝ))
    (s : Seminorm ℝ C(P, ℝ)) :
    optGlobalError T P F s = ⨅ Φ : InfoVec d → C(P, ℝ), globalError T P F s Φ := by rfl

/-- Optimality of a global recovery algorithm `Φ` in seminorm `s` (Problem `P2`,
`main.tex:116`). -/
def IsGlobalOptimalAlg (T : SimplexD d) (P : Set (E d)) (F : Set (E d → ℝ))
    (s : Seminorm ℝ C(P, ℝ)) (Φ : InfoVec d → C(P, ℝ)) : Prop :=
  globalError T P F s Φ = optGlobalError T P F s

/-- Definitional unfolding of `IsGlobalOptimalAlg`. -/
lemma isGlobalOptimalAlg_def (T : SimplexD d) (P : Set (E d)) (F : Set (E d → ℝ))
    (s : Seminorm ℝ C(P, ℝ)) (Φ : InfoVec d → C(P, ℝ)) :
    IsGlobalOptimalAlg T P F s Φ = (globalError T P F s Φ = optGlobalError T P F s) := by rfl

/-- Definition (`main.tex:120`): a global recovery algorithm `Φ` is pointwise optimal on `F` if
its restriction at every `w ∈ P` is optimal for Problem `P1`. -/
def IsPointwiseOptimalGlobalAlg (T : SimplexD d) (P : Set (E d)) (F : Set (E d → ℝ))
    (Φ : InfoVec d → C(P, ℝ)) : Prop :=
  ∀ w : P, IsPointwiseOptimalAlg T P F w (fun v ↦ Φ v w)

/-- Definitional unfolding of `IsPointwiseOptimalGlobalAlg`. -/
lemma isPointwiseOptimalGlobalAlg_def (T : SimplexD d) (P : Set (E d)) (F : Set (E d → ℝ))
    (Φ : InfoVec d → C(P, ℝ)) :
    IsPointwiseOptimalGlobalAlg T P F Φ =
      ∀ w : P, IsPointwiseOptimalAlg T P F w (fun v ↦ Φ v w) := by rfl

/-- The pointwise optimal spline formula evaluated on an arbitrary information vector
`v = (val, grad)` (`main.tex:302`). -/
def optimalSplineOfInfo (T : SimplexD d) (v : InfoVec d) (w : E d) : ℝ :=
  ∑ i : Fin (d + 1), halfBaryCoord T i (projU T w) *
    (v.1 i + ⟪v.2 i, w - projU T w + (1 / 2 : ℝ) • (T.circumcenter - T.points i)⟫)

/-- Definitional unfolding of `optimalSplineOfInfo`. -/
lemma optimalSplineOfInfo_def (T : SimplexD d) (v : InfoVec d) (w : E d) :
    optimalSplineOfInfo T v w =
      ∑ i : Fin (d + 1), halfBaryCoord T i (projU T w) *
        (v.1 i + ⟪v.2 i, w - projU T w + (1 / 2 : ℝ) • (T.circumcenter - T.points i)⟫) := by rfl

/-- The pointwise optimal recovery spline `p_f(w)` (`main.tex:302`, eq. `rec1`). -/
def optimalSpline (T : SimplexD d) (P : Set (E d)) (f : E d → ℝ) (w : E d) : ℝ :=
  optimalSplineOfInfo T (infoVec T P f) w

/-- Definitional unfolding of `optimalSpline`. -/
lemma optimalSpline_def (T : SimplexD d) (P : Set (E d)) (f : E d → ℝ) (w : E d) :
    optimalSpline T P f w = optimalSplineOfInfo T (infoVec T P f) w := by rfl

/-- The pointwise recovery mapping `Ψ*(v) = p_f(w)` at a fixed point `w`. -/
def optimalPointwiseAlg (T : SimplexD d) (w : E d) (v : InfoVec d) : ℝ :=
  optimalSplineOfInfo T v w

/-- Definitional unfolding of `optimalPointwiseAlg`. -/
lemma optimalPointwiseAlg_def (T : SimplexD d) (w : E d) (v : InfoVec d) :
    optimalPointwiseAlg T w v = optimalSplineOfInfo T v w := by rfl

/-- The multivariate Euler-spline error function `E(w) = R^2 / 4 + ‖w - φ(w)‖^2 - (1 / 2) ‖w - c‖^2`
(`main.tex:306`, eq. `h`). -/
def errorFn (T : SimplexD d) (w : E d) : ℝ :=
  T.circumradius ^ 2 / 4 + ‖w - projU T w‖ ^ 2 - (1 / 2 : ℝ) * ‖w - T.circumcenter‖ ^ 2

/-- Definitional unfolding of `errorFn`. -/
lemma errorFn_def (T : SimplexD d) (w : E d) :
    errorFn T w =
      T.circumradius ^ 2 / 4 + ‖w - projU T w‖ ^ 2 - (1 / 2 : ℝ) * ‖w - T.circumcenter‖ ^ 2 := by
  rfl

/-! ### Mutual orthogonality, Voronoi cells, and well-centered partition cells -/

/-- Two sets `A, B ⊆ ℝ^d` are mutually orthogonal if `⟪a₁ - a₂, b₁ - b₂⟫ = 0` for all
`a₁, a₂ ∈ A` and `b₁, b₂ ∈ B` (`main.tex:369`). -/
def AreMutuallyOrthogonal (A B : Set (E d)) : Prop :=
  ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b₁ ∈ B, ∀ b₂ ∈ B, ⟪a₁ - a₂, b₁ - b₂⟫ = 0

/-- Definitional unfolding of `AreMutuallyOrthogonal`. -/
lemma areMutuallyOrthogonal_def (A B : Set (E d)) :
    AreMutuallyOrthogonal A B =
      ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b₁ ∈ B, ∀ b₂ ∈ B, ⟪a₁ - a₂, b₁ - b₂⟫ = 0 := by rfl

/-- The Voronoi cell `W_i` of vertex `v_i` with respect to the vertex set `X = {v_0, ..., v_d}`,
reusing `Metric.voronoiCell` (`main.tex:379`). -/
def voronoiCellV (T : SimplexD d) (i : Fin (d + 1)) : Set (E d) :=
  Metric.voronoiCell (Set.range T.points) (T.points i)

/-- Definitional unfolding of `voronoiCellV`. -/
lemma voronoiCellV_def (T : SimplexD d) (i : Fin (d + 1)) :
    voronoiCellV T i = Metric.voronoiCell (Set.range T.points) (T.points i) := by rfl

/-- Membership characterization for `voronoiCellV`. -/
@[simp]
lemma mem_voronoiCellV_iff (T : SimplexD d) (i : Fin (d + 1)) (x : E d) :
    x ∈ voronoiCellV T i ↔ ∀ j : Fin (d + 1), dist x (T.points i) ≤ dist x (T.points j) := by
  rw [voronoiCellV_def, Metric.mem_voronoiCell_iff]
  simp

/-- The Voronoi face `F_I = ⋂_{i ∈ I} W_i` (`main.tex:383`). -/
def voronoiFace (T : SimplexD d) (I : Finset (Fin (d + 1))) : Set (E d) :=
  ⋂ i ∈ I, voronoiCellV T i

/-- Definitional unfolding of `voronoiFace`. -/
lemma voronoiFace_def (T : SimplexD d) (I : Finset (Fin (d + 1))) :
    voronoiFace T I = ⋂ i ∈ I, voronoiCellV T i := by rfl

/-- Membership characterization for `voronoiFace`. -/
@[simp]
lemma mem_voronoiFace_iff (T : SimplexD d) (I : Finset (Fin (d + 1))) (x : E d) :
    x ∈ voronoiFace T I ↔ ∀ i ∈ I, x ∈ voronoiCellV T i := by
  simp [voronoiFace_def]

/-- The relative interior `F_I^∘ = ⋂_{i ∈ I} W_i \ ⋃_{i ∉ I} W_i` (`main.tex:1078`). -/
def voronoiFaceInterior (T : SimplexD d) (I : Finset (Fin (d + 1))) : Set (E d) :=
  voronoiFace T I \ ⋃ i ∈ (Finset.univ \ I), voronoiCellV T i

/-- Definitional unfolding of `voronoiFaceInterior`. -/
lemma voronoiFaceInterior_def (T : SimplexD d) (I : Finset (Fin (d + 1))) :
    voronoiFaceInterior T I = voronoiFace T I \ ⋃ i ∈ (Finset.univ \ I), voronoiCellV T i := by
  rfl

/-- Membership characterization for `voronoiFaceInterior`. -/
@[simp]
lemma mem_voronoiFaceInterior_iff (T : SimplexD d) (I : Finset (Fin (d + 1))) (x : E d) :
    x ∈ voronoiFaceInterior T I ↔
      (∀ i ∈ I, x ∈ voronoiCellV T i) ∧ (∀ i ∉ I, x ∉ voronoiCellV T i) := by
  simp [voronoiFaceInterior_def]

/-- The cell `V_I^Σ` in Theorem `well_c` (`main.tex:412`) for a nonempty subset `I ⊆ Σ`. -/
def wellCenteredCell (T : SimplexD d) (I : Finset (Fin (d + 1))) : Set (E d) :=
  {x | ∃ (β : Fin (d + 1) → ℝ) (α : Finset (Fin (d + 1)) → ℝ),
    (∑ i ∈ I, β i = 1) ∧ (∀ i ∈ I, 0 < β i) ∧
    (∑ M ∈ Finset.univ.filter (fun M ↦ I ⊆ M), α M = 1) ∧
    (∀ M, I ⊆ M → 0 ≤ α M) ∧
    x = ∑ M ∈ Finset.univ.filter (fun M ↦ I ⊆ M),
      α M • ∑ i ∈ I, β i • (if hM : M.Nonempty then faceHalfVertex T hM i else 0)}

/-- Definitional unfolding of `wellCenteredCell`. -/
lemma wellCenteredCell_def (T : SimplexD d) (I : Finset (Fin (d + 1))) :
    wellCenteredCell T I =
      {x | ∃ (β : Fin (d + 1) → ℝ) (α : Finset (Fin (d + 1)) → ℝ),
        (∑ i ∈ I, β i = 1) ∧ (∀ i ∈ I, 0 < β i) ∧
        (∑ M ∈ Finset.univ.filter (fun M ↦ I ⊆ M), α M = 1) ∧
        (∀ M, I ⊆ M → 0 ≤ α M) ∧
        x = ∑ M ∈ Finset.univ.filter (fun M ↦ I ⊆ M),
          α M • ∑ i ∈ I, β i • (if hM : M.Nonempty then faceHalfVertex T hM i else 0)} := by rfl

end

end Papers.arxiv_2212_11070
