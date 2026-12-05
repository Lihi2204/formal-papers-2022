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

public import Papers.arxiv_2201_10364.FeasibleGradientPolyhedron

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Radial Scale-Invariance and Vertex Distance Bound

This module formalizes the radial scale-invariance of the feasible gradient polyhedron `A` and
Theorem 2 of Schotthöfer, Xiao, Frank, and Hauck (arXiv:2201.10364), establishing
the normalized face linear system `X_i v_i = b_i`, the intermediate `ξ`-radius estimate
`‖v_i - ξ‖_2 ≤ ‖X_i⁻¹‖_{\infty → 2} C_ξ`, and the pairwise vertex distance bound
`‖v_i - v_j‖_2 ≤ (‖X_i⁻¹‖ + ‖X_j⁻¹‖) C_{x*}`. All results are proved under standard Lean axioms.

## Main declarations

* **Radial scale-invariance**: `feasibleGradientSet_pos_smul`, `gradientFaceHyperplane_pos_smul`,
  `zero_mem_interior_convexHull_pos_smul`, `polyhedronVertex_pos_smul`, `unitRelVec`,
  `sub_ne_zero_of_mem_interior_convexHull`, `norm_unitRelVec`, `feasibleGradientSetAt_unit`.
* **Normalized face system and Theorem 2**: `faceTargetVec`,
  `faceEvalMap_polyhedronVertex_eq`, `faceNormalizedEquivAt`,
  `zero_mem_interior_convexHull_unitRelVec`, `faceNormalizedEquivAt_polyhedronVertexAt`,
  `xiGradientRadius`, `gradSpread`, `norm_faceEvalMap_polyhedronVertex_sub_le`,
  `norm_polyhedronVertex_sub_xi_le`, `norm_polyhedronVertex_sub_le_of_unit`,
  `theorem_vertexDistanceBoundAt`.

## Source correspondence

Read against `main.tex` (arXiv:2201.10364):
* Section 4.3, line 696: radial scale-invariance of `A` upon normalizing `x_i - x*` to unit length.
*  (Theorem 2, lines 698–740): normalized linear system `X_i v_i = b_i`, sup-norm
  and Euclidean `ξ`-radius estimates, and pairwise vertex distance bound.

## Formalization Notes

* Line 701 omits `\nabla` on the `(i+1)`-th entry of `b_i`, line 722 writes
  `X_i v_i` where `X_i (v_i - ξ)` is meant (matching Eq. (91)), and line 733 writes
  `X_1⁻¹, X_2⁻¹` for `X_i⁻¹, X_j⁻¹`; formalized with `gradient fStar` and general indices `i, j`.
-/

public section

noncomputable section

open Filter Set
open scoped InnerProductSpace

namespace Papers.arxiv_2201_10364

/-! ### 1. Radial Scale-Invariance of the Feasible Gradient Polyhedron -/

section RadialInvariance

variable {d : ℕ}

private lemma inner_pos_smul_le_iff {u v w : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : 0 < c) :
    ⟪u, c • w⟫_ℝ ≤ ⟪v, c • w⟫_ℝ ↔ ⟪u, w⟫_ℝ ≤ ⟪v, w⟫_ℝ := by
  rw [inner_smul_right, inner_smul_right]
  exact mul_le_mul_iff_right₀ hc

private lemma inner_pos_smul_eq_iff {u v w : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : 0 < c) :
    ⟪u, c • w⟫_ℝ = ⟪v, c • w⟫_ℝ ↔ ⟪u, w⟫_ℝ = ⟪v, w⟫_ℝ := by
  rw [inner_smul_right, inner_smul_right]
  exact mul_right_inj' hc.ne'

/-- Positively scaling each relative training vector leaves `feasibleGradientSet` invariant. -/
theorem feasibleGradientSet_pos_smul (x g : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    {c : Fin (d + 1) → ℝ} (hc : ∀ i, 0 < c i) :
    feasibleGradientSet (fun i ↦ c i • x i) g = feasibleGradientSet x g := by
  ext v
  simp only [mem_feasibleGradientSet]
  exact forall_congr' fun i ↦ inner_pos_smul_le_iff (hc i)

/-- Positively scaling each relative training vector leaves `gradientFaceHyperplane` invariant. -/
theorem gradientFaceHyperplane_pos_smul (x g : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    {c : Fin (d + 1) → ℝ} (hc : ∀ i, 0 < c i) (i : Fin (d + 1)) :
    gradientFaceHyperplane (fun k ↦ c k • x k) g i = gradientFaceHyperplane x g i := by
  ext v
  simp only [mem_gradientFaceHyperplane]
  exact inner_pos_smul_eq_iff (hc i)

/-- Positive radial scaling preserves `0 ∈ interior (convexHull ℝ (Set.range x))`. -/
theorem zero_mem_interior_convexHull_pos_smul {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    {c : Fin (d + 1) → ℝ} (hc : ∀ i, 0 < c i)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x))) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (convexHull ℝ (Set.range fun i ↦ c i • x i)) := by
  by_cases hd : d = 0
  · subst hd
    have hEq : convexHull ℝ (Set.range fun i : Fin 1 ↦ c i • x i) = Set.univ := by
      ext z
      refine ⟨fun _ ↦ Set.mem_univ z, fun _ ↦ ?_⟩
      rw [Subsingleton.elim z (c 0 • x 0)]
      exact subset_convexHull ℝ _ ⟨0, rfl⟩
    rw [hEq, interior_univ]
    exact Set.mem_univ 0
  · let y : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := fun i ↦ c i • x i
    obtain ⟨a, ha_pos, _, ha_sum⟩ := exists_pos_barycentric_of_zero_mem_interior_convexHull h0
    let b : Fin (d + 1) → ℝ := fun i ↦ a i / c i
    have hb_pos : ∀ i, 0 < b i := fun i ↦ div_pos (ha_pos i) (hc i)
    let S : ℝ := ∑ i, b i
    have hS_pos : 0 < S := Finset.sum_pos (fun i _ ↦ hb_pos i) Finset.univ_nonempty
    let w : Fin (d + 1) → ℝ := fun i ↦ b i / S
    have hw_pos : ∀ i, 0 < w i := fun i ↦ div_pos (hb_pos i) hS_pos
    have hw_sum : ∑ i, w i = 1 := by
      dsimp only [w]
      rw [← Finset.sum_div, div_self hS_pos.ne']
    have hw_zero : ∑ i, w i • y i = 0 := by
      have hby : ∑ i, b i • y i = 0 := by
        calc ∑ i, b i • y i = ∑ i, (a i / c i) • (c i • x i) := rfl
          _ = ∑ i, a i • x i := Finset.sum_congr rfl fun i _ ↦ by
              rw [smul_smul, div_mul_cancel₀ _ (hc i).ne']
          _ = 0 := ha_sum
      calc ∑ i, w i • y i = ∑ i, (S⁻¹ * b i) • y i := Finset.sum_congr rfl fun i _ ↦ by
              dsimp only [w]; rw [div_eq_inv_mul]
        _ = S⁻¹ • ∑ i, b i • y i := by simp only [← smul_smul, ← Finset.smul_sum]
        _ = 0 := by rw [hby, smul_zero]
    have hspan : Submodule.span ℝ (Set.range (y ∘ (0 : Fin (d + 1)).succAbove)) = ⊤ := by
      have hsub : Submodule.span ℝ (Set.range (x ∘ (0 : Fin (d + 1)).succAbove)) ≤
          Submodule.span ℝ (Set.range (y ∘ (0 : Fin (d + 1)).succAbove)) := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        have hyk : y ((0 : Fin (d + 1)).succAbove k) ∈
            Submodule.span ℝ (Set.range (y ∘ (0 : Fin (d + 1)).succAbove)) :=
          Submodule.subset_span ⟨k, rfl⟩
        have hxk : x ((0 : Fin (d + 1)).succAbove k) =
            (c ((0 : Fin (d + 1)).succAbove k))⁻¹ • y ((0 : Fin (d + 1)).succAbove k) := by
          dsimp only [y]
          rw [inv_smul_smul₀ (hc _).ne']
        rw [Function.comp_apply, hxk]
        exact Submodule.smul_mem _ _ hyk
      rw [span_succAbove_eq_top_of_zero_mem_interior_convexHull h0 0] at hsub
      exact top_le_iff.mp hsub
    have hzero_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ affineSpan ℝ (Set.range y) := by
      rw [← hw_zero, ← Finset.affineCombination_eq_linear_combination Finset.univ y w hw_sum]
      exact affineCombination_mem_affineSpan hw_sum y
    have haff : affineSpan ℝ (Set.range y) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz_span : z ∈ Submodule.span ℝ (Set.range (y ∘ (0 : Fin (d + 1)).succAbove)) := by
        rw [hspan]; trivial
      have hsub_aff : Submodule.span ℝ (Set.range (y ∘ (0 : Fin (d + 1)).succAbove)) ≤
          (affineSpan ℝ (Set.range y)).direction := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        have hyk : y ((0 : Fin (d + 1)).succAbove k) ∈ affineSpan ℝ (Set.range y) :=
          subset_affineSpan ℝ _ (Set.mem_range_self _)
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hyk hzero_mem
      have hz_dir := hsub_aff hz_span
      simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hz_dir hzero_mem
    have hind : AffineIndependent ℝ y := by
      rw [affineIndependent_iff_linearIndependent_vsub ℝ y (0 : Fin (d + 1))]
      let f : {j : Fin (d + 1) // j ≠ 0} → EuclideanSpace ℝ (Fin d) := fun j ↦ y j -ᵥ y 0
      have hmem : ∀ k : Fin (d + 1), y k - y 0 ∈ Submodule.span ℝ (Set.range f) := fun k ↦ by
        by_cases hk : k = 0
        · simp [hk]
        · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
      have hvec : vectorSpan ℝ (Set.range y) ≤ Submodule.span ℝ (Set.range f) := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
        change y i -ᵥ y j ∈ Submodule.span ℝ (Set.range f)
        rw [show y i -ᵥ y j = (y i - y 0) - (y j - y 0) by simp [vsub_eq_sub]]
        exact Submodule.sub_mem _ (hmem i) (hmem j)
      have htop : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
        rwa [← direction_affineSpan, haff, AffineSubspace.direction_top] at hvec
      refine linearIndependent_of_top_le_span_of_card_eq_finrank htop ?_
      rw [Fintype.card_subtype_compl (fun j : Fin (d + 1) ↦ j = 0), Fintype.card_fin,
        Fintype.card_unique, finrank_euclideanSpace_fin]
      omega
    have hint : (0 : EuclideanSpace ℝ (Fin d)) ∈
        intrinsicInterior ℝ (convexHull ℝ (Set.range y)) := by
      rw [hind.mem_intrinsicInterior_convexHull_iff]
      refine ⟨w, hw_pos, hw_sum, ?_⟩
      rw [Finset.affineCombination_eq_linear_combination Finset.univ y w hw_sum, hw_zero]
    rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hint
    obtain ⟨U, h0U, hU_sub⟩ := Metric.mem_nhds_iff.mp hint.2
    exact mem_interior.mpr ⟨Metric.ball 0 U, fun z hz ↦ hU_sub hz (by
      rw [affineSpan_convexHull, haff]; exact Set.mem_univ z),
      Metric.isOpen_ball, Metric.mem_ball_self h0U⟩

/-- Positive radial scaling leaves the face-intersection vertex `polyhedronVertex` invariant. -/
theorem polyhedronVertex_pos_smul {x g : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    {c : Fin (d + 1) → ℝ} (hc : ∀ i, 0 < c i)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (i : Fin (d + 1)) :
    polyhedronVertex (fun k ↦ c k • x k)
      (zero_mem_interior_convexHull_pos_smul hc h0) g i =
      polyhedronVertex x h0 g i := by
  refine (existsUnique_mem_gradientFaceHyperplane_of_ne x g h0 i).unique (fun j hji ↦ ?_)
    (fun j hji ↦ polyhedronVertex_inner_of_ne x h0 g hji)
  rw [← gradientFaceHyperplane_pos_smul x g hc j]
  exact polyhedronVertex_inner_of_ne (fun k ↦ c k • x k)
    (zero_mem_interior_convexHull_pos_smul hc h0) g hji

/-- Unit-normalized relative vector `(‖x i - xStar‖)⁻¹ • (x i - xStar)`. -/
def unitRelVec (xStar : EuclideanSpace ℝ (Fin d))
    (x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (d + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  (‖x i - xStar‖)⁻¹ • (x i - xStar)

theorem unitRelVec_def (xStar : EuclideanSpace ℝ (Fin d))
    (x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (d + 1)) :
    unitRelVec xStar x i = (‖x i - xStar‖)⁻¹ • (x i - xStar) := by rfl

/-- When `1 ≤ d` and `xStar ∈ interior (convexHull ℝ (Set.range x))`, every `x i - xStar` is
nonzero. -/
theorem sub_ne_zero_of_mem_interior_convexHull (hd : 1 ≤ d) {xStar : EuclideanSpace ℝ (Fin d)}
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hxStar : xStar ∈ interior (convexHull ℝ (Set.range x))) (i : Fin (d + 1)) :
    x i - xStar ≠ 0 :=
  ne_zero_of_zero_mem_interior_convexHull hd (zero_mem_interior_convexHull_sub hxStar) i

/-- Under `1 ≤ d` and `xStar ∈ interior (convexHull ℝ (Set.range x))`, every unit relative vector
has unit Euclidean norm. -/
theorem norm_unitRelVec (hd : 1 ≤ d) {xStar : EuclideanSpace ℝ (Fin d)}
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hxStar : xStar ∈ interior (convexHull ℝ (Set.range x))) (i : Fin (d + 1)) :
    ‖unitRelVec xStar x i‖ = 1 := by
  have hne := sub_ne_zero_of_mem_interior_convexHull hd hxStar i
  rw [unitRelVec_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

/-- Radial scale-invariance at an interior point `xStar`: replacing `x i - xStar` by its unit
normalization `unitRelVec xStar x i` leaves `feasibleGradientSetAt xStar x g` unchanged. -/
theorem feasibleGradientSetAt_unit (hd : 1 ≤ d) {xStar : EuclideanSpace ℝ (Fin d)}
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (g : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hxStar : xStar ∈ interior (convexHull ℝ (Set.range x))) :
    feasibleGradientSet (unitRelVec xStar x) g = feasibleGradientSetAt xStar x g := by
  rw [feasibleGradientSetAt_eq_shifted]
  exact feasibleGradientSet_pos_smul (fun i ↦ x i - xStar) g
    fun i ↦ inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero_of_mem_interior_convexHull hd hxStar i))

end RadialInvariance

/-! ### 2. Normalized Face Operator and Theorem 2 -/

section VertexDistanceBound

variable {d : ℕ}

/-- Right-hand side vector `b_i` of the face linear system `X_i v_i = b_i`, with `k`-th entry
`⟪g (i.succAbove k), x (i.succAbove k)⟫_ℝ`. -/
def faceTargetVec (x g : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (d + 1)) :
    Fin d → ℝ :=
  fun k ↦ ⟪g (i.succAbove k), x (i.succAbove k)⟫_ℝ

theorem faceTargetVec_def (x g : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (d + 1)) :
    faceTargetVec x g i = fun k ↦ ⟪g (i.succAbove k), x (i.succAbove k)⟫_ℝ := by rfl

@[simp]
theorem faceTargetVec_apply (x g : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (i : Fin (d + 1)) (k : Fin d) :
    faceTargetVec x g i k = ⟪g (i.succAbove k), x (i.succAbove k)⟫_ℝ := by rfl

/-- Linear system equation `X_i v_i = b_i` for the unnormalized face operator. -/
theorem faceEvalMap_polyhedronVertex_eq {x g : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (i : Fin (d + 1)) :
    faceEvalMap x i (polyhedronVertex x h0 g i) = faceTargetVec x g i := by
  ext k
  simp [faceEvalMap_apply, faceTargetVec_apply]

/-- `0` lies in the interior of the convex hull of `unitRelVec xStar x`. -/
theorem zero_mem_interior_convexHull_unitRelVec {xStar : EuclideanSpace ℝ (Fin d)}
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hxStar : xStar ∈ interior (convexHull ℝ (Set.range x))) (hd : 1 ≤ d) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range (unitRelVec xStar x))) :=
  zero_mem_interior_convexHull_pos_smul
    (fun k ↦ inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero_of_mem_interior_convexHull hd hxStar k)))
    (zero_mem_interior_convexHull_sub hxStar)

/-- Normalized continuous linear equivalence `X_i : (ℝ^d, ‖·‖_2) ≃L[ℝ] (ℝ^d, ‖·‖_∞)` constructed
from the unit-normalized relative vectors `unitRelVec xStar x`. -/
def faceNormalizedEquivAt (xStar : EuclideanSpace ℝ (Fin d))
    (x : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hxStar : xStar ∈ interior (convexHull ℝ (Set.range x))) (hd : 1 ≤ d)
    (i : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
  faceEvalEquiv (unitRelVec xStar x) (zero_mem_interior_convexHull_unitRelVec hxStar hd) i

theorem faceNormalizedEquivAt_def (xStar : EuclideanSpace ℝ (Fin d))
    (x : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hxStar : xStar ∈ interior (convexHull ℝ (Set.range x))) (hd : 1 ≤ d)
    (i : Fin (d + 1)) :
    faceNormalizedEquivAt xStar x hxStar hd i =
      faceEvalEquiv (unitRelVec xStar x)
        (zero_mem_interior_convexHull_unitRelVec hxStar hd) i := by rfl

@[simp]
theorem faceNormalizedEquivAt_apply (xStar : EuclideanSpace ℝ (Fin d))
    (x : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hxStar : xStar ∈ interior (convexHull ℝ (Set.range x))) (hd : 1 ≤ d)
    (i : Fin (d + 1)) (v : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    faceNormalizedEquivAt xStar x hxStar hd i v k =
      ⟪v, unitRelVec xStar x (i.succAbove k)⟫_ℝ := by
  simp [faceNormalizedEquivAt_def]

/-- Linear system `X_i v_i = b_i` for the normalized face equivalence at an interior point
`xStar`. -/
theorem faceNormalizedEquivAt_polyhedronVertexAt (xStar : EuclideanSpace ℝ (Fin d))
    (x g : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hxStar : xStar ∈ interior (convexHull ℝ (Set.range x))) (hd : 1 ≤ d)
    (i : Fin (d + 1)) :
    faceNormalizedEquivAt xStar x hxStar hd i (polyhedronVertexAt xStar x hxStar g i) =
      faceTargetVec (unitRelVec xStar x) g i := by
  ext k
  rw [faceNormalizedEquivAt_apply, faceTargetVec_apply, unitRelVec_def, inner_smul_right,
    inner_smul_right, polyhedronVertexAt_inner_of_ne xStar x hxStar g (Fin.succAbove_ne i k)]

/-- Maximum gradient deviation `C_ξ = max_{k} ‖g k - ξ‖_2` around a reference vector `ξ`. -/
def xiGradientRadius (g : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (xi : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ ‖g k - xi‖

theorem xiGradientRadius_def (g : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (xi : EuclideanSpace ℝ (Fin d)) :
    xiGradientRadius g xi = Finset.univ.sup' Finset.univ_nonempty fun k ↦ ‖g k - xi‖ := by rfl

theorem norm_sub_le_xiGradientRadius (g : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (xi : EuclideanSpace ℝ (Fin d)) (k : Fin (d + 1)) :
    ‖g k - xi‖ ≤ xiGradientRadius g xi :=
  Finset.le_sup' (fun m ↦ ‖g m - xi‖) (Finset.mem_univ k)

theorem xiGradientRadius_nonneg (g : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (xi : EuclideanSpace ℝ (Fin d)) : 0 ≤ xiGradientRadius g xi :=
  (norm_nonneg _).trans (norm_sub_le_xiGradientRadius g xi 0)

/-- Maximum pairwise gradient spread `C_{x*} = max_{k, l} ‖g k - g l‖_2`. -/
def gradSpread (g : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    fun p : Fin (d + 1) × Fin (d + 1) ↦ ‖g p.1 - g p.2‖

theorem gradSpread_def (g : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    gradSpread g = Finset.univ.sup' Finset.univ_nonempty
      fun p : Fin (d + 1) × Fin (d + 1) ↦ ‖g p.1 - g p.2‖ := by rfl

theorem norm_sub_le_gradSpread (g : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (k l : Fin (d + 1)) : ‖g k - g l‖ ≤ gradSpread g :=
  Finset.le_sup' (fun p : Fin (d + 1) × Fin (d + 1) ↦ ‖g p.1 - g p.2‖)
    (Finset.mem_univ (k, l))

theorem xiGradientRadius_le_gradSpread (g : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (l : Fin (d + 1)) : xiGradientRadius g (g l) ≤ gradSpread g :=
  Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ norm_sub_le_gradSpread g k l

/-- Sup-norm bound on `X_i (v_i - ξ)` when the normal vectors `x j` have unit norm:
`‖X_i (v_i - ξ)‖_∞ ≤ C_ξ`. -/
theorem norm_faceEvalMap_polyhedronVertex_sub_le
    {x g : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (hx_unit : ∀ j, ‖x j‖ = 1) (i : Fin (d + 1)) (xi : EuclideanSpace ℝ (Fin d)) :
    ‖faceEvalMap x i (polyhedronVertex x h0 g i - xi)‖ ≤ xiGradientRadius g xi := by
  rw [pi_norm_le_iff_of_nonneg (xiGradientRadius_nonneg g xi)]
  intro k
  set j := i.succAbove k
  rw [map_sub, Pi.sub_apply, faceEvalMap_apply, faceEvalMap_apply,
    polyhedronVertex_inner_succAbove x h0 g i k, ← inner_sub_left, Real.norm_eq_abs]
  calc abs ⟪g j - xi, x j⟫_ℝ ≤ ‖g j - xi‖ * ‖x j‖ := abs_real_inner_le_norm _ _
    _ = ‖g j - xi‖ := by rw [hx_unit j, mul_one]
    _ ≤ xiGradientRadius g xi := norm_sub_le_xiGradientRadius g xi j

/-- Vertex-to-`ξ` Euclidean distance bound `‖v_i - ξ‖_2 ≤ ‖X_i⁻¹‖_{\infty → 2} C_ξ` for unit
normals `x`. -/
theorem norm_polyhedronVertex_sub_xi_le
    {x g : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (hx_unit : ∀ j, ‖x j‖ = 1) (i : Fin (d + 1)) (xi : EuclideanSpace ℝ (Fin d)) :
    ‖polyhedronVertex x h0 g i - xi‖ ≤
      ‖((faceEvalEquiv x h0 i).symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
        xiGradientRadius g xi := by
  set e := faceEvalEquiv x h0 i
  set w := polyhedronVertex x h0 g i - xi
  have hw : w = (e.symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)) (faceEvalMap x i w) := by
    change w = e.symm (e w)
    exact (e.symm_apply_apply w).symm
  calc ‖w‖ = ‖(e.symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)) (faceEvalMap x i w)‖ := by
          rw [← hw]
    _ ≤ ‖(e.symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ * ‖faceEvalMap x i w‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖(e.symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ * xiGradientRadius g xi :=
        mul_le_mul_of_nonneg_left
          (norm_faceEvalMap_polyhedronVertex_sub_le h0 hx_unit i xi) (norm_nonneg _)

/-- Pairwise vertex distance bound `‖v_i - v_j‖_2 ≤ (‖X_i⁻¹‖ + ‖X_j⁻¹‖) C_{x*}` for unit
normals `x`. -/
theorem norm_polyhedronVertex_sub_le_of_unit
    {x g : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (hx_unit : ∀ k, ‖x k‖ = 1) (i j : Fin (d + 1)) :
    ‖polyhedronVertex x h0 g i - polyhedronVertex x h0 g j‖ ≤
      (‖((faceEvalEquiv x h0 i).symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ +
        ‖((faceEvalEquiv x h0 j).symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖) *
        gradSpread g := by
  set xi := g 0
  have hi := (norm_polyhedronVertex_sub_xi_le h0 hx_unit i xi).trans
    (mul_le_mul_of_nonneg_left (xiGradientRadius_le_gradSpread g 0) (norm_nonneg _))
  have hj := (norm_polyhedronVertex_sub_xi_le h0 hx_unit j xi).trans
    (mul_le_mul_of_nonneg_left (xiGradientRadius_le_gradSpread g 0) (norm_nonneg _))
  have htri : ‖polyhedronVertex x h0 g i - polyhedronVertex x h0 g j‖ ≤
      ‖polyhedronVertex x h0 g i - xi‖ + ‖polyhedronVertex x h0 g j - xi‖ := by
    calc ‖polyhedronVertex x h0 g i - polyhedronVertex x h0 g j‖
        = ‖(polyhedronVertex x h0 g i - xi) - (polyhedronVertex x h0 g j - xi)‖ := by
          rw [sub_sub_sub_cancel_right]
      _ ≤ ‖polyhedronVertex x h0 g i - xi‖ + ‖polyhedronVertex x h0 g j - xi‖ :=
          norm_sub_le _ _
  linarith

/-- **Theorem 2**: for `1 ≤ d` and `xStar` in the interior of
`convexHull ℝ (Set.range x)`, each vertex `v_i = polyhedronVertexAt xStar x hxStar g i` solves the
normalized face system `X_i v_i = b_i`, and any two vertices satisfy
`‖v_i - v_j‖_2 ≤ (‖X_i⁻¹‖ + ‖X_j⁻¹‖) C_{x*}`. -/
theorem theorem_vertexDistanceBoundAt (hd : 1 ≤ d) {xStar : EuclideanSpace ℝ (Fin d)}
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hxStar : xStar ∈ interior (convexHull ℝ (Set.range x)))
    (g : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    (∀ i, faceNormalizedEquivAt xStar x hxStar hd i (polyhedronVertexAt xStar x hxStar g i) =
        faceTargetVec (unitRelVec xStar x) g i) ∧
      (∀ i j, ‖polyhedronVertexAt xStar x hxStar g i - polyhedronVertexAt xStar x hxStar g j‖ ≤
        (‖((faceNormalizedEquivAt xStar x hxStar hd i).symm :
            (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ +
          ‖((faceNormalizedEquivAt xStar x hxStar hd j).symm :
            (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖) * gradSpread g) := by
  refine ⟨fun i ↦ faceNormalizedEquivAt_polyhedronVertexAt xStar x g hxStar hd i, fun i j ↦ ?_⟩
  have hpos : ∀ k, 0 < ‖x k - xStar‖⁻¹ := fun k ↦
    inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero_of_mem_interior_convexHull hd hxStar k))
  have hv_eq : ∀ k, polyhedronVertexAt xStar x hxStar g k =
      polyhedronVertex (unitRelVec xStar x)
        (zero_mem_interior_convexHull_unitRelVec hxStar hd) g k := fun k ↦
    (polyhedronVertex_pos_smul hpos (zero_mem_interior_convexHull_sub hxStar) k).symm
  rw [hv_eq i, hv_eq j]
  exact norm_polyhedronVertex_sub_le_of_unit (zero_mem_interior_convexHull_unitRelVec hxStar hd)
    (fun k ↦ norm_unitRelVec hd hxStar k) i j

end VertexDistanceBound

end Papers.arxiv_2201_10364

end
