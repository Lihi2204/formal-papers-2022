module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommariva, Marco Vianello,
   "TetraFreeQ: tetrahedra-free quadrature on polyhedral elements", arXiv:2211.16620 (v1),
   https://arxiv.org/abs/2211.16620. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetStratification
public import PaperLib.Geometry.Euclidean.Tetrahedron
public import PaperLib.Geometry.Polygon.OrientedArea
public import PaperLib.Geometry.Polygon.SignedArea
public import PaperLib.Optimization.Conic.NonnegativeLeastSquares
public import Papers.arxiv_2211_16620.ChebyshevMoments
public import Papers.arxiv_2211_16620.FaceQuadrature
public import Papers.arxiv_2211_16620.PolyhedralWitnesses
public import Papers.arxiv_2211_16620.TetraFreeQ
public import Papers.arxiv_2211_16620.TetrahedralComparison

import PaperLib.Geometry.Polygon.Convex.FanDissection
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Set.Operations
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2211_16620.Errata

/-!
# Normal-Based Orientation Correction, Minimal-Box Termination, and Multi-Element Witnesses

Formalizes the normal-based planar orientation reversal in Remark 2.1, the minimal-bounding-box
`(ii1)–(ii4)` loop termination theorem, and multi-element (`Fin 2`, non-`Subsingleton`) joint
non-vacuity witnesses for *TetraFreeQ* (`polyhedra_APNUM.tex`,
`arXiv:2211.16620v1`) under standard Lean axioms:

1. **Remark 2.1 normal-based orientation correction**: `remark21_normal_orientation_correction`.
2. **Minimal-bounding-box `(ii1)–(ii4)` termination**:
   `tetrafreeQ_minimalBoundingBox_iter_termination`.
3. **Genuine `T = 2` tetrahedral mesh witnesses**: `reflectXZero`, `twoCornerTetrahedra`,
   `aedisjoint_twoCornerTetrahedra`, `compositeTet_twoCornerTetrahedra_witness`, and
   `tetrafreeQ_vs_tetMesh_twoCornerTetrahedra_witness`.
4. **Genuine `r = 2` non-convex L-shaped polyhedral union witness**:
   `lShapedUnion_tetrafreeQ_witness` instantiating `tetrafreeQ_iUnion_convexPolyhedron` on
   `[0, 1] × [0, 2] × [0, 1] ∪ [1, 2] × [0, 1] × [0, 1]`.

## Source correspondence

`polyhedra_APNUM.tex` (`arXiv:2211.16620v1`):
* Section 2.1 Remark 2.1 (`lines 311–312`): `remark21_normal_orientation_correction`.
* Section 2.2 `(ii1)–(ii4)` (`lines 352–363`): `tetrafreeQ_minimalBoundingBox_iter_termination`.
* Section 2.2 Remark 2.2 (`lines 378–454`): `compositeTet_twoCornerTetrahedra_witness`,
  `tetrafreeQ_vs_tetMesh_twoCornerTetrahedra_witness`.
* Section 2.1–2.2 non-convex polyhedral union (`lines 282–372`):
  `lShapedUnion_tetrafreeQ_witness`.

## Formalization notes

None in this module; see `Papers/arxiv-2211.16620/README.md` (`## Formalization Notes`) and
`Papers/arxiv-2211.16620/Errata.lean`.
-/

public section

namespace Papers.arxiv_2211_16620

open Bornology EuclideanGeometry Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped EuclideanGeometry Matrix RealInnerProductSpace

noncomputable section

/-! ### 1. Remark 2.1 Normal-Based Orientation Correction -/

section Remark21NormalCorrection

/-- **Normal-based orientation correction**: when a rigid affine isometry `Ψ` sends a facet `F`
with unit normal `n` into the `xy`-plane as `planeEmbed3 '' poly.enclosedRegion` while mapping
`n` to `-(0, 0, 1)`, composing `Ψ` with `rotXPi` (rotation by `π` about the `x`-axis) restores
`Ψ'.linear n = (0, 0, 1)`, preserves determinant, maps `F` onto
`planeEmbed3 '' poly'.enclosedRegion` for `poly' = poly.map rotXPiPlane`, preserves polygon
simplicity, and flips counterclockwise orientation. -/
theorem remark21_normal_orientation_correction {m : ℕ} [NeZero m]
    (Ψ : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
    (n : EuclideanSpace ℝ (Fin 3))
    (F : Set (EuclideanSpace ℝ (Fin 3)))
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) (hS : poly.IsSimple ℝ)
    (hΨn : Ψ.linear n = -(EuclideanSpace.single 2 (1 : ℝ)))
    (hΨF : Ψ '' F = planeEmbed3 '' poly.enclosedRegion) :
    let Ψ' : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      Ψ.trans rotXPi.toAffineIsometryEquiv
    let poly' : Polygon (EuclideanSpace ℝ (Fin 2)) m :=
      poly.map rotXPiPlane.toLinearMap.toAffineMap
    Ψ'.linear n = EuclideanSpace.single 2 (1 : ℝ) ∧
    LinearMap.det Ψ'.linear.toLinearMap = LinearMap.det Ψ.linear.toLinearMap ∧
    Ψ' '' F = planeEmbed3 '' poly'.enclosedRegion ∧
    poly'.IsSimple ℝ ∧
    ((poly'.map planeToComplexL2).IsPositivelyOriented ↔
      ¬ (poly.map planeToComplexL2).IsPositivelyOriented) := by
  intro Ψ' poly'
  have hnorm_n : Ψ'.linear n = EuclideanSpace.single 2 (1 : ℝ) := by
    have hlin : Ψ'.linear n = rotXPi (Ψ.linear n) := by rfl
    rw [hlin, hΨn, rotXPi_neg_single_two]
  have hdet : LinearMap.det Ψ'.linear.toLinearMap = LinearMap.det Ψ.linear.toLinearMap := by
    have hcomp : Ψ'.linear.toLinearMap = rotXPi.toLinearMap.comp Ψ.linear.toLinearMap := by
      ext v; rfl
    rw [hcomp, LinearMap.det_comp, det_rotXPi, one_mul]
  have hF : Ψ' '' F = planeEmbed3 '' poly'.enclosedRegion := by
    have hΨ'_comp : (Ψ' '' F) = rotXPi '' (Ψ '' F) := by
      ext z
      simp only [Set.mem_image, Ψ', AffineIsometryEquiv.coe_trans, Function.comp_apply]
      exact ⟨fun ⟨x, hx, hxz⟩ ↦ ⟨Ψ x, ⟨x, hx, rfl⟩, hxz⟩,
        fun ⟨y, ⟨x, hx, hxy⟩, hyz⟩ ↦ ⟨x, hx, by rw [hxy]; exact hyz⟩⟩
    rw [hΨ'_comp, hΨF, enclosedRegion_map_rotXPiPlane, ← Set.image_comp, ← Set.image_comp]
    exact Set.image_congr fun y _ ↦ (planeEmbed3_rotXPiPlane y).symm
  obtain ⟨hS', hiff⟩ := isPositivelyOriented_map_rotXPiPlane_iff hS
  have hori : (poly'.map planeToComplexL2).IsPositivelyOriented ↔
      ¬ (poly.map planeToComplexL2).IsPositivelyOriented := by
    rcases remark21_orientation_normalization hS with ⟨hneg, hpos⟩ | ⟨hpos_sum, _, hpos', _⟩
    · refine ⟨fun h ↦ False.elim (not_lt.mpr hneg.le (hiff.mp h)),
        fun hn_pos ↦ False.elim (hn_pos hpos)⟩
    · refine ⟨fun _ hpos ↦ ?_, fun _ ↦ hpos'⟩
      have hneg := (closedTrapezoidSum_lt_zero_iff_isPositivelyOriented hS).mpr hpos
      linarith
  exact ⟨hnorm_n, hdet, hF, hS', hori⟩

end Remark21NormalCorrection

/-! ### 2. Minimal-Bounding-Box `(ii1)–(ii4)` Loop Termination -/

section MinimalBoundingBoxTermination

/-- **Minimal-bounding-box iterative `(ii1)–(ii4)` termination**: for any compact regular-closed
domain `Ω ⊆ ℝ³` with nonempty interior and any ambient sequence `P : ℕ → ℝ³` dense in the minimal
coordinate box `[boundingBoxLower Ω, boundingBoxUpper Ω]`, the bounding box is strictly
nondegenerate and least among all enclosing coordinate boxes, and the filtered geometric
sample-size schedule terminates in finitely many steps for every tolerance `ε > 0`. -/
theorem tetrafreeQ_minimalBoundingBox_iter_termination {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ_comp : IsCompact Ω) (hΩ_int : (interior Ω).Nonempty)
    (hΩ_reg : closure (interior Ω) = Ω) (n : ℕ)
    {P : ℕ → EuclideanSpace ℝ (Fin 3)}
    (hP_box : boundingBox (boundingBoxLower Ω) (boundingBoxUpper Ω) ⊆ closure (Set.range P))
    {θ : ℝ} (hθ : 1 < θ) {K₀ : ℕ} (hK₀ : 1 ≤ K₀) {ε : ℝ} (hε : 0 < ε) :
    let a : Fin 3 → ℝ := boundingBoxLower Ω
    let b : Fin 3 → ℝ := boundingBoxUpper Ω
    (∀ i, a i < b i) ∧
    (∀ a' b' : Fin 3 → ℝ, Ω ⊆ boundingBox a' b' → ∀ i, a' i ≤ a i ∧ b i ≤ b' i) ∧
    ∃ r : ℕ, ∀ r' ≥ r,
      let K := geomSampleSize θ K₀ r'
      let L := filteredBoxCard Ω P K
      let X := filteredBoxSample Ω P K
      L ≤ K ∧
      ∃ (u : EuclideanSpace ℝ (Fin L)) (ν : ℕ) (Q : Fin ν → Ω) (w : Fin ν → ℝ),
        NNLS.IsPrimalOptimal (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u ∧
        NNLS.IsKKT (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u 0 ∧
        WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ u.ofLp) = chebyshevMoments Ω a b n ∧
        ‖WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ u.ofLp) -
          chebyshevMoments Ω a b n‖ < ε ∧
        1 ≤ ν ∧ ν ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧ ν ≤ L ∧
        (∀ j, (Q j).1 ∈ (P '' Set.Iio K) ∩ Ω) ∧ (∀ j, 0 < w j) ∧ quadConditioning w = 1 ∧
        ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
          ∫ x in Ω, p x = ∑ j : Fin ν, w j * p (Q j).1 := by
  intro a b
  have hab_lt : ∀ i, a i < b i := boundingBoxLower_lt_boundingBoxUpper hΩ_comp hΩ_int
  have hΩ_box : Ω ⊆ boundingBox a b := subset_boundingBox hΩ_comp
  refine ⟨hab_lt, fun a' b' hsub i ↦ isLeast_boundingBox (hΩ_int.mono interior_subset) hsub i,
    ?_⟩
  exact tetrafreeQ_boundingBox_iter_termination hΩ_comp hΩ_int hΩ_reg hΩ_box n hP_box hθ hK₀ hε

end MinimalBoundingBoxTermination

/-! ### 3. Genuine `T = 2` Tetrahedral Mesh Witnesses -/

section TwoCornerTetrahedraWitnesses

private def reflectXZeroLinear :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := !₂[-v 0, v 1, v 2]
  invFun v := !₂[-v 0, v 1, v 2]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp
  norm_map' v := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- Reflection across the hyperplane `x₀ = 0` in `ℝ³`, mapping `x ↦ (-x₀, x₁, x₂)`. -/
def reflectXZero : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  reflectXZeroLinear.toAffineIsometryEquiv

theorem reflectXZero_apply (x : EuclideanSpace ℝ (Fin 3)) :
    reflectXZero x = !₂[-x 0, x 1, x 2] := by rfl

@[simp, grind =]
theorem reflectXZero_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    reflectXZero x 0 = -x 0 := by rfl

@[simp, grind =]
theorem reflectXZero_apply_one (x : EuclideanSpace ℝ (Fin 3)) :
    reflectXZero x 1 = x 1 := by rfl

@[simp, grind =]
theorem reflectXZero_apply_two (x : EuclideanSpace ℝ (Fin 3)) :
    reflectXZero x 2 = x 2 := by rfl

/-- Genuine two-tetrahedron mesh (`T = 2`) obtained by joining `orthogonalCornerTetrahedron`
with its reflection across `x₀ = 0`. -/
def twoCornerTetrahedra : Fin 2 → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 :=
  ![EuclideanGeometry.orthogonalCornerTetrahedron,
    EuclideanGeometry.orthogonalCornerTetrahedron.map
      reflectXZero.toAffineMap reflectXZero.injective]

theorem twoCornerTetrahedra_def :
    twoCornerTetrahedra =
      ![EuclideanGeometry.orthogonalCornerTetrahedron,
        EuclideanGeometry.orthogonalCornerTetrahedron.map
          reflectXZero.toAffineMap reflectXZero.injective] := by rfl

@[simp, grind =]
theorem twoCornerTetrahedra_zero :
    twoCornerTetrahedra 0 = EuclideanGeometry.orthogonalCornerTetrahedron := by rfl

@[simp, grind =]
theorem twoCornerTetrahedra_one :
    twoCornerTetrahedra 1 =
      EuclideanGeometry.orthogonalCornerTetrahedron.map
        reflectXZero.toAffineMap reflectXZero.injective := by rfl

private lemma volume_setOf_coord0_eq (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 3) | x 0 = c} = 0 := by
  let dir : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    { carrier := {x | x 0 = 0}
      add_mem' := fun {x y} hx hy ↦ by
        simp only [Set.mem_ofPred_eq, PiLp.add_apply] at hx hy ⊢
        linarith
      zero_mem' := rfl
      smul_mem' := fun a {x} hx ↦ by
        simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at hx ⊢
        simp [hx] }
  let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![c, 0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![c + 1, 0, 0]
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) := AffineSubspace.mk' p₀ dir
  have hH_ne : H ≠ ⊤ := fun htop ↦ by
    have hmem : p₁ ∈ H := by
      rw [htop]
      exact AffineSubspace.mem_top ℝ _ _
    rw [AffineSubspace.mem_mk', vsub_eq_sub] at hmem
    have h0 : (p₁ - p₀) 0 = 0 := hmem
    simp only [PiLp.sub_apply, p₁, p₀, Matrix.cons_val_zero] at h0
    linarith
  have hH_eq : (H : Set (EuclideanSpace ℝ (Fin 3))) =
      {x : EuclideanSpace ℝ (Fin 3) | x 0 = c} := by
    ext x
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    change (x - p₀) 0 = 0 ↔ x 0 = c
    simp [p₀, sub_eq_zero]
  rw [← hH_eq]
  exact MeasureTheory.Measure.addHaar_affineSubspace volume H hH_ne

private lemma coord0_nonneg_of_mem_orthogonalCornerTetrahedron
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ EuclideanGeometry.orthogonalCornerTetrahedron.closedInterior) : 0 ≤ x 0 := by
  obtain ⟨w, hw1, hw01, hcomb⟩ := (hx : ∃ w : Fin 4 → ℝ, (∑ i, w i = 1) ∧
    (∀ i, w i ∈ Set.Icc (0 : ℝ) 1) ∧
    Finset.univ.affineCombination ℝ
      EuclideanGeometry.orthogonalCornerTetrahedron.points w = x)
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hcomb
  have hx0 : x 0 =
      (∑ i : Fin 4, w i • EuclideanGeometry.orthogonalCornerTetrahedron.points i) 0 := by
    rw [← hcomb]
  rw [hx0, Fin.sum_univ_four]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanGeometry.orthogonalCornerTetrahedron_points,
    EuclideanGeometry.orthogonalCornerTetrahedronVertices_zero,
    EuclideanGeometry.orthogonalCornerTetrahedronVertices_one,
    EuclideanGeometry.orthogonalCornerTetrahedronVertices_two,
    EuclideanGeometry.orthogonalCornerTetrahedronVertices_three,
    Matrix.cons_val_zero]
  linarith [(hw01 1).1]

/-- The two simplices of `twoCornerTetrahedra` intersect only inside `{x | x 0 = 0}` and are
therefore almost disjoint under `volume`. -/
theorem aedisjoint_twoCornerTetrahedra :
    Pairwise (Function.onFun (AEDisjoint volume) fun t ↦ (twoCornerTetrahedra t).closedInterior)
      := by
  have h01 : AEDisjoint volume (twoCornerTetrahedra 0).closedInterior
      (twoCornerTetrahedra 1).closedInterior := by
    refine measure_mono_null (fun x hx ↦ ?_) (volume_setOf_coord0_eq 0)
    rcases hx with ⟨hx0, hx1⟩
    rw [twoCornerTetrahedra_zero] at hx0
    rw [twoCornerTetrahedra_one] at hx1
    erw [Affine.Simplex.closedInterior_map] at hx1
    rcases hx1 with ⟨y, hy, rfl⟩
    have hy0 : 0 ≤ y 0 := coord0_nonneg_of_mem_orthogonalCornerTetrahedron hy
    have hrx0 : 0 ≤ (reflectXZero y) 0 := coord0_nonneg_of_mem_orthogonalCornerTetrahedron hx0
    rw [reflectXZero_apply_zero] at hrx0
    change (reflectXZero y) 0 = 0
    rw [reflectXZero_apply_zero]
    linarith
  intro t₁ t₂ hne
  fin_cases t₁ <;> fin_cases t₂
  · exact (hne rfl).elim
  · exact h01
  · exact h01.symm
  · exact (hne rfl).elim

/-- Two-simplex mesh witness (`T = 2`, `n = 1`): `Q_T` has `2` interior nodes with conditioning `1`
and integrates all degree-`≤ 1` trivariate polynomials exactly, while its Carathéodory–Tchakaloff
compression `Q_{TC}` has `1 ≤ ν_TC ≤ 2` nodes and conditioning `1`. -/
theorem compositeTet_twoCornerTetrahedra_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ t : Fin 2, (twoCornerTetrahedra t).closedInterior
    let hsub : ∀ t, (twoCornerTetrahedra t).closedInterior ⊆ Ω :=
      fun t ↦ subset_iUnion (fun s ↦ (twoCornerTetrahedra s).closedInterior) t
    Fintype.card (Fin 2 × (Fin (stroudDegreeCount 1) × Fin (stroudDegreeCount 1) ×
        Fin (stroudDegreeCount 1))) = 2 ∧
      quadConditioning (compositeTetWeightsFin twoCornerTetrahedra 1) = 1 ∧
      (∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) 1,
        ∫ x in Ω, p x =
          ∑ j : Fin (2 * (stroudDegreeCount 1) ^ 3),
            compositeTetWeightsFin twoCornerTetrahedra 1 j *
              p (compositeTetNodesFin twoCornerTetrahedra hsub 1 j).1) ∧
      ∃ (ν_TC : ℕ) (Q_TC : Fin ν_TC → Ω) (w_TC : Fin ν_TC → ℝ),
        1 ≤ ν_TC ∧ ν_TC ≤ 2 ∧
        (∀ j, Q_TC j ∈ Set.range (compositeTetNodesFin twoCornerTetrahedra hsub 1)) ∧
        (∀ j, 0 < w_TC j) ∧ quadConditioning w_TC = 1 ∧
        ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) 1,
          ∫ x in Ω, p x = ∑ j : Fin ν_TC, w_TC j * p (Q_TC j).1 := by
  intro Ω hsub
  have hcomp := compositeTet_exact_deg (T := 2) (by decide) twoCornerTetrahedra
    aedisjoint_twoCornerTetrahedra
    (ae_eq_set.mpr ⟨by rw [sdiff_self, measure_empty], by rw [sdiff_self, measure_empty]⟩) hsub 1
  have hab : ∀ i : Fin 3, ![-1, (0 : ℝ), 0] i ≠ ![1, (1 : ℝ), 1] i := fun i ↦ by
    fin_cases i <;> norm_num
  obtain ⟨_, ν_TC, Q_TC, w_TC, _, _, _, h1_TC, _, hcard_TC, hQ_TC, hw_TC, hcond_TC, hex_TC⟩ :=
    exists_compressedTet_quadrature_of_iUnion (T := 2) (by decide) twoCornerTetrahedra
      aedisjoint_twoCornerTetrahedra ![-1, 0, 0] ![1, 1, 1] hab 1
  have hcard2 : Fintype.card (Fin 2 × (Fin (stroudDegreeCount 1) × Fin (stroudDegreeCount 1) ×
      Fin (stroudDegreeCount 1))) = 2 := by
    rw [hcomp.1]
    norm_num
  have hle2 : ν_TC ≤ 2 := by
    have h2 : 2 * ((1 + 2) / 2) ^ 3 = 2 := by norm_num
    omega
  exact ⟨hcard2, hcomp.2.2.2.2.1, hcomp.2.2.2.2.2.2,
    ν_TC, Q_TC, w_TC, h1_TC, hle2, hQ_TC, hw_TC, hcond_TC, fun p hp ↦ (hex_TC p hp).1⟩

/-- Joint non-vacuity instantiation of `tetrafreeQ_vs_tetMesh` on the genuine `T = 2` tetrahedral
mesh `twoCornerTetrahedra` for arbitrary polynomial degree `n : ℕ`. -/
theorem tetrafreeQ_vs_tetMesh_twoCornerTetrahedra_witness (n : ℕ) :
    let M := twoCornerTetrahedra
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ t : Fin 2, (M t).closedInterior
    let hsub : ∀ t, (M t).closedInterior ⊆ Ω :=
      fun t ↦ subset_iUnion (fun s ↦ (M s).closedInterior) t
    let X_T := compositeTetNodesFin M hsub n
    ∃ P : ℕ → Ω, DenseRange P ∧
      ∃ (ν_TC : ℕ) (Q_TC : Fin ν_TC → Ω) (w_TC : Fin ν_TC → ℝ)
        (K : ℕ) (ν_TF : ℕ) (Q_TF : Fin ν_TF → Ω) (w_TF : Fin ν_TF → ℝ),
        1 ≤ ν_TF ∧ ν_TF ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧
        (∀ j, Q_TF j ∈ P '' Set.Iio K) ∧ (∀ j, 0 < w_TF j) ∧ quadConditioning w_TF = 1 ∧
        1 ≤ ν_TC ∧ ν_TC ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧ ν_TC ≤ 2 * ((n + 2) / 2) ^ 3 ∧
        (∀ j, Q_TC j ∈ Set.range X_T) ∧ (∀ j, 0 < w_TC j) ∧ quadConditioning w_TC = 1 ∧
        ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
          ∫ x in Ω, p x = ∑ j : Fin ν_TF, w_TF j * p (Q_TF j).1 ∧
          ∫ x in Ω, p x = ∑ j : Fin ν_TC, w_TC j * p (Q_TC j).1 ∧
          ∫ x in Ω, p x =
            ∑ idx, compositeTetWeights M n idx * p (compositeTetNodes M hsub n idx).1 := by
  intro M Ω hsub X_T
  have hΩ_comp : IsCompact Ω := isCompact_iUnion_closedInterior M
  have hcomp_sp : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ_comp
  have hΩ_int : (interior Ω).Nonempty := nonempty_interior_of_tetMesh (by decide) M hsub
  have hΩ_ne : Nonempty Ω := ⟨⟨hΩ_int.some, interior_subset hΩ_int.some_mem⟩⟩
  obtain ⟨P, hP⟩ := TopologicalSpace.exists_dense_seq Ω
  have hab : ∀ i : Fin 3, ![-1, (0 : ℝ), 0] i ≠ ![1, (1 : ℝ), 1] i := fun i ↦ by
    fin_cases i <;> norm_num
  obtain ⟨ν_TC, Q_TC, w_TC, K, ν_TF, Q_TF, w_TF, h1_TC, hdim_TC, hcard_TC, hQ_TC, hw_TC,
      hcond_TC, h1_TF, hdim_TF, hQ_TF, hw_TF, hcond_TF, hag⟩ :=
    tetrafreeQ_vs_tetMesh (by decide : 0 < 2) M aedisjoint_twoCornerTetrahedra
      ![-1, 0, 0] ![1, 1, 1] hab n hP
  refine ⟨P, hP, ν_TC, Q_TC, w_TC, K, ν_TF, Q_TF, w_TF, h1_TF, hdim_TF, hQ_TF, hw_TF, hcond_TF,
    h1_TC, hdim_TC, hcard_TC, hQ_TC, hw_TC, hcond_TC, fun p hp ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hag p hp
  exact ⟨(h1.trans (h2.trans h3)).symm, (h2.trans h3).symm, h3.symm⟩

end TwoCornerTetrahedraWitnesses

/-! ### 4. Genuine `r = 2` Non-Convex L-Shaped Polyhedral Union Witness -/

section LShapedUnionWitness

private lemma unitCubeNormal_inl_eq (k : Fin 3) :
    TauCeti.unitCubeNormal 3 (Sum.inl k) = EuclideanSpace.single k 1 := rfl

private lemma unitCubeNormal_inr_eq (k : Fin 3) :
    TauCeti.unitCubeNormal 3 (Sum.inr k) = -EuclideanSpace.single k 1 := rfl

private def rectBoxThreshold (L U : Fin 3 → ℝ) : Fin 3 ⊕ Fin 3 → ℝ :=
  Sum.elim U (-L)

@[simp]
private lemma rectBoxThreshold_inl (L U : Fin 3 → ℝ) (k : Fin 3) :
    rectBoxThreshold L U (Sum.inl k) = U k := rfl

@[simp]
private lemma rectBoxThreshold_inr (L U : Fin 3 → ℝ) (k : Fin 3) :
    rectBoxThreshold L U (Sum.inr k) = -L k := rfl

private lemma openPolyhedron_rectBox (L U : Fin 3 → ℝ) :
    openPolyhedron (TauCeti.unitCubeNormal 3) (rectBoxThreshold L U) =
      {x : EuclideanSpace ℝ (Fin 3) | ∀ k, L k < x k ∧ x k < U k} := by
  ext x
  simp only [mem_openPolyhedron_iff, Sum.forall, unitCubeNormal_inl_eq, unitCubeNormal_inr_eq,
    rectBoxThreshold_inl, rectBoxThreshold_inr, EuclideanSpace.inner_single_right,
    inner_neg_right, one_mul, neg_lt_neg_iff, mem_ofPred_eq]
  exact ⟨fun ⟨hU, hL⟩ k ↦ ⟨hL k, hU k⟩, fun h ↦ ⟨fun k ↦ (h k).2, fun k ↦ (h k).1⟩⟩

private lemma closedPolyhedron_rectBox (L U : Fin 3 → ℝ) :
    closedPolyhedron (TauCeti.unitCubeNormal 3) (rectBoxThreshold L U) =
      {x : EuclideanSpace ℝ (Fin 3) | ∀ k, L k ≤ x k ∧ x k ≤ U k} := by
  ext x
  simp only [mem_closedPolyhedron_iff, Sum.forall, unitCubeNormal_inl_eq, unitCubeNormal_inr_eq,
    rectBoxThreshold_inl, rectBoxThreshold_inr, EuclideanSpace.inner_single_right,
    inner_neg_right, one_mul, neg_le_neg_iff, mem_ofPred_eq]
  exact ⟨fun ⟨hU, hL⟩ k ↦ ⟨hL k, hU k⟩, fun h ↦ ⟨fun k ↦ (h k).2, fun k ↦ (h k).1⟩⟩

private lemma nonempty_openPolyhedron_rectBox {L U : Fin 3 → ℝ} (hLU : ∀ k, L k < U k) :
    (openPolyhedron (TauCeti.unitCubeNormal 3) (rectBoxThreshold L U)).Nonempty := by
  rw [openPolyhedron_rectBox]
  refine ⟨WithLp.toLp 2 fun k ↦ (L k + U k) / 2, fun k ↦ ?_⟩
  have hk := hLU k
  exact ⟨by simp; linarith, by simp; linarith⟩

private lemma isBounded_openPolyhedron_rectBox (L U : Fin 3 → ℝ) :
    IsBounded (openPolyhedron (TauCeti.unitCubeNormal 3) (rectBoxThreshold L U)) := by
  rw [openPolyhedron_rectBox]
  let B : ℝ := ∑ k : Fin 3, (|L k| + |U k|)
  refine isBounded_iff_forall_norm_le.2 ⟨Real.sqrt 3 * B, fun x hx ↦ ?_⟩
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hle : ∀ k : Fin 3, ‖x k‖ ≤ B := fun k ↦ by
    have hxk := hx k
    have hk_le : |L k| + |U k| ≤ B := Finset.single_le_sum
      (f := fun m : Fin 3 ↦ |L m| + |U m|)
      (fun m _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k)
    rw [Real.norm_eq_abs, abs_le]
    have hl : -(|L k| + |U k|) ≤ L k := by linarith [neg_abs_le (L k), abs_nonneg (U k)]
    have hu : U k ≤ |L k| + |U k| := by linarith [le_abs_self (U k), abs_nonneg (L k)]
    exact ⟨by linarith, by linarith⟩
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ k : Fin 3, ‖x k‖ ^ 2 ≤ 3 * B ^ 2 := by
    calc ∑ k : Fin 3, ‖x k‖ ^ 2
        ≤ ∑ _k : Fin 3, B ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hle k) 2
      _ = 3 * B ^ 2 := by simp
  calc Real.sqrt (∑ k : Fin 3, ‖x k‖ ^ 2)
      ≤ Real.sqrt (3 * B ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 3 * B := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hB_nn]

private def rectBoxFacetEmbed (L U : Fin 3 → ℝ) (i : Fin 3 ⊕ Fin 3) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let k : Fin 3 := Sum.elim id id i
  let val : ℝ := Sum.elim U L i
  { toFun := fun y ↦ WithLp.toLp 2 (@Fin.insertNth 2 (fun _ ↦ ℝ) k val y.ofLp)
    linear :=
      { toFun := fun v ↦ WithLp.toLp 2 (@Fin.insertNth 2 (fun _ ↦ ℝ) k 0 v.ofLp)
        map_add' := fun u v ↦ by
          ext m
          refine @Fin.succAboveCases 2 (fun m ↦
            (@Fin.insertNth 2 (fun _ ↦ ℝ) k 0 (u.ofLp + v.ofLp)) m =
            (@Fin.insertNth 2 (fun _ ↦ ℝ) k 0 u.ofLp) m +
            (@Fin.insertNth 2 (fun _ ↦ ℝ) k 0 v.ofLp) m) k (by simp) (fun _ ↦ by simp) m
        map_smul' := fun c v ↦ by
          ext m
          refine @Fin.succAboveCases 2 (fun m ↦
            (@Fin.insertNth 2 (fun _ ↦ ℝ) k 0 (c • v.ofLp)) m =
            c * (@Fin.insertNth 2 (fun _ ↦ ℝ) k 0 v.ofLp) m) k (by simp) (fun _ ↦ by simp) m }
    map_vadd' := fun y v ↦ by
      ext m
      refine @Fin.succAboveCases 2 (fun m ↦
        (@Fin.insertNth 2 (fun _ ↦ ℝ) k val ((v +ᵥ y).ofLp)) m =
        (@Fin.insertNth 2 (fun _ ↦ ℝ) k 0 v.ofLp) m +
        (@Fin.insertNth 2 (fun _ ↦ ℝ) k val y.ofLp) m) k (by simp) (fun _ ↦ by simp) m }

private lemma rectBoxFacetEmbed_apply (L U : Fin 3 → ℝ) (i : Fin 3 ⊕ Fin 3)
    (y : EuclideanSpace ℝ (Fin 2)) :
    rectBoxFacetEmbed L U i y =
      WithLp.toLp 2 (@Fin.insertNth 2 (fun _ ↦ ℝ) (Sum.elim id id i) (Sum.elim U L i) y.ofLp) :=
  rfl

private lemma norm_rectBoxFacetEmbed_linear (L U : Fin 3 → ℝ) (i : Fin 3 ⊕ Fin 3)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖(rectBoxFacetEmbed L U i).linear v‖ = ‖v‖ := by
  let k : Fin 3 := Sum.elim id id i
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ k]
  simp [rectBoxFacetEmbed, k]

private lemma inner_rectBoxFacetEmbed_normal (L U : Fin 3 → ℝ) (i : Fin 3 ⊕ Fin 3)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ⟪rectBoxFacetEmbed L U i y, TauCeti.unitCubeNormal 3 i⟫ = rectBoxThreshold L U i := by
  cases i <;> simp [rectBoxFacetEmbed_apply, unitCubeNormal_inl_eq, unitCubeNormal_inr_eq,
    EuclideanSpace.inner_single_right]

private lemma inner_rectBoxFacetEmbed_linear_normal (L U : Fin 3 → ℝ) (i : Fin 3 ⊕ Fin 3)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪(rectBoxFacetEmbed L U i).linear v, TauCeti.unitCubeNormal 3 i⟫ = 0 := by
  cases i <;> simp [rectBoxFacetEmbed, unitCubeNormal_inl_eq, unitCubeNormal_inr_eq,
    EuclideanSpace.inner_single_right]

private def rectBoxFacetProj (L U : Fin 3 → ℝ) (i : Fin 3 ⊕ Fin 3) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let Φ := faceRototranslation (TauCeti.norm_unitCubeNormal 3 i) (rectBoxThreshold L U i)
  { toFun := fun y ↦ !₂[(Φ (rectBoxFacetEmbed L U i y)) 0, (Φ (rectBoxFacetEmbed L U i y)) 1]
    linear :=
      { toFun := fun v ↦
          !₂[(Φ.linear ((rectBoxFacetEmbed L U i).linear v)) 0,
             (Φ.linear ((rectBoxFacetEmbed L U i).linear v)) 1]
        map_add' := fun u v ↦ by ext j; fin_cases j <;> simp [map_add]
        map_smul' := fun c v ↦ by ext j; fin_cases j <;> simp [map_smul] }
    map_vadd' := fun y v ↦ by
      ext j
      fin_cases j
      · change (Φ (rectBoxFacetEmbed L U i (v +ᵥ y))) 0 =
          (Φ.linear ((rectBoxFacetEmbed L U i).linear v)) 0 + (Φ (rectBoxFacetEmbed L U i y)) 0
        rw [(rectBoxFacetEmbed L U i).map_vadd, Φ.map_vadd]
        simp [vadd_eq_add]
      · change (Φ (rectBoxFacetEmbed L U i (v +ᵥ y))) 1 =
          (Φ.linear ((rectBoxFacetEmbed L U i).linear v)) 1 + (Φ (rectBoxFacetEmbed L U i y)) 1
        rw [(rectBoxFacetEmbed L U i).map_vadd, Φ.map_vadd]
        simp [vadd_eq_add] }

private lemma rectBoxFacetProj_linear_isometry (L U : Fin 3 → ℝ) (i : Fin 3 ⊕ Fin 3)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖(rectBoxFacetProj L U i).linear v‖ = ‖v‖ := by
  let Φ := faceRototranslation (TauCeti.norm_unitCubeNormal 3 i) (rectBoxThreshold L U i)
  let w := Φ.linear ((rectBoxFacetEmbed L U i).linear v)
  have hw2 : w 2 = 0 := by
    have hrep : w = (faceOrthonormalBasis (TauCeti.norm_unitCubeNormal 3 i)).repr
        ((rectBoxFacetEmbed L U i).linear v) := rfl
    rw [hrep, OrthonormalBasis.repr_apply_apply, faceOrthonormalBasis_two, real_inner_comm]
    exact inner_rectBoxFacetEmbed_linear_normal L U i v
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hnorm_w : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
    change ‖Φ.linearIsometryEquiv ((rectBoxFacetEmbed L U i).linear v)‖ ^ 2 = ‖v‖ ^ 2
    rw [Φ.linearIsometryEquiv.norm_map, norm_rectBoxFacetEmbed_linear]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hw2] at hnorm_w
  simpa [rectBoxFacetProj, w] using hnorm_w

private lemma det_rectBoxFacetProj_ne_zero (L U : Fin 3 → ℝ) (i : Fin 3 ⊕ Fin 3) :
    LinearMap.det (rectBoxFacetProj L U i).linear ≠ 0 := by
  have hinj : Function.Injective (rectBoxFacetProj L U i).linear := fun u v h ↦
    sub_eq_zero.mp <| norm_eq_zero.mp <| by
      rw [← rectBoxFacetProj_linear_isometry L U i, map_sub, h, sub_self, norm_zero]
  let e := LinearEquiv.ofInjectiveEndo (rectBoxFacetProj L U i).linear hinj
  have hmul : LinearMap.det e.toLinearMap * LinearMap.det e.symm.toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    have hid : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ e.apply_symm_apply v
    rw [hid, LinearMap.det_id]
  intro h0
  have h0' : LinearMap.det e.toLinearMap = 0 := h0
  rw [h0', zero_mul] at hmul
  exact zero_ne_one hmul

private def rectSwapAffine : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun y := !₂[y 1, y 0]
  linear :=
    { toFun v := !₂[v 1, v 0]
      map_add' u v := by ext j; fin_cases j <;> simp
      map_smul' c v := by ext j; fin_cases j <;> simp }
  map_vadd' y v := by ext j; fin_cases j <;> simp

@[simp]
private lemma rectSwapAffine_apply (y : EuclideanSpace ℝ (Fin 2)) :
    rectSwapAffine y = !₂[y 1, y 0] := rfl

private lemma det_rectSwapAffine_eq_neg_one : LinearMap.det rectSwapAffine.linear = -1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b rectSwapAffine.linear,
    show LinearMap.toMatrix b b rectSwapAffine.linear = !![0, 1; 1, 0] by
      ext i j
      simp only [LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
        EuclideanSpace.basisFun_apply]
      fin_cases i <;> fin_cases j <;> simp [rectSwapAffine],
    Matrix.det_fin_two]
  norm_num

private def rectScaleAffine (L U : Fin 3 → ℝ) (k : Fin 3) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let a₀ := L (k.succAbove 0)
  let b₀ := U (k.succAbove 0)
  let a₁ := L (k.succAbove 1)
  let b₁ := U (k.succAbove 1)
  { toFun := fun y ↦ !₂[a₀ + (b₀ - a₀) * y 0, a₁ + (b₁ - a₁) * y 1]
    linear :=
      { toFun := fun v ↦ !₂[(b₀ - a₀) * v 0, (b₁ - a₁) * v 1]
        map_add' := fun u v ↦ by ext j; fin_cases j <;> simp <;> ring
        map_smul' := fun c v ↦ by ext j; fin_cases j <;> simp <;> ring }
    map_vadd' := fun y v ↦ by ext j; fin_cases j <;> simp <;> ring }

private lemma det_rectScaleAffine_pos {L U : Fin 3 → ℝ} (hLU : ∀ m, L m < U m) (k : Fin 3) :
    0 < LinearMap.det (rectScaleAffine L U k).linear := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b (rectScaleAffine L U k).linear,
    show LinearMap.toMatrix b b (rectScaleAffine L U k).linear =
      !![U (k.succAbove 0) - L (k.succAbove 0), 0;
        0, U (k.succAbove 1) - L (k.succAbove 1)] by
      ext i j
      simp only [LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
        EuclideanSpace.basisFun_apply]
      fin_cases i <;> fin_cases j <;> simp [rectScaleAffine],
    Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have h0 : 0 < U (k.succAbove 0) - L (k.succAbove 0) := sub_pos.mpr (hLU _)
  have h1 : 0 < U (k.succAbove 1) - L (k.succAbove 1) := sub_pos.mpr (hLU _)
  nlinarith

private def rectBoxAffine (L U : Fin 3 → ℝ) (i : Fin 3 ⊕ Fin 3) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let k : Fin 3 := Sum.elim id id i
  let base := (rectBoxFacetProj L U i).comp (rectScaleAffine L U k)
  if 0 < LinearMap.det (rectBoxFacetProj L U i).linear then base
  else base.comp rectSwapAffine

private lemma det_rectBoxAffine_pos {L U : Fin 3 → ℝ} (hLU : ∀ m, L m < U m)
    (i : Fin 3 ⊕ Fin 3) :
    0 < LinearMap.det (rectBoxAffine L U i).linear := by
  let k : Fin 3 := Sum.elim id id i
  have hscale := det_rectScaleAffine_pos hLU k
  rw [rectBoxAffine]
  split_ifs with h
  · change 0 < LinearMap.det ((rectBoxFacetProj L U i).linear.comp
      (rectScaleAffine L U k).linear)
    rw [LinearMap.det_comp]
    exact mul_pos h hscale
  · have hneg : LinearMap.det (rectBoxFacetProj L U i).linear < 0 :=
      lt_of_le_of_ne (not_lt.mp h) (det_rectBoxFacetProj_ne_zero L U i)
    change 0 < LinearMap.det (((rectBoxFacetProj L U i).linear.comp
      (rectScaleAffine L U k).linear).comp rectSwapAffine.linear)
    rw [LinearMap.det_comp, LinearMap.det_comp, det_rectSwapAffine_eq_neg_one]
    nlinarith

private def rectBoxFacePoly (L U : Fin 3 → ℝ) (i : Fin 3 ⊕ Fin 3) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  Polygon.unitSquarePolygon.map (rectBoxAffine L U i)

private lemma isStrictlyPosConvex_rectBoxFacePoly {L U : Fin 3 → ℝ} (hLU : ∀ m, L m < U m)
    (i : Fin 3 ⊕ Fin 3) :
    (rectBoxFacePoly L U i).IsStrictlyPosConvex stdPlaneOrientation :=
  Polygon.isStrictlyPosConvex_unitSquarePolygon.isStrictlyPosConvex_map_affineMap
    (det_rectBoxAffine_pos hLU i)

private lemma isSimple_rectBoxFacePoly {L U : Fin 3 → ℝ} (hLU : ∀ m, L m < U m)
    (i : Fin 3 ⊕ Fin 3) :
    (rectBoxFacePoly L U i).IsSimple ℝ :=
  (isStrictlyPosConvex_rectBoxFacePoly hLU i).isSimple

private lemma unitSquarePolygon_hull_eq' :
    Polygon.unitSquarePolygon.hull ℝ =
      {y : EuclideanSpace ℝ (Fin 2) | ∀ j : Fin 2, 0 ≤ y j ∧ y j ≤ 1} := by
  refine Subset.antisymm ?_ ?_
  · rw [Polygon.hull_def]
    refine convexHull_min ?_ (fun x hx y hy a b ha hb hab j ↦ ?_)
    · intro x hx j
      rw [Polygon.mem_vertexSet_iff] at hx
      rcases hx with ⟨k, rfl⟩
      have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
        rcases k with ⟨_ | _ | _ | _ | k, hk⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · omega
      have hj : j = 0 ∨ j = 1 := by
        rcases j with ⟨_ | _ | j, hj⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · omega
      have hcoord : ∀ v : EuclideanSpace ℝ (Fin 2),
          v = !₂[0, 0] ∨ v = !₂[1, 0] ∨ v = !₂[1, 1] ∨ v = !₂[0, 1] →
          0 ≤ v j ∧ v j ≤ 1 := by
        rintro v (rfl | rfl | rfl | rfl) <;>
          rcases hj with rfl | rfl <;> simp
      refine hcoord _ ?_
      rcases hk with rfl | rfl | rfl | rfl
      · exact Or.inl Polygon.unitSquarePolygon_zero
      · exact Or.inr (Or.inl Polygon.unitSquarePolygon_one)
      · exact Or.inr (Or.inr (Or.inl Polygon.unitSquarePolygon_two))
      · exact Or.inr (Or.inr (Or.inr Polygon.unitSquarePolygon_three))
    · simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      constructor <;> nlinarith [(hx j).1, (hx j).2, (hy j).1, (hy j).2]
  · intro y hy
    rw [Polygon.hull_def, Polygon.vertexSet_def]
    let w : Fin 4 → ℝ := fun k ↦ match k with
      | 0 => (1 - y 0) * (1 - y 1)
      | 1 => y 0 * (1 - y 1)
      | 2 => y 0 * y 1
      | 3 => (1 - y 0) * y 1
    have hw_sum : ∑ k : Fin 4, w k = 1 := by
      rw [Fin.sum_univ_four]
      dsimp [w]
      ring
    have hy0 := hy 0
    have hy1 := hy 1
    have hw_nn : ∀ k ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w k := fun k _ ↦ by
      fin_cases k <;> dsimp [w] <;> nlinarith
    have hcomb : Finset.univ.affineCombination ℝ
        (fun k : Fin 4 ↦ Polygon.unitSquarePolygon k) w = y := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_four]
      dsimp [w]
      rw [Polygon.unitSquarePolygon_zero, Polygon.unitSquarePolygon_one,
        Polygon.unitSquarePolygon_two, Polygon.unitSquarePolygon_three]
      ext j
      have hj : j = 0 ∨ j = 1 := by
        rcases j with ⟨_ | _ | j, hj⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · omega
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases hj with rfl | rfl
      · simp only [Matrix.cons_val_zero]; ring
      · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    rw [← hcomb]
    exact affineCombination_mem_convexHull hw_nn hw_sum

private lemma polyhedronFacet_rectBox_ae_eq {L U : Fin 3 → ℝ} (hLU : ∀ m, L m < U m)
    (i : Fin 3 ⊕ Fin 3) :
    polyhedronFacet (TauCeti.unitCubeNormal 3) (rectBoxThreshold L U) i =ᵐ[μHE[2]]
      (faceRototranslation (TauCeti.norm_unitCubeNormal 3 i) (rectBoxThreshold L U i)).symm ''
        (planeEmbed3 '' (rectBoxFacePoly L U i).enclosedRegion) := by
  let k : Fin 3 := Sum.elim id id i
  let val : ℝ := Sum.elim U L i
  let Φ := faceRototranslation (TauCeti.norm_unitCubeNormal 3 i) (rectBoxThreshold L U i)
  have henc : (rectBoxFacePoly L U i).enclosedRegion =
      rectBoxAffine L U i '' Polygon.unitSquarePolygon.hull ℝ := by
    rw [(isStrictlyPosConvex_rectBoxFacePoly hLU i).enclosedRegion_eq_hull, rectBoxFacePoly,
      Polygon.hull_map]
  have hswap : rectSwapAffine '' Polygon.unitSquarePolygon.hull ℝ =
      Polygon.unitSquarePolygon.hull ℝ := by
    rw [unitSquarePolygon_hull_eq']
    ext y
    refine ⟨?_, fun hy ↦ ⟨!₂[y 1, y 0], fun j ↦ by fin_cases j <;> simp [hy 0, hy 1], ?_⟩⟩
    · rintro ⟨z, hz, rfl⟩ j
      fin_cases j <;> simp [hz 0, hz 1]
    · ext j; fin_cases j <;> simp
  have hscale : rectScaleAffine L U k '' Polygon.unitSquarePolygon.hull ℝ =
      {y : EuclideanSpace ℝ (Fin 2) |
        ∀ j : Fin 2, L (k.succAbove j) ≤ y j ∧ y j ≤ U (k.succAbove j)} := by
    rw [unitSquarePolygon_hull_eq']
    let a₀ := L (k.succAbove 0)
    let b₀ := U (k.succAbove 0)
    let a₁ := L (k.succAbove 1)
    let b₁ := U (k.succAbove 1)
    have h0 : a₀ < b₀ := hLU _
    have h1 : a₁ < b₁ := hLU _
    ext y
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨z, hz, rfl⟩ j
      have hz0 := hz 0
      have hz1 := hz 1
      fin_cases j <;> dsimp [rectScaleAffine] <;> constructor <;> nlinarith
    · let z : EuclideanSpace ℝ (Fin 2) := !₂[(y 0 - a₀) / (b₀ - a₀), (y 1 - a₁) / (b₁ - a₁)]
      have hy0 := hy 0
      have hy1 := hy 1
      have hz_mem : ∀ j : Fin 2, 0 ≤ z j ∧ z j ≤ 1 := fun j ↦ by
        fin_cases j <;> dsimp [z]
        · exact ⟨div_nonneg (sub_nonneg.mpr hy0.1) (sub_pos.mpr h0).le,
            (div_le_one (sub_pos.mpr h0)).mpr (by linarith [hy0.2])⟩
        · exact ⟨div_nonneg (sub_nonneg.mpr hy1.1) (sub_pos.mpr h1).le,
            (div_le_one (sub_pos.mpr h1)).mpr (by linarith [hy1.2])⟩
      refine ⟨z, hz_mem, ?_⟩
      ext j
      fin_cases j <;> dsimp [rectScaleAffine, z]
      · rw [mul_div_cancel₀ _ (sub_pos.mpr h0).ne']; ring
      · rw [mul_div_cancel₀ _ (sub_pos.mpr h1).ne']; ring
  have hori : rectBoxAffine L U i '' Polygon.unitSquarePolygon.hull ℝ =
      rectBoxFacetProj L U i '' {y : EuclideanSpace ℝ (Fin 2) |
        ∀ j : Fin 2, L (k.succAbove j) ≤ y j ∧ y j ≤ U (k.succAbove j)} := by
    rw [rectBoxAffine]
    split_ifs
    · rw [AffineMap.coe_comp, Set.image_comp, hscale]
    · rw [AffineMap.coe_comp, AffineMap.coe_comp, Set.image_comp, Set.image_comp,
        hswap, hscale]
  have hproj_lift : ∀ y : EuclideanSpace ℝ (Fin 2),
      Φ.symm (planeEmbed3 (rectBoxFacetProj L U i y)) = rectBoxFacetEmbed L U i y := fun y ↦ by
    have h2 : Φ (rectBoxFacetEmbed L U i y) 2 = 0 := by
      change faceRototranslation (TauCeti.norm_unitCubeNormal 3 i) (rectBoxThreshold L U i)
        (rectBoxFacetEmbed L U i y) 2 = 0
      rw [faceRototranslation_apply_two, inner_rectBoxFacetEmbed_normal, sub_self]
    have hpe : planeEmbed3 (rectBoxFacetProj L U i y) = Φ (rectBoxFacetEmbed L U i y) := by
      ext j
      fin_cases j
      · simp [rectBoxFacetProj, Φ]
      · simp [rectBoxFacetProj, Φ]
      · simpa using h2.symm
    rw [hpe, Φ.symm_apply_apply]
  have hrhs_eq : Φ.symm '' (planeEmbed3 '' (rectBoxFacePoly L U i).enclosedRegion) =
      rectBoxFacetEmbed L U i '' {y : EuclideanSpace ℝ (Fin 2) |
        ∀ j : Fin 2, L (k.succAbove j) ≤ y j ∧ y j ≤ U (k.succAbove j)} := by
    rw [henc, hori]
    ext x
    simp only [Set.mem_image]
    exact ⟨by rintro ⟨z, ⟨w, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩; exact ⟨y, hy, (hproj_lift y).symm⟩,
      by rintro ⟨y, hy, rfl⟩; exact ⟨planeEmbed3 (rectBoxFacetProj L U i y),
        ⟨rectBoxFacetProj L U i y, ⟨y, hy, rfl⟩, rfl⟩, hproj_lift y⟩⟩
  have hset_eq : polyhedronFacet (TauCeti.unitCubeNormal 3) (rectBoxThreshold L U) i =
      Φ.symm '' (planeEmbed3 '' (rectBoxFacePoly L U i).enclosedRegion) := by
    rw [hrhs_eq, polyhedronFacet_eq_closedPolyhedron_inter (nonempty_openPolyhedron_rectBox hLU),
      closedPolyhedron_rectBox]
    have hval : L k ≤ val ∧ val ≤ U k := by cases i <;> simp [k, val, (hLU _).le]
    ext x
    constructor
    · rintro ⟨hxLU, hxi⟩
      have hxk : x k = val := by
        cases i with
        | inl m =>
          simp only [mem_polyhedronHyperplane_iff, unitCubeNormal_inl_eq, rectBoxThreshold_inl,
            EuclideanSpace.inner_single_right, one_mul] at hxi
          exact hxi
        | inr m =>
          simp only [mem_polyhedronHyperplane_iff, unitCubeNormal_inr_eq, rectBoxThreshold_inr,
            inner_neg_right, EuclideanSpace.inner_single_right, one_mul, neg_inj] at hxi
          exact hxi
      refine ⟨WithLp.toLp 2 (k.removeNth x.ofLp), fun j ↦ hxLU (k.succAbove j), ?_⟩
      ext m
      change (@Fin.insertNth 2 (fun _ ↦ ℝ) k val (k.removeNth x.ofLp)) m = x m
      simp only [Fin.insertNth_removeNth, Function.update_apply]
      split_ifs with hmk
      · subst hmk; exact hxk.symm
      · rfl
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun m ↦ ?_, ?_⟩
      · refine @Fin.succAboveCases 2 (fun m ↦ L m ≤ (rectBoxFacetEmbed L U i y) m ∧
            (rectBoxFacetEmbed L U i y) m ≤ U m) k ?_ (fun j ↦ ?_) m
        · simpa [rectBoxFacetEmbed_apply, k, val] using hval
        · simpa [rectBoxFacetEmbed_apply, k] using hy j
      · rw [mem_polyhedronHyperplane_iff]
        exact inner_rectBoxFacetEmbed_normal L U i y
  rw [hset_eq]

/-- **Genuine `r = 2` non-convex L-shaped polyhedral union witness**: instantiates
`tetrafreeQ_iUnion_convexPolyhedron` on `Ω = P₀ ∪ P₁` where `P₀ = [0, 1] × [0, 2] × [0, 1]` and
`P₁ = [1, 2] × [0, 1] × [0, 1]`, proving non-convexity of `Ω`, nontrivial `AEDisjoint volume P₀ P₁`
across `{x | x 0 = 1}`, and all polygonal facet representations, returning a degree-`n` positive
interior quadrature rule with optimal conditioning `1`. -/
theorem lShapedUnion_tetrafreeQ_witness (n : ℕ) :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) :=
      {x | (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 2) ∧ (0 ≤ x 2 ∧ x 2 ≤ 1)} ∪
        {x | (1 ≤ x 0 ∧ x 0 ≤ 2) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1) ∧ (0 ≤ x 2 ∧ x 2 ≤ 1)}
    ¬ Convex ℝ Ω ∧
    ∃ (ν : ℕ) (Q : Fin ν → EuclideanSpace ℝ (Fin 3)) (w : Fin ν → ℝ),
      1 ≤ ν ∧ ν ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧
      (∀ j, Q j ∈ Ω) ∧ (∀ j, 0 < w j) ∧ quadConditioning w = 1 ∧
      ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
        ∫ x in Ω, p x = quadEval Q w p := by
  intro Ω
  let L : Fin 2 → (Fin 3 → ℝ) := ![![(0 : ℝ), 0, 0], ![(1 : ℝ), 0, 0]]
  let U : Fin 2 → (Fin 3 → ℝ) := ![![(1 : ℝ), 2, 1], ![(2 : ℝ), 1, 1]]
  have hLU : ∀ t k, L t k < U t k := fun t k ↦ by
    fin_cases t <;> fin_cases k <;> norm_num [L, U]
  let cf : Fin 2 → (Fin 3 ⊕ Fin 3 → ℝ) := fun t ↦ rectBoxThreshold (L t) (U t)
  have hΩ_eq : Ω = ⋃ t : Fin 2, closedPolyhedron (TauCeti.unitCubeNormal 3) (cf t) := by
    ext x
    simp only [Ω, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, Fin.exists_fin_two,
      cf, closedPolyhedron_rectBox]
    constructor
    · rintro (h | h)
      · left; intro k; fin_cases k <;> simp [L, U, h]
      · right; intro k; fin_cases k <;> simp [L, U, h]
    · rintro (h | h)
      · left
        exact ⟨by simpa [L, U] using h 0, by simpa [L, U] using h 1,
          by simpa [L, U] using h 2⟩
      · right
        exact ⟨by simpa [L, U] using h 0, by simpa [L, U] using h 1,
          by simpa [L, U] using h 2⟩
  have hnot_conv : ¬ Convex ℝ Ω := by
    intro hconv
    let p₀ : EuclideanSpace ℝ (Fin 3) := !₂[1 / 2, 2, 1 / 2]
    let p₁ : EuclideanSpace ℝ (Fin 3) := !₂[2, 1 / 2, 1 / 2]
    have hp₀ : p₀ ∈ Ω := Or.inl (by simp [p₀]; norm_num)
    have hp₁ : p₁ ∈ Ω := Or.inr (by simp [p₁]; norm_num)
    have hmid := hconv hp₀ hp₁ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    rcases hmid with hmid0 | hmid1
    · have hle : (1 / 2 : ℝ) * (1 / 2) + (1 / 2) * 2 ≤ 1 := by
        simpa [p₀, p₁] using hmid0.1.2
      norm_num at hle
    · have hle : (1 / 2 : ℝ) * 2 + (1 / 2) * (1 / 2) ≤ 1 := by
        simpa [p₀, p₁] using hmid1.2.1.2
      norm_num at hle
  have hdisj : Pairwise (Function.onFun (AEDisjoint volume)
      fun t : Fin 2 ↦ closedPolyhedron (TauCeti.unitCubeNormal 3) (cf t)) := by
    have h01 : AEDisjoint volume
        (closedPolyhedron (TauCeti.unitCubeNormal 3) (cf 0))
        (closedPolyhedron (TauCeti.unitCubeNormal 3) (cf 1)) := by
      refine measure_mono_null (fun x hx ↦ ?_) (volume_setOf_coord0_eq 1)
      rcases hx with ⟨hx0, hx1⟩
      dsimp only [cf] at hx0 hx1
      rw [closedPolyhedron_rectBox] at hx0 hx1
      have hle : x 0 ≤ 1 := by simpa [U] using (hx0 0).2
      have hge : 1 ≤ x 0 := by simpa [L] using (hx1 0).1
      change x 0 = 1
      linarith
    intro t₁ t₂ hne
    fin_cases t₁ <;> fin_cases t₂
    · exact (hne rfl).elim
    · exact h01
    · exact h01.symm
    · exact (hne rfl).elim
  have hν0 : ∀ (_ : Fin 2) (i : Fin 3 ⊕ Fin 3), TauCeti.unitCubeNormal 3 i ≠ 0 := fun _ i ↦
    norm_ne_zero_iff.mp (by rw [TauCeti.norm_unitCubeNormal]; exact one_ne_zero)
  have hbdd : ∀ t : Fin 2, IsBounded (openPolyhedron (TauCeti.unitCubeNormal 3) (cf t)) :=
    fun t ↦ isBounded_openPolyhedron_rectBox (L t) (U t)
  have hne : ∀ t : Fin 2, (openPolyhedron (TauCeti.unitCubeNormal 3) (cf t)).Nonempty :=
    fun t ↦ nonempty_openPolyhedron_rectBox (hLU t)
  obtain ⟨hcomp, hint, _⟩ :=
    iUnionPolyhedron_regular (by decide : 0 < 2) (ν := fun _ ↦ TauCeti.unitCubeNormal 3)
      hν0 cf hbdd hne
  have hcomp_sp : CompactSpace ↥(⋃ t : Fin 2, closedPolyhedron (TauCeti.unitCubeNormal 3) (cf t)) :=
    isCompact_iff_compactSpace.mp hcomp
  have hne_sp : Nonempty ↥(⋃ t : Fin 2, closedPolyhedron (TauCeti.unitCubeNormal 3) (cf t)) :=
    ⟨⟨hint.some, interior_subset hint.some_mem⟩⟩
  obtain ⟨P, hP⟩ := TopologicalSpace.exists_dense_seq
    ↥(⋃ t : Fin 2, closedPolyhedron (TauCeti.unitCubeNormal 3) (cf t))
  have hab : ∀ i : Fin 3, ![0, (0 : ℝ), 0] i ≠ ![2, (2 : ℝ), 1] i := fun i ↦ by
    fin_cases i <;> norm_num
  obtain ⟨_, _, _, _, _, _, ν, Q, w, _, _, _, _, _, _, _, _, h1_le, hle_dim, _, hw_pos,
      hcond, hexact⟩ :=
    tetrafreeQ_iUnion_convexPolyhedron (by decide : 0 < 2)
      (νf := fun _ ↦ TauCeti.unitCubeNormal 3)
      (fun _ i ↦ TauCeti.norm_unitCubeNormal 3 i) (fun _ ↦ TauCeti.pairwise_ne_unitCubeNormal 3)
      cf hbdd hne hdisj (fun t i ↦ rectBoxFacePoly (L t) (U t) i)
      (fun t i ↦ isSimple_rectBoxFacePoly (hLU t) i)
      (fun t i ↦ polyhedronFacet_rectBox_ae_eq (hLU t) i)
      ![0, 0, 0] ![2, 2, 1] hab n hP
  refine ⟨hnot_conv, ν, fun j ↦ (Q j).1, w, h1_le, hle_dim, fun j ↦ hΩ_eq.symm ▸ (Q j).2,
    hw_pos, hcond, fun p hp ↦ ?_⟩
  rw [hΩ_eq, quadEval_apply]
  exact (hexact p hp).symm

end LShapedUnionWitness

end

end Papers.arxiv_2211_16620

end
