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
public import PaperLib.Geometry.Polygon.SignedArea
public import Papers.arxiv_2211_16620.ChebyshevMoments
public import Papers.arxiv_2211_16620.Errata
public import Papers.arxiv_2211_16620.FaceQuadrature
public import Papers.arxiv_2211_16620.TetraFreeQ

import PaperLib.Geometry.Polygon.Convex.FanDissection
import PaperLib.Geometry.Polygon.OrientedArea
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Bounding Boxes, Section 3 Error & Convergence, and 3D Non-Vacuity Witnesses

Formalizes Section 2.1 bounding-box Chebyshev moment bounds, Remark 2.1 orientation normalization,
and minimal-bounding-box `TetraFreeQ` specializations, together with Section 3 analytical
definitions, regularity hierarchy, polynomial approximation bounds, Stone--Weierstrass convergence,
and Table 2 dimensions of *TetraFreeQ* (`polyhedra_APNUM.tex`,
`arXiv:2211.16620v1`, lines 233--244, 304--316, and 456--584), plus joint non-vacuity
instantiations of `tetrafreeQ_convexPolyhedron` on `[0, 1]^3` and `tetrafreeQ_diff_convexPolyhedron`
on `[0, 3]^3 \ (1, 2)^3`, all under standard Lean axioms.

## Main declarations

* Minimal bounding box, Chebyshev moment bound & Remark 2.1 `π`-rotation flip: `boundingBoxLower`,
  `boundingBoxUpper`, `boundingBoxLower_le`, `le_boundingBoxUpper`, `subset_boundingBox`,
  `isLeast_boundingBox`, `boundingBoxLower_lt_boundingBoxUpper`, `abs_chebyshevMoments_le_volume`,
  `abs_chebyshevMoments_boundingBox_le_volume`, `isPositivelyOriented_map_rotXPiPlane_iff`,
  `enclosedRegion_map_rotXPiPlane`, `remark21_orientation_normalization`.
* Section 3 error, polynomial test families, and regularity hierarchy: `relQuadError`,
  `relQuadError_eq_zero_of_exact`, `randomPlanePowerPoly`, `randomAffinePowerPoly`,
  `testGaussian`, `testFifthPowerDist`, `testDist`, `contDiff_testGaussian`,
  `hasFDerivAt_testFifthPowerDist`, `contDiff_testFifthPowerDist`, `lipschitzWith_one_testDist`,
  `not_differentiableAt_testDist`.
* Polynomial approximation bound, convergence, and Table 2: `quadEval`,
  `abs_setIntegral_sub_quadEval_le`, `tendsto_quadEval_of_exact`, `table2_dim_eq`,
  `one_le_dimPoly3`, `initialSampleSize_ge`.
* Coordinate boxes, minimal-bounding-box specializations, and concrete 3D TetraFreeQ witnesses:
  `cBox`, `openPolyhedron_cBox`, `closedPolyhedron_cBox`, `boxFacePoly`,
  `isStrictlyPosConvex_boxFacePoly`, `isSimple_boxFacePoly`, `polyhedronFacet_cBox_eq`,
  `tetrafreeQ_minimalBoundingBox_convexPolyhedron`, `tetrafreeQ_minimalBoundingBox_bvDomain`,
  `unitCube_tetrafreeQ_witness`, `cavityCube_tetrafreeQ_witness`.

## Source correspondence

`polyhedra_APNUM.tex` (`arXiv:2211.16620v1`):
* Section 2.1 & Remark 2.1 (`lines 233--244, 304--316`): `boundingBoxLower`, `boundingBoxUpper`,
  `isLeast_boundingBox`, `boundingBoxLower_lt_boundingBoxUpper`, `abs_chebyshevMoments_le_volume`,
  `tetrafreeQ_minimalBoundingBox_convexPolyhedron`, `tetrafreeQ_minimalBoundingBox_bvDomain`,
  `isPositivelyOriented_map_rotXPiPlane_iff`, `enclosedRegion_map_rotXPiPlane`,
  `remark21_orientation_normalization`.
* Section 3 Eq. `(relerr)` (`lines 479--481`): `relQuadError`, `relQuadError_eq_zero_of_exact`.
* Section 3 Eq. `(random-p)` & Fig. 3 (`lines 484--487, 532`): `randomPlanePowerPoly`,
  `randomAffinePowerPoly`.
* Section 3 Eq. `(testf)` (`lines 494--495`): `testGaussian`, `testFifthPowerDist`, `testDist`.
* Section 3 Table 2 & initial sample size (`lines 476, 572`): `table2_dim_eq`,
  `one_le_dimPoly3`, `initialSampleSize_ge`.

## Formalization notes

None in this module; see `Papers/arxiv-2211.16620/README.md` (`## Formalization Notes`) and
`Papers/arxiv-2211.16620/Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2211_16620

open Bornology EuclideanGeometry Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped EuclideanGeometry Matrix RealInnerProductSpace Topology

noncomputable section

/-! ### 1. Minimal Bounding Box, Chebyshev Moment Bounds, and Remark 2.1 Orientation Flip -/

section BoundingBoxAndMoments

/-- Lower coordinate bound `a_i = inf {x_i | x ∈ Ω}` of the minimal bounding box of `Ω ⊆ ℝ^3`. -/
def boundingBoxLower (Ω : Set (EuclideanSpace ℝ (Fin 3))) (i : Fin 3) : ℝ :=
  sInf ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) '' Ω)

/-- Explicit definition of `boundingBoxLower`. -/
theorem boundingBoxLower_def (Ω : Set (EuclideanSpace ℝ (Fin 3))) (i : Fin 3) :
    boundingBoxLower Ω i = sInf ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) '' Ω) := rfl

/-- Upper coordinate bound `b_i = sup {x_i | x ∈ Ω}` of the minimal bounding box of `Ω ⊆ ℝ^3`. -/
def boundingBoxUpper (Ω : Set (EuclideanSpace ℝ (Fin 3))) (i : Fin 3) : ℝ :=
  sSup ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) '' Ω)

/-- Explicit definition of `boundingBoxUpper`. -/
theorem boundingBoxUpper_def (Ω : Set (EuclideanSpace ℝ (Fin 3))) (i : Fin 3) :
    boundingBoxUpper Ω i = sSup ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) '' Ω) := rfl

private lemma continuous_coord_fin3 (i : Fin 3) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i)

/-- Every point `x ∈ Ω` satisfies `boundingBoxLower Ω i ≤ x i` when `Ω` is compact. -/
theorem boundingBoxLower_le {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompact Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) (i : Fin 3) :
    boundingBoxLower Ω i ≤ x i := by
  rw [boundingBoxLower_def]
  exact csInf_le (hΩ.image (continuous_coord_fin3 i)).bddBelow ⟨x, hx, rfl⟩

/-- Every point `x ∈ Ω` satisfies `x i ≤ boundingBoxUpper Ω i` when `Ω` is compact. -/
theorem le_boundingBoxUpper {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompact Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) (i : Fin 3) :
    x i ≤ boundingBoxUpper Ω i := by
  rw [boundingBoxUpper_def]
  exact le_csSup (hΩ.image (continuous_coord_fin3 i)).bddAbove ⟨x, hx, rfl⟩

/-- Any compact `Ω ⊆ ℝ^3` is contained in `[boundingBoxLower Ω, boundingBoxUpper Ω]`. -/
theorem subset_boundingBox {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompact Ω) :
    Ω ⊆ {x : EuclideanSpace ℝ (Fin 3) |
      ∀ i, boundingBoxLower Ω i ≤ x i ∧ x i ≤ boundingBoxUpper Ω i} :=
  fun _ hx i ↦ ⟨boundingBoxLower_le hΩ hx i, le_boundingBoxUpper hΩ hx i⟩

/-- Minimality of `[boundingBoxLower Ω, boundingBoxUpper Ω]` among all coordinate boxes containing
a nonempty set `Ω ⊆ ℝ^3`. -/
theorem isLeast_boundingBox {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ_ne : Ω.Nonempty)
    {a b : Fin 3 → ℝ} (hsub : Ω ⊆ {x : EuclideanSpace ℝ (Fin 3) | ∀ i, a i ≤ x i ∧ x i ≤ b i})
    (i : Fin 3) :
    a i ≤ boundingBoxLower Ω i ∧ boundingBoxUpper Ω i ≤ b i := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  rw [boundingBoxLower_def, boundingBoxUpper_def]
  exact ⟨le_csInf ⟨x₀ i, x₀, hx₀, rfl⟩ fun _ ⟨x, hx, hxi⟩ ↦ hxi ▸ (hsub hx i).1,
    csSup_le ⟨x₀ i, x₀, hx₀, rfl⟩ fun _ ⟨x, hx, hxi⟩ ↦ hxi ▸ (hsub hx i).2⟩

/-- For any compact domain `Ω ⊆ ℝ^3` with nonempty interior, the minimal bounding box is
strictly nondegenerate in every coordinate: `boundingBoxLower Ω i < boundingBoxUpper Ω i`. -/
theorem boundingBoxLower_lt_boundingBoxUpper {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ_comp : IsCompact Ω) (hΩ_int : (interior Ω).Nonempty) (i : Fin 3) :
    boundingBoxLower Ω i < boundingBoxUpper Ω i := by
  obtain ⟨x₀, hx₀⟩ := hΩ_int
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ)
  let y₁ : EuclideanSpace ℝ (Fin 3) := x₀ - (ε / 2) • e
  let y₂ : EuclideanSpace ℝ (Fin 3) := x₀ + (ε / 2) • e
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hy₁_mem : y₁ ∈ Ω := hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y₁ - x₀ = -((ε / 2) • e) := by simp [y₁, sub_eq_add_neg]
    rw [hsub, norm_neg, norm_smul, he_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    exact half_lt_self hε)
  have hy₂_mem : y₂ ∈ Ω := hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y₂ - x₀ = (ε / 2) • e := by simp [y₂]
    rw [hsub, norm_smul, he_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    exact half_lt_self hε)
  have h1 : boundingBoxLower Ω i ≤ y₁ i := boundingBoxLower_le hΩ_comp hy₁_mem i
  have h2 : y₂ i ≤ boundingBoxUpper Ω i := le_boundingBoxUpper hΩ_comp hy₂_mem i
  have hy₁_i : y₁ i = x₀ i - ε / 2 := by simp [y₁, e]
  have hy₂_i : y₂ i = x₀ i + ε / 2 := by simp [y₂, e]
  linarith

/-- On `[-1, 1]`, the first-kind Chebyshev polynomial satisfies `|T_m(s)| ≤ 1`. -/
theorem abs_eval_T_le_one (m : ℕ) {s : ℝ} (hs : |s| ≤ 1) :
    |(Polynomial.Chebyshev.T ℝ m).eval s| ≤ 1 := by
  have hs_bounds := abs_le.mp hs
  conv_lhs => rw [← Real.cos_arccos hs_bounds.1 hs_bounds.2]
  rw [Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

/-- On `[a, b]` with `a < b`, the scaled Chebyshev polynomial Eq. `(mc0)` satisfies
`|T̃_m^{(a,b)}(t)| ≤ 1`. -/
theorem abs_eval_scaledChebyshevPoly_le_one {a b : ℝ} (hab : a < b) (m : ℕ) {t : ℝ}
    (ht : a ≤ t ∧ t ≤ b) :
    |(scaledChebyshevPoly a b m).eval t| ≤ 1 := by
  rw [scaledChebyshevPoly_eval]
  refine abs_eval_T_le_one m (abs_le.mpr ?_)
  have hba : 0 < b - a := sub_pos.mpr hab
  constructor
  · have hsum : 0 ≤ (2 / (b - a)) * (t - (a + b) / 2) + 1 := by
      have hid : (2 / (b - a)) * (t - (a + b) / 2) + 1 = 2 * (t - a) / (b - a) := by
        field_simp [hba.ne']; ring
      rw [hid]
      exact div_nonneg (mul_nonneg two_pos.le (sub_nonneg.mpr ht.1)) hba.le
    linarith
  · have hdiff : 0 ≤ 1 - (2 / (b - a)) * (t - (a + b) / 2) := by
      have hid : 1 - (2 / (b - a)) * (t - (a + b) / 2) = 2 * (b - t) / (b - a) := by
        field_simp [hba.ne']; ring
      rw [hid]
      exact div_nonneg (mul_nonneg two_pos.le (sub_nonneg.mpr ht.2)) hba.le
    linarith

/-- On any nondegenerate coordinate box `[a₀, b₀] × [a₁, b₁] × [a₂, b₂]`, every Chebyshev
product polynomial satisfies `|T̃_{α₀}(x₀) T̃_{α₁}(x₁) T̃_{α₂}(x₂)| ≤ 1`. -/
theorem abs_eval_prodChebyshevPoly_le_one {a b : Fin 3 → ℝ} (hab : ∀ i, a i < b i)
    (α : Fin 3 → ℕ) {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ i, a i ≤ x i ∧ x i ≤ b i) :
    |MvPolynomial.eval x.ofLp (prodChebyshevPoly a b α)| ≤ 1 := by
  rw [eval_prodChebyshevPoly, abs_mul, abs_mul]
  have h0 := abs_eval_scaledChebyshevPoly_le_one (hab 0) (α 0) (hx 0)
  have h1 := abs_eval_scaledChebyshevPoly_le_one (hab 1) (α 1) (hx 1)
  have h2 := abs_eval_scaledChebyshevPoly_le_one (hab 2) (α 2) (hx 2)
  have hn1 : 0 ≤ |(scaledChebyshevPoly (a 1) (b 1) (α 1)).eval (x 1)| := abs_nonneg _
  have hn2 : 0 ≤ |(scaledChebyshevPoly (a 2) (b 2) (α 2)).eval (x 2)| := abs_nonneg _
  have h01 : |(scaledChebyshevPoly (a 0) (b 0) (α 0)).eval (x 0)| *
      |(scaledChebyshevPoly (a 1) (b 1) (α 1)).eval (x 1)| ≤ 1 :=
    (mul_le_mul h0 h1 hn1 zero_le_one).trans_eq (one_mul 1)
  exact (mul_le_mul h01 h2 hn2 zero_le_one).trans_eq (one_mul 1)

/-- Every Chebyshev moment over a compact domain `Ω` contained in a nondegenerate coordinate box
satisfies `|chebyshevMoments Ω a b n α| ≤ volume.real Ω`. -/
theorem abs_chebyshevMoments_le_volume {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ_comp : IsCompact Ω) {a b : Fin 3 → ℝ} (hab : ∀ i, a i < b i)
    (hΩ_sub : Ω ⊆ {x : EuclideanSpace ℝ (Fin 3) | ∀ i, a i ≤ x i ∧ x i ≤ b i})
    (n : ℕ) (α : MultiIndex3 n) :
    |chebyshevMoments Ω a b n α| ≤ volume.real Ω := by
  rw [chebyshevMoments_apply]
  have hint_abs : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
      |MvPolynomial.eval x.ofLp (prodChebyshevPoly a b α.1)|) Ω :=
    (continuous_eval_mvPoly_fin3 (prodChebyshevPoly a b α.1)).abs.continuousOn.integrableOn_compact
      hΩ_comp
  have hint_one : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) Ω :=
    continuousOn_const.integrableOn_compact hΩ_comp
  calc |∫ x in Ω, MvPolynomial.eval x.ofLp (prodChebyshevPoly a b α.1)|
      ≤ ∫ x in Ω, |MvPolynomial.eval x.ofLp (prodChebyshevPoly a b α.1)| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f := fun x : EuclideanSpace ℝ (Fin 3) ↦
            MvPolynomial.eval x.ofLp (prodChebyshevPoly a b α.1))
    _ ≤ ∫ _ in Ω, (1 : ℝ) :=
        setIntegral_mono_on hint_abs hint_one hΩ_comp.isClosed.measurableSet fun x hx ↦
          abs_eval_prodChebyshevPoly_le_one hab α.1 (hΩ_sub hx)
    _ = volume.real Ω := setIntegral_one_eq_measureReal

/-- Specialization of `abs_chebyshevMoments_le_volume` to the minimal bounding box
`[boundingBoxLower Ω, boundingBoxUpper Ω]`. -/
theorem abs_chebyshevMoments_boundingBox_le_volume {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ_comp : IsCompact Ω) (hΩ_int : (interior Ω).Nonempty) (n : ℕ) (α : MultiIndex3 n) :
    |chebyshevMoments Ω (boundingBoxLower Ω) (boundingBoxUpper Ω) n α| ≤ volume.real Ω :=
  abs_chebyshevMoments_le_volume hΩ_comp (boundingBoxLower_lt_boundingBoxUpper hΩ_comp hΩ_int)
    (subset_boundingBox hΩ_comp) n α

/-- Repaired Remark 2.1 `π`-rotation orientation flip: for any nonempty simple polygon `poly`,
applying `rotXPiPlane` (`(x, y) ↦ (x, -y)`) preserves simplicity and produces a counterclockwise
(`IsPositivelyOriented`) polygon if and only if `0 < closedTrapezoidSum poly`. -/
theorem isPositivelyOriented_map_rotXPiPlane_iff {m : ℕ} [NeZero m]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m} (hS : poly.IsSimple ℝ) :
    (poly.map rotXPiPlane.toLinearMap.toAffineMap).IsSimple ℝ ∧
      (((poly.map rotXPiPlane.toLinearMap.toAffineMap).map
          planeToComplexL2).IsPositivelyOriented ↔
        0 < closedTrapezoidSum poly) := by
  have hS_rot : (poly.map rotXPiPlane.toLinearMap.toAffineMap).IsSimple ℝ :=
    hS.map rotXPiPlane.injective
  refine ⟨hS_rot, ?_⟩
  rw [← closedTrapezoidSum_lt_zero_iff_isPositivelyOriented hS_rot,
    closedTrapezoidSum_eq_neg_two_mul_signedArea, signedArea_map_rotXPiPlane,
    closedTrapezoidSum_eq_neg_two_mul_signedArea]
  constructor <;> intro h <;> linarith

/-- Reflecting a planar polygon across the `x`-axis via `rotXPiPlane` transforms its enclosed
region by the image under `rotXPiPlane`. -/
theorem enclosedRegion_map_rotXPiPlane {m : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) :
    (poly.map rotXPiPlane.toLinearMap.toAffineMap).enclosedRegion =
      rotXPiPlane '' poly.enclosedRegion := by
  have hcc : ∀ (e : ℂ ≃ₗᵢ[ℝ] ℂ) (S : Set ℂ) (z : ℂ),
      connectedComponentIn (e '' S) (e z) = e '' connectedComponentIn S z := by
    have hsub : ∀ (e : ℂ ≃ₗᵢ[ℝ] ℂ) (S : Set ℂ) (z : ℂ),
        e '' connectedComponentIn S z ⊆ connectedComponentIn (e '' S) (e z) := by
      intro e S z
      by_cases hz : z ∈ S
      · have himg := (isPreconnected_connectedComponentIn (F := S) (x := z)).image e
          e.continuous.continuousOn
        exact himg.subset_connectedComponentIn ⟨z, mem_connectedComponentIn hz, rfl⟩
          (Set.image_mono (connectedComponentIn_subset S z))
      · rw [connectedComponentIn_eq_empty hz, Set.image_empty]
        exact empty_subset _
    intro e S z
    refine Subset.antisymm ?_ (hsub e S z)
    intro w hw
    have hw' := hsub e.symm (e '' S) (e z) ⟨w, hw, rfl⟩
    rw [e.symm_apply_apply, ← Set.image_comp,
      show (e.symm ∘ e : ℂ → ℂ) = id from funext e.symm_apply_apply, Set.image_id] at hw'
    exact ⟨e.symm w, hw', e.apply_symm_apply w⟩
  have hfilled : ∀ (e : ℂ ≃ₗᵢ[ℝ] ℂ) (K : Set ℂ) (z : ℂ),
      e z ∈ TauCeti.filledHull (e '' K) ↔ z ∈ TauCeti.filledHull K := by
    intro e K z
    rw [TauCeti.mem_filledHull_iff, TauCeti.mem_filledHull_iff,
      ← Set.image_compl_eq e.bijective, hcc e Kᶜ z]
    refine ⟨fun hb ↦ ?_, fun hb ↦ e.lipschitzWith.isBounded_image hb⟩
    have hb' := e.symm.lipschitzWith.isBounded_image hb
    rwa [← Set.image_comp,
      show (e.symm ∘ e : ℂ → ℂ) = id from funext e.symm_apply_apply, Set.image_id] at hb'
  have hconj : ∀ y : EuclideanSpace ℝ (Fin 2),
      planeToComplexL2 (rotXPiPlane y) = Complex.conjLIE (planeToComplexL2 y) := by
    intro y
    apply Complex.ext <;> simp [planeToComplexL2_apply]
  have hbd :
      ((poly.map rotXPiPlane.toLinearMap.toAffineMap).map planeToComplexL2).boundary ℝ =
        Complex.conjLIE '' (poly.map planeToComplexL2).boundary ℝ := by
    rw [← Polygon.image_planeToComplexL2_boundary, Polygon.boundary_map,
      ← Polygon.image_planeToComplexL2_boundary, ← Set.image_comp, ← Set.image_comp]
    exact Set.image_congr fun y _ ↦ hconj y
  ext y
  have hy_inv : rotXPiPlane (rotXPiPlane y) = y := rotXPiPlane.left_inv y
  rw [Polygon.enclosedRegion_eq_preimage_filledHull, Set.mem_preimage, hbd]
  conv_lhs =>
    rw [← hy_inv, hconj (rotXPiPlane y), hfilled Complex.conjLIE _ _]
  rw [← Set.mem_preimage, ← Polygon.enclosedRegion_eq_preimage_filledHull]
  exact ⟨fun hy ↦ ⟨rotXPiPlane y, hy, hy_inv⟩, fun ⟨z, hz, hzy⟩ ↦ by
    have hz_inv : rotXPiPlane (rotXPiPlane z) = z := rotXPiPlane.left_inv z
    rwa [← hzy, hz_inv]⟩

/-- **Remark 2.1 orientation normalization**: for any nonempty simple planar polygon `poly`,
either `closedTrapezoidSum poly < 0` and `poly` is already counterclockwise
(`IsPositivelyOriented`), or `0 < closedTrapezoidSum poly` and reflecting across the `x`-axis via
`rotXPiPlane` yields a counterclockwise simple polygon whose `enclosedRegion` is
`rotXPiPlane '' poly.enclosedRegion`. -/
theorem remark21_orientation_normalization {m : ℕ} [NeZero m]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m} (hS : poly.IsSimple ℝ) :
    (closedTrapezoidSum poly < 0 ∧ (poly.map planeToComplexL2).IsPositivelyOriented) ∨
      (0 < closedTrapezoidSum poly ∧
        (poly.map rotXPiPlane.toLinearMap.toAffineMap).IsSimple ℝ ∧
        ((poly.map rotXPiPlane.toLinearMap.toAffineMap).map
          planeToComplexL2).IsPositivelyOriented ∧
        (poly.map rotXPiPlane.toLinearMap.toAffineMap).enclosedRegion =
          rotXPiPlane '' poly.enclosedRegion) := by
  rcases hS.map_planeToComplexL2.isPositivelyOriented_or_reverse with hpos | hrev
  · exact Or.inl ⟨(closedTrapezoidSum_lt_zero_iff_isPositivelyOriented hS).mpr hpos, hpos⟩
  · have hrev' : (poly.reverse.map planeToComplexL2).IsPositivelyOriented := by
      have heq : poly.reverse.map planeToComplexL2 = (poly.map planeToComplexL2).reverse := by
        ext i; simp
      rwa [heq]
    have harea := hS.reverse.signedArea_pos_of_isPositivelyOriented hrev'
    rw [Polygon.signedArea_reverse] at harea
    have hsum : 0 < closedTrapezoidSum poly := by
      rw [closedTrapezoidSum_eq_neg_two_mul_signedArea]
      linarith
    obtain ⟨hS_rot, hiff⟩ := isPositivelyOriented_map_rotXPiPlane_iff hS
    exact Or.inr ⟨hsum, hS_rot, hiff.mpr hsum, enclosedRegion_map_rotXPiPlane poly⟩

end BoundingBoxAndMoments

/-! ### 2. Section 3 Relative Errors, Polynomial Families, Test Functions, and Convergence -/

section SectionThree

/-- Relative quadrature error `|Q_ref f - Q f| / |Q_ref f|` from Eq. `(relerr)` (`line 480`),
totalized to `0` when `Q_ref f = 0`. -/
def relQuadError (Q_ref Q : (EuclideanSpace ℝ (Fin 3) → ℝ) → ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  |Q_ref f - Q f| / |Q_ref f|

/-- Explicit definition of `relQuadError`. -/
theorem relQuadError_def (Q_ref Q : (EuclideanSpace ℝ (Fin 3) → ℝ) → ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    relQuadError Q_ref Q f = |Q_ref f - Q f| / |Q_ref f| := rfl

/-- Evaluation rule for `relQuadError`. -/
@[simp, grind =]
theorem relQuadError_apply (Q_ref Q : (EuclideanSpace ℝ (Fin 3) → ℝ) → ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    relQuadError Q_ref Q f = |Q_ref f - Q f| / |Q_ref f| := rfl

/-- Relative quadrature error is always nonnegative. -/
theorem relQuadError_nonneg (Q_ref Q : (EuclideanSpace ℝ (Fin 3) → ℝ) → ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    0 ≤ relQuadError Q_ref Q f := by
  rw [relQuadError_def]
  exact div_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Multiplicative clearing identity for `relQuadError` under the nonzero reference-integral guard
`Q_ref f ≠ 0`. -/
theorem relQuadError_mul_abs_ref {Q_ref Q : (EuclideanSpace ℝ (Fin 3) → ℝ) → ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (href : Q_ref f ≠ 0) :
    relQuadError Q_ref Q f * |Q_ref f| = |Q_ref f - Q f| := by
  rw [relQuadError_def, div_mul_cancel₀ _ (abs_ne_zero.mpr href)]

/-- Under the nonzero reference-integral guard `Q_ref f ≠ 0`, `relQuadError Q_ref Q f = 0` holds
if and only if `Q_ref f = Q f`. -/
theorem relQuadError_eq_zero_iff_of_ne_zero {Q_ref Q : (EuclideanSpace ℝ (Fin 3) → ℝ) → ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (href : Q_ref f ≠ 0) :
    relQuadError Q_ref Q f = 0 ↔ Q_ref f = Q f := by
  rw [relQuadError_def, div_eq_zero_iff, abs_eq_zero, abs_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right href, fun h ↦ Or.inl h⟩

/-- If `Q_ref` and `Q` are both exact for `∫ x in Ω, p x` on `TauCeti.polynomialsDegLE (Fin 3) n`,
then `relQuadError Q_ref Q p = 0` for every `p ∈ TauCeti.polynomialsDegLE (Fin 3) n`. -/
theorem relQuadError_eq_zero_of_exact {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {Q_ref Q : (EuclideanSpace ℝ (Fin 3) → ℝ) → ℝ} {n : ℕ}
    (hQ_ref : ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n, Q_ref p = ∫ x in Ω, p x)
    (hQ : ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n, Q p = ∫ x in Ω, p x)
    {p : EuclideanSpace ℝ (Fin 3) → ℝ} (hp : p ∈ TauCeti.polynomialsDegLE (Fin 3) n) :
    relQuadError Q_ref Q p = 0 := by
  rw [relQuadError_def, hQ_ref p hp, hQ p hp, sub_self, abs_zero, zero_div]

/-- Plane-wave test polynomial `g(x, y, z) = (a + b x + c y)^n` from Eq. `(random-p)` (`line 485`).
-/
noncomputable def randomPlanePowerPoly (a b c : ℝ) (n : ℕ) : MvPolynomial (Fin 3) ℝ :=
  (MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1) ^ n

/-- Explicit definition of `randomPlanePowerPoly`. -/
theorem randomPlanePowerPoly_def (a b c : ℝ) (n : ℕ) :
    randomPlanePowerPoly a b c n =
      (MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0 +
        MvPolynomial.C c * MvPolynomial.X 1) ^ n := rfl

/-- Evaluation of `randomPlanePowerPoly` at `(x₀, x₁, x₂)` equals `(a + b x₀ + c x₁)^n`. -/
@[simp, grind =]
theorem eval_randomPlanePowerPoly (a b c : ℝ) (n : ℕ) (x : Fin 3 → ℝ) :
    MvPolynomial.eval x (randomPlanePowerPoly a b c n) = (a + b * x 0 + c * x 1) ^ n := by
  rw [randomPlanePowerPoly_def]
  simp

/-- `randomPlanePowerPoly a b c n` has total degree at most `n`. -/
theorem totalDegree_randomPlanePowerPoly_le (a b c : ℝ) (n : ℕ) :
    (randomPlanePowerPoly a b c n).totalDegree ≤ n := by
  let base : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1
  change (base ^ n).totalDegree ≤ n
  refine (MvPolynomial.totalDegree_pow base n).trans ?_
  have hbase : base.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  exact (Nat.mul_le_mul_left n hbase).trans_eq (mul_one n)

/-- `randomPlanePowerPoly a b c n` evaluates to an element of `TauCeti.polynomialsDegLE (Fin 3) n`.
-/
theorem eval_randomPlanePowerPoly_mem_polynomialsDegLE (a b c : ℝ) (n : ℕ) :
    (fun x : EuclideanSpace ℝ (Fin 3) ↦
      MvPolynomial.eval x.ofLp (randomPlanePowerPoly a b c n)) ∈
        TauCeti.polynomialsDegLE (Fin 3) n := by
  rw [TauCeti.mem_polynomialsDegLE_iff]
  refine ⟨randomPlanePowerPoly a b c n, totalDegree_randomPlanePowerPoly_le a b c n, ?_⟩
  ext x
  exact TauCeti.polynomialEvalₗ_apply (Fin 3) (randomPlanePowerPoly a b c n) x

/-- Exact quadrature rules agree with `relQuadError = 0` on Eq. `(random-p)`. -/
theorem relQuadError_randomPlanePowerPoly_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {Q_ref Q : (EuclideanSpace ℝ (Fin 3) → ℝ) → ℝ} {n : ℕ}
    (hQ_ref : ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n, Q_ref p = ∫ x in Ω, p x)
    (hQ : ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n, Q p = ∫ x in Ω, p x) (a b c : ℝ) :
    relQuadError Q_ref Q
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval x.ofLp (randomPlanePowerPoly a b c n)) = 0 :=
  relQuadError_eq_zero_of_exact hQ_ref hQ
    (eval_randomPlanePowerPoly_mem_polynomialsDegLE a b c n)

/-- Full 3D affine-power test polynomial `g(x, y, z) = (a x + b y + c z + d)^n` from the Figure 3
caption (`line 532`). -/
noncomputable def randomAffinePowerPoly (a b c d : ℝ) (n : ℕ) : MvPolynomial (Fin 3) ℝ :=
  (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 +
    MvPolynomial.C c * MvPolynomial.X 2 + MvPolynomial.C d) ^ n

/-- Explicit definition of `randomAffinePowerPoly`. -/
theorem randomAffinePowerPoly_def (a b c d : ℝ) (n : ℕ) :
    randomAffinePowerPoly a b c d n =
      (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 +
        MvPolynomial.C c * MvPolynomial.X 2 + MvPolynomial.C d) ^ n := rfl

/-- Evaluation of `randomAffinePowerPoly` at `(x₀, x₁, x₂)` equals `(a x₀ + b x₁ + c x₂ + d)^n`.
-/
@[simp, grind =]
theorem eval_randomAffinePowerPoly (a b c d : ℝ) (n : ℕ) (x : Fin 3 → ℝ) :
    MvPolynomial.eval x (randomAffinePowerPoly a b c d n) =
      (a * x 0 + b * x 1 + c * x 2 + d) ^ n := by
  rw [randomAffinePowerPoly_def]
  simp

/-- `randomAffinePowerPoly a b c d n` has total degree at most `n`. -/
theorem totalDegree_randomAffinePowerPoly_le (a b c d : ℝ) (n : ℕ) :
    (randomAffinePowerPoly a b c d n).totalDegree ≤ n := by
  let base : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 +
      MvPolynomial.C c * MvPolynomial.X 2 + MvPolynomial.C d
  change (base ^ n).totalDegree ≤ n
  refine (MvPolynomial.totalDegree_pow base n).trans ?_
  have hbase : base.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  exact (Nat.mul_le_mul_left n hbase).trans_eq (mul_one n)

/-- `randomAffinePowerPoly a b c d n` evaluates to an element of
`TauCeti.polynomialsDegLE (Fin 3) n`. -/
theorem eval_randomAffinePowerPoly_mem_polynomialsDegLE (a b c d : ℝ) (n : ℕ) :
    (fun x : EuclideanSpace ℝ (Fin 3) ↦
      MvPolynomial.eval x.ofLp (randomAffinePowerPoly a b c d n)) ∈
        TauCeti.polynomialsDegLE (Fin 3) n := by
  rw [TauCeti.mem_polynomialsDegLE_iff]
  refine ⟨randomAffinePowerPoly a b c d n, totalDegree_randomAffinePowerPoly_le a b c d n, ?_⟩
  ext x
  exact TauCeti.polynomialEvalₗ_apply (Fin 3) (randomAffinePowerPoly a b c d n) x

/-- Exact quadrature rules agree with `relQuadError = 0` on Figure 3's affine-power family. -/
theorem relQuadError_randomAffinePowerPoly_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {Q_ref Q : (EuclideanSpace ℝ (Fin 3) → ℝ) → ℝ} {n : ℕ}
    (hQ_ref : ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n, Q_ref p = ∫ x in Ω, p x)
    (hQ : ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n, Q p = ∫ x in Ω, p x) (a b c d : ℝ) :
    relQuadError Q_ref Q
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval x.ofLp (randomAffinePowerPoly a b c d n)) = 0 :=
  relQuadError_eq_zero_of_exact hQ_ref hQ
    (eval_randomAffinePowerPoly_mem_polynomialsDegLE a b c d n)

/-- Smooth Gaussian test function `f₁(x) = exp(-‖x - P₀‖²)` from Eq. `(testf)` (`line 494`). -/
def testGaussian (P₀ x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (-‖x - P₀‖ ^ 2)

theorem testGaussian_def (P₀ x : EuclideanSpace ℝ (Fin 3)) :
    testGaussian P₀ x = Real.exp (-‖x - P₀‖ ^ 2) := rfl

@[simp, grind =]
theorem testGaussian_apply (P₀ x : EuclideanSpace ℝ (Fin 3)) :
    testGaussian P₀ x = Real.exp (-‖x - P₀‖ ^ 2) := rfl

/-- Fifth-power radial test function `f₂(x) = ‖x - P₀‖⁵` from Eq. `(testf)` (`line 494`). -/
def testFifthPowerDist (P₀ x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖x - P₀‖ ^ 5

theorem testFifthPowerDist_def (P₀ x : EuclideanSpace ℝ (Fin 3)) :
    testFifthPowerDist P₀ x = ‖x - P₀‖ ^ 5 := rfl

@[simp, grind =]
theorem testFifthPowerDist_apply (P₀ x : EuclideanSpace ℝ (Fin 3)) :
    testFifthPowerDist P₀ x = ‖x - P₀‖ ^ 5 := rfl

/-- Euclidean distance test function `f₃(x) = ‖x - P₀‖` from Eq. `(testf)` (`line 495`). -/
def testDist (P₀ x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖x - P₀‖

theorem testDist_def (P₀ x : EuclideanSpace ℝ (Fin 3)) :
    testDist P₀ x = ‖x - P₀‖ := rfl

@[simp, grind =]
theorem testDist_apply (P₀ x : EuclideanSpace ℝ (Fin 3)) :
    testDist P₀ x = ‖x - P₀‖ := rfl

/-- The Gaussian test function `f₁` is `C^∞` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_testGaussian (P₀ : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (testGaussian P₀) := by
  have hsq : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x - P₀‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  change ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖x - P₀‖ ^ 2))
  exact Real.contDiff_exp.comp hsq.neg

/-- Factorization `‖x - P₀‖⁵ = (‖x - P₀‖²)² * ‖x - P₀‖` highlighting the `‖x - P₀‖` factor. -/
theorem testFifthPowerDist_eq_sq_sq_mul_norm (P₀ x : EuclideanSpace ℝ (Fin 3)) :
    testFifthPowerDist P₀ x = (‖x - P₀‖ ^ 2) ^ 2 * ‖x - P₀‖ := by
  rw [testFifthPowerDist_def]
  ring

/-- Global Fréchet derivative of `testFifthPowerDist P₀` at every `x`, including `x = P₀`. -/
theorem hasFDerivAt_testFifthPowerDist (P₀ x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (testFifthPowerDist P₀)
      ((5 * ‖x - P₀‖ ^ 3) • innerSL ℝ (x - P₀)) x := by
  have h0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ ‖u‖ ^ (5 : ℝ))
      (((5 : ℝ) * ‖x - P₀‖ ^ ((5 : ℝ) - 2)) • innerSL ℝ (x - P₀)) (x - P₀) :=
    hasFDerivAt_norm_rpow (x - P₀) (by norm_num)
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y - P₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
    (hasFDerivAt_id x).sub_const P₀
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - P₀‖ ^ (5 : ℝ))
      (((5 : ℝ) * ‖x - P₀‖ ^ ((5 : ℝ) - 2)) • innerSL ℝ (x - P₀)) x := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h0.comp x hsub
  have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - P₀‖ ^ (5 : ℝ)) = testFifthPowerDist P₀ := by
    ext y
    simp
  have hpow : (5 : ℝ) * ‖x - P₀‖ ^ ((5 : ℝ) - 2) = 5 * ‖x - P₀‖ ^ 3 := by
    norm_num
  rwa [heq, hpow] at hcomp

/-- `testFifthPowerDist P₀` is `C²` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_testFifthPowerDist (P₀ : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ 2 (testFifthPowerDist P₀) := by
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_fderiv]
  refine ⟨fun x ↦ (hasFDerivAt_testFifthPowerDist P₀ x).differentiableAt,
    fun h ↦ by simp at h, ?_⟩
  have hfderiv : fderiv ℝ (testFifthPowerDist P₀) =
      fun x : EuclideanSpace ℝ (Fin 3) ↦ (5 * ‖x - P₀‖ ^ 3) • innerSL ℝ (x - P₀) :=
    funext fun x ↦ (hasFDerivAt_testFifthPowerDist P₀ x).fderiv
  rw [hfderiv]
  have h3_base : ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin 3) ↦ ‖u‖ ^ 3) := by
    have hr := contDiff_norm_rpow (E := EuclideanSpace ℝ (Fin 3)) (p := 3) (by norm_num)
    simpa [Real.rpow_natCast] using hr
  have h3 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ 5 * ‖x - P₀‖ ^ 3) :=
    contDiff_const.mul (h3_base.comp (contDiff_id.sub contDiff_const))
  have hlin : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ innerSL ℝ (x - P₀)) :=
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))).contDiff.comp (contDiff_id.sub contDiff_const)
  exact h3.smul hlin

/-- The Euclidean distance test function `f₃` is globally `1`-Lipschitz. -/
theorem lipschitzWith_one_testDist (P₀ : EuclideanSpace ℝ (Fin 3)) :
    LipschitzWith 1 (testDist P₀) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, testDist_apply, testDist_apply,
    show dist x y = ‖x - y‖ from dist_eq_norm x y]
  simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x - P₀) (y - P₀)

/-- The Euclidean distance test function `f₃` is not differentiable at the anchor point `P₀`. -/
theorem not_differentiableAt_testDist (P₀ : EuclideanSpace ℝ (Fin 3)) :
    ¬ DifferentiableAt ℝ (testDist P₀) P₀ := by
  intro hdiff
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ P₀ + t • EuclideanSpace.single 0 (1 : ℝ)
  have hγ_diff : DifferentiableAt ℝ γ 0 :=
    ((differentiableAt_id (𝕜 := ℝ)).smul_const _).const_add P₀
  have hγ0 : γ 0 = P₀ := by simp [γ]
  have hdiff' : DifferentiableAt ℝ (testDist P₀) (γ 0) := by rwa [hγ0]
  have hcomp : DifferentiableAt ℝ (testDist P₀ ∘ γ) 0 := hdiff'.comp 0 hγ_diff
  have heq : (testDist P₀ ∘ γ) = (abs : ℝ → ℝ) := by
    ext t
    simp [Function.comp_apply, testDist_apply, γ, norm_smul, Real.norm_eq_abs]
  rw [heq] at hcomp
  exact not_differentiableAt_abs_zero hcomp

/-- Evaluation of a finite quadrature rule `(Q, w)` on `f : EuclideanSpace ℝ (Fin 3) → ℝ`. -/
def quadEval {ν : ℕ} (Q : Fin ν → EuclideanSpace ℝ (Fin 3)) (w : Fin ν → ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∑ j : Fin ν, w j * f (Q j)

theorem quadEval_def {ν : ℕ} (Q : Fin ν → EuclideanSpace ℝ (Fin 3)) (w : Fin ν → ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    quadEval Q w f = ∑ j : Fin ν, w j * f (Q j) := rfl

@[simp, grind =]
theorem quadEval_apply {ν : ℕ} (Q : Fin ν → EuclideanSpace ℝ (Fin 3)) (w : Fin ν → ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    quadEval Q w f = ∑ j : Fin ν, w j * f (Q j) := rfl

/-- **Best polynomial approximation error bound** for nonnegative interior quadrature rules exact on
degree `n`: `|(∫_Ω f) - Q(f)| ≤ 2 * vol(Ω) * M` whenever `|f - p| ≤ M` on `Ω` for some
`p ∈ P_n^3`. -/
theorem abs_setIntegral_sub_quadEval_le {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ_comp : IsCompact Ω) {ν : ℕ} (Q : Fin ν → EuclideanSpace ℝ (Fin 3)) (w : Fin ν → ℝ)
    (hQ_mem : ∀ j, Q j ∈ Ω) (hw_nonneg : ∀ j, 0 ≤ w j) {n : ℕ}
    (hexact : ∀ q ∈ TauCeti.polynomialsDegLE (Fin 3) n,
      ∫ x in Ω, q x = quadEval Q w q)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Continuous f)
    {p : EuclideanSpace ℝ (Fin 3) → ℝ} (hp : p ∈ TauCeti.polynomialsDegLE (Fin 3) n)
    {M : ℝ} (hM : ∀ x ∈ Ω, |f x - p x| ≤ M) :
    |(∫ x in Ω, f x) - quadEval Q w f| ≤ 2 * volume.real Ω * M := by
  have hp_cont : Continuous p := continuous_of_mem_polynomialsDegLE hp
  have hf_int : IntegrableOn f Ω := hf.continuousOn.integrableOn_compact hΩ_comp
  have hp_int : IntegrableOn p Ω := hp_cont.continuousOn.integrableOn_compact hΩ_comp
  have hdiff_int : IntegrableOn (fun x ↦ |f x - p x|) Ω :=
    (hf.sub hp_cont).abs.continuousOn.integrableOn_compact hΩ_comp
  have hM_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ M) Ω :=
    continuousOn_const.integrableOn_compact hΩ_comp
  have hint_sub : |(∫ x in Ω, f x) - (∫ x in Ω, p x)| ≤ volume.real Ω * M := by
    rw [← integral_sub hf_int hp_int]
    calc |∫ x in Ω, (f x - p x)|
        ≤ ∫ x in Ω, |f x - p x| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (f := fun x : EuclideanSpace ℝ (Fin 3) ↦ f x - p x)
      _ ≤ ∫ _ in Ω, M :=
          setIntegral_mono_on hdiff_int hM_int hΩ_comp.isClosed.measurableSet fun x hx ↦ hM x hx
      _ = volume.real Ω * M := by simp [smul_eq_mul]
  have hsum_w : ∑ j : Fin ν, w j = volume.real Ω := by
    have h1 := hexact (fun _ ↦ 1) (TauCeti.const_mem_polynomialsDegLE (Fin 3) n 1)
    rw [setIntegral_one_eq_measureReal, quadEval_apply] at h1
    simpa only [mul_one] using h1.symm
  have hquad_sub : |quadEval Q w p - quadEval Q w f| ≤ volume.real Ω * M := by
    have hsub_eq : quadEval Q w p - quadEval Q w f = ∑ j : Fin ν, w j * (p (Q j) - f (Q j)) := by
      simp only [quadEval_apply, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [hsub_eq]
    calc |∑ j : Fin ν, w j * (p (Q j) - f (Q j))|
        ≤ ∑ j : Fin ν, |w j * (p (Q j) - f (Q j))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin ν, w j * |f (Q j) - p (Q j)| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hw_nonneg j), abs_sub_comm]
      _ ≤ ∑ j : Fin ν, w j * M := by
          refine Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hM (Q j) (hQ_mem j)) (hw_nonneg j)
      _ = (∑ j : Fin ν, w j) * M := by rw [← Finset.sum_mul]
      _ = volume.real Ω * M := by rw [hsum_w]
  have hsplit : (∫ x in Ω, f x) - quadEval Q w f =
      ((∫ x in Ω, f x) - (∫ x in Ω, p x)) + (quadEval Q w p - quadEval Q w f) := by
    rw [← hexact p hp]; ring
  calc |(∫ x in Ω, f x) - quadEval Q w f|
      ≤ |(∫ x in Ω, f x) - (∫ x in Ω, p x)| + |quadEval Q w p - quadEval Q w f| := by
        rw [hsplit]; exact abs_add_le _ _
    _ ≤ volume.real Ω * M + volume.real Ω * M := add_le_add hint_sub hquad_sub
    _ = 2 * volume.real Ω * M := by ring

/-- **Stone--Weierstrass convergence of PI rules**: any sequence of nonnegative interior quadrature
rules `(ν_n, Q_n, w_n)` exact on degree `n` converges to `∫_Ω f` for every continuous function
`f : EuclideanSpace ℝ (Fin 3) → ℝ` on a compact domain `Ω`. -/
theorem tendsto_quadEval_of_exact {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ_comp : IsCompact Ω)
    (ν : ℕ → ℕ) (Q : ∀ n, Fin (ν n) → EuclideanSpace ℝ (Fin 3)) (w : ∀ n, Fin (ν n) → ℝ)
    (hQ_mem : ∀ n j, Q n j ∈ Ω) (hw_pos : ∀ n j, 0 < w n j)
    (hexact : ∀ n, ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
      ∫ x in Ω, p x = quadEval (Q n) (w n) p)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Continuous f) :
    Filter.Tendsto (fun n ↦ quadEval (Q n) (w n) f) Filter.atTop (nhds (∫ x in Ω, f x)) := by
  let polyAlgHom : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] C(EuclideanSpace ℝ (Fin 3), ℝ) :=
    { toFun := fun P ↦ ⟨fun x ↦ MvPolynomial.eval x.ofLp P, continuous_eval_mvPoly_fin3 P⟩
      map_one' := by ext x; simp
      map_mul' := fun P Q ↦ by ext x; simp
      map_zero' := by ext x; simp
      map_add' := fun P Q ↦ by ext x; simp
      commutes' := fun r ↦ by ext x; simp }
  let A : Subalgebra ℝ C(EuclideanSpace ℝ (Fin 3), ℝ) := polyAlgHom.range
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hcoord : ∃ i : Fin 3, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hxy (by ext i; exact h i)
    obtain ⟨i, hi⟩ := hcoord
    refine ⟨polyAlgHom (MvPolynomial.X i), ?_, ?_⟩
    · exact ⟨polyAlgHom (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩, rfl⟩
    · simpa [polyAlgHom] using hi
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * (volume.real Ω + 1))
  have hδ_pos : 0 < δ := by
    have : 0 ≤ volume.real Ω := measureReal_nonneg
    positivity
  obtain ⟨g, hgA, hg_near⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hsep ⟨f, hf⟩ hΩ_comp hδ_pos
  obtain ⟨P, rfl⟩ := hgA
  refine ⟨P.totalDegree, fun n hn ↦ ?_⟩
  have hp_mem : (fun x : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval x.ofLp P) ∈
      TauCeti.polynomialsDegLE (Fin 3) n := by
    rw [TauCeti.mem_polynomialsDegLE_iff]
    refine ⟨P, hn, ?_⟩
    ext x
    exact TauCeti.polynomialEvalₗ_apply (Fin 3) P x
  have hbound := abs_setIntegral_sub_quadEval_le hΩ_comp (Q n) (w n) (hQ_mem n)
    (fun j ↦ (hw_pos n j).le) (hexact n) hf hp_mem fun x hx ↦ by
      have hx' := hg_near x hx
      rw [Real.norm_eq_abs, abs_sub_comm] at hx'
      exact hx'.le
  rw [Real.dist_eq, abs_sub_comm]
  have hlt : 2 * volume.real Ω * δ < ε := by
    have hvol_nn : 0 ≤ volume.real Ω := measureReal_nonneg
    have hden_pos : 0 < volume.real Ω + 1 := by linarith
    dsimp [δ]
    calc 2 * volume.real Ω * (ε / (2 * (volume.real Ω + 1)))
        = (volume.real Ω / (volume.real Ω + 1)) * ε := by field_simp [hden_pos.ne']
      _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one hden_pos).mpr (by linarith)) hε
      _ = ε := one_mul ε
  exact hbound.trans_lt hlt

/-- Exact polynomial space dimensions from Table 2 (`line 572`) for degrees `n = 1, ..., 10`,
linked directly to `finrank_restrictTotalDegree_fin_three` and `finrank_polynomialsDegLE_fin_three`.
-/
theorem table2_dim_eq :
    let d := fun n ↦ (n + 1) * (n + 2) * (n + 3) / 6
    let fr := fun n ↦ Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 3) ℝ n)
    let fp := fun n ↦ Module.finrank ℝ (TauCeti.polynomialsDegLE (Fin 3) n)
    (∀ n, fr n = d n ∧ fp n = d n) ∧
    d 1 = 4 ∧ d 2 = 10 ∧ d 3 = 20 ∧ d 4 = 35 ∧ d 5 = 56 ∧
    d 6 = 84 ∧ d 7 = 120 ∧ d 8 = 165 ∧ d 9 = 220 ∧ d 10 = 286 := by
  refine ⟨fun n ↦ ⟨finrank_restrictTotalDegree_fin_three n,
    finrank_polynomialsDegLE_fin_three n⟩, ?_⟩
  decide

/-- For every polynomial degree `n : ℕ`, the trivariate space dimension
`N_n = (n + 1)(n + 2)(n + 3)/6` is at least `1`. -/
theorem one_le_dimPoly3 (n : ℕ) : 1 ≤ (n + 1) * (n + 2) * (n + 3) / 6 := by
  have h6 : 1 * 6 ≤ (n + 1) * (n + 2) * (n + 3) := by
    calc 1 * 6 = 1 * 2 * 3 := rfl
      _ ≤ (n + 1) * (n + 2) * (n + 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  exact (Nat.le_div_iff_mul_le (by decide)).mpr h6

/-- Initial sample-size lower bound (`line 476`): whenever `Ω ⊆ B` with finite `volume B` and
`0 < volume.real Ω`, the initial Halton sample count `⌈8 N vol(B) / vol(Ω)⌉` is at least `8 * N`.
-/
theorem initialSampleSize_ge {Ω B : Set (EuclideanSpace ℝ (Fin 3))} (hΩB : Ω ⊆ B)
    (hB_fin : volume B ≠ ⊤) (hΩ_pos : 0 < volume.real Ω) (N : ℕ) :
    8 * N ≤ Nat.ceil (8 * (N : ℝ) * volume.real B / volume.real Ω) := by
  have hle_vol : volume.real Ω ≤ volume.real B := measureReal_mono hΩB hB_fin
  have hratio : 1 ≤ volume.real B / volume.real Ω := (one_le_div hΩ_pos).mpr hle_vol
  have hreal : ((8 * N : ℕ) : ℝ) ≤ 8 * (N : ℝ) * volume.real B / volume.real Ω := by
    push_cast
    rw [mul_div_assoc]
    exact le_mul_of_one_le_right (by positivity) hratio
  exact Nat.cast_le.mp (hreal.trans (Nat.le_ceil _))

end SectionThree

/-! ### 3. Coordinate Boxes and Joint Non-Vacuity 3D TetraFreeQ Witnesses -/

section ConcretePolyhedralWitnesses

private lemma unitCubeNormal_inl (k : Fin 3) :
    TauCeti.unitCubeNormal 3 (Sum.inl k) = EuclideanSpace.single k 1 := rfl

private lemma unitCubeNormal_inr (k : Fin 3) :
    TauCeti.unitCubeNormal 3 (Sum.inr k) = -EuclideanSpace.single k 1 := rfl

private lemma unitCubeThreshold_inl (k : Fin 3) :
    TauCeti.unitCubeThreshold 3 (Sum.inl k) = 1 := rfl

private lemma unitCubeThreshold_inr (k : Fin 3) :
    TauCeti.unitCubeThreshold 3 (Sum.inr k) = 0 := rfl

/-- Half-space threshold vector for a coordinate box `[L, U]^3` paired with
`TauCeti.unitCubeNormal 3`. -/
def cBox (L U : ℝ) : Fin 3 ⊕ Fin 3 → ℝ :=
  Sum.elim (fun _ ↦ U) (fun _ ↦ -L)

theorem cBox_def (L U : ℝ) : cBox L U = Sum.elim (fun _ ↦ U) (fun _ ↦ -L) := rfl

@[simp, grind =]
theorem cBox_inl (L U : ℝ) (k : Fin 3) : cBox L U (Sum.inl k) = U := rfl

@[simp, grind =]
theorem cBox_inr (L U : ℝ) (k : Fin 3) : cBox L U (Sum.inr k) = -L := rfl

/-- For `[0, 1]^3`, `cBox 0 1` coincides with `TauCeti.unitCubeThreshold 3`. -/
theorem cBox_zero_one : cBox 0 1 = TauCeti.unitCubeThreshold 3 := by
  ext i
  cases i <;> simp [unitCubeThreshold_inl, unitCubeThreshold_inr]

/-- `openPolyhedron (unitCubeNormal 3) (cBox L U)` is the open coordinate box `(L, U)^3`. -/
theorem openPolyhedron_cBox (L U : ℝ) :
    openPolyhedron (TauCeti.unitCubeNormal 3) (cBox L U) =
      {x : EuclideanSpace ℝ (Fin 3) | ∀ k, L < x k ∧ x k < U} := by
  ext x
  simp only [mem_openPolyhedron_iff, Sum.forall, unitCubeNormal_inl, unitCubeNormal_inr,
    cBox_inl, cBox_inr, EuclideanSpace.inner_single_right, inner_neg_right, one_mul,
    neg_lt_neg_iff, mem_ofPred_eq]
  exact ⟨fun ⟨hU, hL⟩ k ↦ ⟨hL k, hU k⟩, fun h ↦ ⟨fun k ↦ (h k).2, fun k ↦ (h k).1⟩⟩

/-- `closedPolyhedron (unitCubeNormal 3) (cBox L U)` is the closed coordinate box `[L, U]^3`. -/
theorem closedPolyhedron_cBox (L U : ℝ) :
    closedPolyhedron (TauCeti.unitCubeNormal 3) (cBox L U) =
      {x : EuclideanSpace ℝ (Fin 3) | ∀ k, L ≤ x k ∧ x k ≤ U} := by
  ext x
  simp only [mem_closedPolyhedron_iff, Sum.forall, unitCubeNormal_inl, unitCubeNormal_inr,
    cBox_inl, cBox_inr, EuclideanSpace.inner_single_right, inner_neg_right, one_mul,
    neg_le_neg_iff, mem_ofPred_eq]
  exact ⟨fun ⟨hU, hL⟩ k ↦ ⟨hL k, hU k⟩, fun h ↦ ⟨fun k ↦ (h k).2, fun k ↦ (h k).1⟩⟩

/-- Whenever `L < U`, `(L, U)^3` is nonempty, witnessed by its midpoint. -/
theorem nonempty_openPolyhedron_cBox {L U : ℝ} (hLU : L < U) :
    (openPolyhedron (TauCeti.unitCubeNormal 3) (cBox L U)).Nonempty := by
  rw [openPolyhedron_cBox]
  exact ⟨WithLp.toLp 2 fun _ ↦ (L + U) / 2, fun _ ↦ ⟨by simp; linarith, by simp; linarith⟩⟩

/-- The open coordinate box `(L, U)^3` is always bounded. -/
theorem isBounded_openPolyhedron_cBox (L U : ℝ) :
    IsBounded (openPolyhedron (TauCeti.unitCubeNormal 3) (cBox L U)) := by
  rw [openPolyhedron_cBox]
  refine isBounded_iff_forall_norm_le.2 ⟨Real.sqrt 3 * max |L| |U|, fun x hx ↦ ?_⟩
  have hle : ∀ k : Fin 3, ‖x k‖ ≤ max |L| |U| := fun k ↦ by
    have hxk := hx k
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans (neg_abs_le L |>.trans hxk.1.le),
      hxk.2.le.trans ((le_abs_self U).trans (le_max_right _ _))⟩
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ k : Fin 3, ‖x k‖ ^ 2 ≤ 3 * (max |L| |U|) ^ 2 := by
    calc ∑ k : Fin 3, ‖x k‖ ^ 2
        ≤ ∑ _k : Fin 3, (max |L| |U|) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hle k) 2
      _ = 3 * (max |L| |U|) ^ 2 := by simp
  calc Real.sqrt (∑ k : Fin 3, ‖x k‖ ^ 2)
      ≤ Real.sqrt (3 * (max |L| |U|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 3 * max |L| |U| := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (le_max_of_le_left (abs_nonneg _))]

/-- Coordinate affine embedding of `ℝ²` onto the `i`-th facet hyperplane of `[L, U]^3`. -/
noncomputable def boxFacetEmbed (L U : ℝ) (i : Fin 3 ⊕ Fin 3) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let k : Fin 3 := Sum.elim id id i
  let val : ℝ := Sum.elim (fun _ ↦ U) (fun _ ↦ L) i
  { toFun := fun y ↦ WithLp.toLp 2 (@Fin.insertNth 2 (fun _ ↦ ℝ) k val y.ofLp)
    linear :=
      { toFun := fun v ↦ WithLp.toLp 2 (@Fin.insertNth 2 (fun _ ↦ ℝ) k 0 v.ofLp)
        map_add' := fun u v ↦ by
          ext m
          refine @Fin.succAboveCases 2 (fun m ↦
            (@Fin.insertNth 2 (fun _ ↦ ℝ) k 0 (u.ofLp + v.ofLp)) m =
            (@Fin.insertNth 2 (fun _ ↦ ℝ) k 0 u.ofLp) m +
            (@Fin.insertNth 2 (fun _ ↦ ℝ) k 0 v.ofLp) m) k ?_ ?_ m
          · simp
          · intro j; simp
        map_smul' := fun c v ↦ by
          ext m
          refine @Fin.succAboveCases 2 (fun m ↦
            (@Fin.insertNth 2 (fun _ ↦ ℝ) k 0 (c • v.ofLp)) m =
            c * (@Fin.insertNth 2 (fun _ ↦ ℝ) k 0 v.ofLp) m) k ?_ ?_ m
          · simp
          · intro j; simp }
    map_vadd' := fun y v ↦ by
      ext m
      refine @Fin.succAboveCases 2 (fun m ↦
        (@Fin.insertNth 2 (fun _ ↦ ℝ) k val ((v +ᵥ y).ofLp)) m =
        (@Fin.insertNth 2 (fun _ ↦ ℝ) k 0 v.ofLp) m +
        (@Fin.insertNth 2 (fun _ ↦ ℝ) k val y.ofLp) m) k ?_ ?_ m
      · simp
      · intro j; simp }

private lemma boxFacetEmbed_apply (L U : ℝ) (i : Fin 3 ⊕ Fin 3) (y : EuclideanSpace ℝ (Fin 2)) :
    boxFacetEmbed L U i y =
      WithLp.toLp 2 (@Fin.insertNth 2 (fun _ ↦ ℝ) (Sum.elim id id i)
        (Sum.elim (fun _ ↦ U) (fun _ ↦ L) i) y.ofLp) := rfl

private lemma norm_boxFacetEmbed_linear (L U : ℝ) (i : Fin 3 ⊕ Fin 3)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖(boxFacetEmbed L U i).linear v‖ = ‖v‖ := by
  let k : Fin 3 := Sum.elim id id i
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ k]
  simp [boxFacetEmbed, k]

private lemma inner_boxFacetEmbed_normal (L U : ℝ) (i : Fin 3 ⊕ Fin 3)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ⟪boxFacetEmbed L U i y, TauCeti.unitCubeNormal 3 i⟫ = cBox L U i := by
  cases i with
  | inl k =>
    simp [boxFacetEmbed_apply, unitCubeNormal_inl, EuclideanSpace.inner_single_right]
  | inr k =>
    simp [boxFacetEmbed_apply, unitCubeNormal_inr, EuclideanSpace.inner_single_right]

private lemma inner_boxFacetEmbed_linear_normal (L U : ℝ) (i : Fin 3 ⊕ Fin 3)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪(boxFacetEmbed L U i).linear v, TauCeti.unitCubeNormal 3 i⟫ = 0 := by
  cases i with
  | inl k =>
    simp [boxFacetEmbed, unitCubeNormal_inl, EuclideanSpace.inner_single_right]
  | inr k =>
    simp [boxFacetEmbed, unitCubeNormal_inr, EuclideanSpace.inner_single_right]

/-- Planar projection of `boxFacetEmbed L U i` in the rotated facet coordinates. -/
noncomputable def boxFacetProj (L U : ℝ) (i : Fin 3 ⊕ Fin 3) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let Φ := faceRototranslation (TauCeti.norm_unitCubeNormal 3 i) (cBox L U i)
  { toFun := fun y ↦ !₂[(Φ (boxFacetEmbed L U i y)) 0, (Φ (boxFacetEmbed L U i y)) 1]
    linear :=
      { toFun := fun v ↦
          !₂[(Φ.linear ((boxFacetEmbed L U i).linear v)) 0,
             (Φ.linear ((boxFacetEmbed L U i).linear v)) 1]
        map_add' := fun u v ↦ by ext j; fin_cases j <;> simp [map_add]
        map_smul' := fun c v ↦ by ext j; fin_cases j <;> simp [map_smul] }
    map_vadd' := fun y v ↦ by
      ext j
      fin_cases j
      · change (Φ (boxFacetEmbed L U i (v +ᵥ y))) 0 =
          (Φ.linear ((boxFacetEmbed L U i).linear v)) 0 + (Φ (boxFacetEmbed L U i y)) 0
        rw [(boxFacetEmbed L U i).map_vadd, Φ.map_vadd]
        simp [vadd_eq_add]
      · change (Φ (boxFacetEmbed L U i (v +ᵥ y))) 1 =
          (Φ.linear ((boxFacetEmbed L U i).linear v)) 1 + (Φ (boxFacetEmbed L U i y)) 1
        rw [(boxFacetEmbed L U i).map_vadd, Φ.map_vadd]
        simp [vadd_eq_add] }

private lemma boxFacetProj_linear_isometry (L U : ℝ) (i : Fin 3 ⊕ Fin 3) :
    ∀ v : EuclideanSpace ℝ (Fin 2), ‖(boxFacetProj L U i).linear v‖ = ‖v‖ := by
  intro v
  let Φ := faceRototranslation (TauCeti.norm_unitCubeNormal 3 i) (cBox L U i)
  let w := Φ.linear ((boxFacetEmbed L U i).linear v)
  have hw2 : w 2 = 0 := by
    have hrep : w = (faceOrthonormalBasis (TauCeti.norm_unitCubeNormal 3 i)).repr
        ((boxFacetEmbed L U i).linear v) := rfl
    rw [hrep, OrthonormalBasis.repr_apply_apply, faceOrthonormalBasis_two, real_inner_comm]
    exact inner_boxFacetEmbed_linear_normal L U i v
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hnorm_w : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
    change ‖Φ.linearIsometryEquiv ((boxFacetEmbed L U i).linear v)‖ ^ 2 = ‖v‖ ^ 2
    rw [Φ.linearIsometryEquiv.norm_map, norm_boxFacetEmbed_linear]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hw2] at hnorm_w
  simpa [boxFacetProj, w] using hnorm_w

private lemma det_boxFacetProj_ne_zero (L U : ℝ) (i : Fin 3 ⊕ Fin 3) :
    LinearMap.det (boxFacetProj L U i).linear ≠ 0 := by
  have hinj : Function.Injective (boxFacetProj L U i).linear := fun u v h ↦
    sub_eq_zero.mp <| norm_eq_zero.mp <| by
      rw [← boxFacetProj_linear_isometry L U i, map_sub, h, sub_self, norm_zero]
  let e := LinearEquiv.ofInjectiveEndo (boxFacetProj L U i).linear hinj
  have hmul : LinearMap.det e.toLinearMap * LinearMap.det e.symm.toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    have hid : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ e.apply_symm_apply v
    rw [hid, LinearMap.det_id]
  intro h0
  have h0' : LinearMap.det e.toLinearMap = 0 := h0
  rw [h0', zero_mul] at hmul
  exact zero_ne_one hmul

/-- Coordinate-swapping reflection `(y₀, y₁) ↦ (y₁, y₀)` on `ℝ²`. -/
noncomputable def swap2Affine :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun y := !₂[y 1, y 0]
  linear :=
    { toFun v := !₂[v 1, v 0]
      map_add' u v := by ext j; fin_cases j <;> simp
      map_smul' c v := by ext j; fin_cases j <;> simp }
  map_vadd' y v := by ext j; fin_cases j <;> simp

private lemma det_swap2Affine : LinearMap.det swap2Affine.linear = -1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b swap2Affine.linear,
    show LinearMap.toMatrix b b swap2Affine.linear = !![0, 1; 1, 0] by
      ext i j
      simp only [LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
        EuclideanSpace.basisFun_apply]
      fin_cases i <;> fin_cases j <;> simp [swap2Affine],
    Matrix.det_fin_two]
  norm_num

/-- Orientation-corrected planar projection for the `i`-th facet of `[L, U]^3`. -/
noncomputable def boxFacetOrientedProj (L U : ℝ) (i : Fin 3 ⊕ Fin 3) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  if 0 < LinearMap.det (boxFacetProj L U i).linear then boxFacetProj L U i
  else (boxFacetProj L U i).comp swap2Affine

private lemma det_boxFacetOrientedProj_pos (L U : ℝ) (i : Fin 3 ⊕ Fin 3) :
    0 < LinearMap.det (boxFacetOrientedProj L U i).linear := by
  rw [boxFacetOrientedProj]
  split_ifs with h
  · exact h
  · have hneg : LinearMap.det (boxFacetProj L U i).linear < 0 :=
      lt_of_le_of_ne (not_lt.mp h) (det_boxFacetProj_ne_zero L U i)
    change 0 < LinearMap.det ((boxFacetProj L U i).linear.comp swap2Affine.linear)
    rw [LinearMap.det_comp, det_swap2Affine]
    linarith

/-- Affine scaling `[0, 1]^2 → [L, U]^2`, `y ↦ (L + (U - L) y₀, L + (U - L) y₁)`. -/
noncomputable def boxScaleAffine (L U : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun y := !₂[L + (U - L) * y 0, L + (U - L) * y 1]
  linear := (U - L) • LinearMap.id
  map_vadd' y v := by ext j; fin_cases j <;> simp <;> ring

private lemma det_boxScaleAffine_pos {L U : ℝ} (hLU : L < U) :
    0 < LinearMap.det (boxScaleAffine L U).linear := by
  have heq : (boxScaleAffine L U).linear = (U - L) • LinearMap.id := rfl
  rw [heq, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, mul_one]
  exact pow_pos (sub_pos.mpr hLU) 2

private lemma unitSquarePolygon_hull_eq :
    Polygon.unitSquarePolygon.hull ℝ =
      {y : EuclideanSpace ℝ (Fin 2) | ∀ j : Fin 2, 0 ≤ y j ∧ y j ≤ 1} := by
  refine Subset.antisymm ?_ ?_
  · rw [Polygon.hull_def]
    refine convexHull_min ?_ (fun x hx y hy a b ha hb hab j ↦ ?_)
    · rintro _ ⟨k, rfl⟩ j
      fin_cases k <;> fin_cases j <;> simp
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      constructor <;> nlinarith [(hx j).1, (hx j).2, (hy j).1, (hy j).2]
  · intro y hy
    rw [Polygon.hull_def, Polygon.vertexSet_def]
    let w : Fin 4 → ℝ :=
      ![(1 - y 0) * (1 - y 1), y 0 * (1 - y 1), y 0 * y 1, (1 - y 0) * y 1]
    have hw_sum : ∑ k : Fin 4, w k = 1 := by
      simp [w, Fin.sum_univ_four]
      ring
    have hy0 := hy 0
    have hy1 := hy 1
    have hw_nn : ∀ k ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w k := fun k _ ↦ by
      fin_cases k <;> dsimp [w] <;> nlinarith
    have hcomb : Finset.univ.affineCombination ℝ Polygon.unitSquarePolygon.vertices w = y := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_four]
      ext j
      fin_cases j <;> simp [w] <;> ring
    rw [← hcomb]
    exact affineCombination_mem_convexHull hw_nn hw_sum

/-- Explicit 4-gon representing the `i`-th facet of `[L, U]^3` in the rotated facet plane under
`faceRototranslation (TauCeti.norm_unitCubeNormal 3 i) (cBox L U i)`. -/
noncomputable def boxFacePoly (L U : ℝ) (i : Fin 3 ⊕ Fin 3) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  (Polygon.unitSquarePolygon.map (boxScaleAffine L U)).map (boxFacetOrientedProj L U i)

theorem boxFacePoly_def (L U : ℝ) (i : Fin 3 ⊕ Fin 3) :
    boxFacePoly L U i =
      (Polygon.unitSquarePolygon.map (boxScaleAffine L U)).map (boxFacetOrientedProj L U i) := rfl

/-- Each `boxFacePoly L U i` is strictly positively convex under `stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_boxFacePoly {L U : ℝ} (hLU : L < U) (i : Fin 3 ⊕ Fin 3) :
    (boxFacePoly L U i).IsStrictlyPosConvex stdPlaneOrientation := by
  rw [boxFacePoly_def]
  exact (Polygon.isStrictlyPosConvex_unitSquarePolygon.isStrictlyPosConvex_map_affineMap
    (det_boxScaleAffine_pos hLU)).isStrictlyPosConvex_map_affineMap
    (det_boxFacetOrientedProj_pos L U i)

/-- Each `boxFacePoly L U i` is a simple planar polygon over `ℝ`. -/
theorem isSimple_boxFacePoly {L U : ℝ} (hLU : L < U) (i : Fin 3 ⊕ Fin 3) :
    (boxFacePoly L U i).IsSimple ℝ :=
  (isStrictlyPosConvex_boxFacePoly hLU i).isSimple

/-- Exact set equality between the `i`-th facet of `[L, U]^3` and the lifted `enclosedRegion` of
`boxFacePoly L U i`. -/
theorem polyhedronFacet_cBox_eq {L U : ℝ} (hLU : L < U) (i : Fin 3 ⊕ Fin 3) :
    polyhedronFacet (TauCeti.unitCubeNormal 3) (cBox L U) i =
      (faceRototranslation (TauCeti.norm_unitCubeNormal 3 i) (cBox L U i)).symm ''
        (planeEmbed3 '' (boxFacePoly L U i).enclosedRegion) := by
  let Φ := faceRototranslation (TauCeti.norm_unitCubeNormal 3 i) (cBox L U i)
  have henc : (boxFacePoly L U i).enclosedRegion =
      boxFacetOrientedProj L U i '' (boxScaleAffine L U '' Polygon.unitSquarePolygon.hull ℝ) := by
    rw [(isStrictlyPosConvex_boxFacePoly hLU i).enclosedRegion_eq_hull, boxFacePoly_def,
      Polygon.hull_map, Polygon.hull_map]
  have hscale : boxScaleAffine L U '' Polygon.unitSquarePolygon.hull ℝ =
      {y : EuclideanSpace ℝ (Fin 2) | ∀ j : Fin 2, L ≤ y j ∧ y j ≤ U} := by
    rw [unitSquarePolygon_hull_eq]
    ext y
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨z, hz, rfl⟩ j
      have hz0 := hz 0
      have hz1 := hz 1
      fin_cases j <;> simp [boxScaleAffine] <;> constructor <;> nlinarith
    · let z : EuclideanSpace ℝ (Fin 2) := !₂[(y 0 - L) / (U - L), (y 1 - L) / (U - L)]
      have hUL : U - L ≠ 0 := (sub_pos.mpr hLU).ne'
      have hy0 := hy 0
      have hy1 := hy 1
      have hz_mem : ∀ j : Fin 2, 0 ≤ z j ∧ z j ≤ 1 := fun j ↦ by
        fin_cases j <;> dsimp [z]
        · exact ⟨div_nonneg (sub_nonneg.mpr hy0.1) (sub_pos.mpr hLU).le,
            (div_le_one (sub_pos.mpr hLU)).mpr (by linarith [hy0.2])⟩
        · exact ⟨div_nonneg (sub_nonneg.mpr hy1.1) (sub_pos.mpr hLU).le,
            (div_le_one (sub_pos.mpr hLU)).mpr (by linarith [hy1.2])⟩
      refine ⟨z, hz_mem, ?_⟩
      ext j
      fin_cases j <;> simp [boxScaleAffine, z] <;> field_simp [hUL] <;> ring
  have hswap : swap2Affine '' {y : EuclideanSpace ℝ (Fin 2) | ∀ j : Fin 2, L ≤ y j ∧ y j ≤ U} =
      {y : EuclideanSpace ℝ (Fin 2) | ∀ j : Fin 2, L ≤ y j ∧ y j ≤ U} := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨!₂[y 1, y 0], fun j ↦ by fin_cases j <;> simp [hy 0, hy 1], ?_⟩⟩
    · rintro ⟨z, hz, rfl⟩ j
      fin_cases j <;> simp [swap2Affine, hz 0, hz 1]
    · ext j; fin_cases j <;> simp [swap2Affine]
  have hori : boxFacetOrientedProj L U i ''
        {y : EuclideanSpace ℝ (Fin 2) | ∀ j : Fin 2, L ≤ y j ∧ y j ≤ U} =
      boxFacetProj L U i '' {y : EuclideanSpace ℝ (Fin 2) | ∀ j : Fin 2, L ≤ y j ∧ y j ≤ U} := by
    rw [boxFacetOrientedProj]
    split_ifs
    · rfl
    · rw [AffineMap.coe_comp, Set.image_comp, hswap]
  have hproj_lift : ∀ y : EuclideanSpace ℝ (Fin 2),
      Φ.symm (planeEmbed3 (boxFacetProj L U i y)) = boxFacetEmbed L U i y := fun y ↦ by
    have h2 : Φ (boxFacetEmbed L U i y) 2 = 0 := by
      change faceRototranslation (TauCeti.norm_unitCubeNormal 3 i) (cBox L U i)
        (boxFacetEmbed L U i y) 2 = 0
      rw [faceRototranslation_apply_two, inner_boxFacetEmbed_normal, sub_self]
    have hpe : planeEmbed3 (boxFacetProj L U i y) = Φ (boxFacetEmbed L U i y) := by
      ext j
      fin_cases j
      · simp [boxFacetProj, Φ]
      · simp [boxFacetProj, Φ]
      · simpa using h2.symm
    rw [hpe, Φ.symm_apply_apply]
  have hrhs_eq : Φ.symm '' (planeEmbed3 '' (boxFacePoly L U i).enclosedRegion) =
      boxFacetEmbed L U i '' {y : EuclideanSpace ℝ (Fin 2) | ∀ j : Fin 2, L ≤ y j ∧ y j ≤ U} := by
    rw [henc, hscale, hori]
    ext x
    simp only [Set.mem_image]
    exact ⟨by rintro ⟨z, ⟨w, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩; exact ⟨y, hy, (hproj_lift y).symm⟩,
      by rintro ⟨y, hy, rfl⟩; exact ⟨planeEmbed3 (boxFacetProj L U i y),
        ⟨boxFacetProj L U i y, ⟨y, hy, rfl⟩, rfl⟩, hproj_lift y⟩⟩
  rw [hrhs_eq, polyhedronFacet_eq_closedPolyhedron_inter (nonempty_openPolyhedron_cBox hLU),
    closedPolyhedron_cBox]
  let k : Fin 3 := Sum.elim id id i
  let val : ℝ := Sum.elim (fun _ ↦ U) (fun _ ↦ L) i
  have hval : L ≤ val ∧ val ≤ U := by cases i <;> simp [val, hLU.le]
  ext x
  constructor
  · rintro ⟨hxLU, hxi⟩
    have hxk : x k = val := by
      cases i with
      | inl m =>
        simp only [mem_polyhedronHyperplane_iff, unitCubeNormal_inl, cBox_inl,
          EuclideanSpace.inner_single_right, one_mul] at hxi
        exact hxi
      | inr m =>
        simp only [mem_polyhedronHyperplane_iff, unitCubeNormal_inr, cBox_inr,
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
    · refine @Fin.succAboveCases 2 (fun m ↦ L ≤ (boxFacetEmbed L U i y) m ∧
          (boxFacetEmbed L U i y) m ≤ U) k ?_ (fun j ↦ ?_) m
      · simpa [boxFacetEmbed_apply, k, val] using hval
      · simpa [boxFacetEmbed_apply, k] using hy j
    · rw [mem_polyhedronHyperplane_iff]
      exact inner_boxFacetEmbed_normal L U i y

/-- `μHE[2]`-a.e. equivalence for the `i`-th facet of `[L, U]^3`. -/
theorem polyhedronFacet_cBox_ae_eq {L U : ℝ} (hLU : L < U) (i : Fin 3 ⊕ Fin 3) :
    polyhedronFacet (TauCeti.unitCubeNormal 3) (cBox L U) i =ᵐ[μHE[2]]
      (faceRototranslation (TauCeti.norm_unitCubeNormal 3 i) (cBox L U i)).symm ''
        (planeEmbed3 '' (boxFacePoly L U i).enclosedRegion) := by
  rw [polyhedronFacet_cBox_eq hLU i]

/-- **Joint non-vacuity instantiation of `tetrafreeQ_convexPolyhedron` on `[0, 1]^3`**:
verifies every hypothesis on `(TauCeti.unitCubeNormal 3, TauCeti.unitCubeThreshold 3)` and
returns an explicit exact positive PI rule `(ν, Q, w)` with `1 ≤ ν ≤ N_n` and
`quadConditioning w = 1`. -/
theorem unitCube_tetrafreeQ_witness (n : ℕ) :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) :=
      closedPolyhedron (TauCeti.unitCubeNormal 3) (TauCeti.unitCubeThreshold 3)
    ∃ (ν : ℕ) (Q : Fin ν → EuclideanSpace ℝ (Fin 3)) (w : Fin ν → ℝ),
      1 ≤ ν ∧ ν ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧
      (∀ j, Q j ∈ Ω) ∧ (∀ j, 0 < w j) ∧ quadConditioning w = 1 ∧
      ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
        ∫ x in Ω, p x = quadEval Q w p := by
  intro Ω
  have hne :
      (openPolyhedron (TauCeti.unitCubeNormal 3) (TauCeti.unitCubeThreshold 3)).Nonempty :=
    (TauCeti.nonempty_and_isBounded_openPolyhedron_unitCube 3).1
  have hbdd :
      IsBounded (openPolyhedron (TauCeti.unitCubeNormal 3) (TauCeti.unitCubeThreshold 3)) :=
    (TauCeti.nonempty_and_isBounded_openPolyhedron_unitCube 3).2
  have hΩ_ne : Nonempty Ω := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, fun i ↦ (hx i).le⟩⟩
  obtain ⟨P, hP⟩ := TopologicalSpace.exists_dense_seq Ω
  have hface : ∀ i : Fin 3 ⊕ Fin 3,
      polyhedronFacet (TauCeti.unitCubeNormal 3) (TauCeti.unitCubeThreshold 3) i =ᵐ[μHE[2]]
        (faceRototranslation (TauCeti.norm_unitCubeNormal 3 i)
          (TauCeti.unitCubeThreshold 3 i)).symm ''
            (planeEmbed3 '' (boxFacePoly 0 1 i).enclosedRegion) := fun i ↦ by
    simpa only [← cBox_zero_one] using polyhedronFacet_cBox_ae_eq zero_lt_one i
  obtain ⟨_, _, _, _, _, _, ν, Q, w, _, _, _, _, _, _, _, _,
      h1_le, hle_dim, _, hw_pos, hcond, hexact⟩ :=
    tetrafreeQ_convexPolyhedron (TauCeti.norm_unitCubeNormal 3)
      (TauCeti.pairwise_ne_unitCubeNormal 3) (TauCeti.unitCubeThreshold 3) hbdd hne
      (boxFacePoly 0 1) (fun i ↦ isSimple_boxFacePoly zero_lt_one i) hface
      (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_ne_one) n hP
  exact ⟨ν, fun j ↦ (Q j).1, w, h1_le, hle_dim, fun j ↦ (Q j).2, hw_pos, hcond, hexact⟩

/-- **Joint non-vacuity instantiation of `tetrafreeQ_diff_convexPolyhedron`** on
`[0, 3]^3 \ (1, 2)^3`: verifies `[1, 2]^3 ⊆ (0, 3)^3`, `(0, 3)^3 \ [1, 2]^3` nonempty (witnessed by
`(1/2, 1/2, 1/2)`), and all facet representations jointly, returning an explicit exact positive PI
rule `(ν, Q, w)` with `1 ≤ ν ≤ N_n` and `quadConditioning w = 1`. -/
theorem cavityCube_tetrafreeQ_witness (n : ℕ) :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) :=
      closedPolyhedron (TauCeti.unitCubeNormal 3) (cBox 0 3) \
        openPolyhedron (TauCeti.unitCubeNormal 3) (cBox 1 2)
    ∃ (ν : ℕ) (Q : Fin ν → EuclideanSpace ℝ (Fin 3)) (w : Fin ν → ℝ),
      1 ≤ ν ∧ ν ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧
      (∀ j, Q j ∈ Ω) ∧ (∀ j, 0 < w j) ∧ quadConditioning w = 1 ∧
      ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
        ∫ x in Ω, p x = quadEval Q w p := by
  intro Ω
  have hneK : (openPolyhedron (TauCeti.unitCubeNormal 3) (cBox 0 3)).Nonempty :=
    nonempty_openPolyhedron_cBox (by norm_num)
  have hbddK : IsBounded (openPolyhedron (TauCeti.unitCubeNormal 3) (cBox 0 3)) :=
    isBounded_openPolyhedron_cBox 0 3
  have hneH : (openPolyhedron (TauCeti.unitCubeNormal 3) (cBox 1 2)).Nonempty :=
    nonempty_openPolyhedron_cBox (by norm_num)
  have hHK : closedPolyhedron (TauCeti.unitCubeNormal 3) (cBox 1 2) ⊆
      openPolyhedron (TauCeti.unitCubeNormal 3) (cBox 0 3) := by
    rw [closedPolyhedron_cBox, openPolyhedron_cBox]
    intro x hx k
    have hxk := hx k
    exact ⟨by linarith [hxk.1], by linarith [hxk.2]⟩
  have hΩ_ne : Nonempty Ω := by
    refine ⟨⟨!₂[(1 / 2 : ℝ), 1 / 2, 1 / 2], ?_, ?_⟩⟩
    · rw [closedPolyhedron_cBox]
      intro k
      fin_cases k <;> simp <;> norm_num
    · rw [openPolyhedron_cBox]
      intro h
      have h0 := (h 0).1
      simp at h0
      norm_num at h0
  obtain ⟨P, hP⟩ := TopologicalSpace.exists_dense_seq Ω
  obtain ⟨_, _, _, _, _, _, _, _, _, ν, Q, w, _, _, _, _, _, _, _, _, _, _, _,
      h1_le, hle_dim, _, hw_pos, hcond, hexact⟩ :=
    tetrafreeQ_diff_convexPolyhedron (TauCeti.norm_unitCubeNormal 3)
      (TauCeti.pairwise_ne_unitCubeNormal 3) (cBox 0 3) hbddK hneK
      (TauCeti.norm_unitCubeNormal 3) (TauCeti.pairwise_ne_unitCubeNormal 3) (cBox 1 2)
      hneH hHK (boxFacePoly 0 3) (fun i ↦ isSimple_boxFacePoly (by norm_num) i)
      (fun i ↦ polyhedronFacet_cBox_ae_eq (by norm_num) i) (boxFacePoly 1 2)
      (fun j ↦ isSimple_boxFacePoly (by norm_num) j)
      (fun j ↦ polyhedronFacet_cBox_ae_eq (by norm_num) j)
      (fun _ ↦ (0 : ℝ)) (fun _ ↦ (3 : ℝ)) (fun _ ↦ by norm_num) n hP
  exact ⟨ν, fun j ↦ (Q j).1, w, h1_le, hle_dim, fun j ↦ (Q j).2, hw_pos, hcond, hexact⟩

/-- Minimal-bounding-box specialization of `tetrafreeQ_convexPolyhedron` (`lines 233--243`):
automatically constructs `a := boundingBoxLower Ω` and `b := boundingBoxUpper Ω` on
`Ω := closedPolyhedron νf cf`, proving `a i < b i` for all `i`, minimality among all enclosing
coordinate boxes, and the full `tetrafreeQ_convexPolyhedron` conclusion for `(a, b)`. -/
theorem tetrafreeQ_minimalBoundingBox_convexPolyhedron {ι : Type*} [Fintype ι]
    {νf : ι → EuclideanSpace ℝ (Fin 3)} (hνf : ∀ i, ‖νf i‖ = 1)
    (hdist : Pairwise fun i j ↦ νf i ≠ νf j) (cf : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron νf cf)) (hne : (openPolyhedron νf cf).Nonempty)
    {m : ι → ℕ} [∀ i, NeZero (m i)]
    (poly : ∀ i, Polygon (EuclideanSpace ℝ (Fin 2)) (m i)) (hsim : ∀ i, (poly i).IsSimple ℝ)
    (hface : ∀ i, polyhedronFacet νf cf i =ᵐ[μHE[2]]
      (faceRototranslation (hνf i) (cf i)).symm '' (planeEmbed3 '' (poly i).enclosedRegion))
    (n : ℕ) {P : ℕ → closedPolyhedron νf cf} (hP : DenseRange P) :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := closedPolyhedron νf cf
    let a : Fin 3 → ℝ := boundingBoxLower Ω
    let b : Fin 3 → ℝ := boundingBoxUpper Ω
    (∀ i, a i < b i) ∧
    (∀ a' b' : Fin 3 → ℝ,
      Ω ⊆ {x : EuclideanSpace ℝ (Fin 3) | ∀ i, a' i ≤ x i ∧ x i ≤ b' i} →
      ∀ i, a' i ≤ a i ∧ b i ≤ b' i) ∧
    ∃ (ν_face : ι → ℕ) (nodes_face : ∀ i : ι, Fin (ν_face i) → EuclideanSpace ℝ (Fin 3))
      (weights_face : ∀ i : ι, Fin (ν_face i) → ℝ)
      (K : ℕ) (X : Fin K → closedPolyhedron νf cf) (u : EuclideanSpace ℝ (Fin K))
      (ν : ℕ) (Q : Fin ν → closedPolyhedron νf cf) (w : Fin ν → ℝ),
      (∀ i, 1 ≤ ν_face i) ∧
      (∀ i j, nodes_face i j ∈ (faceRototranslation (hνf i) (cf i)).symm ''
        (planeEmbed3 '' (poly i).openEnclosedRegion)) ∧
      (∀ i j, 0 < weights_face i j) ∧
      (∀ α : MultiIndex3 n, chebyshevMoments Ω a b n α =
        ∑ i : ι, (νf i 0) * ∑ j : Fin (ν_face i), weights_face i j *
          MvPolynomial.eval (nodes_face i j).ofLp (prodChebyshevAntideriv a b α.1)) ∧
      (∀ l, X l = P l) ∧
      NNLS.IsPrimalOptimal (chebyshevVandermonde a b n X)ᵀ
        (chebyshevMoments Ω a b n) u ∧
      NNLS.IsKKT (chebyshevVandermonde a b n X)ᵀ
        (chebyshevMoments Ω a b n) u 0 ∧
      WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ u.ofLp) =
        chebyshevMoments Ω a b n ∧
      1 ≤ ν ∧ ν ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧
      (∀ j, Q j ∈ P '' Set.Iio K) ∧ (∀ j, 0 < w j) ∧ quadConditioning w = 1 ∧
      ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
        ∫ x in Ω, p x = ∑ j : Fin ν, w j * p (Q j).1 := by
  intro Ω a b
  have hΩ_comp : IsCompact Ω := isCompact_closedPolyhedron_of_bounded_nonempty hbdd hne
  have hνf0 : ∀ i, νf i ≠ 0 := fun i ↦ norm_ne_zero_iff.mp (hνf i ▸ one_ne_zero)
  have hΩ_int : (interior Ω).Nonempty := by
    rwa [interior_closedPolyhedron hνf0 cf]
  have hab_lt : ∀ i, a i < b i := boundingBoxLower_lt_boundingBoxUpper hΩ_comp hΩ_int
  refine ⟨hab_lt, fun _ _ hsub i ↦ isLeast_boundingBox (hΩ_int.mono interior_subset) hsub i,
    ?_⟩
  exact tetrafreeQ_convexPolyhedron hνf hdist cf hbdd hne poly hsim hface a b
    (fun i ↦ (hab_lt i).ne) n hP

/-- Minimal-bounding-box specialization of `tetrafreeQ_bvDomain` (`lines 233--243`):
automatically constructs `a := boundingBoxLower Ω` and `b := boundingBoxUpper Ω` on a compact
finite-perimeter domain `Ω`, proving `a i < b i` for all `i`, minimality among all enclosing
coordinate boxes, and the full `tetrafreeQ_bvDomain` conclusion for `(a, b)`. -/
theorem tetrafreeQ_minimalBoundingBox_bvDomain {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ_comp : IsCompact Ω) (hΩ_int : (interior Ω).Nonempty)
    (hΩ_reg : closure (interior Ω) = Ω)
    (hΩ_per : TauCeti.perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω < ⊤)
    {νf : ι → EuclideanSpace ℝ (Fin 3)} (hνf : ∀ i, ‖νf i‖ = 1) (cf : ι → ℝ)
    {m : ι → ℕ} [∀ i, NeZero (m i)]
    (poly : ∀ i, Polygon (EuclideanSpace ℝ (Fin 2)) (m i)) (hsim : ∀ i, (poly i).IsSimple ℝ)
    (hmeasure : (TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))
        (Ω.indicator 1)).map Subtype.val =
      ∑ i : ι, (μHE[2]).restrict ((faceRototranslation (hνf i) (cf i)).symm ''
        (planeEmbed3 '' (poly i).enclosedRegion)))
    (hnormal : ∀ i, ∀ᵐ x ∂((μHE[2]).restrict ((faceRototranslation (hνf i) (cf i)).symm ''
        (planeEmbed3 '' (poly i).enclosedRegion))),
      TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω x = νf i)
    (n : ℕ) {P : ℕ → Ω} (hP : DenseRange P) :
    let a : Fin 3 → ℝ := boundingBoxLower Ω
    let b : Fin 3 → ℝ := boundingBoxUpper Ω
    (∀ i, a i < b i) ∧
    (∀ a' b' : Fin 3 → ℝ, Ω ⊆ {x | ∀ i, a' i ≤ x i ∧ x i ≤ b' i} →
      ∀ i, a' i ≤ a i ∧ b i ≤ b' i) ∧
    ∃ (ν_face : ι → ℕ) (nodes_face : ∀ i : ι, Fin (ν_face i) → EuclideanSpace ℝ (Fin 3))
      (weights_face : ∀ i : ι, Fin (ν_face i) → ℝ)
      (K : ℕ) (X : Fin K → Ω) (u : EuclideanSpace ℝ (Fin K))
      (ν : ℕ) (Q : Fin ν → Ω) (w : Fin ν → ℝ),
      (∀ i, 1 ≤ ν_face i) ∧ (∀ i j, 0 < weights_face i j) ∧
      (∀ i j, nodes_face i j ∈ (faceRototranslation (hνf i) (cf i)).symm ''
        (planeEmbed3 '' (poly i).openEnclosedRegion)) ∧
      (∀ α : MultiIndex3 n, chebyshevMoments Ω a b n α =
        ∑ i : ι, (νf i 0) * ∑ j : Fin (ν_face i), weights_face i j *
          MvPolynomial.eval (nodes_face i j).ofLp (prodChebyshevAntideriv a b α.1)) ∧
      (∀ l, X l = P l) ∧
      WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ u.ofLp) = chebyshevMoments Ω a b n ∧
      NNLS.IsPrimalOptimal (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u ∧
      NNLS.IsKKT (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u 0 ∧
      1 ≤ ν ∧ ν ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧
      (∀ j, 0 < w j) ∧ (∀ j, Q j ∈ P '' Set.Iio K) ∧ quadConditioning w = 1 ∧
      ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
        ∫ x in Ω, p x = quadEval (fun j ↦ (Q j).1) w p := by
  intro a b
  have hab_lt : ∀ i, a i < b i := boundingBoxLower_lt_boundingBoxUpper hΩ_comp hΩ_int
  refine ⟨hab_lt, fun _ _ hsub i ↦ isLeast_boundingBox (hΩ_int.mono interior_subset) hsub i,
    ?_⟩
  obtain ⟨ν_face, nodes_face, weights_face, K, X, u, ν, Q, w, h1f, hmemf, hposf, hmom,
      hXP, hu_opt, hu_kkt, hu_eq, h1_le, hle, hQ_mem, hw_pos, hcond, hex⟩ :=
    tetrafreeQ_bvDomain hΩ_comp hΩ_int hΩ_reg hΩ_per hνf cf poly hsim hmeasure hnormal a b
      (fun i ↦ (hab_lt i).ne) n hP
  exact ⟨ν_face, nodes_face, weights_face, K, X, u, ν, Q, w,
    h1f, hposf, hmemf, hmom, hXP, hu_eq, hu_opt, hu_kkt, h1_le, hle, hw_pos, hQ_mem, hcond, hex⟩

end ConcretePolyhedralWitnesses

end

end Papers.arxiv_2211_16620

end
