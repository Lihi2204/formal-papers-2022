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

public import PaperLib.Geometry.Euclidean.Tetrahedron
public import PaperLib.Geometry.Polygon.OrientedArea
public import PaperLib.Geometry.Polygon.SignedArea
public import PaperLib.Geometry.Polygon.Triangulation
public import PaperLib.NumericalAnalysis.Quadrature.SimplexPrism
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2211_16620.ChebyshevMoments

import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace
import Mathlib.Analysis.Convex.Hull
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Rigid Face Rototranslations, Polygonal Surface Quadrature, and Tetrahedral Divergence Reduction

Formalizes Section 2.1 and Remark 2.2 of *TetraFreeQ* (`arXiv:2211.16620v1`) under standard Lean
axioms: rigid 3D face rototranslations and `rotXPi` (Remark 2.1), `μHE[2]` surface measure
pullback, triangulated simple-polygon interior PI quadrature of arbitrary degree `d`, 3D Stroud
tetrahedral quadrature (Remark 2.2), tetrahedral polynomial divergence theorem, and Chebyshev
reduction Eq. `(mc6)`.

## Main declarations

* `planeEmbed3`, `faceOrthonormalBasis`, `faceRototranslation`, `det_faceRototranslation_linear`,
  `rotXPi`, `rotXPiPlane`, `signedArea_map_rotXPiPlane`.
* `setIntegral_euclideanHausdorffMeasure_two_eq`, `integrableOn_euclideanHausdorffMeasure_two_iff`,
  `affinePullbackPoly`, `pullback_quadrature_exact_on_face`.
* `triangleAffineMap`, `integral_convexHull_triangle_eq`,
  `exists_interior_quadrature_simple_polygon`, `exists_face_interior_quadrature`,
  `exists_face_interior_quadrature_deg_succ`.
* `tetAffineMap`, `integral_closedInterior_tetrahedron_eq`,
  `tetrahedron_stroud_interior_quadrature`, `div_theorem_tetrahedron_mvPolynomial`,
  `integral_tetrahedron_prodChebyshev_eq_face_quadrature`.

## Source correspondence & formalization notes

`polyhedra_APNUM.tex` (`arXiv:2211.16620v1`), Section 2.1,
Remark 2.1 (`lines 246–312`), Section 2.2, Remark 2.2 (`lines 401–413`). See
`Papers/arxiv-2211.16620/README.md` (`## Formalization Notes`) and
`Papers/arxiv-2211.16620/Errata.lean` for Section 2.1 Eq. `(mc3)`, lines 261–270, and Remark 2.1.
-/

@[expose] public section

namespace Papers.arxiv_2211_16620

open EuclideanGeometry Filter MeasureTheory MvPolynomial Set
open scoped EuclideanGeometry Matrix Real RealInnerProductSpace

/-! ### 1. Planar Embedding, Rigid 3D Rototranslation, and Remark 2.1's `rotXPi` -/

section Rototranslation

/-- Isometric embedding `EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def planeEmbed3 : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun y := !₂[y 0, y 1, 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two]
theorem planeEmbed3_def (y : EuclideanSpace ℝ (Fin 2)) : planeEmbed3 y = !₂[y 0, y 1, 0] := rfl
@[simp, grind =] theorem planeEmbed3_apply_zero (y : EuclideanSpace ℝ (Fin 2)) :
    planeEmbed3 y 0 = y 0 := rfl
@[simp, grind =] theorem planeEmbed3_apply_one (y : EuclideanSpace ℝ (Fin 2)) :
    planeEmbed3 y 1 = y 1 := rfl
@[simp, grind =] theorem planeEmbed3_apply_two (y : EuclideanSpace ℝ (Fin 2)) :
    planeEmbed3 y 2 = 0 := rfl
theorem range_planeEmbed3 : Set.range planeEmbed3 = {z : EuclideanSpace ℝ (Fin 3) | z 2 = 0} := by
  ext z; refine ⟨by rintro ⟨y, rfl⟩; simp, fun hz ↦ ⟨!₂[z 0, z 1], ?_⟩⟩
  ext i; fin_cases i <;> simp [hz.out]
private lemma inner_toLp2_fin3 (u v : Fin 3 → ℝ) : ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫ = u ⬝ᵥ v := by
  rw [PiLp.inner_apply, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [RCLike.inner_apply, conj_trivial, mul_comm]
private lemma dot_self_eq_one {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    n.ofLp ⬝ᵥ n.ofLp = 1 := by
  rw [← inner_toLp2_fin3]; change ⟪n, n⟫ = 1; rw [real_inner_self_eq_norm_sq, hn, one_pow]

/-- Auxiliary seed vector not collinear with `n`. -/
noncomputable def auxSeedVec (n : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if |n 0| ≤ 3 / 4 then ![1, 0, 0] else ![0, 1, 0]
/-- First tangent unit vector in the plane perpendicular to `n`. -/
noncomputable def rotBasisVec0 (n : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let v := auxSeedVec n ⨯₃ n; (Real.sqrt (v ⬝ᵥ v))⁻¹ • v
/-- Second tangent unit vector `n ⨯₃ rotBasisVec0 n` completing a right-handed frame. -/
noncomputable def rotBasisVec1 (n : Fin 3 → ℝ) : Fin 3 → ℝ := n ⨯₃ rotBasisVec0 n
private lemma auxSeedCross_dot_pos {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    0 < (auxSeedVec n ⨯₃ n) ⬝ᵥ (auxSeedVec n ⨯₃ n) := by
  have hsq : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn
  rw [auxSeedVec]; split_ifs with h
  · have h9 : n 0 ^ 2 ≤ 9 / 16 := by nlinarith [sq_abs (n 0), abs_nonneg (n 0)]
    have hval : ((![1, 0, 0] : Fin 3 → ℝ) ⨯₃ n) ⬝ᵥ (![1, 0, 0] ⨯₃ n) = n 1 ^ 2 + n 2 ^ 2 := by
      rw [cross_apply, dotProduct, Fin.sum_univ_three]; simp; ring
    linarith
  · have hlt : 3 / 4 < |n 0| := lt_of_not_ge h
    have h9 : 9 / 16 < n 0 ^ 2 := by nlinarith [sq_abs (n 0), abs_nonneg (n 0)]
    have hval : ((![0, 1, 0] : Fin 3 → ℝ) ⨯₃ n) ⬝ᵥ (![0, 1, 0] ⨯₃ n) = n 0 ^ 2 + n 2 ^ 2 := by
      rw [cross_apply, dotProduct, Fin.sum_univ_three]; simp; ring
    nlinarith [sq_nonneg (n 2)]
private lemma rotBasis_dot_identities {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    rotBasisVec0 n ⬝ᵥ rotBasisVec0 n = 1 ∧ rotBasisVec1 n ⬝ᵥ rotBasisVec1 n = 1 ∧
    n ⬝ᵥ rotBasisVec0 n = 0 ∧ n ⬝ᵥ rotBasisVec1 n = 0 ∧
    rotBasisVec0 n ⬝ᵥ rotBasisVec1 n = 0 ∧ Matrix.det ![rotBasisVec0 n, rotBasisVec1 n, n] = 1 := by
  set v := auxSeedVec n ⨯₃ n; have hv_pos : 0 < v ⬝ᵥ v := auxSeedCross_dot_pos hn
  have hsqrt_ne : Real.sqrt (v ⬝ᵥ v) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
  have h00 : rotBasisVec0 n ⬝ᵥ rotBasisVec0 n = 1 := by
    have hv : auxSeedVec n ⨯₃ n = v := rfl
    rw [rotBasisVec0, hv, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    field_simp [hsqrt_ne]; rw [Real.sq_sqrt hv_pos.le]
  have hn0 : n ⬝ᵥ rotBasisVec0 n = 0 := by simp [rotBasisVec0, dotProduct_smul]
  have hn1 : n ⬝ᵥ rotBasisVec1 n = 0 := by rw [rotBasisVec1, dot_self_cross]
  have h01 : rotBasisVec0 n ⬝ᵥ rotBasisVec1 n = 0 := by simp [rotBasisVec1]
  have h11 : rotBasisVec1 n ⬝ᵥ rotBasisVec1 n = 1 := by
    rw [rotBasisVec1, cross_dot_cross, hn, h00, hn0, dotProduct_comm (rotBasisVec0 n) n, hn0]; ring
  have hdet : Matrix.det ![rotBasisVec0 n, rotBasisVec1 n, n] = 1 := by
    rw [← triple_product_eq_det, triple_product_permutation, ← rotBasisVec1, h11]
  exact ⟨h00, h11, hn0, hn1, h01, hdet⟩

/-- Frame vector family `(rotBasisVec0 n.ofLp, rotBasisVec1 n.ofLp, n)`. -/
noncomputable def faceBasisVecs (n : EuclideanSpace ℝ (Fin 3)) : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 (rotBasisVec0 n.ofLp), WithLp.toLp 2 (rotBasisVec1 n.ofLp), n]
lemma faceBasisVecs_orthonormal {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    Orthonormal ℝ (faceBasisVecs n) := by
  have hd := rotBasis_dot_identities (dot_self_eq_one hn)
  have hL : ∀ u : Fin 3 → ℝ, ⟪WithLp.toLp 2 u, n⟫ = u ⬝ᵥ n.ofLp := fun u ↦ inner_toLp2_fin3 u _
  have hR : ∀ u : Fin 3 → ℝ, ⟪n, WithLp.toLp 2 u⟫ = n.ofLp ⬝ᵥ u := fun u ↦ inner_toLp2_fin3 _ u
  rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;> dsimp [faceBasisVecs]
  · rw [inner_toLp2_fin3]; exact hd.1
  · rw [inner_toLp2_fin3]; exact hd.2.2.2.2.1
  · rw [hL, dotProduct_comm]; exact hd.2.2.1
  · rw [inner_toLp2_fin3, dotProduct_comm]; exact hd.2.2.2.2.1
  · rw [inner_toLp2_fin3]; exact hd.2.1
  · rw [hL, dotProduct_comm]; exact hd.2.2.2.1
  · rw [hR]; exact hd.2.2.1
  · rw [hR]; exact hd.2.2.2.1
  · rw [real_inner_self_eq_norm_sq, hn, one_pow]
lemma faceBasisVecs_span {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    ⊤ ≤ Submodule.span ℝ (Set.range (faceBasisVecs n)) := by
  refine Eq.ge (Submodule.eq_top_of_finrank_eq ?_)
  rw [finrank_span_eq_card (Orthonormal.linearIndependent (faceBasisVecs_orthonormal hn)),
    Fintype.card_fin, finrank_euclideanSpace_fin]

/-- Explicit right-handed orthonormal basis `(e₀, e₁, n)` adapted to a unit vector `n`. -/
noncomputable def faceOrthonormalBasis {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  OrthonormalBasis.mk (faceBasisVecs_orthonormal hn) (faceBasisVecs_span hn)
theorem faceOrthonormalBasis_def {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    faceOrthonormalBasis hn =
      OrthonormalBasis.mk (faceBasisVecs_orthonormal hn) (faceBasisVecs_span hn) := rfl
@[simp, grind =] theorem faceOrthonormalBasis_two {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    faceOrthonormalBasis hn 2 = n := by simp [faceOrthonormalBasis_def, faceBasisVecs]

/-- Rigid affine isometry `x ↦ (faceOrthonormalBasis hn).repr (x - c • n)` mapping
`{x | ⟪x, n⟫ = c}` onto `{z | z 2 = 0}` with determinant `1`. -/
noncomputable def faceRototranslation {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (c : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (AffineIsometryEquiv.vaddConst ℝ (-(c • n))).trans
    (faceOrthonormalBasis hn).repr.toAffineIsometryEquiv
theorem faceRototranslation_def {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (c : ℝ) :
    faceRototranslation hn c = (AffineIsometryEquiv.vaddConst ℝ (-(c • n))).trans
      (faceOrthonormalBasis hn).repr.toAffineIsometryEquiv := rfl
@[simp, grind =] theorem faceRototranslation_apply {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    faceRototranslation hn c x = (faceOrthonormalBasis hn).repr (x - c • n) := by
  simp [faceRototranslation_def, vadd_eq_add, sub_eq_add_neg]
@[simp, grind =] theorem faceRototranslation_symm_apply {n : EuclideanSpace ℝ (Fin 3)}
    (hn : ‖n‖ = 1) (c : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    (faceRototranslation hn c).symm z = c • n + (faceOrthonormalBasis hn).repr.symm z := by
  apply (faceRototranslation hn c).injective; simp [faceRototranslation_apply, add_sub_cancel_left]
theorem faceRototranslation_apply_two {n : EuclideanSpace ℝ (Fin 3)}
    (hn : ‖n‖ = 1) (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    faceRototranslation hn c x 2 = ⟪x, n⟫ - c := by
  rw [faceRototranslation_apply, OrthonormalBasis.repr_apply_apply, faceOrthonormalBasis_two,
    inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one,
    real_inner_comm]
theorem faceRototranslation_linear_apply_normal {n : EuclideanSpace ℝ (Fin 3)}
    (hn : ‖n‖ = 1) (c : ℝ) :
    (faceRototranslation hn c).linear n = EuclideanSpace.single 2 1 := by
  change (faceOrthonormalBasis hn).repr n = EuclideanSpace.single 2 1
  have h2 : (faceOrthonormalBasis hn).repr (faceOrthonormalBasis hn 2) =
      EuclideanSpace.single 2 1 := by rw [OrthonormalBasis.repr_self]
  rwa [faceOrthonormalBasis_two] at h2

/-- The linear part of `faceRototranslation hn c` is orientation-preserving (`det = 1`). -/
theorem det_faceRototranslation_linear {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (c : ℝ) :
    LinearMap.det ((faceRototranslation hn c).linear :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 := by
  let L := (faceOrthonormalBasis hn).repr.toLinearMap
  let R := (faceOrthonormalBasis hn).repr.symm.toLinearMap
  have hdet_mul : LinearMap.det L * LinearMap.det R = 1 := by
    rw [← LinearMap.det_comp, show L.comp R = LinearMap.id by ext v; simp [L, R], LinearMap.det_id]
  have hdet_R : LinearMap.det R = 1 := by
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b R, ← Matrix.det_transpose]
    have hmat : (LinearMap.toMatrix b b R)ᵀ =
        ![rotBasisVec0 n.ofLp, rotBasisVec1 n.ofLp, n.ofLp] := by
      ext i j; simp only [Matrix.transpose_apply, LinearMap.toMatrix_apply, b,
        OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      change ((faceOrthonormalBasis hn).repr.symm (EuclideanSpace.single i (1 : ℝ))).ofLp j = _
      rw [OrthonormalBasis.repr_symm_single, faceOrthonormalBasis_def, OrthonormalBasis.coe_mk]
      fin_cases i <;> rfl
    rw [hmat, (rotBasis_dot_identities (dot_self_eq_one hn)).2.2.2.2.2]
  change LinearMap.det L = 1; nlinarith
theorem image_faceRototranslation_hyperplane {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (c : ℝ) :
    faceRototranslation hn c '' {x : EuclideanSpace ℝ (Fin 3) | ⟪x, n⟫ = c} =
      {z : EuclideanSpace ℝ (Fin 3) | z 2 = 0} := by
  ext z; refine ⟨?_, fun hz ↦ ⟨(faceRototranslation hn c).symm z, ?_, by simp⟩⟩
  · rintro ⟨x, hx, rfl⟩; change faceRototranslation hn c x 2 = 0
    rw [faceRototranslation_apply_two, hx.out, sub_self]
  · have h2 := faceRototranslation_apply_two hn c ((faceRototranslation hn c).symm z)
    simp only [AffineIsometryEquiv.apply_symm_apply, hz.out] at h2
    change ⟪(faceRototranslation hn c).symm z, n⟫ = c; linarith
theorem symm_image_faceRototranslation_plane {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (c : ℝ) :
    (faceRototranslation hn c).symm '' {z : EuclideanSpace ℝ (Fin 3) | z 2 = 0} =
      {x : EuclideanSpace ℝ (Fin 3) | ⟪x, n⟫ = c} := by
  rw [← image_faceRototranslation_hyperplane hn c, ← Set.image_comp,
    show ((faceRototranslation hn c).symm ∘ faceRototranslation hn c) = id from
      funext (faceRototranslation hn c).symm_apply_apply, Set.image_id]
theorem symm_image_faceRototranslation_planeEmbed3 {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (c : ℝ) :
    (fun y : EuclideanSpace ℝ (Fin 2) ↦ (faceRototranslation hn c).symm (planeEmbed3 y)) ''
        Set.univ =
      {x : EuclideanSpace ℝ (Fin 3) | ⟪x, n⟫ = c} := by
  rw [Set.image_univ, show (fun y ↦ (faceRototranslation hn c).symm (planeEmbed3 y)) =
    (faceRototranslation hn c).symm ∘ planeEmbed3 from rfl,
    Set.range_comp, range_planeEmbed3, symm_image_faceRototranslation_plane]

/-- Rotation by `π` about the `x`-axis in `EuclideanSpace ℝ (Fin 3)`, `(x, y, z) ↦ (x, -y, -z)`. -/
noncomputable def rotXPi : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := !₂[v 0, -v 1, -v 2]
  invFun v := !₂[v 0, -v 1, -v 2]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp
  norm_map' v := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
theorem rotXPi_def (v : EuclideanSpace ℝ (Fin 3)) : rotXPi v = !₂[v 0, -v 1, -v 2] := rfl
@[simp, grind =] theorem rotXPi_apply_zero (v : EuclideanSpace ℝ (Fin 3)) : rotXPi v 0 = v 0 := rfl
@[simp, grind =] theorem rotXPi_apply_one (v : EuclideanSpace ℝ (Fin 3)) : rotXPi v 1 = -v 1 := rfl
@[simp, grind =] theorem rotXPi_apply_two (v : EuclideanSpace ℝ (Fin 3)) : rotXPi v 2 = -v 2 := rfl
theorem det_rotXPi :
    LinearMap.det (rotXPi.toLinearMap :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b rotXPi.toLinearMap,
    show LinearMap.toMatrix b b rotXPi.toLinearMap =
      !![1, 0, 0; 0, -1, 0; 0, 0, -1] by
        ext i j; simp only [LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
          EuclideanSpace.basisFun_apply]
        fin_cases i <;> fin_cases j <;> simp [rotXPi_def],
    Matrix.det_fin_three]; norm_num
@[simp] theorem rotXPi_single_two :
    rotXPi (EuclideanSpace.single 2 (1 : ℝ)) = -EuclideanSpace.single 2 (1 : ℝ) := by
  ext i; fin_cases i <;> simp [rotXPi_def]
@[simp] theorem rotXPi_neg_single_two :
    rotXPi (-EuclideanSpace.single 2 (1 : ℝ)) = EuclideanSpace.single 2 (1 : ℝ) := by
  ext i; fin_cases i <;> simp [rotXPi_def]

/-- Restriction of `rotXPi` to `EuclideanSpace ℝ (Fin 2)`, `(x, y) ↦ (x, -y)`. -/
noncomputable def rotXPiPlane : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun y := !₂[y 0, -y 1]
  invFun y := !₂[y 0, -y 1]
  left_inv y := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c y := by ext i; fin_cases i <;> simp
  norm_map' y := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
theorem rotXPiPlane_def (y : EuclideanSpace ℝ (Fin 2)) : rotXPiPlane y = !₂[y 0, -y 1] := rfl
@[simp, grind =] theorem rotXPiPlane_apply_zero (y : EuclideanSpace ℝ (Fin 2)) :
    rotXPiPlane y 0 = y 0 := rfl
@[simp, grind =] theorem rotXPiPlane_apply_one (y : EuclideanSpace ℝ (Fin 2)) :
    rotXPiPlane y 1 = -y 1 := rfl
@[simp] theorem planeEmbed3_rotXPiPlane (y : EuclideanSpace ℝ (Fin 2)) :
    planeEmbed3 (rotXPiPlane y) = rotXPi (planeEmbed3 y) := by ext i; fin_cases i <;> simp
theorem det_rotXPiPlane :
    LinearMap.det (rotXPiPlane.toLinearMap :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = -1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b rotXPiPlane.toLinearMap,
    show LinearMap.toMatrix b b rotXPiPlane.toLinearMap = !![1, 0; 0, -1] by
      ext i j; simp only [LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
        EuclideanSpace.basisFun_apply]
      fin_cases i <;> fin_cases j <;> simp [rotXPiPlane_def], Matrix.det_fin_two]; norm_num

/-- Reflection `(x, y) ↦ (x, -y)` induced by `rotXPi` negates planar signed area (Remark 2.1). -/
theorem signedArea_map_rotXPiPlane {m : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) :
    (poly.map rotXPiPlane.toLinearMap.toAffineMap).signedArea stdPlaneOrientation =
      -poly.signedArea stdPlaneOrientation := by
  rw [Polygon.signedArea_map_affineMap]
  change LinearMap.det rotXPiPlane.toLinearMap * poly.signedArea stdPlaneOrientation = _
  rw [det_rotXPiPlane]; ring

end Rototranslation

/-! ### 2. Surface Hausdorff Measure Bridge (`μHE[2]` ↔ Planar `volume`) and ADE `d` Pullback -/

section SurfaceMeasureBridge

/-- Linear isometry equivalence `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] (ℝ ∙ n)ᗮ`. -/
noncomputable def planeToOrthEquiv {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] (ℝ ∙ n)ᗮ where
  toFun y := ⟨(faceOrthonormalBasis hn).repr.symm (planeEmbed3 y), by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    have h2 : ⟪(faceOrthonormalBasis hn).repr.symm (planeEmbed3 y), faceOrthonormalBasis hn 2⟫ =
        0 := by
      have h1 := ((faceOrthonormalBasis hn).repr.inner_map_map
        ((faceOrthonormalBasis hn).repr.symm (planeEmbed3 y)) (faceOrthonormalBasis hn 2)).symm
      rw [LinearIsometryEquiv.apply_symm_apply, OrthonormalBasis.repr_self,
        EuclideanSpace.inner_single_right] at h1; simpa using h1
    rwa [faceOrthonormalBasis_two] at h2⟩
  invFun w := !₂[((faceOrthonormalBasis hn).repr w.1) 0, ((faceOrthonormalBasis hn).repr w.1) 1]
  left_inv y := by ext i; fin_cases i <;> simp
  right_inv w := by
    ext i; have h2 : ((faceOrthonormalBasis hn).repr w.1) 2 = 0 := by
      rw [OrthonormalBasis.repr_apply_apply, faceOrthonormalBasis_two]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
    have hpe : planeEmbed3 !₂[((faceOrthonormalBasis hn).repr w.1) 0,
        ((faceOrthonormalBasis hn).repr w.1) 1] = (faceOrthonormalBasis hn).repr w.1 := by
      ext j; fin_cases j <;> simp [h2]
    change ((faceOrthonormalBasis hn).repr.symm _).ofLp i = w.1.ofLp i
    rw [hpe, LinearIsometryEquiv.symm_apply_apply]
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
  norm_map' y := by dsimp; rw [LinearIsometryEquiv.norm_map, planeEmbed3.norm_map]
theorem planeToOrthEquiv_coe_apply {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ((planeToOrthEquiv hn y : (ℝ ∙ n)ᗮ) : EuclideanSpace ℝ (Fin 3)) =
      (faceOrthonormalBasis hn).repr.symm (planeEmbed3 y) := rfl
private lemma restrict_hausdorff_two_eq_map {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (c : ℝ)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ {x : EuclideanSpace ℝ (Fin 3) | ⟪x, n⟫ = c}) :
    (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict S =
      (volume.restrict {y : EuclideanSpace ℝ (Fin 2) |
          (faceRototranslation hn c).symm (planeEmbed3 y) ∈ S}).map
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (faceRototranslation hn c).symm (planeEmbed3 y)) := by
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun y ↦ (faceRototranslation hn c).symm (planeEmbed3 y)
  have hψ_cont : Continuous ψ :=
    (faceRototranslation hn c).symm.continuous.comp planeEmbed3.continuous
  have hτ := TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hn c
  rw [finrank_euclideanSpace_fin] at hτ
  have hψ_eq : ψ = (fun w : (ℝ ∙ n)ᗮ ↦ c • n + (w : EuclideanSpace ℝ (Fin 3))) ∘
      planeToOrthEquiv hn := by
    ext y i; dsimp only [ψ, Function.comp_apply]; rw [faceRototranslation_symm_apply]; rfl
  have hrest_H : (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict
      {x : EuclideanSpace ℝ (Fin 3) | ⟪x, n⟫ = c} = volume.map ψ := by
    change μHE[3 - 1].restrict {x : EuclideanSpace ℝ (Fin 3) | ⟪x, n⟫ = c} = volume.map ψ
    rw [hτ, (planeToOrthEquiv hn).measurePreserving.map_eq.symm, Measure.map_map
      (by fun_prop : Continuous fun w : (ℝ ∙ n)ᗮ ↦
        c • n + (w : EuclideanSpace ℝ (Fin 3))).measurable
      (planeToOrthEquiv hn).continuous.measurable, ← hψ_eq]
  have hS_inter : (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict S =
      ((μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict
        {x : EuclideanSpace ℝ (Fin 3) | ⟪x, n⟫ = c}).restrict S := by
    rw [Measure.restrict_restrict hS_meas, Set.inter_eq_left.mpr hS_sub]
  rw [hS_inter, hrest_H, Measure.restrict_map hψ_cont.measurable hS_meas]; rfl
private lemma isometry_rototranslation_symm_planeEmbed3 {n : EuclideanSpace ℝ (Fin 3)}
    (hn : ‖n‖ = 1) (c : ℝ) :
    Isometry (fun y ↦ (faceRototranslation hn c).symm (planeEmbed3 y)) :=
  (faceRototranslation hn c).symm.isometry.comp planeEmbed3.isometry

/-- **Surface integral bridge (`μHE[2]` ↔ planar `volume`)**. -/
theorem setIntegral_euclideanHausdorffMeasure_two_eq {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (c : ℝ) {S : Set (EuclideanSpace ℝ (Fin 3))} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ {x : EuclideanSpace ℝ (Fin 3) | ⟪x, n⟫ = c})
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ∫ x in S, g x ∂μHE[2] =
      ∫ y in {y : EuclideanSpace ℝ (Fin 2) |
          (faceRototranslation hn c).symm (planeEmbed3 y) ∈ S},
        g ((faceRototranslation hn c).symm (planeEmbed3 y)) := by
  rw [restrict_hausdorff_two_eq_map hn c hS_meas hS_sub, (isometry_rototranslation_symm_planeEmbed3
    hn c).isClosedEmbedding.measurableEmbedding.integral_map]

/-- Surface `IntegrableOn` equivalence between `S ⊆ {x | ⟪x, n⟫ = c}` and planar pullback. -/
theorem integrableOn_euclideanHausdorffMeasure_two_iff {n : EuclideanSpace ℝ (Fin 3)}
    (hn : ‖n‖ = 1) (c : ℝ) {S : Set (EuclideanSpace ℝ (Fin 3))} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ {x : EuclideanSpace ℝ (Fin 3) | ⟪x, n⟫ = c})
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IntegrableOn g S μHE[2] ↔
      IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦
          g ((faceRototranslation hn c).symm (planeEmbed3 y)))
        {y : EuclideanSpace ℝ (Fin 2) |
          (faceRototranslation hn c).symm (planeEmbed3 y) ∈ S} volume := by
  change Integrable g ((μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict S) ↔ _
  rw [restrict_hausdorff_two_eq_map hn c hS_meas hS_sub, (isometry_rototranslation_symm_planeEmbed3
    hn c).isClosedEmbedding.measurableEmbedding.integrable_map_iff]; rfl

/-- Surface integral over `(faceRototranslation hn c).symm '' (planeEmbed3 '' Fstar)`. -/
theorem setIntegral_euclideanHausdorffMeasure_two_image {n : EuclideanSpace ℝ (Fin 3)}
    (hn : ‖n‖ = 1) (c : ℝ) {Fstar : Set (EuclideanSpace ℝ (Fin 2))}
    (hF_meas : MeasurableSet Fstar) (g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ∫ x in (faceRototranslation hn c).symm '' (planeEmbed3 '' Fstar), g x ∂μHE[2] =
      ∫ y in Fstar, g ((faceRototranslation hn c).symm (planeEmbed3 y)) := by
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun y ↦ (faceRototranslation hn c).symm (planeEmbed3 y)
  have hiso := isometry_rototranslation_symm_planeEmbed3 hn c
  have hS_eq : (faceRototranslation hn c).symm '' (planeEmbed3 '' Fstar) = ψ '' Fstar := by
    ext x; simp [ψ]
  have hS_sub : ψ '' Fstar ⊆ {x : EuclideanSpace ℝ (Fin 3) | ⟪x, n⟫ = c} := by
    rintro x ⟨y, _, rfl⟩
    rw [← symm_image_faceRototranslation_planeEmbed3 hn c]; exact ⟨y, Set.mem_univ y, rfl⟩
  rw [hS_eq, setIntegral_euclideanHausdorffMeasure_two_eq hn c
      (hiso.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr hF_meas) hS_sub g,
    show {y : EuclideanSpace ℝ (Fin 2) | ψ y ∈ ψ '' Fstar} = Fstar from
      Set.ext fun y ↦ hiso.injective.mem_set_image]

/-- Algebraic pullback of `p : MvPolynomial (Fin k) ℝ` along `A : (Fin m → ℝ) →ᵃ[ℝ] (Fin k → ℝ)`. -/
noncomputable def affinePullbackPoly {m k : ℕ} (A : (Fin m → ℝ) →ᵃ[ℝ] (Fin k → ℝ))
    (p : MvPolynomial (Fin k) ℝ) : MvPolynomial (Fin m) ℝ :=
  MvPolynomial.bind₁ (fun i : Fin k ↦ MvPolynomial.C (A 0 i) +
    ∑ j : Fin m, MvPolynomial.C (A.linear (Pi.single j 1) i) * MvPolynomial.X j) p
theorem affinePullbackPoly_def {m k : ℕ} (A : (Fin m → ℝ) →ᵃ[ℝ] (Fin k → ℝ))
    (p : MvPolynomial (Fin k) ℝ) :
    affinePullbackPoly A p = MvPolynomial.bind₁ (fun i : Fin k ↦ MvPolynomial.C (A 0 i) +
      ∑ j : Fin m, MvPolynomial.C (A.linear (Pi.single j 1) i) * MvPolynomial.X j) p := rfl
@[simp, grind =] theorem eval_affinePullbackPoly {m k : ℕ} (A : (Fin m → ℝ) →ᵃ[ℝ] (Fin k → ℝ))
    (p : MvPolynomial (Fin k) ℝ) (y : Fin m → ℝ) :
    MvPolynomial.eval y (affinePullbackPoly A p) = MvPolynomial.eval (A y) p := by
  let L : Fin k → MvPolynomial (Fin m) ℝ := fun i ↦ MvPolynomial.C (A 0 i) +
    ∑ j : Fin m, MvPolynomial.C (A.linear (Pi.single j 1) i) * MvPolynomial.X j
  have hL : ∀ i : Fin k, MvPolynomial.eval₂Hom (RingHom.id ℝ) y (L i) = A y i := fun i ↦ by
    have hy : y = ∑ j : Fin m, y j • Pi.single j (1 : ℝ) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    have hA : A y = A 0 + A.linear y := by
      have h := A.map_vadd (0 : Fin m → ℝ) y
      rw [vadd_eq_add, add_zero] at h; rw [h, vadd_eq_add, add_comm]
    rw [hA, Pi.add_apply]; conv_rhs => rw [hy, map_sum]
    change MvPolynomial.eval y (L i) = _
    simp only [L, map_add, map_sum, map_mul, eval_C, eval_X, Finset.sum_apply]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  change MvPolynomial.eval₂Hom (RingHom.id ℝ) y (MvPolynomial.bind₁ L p) =
    MvPolynomial.eval₂Hom (RingHom.id ℝ) (A y) p
  rw [MvPolynomial.eval₂Hom_bind₁, _root_.funext hL]
theorem totalDegree_affinePullbackPoly_le {m k : ℕ} (A : (Fin m → ℝ) →ᵃ[ℝ] (Fin k → ℝ))
    (p : MvPolynomial (Fin k) ℝ) : (affinePullbackPoly A p).totalDegree ≤ p.totalDegree := by
  let L : Fin k → MvPolynomial (Fin m) ℝ := fun i ↦ MvPolynomial.C (A 0 i) +
    ∑ j : Fin m, MvPolynomial.C (A.linear (Pi.single j 1) i) * MvPolynomial.X j
  have hL_deg : ∀ i : Fin k, (L i).totalDegree ≤ 1 := fun i ↦
    (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
      (MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
        (MvPolynomial.totalDegree_mul _ _).trans (by simp)))
  change (MvPolynomial.bind₁ L p).totalDegree ≤ p.totalDegree
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, map_finsuppProd]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd d.support _).trans ?_
  calc ∑ i ∈ d.support, (MvPolynomial.bind₁ L (MvPolynomial.X i ^ d i)).totalDegree
      ≤ ∑ i ∈ d.support, d i * 1 := Finset.sum_le_sum fun i _ ↦ by
          rw [map_pow, MvPolynomial.bind₁_X_right]
          exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hL_deg i))
    _ = d.sum (fun _ e ↦ e) := by simp [Finsupp.sum]
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hd

/-- Coordinate affine map `(Fin 2 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ)` for rotated face plane. -/
noncomputable def facePlaneToCoordAffine {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (c : ℝ) :
    (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) where
  toFun y := ((faceRototranslation hn c).symm (planeEmbed3 (WithLp.toLp 2 y))).ofLp
  linear :=
    { toFun y := ((faceOrthonormalBasis hn).repr.symm (planeEmbed3 (WithLp.toLp 2 y))).ofLp
      map_add' x y := by
        rw [show (WithLp.toLp 2 (x + y) : EuclideanSpace ℝ (Fin 2)) =
          WithLp.toLp 2 x + WithLp.toLp 2 y from rfl, map_add, map_add]; rfl
      map_smul' a y := by
        rw [show (WithLp.toLp 2 (a • y) : EuclideanSpace ℝ (Fin 2)) =
          a • WithLp.toLp 2 y from rfl, map_smul, map_smul]; rfl }
  map_vadd' y v := by
    ext i; simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, faceRototranslation_symm_apply]
    rw [show (WithLp.toLp 2 (v + y) : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 v + WithLp.toLp 2 y from rfl, map_add, map_add]
    simp only [WithLp.ofLp_add, Pi.add_apply]; ring

/-- **ADE `d` pullback theorem (Remark 2.1)**. -/
theorem pullback_quadrature_exact_on_face {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (c : ℝ)
    {Fstar : Set (EuclideanSpace ℝ (Fin 2))} (hF_meas : MeasurableSet Fstar) {d ν : ℕ}
    {nodes : Fin ν → EuclideanSpace ℝ (Fin 2)} {weights : Fin ν → ℝ}
    (hexact : ∀ P : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ d →
      ∫ y in Fstar, MvPolynomial.eval y.ofLp P =
        ∑ j : Fin ν, weights j * MvPolynomial.eval (nodes j).ofLp P)
    (p : MvPolynomial (Fin 3) ℝ) (hp : p.totalDegree ≤ d) :
    ∫ x in (faceRototranslation hn c).symm '' (planeEmbed3 '' Fstar),
        MvPolynomial.eval x.ofLp p ∂μHE[2] =
      ∑ j : Fin ν, weights j *
        MvPolynomial.eval ((faceRototranslation hn c).symm (planeEmbed3 (nodes j))).ofLp p := by
  let P := affinePullbackPoly (facePlaneToCoordAffine hn c) p
  have hP_eval : ∀ y : EuclideanSpace ℝ (Fin 2), MvPolynomial.eval y.ofLp P =
      MvPolynomial.eval ((faceRototranslation hn c).symm (planeEmbed3 y)).ofLp p := fun y ↦ by
    rw [eval_affinePullbackPoly]; rfl
  rw [setIntegral_euclideanHausdorffMeasure_two_image hn c hF_meas]; simp_rw [← hP_eval]
  exact hexact P ((totalDegree_affinePullbackPoly_le _ p).trans hp)

end SurfaceMeasureBridge

/-! ### 3. Planar Triangle Change of Variables and Simple-Polygon ADE `d` Interior PI Rules -/

section PlanarPolygonQuadrature

/-- Closed unit reference triangle `{(u₀, u₁) | 0 ≤ u₀, 0 ≤ u₁, u₀ + u₁ ≤ 1}` in `Fin 2 → ℝ`. -/
def refTriangleSet : Set (Fin 2 → ℝ) := {u : Fin 2 → ℝ | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 1}
/-- Open unit reference triangle `{(u₀, u₁) | 0 < u₀, 0 < u₁, u₀ + u₁ < 1}` in `Fin 2 → ℝ`. -/
def openRefTriangleSet : Set (Fin 2 → ℝ) := {u : Fin 2 → ℝ | 0 < u 0 ∧ 0 < u 1 ∧ u 0 + u 1 < 1}
private def refTriangleScaledSet (r : ℝ) : Set (Fin 2 → ℝ) :=
  {v : Fin 2 → ℝ | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 0 + v 1 ≤ r}
private lemma isCompact_refTriangleScaledSet (r : ℝ) : IsCompact (refTriangleScaledSet r) := by
  refine (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := r)).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const (continuous_apply 0)).inter
      ((isClosed_le continuous_const (continuous_apply 1)).inter
        (isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const))
  · intro v hv i _; fin_cases i
    · exact ⟨hv.1, by dsimp; linarith [hv.2.1, hv.2.2]⟩
    · exact ⟨hv.2.1, by dsimp; linarith [hv.1, hv.2.2]⟩
private lemma integral_refTriangleScaledSet_eq {r : ℝ} (hr : 0 ≤ r) {h : (Fin 2 → ℝ) → ℝ}
    (hh : ContinuousOn h (refTriangleScaledSet r)) :
    ∫ v in refTriangleScaledSet r, h v =
      ∫ y in (0 : ℝ)..r, ∫ z in (0 : ℝ)..(r - y), h ![y, z] := by
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) r ∧ p.2 ∈ Set.Icc 0 (r - p.1)}
  have hT_eq : T = MeasurableEquiv.finTwoArrow '' refTriangleScaledSet r := by
    ext ⟨a, b⟩; simp only [T, refTriangleScaledSet, Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc]
    refine ⟨fun ⟨ha, hb⟩ ↦ ⟨![a, b], ⟨ha.1, hb.1, by simp; linarith [hb.2]⟩, rfl⟩,
      fun ⟨v, ⟨hv0, hv1, _⟩, hvab⟩ ↦ ?_⟩
    have hv0' : v 0 = a := congrArg Prod.fst hvab; have hv1' : v 1 = b := congrArg Prod.snd hvab
    exact ⟨⟨hv0' ▸ hv0, by linarith⟩, ⟨hv1' ▸ hv1, by linarith⟩⟩
  have hT_comp : IsCompact T := hT_eq ▸ (isCompact_refTriangleScaledSet r).image
    (by fun_prop : Continuous fun v : Fin 2 → ℝ ↦ (v 0, v 1))
  have hpre : (MeasurableEquiv.finTwoArrow ⁻¹' T) = refTriangleScaledSet r := by
    rw [hT_eq, Set.preimage_image_eq _ MeasurableEquiv.finTwoArrow.injective]
  have hLHS : ∫ v in refTriangleScaledSet r, h v = ∫ p in T, h ![p.1, p.2] := by
    calc ∫ v in refTriangleScaledSet r, h v
        = ∫ v in MeasurableEquiv.finTwoArrow ⁻¹' T, h ![v 0, v 1] := by
            rw [hpre]; refine setIntegral_congr_fun (isCompact_refTriangleScaledSet r).measurableSet
              fun v _ ↦ by congr 1; ext i; fin_cases i <;> rfl
      _ = ∫ p in T, h ![p.1, p.2] :=
            (MeasureTheory.volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
              MeasurableEquiv.finTwoArrow.measurableEmbedding (fun p : ℝ × ℝ ↦ h ![p.1, p.2]) T
  have hintT : Integrable (T.indicator (fun p : ℝ × ℝ ↦ h ![p.1, p.2])) (volume.prod volume) := by
    rw [integrable_indicator_iff hT_comp.isClosed.measurableSet]
    refine (hh.comp (by fun_prop) fun ⟨a, b⟩ hp ↦ ?_).integrableOn_compact hT_comp
    simp only [T, Set.mem_ofPred_eq, Set.mem_Icc] at hp
    exact ⟨hp.1.1, hp.2.1, by simp; linarith [hp.2.2]⟩
  rw [hLHS, ← integral_indicator hT_comp.isClosed.measurableSet,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, integral_prod _ hintT]
  have hslice : ∀ y : ℝ, ∫ z : ℝ, T.indicator (fun p : ℝ × ℝ ↦ h ![p.1, p.2]) (y, z) =
      (Set.Icc (0 : ℝ) r).indicator (fun y ↦ ∫ z in (0 : ℝ)..(r - y), h ![y, z]) y := fun y ↦ by
    by_cases hy : y ∈ Set.Icc (0 : ℝ) r
    · rw [Set.indicator_of_mem hy]
      have hind : (fun z : ℝ ↦ T.indicator (fun p : ℝ × ℝ ↦ h ![p.1, p.2]) (y, z)) =
          (Set.Icc (0 : ℝ) (r - y)).indicator (fun z ↦ h ![y, z]) := by
        ext z; by_cases hz : z ∈ Set.Icc (0 : ℝ) (r - y)
        · rw [Set.indicator_of_mem (show (y, z) ∈ T from ⟨hy, hz⟩), Set.indicator_of_mem hz]
        · rw [Set.indicator_of_notMem (fun hm : (y, z) ∈ T ↦ hz hm.2), Set.indicator_of_notMem hz]
      rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (sub_nonneg.mpr hy.2)]
    · rw [Set.indicator_of_notMem hy, show (fun z : ℝ ↦ T.indicator
        (fun p : ℝ × ℝ ↦ h ![p.1, p.2]) (y, z)) = 0 from funext fun z ↦
        Set.indicator_of_notMem (fun hm : (y, z) ∈ T ↦ hy hm.1) _]; simp
  simp_rw [hslice, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hr]

/-- Identity between `∫ u in refTriangleSet, h u` and `Quadrature.triangleIntegral h`. -/
theorem integral_refTriangleSet_eq_triangleIntegral {h : (Fin 2 → ℝ) → ℝ}
    (hh : ContinuousOn h refTriangleSet) :
    ∫ u in refTriangleSet, h u = Quadrature.triangleIntegral h := by
  simpa [refTriangleSet, refTriangleScaledSet, Quadrature.triangleIntegral_def] using
    integral_refTriangleScaledSet_eq zero_le_one hh

/-- Canonical coordinate affine chart `(Fin k → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin k)`. -/
noncomputable def simplexChartMap {k : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin k)) k) :
    (Fin k → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun u := s.points 0 + ∑ i : Fin k, u i • (s.points i.succ - s.points 0)
  linear :=
    { toFun u := ∑ i : Fin k, u i • (s.points i.succ - s.points 0)
      map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' c u := by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul, Finset.smul_sum] }
  map_vadd' u v := by
    simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]; abel
private noncomputable def simplexChartCoordMap {k : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin k)) k) : (Fin k → ℝ) →ᵃ[ℝ] (Fin k → ℝ) where
  toFun u := (simplexChartMap s u).ofLp
  linear := { toFun u := ((simplexChartMap s).linear u).ofLp
              map_add' u v := by rw [map_add]; rfl
              map_smul' c u := by rw [map_smul]; rfl }
  map_vadd' u v := by
    change (simplexChartMap s (v +ᵥ u)).ofLp =
      ((simplexChartMap s).linear v).ofLp + (simplexChartMap s u).ofLp
    rw [(simplexChartMap s).map_vadd]; rfl
private lemma simplexChartMap_eq_affineCombination {k : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin k)) k) (u : Fin k → ℝ) :
    simplexChartMap s u = Finset.univ.affineCombination ℝ s.points
      (Fin.cons (1 - ∑ i : Fin k, u i) u) := by
  have hw : ∑ j : Fin (k + 1), Fin.cons (1 - ∑ i : Fin k, u i) u j = 1 := by
    rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ, sub_add_cancel]
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_succ]
  simp only [simplexChartMap, AffineMap.coe_mk, Fin.cons_zero, Fin.cons_succ, smul_sub, sub_smul,
    one_smul, Finset.sum_sub_distrib, Finset.sum_smul]; abel
private lemma injective_simplexChartMap {k : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin k)) k) :
    Function.Injective (simplexChartMap s) := by
  intro u v huv
  rw [simplexChartMap_eq_affineCombination, simplexChartMap_eq_affineCombination] at huv
  have hw : ∀ w : Fin k → ℝ, ∑ j : Fin (k + 1), Fin.cons (1 - ∑ i : Fin k, w i) w j = 1 :=
    fun w ↦ by rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ, sub_add_cancel]
  have heq := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ s.points).mp
    s.independent _ _ (hw u) (hw v) huv
  ext i; exact congrArg (fun f : Fin (k + 1) → ℝ ↦ f i.succ) heq
private lemma mem_image_simplexChartMap_closed_iff {k : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin k)) k) (p : EuclideanSpace ℝ (Fin k)) :
    p ∈ simplexChartMap s '' {u : Fin k → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1} ↔
      p ∈ s.closedInterior := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, ⟨hu, husum⟩, rfl⟩; rw [simplexChartMap_eq_affineCombination]
    have h0 : 0 ≤ ∑ i ∈ (Finset.univ : Finset (Fin k)), u i := Finset.sum_nonneg fun i _ ↦ hu i
    refine ⟨Fin.cons (1 - ∑ i : Fin k, u i) u,
      by rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ, sub_add_cancel],
      Fin.cases (by rw [Fin.cons_zero]; exact ⟨by linarith, by linarith⟩) (fun i ↦ by
        rw [Fin.cons_succ]; exact ⟨hu i, le_trans
          (Finset.single_le_sum (fun m _ ↦ hu m) (Finset.mem_univ i)) husum⟩), rfl⟩
  · rintro ⟨w, hw1, hw01, rfl⟩
    have hw0 : w 0 = 1 - ∑ i : Fin k, w i.succ := by rw [Fin.sum_univ_succ] at hw1; linarith
    refine ⟨Fin.tail w, ⟨fun i ↦ (hw01 i.succ).1, by
      change ∑ i : Fin k, w i.succ ≤ 1; linarith [(hw01 0).1]⟩, ?_⟩
    rw [simplexChartMap_eq_affineCombination]; congr 1
    ext j; refine Fin.cases ?_ (fun i ↦ rfl) j; simpa [Fin.tail] using hw0.symm
private lemma mem_image_simplexChartMap_open_iff {k : ℕ} [NeZero k]
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin k)) k) (p : EuclideanSpace ℝ (Fin k)) :
    p ∈ simplexChartMap s '' {u : Fin k → ℝ | (∀ i, 0 < u i) ∧ ∑ i, u i < 1} ↔
      p ∈ s.interior := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, ⟨hu, husum⟩, rfl⟩; rw [simplexChartMap_eq_affineCombination]
    have h0 : 0 < ∑ i ∈ (Finset.univ : Finset (Fin k)), u i :=
      Finset.sum_pos (fun i _ ↦ hu i) Finset.univ_nonempty
    refine ⟨Fin.cons (1 - ∑ i : Fin k, u i) u,
      by rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ, sub_add_cancel],
      Fin.cases (by rw [Fin.cons_zero]; exact ⟨by linarith, by linarith⟩) (fun i ↦ by
        rw [Fin.cons_succ]; exact ⟨hu i, lt_of_le_of_lt
          (Finset.single_le_sum (fun m _ ↦ (hu m).le) (Finset.mem_univ i)) husum⟩), rfl⟩
  · rintro ⟨w, hw1, hw01, rfl⟩
    have hw0 : w 0 = 1 - ∑ i : Fin k, w i.succ := by rw [Fin.sum_univ_succ] at hw1; linarith
    refine ⟨Fin.tail w, ⟨fun i ↦ (hw01 i.succ).1, by
      change ∑ i : Fin k, w i.succ < 1; linarith [(hw01 0).1]⟩, ?_⟩
    rw [simplexChartMap_eq_affineCombination]; congr 1
    ext j; refine Fin.cases ?_ (fun i ↦ rfl) j; simpa [Fin.tail] using hw0.symm

/-- Canonical affine chart `(Fin 2 → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)` for triangle `t`. -/
noncomputable def triangleAffineMap (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (Fin 2 → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) := simplexChartMap t
theorem triangleAffineMap_def (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triangleAffineMap t = simplexChartMap t := rfl
@[simp, grind =] theorem triangleAffineMap_apply (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : Fin 2 → ℝ) :
    triangleAffineMap t u =
      t.points 0 + u 0 • (t.points 1 - t.points 0) + u 1 • (t.points 2 - t.points 0) := by
  change t.points 0 + ∑ i : Fin 2, u i • (t.points i.succ - t.points 0) = _
  rw [Fin.sum_univ_two]; simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, add_assoc]
theorem injective_triangleAffineMap (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Function.Injective (triangleAffineMap t) := injective_simplexChartMap t
theorem image_triangleAffineMap_refTriangleSet (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triangleAffineMap t '' refTriangleSet = convexHull ℝ (Set.range t.points) := by
  rw [t.convexHull_eq_closedInterior]; ext p; rw [← mem_image_simplexChartMap_closed_iff t p]
  have href : refTriangleSet = {u : Fin 2 → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1} := by
    ext u; simp [refTriangleSet, Fin.forall_fin_two, Fin.sum_univ_two, and_assoc]
  rw [triangleAffineMap_def, href]
theorem image_triangleAffineMap_openRefTriangleSet_subset_interior
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triangleAffineMap t '' openRefTriangleSet ⊆ interior (convexHull ℝ (Set.range t.points)) := by
  let e_lp := EuclideanSpace.equiv (Fin 2) ℝ
  let Φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (triangleAffineMap t).comp e_lp.toLinearEquiv.toAffineEquiv.toAffineMap
  have hΦ_inj : Function.Injective Φ := (injective_triangleAffineMap t).comp e_lp.injective
  have hlin_inj : Function.Injective Φ.linear := fun x y h ↦ hΦ_inj (by
    have h1 := Φ.map_vadd 0 x; have h2 := Φ.map_vadd 0 y
    rw [vadd_eq_add, add_zero] at h1 h2; rw [h1, h2, h])
  let hΦ_homeo : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofInjectiveEndo Φ.linear hlin_inj).toContinuousLinearEquiv.toHomeomorph.trans
      (Homeomorph.addLeft (Φ 0))
  have hΦ_eq : ∀ v : EuclideanSpace ℝ (Fin 2), hΦ_homeo v = Φ v := fun v ↦ by
    have hv := Φ.map_vadd 0 v; simpa [hΦ_homeo, vadd_eq_add, add_comm] using hv.symm
  have hopen0 : IsOpen openRefTriangleSet := (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const))
  have hsub : hΦ_homeo '' (e_lp.symm '' openRefTriangleSet) ⊆
      convexHull ℝ (Set.range t.points) := by
    rw [← image_triangleAffineMap_refTriangleSet t]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩; rw [hΦ_eq]; exact ⟨u, ⟨hu.1.le, hu.2.1.le, hu.2.2.le⟩, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  exact interior_maximal hsub (hΦ_homeo.isOpenMap _ (e_lp.symm.toHomeomorph.isOpenMap _ hopen0))
    ⟨e_lp.symm u, ⟨u, hu, rfl⟩, hΦ_eq (e_lp.symm u)⟩
private lemma integral_affineChart_image {k : ℕ}
    (A : (Fin k → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin k)) (hA_inj : Function.Injective A)
    (S_coord : Set (Fin k → ℝ)) (hS_comp : IsCompact S_coord)
    (g : EuclideanSpace ℝ (Fin k) → ℝ) :
    ∫ x in A '' S_coord, g x = |LinearMap.det (A.comp
      (EuclideanSpace.equiv (Fin k) ℝ).toLinearEquiv.toAffineEquiv.toAffineMap).linear| *
      ∫ u in S_coord, g (A u) := by
  let e_lp := EuclideanSpace.equiv (Fin k) ℝ
  let Φ : EuclideanSpace ℝ (Fin k) →ᵃ[ℝ] EuclideanSpace ℝ (Fin k) :=
    A.comp e_lp.toLinearEquiv.toAffineEquiv.toAffineMap
  let S : Set (EuclideanSpace ℝ (Fin k)) := WithLp.toLp 2 '' S_coord
  have hS_eq : Φ '' S = A '' S_coord := by
    ext x; simp only [Φ, S, AffineMap.comp_apply, Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩,
      by rintro ⟨u, hu, rfl⟩; exact ⟨WithLp.toLp 2 u, ⟨u, hu, rfl⟩, rfl⟩⟩
  have hS_meas : MeasurableSet S :=
    (hS_comp.image (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ))).isClosed.measurableSet
  have hpre : (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm ⁻¹' S_coord = S := by
    ext v; exact ⟨fun hv ↦ ⟨v.ofLp, hv, rfl⟩, by rintro ⟨u, hu, rfl⟩; exact hu⟩
  have hΦ_fderiv : ∀ x ∈ S, HasFDerivWithinAt Φ Φ.linear.toContinuousLinearMap S x := fun x _ ↦
    (ContinuousAffineMap.hasFDerivAt ⟨Φ, Φ.continuous_of_finiteDimensional⟩).hasFDerivWithinAt
  have hΦ_inj : InjOn Φ S := fun _ _ _ _ h ↦ e_lp.injective (hA_inj h)
  rw [← hS_eq, integral_image_eq_integral_abs_det_fderiv_smul volume hS_meas hΦ_fderiv hΦ_inj g]
  simp only [smul_eq_mul, integral_const_mul]; congr 1; rw [← hpre]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin k)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm.measurableEmbedding (fun u ↦ g (A u)) S_coord

/-- **Exact triangle change-of-variables formula**. -/
theorem integral_convexHull_triangle_eq (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    ∫ x in convexHull ℝ (Set.range t.points), f x =
      (2 * t.volume) * Quadrature.triangleIntegral (fun u ↦ f (triangleAffineMap t u)) := by
  have hdet_aux := fun g ↦ integral_affineChart_image (triangleAffineMap t)
    (injective_triangleAffineMap t) refTriangleSet (isCompact_refTriangleScaledSet 1) g
  simp_rw [image_triangleAffineMap_refTriangleSet t] at hdet_aux
  have hvol_ref : ∫ _ in refTriangleSet, (1 : ℝ) = 1 / 2 := by
    rw [integral_refTriangleSet_eq_triangleIntegral continuousOn_const,
      Quadrature.triangleIntegral_def]
    have hconst : ∫ x in (0 : ℝ)..1, ∫ _ in (0 : ℝ)..(1 - x), (1 : ℝ) =
        ∫ x in (0 : ℝ)..1, (1 - x) := intervalIntegral.integral_congr fun x _ ↦ by simp
    have h := intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s) 1 (a := 0) (b := 1)
    norm_num at h; rw [hconst, h]
  have hdet_val : |LinearMap.det ((triangleAffineMap t).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.toAffineEquiv.toAffineMap).linear| =
      2 * t.volume := by
    have h1 := hdet_aux (fun _ ↦ (1 : ℝ))
    rw [setIntegral_one_eq_measureReal, t.measureReal_convexHull_eq_abs_signedArea,
      t.abs_signedArea_toPolygon_eq_volume stdPlaneOrientation, hvol_ref] at h1; linarith
  rw [hdet_aux f, hdet_val]
  change 2 * t.volume * ∫ u in refTriangleSet, (f ∘ triangleAffineMap t) u = _
  rw [integral_refTriangleSet_eq_triangleIntegral
    (hf.comp (triangleAffineMap t).continuous_of_finiteDimensional).continuousOn]; rfl
private lemma continuous_eval_mvPolynomial {k : ℕ} (p : MvPolynomial (Fin k) ℝ) :
    Continuous (fun u : Fin k → ℝ ↦ MvPolynomial.eval u p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using continuous_const
  | add p q hp hq =>
    have h : Continuous (fun u ↦ MvPolynomial.eval u p + MvPolynomial.eval u q) := by fun_prop
    simpa only [map_add] using h
  | mul_X p j hp =>
    have h : Continuous (fun u ↦ MvPolynomial.eval u p * u j) := by fun_prop
    simpa only [map_mul, MvPolynomial.eval_X] using h

/-- Single-triangle Stroud interior PI quadrature rule of exactness degree `d`. -/
theorem triangle_stroud_interior_quadrature (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (d : ℕ) :
    let m := (d + 2) / 2
    let nodes : Fin m × Fin m → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ triangleAffineMap t (Quadrature.triangleStroudNode m p)
    let weights : Fin m × Fin m → ℝ :=
      fun p ↦ (2 * t.volume) * Quadrature.triangleStroudWeight m p
    (∀ p, nodes p ∈ interior (convexHull ℝ (Set.range t.points))) ∧
    (∀ p, 0 < weights p) ∧
    ∀ P : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ d →
      ∫ x in convexHull ℝ (Set.range t.points), MvPolynomial.eval x.ofLp P =
        ∑ p : Fin m × Fin m, weights p * MvPolynomial.eval (nodes p).ofLp P := by
  intro m nodes weights
  refine ⟨fun p ↦ image_triangleAffineMap_openRefTriangleSet_subset_interior t
      ⟨_, Quadrature.triangleStroudNode_mem_interior m p, rfl⟩,
    fun p ↦ mul_pos (mul_pos two_pos t.volume_pos) (Quadrature.triangleStroudWeight_pos m p),
    fun P hP ↦ ?_⟩
  let P' := affinePullbackPoly (simplexChartCoordMap t) P
  have hP'_deg : P'.totalDegree < 2 * m :=
    lt_of_le_of_lt ((totalDegree_affinePullbackPoly_le _ P).trans hP) (by dsimp [m]; omega)
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval x.ofLp P) :=
    (continuous_eval_mvPolynomial P).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
  rw [integral_convexHull_triangle_eq t hcont]
  have hpt : ∀ u : Fin 2 → ℝ,
      MvPolynomial.eval (triangleAffineMap t u).ofLp P = MvPolynomial.eval u P' := fun u ↦ by
    rw [eval_affinePullbackPoly]; rfl
  have hfun : (fun u : Fin 2 → ℝ ↦ MvPolynomial.eval (triangleAffineMap t u).ofLp P) =
      fun u ↦ MvPolynomial.eval u P' := funext hpt
  rw [hfun, Quadrature.triangleIntegral_mvPolynomial_eq_stroudQuad hP'_deg,
    Quadrature.triangleStroudQuad_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← hpt]; dsimp [nodes, weights]; ring
private lemma volume_inter_eq_zero_of_isFace_ne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {C₁ C₂ : Set E} (h₁ : Convex.IsFace C₁ (C₁ ∩ C₂))
    (h₂ : Convex.IsFace C₂ (C₁ ∩ C₂)) (hne : C₁ ≠ C₂) : volume (C₁ ∩ C₂) = 0 := by
  rcases (C₁ ∩ C₂).eq_empty_or_nonempty with hemp | hne_int
  · rw [hemp, measure_empty]
  have hprop : ∃ C : Set E, Convex.IsFace C (C₁ ∩ C₂) ∧ C₁ ∩ C₂ ≠ C :=
    if heq1 : C₁ ∩ C₂ = C₁ then ⟨C₂, h₂, fun heq2 ↦ hne (heq1.symm.trans heq2)⟩
    else ⟨C₁, h₁, heq1⟩
  obtain ⟨C, hCface, hCne⟩ := hprop; obtain ⟨l, hl⟩ := hCface hne_int
  have hl_ne : l ≠ 0 := fun h0 ↦ hCne (by rw [hl, h0]; ext x; simp)
  obtain ⟨x₀, hx₀⟩ := hne_int; have hx₀' := hx₀; rw [hl] at hx₀'
  have hsub : C₁ ∩ C₂ ⊆ (fun x : E ↦ x + (-x₀)) ⁻¹' (LinearMap.ker l.toLinearMap : Set E) := by
    intro x hx; rw [hl] at hx
    have hle := le_antisymm (hx₀'.2 x hx.1) (hx.2 x₀ hx₀'.1)
    change l (x + (-x₀)) = 0; rw [map_add, map_neg, hle, add_neg_cancel]
  have hker_ne : LinearMap.ker l.toLinearMap ≠ ⊤ := fun htop ↦ hl_ne (by
    ext v; exact (htop ▸ Submodule.mem_top : v ∈ LinearMap.ker l.toLinearMap))
  refine measure_mono_null hsub ?_
  rw [measure_preimage_add_right]; exact Measure.addHaar_submodule volume _ hker_ne
private lemma volume_convexHull_three_eq_zero_of_not_affineIndependent
    {a b c : EuclideanSpace ℝ (Fin 2)} (hnot : ¬ AffineIndependent ℝ ![a, b, c]) :
    volume (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
  have hrange : ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) = Set.range ![a, b, c] := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    exact ⟨by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩],
      by rintro ⟨i, rfl⟩; fin_cases i <;> simp⟩
  have hsub : convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (affineSpan ℝ (Set.range ![a, b, c]) : Set (EuclideanSpace ℝ (Fin 2))) :=
    hrange ▸ convexHull_subset_affineSpan _
  refine measure_mono_null hsub (Measure.addHaar_affineSubspace volume _ fun htop ↦ hnot ?_)
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![a, b, c] 0]
  have hdir : vectorSpan ℝ (Set.range ![a, b, c]) = ⊤ := by
    rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range ![b - a, c - a]) := by
    rw [← hdir, vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_range_self (0 : Fin 3)),
      Submodule.span_le]
    rintro _ ⟨v, ⟨j, rfl⟩, rfl⟩; fin_cases j
    · change a -ᵥ a ∈ _; rw [vsub_self]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
  have hli : LinearIndependent ℝ ![b - a, c - a] := by
    have hb := (basisOfTopLeSpanOfCardEqFinrank ![b - a, c - a] hspan (by simp)).linearIndependent
    rwa [coe_basisOfTopLeSpanOfCardEqFinrank] at hb
  let e : {i : Fin 3 // i ≠ 0} ≃ Fin 2 :=
    { toFun := fun i ↦ i.1.pred i.2, invFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
      left_inv := fun i ↦ Subtype.ext (Fin.succ_pred i.1 i.2),
      right_inv := fun i ↦ Fin.pred_succ i }
  have heq : (fun i : {i : Fin 3 // i ≠ 0} ↦ ![a, b, c] i.1 -ᵥ ![a, b, c] 0) =
      ![b - a, c - a] ∘ e := by ext ⟨i, hi⟩ k; fin_cases i <;> first | exact (hi rfl).elim | rfl
  rw [heq]; exact hli.comp e e.injective
private lemma setIntegral_biUnion_finset_ae {ι : Type*} (t : Finset ι)
    {s : ι → Set (EuclideanSpace ℝ (Fin 2))} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hs : ∀ i ∈ t, MeasurableSet (s i))
    (h's : Set.Pairwise (↑t) (Function.onFun (AEDisjoint volume) s))
    (hf : ∀ i ∈ t, IntegrableOn f (s i) volume) :
    ∫ x in ⋃ i ∈ t, s i, f x = ∑ i ∈ t, ∫ x in s i, f x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t hat IH =>
    simp only [Finset.coe_insert, Finset.forall_mem_insert, Set.pairwise_insert,
      Finset.set_biUnion_insert] at hs hf h's ⊢
    have had : AEDisjoint volume (s a) (⋃ i ∈ t, s i) := by
      rw [AEDisjoint, Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff t.countable_toSet).mpr fun i hi ↦
        (h's.2 i hi (ne_of_mem_of_not_mem hi hat).symm).1
    rw [setIntegral_union₀ had (Finset.measurableSet_biUnion _ hs.2).nullMeasurableSet hf.1
        (integrableOn_finset_iUnion.2 hf.2), Finset.sum_insert hat, IH hs.2 h's.1 hf.2]

/-- **Planar simple-polygon interior PI quadrature** of arbitrary degree `d`. -/
theorem exists_interior_quadrature_simple_polygon {m : ℕ} [NeZero m]
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) (hS : poly.IsSimple ℝ) (d : ℕ) :
    ∃ (ν : ℕ) (nodes : Fin ν → EuclideanSpace ℝ (Fin 2)) (weights : Fin ν → ℝ),
      1 ≤ ν ∧ (∀ j, nodes j ∈ poly.openEnclosedRegion) ∧ (∀ j, 0 < weights j) ∧
      ∀ P : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ d →
        ∫ x in poly.enclosedRegion, MvPolynomial.eval x.ofLp P =
          ∑ j : Fin ν, weights j * MvPolynomial.eval (nodes j).ofLp P := by
  classical
  let polyC : Polygon ℂ m := poly.map planeToComplexL2
  obtain ⟨cells, hsub, htri⟩ := hS.map_planeToComplexL2.exists_polyhedralSubdivision_closedRegion
  have hcells_pts : ∀ C ∈ cells, ∃ a b c : EuclideanSpace ℝ (Fin 2),
      planeToComplexL2.symm '' C = convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro C hC; obtain ⟨aC, bC, cC, _, _, _, rfl, _⟩ := htri C hC
    refine ⟨planeToComplexL2.symm aC, planeToComplexL2.symm bC, planeToComplexL2.symm cC, ?_⟩
    change planeToComplexL2.symm.toLinearEquiv.toLinearMap '' _ = _
    rw [LinearMap.image_convexHull]; simp [Set.image_insert_eq, Set.image_singleton]
  choose pa pb pc hC_eq using fun C : cells ↦ hcells_pts C.1 C.2
  let nondeg : Finset (Set ℂ) := cells.filter (fun C ↦
    ∃ hC : C ∈ cells, AffineIndependent ℝ ![pa ⟨C, hC⟩, pb ⟨C, hC⟩, pc ⟨C, hC⟩])
  have hnondeg_sub : nondeg ⊆ cells := Finset.filter_subset _ _
  have hcov_enc : (⋃ C ∈ cells, planeToComplexL2.symm '' C) = poly.enclosedRegion := by
    rw [poly.enclosedRegion_eq_preimage_filledHull, show (⋃ C ∈ cells, planeToComplexL2.symm '' C) =
        planeToComplexL2.symm '' (⋃ C ∈ cells, C) from Set.ext fun x ↦ by
        simp only [Set.mem_iUnion, Set.mem_image, exists_prop]; exact
        ⟨by rintro ⟨C, hC, z, hz, rfl⟩; exact ⟨z, ⟨C, hC, hz⟩, rfl⟩,
         by rintro ⟨z, ⟨C, hC, hz⟩, rfl⟩; exact ⟨C, hC, z, hz, rfl⟩⟩, hsub.2.1]
    ext x; rw [Set.mem_preimage]
    change x ∈ planeToComplexL2.symm '' polyC.closedRegion ↔ _; rw [Polygon.closedRegion_def]
    exact ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ by simpa using hz, fun hx ↦ ⟨planeToComplexL2 x, hx, by simp⟩⟩
  have hnull_deg : ∀ C ∈ cells \ nondeg, volume (planeToComplexL2.symm '' C) = 0 := by
    intro C hC; obtain ⟨hCc, hCnot⟩ := Finset.mem_sdiff.mp hC; rw [hC_eq ⟨C, hCc⟩]
    exact volume_convexHull_three_eq_zero_of_not_affineIndependent fun hind ↦
      hCnot (Finset.mem_filter.mpr ⟨hCc, ⟨hCc, hind⟩⟩)
  have hnondeg_ne : nondeg.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hvol0 : volume poly.enclosedRegion = 0 := hcov_enc ▸ (measure_biUnion_null_iff
      cells.countable_toSet).mpr fun C hC ↦ hnull_deg C (Finset.mem_sdiff.mpr ⟨hC, by simp [hemp]⟩)
    have hpos := hS.measureReal_enclosedRegion_pos
    rw [measureReal_def, hvol0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos
  let k := nondeg.card; let q := (d + 2) / 2
  have hk_pos : 0 < k := hnondeg_ne.card_pos; have hq_pos : 0 < q := by dsimp [q]; omega
  let e_cells : nondeg ≃ Fin k := nondeg.equivFin
  let e_grid : Fin k × (Fin q × Fin q) ≃ Fin (k * (q * q)) :=
    (Equiv.prodCongrRight fun _ ↦ finProdFinEquiv).trans finProdFinEquiv
  let triOf : nondeg → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := fun C ↦
    ⟨![pa ⟨C.1, hnondeg_sub C.2⟩, pb ⟨C.1, hnondeg_sub C.2⟩, pc ⟨C.1, hnondeg_sub C.2⟩],
      (Finset.mem_filter.mp C.2).2.choose_spec⟩
  have htri_hull : ∀ C : nondeg,
      convexHull ℝ (Set.range (triOf C).points) = planeToComplexL2.symm '' C.1 := fun C ↦ by
    rw [hC_eq ⟨C.1, hnondeg_sub C.2⟩]; congr 1; ext x
    simp only [triOf, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp,
      by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
  let nodes : Fin (k * (q * q)) → EuclideanSpace ℝ (Fin 2) := fun j ↦
    triangleAffineMap (triOf (e_cells.symm (e_grid.symm j).1))
      (Quadrature.triangleStroudNode q (e_grid.symm j).2)
  let weights : Fin (k * (q * q)) → ℝ := fun j ↦
    (2 * (triOf (e_cells.symm (e_grid.symm j).1)).volume) *
      Quadrature.triangleStroudWeight q (e_grid.symm j).2
  refine ⟨k * (q * q), nodes, weights, Nat.mul_pos hk_pos (Nat.mul_pos hq_pos hq_pos),
    fun j ↦ ?_, fun j ↦ ?_, fun P hP ↦ ?_⟩
  · let C := e_cells.symm (e_grid.symm j).1
    have hmem_int : nodes j ∈ interior (convexHull ℝ (Set.range (triOf C).points)) :=
      image_triangleAffineMap_openRefTriangleSet_subset_interior (triOf C)
        ⟨_, Quadrature.triangleStroudNode_mem_interior q (e_grid.symm j).2, rfl⟩
    rw [htri_hull C] at hmem_int; rw [← hS.interior_enclosedRegion]
    exact interior_mono (hcov_enc ▸ Set.subset_biUnion_of_mem
      (u := fun D ↦ planeToComplexL2.symm '' D) (hnondeg_sub C.2)) hmem_int
  · exact mul_pos (mul_pos two_pos (triOf _).volume_pos) (Quadrature.triangleStroudWeight_pos q _)
  · let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ MvPolynomial.eval x.ofLp P
    have hf_cont : Continuous f :=
      (continuous_eval_mvPolynomial P).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
    have hdisj : Set.Pairwise (↑nondeg)
        (Function.onFun (AEDisjoint volume) fun C ↦ planeToComplexL2.symm '' C) := by
      intro C₁ h1 C₂ h2 hne
      rw [Function.onFun, AEDisjoint, ← Set.image_inter planeToComplexL2.symm.injective]
      have hmeas_int : MeasurableSet (C₁ ∩ C₂) := (
        (hsub.1 _ (hnondeg_sub h1)).isCompact.isClosed.inter
        (hsub.1 _ (hnondeg_sub h2)).isCompact.isClosed).measurableSet
      have hpre : planeToComplexL2.symm '' (C₁ ∩ C₂) = planeToComplexL2 ⁻¹' (C₁ ∩ C₂) := by
        ext x; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨by rintro ⟨z, hz, rfl⟩; simpa using hz, fun hx ↦ ⟨planeToComplexL2 x, hx, by simp⟩⟩
      rw [hpre, measurePreserving_planeToComplexL2.measure_preimage hmeas_int.nullMeasurableSet]
      exact volume_inter_eq_zero_of_isFace_ne (hsub.2.2 C₁ (hnondeg_sub h1) C₂
        (hnondeg_sub h2) hne).1 (hsub.2.2 C₁ (hnondeg_sub h1) C₂ (hnondeg_sub h2) hne).2 hne
    have hsplit : poly.enclosedRegion = (⋃ C ∈ nondeg, planeToComplexL2.symm '' C) ∪
        (⋃ C ∈ cells \ nondeg, planeToComplexL2.symm '' C) := by
      rw [← hcov_enc]; ext x; simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_sdiff]
      exact ⟨fun ⟨C, hC, hx⟩ ↦ if hCn : C ∈ nondeg then Or.inl ⟨C, hCn, hx⟩
          else Or.inr ⟨C, ⟨hC, hCn⟩, hx⟩, fun h ↦ h.elim (fun ⟨C, hCn, hx⟩ ↦
          ⟨C, hnondeg_sub hCn, hx⟩) (fun ⟨C, ⟨hC, _⟩, hx⟩ ↦ ⟨C, hC, hx⟩)⟩
    have hae_nondeg : poly.enclosedRegion =ᵐ[volume] ⋃ C ∈ nondeg, planeToComplexL2.symm '' C :=
      hsplit ▸ union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr
        ((measure_biUnion_null_iff (cells \ nondeg).countable_toSet).mpr hnull_deg))
    rw [setIntegral_congr_set hae_nondeg, setIntegral_biUnion_finset_ae nondeg
        (fun C hC ↦ ((hsub.1 C (hnondeg_sub hC)).isCompact.image
          planeToComplexL2.symm.continuous).measurableSet) hdisj
        (fun C hC ↦ hf_cont.continuousOn.integrableOn_compact
          ((hsub.1 C (hnondeg_sub hC)).isCompact.image planeToComplexL2.symm.continuous)),
      ← Finset.sum_attach nondeg]
    change (∑ C : nondeg, ∫ x in planeToComplexL2.symm '' C.1, f x) = _
    rw [show ∑ C : nondeg, ∫ x in planeToComplexL2.symm '' C.1, f x =
        ∑ C : nondeg, ∑ p : Fin q × Fin q,
          ((2 * (triOf C).volume) * Quadrature.triangleStroudWeight q p) *
            f (triangleAffineMap (triOf C) (Quadrature.triangleStroudNode q p)) from
        Finset.sum_congr rfl fun C _ ↦ by
          rw [← htri_hull C]; exact (triangle_stroud_interior_quadrature (triOf C) d).2.2 P hP,
      ← Equiv.sum_comp e_cells.symm, ← Fintype.sum_prod_type', ← Equiv.sum_comp e_grid.symm]

/-- **3D polygonal face interior PI quadrature (arbitrary degree `d`)**. -/
theorem exists_face_interior_quadrature {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (c : ℝ)
    {m : ℕ} [NeZero m] (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) (hS : poly.IsSimple ℝ)
    (d : ℕ) :
    ∃ (ν : ℕ) (nodes : Fin ν → EuclideanSpace ℝ (Fin 3)) (weights : Fin ν → ℝ),
      1 ≤ ν ∧ (∀ j, nodes j ∈
        (faceRototranslation hn c).symm '' (planeEmbed3 '' poly.openEnclosedRegion)) ∧
      (∀ j, 0 < weights j) ∧ ∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ d →
        ∫ x in (faceRototranslation hn c).symm '' (planeEmbed3 '' poly.enclosedRegion),
            MvPolynomial.eval x.ofLp p ∂μHE[2] =
          ∑ j : Fin ν, weights j * MvPolynomial.eval (nodes j).ofLp p := by
  obtain ⟨ν, qnodes, weights, hν, hqint, hwpos, hexact⟩ :=
    exists_interior_quadrature_simple_polygon poly hS d
  exact ⟨ν, fun j ↦ (faceRototranslation hn c).symm (planeEmbed3 (qnodes j)), weights, hν,
    fun j ↦ ⟨planeEmbed3 (qnodes j), ⟨qnodes j, hqint j, rfl⟩, rfl⟩, hwpos, fun p hp ↦
    pullback_quadrature_exact_on_face hn c poly.isClosed_enclosedRegion.measurableSet hexact p hp⟩

/-- **3D polygonal face interior PI quadrature of degree `n + 1`**. -/
theorem exists_face_interior_quadrature_deg_succ {n_vec : EuclideanSpace ℝ (Fin 3)}
    (hn : ‖n_vec‖ = 1) (c : ℝ) {m : ℕ} [NeZero m]
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) (hS : poly.IsSimple ℝ) (n : ℕ) :
    ∃ (ν : ℕ) (nodes : Fin ν → EuclideanSpace ℝ (Fin 3)) (weights : Fin ν → ℝ),
      1 ≤ ν ∧ (∀ j, nodes j ∈
        (faceRototranslation hn c).symm '' (planeEmbed3 '' poly.openEnclosedRegion)) ∧
      (∀ j, 0 < weights j) ∧ ∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ n + 1 →
        ∫ x in (faceRototranslation hn c).symm '' (planeEmbed3 '' poly.enclosedRegion),
            MvPolynomial.eval x.ofLp p ∂μHE[2] =
          ∑ j : Fin ν, weights j * MvPolynomial.eval (nodes j).ofLp p :=
  exists_face_interior_quadrature hn c poly hS (n + 1)

end PlanarPolygonQuadrature

/-! ### 4. Exact 3D Tetrahedral Integration, Divergence Theorem, and Moment Reduction -/

section TetrahedralQuadratureAndDivergence

/-- Closed unit reference tetrahedron `{u | 0 ≤ u 0, 0 ≤ u 1, 0 ≤ u 2, u 0 + u 1 + u 2 ≤ 1}`. -/
def refTetSet : Set (Fin 3 → ℝ) :=
  {u : Fin 3 → ℝ | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 ∧ u 0 + u 1 + u 2 ≤ 1}
/-- Open unit reference tetrahedron `{u | 0 < u 0, 0 < u 1, 0 < u 2, u 0 + u 1 + u 2 < 1}`. -/
def openRefTetSet : Set (Fin 3 → ℝ) :=
  {u : Fin 3 → ℝ | 0 < u 0 ∧ 0 < u 1 ∧ 0 < u 2 ∧ u 0 + u 1 + u 2 < 1}
private lemma isCompact_refTetSet : IsCompact refTetSet := by
  refine (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const (continuous_apply 0)).inter
      ((isClosed_le continuous_const (continuous_apply 1)).inter
        ((isClosed_le continuous_const (continuous_apply 2)).inter
          (isClosed_le (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2))
            continuous_const)))
  · intro u hu i _; fin_cases i
    · exact ⟨hu.1, by dsimp; linarith [hu.2.1, hu.2.2.1, hu.2.2.2]⟩
    · exact ⟨hu.2.1, by dsimp; linarith [hu.1, hu.2.2.1, hu.2.2.2]⟩
    · exact ⟨hu.2.2.1, by dsimp; linarith [hu.1, hu.2.1, hu.2.2.2]⟩

/-- Canonical affine chart `(Fin 3 → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)` for tetrahedron `M`. -/
noncomputable def tetAffineMap (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    (Fin 3 → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) := simplexChartMap M
theorem tetAffineMap_def (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    tetAffineMap M = simplexChartMap M := rfl
@[simp, grind =] theorem tetAffineMap_apply (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (u : Fin 3 → ℝ) :
    tetAffineMap M u = M.points 0 + u 0 • (M.points 1 - M.points 0) +
      u 1 • (M.points 2 - M.points 0) + u 2 • (M.points 3 - M.points 0) := by
  rw [tetAffineMap_def]; change M.points 0 + ∑ i : Fin 3, u i • (M.points i.succ - M.points 0) = _
  rw [Fin.sum_univ_three]; simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc]
  abel
theorem injective_tetAffineMap (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    Function.Injective (tetAffineMap M) := injective_simplexChartMap M
theorem image_tetAffineMap_refTetSet (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    tetAffineMap M '' refTetSet = M.closedInterior := by
  ext p; rw [← mem_image_simplexChartMap_closed_iff M p]
  have href : refTetSet = {u : Fin 3 → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1} := by
    ext u; simp only [refTetSet, Set.mem_ofPred_eq, Fin.sum_univ_three]
    exact ⟨fun ⟨h0, h1, h2, hs⟩ ↦ ⟨fun i ↦ by fin_cases i <;> assumption, hs⟩,
      fun ⟨h, hs⟩ ↦ ⟨h 0, h 1, h 2, hs⟩⟩
  rw [tetAffineMap_def, href]
theorem image_tetAffineMap_openRefTetSet (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    tetAffineMap M '' openRefTetSet = M.interior := by
  ext p; rw [← mem_image_simplexChartMap_open_iff M p]
  have href : openRefTetSet = {u : Fin 3 → ℝ | (∀ i, 0 < u i) ∧ ∑ i, u i < 1} := by
    ext u; simp only [openRefTetSet, Set.mem_ofPred_eq, Fin.sum_univ_three]
    exact ⟨fun ⟨h0, h1, h2, hs⟩ ↦ ⟨fun i ↦ by fin_cases i <;> assumption, hs⟩,
      fun ⟨h, hs⟩ ↦ ⟨h 0, h 1, h 2, hs⟩⟩
  rw [tetAffineMap_def, href]

/-- Identity between `∫ u in refTetSet, h u` and `Quadrature.tetraIntegral h`. -/
theorem integral_refTetSet_eq_tetraIntegral {h : (Fin 3 → ℝ) → ℝ} (hh : ContinuousOn h refTetSet) :
    ∫ u in refTetSet, h u = Quadrature.tetraIntegral h := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  let T : Set (ℝ × (Fin 2 → ℝ)) :=
    {p : ℝ × (Fin 2 → ℝ) | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ refTriangleScaledSet (1 - p.1)}
  have hT_eq : T = e '' refTetSet := by
    ext ⟨x, v⟩; simp only [T, refTetSet, refTriangleScaledSet, Set.mem_image, Set.mem_ofPred_eq,
      Set.mem_Icc]
    refine ⟨fun ⟨hx, hv0, hv1, hvsum⟩ ↦ ⟨![x, v 0, v 1], ⟨hx.1, hv0, hv1, by simp; linarith⟩, ?_⟩,
      fun ⟨u, ⟨hu0, hu1, hu2, husum⟩, heq⟩ ↦ ?_⟩
    · apply Prod.ext
      · simp [e]
      · funext i; fin_cases i <;> simp [e, MeasurableEquiv.piFinSuccAbove_apply]
    · have hfst : u 0 = x := congrArg Prod.fst heq
      have hsnd0 : u 1 = v 0 := congrArg (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 0) heq
      have hsnd1 : u 2 = v 1 := congrArg (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 1) heq
      exact ⟨⟨hfst ▸ hu0, by linarith⟩, hsnd0 ▸ hu1, hsnd1 ▸ hu2, by linarith⟩
  have hT_comp : IsCompact T := hT_eq ▸ isCompact_refTetSet.image
    ((continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ))
  have hpre : (e ⁻¹' T) = refTetSet := by rw [hT_eq, Set.preimage_image_eq _ e.injective]
  have hLHS : ∫ u in refTetSet, h u = ∫ p in T, h ![p.1, p.2 0, p.2 1] := by
    calc ∫ u in refTetSet, h u
        = ∫ u in e ⁻¹' T, h ![(e u).1, (e u).2 0, (e u).2 1] := by
            rw [hpre]; refine setIntegral_congr_fun isCompact_refTetSet.measurableSet fun u _ ↦ ?_
            congr 1; ext i; fin_cases i <;> rfl
      _ = ∫ p in T, h ![p.1, p.2 0, p.2 1] :=
            (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)
              |>.setIntegral_preimage_emb e.measurableEmbedding
              (fun p : ℝ × (Fin 2 → ℝ) ↦ h ![p.1, p.2 0, p.2 1]) T
  have hintT : Integrable (T.indicator (fun p : ℝ × (Fin 2 → ℝ) ↦ h ![p.1, p.2 0, p.2 1]))
      (volume.prod volume) := by
    rw [integrable_indicator_iff hT_comp.isClosed.measurableSet]
    refine (hh.comp (by fun_prop) fun ⟨x, v⟩ hp ↦ ?_).integrableOn_compact hT_comp
    simp only [T, refTriangleScaledSet, Set.mem_ofPred_eq, Set.mem_Icc] at hp
    exact ⟨hp.1.1, hp.2.1, hp.2.2.1, by simp; linarith [hp.2.2.2]⟩
  rw [hLHS, ← integral_indicator hT_comp.isClosed.measurableSet,
    show (volume : Measure (ℝ × (Fin 2 → ℝ))) = volume.prod volume from rfl, integral_prod _ hintT]
  have hslice : ∀ x : ℝ, ∫ v : Fin 2 → ℝ, T.indicator (fun p ↦ h ![p.1, p.2 0, p.2 1]) (x, v) =
      (Set.Icc (0 : ℝ) 1).indicator (fun x ↦
        ∫ y in (0 : ℝ)..(1 - x), ∫ z in (0 : ℝ)..(1 - x - y), h ![x, y, z]) x := fun x ↦ by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      have hind : (fun v : Fin 2 → ℝ ↦ T.indicator (fun p ↦ h ![p.1, p.2 0, p.2 1]) (x, v)) =
          (refTriangleScaledSet (1 - x)).indicator (fun v ↦ h ![x, v 0, v 1]) := by
        ext v; by_cases hv : v ∈ refTriangleScaledSet (1 - x)
        · rw [Set.indicator_of_mem (show (x, v) ∈ T from ⟨hx, hv⟩), Set.indicator_of_mem hv]
        · rw [Set.indicator_of_notMem (fun hm : (x, v) ∈ T ↦ hv hm.2), Set.indicator_of_notMem hv]
      rw [hind, integral_indicator (isCompact_refTriangleScaledSet (1 - x)).measurableSet]
      have hcontv : ContinuousOn (fun v : Fin 2 → ℝ ↦ h ![x, v 0, v 1])
          (refTriangleScaledSet (1 - x)) := hh.comp (by fun_prop) fun v hv ↦
        ⟨hx.1, hv.1, hv.2.1, by simp; linarith [hv.2.2]⟩
      rw [integral_refTriangleScaledSet_eq (sub_nonneg.mpr hx.2) hcontv]
      refine intervalIntegral.integral_congr fun y _ ↦
        intervalIntegral.integral_congr fun z _ ↦ congrArg h ?_
      ext i; fin_cases i <;> rfl
    · rw [Set.indicator_of_notMem hx, show (fun v : Fin 2 → ℝ ↦ T.indicator
        (fun p ↦ h ![p.1, p.2 0, p.2 1]) (x, v)) = 0 from funext fun v ↦
        Set.indicator_of_notMem (fun hm : (x, v) ∈ T ↦ hx hm.1) _]; simp
  simp_rw [hslice, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, Quadrature.tetraIntegral_def]

/-- **Exact 3D tetrahedral change-of-variables formula**. -/
theorem integral_closedInterior_tetrahedron_eq
    (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Continuous f) :
    ∫ x in M.closedInterior, f x =
      (6 * M.volume) * Quadrature.tetraIntegral (fun u ↦ f (tetAffineMap M u)) := by
  have hdet_aux := fun g ↦ integral_affineChart_image (tetAffineMap M)
    (injective_tetAffineMap M) refTetSet isCompact_refTetSet g
  simp_rw [image_tetAffineMap_refTetSet M] at hdet_aux
  have hvol_ref : ∫ _ in refTetSet, (1 : ℝ) = 1 / 6 := by
    rw [integral_refTetSet_eq_tetraIntegral continuousOn_const]
    have h0 := Quadrature.tetraIntegral_monomial_eq_stroudQuad (m := 1) (a := 0) (b := 0) (c := 0)
      (by omega)
    simp only [pow_zero, mul_one] at h0; rw [h0, Quadrature.tetraStroudQuad_const Nat.zero_lt_one 1]
  have hdet_val : |LinearMap.det ((tetAffineMap M).comp
      (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv.toAffineEquiv.toAffineMap).linear| =
      6 * M.volume := by
    have h1 := hdet_aux (fun _ ↦ (1 : ℝ)); rw [setIntegral_one_eq_measureReal,
      ← M.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin, hvol_ref] at h1; linarith
  rw [hdet_aux f, hdet_val]; change 6 * M.volume * ∫ u in refTetSet, (f ∘ tetAffineMap M) u = _
  rw [integral_refTetSet_eq_tetraIntegral
    (hf.comp (tetAffineMap M).continuous_of_finiteDimensional).continuousOn]; rfl

/-- **Exact Stroud tetrahedral PI quadrature (Remark 2.2)**. -/
theorem tetrahedron_stroud_interior_quadrature
    (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (N : ℕ) :
    let m := max 2 (N + 1)
    let nodes : Fin m × Fin m × Fin m → EuclideanSpace ℝ (Fin 3) :=
      fun q ↦ tetAffineMap M (Quadrature.tetraStroudNode m q)
    let weights : Fin m × Fin m × Fin m → ℝ :=
      fun q ↦ (6 * M.volume) * Quadrature.tetraStroudWeight m q
    (∀ q, nodes q ∈ M.interior) ∧ (∀ q, 0 < weights q) ∧
    ∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ 2 * N + 1 →
      ∫ x in M.closedInterior, MvPolynomial.eval x.ofLp p =
        ∑ q : Fin m × Fin m × Fin m, weights q * MvPolynomial.eval (nodes q).ofLp p := by
  intro m nodes weights
  refine ⟨fun q ↦ image_tetAffineMap_openRefTetSet M ▸
      ⟨_, Quadrature.tetraStroudNode_mem_interior m q, rfl⟩,
    fun q ↦ mul_pos (mul_pos (by norm_num) M.volume_pos) (Quadrature.tetraStroudWeight_pos m q),
    fun p hp ↦ ?_⟩
  let p' := affinePullbackPoly (simplexChartCoordMap M) p
  have hp'_deg : p'.totalDegree ≤ 2 * N + 1 := (totalDegree_affinePullbackPoly_le _ p).trans hp
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval x.ofLp p) :=
    (continuous_eval_mvPolynomial p).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ))
  rw [integral_closedInterior_tetrahedron_eq M hcont]
  have hpt : ∀ u : Fin 3 → ℝ,
      MvPolynomial.eval (tetAffineMap M u).ofLp p = MvPolynomial.eval u p' := fun u ↦ by
    rw [eval_affinePullbackPoly]; rfl
  have hfun : (fun u : Fin 3 → ℝ ↦ MvPolynomial.eval (tetAffineMap M u).ofLp p) =
      fun u ↦ MvPolynomial.eval u p' := funext hpt
  rw [hfun, Quadrature.tetraIntegral_mvPolynomial_eq_stroudQuad_max hp'_deg,
    Quadrature.tetraStroudQuad_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [← hpt]; dsimp [nodes, weights]; ring
private lemma affineGrad_barycentricCoord_eq_barycentricGrad
    (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i : Fin 4) :
    FiniteElement.affineGrad (FiniteElement.barycentricCoord M i) = M.barycentricGrad i := by
  refine M.barycentricGrad_eq_of_inner_vsub i ?_ ?_
  · have htop : vectorSpan ℝ (Set.range M.points) = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [M.independent.finrank_vectorSpan (Fintype.card_fin 4), finrank_euclideanSpace_fin])
    rw [htop]; exact Submodule.mem_top
  · intro j k; rw [vsub_eq_sub, FiniteElement.inner_affineGrad_sub]; simp [eq_comm]
private lemma simplexOutwardNormal_eq_outwardUnitNormal
    (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i : Fin 4) :
    FiniteElement.simplexOutwardNormal M i = M.outwardUnitNormal i := by
  have hgrad := affineGrad_barycentricCoord_eq_barycentricGrad M i
  have halt : FiniteElement.simplexAltitude M i = M.height i := by
    rw [FiniteElement.simplexAltitude_def, hgrad]
    have hnorm : ‖-(M.height i • M.barycentricGrad i)‖ = 1 :=
      (M.outwardUnitNormal_eq_neg_height_smul_barycentricGrad i) ▸ M.norm_outwardUnitNormal i
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (M.height_pos i).le] at hnorm
    have hne : M.height i ≠ 0 := (M.height_pos i).ne'
    have hbg : ‖M.barycentricGrad i‖ = (M.height i)⁻¹ := by field_simp [hne]; linarith
    rw [hbg, inv_inv]
  rw [FiniteElement.simplexOutwardNormal_def, halt, hgrad, neg_smul,
    ← M.outwardUnitNormal_eq_neg_height_smul_barycentricGrad]
private lemma simplexFace_eq_faceOpposite_closedInterior
    (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i : Fin 4) :
    FiniteElement.simplexFace M i = (M.faceOpposite i).closedInterior := by
  ext x; rw [FiniteElement.mem_simplexFace_iff,
    FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg]
  have hx : Finset.univ.affineCombination ℝ M.points
      (fun j ↦ FiniteElement.barycentricCoord M j x) = x := by
    simpa only [FiniteElement.barycentricCoord_def, FiniteElement.simplexAffineBasis_def] using
      (FiniteElement.simplexAffineBasis M).affineCombination_coord_eq_self x
  conv_rhs => rw [← hx, Affine.Simplex.faceOpposite,
    M.affineCombination_mem_closedInterior_face_iff_nonneg (fs := {i}ᶜ) (m := 2)
      (by simp [Finset.card_compl]) (FiniteElement.sum_barycentricCoord M x)]
  simp only [Finset.mem_compl, Finset.mem_singleton]
  refine ⟨fun ⟨hnn, hi0⟩ ↦ ⟨fun j _ ↦ hnn j, fun j hj ↦ by rw [not_not.mp hj]; exact hi0⟩,
    fun ⟨hnn, hi0⟩ ↦ ⟨fun j ↦ if hij : j = i then by rw [hij, hi0 i (by simp)]
      else hnn j hij, hi0 i (by simp)⟩⟩
private lemma contDiff_eval_mvPolynomial_fin3 (p : MvPolynomial (Fin 3) ℝ) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval x.ofLp p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using contDiff_const | add p q hp hq => simpa [map_add] using hp.add hq
  | mul_X p j hp =>
    have hproj : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x j) :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) j).contDiff
    simpa [map_mul, MvPolynomial.eval_X] using hp.mul hproj
private lemma hasFDerivAt_eval_mvPolynomial (p : MvPolynomial (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval y.ofLp p)
      (∑ k : Fin 3, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv k p) •
        PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) k) x := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa [MvPolynomial.pderiv_C] using hasFDerivAt_const c x
  | add p q hp hq =>
    have hsum : (∑ k : Fin 3, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv k (p + q)) •
          PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) k) =
        (∑ k : Fin 3, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv k p) •
          PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) k) +
        (∑ k : Fin 3, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv k q) •
          PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) k) := by
      simp only [map_add, add_smul, Finset.sum_add_distrib]
    rw [hsum]; exact (hp.add hq).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp)
  | mul_X p j hp =>
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y j)
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) j) x :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt
    have hsum : (∑ k : Fin 3, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv k (p * X j)) •
          PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) k) =
        MvPolynomial.eval x.ofLp p • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) j +
        x j • ∑ k : Fin 3, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv k p) •
          PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) k := by
      ext v; simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, eval_X,
        add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, PiLp.proj_apply,
        Pi.single_apply, Finset.smul_sum]
      rw [Fin.sum_univ_three, Fin.sum_univ_three]; fin_cases j; all_goals (simp; ring)
    rw [hsum]; exact (hp.mul hproj).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [map_mul, MvPolynomial.eval_X])
private lemma fderiv_eval_mvPolynomial_single (p : MvPolynomial (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval y.ofLp p) x
        (EuclideanSpace.single k (1 : ℝ)) = MvPolynomial.eval x.ofLp (MvPolynomial.pderiv k p) := by
  rw [(hasFDerivAt_eval_mvPolynomial p x).fderiv]; simp [PiLp.proj_apply]

/-- **3D tetrahedral divergence theorem for polynomial vector fields**. -/
theorem div_theorem_tetrahedron_mvPolynomial
    (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (F : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    ∫ x in M.closedInterior,
        ∑ k : Fin 3, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv k (F k)) =
      ∑ i : Fin 4, ∫ x in (M.faceOpposite i).closedInterior,
        ⟪WithLp.toLp 2 (fun k ↦ MvPolynomial.eval x.ofLp (F k)),
          M.outwardUnitNormal i⟫ ∂μHE[2] := by
  let Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ WithLp.toLp 2 (fun k ↦ MvPolynomial.eval x.ofLp (F k))
  have hΦ_eq : Φ = fun x ↦ MvPolynomial.eval x.ofLp (F 0) • EuclideanSpace.single 0 (1 : ℝ) +
      MvPolynomial.eval x.ofLp (F 1) • EuclideanSpace.single 1 (1 : ℝ) +
      MvPolynomial.eval x.ofLp (F 2) • EuclideanSpace.single 2 (1 : ℝ) := by
    ext x j; fin_cases j <;> simp [Φ]
  have hΦ_cont : ContDiff ℝ 1 Φ := hΦ_eq ▸
    (((contDiff_eval_mvPolynomial_fin3 (F 0)).smul contDiff_const).add
      ((contDiff_eval_mvPolynomial_fin3 (F 1)).smul contDiff_const)).add
      ((contDiff_eval_mvPolynomial_fin3 (F 2)).smul contDiff_const)
  have hgg := FiniteElement.setIntegral_simplex_closedInterior_trace_fderiv M hΦ_cont
  have htr : ∀ x : EuclideanSpace ℝ (Fin 3), LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
      (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      ∑ k : Fin 3, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv k (F k)) := fun x ↦ by
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    rw [LinearMap.trace_eq_sum_inner _ b]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_eq : b k = EuclideanSpace.single k (1 : ℝ) := by ext j; simp [b]
    have hΦ_sum : Φ = ∑ m : Fin 3, fun y : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval y.ofLp (F m) • EuclideanSpace.single m (1 : ℝ) := by
      rw [hΦ_eq]; ext y j; simp [Fin.sum_univ_three, Finset.sum_apply]
    have hfderiv : (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (b k) =
        ∑ m : Fin 3, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv k (F m)) •
          EuclideanSpace.single m (1 : ℝ) := by
      rw [hΦ_sum, fderiv_sum (fun m _ ↦
        ((contDiff_eval_mvPolynomial_fin3 (F m)).differentiable one_ne_zero x).smul_const _),
        sum_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [fderiv_smul_const ((contDiff_eval_mvPolynomial_fin3 (F m)).differentiable one_ne_zero x),
        ContinuousLinearMap.smulRight_apply, hk_eq, fderiv_eval_mvPolynomial_single]
    change ⟪b k, (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (b k)⟫ = _
    rw [hfderiv, inner_sum]; simp [hk_eq, EuclideanSpace.inner_single_left, PiLp.single_apply]
  simp_rw [htr, simplexFace_eq_faceOpposite_closedInterior,
    simplexOutwardNormal_eq_outwardUnitNormal] at hgg; exact hgg

/-- Scalar `x₀`-component specialization of the tetrahedral divergence theorem (Eq. `(mc2)`). -/
theorem integral_pderiv_zero_tetrahedron_eq_face_sum
    (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (f : MvPolynomial (Fin 3) ℝ) :
    ∫ x in M.closedInterior, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv 0 f) =
      ∑ i : Fin 4, M.outwardUnitNormal i 0 *
        ∫ x in (M.faceOpposite i).closedInterior, MvPolynomial.eval x.ofLp f ∂μHE[2] := by
  let F : Fin 3 → MvPolynomial (Fin 3) ℝ := ![f, 0, 0]
  have hdiv := div_theorem_tetrahedron_mvPolynomial M F
  rw [show (fun x : EuclideanSpace ℝ (Fin 3) ↦ ∑ k : Fin 3, MvPolynomial.eval x.ofLp
      (MvPolynomial.pderiv k (F k))) = fun x ↦ MvPolynomial.eval x.ofLp (MvPolynomial.pderiv 0 f)
      by ext x; rw [Fin.sum_univ_three]; simp [F]] at hdiv
  refine hdiv.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [show (fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪WithLp.toLp 2 (fun k ↦
      MvPolynomial.eval x.ofLp (F k)), M.outwardUnitNormal i⟫) = fun x ↦
      M.outwardUnitNormal i 0 * MvPolynomial.eval x.ofLp f by
      ext x; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [F, RCLike.inner_apply, conj_trivial],
    integral_const_mul]
private lemma pderiv_zero_prodChebyshevAntideriv (a b : Fin 3 → ℝ) (hab0 : a 0 ≠ b 0)
    (α : Fin 3 → ℕ) :
    MvPolynomial.pderiv 0 (prodChebyshevAntideriv a b α) = prodChebyshevPoly a b α := by
  apply MvPolynomial.funext; intro u; let x := WithLp.toLp 2 u
  rw [show u = x.ofLp from rfl, ← fderiv_eval_mvPolynomial_single,
    fderiv_eval_prodChebyshevAntideriv_e0 a b hab0 α x]
private lemma triangle_isSimple_and_enclosedRegion
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    t.toPolygon.IsSimple ℝ ∧ t.toPolygon.enclosedRegion = convexHull ℝ (Set.range t.points) := by
  rcases (t.signedArea_toPolygon_ne_zero stdPlaneOrientation).lt_or_gt with hneg | hpos
  · have hind_rev : AffineIndependent ℝ ![t.points 0, t.points 2, t.points 1] := by
      rw [← stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent,
        stdPlaneOrientation.areaForm_swap, neg_ne_zero]
      rw [Polygon.signedArea_three] at hneg; exact right_ne_zero_of_mul hneg.ne
    let t' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ⟨![t.points 0, t.points 2, t.points 1], hind_rev⟩
    have heq : t'.toPolygon = t.toPolygon.reverse := by
      apply Polygon.ext; intro j; rw [Polygon.reverse_apply]; fin_cases j <;> rfl
    have hconv' : t'.toPolygon.IsStrictlyPosConvex stdPlaneOrientation :=
      (t'.toPolygon_isStrictlyPosConvex_iff stdPlaneOrientation).mpr
        (by rw [heq, Polygon.signedArea_reverse]; linarith)
    have hh := hconv'.enclosedRegion_eq_hull
    rw [heq, Polygon.enclosedRegion_reverse, Polygon.hull_reverse, Polygon.hull_def,
      Polygon.vertexSet_def] at hh
    exact ⟨by simpa [heq] using hconv'.isSimple.reverse, hh⟩
  · have hconv := (t.toPolygon_isStrictlyPosConvex_iff stdPlaneOrientation).mpr hpos
    have hh := hconv.enclosedRegion_eq_hull
    rw [Polygon.hull_def, Polygon.vertexSet_def] at hh; exact ⟨hconv.isSimple, hh⟩
private lemma faceOpposite_rototranslation_rep
    (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i : Fin 4) :
    let ν := M.outwardUnitNormal i; let hν : ‖ν‖ = 1 := M.norm_outwardUnitNormal i
    let c := ⟪(M.faceOpposite i).points 0, ν⟫
    ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) 3, poly.IsSimple ℝ ∧
      (faceRototranslation hν c).symm '' (planeEmbed3 '' poly.enclosedRegion) =
        (M.faceOpposite i).closedInterior := by
  intro ν hν c; let Φ := faceRototranslation hν c
  have horth : ∀ k : Fin 3, ⟪(M.faceOpposite i).points k, ν⟫ = c := fun k ↦ by
    have h0 := Submodule.inner_left_of_mem_orthogonal (AffineSubspace.vsub_mem_direction
      (mem_affineSpan ℝ (Set.mem_range_self k)) (mem_affineSpan ℝ (Set.mem_range_self 0)))
      (M.outwardUnitNormal_mem_faceOpposite_orthogonal i)
    rw [vsub_eq_sub, real_inner_comm, inner_sub_left] at h0; linarith
  let pts2 : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun k ↦
    !₂[(Φ ((M.faceOpposite i).points k)) 0, (Φ ((M.faceOpposite i).points k)) 1]
  have hpe : ∀ k : Fin 3, Φ.symm (planeEmbed3 (pts2 k)) = (M.faceOpposite i).points k := fun k ↦ by
    have h2 : Φ ((M.faceOpposite i).points k) 2 = 0 := by
      rw [faceRototranslation_apply_two, horth k, sub_self]
    have heq : planeEmbed3 (pts2 k) = Φ ((M.faceOpposite i).points k) := by
      ext j; fin_cases j <;> simp [pts2, h2]
    rw [heq, Φ.symm_apply_apply]
  let ψ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    Φ.symm.toAffineMap.comp planeEmbed3.toLinearMap.toAffineMap
  let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨pts2, AffineIndependent.of_comp ψ
      ((funext hpe : ψ ∘ pts2 = _) ▸ (M.faceOpposite i).independent)⟩
  obtain ⟨hsim, henc⟩ := triangle_isSimple_and_enclosedRegion t; refine ⟨t.toPolygon, hsim, ?_⟩
  have hψ_inj : Function.Injective ψ := Φ.symm.injective.comp planeEmbed3.injective
  have himg : Φ.symm '' (planeEmbed3 '' t.toPolygon.enclosedRegion) = ψ '' t.closedInterior := by
    rw [henc, t.convexHull_eq_closedInterior]; ext x; simp [ψ]
  rw [himg, ← t.closedInterior_map hψ_inj]; congr 1; exact Affine.Simplex.ext hpe

/-- **Algorithm TetraFreeQ moment-reduction theorem (Eq. `(mc6)`) on any tetrahedron `M`**. -/
theorem integral_tetrahedron_prodChebyshev_eq_face_quadrature
    (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (a b : Fin 3 → ℝ) (hab0 : a 0 ≠ b 0)
    (n : ℕ) :
    ∃ (ν : Fin 4 → ℕ) (nodes : ∀ i : Fin 4, Fin (ν i) → EuclideanSpace ℝ (Fin 3))
      (weights : ∀ i : Fin 4, Fin (ν i) → ℝ), (∀ i, 1 ≤ ν i) ∧
      (∀ i j, nodes i j ∈ (M.faceOpposite i).closedInterior) ∧ (∀ i j, 0 < weights i j) ∧
      ∀ α : MultiIndex3 n,
        ∫ x in M.closedInterior, MvPolynomial.eval x.ofLp (prodChebyshevPoly a b α.1) =
          ∑ i : Fin 4, M.outwardUnitNormal i 0 *
            ∑ j : Fin (ν i), weights i j *
              MvPolynomial.eval (nodes i j).ofLp (prodChebyshevAntideriv a b α.1) := by
  classical
  have hface_ex : ∀ i : Fin 4, ∃ (νi : ℕ) (ni : Fin νi → EuclideanSpace ℝ (Fin 3))
      (wi : Fin νi → ℝ), 1 ≤ νi ∧ (∀ j, ni j ∈ (M.faceOpposite i).closedInterior) ∧
      (∀ j, 0 < wi j) ∧ ∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ n + 1 →
        ∫ x in (M.faceOpposite i).closedInterior, MvPolynomial.eval x.ofLp p ∂μHE[2] =
          ∑ j : Fin νi, wi j * MvPolynomial.eval (ni j).ofLp p := fun i ↦ by
    obtain ⟨poly, hsim, heq⟩ := faceOpposite_rototranslation_rep M i
    obtain ⟨νi, ni, wi, h1, hmem, hpos, hex⟩ :=
      exists_face_interior_quadrature_deg_succ (M.norm_outwardUnitNormal i)
        ⟪(M.faceOpposite i).points 0, M.outwardUnitNormal i⟫ poly hsim n
    refine ⟨νi, ni, wi, h1, fun j ↦ ?_, hpos, fun p hp ↦ ?_⟩
    · rw [← heq]; obtain ⟨y, ⟨z, hz, rfl⟩, hy⟩ := hmem j
      exact ⟨planeEmbed3 z, ⟨z, Polygon.mem_enclosedRegion_iff.mpr (Or.inl hz), rfl⟩, hy⟩
    · rw [← heq]; exact hex p hp
  choose ν nodes weights h1 hmem hpos hex using hface_ex
  refine ⟨ν, nodes, weights, h1, hmem, hpos, fun α ↦ ?_⟩
  rw [← pderiv_zero_prodChebyshevAntideriv a b hab0 α.1,
    integral_pderiv_zero_tetrahedron_eq_face_sum M (prodChebyshevAntideriv a b α.1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hex i (prodChebyshevAntideriv a b α.1)
    ((totalDegree_prodChebyshevAntideriv_le a b α.1).trans (Nat.add_le_add_right α.2 1))]

end TetrahedralQuadratureAndDivergence

/-! ### 5. Concrete Positive and Negative Non-Vacuity Witnesses -/

section Witnesses

/-- Positive 2D witness: the unit square has a degree-`2` interior PI rule summing to `1`. -/
theorem exists_interior_quadrature_unitSquarePolygon :
    ∃ (ν : ℕ) (nodes : Fin ν → EuclideanSpace ℝ (Fin 2)) (weights : Fin ν → ℝ),
      1 ≤ ν ∧ (∀ j, nodes j ∈ Polygon.unitSquarePolygon.openEnclosedRegion) ∧
      (∀ j, 0 < weights j) ∧ ∑ j : Fin ν, weights j = 1 := by
  obtain ⟨ν, nodes, weights, h1, hint, hpos, hex⟩ := exists_interior_quadrature_simple_polygon
    Polygon.unitSquarePolygon Polygon.isStrictlyPosConvex_unitSquarePolygon.isSimple 2
  have hvol : ∫ _ in Polygon.unitSquarePolygon.enclosedRegion, (1 : ℝ) = 1 := by
    rw [setIntegral_one_eq_measureReal, Polygon.measureReal_enclosedRegion_unitSquarePolygon]
  have hsum := hex (1 : MvPolynomial (Fin 2) ℝ) (by simp); simp only [map_one, mul_one] at hsum
  exact ⟨ν, nodes, weights, h1, hint, hpos, hsum.symm.trans hvol⟩

/-- Negative orientation witness (Remark 2.1): `rotXPiPlane` negates unit-square signed area. -/
theorem signedArea_map_rotXPiPlane_unitSquarePolygon :
    (Polygon.unitSquarePolygon.map rotXPiPlane.toLinearMap.toAffineMap).signedArea
        stdPlaneOrientation = -1 := by
  rw [signedArea_map_rotXPiPlane, Polygon.signedArea_unitSquarePolygon]

/-- Positive 3D witness: `N = 0` Stroud rule integrates `1` to `1 / 6` on corner tet. -/
theorem stroud_quadrature_orthogonalCornerTetrahedron_const :
    let M := EuclideanGeometry.orthogonalCornerTetrahedron
    let q : Fin 2 × Fin 2 × Fin 2 → ℝ :=
      fun p ↦ (6 * M.volume) * Quadrature.tetraStroudWeight 2 p
    ∑ p : Fin 2 × Fin 2 × Fin 2, q p = 1 / 6 := by
  intro M q
  have hsum : ∑ p : Fin 2 × Fin 2 × Fin 2, q p =
      (6 * M.volume) * ∑ p : Fin 2 × Fin 2 × Fin 2, Quadrature.tetraStroudWeight 2 p := by
    simp [q, Finset.mul_sum]
  rw [hsum, Quadrature.sum_tetraStroudWeight (by norm_num)]
  have hchart : ∀ u : Fin 3 → ℝ, tetAffineMap M u = WithLp.toLp 2 u := fun u ↦ by
    ext i; fin_cases i <;> simp [M, tetAffineMap_apply]
  have hvol : M.volume = 1 / 6 := by
    rw [M.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin,
      ← setIntegral_one_eq_measureReal]
    have himg : M.closedInterior = WithLp.toLp 2 '' refTetSet := by
      rw [← image_tetAffineMap_refTetSet M]; ext x; simp only [Set.mem_image]
      exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, (hchart u).symm⟩,
        by rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, hchart u⟩⟩
    have hpre : (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' refTetSet = M.closedInterior := by
      rw [himg]; ext v; exact ⟨fun hv ↦ ⟨v.ofLp, hv, rfl⟩, by rintro ⟨u, hu, rfl⟩; exact hu⟩
    rw [← hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
        (Fin 3)).setIntegral_preimage_emb
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
        (fun _ : Fin 3 → ℝ ↦ (1 : ℝ)) refTetSet,
      integral_refTetSet_eq_tetraIntegral continuousOn_const]
    have h0 := Quadrature.tetraIntegral_monomial_eq_stroudQuad (m := 1) (a := 0) (b := 0) (c := 0)
      (by omega)
    simp only [pow_zero, mul_one] at h0; rw [h0, Quadrature.tetraStroudQuad_const Nat.zero_lt_one 1]
  rw [hvol]; norm_num

end Witnesses
end Papers.arxiv_2211_16620
end
