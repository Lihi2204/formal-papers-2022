module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Waters and Matthew Cherrie, "The normal map as a vector field", arXiv:2209.04279,
https://arxiv.org/abs/2209.04279 (Balkan Journal of Geometry and its Applications, 2022).
Original paper copyright (c) 2022 Thomas Waters and Matthew Cherrie, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import PaperLib.Geometry.Manifold.PoincareHopf.Theorem

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Normalize
import Papers.arxiv_2209_04279.SurfaceDistSqMorse
import Papers.arxiv_2209_04279.SurfaceNormalMap
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# Section 4B: `S³` Two-Point Compactification and Pole Indices `i_N = -1`, `i_S = -1`

Constructs the explicit `S³` two-point compactification of the surface normal map from Section 4
of *The normal map as a vector field* (`arXiv:2209.04279`, lines 156–164):

* **Two-point compactification `S² × ℝ → S³` (`sphereTwoProdRealToSphereThree`)**: constructs the
  explicit central compactification `(x, ρ) ↦ (1 + ρ²)^{-1/2} (x, ρ)` onto
  `S³ \ {s3NorthPole, s3SouthPole}` together with its inverse `sphereThreeToSphereTwoProdReal`.
* **Compactified surface normal-map vector field `compactifiedSurfaceNormalMap` on `S³`**: for a
  `C²` immersed surface `r : S² → ℝ³` with continuous unit normal `n : S² → ℝ³` and point
  `p : ℝ³`, builds a continuous tangent vector field on `S³` vanishing at `s3NorthPole`,
  `s3SouthPole`, and precisely the compactified finite critical points `Φ(x, ρ)` where
  `r x + ρ • n x - p = 0`.
* **Individual pole indices `i_N = -1` and `i_S = -1`**: computes the Fréchet derivative of the
  compactified field in the stereographic charts around `s3NorthPole` and `s3SouthPole` to equal
  `-id`, proving `PoincareHopf.vectorFieldIndex ... s3NorthPole = -1` and
  `PoincareHopf.vectorFieldIndex ... s3SouthPole = -1` individually and deducing
  `∑ z ∈ finPts, ind(V, z) = 2` from `χ(S³) = 0`.

## Main declarations

* `Papers.arxiv_2209_04279.s3NorthPole`, `Papers.arxiv_2209_04279.s3SouthPole`,
  `Papers.arxiv_2209_04279.sphereTwoProdRealToSphereThree`,
  `Papers.arxiv_2209_04279.sphereThreeToSphereTwoProdReal`.
* `Papers.arxiv_2209_04279.compactifiedSurfaceNormalMap`,
  `Papers.arxiv_2209_04279.continuous_compactifiedSurfaceNormalMap`,
  `Papers.arxiv_2209_04279.compactifiedSurfaceNormalMap_eq_zero_iff_normal`,
  `Papers.arxiv_2209_04279.vectorFieldIndex_compactifiedSurfaceNormalMap_northPole`,
  `Papers.arxiv_2209_04279.vectorFieldIndex_compactifiedSurfaceNormalMap_southPole`,
  `Papers.arxiv_2209_04279.compactifiedSurfaceNormalMap_finite_index_sum`.

## Source correspondence

* `normal_map_vector_field.tex` (`arXiv:2209.04279`, Section 4, lines 156–164).

## Formalization Notes

For a `C²` immersion `r : S² → ℝ³` with unit normal `n`, the tangential component of
`compactifiedSurfaceNormalMap` uses the round gradient `(d(r ∘ normalize)_x)^* (r x - p)` of
`D²_p`, whose zeros coincide exactly with `r x + ρ • n x - p = 0` and whose scaling by
`(1 + ρ²)^{-1/2}` preserves all finite zeros while making the compactified field differentiable at
both poles `N` and `S` on `S³` with chart derivative `-id`.
-/

public section

noncomputable section

open Bundle Filter Metric Module PaperLib Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff EuclideanSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2209_04279

/-! ### Section 4B: `S³` Two-Point Compactification and Pole Indices `i_N = -1`, `i_S = -1` -/

section SphereThreeCompactification

local instance instFactFinrankSphereThree :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 3

local instance instFactFinrankSphereTwoCompact :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 2

/-- North pole `(0, 0, 0, 1)` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1`
(corresponding to `ρ → +∞`). -/
@[expose]
def s3NorthPole : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨WithLp.toLp 2 ![0, 0, 0, 1], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_four]⟩

theorem s3NorthPole_def :
    (s3NorthPole : EuclideanSpace ℝ (Fin 4)) = WithLp.toLp 2 ![0, 0, 0, 1] := rfl

/-- South pole `(0, 0, 0, -1)` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1`
(corresponding to `ρ → -∞`). -/
@[expose]
def s3SouthPole : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨WithLp.toLp 2 ![0, 0, 0, -1], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_four]⟩

theorem s3SouthPole_def :
    (s3SouthPole : EuclideanSpace ℝ (Fin 4)) = WithLp.toLp 2 ![0, 0, 0, -1] := rfl

theorem s3NorthPole_ne_s3SouthPole : s3NorthPole ≠ s3SouthPole := by
  intro h
  have h3 := congrArg (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
    (y : EuclideanSpace ℝ (Fin 4)) 3) h
  simp [s3NorthPole, s3SouthPole] at h3
  norm_num at h3

/-- Spatial `(y 0, y 1, y 2)` projection of a point `y ∈ ℝ⁴` into `ℝ³`. -/
@[expose]
def s3SpatialProj (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![y 0, y 1, y 2]

@[simp]
theorem s3SpatialProj_apply (y : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) :
    s3SpatialProj y i = y i.castSucc := by
  fin_cases i <;> rfl

private def s3SpatialProjCLM :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 0).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ 0) +
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 1).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ 1) +
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ 2)

private theorem s3SpatialProjCLM_apply (y : EuclideanSpace ℝ (Fin 4)) :
    s3SpatialProjCLM y = s3SpatialProj y := by
  ext i; fin_cases i <;> simp [s3SpatialProjCLM, s3SpatialProj, EuclideanSpace.basisFun_apply]

/-- Continuous linear embedding `(v, c) ↦ (v₀, v₁, v₂, c)` from `ℝ³ × ℝ` to `ℝ⁴`. -/
private def embedR3ProdRToR4 :
    EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).comp
      (ContinuousLinearMap.fst ℝ _ _)).smulRight (EuclideanSpace.basisFun (Fin 4) ℝ 0) +
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).comp
      (ContinuousLinearMap.fst ℝ _ _)).smulRight (EuclideanSpace.basisFun (Fin 4) ℝ 1) +
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).comp
      (ContinuousLinearMap.fst ℝ _ _)).smulRight (EuclideanSpace.basisFun (Fin 4) ℝ 2) +
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).smulRight
      (EuclideanSpace.basisFun (Fin 4) ℝ 3)

private theorem embedR3ProdRToR4_apply (v : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    embedR3ProdRToR4 (v, c) = WithLp.toLp 2 ![v 0, v 1, v 2, c] := by
  ext i; fin_cases i <;> simp [embedR3ProdRToR4, EuclideanSpace.basisFun_apply]

private theorem inner_embedR3ProdRToR4 (y : EuclideanSpace ℝ (Fin 4))
    (v : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    inner ℝ y (embedR3ProdRToR4 (v, c)) = inner ℝ (s3SpatialProj y) v + y 3 * c := by
  rw [embedR3ProdRToR4_apply, PiLp.inner_apply, Fin.sum_univ_four,
    PiLp.inner_apply, Fin.sum_univ_three]
  simp [s3SpatialProj]
  ring

theorem norm_sq_s3SpatialProj_add_sq (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖s3SpatialProj (y : EuclideanSpace ℝ (Fin 4))‖ ^ 2 + ((y : EuclideanSpace ℝ (Fin 4)) 3) ^ 2 =
      1 := by
  have h1 : ‖(y : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm.1 y.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h1
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simpa [s3SpatialProj, Real.norm_eq_abs, sq_abs] using h1

theorem s3SpatialProj_eq_zero_iff (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    s3SpatialProj (y : EuclideanSpace ℝ (Fin 4)) = 0 ↔ y = s3NorthPole ∨ y = s3SouthPole := by
  have hsq := norm_sq_s3SpatialProj_add_sq y
  constructor
  · intro hw
    rw [hw, norm_zero, sq, mul_zero, zero_add, sq_eq_one_iff] at hsq
    rcases hsq with h1 | hm1
    · left
      ext i; fin_cases i
      · exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hw
      · exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hw
      · exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hw
      · exact h1
    · right
      ext i; fin_cases i
      · exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hw
      · exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hw
      · exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hw
      · exact hm1
  · rintro (rfl | rfl) <;> ext i <;> fin_cases i <;> simp [s3SpatialProj, s3NorthPole, s3SouthPole]

/-- Two-point compactification embedding `Φ : S² × ℝ → S³` given by
`(x, ρ) ↦ (1 + ρ²)^{-1/2} (x₀, x₁, x₂, ρ)`. -/
@[expose]
def sphereTwoProdRealToSphereThree
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (ρ : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨(Real.sqrt (1 + ρ ^ 2))⁻¹ • WithLp.toLp 2
      ![(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1,
        (x : EuclideanSpace ℝ (Fin 3)) 2, ρ], by
    rw [mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    have hx1 : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.1 x.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hx1
    have hnorm : ‖(WithLp.toLp 2 ![(x : EuclideanSpace ℝ (Fin 3)) 0,
        (x : EuclideanSpace ℝ (Fin 3)) 1, (x : EuclideanSpace ℝ (Fin 3)) 2, ρ] :
        EuclideanSpace ℝ (Fin 4))‖ = Real.sqrt (1 + ρ ^ 2) := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have hx' : (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
          (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
        simpa [Real.norm_eq_abs, sq_abs] using hx1
      simp [Real.norm_eq_abs, sq_abs]
      linarith
    rw [hnorm, inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne']⟩

theorem sphereTwoProdRealToSphereThree_def
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (ρ : ℝ) :
    (sphereTwoProdRealToSphereThree x ρ : EuclideanSpace ℝ (Fin 4)) =
      (Real.sqrt (1 + ρ ^ 2))⁻¹ • WithLp.toLp 2
        ![(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1,
          (x : EuclideanSpace ℝ (Fin 3)) 2, ρ] :=
  rfl

theorem sphereTwoProdRealToSphereThree_ne_northPole
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (ρ : ℝ) :
    sphereTwoProdRealToSphereThree x ρ ≠ s3NorthPole := by
  intro h
  have h3 := congrArg (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
    (y : EuclideanSpace ℝ (Fin 4)) 3) h
  change (Real.sqrt (1 + ρ ^ 2))⁻¹ * ρ = 1 at h3
  have hlt : ρ < Real.sqrt (1 + ρ ^ 2) := by
    calc
      ρ ≤ |ρ| := le_abs_self ρ
      _ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq_eq_abs ρ).symm
      _ < Real.sqrt (1 + ρ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hden : 0 < Real.sqrt (1 + ρ ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [inv_mul_eq_div, div_eq_one_iff_eq hden.ne'] at h3
  linarith

theorem sphereTwoProdRealToSphereThree_ne_southPole
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (ρ : ℝ) :
    sphereTwoProdRealToSphereThree x ρ ≠ s3SouthPole := by
  intro h
  have h3 := congrArg (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
    (y : EuclideanSpace ℝ (Fin 4)) 3) h
  change (Real.sqrt (1 + ρ ^ 2))⁻¹ * ρ = -1 at h3
  have hlt : -Real.sqrt (1 + ρ ^ 2) < ρ := by
    have h1 : -ρ ≤ |ρ| := neg_le_abs ρ
    have h2 : |ρ| = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq_eq_abs ρ).symm
    have h3' : Real.sqrt (ρ ^ 2) < Real.sqrt (1 + ρ ^ 2) :=
      Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith
  have hden : 0 < Real.sqrt (1 + ρ ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [inv_mul_eq_div, div_eq_iff hden.ne'] at h3
  linarith

/-- Inverse of `sphereTwoProdRealToSphereThree` on `S³ \ {s3NorthPole, s3SouthPole}`:
`y = (w, t) ↦ (‖w‖⁻¹ • w, t / ‖w‖)`. -/
@[expose]
def sphereThreeToSphereTwoProdReal
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hyN : y ≠ s3NorthPole) (hyS : y ≠ s3SouthPole) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ :=
  let w := s3SpatialProj (y : EuclideanSpace ℝ (Fin 4))
  have hw0 : w ≠ 0 := by
    intro h0
    rcases (s3SpatialProj_eq_zero_iff y).1 h0 with rfl | rfl
    · exact hyN rfl
    · exact hyS rfl
  (⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 <| by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]⟩,
   (y : EuclideanSpace ℝ (Fin 4)) 3 / ‖w‖)

theorem sphereThreeToSphereTwoProdReal_def
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hyN : y ≠ s3NorthPole) (hyS : y ≠ s3SouthPole) :
    ((sphereThreeToSphereTwoProdReal y hyN hyS).1 : EuclideanSpace ℝ (Fin 3)) =
      ‖s3SpatialProj (y : EuclideanSpace ℝ (Fin 4))‖⁻¹ •
        s3SpatialProj (y : EuclideanSpace ℝ (Fin 4)) ∧
    (sphereThreeToSphereTwoProdReal y hyN hyS).2 =
      (y : EuclideanSpace ℝ (Fin 4)) 3 / ‖s3SpatialProj (y : EuclideanSpace ℝ (Fin 4))‖ :=
  ⟨rfl, rfl⟩

theorem sphereTwoProdRealToSphereThree_left_inv
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (ρ : ℝ) :
    sphereThreeToSphereTwoProdReal (sphereTwoProdRealToSphereThree x ρ)
      (sphereTwoProdRealToSphereThree_ne_northPole x ρ)
      (sphereTwoProdRealToSphereThree_ne_southPole x ρ) = (x, ρ) := by
  let y := sphereTwoProdRealToSphereThree x ρ
  let c := (Real.sqrt (1 + ρ ^ 2))⁻¹
  have hc : 0 < c := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hw : s3SpatialProj (y : EuclideanSpace ℝ (Fin 4)) = c • (x : EuclideanSpace ℝ (Fin 3)) := by
    ext i; fin_cases i <;> simp [y, c, sphereTwoProdRealToSphereThree, s3SpatialProj]
  have hwnorm : ‖s3SpatialProj (y : EuclideanSpace ℝ (Fin 4))‖ = c := by
    rw [hw, norm_smul, Real.norm_of_nonneg hc.le, mem_sphere_zero_iff_norm.1 x.2, mul_one]
  apply Prod.ext
  · apply Subtype.ext
    change ‖s3SpatialProj (y : EuclideanSpace ℝ (Fin 4))‖⁻¹ •
        s3SpatialProj (y : EuclideanSpace ℝ (Fin 4)) = (x : EuclideanSpace ℝ (Fin 3))
    rw [hwnorm, hw, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  · change (y : EuclideanSpace ℝ (Fin 4)) 3 / ‖s3SpatialProj (y : EuclideanSpace ℝ (Fin 4))‖ = ρ
    have hy3 : (y : EuclideanSpace ℝ (Fin 4)) 3 = c * ρ := by
      simp [y, c, sphereTwoProdRealToSphereThree]
    rw [hwnorm, hy3, mul_div_cancel_left₀ ρ hc.ne']

theorem sphereTwoProdRealToSphereThree_right_inv
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hyN : y ≠ s3NorthPole) (hyS : y ≠ s3SouthPole) :
    let xr := sphereThreeToSphereTwoProdReal y hyN hyS
    sphereTwoProdRealToSphereThree xr.1 xr.2 = y := by
  intro xr
  let w := s3SpatialProj (y : EuclideanSpace ℝ (Fin 4))
  have hw0 : w ≠ 0 := by
    intro h0
    rcases (s3SpatialProj_eq_zero_iff y).1 h0 with rfl | rfl
    · exact hyN rfl
    · exact hyS rfl
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hsq : ‖w‖ ^ 2 + ((y : EuclideanSpace ℝ (Fin 4)) 3) ^ 2 = 1 :=
    norm_sq_s3SpatialProj_add_sq y
  have hsqrt : Real.sqrt (1 + xr.2 ^ 2) = ‖w‖⁻¹ := by
    have hr : xr.2 = (y : EuclideanSpace ℝ (Fin 4)) 3 / ‖w‖ := rfl
    rw [hr, ← sq_eq_sq₀ (Real.sqrt_nonneg _) (inv_nonneg.2 hwn.le), Real.sq_sqrt (by positivity)]
    field_simp [hwn.ne']
    linarith
  have hx1 : (xr.1 : EuclideanSpace ℝ (Fin 3)) = ‖w‖⁻¹ • w := rfl
  have hx2 : xr.2 = (y : EuclideanSpace ℝ (Fin 4)) 3 / ‖w‖ := rfl
  have hcsq : (Real.sqrt (1 + xr.2 ^ 2))⁻¹ = ‖w‖ := by rw [hsqrt, inv_inv]
  ext i
  rw [sphereTwoProdRealToSphereThree_def, PiLp.smul_apply, smul_eq_mul, hcsq]
  fin_cases i
  · change ‖w‖ * (‖w‖⁻¹ * w 0) = (y : EuclideanSpace ℝ (Fin 4)) 0
    rw [mul_inv_cancel_left₀ hwn.ne']; rfl
  · change ‖w‖ * (‖w‖⁻¹ * w 1) = (y : EuclideanSpace ℝ (Fin 4)) 1
    rw [mul_inv_cancel_left₀ hwn.ne']; rfl
  · change ‖w‖ * (‖w‖⁻¹ * w 2) = (y : EuclideanSpace ℝ (Fin 4)) 2
    rw [mul_inv_cancel_left₀ hwn.ne']; rfl
  · simp [hx2]
    field_simp [hwn.ne']

/-- Ray-homogeneous extension `x ↦ r(x / ‖x‖)` of `r : S² → ℝ³` to `ℝ³ \ {0}` (and `0` at `0`). -/
private def surfaceRayExt
    (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if hx : x = 0 then 0
  else r ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 <| by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]⟩

private theorem contDiffAt_surfaceRayExt
    {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    (hr : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 r)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (surfaceRayExt r) x := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hxU : x ∈ U := hx
  have hgn_md : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 2) 2
      (fun z : U ↦ (⟨NormedSpace.normalize (z : EuclideanSpace ℝ (Fin 3)),
        mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize_eq_one_iff.2 z.2)⟩ :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    @TauCeti.contMDiff_normalize_sphere (EuclideanSpace ℝ (Fin 3)) _ _ 2 2
      (TauCeti.finrank_euclideanSpace_fin_succ_fact 2)
  have hcomp := ((hr _).comp ⟨x, hxU⟩ (hgn_md ⟨x, hxU⟩)).extend_subtypeVal (fun _ ↦ 0)
  rw [contMDiffAt_iff_contDiffAt] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hx] with z hz
  have hz0 : z ≠ 0 := hz
  change surfaceRayExt r z =
    Subtype.val.extend _ (fun _ ↦ 0) (Subtype.val (⟨z, hz⟩ : U))
  rw [Subtype.val_injective.extend_apply]
  simp [surfaceRayExt, hz0, NormedSpace.normalize]

/-- Tangential gradient field `(d(r ∘ normalize)_x)^* (r x - p) ∈ x^⊥ ⊂ ℝ³` on `S²`. -/
def surfaceGradTangent
    (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3) :=
  (fderiv ℝ (surfaceRayExt r) (x : EuclideanSpace ℝ (Fin 3))).adjoint (r x - p)

private theorem fderiv_surfaceRayExt_self
    {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    (hr : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 r)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    fderiv ℝ (surfaceRayExt r) (x : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) =
      0 := by
  have hx0 : (x : EuclideanSpace ℝ (Fin 3)) ≠ 0 := ne_zero_of_mem_unit_sphere x
  have hcd := contDiffAt_surfaceRayExt hr hx0
  have hconst : (fun t : ℝ ↦ surfaceRayExt r (t • (x : EuclideanSpace ℝ (Fin 3)))) =ᶠ[𝓝 (1 : ℝ)]
      fun _ ↦ r x := by
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)] with t ht
    have htz : t • (x : EuclideanSpace ℝ (Fin 3)) ≠ 0 := smul_ne_zero (ne_of_gt ht) hx0
    have hnorm : ‖t • (x : EuclideanSpace ℝ (Fin 3))‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht), mem_sphere_zero_iff_norm.1 x.2, mul_one]
    have hpt : (⟨‖t • (x : EuclideanSpace ℝ (Fin 3))‖⁻¹ •
        (t • (x : EuclideanSpace ℝ (Fin 3))), mem_sphere_zero_iff_norm.2 <| by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.2 htz)]⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = x := by
      apply Subtype.ext
      dsimp only
      rw [hnorm, smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul]
    simp [surfaceRayExt, htz, hpt]
  have hd1 : HasDerivAt (fun t : ℝ ↦ surfaceRayExt r (t • (x : EuclideanSpace ℝ (Fin 3))))
      (fderiv ℝ (surfaceRayExt r) (x : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)))
      1 := by
    have hl : HasDerivAt (fun t : ℝ ↦ t • (x : EuclideanSpace ℝ (Fin 3)))
        (x : EuclideanSpace ℝ (Fin 3)) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const (x : EuclideanSpace ℝ (Fin 3))
    have hf : HasFDerivAt (surfaceRayExt r)
        (fderiv ℝ (surfaceRayExt r) (x : EuclideanSpace ℝ (Fin 3)))
        ((1 : ℝ) • (x : EuclideanSpace ℝ (Fin 3))) := by
      simpa using (hcd.differentiableAt (by norm_num)).hasFDerivAt
    exact hf.comp_hasDerivAt 1 hl
  have hd2 : HasDerivAt (fun _ : ℝ ↦ r x) 0 1 := hasDerivAt_const 1 (r x)
  exact hd1.unique (hd2.congr_of_eventuallyEq hconst)

theorem inner_surfaceGradTangent_zero
    {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    (hr : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 r)
    (p : EuclideanSpace ℝ (Fin 3))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    inner ℝ (x : EuclideanSpace ℝ (Fin 3)) (surfaceGradTangent r p x) = 0 := by
  rw [surfaceGradTangent, ContinuousLinearMap.adjoint_inner_right, fderiv_surfaceRayExt_self hr x,
    inner_zero_left]

theorem continuous_surfaceGradTangent
    {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    (hr : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 r)
    (p : EuclideanSpace ℝ (Fin 3)) :
    Continuous (surfaceGradTangent r p) := by
  have hf : Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      fderiv ℝ (surfaceRayExt r) (x : EuclideanSpace ℝ (Fin 3))) := by
    rw [continuous_iff_continuousAt]
    intro x
    have hcd := contDiffAt_surfaceRayExt hr (ne_zero_of_mem_unit_sphere x)
    have hfd_cont : ContinuousAt (fderiv ℝ (surfaceRayExt r)) (x : EuclideanSpace ℝ (Fin 3)) :=
      hcd.continuousAt_fderiv two_ne_zero
    exact hfd_cont.comp continuous_subtype_val.continuousAt
  have hadj : Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (fderiv ℝ (surfaceRayExt r) (x : EuclideanSpace ℝ (Fin 3))).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp hf
  exact hadj.clm_apply (hr.continuous.sub continuous_const)

private theorem mem_orthogonal_range_fderiv_surfaceRayExt_iff
    {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    (hr : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 r)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (z : EuclideanSpace ℝ (Fin 3)) :
    z ∈ (LinearMap.range (fderiv ℝ (surfaceRayExt r) (x : EuclideanSpace ℝ (Fin 3))).toLinearMap)ᗮ ↔
      ∀ v : TangentSpace (𝓡 2) x,
        inner ℝ z (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r x v) = 0 := by
  let A := fderiv ℝ (surfaceRayExt r) (x : EuclideanSpace ℝ (Fin 3))
  have hcomp : ∀ u : TangentSpace (𝓡 2) x,
      A (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) x u) =
      (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r x u : EuclideanSpace ℝ (Fin 3)) := by
    intro u
    have hmd1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (surfaceRayExt r) (x : EuclideanSpace ℝ (Fin 3)) :=
      ((contDiffAt_surfaceRayExt hr (ne_zero_of_mem_unit_sphere x)).differentiableAt
        (by norm_num)).mdifferentiableAt
    have hmd2 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) x :=
      (contMDiff_coe_sphere (n := 2) (m := 1)).mdifferentiable one_ne_zero x
    have hfn : surfaceRayExt r ∘ ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        EuclideanSpace ℝ (Fin 3)) = r := by
      ext y i
      have hy0 : (y : EuclideanSpace ℝ (Fin 3)) ≠ 0 := ne_zero_of_mem_unit_sphere y
      have hy1 : ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
      simp [surfaceRayExt, hy0, hy1]
    have hmc := mfderiv_comp (I := 𝓡 2) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x hmd1 hmd2
    have hmc_u := congrArg (fun L ↦ L u) hmc
    have hr_eq : (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (surfaceRayExt r ∘ ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
          EuclideanSpace ℝ (Fin 3))) x u : EuclideanSpace ℝ (Fin 3)) =
        (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r x u : EuclideanSpace ℝ (Fin 3)) := by
      rw [hfn]
    rw [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv] at hmc_u
    exact (hr_eq.symm.trans hmc_u).symm
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hmem v
    let rv : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r x v
    change inner ℝ z rv = 0
    rw [real_inner_comm]
    change inner ℝ
        (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r x v : EuclideanSpace ℝ (Fin 3)) z = 0
    rw [← hcomp v]
    exact hmem _ ⟨_, rfl⟩
  · rintro horth _ ⟨v, rfl⟩
    have hv_orth : v - inner ℝ (x : EuclideanSpace ℝ (Fin 3)) v •
        (x : EuclideanSpace ℝ (Fin 3)) ∈
        (Submodule.span ℝ {(x : EuclideanSpace ℝ (Fin 3))})ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 x.2,
        one_pow, mul_one, real_inner_comm, sub_self]
    let vt : TangentSpace (𝓡 2) x := (TauCeti.sphereTangentEquiv x).symm ⟨_, hv_orth⟩
    have hvt : (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) x vt :
          EuclideanSpace ℝ (Fin 3)) =
        v - inner ℝ (x : EuclideanSpace ℝ (Fin 3)) v • (x : EuclideanSpace ℝ (Fin 3)) := by
      have h1 := TauCeti.coe_sphereTangentEquiv_apply x vt
      have h2 : TauCeti.sphereTangentEquiv x vt = ⟨_, hv_orth⟩ :=
        (TauCeti.sphereTangentEquiv x).apply_symm_apply _
      rw [h2] at h1
      exact h1.symm
    have hAv : A v = (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r x vt :
        EuclideanSpace ℝ (Fin 3)) := by
      rw [← hcomp vt, hvt, map_sub, map_smul, fderiv_surfaceRayExt_self hr x, smul_zero, sub_zero]
    let rvt : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r x vt
    change inner ℝ (A v) z = 0
    rw [hAv]
    change inner ℝ rvt z = 0
    rw [real_inner_comm]
    exact horth vt

theorem surfaceGradTangent_eq_zero_iff_normal
    {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    (hr : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 r)
    (p : EuclideanSpace ℝ (Fin 3))
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hinj : Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r x))
    {n₀ : EuclideanSpace ℝ (Fin 3)} (hn₀ : ‖n₀‖ = 1)
    (horth : ∀ v : TangentSpace (𝓡 2) x,
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r x v) n₀ = 0) :
    surfaceGradTangent r p x = 0 ↔ ∃ ρ : ℝ, r x + ρ • n₀ - p = 0 := by
  have hiff : surfaceGradTangent r p x = 0 ↔
      mfderiv (𝓡 2) 𝓘(ℝ) (surfaceDistSqSphere r p) x = 0 := by
    have hker : surfaceGradTangent r p x = 0 ↔
        r x - p ∈ (LinearMap.range
          (fderiv ℝ (surfaceRayExt r) (x : EuclideanSpace ℝ (Fin 3))).toLinearMap)ᗮ := by
      constructor
      · intro h0
        rw [Submodule.mem_orthogonal]
        rintro w ⟨v, rfl⟩
        have h1 : inner ℝ v (surfaceGradTangent r p x) = 0 := by rw [h0, inner_zero_right]
        rw [surfaceGradTangent, ContinuousLinearMap.adjoint_inner_right] at h1
        exact h1
      · intro hmem
        rw [Submodule.mem_orthogonal] at hmem
        have h1 : inner ℝ ((fderiv ℝ (surfaceRayExt r) (x : EuclideanSpace ℝ (Fin 3)))
            (surfaceGradTangent r p x)) (r x - p) = 0 :=
          hmem _ ⟨surfaceGradTangent r p x, rfl⟩
        rw [← ContinuousLinearMap.adjoint_inner_right] at h1
        exact inner_self_eq_zero.1 h1
    rw [hker, mem_orthogonal_range_fderiv_surfaceRayExt_iff hr x]
    have hmd_r : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r x :=
      hr.mdifferentiable (by decide) x
    constructor
    · intro hhorth
      ext v
      let w : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r x v
      have hzero : 2 * inner ℝ (r x - p) w =
          mfderiv (𝓡 2) 𝓘(ℝ) (surfaceDistSqSphere r p) x v :=
        (mfderiv_surfaceDistSqSphere (p := p) hmd_r v).symm
      rw [hhorth v, mul_zero] at hzero
      rw [zero_apply]
      exact hzero.symm
    · intro hcrit v
      have hv := congrArg (fun f ↦ f v) hcrit
      rw [mfderiv_surfaceDistSqSphere (p := p) hmd_r v, zero_apply] at hv
      let rv : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r x v
      have hmul : 2 * inner ℝ (r x - p) rv = 0 := hv
      exact (mul_eq_zero.1 hmul).resolve_left two_ne_zero
  exact hiff.trans (criticalPoint_surfaceDistSqSphere_iff_normal
    (hr.mdifferentiable (by decide) x) hinj hn₀ horth)

/-- Ambient `ℝ⁴` vector field representing the two-point compactification of the normal map
vector field on `S³` for a `C²` surface `r : S² → ℝ³`, unit normal `n : S² → ℝ³`, and `p : ℝ³`. -/
private def compactifiedSurfaceNormalMapAmb
    (r n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4) :=
  let w := s3SpatialProj (y : EuclideanSpace ℝ (Fin 4))
  let t := (y : EuclideanSpace ℝ (Fin 4)) 3
  if hw : w = 0 then 0
  else
    let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 <| by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]⟩
    let u := surfaceGradTangent r p x
    let c₀ := inner ℝ (r x - p) (n x)
    embedR3ProdRToR4 (‖w‖ ^ 2 • u - t ^ 2 • w - (t * ‖w‖ * c₀) • w,
      t * ‖w‖ ^ 2 + ‖w‖ ^ 3 * c₀)

private theorem inner_compactifiedSurfaceNormalMapAmb_zero
    {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    (hr : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 r)
    (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    inner ℝ (y : EuclideanSpace ℝ (Fin 4)) (compactifiedSurfaceNormalMapAmb r n p y) = 0 := by
  dsimp only [compactifiedSurfaceNormalMapAmb]
  split_ifs with hw
  · exact inner_zero_right _
  · rw [inner_embedR3ProdRToR4]
    let w := s3SpatialProj (y : EuclideanSpace ℝ (Fin 4))
    let t := (y : EuclideanSpace ℝ (Fin 4)) 3
    let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 <| by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]⟩
    have hwu : inner ℝ w (surfaceGradTangent r p x) = 0 := by
      have hx_u : inner ℝ (x : EuclideanSpace ℝ (Fin 3)) (surfaceGradTangent r p x) = 0 :=
        inner_surfaceGradTangent_zero hr p x
      have hwx : w = ‖w‖ • (x : EuclideanSpace ℝ (Fin 3)) := by
        change w = ‖w‖ • (‖w‖⁻¹ • w)
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_smul]
      rw [hwx, real_inner_smul_left, hx_u, mul_zero]
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, hwu, mul_zero, zero_sub,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring

private theorem compactifiedSurfaceNormalMapAmb_approx_bound
    {r n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    (hr : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 r)
    (hn : Continuous n) (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ‖compactifiedSurfaceNormalMapAmb r n p y -
          embedR3ProdRToR4 (-s3SpatialProj (y : EuclideanSpace ℝ (Fin 4)), 0)‖ ≤
        C * ‖s3SpatialProj (y : EuclideanSpace ℝ (Fin 4))‖ ^ 2 := by
  obtain ⟨Cu, hCu⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_surfaceGradTangent hr p).continuousOn
  have hc_cont : Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      inner ℝ (r x - p) (n x)) :=
    (hr.continuous.sub continuous_const).inner hn
  obtain ⟨Cc, hCc⟩ := isCompact_univ.exists_bound_of_continuousOn hc_cont.continuousOn
  let K := ‖(embedR3ProdRToR4 : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4))‖
  refine ⟨K * (max Cu 0 + max Cc 0 + 2), by positivity, fun y ↦ ?_⟩
  let w := s3SpatialProj (y : EuclideanSpace ℝ (Fin 4))
  let t := (y : EuclideanSpace ℝ (Fin 4)) 3
  have hsq : ‖w‖ ^ 2 + t ^ 2 = 1 := norm_sq_s3SpatialProj_add_sq y
  have hw_le : ‖w‖ ≤ 1 := by nlinarith [sq_nonneg t, norm_nonneg w]
  have ht_le : |t| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg ‖w‖]
  by_cases hw : w = 0
  · have hzero_amb : compactifiedSurfaceNormalMapAmb r n p y = 0 := by
      simp [compactifiedSurfaceNormalMapAmb, hw, w]
    have hw' : s3SpatialProj (y : EuclideanSpace ℝ (Fin 4)) = 0 := hw
    have h0_zero : embedR3ProdRToR4 (0, 0) = 0 := embedR3ProdRToR4.map_zero
    rw [hzero_amb, hw', neg_zero, h0_zero, sub_self, norm_zero]
    positivity
  · dsimp only [compactifiedSurfaceNormalMapAmb]
    split_ifs with h0
    · exact (hw h0).elim
    let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 <| by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]⟩
    let u := surfaceGradTangent r p x
    let c₀ := inner ℝ (r x - p) (n x)
    have hu_bd : ‖u‖ ≤ max Cu 0 := le_trans (hCu x (mem_univ x)) (le_max_left Cu (0 : ℝ))
    have hc_bd : |c₀| ≤ max Cc 0 := by
      simpa [Real.norm_eq_abs] using le_trans (hCc x (mem_univ x)) (le_max_left Cc (0 : ℝ))
    have hdiff : embedR3ProdRToR4 (‖w‖ ^ 2 • u - t ^ 2 • w - (t * ‖w‖ * c₀) • w,
          t * ‖w‖ ^ 2 + ‖w‖ ^ 3 * c₀) - embedR3ProdRToR4 (-w, 0) =
        embedR3ProdRToR4 (‖w‖ ^ 2 • u + (1 - t ^ 2) • w - (t * ‖w‖ * c₀) • w,
          t * ‖w‖ ^ 2 + ‖w‖ ^ 3 * c₀) := by
      rw [← map_sub]
      congr 1
      ext i
      · simp [sub_eq_add_neg]; ring
      · simp
    rw [hdiff]
    have hnorm_pair : ‖(‖w‖ ^ 2 • u + (1 - t ^ 2) • w - (t * ‖w‖ * c₀) • w,
        t * ‖w‖ ^ 2 + ‖w‖ ^ 3 * c₀)‖ ≤
        (max Cu 0 + max Cc 0 + 2) * ‖w‖ ^ 2 := by
      have h1 : ‖‖w‖ ^ 2 • u‖ ≤ max Cu 0 * ‖w‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_comm (max Cu 0)]
        exact mul_le_mul_of_nonneg_left hu_bd (sq_nonneg _)
      have h2 : ‖(1 - t ^ 2) • w‖ ≤ 1 * ‖w‖ ^ 2 := by
        have h1mt : 1 - t ^ 2 = ‖w‖ ^ 2 := by linarith
        rw [h1mt, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg ‖w‖, norm_nonneg w]
      have h3 : ‖(t * ‖w‖ * c₀) • w‖ ≤ max Cc 0 * ‖w‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg w)]
        calc
          |t| * ‖w‖ * |c₀| * ‖w‖ = (|t| * |c₀|) * ‖w‖ ^ 2 := by ring
          _ ≤ (1 * max Cc 0) * ‖w‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul ht_le hc_bd (abs_nonneg _) zero_le_one)
                (sq_nonneg _)
          _ = max Cc 0 * ‖w‖ ^ 2 := by ring
      have h4 : ‖t * ‖w‖ ^ 2 + ‖w‖ ^ 3 * c₀‖ ≤ (1 + max Cc 0) * ‖w‖ ^ 2 := by
        rw [Real.norm_eq_abs]
        calc
          |t * ‖w‖ ^ 2 + ‖w‖ ^ 3 * c₀| ≤ |t * ‖w‖ ^ 2| + |‖w‖ ^ 3 * c₀| := abs_add_le _ _
          _ = |t| * ‖w‖ ^ 2 + ‖w‖ * |c₀| * ‖w‖ ^ 2 := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖w‖),
                abs_of_nonneg (pow_nonneg (norm_nonneg w) 3)]
              ring
          _ ≤ 1 * ‖w‖ ^ 2 + 1 * max Cc 0 * ‖w‖ ^ 2 := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul_of_nonneg_right ht_le (sq_nonneg _)
              · calc
                  ‖w‖ * |c₀| * ‖w‖ ^ 2 = (‖w‖ * |c₀|) * ‖w‖ ^ 2 := by ring
                  _ ≤ (1 * max Cc 0) * ‖w‖ ^ 2 :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul hw_le hc_bd (abs_nonneg _) zero_le_one) (sq_nonneg _)
                  _ = 1 * max Cc 0 * ‖w‖ ^ 2 := by ring
          _ = (1 + max Cc 0) * ‖w‖ ^ 2 := by ring
      have hfst : ‖‖w‖ ^ 2 • u + (1 - t ^ 2) • w - (t * ‖w‖ * c₀) • w‖ ≤
          (max Cu 0 + 1 + max Cc 0) * ‖w‖ ^ 2 := by
        calc
          ‖‖w‖ ^ 2 • u + (1 - t ^ 2) • w - (t * ‖w‖ * c₀) • w‖ ≤
              ‖‖w‖ ^ 2 • u + (1 - t ^ 2) • w‖ + ‖(t * ‖w‖ * c₀) • w‖ := norm_sub_le _ _
          _ ≤ (‖‖w‖ ^ 2 • u‖ + ‖(1 - t ^ 2) • w‖) + ‖(t * ‖w‖ * c₀) • w‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ (max Cu 0 * ‖w‖ ^ 2 + 1 * ‖w‖ ^ 2) + max Cc 0 * ‖w‖ ^ 2 :=
              add_le_add (add_le_add h1 h2) h3
          _ = (max Cu 0 + 1 + max Cc 0) * ‖w‖ ^ 2 := by ring
      have hmax : max ‖‖w‖ ^ 2 • u + (1 - t ^ 2) • w - (t * ‖w‖ * c₀) • w‖
          ‖t * ‖w‖ ^ 2 + ‖w‖ ^ 3 * c₀‖ ≤ (max Cu 0 + max Cc 0 + 2) * ‖w‖ ^ 2 := by
        refine max_le ?_ ?_
        · linarith [sq_nonneg ‖w‖]
        · have : (0 : ℝ) ≤ max Cu 0 := le_max_right _ _
          nlinarith [sq_nonneg ‖w‖]
      simpa [Prod.norm_def] using hmax
    calc
      ‖embedR3ProdRToR4 (‖w‖ ^ 2 • u + (1 - t ^ 2) • w - (t * ‖w‖ * c₀) • w,
          t * ‖w‖ ^ 2 + ‖w‖ ^ 3 * c₀)‖ ≤
          K * ‖(‖w‖ ^ 2 • u + (1 - t ^ 2) • w - (t * ‖w‖ * c₀) • w,
            t * ‖w‖ ^ 2 + ‖w‖ ^ 3 * c₀)‖ := embedR3ProdRToR4.le_opNorm _
      _ ≤ K * ((max Cu 0 + max Cc 0 + 2) * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_pair (norm_nonneg _)
      _ = K * (max Cu 0 + max Cc 0 + 2) * ‖w‖ ^ 2 := by ring

private theorem continuous_compactifiedSurfaceNormalMapAmb
    {r n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    (hr : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 r)
    (hn : Continuous n) (p : EuclideanSpace ℝ (Fin 3)) :
    Continuous (compactifiedSurfaceNormalMapAmb r n p) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  have hw_cont : Continuous (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      s3SpatialProj (y : EuclideanSpace ℝ (Fin 4))) := by
    simp_rw [← s3SpatialProjCLM_apply]
    exact s3SpatialProjCLM.continuous.comp continuous_subtype_val
  let w₀ := s3SpatialProj (y₀ : EuclideanSpace ℝ (Fin 4))
  by_cases hw₀ : w₀ = 0
  · obtain ⟨C, -, hbd⟩ := compactifiedSurfaceNormalMapAmb_approx_bound hr hn p
    have h0_emb : embedR3ProdRToR4 (-w₀, 0) = 0 := by
      rw [hw₀, neg_zero]
      exact map_zero _
    have h_val0 : compactifiedSurfaceNormalMapAmb r n p y₀ = 0 := by
      simp [compactifiedSurfaceNormalMapAmb, w₀, hw₀]
    rw [ContinuousAt, h_val0]
    have hlim : Tendsto (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
        embedR3ProdRToR4 (-s3SpatialProj (y : EuclideanSpace ℝ (Fin 4)), 0)) (𝓝 y₀) (𝓝 0) := by
      have hcont : ContinuousAt (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
          embedR3ProdRToR4 (-s3SpatialProj (y : EuclideanSpace ℝ (Fin 4)), 0)) y₀ :=
        (embedR3ProdRToR4.continuous.comp (hw_cont.neg.prodMk continuous_const)).continuousAt
      change Tendsto _ (𝓝 y₀) (𝓝 0)
      rw [ContinuousAt] at hcont
      rwa [show embedR3ProdRToR4 (-s3SpatialProj (y₀ : EuclideanSpace ℝ (Fin 4)), 0) = 0 from
        h0_emb] at hcont
    have hrem_lim : Tendsto (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
        compactifiedSurfaceNormalMapAmb r n p y -
          embedR3ProdRToR4 (-s3SpatialProj (y : EuclideanSpace ℝ (Fin 4)), 0)) (𝓝 y₀) (𝓝 0) := by
      refine squeeze_zero_norm (fun y ↦ hbd y) ?_
      have hsq_lim : Tendsto (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
          C * ‖s3SpatialProj (y : EuclideanSpace ℝ (Fin 4))‖ ^ 2) (𝓝 y₀)
          (𝓝 (C * ‖w₀‖ ^ 2)) :=
        ((hw_cont.norm.pow 2).const_mul C).continuousAt
      simpa [hw₀] using hsq_lim
    simpa using hrem_lim.add hlim
  · have hopen : IsOpen {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        s3SpatialProj (y : EuclideanSpace ℝ (Fin 4)) ≠ 0} :=
      isOpen_compl_singleton.preimage hw_cont
    let x0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨WithLp.toLp 2 ![1, 0, 0], by
        rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
          EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three]⟩
    let projS2 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      fun y ↦ if hw : s3SpatialProj (y : EuclideanSpace ℝ (Fin 4)) = 0 then x0
      else ⟨‖s3SpatialProj (y : EuclideanSpace ℝ (Fin 4))‖⁻¹ •
          s3SpatialProj (y : EuclideanSpace ℝ (Fin 4)),
        mem_sphere_zero_iff_norm.2 <| by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]⟩
    have hproj_cont : ContinuousAt projS2 y₀ := by
      rw [IsInducing.subtypeVal.continuousAt_iff]
      have hev : ((↑) ∘ projS2) =ᶠ[𝓝 y₀]
          fun y ↦ ‖s3SpatialProj (y : EuclideanSpace ℝ (Fin 4))‖⁻¹ •
            s3SpatialProj (y : EuclideanSpace ℝ (Fin 4)) := by
        filter_upwards [hopen.mem_nhds hw₀] with y hy
        simp [projS2, hy]
      refine ContinuousAt.congr ?_ hev.symm
      exact ((hw_cont.continuousAt.norm.inv₀ (norm_ne_zero_iff.2 hw₀)).smul
        hw_cont.continuousAt)
    let ht_cont : Continuous (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
        (y : EuclideanSpace ℝ (Fin 4)) 3) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3).continuous.comp continuous_subtype_val
    let g_aux : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4) :=
      fun y ↦
        let w := s3SpatialProj (y : EuclideanSpace ℝ (Fin 4))
        let t := (y : EuclideanSpace ℝ (Fin 4)) 3
        let x := projS2 y
        let u := surfaceGradTangent r p x
        let c₀ := inner ℝ (r x - p) (n x)
        embedR3ProdRToR4 (‖w‖ ^ 2 • u - t ^ 2 • w - (t * ‖w‖ * c₀) • w,
          t * ‖w‖ ^ 2 + ‖w‖ ^ 3 * c₀)
    have hg_cont : ContinuousAt g_aux y₀ := by
      have hu_cont : ContinuousAt (fun y ↦ surfaceGradTangent r p (projS2 y)) y₀ :=
        (continuous_surfaceGradTangent hr p).continuousAt.comp hproj_cont
      have hc_cont : ContinuousAt (fun y ↦ inner ℝ (r (projS2 y) - p) (n (projS2 y))) y₀ :=
        ((hr.continuous.sub continuous_const).inner hn).continuousAt.comp hproj_cont
      refine embedR3ProdRToR4.continuous.continuousAt.comp (ContinuousAt.prodMk ?_ ?_)
      · exact (((hw_cont.continuousAt.norm.pow 2).smul hu_cont).sub
          ((ht_cont.continuousAt.pow 2).smul hw_cont.continuousAt)).sub
          (((ht_cont.continuousAt.mul hw_cont.continuousAt.norm).mul hc_cont).smul
            hw_cont.continuousAt)
      · exact (ht_cont.continuousAt.mul (hw_cont.continuousAt.norm.pow 2)).add
          ((hw_cont.continuousAt.norm.pow 3).mul hc_cont)
    refine hg_cont.congr ?_
    filter_upwards [hopen.mem_nhds hw₀] with y hy
    have hy' : s3SpatialProj (y : EuclideanSpace ℝ (Fin 4)) ≠ 0 := hy
    simp [g_aux, compactifiedSurfaceNormalMapAmb, hy', projS2]

/-- Lifting an orthogonal continuous ambient field `f : S³ → ℝ⁴` to a continuous tangent vector
field on `S³`. -/
private theorem continuous_totalSpaceMk_s3_of_inner_zero
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)}
    (hf : Continuous f)
    (horth : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      inner ℝ (y : EuclideanSpace ℝ (Fin 4)) (f y) = 0) :
    Continuous (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) y
        (((TauCeti.sphereTangentEquiv (n := 3) y).symm ⟨f y,
          Submodule.mem_orthogonal_singleton_iff_inner_left.2
            (by rw [real_inner_comm]; exact horth y)⟩ : TangentSpace (𝓡 3) y))) := by
  let v : (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → TangentSpace (𝓡 3) y :=
    fun y ↦ (TauCeti.sphereTangentEquiv (n := 3) y).symm ⟨f y,
      Submodule.mem_orthogonal_singleton_iff_inner_left.2
        (by rw [real_inner_comm]; exact horth y)⟩
  rw [continuous_iff_continuousAt]
  intro y₀
  let φ := chartAt (EuclideanSpace ℝ (Fin 3)) y₀
  let ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) :=
    ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ∘ φ.symm
  have hψ_cd : ContDiff ℝ ∞ ψ := by
    simpa [ψ, φ, TauCeti.chartAt_sphere] using
      TauCeti.contDiff_coe_comp_stereographic'_symm (-y₀) (k := ∞)
  let T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    fderiv ℝ ψ
  have hT_cont : Continuous T := hψ_cd.continuous_fderiv (by simp)
  let M : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun z ↦ (T z).adjoint.comp (T z)
  have hM_cont : Continuous M :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 3))).continuous₂.comp
      ((ContinuousLinearMap.adjoint.continuous.comp hT_cont).prodMk hT_cont)
  have hM_unit : ∀ z, IsUnit (M z) := fun z ↦ by
    have hinj : Function.Injective (T z) := by
      simpa [T, ψ, φ, TauCeti.chartAt_sphere] using
        TauCeti.injective_fderiv_coe_comp_stereographic'_symm (-y₀) z
    have hMinj : Function.Injective (M z) := by
      intro u w huw
      have h0 : M z (u - w) = 0 := by rw [map_sub, huw, sub_self]
      have hnorm : inner ℝ (T z (u - w)) (T z (u - w)) = 0 := by
        calc
          inner ℝ (T z (u - w)) (T z (u - w)) = inner ℝ (u - w) ((T z).adjoint (T z (u - w))) :=
            (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
          _ = inner ℝ (u - w) (M z (u - w)) := rfl
          _ = 0 := by rw [h0, inner_zero_right]
      rw [inner_self_eq_zero] at hnorm
      exact sub_eq_zero.1 (hinj (by simpa using hnorm))
    let e : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      LinearEquiv.ofInjectiveEndo (M z).toLinearMap hMinj
    exact ⟨⟨M z, e.symm.toContinuousLinearMap,
      ContinuousLinearMap.ext fun u ↦ e.apply_symm_apply u,
      ContinuousLinearMap.ext fun u ↦ e.symm_apply_apply u⟩, rfl⟩
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3) :=
    fun y ↦ Ring.inverse (M (φ y)) ((T (φ y)).adjoint (f y))
  have hφ_cont : ContinuousAt φ y₀ := φ.continuousAt (mem_chart_source _ y₀)
  have hφ_contOn : ContinuousOn φ φ.source := φ.continuousOn
  have hg_cont : ContinuousAt g y₀ := by
    obtain ⟨u₀, hu₀⟩ := hM_unit (φ y₀)
    have hinv_u : ContinuousAt Ring.inverse (M (φ y₀)) := by
      simpa [hu₀] using NormedRing.inverse_continuousAt u₀
    have hinv : ContinuousAt (fun z ↦ Ring.inverse (M z)) (φ y₀) :=
      hinv_u.comp hM_cont.continuousAt
    exact (hinv.comp hφ_cont).clm_apply
      (((ContinuousLinearMap.adjoint.continuous.comp hT_cont).continuousAt.comp hφ_cont).clm_apply
        hf.continuousAt)
  have htg_cont : ContinuousAt (fun y ↦
      tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) φ.symm
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).symm
          (φ y, g y))) y₀ := by
    have hsymm_cd : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ φ.symm := by
      simpa [φ, TauCeti.chartAt_sphere] using
        (TauCeti.isSmoothEmbedding_stereographic'_symm (-y₀) (k := ∞)).contMDiff
    have htm_cont : Continuous (tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) φ.symm) :=
      (hsymm_cd.contMDiff_tangentMap (m := 0) (by simp)).continuous
    have hmk_cont : ContinuousAt (fun y ↦
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).symm
          (φ y, g y)) y₀ :=
      ((tangentBundleModelSpaceHomeomorph
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).symm.continuous.continuousAt).comp
        (hφ_cont.prodMk hg_cont)
    exact htm_cont.continuousAt.comp hmk_cont
  refine htg_cont.congr ?_
  filter_upwards [φ.open_source.mem_nhds (mem_chart_source _ y₀)] with y hy
  have hφy : φ.symm (φ y) = y := φ.left_inv hy
  have hcoe_v : (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) y (v y) :
        EuclideanSpace ℝ (Fin 4)) =
      f y := by
    have h1 := TauCeti.coe_sphereTangentEquiv_apply y (v y)
    have h2 : TauCeti.sphereTangentEquiv (n := 3) y (v y) = ⟨f y,
        Submodule.mem_orthogonal_singleton_iff_inner_left.2
          (by rw [real_inner_comm]; exact horth y)⟩ :=
      (TauCeti.sphereTangentEquiv (n := 3) y).apply_symm_apply _
    rw [h2] at h1
    exact h1.symm
  have hmd_φ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ y :=
    (contMDiffAt_of_mem_maximalAtlas (by
      simpa [φ, TauCeti.chartAt_sphere] using
        TauCeti.stereographic'_mem_maximalAtlas (-y₀) (k := 1)) hy).mdifferentiableAt
      one_ne_zero
  have hgy : g y = mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ y (v y) := by
    let w₀ : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ y (v y)
    have hTw₀ : T (φ y) w₀ = f y := by
      have hψ_comp : ψ ∘ φ =ᶠ[𝓝 y]
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) := by
        filter_upwards [φ.open_source.mem_nhds hy] with w hw
        simp only [Function.comp_def, ψ, φ.left_inv hw]
      have hmd_ψ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ψ (φ y) :=
        (hψ_cd.differentiable (by simp) _).mdifferentiableAt
      have hmc := mfderiv_comp (I := 𝓡 3) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) y hmd_ψ hmd_φ
      rw [hψ_comp.mfderiv_eq, mfderiv_eq_fderiv] at hmc
      have hval := congrArg (fun L ↦ L (v y)) hmc
      rw [ContinuousLinearMap.comp_apply] at hval
      exact hval.symm.trans hcoe_v
    have hMw₀ : M (φ y) w₀ = (T (φ y)).adjoint (f y) := by
      change (T (φ y)).adjoint (T (φ y) w₀) = _
      rw [hTw₀]
    obtain ⟨u, hu⟩ := hM_unit (φ y)
    have hinv_l : Ring.inverse (M (φ y)) * M (φ y) = 1 := by
      rw [← hu, Ring.inverse_unit, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    change Ring.inverse (M (φ y)) ((T (φ y)).adjoint (f y)) = w₀
    calc
      Ring.inverse (M (φ y)) ((T (φ y)).adjoint (f y)) =
          (Ring.inverse (M (φ y)) * M (φ y)) w₀ := by rw [← hMw₀]; rfl
      _ = w₀ := by rw [hinv_l]; rfl
  have htg_val : tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) φ.symm
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).symm (φ y, g y)) =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) y (v y) := by
    refine TotalSpace.ext hφy ?_
    change HEq (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) φ.symm (φ y) (g y)) (v y)
    rw [hgy]
    have hmd_symm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) φ.symm (φ y) := by
      have hsymm_cd : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ φ.symm := by
        simpa [φ, TauCeti.chartAt_sphere] using
          (TauCeti.isSmoothEmbedding_stereographic'_symm (-y₀) (k := ∞)).contMDiff
      exact hsymm_cd.mdifferentiable (by simp) _
    have hmc := mfderiv_comp (I := 𝓡 3) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (I'' := 𝓡 3) y hmd_symm hmd_φ
    have hev_id : φ.symm ∘ φ =ᶠ[𝓝 y] id := by
      filter_upwards [φ.open_source.mem_nhds hy] with w hw
      exact φ.left_inv hw
    have hmc_v := congrArg (fun L ↦ L (v y)) hmc
    have hev_v := congrArg (fun L ↦ L (v y)) (hev_id.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3))
    rw [ContinuousLinearMap.comp_apply] at hmc_v
    rw [mfderiv_id, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hev_v
    rw [hmc_v.symm.trans hev_v]
    exact HEq.rfl
  exact htg_val

/-- The two-point compactified surface normal-map tangent vector field on `S³` for a `C²`
surface `r : S² → ℝ³`, unit normal `n : S² → ℝ³`, and point `p : ℝ³`. -/
def compactifiedSurfaceNormalMap
    {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    (hr : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 r)
    (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : TangentSpace (𝓡 3) y :=
  (TauCeti.sphereTangentEquiv y).symm
    ⟨compactifiedSurfaceNormalMapAmb r n p y,
      Submodule.mem_orthogonal_singleton_iff_inner_left.2
        (by rw [real_inner_comm]; exact inner_compactifiedSurfaceNormalMapAmb_zero hr n p y)⟩

theorem continuous_compactifiedSurfaceNormalMap
    {r n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    (hr : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 r)
    (hn : Continuous n) (p : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) y (compactifiedSurfaceNormalMap hr n p y)) :=
  continuous_totalSpaceMk_s3_of_inner_zero (continuous_compactifiedSurfaceNormalMapAmb hr hn p)
    (inner_compactifiedSurfaceNormalMapAmb_zero hr n p)

theorem compactifiedSurfaceNormalMap_northPole
    {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    (hr : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 r)
    (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) :
    compactifiedSurfaceNormalMap hr n p s3NorthPole = 0 := by
  have hw : s3SpatialProj (s3NorthPole : EuclideanSpace ℝ (Fin 4)) = 0 :=
    (s3SpatialProj_eq_zero_iff s3NorthPole).2 (Or.inl rfl)
  apply (TauCeti.sphereTangentEquiv s3NorthPole).injective
  simp [compactifiedSurfaceNormalMap, compactifiedSurfaceNormalMapAmb, hw]

theorem compactifiedSurfaceNormalMap_southPole
    {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    (hr : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 r)
    (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) :
    compactifiedSurfaceNormalMap hr n p s3SouthPole = 0 := by
  have hw : s3SpatialProj (s3SouthPole : EuclideanSpace ℝ (Fin 4)) = 0 :=
    (s3SpatialProj_eq_zero_iff s3SouthPole).2 (Or.inr rfl)
  apply (TauCeti.sphereTangentEquiv s3SouthPole).injective
  simp [compactifiedSurfaceNormalMap, compactifiedSurfaceNormalMapAmb, hw]

theorem compactifiedSurfaceNormalMap_eq_zero_iff_normal
    {r n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    (hr : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 r)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r x))
    (hn_norm : ∀ x, ‖n x‖ = 1)
    (hn_orth : ∀ x (v : TangentSpace (𝓡 2) x),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r x v) (n x) = 0)
    (p : EuclideanSpace ℝ (Fin 3))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (ρ : ℝ) :
    compactifiedSurfaceNormalMap hr n p (sphereTwoProdRealToSphereThree x ρ) = 0 ↔
      r x + ρ • n x - p = 0 := by
  let y := sphereTwoProdRealToSphereThree x ρ
  have hiff_amb : compactifiedSurfaceNormalMap hr n p y = 0 ↔
      compactifiedSurfaceNormalMapAmb r n p y = 0 := by
    constructor
    · intro h
      have h' := congrArg (fun v ↦ ((TauCeti.sphereTangentEquiv (n := 3) y v :
          (Submodule.span ℝ {(y : EuclideanSpace ℝ (Fin 4))})ᗮ) :
          EuclideanSpace ℝ (Fin 4))) h
      simpa [compactifiedSurfaceNormalMap] using h'
    · intro h
      apply (TauCeti.sphereTangentEquiv (n := 3) y).injective
      ext i
      simp [compactifiedSurfaceNormalMap, h]
  rw [hiff_amb]
  let c := (Real.sqrt (1 + ρ ^ 2))⁻¹
  have hc : 0 < c := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hw : s3SpatialProj (y : EuclideanSpace ℝ (Fin 4)) = c • (x : EuclideanSpace ℝ (Fin 3)) := by
    ext i; fin_cases i <;> simp [y, c, sphereTwoProdRealToSphereThree, s3SpatialProj]
  have hwnorm : ‖s3SpatialProj (y : EuclideanSpace ℝ (Fin 4))‖ = c := by
    rw [hw, norm_smul, Real.norm_of_nonneg hc.le, mem_sphere_zero_iff_norm.1 x.2, mul_one]
  have hw_ne : s3SpatialProj (y : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
    rw [← norm_ne_zero_iff, hwnorm]
    exact hc.ne'
  have hx_back : (⟨‖s3SpatialProj (y : EuclideanSpace ℝ (Fin 4))‖⁻¹ •
      s3SpatialProj (y : EuclideanSpace ℝ (Fin 4)), mem_sphere_zero_iff_norm.2 <| by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hw_ne)]⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = x := by
    apply Subtype.ext
    dsimp only
    rw [hwnorm, hw, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have ht : (y : EuclideanSpace ℝ (Fin 4)) 3 = c * ρ := by
    simp [y, c, sphereTwoProdRealToSphereThree]
  dsimp only [compactifiedSurfaceNormalMapAmb]
  split_ifs with hw0
  · exact (hw_ne hw0).elim
  rw [hx_back]
  constructor
  · intro h0
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 3) h0
    rw [embedR3ProdRToR4_apply] at h3
    have h3' : c * ρ * c ^ 2 + c ^ 3 * inner ℝ (r x - p) (n x) = 0 := by
      simpa [hwnorm, ht] using h3
    have hρc : ρ + inner ℝ (r x - p) (n x) = 0 := by
      have hfac : c * ρ * c ^ 2 + c ^ 3 * inner ℝ (r x - p) (n x) =
          c ^ 3 * (ρ + inner ℝ (r x - p) (n x)) := by ring
      rw [hfac] at h3'
      exact (mul_eq_zero.1 h3').resolve_left (pow_ne_zero 3 hc.ne')
    have hc_eq : inner ℝ (r x - p) (n x) = -ρ := by linarith
    have hrad : ((y : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) •
          s3SpatialProj (y : EuclideanSpace ℝ (Fin 4)) +
        ((y : EuclideanSpace ℝ (Fin 4)) 3 * ‖s3SpatialProj (y : EuclideanSpace ℝ (Fin 4))‖ *
          inner ℝ (r x - p) (n x)) • s3SpatialProj (y : EuclideanSpace ℝ (Fin 4)) = 0 := by
      rw [ht, hwnorm, hc_eq, ← add_smul]
      have : (c * ρ) ^ 2 + c * ρ * c * -ρ = 0 := by ring
      rw [this, zero_smul]
    have h0_proj := congrArg s3SpatialProj h0
    rw [embedR3ProdRToR4_apply] at h0_proj
    have hspatial : ‖s3SpatialProj (y : EuclideanSpace ℝ (Fin 4))‖ ^ 2 • surfaceGradTangent r p x -
        (((y : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) • s3SpatialProj (y : EuclideanSpace ℝ (Fin 4)) +
          ((y : EuclideanSpace ℝ (Fin 4)) 3 * ‖s3SpatialProj (y : EuclideanSpace ℝ (Fin 4))‖ *
            inner ℝ (r x - p) (n x)) • s3SpatialProj (y : EuclideanSpace ℝ (Fin 4))) = 0 := by
      rw [sub_add_eq_sub_sub]
      ext i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) h0_proj
      fin_cases i <;> simpa [s3SpatialProj] using hi
    rw [hrad, sub_zero, hwnorm] at hspatial
    have hu0 : surfaceGradTangent r p x = 0 := (smul_eq_zero.1 hspatial).resolve_left
      (pow_ne_zero 2 hc.ne')
    obtain ⟨ρ', hρ'⟩ := (surfaceGradTangent_eq_zero_iff_normal hr p (hinj x) (hn_norm x)
      (hn_orth x)).1 hu0
    have hρ_eq : ρ' = ρ := by
      have hin := congrArg (fun v ↦ inner ℝ v (n x)) hρ'
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hn_norm x, one_pow, mul_one, inner_zero_left] at hin
      have hsub_in : inner ℝ (r x) (n x) - inner ℝ p (n x) = inner ℝ (r x - p) (n x) := by
        rw [inner_sub_left]
      linarith
    rwa [← hρ_eq]
  · intro hnorm
    have hsub : r x - p = (-ρ) • n x := by
      calc
        r x - p = (r x + ρ • n x - p) - ρ • n x := by abel
        _ = 0 - ρ • n x := by rw [hnorm]
        _ = (-ρ) • n x := by simp
    have hu0 : surfaceGradTangent r p x = 0 :=
      (surfaceGradTangent_eq_zero_iff_normal hr p (hinj x) (hn_norm x) (hn_orth x)).2 ⟨ρ, hnorm⟩
    have hc_eq : inner ℝ (r x - p) (n x) = -ρ := by
      rw [hsub, real_inner_smul_left, real_inner_self_eq_norm_sq, hn_norm x, one_pow, mul_one]
    rw [hu0, smul_zero, zero_sub, hwnorm, ht, hc_eq]
    refine (congrArg embedR3ProdRToR4 (Prod.ext ?_ ?_)).trans embedR3ProdRToR4.map_zero
    · ext i; simp; ring
    · simp; ring

private theorem vectorFieldIndex_compactifiedSurfaceNormalMap_of_pole
    {r n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    (hr : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 r)
    (hn : Continuous n) (p : EuclideanSpace ℝ (Fin 3))
    {z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hz : s3SpatialProj (z : EuclideanSpace ℝ (Fin 4)) = 0) :
    PoincareHopf.vectorFieldIndex (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
      (by simp [finrank_euclideanSpace])
      (continuous_compactifiedSurfaceNormalMap hr hn p) z = -1 := by
  let V := compactifiedSurfaceNormalMap hr n p
  let hV := continuous_compactifiedSurfaceNormalMap hr hn p
  have hVz : V z = 0 := by
    apply (TauCeti.sphereTangentEquiv z).injective
    simp [V, compactifiedSurfaceNormalMap, compactifiedSurfaceNormalMapAmb, hz]
  let φ := chartAt (EuclideanSpace ℝ (Fin 3)) z
  have hφ_atlas : φ ∈ IsManifold.maximalAtlas (𝓡 3) 1
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    simpa [φ, TauCeti.chartAt_sphere] using TauCeti.stereographic'_mem_maximalAtlas (-z) (k := 1)
  have hz_src : z ∈ φ.source := mem_chart_source _ z
  have hφ_z : φ z = 0 := by
    simpa [φ] using TauCeti.extChartAt_sphere_apply_self z
  let ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) :=
    ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ∘ φ.symm
  have hψ_cd : ContDiff ℝ ∞ ψ := by
    simpa [ψ, φ, TauCeti.chartAt_sphere] using
      TauCeti.contDiff_coe_comp_stereographic'_symm (-z) (k := ∞)
  have hψ0 : ψ 0 = z := by
    change (φ.symm 0 : EuclideanSpace ℝ (Fin 4)) = z
    rw [← hφ_z, φ.left_inv hz_src]
  have hψ_d0_orth : ∀ u, inner ℝ (z : EuclideanSpace ℝ (Fin 4)) (fderiv ℝ ψ 0 u) = 0 := by
    intro u
    have hnorm1 : (fun h : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ (ψ h) (ψ h)) = fun _ ↦ (1 : ℝ) := by
      ext h
      rw [real_inner_self_eq_norm_sq]
      change ‖(φ.symm h : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1
      rw [mem_sphere_zero_iff_norm.1 (φ.symm h).2, one_pow]
    have hfd_norm : HasFDerivAt (fun h : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ (ψ h) (ψ h))
        ((2 : ℝ) • ((innerSL ℝ (ψ 0)).comp (fderiv ℝ ψ 0))) 0 := by
      have hψ0_d := (hψ_cd.differentiable (by simp) 0).hasFDerivAt
      convert hψ0_d.inner ℝ hψ0_d using 1
      ext v
      simp [real_inner_comm]
      ring
    have hconst : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) 0 0 :=
      hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 3))
    have hconst' := hconst.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun h ↦ congrFun hnorm1 h)
    have heq := hfd_norm.unique hconst'
    have hval := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ L u) heq
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, zero_apply, smul_eq_mul, hψ0] at hval
    linarith
  have hz3_ne : (z : EuclideanSpace ℝ (Fin 4)) 3 ≠ 0 := by
    have hsq := norm_sq_s3SpatialProj_add_sq z
    rw [hz, norm_zero, sq, mul_zero, zero_add] at hsq
    intro h0
    rw [h0, sq, mul_zero] at hsq
    norm_num at hsq
  have hψ_d0_3 : ∀ u, (fderiv ℝ ψ 0 u) 3 = 0 := by
    intro u
    have hin := hψ_d0_orth u
    rw [PiLp.inner_apply, Fin.sum_univ_four] at hin
    have hz0 : (z : EuclideanSpace ℝ (Fin 4)) 0 = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hz
    have hz1 : (z : EuclideanSpace ℝ (Fin 4)) 1 = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hz
    have hz2 : (z : EuclideanSpace ℝ (Fin 4)) 2 = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hz
    simp only [RCLike.inner_apply, conj_trivial, hz0, hz1, hz2, mul_zero, zero_add] at hin
    exact (mul_eq_zero.1 hin).resolve_right hz3_ne
  have hemb_d0 : ∀ u, embedR3ProdRToR4 (s3SpatialProj (fderiv ℝ ψ 0 u), 0) = fderiv ℝ ψ 0 u := by
    intro u
    rw [embedR3ProdRToR4_apply]
    ext i; fin_cases i <;> simp [s3SpatialProj, hψ_d0_3 u]
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun h ↦ mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ (φ.symm h) (V (φ.symm h))
  have htarget : φ.target = Set.univ := by
    simp [φ, TauCeti.chartAt_sphere]
  have hfg : ∀ h, fderiv ℝ ψ h (g h) = compactifiedSurfaceNormalMapAmb r n p (φ.symm h) := by
    intro h
    have hy_src : φ.symm h ∈ φ.source := φ.map_target (by rw [htarget]; trivial)
    have h_eq : φ (φ.symm h) = h := φ.right_inv (by rw [htarget]; trivial)
    have hψ_comp : ψ ∘ φ =ᶠ[𝓝 (φ.symm h)]
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) := by
      filter_upwards [φ.open_source.mem_nhds hy_src] with y hy
      simp only [Function.comp_def, ψ, φ.left_inv hy]
    have hmd_ψ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ψ (φ (φ.symm h)) :=
      (hψ_cd.differentiable (by simp) _).mdifferentiableAt
    have hmd_φ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ (φ.symm h) :=
      (contMDiffAt_of_mem_maximalAtlas hφ_atlas hy_src).mdifferentiableAt one_ne_zero
    have hmc := mfderiv_comp (I := 𝓡 3) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (φ.symm h) hmd_ψ hmd_φ
    rw [hψ_comp.mfderiv_eq, mfderiv_eq_fderiv, h_eq] at hmc
    have hval_eq := congrArg (fun L ↦ L (V (φ.symm h))) hmc
    rw [ContinuousLinearMap.comp_apply] at hval_eq
    have hcoe := TauCeti.coe_sphereTangentEquiv_apply (φ.symm h) (V (φ.symm h))
    have hval : TauCeti.sphereTangentEquiv (n := 3) (φ.symm h) (V (φ.symm h)) =
        ⟨compactifiedSurfaceNormalMapAmb r n p (φ.symm h),
          Submodule.mem_orthogonal_singleton_iff_inner_left.2
            (by rw [real_inner_comm]; exact inner_compactifiedSurfaceNormalMapAmb_zero hr n p _)⟩ :=
      (TauCeti.sphereTangentEquiv (n := 3) (φ.symm h)).apply_symm_apply _
    rw [hval] at hcoe
    exact hval_eq.symm.trans hcoe.symm
  obtain ⟨C, hC0, hbd⟩ := compactifiedSurfaceNormalMapAmb_approx_bound hr hn p
  have hw_fd : HasFDerivAt (fun h ↦ s3SpatialProj (ψ h))
      (s3SpatialProjCLM.comp (fderiv ℝ ψ 0)) 0 := by
    have h1 := (hψ_cd.differentiable (by simp) 0).hasFDerivAt
    have h2 := s3SpatialProjCLM.hasFDerivAt.comp 0 h1
    simpa [Function.comp_def, s3SpatialProjCLM_apply] using h2
  have hw_bigO : (fun h ↦ s3SpatialProj (ψ h)) =O[𝓝 (0 : EuclideanSpace ℝ (Fin 3))] id := by
    have h_diff := hw_fd.isBigO_sub
    simp only [hψ0, hz, sub_zero] at h_diff
    exact h_diff
  have hw_sq_littleO :
      (fun h ↦ C * ‖s3SpatialProj (ψ h)‖ ^ 2) =o[𝓝 (0 : EuclideanSpace ℝ (Fin 3))] id := by
    have h1 : (fun h ↦ ‖s3SpatialProj (ψ h)‖ ^ 2) =O[𝓝 0] (fun h ↦ ‖h‖ ^ 2) :=
      (hw_bigO.norm_norm).pow 2
    have h2 : (fun h : EuclideanSpace ℝ (Fin 3) ↦ ‖h‖ ^ 2) =o[𝓝 0] (fun h ↦ ‖h‖) := by
      rw [Asymptotics.isLittleO_iff]
      intro ε hε
      filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 3)) hε] with h hh
      rw [mem_closedBall_zero_iff] at hh
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (norm_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)
    have h3 : (fun h ↦ C * ‖s3SpatialProj (ψ h)‖ ^ 2) =o[𝓝 0] (fun h ↦ ‖h‖) :=
      (h1.const_mul_left C).trans_isLittleO h2
    exact h3.trans_isBigO (Asymptotics.isBigO_iff.2 ⟨1, Filter.Eventually.of_forall fun h ↦ by
      rw [one_mul, Real.norm_of_nonneg (norm_nonneg h)]; exact le_rfl⟩)
  have hrem_littleO :
      (fun h ↦ compactifiedSurfaceNormalMapAmb r n p (φ.symm h) -
          embedR3ProdRToR4 (-s3SpatialProj (ψ h), 0)) =o[𝓝 (0 : EuclideanSpace ℝ (Fin 3))] id := by
    refine Asymptotics.IsBigO.trans_isLittleO ?_ hw_sq_littleO
    refine Asymptotics.isBigO_of_le' (c := 1) _ fun h ↦ ?_
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg hC0 (sq_nonneg _))]
    exact hbd (φ.symm h)
  have hlin_littleO :
      (fun h ↦ embedR3ProdRToR4 (-s3SpatialProj (ψ h), 0) + fderiv ℝ ψ 0 h) =o[𝓝 0] id := by
    have hlo : (fun h ↦ s3SpatialProj (ψ h) - s3SpatialProj (fderiv ℝ ψ 0 h)) =o[𝓝 0] id := by
      have h0 := hw_fd.isLittleO
      simp only [hψ0, hz, sub_zero, ContinuousLinearMap.comp_apply, s3SpatialProjCLM_apply] at h0
      exact h0
    have hlo_emb :
        (fun h ↦ embedR3ProdRToR4 (-(s3SpatialProj (ψ h) - s3SpatialProj (fderiv ℝ ψ 0 h)),
          (0 : ℝ))) =o[𝓝 0] id := by
      refine Asymptotics.IsBigO.trans_isLittleO ?_ hlo
      refine Asymptotics.isBigO_iff.2
        ⟨‖(embedR3ProdRToR4 : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4))‖,
          Filter.Eventually.of_forall fun h ↦ ?_⟩
      refine (embedR3ProdRToR4.le_opNorm _).trans_eq ?_
      rw [Prod.norm_def, norm_neg, norm_zero, max_eq_left (norm_nonneg _)]
    refine hlo_emb.congr' ?_ EventuallyEq.rfl
    filter_upwards with h
    have hsum_eq : (-(s3SpatialProj (ψ h) - s3SpatialProj (fderiv ℝ ψ 0 h)), (0 : ℝ)) =
        (-s3SpatialProj (ψ h), 0) + (s3SpatialProj (fderiv ℝ ψ 0 h), 0) := by
      apply Prod.ext
      · rw [neg_sub, sub_eq_neg_add]; rfl
      · simp
    rw [hsum_eq, map_add, hemb_d0 h]
  have hd_cont : ContinuousAt (fderiv ℝ ψ) 0 :=
    (hψ_cd.continuous_fderiv (by simp)).continuousAt
  have hderiv_littleO :
      (fun h ↦ fderiv ℝ ψ h h - fderiv ℝ ψ 0 h) =o[𝓝 (0 : EuclideanSpace ℝ (Fin 3))] id := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hball : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)),
        ‖fderiv ℝ ψ h - fderiv ℝ ψ 0‖ ≤ ε :=
      (hd_cont.eventually (Metric.closedBall_mem_nhds _ hε)).mono fun h hh ↦ by
        simpa [dist_eq_norm] using hh
    filter_upwards [hball] with h hh
    calc
      ‖fderiv ℝ ψ h h - fderiv ℝ ψ 0 h‖ = ‖(fderiv ℝ ψ h - fderiv ℝ ψ 0) h‖ := by
          simp
      _ ≤ ‖fderiv ℝ ψ h - fderiv ℝ ψ 0‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)
  have htot_littleO :
      (fun h ↦ fderiv ℝ ψ h (g h + h)) =o[𝓝 (0 : EuclideanSpace ℝ (Fin 3))] id := by
    have heq : (fun h ↦ fderiv ℝ ψ h (g h + h)) =
        fun h ↦ (compactifiedSurfaceNormalMapAmb r n p (φ.symm h) -
            embedR3ProdRToR4 (-s3SpatialProj (ψ h), 0)) +
          (embedR3ProdRToR4 (-s3SpatialProj (ψ h), 0) + fderiv ℝ ψ 0 h) +
          (fderiv ℝ ψ h h - fderiv ℝ ψ 0 h) := by
      ext h i
      rw [map_add, hfg h]
      simp [sub_eq_add_neg]
      ring
    rw [heq]
    exact (hrem_littleO.add hlin_littleO).add hderiv_littleO
  have hinj0 : Function.Injective (fderiv ℝ ψ 0) := by
    simpa [ψ, φ, TauCeti.chartAt_sphere] using
      TauCeti.injective_fderiv_coe_comp_stereographic'_symm (-z) 0
  obtain ⟨K, hK_pos, hK⟩ := (fderiv ℝ ψ 0).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hinj0)
  have hK_posR : (0 : ℝ) < (K : ℝ) := hK_pos
  have hc_pos : (0 : ℝ) < (K : ℝ)⁻¹ := inv_pos.2 hK_posR
  have hlow_0 : ∀ u : EuclideanSpace ℝ (Fin 3), (K : ℝ)⁻¹ * ‖u‖ ≤ ‖fderiv ℝ ψ 0 u‖ := by
    intro u
    have hanti := hK.le_mul_dist u 0
    simp only [dist_zero_right, map_zero] at hanti
    rw [inv_mul_le_iff₀ hK_posR]
    exact hanti
  have hnear : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)),
      ‖fderiv ℝ ψ h - fderiv ℝ ψ 0‖ ≤ (K : ℝ)⁻¹ / 2 :=
    (hd_cont.eventually (Metric.closedBall_mem_nhds _ (half_pos hc_pos))).mono fun h hh ↦ by
      simpa [dist_eq_norm] using hh
  have hg_littleO : (fun h ↦ g h + h) =o[𝓝 (0 : EuclideanSpace ℝ (Fin 3))] id := by
    refine Asymptotics.IsBigO.trans_isLittleO ?_ htot_littleO
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 * (K : ℝ), ?_⟩
    filter_upwards [hnear] with h hh
    have h1 := hlow_0 (g h + h)
    have h2 : ‖(fderiv ℝ ψ h - fderiv ℝ ψ 0) (g h + h)‖ ≤ ((K : ℝ)⁻¹ / 2) * ‖g h + h‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
    have htri : ‖fderiv ℝ ψ 0 (g h + h)‖ ≤
        ‖fderiv ℝ ψ h (g h + h)‖ + ‖(fderiv ℝ ψ h - fderiv ℝ ψ 0) (g h + h)‖ := by
      have : fderiv ℝ ψ 0 (g h + h) =
          fderiv ℝ ψ h (g h + h) - (fderiv ℝ ψ h - fderiv ℝ ψ 0) (g h + h) := by
        simp
      rw [this]
      exact norm_sub_le _ _
    have hbound : ((K : ℝ)⁻¹ / 2) * ‖g h + h‖ ≤ ‖fderiv ℝ ψ h (g h + h)‖ := by linarith
    have hmul : ‖g h + h‖ ≤ 2 * (K : ℝ) * ‖fderiv ℝ ψ h (g h + h)‖ := by
      have : (0 : ℝ) < 2 * (K : ℝ) := by positivity
      calc
        ‖g h + h‖ = (2 * (K : ℝ)) * (((K : ℝ)⁻¹ / 2) * ‖g h + h‖) := by
          field_simp [hK_posR.ne']
        _ ≤ (2 * (K : ℝ)) * ‖fderiv ℝ ψ h (g h + h)‖ :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
    simpa [Real.norm_eq_abs] using hmul
  have hg_fderiv : HasFDerivAt g (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) (φ z) := by
    rw [hφ_z, hasFDerivAt_iff_isLittleO_nhds_zero]
    refine hg_littleO.congr' ?_ EventuallyEq.rfl
    filter_upwards with h
    have hg0 : g 0 = 0 := by
      simp only [g]
      have hsymm0 : φ.symm 0 = z := by rw [← hφ_z, φ.left_inv hz_src]
      rw [hsymm0, hVz, map_zero]
      rfl
    simp [hg0, sub_eq_add_neg]
  have hdet : (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).det = (-1 : ℝ) := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_neg,
      show (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).toLinearMap =
        (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) from rfl,
      ← neg_one_smul ℝ, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
    norm_num
  have hidx := PoincareHopf.vectorFieldIndex_eq_sign_det_of_hasFDerivAt
    (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (by simp [finrank_euclideanSpace])
    hV hVz φ hφ_atlas hz_src hg_fderiv (by rw [hdet]; norm_num)
  rw [hidx, hdet, sign_neg (by norm_num : (-1 : ℝ) < 0)]
  rfl

/-- At the north pole `s3NorthPole` (`ρ → +∞`), the compactified surface normal map has
Poincaré index `i_N = -1` individually. -/
theorem vectorFieldIndex_compactifiedSurfaceNormalMap_northPole
    {r n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    (hr : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 r)
    (hn : Continuous n) (p : EuclideanSpace ℝ (Fin 3)) :
    PoincareHopf.vectorFieldIndex (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
      (by simp [finrank_euclideanSpace])
      (continuous_compactifiedSurfaceNormalMap hr hn p) s3NorthPole = -1 :=
  vectorFieldIndex_compactifiedSurfaceNormalMap_of_pole hr hn p
    ((s3SpatialProj_eq_zero_iff s3NorthPole).2 (Or.inl rfl))

/-- At the south pole `s3SouthPole` (`ρ → -∞`), the compactified surface normal map has
Poincaré index `i_S = -1` individually. -/
theorem vectorFieldIndex_compactifiedSurfaceNormalMap_southPole
    {r n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    (hr : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 r)
    (hn : Continuous n) (p : EuclideanSpace ℝ (Fin 3)) :
    PoincareHopf.vectorFieldIndex (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
      (by simp [finrank_euclideanSpace])
      (continuous_compactifiedSurfaceNormalMap hr hn p) s3SouthPole = -1 :=
  vectorFieldIndex_compactifiedSurfaceNormalMap_of_pole hr hn p
    ((s3SpatialProj_eq_zero_iff s3SouthPole).2 (Or.inr rfl))

/-- Combining `χ(S³) = 0` with the individual pole indices `i_N = -1` and `i_S = -1`, the
Poincaré indices of the finite critical points of `compactifiedSurfaceNormalMap` sum to `2`. -/
theorem compactifiedSurfaceNormalMap_finite_index_sum
    {r n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    (hr : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 r)
    (hn : Continuous n) (p : EuclideanSpace ℝ (Fin 3))
    (hZ : {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      compactifiedSurfaceNormalMap hr n p y = 0}.Finite) :
    let finPts := hZ.toFinset \ {s3NorthPole, s3SouthPole}
    ∑ z ∈ finPts,
      PoincareHopf.vectorFieldIndex (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
        (by simp [finrank_euclideanSpace])
        (continuous_compactifiedSurfaceNormalMap hr hn p) z = 2 := by
  intro finPts
  have hN_mem : s3NorthPole ∈ hZ.toFinset :=
    hZ.mem_toFinset.2 (compactifiedSurfaceNormalMap_northPole hr n p)
  have hS_mem : s3SouthPole ∈ hZ.toFinset :=
    hZ.mem_toFinset.2 (compactifiedSurfaceNormalMap_southPole hr n p)
  have hpart : hZ.toFinset = insert s3NorthPole (insert s3SouthPole finPts) := by
    ext z
    simp only [finPts, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · intro hz
      by_cases h1 : z = s3NorthPole
      · exact Or.inl h1
      · by_cases h2 : z = s3SouthPole
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨hz, not_or.2 ⟨h1, h2⟩⟩)
    · rintro (rfl | rfl | ⟨hz, -⟩)
      · exact hN_mem
      · exact hS_mem
      · exact hz
  have hN_not : s3NorthPole ∉ finPts := by simp [finPts]
  have hS_not : s3SouthPole ∉ finPts := by simp [finPts]
  have hsum := sum_vectorFieldIndex_sphereThree_eq_zero
    (continuous_compactifiedSurfaceNormalMap hr hn p) hZ
  rw [hpart, Finset.sum_insert (by simp [s3NorthPole_ne_s3SouthPole, hN_not]),
    Finset.sum_insert hS_not,
    vectorFieldIndex_compactifiedSurfaceNormalMap_northPole hr hn p,
    vectorFieldIndex_compactifiedSurfaceNormalMap_southPole hr hn p] at hsum
  linarith

end SphereThreeCompactification

end Papers.arxiv_2209_04279
