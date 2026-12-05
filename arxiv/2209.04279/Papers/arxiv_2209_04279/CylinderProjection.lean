module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Waters and Matthew Cherrie, "The normal map as a vector field", arXiv:2209.04279,
https://arxiv.org/abs/2209.04279 (Balkan Journal of Geometry and its Applications, 2022).
Original paper copyright (c) 2022 Thomas Waters and Matthew Cherrie, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_04279.FiniteCriticalPoints

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Section 3.1–3.2: Cylinder-to-Sphere Central Projection and Lemma 1

Formalization of the cylinder-to-sphere-to-equatorial-plane projection charts and Lemma 1 of
*The normal map as a vector field* (`arXiv:2209.04279`, Section 3, lines 83–103):

* **Two-point compactification & equatorial projection**: models the cylinder of circumference `L`
  in `ℝ³` via `cylinderPoint L (s, ρ) = (cos(2πs/L), sin(2πs/L), ρ)`, central projection onto the
  unit sphere `S²` (`cylinderToSphere L`), vertical projection onto the equatorial plane
  (`equatorialProj`), and the northern and southern hemisphere charts `cylinderToPlane L` and
  `cylinderToPlaneSouth L` with exact Fréchet derivatives and Jacobian determinants
  `det D(cylinderToPlane L)(s, ρ) = (2π / L) * ρ / (1 + ρ²)² > 0` for `ρ > 0` and
  `det D(cylinderToPlaneSouth L)(s, ρ) = -(2π / L) * ρ / (1 + ρ²)² > 0` for `ρ < 0`.
* **Lemma 1 (`lemma_one_relCircleDegree_add`, `lemma_one_relCircleDegree_proj`, and
  `lemma_one_relCircleDegree_proj_south`)**: proves cocycle additivity
  `deg(u, v; γ) = deg(u, w; γ) + deg(w, v; γ)` and projection invariance
  `deg(u', v'; γ') = deg(u, v; γ)` for unit tangent vector fields along any simple closed curve
  `γ` in the `ρ > 0` (or `ρ < 0`) portion of the cylinder winding positively around the cylinder.

## Main declarations

* `Papers.arxiv_2209_04279.cylinderPoint`, `Papers.arxiv_2209_04279.cylinderToSphere`,
  `Papers.arxiv_2209_04279.equatorialProj`, `Papers.arxiv_2209_04279.cylinderToPlane`,
  `Papers.arxiv_2209_04279.cylinderToPlaneSouth`.
* `Papers.arxiv_2209_04279.hasFDerivAt_cylinderToPlane`,
  `Papers.arxiv_2209_04279.det_cylinderToPlaneFDeriv`,
  `Papers.arxiv_2209_04279.hasFDerivAt_cylinderToPlaneSouth`,
  `Papers.arxiv_2209_04279.det_cylinderToPlaneSouthFDeriv`.
* `Papers.arxiv_2209_04279.lemma_one_relCircleDegree_add`,
  `Papers.arxiv_2209_04279.lemma_one_relCircleDegree_proj`,
  `Papers.arxiv_2209_04279.lemma_one_relCircleDegree_proj_south`.

## Source correspondence

* `normal_map_vector_field.tex` (`arXiv:2209.04279`, Section 3,
  lines 83–103, Lemma 1).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex EuclideanGeometry Filter Metric Real Set Topology
open scoped ContDiff EuclideanSpace RealInnerProductSpace

namespace Papers.arxiv_2209_04279

/-! ### Section 3.1: Cylinder-to-Sphere Central Projection and Equatorial Plane Charts -/

section CylinderSphereProjection

/-- Embedding of cylinder coordinates `q = (s, ρ) : EuclideanSpace ℝ (Fin 2)` onto the unit
cylinder `{(cos(2πs/L), sin(2πs/L), ρ)} ⊂ ℝ³`. -/
def cylinderPoint (L : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos (2 * π * q 0 / L), Real.sin (2 * π * q 0 / L), q 1]

theorem cylinderPoint_def (L : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    cylinderPoint L q =
      WithLp.toLp 2 ![Real.cos (2 * π * q 0 / L), Real.sin (2 * π * q 0 / L), q 1] := rfl

theorem norm_cylinderPoint (L : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    ‖cylinderPoint L q‖ = Real.sqrt (1 + (q 1) ^ 2) := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), EuclideanSpace.norm_sq_eq,
    Real.sq_sqrt (by positivity)]
  simp only [cylinderPoint, Fin.sum_univ_three, Fin.isValue]
  dsimp
  simp only [sq_abs]
  linear_combination Real.cos_sq_add_sin_sq (2 * π * q 0 / L)

/-- Central projection from `cylinderPoint L q` to the unit sphere `S² ⊂ ℝ³` tangent to the
cylinder along the equator `ρ = 0`. -/
def cylinderToSphere (L : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  (‖cylinderPoint L q‖⁻¹ : ℝ) • cylinderPoint L q

theorem cylinderToSphere_def (L : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    cylinderToSphere L q = (‖cylinderPoint L q‖⁻¹ : ℝ) • cylinderPoint L q := rfl

theorem norm_cylinderToSphere (L : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    ‖cylinderToSphere L q‖ = 1 := by
  have hpos : 0 < ‖cylinderPoint L q‖ := by
    rw [norm_cylinderPoint]
    exact Real.sqrt_pos.2 (by positivity)
  rw [cylinderToSphere, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
    inv_mul_cancel₀ hpos.ne']

/-- Vertical projection of `S² ⊂ ℝ³` onto the equatorial plane `ℝ²`. -/
def equatorialProj (P : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![P 0, P 1]

theorem equatorialProj_def (P : EuclideanSpace ℝ (Fin 3)) :
    equatorialProj P = WithLp.toLp 2 ![P 0, P 1] := rfl

/-- Composition of central projection `cylinderToSphere L` with vertical equatorial projection
`equatorialProj`: `(s, ρ) ↦ (1 + ρ²)⁻¹/² (cos(2πs/L), sin(2πs/L))`. -/
def cylinderToPlane (L : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt (1 + (q 1) ^ 2))⁻¹ •
    WithLp.toLp 2 ![Real.cos (2 * π * q 0 / L), Real.sin (2 * π * q 0 / L)]

theorem cylinderToPlane_def (L : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    cylinderToPlane L q = (Real.sqrt (1 + (q 1) ^ 2))⁻¹ •
      WithLp.toLp 2 ![Real.cos (2 * π * q 0 / L), Real.sin (2 * π * q 0 / L)] := rfl

/-- Orientation-preserving equatorial chart for the southern hemisphere (`ρ < 0`) around the
south pole `S = (0, 0, -1)`: `(s, ρ) ↦ (1 + ρ²)⁻¹/² (cos(2πs/L), -sin(2πs/L))`. -/
def cylinderToPlaneSouth (L : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt (1 + (q 1) ^ 2))⁻¹ •
    WithLp.toLp 2 ![Real.cos (2 * π * q 0 / L), -Real.sin (2 * π * q 0 / L)]

theorem cylinderToPlaneSouth_def (L : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    cylinderToPlaneSouth L q = (Real.sqrt (1 + (q 1) ^ 2))⁻¹ •
      WithLp.toLp 2 ![Real.cos (2 * π * q 0 / L), -Real.sin (2 * π * q 0 / L)] := rfl

theorem equatorialProj_cylinderToSphere_eq_cylinderToPlane (L : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    equatorialProj (cylinderToSphere L q) = cylinderToPlane L q := by
  have hnorm := norm_cylinderPoint L q
  ext i
  simp only [equatorialProj, cylinderToSphere, cylinderToPlane, hnorm, PiLp.smul_apply,
    smul_eq_mul]
  fin_cases i <;> simp [cylinderPoint]

theorem norm_cylinderToPlane (L : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    ‖cylinderToPlane L q‖ = (Real.sqrt (1 + (q 1) ^ 2))⁻¹ := by
  have hpos : 0 < Real.sqrt (1 + (q 1) ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [cylinderToPlane, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
  have hunit : ‖(WithLp.toLp 2 ![Real.cos (2 * π * q 0 / L), Real.sin (2 * π * q 0 / L)] :
      EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs]
    linear_combination Real.cos_sq_add_sin_sq (2 * π * q 0 / L)
  rw [hunit, mul_one]

theorem norm_cylinderToPlaneSouth (L : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    ‖cylinderToPlaneSouth L q‖ = (Real.sqrt (1 + (q 1) ^ 2))⁻¹ := by
  have hpos : 0 < Real.sqrt (1 + (q 1) ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [cylinderToPlaneSouth, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
  have hunit : ‖(WithLp.toLp 2 ![Real.cos (2 * π * q 0 / L), -Real.sin (2 * π * q 0 / L)] :
      EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs]
    linear_combination Real.cos_sq_add_sin_sq (2 * π * q 0 / L)
  rw [hunit, mul_one]

theorem norm_cylinderToPlane_pos (L : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    0 < ‖cylinderToPlane L q‖ := by
  rw [norm_cylinderToPlane]
  exact inv_pos.2 (Real.sqrt_pos.2 (by positivity))

theorem norm_cylinderToPlaneSouth_pos (L : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    0 < ‖cylinderToPlaneSouth L q‖ := by
  rw [norm_cylinderToPlaneSouth]
  exact inv_pos.2 (Real.sqrt_pos.2 (by positivity))

theorem norm_cylinderToPlane_lt_one_of_ne_zero (L : ℝ) {q : EuclideanSpace ℝ (Fin 2)}
    (hq1 : q 1 ≠ 0) :
    ‖cylinderToPlane L q‖ < 1 := by
  rw [norm_cylinderToPlane, inv_lt_one_iff₀]
  right
  rw [Real.lt_sqrt (by norm_num), one_pow]
  linarith [sq_pos_of_ne_zero hq1]

theorem norm_cylinderToPlaneSouth_lt_one_of_ne_zero (L : ℝ) {q : EuclideanSpace ℝ (Fin 2)}
    (hq1 : q 1 ≠ 0) :
    ‖cylinderToPlaneSouth L q‖ < 1 := by
  rw [norm_cylinderToPlaneSouth, inv_lt_one_iff₀]
  right
  rw [Real.lt_sqrt (by norm_num), one_pow]
  linarith [sq_pos_of_ne_zero hq1]

/-- Candidate Fréchet derivative of `cylinderToPlane L` at `q = (s, ρ)`. -/
def cylinderToPlaneFDeriv (L : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let θ := 2 * π * q 0 / L
  let r := Real.sqrt (1 + (q 1) ^ 2)
  let er : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  let eθ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  (((2 * π / L) * r⁻¹) • p₀).smulRight eθ + (((-q 1) * (r ^ 3)⁻¹) • p₁).smulRight er

theorem cylinderToPlaneFDeriv_apply (L : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    cylinderToPlaneFDeriv L q v =
      (v 0 * (2 * π / L) * (Real.sqrt (1 + (q 1) ^ 2))⁻¹) •
        WithLp.toLp 2 ![-Real.sin (2 * π * q 0 / L), Real.cos (2 * π * q 0 / L)] +
      (v 1 * (-q 1) * ((Real.sqrt (1 + (q 1) ^ 2)) ^ 3)⁻¹) •
        WithLp.toLp 2 ![Real.cos (2 * π * q 0 / L), Real.sin (2 * π * q 0 / L)] := by
  change (((2 * π / L) * (Real.sqrt (1 + (q 1) ^ 2))⁻¹) * v 0) •
      WithLp.toLp 2 ![-Real.sin (2 * π * q 0 / L), Real.cos (2 * π * q 0 / L)] +
    (((-q 1) * ((Real.sqrt (1 + (q 1) ^ 2)) ^ 3)⁻¹) * v 1) •
      WithLp.toLp 2 ![Real.cos (2 * π * q 0 / L), Real.sin (2 * π * q 0 / L)] = _
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- Candidate Fréchet derivative of `cylinderToPlaneSouth L` at `q = (s, ρ)`. -/
def cylinderToPlaneSouthFDeriv (L : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let θ := 2 * π * q 0 / L
  let r := Real.sqrt (1 + (q 1) ^ 2)
  let er : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.cos θ, -Real.sin θ]
  let eθ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.sin θ, -Real.cos θ]
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  (((2 * π / L) * r⁻¹) • p₀).smulRight eθ + (((-q 1) * (r ^ 3)⁻¹) • p₁).smulRight er

theorem cylinderToPlaneSouthFDeriv_apply (L : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    cylinderToPlaneSouthFDeriv L q v =
      (v 0 * (2 * π / L) * (Real.sqrt (1 + (q 1) ^ 2))⁻¹) •
        WithLp.toLp 2 ![-Real.sin (2 * π * q 0 / L), -Real.cos (2 * π * q 0 / L)] +
      (v 1 * (-q 1) * ((Real.sqrt (1 + (q 1) ^ 2)) ^ 3)⁻¹) •
        WithLp.toLp 2 ![Real.cos (2 * π * q 0 / L), -Real.sin (2 * π * q 0 / L)] := by
  change (((2 * π / L) * (Real.sqrt (1 + (q 1) ^ 2))⁻¹) * v 0) •
      WithLp.toLp 2 ![-Real.sin (2 * π * q 0 / L), -Real.cos (2 * π * q 0 / L)] +
    (((-q 1) * ((Real.sqrt (1 + (q 1) ^ 2)) ^ 3)⁻¹) * v 1) •
      WithLp.toLp 2 ![Real.cos (2 * π * q 0 / L), -Real.sin (2 * π * q 0 / L)] = _
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- Exact Fréchet derivative of `cylinderToPlane L` at `q = (s, ρ)`. -/
theorem hasFDerivAt_cylinderToPlane (L : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (cylinderToPlane L) (cylinderToPlaneFDeriv L q) q := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  let e₀ := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e₁ := EuclideanSpace.basisFun (Fin 2) ℝ 1
  let uDir (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![Real.cos (2 * π * x 0 / L), Real.sin (2 * π * x 0 / L)]
  have huDir_eq : uDir = fun x ↦
      Real.cos (2 * π * x 0 / L) • e₀ + Real.sin (2 * π * x 0 / L) • e₁ := by
    ext x i; fin_cases i <;> simp [uDir, e₀, e₁, EuclideanSpace.basisFun_apply]
  have hp₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p₀ q := p₀.hasFDerivAt
  have hp₁ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) p₁ q := p₁.hasFDerivAt
  have hθd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * π * x 0 / L)
      ((2 * π / L) • p₀) q := by
    have h1 := ((hp₀.const_mul (2 * π)).mul_const L⁻¹)
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * π * x 0 / L) =
        fun x ↦ (2 * π * x 0) * L⁻¹ := funext fun x ↦ div_eq_mul_inv _ _
    have hclm : L⁻¹ • ((2 * π) • p₀) = (2 * π / L) • p₀ := by
      ext v; change L⁻¹ * ((2 * π) * v 0) = (2 * π / L) * v 0; ring
    rw [hfun, ← hclm]
    exact h1
  have hcosd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (2 * π * x 0 / L))
      ((-Real.sin (2 * π * q 0 / L) * (2 * π / L)) • p₀) q := by
    have h1 := (Real.hasDerivAt_cos (2 * π * q 0 / L)).comp_hasFDerivAt q hθd
    have hclm : (-Real.sin (2 * π * q 0 / L)) • ((2 * π / L) • p₀) =
        (-Real.sin (2 * π * q 0 / L) * (2 * π / L)) • p₀ := by
      ext v
      change (-Real.sin (2 * π * q 0 / L)) * ((2 * π / L) * v 0) =
        (-Real.sin (2 * π * q 0 / L) * (2 * π / L)) * v 0
      ring
    rwa [hclm] at h1
  have hsind : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (2 * π * x 0 / L))
      ((Real.cos (2 * π * q 0 / L) * (2 * π / L)) • p₀) q := by
    have h1 := (Real.hasDerivAt_sin (2 * π * q 0 / L)).comp_hasFDerivAt q hθd
    have hclm : (Real.cos (2 * π * q 0 / L)) • ((2 * π / L) • p₀) =
        (Real.cos (2 * π * q 0 / L) * (2 * π / L)) • p₀ := by
      ext v
      change (Real.cos (2 * π * q 0 / L)) * ((2 * π / L) * v 0) =
        (Real.cos (2 * π * q 0 / L) * (2 * π / L)) * v 0
      ring
    rwa [hclm] at h1
  have hud : HasFDerivAt uDir
      (((-Real.sin (2 * π * q 0 / L) * (2 * π / L)) • p₀).smulRight e₀ +
        ((Real.cos (2 * π * q 0 / L) * (2 * π / L)) • p₀).smulRight e₁) q := by
    rw [huDir_eq]
    exact (hcosd.smul_const e₀).add (hsind.smul_const e₁)
  have hbase_pos : 0 < 1 + (q 1) ^ 2 := by positivity
  have hsqd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 + (x 1) ^ 2)
      ((2 * q 1) • p₁) q := by
    have h1 := ((hp₁.pow 2).const_add 1)
    have hclm : ((2 : ℕ) • (q 1) ^ (2 - 1)) • p₁ = (2 * q 1) • p₁ := by
      ext v; change ((2 : ℕ) • (q 1) ^ (2 - 1)) * v 1 = (2 * q 1) * v 1; simp
    rwa [hclm] at h1
  have hsqrtd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (1 + (x 1) ^ 2))
      ((q 1 * (Real.sqrt (1 + (q 1) ^ 2))⁻¹) • p₁) q := by
    have h1 := (Real.hasDerivAt_sqrt hbase_pos.ne').comp_hasFDerivAt q hsqd
    have hclm : (1 / (2 * Real.sqrt (1 + (q 1) ^ 2))) • ((2 * q 1) • p₁) =
        (q 1 * (Real.sqrt (1 + (q 1) ^ 2))⁻¹) • p₁ := by
      ext v
      change (1 / (2 * Real.sqrt (1 + (q 1) ^ 2))) * ((2 * q 1) * v 1) =
        (q 1 * (Real.sqrt (1 + (q 1) ^ 2))⁻¹) * v 1
      field_simp [(Real.sqrt_pos.2 hbase_pos).ne']
    rwa [hclm] at h1
  have hinvd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 + (x 1) ^ 2))⁻¹)
      (((-q 1) * ((Real.sqrt (1 + (q 1) ^ 2)) ^ 3)⁻¹) • p₁) q := by
    have h1 := (hasDerivAt_inv (Real.sqrt_pos.2 hbase_pos).ne').comp_hasFDerivAt q hsqrtd
    have hclm : -((Real.sqrt (1 + (q 1) ^ 2)) ^ 2)⁻¹ •
        ((q 1 * (Real.sqrt (1 + (q 1) ^ 2))⁻¹) • p₁) =
        ((-q 1) * ((Real.sqrt (1 + (q 1) ^ 2)) ^ 3)⁻¹) • p₁ := by
      ext v
      change -((Real.sqrt (1 + (q 1) ^ 2)) ^ 2)⁻¹ * ((q 1 * (Real.sqrt (1 + (q 1) ^ 2))⁻¹) * v 1) =
        ((-q 1) * ((Real.sqrt (1 + (q 1) ^ 2)) ^ 3)⁻¹) * v 1
      have hsr : Real.sqrt (1 + (q 1) ^ 2) ≠ 0 := (Real.sqrt_pos.2 hbase_pos).ne'
      field_simp [hsr]
    rwa [hclm] at h1
  have hfderiv_eq :
      (Real.sqrt (1 + (q 1) ^ 2))⁻¹ •
          (((-Real.sin (2 * π * q 0 / L) * (2 * π / L)) • p₀).smulRight e₀ +
            ((Real.cos (2 * π * q 0 / L) * (2 * π / L)) • p₀).smulRight e₁) +
        (((-q 1) * ((Real.sqrt (1 + (q 1) ^ 2)) ^ 3)⁻¹) • p₁).smulRight (uDir q) =
      cylinderToPlaneFDeriv L q := by
    ext v i
    rw [cylinderToPlaneFDeriv_apply]
    fin_cases i
    · change (Real.sqrt (1 + (q 1) ^ 2))⁻¹ *
          (((-Real.sin (2 * π * q 0 / L) * (2 * π / L)) * v 0) * e₀ 0 +
            ((Real.cos (2 * π * q 0 / L) * (2 * π / L)) * v 0) * e₁ 0) +
        (((-q 1) * ((Real.sqrt (1 + (q 1) ^ 2)) ^ 3)⁻¹) * v 1) * uDir q 0 = _
      have he00 : e₀ 0 = 1 := by simp [e₀, EuclideanSpace.basisFun_apply]
      have he10 : e₁ 0 = 0 := by simp [e₁, EuclideanSpace.basisFun_apply]
      have hu0 : uDir q 0 = Real.cos (2 * π * q 0 / L) := rfl
      rw [he00, he10, hu0]
      dsimp
      ring
    · change (Real.sqrt (1 + (q 1) ^ 2))⁻¹ *
          (((-Real.sin (2 * π * q 0 / L) * (2 * π / L)) * v 0) * e₀ 1 +
            ((Real.cos (2 * π * q 0 / L) * (2 * π / L)) * v 0) * e₁ 1) +
        (((-q 1) * ((Real.sqrt (1 + (q 1) ^ 2)) ^ 3)⁻¹) * v 1) * uDir q 1 = _
      have he01 : e₀ 1 = 0 := by simp [e₀, EuclideanSpace.basisFun_apply]
      have he11 : e₁ 1 = 1 := by simp [e₁, EuclideanSpace.basisFun_apply]
      have hu1 : uDir q 1 = Real.sin (2 * π * q 0 / L) := rfl
      rw [he01, he11, hu1]
      dsimp
      ring
  have hfun : cylinderToPlane L =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 + (x 1) ^ 2))⁻¹ • uDir x := rfl
  rw [hfun, ← hfderiv_eq]
  exact hinvd.smul hud

theorem contDiff_cylinderToPlane (L : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (cylinderToPlane L) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  let e₀ := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e₁ := EuclideanSpace.basisFun (Fin 2) ℝ 1
  have hθ : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * π * x 0 / L) :=
    (contDiff_const.mul p₀.contDiff).div_const L
  have hrad : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 + (x 1) ^ 2))⁻¹) :=
    ((contDiff_const.add (p₁.contDiff.pow 2)).sqrt fun x ↦ by positivity).inv
      fun x ↦ (Real.sqrt_pos.2 (by positivity)).ne'
  have heq : cylinderToPlane L = fun x ↦
      (Real.sqrt (1 + (x 1) ^ 2))⁻¹ •
        (Real.cos (2 * π * x 0 / L) • e₀ + Real.sin (2 * π * x 0 / L) • e₁) := by
    ext x i; fin_cases i <;> simp [cylinderToPlane, e₀, e₁, EuclideanSpace.basisFun_apply]
  rw [heq]
  exact hrad.smul ((hθ.cos.smul contDiff_const).add (hθ.sin.smul contDiff_const))

/-- Reflection `(x, y) ↦ (x, -y)` across the horizontal axis on `EuclideanSpace ℝ (Fin 2)`. -/
def reflectY : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![v 0, -v 1]
  invFun v := WithLp.toLp 2 ![v 0, -v 1]
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]

@[simp, grind =]
theorem reflectY_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : reflectY v 0 = v 0 := rfl

@[simp, grind =]
theorem reflectY_apply_one (v : EuclideanSpace ℝ (Fin 2)) : reflectY v 1 = -v 1 := rfl

theorem cylinderToPlaneSouth_eq_reflectY_comp (L : ℝ) :
    cylinderToPlaneSouth L = reflectY ∘ cylinderToPlane L := by
  ext q i; fin_cases i <;> simp [cylinderToPlaneSouth, cylinderToPlane, reflectY]

theorem hasFDerivAt_cylinderToPlaneSouth (L : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (cylinderToPlaneSouth L) (cylinderToPlaneSouthFDeriv L q) q := by
  rw [cylinderToPlaneSouth_eq_reflectY_comp]
  have h1 := reflectY.toContinuousLinearMap.hasFDerivAt.comp q (hasFDerivAt_cylinderToPlane L q)
  have hclm : reflectY.toContinuousLinearMap.comp (cylinderToPlaneFDeriv L q) =
      cylinderToPlaneSouthFDeriv L q := by
    ext v i
    fin_cases i <;>
      simp [cylinderToPlaneSouthFDeriv_apply, cylinderToPlaneFDeriv_apply, reflectY, add_comm]
  rwa [hclm] at h1

theorem contDiff_cylinderToPlaneSouth (L : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (cylinderToPlaneSouth L) := by
  rw [cylinderToPlaneSouth_eq_reflectY_comp]
  exact reflectY.toContinuousLinearMap.contDiff.comp (contDiff_cylinderToPlane L n)

private lemma det_euclideanFin2_clm
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    A.det = A (WithLp.toLp 2 ![1, 0]) 0 * A (WithLp.toLp 2 ![0, 1]) 1 -
      A (WithLp.toLp 2 ![0, 1]) 0 * A (WithLp.toLp 2 ![1, 0]) 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = WithLp.toLp 2 ![1, 0] := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hrepr (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : b.repr v i = v i := by
    simp [b, EuclideanSpace.basisFun_repr]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hrepr, hb0, hb1]

/-- **Jacobian determinant of `cylinderToPlane L`**:
`det D(cylinderToPlane L)(s, ρ) = (2π / L) * ρ / (1 + ρ²)²`. -/
theorem det_cylinderToPlaneFDeriv (L : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    (cylinderToPlaneFDeriv L q).det =
      (2 * π / L) * q 1 / (1 + (q 1) ^ 2) ^ 2 := by
  rw [det_euclideanFin2_clm]
  simp only [cylinderToPlaneFDeriv_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
    zero_smul, zero_add, add_zero, one_mul]
  have hid := Real.sin_sq_add_cos_sq (2 * π * q 0 / L)
  have hsr_pos : 0 < Real.sqrt (1 + (q 1) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hsr_sq : Real.sqrt (1 + (q 1) ^ 2) ^ 2 = 1 + (q 1) ^ 2 := Real.sq_sqrt (by positivity)
  calc
    (2 * π / L * (Real.sqrt (1 + (q 1) ^ 2))⁻¹ * -Real.sin (2 * π * q 0 / L)) *
          (-q 1 * ((Real.sqrt (1 + (q 1) ^ 2)) ^ 3)⁻¹ * Real.sin (2 * π * q 0 / L)) -
        (-q 1 * ((Real.sqrt (1 + (q 1) ^ 2)) ^ 3)⁻¹ * Real.cos (2 * π * q 0 / L)) *
          (2 * π / L * (Real.sqrt (1 + (q 1) ^ 2))⁻¹ * Real.cos (2 * π * q 0 / L))
      = (2 * π / L) * q 1 *
          ((Real.sqrt (1 + (q 1) ^ 2))⁻¹ * ((Real.sqrt (1 + (q 1) ^ 2)) ^ 3)⁻¹) *
          (Real.sin (2 * π * q 0 / L) ^ 2 + Real.cos (2 * π * q 0 / L) ^ 2) := by ring
    _ = (2 * π / L) * q 1 / (1 + (q 1) ^ 2) ^ 2 := by
      rw [hid, mul_one]
      have hpow4 : Real.sqrt (1 + (q 1) ^ 2) * Real.sqrt (1 + (q 1) ^ 2) ^ 3 =
          (1 + (q 1) ^ 2) ^ 2 := by
        calc
          Real.sqrt (1 + (q 1) ^ 2) * Real.sqrt (1 + (q 1) ^ 2) ^ 3
            = (Real.sqrt (1 + (q 1) ^ 2) ^ 2) ^ 2 := by ring
          _ = (1 + (q 1) ^ 2) ^ 2 := by rw [hsr_sq]
      rw [← mul_inv, hpow4, ← div_eq_mul_inv]

/-- **Jacobian determinant of `cylinderToPlaneSouth L`**:
`det D(cylinderToPlaneSouth L)(s, ρ) = -(2π / L) * ρ / (1 + ρ²)²`. -/
theorem det_cylinderToPlaneSouthFDeriv (L : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    (cylinderToPlaneSouthFDeriv L q).det =
      -((2 * π / L) * q 1 / (1 + (q 1) ^ 2) ^ 2) := by
  rw [det_euclideanFin2_clm]
  simp only [cylinderToPlaneSouthFDeriv_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
    zero_smul, zero_add, add_zero, one_mul]
  have hid := Real.sin_sq_add_cos_sq (2 * π * q 0 / L)
  have hsr_pos : 0 < Real.sqrt (1 + (q 1) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hsr_sq : Real.sqrt (1 + (q 1) ^ 2) ^ 2 = 1 + (q 1) ^ 2 := Real.sq_sqrt (by positivity)
  calc
    (2 * π / L * (Real.sqrt (1 + (q 1) ^ 2))⁻¹ * -Real.sin (2 * π * q 0 / L)) *
          (-q 1 * ((Real.sqrt (1 + (q 1) ^ 2)) ^ 3)⁻¹ * -Real.sin (2 * π * q 0 / L)) -
        (-q 1 * ((Real.sqrt (1 + (q 1) ^ 2)) ^ 3)⁻¹ * Real.cos (2 * π * q 0 / L)) *
          (2 * π / L * (Real.sqrt (1 + (q 1) ^ 2))⁻¹ * -Real.cos (2 * π * q 0 / L))
      = -((2 * π / L) * q 1 *
          ((Real.sqrt (1 + (q 1) ^ 2))⁻¹ * ((Real.sqrt (1 + (q 1) ^ 2)) ^ 3)⁻¹) *
          (Real.sin (2 * π * q 0 / L) ^ 2 + Real.cos (2 * π * q 0 / L) ^ 2)) := by ring
    _ = -((2 * π / L) * q 1 / (1 + (q 1) ^ 2) ^ 2) := by
      rw [hid, mul_one]
      have hpow4 : Real.sqrt (1 + (q 1) ^ 2) * Real.sqrt (1 + (q 1) ^ 2) ^ 3 =
          (1 + (q 1) ^ 2) ^ 2 := by
        calc
          Real.sqrt (1 + (q 1) ^ 2) * Real.sqrt (1 + (q 1) ^ 2) ^ 3
            = (Real.sqrt (1 + (q 1) ^ 2) ^ 2) ^ 2 := by ring
          _ = (1 + (q 1) ^ 2) ^ 2 := by rw [hsr_sq]
      rw [← mul_inv, hpow4, ← div_eq_mul_inv]

theorem det_cylinderToPlaneFDeriv_pos {L : ℝ} (hL : 0 < L)
    {q : EuclideanSpace ℝ (Fin 2)} (hq1 : 0 < q 1) :
    0 < (cylinderToPlaneFDeriv L q).det := by
  rw [det_cylinderToPlaneFDeriv]
  exact div_pos (mul_pos (div_pos Real.two_pi_pos hL) hq1) (by positivity)

theorem det_cylinderToPlaneSouthFDeriv_pos {L : ℝ} (hL : 0 < L)
    {q : EuclideanSpace ℝ (Fin 2)} (hq1 : q 1 < 0) :
    0 < (cylinderToPlaneSouthFDeriv L q).det := by
  rw [det_cylinderToPlaneSouthFDeriv]
  have hneg : (2 * π / L) * q 1 < 0 := mul_neg_of_pos_of_neg (div_pos Real.two_pi_pos hL) hq1
  exact neg_pos.2 (div_neg_of_neg_of_pos hneg (by positivity))

end CylinderSphereProjection

/-! ### Section 3.2: Lemma 1 — Relative Circle Degree Additivity and Projection Invariance -/

@[expose] section LemmaOne

/-- Cocycle additivity of relative circle degree:
`relCircleDegree u v = relCircleDegree u w + relCircleDegree w v`. -/
theorem lemma_one_relCircleDegree_add (u v w : C(Circle, Circle)) :
    relCircleDegree u v = relCircleDegree u w + relCircleDegree w v :=
  relCircleDegree_eq_add u v w

/-- Projecting unit tangent vector fields `(u, v)` along any closed curve `γ` in the `ρ > 0`
portion of the cylinder (`γ(t + T) = γ(t) + (L, 0)`, `0 < (γ(t))₁`) via the
cylinder-to-sphere-to-equatorial-plane differential `D(cylinderToPlane L)` preserves relative
circle degree `relCircleDegree u' v' = relCircleDegree u v`. -/
theorem lemma_one_relCircleDegree_proj {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (hγ : Continuous γ)
    (hγ_per : ∀ t, γ (t + T) = WithLp.toLp 2 ![γ t 0 + L, γ t 1])
    (hγ_pos : ∀ t, 0 < γ t 1)
    (u v u' v' : C(Circle, Circle))
    (hu' : ∀ t,
      (u' (circleParam T t) : ℂ) =
        (‖cylinderToPlaneFDeriv L (γ t)
            (euclideanFin2EquivComplex.symm (u (circleParam T t) : ℂ))‖⁻¹ : ℝ) •
          euclideanFin2EquivComplex (cylinderToPlaneFDeriv L (γ t)
            (euclideanFin2EquivComplex.symm (u (circleParam T t) : ℂ))))
    (hv' : ∀ t,
      (v' (circleParam T t) : ℂ) =
        (‖cylinderToPlaneFDeriv L (γ t)
            (euclideanFin2EquivComplex.symm (v (circleParam T t) : ℂ))‖⁻¹ : ℝ) •
          euclideanFin2EquivComplex (cylinderToPlaneFDeriv L (γ t)
            (euclideanFin2EquivComplex.symm (v (circleParam T t) : ℂ)))) :
    relCircleDegree u' v' = relCircleDegree u v := by
  have hA_per : Function.Periodic (fun t ↦ cylinderToPlaneFDeriv L (γ t)) T := fun t ↦ by
    ext w i
    dsimp only
    rw [hγ_per t]
    have hcos : Real.cos (2 * π * (γ t 0 + L) / L) = Real.cos (2 * π * γ t 0 / L) := by
      rw [show 2 * π * (γ t 0 + L) / L = 2 * π * γ t 0 / L + 2 * π by field_simp [hL.ne'],
        Real.cos_add_two_pi]
    have hsin : Real.sin (2 * π * (γ t 0 + L) / L) = Real.sin (2 * π * γ t 0 / L) := by
      rw [show 2 * π * (γ t 0 + L) / L = 2 * π * γ t 0 / L + 2 * π by field_simp [hL.ne'],
        Real.sin_add_two_pi]
    fin_cases i <;>
      simp [cylinderToPlaneFDeriv_apply, hcos, hsin]
  have hA_cont : Continuous (fun t ↦ cylinderToPlaneFDeriv L (γ t)) := by
    rw [continuous_clm_apply]
    intro w
    have h0 : Continuous fun t ↦ γ t 0 := (PiLp.continuous_apply 2 _ 0).comp hγ
    have h1 : Continuous fun t ↦ γ t 1 := (PiLp.continuous_apply 2 _ 1).comp hγ
    have hθ : Continuous fun t ↦ 2 * π * γ t 0 / L :=
      (continuous_const.mul h0).div_const L
    have hsr : Continuous fun t ↦ Real.sqrt (1 + (γ t 1) ^ 2) :=
      Real.continuous_sqrt.comp (continuous_const.add (h1.pow 2))
    have hsr_ne : ∀ t, Real.sqrt (1 + (γ t 1) ^ 2) ≠ 0 :=
      fun t ↦ (Real.sqrt_pos.2 (by positivity)).ne'
    have hfun : (fun t ↦ cylinderToPlaneFDeriv L (γ t) w) = fun t ↦
        (w 0 * (2 * π / L) * (Real.sqrt (1 + (γ t 1) ^ 2))⁻¹) •
          WithLp.toLp 2 ![-Real.sin (2 * π * γ t 0 / L), Real.cos (2 * π * γ t 0 / L)] +
        (w 1 * (-γ t 1) * ((Real.sqrt (1 + (γ t 1) ^ 2)) ^ 3)⁻¹) •
          WithLp.toLp 2 ![Real.cos (2 * π * γ t 0 / L), Real.sin (2 * π * γ t 0 / L)] :=
      funext fun t ↦ cylinderToPlaneFDeriv_apply L (γ t) w
    rw [hfun]
    have heθ : Continuous fun t : ℝ ↦
        (WithLp.toLp 2 ![-Real.sin (2 * π * γ t 0 / L), Real.cos (2 * π * γ t 0 / L)] :
          EuclideanSpace ℝ (Fin 2)) := by
      have heq : (fun t : ℝ ↦
          (WithLp.toLp 2 ![-Real.sin (2 * π * γ t 0 / L), Real.cos (2 * π * γ t 0 / L)] :
            EuclideanSpace ℝ (Fin 2))) = fun t ↦
          (-Real.sin (2 * π * γ t 0 / L)) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
            Real.cos (2 * π * γ t 0 / L) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
        ext t i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
      rw [heq]
      exact ((Real.continuous_sin.comp hθ).neg.smul continuous_const).add
        ((Real.continuous_cos.comp hθ).smul continuous_const)
    have her : Continuous fun t : ℝ ↦
        (WithLp.toLp 2 ![Real.cos (2 * π * γ t 0 / L), Real.sin (2 * π * γ t 0 / L)] :
          EuclideanSpace ℝ (Fin 2)) := by
      have heq : (fun t : ℝ ↦
          (WithLp.toLp 2 ![Real.cos (2 * π * γ t 0 / L), Real.sin (2 * π * γ t 0 / L)] :
            EuclideanSpace ℝ (Fin 2))) = fun t ↦
          Real.cos (2 * π * γ t 0 / L) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
            Real.sin (2 * π * γ t 0 / L) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
        ext t i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
      rw [heq]
      exact ((Real.continuous_cos.comp hθ).smul continuous_const).add
        ((Real.continuous_sin.comp hθ).smul continuous_const)
    exact (((continuous_const.mul (hsr.inv₀ hsr_ne)).smul heθ).add
      (((continuous_const.mul h1.neg).mul ((hsr.pow 3).inv₀ fun t ↦ pow_ne_zero 3 (hsr_ne t))).smul
        her))
  let A : C(Circle, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    periodicToCircle hT (fun t ↦ cylinderToPlaneFDeriv L (γ t)) hA_cont hA_per
  refine relCircleDegree_glPos_invariant u v A A.continuous (fun z ↦ ?_) u' v' (fun z ↦ ?_)
    (fun z ↦ ?_)
  · obtain ⟨t, rfl⟩ := circleParam_surjective hT z
    have hAz : A (circleParam T t) = cylinderToPlaneFDeriv L (γ t) :=
      periodicToCircle_circleParam hT _ hA_cont hA_per t
    rw [hAz]
    have hdet := det_cylinderToPlaneFDeriv_pos hL (hγ_pos t)
    rw [det_euclideanFin2_clm] at hdet
    rw [planarCross_def]
    linarith
  · obtain ⟨t, rfl⟩ := circleParam_surjective hT z
    have hAz : A (circleParam T t) = cylinderToPlaneFDeriv L (γ t) :=
      periodicToCircle_circleParam hT _ hA_cont hA_per t
    rw [hAz]
    exact hu' t
  · obtain ⟨t, rfl⟩ := circleParam_surjective hT z
    have hAz : A (circleParam T t) = cylinderToPlaneFDeriv L (γ t) :=
      periodicToCircle_circleParam hT _ hA_cont hA_per t
    rw [hAz]
    exact hv' t

/-- Along any closed curve `γ` in the `ρ < 0` portion of the cylinder (`γ(t + T) = γ(t) + (L, 0)`,
`(γ(t))₁ < 0`), projecting via `D(cylinderToPlaneSouth L)` preserves relative circle degree
`relCircleDegree u' v' = relCircleDegree u v`. -/
theorem lemma_one_relCircleDegree_proj_south {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (hγ : Continuous γ)
    (hγ_per : ∀ t, γ (t + T) = WithLp.toLp 2 ![γ t 0 + L, γ t 1])
    (hγ_neg : ∀ t, γ t 1 < 0)
    (u v u' v' : C(Circle, Circle))
    (hu' : ∀ t,
      (u' (circleParam T t) : ℂ) =
        (‖cylinderToPlaneSouthFDeriv L (γ t)
            (euclideanFin2EquivComplex.symm (u (circleParam T t) : ℂ))‖⁻¹ : ℝ) •
          euclideanFin2EquivComplex (cylinderToPlaneSouthFDeriv L (γ t)
            (euclideanFin2EquivComplex.symm (u (circleParam T t) : ℂ))))
    (hv' : ∀ t,
      (v' (circleParam T t) : ℂ) =
        (‖cylinderToPlaneSouthFDeriv L (γ t)
            (euclideanFin2EquivComplex.symm (v (circleParam T t) : ℂ))‖⁻¹ : ℝ) •
          euclideanFin2EquivComplex (cylinderToPlaneSouthFDeriv L (γ t)
            (euclideanFin2EquivComplex.symm (v (circleParam T t) : ℂ)))) :
    relCircleDegree u' v' = relCircleDegree u v := by
  let γFlip : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![γ t 0, -γ t 1]
  have hγFlip_cont : Continuous γFlip := by
    have h0 : Continuous fun t ↦ γ t 0 := (PiLp.continuous_apply 2 _ 0).comp hγ
    have h1 : Continuous fun t ↦ -γ t 1 := ((PiLp.continuous_apply 2 _ 1).comp hγ).neg
    have heq : γFlip = fun t ↦
        γ t 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          (-γ t 1) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
      ext t i; fin_cases i <;> simp [γFlip, EuclideanSpace.basisFun_apply]
    rw [heq]
    exact (h0.smul continuous_const).add (h1.smul continuous_const)
  have hγFlip_per : ∀ t, γFlip (t + T) = WithLp.toLp 2 ![γFlip t 0 + L, γFlip t 1] := fun t ↦ by
    ext i; fin_cases i <;> simp [γFlip, hγ_per t]
  have hγFlip_pos : ∀ t, 0 < γFlip t 1 := fun t ↦ neg_pos.2 (hγ_neg t)
  have hFDeriv_eq (t : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
      cylinderToPlaneSouthFDeriv L (γ t) w =
        reflectY (cylinderToPlaneFDeriv L (γFlip t) (reflectY w)) := by
    ext i
    fin_cases i <;>
      simp [cylinderToPlaneSouthFDeriv_apply, cylinderToPlaneFDeriv_apply, reflectY, γFlip,
        add_comm]
  let conjC : C(Circle, Circle) := (Circle.conjHomeomorph : C(Circle, Circle))
  have hconj_coe (z : Circle) : ((conjC z : Circle) : ℂ) = starRingEnd ℂ (z : ℂ) := by
    have hnorm : Complex.normSq (z : ℂ) = 1 := Circle.normSq_coe z
    have hmul : (z : ℂ) * starRingEnd ℂ (z : ℂ) = 1 := by
      rw [Complex.mul_conj, hnorm, Complex.ofReal_one]
    have h1 : ((conjC z : Circle) : ℂ) = (z : ℂ)⁻¹ := by simp [conjC]
    rw [h1]
    exact inv_eq_of_mul_eq_one_right hmul
  let uFlip : C(Circle, Circle) := conjC.comp u
  let vFlip : C(Circle, Circle) := conjC.comp v
  let u'Flip : C(Circle, Circle) := conjC.comp u'
  let v'Flip : C(Circle, Circle) := conjC.comp v'
  have hconj_rel (a b : C(Circle, Circle)) :
      relCircleDegree (conjC.comp a) (conjC.comp b) = -relCircleDegree a b := by
    have hdiv : (conjC.comp a) / (conjC.comp b) = conjC.comp (a / b) := by
      ext z
      change ((conjC (a z) : Circle) : ℂ) * ((conjC (b z) : Circle) : ℂ)⁻¹ =
        ((conjC (a z / b z) : Circle) : ℂ)
      rw [hconj_coe, hconj_coe, hconj_coe, Circle.coe_div, div_eq_mul_inv, map_mul, map_inv₀]
    rw [relCircleDegree_def, relCircleDegree_def, hdiv, ContinuousMap.circleDegree_comp,
      ContinuousMap.circleDegree_conjHomeomorph, neg_one_mul]
  have hreflect_cplx (w : EuclideanSpace ℝ (Fin 2)) :
      euclideanFin2EquivComplex (reflectY w) = starRingEnd ℂ (euclideanFin2EquivComplex w) := by
    apply Complex.ext <;> simp [reflectY]
  have hreflect_symm (z : ℂ) :
      reflectY (euclideanFin2EquivComplex.symm z) =
        euclideanFin2EquivComplex.symm (starRingEnd ℂ z) := by
    ext i; fin_cases i <;> simp [reflectY]
  have hproj_flip := lemma_one_relCircleDegree_proj hL hT γFlip hγFlip_cont hγFlip_per hγFlip_pos
    uFlip vFlip u'Flip v'Flip (fun t ↦ by
      have h1 := hu' t
      have harg : euclideanFin2EquivComplex.symm (uFlip (circleParam T t) : ℂ) =
          reflectY (euclideanFin2EquivComplex.symm (u (circleParam T t) : ℂ)) := by
        change euclideanFin2EquivComplex.symm ((conjC (u (circleParam T t)) : Circle) : ℂ) = _
        rw [hconj_coe, ← hreflect_symm]
      have hnorm :
          ‖cylinderToPlaneFDeriv L (γFlip t)
              (euclideanFin2EquivComplex.symm (uFlip (circleParam T t) : ℂ))‖ =
            ‖cylinderToPlaneSouthFDeriv L (γ t)
              (euclideanFin2EquivComplex.symm (u (circleParam T t) : ℂ))‖ := by
        rw [harg, ← reflectY.norm_map, ← hFDeriv_eq]
      change ((conjC (u' (circleParam T t)) : Circle) : ℂ) = _
      rw [hconj_coe, h1, hnorm, harg, hFDeriv_eq, hreflect_cplx, Complex.real_smul, map_mul,
        Complex.conj_ofReal, starRingEnd_self_apply, Complex.real_smul])
    (fun t ↦ by
      have h1 := hv' t
      have harg : euclideanFin2EquivComplex.symm (vFlip (circleParam T t) : ℂ) =
          reflectY (euclideanFin2EquivComplex.symm (v (circleParam T t) : ℂ)) := by
        change euclideanFin2EquivComplex.symm ((conjC (v (circleParam T t)) : Circle) : ℂ) = _
        rw [hconj_coe, ← hreflect_symm]
      have hnorm :
          ‖cylinderToPlaneFDeriv L (γFlip t)
              (euclideanFin2EquivComplex.symm (vFlip (circleParam T t) : ℂ))‖ =
            ‖cylinderToPlaneSouthFDeriv L (γ t)
              (euclideanFin2EquivComplex.symm (v (circleParam T t) : ℂ))‖ := by
        rw [harg, ← reflectY.norm_map, ← hFDeriv_eq]
      change ((conjC (v' (circleParam T t)) : Circle) : ℂ) = _
      rw [hconj_coe, h1, hnorm, harg, hFDeriv_eq, hreflect_cplx, Complex.real_smul, map_mul,
        Complex.conj_ofReal, starRingEnd_self_apply, Complex.real_smul])
  rw [hconj_rel u' v', hconj_rel u v] at hproj_flip
  linarith

end LemmaOne

end Papers.arxiv_2209_04279
