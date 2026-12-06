module

/- Source paper attribution (adapted work):
Title: Caustics of light rays and Euler's angle of inclination
Authors: Sergiy Koshkin and Ivan Rocha
Source: arXiv:2206.09510 (v1) (https://arxiv.org/abs/2206.09510; published 2022-06-19;
  PUMP Journal of Undergraduate Research, 3 (2020) 205-225)
Copyright: Copyright © 2020, 2022 Sergiy Koshkin and Ivan Rocha (retained under CC BY 4.0)
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
Warranty disclaimer: Provided as-is without warranties of any kind (see CC BY 4.0 Section 5).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source preprint.
Non-endorsement: The authors and licensors do not endorse this adapted work or its maintainers. -/

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Preliminaries: Moving Frame and Inclination Equations

Formalization of Section 1 of Sergiy Koshkin and Ivan Rocha,
*Caustics of light rays and Euler's angle of inclination* (`arXiv:2206.09510v1`), on
`EuclideanSpace ℝ (Fin 2)` using `EuclideanGeometry.planarRot`, `EuclideanGeometry.rot90`,
`EuclideanGeometry.planarCross`, `Submodule.reflection`, and Mathlib calculus and interval
integration.

## Main declarations

- **Moving frame**:
  `Papers.arxiv_2206_09510.unitTangent`, `Papers.arxiv_2206_09510.unitNormal`,
  `Papers.arxiv_2206_09510.norm_unitTangent`, `Papers.arxiv_2206_09510.norm_unitNormal`,
  `Papers.arxiv_2206_09510.inner_unitTangent_unitNormal`,
  `Papers.arxiv_2206_09510.planarCross_unitTangent_unitNormal`,
  `Papers.arxiv_2206_09510.unitNormal_eq_unitTangent_add_pi_div_two`,
  `Papers.arxiv_2206_09510.hasDerivAt_unitTangent`,
  `Papers.arxiv_2206_09510.hasDerivAt_unitNormal`,
  `Papers.arxiv_2206_09510.contDiff_unitTangent`,
  `Papers.arxiv_2206_09510.contDiff_unitNormal`,
  `Papers.arxiv_2206_09510.eq_inner_unitTangent_add_unitNormal`.
- **Planar Euclidean symmetries**:
  `Papers.arxiv_2206_09510.planarRot_unitTangent`,
  `Papers.arxiv_2206_09510.planarRot_unitNormal`,
  `Papers.arxiv_2206_09510.reflXIsometry`,
  `Papers.arxiv_2206_09510.reflXIsometry_unitTangent`,
  `Papers.arxiv_2206_09510.similarityIsometry`,
  `Papers.arxiv_2206_09510.similarityIsometry_unitTangent`,
  `Papers.arxiv_2206_09510.exists_similarityIsometry_of_linearIsometryEquiv`.
- **Inclination parametrization, reconstruction, and Frenet–Serret equations**:
  `Papers.arxiv_2206_09510.IsInclinationParamOn`,
  `Papers.arxiv_2206_09510.IsInclinationParam`,
  `Papers.arxiv_2206_09510.signedArcLength`,
  `Papers.arxiv_2206_09510.hasDerivAt_signedArcLength`,
  `Papers.arxiv_2206_09510.reconstructCurve`,
  `Papers.arxiv_2206_09510.isInclinationParam_reconstructCurve`,
  `Papers.arxiv_2206_09510.isInclinationParamOn_reconstructCurve`,
  `Papers.arxiv_2206_09510.frenet_serret_of_local_inverse`,
  `Papers.arxiv_2206_09510.frenet_serret_equations`,
  `Papers.arxiv_2206_09510.frenet_serret_equations_of_signedArcLength`,
  `Papers.arxiv_2206_09510.frenet_serret_of_signedArcLength_localInverse`.

## Source correspondence

- `main.tex` (Section 1, ll. 95–147):
  - Moving frame `(T, N)` and derivatives (Definition 1, Eq. (1), ll. 100–106, 146):
    `unitTangent`, `unitNormal`, `hasDerivAt_unitTangent`, `hasDerivAt_unitNormal`,
    `frenet_serret_of_local_inverse`, `frenet_serret_equations`,
    `frenet_serret_of_signedArcLength_localInverse`.
  - Angle of inclination and curve reconstruction (Definitions 3–4, Eq. (4), ll. 116–147):
    `IsInclinationParamOn`, `IsInclinationParam`, `signedArcLength`, `reconstructCurve`.
  - Planar orthogonal symmetries (`reflXIsometry`, `similarityIsometry`,
    `exists_similarityIsometry_of_linearIsometryEquiv`): coordinate-free `O(2)` linear
    isometries underlying Section 2 similarity transformations.

## Formalization Notes

None.
-/

public section

open Filter Topology EuclideanGeometry
open scoped Real InnerProductSpace ContDiff

namespace Papers.arxiv_2206_09510

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Moving Frame -/

section MovingFrame

private lemma fin2_inner_eq (u v : ℝ²) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma fin2_norm_sq_eq (u : ℝ²) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin2_inner_eq]; ring

private lemma norm_e0 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : ℝ²)‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : ℝ²)‖ ^ 2 = 1 := by
    rw [fin2_norm_sq_eq]; simp
  nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] : ℝ²)]

private lemma hasDerivAt_toLp_fin2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![f s, g s]) (WithLp.toLp 2 ![f', g']) t := by
  have hfun : (fun s ↦ WithLp.toLp 2 ![f s, g s]) =
      fun s ↦ f s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        g s • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext s i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have hval : WithLp.toLp 2 ![f', g'] =
      f' • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        g' • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [hfun, hval]; exact (hf.smul_const _).add (hg.smul_const _)

/-- The unit tangent vector `(cos θ, sin θ)` in `ℝ²` at inclination angle `θ`, defined via
`EuclideanGeometry.planarRot`. -/
noncomputable def unitTangent (θ : ℝ) : ℝ² :=
  planarRot θ (WithLp.toLp 2 ![1, 0])

/-- Definitional unfolding of `unitTangent`. -/
theorem unitTangent_def (θ : ℝ) :
    unitTangent θ = planarRot θ (WithLp.toLp 2 ![1, 0]) := by rfl

@[simp, grind =]
theorem unitTangent_apply_zero (θ : ℝ) : unitTangent θ 0 = Real.cos θ := by
  simp [unitTangent_def]

@[simp, grind =]
theorem unitTangent_apply_one (θ : ℝ) : unitTangent θ 1 = Real.sin θ := by
  simp [unitTangent_def]

/-- Coordinate representation of `unitTangent θ`. -/
theorem unitTangent_eq_toLp (θ : ℝ) :
    unitTangent θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
  ext i; fin_cases i <;> simp

/-- The unit normal vector `(-sin θ, cos θ)` in `ℝ²` obtained by rotating `unitTangent θ`
counterclockwise by `π / 2` via `EuclideanGeometry.rot90`. -/
noncomputable def unitNormal (θ : ℝ) : ℝ² :=
  rot90 (unitTangent θ)

/-- Definitional unfolding of `unitNormal`. -/
theorem unitNormal_def (θ : ℝ) : unitNormal θ = rot90 (unitTangent θ) := by rfl

@[simp, grind =]
theorem unitNormal_apply_zero (θ : ℝ) : unitNormal θ 0 = -Real.sin θ := by
  simp [unitNormal_def]

@[simp, grind =]
theorem unitNormal_apply_one (θ : ℝ) : unitNormal θ 1 = Real.cos θ := by
  simp [unitNormal_def]

/-- Coordinate representation of `unitNormal θ`. -/
theorem unitNormal_eq_toLp (θ : ℝ) :
    unitNormal θ = WithLp.toLp 2 ![-Real.sin θ, Real.cos θ] := by
  ext i; fin_cases i <;> simp

@[simp]
theorem norm_unitTangent (θ : ℝ) : ‖unitTangent θ‖ = 1 := by
  rw [unitTangent_def, LinearIsometryEquiv.norm_map, norm_e0]

@[simp]
theorem unitTangent_ne_zero (θ : ℝ) : unitTangent θ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_unitTangent]; exact one_ne_zero)

@[simp]
theorem norm_unitNormal (θ : ℝ) : ‖unitNormal θ‖ = 1 := by
  rw [unitNormal_def, norm_rot90, norm_unitTangent]

@[simp]
theorem unitNormal_ne_zero (θ : ℝ) : unitNormal θ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_unitNormal]; exact one_ne_zero)

/-- Squared norm of `unitTangent θ` expressed as inner product equals `1`. -/
theorem inner_unitTangent_self (θ : ℝ) : ⟪unitTangent θ, unitTangent θ⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitTangent, one_pow]

/-- Squared norm of `unitNormal θ` expressed as inner product equals `1`. -/
theorem inner_unitNormal_self (θ : ℝ) : ⟪unitNormal θ, unitNormal θ⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitNormal, one_pow]

@[simp]
theorem inner_unitTangent_unitNormal (θ : ℝ) : ⟪unitTangent θ, unitNormal θ⟫_ℝ = 0 := by
  rw [unitNormal_def, inner_self_rot90]

@[simp]
theorem inner_unitNormal_unitTangent (θ : ℝ) : ⟪unitNormal θ, unitTangent θ⟫_ℝ = 0 := by
  rw [unitNormal_def, inner_rot90_self]

/-- Inner product of two unit tangents `unitTangent θ` and `unitTangent φ`. -/
theorem inner_unitTangent_unitTangent (θ φ : ℝ) :
    ⟪unitTangent θ, unitTangent φ⟫_ℝ = Real.cos (θ - φ) := by
  rw [fin2_inner_eq]; simp [Real.cos_sub]

@[simp]
theorem planarCross_unitTangent_unitNormal (θ : ℝ) :
    planarCross (unitTangent θ) (unitNormal θ) = 1 := by
  rw [unitNormal_def, planarCross_self_rot90, norm_unitTangent, one_pow]

@[simp]
theorem planarCross_unitNormal_unitTangent (θ : ℝ) :
    planarCross (unitNormal θ) (unitTangent θ) = -1 := by
  rw [planarCross_antisymm, planarCross_unitTangent_unitNormal]

/-- Planar cross product of two unit tangents `unitTangent θ` and `unitTangent φ`. -/
theorem planarCross_unitTangent_unitTangent (θ φ : ℝ) :
    planarCross (unitTangent θ) (unitTangent φ) = Real.sin (φ - θ) := by
  rw [planarCross_def]; simp [Real.sin_sub]; ring

/-- The unit normal at `θ` equals the unit tangent at `θ + π / 2`. -/
theorem unitNormal_eq_unitTangent_add_pi_div_two (θ : ℝ) :
    unitNormal θ = unitTangent (θ + π / 2) := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-- The unit normal at `θ + π / 2` equals `-unitTangent θ`. -/
theorem unitNormal_add_pi_div_two (θ : ℝ) :
    unitNormal (θ + π / 2) = -unitTangent θ := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-- Derivative of `unitTangent` with respect to the inclination angle `θ`. -/
theorem hasDerivAt_unitTangent (θ : ℝ) : HasDerivAt unitTangent (unitNormal θ) θ := by
  have hfun : unitTangent = fun s ↦ planarRot s (WithLp.toLp 2 ![1, 0]) :=
    funext unitTangent_def
  rw [hfun, unitNormal_def, unitTangent_def]
  exact hasDerivAt_planarRot_apply θ (WithLp.toLp 2 ![1, 0])

/-- Derivative of `unitNormal` with respect to the inclination angle `θ`. -/
theorem hasDerivAt_unitNormal (θ : ℝ) : HasDerivAt unitNormal (-unitTangent θ) θ := by
  have hcomp := rot90CLM.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_unitTangent θ)
  have hfun : (⇑rot90CLM ∘ unitTangent) = unitNormal := funext fun s ↦ by
    simp [Function.comp_apply, unitNormal_def]
  rw [hfun] at hcomp
  simpa only [rot90CLM_apply, unitNormal_def, rot90_rot90] using hcomp

/-- Smoothness of `unitTangent` to arbitrary regularity `n : ℕ∞ω`. -/
theorem contDiff_unitTangent {n : ℕ∞ω} : ContDiff ℝ n unitTangent := by
  have hfun : unitTangent = fun s ↦ WithLp.toLp 2 ![Real.cos s, Real.sin s] :=
    funext unitTangent_eq_toLp
  rw [hfun]
  refine contDiff_piLp' 2 fun i ↦ ?_
  fin_cases i
  · simpa using Real.contDiff_cos
  · simpa using Real.contDiff_sin

/-- Smoothness of `unitNormal` to arbitrary regularity `n : ℕ∞ω`. -/
theorem contDiff_unitNormal {n : ℕ∞ω} : ContDiff ℝ n unitNormal := by
  have hfun : unitNormal = fun s ↦ WithLp.toLp 2 ![-Real.sin s, Real.cos s] :=
    funext unitNormal_eq_toLp
  rw [hfun]
  refine contDiff_piLp' 2 fun i ↦ ?_
  fin_cases i
  · simpa using Real.contDiff_sin.neg
  · simpa using Real.contDiff_cos

/-- Expansion of any vector `v : ℝ²` in the moving orthonormal frame
`(unitTangent θ, unitNormal θ)`. -/
theorem eq_inner_unitTangent_add_unitNormal (θ : ℝ) (v : ℝ²) :
    v = ⟪v, unitTangent θ⟫_ℝ • unitTangent θ + ⟪v, unitNormal θ⟫_ℝ • unitNormal θ := by
  simpa only [unitNormal_def] using
    eq_inner_smul_add_rot90_of_norm_eq_one (norm_unitTangent θ) v

end MovingFrame

/-! ### Section 2: Planar Euclidean Symmetries -/

section Symmetries

@[simp]
theorem planarRot_unitTangent (β θ : ℝ) :
    planarRot β (unitTangent θ) = unitTangent (θ + β) := by
  rw [unitTangent_def, unitTangent_def, ← planarRot_add, add_comm]

@[simp]
theorem planarRot_unitNormal (β θ : ℝ) :
    planarRot β (unitNormal θ) = unitNormal (θ + β) := by
  rw [unitNormal_def, unitNormal_def, planarRot_rot90, planarRot_unitTangent]

/-- Orthogonal reflection `(x, y) ↦ (x, -y)` across the `x`-axis `ℝ ∙ (1, 0)` on `ℝ²`. -/
noncomputable def reflXIsometry : ℝ² ≃ₗᵢ[ℝ] ℝ² :=
  (Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), 0]}).reflection

/-- Definitional unfolding of `reflXIsometry`. -/
theorem reflXIsometry_def :
    reflXIsometry = (Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), 0]}).reflection := by rfl

private theorem reflXIsometry_apply (v : ℝ²) :
    reflXIsometry v = WithLp.toLp 2 ![v 0, -v 1] := by
  rw [reflXIsometry_def, Submodule.reflection_singleton_apply, norm_e0, fin2_inner_eq]
  ext i; fin_cases i <;> simp; ring

@[simp, grind =]
theorem reflXIsometry_apply_zero (v : ℝ²) : reflXIsometry v 0 = v 0 := by
  simp [reflXIsometry_apply]

@[simp, grind =]
theorem reflXIsometry_apply_one (v : ℝ²) : reflXIsometry v 1 = -v 1 := by
  simp [reflXIsometry_apply]

@[simp]
theorem reflXIsometry_symm : reflXIsometry.symm = reflXIsometry := by
  rw [reflXIsometry_def, Submodule.reflection_symm]

@[simp]
theorem reflXIsometry_reflXIsometry (v : ℝ²) : reflXIsometry (reflXIsometry v) = v := by
  rw [reflXIsometry_def, Submodule.reflection_reflection]

@[simp]
theorem reflXIsometry_unitTangent_apply (θ : ℝ) :
    reflXIsometry (unitTangent θ) = unitTangent (-θ) := by
  ext i; fin_cases i <;> simp

/-- Reflection across the `x`-axis maps `unitTangent (-θ)` to `unitTangent θ`. -/
theorem reflXIsometry_unitTangent (θ : ℝ) :
    reflXIsometry (unitTangent (-θ)) = unitTangent θ := by
  simp

@[simp]
theorem reflXIsometry_unitNormal_apply (θ : ℝ) :
    reflXIsometry (unitNormal θ) = -unitNormal (-θ) := by
  ext i; fin_cases i <;> simp

@[simp]
theorem planarCross_reflXIsometry (u v : ℝ²) :
    planarCross (reflXIsometry u) (reflXIsometry v) = -planarCross u v := by
  rw [planarCross_def, planarCross_def]; simp; ring

/-- Linear isometry of `ℝ²` corresponding to the inclination-angle symmetry `θ ↦ ±(θ - β)`:
for `sgn = 1`, counterclockwise rotation `planarRot β`; otherwise the orientation-reversing
isometry `-(planarRot β ∘ reflXIsometry)`. -/
noncomputable def similarityIsometry (sgn : ℤ) (β : ℝ) : ℝ² ≃ₗᵢ[ℝ] ℝ² :=
  if sgn = 1 then planarRot β
  else (reflXIsometry.trans (planarRot β)).trans (LinearIsometryEquiv.neg ℝ)

/-- Definitional unfolding of `similarityIsometry`. -/
theorem similarityIsometry_def (sgn : ℤ) (β : ℝ) :
    similarityIsometry sgn β =
      if sgn = 1 then planarRot β
      else (reflXIsometry.trans (planarRot β)).trans (LinearIsometryEquiv.neg ℝ) := by
  rfl

@[simp]
theorem similarityIsometry_one (β : ℝ) : similarityIsometry 1 β = planarRot β := by
  simp [similarityIsometry_def]

@[simp]
theorem similarityIsometry_neg_one (β : ℝ) :
    similarityIsometry (-1) β =
      (reflXIsometry.trans (planarRot β)).trans (LinearIsometryEquiv.neg ℝ) := by
  simp [similarityIsometry_def]

/-- Action of `similarityIsometry s β` on `unitTangent (s * u)` for `s ∈ {1, -1}`. -/
theorem similarityIsometry_unitTangent {s : ℤ} (hs : s = 1 ∨ s = -1) (β u : ℝ) :
    similarityIsometry s β (unitTangent ((s : ℝ) * u)) = (s : ℝ) • unitTangent (u + β) := by
  rcases hs with rfl | rfl <;> simp

/-- Action of `similarityIsometry s β` on `unitNormal (s * u)` for `s ∈ {1, -1}`. -/
theorem similarityIsometry_unitNormal {s : ℤ} (hs : s = 1 ∨ s = -1) (β u : ℝ) :
    similarityIsometry s β (unitNormal ((s : ℝ) * u)) = unitNormal (u + β) := by
  rcases hs with rfl | rfl <;> simp

private lemma linIso_eq_of_apply_unitTangent_unitNormal {U V : ℝ² ≃ₗᵢ[ℝ] ℝ²}
    (h0 : U (unitTangent 0) = V (unitTangent 0))
    (h1 : U (unitNormal 0) = V (unitNormal 0)) : U = V := by
  apply LinearIsometryEquiv.ext; intro v
  have hv : v = v 0 • unitTangent 0 + v 1 • unitNormal 0 := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [map_add, map_smul, h0, h1]

/-- Classification of linear isometries of `ℝ²` (`O(2)`): every linear isometry equivalence
`U : ℝ² ≃ₗᵢ[ℝ] ℝ²` equals `similarityIsometry sgn β` for some `sgn ∈ {1, -1}` and `β : ℝ`. -/
theorem exists_similarityIsometry_of_linearIsometryEquiv (U : ℝ² ≃ₗᵢ[ℝ] ℝ²) :
    ∃ (sgn : ℤ) (β : ℝ), (sgn = 1 ∨ sgn = -1) ∧ U = similarityIsometry sgn β := by
  set u₀ := U (unitTangent 0)
  set u₁ := U (unitNormal 0)
  have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀]
  have hu₁_norm : ‖u₁‖ = 1 := by simp [u₁]
  have hu_orth : ⟪u₀, u₁⟫_ℝ = 0 := by simp [u₀, u₁]
  have hu_orth' : ⟪u₁, u₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact hu_orth
  have hsq : u₀ 0 ^ 2 + u₀ 1 ^ 2 = 1 := by
    rw [← fin2_norm_sq_eq, hu₀_norm, one_pow]
  have hcos_bounds : -1 ≤ u₀ 0 ∧ u₀ 0 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (u₀ 1)]
  set φ := Real.arccos (u₀ 0)
  have hcos_φ : Real.cos φ = u₀ 0 := Real.cos_arccos hcos_bounds.1 hcos_bounds.2
  have hsin_sq : Real.sin φ ^ 2 = u₀ 1 ^ 2 := by
    rw [Real.sin_arccos, Real.sq_sqrt (by nlinarith)]
    linarith
  have hα : ∃ α : ℝ, u₀ = unitTangent α := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hpos | hneg
    · refine ⟨φ, ?_⟩
      ext i; fin_cases i <;> simp [hcos_φ, hpos]
    · refine ⟨-φ, ?_⟩
      ext i; fin_cases i <;> simp [hcos_φ, hneg]
  obtain ⟨α, hα⟩ := hα
  have hcross_sq : planarCross u₀ u₁ ^ 2 = 1 := by
    have hlag := planarCross_sq_add_inner_sq u₀ u₁
    rw [hu_orth, hu₀_norm, hu₁_norm] at hlag
    linarith
  have hu₁_decomp : u₁ = planarCross u₀ u₁ • unitNormal α := by
    have hd := eq_inner_smul_add_rot90_of_norm_eq_one hu₀_norm u₁
    rw [hu_orth', zero_smul, zero_add, real_inner_comm (rot90 u₀) u₁, ← planarCross_eq_inner_rot90,
      congrArg rot90 hα, ← unitNormal_def] at hd
    exact hd
  rcases sq_eq_one_iff.mp hcross_sq with hdet | hdet
  · refine ⟨1, α, Or.inl rfl, linIso_eq_of_apply_unitTangent_unitNormal ?_ ?_⟩
    · simp [u₀, hα]
    · have h1 := similarityIsometry_unitNormal (Or.inl rfl) α 0
      simp only [Int.cast_one, one_mul, zero_add] at h1
      change U (unitNormal 0) = similarityIsometry 1 α (unitNormal 0)
      rw [h1]
      change u₁ = unitNormal α
      rw [hu₁_decomp, hdet, one_smul]
  · refine ⟨-1, α + π, Or.inr rfl, linIso_eq_of_apply_unitTangent_unitNormal ?_ ?_⟩
    · have h0 := similarityIsometry_unitTangent (Or.inr rfl) (α + π) 0
      simp only [Int.cast_neg, Int.cast_one, mul_zero, zero_add, neg_smul, one_smul] at h0
      have hneg : -unitTangent (α + π) = unitTangent α := by
        ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]
      change U (unitTangent 0) = similarityIsometry (-1) (α + π) (unitTangent 0)
      rw [h0, hneg, ← hα]
    · have h1 := similarityIsometry_unitNormal (Or.inr rfl) (α + π) 0
      simp only [Int.cast_neg, Int.cast_one, mul_zero, zero_add] at h1
      have hneg : unitNormal (α + π) = -unitNormal α := by
        ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]
      change U (unitNormal 0) = similarityIsometry (-1) (α + π) (unitNormal 0)
      rw [h1, hneg]
      change u₁ = -unitNormal α
      rw [hu₁_decomp, hdet, neg_one_smul]

end Symmetries

/-! ### Section 3: Inclination Parametrization, Reconstruction, and Frenet–Serret Equations -/

section InclinationParam

/-- A plane curve `r : ℝ → ℝ²` is parametrized by its angle of inclination with signed radius of
curvature `R : ℝ → ℝ` on a set `S : Set ℝ` if `HasDerivWithinAt r (R θ • unitTangent θ) S θ`
for every `θ ∈ S`. -/
def IsInclinationParamOn (S : Set ℝ) (r : ℝ → ℝ²) (R : ℝ → ℝ) : Prop :=
  ∀ θ ∈ S, HasDerivWithinAt r (R θ • unitTangent θ) S θ

/-- Definitional unfolding of `IsInclinationParamOn`. -/
theorem isInclinationParamOn_def (S : Set ℝ) (r : ℝ → ℝ²) (R : ℝ → ℝ) :
    IsInclinationParamOn S r R = ∀ θ ∈ S, HasDerivWithinAt r (R θ • unitTangent θ) S θ := by
  rfl

/-- Equivalence unfolding of `IsInclinationParamOn`. -/
@[simp, grind =]
theorem isInclinationParamOn_iff {S : Set ℝ} {r : ℝ → ℝ²} {R : ℝ → ℝ} :
    IsInclinationParamOn S r R ↔ ∀ θ ∈ S, HasDerivWithinAt r (R θ • unitTangent θ) S θ := by
  rfl

/-- A plane curve `r : ℝ → ℝ²` is globally parametrized by its angle of inclination with signed
radius of curvature `R : ℝ → ℝ` if `HasDerivAt r (R θ • unitTangent θ) θ` for every `θ : ℝ`. -/
def IsInclinationParam (r : ℝ → ℝ²) (R : ℝ → ℝ) : Prop :=
  ∀ θ, HasDerivAt r (R θ • unitTangent θ) θ

/-- Definitional unfolding of `IsInclinationParam`. -/
theorem isInclinationParam_def (r : ℝ → ℝ²) (R : ℝ → ℝ) :
    IsInclinationParam r R = ∀ θ, HasDerivAt r (R θ • unitTangent θ) θ := by
  rfl

/-- Equivalence unfolding of `IsInclinationParam`. -/
@[simp, grind =]
theorem isInclinationParam_iff {r : ℝ → ℝ²} {R : ℝ → ℝ} :
    IsInclinationParam r R ↔ ∀ θ, HasDerivAt r (R θ • unitTangent θ) θ := by
  rfl

/-- Restricting a global inclination parametrization to any set `S : Set ℝ`. -/
theorem IsInclinationParam.on {r : ℝ → ℝ²} {R : ℝ → ℝ} (hr : IsInclinationParam r R)
    (S : Set ℝ) : IsInclinationParamOn S r R :=
  fun θ _ ↦ (hr θ).hasDerivWithinAt

/-- Monotonicity of `IsInclinationParamOn` under set inclusion. -/
theorem IsInclinationParamOn.mono {S T : Set ℝ} {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr : IsInclinationParamOn T r R) (hST : S ⊆ T) : IsInclinationParamOn S r R :=
  fun θ hθ ↦ (hr θ (hST hθ)).mono hST

/-- On an open set `S`, `IsInclinationParamOn` yields a genuine unrestricted derivative at each
point of `S`. -/
theorem IsInclinationParamOn.of_open {S : Set ℝ} {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hS : IsOpen S) (hr : IsInclinationParamOn S r R) {θ : ℝ} (hθ : θ ∈ S) :
    HasDerivAt r (R θ • unitTangent θ) θ :=
  (hr θ hθ).hasDerivAt (hS.mem_nhds hθ)

/-- Equivalence between global `IsInclinationParam` and `IsInclinationParamOn Set.univ`. -/
theorem isInclinationParamOn_univ_iff {r : ℝ → ℝ²} {R : ℝ → ℝ} :
    IsInclinationParamOn Set.univ r R ↔ IsInclinationParam r R := by
  simp [hasDerivWithinAt_univ]

/-- Transport of an inclination parametrization under `similarityIsometry s β` with `s ∈ {1, -1}`
and shifted/reflected angle `θ₁ ↦ s * (θ₁ - β)`. -/
theorem isInclinationParam_similarityIsometry {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr : IsInclinationParam r R) {s : ℤ} (hs : s = 1 ∨ s = -1) (β : ℝ) :
    IsInclinationParam (fun θ₁ ↦ similarityIsometry s β (r ((s : ℝ) * (θ₁ - β))))
      (fun θ₁ ↦ R ((s : ℝ) * (θ₁ - β))) := by
  intro θ₁
  have harg : HasDerivAt (fun t ↦ (s : ℝ) * (t - β)) (s : ℝ) θ₁ := by
    simpa using ((hasDerivAt_id θ₁).sub_const β).const_mul (s : ℝ)
  have hcomp : HasDerivAt (fun t ↦ r ((s : ℝ) * (t - β)))
      ((s : ℝ) • (R ((s : ℝ) * (θ₁ - β)) • unitTangent ((s : ℝ) * (θ₁ - β)))) θ₁ :=
    (hr ((s : ℝ) * (θ₁ - β))).scomp θ₁ harg
  have hiso :
      HasDerivAt (fun θ₁ ↦ similarityIsometry s β (r ((s : ℝ) * (θ₁ - β))))
        (similarityIsometry s β
          ((s : ℝ) • (R ((s : ℝ) * (θ₁ - β)) • unitTangent ((s : ℝ) * (θ₁ - β))))) θ₁ := by
    simpa [Function.comp_def] using
      (similarityIsometry s β).toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt θ₁ hcomp
  convert hiso using 1
  have hss : (s : ℝ) * (s : ℝ) = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [map_smul, map_smul, similarityIsometry_unitTangent hs β (θ₁ - β), smul_smul, smul_smul,
    sub_add_cancel]
  dsimp only
  congr 1
  rw [mul_right_comm, hss, one_mul]

/-- Transport of an inclination parametrization under counterclockwise rotation `planarRot β`. -/
theorem isInclinationParam_planarRot {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr : IsInclinationParam r R) (β : ℝ) :
    IsInclinationParam (fun θ₁ ↦ planarRot β (r (θ₁ - β))) (fun θ₁ ↦ R (θ₁ - β)) := by
  simpa only [similarityIsometry_one, Int.cast_one, one_mul] using
    isInclinationParam_similarityIsometry hr (Or.inl rfl) β

/-- Alias of `isInclinationParam_planarRot`. -/
theorem isInclinationParam_rotIsometry {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr : IsInclinationParam r R) (β : ℝ) :
    IsInclinationParam (fun θ₁ ↦ planarRot β (r (θ₁ - β))) (fun θ₁ ↦ R (θ₁ - β)) :=
  isInclinationParam_planarRot hr β

/-- Signed arc-length parameter `s(θ) = ∫ u in θ₀..θ, R u` recovered from a signed radius of
curvature function `R`. -/
noncomputable def signedArcLength (R : ℝ → ℝ) (θ₀ θ : ℝ) : ℝ :=
  ∫ u in θ₀..θ, R u

/-- Definitional unfolding of `signedArcLength`. -/
theorem signedArcLength_def (R : ℝ → ℝ) (θ₀ θ : ℝ) :
    signedArcLength R θ₀ θ = ∫ u in θ₀..θ, R u := by rfl

@[simp]
theorem signedArcLength_self (R : ℝ → ℝ) (θ₀ : ℝ) : signedArcLength R θ₀ θ₀ = 0 := by
  simp [signedArcLength_def]

/-- Symmetry of `signedArcLength` under reversing endpoints. -/
theorem signedArcLength_symm (R : ℝ → ℝ) (θ₀ θ : ℝ) :
    signedArcLength R θ θ₀ = -signedArcLength R θ₀ θ := by
  rw [signedArcLength_def, signedArcLength_def, intervalIntegral.integral_symm]

/-- Additivity of `signedArcLength` across adjacent intervals. -/
theorem signedArcLength_add {R : ℝ → ℝ} {θ₀ θ₁ θ₂ : ℝ}
    (h₁ : IntervalIntegrable R MeasureTheory.volume θ₀ θ₁)
    (h₂ : IntervalIntegrable R MeasureTheory.volume θ₁ θ₂) :
    signedArcLength R θ₀ θ₁ + signedArcLength R θ₁ θ₂ = signedArcLength R θ₀ θ₂ :=
  intervalIntegral.integral_add_adjacent_intervals h₁ h₂

/-- Derivative of `signedArcLength R θ₀` at `θ` under local integrability and continuity at `θ`. -/
theorem hasDerivAt_signedArcLength_of_continuousAt {R : ℝ → ℝ} {θ₀ θ : ℝ}
    (hint : IntervalIntegrable R MeasureTheory.volume θ₀ θ)
    (hmeas : StronglyMeasurableAtFilter R (𝓝 θ) MeasureTheory.volume)
    (hcont : ContinuousAt R θ) :
    HasDerivAt (signedArcLength R θ₀) (R θ) θ :=
  intervalIntegral.integral_hasDerivAt_right hint hmeas hcont

/-- Strict derivative of `signedArcLength R θ₀` at `θ` under local integrability and continuity
at `θ`. -/
theorem hasStrictDerivAt_signedArcLength_of_continuousAt {R : ℝ → ℝ} {θ₀ θ : ℝ}
    (hint : IntervalIntegrable R MeasureTheory.volume θ₀ θ)
    (hmeas : StronglyMeasurableAtFilter R (𝓝 θ) MeasureTheory.volume)
    (hcont : ContinuousAt R θ) :
    HasStrictDerivAt (signedArcLength R θ₀) (R θ) θ :=
  intervalIntegral.integral_hasStrictDerivAt_right hint hmeas hcont

/-- Global derivative `ds/dθ = R(θ)` for a continuous radius of curvature `R`. -/
theorem hasDerivAt_signedArcLength {R : ℝ → ℝ} (hR : Continuous R) (θ₀ θ : ℝ) :
    HasDerivAt (signedArcLength R θ₀) (R θ) θ :=
  hasDerivAt_signedArcLength_of_continuousAt (hR.intervalIntegrable θ₀ θ)
    hR.aestronglyMeasurable.stronglyMeasurableAtFilter hR.continuousAt

/-- Global strict derivative `ds/dθ = R(θ)` for a continuous radius of curvature `R`. -/
theorem hasStrictDerivAt_signedArcLength {R : ℝ → ℝ} (hR : Continuous R) (θ₀ θ : ℝ) :
    HasStrictDerivAt (signedArcLength R θ₀) (R θ) θ :=
  hasStrictDerivAt_signedArcLength_of_continuousAt (hR.intervalIntegrable θ₀ θ)
    hR.aestronglyMeasurable.stronglyMeasurableAtFilter hR.continuousAt

/-- Derivative `ds/dθ = R(θ)` on an open interval `Ioo a b` when `R` is continuous on `Ioo a b`
and `θ₀, θ ∈ Ioo a b`. -/
theorem hasDerivAt_signedArcLength_on_Ioo {R : ℝ → ℝ} {a b θ₀ θ : ℝ}
    (hR : ContinuousOn R (Set.Ioo a b)) (hθ₀ : θ₀ ∈ Set.Ioo a b) (hθ : θ ∈ Set.Ioo a b) :
    HasDerivAt (signedArcLength R θ₀) (R θ) θ := by
  have hsub : Set.uIcc θ₀ θ ⊆ Set.Ioo a b := Set.ordConnected_Ioo.uIcc_subset hθ₀ hθ
  have hint : IntervalIntegrable R MeasureTheory.volume θ₀ θ :=
    (hR.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter R (𝓝 θ) MeasureTheory.volume :=
    ⟨Set.Ioo a b, isOpen_Ioo.mem_nhds hθ, hR.aestronglyMeasurable measurableSet_Ioo⟩
  exact hasDerivAt_signedArcLength_of_continuousAt hint hmeas
    (hR.continuousAt (isOpen_Ioo.mem_nhds hθ))

/-- Strict derivative `ds/dθ = R(θ)` on an open interval `Ioo a b` when `R` is continuous on
`Ioo a b` and `θ₀, θ ∈ Ioo a b`. -/
theorem hasStrictDerivAt_signedArcLength_on_Ioo {R : ℝ → ℝ} {a b θ₀ θ : ℝ}
    (hR : ContinuousOn R (Set.Ioo a b)) (hθ₀ : θ₀ ∈ Set.Ioo a b) (hθ : θ ∈ Set.Ioo a b) :
    HasStrictDerivAt (signedArcLength R θ₀) (R θ) θ := by
  have hsub : Set.uIcc θ₀ θ ⊆ Set.Ioo a b := Set.ordConnected_Ioo.uIcc_subset hθ₀ hθ
  have hint : IntervalIntegrable R MeasureTheory.volume θ₀ θ :=
    (hR.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter R (𝓝 θ) MeasureTheory.volume :=
    ⟨Set.Ioo a b, isOpen_Ioo.mem_nhds hθ, hR.aestronglyMeasurable measurableSet_Ioo⟩
  exact hasStrictDerivAt_signedArcLength_of_continuousAt hint hmeas
    (hR.continuousAt (isOpen_Ioo.mem_nhds hθ))

/-- Plane curve reconstructed from a signed radius of curvature function `R`, initial angle `θ₀`,
and initial position `r₀` via `r(θ) = r₀ + (∫ θ₀..θ R(u) cos u du, ∫ θ₀..θ R(u) sin u du)`. -/
noncomputable def reconstructCurve (R : ℝ → ℝ) (θ₀ : ℝ) (r₀ : ℝ²) (θ : ℝ) : ℝ² :=
  r₀ + WithLp.toLp 2 ![∫ u in θ₀..θ, R u * Real.cos u, ∫ u in θ₀..θ, R u * Real.sin u]

/-- Definitional unfolding of `reconstructCurve`. -/
theorem reconstructCurve_def (R : ℝ → ℝ) (θ₀ : ℝ) (r₀ : ℝ²) (θ : ℝ) :
    reconstructCurve R θ₀ r₀ θ =
      r₀ + WithLp.toLp 2 ![∫ u in θ₀..θ, R u * Real.cos u, ∫ u in θ₀..θ, R u * Real.sin u] := by
  rfl

@[simp]
theorem reconstructCurve_self (R : ℝ → ℝ) (θ₀ : ℝ) (r₀ : ℝ²) :
    reconstructCurve R θ₀ r₀ θ₀ = r₀ := by
  rw [reconstructCurve_def]
  ext i; fin_cases i <;> simp

@[simp, grind =]
theorem reconstructCurve_apply_zero (R : ℝ → ℝ) (θ₀ : ℝ) (r₀ : ℝ²) (θ : ℝ) :
    reconstructCurve R θ₀ r₀ θ 0 = r₀ 0 + ∫ u in θ₀..θ, R u * Real.cos u := by
  simp [reconstructCurve_def]

@[simp, grind =]
theorem reconstructCurve_apply_one (R : ℝ → ℝ) (θ₀ : ℝ) (r₀ : ℝ²) (θ : ℝ) :
    reconstructCurve R θ₀ r₀ θ 1 = r₀ 1 + ∫ u in θ₀..θ, R u * Real.sin u := by
  simp [reconstructCurve_def]

/-- Pointwise derivative of `reconstructCurve R θ₀ r₀` under integrability and continuity of `R`
at `θ`. -/
theorem hasDerivAt_reconstructCurve_of_continuousAt {R : ℝ → ℝ} {θ₀ θ : ℝ} (r₀ : ℝ²)
    (hint₀ : IntervalIntegrable (fun u ↦ R u * Real.cos u) MeasureTheory.volume θ₀ θ)
    (hint₁ : IntervalIntegrable (fun u ↦ R u * Real.sin u) MeasureTheory.volume θ₀ θ)
    (hmeas₀ : StronglyMeasurableAtFilter (fun u ↦ R u * Real.cos u) (𝓝 θ) MeasureTheory.volume)
    (hmeas₁ : StronglyMeasurableAtFilter (fun u ↦ R u * Real.sin u) (𝓝 θ) MeasureTheory.volume)
    (hcont : ContinuousAt R θ) :
    HasDerivAt (reconstructCurve R θ₀ r₀) (R θ • unitTangent θ) θ := by
  have hd₀ : HasDerivAt (fun t ↦ ∫ u in θ₀..t, R u * Real.cos u) (R θ * Real.cos θ) θ :=
    intervalIntegral.integral_hasDerivAt_right hint₀ hmeas₀
      (hcont.mul Real.continuous_cos.continuousAt)
  have hd₁ : HasDerivAt (fun t ↦ ∫ u in θ₀..t, R u * Real.sin u) (R θ * Real.sin θ) θ :=
    intervalIntegral.integral_hasDerivAt_right hint₁ hmeas₁
      (hcont.mul Real.continuous_sin.continuousAt)
  have hfun : reconstructCurve R θ₀ r₀ = fun t ↦
      r₀ + WithLp.toLp 2 ![∫ u in θ₀..t, R u * Real.cos u, ∫ u in θ₀..t, R u * Real.sin u] :=
    funext (reconstructCurve_def R θ₀ r₀)
  rw [hfun]
  convert (hasDerivAt_toLp_fin2 hd₀ hd₁).const_add r₀ using 1
  ext i; fin_cases i <;> simp

/-- For a continuous `R : ℝ → ℝ`, `reconstructCurve R θ₀ r₀` is globally parametrized by
inclination with radius of curvature `R`. -/
theorem isInclinationParam_reconstructCurve {R : ℝ → ℝ} (hR : Continuous R) (θ₀ : ℝ)
    (r₀ : ℝ²) : IsInclinationParam (reconstructCurve R θ₀ r₀) R := by
  intro θ
  have hc₀ : Continuous (fun u ↦ R u * Real.cos u) := hR.mul Real.continuous_cos
  have hc₁ : Continuous (fun u ↦ R u * Real.sin u) := hR.mul Real.continuous_sin
  exact hasDerivAt_reconstructCurve_of_continuousAt r₀ (hc₀.intervalIntegrable θ₀ θ)
    (hc₁.intervalIntegrable θ₀ θ) hc₀.aestronglyMeasurable.stronglyMeasurableAtFilter
    hc₁.aestronglyMeasurable.stronglyMeasurableAtFilter hR.continuousAt

/-- On an open interval `Ioo a b`, if `R` is continuous on `Ioo a b` and `θ₀ ∈ Ioo a b`, then
`reconstructCurve R θ₀ r₀` is parametrized by inclination on `Ioo a b` with radius of curvature
`R`. -/
theorem isInclinationParamOn_reconstructCurve {R : ℝ → ℝ} {a b θ₀ : ℝ}
    (hR : ContinuousOn R (Set.Ioo a b)) (hθ₀ : θ₀ ∈ Set.Ioo a b) (r₀ : ℝ²) :
    IsInclinationParamOn (Set.Ioo a b) (reconstructCurve R θ₀ r₀) R := by
  intro θ hθ
  have hsub : Set.uIcc θ₀ θ ⊆ Set.Ioo a b := Set.ordConnected_Ioo.uIcc_subset hθ₀ hθ
  have hc₀ : ContinuousOn (fun u ↦ R u * Real.cos u) (Set.Ioo a b) :=
    hR.mul Real.continuous_cos.continuousOn
  have hc₁ : ContinuousOn (fun u ↦ R u * Real.sin u) (Set.Ioo a b) :=
    hR.mul Real.continuous_sin.continuousOn
  have hnhds : Set.Ioo a b ∈ 𝓝 θ := isOpen_Ioo.mem_nhds hθ
  exact (hasDerivAt_reconstructCurve_of_continuousAt r₀ (hc₀.mono hsub).intervalIntegrable
    (hc₁.mono hsub).intervalIntegrable
    ⟨Set.Ioo a b, hnhds, hc₀.aestronglyMeasurable measurableSet_Ioo⟩
    ⟨Set.Ioo a b, hnhds, hc₁.aestronglyMeasurable measurableSet_Ioo⟩
    (hR.continuousAt hnhds)).hasDerivWithinAt

/-- Uniqueness of reconstruction: a global inclination parametrization with continuous `R` equals
`reconstructCurve R θ₀ (r θ₀)`. -/
theorem eq_reconstructCurve_of_isInclinationParam {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr : IsInclinationParam r R) (hR : Continuous R) (θ₀ θ : ℝ) :
    r θ = reconstructCurve R θ₀ (r θ₀) θ := by
  have hrec := isInclinationParam_reconstructCurve hR θ₀ (r θ₀)
  have hdiff : Differentiable ℝ (fun t ↦ r t - reconstructCurve R θ₀ (r θ₀) t) :=
    fun t ↦ ((hr t).sub (hrec t)).differentiableAt
  have hzero : ∀ t, deriv (fun u ↦ r u - reconstructCurve R θ₀ (r θ₀) u) t = 0 := fun t ↦ by
    change deriv (r - reconstructCurve R θ₀ (r θ₀)) t = 0
    rw [((hr t).sub (hrec t)).deriv, sub_self]
  have hconst := is_const_of_deriv_eq_zero hdiff hzero θ θ₀
  simp only [reconstructCurve_self, sub_self] at hconst
  exact sub_eq_zero.mp hconst

/-- Local uniqueness of reconstruction on an open interval `Ioo a b` for `ContinuousOn R (Ioo a b)`
and `θ₀, θ ∈ Ioo a b`. -/
theorem eq_reconstructCurve_of_isInclinationParamOn {r : ℝ → ℝ²} {R : ℝ → ℝ} {a b θ₀ θ : ℝ}
    (hr : IsInclinationParamOn (Set.Ioo a b) r R) (hR : ContinuousOn R (Set.Ioo a b))
    (hθ₀ : θ₀ ∈ Set.Ioo a b) (hθ : θ ∈ Set.Ioo a b) :
    r θ = reconstructCurve R θ₀ (r θ₀) θ := by
  have hrec := isInclinationParamOn_reconstructCurve hR hθ₀ (r θ₀)
  have hdr : DifferentiableOn ℝ r (Set.Ioo a b) :=
    fun t ht ↦ (hr t ht).differentiableWithinAt
  have hdrec : DifferentiableOn ℝ (reconstructCurve R θ₀ (r θ₀)) (Set.Ioo a b) :=
    fun t ht ↦ (hrec t ht).differentiableWithinAt
  have hdeq : (Set.Ioo a b).EqOn (deriv r) (deriv (reconstructCurve R θ₀ (r θ₀))) :=
    fun t ht ↦ by
      have h1 := (hr.of_open isOpen_Ioo ht).deriv
      have h2 := (hrec.of_open isOpen_Ioo ht).deriv
      rw [h1, h2]
  exact IsOpen.eqOn_of_deriv_eq isOpen_Ioo isPreconnected_Ioo hdr hdrec hdeq hθ₀
    (reconstructCurve_self R θ₀ (r θ₀)).symm hθ

/-- Frenet–Serret moving-frame equations along natural parameter `s` at `θ` given a continuous
local right-inverse `θOfS` of `s` around `s θ`. -/
theorem frenet_serret_of_local_inverse {r r_s T_s N_s : ℝ → ℝ²} {R s θOfS : ℝ → ℝ} {θ : ℝ}
    (hs : HasDerivAt s (R θ) θ) (hR : R θ ≠ 0)
    (hr : HasDerivAt r (R θ • unitTangent θ) θ)
    (hθOfS_at : θOfS (s θ) = θ) (hθOfS_cont : ContinuousAt θOfS (s θ))
    (hinv : ∀ᶠ σ in 𝓝 (s θ), s (θOfS σ) = σ)
    (hr_s : ∀ᶠ u in 𝓝 θ, r_s (s u) = r u)
    (hT_s : ∀ᶠ u in 𝓝 θ, T_s (s u) = unitTangent u)
    (hN_s : ∀ᶠ u in 𝓝 θ, N_s (s u) = unitNormal u) :
    HasDerivAt r_s (T_s (s θ)) (s θ) ∧
      HasDerivAt T_s ((R θ)⁻¹ • N_s (s θ)) (s θ) ∧
      HasDerivAt N_s (-((R θ)⁻¹ • T_s (s θ))) (s θ) := by
  have hs' : HasDerivAt s (R θ) (θOfS (s θ)) := by rwa [hθOfS_at]
  have hθOfS_deriv : HasDerivAt θOfS (R θ)⁻¹ (s θ) :=
    hs'.of_local_left_inverse hθOfS_cont hR hinv
  have hTθ : T_s (s θ) = unitTangent θ := hT_s.self_of_nhds
  have hNθ : N_s (s θ) = unitNormal θ := hN_s.self_of_nhds
  have htend : Tendsto θOfS (𝓝 (s θ)) (𝓝 θ) := by
    have ht := hθOfS_cont.tendsto
    rwa [hθOfS_at] at ht
  have hr_eq : r_s =ᶠ[𝓝 (s θ)] (r ∘ θOfS) := by
    filter_upwards [hinv, htend.eventually hr_s] with σ hσ1 hσ2
    simpa [Function.comp_apply, hσ1] using hσ2
  have hT_eq : T_s =ᶠ[𝓝 (s θ)] (unitTangent ∘ θOfS) := by
    filter_upwards [hinv, htend.eventually hT_s] with σ hσ1 hσ2
    simpa [Function.comp_apply, hσ1] using hσ2
  have hN_eq : N_s =ᶠ[𝓝 (s θ)] (unitNormal ∘ θOfS) := by
    filter_upwards [hinv, htend.eventually hN_s] with σ hσ1 hσ2
    simpa [Function.comp_apply, hσ1] using hσ2
  refine ⟨?_, ?_, ?_⟩
  · have hcomp := (hr.scomp_of_eq (s θ) hθOfS_deriv hθOfS_at.symm).congr_of_eventuallyEq hr_eq
    rwa [smul_smul, inv_mul_cancel₀ hR, one_smul, ← hTθ] at hcomp
  · have hcomp :=
      ((hasDerivAt_unitTangent θ).scomp_of_eq (s θ) hθOfS_deriv hθOfS_at.symm).congr_of_eventuallyEq
        hT_eq
    rwa [← hNθ] at hcomp
  · have hcomp :=
      ((hasDerivAt_unitNormal θ).scomp_of_eq (s θ) hθOfS_deriv hθOfS_at.symm).congr_of_eventuallyEq
        hN_eq
    simpa only [smul_neg, ← hTθ] using hcomp

/-- Frenet–Serret moving-frame equations along natural parameter `s` when `s` has nonzero strict
derivative `R θ` at `θ`. -/
theorem frenet_serret_equations {r r_s T_s N_s : ℝ → ℝ²} {R s : ℝ → ℝ} {θ : ℝ}
    (hs : HasStrictDerivAt s (R θ) θ) (hR : R θ ≠ 0)
    (hr : HasDerivAt r (R θ • unitTangent θ) θ)
    (hr_s : ∀ᶠ u in 𝓝 θ, r_s (s u) = r u)
    (hT_s : ∀ᶠ u in 𝓝 θ, T_s (s u) = unitTangent u)
    (hN_s : ∀ᶠ u in 𝓝 θ, N_s (s u) = unitNormal u) :
    HasDerivAt r_s (T_s (s θ)) (s θ) ∧
      HasDerivAt T_s ((R θ)⁻¹ • N_s (s θ)) (s θ) ∧
      HasDerivAt N_s (-((R θ)⁻¹ • T_s (s θ))) (s θ) :=
  frenet_serret_of_local_inverse hs.hasDerivAt hR hr
    (hs.hasStrictFDerivAt_equiv hR).localInverse_apply_image
    (hs.hasStrictFDerivAt_equiv hR).localInverse_continuousAt
    (hs.eventually_right_inverse hR) hr_s hT_s hN_s

/-- Frenet–Serret moving-frame equations along the signed arc-length `s = signedArcLength R θ₀`
for a continuous curvature radius `R` with `R θ ≠ 0`. -/
theorem frenet_serret_equations_of_signedArcLength {r r_s T_s N_s : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr : IsInclinationParam r R) (hR_cont : Continuous R) (θ₀ : ℝ) {θ : ℝ} (hR : R θ ≠ 0)
    (hr_s : ∀ᶠ u in 𝓝 θ, r_s (signedArcLength R θ₀ u) = r u)
    (hT_s : ∀ᶠ u in 𝓝 θ, T_s (signedArcLength R θ₀ u) = unitTangent u)
    (hN_s : ∀ᶠ u in 𝓝 θ, N_s (signedArcLength R θ₀ u) = unitNormal u) :
    HasDerivAt r_s (T_s (signedArcLength R θ₀ θ)) (signedArcLength R θ₀ θ) ∧
      HasDerivAt T_s ((R θ)⁻¹ • N_s (signedArcLength R θ₀ θ)) (signedArcLength R θ₀ θ) ∧
      HasDerivAt N_s (-((R θ)⁻¹ • T_s (signedArcLength R θ₀ θ))) (signedArcLength R θ₀ θ) :=
  frenet_serret_equations (hasStrictDerivAt_signedArcLength hR_cont θ₀ θ) hR (hr θ)
    hr_s hT_s hN_s

/-- Canonical local arc-length inverse `θOfS` of `signedArcLength R θ₀` at `θ` where `R θ ≠ 0`,
together with the Frenet–Serret moving-frame equations for `r ∘ θOfS`, `unitTangent ∘ θOfS`,
and `unitNormal ∘ θOfS`. -/
theorem frenet_serret_of_signedArcLength_localInverse {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr : IsInclinationParam r R) (hR_cont : Continuous R) (θ₀ : ℝ) {θ : ℝ} (hR : R θ ≠ 0) :
    let θOfS :=
      HasStrictFDerivAt.localInverse _ _ _
        (HasStrictDerivAt.hasStrictFDerivAt_equiv
          (hasStrictDerivAt_signedArcLength hR_cont θ₀ θ) hR)
    let s₀ := signedArcLength R θ₀ θ
    θOfS s₀ = θ ∧
      HasDerivAt (r ∘ θOfS) (unitTangent θ) s₀ ∧
      HasDerivAt (unitTangent ∘ θOfS) ((R θ)⁻¹ • unitNormal θ) s₀ ∧
      HasDerivAt (unitNormal ∘ θOfS) (-((R θ)⁻¹ • unitTangent θ)) s₀ := by
  dsimp only
  have hs : HasStrictDerivAt (signedArcLength R θ₀) (R θ) θ :=
    hasStrictDerivAt_signedArcLength hR_cont θ₀ θ
  set θOfS := (hs.hasStrictFDerivAt_equiv hR).localInverse
  set s₀ := signedArcLength R θ₀ θ
  have hθOfS_at : θOfS s₀ = θ := (hs.hasStrictFDerivAt_equiv hR).localInverse_apply_image
  have hleft : ∀ᶠ u in 𝓝 θ, θOfS (signedArcLength R θ₀ u) = u := hs.eventually_left_inverse hR
  obtain ⟨hfr, hfT, hfN⟩ := frenet_serret_equations
    (r_s := r ∘ θOfS) (T_s := unitTangent ∘ θOfS) (N_s := unitNormal ∘ θOfS) hs hR (hr θ)
    (hleft.mono fun u hu ↦ by rw [Function.comp_apply, hu])
    (hleft.mono fun u hu ↦ by rw [Function.comp_apply, hu])
    (hleft.mono fun u hu ↦ by rw [Function.comp_apply, hu])
  refine ⟨hθOfS_at, ?_, ?_, ?_⟩
  · have hfr' : HasDerivAt (r ∘ θOfS) (unitTangent (θOfS s₀)) s₀ := hfr
    rwa [hθOfS_at] at hfr'
  · have hfT' : HasDerivAt (unitTangent ∘ θOfS) ((R θ)⁻¹ • unitNormal (θOfS s₀)) s₀ := hfT
    rwa [hθOfS_at] at hfT'
  · have hfN' : HasDerivAt (unitNormal ∘ θOfS) (-((R θ)⁻¹ • unitTangent (θOfS s₀))) s₀ := hfN
    rwa [hθOfS_at] at hfN'

end InclinationParam

end Papers.arxiv_2206_09510
