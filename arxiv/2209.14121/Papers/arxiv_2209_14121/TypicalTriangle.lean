module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Heerten, Julia Krecklenberg, Christoph
   Thäle, "The proportion of triangles in a class of anisotropic Poisson line tessellations",
   arXiv:2209.14121v1, https://arxiv.org/abs/2209.14121v1, DOI: https://doi.org/10.1017/jpr.2023.45.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14121.LineProcess

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Stochastic Construction of the Typical Triangle

This module formalizes the geometric parameterization and stochastic construction of the typical
triangle `Δ` of a stationary Poisson line tessellation (`\label{sec:samplingtriangles}` §2.2),
including the edge lengths `z₂, z₃` determined by `(ϕ₀, ϕ₁, z₁, ϕ₂)`, closure of the triangle for
general `ϕ₀`, the lower angle bound `a(z₁)`, the intersection cell `Δ ∩ ⋂_{L ∈ X''} L⁺`, the
typical-triangle two-side void probability, `periodicDirectionalMeasure` with its
conditional-density normalization, the exponential `z₁` integration, the unified scale-invariant
triangle probability `triangleProb`, and the vanishing of `triangleProb` for two-direction measures.

## Main declarations

* `Papers.«arxiv-2209.14121».sideLength₂`, `Papers.«arxiv-2209.14121».sideLength₃`,
  `Papers.«arxiv-2209.14121».edgeAngle₃`: side lengths `z₂ = -z₁ sin(ϕ₁) / sin(ϕ₂)` and
  `z₃ = z₁ cos(ϕ₁) - z₁ (sin(ϕ₁) / sin(ϕ₂)) cos(ϕ₂)` and third angle `ϕ₃ = ϕ₀ - π`.
* `Papers.«arxiv-2209.14121».typicalTriangleVertex₂`,
  `Papers.«arxiv-2209.14121».typicalTriangleVertex₃`,
  `Papers.«arxiv-2209.14121».typicalTriangleClosure`,
  `Papers.«arxiv-2209.14121».typicalTriangleClosure_general`: vertices `v₁ = 0`, `v₂`, `v₃` of `Δ`
  and exact polygon closure for `ϕ₀ = 0` and general `ϕ₀`.
* `Papers.«arxiv-2209.14121».lowerAngleBound`,
  `Papers.«arxiv-2209.14121».lowerAngleBound_eq_sub_pi`: lower integration bound
  `a(z₁) = arctan(y₁ / x₁) - π = ϕ₁ - π`.
* `Papers.«arxiv-2209.14121».typicalCellFromTriangle`,
  `Papers.«arxiv-2209.14121».mem_originHalfPlane_of_not_mem_segmentHittingLines`,
  `Papers.«arxiv-2209.14121».typicalCellFromTriangle_eq_self`,
  `Papers.«arxiv-2209.14121».measureReal_zero_typicalTriangleVoid`: the typical cell
  `Δ ∩ ⋂_{L ∈ X''} originHalfPlane L`, reduction to `Δ` when no lines of `X''` hit sides `2` and
  `3`, and its Poisson void probability.
* `Papers.«arxiv-2209.14121».periodicDirectionalMeasure`,
  `Papers.«arxiv-2209.14121».setIntegral_periodicDirectionalMeasure_abs_sin`: periodic extension of
  `G` to `[-π, π)` and the normalization `∫_{[ϕ₁ - π, ϕ₁)} sin(ϕ₁ - θ) dG(θ) = λ(ϕ₁)`.
* `Papers.«arxiv-2209.14121».unitTriangleWeightedPerimeter`,
  `Papers.«arxiv-2209.14121».integral_exp_sideLength_sum`,
  `Papers.«arxiv-2209.14121».triangleProb_scale_invariant`,
  `Papers.«arxiv-2209.14121».triangleProb`: weighted perimeter, `z₁` integration, and the unified
  general triangle probability `p_3(G)`.
* `Papers.«arxiv-2209.14121».twoDirMeasure`,
  `Papers.«arxiv-2209.14121».isProbabilityMeasure_twoDirMeasure`,
  `Papers.«arxiv-2209.14121».nonDegenerate_twoDirMeasure`,
  `Papers.«arxiv-2209.14121».triangleProb_twoDir_eq_zero`: two-direction distribution and proof
  that `p_3(G) = 0`.

## Source correspondence

* Section 2.2 (`\label{sec:samplingtriangles}`) and `\label{eq:TypicalCellDistribution}` in
  `Triangles_Final.tex` (`arXiv:2209.14121`):
  `sideLength₂`, `sideLength₃`, `edgeAngle₃`, `typicalTriangleVertex₂`,
  `typicalTriangleVertex₃`, `lowerAngleBound`, `typicalCellFromTriangle`,
  `mem_originHalfPlane_of_not_mem_segmentHittingLines`, `typicalCellFromTriangle_eq_self`,
  `measureReal_zero_typicalTriangleVoid`, `periodicDirectionalMeasure`,
  `setIntegral_periodicDirectionalMeasure_abs_sin`.
* `\label{eq:z2}`, `\label{eq:z3}`, `\label{eq:phi3}` and perimeter identity in Section 3 of
  `Triangles_Final.tex`:
  `sideLength₂_def`, `sideLength₃_def`, `edgeAngle₃_def`, `sideLength_sum_eq`,
  `typicalTriangleClosure`, `typicalTriangleClosure_general`.
* Integral representations for `p_3(G)` in Sections 1, 3, and 4 (`Triangles_Final.tex:339, 647`):
  `integral_exp_sideLength_sum`, `triangleProb_scale_invariant`, `triangleProb`, `twoDirMeasure`,
  `triangleProb_twoDir_eq_zero`.

## Implementation notes

* In `\eqref{eq:z3}` (`Triangles_Final.tex:696`), the paper prints `z_3 = z_2 \cos \phi_1 -
  z_1 \frac{\sin \phi_1}{\sin \phi_2} \cos \phi_2` with `z_2 \cos \phi_1` in the first term;
  horizontal closure `v_1 = v_3 + z_3 (\cos \phi_3, \sin \phi_3)` (`\phi_3 = -\pi`) requires
  `z_1 \cos \phi_1` (`sideLength₃`), which is used in the next line (`Triangles_Final.tex:701`).
  See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2209_14121

/-! ### Triangle edge lengths, angles, and vertices from `(ϕ₀, ϕ₁, z₁, ϕ₂)` -/

/-- Third oriented edge angle `ϕ₃ = ϕ₀ - π` (`\eqref{eq:phi3}`). -/
def edgeAngle₃ (ϕ₀ : ℝ) : ℝ := ϕ₀ - Real.pi

/-- Second edge length `z₂ = -z₁ sin(ϕ₁) / sin(ϕ₂)` (`\eqref{eq:z2}`). -/
def sideLength₂ (z₁ ϕ₁ ϕ₂ : ℝ) : ℝ :=
  -z₁ * Real.sin ϕ₁ / Real.sin ϕ₂

/-- Third edge length `z₃ = z₁ cos(ϕ₁) - z₁ (sin(ϕ₁) / sin(ϕ₂)) cos(ϕ₂)` (repaired
`\eqref{eq:z3}`). -/
def sideLength₃ (z₁ ϕ₁ ϕ₂ : ℝ) : ℝ :=
  z₁ * Real.cos ϕ₁ - z₁ * (Real.sin ϕ₁ / Real.sin ϕ₂) * Real.cos ϕ₂

/-- Second vertex `v₂ = z₁ dirVec ϕ₁` of the typical triangle with `v₁ = 0`. -/
def typicalTriangleVertex₂ (z₁ ϕ₁ : ℝ) : Plane2 :=
  z₁ • dirVec ϕ₁

/-- Third vertex `v₃ = v₂ + z₂ dirVec ϕ₂` of the typical triangle. -/
def typicalTriangleVertex₃ (z₁ ϕ₁ ϕ₂ : ℝ) : Plane2 :=
  typicalTriangleVertex₂ z₁ ϕ₁ + sideLength₂ z₁ ϕ₁ ϕ₂ • dirVec ϕ₂

/-- Lower integration bound `a(z₁) = arctan(y₁ / x₁) - π` for `ϕ₂` given `v₂ = (x₁, y₁)`. -/
def lowerAngleBound (x₁ y₁ : ℝ) : ℝ :=
  Real.arctan (y₁ / x₁) - Real.pi

/-- The typical cell `Δ ∩ ⋂_{L ∈ X''} L⁺` constructed from the random triangle `Δ` and the
thinned line configuration `X''` (`\eqref{eq:TypicalCellDistribution}`). -/
def typicalCellFromTriangle (Δ : Set Plane2) (X'' : Set PlanarLine) : Set Plane2 :=
  Δ ∩ ⋂ L ∈ X'', originHalfPlane L

lemma edgeAngle₃_def (ϕ₀ : ℝ) : edgeAngle₃ ϕ₀ = ϕ₀ - Real.pi := rfl

lemma sideLength₂_def (z₁ ϕ₁ ϕ₂ : ℝ) :
    sideLength₂ z₁ ϕ₁ ϕ₂ = -z₁ * Real.sin ϕ₁ / Real.sin ϕ₂ := rfl

lemma sideLength₃_def (z₁ ϕ₁ ϕ₂ : ℝ) :
    sideLength₃ z₁ ϕ₁ ϕ₂ =
      z₁ * Real.cos ϕ₁ - z₁ * (Real.sin ϕ₁ / Real.sin ϕ₂) * Real.cos ϕ₂ := rfl

lemma typicalTriangleVertex₂_def (z₁ ϕ₁ : ℝ) :
    typicalTriangleVertex₂ z₁ ϕ₁ = z₁ • dirVec ϕ₁ := rfl

lemma typicalTriangleVertex₃_def (z₁ ϕ₁ ϕ₂ : ℝ) :
    typicalTriangleVertex₃ z₁ ϕ₁ ϕ₂ =
      typicalTriangleVertex₂ z₁ ϕ₁ + sideLength₂ z₁ ϕ₁ ϕ₂ • dirVec ϕ₂ := rfl

lemma lowerAngleBound_def (x₁ y₁ : ℝ) :
    lowerAngleBound x₁ y₁ = Real.arctan (y₁ / x₁) - Real.pi := rfl

lemma typicalCellFromTriangle_def (Δ : Set Plane2) (X'' : Set PlanarLine) :
    typicalCellFromTriangle Δ X'' = Δ ∩ ⋂ L ∈ X'', originHalfPlane L := rfl

lemma sideLength₂_one_mul (z₁ ϕ₁ ϕ₂ : ℝ) :
    sideLength₂ z₁ ϕ₁ ϕ₂ = z₁ * sideLength₂ 1 ϕ₁ ϕ₂ := by
  simp only [sideLength₂_def]
  ring

lemma sideLength₃_one_mul (z₁ ϕ₁ ϕ₂ : ℝ) :
    sideLength₃ z₁ ϕ₁ ϕ₂ = z₁ * sideLength₃ 1 ϕ₁ ϕ₂ := by
  simp only [sideLength₃_def]
  ring

/-- Positivity of `z₂` when `z₁ > 0`, `0 < ϕ₁ < π`, and `ϕ₁ - π < ϕ₂ < 0`. -/
lemma sideLength₂_pos {z₁ ϕ₁ ϕ₂ : ℝ} (hz₁ : 0 < z₁)
    (hϕ₁0 : 0 < ϕ₁) (hϕ₁pi : ϕ₁ < Real.pi)
    (hϕ₂lo : ϕ₁ - Real.pi < ϕ₂) (hϕ₂hi : ϕ₂ < 0) :
    0 < sideLength₂ z₁ ϕ₁ ϕ₂ := by
  rw [sideLength₂_def]
  have hsin₁ : 0 < Real.sin ϕ₁ := Real.sin_pos_of_pos_of_lt_pi hϕ₁0 hϕ₁pi
  have hsin₂ : Real.sin ϕ₂ < 0 := by
    have hpos : 0 < Real.sin (-ϕ₂) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_neg] at hpos
    linarith
  exact div_pos_of_neg_of_neg (by nlinarith) hsin₂

/-- Alternative sine-law expression `z₃ = z₁ sin(ϕ₁ - ϕ₂) / (-sin ϕ₂)`. -/
lemma sideLength₃_eq_sin_sub (z₁ ϕ₁ ϕ₂ : ℝ) (hsin₂ : Real.sin ϕ₂ ≠ 0) :
    sideLength₃ z₁ ϕ₁ ϕ₂ = z₁ * Real.sin (ϕ₁ - ϕ₂) / (-Real.sin ϕ₂) := by
  rw [sideLength₃_def, Real.sin_sub]
  field_simp
  ring

/-- Positivity of `z₃` when `z₁ > 0`, `0 < ϕ₁`, and `ϕ₁ - π < ϕ₂ < 0`. -/
lemma sideLength₃_pos {z₁ ϕ₁ ϕ₂ : ℝ} (hz₁ : 0 < z₁)
    (hϕ₁0 : 0 < ϕ₁) (hϕ₂lo : ϕ₁ - Real.pi < ϕ₂) (hϕ₂hi : ϕ₂ < 0) :
    0 < sideLength₃ z₁ ϕ₁ ϕ₂ := by
  have hsin₂ : Real.sin ϕ₂ < 0 := by
    have hpos : 0 < Real.sin (-ϕ₂) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_neg] at hpos
    linarith
  rw [sideLength₃_eq_sin_sub z₁ ϕ₁ ϕ₂ hsin₂.ne]
  have hsin_sub : 0 < Real.sin (ϕ₁ - ϕ₂) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  exact div_pos (mul_pos hz₁ hsin_sub) (by linarith)

/-- Exact polygon closure for general initial angle `ϕ₀`:
`z₁ dirVec ϕ₁ + z₂(ϕ₁ - ϕ₀, ϕ₂ - ϕ₀) dirVec ϕ₂ + z₃(ϕ₁ - ϕ₀, ϕ₂ - ϕ₀) dirVec (ϕ₀ - π) = 0`. -/
theorem typicalTriangleClosure_general {z₁ ϕ₀ ϕ₁ ϕ₂ : ℝ} (hsin : Real.sin (ϕ₂ - ϕ₀) ≠ 0) :
    z₁ • dirVec ϕ₁ + sideLength₂ z₁ (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀) • dirVec ϕ₂ +
      sideLength₃ z₁ (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀) • dirVec (edgeAngle₃ ϕ₀) = 0 := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, dirVec_def,
      Matrix.cons_val_zero, sideLength₂_def, sideLength₃_def, edgeAngle₃_def]
    have hc1 : Real.cos ϕ₁ =
        Real.cos (ϕ₁ - ϕ₀) * Real.cos ϕ₀ - Real.sin (ϕ₁ - ϕ₀) * Real.sin ϕ₀ := by
      simpa [sub_add_cancel] using Real.cos_add (ϕ₁ - ϕ₀) ϕ₀
    have hc2 : Real.cos ϕ₂ =
        Real.cos (ϕ₂ - ϕ₀) * Real.cos ϕ₀ - Real.sin (ϕ₂ - ϕ₀) * Real.sin ϕ₀ := by
      simpa [sub_add_cancel] using Real.cos_add (ϕ₂ - ϕ₀) ϕ₀
    have hc3 : Real.cos (ϕ₀ - Real.pi) = -Real.cos ϕ₀ := by
      rw [Real.cos_sub, Real.cos_pi, Real.sin_pi]
      ring
    rw [hc1, hc2, hc3]
    field_simp [hsin]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, dirVec_def,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sideLength₂_def, sideLength₃_def,
      edgeAngle₃_def]
    have hs1 : Real.sin ϕ₁ =
        Real.sin (ϕ₁ - ϕ₀) * Real.cos ϕ₀ + Real.cos (ϕ₁ - ϕ₀) * Real.sin ϕ₀ := by
      simpa [sub_add_cancel] using Real.sin_add (ϕ₁ - ϕ₀) ϕ₀
    have hs2 : Real.sin ϕ₂ =
        Real.sin (ϕ₂ - ϕ₀) * Real.cos ϕ₀ + Real.cos (ϕ₂ - ϕ₀) * Real.sin ϕ₀ := by
      simpa [sub_add_cancel] using Real.sin_add (ϕ₂ - ϕ₀) ϕ₀
    have hs3 : Real.sin (ϕ₀ - Real.pi) = -Real.sin ϕ₀ := by
      rw [Real.sin_sub, Real.cos_pi, Real.sin_pi]
      ring
    rw [hs1, hs2, hs3]
    field_simp [hsin]
    ring

/-- Exact polygon closure `v₃ + z₃ dirVec (edgeAngle₃ 0) = 0` (`v₁ = 0`). -/
theorem typicalTriangleClosure {z₁ ϕ₁ ϕ₂ : ℝ} (hsin₂ : Real.sin ϕ₂ ≠ 0) :
    typicalTriangleVertex₃ z₁ ϕ₁ ϕ₂ +
      sideLength₃ z₁ ϕ₁ ϕ₂ • dirVec (edgeAngle₃ 0) = 0 := by
  rw [typicalTriangleVertex₃_def, typicalTriangleVertex₂_def]
  simpa only [sub_zero] using
    typicalTriangleClosure_general (z₁ := z₁) (ϕ₀ := 0) (ϕ₁ := ϕ₁) (ϕ₂ := ϕ₂)
      (by simpa [sub_zero] using hsin₂)

/-- Perimeter formula `z₁ + z₂ + z₃ = z₁ (sin ϕ₂ - sin ϕ₁ - sin(ϕ₁ - ϕ₂)) / sin ϕ₂`
(`Triangles_Final.tex:701`). -/
theorem sideLength_sum_eq {z₁ ϕ₁ ϕ₂ : ℝ} (hsin₂ : Real.sin ϕ₂ ≠ 0) :
    z₁ + sideLength₂ z₁ ϕ₁ ϕ₂ + sideLength₃ z₁ ϕ₁ ϕ₂ =
      z₁ * (Real.sin ϕ₂ - Real.sin ϕ₁ - Real.sin (ϕ₁ - ϕ₂)) / Real.sin ϕ₂ := by
  rw [sideLength₂_def, sideLength₃_def, Real.sin_sub]
  field_simp
  ring

/-- For `z₁ > 0` and `0 < ϕ₁ < π / 2`, `a(z₁) = arctan((z₁ sin ϕ₁) / (z₁ cos ϕ₁)) - π = ϕ₁ - π`. -/
theorem lowerAngleBound_eq_sub_pi {z₁ ϕ₁ : ℝ} (hz₁ : 0 < z₁)
    (hϕ₁0 : 0 < ϕ₁) (hϕ₁half : ϕ₁ < Real.pi / 2) :
    lowerAngleBound (z₁ * Real.cos ϕ₁) (z₁ * Real.sin ϕ₁) = ϕ₁ - Real.pi := by
  rw [lowerAngleBound_def]
  have hcos : Real.cos ϕ₁ ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith, hϕ₁half⟩)
  rw [mul_div_mul_left _ _ hz₁.ne', ← Real.tan_eq_sin_div_cos,
    Real.arctan_tan (by linarith) hϕ₁half]

/-- For `z₁ > 0` and `π / 2 < ϕ₁ < π`, the principal `arctan` branch gives
`a(z₁) = arctan((z₁ sin ϕ₁) / (z₁ cos ϕ₁)) - π = ϕ₁ - 2π ≡ ϕ₁ - π (mod π)`
(`Triangles_Final.tex:651, 684`). -/
theorem lowerAngleBound_eq_sub_two_pi {z₁ ϕ₁ : ℝ} (hz₁ : 0 < z₁)
    (hϕ₁half : Real.pi / 2 < ϕ₁) (hϕ₁pi : ϕ₁ < Real.pi) :
    lowerAngleBound (z₁ * Real.cos ϕ₁) (z₁ * Real.sin ϕ₁) = ϕ₁ - 2 * Real.pi := by
  rw [lowerAngleBound_def]
  have hcos : Real.cos ϕ₁ ≠ 0 :=
    ne_of_lt (Real.cos_neg_of_pi_div_two_lt_of_lt hϕ₁half (by linarith))
  have htan : Real.sin ϕ₁ / Real.cos ϕ₁ = Real.tan (ϕ₁ - Real.pi) := by
    rw [Real.tan_sub_pi, Real.tan_eq_sin_div_cos]
  rw [mul_div_mul_left _ _ hz₁.ne', htan,
    Real.arctan_tan (by linarith) (by linarith)]
  ring

/-! ### Typical-cell reduction and void probability -/

/-- The origin-containing half-plane `originHalfPlane L` is convex. -/
lemma convex_originHalfPlane (L : PlanarLine) : Convex ℝ (originHalfPlane L) := by
  rw [originHalfPlane_def]
  split_ifs with h0
  · intro x hx y hy a b ha hb hab
    have hxy : ⟪a • x + b • y, normalVec L.angle⟫_ℝ =
        a * ⟪x, normalVec L.angle⟫_ℝ + b * ⟪y, normalVec L.angle⟫_ℝ := by
      simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
    change ⟪a • x + b • y, normalVec L.angle⟫_ℝ ≤ L.dist
    rw [hxy]
    have hx' : ⟪x, normalVec L.angle⟫_ℝ ≤ L.dist := hx
    have hy' : ⟪y, normalVec L.angle⟫_ℝ ≤ L.dist := hy
    nlinarith
  · intro x hx y hy a b ha hb hab
    have hxy : ⟪a • x + b • y, normalVec L.angle⟫_ℝ =
        a * ⟪x, normalVec L.angle⟫_ℝ + b * ⟪y, normalVec L.angle⟫_ℝ := by
      simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
    change L.dist ≤ ⟪a • x + b • y, normalVec L.angle⟫_ℝ
    rw [hxy]
    have hx' : L.dist ≤ ⟪x, normalVec L.angle⟫_ℝ := hx
    have hy' : L.dist ≤ ⟪y, normalVec L.angle⟫_ℝ := hy
    nlinarith

/-- If a line `L` (`L.dist ≠ 0`) does not hit the segment `[0, v]`, then `v` lies in the closed
half-plane `originHalfPlane L`. -/
theorem mem_originHalfPlane_of_not_mem_segmentHittingLines {L : PlanarLine} (hd : L.dist ≠ 0)
    {v : Plane2} (hnot : (L.angle, L.dist) ∉ segmentHittingLines 0 v) :
    v ∈ originHalfPlane L := by
  rw [mem_segmentHittingLines_iff, inner_zero_left] at hnot
  have hmem : L.angle ∈ Ico 0 Real.pi := ⟨L.angle_nonneg, L.angle_lt_pi⟩
  have hnu : L.dist ∉ uIcc (0 : ℝ) ⟪v, normalVec L.angle⟫_ℝ := fun h ↦ hnot ⟨hmem, h⟩
  rw [originHalfPlane_def]
  split_ifs with h0
  · change ⟪v, normalVec L.angle⟫_ℝ ≤ L.dist
    by_contra! hlt
    exact hnu (uIcc_of_le (h0.trans hlt.le) ▸ ⟨h0, hlt.le⟩)
  · change L.dist ≤ ⟪v, normalVec L.angle⟫_ℝ
    have hneg : L.dist < 0 := lt_of_le_of_ne (le_of_not_ge h0) hd
    by_contra! hlt
    exact hnu (uIcc_of_ge (hlt.le.trans hneg.le) ▸ ⟨hlt.le, hneg.le⟩)

/-- When no line `L ∈ X''` meets the two segments `[0, v₂]` and `[0, v₃]` (nor passes through `0`),
the typical cell `typicalCellFromTriangle (convexHull ℝ {0, v₂, v₃}) X''` equals the triangle
`convexHull ℝ {0, v₂, v₃}` itself (`\eqref{eq:TypicalCellDistribution}`). -/
theorem typicalCellFromTriangle_eq_self {v₂ v₃ : Plane2} {X'' : Set PlanarLine}
    (havoid : ∀ L ∈ X'', L.dist ≠ 0 ∧ (L.angle, L.dist) ∉ segmentHittingLines 0 v₂ ∧
      (L.angle, L.dist) ∉ segmentHittingLines 0 v₃) :
    typicalCellFromTriangle (convexHull ℝ ({0, v₂, v₃} : Set Plane2)) X'' =
      convexHull ℝ ({0, v₂, v₃} : Set Plane2) := by
  rw [typicalCellFromTriangle_def]
  refine inter_eq_left.mpr (subset_iInter₂ fun L hL ↦ ?_)
  obtain ⟨hd, hnot₂, hnot₃⟩ := havoid L hL
  refine convexHull_min ?_ (convex_originHalfPlane L)
  intro x hx
  rcases hx with rfl | rfl | rfl
  · exact zero_mem_originHalfPlane L
  · exact mem_originHalfPlane_of_not_mem_segmentHittingLines hd hnot₂
  · exact mem_originHalfPlane_of_not_mem_segmentHittingLines hd hnot₃

/-- Void probability that no lines of an independent stationary Poisson line process `X'` hit sides
`2` and `3` of the typical triangle without hitting side `1` (`Triangles_Final.tex:691`). -/
theorem measureReal_zero_typicalTriangleVoid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X' : Ω → Measure (ℝ × ℝ)}
    {γ : ℝ} (hγ : 0 ≤ γ) {G : Measure ℝ} [IsFiniteMeasure G]
    (hX' : IsStationaryPoissonLineProcess P X' γ G)
    {z₁ ϕ₁ ϕ₂ : ℝ} (hz₁ : 0 < z₁) (hϕ₁0 : 0 < ϕ₁) (hϕ₁pi : ϕ₁ < Real.pi)
    (hϕ₂lo : ϕ₁ - Real.pi < ϕ₂) (hϕ₂hi : ϕ₂ < 0) :
    P.real {ω | X' ω (triangleTwoSideHittingLines
        (typicalTriangleVertex₂ z₁ ϕ₁) (typicalTriangleVertex₃ z₁ ϕ₁ ϕ₂) 0) = 0} =
      Real.exp (-(γ / 2) *
        (directionalIntensity G ϕ₂ * sideLength₂ z₁ ϕ₁ ϕ₂ +
          directionalIntensity G (edgeAngle₃ 0) * sideLength₃ z₁ ϕ₁ ϕ₂ -
          directionalIntensity G ϕ₁ * z₁)) := by
  have hsin₂ : Real.sin ϕ₂ ≠ 0 := by
    have hpos : 0 < Real.sin (-ϕ₂) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_neg] at hpos
    linarith
  have hz₂ : 0 ≤ sideLength₂ z₁ ϕ₁ ϕ₂ := (sideLength₂_pos hz₁ hϕ₁0 hϕ₁pi hϕ₂lo hϕ₂hi).le
  have hz₃ : 0 ≤ sideLength₃ z₁ ϕ₁ ϕ₂ := (sideLength₃_pos hz₁ hϕ₁0 hϕ₂lo hϕ₂hi).le
  have h₁ : typicalTriangleVertex₃ z₁ ϕ₁ ϕ₂ - typicalTriangleVertex₂ z₁ ϕ₁ =
      sideLength₂ z₁ ϕ₁ ϕ₂ • dirVec ϕ₂ := by
    rw [typicalTriangleVertex₃_def]
    abel
  have h₂ : (0 : Plane2) - typicalTriangleVertex₃ z₁ ϕ₁ ϕ₂ =
      sideLength₃ z₁ ϕ₁ ϕ₂ • dirVec (edgeAngle₃ 0) := by
    rw [zero_sub]
    exact (eq_neg_of_add_eq_zero_right (typicalTriangleClosure hsin₂)).symm
  have h₃ : typicalTriangleVertex₂ z₁ ϕ₁ - (0 : Plane2) = z₁ • dirVec ϕ₁ := by
    rw [sub_zero, typicalTriangleVertex₂_def]
  have hvoid := measureReal_zero_triangleTwoSideHitting hγ hX' hz₂ hz₃ hz₁.le h₁ h₂ h₃
  rw [hvoid, triangleTwoSideVoidProb_def, triangleTwoSideHittingMean_def]
  congr 1
  ring

/-! ### Periodic directional measure and conditional-density normalization -/

/-- Periodic extension of a directional distribution `G` on `[0, π)` to `[-π, π)`, keeping `G`
on `[0, π)` and translating `G` by `-π` onto `[-π, 0)` (`Triangles_Final.tex:429`). -/
def periodicDirectionalMeasure (G : Measure ℝ) : Measure ℝ :=
  G.restrict (Ico 0 Real.pi) + (G.restrict (Ico 0 Real.pi)).map (fun θ ↦ θ - Real.pi)

lemma periodicDirectionalMeasure_def (G : Measure ℝ) :
    periodicDirectionalMeasure G =
      G.restrict (Ico 0 Real.pi) +
        (G.restrict (Ico 0 Real.pi)).map (fun θ ↦ θ - Real.pi) := rfl

instance instIsFiniteMeasurePeriodicDirectionalMeasure (G : Measure ℝ) [IsFiniteMeasure G] :
    IsFiniteMeasure (periodicDirectionalMeasure G) := by
  have hm : Measurable (fun θ : ℝ ↦ θ - Real.pi) := measurable_id.sub measurable_const
  rw [periodicDirectionalMeasure_def]
  refine ⟨?_⟩
  rw [add_apply, Measure.map_apply hm MeasurableSet.univ, preimage_univ]
  exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, measure_lt_top _ _⟩

/-- Normalization identity for the conditional density of `Φ₂` given `Φ₁ = ϕ₁ ∈ [0, π)`:
`∫_{[ϕ₁ - π, ϕ₁)} sin(ϕ₁ - θ) d(periodicDirectionalMeasure G)(θ) = λ(ϕ₁)`
(`Triangles_Final.tex:647, 884`). -/
theorem setIntegral_periodicDirectionalMeasure_abs_sin {G : Measure ℝ}
    (hG : NonDegenerateDirectionalMeasure G) {ϕ₁ : ℝ} (hϕ₁ : ϕ₁ ∈ Ico 0 Real.pi) :
    (∫ θ in Ico (ϕ₁ - Real.pi) ϕ₁,
        Real.sin (ϕ₁ - θ) ∂(periodicDirectionalMeasure G)) =
      directionalIntensity G ϕ₁ := by
  have := hG.isProbability
  have hcont : Continuous (fun θ : ℝ ↦ Real.sin (ϕ₁ - θ)) :=
    Real.continuous_sin.comp (continuous_const.sub continuous_id)
  have hint_all (μ : Measure ℝ) [IsFiniteMeasure μ] :
      Integrable (fun θ : ℝ ↦ Real.sin (ϕ₁ - θ)) μ :=
    Integrable.mono' (integrable_const (1 : ℝ)) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ ↦ by
        rw [Real.norm_eq_abs]
        exact Real.abs_sin_le_one _)
  have hm : Measurable (fun θ : ℝ ↦ θ - Real.pi) := measurable_id.sub measurable_const
  rw [periodicDirectionalMeasure_def, Measure.restrict_add,
    integral_add_measure (hint_all _).integrableOn (hint_all _).integrableOn]
  have h1 : (∫ θ in Ico (ϕ₁ - Real.pi) ϕ₁,
        Real.sin (ϕ₁ - θ) ∂(G.restrict (Ico 0 Real.pi))) =
      ∫ θ in Ico 0 ϕ₁, |Real.sin (ϕ₁ - θ)| ∂G := by
    have hinter : Ico (ϕ₁ - Real.pi) ϕ₁ ∩ Ico 0 Real.pi = Ico 0 ϕ₁ := by
      ext θ
      simp only [mem_inter_iff, mem_Ico]
      exact ⟨fun ⟨⟨_, h2⟩, h3, _⟩ ↦ ⟨h3, h2⟩,
        fun ⟨h1', h2'⟩ ↦ ⟨⟨by linarith [hϕ₁.2], h2'⟩, h1', h2'.trans hϕ₁.2⟩⟩
    rw [Measure.restrict_restrict measurableSet_Ico, hinter]
    refine setIntegral_congr_fun measurableSet_Ico fun θ hθ ↦ ?_
    exact (abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hθ.2]) (by linarith [hθ.1, hϕ₁.2]))).symm
  have h2 : (∫ θ in Ico (ϕ₁ - Real.pi) ϕ₁,
        Real.sin (ϕ₁ - θ) ∂((G.restrict (Ico 0 Real.pi)).map (fun θ ↦ θ - Real.pi))) =
      ∫ θ in Ico ϕ₁ Real.pi, |Real.sin (ϕ₁ - θ)| ∂G := by
    rw [← integral_indicator measurableSet_Ico,
      integral_map hm.aemeasurable (hcont.aestronglyMeasurable.indicator measurableSet_Ico)]
    have hind :
        (fun θ ↦ (Ico (ϕ₁ - Real.pi) ϕ₁).indicator (fun x ↦ Real.sin (ϕ₁ - x)) (θ - Real.pi)) =
          (Ico ϕ₁ (ϕ₁ + Real.pi)).indicator (fun θ ↦ Real.sin (ϕ₁ - (θ - Real.pi))) := by
      ext θ
      by_cases hθ : θ ∈ Ico ϕ₁ (ϕ₁ + Real.pi)
      · have hmem : θ - Real.pi ∈ Ico (ϕ₁ - Real.pi) ϕ₁ := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        simp [hθ, hmem]
      · have hnot : θ - Real.pi ∉ Ico (ϕ₁ - Real.pi) ϕ₁ := by
          intro hmem
          exact hθ ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        simp [hθ, hnot]
    have hinter : Ico ϕ₁ (ϕ₁ + Real.pi) ∩ Ico 0 Real.pi = Ico ϕ₁ Real.pi := by
      ext θ
      simp only [mem_inter_iff, mem_Ico]
      exact ⟨fun ⟨⟨h1', _⟩, _, h4⟩ ↦ ⟨h1', h4⟩,
        fun ⟨h1', h2'⟩ ↦ ⟨⟨h1', by linarith [hϕ₁.1]⟩, hϕ₁.1.trans h1', h2'⟩⟩
    rw [hind, integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
      hinter]
    refine setIntegral_congr_fun measurableSet_Ico fun θ hθ ↦ ?_
    have heq : Real.sin (ϕ₁ - (θ - Real.pi)) = Real.sin (θ - ϕ₁) := by
      rw [show ϕ₁ - (θ - Real.pi) = Real.pi - (θ - ϕ₁) by ring, Real.sin_pi_sub]
    rw [heq, show |Real.sin (ϕ₁ - θ)| = |Real.sin (θ - ϕ₁)| by
      rw [show ϕ₁ - θ = -(θ - ϕ₁) by ring, Real.sin_neg, abs_neg]]
    exact (abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hθ.1]) (by linarith [hθ.2, hϕ₁.1]))).symm
  have hdisj : Disjoint (Ico 0 ϕ₁) (Ico ϕ₁ Real.pi) :=
    Set.disjoint_left.mpr fun _ h1' h2' ↦ not_lt_of_ge h2'.1 h1'.2
  rw [h1, h2, ← setIntegral_union hdisj measurableSet_Ico
      ((integrableOn_abs_sin_sub G ϕ₁).mono_set (Ico_subset_Ico_right hϕ₁.2.le))
      ((integrableOn_abs_sin_sub G ϕ₁).mono_set (Ico_subset_Ico_left hϕ₁.1)),
    Ico_union_Ico_eq_Ico hϕ₁.1 hϕ₁.2.le, directionalIntensity_def]

/-! ### Exponential `z₁` integration and unified triangle probability -/

private lemma directionalIntensity_wrapAngle (G : Measure ℝ) (θ : ℝ) :
    directionalIntensity G (wrapAngle θ) = directionalIntensity G θ := by
  refine setIntegral_congr_fun measurableSet_Ico fun θ' hθ' ↦ ?_
  calc
    |Real.sin (wrapAngle θ - θ')|
      = |Real.sin (wrapAngle θ - wrapAngle θ')| := by rw [wrapAngle_eq_self hθ'.1 hθ'.2]
    _ = |Real.sin (θ - θ')| := abs_sin_wrapAngle_sub θ θ'

/-- Weighted perimeter intensity `λ(ϕ₁) + λ(ϕ₂) z₂(1) + λ(ϕ₀ - π) z₃(1)` for unit `z₁ = 1` in
the rotated frame with initial angle `ϕ₀`. -/
def unitTriangleWeightedPerimeter (G : Measure ℝ) (ϕ₀ ϕ₁ ϕ₂ : ℝ) : ℝ :=
  directionalIntensity G ϕ₁ +
    directionalIntensity G ϕ₂ * sideLength₂ 1 (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀) +
    directionalIntensity G (edgeAngle₃ ϕ₀) * sideLength₃ 1 (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀)

lemma unitTriangleWeightedPerimeter_def (G : Measure ℝ) (ϕ₀ ϕ₁ ϕ₂ : ℝ) :
    unitTriangleWeightedPerimeter G ϕ₀ ϕ₁ ϕ₂ =
      directionalIntensity G ϕ₁ +
        directionalIntensity G ϕ₂ * sideLength₂ 1 (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀) +
        directionalIntensity G (edgeAngle₃ ϕ₀) * sideLength₃ 1 (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀) := rfl

/-- Positivity of `unitTriangleWeightedPerimeter` for any valid rotated-frame triangle angles
(`0 < ϕ₁ - ϕ₀ < π` and `ϕ₁ - π < ϕ₂ < ϕ₀`) when `G` is non-degenerate. -/
theorem unitTriangleWeightedPerimeter_pos {G : Measure ℝ}
    (hG : NonDegenerateDirectionalMeasure G)
    {ϕ₀ ϕ₁ ϕ₂ : ℝ} (hϕ₁0 : 0 < ϕ₁ - ϕ₀) (hϕ₁pi : ϕ₁ - ϕ₀ < Real.pi)
    (hϕ₂lo : ϕ₁ - Real.pi < ϕ₂) (hϕ₂hi : ϕ₂ < ϕ₀) :
    0 < unitTriangleWeightedPerimeter G ϕ₀ ϕ₁ ϕ₂ := by
  have := hG.isProbability
  rw [unitTriangleWeightedPerimeter_def]
  have h1 : 0 < directionalIntensity G ϕ₁ := by
    rw [← directionalIntensity_wrapAngle]
    exact directionalIntensity_pos hG ⟨wrapAngle_nonneg ϕ₁, wrapAngle_lt_pi ϕ₁⟩
  have h2 : 0 ≤ directionalIntensity G ϕ₂ := directionalIntensity_nonneg G ϕ₂
  have h3 : 0 ≤ directionalIntensity G (edgeAngle₃ ϕ₀) :=
    directionalIntensity_nonneg G (edgeAngle₃ ϕ₀)
  have hz2 : 0 < sideLength₂ 1 (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀) :=
    sideLength₂_pos zero_lt_one hϕ₁0 hϕ₁pi (by linarith) (by linarith)
  have hz3 : 0 < sideLength₃ 1 (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀) :=
    sideLength₃_pos zero_lt_one hϕ₁0 (by linarith) (by linarith)
  nlinarith

/-- Integrating the exponential `z₁` density `γ λ(ϕ₁) exp(-γ λ(ϕ₁) z₁)` against the triangle void
probability `exp(-(γ / 2)(λ(ϕ₂) z₂ + λ(ϕ₃) z₃ - λ(ϕ₁) z₁))` over `z₁ ∈ (0, ∞)` cancels `γ > 0` and
evaluates to `2 λ(ϕ₁) / unitTriangleWeightedPerimeter G ϕ₀ ϕ₁ ϕ₂`. -/
theorem integral_exp_sideLength_sum {γ c₁ c₂ : ℝ} (hγ : 0 < γ) (hc₂ : 0 < c₂) :
    (∫ z₁ in Ioi (0 : ℝ), (γ * c₁) * Real.exp (-(γ / 2) * c₂ * z₁)) = 2 * c₁ / c₂ := by
  have ha : -((γ / 2) * c₂) < 0 := by nlinarith
  have hrew :
      (fun z₁ : ℝ ↦ (γ * c₁) * Real.exp (-(γ / 2) * c₂ * z₁)) =
        fun z₁ : ℝ ↦ (γ * c₁) * Real.exp (-((γ / 2) * c₂) * z₁) := by
    ext z₁
    ring_nf
  rw [hrew, integral_const_mul, integral_exp_mul_Ioi ha 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp

/-- Unified triangle probability `p_3(G)` of a stationary Poisson line tessellation with
directional distribution `G`, obtained by integrating the rotated-frame density over
`(ϕ₀, ϕ₁, ϕ₂) ∈ [0, π) × [0, π) × (ϕ₁ - π, ϕ₀)` against `G ⊗ G ⊗ periodicDirectionalMeasure G`
(`Triangles_Final.tex:647, 810-814`). -/
def triangleProb (G : Measure ℝ) : ℝ :=
  ∫ ϕ₀ in Ico 0 Real.pi,
    ∫ ϕ₁ in Ico 0 Real.pi,
      ∫ ϕ₂ in Ioo (ϕ₁ - Real.pi) ϕ₀,
        if ϕ₀ < ϕ₁ then
          (4 / jointIntersectionIntensity G) *
            Real.sin (ϕ₁ - ϕ₀) * Real.sin (ϕ₁ - ϕ₂) /
              unitTriangleWeightedPerimeter G ϕ₀ ϕ₁ ϕ₂
        else 0 ∂(periodicDirectionalMeasure G) ∂G ∂G

lemma triangleProb_def (G : Measure ℝ) :
    triangleProb G =
      ∫ ϕ₀ in Ico 0 Real.pi,
        ∫ ϕ₁ in Ico 0 Real.pi,
          ∫ ϕ₂ in Ioo (ϕ₁ - Real.pi) ϕ₀,
            if ϕ₀ < ϕ₁ then
              (4 / jointIntersectionIntensity G) *
                Real.sin (ϕ₁ - ϕ₀) * Real.sin (ϕ₁ - ϕ₂) /
                  unitTriangleWeightedPerimeter G ϕ₀ ϕ₁ ϕ₂
            else 0 ∂(periodicDirectionalMeasure G) ∂G ∂G := rfl

/-- Scale invariance of `triangleProb`: for every intensity `γ > 0`, integrating out the `z₁`
exponential density of rate `γ λ(ϕ₁)` against the triangle void probability of intensity `γ`
(for lines hitting edges `2` and `3` without hitting edge `1`) gives the unit-intensity value
`2 λ(ϕ₁) / unitTriangleWeightedPerimeter G 0 ϕ₁ ϕ₂`. -/
theorem triangleProb_scale_invariant {G : Measure ℝ}
    (hG : NonDegenerateDirectionalMeasure G) {γ : ℝ} (hγ : 0 < γ)
    {ϕ₁ ϕ₂ : ℝ} (hϕ₁0 : 0 < ϕ₁) (hϕ₁pi : ϕ₁ < Real.pi)
    (hϕ₂lo : ϕ₁ - Real.pi < ϕ₂) (hϕ₂hi : ϕ₂ < 0) :
    (∫ z₁ in Ioi (0 : ℝ),
        (γ * directionalIntensity G ϕ₁) * Real.exp (-γ * directionalIntensity G ϕ₁ * z₁) *
          triangleTwoSideVoidProb γ G (sideLength₂ z₁ ϕ₁ ϕ₂) (sideLength₃ z₁ ϕ₁ ϕ₂) z₁
            ϕ₂ (edgeAngle₃ 0) ϕ₁) =
      2 * directionalIntensity G ϕ₁ / unitTriangleWeightedPerimeter G 0 ϕ₁ ϕ₂ := by
  have hw_pos : 0 < unitTriangleWeightedPerimeter G 0 ϕ₁ ϕ₂ :=
    unitTriangleWeightedPerimeter_pos hG (by simpa using hϕ₁0) (by simpa using hϕ₁pi)
      hϕ₂lo (by simpa using hϕ₂hi)
  have hrew :
      (fun z₁ : ℝ ↦
        (γ * directionalIntensity G ϕ₁) * Real.exp (-γ * directionalIntensity G ϕ₁ * z₁) *
          triangleTwoSideVoidProb γ G (sideLength₂ z₁ ϕ₁ ϕ₂) (sideLength₃ z₁ ϕ₁ ϕ₂) z₁
            ϕ₂ (edgeAngle₃ 0) ϕ₁) =
        fun z₁ : ℝ ↦
          (γ * directionalIntensity G ϕ₁) *
            Real.exp (-(γ / 2) * unitTriangleWeightedPerimeter G 0 ϕ₁ ϕ₂ * z₁) := by
    ext z₁
    rw [triangleTwoSideVoidProb_def, triangleTwoSideHittingMean_def,
      unitTriangleWeightedPerimeter_def, sub_zero, sub_zero, sideLength₂_one_mul,
      sideLength₃_one_mul]
    rw [mul_assoc (γ * directionalIntensity G ϕ₁), ← Real.exp_add]
    congr 1
    ring_nf
  rw [hrew]
  exact integral_exp_sideLength_sum hγ hw_pos

/-- Triangle probability `p_3(γ, G)` at arbitrary spatial intensity `γ > 0`, obtained by
integrating the `z₁` exponential density `γ λ(ϕ₁) exp(-γ λ(ϕ₁) z₁)` against the triangle void
probability `exp(-(γ / 2)(λ(ϕ₂) z₂ + λ(ϕ₃) z₃ - λ(ϕ₁) z₁))` over `z₁ ∈ (0, ∞)` and over
`(ϕ₀, ϕ₁, ϕ₂) ∈ [0, π) × [0, π) × (ϕ₁ - π, ϕ₀)` (`Triangles_Final.tex:320, 643, 691`). -/
def triangleProbWithIntensity (γ : ℝ) (G : Measure ℝ) : ℝ :=
  ∫ ϕ₀ in Ico 0 Real.pi,
    ∫ ϕ₁ in Ico 0 Real.pi,
      ∫ ϕ₂ in Ioo (ϕ₁ - Real.pi) ϕ₀,
        if ϕ₀ < ϕ₁ then
          (2 / jointIntersectionIntensity G) *
            Real.sin (ϕ₁ - ϕ₀) * (Real.sin (ϕ₁ - ϕ₂) / directionalIntensity G ϕ₁) *
              ∫ z₁ in Ioi (0 : ℝ),
                (γ * directionalIntensity G ϕ₁) * Real.exp (-γ * directionalIntensity G ϕ₁ * z₁) *
                  triangleTwoSideVoidProb γ G
                    (sideLength₂ z₁ (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀))
                    (sideLength₃ z₁ (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀))
                    z₁ ϕ₂ (edgeAngle₃ ϕ₀) ϕ₁
        else 0 ∂(periodicDirectionalMeasure G) ∂G ∂G

lemma triangleProbWithIntensity_def (γ : ℝ) (G : Measure ℝ) :
    triangleProbWithIntensity γ G =
      ∫ ϕ₀ in Ico 0 Real.pi,
        ∫ ϕ₁ in Ico 0 Real.pi,
          ∫ ϕ₂ in Ioo (ϕ₁ - Real.pi) ϕ₀,
            if ϕ₀ < ϕ₁ then
              (2 / jointIntersectionIntensity G) *
                Real.sin (ϕ₁ - ϕ₀) * (Real.sin (ϕ₁ - ϕ₂) / directionalIntensity G ϕ₁) *
                  ∫ z₁ in Ioi (0 : ℝ),
                    (γ * directionalIntensity G ϕ₁) *
                      Real.exp (-γ * directionalIntensity G ϕ₁ * z₁) *
                      triangleTwoSideVoidProb γ G
                        (sideLength₂ z₁ (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀))
                        (sideLength₃ z₁ (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀))
                        z₁ ϕ₂ (edgeAngle₃ ϕ₀) ϕ₁
            else 0 ∂(periodicDirectionalMeasure G) ∂G ∂G := rfl

/-- Global scale invariance `p_3(γ, G) = p_3(1, G) = triangleProb G` for every intensity `γ > 0`
and non-degenerate directional distribution `G` (`Triangles_Final.tex:320`). -/
theorem triangleProbWithIntensity_eq_triangleProb {γ : ℝ} (hγ : 0 < γ)
    {G : Measure ℝ} (hG : NonDegenerateDirectionalMeasure G) :
    triangleProbWithIntensity γ G = triangleProb G := by
  have := hG.isProbability
  rw [triangleProbWithIntensity_def, triangleProb_def]
  refine setIntegral_congr_fun measurableSet_Ico fun ϕ₀ hϕ₀ ↦ ?_
  refine setIntegral_congr_fun measurableSet_Ico fun ϕ₁ hϕ₁ ↦ ?_
  refine setIntegral_congr_fun measurableSet_Ioo fun ϕ₂ hϕ₂ ↦ ?_
  split_ifs with hlt
  · have hw_pos : 0 < unitTriangleWeightedPerimeter G ϕ₀ ϕ₁ ϕ₂ :=
      unitTriangleWeightedPerimeter_pos hG (by linarith) (by linarith [hϕ₀.1, hϕ₁.2])
        hϕ₂.1 hϕ₂.2
    have hlam₁_pos : 0 < directionalIntensity G ϕ₁ := by
      rw [← directionalIntensity_wrapAngle]
      exact directionalIntensity_pos hG ⟨wrapAngle_nonneg ϕ₁, wrapAngle_lt_pi ϕ₁⟩
    have hrew :
        (fun z₁ : ℝ ↦
          (γ * directionalIntensity G ϕ₁) * Real.exp (-γ * directionalIntensity G ϕ₁ * z₁) *
            triangleTwoSideVoidProb γ G
              (sideLength₂ z₁ (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀))
              (sideLength₃ z₁ (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀))
              z₁ ϕ₂ (edgeAngle₃ ϕ₀) ϕ₁) =
          fun z₁ : ℝ ↦
            (γ * directionalIntensity G ϕ₁) *
              Real.exp (-(γ / 2) * unitTriangleWeightedPerimeter G ϕ₀ ϕ₁ ϕ₂ * z₁) := by
      ext z₁
      rw [triangleTwoSideVoidProb_def, triangleTwoSideHittingMean_def,
        unitTriangleWeightedPerimeter_def, sideLength₂_one_mul, sideLength₃_one_mul,
        mul_assoc (γ * directionalIntensity G ϕ₁), ← Real.exp_add]
      congr 1
      ring_nf
    rw [hrew, integral_exp_sideLength_sum hγ hw_pos]
    field_simp [hlam₁_pos.ne']
    ring
  · rfl

/-! ### Two-direction measures give `p_3(G) = 0` -/

/-- Two-direction distribution `p δ_a + (1 - p) δ_b` on `[0, π)` (`Triangles_Final.tex:339`). -/
def twoDirMeasure (a b p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal (1 - p) • Measure.dirac b

lemma twoDirMeasure_def (a b p : ℝ) :
    twoDirMeasure a b p =
      ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal (1 - p) • Measure.dirac b := rfl

@[simp]
lemma twoDirMeasure_apply (a b p : ℝ) (s : Set ℝ) :
    twoDirMeasure a b p s =
      ENNReal.ofReal p * Measure.dirac a s +
        ENNReal.ofReal (1 - p) * Measure.dirac b s := by
  simp [twoDirMeasure_def, add_apply, smul_apply, smul_eq_mul]

/-- `twoDirMeasure a b p` is a probability measure whenever `0 ≤ p ≤ 1`. -/
theorem isProbabilityMeasure_twoDirMeasure {a b p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (twoDirMeasure a b p) := by
  refine ⟨?_⟩
  rw [twoDirMeasure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, indicator_of_mem, Pi.one_apply,
    mul_one]
  rw [← ENNReal.ofReal_add hp0 (by linarith)]
  have hsum : p + (1 - p) = 1 := by ring
  rw [hsum, ENNReal.ofReal_one]

/-- `twoDirMeasure a b p` is a non-degenerate directional distribution on `[0, π)` whenever
`0 ≤ a < b < π` and `0 < p < 1`. -/
theorem nonDegenerate_twoDirMeasure {a b p : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < Real.pi)
    (hp0 : 0 < p) (hp1 : p < 1) :
    NonDegenerateDirectionalMeasure (twoDirMeasure a b p) where
  isProbability := isProbabilityMeasure_twoDirMeasure hp0.le hp1.le
  support_Ico := by
    have ha_not : a ∉ (Ico (0 : ℝ) Real.pi)ᶜ :=
      notMem_compl_iff.mpr ⟨ha, hab.trans hb⟩
    have hb_not : b ∉ (Ico (0 : ℝ) Real.pi)ᶜ :=
      notMem_compl_iff.mpr ⟨ha.trans hab.le, hb⟩
    rw [twoDirMeasure_apply,
      Measure.dirac_apply' _ measurableSet_Ico.compl,
      Measure.dirac_apply' _ measurableSet_Ico.compl,
      indicator_of_notMem ha_not, indicator_of_notMem hb_not]
    simp
  atom_lt_one θ _ := by
    rw [twoDirMeasure_apply,
      Measure.dirac_apply' _ (measurableSet_singleton θ),
      Measure.dirac_apply' _ (measurableSet_singleton θ)]
    by_cases hθa : θ = a
    · subst hθa
      simp [hab.ne, ENNReal.ofReal_lt_one.mpr hp1]
    · by_cases hθb : θ = b
      · subst hθb
        simp [hab.ne', ENNReal.ofReal_lt_one.mpr (by linarith : 1 - p < 1)]
      · simp [Ne.symm hθa, Ne.symm hθb]

/-- Any directional measure `G` concentrated on at most two orientations `{a, b} ⊆ [0, π)` gives
`p_3(G) = 0` (`Triangles_Final.tex:339`). -/
theorem triangleProb_eq_zero_of_support_two {G : Measure ℝ} {a b : ℝ}
    (hab : a < b) (hG_supp : G ({a, b} : Set ℝ)ᶜ = 0) :
    triangleProb G = 0 := by
  have hS_meas : MeasurableSet ({a, b} : Set ℝ)ᶜ :=
    (Set.toFinite ({a, b} : Set ℝ)).measurableSet.compl
  have hper_zero : periodicDirectionalMeasure G (Ioo (b - Real.pi) a) = 0 := by
    have ha_not : a ∉ Ioo (b - Real.pi) a := fun h ↦ lt_irrefl a h.2
    have hb_not : b ∉ Ioo (b - Real.pi) a := fun h ↦ not_lt_of_gt hab h.2
    have ha_sub_not : a - Real.pi ∉ Ioo (b - Real.pi) a := fun h ↦
      not_lt_of_gt (sub_lt_sub_right hab Real.pi) h.1
    have hb_sub_not : b - Real.pi ∉ Ioo (b - Real.pi) a := fun h ↦ lt_irrefl _ h.1
    let T : ℝ → ℝ := fun θ ↦ θ - Real.pi
    have hm : Measurable T := measurable_id.sub measurable_const
    rw [periodicDirectionalMeasure_def, add_apply,
      Measure.restrict_apply measurableSet_Ioo,
      Measure.map_apply hm measurableSet_Ioo,
      Measure.restrict_apply (hm measurableSet_Ioo)]
    have hG1 : G (Ioo (b - Real.pi) a ∩ Ico 0 Real.pi) = 0 :=
      measure_mono_null (t := ({a, b} : Set ℝ)ᶜ) (fun x hx hmem ↦ by
        rcases hmem with rfl | rfl
        · exact ha_not hx.1
        · exact hb_not hx.1) hG_supp
    have hG2 : G (T ⁻¹' Ioo (b - Real.pi) a ∩ Ico 0 Real.pi) = 0 :=
      measure_mono_null (t := ({a, b} : Set ℝ)ᶜ) (fun x hx hmem ↦ by
        rcases hmem with rfl | rfl
        · exact ha_sub_not hx.1
        · exact hb_sub_not hx.1) hG_supp
    rw [hG1, hG2, add_zero]
  let F : ℝ → ℝ → ℝ → ℝ := fun ϕ₀ ϕ₁ ϕ₂ ↦
    if ϕ₀ < ϕ₁ then
      (4 / jointIntersectionIntensity G) *
        Real.sin (ϕ₁ - ϕ₀) * Real.sin (ϕ₁ - ϕ₂) /
          unitTriangleWeightedPerimeter G ϕ₀ ϕ₁ ϕ₂
    else 0
  have hinner_pt {ϕ₀ ϕ₁ : ℝ} (h₀ : ϕ₀ ∈ ({a, b} : Set ℝ)) (h₁ : ϕ₁ ∈ ({a, b} : Set ℝ)) :
      (∫ ϕ₂ in Ioo (ϕ₁ - Real.pi) ϕ₀, F ϕ₀ ϕ₁ ϕ₂ ∂(periodicDirectionalMeasure G)) = 0 := by
    rcases h₀ with rfl | rfl <;> rcases h₁ with rfl | rfl
    · simp [F]
    · rw [Measure.restrict_eq_zero.mpr hper_zero, integral_zero_measure]
    · simp [F, not_lt_of_gt hab]
    · simp [F]
  have hmid_pt {ϕ₀ : ℝ} (h₀ : ϕ₀ ∈ ({a, b} : Set ℝ)) :
      (∫ ϕ₁ in Ico 0 Real.pi,
          (∫ ϕ₂ in Ioo (ϕ₁ - Real.pi) ϕ₀, F ϕ₀ ϕ₁ ϕ₂ ∂(periodicDirectionalMeasure G)) ∂G) = 0 := by
    have hae : (fun ϕ₁ ↦ ∫ ϕ₂ in Ioo (ϕ₁ - Real.pi) ϕ₀,
        F ϕ₀ ϕ₁ ϕ₂ ∂(periodicDirectionalMeasure G)) =ᵐ[G.restrict (Ico 0 Real.pi)]
          (fun _ ↦ (0 : ℝ)) := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (t := ({a, b} : Set ℝ)ᶜ)
        (fun ϕ₁ hne hmem ↦ hne (hinner_pt h₀ hmem)) ?_
      rw [Measure.restrict_apply hS_meas]
      exact measure_mono_null inter_subset_left hG_supp
    rw [integral_congr_ae hae, integral_zero]
  rw [triangleProb_def]
  have hae_outer :
      (fun ϕ₀ ↦ ∫ ϕ₁ in Ico 0 Real.pi,
          ∫ ϕ₂ in Ioo (ϕ₁ - Real.pi) ϕ₀,
            if ϕ₀ < ϕ₁ then
              (4 / jointIntersectionIntensity G) *
                Real.sin (ϕ₁ - ϕ₀) * Real.sin (ϕ₁ - ϕ₂) /
                  unitTriangleWeightedPerimeter G ϕ₀ ϕ₁ ϕ₂
            else 0 ∂(periodicDirectionalMeasure G) ∂G) =ᵐ[G.restrict (Ico 0 Real.pi)]
          (fun _ ↦ (0 : ℝ)) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := ({a, b} : Set ℝ)ᶜ) (fun ϕ₀ hne hmem ↦ hne (hmid_pt hmem)) ?_
    rw [Measure.restrict_apply hS_meas]
    exact measure_mono_null inter_subset_left hG_supp
  rw [integral_congr_ae hae_outer, integral_zero]

/-- Any two-direction distribution `twoDirMeasure a b p` (`0 ≤ a < b < π`, `p : ℝ`) gives
`p_3(G) = 0` (`Triangles_Final.tex:339`). -/
theorem triangleProb_twoDir_eq_zero {a b p : ℝ} (_ha : 0 ≤ a) (hab : a < b) (_hb : b < Real.pi) :
    triangleProb (twoDirMeasure a b p) = 0 := by
  refine triangleProb_eq_zero_of_support_two hab ?_
  have hS_meas : MeasurableSet ({a, b} : Set ℝ)ᶜ :=
    (Set.toFinite ({a, b} : Set ℝ)).measurableSet.compl
  have ha_not : a ∉ ({a, b} : Set ℝ)ᶜ := notMem_compl_iff.mpr (by simp)
  have hb_not : b ∉ ({a, b} : Set ℝ)ᶜ := notMem_compl_iff.mpr (by simp)
  rw [twoDirMeasure_apply, Measure.dirac_apply' _ hS_meas, Measure.dirac_apply' _ hS_meas,
    indicator_of_notMem ha_not, indicator_of_notMem hb_not]
  simp

end Papers.arxiv_2209_14121
