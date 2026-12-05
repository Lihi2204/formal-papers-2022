module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ho Yun, Byeong U. Park, "Exponential
   concentration for geometric-median-of-means in non-positive curvature spaces",
   arXiv:2211.17155, https://arxiv.org/abs/2211.17155, DOI: https://doi.org/10.3150/22-bej1569.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17155.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Symmetric-Polygon Fréchet Means and the Equilateral Triangle Witness

This module formalizes Proposition S.1 (rotation-invariant polygon Fréchet means, together with
sharp uniqueness repairs for strictly convex `ψ` or odd `m`) and the Figure 1 equilateral triangle
witness for all power exponents `α ≥ 1` from Ho Yun and Byeong U. Park, *Exponential concentration
for geometric-median-of-means in non-positive curvature spaces* (`arXiv:2211.17155`), under standard
Lean axioms.

## Main declarations

- `polygon_orbit_sum_dist_ge`, `polygon_orbit_sum_ge`: orbit-sum lower bounds.
- `isGeneralFrechetMean_of_rotationInvariant`,
  `eq_of_isGeneralFrechetMean_of_rotationInvariant_strictConvex`,
  `eq_of_isGeneralFrechetMean_of_rotationInvariant_odd`, and finite-dimensional matrix variants.
- `fermatTrianglePoint1`, `fermatTrianglePoint2`, `fermatTrianglePoint3`,
  `fermatTriangleCenter`, `fermatTriangleMeasure`,
  `fermatTriangle_isGeneralFrechetMean_and_unique`.

## Source correspondence

In `Med-Mean-arXiv.tex`:
- Section 2.1: `fermatTrianglePoint1`, `fermatTrianglePoint2`,
  `fermatTrianglePoint3`, `fermatTriangleCenter`, `fermatTriangleMeasure`,
  `fermatTriangle_isGeneralFrechetMean_and_unique`.
- Supplementary Proposition S.1: `polygon_orbit_sum_dist_ge` through
  `eq_of_isGeneralFrechetMean_of_matrix_rotationInvariant_odd`.

## Formalization Notes

Proposition S.1 asserts uniqueness of the Fréchet mean at the rotation center `z` assuming only
that `ψ` is convex and strictly increasing on `[0, ∞)`, omitting strict convexity when `m` is even
(refuted in `Counterexamples.lean` for `D = 1`, `m = 2`, `Q = -1`, `ψ(r) = r`, where every point in
`[-1, 1]` is a Fréchet mean). Both sharp repairs (`StrictConvexOn` for any `m ≥ 1`, and convex
strictly increasing `ψ` for `Odd m`) are proved here.
-/

public section

namespace Papers.arxiv_2211_17155

open MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace

/-! ### Rotation-Invariant Symmetric Polygons and Sharp Uniqueness Repairs -/

section RotationPolygon

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_linearIsometry_iterate (Q : H →ₗᵢ[ℝ] H) (j : ℕ) (x : H) :
    ‖Q^[j] x‖ = ‖x‖ := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Q.norm_map, ih]

private lemma linearIsometry_pow_eq_one_of_sum_eq_zero {Q : H →ₗᵢ[ℝ] H} {m : ℕ}
    (hQsum : ∀ x : H, ∑ j ∈ Finset.range m, Q^[j] x = 0) (x : H) : Q^[m] x = x := by
  have htele := Finset.sum_range_sub (fun j ↦ Q^[j] x) m
  have hzero : ∑ j ∈ Finset.range m, (Q^[j + 1] x - Q^[j] x) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hshift : ∑ j ∈ Finset.range m, Q^[j + 1] x = Q (∑ j ∈ Finset.range m, Q^[j] x) := by
      simp_rw [Function.iterate_succ_apply']
      exact (map_sum Q.toLinearMap (fun j ↦ Q^[j] x) (Finset.range m)).symm
    rw [hshift, hQsum x, map_zero, sub_self]
  simpa using (eq_of_sub_eq_zero (htele.symm.trans hzero))

private lemma linearIsometry_orbit_sum_shift (Q : H →ₗᵢ[ℝ] H) {m : ℕ} (hm : 1 ≤ m)
    (hQm : ∀ y : H, Q^[m] y = y) (f : H → ℝ) (y : H) :
    ∑ j ∈ Finset.range m, f (Q^[j + 1] y) = ∑ j ∈ Finset.range m, f (Q^[j] y) := by
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  conv_lhs => rw [hm_eq, Finset.sum_range_succ]
  conv_rhs => rw [hm_eq, Finset.sum_range_succ']
  have heq : Q^[m - 1 + 1] y = Q^[0] y := by
    rw [← hm_eq, hQm y, Function.iterate_zero_apply]
  rw [heq, add_comm]

private lemma linearIsometry_orbit_sum_dist_eq (Q : H →ₗᵢ[ℝ] H) {m : ℕ} (hm : 1 ≤ m)
    (hQsum : ∀ u : H, ∑ j ∈ Finset.range m, Q^[j] u = 0) (g : ℝ → ℝ) (x y : H) :
    ∀ l : ℕ, ∑ j ∈ Finset.range m, g (dist (Q^[l] x) (Q^[j] y)) =
      ∑ j ∈ Finset.range m, g (dist x (Q^[j] y))
  | 0 => rfl
  | l + 1 => by
      have hQm : ∀ v : H, Q^[m] v = v := linearIsometry_pow_eq_one_of_sum_eq_zero hQsum
      rw [← linearIsometry_orbit_sum_shift Q hm hQm (fun w ↦ g (dist (Q^[l + 1] x) w)) y]
      have heach : ∀ j ∈ Finset.range m,
          g (dist (Q^[l + 1] x) (Q^[j + 1] y)) = g (dist (Q^[l] x) (Q^[j] y)) := fun j _ ↦ by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Q.isometry.dist_eq]
      rw [Finset.sum_congr rfl heach]
      exact linearIsometry_orbit_sum_dist_eq Q hm hQsum g x y l

/-- Orbit lower bound for Euclidean distances around the rotation center `0`. -/
theorem polygon_orbit_sum_dist_ge (Q : H →ₗᵢ[ℝ] H) {m : ℕ} (hm : 1 ≤ m)
    (hQsum : ∀ u : H, ∑ j ∈ Finset.range m, Q^[j] u = 0) (x y : H) :
    (m : ℝ) * ‖y‖ ≤ ∑ j ∈ Finset.range m, dist x (Q^[j] y) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdouble :
      (m : ℝ) * ∑ j ∈ Finset.range m, dist x (Q^[j] y) =
        ∑ j ∈ Finset.range m, ∑ l ∈ Finset.range m, ‖Q^[j] y - Q^[l] x‖ := by
    calc (m : ℝ) * ∑ j ∈ Finset.range m, dist x (Q^[j] y)
        = ∑ _l ∈ Finset.range m, ∑ j ∈ Finset.range m, dist x (Q^[j] y) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ l ∈ Finset.range m, ∑ j ∈ Finset.range m, dist (Q^[l] x) (Q^[j] y) :=
          Finset.sum_congr rfl fun l _ ↦
            (linearIsometry_orbit_sum_dist_eq Q hm hQsum id x y l).symm
      _ = ∑ j ∈ Finset.range m, ∑ l ∈ Finset.range m, dist (Q^[l] x) (Q^[j] y) :=
          Finset.sum_comm
      _ = ∑ j ∈ Finset.range m, ∑ l ∈ Finset.range m, ‖Q^[j] y - Q^[l] x‖ := by
          simp_rw [dist_comm, dist_eq_norm]
  have htri : (m : ℝ) * ((m : ℝ) * ‖y‖) ≤
      ∑ j ∈ Finset.range m, ∑ l ∈ Finset.range m, ‖Q^[j] y - Q^[l] x‖ := by
    calc (m : ℝ) * ((m : ℝ) * ‖y‖)
        = ∑ j ∈ Finset.range m, ‖(m : ℝ) • Q^[j] y‖ := by
          have hnorm (j : ℕ) : ‖(m : ℝ) • Q^[j] y‖ = (m : ℝ) * ‖y‖ := by
            rw [norm_smul, Real.norm_of_nonneg hm_pos.le, norm_linearIsometry_iterate]
          simp_rw [hnorm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ j ∈ Finset.range m, ‖∑ l ∈ Finset.range m, (Q^[j] y - Q^[l] x)‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, hQsum x, sub_zero,
            ← Nat.cast_smul_eq_nsmul ℝ]
      _ ≤ ∑ j ∈ Finset.range m, ∑ l ∈ Finset.range m, ‖Q^[j] y - Q^[l] x‖ :=
          Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _
  exact le_of_mul_le_mul_left (htri.trans_eq hdouble.symm) hm_pos

/-- Orbit-sum inequality for any convex monotone radial loss `ψ ∘ dist` around a rotation
center `z`. -/
theorem polygon_orbit_sum_ge (Q : H →ₗᵢ[ℝ] H) {m : ℕ} (hm : 1 ≤ m)
    (hQsum : ∀ u : H, ∑ j ∈ Finset.range m, Q^[j] u = 0) {ψ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici 0) ψ) (hmono : MonotoneOn ψ (Ici 0)) (x y z : H) :
    ∑ j ∈ Finset.range m, ψ (dist z (Q^[j] (y - z) + z)) ≤
      ∑ j ∈ Finset.range m, ψ (dist x (Q^[j] (y - z) + z)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hjensen :
      ψ ((m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, dist (x - z) (Q^[j] (y - z))) ≤
        (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, ψ (dist (x - z) (Q^[j] (y - z))) := by
    have h := hconv.map_sum_le (t := Finset.range m) (w := fun _ ↦ (m : ℝ)⁻¹)
      (p := fun j ↦ dist (x - z) (Q^[j] (y - z)))
      (fun _ _ ↦ inv_nonneg.mpr hm_pos.le) (by simp [hm_pos.ne']) (fun _ _ ↦ dist_nonneg)
    simpa [smul_eq_mul, Finset.mul_sum] using h
  have hdist_avg :
      ‖y - z‖ ≤ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, dist (x - z) (Q^[j] (y - z)) :=
    (le_inv_mul_iff₀ hm_pos).mpr (polygon_orbit_sum_dist_ge Q hm hQsum (x - z) (y - z))
  have hmono_le :
      ψ ‖y - z‖ ≤ ψ ((m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, dist (x - z) (Q^[j] (y - z))) :=
    hmono (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hm_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)) hdist_avg
  have hsum_le : (m : ℝ) * ψ ‖y - z‖ ≤
      ∑ j ∈ Finset.range m, ψ (dist (x - z) (Q^[j] (y - z))) :=
    (le_inv_mul_iff₀ hm_pos).mp (hmono_le.trans hjensen)
  have hlhs : ∑ j ∈ Finset.range m, ψ (dist z (Q^[j] (y - z) + z)) = (m : ℝ) * ψ ‖y - z‖ := by
    have hpt (j : ℕ) : dist z (Q^[j] (y - z) + z) = ‖y - z‖ := by
      rw [dist_eq_norm, sub_add_cancel_right, norm_neg, norm_linearIsometry_iterate]
    simp_rw [hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hrhs : ∑ j ∈ Finset.range m, ψ (dist x (Q^[j] (y - z) + z)) =
      ∑ j ∈ Finset.range m, ψ (dist (x - z) (Q^[j] (y - z))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, sub_add_eq_sub_sub, sub_right_comm]
  rw [hlhs, hrhs]
  exact hsum_le

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
private lemma map_iterate_eq_of_map_eq [MeasurableSpace H] {P : Measure H} {g : H → H}
    (hg : Measurable g) (hP : Measure.map g P = P) : ∀ j : ℕ, Measure.map (g^[j]) P = P
  | 0 => by simp
  | j + 1 => by
      calc Measure.map (g^[j + 1]) P = Measure.map (g ∘ g^[j]) P := by rw [Function.iterate_succ']
        _ = Measure.map g (Measure.map (g^[j]) P) := (Measure.map_map hg (hg.iterate j)).symm
        _ = P := by rw [map_iterate_eq_of_map_eq hg hP j, hP]

private lemma orbit_affine_iterate (Q : H →ₗᵢ[ℝ] H) (z : H) :
    ∀ (j : ℕ) (y : H), (fun u ↦ Q (u - z) + z)^[j] y = Q^[j] (y - z) + z := by
  intro j
  induction j with
  | zero => intro y; simp
  | succ k ih =>
      intro y
      rw [Function.iterate_succ_apply', ih y, Function.iterate_succ_apply']
      simp

private lemma linearIsometry_orbit_integrable [MeasurableSpace H] [BorelSpace H]
    (Q : H →ₗᵢ[ℝ] H) {P : Measure H} (z : H)
    (hP_inv : Measure.map (fun y ↦ Q (y - z) + z) P = P) {ψ : ℝ → ℝ}
    {w : H} (hint : Integrable (fun y ↦ ψ (dist w y)) P) (j : ℕ) :
    Integrable (fun y ↦ ψ (dist w (Q^[j] (y - z) + z))) P := by
  let g : H → H := fun y ↦ Q (y - z) + z
  have hg_meas : Measurable g :=
    ((Q.continuous.comp (continuous_id.sub continuous_const)).add
      continuous_const).measurable
  have hmap : Measure.map (g^[j]) P = P := map_iterate_eq_of_map_eq hg_meas hP_inv j
  have hint_m : Integrable (fun y ↦ ψ (dist w y)) (Measure.map (g^[j]) P) := by rwa [hmap]
  have heq_fun : (fun y ↦ ψ (dist w (Q^[j] (y - z) + z))) = (fun y ↦ ψ (dist w y)) ∘ g^[j] := by
    ext y; simp only [Function.comp_def, g, orbit_affine_iterate]
  rw [heq_fun]
  exact (integrable_map_measure hint_m.aestronglyMeasurable
    (hg_meas.iterate j).aemeasurable).mp hint_m

private lemma frechetObjective_eq_avg_orbit [MeasurableSpace H] [BorelSpace H]
    (Q : H →ₗᵢ[ℝ] H) {P : Measure H} (z : H)
    (hP_inv : Measure.map (fun y ↦ Q (y - z) + z) P = P) {ψ : ℝ → ℝ}
    {x : H} (hint : Integrable (fun y ↦ ψ (dist x y)) P) (m : ℕ) (hm : 1 ≤ m) :
    frechetObjective P (fun u v ↦ ψ (dist u v)) x =
      (m : ℝ)⁻¹ * ∫ y, ∑ j ∈ Finset.range m, ψ (dist x (Q^[j] (y - z) + z)) ∂P := by
  let g : H → H := fun y ↦ Q (y - z) + z
  have hg_meas : Measurable g :=
    ((Q.continuous.comp (continuous_id.sub continuous_const)).add continuous_const).measurable
  have hmap (j : ℕ) : Measure.map (g^[j]) P = P := map_iterate_eq_of_map_eq hg_meas hP_inv j
  have hint_sum :
      ∫ y, ∑ j ∈ Finset.range m, ψ (dist x (Q^[j] (y - z) + z)) ∂P =
        ∑ j ∈ Finset.range m, ∫ y, ψ (dist x (Q^[j] (y - z) + z)) ∂P :=
    integral_finsetSum (Finset.range m) fun j _ ↦
      linearIsometry_orbit_integrable Q z hP_inv hint j
  have heach (j : ℕ) :
      ∫ y, ψ (dist x (Q^[j] (y - z) + z)) ∂P = ∫ y, ψ (dist x y) ∂P := by
    have h := integral_map (hg_meas.iterate j).aemeasurable
      (by rw [hmap j]; exact hint.aestronglyMeasurable) (φ := g^[j])
    rw [hmap j] at h
    have heq_fun : (fun y ↦ ψ (dist x (Q^[j] (y - z) + z))) = (fun y ↦ ψ (dist x y)) ∘ g^[j] := by
      ext y; simp only [Function.comp_def, g, orbit_affine_iterate]
    rw [heq_fun]
    exact h.symm
  rw [frechetObjective_apply, hint_sum]
  simp_rw [heach, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.mpr hm).ne', one_mul]

/-- Existence of a Fréchet mean at the rotation center `z` for rotation-invariant probability
measures and convex monotone radial losses. -/
theorem isGeneralFrechetMean_of_rotationInvariant [MeasurableSpace H] [BorelSpace H]
    (Q : H →ₗᵢ[ℝ] H) {P : Measure H} {z : H}
    (hP_inv : Measure.map (fun y ↦ Q (y - z) + z) P = P) {m : ℕ} (hm : 1 ≤ m)
    (hQsum : ∀ u : H, ∑ j ∈ Finset.range m, Q^[j] u = 0) {ψ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici 0) ψ) (hmono : MonotoneOn ψ (Ici 0))
    (hint : ∀ x : H, Integrable (fun y ↦ ψ (dist x y)) P) :
    IsGeneralFrechetMean P (fun u v ↦ ψ (dist u v)) z := by
  rw [isGeneralFrechetMean_iff]
  refine ⟨hint, fun x ↦ ?_⟩
  rw [frechetObjective_eq_avg_orbit Q z hP_inv (hint z) m hm,
    frechetObjective_eq_avg_orbit Q z hP_inv (hint x) m hm]
  have hint_orb (w : H) :
      Integrable (fun y ↦ ∑ j ∈ Finset.range m, ψ (dist w (Q^[j] (y - z) + z))) P :=
    integrable_finsetSum _ fun j _ ↦ linearIsometry_orbit_integrable Q z hP_inv (hint w) j
  exact mul_le_mul_of_nonneg_left
    (integral_mono (hint_orb z) (hint_orb x) fun y ↦
      polygon_orbit_sum_ge Q hm hQsum hconv hmono x y z)
    (inv_nonneg.mpr (Nat.cast_nonneg m))

private lemma orbit_sum_dist_eq_of_isGeneralFrechetMean [MeasurableSpace H] [BorelSpace H]
    (Q : H →ₗᵢ[ℝ] H) {P : Measure H} [IsProbabilityMeasure P] {z : H}
    (hP_inv : Measure.map (fun y ↦ Q (y - z) + z) P = P) {m : ℕ} (hm : 1 ≤ m)
    (hQsum : ∀ u : H, ∑ j ∈ Finset.range m, Q^[j] u = 0) {ψ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici 0) ψ) (hstrictMono : StrictMonoOn ψ (Ici 0))
    (hint : ∀ x : H, Integrable (fun y ↦ ψ (dist x y)) P)
    {x : H} (hx : IsGeneralFrechetMean P (fun u v ↦ ψ (dist u v)) x) :
    ∃ v : H,
      ∑ j ∈ Finset.range m, dist (x - z) (Q^[j] v) = (m : ℝ) * ‖v‖ ∧
      ∑ j ∈ Finset.range m, ψ (dist (x - z) (Q^[j] v)) = (m : ℝ) * ψ ‖v‖ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hz := isGeneralFrechetMean_of_rotationInvariant Q hP_inv hm hQsum hconv
    hstrictMono.monotoneOn hint
  have heq : frechetObjective P (fun u v ↦ ψ (dist u v)) x =
      frechetObjective P (fun u v ↦ ψ (dist u v)) z :=
    le_antisymm ((isGeneralFrechetMean_iff.mp hx).2 z) ((isGeneralFrechetMean_iff.mp hz).2 x)
  rw [frechetObjective_eq_avg_orbit Q z hP_inv (hint x) m hm,
    frechetObjective_eq_avg_orbit Q z hP_inv (hint z) m hm] at heq
  have hint_orb (w : H) :
      Integrable (fun y ↦ ∑ j ∈ Finset.range m, ψ (dist w (Q^[j] (y - z) + z))) P :=
    integrable_finsetSum _ fun j _ ↦ linearIsometry_orbit_integrable Q z hP_inv (hint w) j
  let F : H → ℝ := fun y ↦
    ∑ j ∈ Finset.range m, ψ (dist x (Q^[j] (y - z) + z)) -
      ∑ j ∈ Finset.range m, ψ (dist z (Q^[j] (y - z) + z))
  have hF_int_zero : ∫ y, F y ∂P = 0 := by
    rw [integral_sub (hint_orb x) (hint_orb z),
      mul_left_cancel₀ (inv_ne_zero hm_pos.ne') heq, sub_self]
  have hae : F =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y ↦ sub_nonneg.mpr
      (polygon_orbit_sum_ge Q hm hQsum hconv hstrictMono.monotoneOn x y z))
      ((hint_orb x).sub (hint_orb z))).mp hF_int_zero
  obtain ⟨y, hy⟩ := hae.exists
  have hy_eq : ∑ j ∈ Finset.range m, ψ (dist (x - z) (Q^[j] (y - z))) = (m : ℝ) * ψ ‖y - z‖ := by
    have h1 (j : ℕ) : dist x (Q^[j] (y - z) + z) = dist (x - z) (Q^[j] (y - z)) := by
      rw [dist_eq_norm, dist_eq_norm, sub_add_eq_sub_sub, sub_right_comm]
    have h2 (j : ℕ) : dist z (Q^[j] (y - z) + z) = ‖y - z‖ := by
      rw [dist_eq_norm, sub_add_cancel_right, norm_neg, norm_linearIsometry_iterate]
    have hy' := sub_eq_zero.mp hy
    simp_rw [h1, h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hy'
    exact hy'
  have hdist_ge : ‖y - z‖ ≤ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, dist (x - z) (Q^[j] (y - z)) :=
    (le_inv_mul_iff₀ hm_pos).mpr (polygon_orbit_sum_dist_ge Q hm hQsum (x - z) (y - z))
  have hjensen : ψ ((m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, dist (x - z) (Q^[j] (y - z))) ≤
      (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, ψ (dist (x - z) (Q^[j] (y - z))) := by
    have h := hconv.map_sum_le (t := Finset.range m) (w := fun _ ↦ (m : ℝ)⁻¹)
      (p := fun j ↦ dist (x - z) (Q^[j] (y - z)))
      (fun _ _ ↦ inv_nonneg.mpr hm_pos.le) (by simp [hm_pos.ne']) (fun _ _ ↦ dist_nonneg)
    simpa [smul_eq_mul, Finset.mul_sum] using h
  have havg : (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, dist (x - z) (Q^[j] (y - z)) = ‖y - z‖ :=
    hstrictMono.injOn
      (mul_nonneg (inv_nonneg.mpr hm_pos.le) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg))
      (norm_nonneg _)
      (le_antisymm
        (hjensen.trans_eq (by rw [hy_eq, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]))
        (hstrictMono.monotoneOn (norm_nonneg _)
          (mul_nonneg (inv_nonneg.mpr hm_pos.le) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg))
          hdist_ge))
  exact ⟨y - z, by rw [← havg, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul], hy_eq⟩

/-- Sharp uniqueness repair 1: for strictly convex, strictly increasing `ψ` on `[0, ∞)`, `z` is
the unique Fréchet mean of any rotation-invariant probability measure. -/
theorem eq_of_isGeneralFrechetMean_of_rotationInvariant_strictConvex
    [MeasurableSpace H] [BorelSpace H] (Q : H →ₗᵢ[ℝ] H) {P : Measure H} [IsProbabilityMeasure P]
    {z : H} (hP_inv : Measure.map (fun y ↦ Q (y - z) + z) P = P) {m : ℕ} (hm : 1 ≤ m)
    (hQsum : ∀ u : H, ∑ j ∈ Finset.range m, Q^[j] u = 0) {ψ : ℝ → ℝ}
    (hstrictConv : StrictConvexOn ℝ (Ici 0) ψ) (hstrictMono : StrictMonoOn ψ (Ici 0))
    {x : H} (hx : IsGeneralFrechetMean P (fun u v ↦ ψ (dist u v)) x) : x = z := by
  have hint : ∀ w : H, Integrable (fun y ↦ ψ (dist w y)) P :=
    (isGeneralFrechetMean_iff.mp hx).1
  obtain ⟨v, hsum_dist, hsum_ψ⟩ := orbit_sum_dist_eq_of_isGeneralFrechetMean Q hP_inv hm hQsum
    hstrictConv.convexOn hstrictMono hint hx
  set u : H := x - z
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have heq_all : ∀ j ∈ Finset.range m, ∀ k ∈ Finset.range m,
      dist u (Q^[j] v) = dist u (Q^[k] v) := by
    refine hstrictConv.eq_of_le_map_sum (t := Finset.range m) (w := fun _ ↦ (m : ℝ)⁻¹)
      (p := fun j ↦ dist u (Q^[j] v)) (fun _ _ ↦ inv_pos.mpr hm_pos)
      (by simp [hm_pos.ne']) (fun _ _ ↦ dist_nonneg) ?_
    simp only [smul_eq_mul, ← Finset.mul_sum, hsum_dist, hsum_ψ, ← mul_assoc,
      inv_mul_cancel₀ hm_pos.ne', one_mul, le_rfl]
  have hconst (j : ℕ) (hj : j ∈ Finset.range m) : dist u (Q^[j] v) = ‖v‖ := by
    have hsum : ∑ k ∈ Finset.range m, dist u (Q^[k] v) = (m : ℝ) * dist u (Q^[j] v) := by
      rw [Finset.sum_congr rfl fun k hk ↦ heq_all k hk j hj, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
    exact (mul_left_cancel₀ hm_pos.ne' (hsum_dist.symm.trans hsum)).symm
  have hsq1 : ∑ j ∈ Finset.range m, dist u (Q^[j] v) ^ 2 = (m : ℝ) * ‖v‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hconst j hj], Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  have hsq2 : ∑ j ∈ Finset.range m, dist u (Q^[j] v) ^ 2 = (m : ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    have hpt (j : ℕ) : dist u (Q^[j] v) ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * ⟪u, Q^[j] v⟫_ℝ := by
      rw [dist_eq_norm, norm_sub_sq_real, norm_linearIsometry_iterate]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, ← inner_sum, hQsum v, inner_zero_right, mul_zero, sub_zero]
  have hu_sq : (m : ℝ) * ‖u‖ ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp ((mul_eq_zero.mp hu_sq).resolve_left hm_pos.ne')))

/-- Sharp uniqueness repair 2: for odd `m`, convex and strictly increasing `ψ` on `[0, ∞)`
already guarantees that `z` is the unique Fréchet mean. -/
theorem eq_of_isGeneralFrechetMean_of_rotationInvariant_odd
    [MeasurableSpace H] [BorelSpace H] (Q : H →ₗᵢ[ℝ] H) {P : Measure H} [IsProbabilityMeasure P]
    {z : H} (hP_inv : Measure.map (fun y ↦ Q (y - z) + z) P = P) {m : ℕ} (hm : Odd m)
    (hQsum : ∀ u : H, ∑ j ∈ Finset.range m, Q^[j] u = 0) {ψ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici 0) ψ) (hstrictMono : StrictMonoOn ψ (Ici 0))
    {x : H} (hx : IsGeneralFrechetMean P (fun u v ↦ ψ (dist u v)) x) : x = z := by
  have hint : ∀ w : H, Integrable (fun y ↦ ψ (dist w y)) P :=
    (isGeneralFrechetMean_iff.mp hx).1
  have hm1 : 1 ≤ m := hm.pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  obtain ⟨v, hsum_dist, _⟩ := orbit_sum_dist_eq_of_isGeneralFrechetMean Q hP_inv hm1 hQsum
    hconv hstrictMono hint hx
  set u : H := x - z
  rcases eq_or_ne v 0 with hv0 | hv_ne
  · have hzero : ∑ j ∈ Finset.range m, dist u (Q^[j] 0) = (m : ℝ) * ‖u‖ := by
      have h0 (j : ℕ) : dist u (Q^[j] 0) = ‖u‖ := by
        rw [Function.iterate_fixed Q.map_zero j, dist_zero_right]
      simp_rw [h0, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hv0, norm_zero, mul_zero, hzero] at hsum_dist
    exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hsum_dist).resolve_left hm_pos.ne'))
  · by_contra hxz
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr hxz
    have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hdouble : ∑ j ∈ Finset.range m, ∑ l ∈ Finset.range m, ‖Q^[j] v - Q^[l] u‖ =
        ∑ _j ∈ Finset.range m, ((m : ℝ) * ‖v‖) := by
      calc ∑ j ∈ Finset.range m, ∑ l ∈ Finset.range m, ‖Q^[j] v - Q^[l] u‖
          = ∑ j ∈ Finset.range m, ∑ l ∈ Finset.range m, dist (Q^[l] u) (Q^[j] v) := by
            simp_rw [dist_comm, dist_eq_norm]
        _ = ∑ l ∈ Finset.range m, ∑ j ∈ Finset.range m, dist (Q^[l] u) (Q^[j] v) :=
            Finset.sum_comm
        _ = ∑ _l ∈ Finset.range m, ∑ j ∈ Finset.range m, dist u (Q^[j] v) :=
            Finset.sum_congr rfl fun l _ ↦
              linearIsometry_orbit_sum_dist_eq Q hm1 hQsum id u v l
        _ = ∑ _j ∈ Finset.range m, ((m : ℝ) * ‖v‖) := by simp [hsum_dist]
    have htri_each (j : ℕ) : (m : ℝ) * ‖v‖ ≤ ∑ l ∈ Finset.range m, ‖Q^[j] v - Q^[l] u‖ := by
      calc (m : ℝ) * ‖v‖ = ‖(m : ℝ) • Q^[j] v‖ := by
            rw [norm_smul, Real.norm_of_nonneg hm_pos.le, norm_linearIsometry_iterate]
        _ = ‖∑ l ∈ Finset.range m, (Q^[j] v - Q^[l] u)‖ := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, hQsum u, sub_zero,
              ← Nat.cast_smul_eq_nsmul ℝ]
        _ ≤ ∑ l ∈ Finset.range m, ‖Q^[j] v - Q^[l] u‖ := norm_sum_le _ _
    have hrow0 : ∑ l ∈ Finset.range m, ‖v - Q^[l] u‖ = (m : ℝ) * ‖v‖ := by
      have hall := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ htri_each j)).mp hdouble.symm
      simpa using (hall 0 (Finset.mem_range.mpr hm1)).symm
    let e : H := ‖v‖⁻¹ • v
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_norm.ne']
    have hev : ‖v‖ • e = v := by simp [e, smul_smul, hv_norm.ne']
    have he_inner : ⟪e, v⟫_ℝ = ‖v‖ := by
      calc ⟪e, v⟫_ℝ = ⟪e, ‖v‖ • e⟫_ℝ := by rw [hev]
        _ = ‖v‖ * ‖e‖ ^ 2 := by rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        _ = ‖v‖ := by rw [he_norm, one_pow, mul_one]
    have hinner_sum : ∑ l ∈ Finset.range m, ⟪e, v - Q^[l] u⟫_ℝ = (m : ℝ) * ‖v‖ := by
      rw [← inner_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, hQsum u,
        sub_zero, ← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_right, he_inner]
    have hinner_le (l : ℕ) : ⟪e, v - Q^[l] u⟫_ℝ ≤ ‖v - Q^[l] u‖ := by
      simpa [he_norm] using real_inner_le_norm e (v - Q^[l] u)
    have hinner_eq (l : ℕ) (hl : l ∈ Finset.range m) : ⟪e, v - Q^[l] u⟫_ℝ = ‖v - Q^[l] u‖ :=
      (Finset.sum_eq_sum_iff_of_le (fun k _ ↦ hinner_le k)).mp
        (hinner_sum.trans hrow0.symm) l hl
    let c : ℕ → ℝ := fun l ↦ ⟪e, Q^[l] u⟫_ℝ
    have hcol (l : ℕ) (hl : l ∈ Finset.range m) : Q^[l] u = c l • e := by
      have hsq : ‖(v - Q^[l] u) - ‖v - Q^[l] u‖ • e‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, hinner_eq l hl, norm_smul,
          Real.norm_of_nonneg (norm_nonneg _), he_norm, mul_one]
        ring
      have hdiff : v - Q^[l] u = ‖v - Q^[l] u‖ • e :=
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      have hql : Q^[l] u = (‖v‖ - ‖v - Q^[l] u‖) • e := by
        calc Q^[l] u = v - (v - Q^[l] u) := by abel
          _ = ‖v‖ • e - ‖v - Q^[l] u‖ • e := by nth_rw 1 [hdiff, ← hev]
          _ = (‖v‖ - ‖v - Q^[l] u‖) • e := (sub_smul _ _ _).symm
      have hc : c l = ‖v‖ - ‖v - Q^[l] u‖ := by
        dsimp only [c]
        nth_rw 1 [hql]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one]
      rwa [← hc] at hql
    have hpm (l : ℕ) (hl : l ∈ Finset.range m) : c l = ‖u‖ ∨ c l = -‖u‖ := by
      have hnorm_c : |c l| = ‖u‖ := by
        rw [← norm_linearIsometry_iterate Q l u, hcol l hl, norm_smul, he_norm, mul_one,
          Real.norm_eq_abs]
      exact (abs_eq (norm_nonneg u)).mp hnorm_c
    let S := (Finset.range m).filter (fun l ↦ c l = ‖u‖)
    let S' := (Finset.range m).filter (fun l ↦ ¬ c l = ‖u‖)
    have hcsum : ∑ l ∈ Finset.range m, c l = 0 := by
      simp only [c, ← inner_sum, hQsum u, inner_zero_right]
    have hsplit : ∑ l ∈ Finset.range m, c l = ((S.card : ℝ) - (S'.card : ℝ)) * ‖u‖ := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m) (fun l ↦ c l = ‖u‖) c]
      have hs1 : ∑ l ∈ S, c l = (S.card : ℝ) * ‖u‖ := by
        rw [Finset.sum_congr rfl fun l hl ↦ (Finset.mem_filter.mp hl).2,
          Finset.sum_const, nsmul_eq_mul]
      have hs2 : ∑ l ∈ S', c l = (S'.card : ℝ) * (-‖u‖) := by
        rw [Finset.sum_congr rfl fun l hl ↦
            (hpm l (Finset.mem_filter.mp hl).1).resolve_left (Finset.mem_filter.mp hl).2,
          Finset.sum_const, nsmul_eq_mul]
      rw [hs1, hs2]; ring
    have hcard_eq : (S.card : ℝ) = (S'.card : ℝ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp (hsplit.symm.trans hcsum)).resolve_right
        (norm_ne_zero_iff.mpr hu_ne))
    have hnat_eq : S.card = S'.card := Nat.cast_injective hcard_eq
    have hcard_sum : S.card + S'.card = m := by
      simpa [S, S'] using
        Finset.card_filter_add_card_filter_not (s := Finset.range m) (fun l ↦ c l = ‖u‖)
    rcases hm with ⟨r, rfl⟩
    omega

private noncomputable def matrixOrthogonalToLinearIsometry {D : ℕ}
    (Q : Matrix (Fin D) (Fin D) ℝ) (hQ : Q.transpose * Q = 1) :
    EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D) where
  toLinearMap := Q.toEuclideanLin
  norm_map' x := by
    have hsq : ‖Q.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, ← LinearMap.comp_apply,
        ← Matrix.toLpLin_mul_same, hQ, Matrix.toLpLin_one, LinearMap.id_apply]
    nlinarith [norm_nonneg (Q.toEuclideanLin x), norm_nonneg x]

private lemma matrix_orbit_sum_eq_zero {D m : ℕ} (Q : Matrix (Fin D) (Fin D) ℝ)
    (hQ : Q.transpose * Q = 1) (hQsum : ∑ j ∈ Finset.range m, Q ^ j = 0)
    (u : EuclideanSpace ℝ (Fin D)) :
    ∑ j ∈ Finset.range m, (matrixOrthogonalToLinearIsometry Q hQ)^[j] u = 0 := by
  have hiter (j : ℕ) :
      (matrixOrthogonalToLinearIsometry Q hQ)^[j] u = (Q ^ j).toEuclideanLin u := by
    induction j generalizing u with
    | zero => simp [matrixOrthogonalToLinearIsometry]
    | succ j ih =>
        rw [Function.iterate_succ_apply', ih, pow_succ']
        change (Matrix.toLpLin 2 2 Q) ((Matrix.toLpLin 2 2 (Q ^ j)) u) =
          (Matrix.toLpLin 2 2 (Q * Q ^ j)) u
        rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  simp_rw [hiter]
  have hlin : (∑ j ∈ Finset.range m, (Q ^ j).toEuclideanLin u) =
      (∑ j ∈ Finset.range m, Q ^ j).toEuclideanLin u := by
    rw [← LinearMap.sum_apply]
    change (∑ j ∈ Finset.range m, Matrix.toEuclideanLin (Q ^ j)) u =
      Matrix.toEuclideanLin (∑ j ∈ Finset.range m, Q ^ j) u
    rw [← map_sum Matrix.toEuclideanLin]
  rw [hlin, hQsum, map_zero, LinearMap.zero_apply]

/-- Existence of a Fréchet mean at `z` for probability measures on `EuclideanSpace ℝ (Fin D)`
invariant under an orthogonal matrix `Q` satisfying `∑ j ∈ Finset.range m, Q ^ j = 0`. -/
theorem isGeneralFrechetMean_of_matrix_rotationInvariant {D m : ℕ}
    (Q : Matrix (Fin D) (Fin D) ℝ) (hQ : Q.transpose * Q = 1)
    {P : Measure (EuclideanSpace ℝ (Fin D))} {z : EuclideanSpace ℝ (Fin D)}
    (hP_inv : Measure.map (fun y ↦ Q.toEuclideanLin (y - z) + z) P = P) (hm : 1 ≤ m)
    (hQsum : ∑ j ∈ Finset.range m, Q ^ j = 0) {ψ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici 0) ψ) (hmono : MonotoneOn ψ (Ici 0))
    (hint : ∀ x : EuclideanSpace ℝ (Fin D), Integrable (fun y ↦ ψ (dist x y)) P) :
    IsGeneralFrechetMean P (fun u v ↦ ψ (dist u v)) z :=
  isGeneralFrechetMean_of_rotationInvariant (matrixOrthogonalToLinearIsometry Q hQ) hP_inv hm
    (matrix_orbit_sum_eq_zero Q hQ hQsum) hconv hmono hint

/-- Matrix uniqueness repair 1: for strictly convex, strictly increasing `ψ` on `[0, ∞)`, `z` is
the unique Fréchet mean on `EuclideanSpace ℝ (Fin D)`. -/
theorem eq_of_isGeneralFrechetMean_of_matrix_rotationInvariant_strictConvex {D m : ℕ}
    (Q : Matrix (Fin D) (Fin D) ℝ) (hQ : Q.transpose * Q = 1)
    {P : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure P]
    {z : EuclideanSpace ℝ (Fin D)}
    (hP_inv : Measure.map (fun y ↦ Q.toEuclideanLin (y - z) + z) P = P) (hm : 1 ≤ m)
    (hQsum : ∑ j ∈ Finset.range m, Q ^ j = 0) {ψ : ℝ → ℝ}
    (hstrictConv : StrictConvexOn ℝ (Ici 0) ψ) (hstrictMono : StrictMonoOn ψ (Ici 0))
    {x : EuclideanSpace ℝ (Fin D)} (hx : IsGeneralFrechetMean P (fun u v ↦ ψ (dist u v)) x) :
    x = z :=
  eq_of_isGeneralFrechetMean_of_rotationInvariant_strictConvex
    (matrixOrthogonalToLinearIsometry Q hQ) hP_inv hm (matrix_orbit_sum_eq_zero Q hQ hQsum)
    hstrictConv hstrictMono hx

/-- Matrix uniqueness repair 2: for odd `m`, convex and strictly increasing `ψ` on `[0, ∞)`
already yields uniqueness of the Fréchet mean at `z` on `EuclideanSpace ℝ (Fin D)`. -/
theorem eq_of_isGeneralFrechetMean_of_matrix_rotationInvariant_odd {D m : ℕ}
    (Q : Matrix (Fin D) (Fin D) ℝ) (hQ : Q.transpose * Q = 1)
    {P : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure P]
    {z : EuclideanSpace ℝ (Fin D)}
    (hP_inv : Measure.map (fun y ↦ Q.toEuclideanLin (y - z) + z) P = P) (hm : Odd m)
    (hQsum : ∑ j ∈ Finset.range m, Q ^ j = 0) {ψ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici 0) ψ) (hstrictMono : StrictMonoOn ψ (Ici 0))
    {x : EuclideanSpace ℝ (Fin D)} (hx : IsGeneralFrechetMean P (fun u v ↦ ψ (dist u v)) x) :
    x = z :=
  eq_of_isGeneralFrechetMean_of_rotationInvariant_odd
    (matrixOrthogonalToLinearIsometry Q hQ) hP_inv hm (matrix_orbit_sum_eq_zero Q hQ hQsum)
    hconv hstrictMono hx

/-! ### Equilateral Triangle Witness for All Power Exponents `α ≥ 1` -/

/-- First vertex `(0, 3)` of the symmetric equilateral triangle in `ℝ²`. -/
noncomputable def fermatTrianglePoint1 : EuclideanSpace ℝ (Fin 2) := !₂[0, 3]
/-- Definitional expansion of `fermatTrianglePoint1`. -/
theorem fermatTrianglePoint1_def : fermatTrianglePoint1 = !₂[0, 3] := by rfl

/-- Second vertex `(-√3, 0)` of the symmetric equilateral triangle in `ℝ²`. -/
noncomputable def fermatTrianglePoint2 : EuclideanSpace ℝ (Fin 2) := !₂[-√3, 0]
/-- Definitional expansion of `fermatTrianglePoint2`. -/
theorem fermatTrianglePoint2_def : fermatTrianglePoint2 = !₂[-√3, 0] := by rfl

/-- Third vertex `(√3, 0)` of the symmetric equilateral triangle in `ℝ²`. -/
noncomputable def fermatTrianglePoint3 : EuclideanSpace ℝ (Fin 2) := !₂[√3, 0]
/-- Definitional expansion of `fermatTrianglePoint3`. -/
theorem fermatTrianglePoint3_def : fermatTrianglePoint3 = !₂[√3, 0] := by rfl

/-- Shared Fréchet mean `(0, 1)` of the equilateral triangle for every `α ≥ 1`. -/
noncomputable def fermatTriangleCenter : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
/-- Definitional expansion of `fermatTriangleCenter`. -/
theorem fermatTriangleCenter_def : fermatTriangleCenter = !₂[0, 1] := by rfl

/-- Uniform three-point empirical probability measure on the vertices of the equilateral
triangle. -/
noncomputable def fermatTriangleMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 3 : ℝ≥0∞) • (Measure.dirac fermatTrianglePoint1 +
    Measure.dirac fermatTrianglePoint2 + Measure.dirac fermatTrianglePoint3)

/-- Definitional expansion of `fermatTriangleMeasure`. -/
theorem fermatTriangleMeasure_def : fermatTriangleMeasure = (1 / 3 : ℝ≥0∞) •
    (Measure.dirac fermatTrianglePoint1 + Measure.dirac fermatTrianglePoint2 +
      Measure.dirac fermatTrianglePoint3) := by rfl

private lemma isProbabilityMeasure_fermatTriangleMeasure :
    IsProbabilityMeasure fermatTriangleMeasure := by
  refine ⟨?_⟩
  rw [fermatTriangleMeasure_def, smul_apply, add_apply, add_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ,
    Measure.dirac_apply' _ MeasurableSet.univ]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- At the equilateral configuration `a₁ = (0, 3)`, `a₂ = (-√3, 0)`, `a₃ = (√3, 0)`, the center
`z = (0, 1)` is the unique `α`-power Fréchet mean for every `α ≥ 1`. -/
theorem fermatTriangle_isGeneralFrechetMean_and_unique {α : ℝ} (hα : 1 ≤ α) :
    IsGeneralFrechetMean fermatTriangleMeasure (fun u v ↦ dist u v ^ α) fermatTriangleCenter ∧
      ∀ w : EuclideanSpace ℝ (Fin 2),
        IsGeneralFrechetMean fermatTriangleMeasure (fun u v ↦ dist u v ^ α) w →
          w = fermatTriangleCenter := by
  have : IsProbabilityMeasure fermatTriangleMeasure := isProbabilityMeasure_fermatTriangleMeasure
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![-1 / 2, -(√3 / 2); √3 / 2, -1 / 2]
  have hmul3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hQ_orth : Q.transpose * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hmul3]
  have hQ_sum : ∑ j ∈ Finset.range 3, Q ^ j = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
      pow_two]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q] <;> nlinarith [hmul3]
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ Q.toEuclideanLin (y - fermatTriangleCenter) + fermatTriangleCenter
  have hg_meas : Measurable g :=
    ((Q.toEuclideanLin.continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)).add continuous_const).measurable
  have hg1 : g fermatTrianglePoint1 = fermatTrianglePoint2 := by
    ext i; fin_cases i <;>
      simp [g, fermatTrianglePoint1_def, fermatTrianglePoint2_def, fermatTriangleCenter_def,
        Q, Matrix.toLpLin_apply] <;> ring
  have hg2 : g fermatTrianglePoint2 = fermatTrianglePoint3 := by
    ext i; fin_cases i <;>
      simp [g, fermatTrianglePoint2_def, fermatTrianglePoint3_def, fermatTriangleCenter_def,
        Q, Matrix.toLpLin_apply] <;> nlinarith [hmul3]
  have hg3 : g fermatTrianglePoint3 = fermatTrianglePoint1 := by
    ext i; fin_cases i <;>
      simp [g, fermatTrianglePoint3_def, fermatTrianglePoint1_def, fermatTriangleCenter_def,
        Q, Matrix.toLpLin_apply] <;> nlinarith [hmul3]
  have hP_inv : Measure.map g fermatTriangleMeasure = fermatTriangleMeasure := by
    rw [fermatTriangleMeasure_def, Measure.map_smul (1 / 3 : ℝ≥0∞) hg_meas.aemeasurable,
      Measure.map_add _ _ hg_meas, Measure.map_add _ _ hg_meas,
      Measure.map_dirac fermatTrianglePoint1, Measure.map_dirac fermatTrianglePoint2,
      Measure.map_dirac fermatTrianglePoint3, hg1, hg2, hg3]
    congr 1; abel
  have hint : ∀ x : EuclideanSpace ℝ (Fin 2),
      Integrable (fun y ↦ dist x y ^ α) fermatTriangleMeasure := fun x ↦ by
    rw [fermatTriangleMeasure_def]
    refine (((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).add_measure
      (integrable_dirac (by simp))).smul_measure (by norm_num)
  have hconv : ConvexOn ℝ (Ici 0) (fun r : ℝ ↦ r ^ α) := convexOn_rpow hα
  have hmono : StrictMonoOn (fun r : ℝ ↦ r ^ α) (Ici 0) :=
    Real.strictMonoOn_rpow_Ici_of_exponent_pos (by linarith)
  exact ⟨isGeneralFrechetMean_of_matrix_rotationInvariant Q hQ_orth hP_inv (by norm_num)
      hQ_sum hconv hmono.monotoneOn hint,
    fun w hw ↦ eq_of_isGeneralFrechetMean_of_matrix_rotationInvariant_odd Q hQ_orth hP_inv
      ⟨1, rfl⟩ hQ_sum hconv hmono hw⟩

end RotationPolygon

end Papers.arxiv_2211_17155

end
