module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Heydari, Kazuo Muroi, "Circular
   Figures in Elamite Mathematics", arXiv:2212.12423 (v1), https://arxiv.org/abs/2212.12423.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic
public import Papers.arxiv_2212_12423.Polyarcs

import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Planar Disk-Wedge Intersection Area and Measure Helpers

Planar Lebesgue measure (`volume.real`) isometry invariance, convex-hull and null-set helpers,
and the exact area formulas `measureReal_closedBall_inter_planarWedge` and
`measureReal_closedBall_inter_halfPlane_nonneg` for the intersection of an off-center closed disk
with `planarWedge` or a half-plane, supporting `\S 2`–`\S 3` of Nasser Heydari and Kazuo Muroi,
*Circular Figures in Elamite Mathematics* (`arXiv:2212.12423v1`).
-/

public section

namespace Papers.arxiv_2212_12423

open EuclideanGeometry MeasureTheory Metric Polygon Set
open scoped Pointwise Real RealInnerProductSpace

/-! ### Section 1: Isometry Invariance and Planar Measure Helpers -/

section MeasureHelpers

/-- Planar Lebesgue `volume.real` is invariant under counterclockwise rotation `planarRot θ`. -/
theorem volume_real_planarRot_image (θ : ℝ) (s : Set (EuclideanSpace ℝ (Fin 2))) :
    volume.real (EuclideanGeometry.planarRot θ '' s) = volume.real s := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (EuclideanGeometry.planarRot θ).symm.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    (EuclideanGeometry.planarRot θ).symm.measurePreserving
  have himg : EuclideanGeometry.planarRot θ '' s = e ⁻¹' s :=
    (EuclideanGeometry.planarRot θ).toEquiv.image_eq_preimage_symm s
  rw [Measure.real_def, Measure.real_def, himg, hmp.measure_preimage_equiv s]

/-- Planar Lebesgue `volume.real` is invariant under translation `p ↦ c + p`. -/
theorem volume_real_vadd_image (c : EuclideanSpace ℝ (Fin 2))
    (s : Set (EuclideanSpace ℝ (Fin 2))) :
    volume.real ((fun p ↦ c + p) '' s) = volume.real s := by
  have himg : (fun p ↦ c + p) '' s = c +ᵥ s := rfl
  rw [Measure.real_def, Measure.real_def, himg, measure_vadd]

/-- Planar Lebesgue `volume.real` is invariant under rigid motion `p ↦ c + planarRot θ p`. -/
theorem measureReal_vadd_planarRot_image (c : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (s : Set (EuclideanSpace ℝ (Fin 2))) :
    volume.real ((fun p ↦ c + EuclideanGeometry.planarRot θ p) '' s) = volume.real s := by
  have himg : (fun p ↦ c + EuclideanGeometry.planarRot θ p) '' s =
      (fun p ↦ c + p) '' (EuclideanGeometry.planarRot θ '' s) := by
    rw [Set.image_image]
  rw [himg, volume_real_vadd_image, volume_real_planarRot_image]

/-- A nontrivial linear equation `a * p 0 + b * p 1 = 0` defines a Lebesgue-null line in `ℝ²`. -/
lemma volume_ker_linear_eq_zero {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    volume {p : EuclideanSpace ℝ (Fin 2) | a * p 0 + b * p 1 = 0} = 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ a * p 0 + b * p 1
      map_add' := fun p q ↦ by simp; ring
      map_smul' := fun r p ↦ by simp; ring }
  refine Measure.addHaar_submodule volume (LinearMap.ker L) fun htop ↦ ?_
  rcases h with ha | hb
  · have hmem : planarPoint 1 0 ∈ LinearMap.ker L := htop.symm ▸ Submodule.mem_top
    have : a * 1 + b * 0 = 0 := by
      simpa [L, planarPoint_apply_zero, planarPoint_apply_one] using hmem
    exact ha (by linarith)
  · have hmem : planarPoint 0 1 ∈ LinearMap.ker L := htop.symm ▸ Submodule.mem_top
    have : a * 0 + b * 1 = 0 := by
      simpa [L, planarPoint_apply_zero, planarPoint_apply_one] using hmem
    exact hb (by linarith)

/-- Finite additivity of `volume.real` for two finite-measure sets with null intersection. -/
lemma measureReal_union_of_inter_null {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hBm : MeasurableSet B) (hA : volume A ≠ ⊤) (hB : volume B ≠ ⊤)
    (hAB : volume (A ∩ B) = 0) :
    volume.real (A ∪ B) = volume.real A + volume.real B := by
  have h := measure_union_add_inter A hBm (μ := volume)
  rw [hAB, add_zero] at h
  rw [Measure.real_def, Measure.real_def, Measure.real_def, h, ENNReal.toReal_add hA hB]

/-- Finite additivity of `volume.real` over a `Finset` of measurable sets with pairwise null
intersections. -/
lemma measureReal_biUnion_of_inter_null {ι : Type*} (s : Finset ι)
    (f : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (hm : ∀ i ∈ s, MeasurableSet (f i)) (hfin : ∀ i ∈ s, volume (f i) ≠ ⊤)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → volume (f i ∩ f j) = 0) :
    volume.real (⋃ i ∈ s, f i) = ∑ i ∈ s, volume.real (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have hm_t : ∀ i ∈ t, MeasurableSet (f i) := fun i hi ↦ hm i (Finset.mem_insert_of_mem hi)
    have hfin_t : ∀ i ∈ t, volume (f i) ≠ ⊤ := fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hdisj_t : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → volume (f i ∩ f j) = 0 :=
      fun i hi j hj hij ↦ hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
    have hmt : MeasurableSet (⋃ i ∈ t, f i) := Finset.measurableSet_biUnion t hm_t
    have hfint : volume (⋃ i ∈ t, f i) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr hfin_t) (measure_biUnion_finset_le t f)
    have hinter : volume (f a ∩ ⋃ i ∈ t, f i) = 0 := by
      rw [Set.inter_iUnion₂]
      refine (measure_biUnion_null_iff t.countable_toSet).mpr fun i hi ↦
        hdisj a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi) (fun h ↦ hat (h ▸ hi))
    rw [measureReal_union_of_inter_null hmt (hfin a (Finset.mem_insert_self a t)) hfint hinter,
      ih hm_t hfin_t hdisj_t]

/-- Convexity of the angular cone `{p | ‖p - s‖ * c ≤ ⟪u, p - s⟫}` for `0 ≤ c`. -/
lemma convex_cone (s u : EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : 0 ≤ c) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | ‖p - s‖ * c ≤ ⟪u, p - s⟫} := by
  intro p hp q hq a b ha hb hab
  have hsub : (a • p + b • q) - s = a • (p - s) + b • (q - s) := by
    calc (a • p + b • q) - s = (a • p + b • q) - (a + b) • s := by rw [hab, one_smul]
      _ = a • (p - s) + b • (q - s) := by rw [add_smul, smul_sub, smul_sub]; abel
  change ‖(a • p + b • q) - s‖ * c ≤ ⟪u, (a • p + b • q) - s⟫
  rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
  have htri : ‖a • (p - s) + b • (q - s)‖ ≤ a * ‖p - s‖ + b * ‖q - s‖ := by
    calc ‖a • (p - s) + b • (q - s)‖ ≤ ‖a • (p - s)‖ + ‖b • (q - s)‖ := norm_add_le _ _
      _ = a * ‖p - s‖ + b * ‖q - s‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  nlinarith [mul_le_mul_of_nonneg_right htri hc,
    show ‖p - s‖ * c ≤ ⟪u, p - s⟫ from hp, show ‖q - s‖ * c ≤ ⟪u, q - s⟫ from hq]

/-- Convexity of a closed linear half-space `{p | a * p 0 + b * p 1 ≤ c}` in `ℝ²`. -/
lemma convex_halfspace (a b c : ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | a * p 0 + b * p 1 ≤ c} := by
  intro p hp q hq u v hu hv huv
  have hp' : a * p 0 + b * p 1 ≤ c := hp
  have hq' : a * q 0 + b * q 1 ≤ c := hq
  change a * (u • p + v • q) 0 + b * (u • p + v • q) 1 ≤ c
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : u * (a * p 0 + b * p 1) ≤ u * c := mul_le_mul_of_nonneg_left hp' hu
  have h2 : v * (a * q 0 + b * q 1) ≤ v * c := mul_le_mul_of_nonneg_left hq' hv
  have h3 : u * c + v * c = c := by rw [← add_mul, huv, one_mul]
  linarith

/-- Nonnegative barycentric combination of three points lies in their convex hull. -/
lemma mem_convexHull_triple {p₀ p₁ p₂ p : EuclideanSpace ℝ (Fin 2)}
    {a b w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w) (hsum : a + b + w = 1)
    (hp : a • p₀ + b • p₁ + w • p₂ = p) :
    p ∈ convexHull ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have h0 : p₀ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp)
  have h1 : p₁ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp)
  have h2 : p₂ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp)
  by_cases hbw : b + w = 0
  · subst hp
    simpa [show b = 0 by linarith, show w = 0 by linarith, show a = 1 by linarith] using h0
  · have hbw_pos : 0 < b + w := lt_of_le_of_ne (by linarith) (Ne.symm hbw)
    have hq := convex_convexHull ℝ _ h1 h2 (div_nonneg hb hbw_pos.le) (div_nonneg hw hbw_pos.le)
      (by field_simp [hbw])
    have hcomb := convex_convexHull ℝ _ h0 hq ha hbw_pos.le (by linarith)
    have heq : a • p₀ + (b + w) • ((b / (b + w)) • p₁ + (w / (b + w)) • p₂) = p := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbw, mul_div_cancel₀ _ hbw,
        ← add_assoc, hp]
    rwa [heq] at hcomb

/-- Planar Lebesgue area of a non-degenerate triangle via the shoelace determinant. -/
lemma measureReal_convexHull_triangle {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    volume.real (convexHull ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2)))) =
      2⁻¹ * |(p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)| := by
  let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![p₀, p₁, p₂]
  let poly : Polygon (EuclideanSpace ℝ (Fin 2)) 3 := ⟨pts⟩
  have hpoly_area : poly.signedArea stdPlaneOrientation =
      2⁻¹ * ((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)) := by
    rw [← Polygon.orientedArea_map_ofLp_eq_signedArea, Polygon.orientedArea_eq_sum]
    simp [poly, pts, Fin.sum_univ_three]
    ring
  have hform : stdPlaneOrientation.areaForm (pts 1 -ᵥ pts 0) (pts 2 -ᵥ pts 0) =
      (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) := by
    have hs := Polygon.signedArea_three stdPlaneOrientation poly
    change poly.signedArea stdPlaneOrientation =
      2⁻¹ * stdPlaneOrientation.areaForm (pts 1 -ᵥ pts 0) (pts 2 -ᵥ pts 0) at hs
    linarith
  have hind : AffineIndependent ℝ pts := by
    rw [← stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent]
    change stdPlaneOrientation.areaForm (pts 1 -ᵥ pts 0) (pts 2 -ᵥ pts 0) ≠ 0
    rw [hform]; exact hdet
  let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨pts, hind⟩
  have hrange : Set.range t.points = {p₀, p₁, p₂} := by
    ext z
    simp only [t, pts, Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Set.mem_insert_iff, Set.mem_singleton_iff, IsEmpty.exists_iff, or_false]
    tauto
  rw [← hrange, t.measureReal_convexHull_eq_abs_signedArea]
  change |poly.signedArea stdPlaneOrientation| = _
  rw [hpoly_area, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]

/-- Polar representation `p = ‖p‖ • unitDir φ` for any point in `EuclideanSpace ℝ (Fin 2)`. -/
lemma exists_polar_unitDir (p : EuclideanSpace ℝ (Fin 2)) :
    ∃ φ : ℝ, p = ‖p‖ • unitDir φ := by
  by_cases hp : p = 0
  · exact ⟨0, by simp [hp]⟩
  · refine ⟨Real.arctan2 (p 1) (p 0), ?_⟩
    have hnorm : ‖p‖ = Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg p), norm_sq_fin2]
    ext i; fin_cases i
    · simp [unitDir_apply_zero, hnorm, Real.norm_mul_cos_arctan2]
    · simp [unitDir_apply_one, hnorm, Real.norm_mul_sin_arctan2]

/-- Vertex formula for `Polygon.regular n c R θ₀ k` in terms of `unitDir`. -/
lemma regular_apply_eq (n : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (R θ₀ : ℝ) (k : Fin n) :
    Polygon.regular n c R θ₀ k = c + R • unitDir (θ₀ + 2 * Real.pi * (k : ℕ) / n) := by
  ext i; fin_cases i <;>
    simp [Polygon.regular_apply, unitDir_apply_zero, unitDir_apply_one, add_comm]

/-- Decomposition of `Polygon.regular n c R θ₀ k` as translation plus rotation of the standard
regular `n`-gon. -/
lemma regular_eq_vadd_planarRot (n : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (R θ₀ : ℝ)
    (k : Fin n) :
    Polygon.regular n c R θ₀ k = c + planarRot θ₀ (Polygon.regular n 0 R 0 k) := by
  rw [regular_apply_eq, regular_apply_eq, zero_add, map_smul, planarRot_unitDir, zero_add]

/-- Chord-length identity `‖unitDir α - unitDir β‖ = 2 * |Real.sin ((α - β) / 2)|`. -/
lemma norm_sub_unitDir (α β : ℝ) :
    ‖unitDir α - unitDir β‖ = 2 * |Real.sin ((α - β) / 2)| := by
  have hsq : ‖unitDir α - unitDir β‖ ^ 2 = (2 * |Real.sin ((α - β) / 2)|) ^ 2 := by
    rw [norm_sub_sq_real, norm_unitDir, norm_unitDir, inner_unitDir_unitDir, mul_pow, sq_abs]
    have hcos := Real.cos_two_mul' ((α - β) / 2)
    rw [show 2 * ((α - β) / 2) = α - β by ring] at hcos
    nlinarith [Real.sin_sq_add_cos_sq ((α - β) / 2)]
  nlinarith [norm_nonneg (unitDir α - unitDir β), abs_nonneg (Real.sin ((α - β) / 2))]

end MeasureHelpers

/-! ### Section 2: Disk-Wedge Intersection Area Primitive -/

section PlanarWedgeArea

/-- Symmetric angular wedge of half-angle `φ` centered on the positive horizontal axis in
`EuclideanSpace ℝ (Fin 2)`: `{p | ‖p‖ * Real.cos φ ≤ p 0}`. -/
def planarWedge (φ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ‖p‖ * Real.cos φ ≤ p 0}

/-- Definitional unfolding of `planarWedge`. -/
theorem planarWedge_def (φ : ℝ) : planarWedge φ = {p | ‖p‖ * Real.cos φ ≤ p 0} := by rfl

/-- Membership characterization for `planarWedge`. -/
@[simp]
theorem mem_planarWedge_iff (φ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ planarWedge φ ↔ ‖p‖ * Real.cos φ ≤ p 0 := by rfl

/-- At half-angle `π / 2`, `planarWedge (Real.pi / 2)` is the closed right half-plane
`{p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0}`. -/
theorem planarWedge_pi_div_two :
    planarWedge (Real.pi / 2) = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0} := by
  ext p
  simp only [mem_planarWedge_iff, Real.cos_pi_div_two, mul_zero, Set.mem_ofPred_eq]

private lemma isClosed_planarWedge (φ : ℝ) : IsClosed (planarWedge φ) := by
  rw [planarWedge_def]
  exact isClosed_le (continuous_norm.mul continuous_const) (PiLp.continuous_apply 2 _ 0)

private lemma mem_planarWedge_iff_coords {φ : ℝ} (hφ0 : 0 < φ) (hφ : φ ≤ Real.pi / 2)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ planarWedge φ ↔ 0 ≤ p 0 ∧ |p 1| * Real.cos φ ≤ p 0 * Real.sin φ := by
  have hcos : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hφ⟩
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  rw [mem_planarWedge_iff]
  constructor
  · intro hp
    have hx : 0 ≤ p 0 := le_trans (mul_nonneg (norm_nonneg p) hcos) hp
    refine ⟨hx, ?_⟩
    have hsq : (p 0 ^ 2 + p 1 ^ 2) * Real.cos φ ^ 2 ≤ p 0 ^ 2 := by
      rw [← norm_sq_fin2, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg p) hcos) hp 2
    have hsq2 : (|p 1| * Real.cos φ) ^ 2 ≤ (p 0 * Real.sin φ) ^ 2 := by
      rw [mul_pow, sq_abs, mul_pow]; nlinarith [Real.sin_sq_add_cos_sq φ]
    nlinarith [mul_nonneg (abs_nonneg (p 1)) hcos, mul_nonneg hx hsin.le]
  · rintro ⟨hx, hy⟩
    have hsq : (‖p‖ * Real.cos φ) ^ 2 ≤ p 0 ^ 2 := by
      rw [mul_pow, norm_sq_fin2]
      have hy2 := pow_le_pow_left₀ (mul_nonneg (abs_nonneg (p 1)) hcos) hy 2
      rw [mul_pow, sq_abs, mul_pow] at hy2
      nlinarith [Real.sin_sq_add_cos_sq φ]
    nlinarith [mul_nonneg (norm_nonneg p) hcos]

private lemma mem_sector_centered_iff {d r xv yv β : ℝ} (hr : 0 < r) (hβ0 : 0 < β)
    (hβ_lt : β < Real.pi / 2) (hsinβ : Real.sin β = yv / r) (hcosβ : Real.cos β = (xv + d) / r)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ annularSector (planarPoint (-d) 0) 0 r 0 (2 * β) ↔
      (p 0 + d) ^ 2 + p 1 ^ 2 ≤ r ^ 2 ∧ 0 ≤ p 0 + d ∧ (xv + d) * |p 1| ≤ yv * (p 0 + d) := by
  set C := planarPoint (-d) 0
  rw [mem_annularSector_iff, show 2 * β / 2 = β by ring]
  have hsub0 : (p - C) 0 = p 0 + d := by simp [C, planarPoint_apply_zero, sub_neg_eq_add]
  have hsub1 : (p - C) 1 = p 1 := by simp [C, planarPoint_apply_one]
  have hdist_sq : dist p C ^ 2 = (p 0 + d) ^ 2 + p 1 ^ 2 := by
    rw [dist_eq_norm, norm_sq_fin2, hsub0, hsub1]
  have hinner : ⟪unitDir 0, p - C⟫ = p 0 + d := by
    rw [inner_fin2, unitDir_apply_zero, unitDir_apply_one, Real.cos_zero, Real.sin_zero, hsub0,
      hsub1]; ring
  have hwedge := mem_planarWedge_iff_coords hβ0 hβ_lt.le (p - C)
  rw [mem_planarWedge_iff, hsub0, hsub1] at hwedge
  constructor
  · rintro ⟨_, hdist, hcone⟩
    have hcoords := hwedge.mp (hinner ▸ hcone)
    refine ⟨hdist_sq ▸ pow_le_pow_left₀ dist_nonneg hdist 2, hcoords.1, ?_⟩
    rw [hcosβ, hsinβ] at hcoords
    have hmul := mul_le_mul_of_nonneg_right hcoords.2 hr.le
    field_simp [hr.ne'] at hmul; linarith
  · rintro ⟨hsq, hxd, htri⟩
    refine ⟨dist_nonneg, by nlinarith [dist_nonneg (x := p) (y := C), hdist_sq], ?_⟩
    rw [hinner]
    refine hwedge.mpr ⟨hxd, ?_⟩
    rw [hcosβ, hsinβ, show |p 1| * ((xv + d) / r) = ((xv + d) * |p 1|) / r by ring,
      show (p 0 + d) * (yv / r) = (yv * (p 0 + d)) / r by ring]
    exact div_le_div_of_nonneg_right htri hr.le

private lemma planarWedge_sector_decomp {d r φ Rv β : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hφ0 : 0 < φ) (hφ : φ ≤ Real.pi / 2) (hRv : 0 < Rv)
    (hcircle : (Rv * Real.cos φ + d) ^ 2 + (Rv * Real.sin φ) ^ 2 = r ^ 2)
    (hβ0 : 0 < β) (hβ_lt : β < Real.pi / 2)
    (hsinβ : Real.sin β = Rv * Real.sin φ / r)
    (hcosβ : Real.cos β = (Rv * Real.cos φ + d) / r) :
    let C := planarPoint (-d) 0
    let xv := Rv * Real.cos φ
    let yv := Rv * Real.sin φ
    annularSector C 0 r 0 (2 * β) =
      (Metric.closedBall C r ∩ planarWedge φ ∪
        convexHull ℝ ({C, 0, planarPoint xv yv} : Set (EuclideanSpace ℝ (Fin 2)))) ∪
        convexHull ℝ ({C, 0, planarPoint xv (-yv)} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro C xv yv
  have hcos : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hφ⟩
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have hxv : 0 ≤ xv := mul_nonneg hRv.le hcos
  have hyv : 0 < yv := mul_pos hRv hsin
  set Sec := annularSector C 0 r 0 (2 * β)
  have hSec_iff := mem_sector_centered_iff hr hβ0 hβ_lt hsinβ hcosβ
  have hSec_conv : Convex ℝ Sec := by
    have hEq : Sec = Metric.closedBall C r ∩
        {p : EuclideanSpace ℝ (Fin 2) | ‖p - C‖ * Real.cos β ≤ ⟪unitDir 0, p - C⟫} := by
      ext p; simp [Sec, mem_annularSector_iff, dist_nonneg, show 2 * β / 2 = β by ring]
    rw [hEq]
    exact (convex_closedBall C r).inter
      (convex_cone C (unitDir 0) (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hβ_lt.le⟩))
  have hC_Sec : C ∈ Sec := by
    rw [hSec_iff]; simp [C, planarPoint_apply_zero, planarPoint_apply_one, hr.le]
  have h0_Sec : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Sec := by
    rw [hSec_iff]; simp only [PiLp.zero_apply, zero_add, abs_zero, mul_zero]
    exact ⟨by nlinarith, hd.le, by positivity⟩
  have hv_Sec : ∀ sgn : ℝ, |sgn| = 1 → planarPoint xv (sgn * yv) ∈ Sec := fun sgn hsgn ↦ by
    rw [hSec_iff]
    simp only [planarPoint_apply_zero, planarPoint_apply_one, abs_mul, hsgn, one_mul,
      abs_of_pos hyv, mul_pow]
    have hsgn2 : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn, one_pow]
    exact ⟨by nlinarith [hcircle, hsgn2], by linarith, le_of_eq (mul_comm _ _)⟩
  apply Set.Subset.antisymm
  · intro p hp
    by_cases hpS : p ∈ Metric.closedBall C r ∩ planarWedge φ
    · exact Or.inl (Or.inl hpS)
    · have hpSec := (hSec_iff p).mp hp
      have hnotW : ¬ (p ∈ planarWedge φ) := fun hpW ↦ hpS ⟨by
        rw [Metric.mem_closedBall]
        have : dist p C ^ 2 = (p 0 + d) ^ 2 + p 1 ^ 2 := by
          rw [dist_eq_norm, norm_sq_fin2]; simp [C, planarPoint_apply_zero, planarPoint_apply_one]
        nlinarith [dist_nonneg (x := p) (y := C), hpSec.1], hpW⟩
      rw [mem_planarWedge_iff_coords hφ0 hφ] at hnotW
      have hxy : yv * p 0 ≤ xv * |p 1| := by
        by_cases hx0 : 0 ≤ p 0
        · push Not at hnotW; have := hnotW hx0; dsimp only [xv, yv]; nlinarith
        · push Not at hx0; nlinarith [mul_nonneg hxv (abs_nonneg (p 1))]
      have hdyv : 0 < d * yv := mul_pos hd hyv
      set lC := (xv * |p 1| - yv * p 0) / (d * yv)
      set l0 := (yv * (p 0 + d) - (xv + d) * |p 1|) / (d * yv)
      set lv := |p 1| / yv
      have hlC : 0 ≤ lC := div_nonneg (by linarith) hdyv.le
      have hl0 : 0 ≤ l0 := div_nonneg (by linarith) hdyv.le
      have hlv : 0 ≤ lv := div_nonneg (abs_nonneg _) hyv.le
      have hsum : lC + l0 + lv = 1 := by
        dsimp only [lC, l0, lv]; field_simp [hd.ne', hyv.ne']; ring
      have hx_eq : lC * (-d) + lv * xv = p 0 := by
        dsimp only [lC, lv]; field_simp [hd.ne', hyv.ne']; ring
      by_cases hy : 0 ≤ p 1
      · left; right
        refine mem_convexHull_triple hlC hl0 hlv hsum ?_
        ext i; fin_cases i
        · change lC * C 0 + l0 * (0 : EuclideanSpace ℝ (Fin 2)) 0 +
            lv * (planarPoint xv yv) 0 = p 0
          simp only [PiLp.zero_apply, mul_zero, add_zero,
            show C 0 = -d from planarPoint_apply_zero (-d) 0,
            show (planarPoint xv yv) 0 = xv from planarPoint_apply_zero xv yv, hx_eq]
        · change lC * C 1 + l0 * (0 : EuclideanSpace ℝ (Fin 2)) 1 +
            lv * (planarPoint xv yv) 1 = p 1
          simp only [PiLp.zero_apply, mul_zero, add_zero, zero_add,
            show C 1 = 0 from planarPoint_apply_one (-d) 0,
            show (planarPoint xv yv) 1 = yv from planarPoint_apply_one xv yv, lv, abs_of_nonneg hy]
          field_simp [hyv.ne']
      · right; push Not at hy
        refine mem_convexHull_triple hlC hl0 hlv hsum ?_
        ext i; fin_cases i
        · change lC * C 0 + l0 * (0 : EuclideanSpace ℝ (Fin 2)) 0 +
            lv * (planarPoint xv (-yv)) 0 = p 0
          simp only [PiLp.zero_apply, mul_zero, add_zero,
            show C 0 = -d from planarPoint_apply_zero (-d) 0,
            show (planarPoint xv (-yv)) 0 = xv from planarPoint_apply_zero xv (-yv), hx_eq]
        · change lC * C 1 + l0 * (0 : EuclideanSpace ℝ (Fin 2)) 1 +
            lv * (planarPoint xv (-yv)) 1 = p 1
          simp only [PiLp.zero_apply, mul_zero, add_zero, zero_add,
            show C 1 = 0 from planarPoint_apply_one (-d) 0,
            show (planarPoint xv (-yv)) 1 = -yv from planarPoint_apply_one xv (-yv),
            lv, abs_of_neg hy]
          field_simp [hyv.ne']
  · refine Set.union_subset (Set.union_subset ?_ ?_) ?_
    · intro p ⟨hpB, hpW⟩
      rw [hSec_iff]
      have hdist_sq : (p 0 + d) ^ 2 + p 1 ^ 2 ≤ r ^ 2 := by
        have : dist p C ^ 2 = (p 0 + d) ^ 2 + p 1 ^ 2 := by
          rw [dist_eq_norm, norm_sq_fin2]; simp [C, planarPoint_apply_zero, planarPoint_apply_one]
        rw [← this]; exact pow_le_pow_left₀ dist_nonneg hpB 2
      have hW := (mem_planarWedge_iff_coords hφ0 hφ p).mp hpW
      refine ⟨hdist_sq, by linarith, ?_⟩
      by_cases hge : xv ≤ p 0
      · have hy_sq : p 1 ^ 2 ≤ yv ^ 2 := by nlinarith [show 0 < xv + d by linarith]
        have hy_le : |p 1| ≤ yv := by nlinarith [sq_abs (p 1), abs_nonneg (p 1)]
        nlinarith [abs_nonneg (p 1)]
      · push Not at hge
        have hxv_pos : 0 < xv := lt_of_le_of_lt hW.1 hge
        have hmul : xv * |p 1| ≤ yv * p 0 := by dsimp only [xv, yv]; nlinarith [hW.2]
        have hdiff : xv * ((xv + d) * |p 1| - yv * (p 0 + d)) ≤ 0 := by
          have hid : xv * ((xv + d) * |p 1| - yv * (p 0 + d)) =
              (xv + d) * (xv * |p 1| - yv * p 0) + d * yv * (p 0 - xv) := by ring
          have ht1 : (xv + d) * (xv * |p 1| - yv * p 0) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
          have ht2 : d * yv * (p 0 - xv) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
          linarith
        nlinarith
    · exact convexHull_min
        (by rintro z (rfl | rfl | rfl); exacts [hC_Sec, h0_Sec, by simpa using hv_Sec 1 (by simp)])
        hSec_conv
    · exact convexHull_min
        (by rintro z (rfl | rfl | rfl); exacts [hC_Sec, h0_Sec,
          by simpa using hv_Sec (-1) (by simp)])
        hSec_conv

private lemma volume_wedge_inter_tri_null {d r φ Rv sgn : ℝ} (hd : 0 < d) (hφ0 : 0 < φ)
    (hφ : φ ≤ Real.pi / 2) (hRv : 0 < Rv) (hsgn : sgn = 1 ∨ sgn = -1) :
    volume ((Metric.closedBall (planarPoint (-d) 0) r ∩ planarWedge φ) ∩
      convexHull ℝ ({planarPoint (-d) 0, 0,
        planarPoint (Rv * Real.cos φ) (sgn * (Rv * Real.sin φ))} :
        Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
  have hcos : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hφ⟩
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  set xv := Rv * Real.cos φ
  set yv := Rv * Real.sin φ
  have hyv : 0 < yv := mul_pos hRv hsin
  refine measure_mono_null (t :=
    {p : EuclideanSpace ℝ (Fin 2) | yv * p 0 + (-(sgn * xv)) * p 1 = 0})
    (fun p ⟨⟨_, hpW⟩, hpT⟩ ↦ ?_) (volume_ker_linear_eq_zero (Or.inl hyv.ne'))
  have hW := (mem_planarWedge_iff_coords hφ0 hφ p).mp hpW
  have h1 : 0 ≤ yv * p 0 + (-(sgn * xv)) * p 1 := by
    rcases hsgn with rfl | rfl
    · have := mul_le_mul_of_nonneg_right (le_abs_self (p 1)) hcos
      dsimp only [xv, yv]; nlinarith
    · have := mul_le_mul_of_nonneg_right (neg_le_abs (p 1)) hcos
      dsimp only [xv, yv]; nlinarith
  have hsub : ({planarPoint (-d) 0, 0, planarPoint xv (sgn * yv)} :
      Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {q : EuclideanSpace ℝ (Fin 2) | yv * q 0 + (-(sgn * xv)) * q 1 ≤ 0} := by
    rintro z (rfl | rfl | rfl)
    · change yv * (planarPoint (-d) 0) 0 + (-(sgn * xv)) * (planarPoint (-d) 0) 1 ≤ 0
      rw [planarPoint_apply_zero, planarPoint_apply_one]; nlinarith
    · change yv * (0 : EuclideanSpace ℝ (Fin 2)) 0 +
        (-(sgn * xv)) * (0 : EuclideanSpace ℝ (Fin 2)) 1 ≤ 0
      simp only [PiLp.zero_apply, mul_zero, add_zero, le_rfl]
    · change yv * (planarPoint xv (sgn * yv)) 0 +
        (-(sgn * xv)) * (planarPoint xv (sgn * yv)) 1 ≤ 0
      rw [planarPoint_apply_zero, planarPoint_apply_one]
      rcases hsgn with rfl | rfl <;> linarith [mul_comm xv yv]
  have h2 : yv * p 0 + (-(sgn * xv)) * p 1 ≤ 0 :=
    convexHull_min hsub (convex_halfspace yv (-(sgn * xv)) 0) hpT
  change yv * p 0 + (-(sgn * xv)) * p 1 = 0; linarith

private lemma volume_tri_plus_inter_minus_null {d xv yv : ℝ} (hyv : 0 < yv) :
    volume (convexHull ℝ ({planarPoint (-d) 0, 0, planarPoint xv yv} :
        Set (EuclideanSpace ℝ (Fin 2))) ∩
      convexHull ℝ ({planarPoint (-d) 0, 0, planarPoint xv (-yv)} :
        Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
  refine measure_mono_null (fun p ⟨hp1, hp2⟩ ↦ ?_) (EuclideanGeometry.volume_horizontal_line 0)
  have hsub1 : ({planarPoint (-d) 0, 0, planarPoint xv yv} :
      Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {q : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) * q 0 + (-1 : ℝ) * q 1 ≤ 0} := by
    rintro z (rfl | rfl | rfl) <;>
      simp only [Set.mem_ofPred_eq, planarPoint_apply_one, PiLp.zero_apply] <;> linarith
  have hsub2 : ({planarPoint (-d) 0, 0, planarPoint xv (-yv)} :
      Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {q : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) * q 0 + (1 : ℝ) * q 1 ≤ 0} := by
    rintro z (rfl | rfl | rfl) <;>
      simp only [Set.mem_ofPred_eq, planarPoint_apply_one, PiLp.zero_apply] <;> linarith
  have hge : (0 : ℝ) * p 0 + (-1 : ℝ) * p 1 ≤ 0 :=
    convexHull_min hsub1 (convex_halfspace 0 (-1) 0) hp1
  have hle : (0 : ℝ) * p 0 + (1 : ℝ) * p 1 ≤ 0 :=
    convexHull_min hsub2 (convex_halfspace 0 1 0) hp2
  change p 1 = 0; linarith

/-- Exact planar Lebesgue area of a closed disk of radius `r` centered at `(-d, 0)` (`0 < d < r`)
intersected with the symmetric angular wedge `planarWedge φ` (`0 < φ ≤ π / 2`). -/
theorem measureReal_closedBall_inter_planarWedge {d r φ : ℝ}
    (hd : 0 < d) (hdr : d < r) (hφ0 : 0 < φ) (hφ : φ ≤ Real.pi / 2) :
    let Rv := Real.sqrt (r ^ 2 - d ^ 2 * Real.sin φ ^ 2) - d * Real.cos φ
    volume.real (Metric.closedBall (EuclideanGeometry.planarPoint (-d) 0) r ∩ planarWedge φ) =
      r ^ 2 * Real.arcsin (Rv * Real.sin φ / r) - d * Rv * Real.sin φ := by
  intro Rv
  have hr : 0 < r := lt_trans hd hdr
  have hcos : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hφ⟩
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have hrad_gt : d ^ 2 * Real.cos φ ^ 2 < r ^ 2 - d ^ 2 * Real.sin φ ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq φ]
  have hrad_nn : 0 ≤ r ^ 2 - d ^ 2 * Real.sin φ ^ 2 := by nlinarith [sq_nonneg (d * Real.cos φ)]
  have hRv : 0 < Rv := sub_pos.mpr <| by
    rw [← Real.sqrt_sq (mul_nonneg hd.le hcos)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  set C := planarPoint (-d) 0
  set xv := Rv * Real.cos φ
  set yv := Rv * Real.sin φ
  set vPlus := planarPoint xv yv
  set vMinus := planarPoint xv (-yv)
  set β := Real.arcsin (yv / r)
  have hxv : 0 ≤ xv := mul_nonneg hRv.le hcos
  have hyv : 0 < yv := mul_pos hRv hsin
  have hcircle : (xv + d) ^ 2 + yv ^ 2 = r ^ 2 := by
    have hsq : (Rv + d * Real.cos φ) ^ 2 = r ^ 2 - d ^ 2 * Real.sin φ ^ 2 := by
      dsimp only [Rv]; rw [sub_add_cancel, Real.sq_sqrt hrad_nn]
    have h1 : (Rv * Real.cos φ) ^ 2 + (Rv * Real.sin φ) ^ 2 = Rv ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq φ]
    have h2 : (d * Real.cos φ) ^ 2 + d ^ 2 * Real.sin φ ^ 2 = d ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq φ]
    dsimp only [xv, yv]; nlinarith
  have hyvr_pos : 0 < yv / r := div_pos hyv hr
  have hyvr_lt : yv / r < 1 :=
    (div_lt_one hr).mpr (by nlinarith [sq_pos_of_pos (by linarith : 0 < xv + d)])
  have hβ0 : 0 < β := Real.arcsin_pos.mpr hyvr_pos
  have hβ_lt : β < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hyvr_lt
  have hsinβ : Real.sin β = yv / r := Real.sin_arcsin (by linarith) hyvr_lt.le
  have hcosβ : Real.cos β = (xv + d) / r := by
    have hcos_nn : 0 ≤ Real.cos β := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hβ_lt.le⟩
    have hsq : Real.cos β ^ 2 = ((xv + d) / r) ^ 2 := by
      have := Real.sin_sq_add_cos_sq β; rw [hsinβ] at this
      field_simp [hr.ne'] at this ⊢; nlinarith [hcircle]
    nlinarith [div_pos (by linarith : 0 < xv + d) hr]
  set Sec := annularSector C 0 r 0 (2 * β)
  set S := Metric.closedBall C r ∩ planarWedge φ
  set T₁ := convexHull ℝ ({C, 0, vPlus} : Set (EuclideanSpace ℝ (Fin 2)))
  set T₂ := convexHull ℝ ({C, 0, vMinus} : Set (EuclideanSpace ℝ (Fin 2)))
  have hSec_eq : Sec = (S ∪ T₁) ∪ T₂ :=
    planarWedge_sector_decomp hd hr hφ0 hφ hRv hcircle hβ0 hβ_lt hsinβ hcosβ
  have hS_fin : volume S ≠ ⊤ := ne_top_of_le_ne_top
    (isCompact_closedBall C r).measure_lt_top.ne (measure_mono Set.inter_subset_left)
  have hT₁_fin : ({C, 0, vPlus} : Set (EuclideanSpace ℝ (Fin 2))).Finite :=
    ((Set.finite_singleton vPlus).insert 0).insert C
  have hT₂_fin : ({C, 0, vMinus} : Set (EuclideanSpace ℝ (Fin 2))).Finite :=
    ((Set.finite_singleton vMinus).insert 0).insert C
  have hT₁_comp : IsCompact T₁ := hT₁_fin.isCompact_convexHull (𝕜 := ℝ)
  have hT₂_comp : IsCompact T₂ := hT₂_fin.isCompact_convexHull (𝕜 := ℝ)
  have hST₁_null : volume (S ∩ T₁) = 0 := by
    simpa only [S, T₁, C, vPlus, xv, yv, one_mul] using
      volume_wedge_inter_tri_null (r := r) hd hφ0 hφ hRv (Or.inl rfl)
  have hST₂_null : volume (S ∩ T₂) = 0 := by
    simpa only [S, T₂, C, vMinus, xv, yv, neg_mul, one_mul] using
      volume_wedge_inter_tri_null (r := r) hd hφ0 hφ hRv (Or.inr rfl)
  have hT₁T₂_null : volume (T₁ ∩ T₂) = 0 :=
    volume_tri_plus_inter_minus_null hyv
  have hvol_Sec : volume.real Sec = volume.real S + volume.real T₁ + volume.real T₂ := by
    have hST₁_fin : volume (S ∪ T₁) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hS_fin, hT₁_comp.measure_lt_top.ne⟩)
        (measure_union_le S T₁)
    have hST₁₂_null : volume ((S ∪ T₁) ∩ T₂) = 0 := by
      rw [Set.union_inter_distrib_right]; exact measure_union_null hST₂_null hT₁T₂_null
    rw [hSec_eq,
      measureReal_union_of_inter_null hT₂_comp.isClosed.measurableSet hST₁_fin
        hT₂_comp.measure_lt_top.ne hST₁₂_null,
      measureReal_union_of_inter_null hT₁_comp.isClosed.measurableSet hS_fin
        hT₁_comp.measure_lt_top.ne hST₁_null]
  have hvol_T₁ : volume.real T₁ = 2⁻¹ * d * yv := by
    have hdet : ((0 : EuclideanSpace ℝ (Fin 2)) 0 - C 0) * (vPlus 1 - C 1) -
        ((0 : EuclideanSpace ℝ (Fin 2)) 1 - C 1) * (vPlus 0 - C 0) = d * yv := by
      simp [C, vPlus, planarPoint_apply_zero, planarPoint_apply_one]
    rw [measureReal_convexHull_triangle (by rw [hdet]; exact (mul_pos hd hyv).ne'), hdet,
      abs_of_pos (mul_pos hd hyv)]; ring
  have hvol_T₂ : volume.real T₂ = 2⁻¹ * d * yv := by
    have hdet : ((0 : EuclideanSpace ℝ (Fin 2)) 0 - C 0) * (vMinus 1 - C 1) -
        ((0 : EuclideanSpace ℝ (Fin 2)) 1 - C 1) * (vMinus 0 - C 0) = -(d * yv) := by
      simp [C, vMinus, planarPoint_apply_zero, planarPoint_apply_one]
    rw [measureReal_convexHull_triangle (by rw [hdet]; exact neg_ne_zero.mpr (mul_pos hd hyv).ne'),
      hdet, abs_neg, abs_of_pos (mul_pos hd hyv)]; ring
  have hSec_area : volume.real Sec = β * r ^ 2 := by
    rw [measureReal_annularSector_zero C hr.le (by linarith) (by linarith)]; ring
  have hS_eq : volume.real S = r ^ 2 * β - d * yv := by linarith
  simpa only [yv, β, mul_assoc] using hS_eq

/-- Exact planar Lebesgue area of a closed disk of radius `r` centered at `(-d, 0)` (`0 < d < r`)
intersected with the closed right half-plane `{p | 0 ≤ p 0}`. -/
theorem measureReal_closedBall_inter_halfPlane_nonneg (d r : ℝ) (hd : 0 < d) (hdr : d < r) :
    volume.real (Metric.closedBall (EuclideanGeometry.planarPoint (-d) 0) r ∩
      {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0}) =
      r ^ 2 * Real.arcsin (Real.sqrt (r ^ 2 - d ^ 2) / r) - d * Real.sqrt (r ^ 2 - d ^ 2) := by
  rw [← planarWedge_pi_div_two,
    measureReal_closedBall_inter_planarWedge (φ := Real.pi / 2) hd hdr
      (div_pos Real.pi_pos (by norm_num)) le_rfl]
  simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, one_pow, mul_one, mul_zero, sub_zero]

/-- Nondegenerate witness evaluating `measureReal_closedBall_inter_planarWedge` at
`d = 1 / 2`, `r = 1`, `φ = π / 2` to `π / 3 - √3 / 4 > 0`. -/
theorem measureReal_closedBall_inter_planarWedge_witness :
    volume.real (Metric.closedBall (EuclideanGeometry.planarPoint (-(1 / 2 : ℝ)) 0) 1 ∩
      planarWedge (Real.pi / 2)) = Real.pi / 3 - Real.sqrt 3 / 4 ∧
    0 < volume.real (Metric.closedBall (EuclideanGeometry.planarPoint (-(1 / 2 : ℝ)) 0) 1 ∩
      planarWedge (Real.pi / 2)) := by
  have hval : volume.real (Metric.closedBall (EuclideanGeometry.planarPoint (-(1 / 2 : ℝ)) 0) 1 ∩
      planarWedge (Real.pi / 2)) = Real.pi / 3 - Real.sqrt 3 / 4 := by
    rw [planarWedge_pi_div_two,
      measureReal_closedBall_inter_halfPlane_nonneg (1 / 2) 1 (by norm_num) (by norm_num)]
    have hsqrt : Real.sqrt ((1 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
      rw [show (1 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have harcsin : Real.arcsin (Real.sqrt 3 / 2) = Real.pi / 3 := by
      rw [← Real.sin_pi_div_three]
      exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [hsqrt, one_pow, one_mul, div_one, harcsin]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hsqrt3 : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end PlanarWedgeArea

end Papers.arxiv_2212_12423
