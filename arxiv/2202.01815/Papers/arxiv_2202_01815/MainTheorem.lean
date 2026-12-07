module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marek Lassak, "Position of the centroid of a planar convex body", arXiv:2202.01815 (v4),
https://arxiv.org/abs/2202.01815. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import «Papers».arxiv_2202_01815.CentroidBound

import Mathlib.Tactic

/-!
# Main Theorem and Sharpness of the Ratio $4 / 21$

This module completes the formalization of Marek Lassak, *Position of the centroid of a planar
convex body* (`arXiv:2202.01815v4`, Section 2, Theorem and sharpness example):

- Preservation of `canonicalHexagon` and `starOverCanonicalHexagon` under horizontal Steiner
  symmetrization across `x = 0` (`steinerSymmetral_canonicalHexagon`,
  `steinerSymmetral_subset_starOverCanonicalHexagon`).
- Assembly of the half-plane bound `cenY A ≤ 4 / 21` for any planar convex body $A$ with
  `canonicalHexagon` inscribed (`cenY_le_four_div_21_of_inscribed_canonicalHexagon`).
- **Theorem (`centroid_mem_homothety_hexagon`)**: For every planar convex body
  $A \subset \mathbb{R}^2$ and every affine-regular hexagon $H_A$ inscribed in $A$ with center $c$,
  the centroid of $A$ lies in the homothety $\frac{4}{21} H_A$ of ratio $4 / 21$ centered at $c$.
- **Sharpness (`sharpnessPentagon`, `exists_sharpness_pentagon`, `four_div_21_optimal`)**: The
  pentagon $P(2) = \bar{a}_2 a_3 a_4 a_5 a_6$ with inscribed canonical hexagon $H_0$ centered at
  $0$ has centroid $(0, 4/21)$ on the boundary of $\frac{4}{21} H_0$, proving that the constant
  $4 / 21$ cannot be decreased.

## Main declarations

- `Papers.«arxiv-2202.01815».centroid_mem_homothety_hexagon`:
  main theorem $\mathrm{centroid}(A) \in \frac{4}{21} H_A$.
- `Papers.«arxiv-2202.01815».sharpnessPentagon`,
  `Papers.«arxiv-2202.01815».exists_sharpness_pentagon`,
  `Papers.«arxiv-2202.01815».four_div_21_optimal`:
  sharpness witness $P(2) = \bar{a}_2 a_3 a_4 a_5 a_6$ and optimality of $4 / 21$.
- `Papers.«arxiv-2202.01815».not_part5_wing_centroid_and_eq8`,
  `Papers.«arxiv-2202.01815».not_part7_outerCap_cenY_le`,
  `Papers.«arxiv-2202.01815».not_part8_wing_centroid_and_le`:
  geometric counterexamples on genuine inscribed planar convex bodies for intermediate printed
  claims in Section 2, Parts 5, 7, and 8 of `arXiv:2202.01815v4`.

## Source correspondence

- `arXivCentroid.tex` (`arXiv:2202.01815v4`, Section 2, Theorem
  and concluding sharpness remark).

## Formalization notes

See `README.md#formalization-notes` for all six intermediate printed proof discrepancies in
`arXiv:2202.01815v4` (Parts 3, 5, 7, and 8); `not_part5_wing_centroid_and_eq8`,
`not_part7_outerCap_cenY_le`, and `not_part8_wing_centroid_and_le` witness the geometric
discrepancies in Parts 5, 7, and 8 directly on genuine inscribed convex bodies.
-/

public section
noncomputable section

open Convex MeasureTheory Set
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2202_01815

/-! ### Horizontal Steiner symmetrization on `canonicalHexagon` and `starOverCanonicalHexagon` -/

private lemma orthReflection_horiz_eq (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.orthReflection (!₂[(1 : ℝ), 0]) p = horizReflect p := by
  have hu_norm : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  rw [EuclideanGeometry.orthReflection_apply_of_norm_eq_one hu_norm]
  have hinner : ⟪(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)), p⟫_ℝ = p 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  rw [hinner]
  ext j; fin_cases j <;> simp [horizReflect_apply]; ring

private lemma horizReflect_mem_canonicalHexagon {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ canonicalHexagon) : horizReflect p ∈ canonicalHexagon := by
  rw [mem_canonicalHexagon_iff] at hp ⊢
  simp only [horizReflect_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have habs1 : |-p 0 + p 1| = |p 0 - p 1| := by
    rw [← abs_neg]; congr 1; ring
  have habs2 : |-p 0 - p 1| = |p 0 + p 1| := by
    rw [← abs_neg]; congr 1; ring
  rw [habs1, habs2]
  exact ⟨hp.1, hp.2.2, hp.2.1⟩

private lemma steinerSymmetral_canonicalHexagon :
    Set.steinerSymmetral (!₂[(1 : ℝ), 0]) canonicalHexagon = canonicalHexagon := by
  let u : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  have hu : u ≠ 0 := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [u] at h0
  have hcpt : IsCompact canonicalHexagon := isConvexBody_canonicalHexagon.1.isCompact
  have hconv : Convex ℝ canonicalHexagon := isConvexBody_canonicalHexagon.1.convex
  ext x
  rw [Set.mem_steinerSymmetral_iff_midpoint hu hcpt hconv]
  constructor
  · rintro ⟨x₁, hx₁, x₂, hx₂, _, rfl⟩
    rw [orthReflection_horiz_eq, smul_add]
    exact hconv hx₁ (horizReflect_mem_canonicalHexagon hx₂)
      (by norm_num) (by norm_num) (by norm_num)
  · intro hx
    refine ⟨x, hx, horizReflect x, horizReflect_mem_canonicalHexagon hx, ?_, ?_⟩
    · rw [← orthReflection_horiz_eq, EuclideanGeometry.orthComplProj_orthReflection]
    · rw [orthReflection_horiz_eq]
      ext j; fin_cases j <;> simp [horizReflect_apply] <;> ring

private lemma mem_convex_of_three_mt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {x y z : E} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1) :
    a • x + b • y + c • z ∈ S := by
  by_cases hbc : b + c = 0
  · have hb0 : b = 0 := by linarith
    have hc0 : c = 0 := by linarith
    have ha1 : a = 1 := by linarith
    simpa [hb0, hc0, ha1] using hx
  · have hpos : 0 < b + c := lt_of_le_of_ne (add_nonneg hb hc) (Ne.symm hbc)
    have h2 : b / (b + c) + c / (b + c) = 1 := by field_simp [hpos.ne']
    have hyz : (b / (b + c)) • y + (c / (b + c)) • z ∈ S :=
      hS hy hz (div_nonneg hb hpos.le) (div_nonneg hc hpos.le) h2
    have heq : a • x + b • y + c • z =
        a • x + (b + c) • ((b / (b + c)) • y + (c / (b + c)) • z) := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
        mul_div_cancel₀ _ hpos.ne', add_assoc]
    rw [heq]
    exact hS hx hyz ha hpos.le (by linarith)

private lemma mem_starTriangle_of_barycentric (i : Fin 6) (a b c : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1)
    (hp : p = a • canonicalHexagonVertices (i + 5) +
      b • outerStarVertices i + c • canonicalHexagonVertices i) :
    p ∈ starTriangle i := by
  rw [starTriangle_def, hp]
  exact mem_convex_of_three_mt (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
    (subset_convexHull ℝ _ (by simp)) ha hb hc habc

private lemma mem_starTriangle_one_of_coords_mt {p : EuclideanSpace ℝ (Fin 2)}
    (hy : 1 ≤ p 1) (hxy1 : p 0 + p 1 ≤ 2) (hxy2 : -p 0 + p 1 ≤ 2) :
    p ∈ starTriangle 1 :=
  mem_starTriangle_of_barycentric 1 ((2 + p 0 - p 1) / 2) (p 1 - 1) ((2 - p 0 - p 1) / 2)
    (by linarith) (by linarith) (by linarith) (by ring) (by
      ext j; fin_cases j <;> simp [canonicalHexagonVertices_def, outerStarVertices_def] <;> ring)

private lemma mem_starTriangle_zero_of_coords {p : EuclideanSpace ℝ (Fin 2)}
    (hxy1 : 2 ≤ p 0 + p 1) (hy : p 1 ≤ 1) (hxy2 : p 0 - p 1 ≤ 2) :
    p ∈ starTriangle 0 :=
  mem_starTriangle_of_barycentric 0 (1 - p 1) ((p 0 + p 1 - 2) / 2) ((2 - p 0 + p 1) / 2)
    (by linarith) (by linarith) (by linarith) (by ring) (by
      ext j; fin_cases j <;> simp [canonicalHexagonVertices_def, outerStarVertices_def] <;> ring)

private lemma mem_starTriangle_two_of_coords {p : EuclideanSpace ℝ (Fin 2)}
    (hxy1 : 2 ≤ -p 0 + p 1) (hy : p 1 ≤ 1) (hxy2 : -p 0 - p 1 ≤ 2) :
    p ∈ starTriangle 2 :=
  mem_starTriangle_of_barycentric 2 ((2 + p 0 + p 1) / 2) ((-p 0 + p 1 - 2) / 2) (1 - p 1)
    (by linarith) (by linarith) (by linarith) (by ring) (by
      ext j; fin_cases j <;> simp [canonicalHexagonVertices_def, outerStarVertices_def] <;> ring)

private lemma rotHex_three_apply (q : EuclideanSpace ℝ (Fin 2)) :
    (rotHex ^ 3 : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) q = -q := by
  ext j; fin_cases j <;> simp [pow_succ', rotHex_apply] <;> ring

private lemma neg_mem_starOverCanonicalHexagon {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ starOverCanonicalHexagon) : -p ∈ starOverCanonicalHexagon := by
  have hneg_rot : -p = (rotHex^[3]) p := by
    ext j; fin_cases j <;> simp [rotHex_apply] <;> ring
  rw [hneg_rot]
  rcases hp with hpHex | hpU
  · exact Or.inl (rotHex_iterate_image_canonicalHexagon 3 ▸ ⟨p, hpHex, rfl⟩)
  · obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hpU
    refine Or.inr (Set.mem_iUnion.mpr ⟨i + ⟨3 % 6, by decide⟩, ?_⟩)
    rw [starTriangle_def]
    let r3 : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (rotHex ^ 3 : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toAffineEquiv
    have hp_hull : (rotHex^[3]) p ∈
        r3 '' convexHull ℝ {canonicalHexagonVertices (i + 5), outerStarVertices i,
          canonicalHexagonVertices i} := by
      refine ⟨p, hpi, ?_⟩
      change rotHex (rotHex (rotHex p)) = _
      rfl
    rw [← AffineEquiv.coe_toAffineMap, AffineMap.image_convexHull] at hp_hull
    have himg_set :
        (r3.toAffineMap '' ({canonicalHexagonVertices (i + 5), outerStarVertices i,
          canonicalHexagonVertices i} : Set (EuclideanSpace ℝ (Fin 2)))) =
          {canonicalHexagonVertices (i + ⟨3 % 6, by decide⟩ + 5),
            outerStarVertices (i + ⟨3 % 6, by decide⟩),
            canonicalHexagonVertices (i + ⟨3 % 6, by decide⟩)} := by
      ext x
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, r3,
        AffineEquiv.coe_toAffineMap, LinearEquiv.coe_toAffineEquiv, rotHex_three_apply]
      constructor
      · rintro ⟨q, rfl | rfl | rfl, rfl⟩
        · left
          fin_cases i <;> ext j <;> fin_cases j <;> simp [canonicalHexagonVertices_def]
        · right; left
          fin_cases i <;> ext j <;> fin_cases j <;> simp [outerStarVertices_def]
        · right; right
          fin_cases i <;> ext j <;> fin_cases j <;> simp [canonicalHexagonVertices_def]
      · rintro (rfl | rfl | rfl)
        · refine ⟨canonicalHexagonVertices (i + 5), Or.inl rfl, ?_⟩
          fin_cases i <;> ext j <;> fin_cases j <;> simp [canonicalHexagonVertices_def]
        · refine ⟨outerStarVertices i, Or.inr (Or.inl rfl), ?_⟩
          fin_cases i <;> ext j <;> fin_cases j <;> simp [outerStarVertices_def]
        · refine ⟨canonicalHexagonVertices i, Or.inr (Or.inr rfl), ?_⟩
          fin_cases i <;> ext j <;> fin_cases j <;> simp [canonicalHexagonVertices_def]
    rwa [himg_set] at hp_hull

private lemma mem_starOverCanonicalHexagon_iff_coords (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ starOverCanonicalHexagon ↔
      (|p 1| ≤ 1 ∧ |p 0| ≤ 2 + |p 1|) ∨ (1 ≤ |p 1| ∧ |p 1| ≤ 2 ∧ |p 0| ≤ 2 - |p 1|) := by
  constructor
  · rintro (hpHex | hpU)
    · left
      have hb := (mem_canonicalHexagon_iff p).mp hpHex
      have hy := abs_le.mp hb.1
      have hxy1 := abs_le.mp hb.2.1
      have hxy2 := abs_le.mp hb.2.2
      have hnn : 0 ≤ |p 1| := abs_nonneg _
      exact ⟨hb.1, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hpU
      rcases mem_starTriangle_coord_bounds hpi with
        ⟨rfl, h0⟩ | ⟨rfl, h1⟩ | ⟨rfl, h2⟩ | ⟨rfl, h3⟩ | ⟨rfl, h4⟩ | ⟨rfl, h5⟩
      · left
        have habsy : |p 1| = p 1 := abs_of_nonneg (by linarith [h0.1, h0.2.2])
        rw [habsy]
        exact ⟨h0.2.1, abs_le.mpr ⟨by linarith, by linarith [h0.2.2]⟩⟩
      · right
        have habsy : |p 1| = p 1 := abs_of_nonneg (by linarith [h1.1])
        rw [habsy]
        exact ⟨h1.1, by linarith [h1.2.1, h1.2.2],
          abs_le.mpr ⟨by linarith [h1.2.2], by linarith [h1.2.1]⟩⟩
      · left
        have habsy : |p 1| = p 1 := abs_of_nonneg (by linarith [h2.1, h2.2.2])
        rw [habsy]
        exact ⟨h2.2.1, abs_le.mpr ⟨by linarith [h2.2.2], by linarith⟩⟩
      · left
        have habsy : |p 1| = -p 1 := abs_of_nonpos (by linarith [h3.1, h3.2.2])
        rw [habsy]
        exact ⟨by linarith [h3.2.1], abs_le.mpr ⟨by linarith [h3.2.2], by linarith⟩⟩
      · right
        have habsy : |p 1| = -p 1 := abs_of_nonpos (by linarith [h4.1])
        rw [habsy]
        exact ⟨h4.1, by linarith [h4.2.1, h4.2.2],
          abs_le.mpr ⟨by linarith [h4.2.1], by linarith [h4.2.2]⟩⟩
      · left
        have habsy : |p 1| = -p 1 := abs_of_nonpos (by linarith [h5.1, h5.2.2])
        rw [habsy]
        exact ⟨by linarith [h5.2.1], abs_le.mpr ⟨by linarith, by linarith [h5.2.2]⟩⟩
  · have h_upper : ∀ q : EuclideanSpace ℝ (Fin 2), 0 ≤ q 1 →
        ((|q 1| ≤ 1 ∧ |q 0| ≤ 2 + |q 1|) ∨ (1 ≤ |q 1| ∧ |q 1| ≤ 2 ∧ |q 0| ≤ 2 - |q 1|)) →
        q ∈ starOverCanonicalHexagon := by
      intro q hq1 hcond
      have habsy : |q 1| = q 1 := abs_of_nonneg hq1
      rw [habsy] at hcond
      rcases hcond with ⟨hy1, hx⟩ | ⟨hy1, _, hx⟩
      · have hx' := abs_le.mp hx
        by_cases hsum : q 0 + q 1 ≤ 2
        · by_cases hdiff : -q 0 + q 1 ≤ 2
          · left
            rw [mem_canonicalHexagon_iff, abs_le, abs_le, abs_le]
            exact ⟨⟨by linarith, hy1⟩, ⟨by linarith, hsum⟩, ⟨by linarith [hdiff], by linarith⟩⟩
          · push Not at hdiff
            exact Or.inr (Set.mem_iUnion.mpr ⟨2,
              mem_starTriangle_two_of_coords hdiff.le hy1 (by linarith)⟩)
        · push Not at hsum
          exact Or.inr (Set.mem_iUnion.mpr ⟨0,
            mem_starTriangle_zero_of_coords hsum.le hy1 (by linarith)⟩)
      · have hx' := abs_le.mp hx
        exact Or.inr (Set.mem_iUnion.mpr ⟨1,
          mem_starTriangle_one_of_coords_mt hy1 (by linarith) (by linarith)⟩)
    intro hcond
    by_cases hp1 : 0 ≤ p 1
    · exact h_upper p hp1 hcond
    · push Not at hp1
      have hneg_cond :
          (|(-p) 1| ≤ 1 ∧ |(-p) 0| ≤ 2 + |(-p) 1|) ∨
            (1 ≤ |(-p) 1| ∧ |(-p) 1| ≤ 2 ∧ |(-p) 0| ≤ 2 - |(-p) 1|) := by
        simpa using hcond
      have hneg_mem := h_upper (-p) (by simp; linarith) hneg_cond
      simpa using neg_mem_starOverCanonicalHexagon hneg_mem

private lemma steinerSymmetral_subset_starOverCanonicalHexagon
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB_cpt : IsCompact B) (hB_conv : Convex ℝ B)
    (hBS : B ⊆ starOverCanonicalHexagon) :
    Set.steinerSymmetral (!₂[(1 : ℝ), 0]) B ⊆ starOverCanonicalHexagon := by
  let u : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  have hu : u ≠ 0 := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [u] at h0
  intro x hx
  rw [Set.mem_steinerSymmetral_iff_midpoint hu hB_cpt hB_conv] at hx
  obtain ⟨x₁, hx₁, x₂, hx₂, hproj, rfl⟩ := hx
  rw [orthReflection_horiz_eq]
  have hy_eq : x₁ 1 = x₂ 1 := by
    have hu_norm : ‖u‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [u, Fin.sum_univ_two]
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hproj
    rw [EuclideanGeometry.orthComplProj_apply_of_norm_eq_one hu_norm,
      EuclideanGeometry.orthComplProj_apply_of_norm_eq_one hu_norm] at h1
    simpa [u] using h1
  have hy_mid : ((1 / 2 : ℝ) • (x₁ + horizReflect x₂)) 1 = x₂ 1 := by
    simp [horizReflect_apply, hy_eq]; ring
  have hx_mid : ((1 / 2 : ℝ) • (x₁ + horizReflect x₂)) 0 = (x₁ 0 - x₂ 0) / 2 := by
    simp [horizReflect_apply]; ring
  have hx_abs : |((1 / 2 : ℝ) • (x₁ + horizReflect x₂)) 0| ≤ (|x₁ 0| + |x₂ 0|) / 2 := by
    rw [hx_mid, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri : |x₁ 0 - x₂ 0| ≤ |x₁ 0| + |x₂ 0| := by
      simpa [sub_eq_add_neg] using abs_add_le (x₁ 0) (-x₂ 0)
    linarith
  have hc1 := (mem_starOverCanonicalHexagon_iff_coords x₁).mp (hBS hx₁)
  have hc2 := (mem_starOverCanonicalHexagon_iff_coords x₂).mp (hBS hx₂)
  rw [hy_eq] at hc1
  rw [mem_starOverCanonicalHexagon_iff_coords, hy_mid]
  by_cases hy_le1 : |x₂ 1| ≤ 1
  · left
    have hx1_le : |x₁ 0| ≤ 2 + |x₂ 1| := by
      rcases hc1 with ⟨_, h⟩ | ⟨_, _, h⟩
      · exact h
      · linarith [abs_nonneg (x₂ 1)]
    have hx2_le : |x₂ 0| ≤ 2 + |x₂ 1| := by
      rcases hc2 with ⟨_, h⟩ | ⟨_, _, h⟩
      · exact h
      · linarith [abs_nonneg (x₂ 1)]
    exact ⟨hy_le1, by linarith⟩
  · push Not at hy_le1
    right
    rcases hc1 with ⟨hbad, _⟩ | ⟨hy1, hy2, hx1_le⟩
    · exact absurd hbad (not_le.mpr hy_le1)
    · rcases hc2 with ⟨hbad, _⟩ | ⟨_, _, hx2_le⟩
      · exact absurd hbad (not_le.mpr hy_le1)
      · exact ⟨hy1, hy2, by linarith⟩

/-! ### Half-plane bound `cenY A ≤ 4 / 21` for `canonicalHexagon` inscribed in `A` -/

private theorem cenY_le_four_div_21_of_inscribed_canonicalHexagon
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsConvexBody A)
    (hHA : canonicalHexagon ⊆ A) (hAS : A ⊆ starOverCanonicalHexagon) :
    cenY A ≤ 4 / 21 := by
  by_cases hcenA : cenY A ≤ 0
  · exact hcenA.trans (by norm_num)
  · push Not at hcenA
    let u : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    let B₁ : Set (EuclideanSpace ℝ (Fin 2)) := Set.steinerSymmetral u A
    have hB₁_conv : Convex ℝ B₁ :=
      convex_steinerSymmetral_plane u hA.isCompact.isBounded hA.convex
    have hB₁_cpt : IsCompact B₁ := Set.isCompact_steinerSymmetral u hA.isCompact hA.convex
    have hHB₁ : canonicalHexagon ⊆ B₁ :=
      steinerSymmetral_canonicalHexagon ▸
        Set.steinerSymmetral_mono u isConvexBody_canonicalHexagon.1.isCompact
          isConvexBody_canonicalHexagon.1.convex hA.isCompact hA.convex hHA
    have hB₁_body : IsConvexBody B₁ :=
      ⟨hB₁_conv, hB₁_cpt,
       isConvexBody_canonicalHexagon.1.nonempty_interior.mono (interior_mono hHB₁)⟩
    have hB₁_S : B₁ ⊆ starOverCanonicalHexagon :=
      steinerSymmetral_subset_starOverCanonicalHexagon hA.isCompact hA.convex hAS
    have hfrB₁_0 : canonicalHexagonVertices 0 ∈ frontier B₁ := by
      refine ⟨subset_closure (hHB₁ (subset_convexHull ℝ _ ⟨0, rfl⟩)), ?_⟩
      intro hint
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
      let δ : ℝ := min (ε / 2) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
      let p : EuclideanSpace ℝ (Fin 2) := !₂[1, 1 + δ]
      have hp_ball : p ∈ Metric.ball (canonicalHexagonVertices 0) ε := by
        rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [p, canonicalHexagonVertices_def, PiLp.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_sub_cancel_left, zero_add]
        rw [Real.sqrt_sq (norm_nonneg _), Real.norm_of_nonneg hδ_pos.le]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      have hpS := (mem_starOverCanonicalHexagon_iff_coords p).mp
        (hB₁_S (interior_subset (hball hp_ball)))
      have hp1_gt : 1 < |p 1| := by
        have : p 1 = 1 + δ := rfl
        rw [this, abs_of_pos (by linarith)]; linarith
      rcases hpS with ⟨hbad, _⟩ | ⟨_, _, hx_le⟩
      · exact absurd hbad (not_le.mpr hp1_gt)
      · have hp0 : |p 0| = 1 := by simp [p]
        have hp1 : |p 1| = 1 + δ := abs_of_pos (by simp [p]; linarith)
        linarith
    have hfrB₁_1 : canonicalHexagonVertices 1 ∈ frontier B₁ := by
      refine ⟨subset_closure (hHB₁ (subset_convexHull ℝ _ ⟨1, rfl⟩)), ?_⟩
      intro hint
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
      let δ : ℝ := min (ε / 2) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
      let p : EuclideanSpace ℝ (Fin 2) := !₂[-1, 1 + δ]
      have hp_ball : p ∈ Metric.ball (canonicalHexagonVertices 1) ε := by
        rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [p, canonicalHexagonVertices_def, PiLp.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_sub_cancel_left, zero_add]
        rw [Real.sqrt_sq (norm_nonneg _), Real.norm_of_nonneg hδ_pos.le]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      have hpS := (mem_starOverCanonicalHexagon_iff_coords p).mp
        (hB₁_S (interior_subset (hball hp_ball)))
      have hp1_gt : 1 < |p 1| := by
        have : p 1 = 1 + δ := rfl
        rw [this, abs_of_pos (by linarith)]; linarith
      rcases hpS with ⟨hbad, _⟩ | ⟨_, _, hx_le⟩
      · exact absurd hbad (not_le.mpr hp1_gt)
      · have hp0 : |p 0| = 1 := by simp [p]
        have hp1 : |p 1| = 1 + δ := abs_of_pos (by simp [p]; linarith)
        linarith
    have hsymB₁ : (fun p : EuclideanSpace ℝ (Fin 2) ↦ !₂[-p 0, p 1]) '' B₁ = B₁ := by
      have heq_fn : (fun p : EuclideanSpace ℝ (Fin 2) ↦ !₂[-p 0, p 1]) =
          EuclideanGeometry.orthReflection u :=
        funext fun p ↦ (orthReflection_horiz_eq p).symm
      rw [heq_fn]
      exact Set.orthReflection_image_steinerSymmetral u hA.isCompact hA.convex
    have hcenB₁ : cenY B₁ = cenY A := cenY_steinerSymmetral_horiz hA.isCompact hA.convex
    obtain ⟨hB₂_body, hHB₂, hB₂_sub, hfrB₂_0, _, hsymB₂, hcenB₁_le⟩ :=
      upperTruncate_spec hB₁_body hHB₁ hB₁_S hfrB₁_0 hfrB₁_1 hsymB₁ (by linarith)
    let B₂ : Set (EuclideanSpace ℝ (Fin 2)) := upperTruncate B₁
    have hsymB₂_refl : horizReflect '' B₂ = B₂ := hsymB₂
    obtain ⟨w, hw, hL⟩ := exists_supporting_apex hB₂_body hHB₂ hfrB₂_0 hsymB₂_refl
    have hcenB₂_le : cenY B₂ ≤ 4 / 21 := by
      rcases le_total w lassakW0 with hw_le | hw_ge
      · exact cenY_le_four_div_21_of_le_w0 ⟨hw.1, hw_le⟩ hB₂_body hHB₂ hB₂_sub hsymB₂_refl hL
      · exact cenY_le_four_div_21_of_ge_w0 ⟨hw_ge, hw.2⟩ hB₂_body hHB₂ hB₂_sub hsymB₂_refl hL
    linarith

/-! ### Main Theorem and Sharpness -/

/-- **Main Theorem** (`arXiv:2202.01815v4`, Section 2): For every planar convex body
$A \subset \mathbb{R}^2$ and every affine-regular hexagon $H_A$ inscribed in $A$ with center $c$,
the centroid of $A$ belongs to the homothety $\frac{4}{21} H_A$ centered at $c$. -/
theorem centroid_mem_homothety_hexagon
    {A H : Set (EuclideanSpace ℝ (Fin 2))} {c : EuclideanSpace ℝ (Fin 2)}
    (hA : IsConvexBody A) (hH : IsInscribedAffineRegularHexagon H c A) :
    centroid A ∈ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (4 / 21 : ℝ) • (x - c) + c) '' H := by
  obtain ⟨_, ψ, hψH, hψc, hψfr⟩ := exists_affineEquiv_canonicalHexagon_of_inscribed hA hH
  have hhom_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (4 / 21 : ℝ) • (x - c) + c) =
      AffineMap.homothety c (4 / 21 : ℝ) := by
    ext x; simp [AffineMap.homothety_apply]
  rw [hhom_eq]
  have h_iff : centroid A ∈ AffineMap.homothety c (4 / 21 : ℝ) '' H ↔
      ψ (centroid A) ∈ ψ '' (AffineMap.homothety c (4 / 21 : ℝ) '' H) :=
    ψ.injective.mem_set_image.symm
  rw [h_iff, ← centroid_image_affineEquiv_of_isConvexBody ψ hA]
  have hψ_hom : ∀ x : EuclideanSpace ℝ (Fin 2),
      ψ (AffineMap.homothety c (4 / 21 : ℝ) x) =
        AffineMap.homothety (ψ c) (4 / 21 : ℝ) (ψ x) := fun x ↦ by
    simp only [AffineMap.homothety_eq_lineMap]
    exact AffineMap.apply_lineMap ψ.toAffineMap c x (4 / 21 : ℝ)
  have himg_hom : ψ '' (AffineMap.homothety c (4 / 21 : ℝ) '' H) =
      AffineMap.homothety (0 : EuclideanSpace ℝ (Fin 2)) (4 / 21 : ℝ) '' canonicalHexagon := by
    rw [← hψH, ← hψc, ← Set.image_comp, ← Set.image_comp]
    congr 1
    funext x
    exact hψ_hom x
  rw [himg_hom, mem_homothety_canonicalHexagon_iff]
  let ψHomeo : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toEquiv := ψ.toEquiv
      continuous_toFun := ψ.toAffineMap.continuous_of_finiteDimensional
      continuous_invFun := ψ.symm.toAffineMap.continuous_of_finiteDimensional }
  have hB_body : IsConvexBody (ψ '' A) := by
    refine ⟨hA.convex.affine_image ψ.toAffineMap,
      hA.isCompact.image ψHomeo.continuous, ?_⟩
    change (_root_.interior (ψHomeo '' A)).Nonempty
    rw [← ψHomeo.image_interior]
    exact hA.nonempty_interior.image _
  intro k
  let ek : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (rotHex ^ k.1).toAffineEquiv
  have hek_coe : (ek : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = (rotHex^[k.1]) := by
    change ((rotHex ^ k.1 : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = (rotHex^[k.1])
    induction k.1 with
    | zero => rfl
    | succ n ih =>
      funext x
      have h1 : (rotHex ^ (n + 1)) x = rotHex ((rotHex ^ n) x) := by simp [pow_succ']
      rw [h1, ih]
      exact (Function.iterate_succ_apply' rotHex n x).symm
  let ekHomeo : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toEquiv := ek.toEquiv
      continuous_toFun := ek.toAffineMap.continuous_of_finiteDimensional
      continuous_invFun := ek.symm.toAffineMap.continuous_of_finiteDimensional }
  let Ak : Set (EuclideanSpace ℝ (Fin 2)) := ek '' (ψ '' A)
  have hAk_body : IsConvexBody Ak := by
    refine ⟨hB_body.convex.affine_image ek.toAffineMap,
      hB_body.isCompact.image ekHomeo.continuous, ?_⟩
    change (_root_.interior (ekHomeo '' (ψ '' A))).Nonempty
    rw [← ekHomeo.image_interior]
    exact hB_body.nonempty_interior.image _
  have hAk_fr : ∀ i : Fin 6, canonicalHexagonVertices i ∈ frontier Ak := by
    intro i
    change canonicalHexagonVertices i ∈ frontier (ekHomeo '' (ψ '' A))
    rw [← ekHomeo.image_frontier]
    refine ⟨canonicalHexagonVertices (i - ⟨k.1 % 6, Nat.mod_lt k.1 (by decide)⟩),
      hψfr _, ?_⟩
    change ek (canonicalHexagonVertices (i - ⟨k.1 % 6, Nat.mod_lt k.1 (by decide)⟩)) = _
    rw [hek_coe, rotHex_iterate_vertex, sub_add_cancel]
  have hHAk : canonicalHexagon ⊆ Ak := by
    rw [canonicalHexagon_def]
    refine convexHull_min ?_ hAk_body.convex
    rintro _ ⟨i, rfl⟩
    exact frontier_subset_closure.trans hAk_body.isClosed.closure_eq.subset (hAk_fr i)
  have hASk : Ak ⊆ starOverCanonicalHexagon := subset_starOverCanonicalHexagon hAk_body hAk_fr
  have hcen_le : cenY Ak ≤ 4 / 21 :=
    cenY_le_four_div_21_of_inscribed_canonicalHexagon hAk_body hHAk hASk
  have hcent_k : ek (centroid (ψ '' A)) = centroid Ak :=
    (centroid_image_affineEquiv_of_isConvexBody ek hB_body).symm
  have hcoord : ((rotHex^[k.1]) (centroid (ψ '' A))) 1 = cenY Ak := by
    rw [← hek_coe, hcent_k, cenY_def]
  rw [hcoord]
  exact hcen_le

/-- The sharpness pentagon $P(2) = \bar{a}_2 a_3 a_4 a_5 a_6$ with inscribed canonical
affine-regular hexagon $H_0 = a_1 \dots a_6$ centered at $(0, 0)$. -/
def sharpnessPentagon : Set (EuclideanSpace ℝ (Fin 2)) :=
  lassakPentagon 2

/-- Definitional characterization of `sharpnessPentagon` as `lassakPentagon 2`. -/
theorem sharpnessPentagon_def : sharpnessPentagon = lassakPentagon 2 := by rfl

private def regularToCanonicalLinearMt :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[2 * p 0, (2 / Real.sqrt 3) * p 1]
  invFun p := !₂[p 0 / 2, (Real.sqrt 3 / 2) * p 1]
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r p := by ext i; fin_cases i <;> simp <;> ring
  left_inv p := by
    have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i; fin_cases i <;> simp; field_simp [hs]
  right_inv p := by
    have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i; fin_cases i <;> simp <;> field_simp [hs]

private lemma regularToCanonicalLinearMt_vertex (k : Fin 6) :
    regularToCanonicalLinearMt (regularHexagonVertices k) =
      canonicalHexagonVertices (k + 5) := by
  fin_cases k
  · ext i; fin_cases i <;> simp [regularToCanonicalLinearMt, regularHexagonVertices_def,
      canonicalHexagonVertices_def]
  · have hc : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
    have hsn : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
    ext i; fin_cases i <;> simp [regularToCanonicalLinearMt, regularHexagonVertices_def,
      canonicalHexagonVertices_def, hc, hsn]
  · have harg : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    have hc : Real.cos ((2 : ℝ) * Real.pi / 3) = -(1 / 2) := by
      rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hsn : Real.sin ((2 : ℝ) * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [harg, Real.sin_pi_sub, Real.sin_pi_div_three]
    ext i; fin_cases i <;> simp [regularToCanonicalLinearMt, regularHexagonVertices_def,
      canonicalHexagonVertices_def, hc, hsn]
  · have harg : (3 : ℝ) * Real.pi / 3 = Real.pi := by ring
    ext i; fin_cases i <;> simp [regularToCanonicalLinearMt, regularHexagonVertices_def,
      canonicalHexagonVertices_def, harg]
  · have harg : (4 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    have hc : Real.cos ((4 : ℝ) * Real.pi / 3) = -(1 / 2) := by
      rw [harg, Real.cos_add_pi, Real.cos_pi_div_three]
    have hsn : Real.sin ((4 : ℝ) * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      rw [harg, Real.sin_add_pi, Real.sin_pi_div_three]
    ext i; fin_cases i <;> simp [regularToCanonicalLinearMt, regularHexagonVertices_def,
      canonicalHexagonVertices_def, hc, hsn]
  · have harg : (5 : ℝ) * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 := by ring
    have hc : Real.cos ((5 : ℝ) * Real.pi / 3) = 1 / 2 := by
      rw [harg, Real.cos_two_pi_sub, Real.cos_pi_div_three]
    have hsn : Real.sin ((5 : ℝ) * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      rw [harg, Real.sin_two_pi_sub, Real.sin_pi_div_three]
    ext i; fin_cases i <;> simp [regularToCanonicalLinearMt, regularHexagonVertices_def,
      canonicalHexagonVertices_def, hc, hsn]

private lemma lassakHeptagon_standing_hyps {w z : ℝ} (hw : w ∈ Set.Icc (1 : ℝ) 2)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    IsConvexBody (lassakHeptagon w z) ∧
      IsInscribedAffineRegularHexagon canonicalHexagon 0 (lassakHeptagon w z) ∧
      lassakHeptagon w z ⊆
        canonicalHexagon ∪ starTriangle 0 ∪ starTriangle 1 ∪ starTriangle 2 ∧
      horizReflect '' lassakHeptagon w z = lassakHeptagon w z ∧
      ∀ p ∈ lassakHeptagon w z, (w - 1) * p 0 + p 1 ≤ w ∧ -(w - 1) * p 0 + p 1 ≤ w := by
  have hH_sub : canonicalHexagon ⊆ lassakHeptagon w z := fun p hp ↦ Or.inl (Or.inl (Or.inl hp))
  have h_body : IsConvexBody (lassakHeptagon w z) := by
    refine ⟨convex_lassakHeptagon hw hz, ?_,
      isConvexBody_canonicalHexagon.1.nonempty_interior.mono (interior_mono hH_sub)⟩
    rw [lassakHeptagon_def]
    exact ((isConvexBody_canonicalHexagon.1.isCompact.union
      ((Set.toFinite _).isCompact_convexHull ℝ)).union
      ((Set.toFinite _).isCompact_convexHull ℝ)).union
      ((Set.toFinite _).isCompact_convexHull ℝ)
  have h_half := lassakHeptagon_eq_halfspaces hw hz
  have hfr_canon : ∀ i : Fin 6, canonicalHexagonVertices i ∈ frontier (lassakHeptagon w z) := by
    intro i
    refine ⟨subset_closure (hH_sub (subset_convexHull ℝ _ ⟨i, rfl⟩)), ?_⟩
    intro hint
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    fin_cases i
    · let p : EuclideanSpace ℝ (Fin 2) := !₂[1, 1 + δ]
      have hp : p ∈ lassakHeptagon w z := interior_subset (hball (by
        rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        dsimp [p]
        suffices Real.sqrt (δ ^ 2) < ε by simpa [canonicalHexagonVertices_def]
        rw [Real.sqrt_sq hδ.le]
        dsimp [δ]; linarith))
      rw [h_half] at hp
      simp only [mem_ofPred_eq, p, Matrix.cons_val_zero, Matrix.cons_val_one] at hp
      linarith [hp.2.2.2.1]
    · let p : EuclideanSpace ℝ (Fin 2) := !₂[-1, 1 + δ]
      have hp : p ∈ lassakHeptagon w z := interior_subset (hball (by
        rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        dsimp [p]
        suffices Real.sqrt (δ ^ 2) < ε by simpa [canonicalHexagonVertices_def]
        rw [Real.sqrt_sq hδ.le]
        dsimp [δ]; linarith))
      rw [h_half] at hp
      simp only [mem_ofPred_eq, p, Matrix.cons_val_zero, Matrix.cons_val_one] at hp
      linarith [hp.2.2.2.2.1]
    · let p : EuclideanSpace ℝ (Fin 2) := !₂[-2 - δ, 0]
      have hp : p ∈ lassakHeptagon w z := interior_subset (hball (by
        rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        dsimp [p]
        simp [canonicalHexagonVertices_def]
        ring_nf
        rw [Real.sqrt_sq hδ.le]
        dsimp [δ]; linarith))
      rw [h_half] at hp
      simp only [mem_ofPred_eq, p, Matrix.cons_val_zero, Matrix.cons_val_one] at hp
      linarith [hp.2.2.1]
    · let p : EuclideanSpace ℝ (Fin 2) := !₂[-1, -1 - δ]
      have hp : p ∈ lassakHeptagon w z := interior_subset (hball (by
        rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        dsimp [p]
        simp [canonicalHexagonVertices_def]
        ring_nf
        rw [Real.sqrt_sq hδ.le]
        dsimp [δ]; linarith))
      rw [h_half] at hp
      simp only [mem_ofPred_eq, p, Matrix.cons_val_zero, Matrix.cons_val_one] at hp
      linarith [hp.1]
    · let p : EuclideanSpace ℝ (Fin 2) := !₂[1, -1 - δ]
      have hp : p ∈ lassakHeptagon w z := interior_subset (hball (by
        rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        dsimp [p]
        simp [canonicalHexagonVertices_def]
        ring_nf
        rw [Real.sqrt_sq hδ.le]
        dsimp [δ]; linarith))
      rw [h_half] at hp
      simp only [mem_ofPred_eq, p, Matrix.cons_val_zero, Matrix.cons_val_one] at hp
      linarith [hp.1]
    · let p : EuclideanSpace ℝ (Fin 2) := !₂[2 + δ, 0]
      have hp : p ∈ lassakHeptagon w z := interior_subset (hball (by
        rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        dsimp [p]
        suffices Real.sqrt (δ ^ 2) < ε by simpa [canonicalHexagonVertices_def]
        rw [Real.sqrt_sq hδ.le]
        dsimp [δ]; linarith))
      rw [h_half] at hp
      simp only [mem_ofPred_eq, p, Matrix.cons_val_zero, Matrix.cons_val_one] at hp
      linarith [hp.2.1]
  have h_insc : IsInscribedAffineRegularHexagon canonicalHexagon 0 (lassakHeptagon w z) := by
    refine ⟨regularToCanonicalLinearMt.toAffineEquiv, ?_, by simp, ?_⟩
    · rw [regularHexagon_def, canonicalHexagon_def, ← AffineEquiv.coe_toAffineMap,
        AffineMap.image_convexHull, ← Set.range_comp]
      congr 1
      ext x
      simp only [AffineEquiv.coe_toAffineMap, LinearEquiv.coe_toAffineEquiv, Function.comp_apply,
        regularToCanonicalLinearMt_vertex, Set.mem_range]
      constructor
      · rintro ⟨j, hj⟩
        refine ⟨j - 5, ?_⟩
        have hidx : j - 5 + 5 = j := sub_add_cancel j 5
        rwa [hidx]
      · rintro ⟨k, hk⟩
        exact ⟨k + 5, hk⟩
    · intro k
      change regularToCanonicalLinearMt (regularHexagonVertices k) ∈ frontier (lassakHeptagon w z)
      rw [regularToCanonicalLinearMt_vertex]
      exact hfr_canon (k + 5)
  have hw0 : w ≠ 0 := by linarith [hw.1]
  have hw_pos : 0 < w := by linarith [hw.1]
  have h_upper : lassakHeptagon w z ⊆
      canonicalHexagon ∪ starTriangle 0 ∪ starTriangle 1 ∪ starTriangle 2 := by
    rintro p (((hpHex | hpTop) | hpR) | hpL)
    · exact Or.inl (Or.inl (Or.inl hpHex))
    · refine Or.inl (Or.inr ?_)
      refine convexHull_min ?_ (convex_convexHull ℝ _) hpTop
      rintro q (rfl | rfl | rfl)
      · exact mem_starTriangle_one_of_coords_mt
          (by simp [canonicalHexagonVertices_def])
          (by simp [canonicalHexagonVertices_def]; norm_num)
          (by simp [canonicalHexagonVertices_def])
      · exact mem_starTriangle_one_of_coords_mt
          (by simp [apexPoint_def, hw.1])
          (by simp [apexPoint_def, hw.2])
          (by simp [apexPoint_def, hw.2])
      · exact mem_starTriangle_one_of_coords_mt
          (by simp [canonicalHexagonVertices_def])
          (by simp [canonicalHexagonVertices_def])
          (by simp [canonicalHexagonVertices_def]; norm_num)
    · refine Or.inl (Or.inl (Or.inr ?_))
      refine convexHull_min ?_ (convex_convexHull ℝ _) hpR
      rintro q (rfl | rfl | rfl)
      · exact mem_starTriangle_zero_of_coords
          (by simp [canonicalHexagonVertices_def]; norm_num)
          (by simp [canonicalHexagonVertices_def])
          (by simp [canonicalHexagonVertices_def])
      · exact mem_starTriangle_zero_of_coords
          (by simp [canonicalHexagonVertices_def])
          (by simp [canonicalHexagonVertices_def])
          (by simp [canonicalHexagonVertices_def])
      · exact mem_starTriangle_zero_of_coords
          (by
            simp only [wingControlRight_def, Matrix.cons_val_zero, Matrix.cons_val_one]
            have h1 : 0 ≤ z * ((4 - 2 * w) / w) :=
              mul_nonneg hz.1 (div_nonneg (by linarith [hw.2]) hw_pos.le)
            have heq : z * (2 / w) + 1 + (z * ((2 - 2 * w) / w) + 1) =
                2 + z * ((4 - 2 * w) / w) := by field_simp [hw0]; ring
            linarith)
          (by
            simp only [wingControlRight_def, Matrix.cons_val_zero, Matrix.cons_val_one]
            have h1 : z * ((2 - 2 * w) / w) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hz.1
                (div_nonpos_of_nonpos_of_nonneg (by linarith [hw.1]) hw_pos.le)
            linarith)
          (by
            simp only [wingControlRight_def, Matrix.cons_val_zero, Matrix.cons_val_one]
            have heq : z * (2 / w) + 1 - (z * ((2 - 2 * w) / w) + 1) = 2 * z := by
              field_simp [hw0]; ring
            linarith [hz.2])
    · refine Or.inr ?_
      refine convexHull_min ?_ (convex_convexHull ℝ _) hpL
      rintro q (rfl | rfl | rfl)
      · exact mem_starTriangle_two_of_coords
          (by simp [canonicalHexagonVertices_def]; norm_num)
          (by simp [canonicalHexagonVertices_def])
          (by simp [canonicalHexagonVertices_def])
      · exact mem_starTriangle_two_of_coords
          (by simp [canonicalHexagonVertices_def])
          (by simp [canonicalHexagonVertices_def])
          (by simp [canonicalHexagonVertices_def])
      · exact mem_starTriangle_two_of_coords
          (by
            simp only [wingControlLeft_def, Matrix.cons_val_zero, Matrix.cons_val_one]
            have h1 : 0 ≤ z * ((4 - 2 * w) / w) :=
              mul_nonneg hz.1 (div_nonneg (by linarith [hw.2]) hw_pos.le)
            have heq : -( -(z * (2 / w) + 1)) + (z * ((2 - 2 * w) / w) + 1) =
                2 + z * ((4 - 2 * w) / w) := by field_simp [hw0]; ring
            linarith)
          (by
            simp only [wingControlLeft_def, Matrix.cons_val_zero, Matrix.cons_val_one]
            have h1 : z * ((2 - 2 * w) / w) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hz.1
                (div_nonpos_of_nonpos_of_nonneg (by linarith [hw.1]) hw_pos.le)
            linarith)
          (by
            simp only [wingControlLeft_def, Matrix.cons_val_zero, Matrix.cons_val_one]
            have heq : -(-(z * (2 / w) + 1)) - (z * ((2 - 2 * w) / w) + 1) = 2 * z := by
              field_simp [hw0]; ring
            linarith [hz.2])
  have h_sym : horizReflect '' lassakHeptagon w z = lassakHeptagon w z := by
    have hrefl_mem : ∀ p ∈ lassakHeptagon w z, horizReflect p ∈ lassakHeptagon w z := by
      intro p hp
      rw [h_half] at hp ⊢
      simp only [mem_ofPred_eq, horizReflect_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hp ⊢
      exact ⟨hp.1, by linarith [hp.2.2.1], by linarith [hp.2.1],
        by linarith [hp.2.2.2.2.1], by linarith [hp.2.2.2.1],
        by linarith [hp.2.2.2.2.2.2], by linarith [hp.2.2.2.2.2.1]⟩
    ext p
    refine ⟨fun ⟨q, hq, h⟩ ↦ h ▸ hrefl_mem q hq, fun hp ↦ ⟨horizReflect p, hrefl_mem p hp, ?_⟩⟩
    ext j; fin_cases j <;> simp [horizReflect_apply]
  have h_supp : ∀ p ∈ lassakHeptagon w z,
      (w - 1) * p 0 + p 1 ≤ w ∧ -(w - 1) * p 0 + p 1 ≤ w := by
    intro p hp
    rw [h_half] at hp
    simp only [mem_ofPred_eq] at hp
    exact ⟨hp.2.2.2.1, hp.2.2.2.2.1⟩
  exact ⟨h_body, h_insc, h_upper, h_sym, h_supp⟩

/-- Sharpness witness (`arXiv:2202.01815v4`, Section 2): `sharpnessPentagon` is a planar convex
body with `canonicalHexagon` inscribed at center `0` and centroid `(0, 4 / 21)` on the boundary of
`(4 / 21) • canonicalHexagon`. -/
theorem exists_sharpness_pentagon :
    IsConvexBody sharpnessPentagon ∧
      IsInscribedAffineRegularHexagon canonicalHexagon 0 sharpnessPentagon ∧
      centroid sharpnessPentagon =
        (2 / 21 : ℝ) • (canonicalHexagonVertices 0 + canonicalHexagonVertices 1) := by
  have hP_eq : sharpnessPentagon = lassakHeptagon 2 1 := rfl
  obtain ⟨hP_body, h_insc, _, hsym_P, _⟩ := lassakHeptagon_standing_hyps
    (by norm_num : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2) (by norm_num : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
  have hcenX : centroid sharpnessPentagon 0 = 0 := by
    have hcent_img := centroid_image_linearIsometryEquiv horizReflect sharpnessPentagon
    rw [hP_eq, hsym_P] at hcent_img
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hcent_img
    simp only [horizReflect_apply, Matrix.cons_val_zero] at h0
    rw [hP_eq]
    linarith
  have hcenY : centroid sharpnessPentagon 1 = 4 / 21 := by
    have h1 := (cenY_lassakHeptagon_eq
      (by norm_num : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2)
      (by norm_num : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)).2
    rw [← cenY_def, hP_eq, h1, heptagonCenY_one_eq (by norm_num)]
    norm_num
  have hcent_eq : centroid sharpnessPentagon =
      (2 / 21 : ℝ) • (canonicalHexagonVertices 0 + canonicalHexagonVertices 1) := by
    ext j; fin_cases j
    · simp [hcenX, canonicalHexagonVertices_def]
    · simp [hcenY, canonicalHexagonVertices_def]; norm_num
  exact ⟨hP_body, h_insc, hcent_eq⟩

/-- Optimality of $4 / 21$ (`arXiv:2202.01815v4`, Section 2): no smaller nonnegative homothety
ratio $r < 4 / 21$ contains the centroid of every planar convex body relative to an inscribed
affine-regular hexagon. -/
theorem four_div_21_optimal (r : ℝ) (hr : 0 ≤ r)
    (hall : ∀ {A H : Set (EuclideanSpace ℝ (Fin 2))} {c : EuclideanSpace ℝ (Fin 2)},
      IsConvexBody A → IsInscribedAffineRegularHexagon H c A →
      centroid A ∈ (fun x : EuclideanSpace ℝ (Fin 2) ↦ r • (x - c) + c) '' H) :
    4 / 21 ≤ r := by
  obtain ⟨hP_body, hP_insc, hP_cent⟩ := exists_sharpness_pentagon
  have hmem := hall hP_body hP_insc
  rw [hP_cent] at hmem
  obtain ⟨x, hxH, hxeq⟩ := hmem
  have hx1 : x 1 ≤ 1 := (abs_le.mp ((mem_canonicalHexagon_iff x).mp hxH).1).2
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hxeq
  simp only [sub_zero, add_zero, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply,
    canonicalHexagonVertices_def, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  norm_num at h1
  nlinarith

/-! ### Geometric counterexamples for printed intermediate proof claims in `arXiv:2202.01815v4` -/

/-- Counterexample for Section 2, Part 5 (Eq. (8)) at $w = 7/4 \in [w_0, 2]$: the right wing
$W_1 = a_1 a_6 p_1(z_w)$ does not have vertical centroid $(z_w \frac{2 - 2w}{w} + 1) / 2$, and that
quantity lies strictly below $\mathrm{cen}_y(G(w, z_w))$ (so testing $(z_w \frac{2-2w}{w} + 1)/2
\le \mathrm{cen}_y(G)$ runs in the reverse direction from $\mathrm{cen}_y(V) \ge
\mathrm{cen}_y(G)$). -/
theorem not_part5_wing_centroid_and_eq8 :
    (7 / 4 : ℝ) ∈ Set.Icc lassakW0 2 ∧
      cenY (wingTriangleRight (7 / 4) (lassakZw (7 / 4))) ≠
        (lassakZw (7 / 4) * ((2 - 2 * (7 / 4)) / (7 / 4)) + 1) / 2 ∧
      (lassakZw (7 / 4) * ((2 - 2 * (7 / 4)) / (7 / 4)) + 1) / 2 <
        cenY (lassakHeptagon (7 / 4) (lassakZw (7 / 4))) := by
  set w : ℝ := 7 / 4
  set z : ℝ := lassakZw w
  have hw_w0 : w ∈ Set.Icc lassakW0 2 := ⟨by dsimp [w]; linarith [lassakW0_lt], by norm_num⟩
  have hw_ioo : w ∈ Set.Ioo (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hw_icc : w ∈ Set.Icc (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hz_ge : (5 / 7 : ℝ) ≤ z := lassakZw_ge_five_sevenths ⟨hw_ioo.1, hw_ioo.2.le⟩
  have hz_le : z ≤ 1 := (lassakZw_le_one_iff ⟨hw_ioo.1, hw_ioo.2.le⟩).mpr hw_w0.1
  have hz_icc : z ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hz_le⟩
  have hdet : 0 < (canonicalHexagonVertices 5 0 - canonicalHexagonVertices 0 0) *
      (wingControlRight w z 1 - canonicalHexagonVertices 0 1) -
      (wingControlRight w z 0 - canonicalHexagonVertices 0 0) *
      (canonicalHexagonVertices 5 1 - canonicalHexagonVertices 0 1) := by
    simp [canonicalHexagonVertices_def, wingControlRight_def, w]
    linarith
  have hcenW : cenY (wingTriangleRight w z) =
      (1 + 0 + (z * ((2 - 2 * w) / w) + 1)) / 3 := by
    rw [wingTriangleRight_def, (volumeReal_and_cenY_triangle hdet).2]
    simp [canonicalHexagonVertices_def, wingControlRight_def]
  have hcenG : cenY (lassakHeptagon w z) = (2 / 3 : ℝ) * (z * ((2 - 2 * w) / w) + 1) := by
    rw [(cenY_lassakHeptagon_eq hw_icc hz_icc).2, ← two_thirds_p1Y_eq_heptagonCenY hw_ioo]
    dsimp [z]
    ring
  have hp1_pos : 0 < z * ((2 - 2 * w) / w) + 1 := by
    dsimp [w]
    linarith
  refine ⟨hw_w0, ?_, ?_⟩
  · rw [hcenW]
    dsimp [w]
    linarith
  · rw [hcenG]
    linarith

/-- Counterexample for Section 2, Part 7 (`arXivCentroid.tex`, $\mathrm{cen}_y(A_1'') \le
\mathrm{cen}_y(p_1 a_6 m_1)$): at $w = 7/4 \in [w_0, 2]$ and $z' = (z_w + 1)/2 \in (z_w, 1)$, the
heptagon $A = G(w, z')$ satisfies every standing and local hypothesis of Parts 1–7, yet
$A_1'' = A \cap p_1(z_w) a_6 m_1 = p_1(z_w) a_6 p_1(z')$ has vertical centroid strictly greater than
$\mathrm{cen}_y(p_1(z_w) a_6 m_1)$. -/
theorem not_part7_outerCap_cenY_le :
    let w : ℝ := 7 / 4
    let z' : ℝ := (lassakZw w + 1) / 2
    let A : Set (EuclideanSpace ℝ (Fin 2)) := lassakHeptagon w z'
    w ∈ Set.Icc lassakW0 2 ∧
      IsConvexBody A ∧
      IsInscribedAffineRegularHexagon canonicalHexagon 0 A ∧
      A ⊆ canonicalHexagon ∪ starTriangle 0 ∪ starTriangle 1 ∪ starTriangle 2 ∧
      horizReflect '' A = A ∧
      (∀ p ∈ A, (w - 1) * p 0 + p 1 ≤ w ∧ -(w - 1) * p 0 + p 1 ≤ w) ∧
      cenY (outerCapTriangleRight w (lassakZw w)) <
        cenY (A ∩ outerCapTriangleRight w (lassakZw w)) := by
  dsimp only
  set w : ℝ := 7 / 4
  set z : ℝ := lassakZw w
  set z' : ℝ := (z + 1) / 2
  set A : Set (EuclideanSpace ℝ (Fin 2)) := lassakHeptagon w z'
  have hw_w0 : w ∈ Set.Icc lassakW0 2 := ⟨by dsimp [w]; linarith [lassakW0_lt], by norm_num⟩
  have hw_ioo : w ∈ Set.Ioo (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hw_icc : w ∈ Set.Icc (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hz_ge : (5 / 7 : ℝ) ≤ z := lassakZw_ge_five_sevenths ⟨hw_ioo.1, hw_ioo.2.le⟩
  have hz_le : z ≤ 1 := (lassakZw_le_one_iff ⟨hw_ioo.1, hw_ioo.2.le⟩).mpr hw_w0.1
  have hz_ne1 : z ≠ 1 := by
    intro h1
    have hq := heptagonQuad_lassakZw ⟨hw_ioo.1, hw_ioo.2.le⟩
    change heptagonQuad w z = 0 at hq
    rw [h1, heptagonQuad_def] at hq
    dsimp [w] at hq
    norm_num at hq
  have hz_lt1 : z < 1 := lt_of_le_of_ne hz_le hz_ne1
  have hz'_gt : z < z' := by dsimp [z']; linarith
  have hz'_lt1 : z' < 1 := by dsimp [z']; linarith
  have hz'_icc : z' ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hz'_lt1.le⟩
  obtain ⟨hA_body, hA_insc, hA_upper, hA_sym, hA_supp⟩ :=
    lassakHeptagon_standing_hyps hw_icc hz'_icc
  have h_inter : A ∩ outerCapTriangleRight w z =
      convexHull ℝ {canonicalHexagonVertices 5, wingControlRight w z', wingControlRight w z} := by
    apply Subset.antisymm
    · intro p ⟨hpA, hpCap⟩
      have hdet_cap : 0 < (wingTipRight w 0 - canonicalHexagonVertices 5 0) *
          (wingControlRight w z 1 - canonicalHexagonVertices 5 1) -
          (wingControlRight w z 0 - canonicalHexagonVertices 5 0) *
          (wingTipRight w 1 - canonicalHexagonVertices 5 1) := by
        simp [canonicalHexagonVertices_def, wingTipRight_def, wingControlRight_def, w]
        linarith
      have hind := det_triangleRayAffineEquiv (canonicalHexagonVertices 5)
        (wingTipRight w) (wingControlRight w z) hdet_cap.ne'
      have hcap_eq : outerCapTriangleRight w z =
          convexHull ℝ {canonicalHexagonVertices 5, wingTipRight w, wingControlRight w z} := by
        rw [outerCapTriangleRight_def]; congr 1; ext x; simp; tauto
      rw [hcap_eq, ← triangleRayAffineEquiv_image_unitClosedTriangle hind] at hpCap
      obtain ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, hp_eq⟩ := hpCap
      have hp_lin : p = (1 - s - t) • canonicalHexagonVertices 5 +
          s • wingTipRight w + t • wingControlRight w z := by
        rw [← hp_eq, triangleRayAffineEquiv_apply]
        module
      have hp_half : (w - 2 * z' * (w - 1)) * p 0 + (w - 2 * z') * p 1 ≤
          2 * (w - 2 * z' * (w - 1)) := by
        have h1 := hpA
        rw [show A = lassakHeptagon w z' from rfl,
          lassakHeptagon_eq_halfspaces hw_icc hz'_icc] at h1
        simp only [mem_ofPred_eq] at h1
        exact h1.2.2.2.2.2.1
      have h_st_ineq : s * (1 - z') ≤ t * (z' - z) := by
        have h_eval : (w - 2 * z' * (w - 1)) * p 0 + (w - 2 * z') * p 1 -
            2 * (w - 2 * z' * (w - 1)) =
            (1 / 2 : ℝ) * (s * (1 - z') - t * (z' - z)) := by
          rw [hp_lin]
          simp [canonicalHexagonVertices_def, wingTipRight_def, wingControlRight_def, w]
          ring
        have h_nonpos : (1 / 2 : ℝ) * (s * (1 - z') - t * (z' - z)) ≤ 0 :=
          h_eval ▸ sub_nonpos.mpr hp_half
        linarith
      have h_dz : 0 < z' - z := sub_pos.mpr hz'_gt
      have h_coeff_z : 0 ≤ t - s * (1 - z') / (z' - z) := by
        rw [sub_nonneg, div_le_iff₀ h_dz]
        exact h_st_ineq
      have h_coeff_z' : 0 ≤ s * (1 - z) / (z' - z) :=
        div_nonneg (mul_nonneg hs (sub_nonneg.mpr hz_le)) h_dz.le
      have hp_comb : p = (1 - s - t) • canonicalHexagonVertices 5 +
          (s * (1 - z) / (z' - z)) • wingControlRight w z' +
          (t - s * (1 - z') / (z' - z)) • wingControlRight w z := by
        rw [hp_lin]
        ext j; fin_cases j <;>
          (simp [canonicalHexagonVertices_def, wingTipRight_def, wingControlRight_def, w];
           field_simp [h_dz.ne']; ring)
      rw [hp_comb]
      exact mem_convex_of_three_mt (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (by linarith) h_coeff_z' h_coeff_z
        (by field_simp [h_dz.ne']; ring)
    · refine convexHull_min ?_ (hA_body.convex.inter (convex_convexHull ℝ _))
      have hz'_pos : 0 < z' := by linarith
      rintro q (rfl | rfl | rfl)
      · exact ⟨Or.inl (Or.inl (Or.inl (subset_convexHull ℝ _ ⟨5, rfl⟩))),
          subset_convexHull ℝ _ (by simp)⟩
      · refine ⟨Or.inl (Or.inr (subset_convexHull ℝ _ (by simp))), ?_⟩
        have h_eq : wingControlRight w z' =
            ((1 - z') / (1 - z)) • wingControlRight w z + (0 : ℝ) • canonicalHexagonVertices 5 +
            ((z' - z) / (1 - z)) • wingTipRight w := by
          ext j; fin_cases j <;>
            (simp [canonicalHexagonVertices_def, wingTipRight_def, wingControlRight_def, w];
             field_simp [(sub_pos.mpr hz_lt1).ne']; ring)
        rw [h_eq, outerCapTriangleRight_def]
        exact mem_convex_of_three_mt (convex_convexHull ℝ _)
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
          (div_nonneg (sub_nonneg.mpr hz'_lt1.le) (sub_nonneg.mpr hz_le)) le_rfl
          (div_nonneg (sub_nonneg.mpr hz'_gt.le) (sub_nonneg.mpr hz_le))
          (by field_simp [(sub_pos.mpr hz_lt1).ne']; ring)
      · refine ⟨Or.inl (Or.inr ?_), subset_convexHull ℝ _ (by simp)⟩
        have h_eq : wingControlRight w z =
            ((z' - z) / z') • canonicalHexagonVertices 0 + (0 : ℝ) • canonicalHexagonVertices 5 +
            (z / z') • wingControlRight w z' := by
          ext j; fin_cases j <;>
            (simp [canonicalHexagonVertices_def, wingControlRight_def, w];
             field_simp [hz'_pos.ne']; ring)
        rw [h_eq, wingTriangleRight_def]
        exact mem_convex_of_three_mt (convex_convexHull ℝ _)
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
          (div_nonneg (sub_nonneg.mpr hz'_gt.le) hz'_pos.le) le_rfl
          (div_nonneg (by linarith) hz'_pos.le)
          (by field_simp [hz'_pos.ne']; ring)
  have hdet_cap : 0 < (wingTipRight w 0 - canonicalHexagonVertices 5 0) *
      (wingControlRight w z 1 - canonicalHexagonVertices 5 1) -
      (wingControlRight w z 0 - canonicalHexagonVertices 5 0) *
      (wingTipRight w 1 - canonicalHexagonVertices 5 1) := by
    simp [canonicalHexagonVertices_def, wingTipRight_def, wingControlRight_def, w]
    linarith
  have hdet_sub : 0 < (wingControlRight w z' 0 - canonicalHexagonVertices 5 0) *
      (wingControlRight w z 1 - canonicalHexagonVertices 5 1) -
      (wingControlRight w z 0 - canonicalHexagonVertices 5 0) *
      (wingControlRight w z' 1 - canonicalHexagonVertices 5 1) := by
    simp [canonicalHexagonVertices_def, wingControlRight_def, w]
    linarith
  have hcap_eq : outerCapTriangleRight w z =
      convexHull ℝ {canonicalHexagonVertices 5, wingTipRight w, wingControlRight w z} := by
    rw [outerCapTriangleRight_def]; congr 1; ext x; simp; tauto
  have hcen_cap : cenY (outerCapTriangleRight w z) =
      (0 + (2 - w) / w + (z * ((2 - 2 * w) / w) + 1)) / 3 := by
    rw [hcap_eq, (volumeReal_and_cenY_triangle hdet_cap).2]
    simp [canonicalHexagonVertices_def, wingTipRight_def, wingControlRight_def]
  have hcen_sub : cenY (A ∩ outerCapTriangleRight w z) =
      (0 + (z' * ((2 - 2 * w) / w) + 1) + (z * ((2 - 2 * w) / w) + 1)) / 3 := by
    rw [h_inter, (volumeReal_and_cenY_triangle hdet_sub).2]
    simp [canonicalHexagonVertices_def, wingControlRight_def]
  refine ⟨hw_w0, hA_body, hA_insc, hA_upper, hA_sym, hA_supp, ?_⟩
  rw [hcen_cap, hcen_sub]
  dsimp [w]
  linarith

/-- Counterexample for Section 2, Part 8 (`arXivCentroid.tex`, $\mathrm{cen}_y(a_1 a_6 m_1) =
\frac{4 - 2w}{3w}$ and $\mathrm{cen}_y(V_1) \le \frac{4 - 2w}{3w}$): at $w = 3/2 \in [1, w_0]$, the
body $A = G(3/2, 0)$ satisfies every standing and local hypothesis of Part 8, while the right wing
$W_1 = a_1 a_6 m_1$ and its removed complement $V_1 = W_1 \setminus A$ both have vertical centroid
$4/9 > 2/9 = \frac{4 - 2w}{3w}$. -/
theorem not_part8_wing_centroid_and_le :
    let w : ℝ := 3 / 2
    let A : Set (EuclideanSpace ℝ (Fin 2)) := lassakHeptagon w 0
    w ∈ Set.Icc (1 : ℝ) lassakW0 ∧
      IsConvexBody A ∧
      IsInscribedAffineRegularHexagon canonicalHexagon 0 A ∧
      A ⊆ canonicalHexagon ∪ starTriangle 0 ∪ starTriangle 1 ∪ starTriangle 2 ∧
      horizReflect '' A = A ∧
      (∀ p ∈ A, (w - 1) * p 0 + p 1 ≤ w ∧ -(w - 1) * p 0 + p 1 ≤ w) ∧
      cenY (wingTriangleRight w 1) = 4 / 9 ∧
      (4 - 2 * w) / (3 * w) = 2 / 9 ∧
      cenY (wingTriangleRight w 1 \ A) = 4 / 9 ∧
      ¬ (cenY (wingTriangleRight w 1 \ A) ≤ (4 - 2 * w) / (3 * w)) := by
  dsimp only
  set w : ℝ := 3 / 2
  set A : Set (EuclideanSpace ℝ (Fin 2)) := lassakHeptagon w 0
  have hw_w0 : w ∈ Set.Icc (1 : ℝ) lassakW0 := ⟨by norm_num, by dsimp [w]; linarith [lassakW0_gt]⟩
  have hw_icc : w ∈ Set.Icc (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hA_body, hA_insc, hA_upper, hA_sym, hA_supp⟩ :=
    lassakHeptagon_standing_hyps hw_icc ⟨le_rfl, zero_le_one⟩
  have hdet : 0 < (canonicalHexagonVertices 5 0 - canonicalHexagonVertices 0 0) *
      (wingControlRight w 1 1 - canonicalHexagonVertices 0 1) -
      (wingControlRight w 1 0 - canonicalHexagonVertices 0 0) *
      (canonicalHexagonVertices 5 1 - canonicalHexagonVertices 0 1) := by
    simp only [canonicalHexagonVertices_def, wingControlRight_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, w]
    norm_num
  have hcenW : cenY (wingTriangleRight w 1) = 4 / 9 := by
    rw [wingTriangleRight_def, (volumeReal_and_cenY_triangle hdet).2]
    simp only [canonicalHexagonVertices_def, wingControlRight_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, w]
    norm_num
  have hline_null : volume {p : EuclideanSpace ℝ (Fin 2) | p 0 + p 1 = 2} = 0 := by
    let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).toLinearMap +
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).toLinearMap
    have hL : LinearMap.ker L ≠ ⊤ := by
      intro h
      have hm : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ LinearMap.ker L :=
        h.symm ▸ Submodule.mem_top
      simp [L] at hm
    have heq : {p : EuclideanSpace ℝ (Fin 2) | p 0 + p 1 = 2} =
        (!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) +ᵥ
          (LinearMap.ker L : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext p
      simp only [mem_ofPred_eq, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe,
        LinearMap.mem_ker, L, LinearMap.add_apply, ContinuousLinearMap.coe_coe, PiLp.proj_apply,
        PiLp.add_apply, PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> intro h <;> linarith
    rw [heq, measure_vadd]
    exact Measure.addHaar_submodule volume (LinearMap.ker L) hL
  have h_inter_sub : wingTriangleRight w 1 ∩ A ⊆
      {p : EuclideanSpace ℝ (Fin 2) | p 0 + p 1 = 2} := by
    intro p ⟨hpW, hpA⟩
    have hge : 2 ≤ p 0 + p 1 := by
      have hconv : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | 2 ≤ q 0 + q 1} := by
        intro x hx y hy a b ha hb hab
        simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        nlinarith
      have hsub : wingTriangleRight w 1 ⊆ {q : EuclideanSpace ℝ (Fin 2) | 2 ≤ q 0 + q 1} := by
        refine convexHull_min ?_ hconv
        rintro q (rfl | rfl | rfl) <;>
          (simp only [mem_ofPred_eq, canonicalHexagonVertices_def, wingControlRight_def,
            Matrix.cons_val_zero, Matrix.cons_val_one, w]; norm_num)
      exact hsub hpW
    have hle : p 0 + p 1 ≤ 2 := by
      have h1 := hpA
      rw [show A = lassakHeptagon w 0 from rfl,
        lassakHeptagon_eq_halfspaces hw_icc ⟨le_rfl, zero_le_one⟩] at h1
      simp only [mem_ofPred_eq, w] at h1
      linarith [h1.2.2.2.2.2.1]
    simp only [mem_ofPred_eq]
    linarith
  have h_ae : (wingTriangleRight w 1 \ A) =ᵐ[volume] wingTriangleRight w 1 := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun p ⟨hp1, hp2⟩ ↦ False.elim (hp2 hp1.1)) measure_empty,
      measure_mono_null (fun p ⟨hpW, hpNot⟩ ↦ ?_) hline_null⟩
    have hpA : p ∈ A := by
      by_contra hnot
      exact hpNot ⟨hpW, hnot⟩
    exact h_inter_sub ⟨hpW, hpA⟩
  have hcen_sdiff : cenY (wingTriangleRight w 1 \ A) = 4 / 9 := by
    rw [cenY_def, centroid_def, measureReal_def, measure_congr h_ae, ← measureReal_def,
      setIntegral_congr_set h_ae, ← centroid_def, ← cenY_def, hcenW]
  refine ⟨hw_w0, hA_body, hA_insc, hA_upper, hA_sym, hA_supp, hcenW, ?_, hcen_sdiff, ?_⟩
  · dsimp [w]; norm_num
  · rw [hcen_sdiff]; dsimp [w]; norm_num

end Papers.arxiv_2202_01815
