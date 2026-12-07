module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph O'Rourke, "Every Combinatorial
   Polyhedron Can Unfold with Overlap", arXiv:2212.14721 (v2), https://arxiv.org/abs/2212.14721.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Triangle

/-!
# Special Triangle Conditions and Two-Hinge $20^\circ$ Curvature Overlap

Formalizes the two-dimensional triangle overlap geometry from Joseph O'Rourke,
*Every Combinatorial Polyhedron Can Unfold with Overlap* (`arXiv:2212.14721v2`), under standard
Lean axioms:

1. **Smallest Angle Bound (`≤ π / 3`) and Side-Length Ordering**:
   In any non-collinear triangle $\{p_1, p_2, p_3\}$ in a real inner product space, the interior
   angles sum to $\pi$, at least one vertex $a_2$ has interior angle in $(0, \pi / 3]$, and the
   other two vertices can be labeled $(a_1, a_3)$ with $0 < \|a_1 - a_2\| \le \|a_3 - a_2\|$
   (`exists_angle_le_pi_div_three`,
   `exists_triangle_labeling_angle_le_pi_div_three_and_dist_le`).
2. **The $20^\circ$ ($\pi / 9$) Curvature Threshold and Two-Hinge Rotation Model**:
   Models the two-hinge unfolding of $\triangle = \mathrm{conv}\{a_1, a_2, a_3\}$ in
   `EuclideanSpace ℝ (Fin 2)` across vertex curvatures $\omega_1, \omega_2$ (`firstHingeA3`,
   `twoHingeA2`, `twoHingeA3`), proving both the $\omega_1 = \omega_2 = \pi / 9 = 20^\circ$
   boundary grazing case at $\alpha_2 = \pi / 3$ (`equilateral_omega_pi_div_nine_grazes_a2`) and
   strict interior overlap for $0 < \alpha_2 \le \pi / 3$, $0 < \|a_1 - a_2\| \le \|a_3 - a_2\|$,
   $0 < \omega_1, \omega_2 < \pi / 9$ (`twoHinge_openSegment_intersects_edge_a1_a2`,
   `twoHinge_openSegment_intersects_edge_a2_a3`, `twoHinge_segment_intersects_triangle_interior`,
   `twoHinge_open_triangles_overlap`, `twoHinge_open_polygons_overlap`).

## Main declarations

* `Papers.arxiv_2212_14721.exists_le_pi_div_three_of_add_eq_pi`,
  `Papers.arxiv_2212_14721.angle_sum_eq_pi_of_ne`,
  `Papers.arxiv_2212_14721.exists_angle_le_pi_div_three`,
  `Papers.arxiv_2212_14721.exists_triangle_labeling_angle_le_pi_div_three_and_dist_le`
* `Papers.arxiv_2212_14721.curvatureThreshold`,
  `Papers.arxiv_2212_14721.triangleFrameE1`, `Papers.arxiv_2212_14721.triangleFrameE2`,
  `Papers.arxiv_2212_14721.firstHingeA3`, `Papers.arxiv_2212_14721.twoHingeA2`,
  `Papers.arxiv_2212_14721.twoHingeA3`,
  `Papers.arxiv_2212_14721.equilateral_omega_pi_div_nine_grazes_a2`,
  `Papers.arxiv_2212_14721.twoHinge_openSegment_intersects_edge_a1_a2`,
  `Papers.arxiv_2212_14721.twoHinge_openSegment_intersects_edge_a2_a3`,
  `Papers.arxiv_2212_14721.twoHinge_segment_intersects_triangle_interior`,
  `Papers.arxiv_2212_14721.twoHinge_open_triangles_overlap`,
  `Papers.arxiv_2212_14721.twoHinge_open_polygons_overlap`

## Source correspondence

Corresponds to `AlwaysOverlap.tex`, Section 3 Conditions 1–3 and
Figure 6 (lines 301–355).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_14721

open scoped RealInnerProductSpace EuclideanGeometry

/-! ### 1. Smallest Interior Angle Bound (`≤ π / 3`) and Side-Length Ordering -/

section TriangleAngleBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If three real numbers sum to `c`, at least one of them is at most `c / 3`. -/
theorem exists_le_div_three_of_add_eq {α₁ α₂ α₃ c : ℝ} (h : α₁ + α₂ + α₃ = c) :
    α₁ ≤ c / 3 ∨ α₂ ≤ c / 3 ∨ α₃ ≤ c / 3 := by
  by_contra! hgt; linarith

/-- If three real angles sum to `π`, at least one of them is at most `π / 3`. -/
theorem exists_le_pi_div_three_of_add_eq_pi {α₁ α₂ α₃ : ℝ} (h : α₁ + α₂ + α₃ = Real.pi) :
    α₁ ≤ Real.pi / 3 ∨ α₂ ≤ Real.pi / 3 ∨ α₃ ≤ Real.pi / 3 :=
  exists_le_div_three_of_add_eq h

/-- The three interior angles of a triangle in a real inner product space sum to `π` whenever two
vertices are distinct. -/
theorem angle_sum_eq_pi_of_ne {p₁ p₂ : E} (p₃ : E) (h : p₂ ≠ p₁) :
    InnerProductGeometry.angle (p₁ - p₂) (p₃ - p₂) +
      InnerProductGeometry.angle (p₂ - p₃) (p₁ - p₃) +
      InnerProductGeometry.angle (p₃ - p₁) (p₂ - p₁) = Real.pi := by
  simpa only [EuclideanGeometry.angle, vsub_eq_sub] using
    EuclideanGeometry.angle_add_angle_add_angle_eq_pi p₃ h

/-- In any triangle in a real inner product space with two distinct vertices, at least one vertex
has interior angle at most `π / 3`. -/
theorem exists_angle_le_pi_div_three {p₁ p₂ p₃ : E} (h : p₂ ≠ p₁) :
    InnerProductGeometry.angle (p₁ - p₂) (p₃ - p₂) ≤ Real.pi / 3 ∨
      InnerProductGeometry.angle (p₂ - p₃) (p₁ - p₃) ≤ Real.pi / 3 ∨
      InnerProductGeometry.angle (p₃ - p₁) (p₂ - p₁) ≤ Real.pi / 3 :=
  exists_le_pi_div_three_of_add_eq_pi (angle_sum_eq_pi_of_ne p₃ h)

/-- For three non-collinear points `{p₁, p₂, p₃}`, the interior angle at `p₂` is strictly
positive. -/
theorem angle_pos_of_not_collinear {p₁ p₂ p₃ : E}
    (h : ¬ Collinear ℝ ({p₁, p₂, p₃} : Set E)) :
    0 < InnerProductGeometry.angle (p₁ - p₂) (p₃ - p₂) := by
  have hsin : 0 < Real.sin (∠ p₁ p₂ p₃) := EuclideanGeometry.sin_pos_of_not_collinear h
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub] at hsin
  refine lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) fun h0 ↦ ?_
  rw [← h0, Real.sin_zero] at hsin; exact lt_irrefl 0 hsin

/-- For three non-collinear points `{p₁, p₂, p₃}`, the interior angle at `p₂` is strictly less
than `π`. -/
theorem angle_lt_pi_of_not_collinear {p₁ p₂ p₃ : E}
    (h : ¬ Collinear ℝ ({p₁, p₂, p₃} : Set E)) :
    InnerProductGeometry.angle (p₁ - p₂) (p₃ - p₂) < Real.pi := by
  have hsin : 0 < Real.sin (∠ p₁ p₂ p₃) := EuclideanGeometry.sin_pos_of_not_collinear h
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub] at hsin
  refine lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _) fun hpi ↦ ?_
  rw [hpi, Real.sin_pi] at hsin; exact lt_irrefl 0 hsin

private theorem exists_swap_dist_le {x a₂ z : E}
    (hcol : ¬ Collinear ℝ ({x, a₂, z} : Set E))
    (hang : InnerProductGeometry.angle (x - a₂) (z - a₂) ≤ Real.pi / 3) :
    ∃ a₁ a₃ : E,
      ({a₁, a₂, a₃} : Set E) = {x, a₂, z} ∧ ¬ Collinear ℝ ({a₁, a₂, a₃} : Set E) ∧
      0 < InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂) ∧
      InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂) ≤ Real.pi / 3 ∧
      0 < ‖a₁ - a₂‖ ∧ ‖a₁ - a₂‖ ≤ ‖a₃ - a₂‖ := by
  have hne_xa : x ≠ a₂ := fun hEq ↦ hcol (by
    rw [show ({x, a₂, z} : Set E) = {a₂, z} by ext w; simp [hEq]]; exact collinear_pair ℝ a₂ z)
  have hne_za : z ≠ a₂ := fun hEq ↦ hcol (by
    rw [show ({x, a₂, z} : Set E) = {x, a₂} by ext w; simp [hEq]]; exact collinear_pair ℝ x a₂)
  rcases le_total ‖x - a₂‖ ‖z - a₂‖ with hle | hle
  · exact ⟨x, z, rfl, hcol, angle_pos_of_not_collinear hcol, hang,
      norm_pos_iff.mpr (sub_ne_zero.mpr hne_xa), hle⟩
  · have hset : ({z, a₂, x} : Set E) = {x, a₂, z} := by
      ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hcol' : ¬ Collinear ℝ ({z, a₂, x} : Set E) := hset.symm ▸ hcol
    exact ⟨z, x, hset, hcol', angle_pos_of_not_collinear hcol',
      InnerProductGeometry.angle_comm (z - a₂) (x - a₂) ▸ hang,
      norm_pos_iff.mpr (sub_ne_zero.mpr hne_za), hle⟩

/-- For any three non-collinear points `p₁, p₂, p₃` in a real inner product space, the vertices
can be labeled `a₁, a₂, a₃` so that `{a₁, a₂, a₃} = {p₁, p₂, p₃}`, the interior angle at `a₂`
satisfies `0 < angle (a₁ - a₂) (a₃ - a₂) ≤ π / 3`, and `0 < ‖a₁ - a₂‖ ≤ ‖a₃ - a₂‖`. -/
theorem exists_triangle_labeling_angle_le_pi_div_three_and_dist_le {p₁ p₂ p₃ : E}
    (h : ¬ Collinear ℝ ({p₁, p₂, p₃} : Set E)) :
    ∃ a₁ a₂ a₃ : E,
      ({a₁, a₂, a₃} : Set E) = {p₁, p₂, p₃} ∧ ¬ Collinear ℝ ({a₁, a₂, a₃} : Set E) ∧
      0 < InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂) ∧
      InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂) ≤ Real.pi / 3 ∧
      0 < ‖a₁ - a₂‖ ∧ ‖a₁ - a₂‖ ≤ ‖a₃ - a₂‖ := by
  have h21 : p₂ ≠ p₁ := fun hEq ↦ h (by
    rw [show ({p₁, p₂, p₃} : Set E) = {p₁, p₃} by ext w; simp [hEq]]; exact collinear_pair ℝ p₁ p₃)
  rcases exists_angle_le_pi_div_three (p₃ := p₃) h21 with h1 | h2 | h3
  · obtain ⟨a₁, a₃, hset, hcol, hpos, hle, hn, hdist⟩ := exists_swap_dist_le h h1
    exact ⟨a₁, p₂, a₃, hset, hcol, hpos, hle, hn, hdist⟩
  · have hset₂ : ({p₂, p₃, p₁} : Set E) = {p₁, p₂, p₃} := by
      ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    obtain ⟨a₁, a₃, hset, hcol, hpos, hle, hn, hdist⟩ := exists_swap_dist_le (hset₂.symm ▸ h) h2
    exact ⟨a₁, p₃, a₃, hset.trans hset₂, hcol, hpos, hle, hn, hdist⟩
  · have hset₃ : ({p₃, p₁, p₂} : Set E) = {p₁, p₂, p₃} := by
      ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    obtain ⟨a₁, a₃, hset, hcol, hpos, hle, hn, hdist⟩ := exists_swap_dist_le (hset₃.symm ▸ h) h3
    exact ⟨a₁, p₁, a₃, hset.trans hset₃, hcol, hpos, hle, hn, hdist⟩

end TriangleAngleBound

/-! ### 2. The $20^\circ$ ($\pi / 9$) Curvature Threshold and Two-Hinge Planar Unfolding -/

section TwoHingeOverlap

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The $20^\circ$ ($\pi / 9$) vertex curvature threshold below which two-hinge unfolding of a
triangle with angle $\alpha_2 \le \pi / 3$ and $|a_1 a_2| \le |a_2 a_3|$ guarantees overlap. -/
noncomputable def curvatureThreshold : ℝ := Real.pi / 9

/-- Definitional value of `curvatureThreshold`. -/
theorem curvatureThreshold_def : curvatureThreshold = Real.pi / 9 := rfl

/-- The $20^\circ$ curvature threshold is strictly positive. -/
theorem curvatureThreshold_pos : 0 < curvatureThreshold := by
  rw [curvatureThreshold_def]; positivity

private lemma inner_comb_eq {e₁ e₂ : E2} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (horth : ⟪e₁, e₂⟫ = 0) (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪x₁ • e₁ + y₁ • e₂, x₂ • e₁ + y₂ • e₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have h22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, horth]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, h11, h22, horth, h21]
  ring

private lemma norm_comb_sq_eq {e₁ e₂ : E2} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (horth : ⟪e₁, e₂⟫ = 0) (x y : ℝ) :
    ‖x • e₁ + y • e₂‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_comb_eq he₁ he₂ horth]; ring

private lemma norm_polar_comb_eq {e₁ e₂ : E2} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (horth : ⟪e₁, e₂⟫ = 0) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r * Real.cos θ) • e₁ + (r * Real.sin θ) • e₂‖ = r := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_comb_sq_eq he₁ he₂ horth]
  have hcs : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hcs, Real.sqrt_sq hr]

private lemma angle_polar_comb_eq {e₁ e₂ : E2} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (horth : ⟪e₁, e₂⟫ = 0) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {θ₁ θ₂ : ℝ} (hlo : 0 ≤ θ₂ - θ₁) (hhi : θ₂ - θ₁ ≤ Real.pi) :
    InnerProductGeometry.angle
      ((r₁ * Real.cos θ₁) • e₁ + (r₁ * Real.sin θ₁) • e₂)
      ((r₂ * Real.cos θ₂) • e₁ + (r₂ * Real.sin θ₂) • e₂) = θ₂ - θ₁ := by
  rw [InnerProductGeometry.angle, inner_comb_eq he₁ he₂ horth,
    norm_polar_comb_eq he₁ he₂ horth hr₁.le, norm_polar_comb_eq he₁ he₂ horth hr₂.le]
  have hcos : (r₁ * Real.cos θ₁ * (r₂ * Real.cos θ₂) + r₁ * Real.sin θ₁ * (r₂ * Real.sin θ₂)) /
      (r₁ * r₂) = Real.cos (θ₂ - θ₁) := by
    rw [Real.cos_sub]
    have hne : r₁ * r₂ ≠ 0 := mul_ne_zero hr₁.ne' hr₂.ne'
    field_simp [hne]
  rw [hcos, Real.arccos_cos hlo hhi]

private lemma eq_inner_smul_add_inner_smul {e₁ e₂ : E2} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (horth : ⟪e₁, e₂⟫ = 0) (z : E2) :
    z = ⟪z, e₁⟫ • e₁ + ⟪z, e₂⟫ • e₂ := by
  have h1 : e₁ 0 * e₁ 0 + e₁ 1 * e₁ 1 = 1 := by
    have := real_inner_self_eq_norm_mul_norm e₁
    rw [he₁, mul_one, PiLp.inner_apply, Fin.sum_univ_two] at this; simpa [sq, mul_comm] using this
  have h2 : e₂ 0 * e₂ 0 + e₂ 1 * e₂ 1 = 1 := by
    have := real_inner_self_eq_norm_mul_norm e₂
    rw [he₂, mul_one, PiLp.inner_apply, Fin.sum_univ_two] at this; simpa [sq, mul_comm] using this
  have h3 : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 = 0 := by
    have := horth; rw [PiLp.inner_apply, Fin.sum_univ_two] at this; simpa [mul_comm] using this
  have ha2c2 : e₁ 0 * e₁ 0 + e₂ 0 * e₂ 0 = 1 := by
    linear_combination (1 - e₂ 0 * e₂ 0) * h1 + e₁ 1 * e₁ 1 * h2 +
      (e₁ 0 * e₂ 0 - e₁ 1 * e₂ 1) * h3
  have hb2d2 : e₁ 1 * e₁ 1 + e₂ 1 * e₂ 1 = 1 := by linear_combination h1 + h2 - ha2c2
  have habcd : e₁ 0 * e₁ 1 + e₂ 0 * e₂ 1 = 0 := by
    linear_combination -(e₁ 0 * e₁ 1) * h2 - (e₂ 0 * e₂ 1) * h1 +
      (e₁ 0 * e₂ 1 + e₁ 1 * e₂ 0) * h3
  ext i; fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real]
    linear_combination -(z 0) * ha2c2 - (z 1) * habcd
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real]
    linear_combination -(z 0) * habcd - (z 1) * hb2d2

/-- Unit vector from `a₂` toward `a₁` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def triangleFrameE1 (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ‖a₁ - a₂‖⁻¹ • (a₁ - a₂)

/-- Definitional expansion of `triangleFrameE1`. -/
theorem triangleFrameE1_def (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    triangleFrameE1 a₁ a₂ = ‖a₁ - a₂‖⁻¹ • (a₁ - a₂) := rfl

/-- Unit vector orthogonal to `triangleFrameE1 a₁ a₂` in the half-plane of `a₃ - a₂`. -/
noncomputable def triangleFrameE2 (a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (‖a₃ - a₂‖ * Real.sin (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂)))⁻¹ •
    ((a₃ - a₂) -
      (‖a₃ - a₂‖ * Real.cos (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂))) •
        triangleFrameE1 a₁ a₂)

/-- Definitional expansion of `triangleFrameE2`. -/
theorem triangleFrameE2_def (a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2)) :
    triangleFrameE2 a₁ a₂ a₃ =
      (‖a₃ - a₂‖ * Real.sin (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂)))⁻¹ •
        ((a₃ - a₂) -
          (‖a₃ - a₂‖ * Real.cos (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂))) •
            triangleFrameE1 a₁ a₂) := rfl

private lemma norm_a1_sub_a2_pos {a₁ a₂ a₃ : E2}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set E2)) : 0 < ‖a₁ - a₂‖ := by
  refine norm_pos_iff.mpr (sub_ne_zero.mpr fun hEq ↦ hcol ?_)
  rw [show ({a₁, a₂, a₃} : Set E2) = {a₂, a₃} by ext w; simp [hEq]]; exact collinear_pair ℝ a₂ a₃

private lemma norm_a3_sub_a2_pos {a₁ a₂ a₃ : E2}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set E2)) : 0 < ‖a₃ - a₂‖ := by
  refine norm_pos_iff.mpr (sub_ne_zero.mpr fun hEq ↦ hcol ?_)
  rw [show ({a₁, a₂, a₃} : Set E2) = {a₁, a₂} by ext w; simp [hEq]]; exact collinear_pair ℝ a₁ a₂

private lemma sin_angle_a2_pos {a₁ a₂ a₃ : E2}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set E2)) :
    0 < Real.sin (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂)) := by
  have h := EuclideanGeometry.sin_pos_of_not_collinear hcol
  rwa [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub] at h

theorem norm_triangleFrameE1 {a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2)}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ‖triangleFrameE1 a₁ a₂‖ = 1 := by
  rw [triangleFrameE1, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_a1_sub_a2_pos hcol).ne']

theorem a1_sub_a2_eq_smul_triangleFrameE1 {a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2)}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set (EuclideanSpace ℝ (Fin 2)))) :
    a₁ - a₂ = ‖a₁ - a₂‖ • triangleFrameE1 a₁ a₂ := by
  rw [triangleFrameE1, smul_smul, mul_inv_cancel₀ (norm_a1_sub_a2_pos hcol).ne', one_smul]

private lemma inner_a3_sub_a2_triangleFrameE1 {a₁ a₂ a₃ : E2}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set E2)) :
    ⟪a₃ - a₂, triangleFrameE1 a₁ a₂⟫ =
      ‖a₃ - a₂‖ * Real.cos (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂)) := by
  have hL1 : 0 < ‖a₁ - a₂‖ := norm_a1_sub_a2_pos hcol
  rw [triangleFrameE1, inner_smul_right, real_inner_comm (a₁ - a₂) (a₃ - a₂),
    ← InnerProductGeometry.cos_angle_mul_norm_mul_norm]
  field_simp [hL1.ne']

theorem inner_triangleFrameE1_triangleFrameE2 {a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2)}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ⟪triangleFrameE1 a₁ a₂, triangleFrameE2 a₁ a₂ a₃⟫ = 0 := by
  rw [triangleFrameE2, inner_smul_right, inner_sub_right, inner_smul_right,
    real_inner_comm (a₃ - a₂) (triangleFrameE1 a₁ a₂), inner_a3_sub_a2_triangleFrameE1 hcol,
    real_inner_self_eq_norm_mul_norm, norm_triangleFrameE1 hcol, mul_one, mul_one, sub_self,
    mul_zero]

theorem norm_triangleFrameE2 {a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2)}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ‖triangleFrameE2 a₁ a₂ a₃‖ = 1 := by
  set α₂ := InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂)
  set c := ‖a₃ - a₂‖ * Real.cos α₂
  set s := ‖a₃ - a₂‖ * Real.sin α₂
  have hs_pos : 0 < s := mul_pos (norm_a3_sub_a2_pos hcol) (sin_angle_a2_pos hcol)
  set w := (a₃ - a₂) - c • triangleFrameE1 a₁ a₂
  have hw_sq : ‖w‖ ^ 2 = s ^ 2 := by
    dsimp only [w]
    rw [norm_sub_sq_real, inner_smul_right, inner_a3_sub_a2_triangleFrameE1 hcol,
      norm_smul, norm_triangleFrameE1 hcol, mul_one, Real.norm_eq_abs, sq_abs]
    have hcs : ‖a₃ - a₂‖ ^ 2 = c ^ 2 + s ^ 2 := by
      calc ‖a₃ - a₂‖ ^ 2 = ‖a₃ - a₂‖ ^ 2 * (Real.cos α₂ ^ 2 + Real.sin α₂ ^ 2) := by
            rw [Real.cos_sq_add_sin_sq, mul_one]
        _ = c ^ 2 + s ^ 2 := by simp only [c, s]; ring
    change ‖a₃ - a₂‖ ^ 2 - 2 * (c * c) + c ^ 2 = s ^ 2; linarith
  have hw_norm : ‖w‖ = s := by
    rw [← Real.sqrt_sq (norm_nonneg w), hw_sq, Real.sqrt_sq hs_pos.le]
  change ‖s⁻¹ • w‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs_pos, hw_norm, inv_mul_cancel₀ hs_pos.ne']

theorem a3_sub_a2_eq_comb_triangleFrame {a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2)}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set (EuclideanSpace ℝ (Fin 2)))) :
    a₃ - a₂ =
      (‖a₃ - a₂‖ * Real.cos (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂))) •
        triangleFrameE1 a₁ a₂ +
      (‖a₃ - a₂‖ * Real.sin (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂))) •
        triangleFrameE2 a₁ a₂ a₃ := by
  have hs_ne : ‖a₃ - a₂‖ * Real.sin (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂)) ≠ 0 :=
    (mul_pos (norm_a3_sub_a2_pos hcol) (sin_angle_a2_pos hcol)).ne'
  rw [triangleFrameE2, smul_smul, mul_inv_cancel₀ hs_ne, one_smul, add_sub_cancel]

/-! #### Planar Barycentric Coordinates and Interior of a Triangle -/

private noncomputable def baryW3 (a₁ a₂ a₃ p : E2) : ℝ :=
  ⟪p - a₂, triangleFrameE2 a₁ a₂ a₃⟫ /
    (‖a₃ - a₂‖ * Real.sin (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂)))

private noncomputable def baryW1 (a₁ a₂ a₃ p : E2) : ℝ :=
  (⟪p - a₂, triangleFrameE1 a₁ a₂⟫ -
    baryW3 a₁ a₂ a₃ p *
      (‖a₃ - a₂‖ * Real.cos (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂)))) /
    ‖a₁ - a₂‖

private noncomputable def baryW2 (a₁ a₂ a₃ p : E2) : ℝ :=
  1 - baryW1 a₁ a₂ a₃ p - baryW3 a₁ a₂ a₃ p

private lemma baryW_add_eq_one (a₁ a₂ a₃ p : E2) :
    baryW1 a₁ a₂ a₃ p + baryW2 a₁ a₂ a₃ p + baryW3 a₁ a₂ a₃ p = 1 := by
  unfold baryW2; ring

private lemma baryW_smul_eq {a₁ a₂ a₃ : E2}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set E2)) (p : E2) :
    baryW1 a₁ a₂ a₃ p • a₁ + baryW2 a₁ a₂ a₃ p • a₂ + baryW3 a₁ a₂ a₃ p • a₃ = p := by
  have hL1 : 0 < ‖a₁ - a₂‖ := norm_a1_sub_a2_pos hcol
  have hs_ne : ‖a₃ - a₂‖ * Real.sin (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂)) ≠ 0 :=
    (mul_pos (norm_a3_sub_a2_pos hcol) (sin_angle_a2_pos hcol)).ne'
  have hsub : baryW1 a₁ a₂ a₃ p • a₁ + baryW2 a₁ a₂ a₃ p • a₂ + baryW3 a₁ a₂ a₃ p • a₃ - a₂ =
      baryW1 a₁ a₂ a₃ p • (a₁ - a₂) + baryW3 a₁ a₂ a₃ p • (a₃ - a₂) := by
    unfold baryW2; module
  have heq : baryW1 a₁ a₂ a₃ p • (a₁ - a₂) + baryW3 a₁ a₂ a₃ p • (a₃ - a₂) = p - a₂ := by
    rw [a1_sub_a2_eq_smul_triangleFrameE1 hcol, a3_sub_a2_eq_comb_triangleFrame hcol,
      smul_add, smul_smul, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    have hc1 : baryW1 a₁ a₂ a₃ p * ‖a₁ - a₂‖ +
        baryW3 a₁ a₂ a₃ p *
          (‖a₃ - a₂‖ * Real.cos (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂))) =
        ⟪p - a₂, triangleFrameE1 a₁ a₂⟫ := by
      unfold baryW1; rw [div_mul_cancel₀ _ hL1.ne', sub_add_cancel]
    have hc2 : baryW3 a₁ a₂ a₃ p *
          (‖a₃ - a₂‖ * Real.sin (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂))) =
        ⟪p - a₂, triangleFrameE2 a₁ a₂ a₃⟫ := by
      unfold baryW3; exact div_mul_cancel₀ _ hs_ne
    rw [hc1, hc2]
    exact (eq_inner_smul_add_inner_smul (norm_triangleFrameE1 hcol)
      (norm_triangleFrameE2 hcol) (inner_triangleFrameE1_triangleFrameE2 hcol) (p - a₂)).symm
  exact sub_eq_iff_eq_add.mp (hsub.trans heq) |>.trans (sub_add_cancel p a₂)

private lemma baryW3_of_comb {a₁ a₂ a₃ : E2}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set E2)) (x y : ℝ) :
    baryW3 a₁ a₂ a₃ (a₂ + (x • triangleFrameE1 a₁ a₂ + y • triangleFrameE2 a₁ a₂ a₃)) =
      y / (‖a₃ - a₂‖ * Real.sin (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂))) := by
  unfold baryW3; rw [add_sub_cancel_left]
  have h := inner_comb_eq (norm_triangleFrameE1 hcol) (norm_triangleFrameE2 hcol)
    (inner_triangleFrameE1_triangleFrameE2 hcol) x y 0 1
  simp only [zero_smul, one_smul, zero_add, mul_zero, mul_one] at h; rw [h]

private lemma baryW1_of_comb {a₁ a₂ a₃ : E2}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set E2)) (x y : ℝ) :
    baryW1 a₁ a₂ a₃ (a₂ + (x • triangleFrameE1 a₁ a₂ + y • triangleFrameE2 a₁ a₂ a₃)) =
      (x - y / (‖a₃ - a₂‖ * Real.sin (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂))) *
        (‖a₃ - a₂‖ * Real.cos (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂)))) /
        ‖a₁ - a₂‖ := by
  unfold baryW1; rw [baryW3_of_comb hcol x y, add_sub_cancel_left]
  have h := inner_comb_eq (norm_triangleFrameE1 hcol) (norm_triangleFrameE2 hcol)
    (inner_triangleFrameE1_triangleFrameE2 hcol) x y 1 0
  simp only [one_smul, zero_smul, add_zero, mul_one, mul_zero] at h; rw [h]

private lemma baryW_affine (a₁ a₂ a₃ p q : E2) {t₁ t₂ : ℝ} (ht : t₁ + t₂ = 1) :
    baryW3 a₁ a₂ a₃ (t₁ • p + t₂ • q) = t₁ * baryW3 a₁ a₂ a₃ p + t₂ * baryW3 a₁ a₂ a₃ q ∧
    baryW1 a₁ a₂ a₃ (t₁ • p + t₂ • q) = t₁ * baryW1 a₁ a₂ a₃ p + t₂ * baryW1 a₁ a₂ a₃ q ∧
    baryW2 a₁ a₂ a₃ (t₁ • p + t₂ • q) = t₁ * baryW2 a₁ a₂ a₃ p + t₂ * baryW2 a₁ a₂ a₃ q := by
  have hsub : t₁ • p + t₂ • q - a₂ = t₁ • (p - a₂) + t₂ • (q - a₂) := by
    calc t₁ • p + t₂ • q - a₂ = t₁ • p + t₂ • q - (t₁ + t₂) • a₂ := by rw [ht, one_smul]
      _ = t₁ • (p - a₂) + t₂ • (q - a₂) := by module
  have hw3 : baryW3 a₁ a₂ a₃ (t₁ • p + t₂ • q) =
      t₁ * baryW3 a₁ a₂ a₃ p + t₂ * baryW3 a₁ a₂ a₃ q := by
    unfold baryW3
    rw [hsub, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]; ring
  have hw1 : baryW1 a₁ a₂ a₃ (t₁ • p + t₂ • q) =
      t₁ * baryW1 a₁ a₂ a₃ p + t₂ * baryW1 a₁ a₂ a₃ q := by
    unfold baryW1
    rw [hw3, hsub, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]; ring
  refine ⟨hw3, hw1, ?_⟩
  unfold baryW2; rw [hw1, hw3]; linear_combination -ht

private lemma convex_combo_three_mem_convexHull {a₁ a₂ a₃ : E2} {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1) :
    w₁ • a₁ + w₂ • a₂ + w₃ • a₃ ∈ convexHull ℝ ({a₁, a₂, a₃} : Set E2) := by
  have hconv : Convex ℝ (convexHull ℝ ({a₁, a₂, a₃} : Set E2)) :=
    convex_convexHull ℝ ({a₁, a₂, a₃} : Set E2)
  have ha₁ : a₁ ∈ convexHull ℝ ({a₁, a₂, a₃} : Set E2) := subset_convexHull ℝ _ (by simp)
  have ha₂ : a₂ ∈ convexHull ℝ ({a₁, a₂, a₃} : Set E2) := subset_convexHull ℝ _ (by simp)
  have ha₃ : a₃ ∈ convexHull ℝ ({a₁, a₂, a₃} : Set E2) := subset_convexHull ℝ _ (by simp)
  by_cases h23 : w₂ + w₃ = 0
  · simpa [show w₁ = 1 by linarith, show w₂ = 0 by linarith, show w₃ = 0 by linarith] using ha₁
  · have h23_pos : 0 < w₂ + w₃ := lt_of_le_of_ne (add_nonneg hw₂ hw₃) (Ne.symm h23)
    let q : E2 := (w₂ / (w₂ + w₃)) • a₂ + (w₃ / (w₂ + w₃)) • a₃
    have hq : q ∈ convexHull ℝ ({a₁, a₂, a₃} : Set E2) :=
      hconv ha₂ ha₃ (div_nonneg hw₂ h23_pos.le) (div_nonneg hw₃ h23_pos.le)
        (by rw [← add_div, div_self h23_pos.ne'])
    have hpq : w₁ • a₁ + w₂ • a₂ + w₃ • a₃ = w₁ • a₁ + (w₂ + w₃) • q := by
      dsimp only [q]
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h23_pos.ne',
        mul_div_cancel₀ _ h23_pos.ne', add_assoc]
    rw [hpq]; exact hconv ha₁ hq hw₁ h23_pos.le (by linarith)

private lemma baryW_combo {a₁ a₂ a₃ : E2}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set E2))
    {w₁ w₂ w₃ : ℝ} (hsum : w₁ + w₂ + w₃ = 1) :
    baryW1 a₁ a₂ a₃ (w₁ • a₁ + w₂ • a₂ + w₃ • a₃) = w₁ ∧
    baryW2 a₁ a₂ a₃ (w₁ • a₁ + w₂ • a₂ + w₃ • a₃) = w₂ ∧
    baryW3 a₁ a₂ a₃ (w₁ • a₁ + w₂ • a₂ + w₃ • a₃) = w₃ := by
  have hL1 : 0 < ‖a₁ - a₂‖ := norm_a1_sub_a2_pos hcol
  have hs_ne : ‖a₃ - a₂‖ * Real.sin (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂)) ≠ 0 :=
    (mul_pos (norm_a3_sub_a2_pos hcol) (sin_angle_a2_pos hcol)).ne'
  set α₂ := InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂)
  have hp_eq : w₁ • a₁ + w₂ • a₂ + w₃ • a₃ =
      a₂ + ((w₁ * ‖a₁ - a₂‖ + w₃ * (‖a₃ - a₂‖ * Real.cos α₂)) • triangleFrameE1 a₁ a₂ +
        (w₃ * (‖a₃ - a₂‖ * Real.sin α₂)) • triangleFrameE2 a₁ a₂ a₃) := by
    have h1 : w₁ • a₁ + w₂ • a₂ + w₃ • a₃ - a₂ = w₁ • (a₁ - a₂) + w₃ • (a₃ - a₂) := by
      rw [show w₂ = 1 - w₁ - w₃ by linarith]; module
    have h2 : w₁ • (a₁ - a₂) + w₃ • (a₃ - a₂) =
        (w₁ * ‖a₁ - a₂‖ + w₃ * (‖a₃ - a₂‖ * Real.cos α₂)) • triangleFrameE1 a₁ a₂ +
        (w₃ * (‖a₃ - a₂‖ * Real.sin α₂)) • triangleFrameE2 a₁ a₂ a₃ := by
      have ha1 := congrArg (fun v ↦ w₁ • v) (a1_sub_a2_eq_smul_triangleFrameE1 hcol)
      have ha3 := congrArg (fun v ↦ w₃ • v) (a3_sub_a2_eq_comb_triangleFrame hcol)
      rw [ha1, ha3]; module
    exact sub_eq_iff_eq_add'.mp (h1.trans h2)
  have hp3 : baryW3 a₁ a₂ a₃ (w₁ • a₁ + w₂ • a₂ + w₃ • a₃) = w₃ := by
    rw [hp_eq, baryW3_of_comb hcol, mul_div_cancel_right₀ _ hs_ne]
  have hp1 : baryW1 a₁ a₂ a₃ (w₁ • a₁ + w₂ • a₂ + w₃ • a₃) = w₁ := by
    rw [hp_eq, baryW1_of_comb hcol, mul_div_cancel_right₀ _ hs_ne, add_sub_cancel_right,
      mul_div_cancel_right₀ _ hL1.ne']
  have hp2 : baryW2 a₁ a₂ a₃ (w₁ • a₁ + w₂ • a₂ + w₃ • a₃) = w₂ := by
    unfold baryW2; rw [hp1, hp3]; linarith
  exact ⟨hp1, hp2, hp3⟩

private lemma mem_convexHull_triple_iff_baryW_nonneg {a₁ a₂ a₃ : E2}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set E2)) (p : E2) :
    p ∈ convexHull ℝ ({a₁, a₂, a₃} : Set E2) ↔
      0 ≤ baryW1 a₁ a₂ a₃ p ∧ 0 ≤ baryW2 a₁ a₂ a₃ p ∧ 0 ≤ baryW3 a₁ a₂ a₃ p := by
  constructor
  · intro hp
    let T : Set E2 :=
      {q : E2 | 0 ≤ baryW1 a₁ a₂ a₃ q ∧ 0 ≤ baryW2 a₁ a₂ a₃ q ∧ 0 ≤ baryW3 a₁ a₂ a₃ q}
    suffices hsub : convexHull ℝ ({a₁, a₂, a₃} : Set E2) ⊆ T from hsub hp
    refine convexHull_min ?_ ?_
    · intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · obtain ⟨h1, h2, h3⟩ := baryW_combo hcol (w₁ := 1) (w₂ := 0) (w₃ := 0) (by ring)
        simp only [one_smul, zero_smul, add_zero] at h1 h2 h3
        exact ⟨by linarith, by linarith, by linarith⟩
      · obtain ⟨h1, h2, h3⟩ := baryW_combo hcol (w₁ := 0) (w₂ := 1) (w₃ := 0) (by ring)
        simp only [one_smul, zero_smul, zero_add, add_zero] at h1 h2 h3
        exact ⟨by linarith, by linarith, by linarith⟩
      · obtain ⟨h1, h2, h3⟩ := baryW_combo hcol (w₁ := 0) (w₂ := 0) (w₃ := 1) (by ring)
        simp only [one_smul, zero_smul, add_zero, zero_add] at h1 h2 h3
        exact ⟨by linarith, by linarith, by linarith⟩
    · rintro x ⟨hx1, hx2, hx3⟩ y ⟨hy1, hy2, hy3⟩ t₁ t₂ ht₁ ht₂ ht
      obtain ⟨h3, h1, h2⟩ := baryW_affine a₁ a₂ a₃ x y ht
      exact ⟨by rw [h1]; positivity, by rw [h2]; positivity, by rw [h3]; positivity⟩
  · rintro ⟨hw₁, hw₂, hw₃⟩
    rw [← baryW_smul_eq hcol p]
    exact convex_combo_three_mem_convexHull hw₁ hw₂ hw₃ (baryW_add_eq_one a₁ a₂ a₃ p)

private lemma mem_interior_convexHull_triple_of_baryW_pos {a₁ a₂ a₃ : E2}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set E2)) {p : E2}
    (hw₁ : 0 < baryW1 a₁ a₂ a₃ p) (hw₂ : 0 < baryW2 a₁ a₂ a₃ p) (hw₃ : 0 < baryW3 a₁ a₂ a₃ p) :
    p ∈ interior (convexHull ℝ ({a₁, a₂, a₃} : Set E2)) := by
  let U : Set E2 :=
    {q : E2 | 0 < baryW1 a₁ a₂ a₃ q ∧ 0 < baryW2 a₁ a₂ a₃ q ∧ 0 < baryW3 a₁ a₂ a₃ q}
  have hcont3 : Continuous (baryW3 a₁ a₂ a₃) := by unfold baryW3; fun_prop
  have hcont1 : Continuous (baryW1 a₁ a₂ a₃) := by
    unfold baryW1
    exact ((continuous_id.sub continuous_const).inner continuous_const
      |>.sub (hcont3.mul continuous_const)).div_const _
  have hcont2 : Continuous (baryW2 a₁ a₂ a₃) := by
    unfold baryW2; exact (continuous_const.sub hcont1).sub hcont3
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const hcont1).inter
      ((isOpen_lt continuous_const hcont2).inter (isOpen_lt continuous_const hcont3))
  have hU_sub : U ⊆ convexHull ℝ ({a₁, a₂, a₃} : Set E2) := fun q ⟨h1, h2, h3⟩ ↦
    (mem_convexHull_triple_iff_baryW_nonneg hcol q).mpr ⟨h1.le, h2.le, h3.le⟩
  exact interior_maximal hU_sub hU_open ⟨hw₁, hw₂, hw₃⟩

private lemma not_mem_interior_convexHull_triple_of_baryW_le_zero {a₁ a₂ a₃ : E2}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set E2)) {p : E2}
    (h : baryW1 a₁ a₂ a₃ p ≤ 0 ∨ baryW3 a₁ a₂ a₃ p ≤ 0) :
    p ∉ interior (convexHull ℝ ({a₁, a₂, a₃} : Set E2)) := by
  intro hp
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hL1 : 0 < ‖a₁ - a₂‖ := norm_a1_sub_a2_pos hcol
  have hs_pos : 0 < ‖a₃ - a₂‖ * Real.sin (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂)) :=
    mul_pos (norm_a3_sub_a2_pos hcol) (sin_angle_a2_pos hcol)
  set e₁ := triangleFrameE1 a₁ a₂
  set e₂ := triangleFrameE2 a₁ a₂ a₃
  have he₁ : ‖e₁‖ = 1 := norm_triangleFrameE1 hcol
  have he₂ : ‖e₂‖ = 1 := norm_triangleFrameE2 hcol
  have horth : ⟪e₁, e₂⟫ = 0 := inner_triangleFrameE1_triangleFrameE2 hcol
  rcases h with hw1 | hw3
  · let q : E2 := p - (r / 2) • e₁
    have hq_ball : q ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_eq_norm, show q - p = -(r / 2) • e₁ by simp [q],
        norm_smul, he₁, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr)]
      linarith
    have hq_conv := (mem_convexHull_triple_iff_baryW_nonneg hcol q).mp (hball hq_ball)
    have hqp : q - a₂ = (p - a₂) - (r / 2) • e₁ := sub_right_comm p ((r / 2) • e₁) a₂
    have hq_w3 : baryW3 a₁ a₂ a₃ q = baryW3 a₁ a₂ a₃ p := by
      unfold baryW3; rw [hqp, inner_sub_left, inner_smul_left, horth, mul_zero, sub_zero]
    have hq_w1 : baryW1 a₁ a₂ a₃ q = baryW1 a₁ a₂ a₃ p - (r / 2) / ‖a₁ - a₂‖ := by
      unfold baryW1
      rw [hq_w3, hqp, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_mul_norm, he₁, mul_one, sub_right_comm, sub_div]
      ring
    have : 0 < (r / 2) / ‖a₁ - a₂‖ := div_pos (half_pos hr) hL1
    linarith [hq_conv.1]
  · let q : E2 := p - (r / 2) • e₂
    have hq_ball : q ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_eq_norm, show q - p = -(r / 2) • e₂ by simp [q],
        norm_smul, he₂, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr)]
      linarith
    have hq_conv := (mem_convexHull_triple_iff_baryW_nonneg hcol q).mp (hball hq_ball)
    have hqp : q - a₂ = (p - a₂) - (r / 2) • e₂ := sub_right_comm p ((r / 2) • e₂) a₂
    have hq_w3 : baryW3 a₁ a₂ a₃ q =
        baryW3 a₁ a₂ a₃ p -
          (r / 2) / (‖a₃ - a₂‖ * Real.sin (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂))) := by
      unfold baryW3
      rw [hqp, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_mul_norm, he₂, mul_one, sub_div]
      ring
    have : 0 < (r / 2) /
        (‖a₃ - a₂‖ * Real.sin (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂))) :=
      div_pos (half_pos hr) hs_pos
    linarith [hq_conv.2.2]

/-- Any strict convex combination `w₁ • u + w₂ • v + w₃ • w` (`w₁, w₂, w₃ > 0`, `w₁ + w₂ + w₃ = 1`)
of three non-collinear points `u, v, w ∈ EuclideanSpace ℝ (Fin 2)` lies in
`interior (convexHull ℝ {u, v, w})`. -/
theorem strict_convex_combo_mem_interior_convexHull
    {u v w : EuclideanSpace ℝ (Fin 2)}
    (hcol : ¬ Collinear ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2))))
    {w₁ w₂ w₃ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (hsum : w₁ + w₂ + w₃ = 1) :
    w₁ • u + w₂ • v + w₃ • w ∈
      interior (convexHull ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  obtain ⟨hp1, hp2, hp3⟩ := baryW_combo hcol hsum
  exact mem_interior_convexHull_triple_of_baryW_pos hcol
    (hp1.symm ▸ hw₁) (hp2.symm ▸ hw₂) (hp3.symm ▸ hw₃)

/-- If an open set `U` in `EuclideanSpace ℝ (Fin 2)` contains a point `p ∈ openSegment ℝ u v` on
an edge of a non-collinear triangle `{u, v, w}`, then `U` has nonempty intersection with
`interior (convexHull ℝ {u, v, w})`. -/
theorem open_inter_interior_convexHull_nonempty_of_openSegment
    {u v w p : EuclideanSpace ℝ (Fin 2)}
    (hcol : ¬ Collinear ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2))))
    (hp : p ∈ openSegment ℝ u v) {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU_open : IsOpen U) (hpU : p ∈ U) :
    (U ∩ interior (convexHull ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2))))).Nonempty := by
  rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open (a • u + b • v) hpU
  set p₀ := a • u + b • v
  let ε : ℝ := min (1 / 2) (r / (2 * (‖w - p₀‖ + 1)))
  have hdenom : 0 < 2 * (‖w - p₀‖ + 1) := by positivity
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hr hdenom)
  have hε_lt_one : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let q : E2 := ((1 - ε) * a) • u + ((1 - ε) * b) • v + ε • w
  refine ⟨q, ?_, strict_convex_combo_mem_interior_convexHull hcol
    (mul_pos (sub_pos.mpr hε_lt_one) ha) (mul_pos (sub_pos.mpr hε_lt_one) hb) hε_pos
    (by linear_combination (1 - ε) * hab)⟩
  apply hball
  rw [Metric.mem_ball, dist_eq_norm]
  have hq_sub : q - p₀ = ε • (w - p₀) := by
    dsimp only [q, p₀]
    calc ((1 - ε) * a) • u + ((1 - ε) * b) • v + ε • w - (a • u + b • v)
        = ε • w - (ε * (a + b)) • (a • u + b • v) := by rw [hab, mul_one]; module
      _ = ε • (w - (a • u + b • v)) := by rw [hab, mul_one, smul_sub]
  rw [hq_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
  have h1 : ε * ‖w - p₀‖ ≤ r / (2 * (‖w - p₀‖ + 1)) * ‖w - p₀‖ :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
  have h2 : r / (2 * (‖w - p₀‖ + 1)) * ‖w - p₀‖ < r := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom]
    have : 0 ≤ ‖w - p₀‖ := norm_nonneg _
    nlinarith
  exact lt_of_le_of_lt h1 h2

/-! #### Two-Hinge Unfolding Model and the $20^\circ$ ($\pi / 9$) Overlap Theorem -/

/-- First hinge rotation: turning the edge `a₂ a₃` about `a₂` by angle `ω₂` away from `a₁`, so
that the unfolded edge `a₂ a₃'` has length `‖a₃ - a₂‖` and makes angle `α₂ + ω₂` with `a₁ - a₂`. -/
noncomputable def firstHingeA3 (a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2)) (ω₂ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  a₂ +
    ((‖a₃ - a₂‖ * Real.cos (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂) + ω₂)) •
      triangleFrameE1 a₁ a₂ +
    (‖a₃ - a₂‖ * Real.sin (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂) + ω₂)) •
      triangleFrameE2 a₁ a₂ a₃)

/-- Definitional expansion of `firstHingeA3`. -/
theorem firstHingeA3_def (a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2)) (ω₂ : ℝ) :
    firstHingeA3 a₁ a₂ a₃ ω₂ =
      a₂ +
        ((‖a₃ - a₂‖ * Real.cos (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂) + ω₂)) •
          triangleFrameE1 a₁ a₂ +
        (‖a₃ - a₂‖ * Real.sin (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂) + ω₂)) •
          triangleFrameE2 a₁ a₂ a₃) := rfl

/-- Second hinge rotation on `a₂`: rotating `a₁ a₂` about `a₁` by angle `ω₁` away from the
triangle `a₁ a₂ a₃` to `a₁ a₂'`. -/
noncomputable def twoHingeA2 (a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2)) (ω₁ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  a₂ +
    ((‖a₁ - a₂‖ * (1 - Real.cos ω₁)) • triangleFrameE1 a₁ a₂ +
    (-(‖a₁ - a₂‖ * Real.sin ω₁)) • triangleFrameE2 a₁ a₂ a₃)

/-- Definitional expansion of `twoHingeA2`. -/
theorem twoHingeA2_def (a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2)) (ω₁ : ℝ) :
    twoHingeA2 a₁ a₂ a₃ ω₁ =
      a₂ +
        ((‖a₁ - a₂‖ * (1 - Real.cos ω₁)) • triangleFrameE1 a₁ a₂ +
        (-(‖a₁ - a₂‖ * Real.sin ω₁)) • triangleFrameE2 a₁ a₂ a₃) := rfl

/-- Second hinge rotation on `a₃'`: rotating the rigid two-segment path `a₁ - a₂ - a₃'` about `a₁`
by angle `ω₁` away from `a₁ a₂ a₃` to `a₁ - a₂' - a₃''`. -/
noncomputable def twoHingeA3 (a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2)) (ω₁ ω₂ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  twoHingeA2 a₁ a₂ a₃ ω₁ +
    ((‖a₃ - a₂‖ * Real.cos (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂) + ω₁ + ω₂)) •
      triangleFrameE1 a₁ a₂ +
    (‖a₃ - a₂‖ * Real.sin (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂) + ω₁ + ω₂)) •
      triangleFrameE2 a₁ a₂ a₃)

/-- Definitional expansion of `twoHingeA3`. -/
theorem twoHingeA3_def (a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2)) (ω₁ ω₂ : ℝ) :
    twoHingeA3 a₁ a₂ a₃ ω₁ ω₂ =
      twoHingeA2 a₁ a₂ a₃ ω₁ +
        ((‖a₃ - a₂‖ * Real.cos (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂) + ω₁ + ω₂)) •
          triangleFrameE1 a₁ a₂ +
        (‖a₃ - a₂‖ * Real.sin (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂) + ω₁ + ω₂)) •
          triangleFrameE2 a₁ a₂ a₃) := rfl

private lemma twoHinge_line_eq (a₁ a₂ a₃ : E2) (ω₁ ω₂ t : ℝ) :
    (1 - t) • twoHingeA2 a₁ a₂ a₃ ω₁ + t • twoHingeA3 a₁ a₂ a₃ ω₁ ω₂ =
      a₂ +
        ((‖a₁ - a₂‖ * (1 - Real.cos ω₁) +
          t * (‖a₃ - a₂‖ * Real.cos (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂) + ω₁ + ω₂))) •
            triangleFrameE1 a₁ a₂ +
        (-(‖a₁ - a₂‖ * Real.sin ω₁) +
          t * (‖a₃ - a₂‖ * Real.sin (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂) + ω₁ + ω₂))) •
            triangleFrameE2 a₁ a₂ a₃) := by
  rw [twoHingeA3, twoHingeA2]; module

/-- The first hinge preserves the edge length `‖firstHingeA3 a₁ a₂ a₃ ω₂ - a₂‖ = ‖a₃ - a₂‖`. -/
theorem norm_firstHingeA3_sub_a2 {a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2)}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set (EuclideanSpace ℝ (Fin 2)))) (ω₂ : ℝ) :
    ‖firstHingeA3 a₁ a₂ a₃ ω₂ - a₂‖ = ‖a₃ - a₂‖ := by
  rw [firstHingeA3, add_sub_cancel_left]
  exact norm_polar_comb_eq (norm_triangleFrameE1 hcol) (norm_triangleFrameE2 hcol)
    (inner_triangleFrameE1_triangleFrameE2 hcol) (norm_nonneg _) _

/-- The second hinge preserves the edge length `‖twoHingeA2 a₁ a₂ a₃ ω₁ - a₁‖ = ‖a₂ - a₁‖`. -/
theorem norm_twoHingeA2_sub_a1 {a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2)}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set (EuclideanSpace ℝ (Fin 2)))) (ω₁ : ℝ) :
    ‖twoHingeA2 a₁ a₂ a₃ ω₁ - a₁‖ = ‖a₂ - a₁‖ := by
  have hsub : twoHingeA2 a₁ a₂ a₃ ω₁ - a₁ =
      (-(‖a₁ - a₂‖ * Real.cos ω₁)) • triangleFrameE1 a₁ a₂ +
      (-(‖a₁ - a₂‖ * Real.sin ω₁)) • triangleFrameE2 a₁ a₂ a₃ := by
    have h1 : twoHingeA2 a₁ a₂ a₃ ω₁ - a₁ =
        (twoHingeA2 a₁ a₂ a₃ ω₁ - a₂) - ‖a₁ - a₂‖ • triangleFrameE1 a₁ a₂ := by
      rw [← a1_sub_a2_eq_smul_triangleFrameE1 hcol, sub_sub_sub_cancel_right]
    have h2 : twoHingeA2 a₁ a₂ a₃ ω₁ - a₂ =
        (‖a₁ - a₂‖ * (1 - Real.cos ω₁)) • triangleFrameE1 a₁ a₂ +
        (-(‖a₁ - a₂‖ * Real.sin ω₁)) • triangleFrameE2 a₁ a₂ a₃ := add_sub_cancel_left a₂ _
    rw [h1, h2]; module
  rw [hsub, ← Real.sqrt_sq (norm_nonneg _),
    norm_comb_sq_eq (norm_triangleFrameE1 hcol) (norm_triangleFrameE2 hcol)
      (inner_triangleFrameE1_triangleFrameE2 hcol)]
  have hcs : (-(‖a₁ - a₂‖ * Real.cos ω₁)) ^ 2 + (-(‖a₁ - a₂‖ * Real.sin ω₁)) ^ 2 =
      ‖a₁ - a₂‖ ^ 2 := by
    calc (-(‖a₁ - a₂‖ * Real.cos ω₁)) ^ 2 + (-(‖a₁ - a₂‖ * Real.sin ω₁)) ^ 2
        = ‖a₁ - a₂‖ ^ 2 * (Real.cos ω₁ ^ 2 + Real.sin ω₁ ^ 2) := by ring
      _ = ‖a₁ - a₂‖ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hcs, Real.sqrt_sq (norm_nonneg _), norm_sub_rev]

/-- The two-hinge unfolding preserves the length of the edge `a₂ a₃`:
`‖twoHingeA3 a₁ a₂ a₃ ω₁ ω₂ - twoHingeA2 a₁ a₂ a₃ ω₁‖ = ‖a₃ - a₂‖`. -/
theorem norm_twoHingeA3_sub_twoHingeA2 {a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2)}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set (EuclideanSpace ℝ (Fin 2)))) (ω₁ ω₂ : ℝ) :
    ‖twoHingeA3 a₁ a₂ a₃ ω₁ ω₂ - twoHingeA2 a₁ a₂ a₃ ω₁‖ = ‖a₃ - a₂‖ := by
  rw [twoHingeA3, add_sub_cancel_left]
  exact norm_polar_comb_eq (norm_triangleFrameE1 hcol) (norm_triangleFrameE2 hcol)
    (inner_triangleFrameE1_triangleFrameE2 hcol) (norm_nonneg _) _

/-- The interior angle of the unfolded path `a₁ - a₂' - a₃''` at `a₂'` equals `α₂ + ω₂` whenever
`0 ≤ α₂ + ω₂ ≤ π`. -/
theorem angle_twoHinge_at_a2 {a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2)}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set (EuclideanSpace ℝ (Fin 2))))
    {ω₁ ω₂ : ℝ}
    (hlo : 0 ≤ InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂) + ω₂)
    (hhi : InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂) + ω₂ ≤ Real.pi) :
    InnerProductGeometry.angle
      (a₁ - twoHingeA2 a₁ a₂ a₃ ω₁)
      (twoHingeA3 a₁ a₂ a₃ ω₁ ω₂ - twoHingeA2 a₁ a₂ a₃ ω₁) =
        InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂) + ω₂ := by
  have h1 : a₁ - twoHingeA2 a₁ a₂ a₃ ω₁ =
      (‖a₁ - a₂‖ * Real.cos ω₁) • triangleFrameE1 a₁ a₂ +
      (‖a₁ - a₂‖ * Real.sin ω₁) • triangleFrameE2 a₁ a₂ a₃ := by
    have ha : a₁ - twoHingeA2 a₁ a₂ a₃ ω₁ =
        ‖a₁ - a₂‖ • triangleFrameE1 a₁ a₂ - (twoHingeA2 a₁ a₂ a₃ ω₁ - a₂) := by
      rw [← a1_sub_a2_eq_smul_triangleFrameE1 hcol, sub_sub_sub_cancel_right]
    have hb : twoHingeA2 a₁ a₂ a₃ ω₁ - a₂ =
        (‖a₁ - a₂‖ * (1 - Real.cos ω₁)) • triangleFrameE1 a₁ a₂ +
        (-(‖a₁ - a₂‖ * Real.sin ω₁)) • triangleFrameE2 a₁ a₂ a₃ := add_sub_cancel_left a₂ _
    rw [ha, hb]; module
  have h2 : twoHingeA3 a₁ a₂ a₃ ω₁ ω₂ - twoHingeA2 a₁ a₂ a₃ ω₁ =
      (‖a₃ - a₂‖ * Real.cos (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂) + ω₁ + ω₂)) •
        triangleFrameE1 a₁ a₂ +
      (‖a₃ - a₂‖ * Real.sin (InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂) + ω₁ + ω₂)) •
        triangleFrameE2 a₁ a₂ a₃ := add_sub_cancel_left _ _
  set α₂ := InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂)
  have hdiff : α₂ + ω₁ + ω₂ - ω₁ = α₂ + ω₂ := by ring
  rw [h1, h2, angle_polar_comb_eq (norm_triangleFrameE1 hcol) (norm_triangleFrameE2 hcol)
    (inner_triangleFrameE1_triangleFrameE2 hcol) (norm_a1_sub_a2_pos hcol)
    (norm_a3_sub_a2_pos hcol) (hdiff.symm ▸ hlo) (hdiff.symm ▸ hhi), hdiff]

private lemma cos_pi_div_nine_sub_one :
    Real.cos (Real.pi / 9) - 1 = 2 * Real.sin (Real.pi / 18) * Real.cos (5 * Real.pi / 9) := by
  have h1 : Real.pi / 9 = 2 * (Real.pi / 18) := by ring
  have h2 : 5 * Real.pi / 9 = Real.pi / 18 + Real.pi / 2 := by ring
  rw [h1, h2, Real.cos_two_mul, Real.cos_add_pi_div_two]
  linear_combination 2 * Real.cos_sq_add_sin_sq (Real.pi / 18)

private lemma sin_pi_div_nine_eq :
    Real.sin (Real.pi / 9) = 2 * Real.sin (Real.pi / 18) * Real.sin (5 * Real.pi / 9) := by
  have h1 : Real.pi / 9 = 2 * (Real.pi / 18) := by ring
  have h2 : 5 * Real.pi / 9 = Real.pi / 18 + Real.pi / 2 := by ring
  rw [h1, h2, Real.sin_two_mul, Real.sin_add_pi_div_two]

private lemma two_mul_sin_pi_div_eighteen_bounds :
    0 < 2 * Real.sin (Real.pi / 18) ∧ 2 * Real.sin (Real.pi / 18) < 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < Real.sin (Real.pi / 18) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hlt : Real.sin (Real.pi / 18) < Real.sin (Real.pi / 6) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rw [Real.sin_pi_div_six] at hlt
  exact ⟨by linarith, by linarith⟩

/-- **Boundary Grazing Case ($\alpha_2 = \pi / 3$, $\omega_1 = \omega_2 = \pi / 9 = 20^\circ$)**:
when the angle at `a₂` is `π / 3 = 60°`, `‖a₁ - a₂‖ ≤ ‖a₃ - a₂‖` (in particular for an
equilateral triangle `‖a₁ - a₂‖ = ‖a₃ - a₂‖`), and both curvatures equal `curvatureThreshold`
(`π / 9 = 20°`), the unfolded segment `a₂' a₃''` passes directly through vertex `a₂`
(`a₂ ∈ openSegment ℝ a₂' a₃''` and `a₂ ∈ segment ℝ a₂' a₃''`) and its open segment is disjoint
from `interior (convexHull ℝ {a₁, a₂, a₃})`. -/
theorem equilateral_omega_pi_div_nine_grazes_a2
    {a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2)}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set (EuclideanSpace ℝ (Fin 2))))
    (hang : InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂) = Real.pi / 3)
    (hL : ‖a₁ - a₂‖ ≤ ‖a₃ - a₂‖) :
    a₂ ∈ openSegment ℝ
      (twoHingeA2 a₁ a₂ a₃ curvatureThreshold)
      (twoHingeA3 a₁ a₂ a₃ curvatureThreshold curvatureThreshold) ∧
    a₂ ∈ segment ℝ
      (twoHingeA2 a₁ a₂ a₃ curvatureThreshold)
      (twoHingeA3 a₁ a₂ a₃ curvatureThreshold curvatureThreshold) ∧
    Disjoint
      (openSegment ℝ
        (twoHingeA2 a₁ a₂ a₃ curvatureThreshold)
        (twoHingeA3 a₁ a₂ a₃ curvatureThreshold curvatureThreshold))
      (interior (convexHull ℝ ({a₁, a₂, a₃} : Set (EuclideanSpace ℝ (Fin 2))))) := by
  have hL1 : 0 < ‖a₁ - a₂‖ := norm_a1_sub_a2_pos hcol
  have hL2 : 0 < ‖a₃ - a₂‖ := norm_a3_sub_a2_pos hcol
  obtain ⟨hsin18_pos, hsin18_lt⟩ := two_mul_sin_pi_div_eighteen_bounds
  let t₀ : ℝ := 2 * Real.sin (Real.pi / 18) * ‖a₁ - a₂‖ / ‖a₃ - a₂‖
  have ht₀_pos : 0 < t₀ := div_pos (mul_pos hsin18_pos hL1) hL2
  have ht₀_lt : t₀ < 1 := by rw [div_lt_one hL2]; nlinarith
  have ht₀L : t₀ * ‖a₃ - a₂‖ = 2 * Real.sin (Real.pi / 18) * ‖a₁ - a₂‖ :=
    div_mul_cancel₀ _ hL2.ne'
  have h59 : Real.pi / 3 + curvatureThreshold + curvatureThreshold = 5 * Real.pi / 9 := by
    rw [curvatureThreshold_def]; ring
  have hc : ‖a₁ - a₂‖ * (1 - Real.cos curvatureThreshold) =
      -(t₀ * ‖a₃ - a₂‖ * Real.cos (5 * Real.pi / 9)) := by
    rw [curvatureThreshold_def, ht₀L]; linear_combination -‖a₁ - a₂‖ * cos_pi_div_nine_sub_one
  have hs : -(‖a₁ - a₂‖ * Real.sin curvatureThreshold) =
      -(t₀ * ‖a₃ - a₂‖ * Real.sin (5 * Real.pi / 9)) := by
    rw [curvatureThreshold_def, ht₀L, sin_pi_div_nine_eq]; ring
  have hline : ∀ b : ℝ,
      (1 - b) • twoHingeA2 a₁ a₂ a₃ curvatureThreshold +
        b • twoHingeA3 a₁ a₂ a₃ curvatureThreshold curvatureThreshold =
      a₂ +
        (((b - t₀) * ‖a₃ - a₂‖ * Real.cos (5 * Real.pi / 9)) • triangleFrameE1 a₁ a₂ +
        ((b - t₀) * ‖a₃ - a₂‖ * Real.sin (5 * Real.pi / 9)) • triangleFrameE2 a₁ a₂ a₃) := by
    intro b
    rw [twoHinge_line_eq, hang, h59, hc, hs]
    congr 1; congr 1 <;> [congr 1; congr 1] <;> ring
  have ha2_comb :
      (1 - t₀) • twoHingeA2 a₁ a₂ a₃ curvatureThreshold +
        t₀ • twoHingeA3 a₁ a₂ a₃ curvatureThreshold curvatureThreshold = a₂ := by
    rw [hline t₀, sub_self]; simp
  have hmem_open : a₂ ∈ openSegment ℝ
      (twoHingeA2 a₁ a₂ a₃ curvatureThreshold)
      (twoHingeA3 a₁ a₂ a₃ curvatureThreshold curvatureThreshold) :=
    ⟨1 - t₀, t₀, sub_pos.mpr ht₀_lt, ht₀_pos, sub_add_cancel 1 t₀, ha2_comb⟩
  refine ⟨hmem_open, openSegment_subset_segment ℝ _ _ hmem_open, ?_⟩
  rw [Set.disjoint_left]
  rintro p ⟨a, b, ha, hb, hab, rfl⟩
  have hp_eq : a • twoHingeA2 a₁ a₂ a₃ curvatureThreshold +
      b • twoHingeA3 a₁ a₂ a₃ curvatureThreshold curvatureThreshold =
      a₂ +
        (((b - t₀) * ‖a₃ - a₂‖ * Real.cos (5 * Real.pi / 9)) • triangleFrameE1 a₁ a₂ +
        ((b - t₀) * ‖a₃ - a₂‖ * Real.sin (5 * Real.pi / 9)) • triangleFrameE2 a₁ a₂ a₃) := by
    rw [show a = 1 - b by linarith, hline b]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_pi3 : 0 < Real.sin (Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_59 : 0 < Real.sin (5 * Real.pi / 9) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_29 : 0 < Real.sin (2 * Real.pi / 9) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hw3_raw :
      (b - t₀) * ‖a₃ - a₂‖ * Real.sin (5 * Real.pi / 9) /
        (‖a₃ - a₂‖ * Real.sin (Real.pi / 3)) =
      (b - t₀) * Real.sin (5 * Real.pi / 9) / Real.sin (Real.pi / 3) := by
    rw [mul_right_comm (b - t₀) ‖a₃ - a₂‖, mul_comm ‖a₃ - a₂‖ (Real.sin (Real.pi / 3)),
      mul_div_mul_right _ _ hL2.ne']
  set q := a • twoHingeA2 a₁ a₂ a₃ curvatureThreshold +
    b • twoHingeA3 a₁ a₂ a₃ curvatureThreshold curvatureThreshold
  have hw3 : baryW3 a₁ a₂ a₃ q =
      (b - t₀) * Real.sin (5 * Real.pi / 9) / Real.sin (Real.pi / 3) := by
    rw [hp_eq, baryW3_of_comb hcol, hang, hw3_raw]
  have hw1 : baryW1 a₁ a₂ a₃ q =
      -(b - t₀) * ‖a₃ - a₂‖ * Real.sin (2 * Real.pi / 9) /
        (‖a₁ - a₂‖ * Real.sin (Real.pi / 3)) := by
    rw [hp_eq, baryW1_of_comb hcol, hang, hw3_raw]
    have htrig : Real.cos (5 * Real.pi / 9) * Real.sin (Real.pi / 3) -
        Real.sin (5 * Real.pi / 9) * Real.cos (Real.pi / 3) =
        -Real.sin (2 * Real.pi / 9) := by
      rw [show 2 * Real.pi / 9 = 5 * Real.pi / 9 - Real.pi / 3 by ring, Real.sin_sub]; ring
    have hnum :
        (b - t₀) * ‖a₃ - a₂‖ * Real.cos (5 * Real.pi / 9) -
          (b - t₀) * Real.sin (5 * Real.pi / 9) / Real.sin (Real.pi / 3) *
            (‖a₃ - a₂‖ * Real.cos (Real.pi / 3)) =
        -(b - t₀) * ‖a₃ - a₂‖ * Real.sin (2 * Real.pi / 9) / Real.sin (Real.pi / 3) := by
      rw [eq_div_iff hsin_pi3.ne']
      calc ((b - t₀) * ‖a₃ - a₂‖ * Real.cos (5 * Real.pi / 9) -
              (b - t₀) * Real.sin (5 * Real.pi / 9) / Real.sin (Real.pi / 3) *
                (‖a₃ - a₂‖ * Real.cos (Real.pi / 3))) * Real.sin (Real.pi / 3)
          = (b - t₀) * ‖a₃ - a₂‖ * Real.cos (5 * Real.pi / 9) * Real.sin (Real.pi / 3) -
              ((b - t₀) * Real.sin (5 * Real.pi / 9) / Real.sin (Real.pi / 3) *
                Real.sin (Real.pi / 3)) * (‖a₃ - a₂‖ * Real.cos (Real.pi / 3)) := by ring
        _ = (b - t₀) * ‖a₃ - a₂‖ *
              (Real.cos (5 * Real.pi / 9) * Real.sin (Real.pi / 3) -
                Real.sin (5 * Real.pi / 9) * Real.cos (Real.pi / 3)) := by
              rw [div_mul_cancel₀ _ hsin_pi3.ne']; ring
        _ = -(b - t₀) * ‖a₃ - a₂‖ * Real.sin (2 * Real.pi / 9) := by rw [htrig]; ring
    rw [hnum, div_div, mul_comm (Real.sin (Real.pi / 3)) ‖a₁ - a₂‖]
  apply not_mem_interior_convexHull_triple_of_baryW_le_zero hcol
  rcases le_or_gt b t₀ with hle | hgt
  · right
    rw [hw3]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hsin_59.le) hsin_pi3.le
  · left
    rw [hw1]
    have hnum : -(b - t₀) * ‖a₃ - a₂‖ * Real.sin (2 * Real.pi / 9) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hL2.le) hsin_29.le
    exact div_nonpos_of_nonpos_of_nonneg hnum (mul_pos hL1 hsin_pi3).le

private lemma sin_omega1_lt_sin_theta {α₂ ω₁ ω₂ : ℝ}
    (hα_pos : 0 < α₂) (hα_le : α₂ ≤ Real.pi / 3)
    (hω₁_pos : 0 < ω₁) (hω₁_lt : ω₁ < curvatureThreshold)
    (hω₂_pos : 0 < ω₂) (hω₂_lt : ω₂ < curvatureThreshold) :
    Real.sin ω₁ < Real.sin (α₂ + ω₁ + ω₂) := by
  rw [curvatureThreshold_def] at hω₁_lt hω₂_lt
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases le_or_gt (α₂ + ω₁ + ω₂) (Real.pi / 2) with hle | hgt
  · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hle (by linarith)
  · rw [← Real.sin_pi_sub (α₂ + ω₁ + ω₂)]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- Helper: finds the parameter `t₀ ∈ (0, 1)` and weight `s₀ ∈ (0, 1)` where the unfolded segment
`a₂' a₃''` crosses the edge `a₁ a₂`. -/
private lemma exists_edge_a1_a2_crossing_param
    {a₁ a₂ a₃ : E2}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set E2))
    (hang_le : InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂) ≤ Real.pi / 3)
    (hL : ‖a₁ - a₂‖ ≤ ‖a₃ - a₂‖)
    {ω₁ ω₂ : ℝ} (hω₁_pos : 0 < ω₁) (hω₁_lt : ω₁ < curvatureThreshold)
    (hω₂_pos : 0 < ω₂) (hω₂_lt : ω₂ < curvatureThreshold) :
    ∃ t₀ s₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧ 0 < s₀ ∧ s₀ < 1 ∧
      (1 - t₀) • twoHingeA2 a₁ a₂ a₃ ω₁ + t₀ • twoHingeA3 a₁ a₂ a₃ ω₁ ω₂ =
        s₀ • a₁ + (1 - s₀) • a₂ ∧
      ∀ {t : ℝ}, t₀ < t →
        0 < baryW3 a₁ a₂ a₃
          ((1 - t) • twoHingeA2 a₁ a₂ a₃ ω₁ + t • twoHingeA3 a₁ a₂ a₃ ω₁ ω₂) := by
  have hL1 : 0 < ‖a₁ - a₂‖ := norm_a1_sub_a2_pos hcol
  have hL2 : 0 < ‖a₃ - a₂‖ := norm_a3_sub_a2_pos hcol
  set α₂ := InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂)
  have hα_pos : 0 < α₂ := angle_pos_of_not_collinear hcol
  have hsin_α : 0 < Real.sin α₂ := sin_angle_a2_pos hcol
  set θ := α₂ + ω₁ + ω₂
  have hsin_lt : Real.sin ω₁ < Real.sin θ :=
    sin_omega1_lt_sin_theta hα_pos hang_le hω₁_pos hω₁_lt hω₂_pos hω₂_lt
  have hpi : 0 < Real.pi := Real.pi_pos
  have hω₁_lt' : ω₁ < Real.pi / 9 := by rwa [curvatureThreshold_def] at hω₁_lt
  have hω₂_lt' : ω₂ < Real.pi / 9 := by rwa [curvatureThreshold_def] at hω₂_lt
  have hsin_ω₁ : 0 < Real.sin ω₁ := Real.sin_pos_of_pos_of_lt_pi hω₁_pos (by linarith)
  have hsin_θ : 0 < Real.sin θ := lt_trans hsin_ω₁ hsin_lt
  let t₀ : ℝ := ‖a₁ - a₂‖ * Real.sin ω₁ / (‖a₃ - a₂‖ * Real.sin θ)
  have ht₀_pos : 0 < t₀ := div_pos (mul_pos hL1 hsin_ω₁) (mul_pos hL2 hsin_θ)
  have ht₀_lt : t₀ < 1 := by
    rw [div_lt_one (mul_pos hL2 hsin_θ)]
    exact mul_lt_mul_of_pos_of_nonneg hL hsin_lt hL1 hsin_θ.le
  have htrig_diff : Real.sin θ - Real.sin (α₂ + ω₂) =
      2 * Real.sin (ω₁ / 2) * Real.cos (θ - ω₁ / 2) := by
    have hA : (θ - ω₁ / 2) + ω₁ / 2 = θ := by ring
    have hB : (θ - ω₁ / 2) - ω₁ / 2 = α₂ + ω₂ := by dsimp only [θ]; ring
    have hprod : Real.sin ((θ - ω₁ / 2) + ω₁ / 2) - Real.sin ((θ - ω₁ / 2) - ω₁ / 2) =
        2 * Real.sin (ω₁ / 2) * Real.cos (θ - ω₁ / 2) := by
      rw [Real.sin_add (θ - ω₁ / 2) (ω₁ / 2), Real.sin_sub (θ - ω₁ / 2) (ω₁ / 2)]; ring
    rwa [hA, hB] at hprod
  have hsin_half : 0 < Real.sin (ω₁ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_pos : 0 < Real.cos (θ - ω₁ / 2) := by
    apply Real.cos_pos_of_mem_Ioo; refine ⟨?_, ?_⟩ <;> dsimp only [θ] <;> linarith
  have hsin_αω₂ : 0 < Real.sin (α₂ + ω₂) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  let s₀ : ℝ := 2 * Real.sin (ω₁ / 2) * Real.cos (θ - ω₁ / 2) / Real.sin θ
  have hs₀_pos : 0 < s₀ := div_pos (mul_pos (mul_pos two_pos hsin_half) hcos_pos) hsin_θ
  have hs₀_sub : 1 - s₀ = Real.sin (α₂ + ω₂) / Real.sin θ := by
    dsimp only [s₀]; rw [← htrig_diff, sub_div, div_self hsin_θ.ne', sub_sub_cancel]
  have hs₀_lt : s₀ < 1 := sub_pos.mp (hs₀_sub ▸ div_pos hsin_αω₂ hsin_θ)
  refine ⟨t₀, s₀, ht₀_pos, ht₀_lt, hs₀_pos, hs₀_lt, ?_, ?_⟩
  · have h_e2_zero : -(‖a₁ - a₂‖ * Real.sin ω₁) + t₀ * (‖a₃ - a₂‖ * Real.sin θ) = 0 := by
      dsimp only [t₀]; rw [div_mul_cancel₀ _ (mul_pos hL2 hsin_θ).ne']; ring
    have h_e1_eq : ‖a₁ - a₂‖ * (1 - Real.cos ω₁) + t₀ * (‖a₃ - a₂‖ * Real.cos θ) =
        s₀ * ‖a₁ - a₂‖ := by
      dsimp only [t₀, s₀]
      rw [← htrig_diff, show α₂ + ω₂ = θ - ω₁ by dsimp only [θ]; ring, Real.sin_sub]
      have hne2 : ‖a₃ - a₂‖ ≠ 0 := hL2.ne'
      have hne_sin : Real.sin θ ≠ 0 := hsin_θ.ne'
      field_simp [hne2, hne_sin]; ring
    have h1 : s₀ • a₁ + (1 - s₀) • a₂ = a₂ + (s₀ * ‖a₁ - a₂‖) • triangleFrameE1 a₁ a₂ := by
      have ha : s₀ • a₁ + (1 - s₀) • a₂ - a₂ = s₀ • (a₁ - a₂) := by module
      have hEq := congrArg (fun v ↦ s₀ • v) (a1_sub_a2_eq_smul_triangleFrameE1 hcol)
      exact sub_eq_iff_eq_add'.mp
        (ha.trans (hEq.trans (smul_smul s₀ ‖a₁ - a₂‖ (triangleFrameE1 a₁ a₂))))
    rw [twoHinge_line_eq, h_e1_eq, h_e2_zero, zero_smul, add_zero, h1]
  · intro t ht
    rw [twoHinge_line_eq, baryW3_of_comb hcol]
    have h0 : ‖a₁ - a₂‖ * Real.sin ω₁ = t₀ * (‖a₃ - a₂‖ * Real.sin θ) :=
      (div_mul_cancel₀ _ (mul_pos hL2 hsin_θ).ne').symm
    have hnum : 0 < -(‖a₁ - a₂‖ * Real.sin ω₁) + t * (‖a₃ - a₂‖ * Real.sin θ) := by
      rw [h0, show -(t₀ * (‖a₃ - a₂‖ * Real.sin θ)) + t * (‖a₃ - a₂‖ * Real.sin θ) =
        (t - t₀) * (‖a₃ - a₂‖ * Real.sin θ) by ring]
      exact mul_pos (sub_pos.mpr ht) (mul_pos hL2 hsin_θ)
    exact div_pos hnum (mul_pos hL2 hsin_α)

/-- **Strict Crossing of Edge `a₁ a₂` for Curvatures $< 20^\circ$**:
whenever `0 < α₂ ≤ π / 3`, `0 < ‖a₁ - a₂‖ ≤ ‖a₃ - a₂‖`, and `0 < ω₁, ω₂ < π / 9`, the unfolded
open segment `openSegment ℝ a₂' a₃''` strictly crosses `openSegment ℝ a₁ a₂`. -/
theorem twoHinge_openSegment_intersects_edge_a1_a2
    {a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2)}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set (EuclideanSpace ℝ (Fin 2))))
    (hang_le : InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂) ≤ Real.pi / 3)
    (hL : ‖a₁ - a₂‖ ≤ ‖a₃ - a₂‖)
    {ω₁ ω₂ : ℝ} (hω₁_pos : 0 < ω₁) (hω₁_lt : ω₁ < curvatureThreshold)
    (hω₂_pos : 0 < ω₂) (hω₂_lt : ω₂ < curvatureThreshold) :
    (openSegment ℝ (twoHingeA2 a₁ a₂ a₃ ω₁) (twoHingeA3 a₁ a₂ a₃ ω₁ ω₂) ∩
      openSegment ℝ a₁ a₂).Nonempty := by
  obtain ⟨t₀, s₀, ht₀_pos, ht₀_lt, hs₀_pos, hs₀_lt, hEq, _⟩ :=
    exists_edge_a1_a2_crossing_param hcol hang_le hL hω₁_pos hω₁_lt hω₂_pos hω₂_lt
  exact ⟨_, ⟨1 - t₀, t₀, sub_pos.mpr ht₀_lt, ht₀_pos, sub_add_cancel 1 t₀, rfl⟩,
    ⟨s₀, 1 - s₀, hs₀_pos, sub_pos.mpr hs₀_lt, add_sub_cancel s₀ 1, hEq.symm⟩⟩

/-- **Strict Crossing of Edge `a₂ a₃` for Curvatures $< 20^\circ$**:
whenever `ω₁ ≤ α₂ ≤ π / 3` (in particular for an equilateral triangle `α₂ = π / 3`),
`0 < ‖a₁ - a₂‖ ≤ ‖a₃ - a₂‖`, and `0 < ω₁, ω₂ < π / 9`, the unfolded open segment
`openSegment ℝ a₂' a₃''` strictly crosses `openSegment ℝ a₂ a₃`. -/
theorem twoHinge_openSegment_intersects_edge_a2_a3
    {a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2)} {ω₁ ω₂ : ℝ}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set (EuclideanSpace ℝ (Fin 2))))
    (hang_ge : ω₁ ≤ InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂))
    (hang_le : InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂) ≤ Real.pi / 3)
    (hL : ‖a₁ - a₂‖ ≤ ‖a₃ - a₂‖)
    (hω₁_pos : 0 < ω₁) (hω₁_lt : ω₁ < curvatureThreshold)
    (hω₂_pos : 0 < ω₂) (hω₂_lt : ω₂ < curvatureThreshold) :
    (openSegment ℝ (twoHingeA2 a₁ a₂ a₃ ω₁) (twoHingeA3 a₁ a₂ a₃ ω₁ ω₂) ∩
      openSegment ℝ a₂ a₃).Nonempty := by
  have hL1 : 0 < ‖a₁ - a₂‖ := norm_a1_sub_a2_pos hcol
  have hL2 : 0 < ‖a₃ - a₂‖ := norm_a3_sub_a2_pos hcol
  set α₂ := InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂)
  set θ := α₂ + ω₁ + ω₂
  have hpi : 0 < Real.pi := Real.pi_pos
  have hω₁_lt' : ω₁ < Real.pi / 9 := by rwa [curvatureThreshold_def] at hω₁_lt
  have hω₂_lt' : ω₂ < Real.pi / 9 := by rwa [curvatureThreshold_def] at hω₂_lt
  have hsin_half : 0 < Real.sin (ω₁ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_sum_pos : 0 < Real.sin (ω₁ + ω₂) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_ω₁_lt_sum : Real.sin ω₁ < Real.sin (ω₁ + ω₂) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hcos_α_pos : 0 < Real.cos (α₂ - ω₁ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_θ_pos : 0 < Real.cos (θ - ω₁ / 2) := by
    apply Real.cos_pos_of_mem_Ioo; refine ⟨?_, ?_⟩ <;> dsimp only [θ] <;> linarith
  have hcos_α_le : Real.cos (α₂ - ω₁ / 2) ≤ Real.cos (ω₁ / 2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hcos_θ_le : Real.cos (θ - ω₁ / 2) ≤ Real.cos (ω₁ / 2) := by
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) ?_ ?_ <;>
      dsimp only [θ] <;> linarith
  have hdouble : 2 * Real.sin (ω₁ / 2) * Real.cos (ω₁ / 2) = Real.sin ω₁ := by
    conv_rhs => rw [show ω₁ = 2 * (ω₁ / 2) by ring, Real.sin_two_mul]
  let t₁ : ℝ :=
    2 * ‖a₁ - a₂‖ * Real.sin (ω₁ / 2) * Real.cos (α₂ - ω₁ / 2) /
      (‖a₃ - a₂‖ * Real.sin (ω₁ + ω₂))
  let s₁ : ℝ :=
    2 * ‖a₁ - a₂‖ * Real.sin (ω₁ / 2) * Real.cos (θ - ω₁ / 2) /
      (‖a₃ - a₂‖ * Real.sin (ω₁ + ω₂))
  have ht₁_pos : 0 < t₁ :=
    div_pos (mul_pos (mul_pos (mul_pos two_pos hL1) hsin_half) hcos_α_pos)
      (mul_pos hL2 hsin_sum_pos)
  have hs₁_pos : 0 < s₁ :=
    div_pos (mul_pos (mul_pos (mul_pos two_pos hL1) hsin_half) hcos_θ_pos)
      (mul_pos hL2 hsin_sum_pos)
  have ht₁_lt : t₁ < 1 := by
    rw [div_lt_one (mul_pos hL2 hsin_sum_pos)]
    calc 2 * ‖a₁ - a₂‖ * Real.sin (ω₁ / 2) * Real.cos (α₂ - ω₁ / 2)
        ≤ 2 * ‖a₁ - a₂‖ * Real.sin (ω₁ / 2) * Real.cos (ω₁ / 2) :=
          mul_le_mul_of_nonneg_left hcos_α_le (by positivity)
      _ = ‖a₁ - a₂‖ * Real.sin ω₁ := by linear_combination ‖a₁ - a₂‖ * hdouble
      _ < ‖a₃ - a₂‖ * Real.sin (ω₁ + ω₂) :=
          mul_lt_mul_of_pos_of_nonneg hL hsin_ω₁_lt_sum hL1 hsin_sum_pos.le
  have hs₁_lt : s₁ < 1 := by
    rw [div_lt_one (mul_pos hL2 hsin_sum_pos)]
    calc 2 * ‖a₁ - a₂‖ * Real.sin (ω₁ / 2) * Real.cos (θ - ω₁ / 2)
        ≤ 2 * ‖a₁ - a₂‖ * Real.sin (ω₁ / 2) * Real.cos (ω₁ / 2) :=
          mul_le_mul_of_nonneg_left hcos_θ_le (by positivity)
      _ = ‖a₁ - a₂‖ * Real.sin ω₁ := by linear_combination ‖a₁ - a₂‖ * hdouble
      _ < ‖a₃ - a₂‖ * Real.sin (ω₁ + ω₂) :=
          mul_lt_mul_of_pos_of_nonneg hL hsin_ω₁_lt_sum hL1 hsin_sum_pos.le
  refine ⟨(1 - t₁) • twoHingeA2 a₁ a₂ a₃ ω₁ + t₁ • twoHingeA3 a₁ a₂ a₃ ω₁ ω₂,
    ⟨1 - t₁, t₁, sub_pos.mpr ht₁_lt, ht₁_pos, sub_add_cancel 1 t₁, rfl⟩,
    ⟨1 - s₁, s₁, sub_pos.mpr hs₁_lt, hs₁_pos, sub_add_cancel 1 s₁, ?_⟩⟩
  have h1mcos : 1 - Real.cos ω₁ = 2 * Real.sin (ω₁ / 2) ^ 2 := by
    conv_lhs => rw [show ω₁ = 2 * (ω₁ / 2) by ring, Real.cos_two_mul]
    linear_combination -2 * Real.cos_sq_add_sin_sq (ω₁ / 2)
  have htrig1 :
      Real.sin (ω₁ / 2) * Real.sin (ω₁ + ω₂) + Real.cos (α₂ - ω₁ / 2) * Real.cos θ =
        Real.cos (θ - ω₁ / 2) * Real.cos α₂ := by
    rw [show ω₁ + ω₂ = θ - α₂ by dsimp only [θ]; ring,
      Real.sin_sub, Real.cos_sub, Real.cos_sub]; ring
  have htrig2 :
      -Real.cos (ω₁ / 2) * Real.sin (ω₁ + ω₂) + Real.cos (α₂ - ω₁ / 2) * Real.sin θ =
        Real.cos (θ - ω₁ / 2) * Real.sin α₂ := by
    rw [show ω₁ + ω₂ = θ - α₂ by dsimp only [θ]; ring,
      Real.sin_sub, Real.cos_sub, Real.cos_sub]; ring
  have ht1_mul : t₁ * (‖a₃ - a₂‖ * Real.sin (ω₁ + ω₂)) =
      2 * ‖a₁ - a₂‖ * Real.sin (ω₁ / 2) * Real.cos (α₂ - ω₁ / 2) :=
    div_mul_cancel₀ _ (mul_pos hL2 hsin_sum_pos).ne'
  have hs1_mul : s₁ * (‖a₃ - a₂‖ * Real.sin (ω₁ + ω₂)) =
      2 * ‖a₁ - a₂‖ * Real.sin (ω₁ / 2) * Real.cos (θ - ω₁ / 2) :=
    div_mul_cancel₀ _ (mul_pos hL2 hsin_sum_pos).ne'
  have h_e1 : ‖a₁ - a₂‖ * (1 - Real.cos ω₁) + t₁ * (‖a₃ - a₂‖ * Real.cos θ) =
      s₁ * (‖a₃ - a₂‖ * Real.cos α₂) := by
    apply mul_right_cancel₀ hsin_sum_pos.ne'
    calc (‖a₁ - a₂‖ * (1 - Real.cos ω₁) + t₁ * (‖a₃ - a₂‖ * Real.cos θ)) * Real.sin (ω₁ + ω₂)
        = ‖a₁ - a₂‖ * (1 - Real.cos ω₁) * Real.sin (ω₁ + ω₂) +
            (t₁ * (‖a₃ - a₂‖ * Real.sin (ω₁ + ω₂))) * Real.cos θ := by ring
      _ = (s₁ * (‖a₃ - a₂‖ * Real.sin (ω₁ + ω₂))) * Real.cos α₂ := by
          rw [ht1_mul, hs1_mul, h1mcos]
          linear_combination 2 * ‖a₁ - a₂‖ * Real.sin (ω₁ / 2) * htrig1
      _ = s₁ * (‖a₃ - a₂‖ * Real.cos α₂) * Real.sin (ω₁ + ω₂) := by ring
  have h_e2 : -(‖a₁ - a₂‖ * Real.sin ω₁) + t₁ * (‖a₃ - a₂‖ * Real.sin θ) =
      s₁ * (‖a₃ - a₂‖ * Real.sin α₂) := by
    apply mul_right_cancel₀ hsin_sum_pos.ne'
    calc (-(‖a₁ - a₂‖ * Real.sin ω₁) + t₁ * (‖a₃ - a₂‖ * Real.sin θ)) * Real.sin (ω₁ + ω₂)
        = -(‖a₁ - a₂‖ * Real.sin ω₁) * Real.sin (ω₁ + ω₂) +
            (t₁ * (‖a₃ - a₂‖ * Real.sin (ω₁ + ω₂))) * Real.sin θ := by ring
      _ = (s₁ * (‖a₃ - a₂‖ * Real.sin (ω₁ + ω₂))) * Real.sin α₂ := by
          rw [ht1_mul, hs1_mul, ← hdouble]
          linear_combination 2 * ‖a₁ - a₂‖ * Real.sin (ω₁ / 2) * htrig2
      _ = s₁ * (‖a₃ - a₂‖ * Real.sin α₂) * Real.sin (ω₁ + ω₂) := by ring
  have hs1_a3 : (1 - s₁) • a₂ + s₁ • a₃ =
      a₂ +
        ((s₁ * (‖a₃ - a₂‖ * Real.cos α₂)) • triangleFrameE1 a₁ a₂ +
        (s₁ * (‖a₃ - a₂‖ * Real.sin α₂)) • triangleFrameE2 a₁ a₂ a₃) := by
    have h1 : (1 - s₁) • a₂ + s₁ • a₃ - a₂ = s₁ • (a₃ - a₂) := by module
    have hEq := congrArg (fun v ↦ s₁ • v) (a3_sub_a2_eq_comb_triangleFrame hcol)
    exact sub_eq_iff_eq_add'.mp
      (h1.trans (hEq.trans (by rw [smul_add, smul_smul, smul_smul])))
  rw [twoHinge_line_eq, h_e1, h_e2, hs1_a3]

/-- **Two-Hinge Unfolded Segment Enters Triangle Interior for Curvatures $< 20^\circ$**:
whenever `0 < α₂ ≤ π / 3`, `0 < ‖a₁ - a₂‖ ≤ ‖a₃ - a₂‖`, and `0 < ω₁, ω₂ < π / 9`, the unfolded
open edge `openSegment ℝ a₂' a₃''` has nonempty intersection with
`interior (convexHull ℝ {a₁, a₂, a₃})`. -/
theorem twoHinge_segment_intersects_triangle_interior
    {a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2)}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set (EuclideanSpace ℝ (Fin 2))))
    (hang_le : InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂) ≤ Real.pi / 3)
    (hL : ‖a₁ - a₂‖ ≤ ‖a₃ - a₂‖)
    {ω₁ ω₂ : ℝ} (hω₁_pos : 0 < ω₁) (hω₁_lt : ω₁ < curvatureThreshold)
    (hω₂_pos : 0 < ω₂) (hω₂_lt : ω₂ < curvatureThreshold) :
    (openSegment ℝ (twoHingeA2 a₁ a₂ a₃ ω₁) (twoHingeA3 a₁ a₂ a₃ ω₁ ω₂) ∩
      interior (convexHull ℝ ({a₁, a₂, a₃} : Set (EuclideanSpace ℝ (Fin 2))))).Nonempty := by
  obtain ⟨t₀, s₀, ht₀_pos, ht₀_lt, hs₀_pos, hs₀_lt, hEq, hw3_pos⟩ :=
    exists_edge_a1_a2_crossing_param hcol hang_le hL hω₁_pos hω₁_lt hω₂_pos hω₂_lt
  set a₂' := twoHingeA2 a₁ a₂ a₃ ω₁
  set a₃'' := twoHingeA3 a₁ a₂ a₃ ω₁ ω₂
  let γ : ℝ → E2 := fun t ↦ (1 - t) • a₂' + t • a₃''
  have hγ_t₀ : γ t₀ = s₀ • a₁ + (1 - s₀) • a₂ + (0 : ℝ) • a₃ := by
    dsimp only [γ]; rw [zero_smul, add_zero, hEq]
  obtain ⟨hw1_t₀, hw2_t₀, _⟩ :=
    baryW_combo hcol (w₁ := s₀) (w₂ := 1 - s₀) (w₃ := 0) (by ring)
  have hw1_γ : baryW1 a₁ a₂ a₃ (γ t₀) = s₀ := hγ_t₀.symm ▸ hw1_t₀
  have hw2_γ : baryW2 a₁ a₂ a₃ (γ t₀) = 1 - s₀ := hγ_t₀.symm ▸ hw2_t₀
  have hcontγ : Continuous γ := by dsimp only [γ]; fun_prop
  have hcont3 : Continuous (fun t ↦ baryW3 a₁ a₂ a₃ (γ t)) := by unfold baryW3; fun_prop
  have hcont1 : Continuous (fun t ↦ baryW1 a₁ a₂ a₃ (γ t)) := by
    unfold baryW1
    exact (((hcontγ.sub continuous_const).inner continuous_const).sub
      (hcont3.mul continuous_const)).div_const _
  have hcont2 : Continuous (fun t ↦ baryW2 a₁ a₂ a₃ (γ t)) := by
    unfold baryW2; exact (continuous_const.sub hcont1).sub hcont3
  let V : Set ℝ :=
    {t : ℝ | t < 1 ∧ 0 < baryW1 a₁ a₂ a₃ (γ t) ∧ 0 < baryW2 a₁ a₂ a₃ (γ t)}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_id continuous_const).inter
      ((isOpen_lt continuous_const hcont1).inter (isOpen_lt continuous_const hcont2))
  have ht₀_V : t₀ ∈ V := ⟨ht₀_lt, hw1_γ.symm ▸ hs₀_pos, hw2_γ.symm ▸ sub_pos.mpr hs₀_lt⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV_open t₀ ht₀_V
  let t₁ : ℝ := t₀ + δ / 2
  have ht₁_gt : t₀ < t₁ := by dsimp only [t₁]; linarith
  have ht₁_ball : t₁ ∈ Metric.ball t₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq, show t₁ - t₀ = δ / 2 by dsimp only [t₁]; ring,
      abs_of_pos (half_pos hδ_pos)]
    linarith
  obtain ⟨ht₁_lt, hw1_pos, hw2_pos⟩ := hball ht₁_ball
  refine ⟨γ t₁, ⟨1 - t₁, t₁, sub_pos.mpr ht₁_lt, lt_trans ht₀_pos ht₁_gt,
    sub_add_cancel 1 t₁, rfl⟩,
    mem_interior_convexHull_triple_of_baryW_pos hcol hw1_pos hw2_pos (hw3_pos ht₁_gt)⟩

/-- **Two-Hinge Open Triangle Overlap Theorem for Curvatures $< 20^\circ$**:
whenever `0 < α₂ ≤ π / 3`, `0 < ‖a₁ - a₂‖ ≤ ‖a₃ - a₂‖`, `0 < ω₁, ω₂ < π / 9`, and `a₄''` is any
fourth point in `EuclideanSpace ℝ (Fin 2)` forming a non-collinear triangle with the unfolded
edge `a₂' a₃''`, the open interiors `interior (convexHull ℝ {a₁, a₂, a₃})` and
`interior (convexHull ℝ {a₂', a₃'', a₄''})` have nonempty intersection. -/
theorem twoHinge_open_triangles_overlap
    {a₁ a₂ a₃ a₄'' : EuclideanSpace ℝ (Fin 2)}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set (EuclideanSpace ℝ (Fin 2))))
    (hang_le : InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂) ≤ Real.pi / 3)
    (hL : ‖a₁ - a₂‖ ≤ ‖a₃ - a₂‖)
    {ω₁ ω₂ : ℝ} (hω₁_pos : 0 < ω₁) (hω₁_lt : ω₁ < curvatureThreshold)
    (hω₂_pos : 0 < ω₂) (hω₂_lt : ω₂ < curvatureThreshold)
    (hcol' : ¬ Collinear ℝ
      ({twoHingeA2 a₁ a₂ a₃ ω₁, twoHingeA3 a₁ a₂ a₃ ω₁ ω₂, a₄''} :
        Set (EuclideanSpace ℝ (Fin 2)))) :
    (interior (convexHull ℝ ({a₁, a₂, a₃} : Set (EuclideanSpace ℝ (Fin 2)))) ∩
      interior (convexHull ℝ
        ({twoHingeA2 a₁ a₂ a₃ ω₁, twoHingeA3 a₁ a₂ a₃ ω₁ ω₂, a₄''} :
          Set (EuclideanSpace ℝ (Fin 2))))).Nonempty := by
  obtain ⟨p, hp_seg, hp_int⟩ :=
    twoHinge_segment_intersects_triangle_interior hcol hang_le hL hω₁_pos hω₁_lt hω₂_pos hω₂_lt
  exact open_inter_interior_convexHull_nonempty_of_openSegment hcol' hp_seg isOpen_interior hp_int

/-- **Polygon Superset Monotonicity of Two-Hinge Open Overlap**:
if `{a₁, a₂, a₃} ⊆ S₁` and `{a₂', a₃'', a₄''} ⊆ S₂` (for instance, when the triangles are embedded
inside larger convex polygonal faces), then `interior (convexHull ℝ S₁)` and
`interior (convexHull ℝ S₂)` have nonempty intersection. -/
theorem twoHinge_open_polygons_overlap
    {a₁ a₂ a₃ a₄'' : EuclideanSpace ℝ (Fin 2)}
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hcol : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set (EuclideanSpace ℝ (Fin 2))))
    (hang_le : InnerProductGeometry.angle (a₁ - a₂) (a₃ - a₂) ≤ Real.pi / 3)
    (hL : ‖a₁ - a₂‖ ≤ ‖a₃ - a₂‖)
    {ω₁ ω₂ : ℝ} (hω₁_pos : 0 < ω₁) (hω₁_lt : ω₁ < curvatureThreshold)
    (hω₂_pos : 0 < ω₂) (hω₂_lt : ω₂ < curvatureThreshold)
    (hcol' : ¬ Collinear ℝ
      ({twoHingeA2 a₁ a₂ a₃ ω₁, twoHingeA3 a₁ a₂ a₃ ω₁ ω₂, a₄''} :
        Set (EuclideanSpace ℝ (Fin 2))))
    (hS₁ : ({a₁, a₂, a₃} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S₁)
    (hS₂ : ({twoHingeA2 a₁ a₂ a₃ ω₁, twoHingeA3 a₁ a₂ a₃ ω₁ ω₂, a₄''} :
      Set (EuclideanSpace ℝ (Fin 2))) ⊆ S₂) :
    (interior (convexHull ℝ S₁) ∩ interior (convexHull ℝ S₂)).Nonempty := by
  obtain ⟨q, hq1, hq2⟩ :=
    twoHinge_open_triangles_overlap hcol hang_le hL hω₁_pos hω₁_lt hω₂_pos hω₂_lt hcol'
  exact ⟨q, interior_mono (convexHull_mono hS₁) hq1, interior_mono (convexHull_mono hS₂) hq2⟩

end TwoHingeOverlap

end Papers.arxiv_2212_14721
