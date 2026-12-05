module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, "Bisecting horn angles",
   arXiv:2206.09499 (v1), https://arxiv.org/abs/2206.09499, DOI:
   https://doi.org/10.1080/07468342.2020.1700745. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09499.HornAngle
public import Mathlib.Geometry.Euclidean.Projection

/-!
# Schwarz Reflection and Conformal Bisection of Horn Angles

This module formalizes Schwarz reflection across lines and circles, Apollonius's circle inversion
theorem, Definition 2, and Theorem 3 from Section 3 (, lines 180–218) of Sergiy
Koshkin's *Bisecting horn angles* (`arXiv:2206.09499`) on `EuclideanSpace ℝ (Fin 2)` under standard
Lean axioms:

- **Schwarz reflection and circle inversion**: orthogonal reflection `lineReflection V u` via
  `EuclideanGeometry.reflection (affineLine V u)`, generalized circle reflection
  `genCircleReflection V u κ`, involutivity, fixity on `genCircle V u κ`, interior/exterior
  exchange, Thales's right-angle diameter-circle image of a tangent line under inversion
  (`inversion_tangentLine_rightAngle`, `image_affineLine_inversion_eq`), and Apollonius's
  line/circle preservation under inversion (`inversion_maps_quadLocus_iff`,
  `inversion_maps_sphere_not_through_center`, `inversion_maps_affineLine_through_center`,
  `inversion_maps_affineLine_not_through_center`, `inversion_maps_sphere_through_center`).
- **Definition 2, Theorem 3, symmetry, and horn-angle doubling**:
  `genCircleReflection_maps_genCircle_iff`, `IsConformalBisector` together with symmetry
  (`IsConformalBisector.symm`, `isConformalBisector_symm_iff`), arithmetic-mean curvature
  characterization `theorem3_conformalBisector_iff`, explicit radius and antipodal-inversion
  corollaries (`conformalBisector_line_circle_radius`, `conformalBisector_sameSide_harmonicMean`,
  `genCircleReflection_antipodal_sameSide`, `conformalBisector_oppSide_signedCurvature`), and
  horn-angle doubling (`conformalDouble_isConformalBisector`).

## Source correspondence

- `main.tex` (`arXiv:2206.09499`), Section 3:
  - Circle inversion, Apollonius's theorem, and tangent line image (, lines 184–197).
  - Horn-angle doubling (`main.tex` line 196): `conformalDouble_isConformalBisector`.
  - Definition 2 (`main.tex` line 198): `IsConformalBisector`, `IsConformalBisector.symm`.
  - Theorem 3 and radius/antipodal formulas (, lines 202–218).
-/

public section

namespace Papers.arxiv_2206_09499

open AffineSubspace EuclideanGeometry Set
open scoped Real InnerProductSpace EuclideanSpace

private lemma inner_rot90_self_of_norm_eq_one {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ⟪rot90 u, rot90 u⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_rot90, hu, one_pow]

private lemma coord_frame_props {V u P : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (x y : ℝ)
    (hP : P - V = x • u + y • rot90 u) :
    ⟪P - V, u⟫_ℝ = x ∧ ⟪P - V, rot90 u⟫_ℝ = y ∧ ‖P - V‖ ^ 2 = x ^ 2 + y ^ 2 := by
  have hu2 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hn2 : ⟪rot90 u, rot90 u⟫_ℝ = 1 := inner_rot90_self_of_norm_eq_one hu
  have hx : ⟪P - V, u⟫_ℝ = x := by
    rw [hP, inner_add_left, real_inner_smul_left, real_inner_smul_left, hu2, inner_rot90_self]
    ring
  have hy : ⟪P - V, rot90 u⟫_ℝ = y := by
    rw [hP, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_self_rot90, hn2]
    ring
  exact ⟨hx, hy, by rw [norm_sq_eq_inner_sq_add_inner_rot90_sq hu, hx, hy]⟩

/-! ### Schwarz Reflection Across Lines and Circles -/

section SchwarzReflection

/-- Orthogonal reflection of `P` across the affine line `affineLine V u` via Mathlib's
`EuclideanGeometry.reflection`. -/
@[expose] noncomputable def lineReflection (V u P : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let : Nonempty (affineLine V u) := ⟨⟨V, self_mem_affineLine V u⟩⟩
  EuclideanGeometry.reflection (affineLine V u) P

/-- Definitional unfolding of `lineReflection` in terms of `EuclideanGeometry.reflection`. -/
theorem lineReflection_def (V u P : EuclideanSpace ℝ (Fin 2)) :
    let : Nonempty (affineLine V u) := ⟨⟨V, self_mem_affineLine V u⟩⟩
    lineReflection V u P = EuclideanGeometry.reflection (affineLine V u) P := rfl

/-- Coordinate reflection formula for `lineReflection V u P` when `‖u‖ = 1`. -/
theorem lineReflection_eq_sub_rot90 {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (P : EuclideanSpace ℝ (Fin 2)) :
    lineReflection V u P = P - (2 * ⟪P - V, rot90 u⟫_ℝ) • rot90 u := by
  let : Nonempty (affineLine V u) := ⟨⟨V, self_mem_affineLine V u⟩⟩
  rw [lineReflection_def,
    EuclideanGeometry.reflection_apply_of_mem (affineLine V u) P (self_mem_affineLine V u),
    vsub_eq_sub, vadd_eq_add, direction_affineLine, Submodule.reflection_apply,
    Submodule.starProjection_unit_singleton ℝ hu (P - V)]
  have hdecomp := eq_inner_smul_add_rot90_of_norm_eq_one hu (P - V)
  calc
    2 • (⟪u, P - V⟫_ℝ • u) - (P - V) + V
      = 2 • (⟪P - V, u⟫_ℝ • u) - (P - V) + V := by rw [real_inner_comm u (P - V)]
    _ = 2 • (⟪P - V, u⟫_ℝ • u) - (⟪P - V, u⟫_ℝ • u + ⟪P - V, rot90 u⟫_ℝ • rot90 u) + V := by
        nth_rw 2 [hdecomp]
    _ = (P - V) + V - (2 * ⟪P - V, rot90 u⟫_ℝ) • rot90 u := by
        nth_rw 4 [hdecomp]; module
    _ = P - (2 * ⟪P - V, rot90 u⟫_ℝ) • rot90 u := by abel

private lemma inner_lineReflection_sub_rot90 {V u P : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ⟪lineReflection V u P - V, rot90 u⟫_ℝ = -⟪P - V, rot90 u⟫_ℝ := by
  rw [lineReflection_eq_sub_rot90 hu,
    show P - (2 * ⟪P - V, rot90 u⟫_ℝ) • rot90 u - V =
      (P - V) - (2 * ⟪P - V, rot90 u⟫_ℝ) • rot90 u by abel,
    inner_sub_left, real_inner_smul_left, inner_rot90_self_of_norm_eq_one hu]; ring

/-- Reflection across `affineLine V u` is involutive when `‖u‖ = 1`. -/
theorem lineReflection_involutive {V u : EuclideanSpace ℝ (Fin 2)} (_hu : ‖u‖ = 1) :
    Function.Involutive (lineReflection V u) := fun P ↦ by
  let : Nonempty (affineLine V u) := ⟨⟨V, self_mem_affineLine V u⟩⟩
  simp only [lineReflection_def]
  exact EuclideanGeometry.reflection_involutive (affineLine V u) P

/-- Points on `affineLine V u` are fixed by `lineReflection V u` when `‖u‖ = 1`. -/
theorem lineReflection_of_mem_affineLine {V u P : EuclideanSpace ℝ (Fin 2)} (_hu : ‖u‖ = 1)
    (hP : P ∈ affineLine V u) : lineReflection V u P = P := by
  let : Nonempty (affineLine V u) := ⟨⟨V, self_mem_affineLine V u⟩⟩
  rw [lineReflection_def]
  exact (EuclideanGeometry.reflection_eq_self_iff (s := affineLine V u) P).mpr hP

/-- Reflection across `affineLine V u` is a Euclidean isometry when `‖u‖ = 1`. -/
theorem dist_lineReflection {V u : EuclideanSpace ℝ (Fin 2)} (_hu : ‖u‖ = 1)
    (P Q : EuclideanSpace ℝ (Fin 2)) :
    dist (lineReflection V u P) (lineReflection V u Q) = dist P Q := by
  let : Nonempty (affineLine V u) := ⟨⟨V, self_mem_affineLine V u⟩⟩
  simp only [lineReflection_def]
  exact (EuclideanGeometry.reflection (affineLine V u)).dist_map P Q

/-- Schwarz reflection across the generalized circle `genCircle V u κ`: orthogonal line
reflection across `affineLine V u` when `κ = 0`, and circle inversion across the sphere of
center `V + κ⁻¹ • rot90 u` and radius `|κ|⁻¹` when `κ ≠ 0`. -/
@[expose] noncomputable def genCircleReflection (V u : EuclideanSpace ℝ (Fin 2)) (κ : ℝ)
    (P : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if κ = 0 then lineReflection V u P
  else EuclideanGeometry.inversion (V + κ⁻¹ • rot90 u) |κ|⁻¹ P

/-- Definitional unfolding of `genCircleReflection`. -/
theorem genCircleReflection_def (V u : EuclideanSpace ℝ (Fin 2)) (κ : ℝ)
    (P : EuclideanSpace ℝ (Fin 2)) :
    genCircleReflection V u κ P = if κ = 0 then lineReflection V u P
      else EuclideanGeometry.inversion (V + κ⁻¹ • rot90 u) |κ|⁻¹ P := rfl

/-- At `κ = 0`, `genCircleReflection V u 0` reduces to `lineReflection V u`. -/
@[simp] theorem genCircleReflection_zero (V u P : EuclideanSpace ℝ (Fin 2)) :
    genCircleReflection V u 0 P = lineReflection V u P :=
  ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

/-- For `κ ≠ 0`, `genCircleReflection V u κ` reduces to `EuclideanGeometry.inversion`. -/
theorem genCircleReflection_of_ne_zero (V u : EuclideanSpace ℝ (Fin 2)) {κ : ℝ} (hκ : κ ≠ 0)
    (P : EuclideanSpace ℝ (Fin 2)) :
    genCircleReflection V u κ P = EuclideanGeometry.inversion (V + κ⁻¹ • rot90 u) |κ|⁻¹ P :=
  ite_eq_right_iff.mpr fun h ↦ (hκ h).elim

/-- Schwarz reflection across any generalized circle `genCircle V u κ` is involutive
when `‖u‖ = 1`. -/
theorem genCircleReflection_involutive {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (κ : ℝ) :
    Function.Involutive (genCircleReflection V u κ) := by
  by_cases hκ : κ = 0
  · subst hκ; exact fun P ↦ by simpa using lineReflection_involutive hu P
  · intro P; simp only [genCircleReflection_of_ne_zero V u hκ]
    exact EuclideanGeometry.inversion_involutive _ (inv_ne_zero (abs_ne_zero.mpr hκ)) P

/-- Schwarz reflection across `genCircle V u κ` fixes every point on `genCircle V u κ`
when `‖u‖ = 1`. -/
theorem genCircleReflection_of_mem_genCircle {V u P : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {κ : ℝ} (hP : P ∈ genCircle V u κ) : genCircleReflection V u κ P = P := by
  by_cases hκ : κ = 0
  · subst hκ; rw [genCircleReflection_zero]
    rw [genCircle_zero_eq_affineLine hu, SetLike.mem_coe] at hP
    exact lineReflection_of_mem_affineLine hu hP
  · rw [genCircleReflection_of_ne_zero V u hκ]
    rw [genCircle_ne_zero_eq_sphere hu hκ, EuclideanGeometry.Sphere.mem_coe] at hP
    exact EuclideanGeometry.inversion_of_mem_sphere hP

/-- For `κ ≠ 0` and `P` distinct from the circle center `V + κ⁻¹ • rot90 u`, Schwarz reflection
across `genCircle V u κ` exchanges the interior and exterior of the circle. -/
theorem genCircleReflection_inside_outside {V u P : EuclideanSpace ℝ (Fin 2)}
    {κ : ℝ} (hκ : κ ≠ 0) (hP : P ≠ V + κ⁻¹ • rot90 u) :
    (dist (genCircleReflection V u κ P) (V + κ⁻¹ • rot90 u) < |κ|⁻¹ ↔
      |κ|⁻¹ < dist P (V + κ⁻¹ • rot90 u)) ∧
    (|κ|⁻¹ < dist (genCircleReflection V u κ P) (V + κ⁻¹ • rot90 u) ↔
      dist P (V + κ⁻¹ • rot90 u) < |κ|⁻¹) := by
  have hr : 0 < |κ|⁻¹ := inv_pos.mpr (abs_pos.mpr hκ)
  rw [genCircleReflection_of_ne_zero V u hκ]
  exact ⟨TauCeti.dist_inversion_center_lt_iff hr hP, TauCeti.lt_dist_inversion_center_iff hr hP⟩

/-! ### Inversion of a Tangent Line into a Diameter Circle (, Figure 5(b)) -/

private lemma inner_sub_center_sub_vertex {V u P : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (R : ℝ) :
    ⟪P - (V + R • rot90 u), P - V⟫_ℝ = ‖P - (V + (R / 2) • rot90 u)‖ ^ 2 - (R / 2) ^ 2 := by
  rw [show P - (V + R • rot90 u) = (P - (V + (R / 2) • rot90 u)) - (R / 2) • rot90 u by module,
    show P - V = (P - (V + (R / 2) • rot90 u)) + (R / 2) • rot90 u by module,
    inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
    real_inner_comm (P - (V + (R / 2) • rot90 u)) ((R / 2) • rot90 u),
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    inner_rot90_self_of_norm_eq_one hu]; ring

/-- **Thales right-angle property (`main.tex` lines 196–197, Figure 5(b))**: inverting a point
`A ∈ affineLine V u` across the tangent circle of center `O = V + R • rot90 u` and radius
`R > 0` yields `A'` such that `∠OA'V = 90°` (`⟪A' - O, A' - V⟫_ℝ = 0`) and `A'` lies on the
circle with diameter `OV` (center `V + (R / 2) • rot90 u` and radius `R / 2`). -/
theorem inversion_tangentLine_rightAngle {V u A : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {R : ℝ} (hR : 0 < R) (hA : A ∈ affineLine V u) :
    let O := V + R • rot90 u
    let A' := EuclideanGeometry.inversion O R A
    ⟪A' - O, A' - V⟫_ℝ = 0 ∧ A' ∈ Sphere.mk (V + (R / 2) • rot90 u) (R / 2) := by
  intro O A'
  set n := rot90 u
  obtain ⟨t, rfl⟩ := mem_affineLine_iff_exists_smul.mp hA
  have hAO : (V + t • u) - O = t • u + (-R) • n := by simp only [O, n]; module
  have hdist_sq : dist (V + t • u) O ^ 2 = t ^ 2 + R ^ 2 := by
    rw [dist_eq_norm, (coord_frame_props (V := O) hu t (-R) hAO).2.2]; ring
  have hden_ne : t ^ 2 + R ^ 2 ≠ 0 := by positivity
  set α : ℝ := R ^ 2 / (t ^ 2 + R ^ 2)
  have hA'O : A' - O = α • (t • u + (-R) • n) := by
    simp only [A', EuclideanGeometry.inversion, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
      div_pow, hdist_sq, α, hAO]
  have hA'V : A' - V = (α * t) • u + (R * (1 - α)) • n := by
    rw [show A' - V = (A' - O) - (V - O) by abel, hA'O]; simp only [O, n]; module
  have hα_rel : R ^ 2 * (1 - α) = α * t ^ 2 := by simp only [α]; field_simp [hden_ne]; ring
  have horth : ⟪A' - O, A' - V⟫_ℝ = 0 := by
    have hmul : α * (R ^ 2 * (1 - α)) = α * (α * t ^ 2) := congrArg (α * ·) hα_rel
    rw [hA'O, hA'V, real_inner_smul_left, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, one_pow, inner_rot90_self_of_norm_eq_one hu,
      inner_self_rot90, inner_rot90_self]; linarith
  refine ⟨horth, ?_⟩
  rw [EuclideanGeometry.mem_sphere, dist_eq_norm]
  change ‖A' - (V + (R / 2) • n)‖ = R / 2
  have hmid := inner_sub_center_sub_vertex (V := V) (P := A') hu R
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by linarith)

/-- **Image of a tangent line under circle inversion (`main.tex` lines 196–197, Figure 5(b))**:
inversion across the circle of center `O = V + R • rot90 u` and radius `R > 0` maps
`affineLine V u` onto the circle with diameter `OV` punctured at `O`. -/
theorem image_affineLine_inversion_eq {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {R : ℝ} (hR : 0 < R) :
    EuclideanGeometry.inversion (V + R • rot90 u) R ''
        (affineLine V u : Set (EuclideanSpace ℝ (Fin 2))) =
      (Sphere.mk (V + (R / 2) • rot90 u) (R / 2) : Set (EuclideanSpace ℝ (Fin 2))) \
        {V + R • rot90 u} := by
  set O := V + R • rot90 u
  set n := rot90 u
  have hn : ⟪n, n⟫_ℝ = 1 := inner_rot90_self_of_norm_eq_one hu
  ext P
  simp only [mem_image, SetLike.mem_coe, mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨EuclideanGeometry.mem_sphere.mp (inversion_tangentLine_rightAngle hu hR hA).2, ?_⟩
    rw [EuclideanGeometry.inversion_eq_center hR.ne']
    intro hAO
    have hperp := (mem_affineLine_iff_inner_rot90 hu).mp hA
    rw [hAO, show O - V = R • n by simp [O, n], real_inner_smul_left, hn, mul_one] at hperp
    exact hR.ne' hperp
  · rintro ⟨hP_sph, hPO⟩
    refine ⟨EuclideanGeometry.inversion O R P, ?_,
      EuclideanGeometry.inversion_involutive O hR.ne' P⟩
    rw [mem_affineLine_iff_inner_rot90 hu]
    have hdist_M : ‖P - (V + (R / 2) • n)‖ ^ 2 = (R / 2) ^ 2 := by
      rw [← dist_eq_norm]; exact congrArg (· ^ 2) hP_sph
    have horth : ⟪P - O, P - V⟫_ℝ = 0 := by
      rw [show O = V + R • n from rfl, inner_sub_center_sub_vertex hu R, hdist_M, sub_self]
    have hdist_ne : dist P O ≠ 0 := dist_ne_zero.mpr hPO
    have hPO_inner : ⟪P - O, n⟫_ℝ = -(dist P O ^ 2 / R) := by
      rw [show P - V = (P - O) + R • n by simp only [O, n]; abel, inner_add_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, ← dist_eq_norm] at horth
      generalize dist P O = d at horth ⊢; field_simp [hR.ne']; linarith
    have hinv_sub : EuclideanGeometry.inversion O R P - V =
        ((R / dist P O) ^ 2) • (P - O) + R • n := by
      simp only [EuclideanGeometry.inversion, vsub_eq_sub, vadd_eq_add, O, n]; module
    rw [hinv_sub, inner_add_left, real_inner_smul_left, hPO_inner, real_inner_smul_left, hn]
    generalize dist P O = d at hdist_ne ⊢; field_simp [hR.ne', hdist_ne]; ring

/-- **Apollonius's general circle/line inversion identity (`main.tex` line 185)**: in any real
inner product space `E`, circle inversion across the sphere centered at `O` of nonzero radius `R`
exchanges the quadratic locus `a * ‖P - O‖ ^ 2 + ⟪P - O, v⟫_ℝ + c = 0` and
`c * ‖P' - O‖ ^ 2 + R ^ 2 * ⟪P' - O, v⟫_ℝ + a * R ^ 4 = 0` for all `P ≠ O`. -/
theorem inversion_maps_quadLocus_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (O : E) {R : ℝ} (hR : R ≠ 0) (a c : ℝ) (v : E) {P : E} (hP : P ≠ O) :
    a * ‖P - O‖ ^ 2 + ⟪P - O, v⟫_ℝ + c = 0 ↔
      c * ‖EuclideanGeometry.inversion O R P - O‖ ^ 2 +
        R ^ 2 * ⟪EuclideanGeometry.inversion O R P - O, v⟫_ℝ + a * R ^ 4 = 0 := by
  set d_sq : ℝ := ‖P - O‖ ^ 2
  have hd_sq_ne : d_sq ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hP))
  set α : ℝ := R ^ 2 / d_sq
  have hinv_sub : EuclideanGeometry.inversion O R P - O = α • (P - O) := by
    simp only [EuclideanGeometry.inversion, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
      div_pow, dist_eq_norm, α, d_sq]
  have hnorm_sq : ‖EuclideanGeometry.inversion O R P - O‖ ^ 2 = R ^ 4 / d_sq := by
    rw [hinv_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    change α ^ 2 * d_sq = R ^ 4 / d_sq
    dsimp only [α]; field_simp [hd_sq_ne]
  have hinner : ⟪EuclideanGeometry.inversion O R P - O, v⟫_ℝ =
      (R ^ 2 / d_sq) * ⟪P - O, v⟫_ℝ := by
    rw [hinv_sub, real_inner_smul_left]
  rw [hnorm_sq, hinner]
  have hfactor : c * (R ^ 4 / d_sq) + R ^ 2 * ((R ^ 2 / d_sq) * ⟪P - O, v⟫_ℝ) + a * R ^ 4 =
      (R ^ 4 / d_sq) * (a * d_sq + ⟪P - O, v⟫_ℝ + c) := by
    field_simp [hd_sq_ne]; ring
  rw [hfactor, mul_eq_zero]
  have hscale_ne : R ^ 4 / d_sq ≠ 0 := div_ne_zero (pow_ne_zero 4 hR) hd_sq_ne
  exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hscale_ne⟩

/-- **Apollonius's circle-to-circle inversion theorem (`main.tex` line 185)**: circle inversion
across `Sphere.mk O R` (`R ≠ 0`) maps any circle `Sphere.mk C r` (`0 < r`) not passing through `O`
(`dist C O ≠ r`) onto the circle `Sphere.mk C' r'` with center `C' = O + (R ^ 2 / k) • (C - O)`
and radius `r' = R ^ 2 * r / |k| > 0`, where `k = ‖C - O‖ ^ 2 - r ^ 2 ≠ 0`. -/
theorem inversion_maps_sphere_not_through_center (O C : EuclideanSpace ℝ (Fin 2))
    {R r : ℝ} (hR : R ≠ 0) (hr : 0 < r) (hOC : dist C O ≠ r) :
    let k : ℝ := ‖C - O‖ ^ 2 - r ^ 2
    let C' : EuclideanSpace ℝ (Fin 2) := O + (R ^ 2 / k) • (C - O)
    let r' : ℝ := R ^ 2 * r / |k|
    0 < r' ∧
      ∀ P, P ≠ O →
        (P ∈ Sphere.mk C r ↔ EuclideanGeometry.inversion O R P ∈ Sphere.mk C' r') := by
  intro k C' r'
  have hk : k ≠ 0 := fun hk0 ↦ hOC <| by
    have hsq : ‖C - O‖ ^ 2 = r ^ 2 := sub_eq_zero.mp hk0
    rw [dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) hr.le).mp hsq
  have hr' : 0 < r' := div_pos (mul_pos (sq_pos_of_ne_zero hR) hr) (abs_pos.mpr hk)
  refine ⟨hr', fun P hP ↦ ?_⟩
  set P' := EuclideanGeometry.inversion O R P
  have hP_iff : P ∈ Sphere.mk C r ↔
      1 * ‖P - O‖ ^ 2 + ⟪P - O, (-2 : ℝ) • (C - O)⟫_ℝ + k = 0 := by
    rw [EuclideanGeometry.mem_sphere, dist_eq_norm,
      (sq_eq_sq₀ (norm_nonneg _) hr.le).symm,
      show P - C = (P - O) - (C - O) by abel, norm_sub_sq_real, real_inner_smul_right]
    dsimp only [k]
    constructor <;> intro h <;> linarith
  have hP'_iff : P' ∈ Sphere.mk C' r' ↔
      k * ‖P' - O‖ ^ 2 + R ^ 2 * ⟪P' - O, (-2 : ℝ) • (C - O)⟫_ℝ + 1 * R ^ 4 = 0 := by
    rw [EuclideanGeometry.mem_sphere, dist_eq_norm,
      (sq_eq_sq₀ (norm_nonneg _) hr'.le).symm,
      show P' - C' = (P' - O) - (C' - O) by abel, norm_sub_sq_real, real_inner_smul_right]
    have hC'_sub : C' - O = (R ^ 2 / k) • (C - O) := by simp only [C']; abel
    have hC'_norm : ‖C' - O‖ ^ 2 - r' ^ 2 = R ^ 4 / k := by
      rw [hC'_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp only [r']
      rw [div_pow, div_pow, sq_abs]
      have hcalc : (R ^ 2) ^ 2 / k ^ 2 * ‖C - O‖ ^ 2 - (R ^ 2 * r) ^ 2 / k ^ 2 =
          R ^ 4 * (‖C - O‖ ^ 2 - r ^ 2) / k ^ 2 := by ring
      rw [hcalc, show ‖C - O‖ ^ 2 - r ^ 2 = k from rfl]
      field_simp [hk]
    have hC'_inner : ⟪P' - O, C' - O⟫_ℝ = (R ^ 2 / k) * ⟪P' - O, C - O⟫_ℝ := by
      rw [hC'_sub, real_inner_smul_right]
    rw [hC'_inner]
    have hscale : k * (‖P' - O‖ ^ 2 - 2 * ((R ^ 2 / k) * ⟪P' - O, C - O⟫_ℝ) +
        (‖C' - O‖ ^ 2 - r' ^ 2)) =
        k * ‖P' - O‖ ^ 2 + R ^ 2 * (-2 * ⟪P' - O, C - O⟫_ℝ) + 1 * R ^ 4 := by
      rw [hC'_norm]; field_simp [hk]; ring
    constructor
    · intro h
      have h0 : ‖P' - O‖ ^ 2 - 2 * ((R ^ 2 / k) * ⟪P' - O, C - O⟫_ℝ) +
          (‖C' - O‖ ^ 2 - r' ^ 2) = 0 := by linarith
      rw [← hscale, h0, mul_zero]
    · intro h
      rw [← hscale, mul_eq_zero] at h
      linarith [h.resolve_left hk]
  rw [hP_iff, hP'_iff]
  exact inversion_maps_quadLocus_iff O hR 1 k ((-2 : ℝ) • (C - O)) hP

/-- **Apollonius's theorem: line through inversion center (`main.tex` line 185)**: circle inversion
across `Sphere.mk O R` (`R ≠ 0`) fixes setwise any affine line `affineLine P₀ w` (`‖w‖ = 1`)
passing through `O`, away from `O`. -/
theorem inversion_maps_affineLine_through_center (O P₀ w : EuclideanSpace ℝ (Fin 2))
    (hw : ‖w‖ = 1) {R : ℝ} (hR : R ≠ 0) (hO : O ∈ affineLine P₀ w) :
    ∀ P, P ≠ O → (P ∈ affineLine P₀ w ↔ EuclideanGeometry.inversion O R P ∈ affineLine P₀ w) := by
  intro P hP
  have hO_inner : ⟪O - P₀, rot90 w⟫_ℝ = 0 := (mem_affineLine_iff_inner_rot90 hw).mp hO
  have hinner_eq : ∀ Q, ⟪Q - P₀, rot90 w⟫_ℝ = ⟪Q - O, rot90 w⟫_ℝ := fun Q ↦ by
    rw [show Q - P₀ = (Q - O) + (O - P₀) by abel, inner_add_left, hO_inner, add_zero]
  rw [mem_affineLine_iff_inner_rot90 hw, mem_affineLine_iff_inner_rot90 hw,
    hinner_eq P, hinner_eq (EuclideanGeometry.inversion O R P)]
  have hP'_sub : EuclideanGeometry.inversion O R P - O =
      (R / dist P O) ^ 2 • (P - O) := by
    simp only [EuclideanGeometry.inversion, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]
  rw [hP'_sub, real_inner_smul_left, mul_eq_zero]
  have hscale_ne : (R / dist P O) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (div_ne_zero hR (dist_ne_zero.mpr hP))
  exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hscale_ne⟩

/-- **Apollonius's theorem: line not through inversion center (`main.tex` line 185)**: circle
inversion across `Sphere.mk O R` (`R ≠ 0`) maps any affine line `affineLine P₀ w` (`‖w‖ = 1`) not
passing through `O` onto the circle `Sphere.mk C' r'` passing through `O`, with
`d = ⟪P₀ - O, rot90 w⟫_ℝ ≠ 0`, `C' = O + (R ^ 2 / (2 * d)) • rot90 w`, and
`r' = R ^ 2 / (2 * |d|) > 0`. -/
theorem inversion_maps_affineLine_not_through_center (O P₀ w : EuclideanSpace ℝ (Fin 2))
    (hw : ‖w‖ = 1) {R : ℝ} (hR : R ≠ 0) (hO : O ∉ affineLine P₀ w) :
    let d : ℝ := ⟪P₀ - O, rot90 w⟫_ℝ
    let C' : EuclideanSpace ℝ (Fin 2) := O + (R ^ 2 / (2 * d)) • rot90 w
    let r' : ℝ := R ^ 2 / (2 * |d|)
    d ≠ 0 ∧ 0 < r' ∧ O ∈ Sphere.mk C' r' ∧
      ∀ P, P ≠ O → (P ∈ affineLine P₀ w ↔ EuclideanGeometry.inversion O R P ∈ Sphere.mk C' r') := by
  intro d C' r'
  have hd : d ≠ 0 := fun hd0 ↦ hO <| (mem_affineLine_iff_inner_rot90 hw).mpr <| by
    rw [show O - P₀ = -(P₀ - O) by abel, inner_neg_left, neg_eq_zero]
    exact hd0
  have hr' : 0 < r' := div_pos (sq_pos_of_ne_zero hR) (mul_pos zero_lt_two (abs_pos.mpr hd))
  have hn1 : ‖rot90 w‖ = 1 := by rw [norm_rot90, hw]
  have hn2 : ⟪rot90 w, rot90 w⟫_ℝ = 1 := inner_rot90_self_of_norm_eq_one hw
  have hO_mem : O ∈ Sphere.mk C' r' := by
    rw [EuclideanGeometry.mem_sphere, dist_eq_norm,
      show O - C' = (-(R ^ 2 / (2 * d))) • rot90 w by simp only [C']; module,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_pow, sq_abs, abs_mul,
      abs_of_pos zero_lt_two, hn1, mul_one]
  refine ⟨hd, hr', hO_mem, fun P hP ↦ ?_⟩
  set P' := EuclideanGeometry.inversion O R P
  have hP_iff : P ∈ affineLine P₀ w ↔
      0 * ‖P - O‖ ^ 2 + ⟪P - O, d⁻¹ • rot90 w⟫_ℝ + (-1 : ℝ) = 0 := by
    rw [mem_affineLine_iff_inner_rot90 hw,
      show P - P₀ = (P - O) - (P₀ - O) by abel, inner_sub_left, real_inner_smul_right]
    change ⟪P - O, rot90 w⟫_ℝ - d = 0 ↔
      0 * ‖P - O‖ ^ 2 + d⁻¹ * ⟪P - O, rot90 w⟫_ℝ + -1 = 0
    constructor
    · intro h
      have h' : ⟪P - O, rot90 w⟫_ℝ = d := sub_eq_zero.mp h
      rw [h', zero_mul, zero_add, inv_mul_cancel₀ hd, add_neg_cancel]
    · intro h
      have h' : d⁻¹ * ⟪P - O, rot90 w⟫_ℝ = 1 := by linarith
      have hmul := congrArg (d * ·) h'
      rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul, mul_one] at hmul
      linarith
  have hP'_iff : P' ∈ Sphere.mk C' r' ↔
      (-1 : ℝ) * ‖P' - O‖ ^ 2 + R ^ 2 * ⟪P' - O, d⁻¹ • rot90 w⟫_ℝ + 0 * R ^ 4 = 0 := by
    rw [EuclideanGeometry.mem_sphere, dist_eq_norm,
      (sq_eq_sq₀ (norm_nonneg _) hr'.le).symm,
      show P' - C' = (P' - O) - (C' - O) by abel, norm_sub_sq_real,
      show C' - O = (R ^ 2 / (2 * d)) • rot90 w by simp only [C']; abel,
      real_inner_smul_right, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hn1, mul_one,
      sq_abs]
    have hrad : (R ^ 2 / (2 * d)) ^ 2 - r' ^ 2 = 0 := by
      simp only [r', div_pow, mul_pow, sq_abs]; ring
    have hsub_eq : ‖P' - O‖ ^ 2 - 2 * ((R ^ 2 / (2 * d)) * ⟪P' - O, rot90 w⟫_ℝ) +
        (R ^ 2 / (2 * d)) ^ 2 - r' ^ 2 =
        ‖P' - O‖ ^ 2 - R ^ 2 * (d⁻¹ * ⟪P' - O, rot90 w⟫_ℝ) := by
      have hrad' : (R ^ 2 / (2 * d)) ^ 2 = r' ^ 2 := sub_eq_zero.mp hrad
      rw [hrad', show R ^ 2 / (2 * d) = R ^ 2 * d⁻¹ / 2 by field_simp [hd]]
      ring
    constructor
    · intro h
      have h0 : ‖P' - O‖ ^ 2 - 2 * ((R ^ 2 / (2 * d)) * ⟪P' - O, rot90 w⟫_ℝ) +
          (R ^ 2 / (2 * d)) ^ 2 - r' ^ 2 = 0 := by linarith
      rw [hsub_eq] at h0
      linarith
    · intro h
      have h0 : ‖P' - O‖ ^ 2 - R ^ 2 * (d⁻¹ * ⟪P' - O, rot90 w⟫_ℝ) = 0 := by linarith
      rw [← hsub_eq] at h0
      linarith
  rw [hP_iff, hP'_iff]
  exact inversion_maps_quadLocus_iff O hR 0 (-1) (d⁻¹ • rot90 w) hP

/-- **Apollonius's theorem: circle through inversion center (`main.tex` line 185)**: circle
inversion across `Sphere.mk O R` (`R ≠ 0`) maps any circle `Sphere.mk C r` (`0 < r`) passing
through `O` (`dist C O = r`) onto the affine line `affineLine P₀ u` not passing through `O`, where
`u = r⁻¹ • rot90 (C - O)` (`‖u‖ = 1`) and `P₀ = O + (R ^ 2 / (2 * r ^ 2)) • (C - O)`. -/
theorem inversion_maps_sphere_through_center (O C : EuclideanSpace ℝ (Fin 2))
    {R r : ℝ} (hR : R ≠ 0) (hr : 0 < r) (hOC : dist C O = r) :
    let u : EuclideanSpace ℝ (Fin 2) := r⁻¹ • rot90 (C - O)
    let P₀ : EuclideanSpace ℝ (Fin 2) := O + (R ^ 2 / (2 * r ^ 2)) • (C - O)
    ‖u‖ = 1 ∧ O ∉ affineLine P₀ u ∧
      ∀ P, P ≠ O → (P ∈ Sphere.mk C r ↔ EuclideanGeometry.inversion O R P ∈ affineLine P₀ u) := by
  intro u P₀
  have hCO_norm : ‖C - O‖ = r := by rw [← dist_eq_norm]; exact hOC
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, norm_rot90, hCO_norm,
      inv_mul_cancel₀ hr.ne']
  have hrot_u : rot90 u = (-r⁻¹) • (C - O) := by
    simp only [u, rot90_smul, rot90_rot90, smul_neg, neg_smul]
  have hn2 : ⟪C - O, C - O⟫_ℝ = r ^ 2 := by rw [real_inner_self_eq_norm_sq, hCO_norm]
  have hO_notMem : O ∉ affineLine P₀ u := by
    rw [mem_affineLine_iff_inner_rot90 hu, hrot_u,
      show O - P₀ = (-(R ^ 2 / (2 * r ^ 2))) • (C - O) by simp only [P₀]; module,
      real_inner_smul_left, real_inner_smul_right, hn2]
    have hval : -(R ^ 2 / (2 * r ^ 2)) * (-r⁻¹ * r ^ 2) = R ^ 2 / (2 * r) := by
      field_simp [hr.ne']
    rw [hval]
    exact (div_pos (sq_pos_of_ne_zero hR) (mul_pos zero_lt_two hr)).ne'
  refine ⟨hu, hO_notMem, fun P hP ↦ ?_⟩
  set P' := EuclideanGeometry.inversion O R P
  have hP_iff : P ∈ Sphere.mk C r ↔
      1 * ‖P - O‖ ^ 2 + ⟪P - O, (-2 : ℝ) • (C - O)⟫_ℝ + 0 = 0 := by
    rw [EuclideanGeometry.mem_sphere, dist_eq_norm,
      (sq_eq_sq₀ (norm_nonneg _) hr.le).symm,
      show P - C = (P - O) - (C - O) by abel, norm_sub_sq_real, hCO_norm,
      real_inner_smul_right]
    constructor <;> intro h <;> linarith
  have hP'_iff : P' ∈ affineLine P₀ u ↔
      0 * ‖P' - O‖ ^ 2 + R ^ 2 * ⟪P' - O, (-2 : ℝ) • (C - O)⟫_ℝ + 1 * R ^ 4 = 0 := by
    rw [mem_affineLine_iff_inner_rot90 hu, hrot_u,
      show P' - P₀ = (P' - O) - (R ^ 2 / (2 * r ^ 2)) • (C - O) by simp only [P₀]; abel,
      inner_sub_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hn2]
    have hcoeff : R ^ 2 / (2 * r ^ 2) * (-r⁻¹ * r ^ 2) = -r⁻¹ * (R ^ 2 / 2) := by
      field_simp [hr.ne']
    rw [hcoeff]
    have hscale : (-r⁻¹) * ⟪P' - O, C - O⟫_ℝ - (-r⁻¹) * (R ^ 2 / 2) =
        ((2 * r)⁻¹) * (0 * ‖P' - O‖ ^ 2 + R ^ 2 * (-2 * ⟪P' - O, C - O⟫_ℝ) +
          1 * R ^ 4) / R ^ 2 := by
      field_simp [hr.ne', hR]; ring
    rw [real_inner_smul_right, hscale, div_eq_zero_iff, mul_eq_zero]
    have h1 : (2 * r)⁻¹ ≠ 0 := inv_ne_zero (mul_pos zero_lt_two hr).ne'
    have h2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
    constructor
    · intro h
      rcases h with (h0 | h0) | h0
      · exact (h1 h0).elim
      · exact h0
      · exact (h2 h0).elim
    · intro h
      exact Or.inl (Or.inr h)
  rw [hP_iff, hP'_iff]
  exact inversion_maps_quadLocus_iff O hR 1 0 ((-2 : ℝ) • (C - O)) hP

end SchwarzReflection

/-! ### General Reflection of Generalized Circles and Theorem 3 -/

/-- **Reflection law for generalized circles (`main.tex` lines 202–218)**: for `‖u‖ = 1` and
any signed curvatures `κ₀, κ : ℝ`, Schwarz reflection across `genCircle V u κ₀` maps a point
`P` (distinct from the center when `κ₀ ≠ 0`) into `genCircle V u (2 * κ₀ - κ)` if and only if
`P ∈ genCircle V u κ`. -/
theorem genCircleReflection_maps_genCircle_iff {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (κ₀ κ : ℝ) (P : EuclideanSpace ℝ (Fin 2)) (hP : κ₀ ≠ 0 → P ≠ V + κ₀⁻¹ • rot90 u) :
    genCircleReflection V u κ₀ P ∈ genCircle V u (2 * κ₀ - κ) ↔ P ∈ genCircle V u κ := by
  set n := rot90 u
  have hn : ⟪n, n⟫_ℝ = 1 := inner_rot90_self_of_norm_eq_one hu
  rw [mem_genCircle_iff, mem_genCircle_iff]
  by_cases hκ₀ : κ₀ = 0
  · subst hκ₀; rw [genCircleReflection_zero]
    have hnorm : ‖lineReflection V u P - V‖ ^ 2 = ‖P - V‖ ^ 2 := by
      have hV := lineReflection_of_mem_affineLine hu (self_mem_affineLine V u)
      have hd := dist_lineReflection (V := V) hu P V
      rw [hV, dist_eq_norm, dist_eq_norm] at hd; rw [hd]
    rw [hnorm, inner_lineReflection_sub_rot90 hu]; constructor <;> intro h <;> linarith
  · have hPO : P ≠ V + κ₀⁻¹ • n := hP hκ₀
    rw [genCircleReflection_of_ne_zero V u hκ₀]
    set O := V + κ₀⁻¹ • n; set w := P - V
    have hPwO : P - O = w - κ₀⁻¹ • n := by simp [O, w]; abel
    have hdist_sq : dist P O ^ 2 = ‖w‖ ^ 2 - 2 * κ₀⁻¹ * ⟪w, n⟫_ℝ + κ₀⁻¹ ^ 2 := by
      rw [dist_eq_norm, hPwO, norm_sub_sq_real, real_inner_smul_right,
        norm_smul, Real.norm_eq_abs, norm_rot90, hu, mul_one, sq_abs]; ring
    have hdist_pos : 0 < dist P O ^ 2 := sq_pos_of_pos (dist_pos.mpr hPO)
    set α : ℝ := κ₀⁻¹ ^ 2 / dist P O ^ 2
    have hα_pos : 0 < α := div_pos (sq_pos_of_ne_zero (inv_ne_zero hκ₀)) hdist_pos
    have hα_rel : α * (‖w‖ ^ 2 - 2 * κ₀⁻¹ * ⟪w, n⟫_ℝ) = κ₀⁻¹ ^ 2 * (1 - α) := by
      have h1 : α * dist P O ^ 2 = κ₀⁻¹ ^ 2 := div_mul_cancel₀ _ hdist_pos.ne'
      rw [hdist_sq] at h1; linarith
    have hP'V : EuclideanGeometry.inversion O |κ₀|⁻¹ P - V =
        α • w + (κ₀⁻¹ * (1 - α)) • n := by
      have hsq_abs : (|κ₀|⁻¹ / dist P O) ^ 2 = α := by rw [div_pow, inv_pow, sq_abs, ← inv_pow]
      calc
        EuclideanGeometry.inversion O |κ₀|⁻¹ P - V
          = ((|κ₀|⁻¹ / dist P O) ^ 2) • (P - O) + (O - V) := by
              simp only [EuclideanGeometry.inversion, vsub_eq_sub, vadd_eq_add]; module
        _ = α • w + (κ₀⁻¹ * (1 - α)) • n := by
              rw [hsq_abs, hPwO, show O - V = κ₀⁻¹ • n by simp [O]]; module
    have hinner' : ⟪EuclideanGeometry.inversion O |κ₀|⁻¹ P - V, n⟫_ℝ =
        α * ⟪w, n⟫_ℝ + κ₀⁻¹ * (1 - α) := by
      rw [hP'V, inner_add_left, real_inner_smul_left, real_inner_smul_left, hn, mul_one]
    have hnorm' : ‖EuclideanGeometry.inversion O |κ₀|⁻¹ P - V‖ ^ 2 = α * ‖w‖ ^ 2 := by
      rw [hP'V, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        norm_smul, Real.norm_eq_abs, norm_rot90, hu, mul_one, sq_abs]
      have h1 : α ^ 2 * ‖w‖ ^ 2 + 2 * (α * (κ₀⁻¹ * (1 - α) * ⟪w, n⟫_ℝ)) +
          (κ₀⁻¹ * (1 - α)) ^ 2 =
          α * ‖w‖ ^ 2 - (1 - α) * (α * (‖w‖ ^ 2 - 2 * κ₀⁻¹ * ⟪w, n⟫_ℝ) - κ₀⁻¹ ^ 2 * (1 - α)) := by
        ring
      rw [h1, hα_rel, sub_self, mul_zero, sub_zero]
    have hkey : (2 * κ₀ - κ) * ‖EuclideanGeometry.inversion O |κ₀|⁻¹ P - V‖ ^ 2 -
        2 * ⟪EuclideanGeometry.inversion O |κ₀|⁻¹ P - V, n⟫_ℝ =
        -(α * (κ * ‖w‖ ^ 2 - 2 * ⟪w, n⟫_ℝ)) := by
      rw [hnorm', hinner']
      have h1 : 2 * κ₀ * (α * (‖w‖ ^ 2 - 2 * κ₀⁻¹ * ⟪w, n⟫_ℝ) - κ₀⁻¹ ^ 2 * (1 - α)) = 0 := by
        rw [hα_rel, sub_self, mul_zero]
      have h2 : (κ₀ * κ₀⁻¹ - 1) * (4 * α * ⟪w, n⟫_ℝ + 2 * κ₀⁻¹ * (1 - α)) = 0 := by
        rw [mul_inv_cancel₀ hκ₀, sub_self, zero_mul]
      linear_combination h1 + h2
    rw [hkey, neg_eq_zero, mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left hα_pos.ne', fun h ↦ Or.inr h⟩

/-- **Definition 2 (`main.tex` line 198)**: a generalized circle of signed curvature `κ'` at
`(V, u)` is a conformal bisector of the horn angle formed by `genCircle V u κ₁` and
`genCircle V u κ₂` if Schwarz reflection across `genCircle V u κ'` maps `genCircle V u κ₁`
into `genCircle V u κ₂` (away from the reflection center when `κ' ≠ 0`). -/
@[expose] def IsConformalBisector (V u : EuclideanSpace ℝ (Fin 2)) (κ₁ κ₂ κ' : ℝ) : Prop :=
  ∀ P, (κ' ≠ 0 → P ≠ V + κ'⁻¹ • rot90 u) →
    (P ∈ genCircle V u κ₁ ↔ genCircleReflection V u κ' P ∈ genCircle V u κ₂)

/-- Definitional unfolding of `IsConformalBisector`. -/
theorem isConformalBisector_def (V u : EuclideanSpace ℝ (Fin 2)) (κ₁ κ₂ κ' : ℝ) :
    IsConformalBisector V u κ₁ κ₂ κ' =
      (∀ P, (κ' ≠ 0 → P ≠ V + κ'⁻¹ • rot90 u) →
        (P ∈ genCircle V u κ₁ ↔ genCircleReflection V u κ' P ∈ genCircle V u κ₂)) := rfl

/-- Characterization of `IsConformalBisector`. -/
@[simp, grind =] theorem isConformalBisector_iff {V u : EuclideanSpace ℝ (Fin 2)}
    {κ₁ κ₂ κ' : ℝ} :
    IsConformalBisector V u κ₁ κ₂ κ' ↔
      ∀ P, (κ' ≠ 0 → P ≠ V + κ'⁻¹ • rot90 u) →
        (P ∈ genCircle V u κ₁ ↔ genCircleReflection V u κ' P ∈ genCircle V u κ₂) := Iff.rfl

private lemma genCircleReflection_ne_center_iff {V u P : EuclideanSpace ℝ (Fin 2)} {κ' : ℝ}
    (hκ' : κ' ≠ 0) :
    genCircleReflection V u κ' P ≠ V + κ'⁻¹ • rot90 u ↔ P ≠ V + κ'⁻¹ • rot90 u := by
  rw [genCircleReflection_of_ne_zero V u hκ', ne_eq, ne_eq,
    EuclideanGeometry.inversion_eq_center (inv_ne_zero (abs_ne_zero.mpr hκ'))]

/-- Symmetry of `IsConformalBisector` in the two sides of the horn angle, proved directly from
the involutivity of Schwarz reflection. -/
theorem IsConformalBisector.symm {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {κ₁ κ₂ κ' : ℝ} (h : IsConformalBisector V u κ₁ κ₂ κ') :
    IsConformalBisector V u κ₂ κ₁ κ' := by
  intro P hP
  have hQ : κ' ≠ 0 → genCircleReflection V u κ' P ≠ V + κ'⁻¹ • rot90 u :=
    fun hκ' ↦ (genCircleReflection_ne_center_iff hκ').mpr (hP hκ')
  have hiff := h (genCircleReflection V u κ' P) hQ
  rw [genCircleReflection_involutive hu κ' P] at hiff
  exact hiff.symm

/-- `IsConformalBisector` is symmetric in the curvatures `κ₁` and `κ₂` of the two sides. -/
theorem isConformalBisector_symm_iff {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {κ₁ κ₂ κ' : ℝ} :
    IsConformalBisector V u κ₁ κ₂ κ' ↔ IsConformalBisector V u κ₂ κ₁ κ' :=
  ⟨fun h ↦ h.symm hu, fun h ↦ h.symm hu⟩

private noncomputable def genCircleRatParam (V u : EuclideanSpace ℝ (Fin 2)) (κ t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  V + (2 * t / (1 + κ ^ 2 * t ^ 2)) • u + (2 * κ * t ^ 2 / (1 + κ ^ 2 * t ^ 2)) • rot90 u

private lemma genCircleRatParam_props {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (κ t : ℝ) :
    let d := 1 + κ ^ 2 * t ^ 2
    ⟪genCircleRatParam V u κ t - V, u⟫_ℝ = 2 * t / d ∧
      ⟪genCircleRatParam V u κ t - V, rot90 u⟫_ℝ = 2 * κ * t ^ 2 / d ∧
      ‖genCircleRatParam V u κ t - V‖ ^ 2 = 4 * t ^ 2 / d ∧
      genCircleRatParam V u κ t ∈ genCircle V u κ := by
  intro d; have hd : d ≠ 0 := by positivity
  obtain ⟨hPu, hPn, hnorm_raw⟩ :=
    coord_frame_props (P := genCircleRatParam V u κ t) hu (2 * t / d) (2 * κ * t ^ 2 / d)
      (by simp only [genCircleRatParam, d]; module)
  have hnorm : ‖genCircleRatParam V u κ t - V‖ ^ 2 = 4 * t ^ 2 / d := by
    rw [hnorm_raw]; dsimp only [d] at hd ⊢; field_simp [hd]; ring
  refine ⟨hPu, hPn, hnorm, ?_⟩
  rw [mem_genCircle_iff, hnorm, hPn]; dsimp only [d] at hd ⊢; field_simp [hd]; ring

/-- **Theorem 3 (`main.tex` line 218)**: for `‖u‖ = 1` and any signed curvatures `κ₁, κ₂, κ'`,
the generalized circle of signed curvature `κ'` at `(V, u)` is a conformal bisector of the horn
angle with sides of signed curvatures `κ₁` and `κ₂` if and only if `κ' = (κ₁ + κ₂) / 2`. -/
theorem theorem3_conformalBisector_iff {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (κ₁ κ₂ κ' : ℝ) : IsConformalBisector V u κ₁ κ₂ κ' ↔ κ' = (κ₁ + κ₂) / 2 := by
  constructor
  · intro h
    set P := genCircleRatParam V u κ₁ 1
    obtain ⟨hPV_u, hPV_n, hPV_sq, hP_mem1⟩ := genCircleRatParam_props hu κ₁ 1
    set d : ℝ := 1 + κ₁ ^ 2 * 1 ^ 2
    have hd_ne : d ≠ 0 := by positivity
    have hP_ne : κ' ≠ 0 → P ≠ V + κ'⁻¹ • rot90 u := fun _ hEq ↦ by
      have hinner := congrArg (fun Q ↦ ⟪Q - V, u⟫_ℝ) hEq
      rw [hPV_u, add_sub_cancel_left, real_inner_smul_left, inner_rot90_self, mul_zero] at hinner
      exact (div_ne_zero (by norm_num) hd_ne) hinner
    have hP_refl : genCircleReflection V u κ' P ∈ genCircle V u (2 * κ' - (2 * κ' - κ₂)) := by
      rw [show 2 * κ' - (2 * κ' - κ₂) = κ₂ by ring]; exact (h P hP_ne).mp hP_mem1
    have hP_mem2 := (genCircleReflection_maps_genCircle_iff hu κ' (2 * κ' - κ₂) P hP_ne).mp hP_refl
    rw [mem_genCircle_iff, hPV_sq, hPV_n] at hP_mem2
    have hdiff : (2 * κ' - κ₂ - κ₁) * (4 * 1 ^ 2 / d) = 0 := by
      have h1 : κ₁ * (4 * 1 ^ 2 / d) - 2 * (2 * κ₁ * 1 ^ 2 / d) = 0 := by
        field_simp [hd_ne]; ring
      linarith
    have hκ := (mul_eq_zero.mp hdiff).resolve_right (div_ne_zero (by norm_num) hd_ne)
    linarith
  · intro hκ' P hP
    rw [show κ₂ = 2 * κ' - κ₁ by linarith]
    exact (genCircleReflection_maps_genCircle_iff hu κ' κ₁ P hP).symm

/-- **Line-circle conformal bisector radius (`main.tex` line 202)**: for `‖u‖ = 1` and `0 < R`,
the conformal bisector of the horn angle between `affineLine V u` (`κ₁ = 0`) and the tangent
circle of radius `R` (`κ₂ = R⁻¹`) is the tangent circle of radius `2 * R` (`κ' = (2 * R)⁻¹`). -/
theorem conformalBisector_line_circle_radius {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {R : ℝ} (hR : 0 < R) : IsConformalBisector V u 0 R⁻¹ (2 * R)⁻¹ := by
  rw [theorem3_conformalBisector_iff hu]; field_simp [hR.ne']; ring

/-- **Same-side circle-circle harmonic-mean radius (`main.tex` lines 212–217, Figure 6(a))**:
for `‖u‖ = 1` and `0 < R₁, 0 < R₂`, the conformal bisector of two circles on the same side of
`affineLine V u` has radius equal to the harmonic mean `R' = 2 * R₁ * R₂ / (R₁ + R₂)`, which
satisfies the antipodal reflection relation `(2 * R₁ - R') * (2 * R₂ - R') = R' ^ 2`. -/
theorem conformalBisector_sameSide_harmonicMean {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    let R' := 2 * R₁ * R₂ / (R₁ + R₂)
    IsConformalBisector V u R₁⁻¹ R₂⁻¹ R'⁻¹ ∧ (2 * R₁ - R') * (2 * R₂ - R') = R' ^ 2 := by
  have hsum : 0 < R₁ + R₂ := add_pos hR₁ hR₂
  refine ⟨?_, by field_simp [hsum.ne']; ring⟩
  rw [theorem3_conformalBisector_iff hu]; field_simp [hR₁.ne', hR₂.ne', hsum.ne']; ring

/-- **Antipodal inversion relation for same-side circles (`main.tex` lines 212–214)**:
for `‖u‖ = 1` and `0 < R₁, 0 < R₂`, Schwarz reflection across the harmonic-mean bisector
circle of radius `R' = 2 * R₁ * R₂ / (R₁ + R₂)` and center `O' = V + R' • rot90 u` maps the
antipodal point `E₁ = V + (2 * R₁) • rot90 u` of the first circle to the antipodal point
`E₂ = V + (2 * R₂) • rot90 u` of the second circle, and `dist O' E₁ * dist O' E₂ = R' ^ 2`. -/
theorem genCircleReflection_antipodal_sameSide {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    let R' := 2 * R₁ * R₂ / (R₁ + R₂)
    let O' := V + R' • rot90 u
    let E₁ := V + (2 * R₁) • rot90 u
    let E₂ := V + (2 * R₂) • rot90 u
    genCircleReflection V u R'⁻¹ E₁ = E₂ ∧ dist O' E₁ * dist O' E₂ = R' ^ 2 := by
  intro R' O' E₁ E₂
  set n := rot90 u
  have hn : ‖n‖ = 1 := by rw [norm_rot90, hu]
  have hsum : 0 < R₁ + R₂ := add_pos hR₁ hR₂
  have hR' : 0 < R' := div_pos (mul_pos (mul_pos zero_lt_two hR₁) hR₂) hsum
  have hd1 : 0 < 2 * R₁ - R' := by
    rw [show 2 * R₁ - R' = 2 * R₁ ^ 2 / (R₁ + R₂) by simp only [R']; field_simp [hsum.ne']; ring]
    positivity
  have hd2 : 0 < 2 * R₂ - R' := by
    rw [show 2 * R₂ - R' = 2 * R₂ ^ 2 / (R₁ + R₂) by simp only [R']; field_simp [hsum.ne']; ring]
    positivity
  have hrel := (conformalBisector_sameSide_harmonicMean (V := V) hu hR₁ hR₂).2
  have hE₁O' : E₁ - O' = (2 * R₁ - R') • n := by simp only [E₁, O', n]; module
  have hdist1 : dist O' E₁ = 2 * R₁ - R' := by
    rw [dist_comm, dist_eq_norm, hE₁O', norm_smul, Real.norm_eq_abs, abs_of_pos hd1, hn, mul_one]
  have hdist2 : dist O' E₂ = 2 * R₂ - R' := by
    rw [dist_comm, dist_eq_norm, show E₂ - O' = (2 * R₂ - R') • n by simp only [E₂, O', n]; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos hd2, hn, mul_one]
  refine ⟨?_, by rw [hdist1, hdist2, hrel]⟩
  rw [genCircleReflection_of_ne_zero V u (inv_ne_zero hR'.ne'), inv_inv, abs_inv, inv_inv,
    abs_of_pos hR']
  simp only [EuclideanGeometry.inversion, vsub_eq_sub, vadd_eq_add]
  have hinv_eq : EuclideanGeometry.inversion O' R' E₁ = (R' / dist E₁ O') ^ 2 • (E₁ - O') + O' :=
    rfl
  rw [← show EuclideanGeometry.inversion O' R' E₁ =
      (R' / dist E₁ (V + R' • rot90 u)) ^ 2 • (E₁ - (V + R' • rot90 u)) + (V +
        R' • rot90 u) from rfl,
    hinv_eq, dist_comm, hdist1, hE₁O', smul_smul]
  rw [show (R' / (2 * R₁ - R')) ^ 2 * (2 * R₁ - R') = 2 * R₂ - R' by
    field_simp [hd1.ne']; linarith [hrel]]
  simp only [O', E₂, n]; module

/-- **Opposite-side circle-circle signed curvature (`main.tex` line 217, Figure 6(b))**:
for `‖u‖ = 1` and `0 < R₁, 0 < R₂`, the conformal bisector of two circles on opposite sides of
`affineLine V u` (curvatures `R₁⁻¹` and `-R₂⁻¹`) has signed curvature `(R₁⁻¹ - R₂⁻¹) / 2`,
where `genCircle V u R₁⁻¹` and `genCircle V u (-R₂⁻¹)` are the two externally tangent spheres. -/
theorem conformalBisector_oppSide_signedCurvature {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    IsConformalBisector V u R₁⁻¹ (-R₂⁻¹) ((R₁⁻¹ - R₂⁻¹) / 2) ∧
      genCircle V u R₁⁻¹ =
        (Sphere.mk (V + R₁ • rot90 u) R₁ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      genCircle V u (-R₂⁻¹) =
        (Sphere.mk (V - R₂ • rot90 u) R₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨by rw [theorem3_conformalBisector_iff hu]; ring, ?_, ?_⟩
  · rw [genCircle_ne_zero_eq_sphere hu (inv_ne_zero hR₁.ne'), inv_inv, abs_inv, inv_inv,
      abs_of_pos hR₁]
  · rw [genCircle_ne_zero_eq_sphere hu (neg_ne_zero.mpr (inv_ne_zero hR₂.ne')), inv_neg, inv_inv,
      abs_neg, abs_inv, inv_inv, abs_of_pos hR₂, neg_smul, ← sub_eq_add_neg]

/-- **Conformal horn-angle doubling (`main.tex` line 196)**: for `‖u‖ = 1`, Schwarz reflection
across `genCircle V u κ₂` maps `genCircle V u κ₁` onto `genCircle V u (2 * κ₂ - κ₁)` (away from
the center of `genCircle V u κ₂` when `κ₂ ≠ 0`), so `genCircle V u κ₂` is a conformal bisector of
the doubled horn angle formed by `genCircle V u κ₁` and `genCircle V u (2 * κ₂ - κ₁)`. -/
theorem conformalDouble_isConformalBisector {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (κ₁ κ₂ : ℝ) :
    genCircleReflection V u κ₂ ''
        {P ∈ genCircle V u κ₁ | κ₂ ≠ 0 → P ≠ V + κ₂⁻¹ • rot90 u} =
      {Q ∈ genCircle V u (2 * κ₂ - κ₁) | κ₂ ≠ 0 → Q ≠ V + κ₂⁻¹ • rot90 u} ∧
      IsConformalBisector V u κ₁ (2 * κ₂ - κ₁) κ₂ := by
  refine ⟨?_, by rw [theorem3_conformalBisector_iff hu]; ring⟩
  ext Q
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨P, ⟨hP1, hPne⟩, rfl⟩
    refine ⟨(genCircleReflection_maps_genCircle_iff hu κ₂ κ₁ P hPne).mpr hP1, ?_⟩
    intro hκ₂
    exact (genCircleReflection_ne_center_iff hκ₂).mpr (hPne hκ₂)
  · rintro ⟨hQ2, hQne⟩
    refine ⟨genCircleReflection V u κ₂ Q, ⟨?_, ?_⟩, genCircleReflection_involutive hu κ₂ Q⟩
    · have h1 := (genCircleReflection_maps_genCircle_iff hu κ₂ (2 * κ₂ - κ₁) Q hQne).mpr hQ2
      rwa [show 2 * κ₂ - (2 * κ₂ - κ₁) = κ₁ by ring] at h1
    · intro hκ₂
      exact (genCircleReflection_ne_center_iff hκ₂).mpr (hQne hκ₂)

end Papers.arxiv_2206_09499
