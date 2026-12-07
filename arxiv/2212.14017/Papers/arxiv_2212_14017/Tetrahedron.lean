module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Q. Rieck, "Related Problems in
   Spherical and Solid Geometry", arXiv:2212.14017, https://arxiv.org/abs/2212.14017v2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14017.Propositions
public import Mathlib.Geometry.Euclidean.Simplex
public import Mathlib.Geometry.Euclidean.Triangle

/-!
# Tetrahedron Opposite Faces, Zero-Vertex Collapse Counterexamples, and Sharp Repairs

Section 4 (Corollary 6) of Michael Q. Rieck, *Related Problems in Spherical and Solid Geometry*,
`arXiv:2212.14017v2`, formalized on `Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3` and
`Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3))`:

* **Counterexample 1** (`not_affineSimplex_right_triangle_of_orthogonal_lines`): for three
  pairwise orthogonal edge lines through a vertex `P₀`, every nondegenerate tetrahedron with
  edges along those three lines has an *acute* opposite face; no right-angled opposite face can
  occur without collapsing a vertex onto `P₀`.
* **Counterexample 2** (`not_affineSimplex_equilateral_of_cos_three_fourths_half_half` and
  `not_transverseSphericalQuestion_equilateral_of_cos_three_fourths_half_half`): for the three
  linearly independent rays through the origin with mutual cosines `(3/4, 1/2, 1/2)`, no
  nondegenerate tetrahedron with edges along those lines has an equilateral opposite face, and
  correspondingly `TransverseSphericalQuestion` fails for `(π/3, π/3, π/3)`.
* **Angle-avoidance characterization**
  (`solidNonzeroTriangleQuestion_of_le_pi_div_two_of_angle_ne` and
  `transverseSphericalQuestion_of_le_pi_div_two_of_angle_ne`): when
  `∠A ∉ {α, π - α}`, `∠B ∉ {β, π - β}`, and `∠C ∉ {γ, π - γ}`, every Proposition 2 solution
  has `A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0`.
* **Restored and unrestricted Corollary 6 theorems**:
  `exists_line_inscribed_congruent_triangle` (unrestricted line-inscribed triangle congruence
  without vertex non-collapse), `exists_tetrahedron_opposite_face_congruent_of_angle_ne`
  (repaired `Affine.Simplex ℝ Euc3 3` existence under angle avoidance),
  `exists_tetrahedron_opposite_face_congruent_orthogonal_acute` (any acute target triangle on
  pairwise orthogonal edge lines), and `tetrahedron_opposite_face_equilateral_witness` (concrete
  regular-corner intended-domain witness).

## Main declarations

* `Papers.arxiv_2212_14017.not_affineSimplex_right_triangle_of_orthogonal_lines`.
* `Papers.arxiv_2212_14017.not_affineSimplex_equilateral_of_cos_three_fourths_half_half`
  and `not_transverseSphericalQuestion_equilateral_of_cos_three_fourths_half_half`.
* `Papers.arxiv_2212_14017.solidNonzeroTriangleQuestion_of_le_pi_div_two_of_angle_ne`,
  `Papers.arxiv_2212_14017.transverseSphericalQuestion_of_le_pi_div_two_of_angle_ne`.
* `Papers.arxiv_2212_14017.exists_line_inscribed_congruent_triangle`,
  `Papers.arxiv_2212_14017.exists_tetrahedron_opposite_face_congruent_of_angle_ne`,
  `Papers.arxiv_2212_14017.exists_tetrahedron_opposite_face_congruent_orthogonal_acute`,
  `Papers.arxiv_2212_14017.tetrahedron_opposite_face_equilateral_witness`.

## Source correspondence

Section 4 of `Rieck_Spherical_and_Solid_Geometry.tex` (lines 238–242, Corollary 6).

## Formalization notes

* Corollary 6 (`Rieck_Spherical_and_Solid_Geometry.tex`, lines 238–242): as stated for a genuine
  tetrahedron (`Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3`) with three prescribed edge lines
  meeting at a vertex `P₀`, the unguarded claim fails because Proposition 2 only guarantees points
  `A ∈ ℓ₁, B ∈ ℓ₂, C ∈ ℓ₃` distinct from one another, allowing a vertex to coincide with `P₀`
  (collapsing the tetrahedron). Adding the angle-avoidance guard
  `∠A ∉ {α, π - α} ∧ ∠B ∉ {β, π - β} ∧ ∠C ∉ {γ, π - γ}` prevents zero-vertex collapse and
  restores the exact `Affine.Simplex` conclusion
  (`exists_tetrahedron_opposite_face_congruent_of_angle_ne`).
-/

public section
noncomputable section

namespace Papers.arxiv_2212_14017

open scoped RealInnerProductSpace
open EuclideanGeometry Affine

local notation "Euc3" => EuclideanSpace ℝ (Fin 3)
local notation "Sphere2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### 1. Simplex Helper Lemmas -/

private lemma norm_coe_sphere2_tet (p : Sphere2) : ‖(p : Euc3)‖ = 1 :=
  mem_sphere_zero_iff_norm.1 p.2

private lemma faceOpposite_zero_points_eq (s : Simplex ℝ Euc3 3) :
    (s.faceOpposite 0).points 0 = s.points 1 ∧
      (s.faceOpposite 0).points 1 = s.points 2 ∧
      (s.faceOpposite 0).points 2 = s.points 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Simplex.faceOpposite_point_eq_point_succAbove]; rfl
  · rw [Simplex.faceOpposite_point_eq_point_succAbove]; rfl
  · rw [Simplex.faceOpposite_point_eq_point_succAbove]; rfl

private lemma vsub_ne_zero_of_simplex_points {n : ℕ} (s : Simplex ℝ Euc3 n)
    {i j : Fin (n + 1)} (hij : i ≠ j) : s.points i - s.points j ≠ 0 :=
  sub_ne_zero.2 (s.independent.injective.ne hij)

private lemma affineIndependent_four_iff {P₀ P₁ P₂ P₃ : Euc3} :
    AffineIndependent ℝ ![P₀, P₁, P₂, P₃] ↔
      LinearIndependent ℝ ![P₁ - P₀, P₂ - P₀, P₃ - P₀] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![P₀, P₁, P₂, P₃] 0]
  let e : Fin 3 ≃ {i : Fin 4 // i ≠ 0} :=
    Equiv.ofBijective (fun j : Fin 3 ↦ ⟨j.succ, Fin.succ_ne_zero j⟩)
      ⟨fun a b h ↦ Fin.succ_inj.1 (Subtype.ext_iff.1 h),
       fun ⟨i, hi⟩ ↦ ⟨i.pred hi, Subtype.ext (Fin.succ_pred i hi)⟩⟩
  refine (linearIndependent_equiv e).symm.trans ?_
  convert Iff.rfl using 2
  ext j; fin_cases j <;> rfl

private lemma triangle_angle_sum (T : Triangle ℝ Euc3) :
    ∠ (T.points 2) (T.points 0) (T.points 1) +
      ∠ (T.points 0) (T.points 1) (T.points 2) +
      ∠ (T.points 1) (T.points 2) (T.points 0) = Real.pi := by
  have h10 : T.points 1 ≠ T.points 0 := T.independent.injective.ne (by decide)
  have h := angle_add_angle_add_angle_eq_pi (T.points 2) h10
  linarith

private lemma triangle_angle_bounds (T : Triangle ℝ Euc3) :
    0 < ∠ (T.points 2) (T.points 0) (T.points 1) ∧
      0 < ∠ (T.points 0) (T.points 1) (T.points 2) ∧
      0 < ∠ (T.points 1) (T.points 2) (T.points 0) ∧
      ∠ (T.points 2) (T.points 0) (T.points 1) < Real.pi ∧
      ∠ (T.points 0) (T.points 1) (T.points 2) < Real.pi ∧
      ∠ (T.points 1) (T.points 2) (T.points 0) < Real.pi := by
  have hnc : ¬ Collinear ℝ ({T.points 0, T.points 1, T.points 2} : Set Euc3) := by
    rw [← affineIndependent_iff_not_collinear_set]
    convert T.independent using 1
    ext i; fin_cases i <;> rfl
  have hnc_A : ¬ Collinear ℝ ({T.points 2, T.points 0, T.points 1} : Set Euc3) := by
    have hset : ({T.points 2, T.points 0, T.points 1} : Set Euc3) =
        {T.points 0, T.points 1, T.points 2} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset]
  have hnc_C : ¬ Collinear ℝ ({T.points 1, T.points 2, T.points 0} : Set Euc3) := by
    have hset : ({T.points 1, T.points 2, T.points 0} : Set Euc3) =
        {T.points 0, T.points 1, T.points 2} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset]
  exact ⟨angle_pos_of_not_collinear hnc_A, angle_pos_of_not_collinear hnc,
    angle_pos_of_not_collinear hnc_C, angle_lt_pi_of_not_collinear hnc_A,
    angle_lt_pi_of_not_collinear hnc, angle_lt_pi_of_not_collinear hnc_C⟩

private lemma triangle_congruent_of_angles_and_side {A B C P Q R : Euc3}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Euc3))
    (hPQR : ¬ Collinear ℝ ({P, Q, R} : Set Euc3))
    (hangA : ∠ C A B = ∠ R P Q) (hangB : ∠ A B C = ∠ P Q R) (hangC : ∠ B C A = ∠ Q R P)
    (hBC : dist B C = dist Q R) :
    dist B C = dist Q R ∧ dist C A = dist R P ∧ dist A B = dist P Q := by
  have hnc_CAB : ¬ Collinear ℝ ({C, A, B} : Set Euc3) := by
    have hset : ({C, A, B} : Set Euc3) = {A, B, C} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset]
  have hnc_RPQ : ¬ Collinear ℝ ({R, P, Q} : Set Euc3) := by
    have hset : ({R, P, Q} : Set Euc3) = {P, Q, R} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset]
  have hnc_BCA : ¬ Collinear ℝ ({B, C, A} : Set Euc3) := by
    have hset : ({B, C, A} : Set Euc3) = {A, B, C} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset]
  have hnc_QRP : ¬ Collinear ℝ ({Q, R, P} : Set Euc3) := by
    have hset : ({Q, R, P} : Set Euc3) = {P, Q, R} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset]
  have hCA : dist C A = dist R P := by
    rw [dist_eq_dist_mul_sin_angle_div_sin_angle hnc_CAB,
      dist_eq_dist_mul_sin_angle_div_sin_angle hnc_RPQ, hBC, hangB, hangA]
  have hAB : dist A B = dist P Q := by
    rw [dist_eq_dist_mul_sin_angle_div_sin_angle hABC,
      dist_eq_dist_mul_sin_angle_div_sin_angle hPQR, hCA, hangC, hangB]
  exact ⟨hBC, hCA, hAB⟩

/-! ### 2. Corollary 6 Counterexamples on `Affine.Simplex ℝ Euc3 3` -/

/-- **Counterexample 1 to unguarded Corollary 6**: if three edge lines meeting at vertex `P₀` of
a nondegenerate tetrahedron `s : Affine.Simplex ℝ Euc3 3` are pairwise orthogonal, every interior
angle of the opposite face `s.faceOpposite 0` is strictly acute (`< π / 2`). In particular, no
nondegenerate tetrahedron with orthogonal edge lines at `P₀` can have a right-angled opposite face
(which only occurs when a vertex collapses onto `P₀`). -/
theorem not_affineSimplex_right_triangle_of_orthogonal_lines {P₀ : Euc3} {q₁ q₂ q₃ : Sphere2}
    (h₂₃ : ⟪(q₂ : Euc3), (q₃ : Euc3)⟫ = 0) (h₃₁ : ⟪(q₃ : Euc3), (q₁ : Euc3)⟫ = 0)
    (h₁₂ : ⟪(q₁ : Euc3), (q₂ : Euc3)⟫ = 0) :
    ¬ ∃ s : Simplex ℝ Euc3 3,
      s.points 0 = P₀ ∧
      s.points 1 - P₀ ∈ originLine (q₁ : Euc3) ∧
      s.points 2 - P₀ ∈ originLine (q₂ : Euc3) ∧
      s.points 3 - P₀ ∈ originLine (q₃ : Euc3) ∧
      (∠ ((s.faceOpposite 0).points 2) ((s.faceOpposite 0).points 0)
          ((s.faceOpposite 0).points 1) = Real.pi / 2 ∨
       ∠ ((s.faceOpposite 0).points 0) ((s.faceOpposite 0).points 1)
          ((s.faceOpposite 0).points 2) = Real.pi / 2 ∨
       ∠ ((s.faceOpposite 0).points 1) ((s.faceOpposite 0).points 2)
          ((s.faceOpposite 0).points 0) = Real.pi / 2) := by
  rintro ⟨s, hP₀, h1, h2, h3, hright⟩
  obtain ⟨hf0, hf1, hf2⟩ := faceOpposite_zero_points_eq s
  rw [hf0, hf1, hf2] at hright
  have h10 : s.points 1 - P₀ ≠ 0 :=
    hP₀ ▸ vsub_ne_zero_of_simplex_points s (by decide : (1 : Fin 4) ≠ 0)
  have h20 : s.points 2 - P₀ ≠ 0 :=
    hP₀ ▸ vsub_ne_zero_of_simplex_points s (by decide : (2 : Fin 4) ≠ 0)
  have h30 : s.points 3 - P₀ ≠ 0 :=
    hP₀ ▸ vsub_ne_zero_of_simplex_points s (by decide : (3 : Fin 4) ≠ 0)
  have h12 : s.points 1 - P₀ ≠ s.points 2 - P₀ := fun h ↦
    s.independent.injective.ne (by decide : (1 : Fin 4) ≠ 2) (sub_left_inj.1 h)
  have h23' : s.points 2 - P₀ ≠ s.points 3 - P₀ := fun h ↦
    s.independent.injective.ne (by decide : (2 : Fin 4) ≠ 3) (sub_left_inj.1 h)
  have h31' : s.points 3 - P₀ ≠ s.points 1 - P₀ := fun h ↦
    s.independent.injective.ne (by decide : (3 : Fin 4) ≠ 1) (sub_left_inj.1 h)
  have hA_eq : ∠ (s.points 3) (s.points 1) (s.points 2) =
      ∠ (s.points 3 - P₀) (s.points 1 - P₀) (s.points 2 - P₀) := by
    change InnerProductGeometry.angle (s.points 3 - s.points 1) (s.points 2 - s.points 1) =
      InnerProductGeometry.angle ((s.points 3 - P₀) - (s.points 1 - P₀))
        ((s.points 2 - P₀) - (s.points 1 - P₀))
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  have hB_eq : ∠ (s.points 1) (s.points 2) (s.points 3) =
      ∠ (s.points 1 - P₀) (s.points 2 - P₀) (s.points 3 - P₀) := by
    change InnerProductGeometry.angle (s.points 1 - s.points 2) (s.points 3 - s.points 2) =
      InnerProductGeometry.angle ((s.points 1 - P₀) - (s.points 2 - P₀))
        ((s.points 3 - P₀) - (s.points 2 - P₀))
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  have hC_eq : ∠ (s.points 2) (s.points 3) (s.points 1) =
      ∠ (s.points 2 - P₀) (s.points 3 - P₀) (s.points 1 - P₀) := by
    change InnerProductGeometry.angle (s.points 2 - s.points 3) (s.points 1 - s.points 3) =
      InnerProductGeometry.angle ((s.points 2 - P₀) - (s.points 3 - P₀))
        ((s.points 1 - P₀) - (s.points 3 - P₀))
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  have horth := acute_or_right_of_orthogonal_lines h₂₃ h₃₁ h₁₂ h1 h2 h3 h12 h23' h31'
  rcases hright with ha | hb | hc
  · exact h10 (horth.2.2.2.1.1 (hA_eq.symm.trans ha))
  · exact h20 (horth.2.2.2.2.1.1 (hB_eq.symm.trans hb))
  · exact h30 (horth.2.2.2.2.2.1.1 (hC_eq.symm.trans hc))

private lemma cos_three_fourths_half_half_unit_vectors :
    ∃ q₁ q₂ q₃ : Sphere2,
      LinearIndependent ℝ ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)] ∧
      ⟪(q₂ : Euc3), (q₃ : Euc3)⟫ = 3 / 4 ∧
      ⟪(q₃ : Euc3), (q₁ : Euc3)⟫ = 1 / 2 ∧
      ⟪(q₁ : Euc3), (q₂ : Euc3)⟫ = 1 / 2 := by
  let v₁ : Euc3 := mkEuc3 1 0 0
  let v₂ : Euc3 := mkEuc3 (1 / 2) (Real.sqrt 3 / 2) 0
  let v₃ : Euc3 := mkEuc3 (1 / 2) (Real.sqrt 3 / 3) (Real.sqrt (5 / 12))
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs512 : Real.sqrt (5 / 12) ^ 2 = 5 / 12 := Real.sq_sqrt (by norm_num)
  have hv₁ : ‖v₁‖ = 1 := by
    have hsq : ‖v₁‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp [v₁]
    nlinarith [norm_nonneg v₁]
  have hv₂ : ‖v₂‖ = 1 := by
    have hsq : ‖v₂‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial, v₂, mkEuc3_zero, mkEuc3_one, mkEuc3_two]
      linarith [hs3]
    nlinarith [norm_nonneg v₂]
  have hv₃ : ‖v₃‖ = 1 := by
    have hsq : ‖v₃‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial, v₃, mkEuc3_zero, mkEuc3_one, mkEuc3_two]
      linarith [hs3, hs512]
    nlinarith [norm_nonneg v₃]
  have hi₂₃ : ⟪v₂, v₃⟫ = 3 / 4 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, v₂, v₃, mkEuc3_zero, mkEuc3_one, mkEuc3_two]
    linarith [hs3]
  have hi₃₁ : ⟪v₃, v₁⟫ = 1 / 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [v₃, v₁]
  have hi₁₂ : ⟪v₁, v₂⟫ = 1 / 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [v₁, v₂]
  have hli : LinearIndependent ℝ ![v₁, v₂, v₃] := by
    refine Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_
    have hsum : c 0 • v₁ + c 1 • v₂ + c 2 • v₃ = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    have h0 := congrArg (fun p : Euc3 ↦ p 0) hsum
    have h1 := congrArg (fun p : Euc3 ↦ p 1) hsum
    have h2 := congrArg (fun p : Euc3 ↦ p 2) hsum
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      v₁, v₂, v₃, mkEuc3_zero, mkEuc3_one, mkEuc3_two, mul_one, mul_zero, add_zero,
      zero_add] at h0 h1 h2
    have hc2 : c 2 = 0 :=
      (mul_eq_zero.1 h2).resolve_right (Real.sqrt_pos.2 (by norm_num)).ne'
    rw [hc2, zero_mul, add_zero] at h0 h1
    have hc1 : c 1 = 0 :=
      (mul_eq_zero.1 h1).resolve_right
        (div_ne_zero (Real.sqrt_pos.2 (by norm_num)).ne' (by norm_num))
    rw [hc1, zero_mul, add_zero] at h0
    fin_cases i <;> assumption
  exact ⟨⟨v₁, mem_sphere_zero_iff_norm.2 hv₁⟩, ⟨v₂, mem_sphere_zero_iff_norm.2 hv₂⟩,
    ⟨v₃, mem_sphere_zero_iff_norm.2 hv₃⟩, hli, hi₂₃, hi₃₁, hi₁₂⟩

private lemma no_equilateral_face_of_cos_three_fourths_half_half {P₀ : Euc3} {q₁ q₂ q₃ : Sphere2}
    (hi₂₃ : ⟪(q₂ : Euc3), (q₃ : Euc3)⟫ = 3 / 4)
    (hi₃₁ : ⟪(q₃ : Euc3), (q₁ : Euc3)⟫ = 1 / 2)
    (hi₁₂ : ⟪(q₁ : Euc3), (q₂ : Euc3)⟫ = 1 / 2)
    (s : Simplex ℝ Euc3 3) (hP₀ : s.points 0 = P₀)
    (h1 : s.points 1 - P₀ ∈ originLine (q₁ : Euc3))
    (h2 : s.points 2 - P₀ ∈ originLine (q₂ : Euc3))
    (h3 : s.points 3 - P₀ ∈ originLine (q₃ : Euc3))
    (heq : (s.faceOpposite 0).Equilateral) : False := by
  obtain ⟨hf0, hf1, hf2⟩ := faceOpposite_zero_points_eq s
  have h10 : s.points 1 - P₀ ≠ 0 :=
    hP₀ ▸ vsub_ne_zero_of_simplex_points s (by decide : (1 : Fin 4) ≠ 0)
  have h20 : s.points 2 - P₀ ≠ 0 :=
    hP₀ ▸ vsub_ne_zero_of_simplex_points s (by decide : (2 : Fin 4) ≠ 0)
  have h30 : s.points 3 - P₀ ≠ 0 :=
    hP₀ ▸ vsub_ne_zero_of_simplex_points s (by decide : (3 : Fin 4) ≠ 0)
  obtain ⟨x, hx⟩ := mem_originLine.1 h1
  obtain ⟨y, hy⟩ := mem_originLine.1 h2
  obtain ⟨z, hz⟩ := mem_originLine.1 h3
  have hx0 : x ≠ 0 := fun h ↦ h10 (by rw [← hx, h, zero_smul])
  have hy0 : y ≠ 0 := fun h ↦ h20 (by rw [← hy, h, zero_smul])
  have hz0 : z ≠ 0 := fun h ↦ h30 (by rw [← hz, h, zero_smul])
  have h11 : ⟪(q₁ : Euc3), (q₁ : Euc3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_coe_sphere2_tet q₁, one_pow]
  have h22 : ⟪(q₂ : Euc3), (q₂ : Euc3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_coe_sphere2_tet q₂, one_pow]
  have h33 : ⟪(q₃ : Euc3), (q₃ : Euc3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_coe_sphere2_tet q₃, one_pow]
  have h₃₂ : ⟪(q₃ : Euc3), (q₂ : Euc3)⟫ = 3 / 4 := by rw [real_inner_comm]; exact hi₂₃
  have h₁₃ : ⟪(q₁ : Euc3), (q₃ : Euc3)⟫ = 1 / 2 := by rw [real_inner_comm]; exact hi₃₁
  have h₂₁ : ⟪(q₂ : Euc3), (q₁ : Euc3)⟫ = 1 / 2 := by rw [real_inner_comm]; exact hi₁₂
  have hd12 : dist (s.points 1) (s.points 2) ^ 2 = x ^ 2 + y ^ 2 - x * y := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq]
    have hdiff : s.points 1 - s.points 2 = x • (q₁ : Euc3) - y • (q₂ : Euc3) := by
      rw [hx, hy]; abel
    rw [hdiff]; simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, h11, h22, hi₁₂, h₂₁]
    ring
  have hd13 : dist (s.points 1) (s.points 3) ^ 2 = x ^ 2 + z ^ 2 - x * z := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq]
    have hdiff : s.points 1 - s.points 3 = x • (q₁ : Euc3) - z • (q₃ : Euc3) := by
      rw [hx, hz]; abel
    rw [hdiff]; simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, h11, h33, hi₃₁, h₁₃]
    ring
  have hd23 : dist (s.points 2) (s.points 3) ^ 2 = y ^ 2 + z ^ 2 - (3 / 2) * y * z := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq]
    have hdiff : s.points 2 - s.points 3 = y • (q₂ : Euc3) - z • (q₃ : Euc3) := by
      rw [hy, hz]; abel
    rw [hdiff]; simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, h22, h33, hi₂₃, h₃₂]
    ring
  have he12_13 : dist (s.points 1) (s.points 2) = dist (s.points 1) (s.points 3) := by
    rw [← hf0, ← hf1, ← hf2]
    exact heq.dist_eq (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
  have he12_23 : dist (s.points 1) (s.points 2) = dist (s.points 2) (s.points 3) := by
    rw [← hf0, ← hf1, ← hf2]
    exact heq.dist_eq (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2)
  have eq2 : z ^ 2 - x * z - y ^ 2 + x * y = 0 := by
    have h := congrArg (fun t : ℝ ↦ t ^ 2) he12_13
    rw [hd12, hd13] at h
    linarith
  have eq1 : 2 * z ^ 2 - 2 * x ^ 2 - y * (3 * z - 2 * x) = 0 := by
    have h := congrArg (fun t : ℝ ↦ t ^ 2) (he12_13.symm.trans he12_23)
    rw [hd13, hd23] at h
    linarith [eq2]
  set D : ℝ := 3 * z - 2 * x
  set K : ℝ := 2 * z ^ 2 - 2 * x ^ 2
  have hres : D ^ 2 * (z ^ 2 - x * z - y ^ 2 + x * y) -
      (K + D * y - x * D) * (2 * z ^ 2 - 2 * x ^ 2 - y * (3 * z - 2 * x)) =
      5 * z * (z - x) * ((z - x) ^ 2 + x ^ 2) := by
    dsimp [D, K]; ring
  rw [eq1, eq2, mul_zero, mul_zero, sub_zero] at hres
  have hzx_ne : z ≠ x := by
    intro hzx
    dsimp [D, K] at eq1
    rw [hzx] at eq1
    have hyx : y * x = 0 := by linarith
    rcases mul_eq_zero.1 hyx with hy0' | hx0'
    · exact hy0 hy0'
    · exact hx0 hx0'
  have hsum_pos : 0 < (z - x) ^ 2 + x ^ 2 := by
    have h1 : 0 < (z - x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hzx_ne)
    nlinarith [sq_nonneg x]
  have hprod_ne : 5 * z * (z - x) * ((z - x) ^ 2 + x ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hz0) (sub_ne_zero.2 hzx_ne)) hsum_pos.ne'
  exact hprod_ne hres.symm

/-- **Counterexample 2 to unguarded Corollary 6 (acute equilateral target)**: there exist three
linearly independent rays through `P₀` (with mutual edge cosines `3/4`, `1/2`, `1/2`) such that NO
nondegenerate tetrahedron `s : Affine.Simplex ℝ Euc3 3` with edges along those three lines can have
an equilateral opposite face `s.faceOpposite 0`. (The only solutions to Question 2 collapse one
vertex onto `P₀`, since two edge angles equal `π / 3`.) -/
theorem not_affineSimplex_equilateral_of_cos_three_fourths_half_half (P₀ : Euc3) :
    ∃ q₁ q₂ q₃ : Sphere2,
      LinearIndependent ℝ ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)] ∧
      ¬ ∃ s : Simplex ℝ Euc3 3,
        s.points 0 = P₀ ∧
        s.points 1 - P₀ ∈ originLine (q₁ : Euc3) ∧
        s.points 2 - P₀ ∈ originLine (q₂ : Euc3) ∧
        s.points 3 - P₀ ∈ originLine (q₃ : Euc3) ∧
        (s.faceOpposite 0).Equilateral := by
  obtain ⟨q₁, q₂, q₃, hli, hi₂₃, hi₃₁, hi₁₂⟩ := cos_three_fourths_half_half_unit_vectors
  exact ⟨q₁, q₂, q₃, hli, fun ⟨s, hP₀, h1, h2, h3, heq⟩ ↦
    no_equilateral_face_of_cos_three_fourths_half_half hi₂₃ hi₃₁ hi₁₂ s hP₀ h1 h2 h3 heq⟩

/-- **Transverse Question 1 Counterexample**: for the same `(3/4, 1/2, 1/2)` configuration and
equilateral angles `(π/3, π/3, π/3)`, `TransverseSphericalQuestion` fails (every solution circle `C`
must coincide with `sideGreatCircle q₃ q₁` or `sideGreatCircle q₁ q₂`, corresponding to `B = 0` or
`C = 0`). -/
theorem not_transverseSphericalQuestion_equilateral_of_cos_three_fourths_half_half :
    ∃ q₁ q₂ q₃ : Sphere2,
      LinearIndependent ℝ ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)] ∧
      ¬ TransverseSphericalQuestion (sideGreatCircle q₂ q₃) (sideGreatCircle q₃ q₁)
        (sideGreatCircle q₁ q₂) (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) := by
  obtain ⟨q₁, q₂, q₃, hli, hi₂₃, hi₃₁, hi₁₂⟩ := cos_three_fourths_half_half_unit_vectors
  refine ⟨q₁, q₂, q₃, hli, ?_⟩
  rw [transverseSphericalQuestion_iff_solidNonzeroTriangleQuestion hli
    (by positivity) (by positivity) (by positivity) (by ring),
    solidNonzeroTriangleQuestion_def]
  rintro ⟨A, hAm, B, hBm, C, hCm, hA0, hB0, hC0, hAB, hBC, hCA, haA, haB, haC⟩
  have hli_sim : AffineIndependent ℝ ![0, A, B, C] := by
    rw [affineIndependent_four_iff]
    obtain ⟨x, hx⟩ := mem_originLine.1 hAm
    obtain ⟨y, hy⟩ := mem_originLine.1 hBm
    obtain ⟨z, hz⟩ := mem_originLine.1 hCm
    have hx0 : x ≠ 0 := fun h ↦ hA0 (by rw [← hx, h, zero_smul])
    have hy0 : y ≠ 0 := fun h ↦ hB0 (by rw [← hy, h, zero_smul])
    have hz0 : z ≠ 0 := fun h ↦ hC0 (by rw [← hz, h, zero_smul])
    refine Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_
    have hsum : c 0 • (A - 0) + c 1 • (B - 0) + c 2 • (C - 0) = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    simp only [sub_zero, ← hx, ← hy, ← hz, smul_smul] at hsum
    have hc' := Fintype.linearIndependent_iff.1 hli ![c 0 * x, c 1 * y, c 2 * z]
      (by simpa [Fin.sum_univ_three, add_assoc] using hsum)
    fin_cases i
    · exact (mul_eq_zero.1 (hc' 0)).resolve_right hx0
    · exact (mul_eq_zero.1 (hc' 1)).resolve_right hy0
    · exact (mul_eq_zero.1 (hc' 2)).resolve_right hz0
  let s : Simplex ℝ Euc3 3 := ⟨![0, A, B, C], hli_sim⟩
  have h12_13 : dist A B = dist A C :=
    dist_eq_of_angle_eq_angle_of_angle_ne_pi
      (haB.trans ((angle_comm B C A).symm.trans haC).symm)
      (by rw [angle_comm, haA]; linarith [Real.pi_pos])
  have h12_23 : dist A B = dist B C := by
    have h := dist_eq_of_angle_eq_angle_of_angle_ne_pi
      ((angle_comm B A C).trans (haA.trans haC.symm))
      (by rw [haB]; linarith [Real.pi_pos])
    rwa [dist_comm B A] at h
  have heq : (s.faceOpposite 0).Equilateral := by
    obtain ⟨hf0, hf1, hf2⟩ := faceOpposite_zero_points_eq s
    refine ⟨dist A B, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    · simp [hf0, hf1, s]
    · simp [hf0, hf2, s, h12_13]
    · simp [hf1, hf0, s, dist_comm]
    · simp [hf1, hf2, s, h12_23]
    · simp [hf2, hf0, s, dist_comm, h12_13]
    · simp [hf2, hf1, s, dist_comm, h12_23]
  exact no_equilateral_face_of_cos_three_fourths_half_half hi₂₃ hi₃₁ hi₁₂ s rfl
    (by simpa [s] using hAm) (by simpa [s] using hBm) (by simpa [s] using hCm) heq

/-! ### 3. Sharp Angle-Avoidance Guard and Restored Corollary 6 -/

private lemma angle_eq_sphericalDist_or_sub_of_zero {q₁ q₂ : Sphere2} {B C : Euc3}
    (hB : B ∈ originLine (q₁ : Euc3)) (hC : C ∈ originLine (q₂ : Euc3))
    (hB0 : B ≠ 0) (hC0 : C ≠ 0) :
    ∠ B 0 C = Metric.sphericalDist 1 q₁ q₂ ∨
      ∠ B 0 C = Real.pi - Metric.sphericalDist 1 q₁ q₂ := by
  obtain ⟨y, rfl⟩ := mem_originLine.1 hB
  obtain ⟨z, rfl⟩ := mem_originLine.1 hC
  have hy0 : y ≠ 0 := fun h ↦ hB0 (by simp [h])
  have hz0 : z ≠ 0 := fun h ↦ hC0 (by simp [h])
  simp only [EuclideanGeometry.angle, vsub_eq_sub, sub_zero, Metric.sphericalDist_one]
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
    · left
      rw [show y • (q₁ : Euc3) = (-y) • -(q₁ : Euc3) by rw [smul_neg, neg_smul, neg_neg],
        show z • (q₂ : Euc3) = (-z) • -(q₂ : Euc3) by rw [smul_neg, neg_smul, neg_neg],
        InnerProductGeometry.angle_smul_left_of_pos _ _ (neg_pos.2 hy_neg),
        InnerProductGeometry.angle_smul_right_of_pos _ _ (neg_pos.2 hz_neg),
        InnerProductGeometry.angle_neg_neg]
    · exact absurd rfl hz0
    · right
      rw [show y • (q₁ : Euc3) = (-y) • -(q₁ : Euc3) by rw [smul_neg, neg_smul, neg_neg],
        InnerProductGeometry.angle_smul_left_of_pos _ _ (neg_pos.2 hy_neg),
        InnerProductGeometry.angle_smul_right_of_pos _ _ hz_pos,
        InnerProductGeometry.angle_neg_left]
  · exact absurd rfl hy0
  · rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
    · right
      rw [show z • (q₂ : Euc3) = (-z) • -(q₂ : Euc3) by rw [smul_neg, neg_smul, neg_neg],
        InnerProductGeometry.angle_smul_left_of_pos _ _ hy_pos,
        InnerProductGeometry.angle_smul_right_of_pos _ _ (neg_pos.2 hz_neg),
        InnerProductGeometry.angle_neg_right]
    · exact absurd rfl hz0
    · left
      rw [InnerProductGeometry.angle_smul_left_of_pos _ _ hy_pos,
        InnerProductGeometry.angle_smul_right_of_pos _ _ hz_pos]

/-- **Angle-avoidance characterization of nonzero vertices**: under the Proposition 2 hypotheses
(`∠A, ∠B, ∠C ≤ π / 2`), if additionally `∠A ∉ {α, π - α}`, `∠B ∉ {β, π - β}`, and
`∠C ∉ {γ, π - γ}`, then `SolidNonzeroTriangleQuestion` holds (no vertex of `△ABC` can coincide
with the origin). -/
theorem solidNonzeroTriangleQuestion_of_le_pi_div_two_of_angle_ne {q₁ q₂ q₃ : Sphere2}
    (hli : LinearIndependent ℝ ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)])
    {angA angB angC : ℝ} (hA0 : 0 < angA) (hB0 : 0 < angB) (hC0 : 0 < angC)
    (hsum : angA + angB + angC = Real.pi)
    (hA : angA ≤ Real.pi / 2) (hB : angB ≤ Real.pi / 2) (hC : angC ≤ Real.pi / 2)
    (hA_ne1 : angA ≠ Metric.sphericalDist 1 q₂ q₃)
    (hA_ne2 : angA ≠ Real.pi - Metric.sphericalDist 1 q₂ q₃)
    (hB_ne1 : angB ≠ Metric.sphericalDist 1 q₃ q₁)
    (hB_ne2 : angB ≠ Real.pi - Metric.sphericalDist 1 q₃ q₁)
    (hC_ne1 : angC ≠ Metric.sphericalDist 1 q₁ q₂)
    (hC_ne2 : angC ≠ Real.pi - Metric.sphericalDist 1 q₁ q₂) :
    SolidNonzeroTriangleQuestion (originLine (q₁ : Euc3)) (originLine (q₂ : Euc3))
      (originLine (q₃ : Euc3)) angA angB angC := by
  obtain ⟨A, hAm, B, hBm, C, hCm, hAB, hBC, hCA, haA, haB, haC⟩ :=
    (solidTriangleQuestion_def _ _ _ _ _ _).1
      (solidTriangleQuestion_of_le_pi_div_two hli hA0 hB0 hC0 hsum hA hB hC)
  have hA_nz : A ≠ 0 := by
    intro h0
    have hB_nz : B ≠ 0 := fun hB' ↦ hAB (h0.trans hB'.symm)
    have hC_nz : C ≠ 0 := fun hC' ↦ hCA (hC'.trans h0.symm)
    rw [h0] at haA
    rcases angle_eq_sphericalDist_or_sub_of_zero hBm hCm hB_nz hC_nz with h1 | h2
    · exact hA_ne1 (haA.symm.trans ((angle_comm C 0 B).trans h1))
    · exact hA_ne2 (haA.symm.trans ((angle_comm C 0 B).trans h2))
  have hB_nz : B ≠ 0 := by
    intro h0
    have hC_nz : C ≠ 0 := fun hC' ↦ hBC (h0.trans hC'.symm)
    rw [h0] at haB
    rcases angle_eq_sphericalDist_or_sub_of_zero hCm hAm hC_nz hA_nz with h1 | h2
    · exact hB_ne1 (haB.symm.trans ((angle_comm A 0 C).trans h1))
    · exact hB_ne2 (haB.symm.trans ((angle_comm A 0 C).trans h2))
  have hC_nz : C ≠ 0 := by
    intro h0
    rw [h0] at haC
    rcases angle_eq_sphericalDist_or_sub_of_zero hAm hBm hA_nz hB_nz with h1 | h2
    · exact hC_ne1 (haC.symm.trans ((angle_comm B 0 A).trans h1))
    · exact hC_ne2 (haC.symm.trans ((angle_comm B 0 A).trans h2))
  exact (solidNonzeroTriangleQuestion_def _ _ _ _ _ _).2
    ⟨A, hAm, B, hBm, C, hCm, hA_nz, hB_nz, hC_nz, hAB, hBC, hCA, haA, haB, haC⟩

/-- **Transverse Proposition 1**: under the Proposition 1 hypotheses (`∠A, ∠B, ∠C ≤ π / 2`) plus
`∠A ∉ {α, π - α}`, `∠B ∉ {β, π - β}`, and `∠C ∉ {γ, π - γ}`, `TransverseSphericalQuestion` holds
(the solution great circle `C` is strictly distinct from all three side great circles
`C₁, C₂, C₃`). -/
theorem transverseSphericalQuestion_of_le_pi_div_two_of_angle_ne {q₁ q₂ q₃ : Sphere2}
    (hli : LinearIndependent ℝ ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)])
    {angA angB angC : ℝ} (hA0 : 0 < angA) (hB0 : 0 < angB) (hC0 : 0 < angC)
    (hsum : angA + angB + angC = Real.pi)
    (hA : angA ≤ Real.pi / 2) (hB : angB ≤ Real.pi / 2) (hC : angC ≤ Real.pi / 2)
    (hA_ne1 : angA ≠ Metric.sphericalDist 1 q₂ q₃)
    (hA_ne2 : angA ≠ Real.pi - Metric.sphericalDist 1 q₂ q₃)
    (hB_ne1 : angB ≠ Metric.sphericalDist 1 q₃ q₁)
    (hB_ne2 : angB ≠ Real.pi - Metric.sphericalDist 1 q₃ q₁)
    (hC_ne1 : angC ≠ Metric.sphericalDist 1 q₁ q₂)
    (hC_ne2 : angC ≠ Real.pi - Metric.sphericalDist 1 q₁ q₂) :
    TransverseSphericalQuestion (sideGreatCircle q₂ q₃) (sideGreatCircle q₃ q₁)
      (sideGreatCircle q₁ q₂) angA angB angC :=
  (transverseSphericalQuestion_iff_solidNonzeroTriangleQuestion hli hA0 hB0 hC0 hsum).2
    (solidNonzeroTriangleQuestion_of_le_pi_div_two_of_angle_ne hli hA0 hB0 hC0 hsum hA hB hC
      hA_ne1 hA_ne2 hB_ne1 hB_ne2 hC_ne1 hC_ne2)

/-- **Unrestricted Line-Inscribed Congruence Theorem (Corollary 6, line-inscribed form)**: given any
vertex `P₀`, three non-coplanar lines `P₀ + ℝ q₁`, `P₀ + ℝ q₂`, `P₀ + ℝ q₃` through `P₀`, and any
acute or right triangle `T : Affine.Triangle ℝ Euc3`, there exist distinct points
`A - P₀ ∈ originLine q₁`, `B - P₀ ∈ originLine q₂`, `C - P₀ ∈ originLine q₃` forming a triangle
congruent to `T` (with a vertex possibly coinciding with `P₀` when an angle of `T` matches an angle
between two edge lines). -/
theorem exists_line_inscribed_congruent_triangle (P₀ : Euc3) {q₁ q₂ q₃ : Sphere2}
    (hli : LinearIndependent ℝ ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)])
    (T : Triangle ℝ Euc3)
    (hA : ∠ (T.points 2) (T.points 0) (T.points 1) ≤ Real.pi / 2)
    (hB : ∠ (T.points 0) (T.points 1) (T.points 2) ≤ Real.pi / 2)
    (hC : ∠ (T.points 1) (T.points 2) (T.points 0) ≤ Real.pi / 2) :
    ∃ A B C : Euc3,
      A - P₀ ∈ originLine (q₁ : Euc3) ∧
      B - P₀ ∈ originLine (q₂ : Euc3) ∧
      C - P₀ ∈ originLine (q₃ : Euc3) ∧
      A ≠ B ∧ B ≠ C ∧ C ≠ A ∧
      dist B C = dist (T.points 1) (T.points 2) ∧
      dist C A = dist (T.points 2) (T.points 0) ∧
      dist A B = dist (T.points 0) (T.points 1) ∧
      ∠ C A B = ∠ (T.points 2) (T.points 0) (T.points 1) ∧
      ∠ A B C = ∠ (T.points 0) (T.points 1) (T.points 2) ∧
      ∠ B C A = ∠ (T.points 1) (T.points 2) (T.points 0) := by
  obtain ⟨hA0, hB0, hC0, _, _, _⟩ := triangle_angle_bounds T
  have hsum := triangle_angle_sum T
  obtain ⟨A', hAm, B', hBm, C', hCm, hAB', hBC', hCA', haA', haB', haC'⟩ :=
    (solidTriangleQuestion_def _ _ _ _ _ _).1
      (solidTriangleQuestion_of_le_pi_div_two hli hA0 hB0 hC0 hsum hA hB hC)
  have hd_pos : 0 < dist B' C' := dist_pos.2 hBC'
  let k : ℝ := dist (T.points 1) (T.points 2) / dist B' C'
  have hk_pos : 0 < k := div_pos (dist_pos.2 (T.independent.injective.ne (by decide))) hd_pos
  let A : Euc3 := P₀ + k • A'
  let B : Euc3 := P₀ + k • B'
  let C : Euc3 := P₀ + k • C'
  have hAB : A ≠ B := fun h ↦ hAB' (smul_right_injective Euc3 hk_pos.ne' (add_left_cancel h))
  have hBC : B ≠ C := fun h ↦ hBC' (smul_right_injective Euc3 hk_pos.ne' (add_left_cancel h))
  have hCA : C ≠ A := fun h ↦ hCA' (smul_right_injective Euc3 hk_pos.ne' (add_left_cancel h))
  have haA : ∠ C A B = ∠ (T.points 2) (T.points 0) (T.points 1) := by
    change InnerProductGeometry.angle (C - A) (B - A) = _
    rw [show C - A = k • (C' - A') by dsimp [C, A]; module,
      show B - A = k • (B' - A') by dsimp [B, A]; module,
      InnerProductGeometry.angle_smul_left_of_pos _ _ hk_pos,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hk_pos]
    exact haA'
  have haB : ∠ A B C = ∠ (T.points 0) (T.points 1) (T.points 2) := by
    change InnerProductGeometry.angle (A - B) (C - B) = _
    rw [show A - B = k • (A' - B') by dsimp [A, B]; module,
      show C - B = k • (C' - B') by dsimp [C, B]; module,
      InnerProductGeometry.angle_smul_left_of_pos _ _ hk_pos,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hk_pos]
    exact haB'
  have haC : ∠ B C A = ∠ (T.points 1) (T.points 2) (T.points 0) := by
    change InnerProductGeometry.angle (B - C) (A - C) = _
    rw [show B - C = k • (B' - C') by dsimp [B, C]; module,
      show A - C = k • (A' - C') by dsimp [A, C]; module,
      InnerProductGeometry.angle_smul_left_of_pos _ _ hk_pos,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hk_pos]
    exact haC'
  have hdist_BC : dist B C = dist (T.points 1) (T.points 2) := by
    rw [dist_eq_norm, show B - C = k • (B' - C') by dsimp [B, C]; module, norm_smul,
      Real.norm_of_nonneg hk_pos.le, ← dist_eq_norm, div_mul_cancel₀ _ hd_pos.ne']
  have hnc_ABC : ¬ Collinear ℝ ({A, B, C} : Set Euc3) := by
    intro hcol
    rcases (collinear_iff_of_mem (Set.mem_insert A _)).1 hcol with ⟨v, hv⟩
    have hBv : B - A ∈ Submodule.span ℝ {v} := by
      obtain ⟨t, ht⟩ := hv B (by simp)
      rw [vadd_eq_add] at ht
      exact Submodule.mem_span_singleton.2 ⟨t, eq_sub_of_add_eq ht.symm⟩
    have hCv : C - A ∈ Submodule.span ℝ {v} := by
      obtain ⟨t, ht⟩ := hv C (by simp)
      rw [vadd_eq_add] at ht
      exact Submodule.mem_span_singleton.2 ⟨t, eq_sub_of_add_eq ht.symm⟩
    have hBA_ne : B - A ≠ 0 := sub_ne_zero.2 hAB.symm
    have hCA_ne : C - A ≠ 0 := sub_ne_zero.2 hCA
    obtain ⟨rB, hrB⟩ := Submodule.mem_span_singleton.1 hBv
    obtain ⟨rC, hrC⟩ := Submodule.mem_span_singleton.1 hCv
    have hv_ne : v ≠ 0 := fun hv0 ↦ hBA_ne (by rw [← hrB, hv0, smul_zero])
    have hrB_ne : rB ≠ 0 := fun h0 ↦ hBA_ne (by rw [← hrB, h0, zero_smul])
    have hrC_ne : rC ≠ 0 := fun h0 ↦ hCA_ne (by rw [← hrC, h0, zero_smul])
    have hang_zero_or_pi : ∠ C A B = 0 ∨ ∠ C A B = Real.pi := by
      change InnerProductGeometry.angle (C - A) (B - A) = 0 ∨
        InnerProductGeometry.angle (C - A) (B - A) = Real.pi
      rw [← hrC, ← hrB]
      rcases lt_trichotomy (rB / rC) 0 with hneg | h0 | hpos
      · right
        refine InnerProductGeometry.angle_eq_pi_iff.2 ⟨smul_ne_zero hrC_ne hv_ne, rB / rC, hneg, ?_⟩
        rw [smul_smul, div_mul_cancel₀ _ hrC_ne]
      · exact absurd h0 (div_ne_zero hrB_ne hrC_ne)
      · left
        refine InnerProductGeometry.angle_eq_zero_iff.2
          ⟨smul_ne_zero hrC_ne hv_ne, rB / rC, hpos, ?_⟩
        rw [smul_smul, div_mul_cancel₀ _ hrC_ne]
    rw [haA] at hang_zero_or_pi
    obtain ⟨_, _, _, hApi, _, _⟩ := triangle_angle_bounds T
    rcases hang_zero_or_pi with h0 | hpi
    · linarith
    · linarith
  obtain ⟨_, hdist_CA, hdist_AB⟩ := triangle_congruent_of_angles_and_side hnc_ABC
    (by
      rw [← affineIndependent_iff_not_collinear_set]
      convert T.independent using 1
      ext i; fin_cases i <;> rfl)
    haA haB haC hdist_BC
  exact ⟨A, B, C, by simpa [A] using Submodule.smul_mem _ k hAm,
    by simpa [B] using Submodule.smul_mem _ k hBm,
    by simpa [C] using Submodule.smul_mem _ k hCm,
    hAB, hBC, hCA, hdist_BC, hdist_CA, hdist_AB, haA, haB, haC⟩

/-- **Repaired Corollary 6 (genuine `Affine.Simplex` form)**: given a vertex `P₀`, three
linearly independent edge lines `P₀ + ℝ q₁`, `P₀ + ℝ q₂`, `P₀ + ℝ q₃` through `P₀`, and an acute
or right triangle `T : Affine.Triangle ℝ Euc3` whose interior angles avoid the pairwise angles
`(α, π - α)`, `(β, π - β)`, and `(γ, π - γ)` between the edge lines, there exists a genuine
nondegenerate tetrahedron `s : Affine.Simplex ℝ Euc3 3` with `s.points 0 = P₀`, edges along the
three prescribed lines, and opposite face `s.faceOpposite 0` congruent to `T`. -/
theorem exists_tetrahedron_opposite_face_congruent_of_angle_ne (P₀ : Euc3) {q₁ q₂ q₃ : Sphere2}
    (hli : LinearIndependent ℝ ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)])
    (T : Triangle ℝ Euc3)
    (hA : ∠ (T.points 2) (T.points 0) (T.points 1) ≤ Real.pi / 2)
    (hB : ∠ (T.points 0) (T.points 1) (T.points 2) ≤ Real.pi / 2)
    (hC : ∠ (T.points 1) (T.points 2) (T.points 0) ≤ Real.pi / 2)
    (hA_ne1 : ∠ (T.points 2) (T.points 0) (T.points 1) ≠ Metric.sphericalDist 1 q₂ q₃)
    (hA_ne2 : ∠ (T.points 2) (T.points 0) (T.points 1) ≠ Real.pi - Metric.sphericalDist 1 q₂ q₃)
    (hB_ne1 : ∠ (T.points 0) (T.points 1) (T.points 2) ≠ Metric.sphericalDist 1 q₃ q₁)
    (hB_ne2 : ∠ (T.points 0) (T.points 1) (T.points 2) ≠ Real.pi - Metric.sphericalDist 1 q₃ q₁)
    (hC_ne1 : ∠ (T.points 1) (T.points 2) (T.points 0) ≠ Metric.sphericalDist 1 q₁ q₂)
    (hC_ne2 : ∠ (T.points 1) (T.points 2) (T.points 0) ≠ Real.pi - Metric.sphericalDist 1 q₁ q₂) :
    ∃ s : Simplex ℝ Euc3 3,
      s.points 0 = P₀ ∧
      s.points 1 - P₀ ∈ originLine (q₁ : Euc3) ∧
      s.points 2 - P₀ ∈ originLine (q₂ : Euc3) ∧
      s.points 3 - P₀ ∈ originLine (q₃ : Euc3) ∧
      dist ((s.faceOpposite 0).points 1) ((s.faceOpposite 0).points 2) =
        dist (T.points 1) (T.points 2) ∧
      dist ((s.faceOpposite 0).points 2) ((s.faceOpposite 0).points 0) =
        dist (T.points 2) (T.points 0) ∧
      dist ((s.faceOpposite 0).points 0) ((s.faceOpposite 0).points 1) =
        dist (T.points 0) (T.points 1) ∧
      ∠ ((s.faceOpposite 0).points 2) ((s.faceOpposite 0).points 0)
          ((s.faceOpposite 0).points 1) =
        ∠ (T.points 2) (T.points 0) (T.points 1) ∧
      ∠ ((s.faceOpposite 0).points 0) ((s.faceOpposite 0).points 1)
          ((s.faceOpposite 0).points 2) =
        ∠ (T.points 0) (T.points 1) (T.points 2) ∧
      ∠ ((s.faceOpposite 0).points 1) ((s.faceOpposite 0).points 2)
          ((s.faceOpposite 0).points 0) =
        ∠ (T.points 1) (T.points 2) (T.points 0) := by
  obtain ⟨hA0, hB0, hC0, _, _, _⟩ := triangle_angle_bounds T
  have hsum := triangle_angle_sum T
  obtain ⟨A', hAm, B', hBm, C', hCm, hA_nz, hB_nz, hC_nz, hAB', hBC', hCA', haA', haB', haC'⟩ :=
    (solidNonzeroTriangleQuestion_def _ _ _ _ _ _).1
      (solidNonzeroTriangleQuestion_of_le_pi_div_two_of_angle_ne hli hA0 hB0 hC0 hsum hA hB hC
        hA_ne1 hA_ne2 hB_ne1 hB_ne2 hC_ne1 hC_ne2)
  have hd_pos : 0 < dist B' C' := dist_pos.2 hBC'
  let k : ℝ := dist (T.points 1) (T.points 2) / dist B' C'
  have hk_pos : 0 < k := div_pos (dist_pos.2 (T.independent.injective.ne (by decide))) hd_pos
  let A : Euc3 := P₀ + k • A'
  let B : Euc3 := P₀ + k • B'
  let C : Euc3 := P₀ + k • C'
  have hAB : A ≠ B := fun h ↦ hAB' (smul_right_injective Euc3 hk_pos.ne' (add_left_cancel h))
  have hBC : B ≠ C := fun h ↦ hBC' (smul_right_injective Euc3 hk_pos.ne' (add_left_cancel h))
  have hCA : C ≠ A := fun h ↦ hCA' (smul_right_injective Euc3 hk_pos.ne' (add_left_cancel h))
  have hli_sim : AffineIndependent ℝ ![P₀, A, B, C] := by
    rw [affineIndependent_four_iff]
    obtain ⟨x, hx⟩ := mem_originLine.1 hAm
    obtain ⟨y, hy⟩ := mem_originLine.1 hBm
    obtain ⟨z, hz⟩ := mem_originLine.1 hCm
    have hx0 : x ≠ 0 := fun h ↦ hA_nz (by rw [← hx, h, zero_smul])
    have hy0 : y ≠ 0 := fun h ↦ hB_nz (by rw [← hy, h, zero_smul])
    have hz0 : z ≠ 0 := fun h ↦ hC_nz (by rw [← hz, h, zero_smul])
    refine Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_
    have hsum' : c 0 • (A - P₀) + c 1 • (B - P₀) + c 2 • (C - P₀) = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    have hA_sub : A - P₀ = (k * x) • (q₁ : Euc3) := by
      change (P₀ + k • A') - P₀ = _; rw [add_sub_cancel_left, ← hx, smul_smul]
    have hB_sub : B - P₀ = (k * y) • (q₂ : Euc3) := by
      change (P₀ + k • B') - P₀ = _; rw [add_sub_cancel_left, ← hy, smul_smul]
    have hC_sub : C - P₀ = (k * z) • (q₃ : Euc3) := by
      change (P₀ + k • C') - P₀ = _; rw [add_sub_cancel_left, ← hz, smul_smul]
    rw [hA_sub, hB_sub, hC_sub, smul_smul, smul_smul, smul_smul] at hsum'
    have hc' := Fintype.linearIndependent_iff.1 hli
      ![c 0 * (k * x), c 1 * (k * y), c 2 * (k * z)]
      (by simpa [Fin.sum_univ_three, add_assoc] using hsum')
    fin_cases i
    · exact (mul_eq_zero.1 (hc' 0)).resolve_right (mul_ne_zero hk_pos.ne' hx0)
    · exact (mul_eq_zero.1 (hc' 1)).resolve_right (mul_ne_zero hk_pos.ne' hy0)
    · exact (mul_eq_zero.1 (hc' 2)).resolve_right (mul_ne_zero hk_pos.ne' hz0)
  let s : Simplex ℝ Euc3 3 := ⟨![P₀, A, B, C], hli_sim⟩
  obtain ⟨hf0, hf1, hf2⟩ := faceOpposite_zero_points_eq s
  have haA : ∠ C A B = ∠ (T.points 2) (T.points 0) (T.points 1) := by
    change InnerProductGeometry.angle (C - A) (B - A) = _
    rw [show C - A = k • (C' - A') by dsimp [C, A]; module,
      show B - A = k • (B' - A') by dsimp [B, A]; module,
      InnerProductGeometry.angle_smul_left_of_pos _ _ hk_pos,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hk_pos]
    exact haA'
  have haB : ∠ A B C = ∠ (T.points 0) (T.points 1) (T.points 2) := by
    change InnerProductGeometry.angle (A - B) (C - B) = _
    rw [show A - B = k • (A' - B') by dsimp [A, B]; module,
      show C - B = k • (C' - B') by dsimp [C, B]; module,
      InnerProductGeometry.angle_smul_left_of_pos _ _ hk_pos,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hk_pos]
    exact haB'
  have haC : ∠ B C A = ∠ (T.points 1) (T.points 2) (T.points 0) := by
    change InnerProductGeometry.angle (B - C) (A - C) = _
    rw [show B - C = k • (B' - C') by dsimp [B, C]; module,
      show A - C = k • (A' - C') by dsimp [A, C]; module,
      InnerProductGeometry.angle_smul_left_of_pos _ _ hk_pos,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hk_pos]
    exact haC'
  have hdist_BC : dist B C = dist (T.points 1) (T.points 2) := by
    rw [dist_eq_norm, show B - C = k • (B' - C') by dsimp [B, C]; module, norm_smul,
      Real.norm_of_nonneg hk_pos.le, ← dist_eq_norm, div_mul_cancel₀ _ hd_pos.ne']
  have hnc_ABC : ¬ Collinear ℝ ({A, B, C} : Set Euc3) := by
    rw [← affineIndependent_iff_not_collinear_set]
    convert hli_sim.comp_embedding ⟨![1, 2, 3], by decide⟩ using 1
    ext i; fin_cases i <;> rfl
  obtain ⟨_, hdist_CA, hdist_AB⟩ := triangle_congruent_of_angles_and_side hnc_ABC
    (by
      rw [← affineIndependent_iff_not_collinear_set]
      convert T.independent using 1
      ext i; fin_cases i <;> rfl)
    haA haB haC hdist_BC
  refine ⟨s, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [s, A] using Submodule.smul_mem _ k hAm
  · simpa [s, B] using Submodule.smul_mem _ k hBm
  · simpa [s, C] using Submodule.smul_mem _ k hCm
  · rw [hf1, hf2]; exact hdist_BC
  · rw [hf2, hf0]; exact hdist_CA
  · rw [hf0, hf1]; exact hdist_AB
  · rw [hf2, hf0, hf1]; exact haA
  · rw [hf0, hf1, hf2]; exact haB
  · rw [hf1, hf2, hf0]; exact haC

/-- **Orthogonal-Corner Acute Triangle Theorem (sharp converse to Counterexample 1)**: if three
edge lines at `P₀` are pairwise orthogonal (`α = β = γ = π / 2`), then for EVERY acute triangle
`T : Affine.Triangle ℝ Euc3` (`T.AcuteAngled`), there exists a genuine nondegenerate tetrahedron
`s : Affine.Simplex ℝ Euc3 3` with edges along those lines and opposite face `s.faceOpposite 0`
congruent to `T`. -/
theorem exists_tetrahedron_opposite_face_congruent_orthogonal_acute (P₀ : Euc3)
    {q₁ q₂ q₃ : Sphere2}
    (h₂₃ : ⟪(q₂ : Euc3), (q₃ : Euc3)⟫ = 0) (h₃₁ : ⟪(q₃ : Euc3), (q₁ : Euc3)⟫ = 0)
    (h₁₂ : ⟪(q₁ : Euc3), (q₂ : Euc3)⟫ = 0)
    (T : Triangle ℝ Euc3) (hacute : T.AcuteAngled) :
    ∃ s : Simplex ℝ Euc3 3,
      s.points 0 = P₀ ∧
      s.points 1 - P₀ ∈ originLine (q₁ : Euc3) ∧
      s.points 2 - P₀ ∈ originLine (q₂ : Euc3) ∧
      s.points 3 - P₀ ∈ originLine (q₃ : Euc3) ∧
      dist ((s.faceOpposite 0).points 1) ((s.faceOpposite 0).points 2) =
        dist (T.points 1) (T.points 2) ∧
      dist ((s.faceOpposite 0).points 2) ((s.faceOpposite 0).points 0) =
        dist (T.points 2) (T.points 0) ∧
      dist ((s.faceOpposite 0).points 0) ((s.faceOpposite 0).points 1) =
        dist (T.points 0) (T.points 1) ∧
      ∠ ((s.faceOpposite 0).points 2) ((s.faceOpposite 0).points 0)
          ((s.faceOpposite 0).points 1) =
        ∠ (T.points 2) (T.points 0) (T.points 1) ∧
      ∠ ((s.faceOpposite 0).points 0) ((s.faceOpposite 0).points 1)
          ((s.faceOpposite 0).points 2) =
        ∠ (T.points 0) (T.points 1) (T.points 2) ∧
      ∠ ((s.faceOpposite 0).points 1) ((s.faceOpposite 0).points 2)
          ((s.faceOpposite 0).points 0) =
        ∠ (T.points 1) (T.points 2) (T.points 0) := by
  have horth : Orthonormal ℝ ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)] := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> exact norm_coe_sphere2_tet _
    · fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      · exact h₁₂
      · rw [real_inner_comm]; exact h₃₁
      · rw [real_inner_comm]; exact h₁₂
      · exact h₂₃
      · exact h₃₁
      · rw [real_inner_comm]; exact h₂₃
  have hd₂₃ : Metric.sphericalDist 1 q₂ q₃ = Real.pi / 2 := by
    rw [Metric.sphericalDist_one, InnerProductGeometry.angle, norm_coe_sphere2_tet q₂,
      norm_coe_sphere2_tet q₃, one_mul, div_one, h₂₃, Real.arccos_zero]
  have hd₃₁ : Metric.sphericalDist 1 q₃ q₁ = Real.pi / 2 := by
    rw [Metric.sphericalDist_one, InnerProductGeometry.angle, norm_coe_sphere2_tet q₃,
      norm_coe_sphere2_tet q₁, one_mul, div_one, h₃₁, Real.arccos_zero]
  have hd₁₂ : Metric.sphericalDist 1 q₁ q₂ = Real.pi / 2 := by
    rw [Metric.sphericalDist_one, InnerProductGeometry.angle, norm_coe_sphere2_tet q₁,
      norm_coe_sphere2_tet q₂, one_mul, div_one, h₁₂, Real.arccos_zero]
  obtain ⟨hB_lt, hC_lt, hA_lt⟩ := Triangle.acuteAngled_iff_angle_lt.1 hacute
  have hsub : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
  exact exists_tetrahedron_opposite_face_congruent_of_angle_ne P₀ horth.linearIndependent T
    hA_lt.le hB_lt.le hC_lt.le
    (by rw [hd₂₃]; exact hA_lt.ne) (by rw [hd₂₃, hsub]; exact hA_lt.ne)
    (by rw [hd₃₁]; exact hB_lt.ne) (by rw [hd₃₁, hsub]; exact hB_lt.ne)
    (by rw [hd₁₂]; exact hC_lt.ne) (by rw [hd₁₂, hsub]; exact hC_lt.ne)

/-- **Concrete Intended-Domain Witness for Repaired Corollary 6**: on the three standard
coordinate axes at the origin (`q₁ = e₀, q₂ = e₁, q₃ = e₂`), there exists a genuine regular
tetrahedron corner `s : Affine.Simplex ℝ Euc3 3` with `s.points 0 = 0`, edges along the axes, and
an equilateral opposite face `s.faceOpposite 0` (whose interior angles are `π / 3 ≠ π / 2`). -/
theorem tetrahedron_opposite_face_equilateral_witness :
    ∃ (q₁ q₂ q₃ : Sphere2) (s : Simplex ℝ Euc3 3),
      LinearIndependent ℝ ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)] ∧
      s.points 0 = 0 ∧
      s.points 1 ∈ originLine (q₁ : Euc3) ∧
      s.points 2 ∈ originLine (q₂ : Euc3) ∧
      s.points 3 ∈ originLine (q₃ : Euc3) ∧
      (s.faceOpposite 0).Equilateral := by
  let e₀ : Euc3 := EuclideanSpace.single 0 1
  let e₁ : Euc3 := EuclideanSpace.single 1 1
  let e₂ : Euc3 := EuclideanSpace.single 2 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have he₂ : ‖e₂‖ = 1 := by simp [e₂, PiLp.norm_single]
  let q₁ : Sphere2 := ⟨e₀, mem_sphere_zero_iff_norm.2 he₀⟩
  let q₂ : Sphere2 := ⟨e₁, mem_sphere_zero_iff_norm.2 he₁⟩
  let q₃ : Sphere2 := ⟨e₂, mem_sphere_zero_iff_norm.2 he₂⟩
  have hli_sim : AffineIndependent ℝ ![0, e₀, e₁, e₂] := by
    rw [affineIndependent_four_iff]
    refine Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_
    have hsum : c 0 • e₀ + c 1 • e₁ + c 2 • e₂ = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    have hi := congrArg (fun p : Euc3 ↦ p i) hsum
    fin_cases i
    · simpa [e₀, e₁, e₂, PiLp.add_apply, PiLp.smul_apply] using hi
    · simpa [e₀, e₁, e₂, PiLp.add_apply, PiLp.smul_apply] using hi
    · simpa [e₀, e₁, e₂, PiLp.add_apply, PiLp.smul_apply] using hi
  let s : Simplex ℝ Euc3 3 := ⟨![0, e₀, e₁, e₂], hli_sim⟩
  obtain ⟨hf0, hf1, hf2⟩ := faceOpposite_zero_points_eq s
  have hdist01 : dist e₀ e₁ = Real.sqrt 2 := by
    rw [dist_eq_norm, PiLp.norm_eq_of_L2]
    simp [e₀, e₁, Fin.sum_univ_three]
    norm_num
  have hdist12 : dist e₁ e₂ = Real.sqrt 2 := by
    rw [dist_eq_norm, PiLp.norm_eq_of_L2]
    simp [e₁, e₂, Fin.sum_univ_three]
    norm_num
  have hdist20 : dist e₂ e₀ = Real.sqrt 2 := by
    rw [dist_eq_norm, PiLp.norm_eq_of_L2]
    simp [e₂, e₀, Fin.sum_univ_three]
    norm_num
  refine ⟨q₁, q₂, q₃, s, ?_, rfl,
    mem_originLine.2 ⟨1, one_smul _ _⟩,
    mem_originLine.2 ⟨1, one_smul _ _⟩,
    mem_originLine.2 ⟨1, one_smul _ _⟩,
    ⟨Real.sqrt 2, fun i j hij ↦ ?_⟩⟩
  · have hli' := affineIndependent_four_iff.1 hli_sim
    convert hli' using 1
    ext i; fin_cases i <;> simp [q₁, q₂, q₃, e₀, e₁, e₂]
  · fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    · simp [hf0, hf1, s, hdist01]
    · simp [hf0, hf2, s, (dist_comm e₀ e₂).trans hdist20]
    · simp [hf1, hf0, s, (dist_comm e₁ e₀).trans hdist01]
    · simp [hf1, hf2, s, hdist12]
    · simp [hf2, hf0, s, hdist20]
    · simp [hf2, hf1, s, (dist_comm e₂ e₁).trans hdist12]

end Papers.arxiv_2212_14017
