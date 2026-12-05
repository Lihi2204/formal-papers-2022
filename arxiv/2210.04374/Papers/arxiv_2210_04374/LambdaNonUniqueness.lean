module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. A. Ilyukhin, "The Fermat-Torricelli
   problem in the case of three-point sets in normed planes", arXiv:2210.04374,
   https://arxiv.org/abs/2210.04374. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04374.LambdaGeometry
public import Papers.arxiv_2210_04374.UniquenessCriterion

/-!
# Three-Point Fermat--Torricelli Uniqueness on $\lambda$-Normed Planes

Application of the planar uniqueness criterion to regular $2\lambda$-gon normed planes
(`LambdaNormedPlane lam hlam r hr θ₀`), formalized under standard Lean axioms:

- **Sphere and support-functional bridges**: identification of zero-type elements with polygon
  vertices (`isZeroTypeElement_lambdaNormedPlane_iff`), first-type elements with open edge
  interiors (`isFirstTypeElement_lambdaNormedPlane_iff`), and norming functionals of first-type
  elements with `edgeSupportDual` (`eq_edgeSupportDual_of_isFirstTypeElement`).
- **Exclusion of non-uniqueness conditions**: ruling out the first and second non-uniqueness
  conditions when `¬ (3 ∣ lam)` (`not_firstNonUniquenessCond_lambdaNormedPlane`,
  `not_secondNonUniquenessCond_lambdaNormedPlane`), and ruling out the third non-uniqueness
  condition for every `lam ≥ 2` (`not_thirdNonUniquenessCond_lambdaNormedPlane`).
- **Full characterization and Manhattan plane**: exact characterization of the first
  non-uniqueness condition (`firstNonUniquenessCond_lambdaNormedPlane_of_dvd`,
  `firstNonUniquenessCond_lambdaNormedPlane_iff`), the uniqueness theorem on $\lambda$-normed
  planes (`subsingleton_ftSet_three_points_lambdaNormedPlane_iff`,
  `unique_ftSet_three_points_lambdaNormedPlane_iff`), and the Manhattan plane (`lam = 2`)
  uniqueness corollary (`unique_ftSet_three_points_manhattan`).

## Main declarations

- `isZeroTypeElement_lambdaNormedPlane_iff`
- `isFirstTypeElement_lambdaNormedPlane_iff`
- `eq_edgeSupportDual_of_isFirstTypeElement`
- `not_firstNonUniquenessCond_lambdaNormedPlane`
- `not_secondNonUniquenessCond_lambdaNormedPlane`
- `not_thirdNonUniquenessCond_lambdaNormedPlane`
- `firstNonUniquenessCond_lambdaNormedPlane_of_dvd`
- `firstNonUniquenessCond_lambdaNormedPlane_iff`
- `subsingleton_ftSet_three_points_lambdaNormedPlane_iff`
- `unique_ftSet_three_points_lambdaNormedPlane_iff`
- `unique_ftSet_three_points_manhattan`

## Source correspondence

Formalizes Section 4 (Propositions 4.3, 4.4, 4.5 and Theorem 4.9) and the Manhattan-plane
uniqueness statement from Section 1 of `main.tex`
(`arXiv:2210.04374`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_04374

open Metric Set
open scoped Real RealInnerProductSpace

/-! ### Private Euclidean, trigonometric, and dual-representation helpers -/

private lemma pi_div_two_mul_mem_Ioo' {lam : ℕ} (hlam : 2 ≤ lam) :
    Real.pi / (2 * (lam : ℝ)) ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
  have hn : (4 : ℝ) ≤ 2 * (lam : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * lam)
  exact ⟨div_pos Real.pi_pos (by linarith),
    (div_lt_div_iff₀ (by linarith) two_pos).mpr (by nlinarith [Real.pi_pos])⟩

private lemma cos_pi_div_two_mul_pos' {lam : ℕ} (hlam : 2 ≤ lam) :
    0 < Real.cos (Real.pi / (2 * (lam : ℝ))) := by
  have h := pi_div_two_mul_mem_Ioo' hlam
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1, Real.pi_pos], h.2⟩

private lemma sin_pi_div_two_mul_pos' {lam : ℕ} (hlam : 2 ≤ lam) :
    0 < Real.sin (Real.pi / (2 * (lam : ℝ))) := by
  have h := pi_div_two_mul_mem_Ioo' hlam
  exact Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2, Real.pi_pos])

private lemma inner_finTwo (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_unitDir (γ : ℝ) :
    ‖(!₂[Real.cos γ, Real.sin γ] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.cos_sq_add_sin_sq]

private lemma norm_regular2LamPolygon {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) (k : Fin (2 * lam)) :
    ‖regular2LamPolygon lam r θ₀ k‖ = r / Real.cos (Real.pi / (2 * (lam : ℝ))) := by
  have hcos : 0 < Real.cos (Real.pi / (2 * (lam : ℝ))) := cos_pi_div_two_mul_pos' hlam
  have hR : 0 ≤ r / Real.cos (Real.pi / (2 * (lam : ℝ))) := div_nonneg hr.le hcos.le
  refine (sq_eq_sq₀ (norm_nonneg _) hR).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [regular2LamPolygon_apply, ↓reduceIte, Fin.reduceEq, Real.norm_eq_abs, sq_abs]
  set R : ℝ := r / Real.cos (Real.pi / (2 * (lam : ℝ)))
  set α : ℝ := θ₀ + 2 * Real.pi * (k : ℕ) / (2 * (lam : ℝ))
  calc
    (R * Real.cos α) ^ 2 + (R * Real.sin α) ^ 2 = R ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by
      ring
    _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

private lemma exists_fin_add_mul_eq_int {lam : ℕ} (hlam : 2 ≤ lam) (z : ℤ) :
    ∃ (j : Fin (2 * lam)) (q : ℤ), (z : ℝ) = (j : ℕ) + (q : ℝ) * (2 * (lam : ℝ)) := by
  have hn_pos : (0 : ℤ) < (2 * lam : ℕ) := by omega
  have hmod_nn : 0 ≤ z % (2 * lam : ℕ) := Int.emod_nonneg z hn_pos.ne'
  have hmod_lt : z % (2 * lam : ℕ) < (2 * lam : ℕ) := Int.emod_lt_of_pos z hn_pos
  refine ⟨⟨(z % (2 * lam : ℕ)).toNat, by omega⟩, z / (2 * lam : ℕ), ?_⟩
  have hj_int : ((z % (2 * lam : ℕ)).toNat : ℤ) = z % (2 * lam : ℕ) :=
    Int.toNat_of_nonneg hmod_nn
  have hdiv : z % (2 * lam : ℕ) + (z / (2 * lam : ℕ)) * (2 * lam : ℕ) = z := by
    have h := Int.emod_add_mul_ediv z (2 * lam : ℕ)
    linarith
  have hcast : ((z % (2 * lam : ℕ) : ℤ) : ℝ) +
      ((z / (2 * lam : ℕ) : ℤ) : ℝ) * (2 * (lam : ℝ)) = (z : ℝ) := by
    exact_mod_cast hdiv
  have hj_r : (((z % (2 * lam : ℕ)).toNat : ℕ) : ℝ) = ((z % (2 * lam : ℕ) : ℤ) : ℝ) := by
    exact_mod_cast hj_int
  rw [hj_r]
  exact hcast.symm

private lemma edgeOutwardNormal_mod_int {lam : ℕ} (hlam : 2 ≤ lam) (θ₀ : ℝ) (z : ℤ) :
    ∃ j : Fin (2 * lam),
      edgeOutwardNormal lam θ₀ j =
        !₂[Real.cos (θ₀ + Real.pi / (2 * (lam : ℝ)) + 2 * Real.pi * (z : ℝ) / (2 * (lam : ℝ))),
           Real.sin
             (θ₀ + Real.pi / (2 * (lam : ℝ)) + 2 * Real.pi * (z : ℝ) / (2 * (lam : ℝ)))] := by
  obtain ⟨j, q, hz_eq⟩ := exists_fin_add_mul_eq_int hlam z
  have hn_ne : (2 * (lam : ℝ)) ≠ 0 := by positivity
  have hang : θ₀ + Real.pi / (2 * (lam : ℝ)) + 2 * Real.pi * (z : ℝ) / (2 * (lam : ℝ)) =
      (θ₀ + Real.pi / (2 * (lam : ℝ)) + 2 * Real.pi * (j : ℕ) / (2 * (lam : ℝ))) +
        (q : ℝ) * (2 * Real.pi) := by
    rw [hz_eq]; field_simp [hn_ne]; ring
  refine ⟨j, ?_⟩
  ext i
  fin_cases i
  · simp [edgeOutwardNormal_apply, hang, Real.cos_add_int_mul_two_pi]
  · simp [edgeOutwardNormal_apply, hang, Real.sin_add_int_mul_two_pi]

private lemma regular2LamPolygon_mod_int {lam : ℕ} (hlam : 2 ≤ lam) (r θ₀ : ℝ) (z : ℤ) :
    ∃ j : Fin (2 * lam),
      regular2LamPolygon lam r θ₀ j =
        !₂[r / Real.cos (Real.pi / (2 * (lam : ℝ))) *
              Real.cos (θ₀ + 2 * Real.pi * (z : ℝ) / (2 * (lam : ℝ))),
           r / Real.cos (Real.pi / (2 * (lam : ℝ))) *
              Real.sin (θ₀ + 2 * Real.pi * (z : ℝ) / (2 * (lam : ℝ)))] := by
  obtain ⟨j, q, hz_eq⟩ := exists_fin_add_mul_eq_int hlam z
  have hn_ne : (2 * (lam : ℝ)) ≠ 0 := by positivity
  have hang : θ₀ + 2 * Real.pi * (z : ℝ) / (2 * (lam : ℝ)) =
      (θ₀ + 2 * Real.pi * (j : ℕ) / (2 * (lam : ℝ))) + (q : ℝ) * (2 * Real.pi) := by
    rw [hz_eq]; field_simp [hn_ne]; ring
  refine ⟨j, ?_⟩
  ext i
  fin_cases i
  · simp [regular2LamPolygon_apply, hang, Real.cos_add_int_mul_two_pi]
  · simp [regular2LamPolygon_apply, hang, Real.sin_add_int_mul_two_pi]

private lemma regular2LamPolygon_ne_finRotate {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) (k : Fin (2 * lam)) :
    regular2LamPolygon lam r θ₀ k ≠ regular2LamPolygon lam r θ₀ (finRotate (2 * lam) k) := by
  intro heq
  have hedge : (regular2LamPolygon lam r θ₀).edgeVec k = 0 := by
    rw [Polygon.edgeVec_def, vsub_eq_sub, ← heq, sub_self]
  have harea := areaForm_edgeVec_regular2LamPolygon_eq hlam r θ₀ k 0
  rw [hedge, map_zero, LinearMap.zero_apply, inner_zero_right, sub_zero] at harea
  have htan : 0 < Real.tan (Real.pi / (2 * (lam : ℝ))) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (pi_div_two_mul_mem_Ioo' hlam).1
      (pi_div_two_mul_mem_Ioo' hlam).2
  have hpos : 0 < 2 * r * Real.tan (Real.pi / (2 * (lam : ℝ))) * r := by positivity
  linarith

private lemma edge_endpoints_mem_unitSlice {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) (k : Fin (2 * lam)) :
    let a : LambdaNormedPlane lam hlam r hr θ₀ :=
      Convex.MinkowskiNormedSpace.toMinkowski _ _ (regular2LamPolygon lam r θ₀ k)
    let b : LambdaNormedPlane lam hlam r hr θ₀ :=
      Convex.MinkowskiNormedSpace.toMinkowski _ _
        (regular2LamPolygon lam r θ₀ (finRotate (2 * lam) k))
    a ≠ b ∧ a ∈ unitSlice (edgeSupportDual hlam hr θ₀ k) ∧
      b ∈ unitSlice (edgeSupportDual hlam hr θ₀ k) := by
  intro a b
  have ha_sph : a ∈ Metric.sphere (0 : LambdaNormedPlane lam hlam r hr θ₀) 1 := by
    rw [sphere_lambdaNormedPlane_eq]
    exact (regular2LamPolygon lam r θ₀).apply_mem_boundary ℝ k
  have hb_sph : b ∈ Metric.sphere (0 : LambdaNormedPlane lam hlam r hr θ₀) 1 := by
    rw [sphere_lambdaNormedPlane_eq]
    exact (regular2LamPolygon lam r θ₀).apply_mem_boundary ℝ (finRotate (2 * lam) k)
  have ha_val : edgeSupportDual hlam hr θ₀ k a = 1 :=
    (edgeSupportDual_apply_eq_one_iff hlam hr θ₀ k ha_sph).mpr (left_mem_segment ℝ _ _)
  have hb_val : edgeSupportDual hlam hr θ₀ k b = 1 :=
    (edgeSupportDual_apply_eq_one_iff hlam hr θ₀ k hb_sph).mpr (right_mem_segment ℝ _ _)
  refine ⟨fun h ↦ regular2LamPolygon_ne_finRotate hlam hr θ₀ k
      (congrArg Convex.MinkowskiNormedSpace.ofMinkowski h),
    mem_unitSlice_iff.mpr ⟨mem_sphere_zero_iff_norm.mp ha_sph, ha_val⟩,
    mem_unitSlice_iff.mpr ⟨mem_sphere_zero_iff_norm.mp hb_sph, hb_val⟩⟩

private noncomputable def dualVec {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    (φ : StrongDual ℝ (LambdaNormedPlane lam hlam r hr θ₀)) : EuclideanSpace ℝ (Fin 2) :=
  r • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
    (φ.comp (Convex.MinkowskiNormedSpace.continuousLinearEquiv (lambdaNormBall lam r θ₀)
      (isCenteredSymmetricConvexBody_lambdaNormBall hlam hr θ₀)).symm.toContinuousLinearMap)

private lemma dualVec_apply {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    (φ : StrongDual ℝ (LambdaNormedPlane lam hlam r hr θ₀))
    (x : LambdaNormedPlane lam hlam r hr θ₀) :
    φ x = r⁻¹ * ⟪dualVec hlam hr θ₀ φ, x.ofMinkowski⟫ := by
  dsimp [dualVec]
  rw [real_inner_smul_left, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  have h := InnerProductSpace.toDual_symm_apply
    (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))
    (y := φ.comp (Convex.MinkowskiNormedSpace.continuousLinearEquiv (lambdaNormBall lam r θ₀)
      (isCenteredSymmetricConvexBody_lambdaNormBall hlam hr θ₀)).symm.toContinuousLinearMap)
    (x := x.ofMinkowski)
  rw [h]
  change φ x = φ ((Convex.MinkowskiNormedSpace.continuousLinearEquiv (lambdaNormBall lam r θ₀)
    (isCenteredSymmetricConvexBody_lambdaNormBall hlam hr θ₀)).symm
      ((Convex.MinkowskiNormedSpace.continuousLinearEquiv (lambdaNormBall lam r θ₀)
        (isCenteredSymmetricConvexBody_lambdaNormBall hlam hr θ₀)) x))
  rw [ContinuousLinearEquiv.symm_apply_apply]

private lemma dualVec_add {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    (φ₁ φ₂ : StrongDual ℝ (LambdaNormedPlane lam hlam r hr θ₀)) :
    dualVec hlam hr θ₀ (φ₁ + φ₂) = dualVec hlam hr θ₀ φ₁ + dualVec hlam hr θ₀ φ₂ := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [inner_add_left]
  have h1 := dualVec_apply hlam hr θ₀ (φ₁ + φ₂)
    (Convex.MinkowskiNormedSpace.toMinkowski _ _ y)
  have h2 := dualVec_apply hlam hr θ₀ φ₁ (Convex.MinkowskiNormedSpace.toMinkowski _ _ y)
  have h3 := dualVec_apply hlam hr θ₀ φ₂ (Convex.MinkowskiNormedSpace.toMinkowski _ _ y)
  simp only [add_apply, Convex.MinkowskiNormedSpace.ofMinkowski_toMinkowski] at h1 h2 h3
  exact mul_left_cancel₀ (inv_ne_zero hr.ne') (by linarith)

private lemma dualVec_zero {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    dualVec hlam hr θ₀ 0 = 0 := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [inner_zero_left]
  have h := dualVec_apply hlam hr θ₀ 0 (Convex.MinkowskiNormedSpace.toMinkowski _ _ y)
  simp only [zero_apply, Convex.MinkowskiNormedSpace.ofMinkowski_toMinkowski] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero hr.ne')

private lemma dualVec_edgeSupportDual {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    (k : Fin (2 * lam)) :
    dualVec hlam hr θ₀ (edgeSupportDual hlam hr θ₀ k) = edgeOutwardNormal lam θ₀ k := by
  refine ext_inner_right ℝ fun y ↦ ?_
  let x : LambdaNormedPlane lam hlam r hr θ₀ :=
    Convex.MinkowskiNormedSpace.toMinkowski _ _ y
  have h1 := dualVec_apply hlam hr θ₀ (edgeSupportDual hlam hr θ₀ k) x
  rw [edgeSupportDual_apply, Convex.MinkowskiNormedSpace.ofMinkowski_toMinkowski] at h1
  exact mul_left_cancel₀ (inv_ne_zero hr.ne') h1.symm

private lemma eq_of_dualVec_eq {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    {φ₁ φ₂ : StrongDual ℝ (LambdaNormedPlane lam hlam r hr θ₀)}
    (h : dualVec hlam hr θ₀ φ₁ = dualVec hlam hr θ₀ φ₂) : φ₁ = φ₂ := by
  ext x
  rw [dualVec_apply hlam hr θ₀ φ₁ x, dualVec_apply hlam hr θ₀ φ₂ x, h]

/-! ### Bridge lemmas on `LambdaNormedPlane` -/

/-- A point `u` of `LambdaNormedPlane lam hlam r hr θ₀` is a zero-type element if and only if
`u.ofMinkowski` is a vertex of `regular2LamPolygon lam r θ₀`. -/
theorem isZeroTypeElement_lambdaNormedPlane_iff {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) {u : LambdaNormedPlane lam hlam r hr θ₀} :
    IsZeroTypeElement u ↔ u.ofMinkowski ∈ (regular2LamPolygon lam r θ₀).vertexSet := by
  have : Nontrivial (LambdaNormedPlane lam hlam r hr θ₀) :=
    Module.nontrivial_of_finrank_eq_succ
      (Fact.out : Module.finrank ℝ (LambdaNormedPlane lam hlam r hr θ₀) = 2)
  rw [isZeroTypeElement_iff_mem_extremePoints, extremePoints_ball_lambdaNormedPlane_eq]
  rfl

/-- A point `u` of `LambdaNormedPlane lam hlam r hr θ₀` is a first-type element if and only if
`u.ofMinkowski` lies in the open edge segment between two consecutive vertices of
`regular2LamPolygon lam r θ₀`. -/
theorem isFirstTypeElement_lambdaNormedPlane_iff {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) {u : LambdaNormedPlane lam hlam r hr θ₀} :
    IsFirstTypeElement u ↔
      ∃ k : Fin (2 * lam), u.ofMinkowski ∈
        openSegment ℝ (regular2LamPolygon lam r θ₀ k)
          (regular2LamPolygon lam r θ₀ (finRotate (2 * lam) k)) := by
  constructor
  · intro hu
    rcases mem_openSegment_or_vertex_of_mem_sphere hlam hr θ₀ hu.mem_sphere with
      ⟨k, hk⟩ | hopen
    · exfalso
      have hz : IsZeroTypeElement u :=
        (isZeroTypeElement_lambdaNormedPlane_iff hlam hr θ₀).mpr ⟨k, hk.symm⟩
      exact hu.not_isZeroTypeElement hz
    · exact hopen
  · rintro ⟨k, hu_open⟩
    obtain ⟨hab, ha_sl, hb_sl⟩ := edge_endpoints_mem_unitSlice hlam hr θ₀ k
    rcases hu_open with ⟨s, t, hs, ht, hst, hcomb⟩
    have hu_seg : u ∈ openSegment ℝ
        (Convex.MinkowskiNormedSpace.toMinkowski _ _ (regular2LamPolygon lam r θ₀ k))
        (Convex.MinkowskiNormedSpace.toMinkowski _ _
          (regular2LamPolygon lam r θ₀ (finRotate (2 * lam) k))) :=
      ⟨s, t, hs, ht, hst, Convex.MinkowskiNormedSpace.ext hcomb⟩
    exact (isFirstTypeElement_of_mem_openSegment_unitSlice (norm_edgeSupportDual hlam hr θ₀ k)
      hab ha_sl hb_sl hu_seg).1

/-- Every norming functional of a first-type element in `LambdaNormedPlane lam hlam r hr θ₀`
equals `edgeSupportDual hlam hr θ₀ k` for some edge index `k`. -/
theorem eq_edgeSupportDual_of_isFirstTypeElement {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) {u : LambdaNormedPlane lam hlam r hr θ₀}
    {φ : StrongDual ℝ (LambdaNormedPlane lam hlam r hr θ₀)}
    (hu : IsFirstTypeElement u) (hφ : IsNormingFunctional φ u) :
    ∃ k : Fin (2 * lam), φ = edgeSupportDual hlam hr θ₀ k := by
  obtain ⟨k, hu_open⟩ := (isFirstTypeElement_lambdaNormedPlane_iff hlam hr θ₀).mp hu
  have hφu : φ u = 1 := hφ.2.trans (mem_sphere_zero_iff_norm.mp hu.mem_sphere)
  exact ⟨k, eq_edgeSupportDual_of_mem_openSegment hlam hr θ₀ hu.mem_sphere hu_open hφ.1 hφu⟩

/-! ### Exclusion of the three non-uniqueness conditions -/

/-- When `¬ (3 ∣ lam)`, the $\lambda$-normed plane does not satisfy the first non-uniqueness
condition. -/
theorem not_firstNonUniquenessCond_lambdaNormedPlane {lam : ℕ} (hlam : 2 ≤ lam)
    (hlam3 : ¬ (3 ∣ lam)) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    ¬ FirstNonUniquenessCond (LambdaNormedPlane lam hlam r hr θ₀) := by
  rintro ⟨u₁, u₂, u₃, hf₁, hf₂, hf₃, _, _, _, φ₁, φ₂, φ₃, hφ₁, hφ₂, hφ₃, _, _, _, hsum⟩
  obtain ⟨k₁, rfl⟩ := eq_edgeSupportDual_of_isFirstTypeElement hlam hr θ₀ hf₁ hφ₁
  obtain ⟨k₂, rfl⟩ := eq_edgeSupportDual_of_isFirstTypeElement hlam hr θ₀ hf₂ hφ₂
  obtain ⟨k₃, rfl⟩ := eq_edgeSupportDual_of_isFirstTypeElement hlam hr θ₀ hf₃ hφ₃
  have hv_sum : edgeOutwardNormal lam θ₀ k₁ + edgeOutwardNormal lam θ₀ k₂ +
      edgeOutwardNormal lam θ₀ k₃ = 0 := by
    have h := congrArg (dualVec hlam hr θ₀) hsum
    simpa [dualVec_add, dualVec_zero, dualVec_edgeSupportDual] using h
  have hinner : ⟪edgeOutwardNormal lam θ₀ k₁, edgeOutwardNormal lam θ₀ k₂⟫ = -(1 / 2) := by
    have h := inner_eq_neg_half_mul_sq_of_equal_norm_sum_eq_zero
      (norm_edgeOutwardNormal lam θ₀ k₁) (norm_edgeOutwardNormal lam θ₀ k₂)
      (norm_edgeOutwardNormal lam θ₀ k₃) hv_sum
    linarith
  have hlam_ne : (lam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinner_cos : ⟪edgeOutwardNormal lam θ₀ k₁, edgeOutwardNormal lam θ₀ k₂⟫ =
      Real.cos (Real.pi * ((k₁ : ℤ) - (k₂ : ℤ)) / (lam : ℝ)) := by
    rw [inner_finTwo]
    simp only [edgeOutwardNormal_apply, ↓reduceIte, Fin.reduceEq]
    rw [← Real.cos_sub]
    congr 1
    push_cast
    field_simp [hlam_ne]
    ring
  have hcos_eq : Real.cos (Real.pi * ((k₁ : ℤ) - (k₂ : ℤ)) / (lam : ℝ)) =
      Real.cos (2 * Real.pi / 3) := by
    rw [← hinner_cos, hinner, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  obtain ⟨m, hm | hm⟩ := Real.cos_eq_cos_iff.mp hcos_eq
  · have hmul : 2 * (lam : ℝ) =
        6 * (m : ℝ) * (lam : ℝ) + 3 * (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) := by
      have h1 := congrArg (fun t ↦ t * (3 * (lam : ℝ) / Real.pi)) hm
      have hL : 2 * Real.pi / 3 * (3 * (lam : ℝ) / Real.pi) = 2 * (lam : ℝ) := by
        field_simp [Real.pi_ne_zero, hlam_ne]
      have hR : ((m : ℝ) * (2 * Real.pi) + Real.pi * ((k₁ : ℤ) - (k₂ : ℤ)) / (lam : ℝ)) *
          (3 * (lam : ℝ) / Real.pi) =
          6 * (m : ℝ) * (lam : ℝ) + 3 * (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) := by
        push_cast; field_simp [Real.pi_ne_zero, hlam_ne]; ring
      linarith
    have hint : 2 * (lam : ℤ) = 6 * m * (lam : ℤ) + 3 * ((k₁ : ℤ) - (k₂ : ℤ)) := by
      exact_mod_cast hmul
    exact hlam3 (Int.ofNat_dvd.mp
      ⟨(lam : ℤ) - (2 * m * (lam : ℤ) + ((k₁ : ℤ) - (k₂ : ℤ))), by linear_combination -hint⟩)
  · have hmul : 2 * (lam : ℝ) =
        6 * (m : ℝ) * (lam : ℝ) - 3 * (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) := by
      have h1 := congrArg (fun t ↦ t * (3 * (lam : ℝ) / Real.pi)) hm
      have hL : 2 * Real.pi / 3 * (3 * (lam : ℝ) / Real.pi) = 2 * (lam : ℝ) := by
        field_simp [Real.pi_ne_zero, hlam_ne]
      have hR : ((m : ℝ) * (2 * Real.pi) - Real.pi * ((k₁ : ℤ) - (k₂ : ℤ)) / (lam : ℝ)) *
          (3 * (lam : ℝ) / Real.pi) =
          6 * (m : ℝ) * (lam : ℝ) - 3 * (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) := by
        push_cast; field_simp [Real.pi_ne_zero, hlam_ne]; ring
      linarith
    have hint : 2 * (lam : ℤ) = 6 * m * (lam : ℤ) - 3 * ((k₁ : ℤ) - (k₂ : ℤ)) := by
      exact_mod_cast hmul
    exact hlam3 (Int.ofNat_dvd.mp
      ⟨(lam : ℤ) - (2 * m * (lam : ℤ) - ((k₁ : ℤ) - (k₂ : ℤ))), by linear_combination -hint⟩)

private lemma arccos_half_cos_eq_arctan {n : ℕ} (hn : 2 < n) :
    Real.arccos ((1 / 2) * Real.cos (Real.pi / (n : ℝ))) =
      Real.arctan (Real.sqrt (4 * Real.tan (Real.pi / (n : ℝ)) ^ 2 + 3)) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hpi_n_pos : 0 < Real.pi / n := div_pos Real.pi_pos hn_pos
  have hpi_n_lt : Real.pi / n < Real.pi / 2 :=
    (div_lt_div_iff₀ hn_pos two_pos).mpr (by nlinarith [Real.pi_pos])
  set c : ℝ := Real.cos (Real.pi / n)
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hpi_n_lt⟩
  have hc_le : c ≤ 1 := Real.cos_le_one _
  set t : ℝ := Real.arccos ((1 / 2) * c)
  have hcost : Real.cos t = (1 / 2) * c := Real.cos_arccos (by linarith) (by linarith)
  have ht_pos : 0 < t := by
    refine lt_of_le_of_ne (Real.arccos_nonneg _) fun h ↦ ?_
    have h1 := congrArg Real.cos h
    rw [Real.cos_zero, hcost] at h1
    linarith
  have ht_lt : t < Real.pi / 2 := by
    have h := Real.arccos_lt_arccos (by linarith) (by linarith : (0 : ℝ) < (1 / 2) * c)
      (by linarith)
    rwa [Real.arccos_zero] at h
  have htan_pos : 0 < Real.tan t := Real.tan_pos_of_pos_of_lt_pi_div_two ht_pos ht_lt
  have htan_sq : Real.tan t ^ 2 = 4 * Real.tan (Real.pi / n) ^ 2 + 3 := by
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have hsint : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by linarith [Real.cos_sq_add_sin_sq t]
    have hsin_n : Real.sin (Real.pi / n) ^ 2 = 1 - c ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq (Real.pi / n)]
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_pow, div_pow, hsint, hsin_n, hcost]
    change (1 - (1 / 2 * c) ^ 2) / (1 / 2 * c) ^ 2 = 4 * ((1 - c ^ 2) / c ^ 2) + 3
    field_simp [hc_ne]
    ring
  have htan_eq : Real.tan t = Real.sqrt (4 * Real.tan (Real.pi / n) ^ 2 + 3) := by
    rw [← htan_sq, Real.sqrt_sq htan_pos.le]
  rw [← htan_eq, Real.arctan_tan (by linarith [Real.pi_pos]) ht_lt]

/-- When `¬ (3 ∣ lam)`, the $\lambda$-normed plane does not satisfy the second non-uniqueness
condition. -/
theorem not_secondNonUniquenessCond_lambdaNormedPlane {lam : ℕ} (hlam : 2 ≤ lam)
    (hlam3 : ¬ (3 ∣ lam)) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    ¬ SecondNonUniquenessCond (LambdaNormedPlane lam hlam r hr θ₀) := by
  rintro ⟨u₁, u₂, u₃, hf₁, hf₂, hz₃, _, _, hu₃_sph, φ₁, φ₂, φ₃, hφ₁, hφ₂, hφ₃, _, _, hsing₃, hsum⟩
  obtain ⟨k₁, rfl⟩ := eq_edgeSupportDual_of_isFirstTypeElement hlam hr θ₀ hf₁ hφ₁
  obtain ⟨k₂, rfl⟩ := eq_edgeSupportDual_of_isFirstTypeElement hlam hr θ₀ hf₂ hφ₂
  set v₁ := edgeOutwardNormal lam θ₀ k₁
  set v₂ := edgeOutwardNormal lam θ₀ k₂
  set w₃ := dualVec hlam hr θ₀ φ₃
  have hw₃_eq : w₃ = -(v₁ + v₂) := by
    have h := congrArg (dualVec hlam hr θ₀) hsum
    simp only [dualVec_add, dualVec_zero, dualVec_edgeSupportDual] at h
    exact eq_neg_of_add_eq_zero_right h
  have hw₃_ne : w₃ ≠ 0 := by
    intro h0
    have hφ3_0 : φ₃ = 0 := eq_of_dualVec_eq hlam hr θ₀ (h0.trans (dualVec_zero hlam hr θ₀).symm)
    have hn := hφ₃.1
    rw [hφ3_0, norm_zero] at hn
    norm_num at hn
  have hn_ne : (2 * (lam : ℝ)) ≠ 0 := by positivity
  set α₁ : ℝ := θ₀ + Real.pi / (2 * (lam : ℝ)) + 2 * Real.pi * (k₁ : ℕ) / (2 * (lam : ℝ))
  set α₂ : ℝ := θ₀ + Real.pi / (2 * (lam : ℝ)) + 2 * Real.pi * (k₂ : ℕ) / (2 * (lam : ℝ))
  set μ : ℝ := θ₀ + Real.pi / (2 * (lam : ℝ)) +
    Real.pi * (((k₁ : ℕ) + (k₂ : ℕ) : ℕ) : ℝ) / (2 * (lam : ℝ))
  set δ : ℝ := Real.pi * (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) / (2 * (lam : ℝ))
  have hα₁ : α₁ = μ + δ := by dsimp [α₁, μ, δ]; push_cast; field_simp [hn_ne]; ring
  have hα₂ : α₂ = μ - δ := by dsimp [α₂, μ, δ]; push_cast; field_simp [hn_ne]; ring
  set s : ℝ := -2 * Real.cos δ
  have hw₃_smul : w₃ = s • !₂[Real.cos μ, Real.sin μ] := by
    rw [hw₃_eq]
    ext i
    fin_cases i
    · change -(Real.cos α₁ + Real.cos α₂) = s * Real.cos μ
      rw [hα₁, hα₂, Real.cos_add, Real.cos_sub]
      dsimp [s]; ring
    · change -(Real.sin α₁ + Real.sin α₂) = s * Real.sin μ
      rw [hα₁, hα₂, Real.sin_add, Real.sin_sub]
      dsimp [s]; ring
  have hs_ne : s ≠ 0 := fun h0 ↦ hw₃_ne (by rw [hw₃_smul, h0, zero_smul])
  let σ : ℕ := if 0 < s then 0 else 1
  let L : ℝ := |s|
  have hL_pos : 0 < L := abs_pos.mpr hs_ne
  have hL_cos : L = 2 * |Real.cos δ| := by
    dsimp [L, s]
    rw [abs_mul, abs_neg, abs_of_pos two_pos]
  set γ : ℝ := μ + (σ : ℕ) * Real.pi
  have hw₃_dir : w₃ = L • !₂[Real.cos γ, Real.sin γ] := by
    rw [hw₃_smul]
    ext i
    dsimp [L, γ, σ]
    split_ifs with hs_pos
    · simp only [Nat.cast_zero, zero_mul, add_zero, abs_of_pos hs_pos]
    · have hs_neg : s < 0 := lt_of_le_of_ne (not_lt.mp hs_pos) hs_ne
      fin_cases i <;>
        simp [abs_of_neg hs_neg, Real.cos_add_pi, Real.sin_add_pi]
  let S : ℕ := (k₁ : ℕ) + (k₂ : ℕ) + 2 * lam * σ
  have hγ_S : γ = θ₀ + Real.pi / (2 * (lam : ℝ)) + Real.pi * (S : ℝ) / (2 * (lam : ℝ)) := by
    dsimp [γ, μ, S]; push_cast; field_simp [hn_ne]; ring
  rcases Nat.even_or_odd S with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hγ_edge : γ = θ₀ + Real.pi / (2 * (lam : ℝ)) +
        2 * Real.pi * ((q : ℤ) : ℝ) / (2 * (lam : ℝ)) := by
      rw [hγ_S, hq]; push_cast; ring
    obtain ⟨j, hj⟩ := edgeOutwardNormal_mod_int hlam θ₀ (q : ℤ)
    have hw₃_j : w₃ = L • edgeOutwardNormal lam θ₀ j := by rw [hw₃_dir, hj, ← hγ_edge]
    have hφ₃_eq : φ₃ = L • edgeSupportDual hlam hr θ₀ j := by
      ext x
      rw [dualVec_apply hlam hr θ₀ φ₃ x, show dualVec hlam hr θ₀ φ₃ = w₃ from rfl, hw₃_j,
        real_inner_smul_left, smul_apply, smul_eq_mul, edgeSupportDual_apply]
      ring
    have hL_one : L = 1 := by
      have hn := hφ₃.1
      rw [hφ₃_eq, norm_smul, Real.norm_of_nonneg hL_pos.le,
        norm_edgeSupportDual hlam hr θ₀ j, mul_one] at hn
      exact hn
    rw [hL_one, one_smul] at hφ₃_eq
    obtain ⟨hab, ha_sl, hb_sl⟩ := edge_endpoints_mem_unitSlice hlam hr θ₀ j
    rw [← hφ₃_eq, hsing₃ hz₃, Set.mem_singleton_iff] at ha_sl hb_sl
    exact hab (ha_sl.trans hb_sl.symm)
  · have hγ_vert : γ = θ₀ + 2 * Real.pi * (((q + 1 : ℕ) : ℤ) : ℝ) / (2 * (lam : ℝ)) := by
      rw [hγ_S, hq]; push_cast; ring
    obtain ⟨j, hj⟩ := regular2LamPolygon_mod_int hlam r θ₀ (q + 1 : ℤ)
    have hcos_pos : 0 < Real.cos (Real.pi / (2 * (lam : ℝ))) := cos_pi_div_two_mul_pos' hlam
    set R : ℝ := r / Real.cos (Real.pi / (2 * (lam : ℝ)))
    have hvj_eq : regular2LamPolygon lam r θ₀ j = R • !₂[Real.cos γ, Real.sin γ] := by
      rw [hj]
      ext i
      fin_cases i <;> simp [R, hγ_vert]
    have hL_le : L ≤ Real.cos (Real.pi / (2 * (lam : ℝ))) := by
      let vj : LambdaNormedPlane lam hlam r hr θ₀ :=
        Convex.MinkowskiNormedSpace.toMinkowski _ _ (regular2LamPolygon lam r θ₀ j)
      have hvj_sph : vj ∈ Metric.sphere (0 : LambdaNormedPlane lam hlam r hr θ₀) 1 := by
        rw [sphere_lambdaNormedPlane_eq]
        exact (regular2LamPolygon lam r θ₀).apply_mem_boundary ℝ j
      have hval_le : φ₃ vj ≤ 1 :=
        (hφ₃.apply_le_norm vj).trans_eq (mem_sphere_zero_iff_norm.mp hvj_sph)
      have hval_eq : φ₃ vj = L / Real.cos (Real.pi / (2 * (lam : ℝ))) := by
        rw [dualVec_apply hlam hr θ₀ φ₃ vj, Convex.MinkowskiNormedSpace.ofMinkowski_toMinkowski,
          show dualVec hlam hr θ₀ φ₃ = w₃ from rfl, hw₃_dir, hvj_eq, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq, norm_unitDir, one_pow, mul_one]
        dsimp [R]
        field_simp [hr.ne', hcos_pos.ne']
      rw [hval_eq, div_le_one hcos_pos] at hval_le
      exact hval_le
    have hL_ge : Real.cos (Real.pi / (2 * (lam : ℝ))) ≤ L := by
      obtain ⟨m, hm⟩ := (isZeroTypeElement_lambdaNormedPlane_iff hlam hr θ₀).mp hz₃
      have hu3_norm : ‖u₃.ofMinkowski‖ = R := by
        rw [← hm]; exact norm_regular2LamPolygon hlam hr θ₀ m
      have hw3_norm : ‖w₃‖ = L := by
        rw [hw₃_dir, norm_smul, Real.norm_of_nonneg hL_pos.le, norm_unitDir, mul_one]
      have h1 : (1 : ℝ) ≤ L / Real.cos (Real.pi / (2 * (lam : ℝ))) := by
        calc (1 : ℝ) = φ₃ u₃ := (hφ₃.2.trans (mem_sphere_zero_iff_norm.mp hu₃_sph)).symm
          _ = r⁻¹ * ⟪w₃, u₃.ofMinkowski⟫ := dualVec_apply hlam hr θ₀ φ₃ u₃
          _ ≤ r⁻¹ * (‖w₃‖ * ‖u₃.ofMinkowski‖) :=
              mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (inv_nonneg.mpr hr.le)
          _ = L / Real.cos (Real.pi / (2 * (lam : ℝ))) := by
              rw [hw3_norm, hu3_norm]; dsimp [R]; field_simp [hr.ne', hcos_pos.ne']
      exact (one_le_div hcos_pos).mp h1
    have hL_eq : L = Real.cos (Real.pi / (2 * (lam : ℝ))) := le_antisymm hL_le hL_ge
    set t : ℝ := Real.arccos ((1 / 2) * Real.cos (Real.pi / ((2 * lam : ℕ) : ℝ)))
    have ht_eq : t =
        Real.arctan (Real.sqrt (4 * Real.tan (Real.pi / ((2 * lam : ℕ) : ℝ)) ^ 2 + 3)) :=
      arccos_half_cos_eq_arctan (by omega : 2 < 2 * lam)
    have hcost : Real.cos t = |Real.cos δ| := by
      have h1 : Real.cos t = (1 / 2) * Real.cos (Real.pi / ((2 * lam : ℕ) : ℝ)) := by
        have hc_le : Real.cos (Real.pi / ((2 * lam : ℕ) : ℝ)) ≤ 1 := Real.cos_le_one _
        have hc_pos : 0 < Real.cos (Real.pi / ((2 * lam : ℕ) : ℝ)) := by simpa using hcos_pos
        exact Real.cos_arccos (by linarith) (by linarith)
      rw [h1]
      have hcast : Real.cos (Real.pi / ((2 * lam : ℕ) : ℝ)) = L := by
        rw [hL_eq]; push_cast; rfl
      rw [hcast, hL_cos]
      ring
    have hex_d : ∃ d : ℤ, Real.cos t = Real.cos ((d : ℝ) * Real.pi / ((2 * lam : ℕ) : ℝ)) := by
      rcases abs_cases (Real.cos δ) with ⟨habs, _⟩ | ⟨habs, _⟩
      · refine ⟨(k₁ : ℤ) - (k₂ : ℤ), ?_⟩
        rw [hcost, habs]
        dsimp [δ]; push_cast; ring_nf
      · refine ⟨(k₁ : ℤ) - (k₂ : ℤ) + (2 * lam : ℕ), ?_⟩
        rw [hcost, habs, ← Real.cos_add_pi]
        congr 1
        dsimp [δ]; push_cast; field_simp [hn_ne]
    obtain ⟨d, hd⟩ := hex_d
    obtain ⟨m, hm | hm⟩ := Real.cos_eq_cos_iff.mp hd
    · refine not_exists_int_mul_pi_div_eq_arctan (by omega : 2 < 2 * lam)
        (by omega : ¬ (3 ∣ 2 * lam)) ⟨d - 2 * m * (2 * lam : ℕ), ?_⟩
      rw [← ht_eq]
      have h1 : t = (d : ℝ) * Real.pi / ((2 * lam : ℕ) : ℝ) - (m : ℝ) * (2 * Real.pi) := by
        linarith
      rw [h1]; push_cast; field_simp [hn_ne]
    · refine not_exists_int_mul_pi_div_eq_arctan (by omega : 2 < 2 * lam)
        (by omega : ¬ (3 ∣ 2 * lam)) ⟨2 * m * (2 * lam : ℕ) - d, ?_⟩
      rw [← ht_eq]
      have h1 : t = (m : ℝ) * (2 * Real.pi) - (d : ℝ) * Real.pi / ((2 * lam : ℕ) : ℝ) := by
        linarith
      rw [h1]; push_cast; field_simp [hn_ne]

/-- No $\lambda$-normed plane (`2 ≤ lam`) satisfies the third non-uniqueness condition. -/
theorem not_thirdNonUniquenessCond_lambdaNormedPlane {lam : ℕ} (hlam : 2 ≤ lam)
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    ¬ ThirdNonUniquenessCond (LambdaNormedPlane lam hlam r hr θ₀) := by
  rintro ⟨u₁, u₂, u₃, hf₁, hz₂, hz₃, hneg, _, hu₂_sph, hu₃_sph,
    φ₁, φ₂, φ₃, hφ₁, hφ₂, hφ₃, _, hsing₂, hsing₃, hsum⟩
  obtain ⟨k, rfl⟩ := eq_edgeSupportDual_of_isFirstTypeElement hlam hr θ₀ hf₁ hφ₁
  obtain ⟨m, hm⟩ := (isZeroTypeElement_lambdaNormedPlane_iff hlam hr θ₀).mp hz₂
  set v₁ := edgeOutwardNormal lam θ₀ k
  set w₂ := dualVec hlam hr θ₀ φ₂
  set w₃ := dualVec hlam hr θ₀ φ₃
  have hw_sum : w₂ + w₃ = -v₁ := by
    have h := congrArg (dualVec hlam hr θ₀) hsum
    simp only [dualVec_add, dualVec_zero, dualVec_edgeSupportDual] at h
    exact eq_neg_of_add_eq_zero_right (by abel_nf at h ⊢; exact h)
  have hφ1_u2 : edgeSupportDual hlam hr θ₀ k u₂ = 0 := by
    have h0 : (edgeSupportDual hlam hr θ₀ k + φ₂ + φ₃) u₂ = 0 := by rw [hsum, zero_apply]
    simp only [add_apply] at h0
    have h2 : φ₂ u₂ = 1 := hφ₂.2.trans (mem_sphere_zero_iff_norm.mp hu₂_sph)
    have h3 : φ₃ u₂ = -1 := by
      have h3' : φ₃ u₃ = 1 := hφ₃.2.trans (mem_sphere_zero_iff_norm.mp hu₃_sph)
      rw [hneg, map_neg] at h3'
      linarith
    linarith
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * (lam : ℝ))) := cos_pi_div_two_mul_pos' hlam
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (lam : ℝ))) := sin_pi_div_two_mul_pos' hlam
  set δ : ℝ := Real.pi / (2 * (lam : ℝ))
  set R : ℝ := r / Real.cos δ
  have hR_pos : 0 < R := div_pos hr hcos_pos
  set β : ℝ := θ₀ + Real.pi / (2 * (lam : ℝ)) + 2 * Real.pi * (k : ℕ) / (2 * (lam : ℝ))
  set α : ℝ := θ₀ + 2 * Real.pi * (m : ℕ) / (2 * (lam : ℝ))
  have hinner0 : ⟪v₁, regular2LamPolygon lam r θ₀ m⟫ = 0 := by
    rw [edgeSupportDual_apply, ← hm] at hφ1_u2
    exact (mul_eq_zero.mp hφ1_u2).resolve_left (inv_ne_zero hr.ne')
  have hcos_zero : Real.cos (β - α) = 0 := by
    have h1 : ⟪v₁, regular2LamPolygon lam r θ₀ m⟫ = R * Real.cos (β - α) := by
      rw [inner_finTwo]
      simp only [v₁, edgeOutwardNormal_apply, regular2LamPolygon_apply, ↓reduceIte, Fin.reduceEq]
      change Real.cos β * (R * Real.cos α) + Real.sin β * (R * Real.sin α) = R * Real.cos (β - α)
      rw [Real.cos_sub]
      ring
    rw [h1] at hinner0
    exact (mul_eq_zero.mp hinner0).resolve_left hR_pos.ne'
  have hsix_le : 6 ≤ 2 * lam := by
    obtain ⟨q, hq⟩ := Real.cos_eq_zero_iff.mp hcos_zero
    have hlam_ne : (lam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hba : β - α = Real.pi * (2 * ((k : ℤ) - (m : ℤ)) + 1) / (2 * (lam : ℝ)) := by
      dsimp [β, α]; push_cast; field_simp [hlam_ne]; ring
    rw [hba] at hq
    have hmul : ((2 * ((k : ℤ) - (m : ℤ)) + 1 : ℤ) : ℝ) =
        (((2 * q + 1) * (lam : ℤ) : ℤ) : ℝ) := by
      have h1 := congrArg (fun t ↦ t * (2 * (lam : ℝ) / Real.pi)) hq
      have hL : Real.pi * (2 * ((k : ℤ) - (m : ℤ)) + 1) / (2 * (lam : ℝ)) *
          (2 * (lam : ℝ) / Real.pi) = ((2 * ((k : ℤ) - (m : ℤ)) + 1 : ℤ) : ℝ) := by
        push_cast; field_simp [Real.pi_ne_zero, hlam_ne]
      have hR : ((2 * (q : ℝ) + 1) * Real.pi / 2) * (2 * (lam : ℝ) / Real.pi) =
          (((2 * q + 1) * (lam : ℤ) : ℤ) : ℝ) := by
        push_cast; field_simp [Real.pi_ne_zero]
      linarith
    have hint : 2 * ((k : ℤ) - (m : ℤ)) + 1 = (2 * q + 1) * (lam : ℤ) := by
      exact_mod_cast hmul
    have hnot2 : ¬ (2 ∣ lam) := by
      rintro ⟨t, ht⟩
      have ht' : (lam : ℤ) = 2 * (t : ℤ) := by exact_mod_cast ht
      rw [ht'] at hint
      set M : ℤ := (2 * q + 1) * (t : ℤ)
      have h2M : (2 * q + 1) * (2 * (t : ℤ)) = 2 * M := by dsimp [M]; ring
      rw [h2M] at hint
      omega
    omega
  set σ : ℝ := Real.sin (β - α)
  have hσ_sq : σ ^ 2 = 1 := by
    have h := Real.cos_sq_add_sin_sq (β - α)
    rw [hcos_zero] at h
    linarith
  have hσ_cases : σ = 1 ∨ σ = -1 := sq_eq_one_iff.mp hσ_sq
  have hv1_perp : v₁ = σ • !₂[-Real.sin α, Real.cos α] := by
    have hβ_eq : β = α + (β - α) := by ring
    ext i
    fin_cases i
    · change edgeOutwardNormal lam θ₀ k 0 = σ * -Real.sin α
      rw [edgeOutwardNormal_apply]; simp only [↓reduceIte]
      change Real.cos β = σ * -Real.sin α
      rw [hβ_eq, Real.cos_add, hcos_zero]; dsimp [σ]; ring
    · change edgeOutwardNormal lam θ₀ k 1 = σ * Real.cos α
      rw [edgeOutwardNormal_apply]; simp only [Fin.reduceEq, ↓reduceIte]
      change Real.sin β = σ * Real.cos α
      rw [hβ_eq, Real.sin_add, hcos_zero]; dsimp [σ]; ring
  have hperp_eq : (!₂[-Real.sin α, Real.cos α] : EuclideanSpace ℝ (Fin 2)) = σ • v₁ := by
    rw [hv1_perp, smul_smul, ← sq, hσ_sq, one_smul]
  have hsmul_step : (σ * R * Real.sin (2 * δ)) • v₁ =
      (R * Real.sin (2 * δ)) • !₂[-Real.sin α, Real.cos α] := by
    rw [hperp_eq, smul_smul]; congr 1; ring
  obtain ⟨m_pos, hm_pos⟩ := regular2LamPolygon_mod_int hlam r θ₀ ((m : ℤ) + 1)
  obtain ⟨m_neg, hm_neg⟩ := regular2LamPolygon_mod_int hlam r θ₀ ((m : ℤ) - 1)
  have hstep_pos : regular2LamPolygon lam r θ₀ m_pos =
      Real.cos (2 * δ) • regular2LamPolygon lam r θ₀ m + (σ * R * Real.sin (2 * δ)) • v₁ := by
    have hang : θ₀ + 2 * Real.pi * (((m : ℤ) + 1 : ℤ) : ℝ) / (2 * (lam : ℝ)) = α + 2 * δ := by
      dsimp [α, δ]; push_cast; ring
    rw [hm_pos, hang, hsmul_step]
    ext i
    fin_cases i
    · change R * Real.cos (α + 2 * δ) =
        Real.cos (2 * δ) * (regular2LamPolygon lam r θ₀ m 0) +
          R * Real.sin (2 * δ) * -Real.sin α
      rw [regular2LamPolygon_apply]; simp only [↓reduceIte]
      change R * Real.cos (α + 2 * δ) =
        Real.cos (2 * δ) * (R * Real.cos α) + R * Real.sin (2 * δ) * -Real.sin α
      rw [Real.cos_add]; ring
    · change R * Real.sin (α + 2 * δ) =
        Real.cos (2 * δ) * (regular2LamPolygon lam r θ₀ m 1) +
          R * Real.sin (2 * δ) * Real.cos α
      rw [regular2LamPolygon_apply]; simp only [Fin.reduceEq, ↓reduceIte]
      change R * Real.sin (α + 2 * δ) =
        Real.cos (2 * δ) * (R * Real.sin α) + R * Real.sin (2 * δ) * Real.cos α
      rw [Real.sin_add]; ring
  have hstep_neg : regular2LamPolygon lam r θ₀ m_neg =
      Real.cos (2 * δ) • regular2LamPolygon lam r θ₀ m - (σ * R * Real.sin (2 * δ)) • v₁ := by
    have hang : θ₀ + 2 * Real.pi * (((m : ℤ) - 1 : ℤ) : ℝ) / (2 * (lam : ℝ)) = α - 2 * δ := by
      dsimp [α, δ]; push_cast; ring
    rw [hm_neg, hang, hsmul_step]
    ext i
    fin_cases i
    · change R * Real.cos (α - 2 * δ) =
        Real.cos (2 * δ) * (regular2LamPolygon lam r θ₀ m 0) -
          R * Real.sin (2 * δ) * -Real.sin α
      rw [regular2LamPolygon_apply]; simp only [↓reduceIte]
      change R * Real.cos (α - 2 * δ) =
        Real.cos (2 * δ) * (R * Real.cos α) - R * Real.sin (2 * δ) * -Real.sin α
      rw [Real.cos_sub]; ring
    · change R * Real.sin (α - 2 * δ) =
        Real.cos (2 * δ) * (regular2LamPolygon lam r θ₀ m 1) -
          R * Real.sin (2 * δ) * Real.cos α
      rw [regular2LamPolygon_apply]; simp only [Fin.reduceEq, ↓reduceIte]
      change R * Real.sin (α - 2 * δ) =
        Real.cos (2 * δ) * (R * Real.sin α) - R * Real.sin (2 * δ) * Real.cos α
      rw [Real.sin_sub]; ring
  have hsin2_pos : 0 < Real.sin (2 * δ) := by
    rw [Real.sin_two_mul]
    exact mul_pos (mul_pos two_pos hsin_pos) hcos_pos
  have hσ_ne : σ ≠ 0 := by rcases hσ_cases with h | h <;> rw [h] <;> norm_num
  have hstep_coeff_ne : σ * R * Real.sin (2 * δ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hσ_ne hR_pos.ne') hsin2_pos.ne'
  have hne_pos : regular2LamPolygon lam r θ₀ m_pos ≠ regular2LamPolygon lam r θ₀ m := by
    intro heq
    have h := congrArg (fun y ↦ ⟪v₁, y⟫) (heq.symm.trans hstep_pos)
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hinner0, mul_zero, zero_add,
      real_inner_self_eq_norm_sq, norm_edgeOutwardNormal, one_pow, mul_one] at h
    exact hstep_coeff_ne h.symm
  have hne_neg : regular2LamPolygon lam r θ₀ m_neg ≠ regular2LamPolygon lam r θ₀ m := by
    intro heq
    have h := congrArg (fun y ↦ ⟪v₁, y⟫) (heq.symm.trans hstep_neg)
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hinner0, mul_zero, zero_sub,
      real_inner_self_eq_norm_sq, norm_edgeOutwardNormal, one_pow, mul_one] at h
    exact neg_ne_zero.mpr hstep_coeff_ne h.symm
  have hbound : ∀ (φ : StrongDual ℝ (LambdaNormedPlane lam hlam r hr θ₀))
      (u : LambdaNormedPlane lam hlam r hr θ₀) (sgn : ℝ),
      (sgn = 1 ∨ sgn = -1) → u ∈ Metric.sphere (0 : LambdaNormedPlane lam hlam r hr θ₀) 1 →
      u.ofMinkowski = sgn • regular2LamPolygon lam r θ₀ m →
      IsNormingFunctional φ u → unitSlice φ = {u} →
      |⟪dualVec hlam hr θ₀ φ, v₁⟫| < Real.sin δ := by
    intro φ u sgn hsgn hu_sph hu_eq hφu hsing
    have hφ_lt : ∀ (j : Fin (2 * lam)),
        regular2LamPolygon lam r θ₀ j ≠ regular2LamPolygon lam r θ₀ m →
        φ (Convex.MinkowskiNormedSpace.toMinkowski _ _
          (sgn • regular2LamPolygon lam r θ₀ j)) < 1 := by
      intro j hjne
      let y : LambdaNormedPlane lam hlam r hr θ₀ :=
        Convex.MinkowskiNormedSpace.toMinkowski _ _ (sgn • regular2LamPolygon lam r θ₀ j)
      have hy_sph : y ∈ Metric.sphere (0 : LambdaNormedPlane lam hlam r hr θ₀) 1 := by
        have hvj : Convex.MinkowskiNormedSpace.toMinkowski _ _ (regular2LamPolygon lam r θ₀ j) ∈
            Metric.sphere (0 : LambdaNormedPlane lam hlam r hr θ₀) 1 := by
          rw [sphere_lambdaNormedPlane_eq]
          exact (regular2LamPolygon lam r θ₀).apply_mem_boundary ℝ j
        have hy_eq : y = sgn •
            Convex.MinkowskiNormedSpace.toMinkowski _ _ (regular2LamPolygon lam r θ₀ j) :=
          Convex.MinkowskiNormedSpace.ext rfl
        rw [hy_eq, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          mem_sphere_zero_iff_norm.mp hvj, mul_one]
        rcases hsgn with rfl | rfl <;> norm_num
      have hy_le : φ y ≤ 1 := by
        calc φ y ≤ ‖y‖ := hφu.apply_le_norm y
          _ = 1 := mem_sphere_zero_iff_norm.mp hy_sph
      refine lt_of_le_of_ne hy_le fun heq ↦ hjne ?_
      have hy_sl : y ∈ unitSlice φ :=
        mem_unitSlice_iff.mpr ⟨mem_sphere_zero_iff_norm.mp hy_sph, heq⟩
      rw [hsing, Set.mem_singleton_iff] at hy_sl
      have hof := congrArg Convex.MinkowskiNormedSpace.ofMinkowski hy_sl
      rw [hu_eq, Convex.MinkowskiNormedSpace.ofMinkowski_toMinkowski] at hof
      have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
      exact smul_right_injective _ hsgn_ne hof
    have hlt_pos := hφ_lt m_pos hne_pos
    have hlt_neg := hφ_lt m_neg hne_neg
    have hφu_one : r⁻¹ * ⟪dualVec hlam hr θ₀ φ, sgn • regular2LamPolygon lam r θ₀ m⟫ = 1 := by
      rw [← hu_eq, ← dualVec_apply hlam hr θ₀ φ u, hφu.2, mem_sphere_zero_iff_norm.mp hu_sph]
    have hcoeff : r⁻¹ * (sgn * (σ * R * Real.sin (2 * δ))) = sgn * σ * (2 * Real.sin δ) := by
      rw [Real.sin_two_mul]
      dsimp [R]
      field_simp [hr.ne', hcos_pos.ne']
    have hterm1 : r⁻¹ * (sgn * Real.cos (2 * δ) *
        ⟪dualVec hlam hr θ₀ φ, regular2LamPolygon lam r θ₀ m⟫) = Real.cos (2 * δ) := by
      rw [real_inner_smul_right] at hφu_one
      calc r⁻¹ * (sgn * Real.cos (2 * δ) *
            ⟪dualVec hlam hr θ₀ φ, regular2LamPolygon lam r θ₀ m⟫)
          = Real.cos (2 * δ) *
              (r⁻¹ * (sgn * ⟪dualVec hlam hr θ₀ φ, regular2LamPolygon lam r θ₀ m⟫)) := by ring
        _ = Real.cos (2 * δ) := by rw [hφu_one, mul_one]
    have hterm2 : r⁻¹ * (sgn * (σ * R * Real.sin (2 * δ)) * ⟪dualVec hlam hr θ₀ φ, v₁⟫) =
        sgn * σ * (2 * Real.sin δ) * ⟪dualVec hlam hr θ₀ φ, v₁⟫ := by
      rw [← mul_assoc, hcoeff]
    have h1 : Real.cos (2 * δ) + sgn * σ * (2 * Real.sin δ) * ⟪dualVec hlam hr θ₀ φ, v₁⟫ < 1 := by
      rw [dualVec_apply hlam hr θ₀ φ, Convex.MinkowskiNormedSpace.ofMinkowski_toMinkowski,
        hstep_pos, smul_add, smul_smul, smul_smul, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, mul_add] at hlt_pos
      linarith
    have h2 : Real.cos (2 * δ) - sgn * σ * (2 * Real.sin δ) * ⟪dualVec hlam hr θ₀ φ, v₁⟫ < 1 := by
      rw [dualVec_apply hlam hr θ₀ φ, Convex.MinkowskiNormedSpace.ofMinkowski_toMinkowski,
        hstep_neg, smul_sub, smul_smul, smul_smul, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, mul_sub] at hlt_neg
      linarith
    have hcos2 : 1 - Real.cos (2 * δ) = 2 * Real.sin δ ^ 2 := by
      rw [Real.cos_two_mul']
      linarith [Real.cos_sq_add_sin_sq δ]
    have habs_sgn_σ : |sgn * σ| = 1 := by
      rcases hsgn with rfl | rfl <;> rcases hσ_cases with hσ | hσ <;> simp [hσ]
    have h2sin_pos : 0 < 2 * Real.sin δ := mul_pos two_pos hsin_pos
    have hlt_a : sgn * σ * ⟪dualVec hlam hr θ₀ φ, v₁⟫ < Real.sin δ := by
      nlinarith
    have hlt_b : -(sgn * σ * ⟪dualVec hlam hr θ₀ φ, v₁⟫) < Real.sin δ := by
      nlinarith
    have habs_mul : |sgn * σ * ⟪dualVec hlam hr θ₀ φ, v₁⟫| < Real.sin δ :=
      abs_lt.mpr ⟨by linarith, hlt_a⟩
    rwa [abs_mul, habs_sgn_σ, one_mul] at habs_mul
  have hb2 : |⟪w₂, v₁⟫| < Real.sin δ :=
    hbound φ₂ u₂ 1 (Or.inl rfl) hu₂_sph (by rw [one_smul]; exact hm.symm) hφ₂ (hsing₂ hz₂)
  have hb3 : |⟪w₃, v₁⟫| < Real.sin δ :=
    hbound φ₃ u₃ (-1) (Or.inr rfl) hu₃_sph
      (by rw [hneg, Convex.MinkowskiNormedSpace.ofMinkowski_neg, ← hm, neg_one_smul])
      hφ₃ (hsing₃ hz₃)
  have hsum_in : ⟪w₂, v₁⟫ + ⟪w₃, v₁⟫ = -1 := by
    rw [← inner_add_left, hw_sum, inner_neg_left, real_inner_self_eq_norm_sq,
      norm_edgeOutwardNormal, one_pow]
  have hsin_le : Real.sin δ ≤ 1 / 2 := by
    have h := sin_pi_div_le_half_of_six_le hsix_le
    simpa [δ] using h
  have h2_lt := (abs_lt.mp hb2).1
  have h3_lt := (abs_lt.mp hb3).1
  linarith

/-! ### Characterization of the first condition, Theorem 4.9, and Manhattan plane -/

/-- When `3 ∣ lam`, the $\lambda$-normed plane satisfies the first non-uniqueness condition. -/
theorem firstNonUniquenessCond_lambdaNormedPlane_of_dvd {lam : ℕ} (hlam : 2 ≤ lam)
    (hdvd : 3 ∣ lam) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    FirstNonUniquenessCond (LambdaNormedPlane lam hlam r hr θ₀) := by
  rcases hdvd with ⟨d, rfl⟩
  have hd_pos : 0 < d := by omega
  let k₀ : Fin (2 * (3 * d)) := ⟨0, by omega⟩
  let k₁ : Fin (2 * (3 * d)) := ⟨2 * d, by omega⟩
  let k₂ : Fin (2 * (3 * d)) := ⟨4 * d, by omega⟩
  let mkMid : Fin (2 * (3 * d)) → LambdaNormedPlane (3 * d) hlam r hr θ₀ := fun k ↦
    (2⁻¹ : ℝ) • Convex.MinkowskiNormedSpace.toMinkowski _ _
        (regular2LamPolygon (3 * d) r θ₀ k) +
      (2⁻¹ : ℝ) • Convex.MinkowskiNormedSpace.toMinkowski _ _
        (regular2LamPolygon (3 * d) r θ₀ (finRotate (2 * (3 * d)) k))
  have hmid : ∀ k : Fin (2 * (3 * d)),
      IsFirstTypeElement (mkMid k) ∧ IsNormingFunctional (edgeSupportDual hlam hr θ₀ k) (mkMid k) :=
    fun k ↦ by
      obtain ⟨hab, ha_sl, hb_sl⟩ := edge_endpoints_mem_unitSlice hlam hr θ₀ k
      exact isFirstTypeElement_of_mem_openSegment_unitSlice (norm_edgeSupportDual hlam hr θ₀ k)
        hab ha_sl hb_sl ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
  have hsum_dual : edgeSupportDual hlam hr θ₀ k₀ + edgeSupportDual hlam hr θ₀ k₁ +
      edgeSupportDual hlam hr θ₀ k₂ = 0 := by
    apply eq_of_dualVec_eq hlam hr θ₀
    rw [dualVec_add, dualVec_add, dualVec_zero, dualVec_edgeSupportDual, dualVec_edgeSupportDual,
      dualVec_edgeSupportDual]
    set β : ℝ := θ₀ + Real.pi / (2 * ((3 * d : ℕ) : ℝ))
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hang0 : θ₀ + Real.pi / (2 * ((3 * d : ℕ) : ℝ)) +
        2 * Real.pi * ((k₀ : ℕ) : ℝ) / (2 * ((3 * d : ℕ) : ℝ)) = β := by
      dsimp [β, k₀]; simp
    have hang1 : θ₀ + Real.pi / (2 * ((3 * d : ℕ) : ℝ)) +
        2 * Real.pi * ((k₁ : ℕ) : ℝ) / (2 * ((3 * d : ℕ) : ℝ)) = β + 2 * Real.pi / 3 := by
      dsimp [β, k₁]; push_cast; field_simp [hd_ne]
    have hang2 : θ₀ + Real.pi / (2 * ((3 * d : ℕ) : ℝ)) +
        2 * Real.pi * ((k₂ : ℕ) : ℝ) / (2 * ((3 * d : ℕ) : ℝ)) = β + 4 * Real.pi / 3 := by
      dsimp [β, k₂]; push_cast; field_simp [hd_ne]
    have hcos_23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    have hsin_23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    have hcos_43 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
      rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_three]
    have hsin_43 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_three]
    ext i
    fin_cases i
    · change edgeOutwardNormal (3 * d) θ₀ k₀ 0 + edgeOutwardNormal (3 * d) θ₀ k₁ 0 +
        edgeOutwardNormal (3 * d) θ₀ k₂ 0 = 0
      simp only [edgeOutwardNormal_apply, ↓reduceIte]
      rw [hang0, hang1, hang2, Real.cos_add β (2 * Real.pi / 3),
        Real.cos_add β (4 * Real.pi / 3), hcos_23, hsin_23, hcos_43, hsin_43]
      ring
    · change edgeOutwardNormal (3 * d) θ₀ k₀ 1 + edgeOutwardNormal (3 * d) θ₀ k₁ 1 +
        edgeOutwardNormal (3 * d) θ₀ k₂ 1 = 0
      simp only [edgeOutwardNormal_apply, Fin.reduceEq, ↓reduceIte]
      rw [hang0, hang1, hang2, Real.sin_add β (2 * Real.pi / 3),
        Real.sin_add β (4 * Real.pi / 3), hcos_23, hsin_23, hcos_43, hsin_43]
      ring
  obtain ⟨hf₀, hφ₀⟩ := hmid k₀
  obtain ⟨hf₁, hφ₁⟩ := hmid k₁
  obtain ⟨hf₂, hφ₂⟩ := hmid k₂
  exact ⟨mkMid k₀, mkMid k₁, mkMid k₂, hf₀, hf₁, hf₂, hf₀.mem_sphere, hf₁.mem_sphere,
    hf₂.mem_sphere, edgeSupportDual hlam hr θ₀ k₀, edgeSupportDual hlam hr θ₀ k₁,
    edgeSupportDual hlam hr θ₀ k₂, hφ₀, hφ₁, hφ₂,
    fun h ↦ absurd h hf₀.not_isZeroTypeElement,
    fun h ↦ absurd h hf₁.not_isZeroTypeElement,
    fun h ↦ absurd h hf₂.not_isZeroTypeElement, hsum_dual⟩

/-- A $\lambda$-normed plane satisfies the first non-uniqueness condition iff `3 ∣ lam`. -/
theorem firstNonUniquenessCond_lambdaNormedPlane_iff {lam : ℕ} (hlam : 2 ≤ lam)
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    FirstNonUniquenessCond (LambdaNormedPlane lam hlam r hr θ₀) ↔ 3 ∣ lam :=
  ⟨fun h ↦ by_contra fun hndvd ↦ not_firstNonUniquenessCond_lambdaNormedPlane hlam hndvd hr θ₀ h,
    fun hdvd ↦ firstNonUniquenessCond_lambdaNormedPlane_of_dvd hlam hdvd hr θ₀⟩

/-- On a $\lambda$-normed plane, every three-point set has at most one Fermat--Torricelli point
if and only if `¬ (3 ∣ lam)`. -/
theorem subsingleton_ftSet_three_points_lambdaNormedPlane_iff {lam : ℕ} (hlam : 2 ≤ lam)
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    (∀ A : Finset (LambdaNormedPlane lam hlam r hr θ₀), A.card = 3 → (ftSet A).Subsingleton) ↔
      ¬ (3 ∣ lam) := by
  rw [subsingleton_ftSet_three_points_iff]
  exact ⟨fun ⟨h1, _, _⟩ hdvd ↦ h1 (firstNonUniquenessCond_lambdaNormedPlane_of_dvd hlam hdvd hr θ₀),
    fun hndvd ↦ ⟨not_firstNonUniquenessCond_lambdaNormedPlane hlam hndvd hr θ₀,
      not_secondNonUniquenessCond_lambdaNormedPlane hlam hndvd hr θ₀,
      not_thirdNonUniquenessCond_lambdaNormedPlane hlam hr θ₀⟩⟩

/-- On a $\lambda$-normed plane, every three-point set has a unique Fermat--Torricelli point
if and only if `¬ (3 ∣ lam)`. -/
theorem unique_ftSet_three_points_lambdaNormedPlane_iff {lam : ℕ} (hlam : 2 ≤ lam)
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    (∀ A : Finset (LambdaNormedPlane lam hlam r hr θ₀), A.card = 3 → ∃! p, p ∈ ftSet A) ↔
      ¬ (3 ∣ lam) := by
  rw [unique_ftSet_three_points_iff]
  exact ⟨fun ⟨h1, _, _⟩ hdvd ↦ h1 (firstNonUniquenessCond_lambdaNormedPlane_of_dvd hlam hdvd hr θ₀),
    fun hndvd ↦ ⟨not_firstNonUniquenessCond_lambdaNormedPlane hlam hndvd hr θ₀,
      not_secondNonUniquenessCond_lambdaNormedPlane hlam hndvd hr θ₀,
      not_thirdNonUniquenessCond_lambdaNormedPlane hlam hr θ₀⟩⟩

/-- On the Manhattan plane (`lam = 2`), every three-point set admits a unique Fermat--Torricelli
point. -/
theorem unique_ftSet_three_points_manhattan {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    ∀ A : Finset (LambdaNormedPlane 2 (by omega) r hr θ₀), A.card = 3 → ∃! p, p ∈ ftSet A :=
  (unique_ftSet_three_points_lambdaNormedPlane_iff (by omega : 2 ≤ 2) hr θ₀).mpr (by omega)

end Papers.arxiv_2210_04374
