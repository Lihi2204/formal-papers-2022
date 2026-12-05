module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac E. Weintraub, Alexander Von Moll,
   Eloy Garcia, David W. Casbeer, Meir Pachter, "Surveillance of a Faster Fixed-Course Target",
   arXiv:2209.11289, https://arxiv.org/abs/2209.11289. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_11289.ApproachPhase

/-!
# Phase-I Limited-Observation Optimality in Region `ℬ₂`

This module formalizes the Case 2 (`ℬ₂`) optimality theorems of Subsection IV-B of
`arXiv:2209.11289v1`,
proving the closed-form optimal observation time `(2R / (1 - α²))(α + (y_O - y_I) / R)` on
`regionB2 α R` and global two-stage optimality of the constant Phase-I heading
`ψ*_{O,1} = arccos α + π / 2` over the approach duration `case2ApproachTime α R x₀`.

## Main declarations

- `Papers.arxiv_2209_11289.optimalObservationTime_eq_of_mem_regionB2`: exact optimal observation
  duration `(2R / (1 - α²))(α + (y_O - y_I) / R)` on `regionB2`.
- `Papers.arxiv_2209_11289.constant_heading_optimal_of_mem_regionB2`: global optimality,
  pre-contact escape invariance, Apollonius right-angle tangency, and contact bearing attainment
  of the two-stage rollout driven by `case2Heading α`.

## Source correspondence

Compiled TeX in `main.tex` (`arXiv:2209.11289v1`):
- `\label{lma:observation_phase1_case2}`, `\label{eq:time_phase1_case2}`:
  `optimalObservationTime_eq_of_mem_regionB2`.
- `\label{lma:heading_phase1_case2}`, `\label{eq:solution_phase2b}`:
  `constant_heading_optimal_of_mem_regionB2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_11289

open EuclideanGeometry MeasureTheory Set
open scoped Real EuclideanSpace RealInnerProductSpace

private lemma lim_planar_dist_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma lim_orth_rot_sq {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (a b : ℝ) :
    (Real.sqrt (1 - α ^ 2) * a - α * b) ^ 2 +
      (α * a + Real.sqrt (1 - α ^ 2) * b) ^ 2 = a ^ 2 + b ^ 2 := by
  have hsq : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by nlinarith)
  calc
    (Real.sqrt (1 - α ^ 2) * a - α * b) ^ 2 +
        (α * a + Real.sqrt (1 - α ^ 2) * b) ^ 2 =
      (α ^ 2 + Real.sqrt (1 - α ^ 2) ^ 2) * (a ^ 2 + b ^ 2) := by ring
    _ = a ^ 2 + b ^ 2 := by rw [hsq]; ring

private noncomputable def limAlong (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  α * x₀ 0 + Real.sqrt (1 - α ^ 2) * (x₀ 1 - x₀ 2)

private lemma lim_x0_eq {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    α * limAlong α x₀ + Real.sqrt (1 - α ^ 2) * decisionLineSignedDist α x₀ = x₀ 0 := by
  have hsq : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by nlinarith)
  rw [limAlong, decisionLineSignedDist_apply]
  calc
    α * (α * x₀ 0 + Real.sqrt (1 - α ^ 2) * (x₀ 1 - x₀ 2)) +
        Real.sqrt (1 - α ^ 2) * (Real.sqrt (1 - α ^ 2) * x₀ 0 - α * (x₀ 1 - x₀ 2)) =
      (α ^ 2 + Real.sqrt (1 - α ^ 2) ^ 2) * x₀ 0 := by ring
    _ = x₀ 0 := by rw [hsq]; ring

private lemma lim_dy0_eq {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    Real.sqrt (1 - α ^ 2) * limAlong α x₀ -
      α * decisionLineSignedDist α x₀ = x₀ 1 - x₀ 2 := by
  have hsq : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by nlinarith)
  rw [limAlong, decisionLineSignedDist_apply]
  calc
    Real.sqrt (1 - α ^ 2) * (α * x₀ 0 + Real.sqrt (1 - α ^ 2) * (x₀ 1 - x₀ 2)) -
        α * (Real.sqrt (1 - α ^ 2) * x₀ 0 - α * (x₀ 1 - x₀ 2)) =
      (α ^ 2 + Real.sqrt (1 - α ^ 2) ^ 2) * (x₀ 1 - x₀ 2) := by ring
    _ = x₀ 1 - x₀ 2 := by rw [hsq]; ring

private lemma lim_sphere_iff_sq {R : ℝ} (hR : 0 < R)
    {x₀ : EuclideanSpace ℝ (Fin 3)} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ (Sphere.mk (observerPos x₀) R : Set (EuclideanSpace ℝ (Fin 2))) ↔
      (x₀ 0 - z 0) ^ 2 + (x₀ 1 - z 1) ^ 2 = R ^ 2 := by
  rw [Sphere.mem_coe, mem_sphere, Sphere.mk_center, Sphere.mk_radius,
    ← sq_eq_sq₀ dist_nonneg hR.le, lim_planar_dist_sq, observerPos_apply_zero,
    observerPos_apply_one]
  constructor <;> intro h <;> linarith

private lemma lim_cos_planarBearing_of_sphere {R : ℝ} (hR : 0 < R)
    {x₀ : EuclideanSpace ℝ (Fin 3)} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ (Sphere.mk (observerPos x₀) R : Set (EuclideanSpace ℝ (Fin 2)))) :
    Real.cos (planarBearing (x₀ 0 - z 0) (x₀ 1 - z 1)) = (x₀ 1 - z 1) / R := by
  have hsq := (lim_sphere_iff_sq hR).mp hz
  have hne : x₀ 0 - z 0 ≠ 0 ∨ x₀ 1 - z 1 ≠ 0 := by
    by_contra! h0; rw [h0.1, h0.2] at hsq; nlinarith
  rw [cos_planarBearing hne, hsq, Real.sqrt_sq hR.le]

private lemma lim_u_sq_lt {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hx₀ : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀)) (hxB2 : x₀ ∈ regionB2 α R) :
    decisionLineSignedDist α x₀ ^ 2 < R ^ 2 := by
  obtain ⟨hu_gt, hu_lt, -⟩ := case2_signedDist_bounds_and_along_gt hα₀ hα₁ hR hx₀ hesc hxB2
  have habs : |decisionLineSignedDist α x₀| < R := abs_lt.mpr ⟨by nlinarith, hu_lt⟩
  simpa [sq_abs] using (sq_lt_sq₀ (abs_nonneg _) hR.le).mpr habs

private lemma lim_case2ContactY_sub_target {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hx₀ : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀)) (hxB2 : x₀ ∈ regionB2 α R) :
    case2ContactY α R x₀ - x₀ 2 =
      Real.sqrt (1 - α ^ 2) *
        (limAlong α x₀ - Real.sqrt (R ^ 2 - decisionLineSignedDist α x₀ ^ 2)) := by
  rw [case2ContactY_def, case2ContactX_eq hα₀ hα₁ hR hx₀ hesc hxB2, decisionLineSlope_def, limAlong]
  field_simp [hα₀.ne']
  ring

/-- Private algebraic monotonicity inequality bounding `-α t + √(1 - α²) √(R² - t²)` for `u ≤ t`
when `-α R < u`. -/
private lemma lim_chord_height_bound {α R u t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    (hu_gt : -α * R < u) (hut : u ≤ t) :
    -α * t + Real.sqrt (1 - α ^ 2) * Real.sqrt (R ^ 2 - t ^ 2) ≤
      -α * u + Real.sqrt (1 - α ^ 2) * Real.sqrt (R ^ 2 - u ^ 2) := by
  let β : ℝ := Real.sqrt (1 - α ^ 2)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by nlinarith)
  have hβ_sq : β ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by nlinarith)
  suffices hsub : β * (Real.sqrt (R ^ 2 - t ^ 2) - Real.sqrt (R ^ 2 - u ^ 2)) ≤ α * (t - u) by
    dsimp [β] at hsub; linarith
  rcases le_or_gt (u ^ 2) (t ^ 2) with hsq_le | hsq_gt
  · have hsqrt_le : Real.sqrt (R ^ 2 - t ^ 2) ≤ Real.sqrt (R ^ 2 - u ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    exact (mul_nonpos_of_nonneg_of_nonpos hβ_pos.le (sub_nonpos.mpr hsqrt_le)).trans
      (mul_nonneg hα₀.le (sub_nonneg.mpr hut))
  · have hu_neg : u < 0 := by
      by_contra hu_nonneg
      push Not at hu_nonneg
      linarith [(sq_le_sq₀ hu_nonneg (hu_nonneg.trans hut)).mpr hut]
    have hu_sq_lt_aR : u ^ 2 ≤ (α * R) ^ 2 := by
      have hsq := (sq_le_sq₀ (by linarith) (by positivity)).mpr (by linarith : -u ≤ α * R)
      rwa [neg_sq] at hsq
    have ht_sq_le_u : t ^ 2 ≤ (α * R) ^ 2 := hsq_gt.le.trans hu_sq_lt_aR
    have h_term : ∀ s : ℝ, s ^ 2 ≤ (α * R) ^ 2 → -s ≤ α * R →
        β * (-s) ≤ α * Real.sqrt (R ^ 2 - s ^ 2) := by
      intro s hs_sq hs_neg
      have hrad_ge : (β * R) ^ 2 ≤ R ^ 2 - s ^ 2 := by
        rw [mul_pow, hβ_sq]; linarith [mul_pow α R 2]
      have hsqrt_ge : β * R ≤ Real.sqrt (R ^ 2 - s ^ 2) := by
        rw [← Real.sqrt_sq (mul_pos hβ_pos hR).le]
        exact Real.sqrt_le_sqrt hrad_ge
      calc
        β * (-s) ≤ β * (α * R) := mul_le_mul_of_nonneg_left hs_neg hβ_pos.le
        _ = α * (β * R) := by ring
        _ ≤ α * Real.sqrt (R ^ 2 - s ^ 2) := mul_le_mul_of_nonneg_left hsqrt_ge hα₀.le
    have h_sum_le : β * (-t - u) ≤
        α * (Real.sqrt (R ^ 2 - t ^ 2) + Real.sqrt (R ^ 2 - u ^ 2)) := by
      linarith [h_term t ht_sq_le_u (by linarith), h_term u hu_sq_lt_aR (by linarith)]
    let S : ℝ := Real.sqrt (R ^ 2 - t ^ 2) + Real.sqrt (R ^ 2 - u ^ 2)
    have hS_pos : 0 < S :=
      add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
        (Real.sqrt_pos.mpr (sub_pos.mpr (by nlinarith [sq_pos_of_pos hR])))
    have hprod_le : β * (Real.sqrt (R ^ 2 - t ^ 2) - Real.sqrt (R ^ 2 - u ^ 2)) * S ≤
        α * (t - u) * S := by
      have hid : (Real.sqrt (R ^ 2 - t ^ 2) - Real.sqrt (R ^ 2 - u ^ 2)) * S =
          (t - u) * (-t - u) := by
        dsimp [S]
        have h1 : (Real.sqrt (R ^ 2 - t ^ 2) - Real.sqrt (R ^ 2 - u ^ 2)) *
            (Real.sqrt (R ^ 2 - t ^ 2) + Real.sqrt (R ^ 2 - u ^ 2)) =
          Real.sqrt (R ^ 2 - t ^ 2) ^ 2 - Real.sqrt (R ^ 2 - u ^ 2) ^ 2 := by ring
        rw [h1, Real.sq_sqrt (by nlinarith [sq_pos_of_pos hR]),
          Real.sq_sqrt (by nlinarith [sq_pos_of_pos hR])]
        ring
      calc
        β * (Real.sqrt (R ^ 2 - t ^ 2) - Real.sqrt (R ^ 2 - u ^ 2)) * S =
            (t - u) * (β * (-t - u)) := by rw [mul_assoc, hid]; ring
        _ ≤ (t - u) * (α * S) := mul_le_mul_of_nonneg_left h_sum_le (sub_nonneg.mpr hut)
        _ = α * (t - u) * S := by ring
    exact le_of_mul_le_mul_right hprod_le hS_pos

/-- Private vertical minimality of `case2ContactPoint α R x₀`: every point `z` on
`Sphere.mk (observerPos x₀) R` inside `reachableCone α (x₀ 2)` satisfies
`case2ContactY α R x₀ ≤ z 1`. -/
private lemma case2ContactY_le_of_sphere_mem_reachableCone {α R : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {z : EuclideanSpace ℝ (Fin 2)}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hx₀ : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀)) (hxB2 : x₀ ∈ regionB2 α R)
    (hz_sph : z ∈ (Sphere.mk (observerPos x₀) R : Set (EuclideanSpace ℝ (Fin 2))))
    (hz_cone : z ∈ reachableCone α (x₀ 2)) :
    case2ContactY α R x₀ ≤ z 1 := by
  obtain ⟨hu_gt, -, -⟩ := case2_signedDist_bounds_and_along_gt hα₀ hα₁ hR hx₀ hesc hxB2
  let β : ℝ := Real.sqrt (1 - α ^ 2)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by nlinarith)
  have hβ_sq : β ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by nlinarith)
  let u : ℝ := decisionLineSignedDist α x₀
  let v : ℝ := limAlong α x₀
  let w : ℝ := Real.sqrt (R ^ 2 - u ^ 2)
  have hx0_yI : x₀ 1 - case2ContactY α R x₀ = -α * u + β * w := by
    have h1 : x₀ 1 - case2ContactY α R x₀ =
        (x₀ 1 - x₀ 2) - (case2ContactY α R x₀ - x₀ 2) := by ring
    rw [h1, lim_case2ContactY_sub_target hα₀ hα₁ hR hx₀ hesc hxB2, ← lim_dy0_eq hα₀.le hα₁.le x₀]
    dsimp [v, w, u, β]; ring
  have hnonneg_case : ∀ p : EuclideanSpace ℝ (Fin 2),
      0 ≤ p 0 →
      p ∈ (Sphere.mk (observerPos x₀) R : Set (EuclideanSpace ℝ (Fin 2))) →
      p ∈ reachableCone α (x₀ 2) →
      x₀ 1 - p 1 ≤ x₀ 1 - case2ContactY α R x₀ := by
    intro p hp0 hp_sph hp_cone
    have hsq_R := (lim_sphere_iff_sq hR).mp hp_sph
    have hp_sl := (mem_reachableCone_iff_slope hα₀ hα₁).mp hp_cone
    rw [abs_of_nonneg hp0, decisionLineSlope_def, div_mul_eq_mul_div, div_le_iff₀ hα₀] at hp_sl
    let dx : ℝ := x₀ 0 - p 0
    let dy : ℝ := x₀ 1 - p 1
    let t : ℝ := β * dx - α * dy
    let dv : ℝ := -(α * dx + β * dy)
    have ht_ge_u : u ≤ t := by
      have hp_u : β * p 0 ≤ (p 1 - x₀ 2) * α := hp_sl
      have hu_def : u = β * x₀ 0 - α * (x₀ 1 - x₀ 2) := decisionLineSignedDist_apply α x₀
      dsimp [t, dx, dy]
      linarith
    have htdv_sq : t ^ 2 + dv ^ 2 = R ^ 2 := by
      dsimp [t, dv, β]; rw [neg_sq, lim_orth_rot_sq hα₀.le hα₁.le, hsq_R]
    have hdv_bound : -dv ≤ Real.sqrt (R ^ 2 - t ^ 2) := by
      have hsq : dv ^ 2 = R ^ 2 - t ^ 2 := by linarith
      calc
        -dv ≤ |dv| := neg_le_abs dv
        _ = Real.sqrt (dv ^ 2) := (Real.sqrt_sq_eq_abs dv).symm
        _ = Real.sqrt (R ^ 2 - t ^ 2) := by rw [hsq]
    have hdy_decomp : dy = -α * t + β * (-dv) := by
      have hcomb : (α ^ 2 + β ^ 2) * dy = -α * t + β * (-dv) := by dsimp [t, dv]; ring
      rw [hβ_sq] at hcomb; linarith
    rw [hx0_yI]
    calc
      x₀ 1 - p 1 = -α * t + β * (-dv) := hdy_decomp
      _ ≤ -α * t + β * Real.sqrt (R ^ 2 - t ^ 2) := by
          linarith [mul_le_mul_of_nonneg_left hdv_bound hβ_pos.le]
      _ ≤ -α * u + β * w := lim_chord_height_bound hα₀ hα₁ hR hu_gt ht_ge_u
  suffices hdy : x₀ 1 - z 1 ≤ x₀ 1 - case2ContactY α R x₀ by linarith
  rcases le_or_gt 0 (z 0) with hz0_nonneg | hz0_neg
  · exact hnonneg_case z hz0_nonneg hz_sph hz_cone
  · have hsq_R := (lim_sphere_iff_sq hR).mp hz_sph
    have hz1_nonneg : 0 ≤ z 1 - x₀ 2 :=
      le_trans (mul_nonneg (decisionLineSlope_pos hα₀ hα₁).le (abs_nonneg _))
        ((mem_reachableCone_iff_slope hα₀ hα₁).mp hz_cone)
    have hx0_lt_R : x₀ 0 ^ 2 < R ^ 2 := by
      have hsq := (sq_lt_sq₀ hx₀ (by linarith)).mpr (by linarith : x₀ 0 < x₀ 0 - z 0)
      nlinarith [sq_nonneg (x₀ 1 - z 1)]
    have hR_gt : R ^ 2 < x₀ 0 ^ 2 + (x₀ 1 - x₀ 2) ^ 2 := by
      rw [← dist_observerPos_targetPos_sq]; exact (sq_lt_sq₀ hR.le dist_nonneg).mpr hesc
    have hdy0_pos : 0 < x₀ 1 - x₀ 2 := by
      by_contra hdy0_le
      push Not at hdy0_le
      have hdx_sq : x₀ 0 ^ 2 ≤ (x₀ 0 - z 0) ^ 2 :=
        (sq_le_sq₀ hx₀ (by linarith)).mpr (by linarith)
      have hdy_sq : (x₀ 1 - x₀ 2) ^ 2 ≤ (x₀ 1 - z 1) ^ 2 := by
        have hsq := (sq_le_sq₀ (by linarith : 0 ≤ -(x₀ 1 - x₀ 2))
          (by linarith : 0 ≤ -(x₀ 1 - z 1))).mpr (by linarith)
        linarith [neg_sq (x₀ 1 - x₀ 2), neg_sq (x₀ 1 - z 1)]
      linarith
    let r0 : ℝ := Real.sqrt (R ^ 2 - x₀ 0 ^ 2)
    have hr0_sq : r0 ^ 2 = R ^ 2 - x₀ 0 ^ 2 := Real.sq_sqrt (by linarith)
    let p : EuclideanSpace ℝ (Fin 2) := planarPoint 0 (x₀ 1 - r0)
    have hp_sph : p ∈ (Sphere.mk (observerPos x₀) R : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [lim_sphere_iff_sq hR]; simp only [p, planarPoint_apply_zero, planarPoint_apply_one]
      linarith [hr0_sq]
    have hp_cone : p ∈ reachableCone α (x₀ 2) := by
      rw [mem_reachableCone_iff_slope hα₀ hα₁]
      simp only [p, planarPoint_apply_zero, planarPoint_apply_one, abs_zero, mul_zero]
      have hlt_r0 : r0 < x₀ 1 - x₀ 2 :=
        (sq_lt_sq₀ (Real.sqrt_nonneg _) hdy0_pos.le).mp (by linarith)
      linarith
    have hdy_le_r0 : x₀ 1 - z 1 ≤ r0 := by
      have hdx_sq : x₀ 0 ^ 2 ≤ (x₀ 0 - z 0) ^ 2 :=
        (sq_le_sq₀ hx₀ (by linarith)).mpr (by linarith)
      have hdy_sq : (x₀ 1 - z 1) ^ 2 ≤ r0 ^ 2 := by linarith
      exact (le_abs_self _).trans
        ((sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by rwa [sq_abs]))
    have hp_bound := hnonneg_case p (by simp [p]) hp_sph hp_cone
    simp only [p, planarPoint_apply_one, sub_sub_cancel] at hp_bound
    exact hdy_le_r0.trans hp_bound

/-- **Optimal Observation Time in Region `ℬ₂`**: for `0 < α < 1`, `0 < R`, `0 ≤ x₀ 0`,
`R < dist (observerPos x₀) (targetPos x₀)`, and `x₀ ∈ regionB2 α R`, the optimal observation
duration equals `(2R / (1 - α²)) (α + (y_O - y_I) / R)`. -/
theorem optimalObservationTime_eq_of_mem_regionB2 {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hx₀ : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀)) (hxB2 : x₀ ∈ regionB2 α R) :
    optimalObservationTime α R x₀ =
      (2 * R / (1 - α ^ 2)) * (α + (x₀ 1 - case2ContactY α R x₀) / R) := by
  obtain ⟨⟨hI_dl, hI_sph⟩, -⟩ :=
    case2ContactPoint_mem_decisionLine_inter_sphere hα₀ hα₁ hR hx₀ hesc hxB2
  have hI_cone := decisionLine_subset_reachableCone α (x₀ 2) hI_dl
  let lamI : ℝ :=
    planarBearing (x₀ 0 - case2ContactX α R x₀) (x₀ 1 - case2ContactY α R x₀)
  have hcos_I : Real.cos lamI = (x₀ 1 - case2ContactY α R x₀) / R := by
    simpa only [lamI, case2ContactPoint_apply_zero, case2ContactPoint_apply_one] using
      lim_cos_planarBearing_of_sphere hR hI_sph
  have hlo : phase2ObservationTime α R lamI ≤ optimalObservationTime α R x₀ := by
    simpa only [case2ContactPoint_apply_zero, case2ContactPoint_apply_one] using
      (le_optimalObservationTime_of_sphere_mem_reachableCone hα₀ hα₁ hR hesc hI_sph hI_cone).2
  have hhi : optimalObservationTime α R x₀ ≤ phase2ObservationTime α R lamI := by
    rw [optimalObservationTime_le_iff hα₀.le hα₁ hR.le (phase2ObservationTime_nonneg α R lamI)]
    intro d hd
    obtain ⟨z, hz_sph, hz_cone, hd_le⟩ :=
      achievableObservationDurations_upper_bound_via_sphere hα₀ hα₁ hR hesc hd
    have hy_le :=
      case2ContactY_le_of_sphere_mem_reachableCone hα₀ hα₁ hR hx₀ hesc hxB2 hz_sph hz_cone
    have hcos_le : Real.cos (planarBearing (x₀ 0 - z 0) (x₀ 1 - z 1)) ≤ Real.cos lamI := by
      rw [lim_cos_planarBearing_of_sphere hR hz_sph, hcos_I]
      exact div_le_div_of_nonneg_right (by linarith) hR.le
    have hform_le := (phase2ObservationFormula_le_iff_cos_le hα₀ hα₁ hR).mpr hcos_le
    refine hd_le.trans ?_
    rw [phase2ObservationTime_def, phase2ObservationTime_def]
    exact max_le_max_left 0 hform_le
  have heq_opt : optimalObservationTime α R x₀ = phase2ObservationTime α R lamI :=
    le_antisymm hhi hlo
  have hopt_pos : 0 < optimalObservationTime α R x₀ := (mem_regionB2_iff.mp hxB2).1
  have hform_pos : 0 < phase2ObservationFormula α R lamI := by
    by_contra hle0
    push Not at hle0
    rw [heq_opt, phase2ObservationTime_def, max_eq_left hle0] at hopt_pos
    exact lt_irrefl 0 hopt_pos
  rw [heq_opt, phase2ObservationTime_def, max_eq_right hform_pos.le,
    phase2ObservationFormula_def, hcos_I]
  ring

/-- **Phase-I Optimal Heading and Two-Stage Rollout Theorem in Region `ℬ₂`**: for `0 < α < 1`,
`0 < R`, `0 ≤ x₀ 0`, `R < dist (observerPos x₀) (targetPos x₀)`, and `x₀ ∈ regionB2 α R`, the
two-stage rollout applying constant Phase-I heading `ψ₁ = case2Heading α = arccos α + π / 2` over
`[0, case2ApproachTime α R x₀]` and `ψ₂ = optimalHeadingPhase2 α lam₂` thereafter:
1. has strictly positive approach duration `0 < t₂`,
2. stays strictly in `surveillanceEscapeSet R` throughout `[0, t₂)` and achieves first contact at
   `t₂` with relative coordinates `(x₀ 0 - x_I, x₀ 1 - y_I)` and bearing `lam₂`,
3. intercepts the target's forward trajectory tangentially on the Apollonius circle of `(I, T)`
   with focal right angle `⟪L -ᵥ I, T -ᵥ I⟫ = 0`, and
4. forms an admissible piecewise-`C¹` surveillance trajectory on `[0, t_f]` that keeps the target
   inside `surveillanceObservationSet R` throughout `[t₂, t_f]` and attains the optimal observation
   duration `t_f - t₂ = optimalObservationTime α R x₀`. -/
theorem constant_heading_optimal_of_mem_regionB2 {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hx₀ : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀)) (hxB2 : x₀ ∈ regionB2 α R) :
    let t₂ : ℝ := case2ApproachTime α R x₀
    let ψ₁ : ℝ := case2Heading α
    let lam₂ : ℝ := planarBearing (x₀ 0 - case2ContactX α R x₀) (x₀ 1 - case2ContactY α R x₀)
    let ψ₂ : ℝ := optimalHeadingPhase2 α lam₂
    let t_f : ℝ := t₂ + optimalObservationTime α R x₀
    let x : ℝ → EuclideanSpace ℝ (Fin 3) := surveillanceTwoStageRollout α x₀ 0 t₂ ψ₁ ψ₂
    0 < t₂ ∧
      (∀ t ∈ Ico 0 t₂, x t ∈ surveillanceEscapeSet R) ∧
      x t₂ 0 = x₀ 0 - case2ContactX α R x₀ ∧
      x t₂ 1 - x t₂ 2 = x₀ 1 - case2ContactY α R x₀ ∧
      dist (observerPos (x t₂)) (targetPos (x t₂)) = R ∧
      targetObserverBearing (x t₂) = lam₂ ∧
      (t₂ • unitNorth) +ᵥ targetPos x₀ ∈
        Sphere.apollonius (case2ContactPoint α R x₀) (targetPos x₀) α ∧
      ⟪((t₂ • unitNorth) +ᵥ targetPos x₀) -ᵥ case2ContactPoint α R x₀,
        targetPos x₀ -ᵥ case2ContactPoint α R x₀⟫ = 0 ∧
      IsSurveillanceTrajectoryOn α x (fun t ↦ if t ≤ t₂ then ψ₁ else ψ₂) 0 t_f ∧
      (∀ t ∈ Icc t₂ t_f, x t ∈ surveillanceObservationSet R) ∧
      t_f - t₂ = optimalObservationTime α R x₀ := by
  dsimp only
  let β : ℝ := Real.sqrt (1 - α ^ 2)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by nlinarith)
  have hβ_sq : β ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by nlinarith)
  let u : ℝ := decisionLineSignedDist α x₀
  let v : ℝ := limAlong α x₀
  have hu_sq_lt := lim_u_sq_lt hα₀ hα₁ hR hx₀ hesc hxB2
  let w : ℝ := Real.sqrt (R ^ 2 - u ^ 2)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (sub_pos.mpr hu_sq_lt)
  have hw_sq : w ^ 2 = R ^ 2 - u ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hu_sq_lt.le)
  set t₂ : ℝ := case2ApproachTime α R x₀
  set ψ₁ : ℝ := case2Heading α
  set lam₂ : ℝ := planarBearing (x₀ 0 - case2ContactX α R x₀) (x₀ 1 - case2ContactY α R x₀)
  set ψ₂ : ℝ := optimalHeadingPhase2 α lam₂
  set t_f : ℝ := t₂ + optimalObservationTime α R x₀
  have ht₂_pos : 0 < t₂ := case2ApproachTime_pos hα₀ hα₁ hR hx₀ hesc hxB2
  have ht₂_eq : t₂ = (v - w) / β := (case2ApproachTime_eq hα₀ hα₁ hR hx₀ hesc hxB2).1
  have hstage1_coords : ∀ t : ℝ, t ≤ t₂ →
      surveillanceTwoStageRollout α x₀ 0 t₂ ψ₁ ψ₂ t 0 = α * (v - β * t) + β * u ∧
        surveillanceTwoStageRollout α x₀ 0 t₂ ψ₁ ψ₂ t 1 -
          surveillanceTwoStageRollout α x₀ 0 t₂ ψ₁ ψ₂ t 2 = β * (v - β * t) - α * u := by
    intro t ht
    have hx_le := surveillanceTwoStageRollout_of_le α x₀ 0 t₂ ψ₁ ψ₂ ht
    have hx0_vu : α * v + β * u = x₀ 0 := lim_x0_eq hα₀.le hα₁.le x₀
    have hdy_vu : β * v - α * u = x₀ 1 - x₀ 2 := lim_dy0_eq hα₀.le hα₁.le x₀
    refine ⟨?_, ?_⟩
    · rw [hx_le, surveillanceRollout_apply_zero, sub_zero, cos_case2Heading α, ← hx0_vu]
      dsimp only [β]; ring
    · rw [hx_le, surveillanceRollout_apply_one, surveillanceRollout_apply_two, sub_zero,
        sin_case2Heading (by linarith) hα₁.le]
      have h1 : x₀ 1 + t * (α * α) - (x₀ 2 + t) = (x₀ 1 - x₀ 2) - (1 - α ^ 2) * t := by ring
      rw [h1, ← hβ_sq, ← hdy_vu]; ring
  have hesc_before : ∀ t ∈ Ico 0 t₂,
      surveillanceTwoStageRollout α x₀ 0 t₂ ψ₁ ψ₂ t ∈ surveillanceEscapeSet R := by
    intro t ht
    obtain ⟨hc0, hc12⟩ := hstage1_coords t ht.2.le
    rw [mem_surveillanceEscapeSet_iff, ← sq_lt_sq₀ hR.le dist_nonneg, dist_observerPos_targetPos_sq,
      hc0, hc12]
    have hrot : (α * (v - β * t) + β * u) ^ 2 + (β * (v - β * t) - α * u) ^ 2 =
        (v - β * t) ^ 2 + u ^ 2 := by
      calc
        (α * (v - β * t) + β * u) ^ 2 + (β * (v - β * t) - α * u) ^ 2 =
            (α ^ 2 + β ^ 2) * ((v - β * t) ^ 2 + u ^ 2) := by ring
        _ = (v - β * t) ^ 2 + u ^ 2 := by rw [hβ_sq]; ring
    rw [hrot]
    have hdiv := ht.2
    rw [ht₂_eq, lt_div_iff₀ hβ_pos] at hdiv
    have hw_lt_vt : w < v - β * t := by linarith
    have hw_sq_lt := (sq_lt_sq₀ hw_pos.le (hw_pos.trans hw_lt_vt).le).mpr hw_lt_vt
    linarith [hw_sq]
  have hx_t₂_eq_rollout := surveillanceTwoStageRollout_of_le α x₀ 0 t₂ ψ₁ ψ₂ le_rfl
  obtain ⟨hxt₂_0_rot, hxt₂_12_rot⟩ := hstage1_coords t₂ le_rfl
  have hβt₂ : β * t₂ = v - w := by rw [ht₂_eq]; field_simp [hβ_pos.ne']
  have hxI : case2ContactX α R x₀ = α * (v - w) := case2ContactX_eq hα₀ hα₁ hR hx₀ hesc hxB2
  have hyI : case2ContactY α R x₀ = x₀ 2 + β * (v - w) := by
    linarith [lim_case2ContactY_sub_target hα₀ hα₁ hR hx₀ hesc hxB2]
  have hxt₂_0 : surveillanceTwoStageRollout α x₀ 0 t₂ ψ₁ ψ₂ t₂ 0 =
      x₀ 0 - case2ContactX α R x₀ := by
    rw [hxt₂_0_rot, hβt₂, hxI, ← lim_x0_eq hα₀.le hα₁.le x₀]; dsimp only [v, u, β]; ring
  have hxt₂_12 : surveillanceTwoStageRollout α x₀ 0 t₂ ψ₁ ψ₂ t₂ 1 -
      surveillanceTwoStageRollout α x₀ 0 t₂ ψ₁ ψ₂ t₂ 2 = x₀ 1 - case2ContactY α R x₀ := by
    rw [hxt₂_12_rot, hβt₂, hyI]; linarith [lim_dy0_eq hα₀.le hα₁.le x₀]
  obtain ⟨⟨hI_dl, hI_sph⟩, -⟩ :=
    case2ContactPoint_mem_decisionLine_inter_sphere hα₀ hα₁ hR hx₀ hesc hxB2
  have hbdy_t₂ : dist (observerPos (surveillanceTwoStageRollout α x₀ 0 t₂ ψ₁ ψ₂ t₂))
      (targetPos (surveillanceTwoStageRollout α x₀ 0 t₂ ψ₁ ψ₂ t₂)) = R := by
    refine (sq_eq_sq₀ dist_nonneg hR.le).mp ?_
    rw [dist_observerPos_targetPos_sq, hxt₂_0, hxt₂_12]
    simpa only [case2ContactPoint_apply_zero, case2ContactPoint_apply_one] using
      (lim_sphere_iff_sq hR).mp hI_sph
  have hbear_t₂ :
      targetObserverBearing (surveillanceTwoStageRollout α x₀ 0 t₂ ψ₁ ψ₂ t₂) = lam₂ := by
    rw [targetObserverBearing_def, hxt₂_0, hxt₂_12]
  have htan_I : ⟪case2ContactPoint α R x₀ -ᵥ targetPos x₀, unitNorth⟫ =
      Real.sqrt (1 - α ^ 2) * dist (case2ContactPoint α R x₀) (targetPos x₀) := by
    rw [targetPos_def]
    exact (Sphere.existsUnique_nonneg_ray_mem_closedBall_apollonius_iff hα₀ hα₁
      norm_unitNorth).mp (mem_decisionLine_iff.mp hI_dl).2
  obtain ⟨-, hmem_apol, -, -, horth_apol⟩ :=
    Sphere.ray_apollonius_tangent_spec hα₀ hα₁ norm_unitNorth htan_I
  rw [← case2ApproachTime_def α R x₀] at hmem_apol horth_apol
  have hopt_eq_phase2 : optimalObservationTime α R x₀ = phase2ObservationTime α R lam₂ := by
    have hcos_lam₂ : Real.cos lam₂ = (x₀ 1 - case2ContactY α R x₀) / R := by
      simpa only [lam₂, case2ContactPoint_apply_zero, case2ContactPoint_apply_one] using
        lim_cos_planarBearing_of_sphere hR hI_sph
    have hopt_formula := optimalObservationTime_eq_of_mem_regionB2 hα₀ hα₁ hR hx₀ hesc hxB2
    have hopt_pos : 0 < optimalObservationTime α R x₀ := (mem_regionB2_iff.mp hxB2).1
    have hform_eq : phase2ObservationFormula α R lam₂ = optimalObservationTime α R x₀ := by
      rw [phase2ObservationFormula_def, hcos_lam₂, hopt_formula]; ring
    rw [phase2ObservationTime_def, hform_eq, max_eq_right hopt_pos.le]
  have ht₂_le_tf : t₂ ≤ t_f :=
    le_add_of_nonneg_right (optimalObservationTime_nonneg hα₀.le hα₁ hR.le x₀)
  have htraj_full :=
    isSurveillanceTrajectoryOn_surveillanceTwoStageRollout α x₀ ψ₁ ψ₂ ht₂_pos.le ht₂_le_tf
  have hobs_stage2 : ∀ t ∈ Icc t₂ t_f,
      surveillanceTwoStageRollout α x₀ 0 t₂ ψ₁ ψ₂ t ∈ surveillanceObservationSet R := by
    intro t ht
    rw [surveillanceTwoStageRollout_of_ge α x₀ 0 t₂ ψ₁ ψ₂ ht.1]
    have hbdy_roll : dist (observerPos (surveillanceRollout α x₀ 0 ψ₁ t₂))
        (targetPos (surveillanceRollout α x₀ 0 ψ₁ t₂)) = R := by rwa [← hx_t₂_eq_rollout]
    have hbear_roll : targetObserverBearing (surveillanceRollout α x₀ 0 ψ₁ t₂) = lam₂ := by
      rwa [← hx_t₂_eq_rollout]
    have ht_mem : t ∈ Icc t₂
        (t₂ + phase2ObservationTime α R
          (targetObserverBearing (surveillanceRollout α x₀ 0 ψ₁ t₂))) := by
      rwa [hbear_roll, ← hopt_eq_phase2]
    simpa only [hbear_roll] using
      surveillanceRollout_optimalHeadingPhase2_mem_observationSet hα₀ hα₁ hR hbdy_roll t₂ t ht_mem
  exact ⟨ht₂_pos, hesc_before, hxt₂_0, hxt₂_12, hbdy_t₂, hbear_t₂, hmem_apol, horth_apol,
    htraj_full, hobs_stage2, add_sub_cancel_left t₂ _⟩

end Papers.arxiv_2209_11289
end
