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

public import Papers.arxiv_2209_11289.ReachableConeBridge

/-!
# Disk-Versus-Decision-Line State Partition Criteria (`ℬ₁`, `ℬ₂`, `ℬ₃`)

This module formalizes the geometric disk-versus-decision-line classification lemmas of
Subsection IV-A of
`arXiv:2209.11289v1`, characterizing when a pre-contact state belongs to `ℬ₁`, `ℬ₂`, or `ℬ₃` in
terms of the position of `diskBottomPoint` and the number of intersections between
`decisionLine α (x₀ 2)` and the observation circle `Sphere.mk (observerPos x₀) R`.

## Main declarations

- `Papers.arxiv_2209_11289.mem_regionB3_of_diskBottomPoint_above`: if the bottom point `W` of the
  observation disk lies on or above the decision line, then `x₀ ∈ regionB3 α R`.
- `Papers.arxiv_2209_11289.subsingleton_decisionLine_inter_sphere_of_disk_below`,
  `Papers.arxiv_2209_11289.mem_regionB1_of_disk_below_decisionLine`: if every right-half-plane
  point of the closed observation disk lies on or beneath the decision line, the line-circle
  intersection is a subsingleton and `x₀ ∈ regionB1 α R`.
- `Papers.arxiv_2209_11289.mem_regionB2_union_regionB3_of_two_intersections`,
  `Papers.arxiv_2209_11289.mem_regionB2_of_two_intersections_and_fst_lt`: two distinct
  line-circle intersections yield `x₀ ∈ regionB2 α R ∪ regionB3 α R` (`optimalObservationTime ≠ 0`),
  and if one intersection lies strictly left of `x₀ 0`, then `x₀ ∈ regionB2 α R`.

## Source correspondence

Compiled TeX in `main.tex` (`arXiv:2209.11289v1`):
- `\label{thm:B3}`: `mem_regionB3_of_diskBottomPoint_above`.
- `\label{thm:B1}`: `subsingleton_decisionLine_inter_sphere_of_disk_below`,
  `mem_regionB1_of_disk_below_decisionLine`.
- `\label{thm:nonZero}`: `mem_regionB2_union_regionB3_of_two_intersections`.
- `\label{thm:B2}`: `mem_regionB2_of_two_intersections_and_fst_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_11289

open EuclideanGeometry MeasureTheory Set
open scoped Real EuclideanSpace RealInnerProductSpace

private lemma sp_planar_ext {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma sp_planar_dist_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private noncomputable def spAlongCoord (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  α * x₀ 0 + Real.sqrt (1 - α ^ 2) * (x₀ 1 - x₀ 2)

private lemma sp_along_signedDist_x0 {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    α * spAlongCoord α x₀ +
      Real.sqrt (1 - α ^ 2) * decisionLineSignedDist α x₀ = x₀ 0 := by
  have hsq : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by nlinarith)
  rw [spAlongCoord, decisionLineSignedDist_apply]
  calc
    α * (α * x₀ 0 + Real.sqrt (1 - α ^ 2) * (x₀ 1 - x₀ 2)) +
        Real.sqrt (1 - α ^ 2) * (Real.sqrt (1 - α ^ 2) * x₀ 0 - α * (x₀ 1 - x₀ 2)) =
      (α ^ 2 + Real.sqrt (1 - α ^ 2) ^ 2) * x₀ 0 := by ring
    _ = x₀ 0 := by rw [hsq]; ring

private lemma sp_along_signedDist_dy0 {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    Real.sqrt (1 - α ^ 2) * spAlongCoord α x₀ -
      α * decisionLineSignedDist α x₀ = x₀ 1 - x₀ 2 := by
  have hsq : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by nlinarith)
  rw [spAlongCoord, decisionLineSignedDist_apply]
  calc
    Real.sqrt (1 - α ^ 2) * (α * x₀ 0 + Real.sqrt (1 - α ^ 2) * (x₀ 1 - x₀ 2)) -
        α * (Real.sqrt (1 - α ^ 2) * x₀ 0 - α * (x₀ 1 - x₀ 2)) =
      (α ^ 2 + Real.sqrt (1 - α ^ 2) ^ 2) * (x₀ 1 - x₀ 2) := by ring
    _ = x₀ 1 - x₀ 2 := by rw [hsq]; ring

private lemma sp_signedDist_le_neg_mul_iff {α R : ℝ} (hα₀ : 0 < α)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    decisionLineSignedDist α x₀ ≤ -α * R ↔
      decisionLineSlope α * x₀ 0 ≤ (x₀ 1 - x₀ 2) - R := by
  rw [decisionLineSignedDist_apply, decisionLineSlope_def, div_mul_eq_mul_div, div_le_iff₀ hα₀]
  constructor <;> intro h <;> linarith

private lemma chord_along_sq_add_signedDist_sq {α R : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    {x₀ : EuclideanSpace ℝ (Fin 3)} {p : EuclideanSpace ℝ (Fin 2)}
    (hp_dl : p ∈ decisionLine α (x₀ 2))
    (hp_sph : p ∈ (Sphere.mk (observerPos x₀) R : Set (EuclideanSpace ℝ (Fin 2)))) :
    (p 0 / α - spAlongCoord α x₀) ^ 2 + decisionLineSignedDist α x₀ ^ 2 = R ^ 2 := by
  obtain ⟨-, hp_sl⟩ := (mem_decisionLine_iff_slope hα₀ hα₁).mp hp_dl
  have hsq_β : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by nlinarith)
  set vp : ℝ := p 0 / α
  have hpx : p 0 = α * vp := by dsimp [vp]; field_simp [hα₀.ne']
  have hpy : p 1 - x₀ 2 = Real.sqrt (1 - α ^ 2) * vp := by
    rw [hp_sl, decisionLineSlope_def, hpx]
    field_simp [hα₀.ne']
  have hs : (p 0 - x₀ 0) ^ 2 + (p 1 - x₀ 1) ^ 2 = R ^ 2 := by
    have hd : dist p (observerPos x₀) = R := hp_sph
    rw [← sq_eq_sq₀ dist_nonneg hR.le, sp_planar_dist_sq] at hd
    simpa only [observerPos_apply_zero, observerPos_apply_one] using hd
  have hdx_id :
      α * (p 0 - x₀ 0) + Real.sqrt (1 - α ^ 2) * ((p 1 - x₀ 2) - (x₀ 1 - x₀ 2)) =
        vp - spAlongCoord α x₀ := by
    rw [hpx, hpy, spAlongCoord]
    calc
      α * (α * vp - x₀ 0) +
          Real.sqrt (1 - α ^ 2) * (Real.sqrt (1 - α ^ 2) * vp - (x₀ 1 - x₀ 2)) =
        (α ^ 2 + Real.sqrt (1 - α ^ 2) ^ 2) * vp -
          (α * x₀ 0 + Real.sqrt (1 - α ^ 2) * (x₀ 1 - x₀ 2)) := by ring
      _ = vp - (α * x₀ 0 + Real.sqrt (1 - α ^ 2) * (x₀ 1 - x₀ 2)) := by rw [hsq_β]; ring
  have hdy_id :
      Real.sqrt (1 - α ^ 2) * (p 0 - x₀ 0) - α * ((p 1 - x₀ 2) - (x₀ 1 - x₀ 2)) =
        -decisionLineSignedDist α x₀ := by
    rw [hpx, hpy, decisionLineSignedDist_apply]
    ring
  calc
    (vp - spAlongCoord α x₀) ^ 2 + decisionLineSignedDist α x₀ ^ 2 =
        (vp - spAlongCoord α x₀) ^ 2 + (-decisionLineSignedDist α x₀) ^ 2 := by ring
    _ = (α * (p 0 - x₀ 0) + Real.sqrt (1 - α ^ 2) * ((p 1 - x₀ 2) - (x₀ 1 - x₀ 2))) ^ 2 +
          (Real.sqrt (1 - α ^ 2) * (p 0 - x₀ 0) - α * ((p 1 - x₀ 2) - (x₀ 1 - x₀ 2))) ^ 2 := by
        rw [hdx_id, hdy_id]
    _ = (α ^ 2 + Real.sqrt (1 - α ^ 2) ^ 2) * ((p 0 - x₀ 0) ^ 2 + (p 1 - x₀ 1) ^ 2) := by ring
    _ = R ^ 2 := by rw [hsq_β, hs]; ring

/-! ### Disk-versus-decision-line classification rules (`ℬ₁`, `ℬ₂`, `ℬ₃`) -/

/-- If the bottom point `W` of the observation disk lies on or above the decision line
(`decisionLineSlope α * x₀ 0 ≤ (x₀ 1 - x₀ 2) - R`), then `x₀ ∈ regionB3 α R`. -/
theorem mem_regionB3_of_diskBottomPoint_above {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hx₀ : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀))
    (hW : decisionLineSlope α * x₀ 0 ≤ (x₀ 1 - x₀ 2) - R) :
    x₀ ∈ regionB3 α R :=
  (mem_regionB3_iff_geom hα₀ hα₁ hR hx₀ hesc).mpr hW

/-- When every right-half-plane point of the closed observation disk lies on or beneath
`decisionLine α (x₀ 2)` (`0 < α < 1`), the intersection of `decisionLine α (x₀ 2)` with the
observation circle `Sphere.mk (observerPos x₀) R` contains at most one point. -/
theorem subsingleton_decisionLine_inter_sphere_of_disk_below {α R : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hdisk : ∀ z ∈ Metric.closedBall (observerPos x₀) R,
      0 ≤ z 0 → z 1 - x₀ 2 ≤ decisionLineSlope α * z 0) :
    (decisionLine α (x₀ 2) ∩
      (Sphere.mk (observerPos x₀) R : Set (EuclideanSpace ℝ (Fin 2)))).Subsingleton := by
  intro p₁ hp₁ p₂ hp₂
  by_contra hne
  obtain ⟨hp₁_dl, hp₁_sph⟩ := hp₁
  obtain ⟨hp₂_dl, hp₂_sph⟩ := hp₂
  obtain ⟨hp₁_0, hp₁_sl⟩ := (mem_decisionLine_iff_slope hα₀ hα₁).mp hp₁_dl
  obtain ⟨hp₂_0, hp₂_sl⟩ := (mem_decisionLine_iff_slope hα₀ hα₁).mp hp₂_dl
  let m : EuclideanSpace ℝ (Fin 2) := midpoint ℝ p₁ p₂
  have hm_lt : dist (observerPos x₀) m < R := by
    have hs := Sphere.dist_center_midpoint_lt_radius (s := Sphere.mk (observerPos x₀) R)
      hp₁_sph hp₂_sph hne
    simpa only [Sphere.mk_center, Sphere.mk_radius] using hs
  have hm_0 : m 0 = (p₁ 0 + p₂ 0) / 2 := by
    dsimp [m]
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hm_1 : m 1 = (p₁ 1 + p₂ 1) / 2 := by
    dsimp [m]
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  let ε : ℝ := R - dist (observerPos x₀) m
  have hε_pos : 0 < ε := sub_pos.mpr hm_lt
  let z : EuclideanSpace ℝ (Fin 2) := planarPoint (m 0) (m 1 + ε)
  have hz_ball : z ∈ Metric.closedBall (observerPos x₀) R := by
    rw [Metric.mem_closedBall]
    have hzm : dist z m = ε := by
      have hsq : dist z m ^ 2 = ε ^ 2 := by
        rw [sp_planar_dist_sq]
        simp [z]
      exact (sq_eq_sq₀ dist_nonneg hε_pos.le).mp hsq
    calc
      dist z (observerPos x₀) ≤ dist z m + dist m (observerPos x₀) := dist_triangle z m _
      _ = ε + dist (observerPos x₀) m := by rw [hzm, dist_comm m]
      _ = R := sub_add_cancel R _
  have hz_0 : 0 ≤ z 0 := by
    simp only [z, planarPoint_apply_zero, hm_0]
    linarith
  have hle := hdisk z hz_ball hz_0
  simp only [z, planarPoint_apply_zero, planarPoint_apply_one, hm_0, hm_1] at hle
  linarith

/-- If every right-half-plane point of the closed observation disk lies on or beneath the decision
line, then `x₀ ∈ regionB1 α R`. -/
theorem mem_regionB1_of_disk_below_decisionLine {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hx₀ : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀))
    (hdisk : ∀ z ∈ Metric.closedBall (observerPos x₀) R,
      0 ≤ z 0 → z 1 - x₀ 2 ≤ decisionLineSlope α * z 0) :
    x₀ ∈ regionB1 α R := by
  rw [mem_regionB1_iff_geom hα₀ hα₁ hR hx₀ hesc]
  by_contra hnot
  push Not at hnot
  obtain ⟨hu_lt, hv_pos⟩ := hnot
  set β : ℝ := Real.sqrt (1 - α ^ 2)
  have hc : 0 < 1 - α ^ 2 := by nlinarith
  have hβ_sq : β ^ 2 = 1 - α ^ 2 := Real.sq_sqrt hc.le
  set u : ℝ := decisionLineSignedDist α x₀
  set v : ℝ := spAlongCoord α x₀
  have hu_nonneg : 0 ≤ u := by
    have hcenter : observerPos x₀ ∈ Metric.closedBall (observerPos x₀) R :=
      Metric.mem_closedBall_self hR.le
    have hle := hdisk (observerPos x₀) hcenter (by rwa [observerPos_apply_zero])
    simp only [observerPos_apply_zero, observerPos_apply_one, decisionLineSlope_def,
      div_mul_eq_mul_div, le_div_iff₀ hα₀] at hle
    have hu_def : u = β * x₀ 0 - α * (x₀ 1 - x₀ 2) := decisionLineSignedDist_apply α x₀
    change (x₀ 1 - x₀ 2) * α ≤ β * x₀ 0 at hle
    linarith
  have hε_pos : 0 < R - u := sub_pos.mpr hu_lt
  let zm : EuclideanSpace ℝ (Fin 2) := planarPoint (α * v) (x₀ 2 + β * v)
  let zplus : EuclideanSpace ℝ (Fin 2) := planarPoint (α * v) (x₀ 2 + β * v + (R - u))
  have hdist_zm : dist zm (observerPos x₀) = u := by
    refine (sq_eq_sq₀ dist_nonneg hu_nonneg).mp ?_
    rw [sp_planar_dist_sq]
    simp only [zm, planarPoint_apply_zero, planarPoint_apply_one, observerPos_apply_zero,
      observerPos_apply_one]
    have hx0_vu : α * v + β * u = x₀ 0 := sp_along_signedDist_x0 hα₀.le hα₁.le x₀
    have hdy_vu : β * v - α * u = x₀ 1 - x₀ 2 := sp_along_signedDist_dy0 hα₀.le hα₁.le x₀
    have hdx : α * v - x₀ 0 = -β * u := by linarith
    have hdy : x₀ 2 + β * v - x₀ 1 = α * u := by linarith
    rw [hdx, hdy]
    calc
      (-β * u) ^ 2 + (α * u) ^ 2 = (α ^ 2 + β ^ 2) * u ^ 2 := by ring
      _ = u ^ 2 := by rw [hβ_sq]; ring
  have hdist_step : dist zplus zm = R - u := by
    refine (sq_eq_sq₀ dist_nonneg hε_pos.le).mp ?_
    rw [sp_planar_dist_sq]
    simp [zplus, zm]
  have hzplus_ball : zplus ∈ Metric.closedBall (observerPos x₀) R := by
    rw [Metric.mem_closedBall]
    calc
      dist zplus (observerPos x₀) ≤ dist zplus zm + dist zm (observerPos x₀) :=
        dist_triangle zplus zm _
      _ = (R - u) + u := by rw [hdist_step, hdist_zm]
      _ = R := sub_add_cancel R u
  have hzplus_0 : 0 ≤ zplus 0 := by
    simp only [zplus, planarPoint_apply_zero]
    exact mul_nonneg hα₀.le hv_pos.le
  have hle := hdisk zplus hzplus_ball hzplus_0
  simp only [zplus, planarPoint_apply_zero, planarPoint_apply_one, decisionLineSlope_def] at hle
  change x₀ 2 + β * v + (R - u) - x₀ 2 ≤ β / α * (α * v) at hle
  have hcancel : β / α * (α * v) = β * v := by field_simp [hα₀.ne']
  rw [hcancel] at hle
  linarith

/-- If `decisionLine α (x₀ 2)` intersects `Sphere.mk (observerPos x₀) R` in two distinct points,
then `x₀ ∈ regionB2 α R ∪ regionB3 α R` and `optimalObservationTime α R x₀ ≠ 0`. -/
theorem mem_regionB2_union_regionB3_of_two_intersections {α R : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    (hx₀ : 0 ≤ x₀ 0) (hesc : R < dist (observerPos x₀) (targetPos x₀))
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} (hne : p₁ ≠ p₂)
    (hp₁ : p₁ ∈ decisionLine α (x₀ 2) ∩
      (Sphere.mk (observerPos x₀) R : Set (EuclideanSpace ℝ (Fin 2))))
    (hp₂ : p₂ ∈ decisionLine α (x₀ 2) ∩
      (Sphere.mk (observerPos x₀) R : Set (EuclideanSpace ℝ (Fin 2)))) :
    x₀ ∈ regionB2 α R ∪ regionB3 α R ∧ optimalObservationTime α R x₀ ≠ 0 := by
  obtain ⟨hp₁_dl, hp₁_sph⟩ := hp₁
  obtain ⟨hp₂_dl, hp₂_sph⟩ := hp₂
  obtain ⟨hp₁_0, hp₁_sl⟩ := (mem_decisionLine_iff_slope hα₀ hα₁).mp hp₁_dl
  obtain ⟨hp₂_0, hp₂_sl⟩ := (mem_decisionLine_iff_slope hα₀ hα₁).mp hp₂_dl
  set u : ℝ := decisionLineSignedDist α x₀
  set v : ℝ := spAlongCoord α x₀
  set v₁ : ℝ := p₁ 0 / α
  set v₂ : ℝ := p₂ 0 / α
  have hv₁_nonneg : 0 ≤ v₁ := div_nonneg hp₁_0 hα₀.le
  have hv₂_nonneg : 0 ≤ v₂ := div_nonneg hp₂_0 hα₀.le
  have hv₁₂_ne : v₁ ≠ v₂ := by
    intro hv_eq
    have hx_eq : p₁ 0 = p₂ 0 := by
      have h1 : p₁ 0 = α * v₁ := by dsimp [v₁]; field_simp [hα₀.ne']
      have h2 : p₂ 0 = α * v₂ := by dsimp [v₂]; field_simp [hα₀.ne']
      rw [h1, h2, hv_eq]
    apply hne
    apply sp_planar_ext hx_eq
    linarith [hp₁_sl, hp₂_sl, show decisionLineSlope α * p₁ 0 = decisionLineSlope α * p₂ 0 by
      rw [hx_eq]]
  have hc₁ : (v₁ - v) ^ 2 + u ^ 2 = R ^ 2 :=
    chord_along_sq_add_signedDist_sq hα₀ hα₁ hR hp₁_dl hp₁_sph
  have hc₂ : (v₂ - v) ^ 2 + u ^ 2 = R ^ 2 :=
    chord_along_sq_add_signedDist_sq hα₀ hα₁ hR hp₂_dl hp₂_sph
  have hsum_v : v₁ + v₂ = 2 * v := by
    have hdiff_sq : (v₁ - v₂) * (v₁ + v₂ - 2 * v) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff_sq with h12 | hsum
    · exact False.elim (hv₁₂_ne (sub_eq_zero.mp h12))
    · linarith
  have hv_pos : 0 < v := by
    rcases hv₁_nonneg.eq_or_lt with hv₁0 | hv₁_pos
    · have hv₂_pos : 0 < v₂ :=
        hv₂_nonneg.lt_of_ne' fun hv₂0 ↦ hv₁₂_ne (hv₁0.symm.trans hv₂0.symm)
      linarith
    · linarith
  have hv₁_ne_v : v₁ - v ≠ 0 := by
    intro h0
    have hv₁_eq : v₁ = v := sub_eq_zero.mp h0
    have hv₂_eq : v₂ = v := by linarith
    exact hv₁₂_ne (hv₁_eq.trans hv₂_eq.symm)
  have hu_lt_R : u < R := by
    have hu_sq : u ^ 2 < R ^ 2 := by nlinarith [sq_pos_of_ne_zero hv₁_ne_v]
    have habs : |u| < R := (sq_lt_sq₀ (abs_nonneg u) hR.le).mp (by rwa [sq_abs])
    exact (abs_lt.mp habs).2
  have hnot_B1 : x₀ ∉ regionB1 α R := by
    rw [mem_regionB1_iff_geom hα₀ hα₁ hR hx₀ hesc]
    change ¬ (R ≤ u ∨ v ≤ 0)
    push Not
    exact ⟨hu_lt_R, hv_pos⟩
  have huniv : x₀ ∈ regionB1 α R ∪ regionB2 α R ∪ regionB3 α R := by
    rw [regionB1_union_regionB2_union_regionB3_eq_univ hα₀.le hα₁ hR]
    exact mem_univ x₀
  have hmem_23 : x₀ ∈ regionB2 α R ∪ regionB3 α R := by
    rcases huniv with (h1 | h2) | h3
    · exact False.elim (hnot_B1 h1)
    · exact Or.inl h2
    · exact Or.inr h3
  exact ⟨hmem_23, fun h0 ↦ hnot_B1 (mem_regionB1_iff.mpr h0)⟩

/-- If `decisionLine α (x₀ 2)` intersects `Sphere.mk (observerPos x₀) R` in two distinct points
`p₁ ≠ p₂` and either `p₁ 0 < x₀ 0` or `p₂ 0 < x₀ 0`, then `x₀ ∈ regionB2 α R`. -/
theorem mem_regionB2_of_two_intersections_and_fst_lt {α R : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    (hx₀ : 0 ≤ x₀ 0) (hesc : R < dist (observerPos x₀) (targetPos x₀))
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} (hne : p₁ ≠ p₂)
    (hp₁ : p₁ ∈ decisionLine α (x₀ 2) ∩
      (Sphere.mk (observerPos x₀) R : Set (EuclideanSpace ℝ (Fin 2))))
    (hp₂ : p₂ ∈ decisionLine α (x₀ 2) ∩
      (Sphere.mk (observerPos x₀) R : Set (EuclideanSpace ℝ (Fin 2))))
    (h_fst : p₁ 0 < x₀ 0 ∨ p₂ 0 < x₀ 0) :
    x₀ ∈ regionB2 α R := by
  have hmem_23 :=
    (mem_regionB2_union_regionB3_of_two_intersections hα₀ hα₁ hR hx₀ hesc hne hp₁ hp₂).1
  rcases hmem_23 with hB2 | hB3
  · exact hB2
  · exfalso
    have hW := (mem_regionB3_iff_geom hα₀ hα₁ hR hx₀ hesc).mp hB3
    set β : ℝ := Real.sqrt (1 - α ^ 2)
    have hc : 0 < 1 - α ^ 2 := by nlinarith
    have hβ_pos : 0 < β := Real.sqrt_pos.mpr hc
    have hβ_sq : β ^ 2 = 1 - α ^ 2 := Real.sq_sqrt hc.le
    set u : ℝ := decisionLineSignedDist α x₀
    set v : ℝ := spAlongCoord α x₀
    have hu_le : u ≤ -α * R := (sp_signedDist_le_neg_mul_iff hα₀ x₀).mpr hW
    have h_no_left : ∀ p : EuclideanSpace ℝ (Fin 2),
        p ∈ decisionLine α (x₀ 2) ∩
          (Sphere.mk (observerPos x₀) R : Set (EuclideanSpace ℝ (Fin 2))) →
        ¬ p 0 < x₀ 0 := by
      rintro p ⟨hp_dl, hp_sph⟩ hlt
      set vp : ℝ := p 0 / α
      have hpx : p 0 = α * vp := by dsimp [vp]; field_simp [hα₀.ne']
      have hchord : (vp - v) ^ 2 + u ^ 2 = R ^ 2 :=
        chord_along_sq_add_signedDist_sq hα₀ hα₁ hR hp_dl hp_sph
      have hx0_vu : α * v + β * u = x₀ 0 := sp_along_signedDist_x0 hα₀.le hα₁.le x₀
      have hdiff_lt : β * (-u) < α * (v - vp) := by
        rw [hpx, ← hx0_vu] at hlt
        linarith
      have hpos_lhs : 0 < β * (-u) := mul_pos hβ_pos (by nlinarith)
      have hsq_lt : (β * (-u)) ^ 2 < (α * (v - vp)) ^ 2 :=
        (sq_lt_sq₀ hpos_lhs.le (le_of_lt (hpos_lhs.trans hdiff_lt))).mpr hdiff_lt
      have hu_sq_ge : (α * R) ^ 2 ≤ (-u) ^ 2 :=
        (sq_le_sq₀ (by positivity) (by nlinarith)).mpr (by linarith)
      have hcontra : (1 - α ^ 2) * (α ^ 2 * R ^ 2) < α ^ 2 * (R ^ 2 - u ^ 2) := by
        have h1 : β ^ 2 * (α ^ 2 * R ^ 2) ≤ (β * (-u)) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg β)
        have h2 : (α * (v - vp)) ^ 2 = α ^ 2 * (R ^ 2 - u ^ 2) := by
          have hv_sq : (v - vp) ^ 2 = R ^ 2 - u ^ 2 := by linarith [hchord]
          rw [mul_pow, hv_sq]
        rw [← hβ_sq]
        linarith
      have hu_sq_lt : u ^ 2 < α ^ 2 * R ^ 2 := by
        have hpos_a2 : 0 < α ^ 2 := sq_pos_of_pos hα₀
        nlinarith
      nlinarith
    rcases h_fst with h1 | h2
    · exact h_no_left p₁ hp₁ h1
    · exact h_no_left p₂ hp₂ h2

end Papers.arxiv_2209_11289
end
