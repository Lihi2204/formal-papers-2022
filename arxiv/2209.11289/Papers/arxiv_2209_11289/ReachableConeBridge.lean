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

public import Papers.arxiv_2209_11289.DecisionLine
public import Papers.arxiv_2209_11289.ObservationOptimality

/-!
# Variational-to-Geometric Bridge and Initial State-Space Partition

This module formalizes the variational-to-geometric bridge and the exact geometric criteria for
regions `ℬ₁`, `ℬ₂`, and `ℬ₃` in Section IV-A of
`arXiv:2209.11289v1`, connecting achievable observation durations from any pre-contact state to
points on the initial observation circle inside `reachableCone`.

## Main declarations

- `Papers.arxiv_2209_11289.achievableObservationDurations_upper_bound_via_sphere`,
  `Papers.arxiv_2209_11289.le_optimalObservationTime_of_sphere_mem_reachableCone`:
  variational-to-geometric bridge relating achievable observation durations and
  `optimalObservationTime` to points on the initial observation circle inside `reachableCone`.
- `Papers.arxiv_2209_11289.mem_regionB3_iff_geom`,
  `Papers.arxiv_2209_11289.mem_regionB3_iff_diskBottomPoint_mem_reachableCone`,
  `Papers.arxiv_2209_11289.mem_regionB1_iff_geom`,
  `Papers.arxiv_2209_11289.mem_regionB1_iff_le_decisionLineSignedDist_of_pos`,
  `Papers.arxiv_2209_11289.mem_regionB2_iff_geom`: necessary and sufficient geometric
  characterizations of `ℬ₁`, `ℬ₂`, and `ℬ₃` in the pre-contact right half-plane.

## Source correspondence

Compiled TeX in `main.tex` (`arXiv:2209.11289v1`):
- `\label{sec:ApproachPhase}`, `\label{thm:B1}`:
  `achievableObservationDurations_upper_bound_via_sphere`,
  `le_optimalObservationTime_of_sphere_mem_reachableCone`,
  `mem_regionB3_iff_geom`, `mem_regionB3_iff_diskBottomPoint_mem_reachableCone`,
  `mem_regionB1_iff_geom`, `mem_regionB1_iff_le_decisionLineSignedDist_of_pos`,
  `mem_regionB2_iff_geom`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_11289

open EuclideanGeometry MeasureTheory Set
open scoped Real EuclideanSpace RealInnerProductSpace

/-! ### Internal planar coordinate and orthonormal-rotation helpers -/

private lemma rcb_planar_ext {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma rcb_planar_dist_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma rcb_planar_inner (p q : EuclideanSpace ℝ (Fin 2)) :
    ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma rcb_sq_le_sub_sq_of_nonpos_of_nonneg {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    a ^ 2 ≤ (b - a) ^ 2 := by
  nlinarith

private lemma rcb_sphere_observerPos_iff_sq {R : ℝ} (hR : 0 < R)
    {x₀ : EuclideanSpace ℝ (Fin 3)} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ (Sphere.mk (observerPos x₀) R : Set (EuclideanSpace ℝ (Fin 2))) ↔
      (x₀ 0 - z 0) ^ 2 + (x₀ 1 - z 1) ^ 2 = R ^ 2 := by
  rw [Sphere.mem_coe, mem_sphere, Sphere.mk_center, Sphere.mk_radius,
    ← sq_eq_sq₀ dist_nonneg hR.le, rcb_planar_dist_sq, observerPos_apply_zero,
    observerPos_apply_one]
  constructor <;> intro h <;> linarith

private lemma rcb_cos_planarBearing_of_sphere_observerPos {R : ℝ} (hR : 0 < R)
    {x₀ : EuclideanSpace ℝ (Fin 3)} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ (Sphere.mk (observerPos x₀) R : Set (EuclideanSpace ℝ (Fin 2)))) :
    Real.cos (planarBearing (x₀ 0 - z 0) (x₀ 1 - z 1)) = (x₀ 1 - z 1) / R := by
  have hsq : (x₀ 0 - z 0) ^ 2 + (x₀ 1 - z 1) ^ 2 = R ^ 2 :=
    (rcb_sphere_observerPos_iff_sq hR).mp hz
  have hne : x₀ 0 - z 0 ≠ 0 ∨ x₀ 1 - z 1 ≠ 0 := by
    by_contra! h0
    rw [h0.1, h0.2] at hsq
    nlinarith
  rw [cos_planarBearing hne, hsq, Real.sqrt_sq hR.le]

/-! ### Variational-to-geometric bridge via the initial observation circle and reachable cone -/

private lemma continuous_observerPos : Continuous observerPos := by
  have heq : observerPos = fun x : EuclideanSpace ℝ (Fin 3) ↦
      x 0 • planarPoint 1 0 + x 1 • planarPoint 0 1 := by
    ext x i
    fin_cases i <;> simp
  rw [heq]
  exact ((EuclideanSpace.proj 0).continuous.smul continuous_const).add
    ((EuclideanSpace.proj 1).continuous.smul continuous_const)

private lemma continuous_targetPos : Continuous targetPos := by
  have heq : targetPos = fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 • planarPoint 0 1 := by
    ext x i
    fin_cases i <;> simp
  rw [heq]
  exact (EuclideanSpace.proj 2).continuous.smul continuous_const

/-- **First-entry upper bound via the observation circle**: for `0 < α < 1`, `0 < R`, and any
pre-contact initial state `x₀` satisfying `R < dist (observerPos x₀) (targetPos x₀)`, every
achievable observation duration `d ∈ achievableObservationDurations α R x₀` is bounded above by
`phase2ObservationTime α R (planarBearing (x₀ 0 - z 0) (x₀ 1 - z 1))` for some point `z` on
`Sphere.mk (observerPos x₀) R` belonging to `reachableCone α (x₀ 2)`. -/
theorem achievableObservationDurations_upper_bound_via_sphere {α R : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hesc : R < dist (observerPos x₀) (targetPos x₀)) {d : ℝ}
    (hd : d ∈ achievableObservationDurations α R x₀) :
    ∃ z ∈ (Sphere.mk (observerPos x₀) R : Set (EuclideanSpace ℝ (Fin 2))),
      z ∈ reachableCone α (x₀ 2) ∧
        d ≤ phase2ObservationTime α R (planarBearing (x₀ 0 - z 0) (x₀ 1 - z 1)) := by
  obtain ⟨t₂, t_f, x, ψ, ht₂, ht₂f, rfl, hx0, htraj, hobs⟩ :=
    mem_achievableObservationDurations_iff.mp hd
  let g : ℝ → ℝ := fun t ↦ dist (observerPos (x t)) (targetPos (x t))
  have hcont_g : ContinuousOn g (Icc 0 t₂) := by
    have hcont_x : ContinuousOn x (Icc 0 t₂) := htraj.continuousOn.mono (Icc_subset_Icc_right ht₂f)
    exact Continuous.comp_continuousOn continuous_dist
      ((continuous_observerPos.comp_continuousOn hcont_x).prodMk
        (continuous_targetPos.comp_continuousOn hcont_x))
  have hg0 : R < g 0 := by simpa [g, hx0] using hesc
  have hgt₂ : g t₂ ≤ R := mem_surveillanceObservationSet_iff.mp (hobs t₂ ⟨le_rfl, ht₂f⟩)
  obtain ⟨t_e, ht_e, hgte⟩ :=
    intermediate_value_Icc' ht₂ hcont_g ⟨hgt₂, hg0.le⟩
  have hbdy : dist (observerPos (x t_e)) (targetPos (x t_e)) = R := hgte
  let z : EuclideanSpace ℝ (Fin 2) := observerPos x₀ - (observerPos (x t_e) - targetPos (x t_e))
  have hz_sphere : z ∈ (Sphere.mk (observerPos x₀) R : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Sphere.mem_coe, mem_sphere, Sphere.mk_center, Sphere.mk_radius, dist_eq_norm]
    have hsub : z - observerPos x₀ = -(observerPos (x t_e) - targetPos (x t_e)) := by
      dsimp [z]
      abel
    rw [hsub, norm_neg, ← dist_eq_norm, hbdy]
  have hz_cone : z ∈ reachableCone α (x₀ 2) := by
    rw [reachableCone_def, mem_ofPred_eq]
    refine ⟨t_e, ht_e.1, ?_⟩
    rw [Sphere.ray_mem_closedBall_apollonius_iff hα₀.le hα₁ norm_unitNorth ht_e.1]
    have hxt_e_2 : x t_e 2 = x₀ 2 + t_e := by
      have htc := htraj.target_coord_eq ⟨ht_e.1, ht_e.2.trans ht₂f⟩
      rw [hx0] at htc
      linarith
    have hray_eq : (t_e • unitNorth) +ᵥ planarPoint 0 (x₀ 2) = targetPos (x t_e) := by
      apply rcb_planar_ext
      · simp [vadd_eq_add]
      · simp [vadd_eq_add, hxt_e_2, add_comm]
    have hdiff_eq : targetPos (x t_e) - z = observerPos (x t_e) - observerPos (x 0) := by
      dsimp [z]
      rw [hx0]
      abel
    rw [hray_eq, dist_eq_norm, hdiff_eq, ← dist_eq_norm]
    simpa only [sub_zero] using htraj.dist_observerPos_le_of_mem hα₀.le
      ⟨le_rfl, ht₂.trans ht₂f⟩ ⟨ht_e.1, ht_e.2.trans ht₂f⟩ ht_e.1
  have hbear : targetObserverBearing (x t_e) = planarBearing (x₀ 0 - z 0) (x₀ 1 - z 1) := by
    rw [targetObserverBearing_def]
    congr 1
    · simp [z]
    · simp [z]
  have htraj_rem : IsSurveillanceTrajectoryOn α x ψ t_e t_f :=
    htraj.mono ht_e.1 (ht_e.2.trans ht₂f) le_rfl
  have hle_phase2 : t_f - t_e ≤ phase2ObservationTime α R (targetObserverBearing (x t_e)) :=
    (observationDuration_le_phase2ObservationTime hα₀ hα₁ hR (ht_e.2.trans ht₂f) hbdy htraj_rem rfl
      (hobs t_f ⟨ht₂f, le_rfl⟩)).1
  refine ⟨z, hz_sphere, hz_cone, ?_⟩
  rw [← hbear]
  linarith [ht_e.2]

/-- **Constructive two-stage lower bound via the observation circle**: for `0 < α < 1`, `0 < R`,
and `R < dist (observerPos x₀) (targetPos x₀)`, every point `z` on `Sphere.mk (observerPos x₀) R`
inside `reachableCone α (x₀ 2)` realizes
`phase2ObservationTime α R (planarBearing (x₀ 0 - z 0) (x₀ 1 - z 1))` as an achievable observation
duration, bounding `optimalObservationTime α R x₀` from below. -/
theorem le_optimalObservationTime_of_sphere_mem_reachableCone {α R : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hesc : R < dist (observerPos x₀) (targetPos x₀)) {z : EuclideanSpace ℝ (Fin 2)}
    (hz_sphere : z ∈ (Sphere.mk (observerPos x₀) R : Set (EuclideanSpace ℝ (Fin 2))))
    (hz_cone : z ∈ reachableCone α (x₀ 2)) :
    phase2ObservationTime α R (planarBearing (x₀ 0 - z 0) (x₀ 1 - z 1)) ∈
        achievableObservationDurations α R x₀ ∧
      phase2ObservationTime α R (planarBearing (x₀ 0 - z 0) (x₀ 1 - z 1)) ≤
        optimalObservationTime α R x₀ := by
  have hz_ne_tgt : z ≠ planarPoint 0 (x₀ 2) := by
    intro h_eq
    have hdist : dist (observerPos x₀) (targetPos x₀) = R := by
      have hs : dist z (observerPos x₀) = R := hz_sphere
      rw [h_eq, dist_comm, ← targetPos_def] at hs
      exact hs
    exact hesc.ne' hdist
  have hex_t₂ : ∃ t₂ : ℝ, 0 < t₂ ∧
      dist ((t₂ • unitNorth) +ᵥ planarPoint 0 (x₀ 2)) z = α * t₂ := by
    have hcone := (mem_reachableCone_iff hα₀ hα₁).mp hz_cone
    have hinner : ⟪z -ᵥ planarPoint 0 (x₀ 2), unitNorth⟫ = z 1 - x₀ 2 := by
      rw [vsub_eq_sub, rcb_planar_inner]
      simp
    rw [← hinner] at hcone
    rcases lt_or_eq_of_le hcone with hlt | heq
    · obtain ⟨hs₁, -, hmem₁, -, -⟩ :=
        Sphere.ray_mem_closedBall_apollonius_iff_mem_Icc hα₀ hα₁ norm_unitNorth hlt
      set s₁ : ℝ :=
        (⟪z -ᵥ planarPoint 0 (x₀ 2), unitNorth⟫ -
          Real.sqrt (⟪z -ᵥ planarPoint 0 (x₀ 2), unitNorth⟫ ^ 2 -
            (1 - α ^ 2) * dist z (planarPoint 0 (x₀ 2)) ^ 2)) / (1 - α ^ 2)
      have hd₁ : dist ((s₁ • unitNorth) +ᵥ planarPoint 0 (x₀ 2)) z = α * s₁ := by
        rw [Sphere.mem_apollonius_iff hα₀.le (by nlinarith)] at hmem₁
        have hdt : dist ((s₁ • unitNorth) +ᵥ planarPoint 0 (x₀ 2)) (planarPoint 0 (x₀ 2)) = s₁ := by
          rw [dist_eq_norm_vsub, vadd_vsub, norm_smul, Real.norm_of_nonneg hs₁, norm_unitNorth,
            mul_one]
        rwa [hdt] at hmem₁
      have hs₁_pos : 0 < s₁ := by
        refine hs₁.lt_of_ne' fun h0 ↦ hz_ne_tgt ?_
        have hd0 : dist (((0 : ℝ) • unitNorth) +ᵥ planarPoint 0 (x₀ 2)) z = α * 0 := by
          simpa only [← h0] using hd₁
        rw [zero_smul, zero_vadd, mul_zero, dist_comm] at hd0
        exact dist_eq_zero.mp hd0
      exact ⟨s₁, hs₁_pos, hd₁⟩
    · obtain ⟨-, -, hd₀, -, -⟩ :=
        Sphere.ray_apollonius_tangent_spec hα₀ hα₁ norm_unitNorth heq.symm
      let s₀ : ℝ := dist z (planarPoint 0 (x₀ 2)) / Real.sqrt (1 - α ^ 2)
      have hs₀_pos : 0 < s₀ :=
        div_pos (dist_pos.mpr hz_ne_tgt) (Real.sqrt_pos.mpr (by nlinarith))
      exact ⟨s₀, hs₀_pos, hd₀⟩
  obtain ⟨t₂, ht₂_pos, hdist_t₂⟩ := hex_t₂
  let dx₁ : ℝ := x₀ 2 + t₂ - z 1
  let dy₁ : ℝ := -z 0
  have hnorm₁_sq : dx₁ ^ 2 + dy₁ ^ 2 = (α * t₂) ^ 2 := by
    have hsq : dist ((t₂ • unitNorth) +ᵥ planarPoint 0 (x₀ 2)) z ^ 2 = (α * t₂) ^ 2 := by
      rw [hdist_t₂]
    rw [rcb_planar_dist_sq] at hsq
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitNorth_apply_zero,
      mul_zero, planarPoint_apply_zero, add_zero, zero_sub, unitNorth_apply_one, mul_one,
      planarPoint_apply_one] at hsq
    dsimp [dx₁, dy₁]
    linarith
  have hαt₂_pos : 0 < α * t₂ := mul_pos hα₀ ht₂_pos
  have hne₁ : dx₁ ≠ 0 ∨ dy₁ ≠ 0 := by
    by_contra! h0
    rw [h0.1, h0.2] at hnorm₁_sq
    nlinarith [sq_pos_of_pos hαt₂_pos]
  have hsqrt₁ : Real.sqrt (dx₁ ^ 2 + dy₁ ^ 2) = α * t₂ := by
    rw [hnorm₁_sq, Real.sqrt_sq hαt₂_pos.le]
  let ψ₁ : ℝ := planarBearing dx₁ dy₁
  have hcos₁ : t₂ * (α * Real.cos ψ₁) = -z 0 := by
    dsimp [ψ₁]
    rw [cos_planarBearing hne₁, hsqrt₁]
    dsimp [dy₁]
    field_simp [hα₀.ne', ht₂_pos.ne']
  have hsin₁ : t₂ * (α * Real.sin ψ₁) = x₀ 2 + t₂ - z 1 := by
    dsimp [ψ₁]
    rw [sin_planarBearing, hsqrt₁]
    dsimp [dx₁]
    field_simp [hα₀.ne', ht₂_pos.ne']
  let x₂ : EuclideanSpace ℝ (Fin 3) := surveillanceRollout α x₀ 0 ψ₁ t₂
  have hx₂_0 : x₂ 0 = x₀ 0 - z 0 := by
    simp [x₂, hcos₁, sub_eq_add_neg]
  have hx₂_12 : x₂ 1 - x₂ 2 = x₀ 1 - z 1 := by
    simp only [x₂, surveillanceRollout_apply_one, surveillanceRollout_apply_two, sub_zero, hsin₁]
    ring
  have hbdy : dist (observerPos x₂) (targetPos x₂) = R := by
    have hz_dist : dist z (observerPos x₀) = R := hz_sphere
    refine (sq_eq_sq₀ dist_nonneg hR.le).mp ?_
    rw [dist_observerPos_targetPos_sq, hx₂_0, hx₂_12, ← hz_dist, rcb_planar_dist_sq]
    simp only [observerPos_apply_zero, observerPos_apply_one]
    ring
  have hbear : targetObserverBearing x₂ = planarBearing (x₀ 0 - z 0) (x₀ 1 - z 1) := by
    rw [targetObserverBearing_def, hx₂_0, hx₂_12]
  let lam : ℝ := targetObserverBearing x₂
  let ψ₂ : ℝ := optimalHeadingPhase2 α lam
  let t_f : ℝ := t₂ + phase2ObservationTime α R lam
  have ht₂f : t₂ ≤ t_f := le_add_of_nonneg_right (phase2ObservationTime_nonneg α R lam)
  have hach : phase2ObservationTime α R (planarBearing (x₀ 0 - z 0) (x₀ 1 - z 1)) ∈
      achievableObservationDurations α R x₀ := by
    rw [← hbear, mem_achievableObservationDurations_iff]
    refine ⟨t₂, t_f, surveillanceTwoStageRollout α x₀ 0 t₂ ψ₁ ψ₂,
      fun t ↦ if t ≤ t₂ then ψ₁ else ψ₂, ht₂_pos.le, ht₂f, (add_sub_cancel_left t₂ _).symm, ?_,
      isSurveillanceTrajectoryOn_surveillanceTwoStageRollout α x₀ ψ₁ ψ₂ ht₂_pos.le ht₂f, ?_⟩
    · rw [surveillanceTwoStageRollout_of_le α x₀ 0 t₂ ψ₁ ψ₂ ht₂_pos.le, surveillanceRollout_same]
    · intro t ht
      rw [surveillanceTwoStageRollout_of_ge α x₀ 0 t₂ ψ₁ ψ₂ ht.1]
      exact surveillanceRollout_optimalHeadingPhase2_mem_observationSet hα₀ hα₁ hR hbdy t₂ t ht
  exact ⟨hach, le_optimalObservationTime_of_mem hα₀.le hα₁ hR.le hach⟩

/-! ### Orthonormal decision-line coordinates and geometric characterizations of `ℬ₁`, `ℬ₂`, `ℬ₃` -/

private noncomputable def decisionLineAlongCoord (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  α * x₀ 0 + Real.sqrt (1 - α ^ 2) * (x₀ 1 - x₀ 2)

private lemma along_sq_add_signedDist_sq {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    decisionLineAlongCoord α x₀ ^ 2 + decisionLineSignedDist α x₀ ^ 2 =
      dist (observerPos x₀) (targetPos x₀) ^ 2 := by
  have h1 : 0 ≤ 1 - α ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 := Real.sq_sqrt h1
  rw [dist_observerPos_targetPos_sq, decisionLineAlongCoord, decisionLineSignedDist_apply]
  calc
    (α * x₀ 0 + Real.sqrt (1 - α ^ 2) * (x₀ 1 - x₀ 2)) ^ 2 +
        (Real.sqrt (1 - α ^ 2) * x₀ 0 - α * (x₀ 1 - x₀ 2)) ^ 2 =
      (α ^ 2 + Real.sqrt (1 - α ^ 2) ^ 2) * (x₀ 0 ^ 2 + (x₀ 1 - x₀ 2) ^ 2) := by ring
    _ = x₀ 0 ^ 2 + (x₀ 1 - x₀ 2) ^ 2 := by rw [hsq]; ring

private lemma along_signedDist_x0 {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    α * decisionLineAlongCoord α x₀ +
      Real.sqrt (1 - α ^ 2) * decisionLineSignedDist α x₀ = x₀ 0 := by
  have hsq : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by nlinarith)
  rw [decisionLineAlongCoord, decisionLineSignedDist_apply]
  calc
    α * (α * x₀ 0 + Real.sqrt (1 - α ^ 2) * (x₀ 1 - x₀ 2)) +
        Real.sqrt (1 - α ^ 2) * (Real.sqrt (1 - α ^ 2) * x₀ 0 - α * (x₀ 1 - x₀ 2)) =
      (α ^ 2 + Real.sqrt (1 - α ^ 2) ^ 2) * x₀ 0 := by ring
    _ = x₀ 0 := by rw [hsq]; ring

private lemma along_signedDist_dy0 {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    Real.sqrt (1 - α ^ 2) * decisionLineAlongCoord α x₀ -
      α * decisionLineSignedDist α x₀ = x₀ 1 - x₀ 2 := by
  have hsq : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by nlinarith)
  rw [decisionLineAlongCoord, decisionLineSignedDist_apply]
  calc
    Real.sqrt (1 - α ^ 2) * (α * x₀ 0 + Real.sqrt (1 - α ^ 2) * (x₀ 1 - x₀ 2)) -
        α * (Real.sqrt (1 - α ^ 2) * x₀ 0 - α * (x₀ 1 - x₀ 2)) =
      (α ^ 2 + Real.sqrt (1 - α ^ 2) ^ 2) * (x₀ 1 - x₀ 2) := by ring
    _ = x₀ 1 - x₀ 2 := by rw [hsq]; ring

private lemma signedDist_le_neg_mul_iff {α R : ℝ} (hα₀ : 0 < α)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    decisionLineSignedDist α x₀ ≤ -α * R ↔
      decisionLineSlope α * x₀ 0 ≤ (x₀ 1 - x₀ 2) - R := by
  rw [decisionLineSignedDist_apply, decisionLineSlope_def, div_mul_eq_mul_div, div_le_iff₀ hα₀]
  constructor <;> intro h <;> linarith

/-- **Sharp geometric characterization of `ℬ₃`**: for `0 < α < 1`, `0 < R`, `0 ≤ x₀ 0`, and
`R < dist (observerPos x₀) (targetPos x₀)`, the initial state `x₀` belongs to `regionB3 α R` if and
only if `decisionLineSlope α * x₀ 0 ≤ (x₀ 1 - x₀ 2) - R` (i.e., the bottom point `W` of the
observation disk lies on or above the decision line). -/
theorem mem_regionB3_iff_geom {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hx₀ : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀)) :
    x₀ ∈ regionB3 α R ↔ decisionLineSlope α * x₀ 0 ≤ (x₀ 1 - x₀ 2) - R := by
  rw [mem_regionB3_iff]
  constructor
  · intro hmax_eq
    by_contra hlt
    push Not at hlt
    let m : ℝ := decisionLineSlope α
    have hm_pos : 0 < m := decisionLineSlope_pos hα₀ hα₁
    let ε : ℝ := m * x₀ 0 - ((x₀ 1 - x₀ 2) - R)
    have hε_pos : 0 < ε := sub_pos.mpr hlt
    let δ : ℝ := min (ε / 4) ((ε / 2) ^ 2 / (2 * R * m ^ 2))
    have hδ_pos : 0 < δ :=
      lt_min (by linarith) (div_pos (sq_pos_of_pos (by linarith)) (by positivity))
    have h1α : 0 < 1 - α ^ 2 := by nlinarith
    let B : ℝ := max 0 (maxObservationTime α R - 2 * δ / (1 - α ^ 2))
    have hB_nonneg : 0 ≤ B := le_max_left 0 _
    have hB_lt : B < maxObservationTime α R := by
      refine max_lt (maxObservationTime_pos hα₁ hR) ?_
      have hgap : 0 < 2 * δ / (1 - α ^ 2) := div_pos (by linarith) h1α
      linarith
    have hall_le : ∀ d ∈ achievableObservationDurations α R x₀, d ≤ B := by
      intro d hd
      obtain ⟨z, hz_sph, hz_cone, hd_le⟩ :=
        achievableObservationDurations_upper_bound_via_sphere hα₀ hα₁ hR hesc hd
      let dx : ℝ := x₀ 0 - z 0
      let dy : ℝ := x₀ 1 - z 1
      have hsq_R : dx ^ 2 + dy ^ 2 = R ^ 2 := (rcb_sphere_observerPos_iff_sq hR).mp hz_sph
      have hdy_abs : |dy| ≤ R := by
        refine (sq_le_sq₀ (abs_nonneg _) hR.le).mp ?_
        rw [sq_abs]
        nlinarith [sq_nonneg dx]
      have hdy_bounds := abs_le.mp hdy_abs
      have hR_sub_dy : δ ≤ R - dy := by
        by_contra hlt_δ
        push Not at hlt_δ
        have ht1 : R - dy < ε / 4 := lt_of_lt_of_le hlt_δ (min_le_left _ _)
        have ht2 : R - dy < (ε / 2) ^ 2 / (2 * R * m ^ 2) :=
          lt_of_lt_of_le hlt_δ (min_le_right _ _)
        have hmdx_sq : (m * |dx|) ^ 2 ≤ (ε / 2) ^ 2 := by
          have hdx_sq : dx ^ 2 ≤ 2 * R * (R - dy) := by
            have h1 : dx ^ 2 = (R + dy) * (R - dy) := by linarith
            nlinarith [hdy_bounds.2]
          have hmul : m ^ 2 * dx ^ 2 ≤ m ^ 2 * (2 * R * (R - dy)) :=
            mul_le_mul_of_nonneg_left hdx_sq (sq_nonneg m)
          have hbound : m ^ 2 * (2 * R * (R - dy)) ≤ (ε / 2) ^ 2 := by
            have hlt_mul := (lt_div_iff₀ (by positivity : 0 < 2 * R * m ^ 2)).mp ht2
            linarith
          calc
            (m * |dx|) ^ 2 = m ^ 2 * dx ^ 2 := by rw [mul_pow, sq_abs]
            _ ≤ (ε / 2) ^ 2 := hmul.trans hbound
        have hmdx : m * |dx| ≤ ε / 2 :=
          (sq_le_sq₀ (by positivity) (by linarith)).mp hmdx_sq
        have hcone_sl : m * |z 0| ≤ z 1 - x₀ 2 := (mem_reachableCone_iff_slope hα₀ hα₁).mp hz_cone
        have htri_x : x₀ 0 - |dx| ≤ |z 0| := by
          have h1 : |x₀ 0| - |dx| ≤ |x₀ 0 - dx| := abs_sub_abs_le_abs_sub (x₀ 0) dx
          have h2 : x₀ 0 - dx = z 0 := by dsimp [dx]; ring
          rwa [abs_of_nonneg hx₀, h2] at h1
        have hm_le : m * (x₀ 0 - |dx|) ≤ m * |z 0| :=
          mul_le_mul_of_nonneg_left htri_x hm_pos.le
        dsimp [ε, dy] at ht1 hmdx ⊢
        linarith
      have hcos_eq : Real.cos (planarBearing dx dy) = dy / R :=
        rcb_cos_planarBearing_of_sphere_observerPos hR hz_sph
      have hform_le : phase2ObservationFormula α R (planarBearing dx dy) ≤
          maxObservationTime α R - 2 * δ / (1 - α ^ 2) := by
        rw [phase2ObservationFormula_def, maxObservationTime_def, hcos_eq]
        have h1mα : 0 < 1 - α := sub_pos.mpr hα₁
        have hid : 2 * R / (1 - α) - 2 * δ / (1 - α ^ 2) =
            2 * R * (α + (R - δ) / R) / (1 - α ^ 2) := by
          have hfac : 1 - α ^ 2 = (1 - α) * (1 + α) := by ring
          rw [hfac]
          field_simp [h1mα.ne', (by linarith : 1 + α ≠ 0), hR.ne']
          ring
        rw [hid]
        refine div_le_div_of_nonneg_right ?_ h1α.le
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have hdiv : dy / R ≤ (R - δ) / R := div_le_div_of_nonneg_right (by linarith) hR.le
        linarith
      have htime_le : phase2ObservationTime α R (planarBearing dx dy) ≤ B := by
        rw [phase2ObservationTime_def]
        exact max_le (le_max_left 0 _) (hform_le.trans (le_max_right 0 _))
      exact hd_le.trans htime_le
    have hopt_le : optimalObservationTime α R x₀ ≤ B :=
      (optimalObservationTime_le_iff hα₀.le hα₁ hR.le hB_nonneg).mpr hall_le
    linarith
  · intro hW
    have hW_cone : diskBottomPoint R x₀ ∈ reachableCone α (x₀ 2) := by
      rw [mem_reachableCone_iff_slope hα₀ hα₁, diskBottomPoint_apply_zero,
        diskBottomPoint_apply_one, abs_of_nonneg hx₀]
      linarith
    have hW_sph : diskBottomPoint R x₀ ∈
        (Sphere.mk (observerPos x₀) R : Set (EuclideanSpace ℝ (Fin 2))) :=
      diskBottomPoint_mem_sphere hR.le x₀
    have hlo := (le_optimalObservationTime_of_sphere_mem_reachableCone hα₀ hα₁ hR hesc hW_sph
      hW_cone).2
    simp only [diskBottomPoint_apply_zero, sub_self, diskBottomPoint_apply_one, sub_sub_cancel,
      planarBearing_zero_pos hR, phase2ObservationTime_zero hα₀.le hα₁ hR.le] at hlo
    exact le_antisymm (optimalObservationTime_le_maxObservationTime hα₀.le hα₁ hR.le x₀) hlo

/-- Equivalence between `x₀ ∈ regionB3 α R` and `diskBottomPoint R x₀ ∈ reachableCone α (x₀ 2)`
for pre-contact states in the right half-plane. -/
theorem mem_regionB3_iff_diskBottomPoint_mem_reachableCone {α R : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    (hx₀ : 0 ≤ x₀ 0) (hesc : R < dist (observerPos x₀) (targetPos x₀)) :
    x₀ ∈ regionB3 α R ↔ diskBottomPoint R x₀ ∈ reachableCone α (x₀ 2) := by
  rw [mem_regionB3_iff_geom hα₀ hα₁ hR hx₀ hesc, mem_reachableCone_iff_slope hα₀ hα₁,
    diskBottomPoint_apply_zero, diskBottomPoint_apply_one, abs_of_nonneg hx₀]
  constructor <;> intro h <;> linarith

private lemma rcb_orth_rot_sq {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (dx dy : ℝ) :
    (Real.sqrt (1 - α ^ 2) * dx - α * dy) ^ 2 +
      (α * dx + Real.sqrt (1 - α ^ 2) * dy) ^ 2 = dx ^ 2 + dy ^ 2 := by
  have hsq : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by nlinarith)
  calc
    (Real.sqrt (1 - α ^ 2) * dx - α * dy) ^ 2 +
        (α * dx + Real.sqrt (1 - α ^ 2) * dy) ^ 2 =
      (α ^ 2 + Real.sqrt (1 - α ^ 2) ^ 2) * (dx ^ 2 + dy ^ 2) := by ring
    _ = dx ^ 2 + dy ^ 2 := by rw [hsq]; ring

private lemma mem_regionB1_imp_geom {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hx₀ : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀)) (hopt0 : x₀ ∈ regionB1 α R) :
    R ≤ decisionLineSignedDist α x₀ ∨
      α * x₀ 0 + Real.sqrt (1 - α ^ 2) * (x₀ 1 - x₀ 2) ≤ 0 := by
  rw [mem_regionB1_iff] at hopt0
  set β : ℝ := Real.sqrt (1 - α ^ 2)
  have hc : 0 < 1 - α ^ 2 := by nlinarith
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr hc
  set u : ℝ := decisionLineSignedDist α x₀
  set v : ℝ := decisionLineAlongCoord α x₀
  have hvu_sq : R ^ 2 < v ^ 2 + u ^ 2 := by
    rw [along_sq_add_signedDist_sq hα₀.le hα₁.le x₀]
    exact (sq_lt_sq₀ hR.le dist_nonneg).mpr hesc
  have hx0_vu : α * v + β * u = x₀ 0 := along_signedDist_x0 hα₀.le hα₁.le x₀
  have hdy_vu : β * v - α * u = x₀ 1 - x₀ 2 := along_signedDist_dy0 hα₀.le hα₁.le x₀
  change R ≤ u ∨ v ≤ 0
  by_contra hnot
  push Not at hnot
  obtain ⟨hu_lt, hv_pos⟩ := hnot
  rcases le_or_gt u (-α * R) with hu_lo | hu_gt
  · have hW : decisionLineSlope α * x₀ 0 ≤ (x₀ 1 - x₀ 2) - R :=
      (signedDist_le_neg_mul_iff hα₀ x₀).mp hu_lo
    have hB3 : x₀ ∈ regionB3 α R := (mem_regionB3_iff_geom hα₀ hα₁ hR hx₀ hesc).mpr hW
    rw [mem_regionB3_iff, hopt0] at hB3
    linarith [maxObservationTime_pos hα₁ hR]
  · have hu_sq_lt : u ^ 2 < R ^ 2 := by
      have habs_u : |u| < R := abs_lt.mpr ⟨by nlinarith, hu_lt⟩
      simpa [sq_abs] using (sq_lt_sq₀ (abs_nonneg u) hR.le).mpr habs_u
    set w : ℝ := Real.sqrt (R ^ 2 - u ^ 2)
    have hw_pos : 0 < w := Real.sqrt_pos.mpr (sub_pos.mpr hu_sq_lt)
    have hw_sq : w ^ 2 = R ^ 2 - u ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hu_sq_lt.le)
    have hw_lt_v : w < v := (sq_lt_sq₀ hw_pos.le hv_pos.le).mp (by linarith)
    let z : EuclideanSpace ℝ (Fin 2) := planarPoint (α * (v - w)) (x₀ 2 + β * (v - w))
    have hz0_eq : z 0 = α * (v - w) := planarPoint_apply_zero _ _
    have hz1_eq : z 1 = x₀ 2 + β * (v - w) := planarPoint_apply_one _ _
    have hz_cone : z ∈ reachableCone α (x₀ 2) := by
      rw [mem_reachableCone_iff_slope hα₀ hα₁, hz0_eq, hz1_eq,
        abs_of_pos (mul_pos hα₀ (sub_pos.mpr hw_lt_v)), decisionLineSlope_def]
      change β / α * (α * (v - w)) ≤ x₀ 2 + β * (v - w) - x₀ 2
      have hcancel : β / α * (α * (v - w)) = β * (v - w) := by field_simp [hα₀.ne']
      rw [hcancel]
      linarith
    have hz_sph : z ∈ (Sphere.mk (observerPos x₀) R : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [Sphere.mem_coe, mem_sphere, Sphere.mk_center, Sphere.mk_radius,
        ← sq_eq_sq₀ dist_nonneg hR.le, rcb_planar_dist_sq, hz0_eq, hz1_eq,
        observerPos_apply_zero, observerPos_apply_one]
      have hdx : α * (v - w) - x₀ 0 = -(β * u - α * (-w)) := by linarith [hx0_vu]
      have hdy : x₀ 2 + β * (v - w) - x₀ 1 = α * u + β * (-w) := by linarith [hdy_vu]
      rw [hdx, hdy, neg_sq, rcb_orth_rot_sq hα₀.le hα₁.le u (-w), neg_sq, hw_sq]
      ring
    have hlo := (le_optimalObservationTime_of_sphere_mem_reachableCone hα₀ hα₁ hR hesc hz_sph
      hz_cone).2
    let dx : ℝ := x₀ 0 - z 0
    let dy : ℝ := x₀ 1 - z 1
    have hdy_eq : x₀ 1 - z 1 = β * w - α * u := by
      rw [hz1_eq]
      linarith [hdy_vu]
    have hαcos_pos : 0 < α + Real.cos (planarBearing dx dy) := by
      rw [rcb_cos_planarBearing_of_sphere_observerPos hR hz_sph, hdy_eq]
      have hnum_pos : 0 < α * R + (β * w - α * u) := by
        linarith [mul_pos hβ_pos hw_pos, mul_pos hα₀ (sub_pos.mpr hu_lt)]
      have hdiv_pos : 0 < (α * R + (β * w - α * u)) / R := div_pos hnum_pos hR
      have heq_div : α + (β * w - α * u) / R = (α * R + (β * w - α * u)) / R := by
        field_simp [hR.ne']
      rwa [heq_div]
    have ht_pos : 0 < phase2ObservationTime α R (planarBearing dx dy) := by
      rw [phase2ObservationTime_def]
      refine lt_max_of_lt_right ?_
      rw [phase2ObservationFormula_def]
      exact div_pos (mul_pos (by linarith) hαcos_pos) hc
    rw [hopt0] at hlo
    exact not_le_of_gt ht_pos hlo

private lemma empty_sphere_cone_of_along_nonpos {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {z : EuclideanSpace ℝ (Fin 2)} (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    (hx₀ : 0 ≤ x₀ 0) (hesc : R < dist (observerPos x₀) (targetPos x₀))
    (hv_le : decisionLineAlongCoord α x₀ ≤ 0)
    (hz_sph : z ∈ (Sphere.mk (observerPos x₀) R : Set (EuclideanSpace ℝ (Fin 2))))
    (hz_cone : z ∈ reachableCone α (x₀ 2)) : False := by
  let β : ℝ := Real.sqrt (1 - α ^ 2)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by nlinarith)
  let u : ℝ := decisionLineSignedDist α x₀
  let v : ℝ := decisionLineAlongCoord α x₀
  have hvu_sq : R ^ 2 < v ^ 2 + u ^ 2 := by
    rw [along_sq_add_signedDist_sq hα₀.le hα₁.le x₀]
    exact (sq_lt_sq₀ hR.le dist_nonneg).mpr hesc
  have hx0_vu : α * v + β * u = x₀ 0 := along_signedDist_x0 hα₀.le hα₁.le x₀
  have hdy_vu : β * v - α * u = x₀ 1 - x₀ 2 := along_signedDist_dy0 hα₀.le hα₁.le x₀
  have hu_nonneg : 0 ≤ u := by
    have hβu : 0 ≤ β * u := by
      have hαv : α * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα₀.le hv_le
      linarith
    exact nonneg_of_mul_nonneg_right hβu hβ_pos
  have hdy0_nonpos : x₀ 1 - x₀ 2 ≤ 0 := by
    have h1 : β * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ_pos.le hv_le
    have h2 : 0 ≤ α * u := mul_nonneg hα₀.le hu_nonneg
    linarith
  have hcone_sl := (mem_reachableCone_iff_slope hα₀ hα₁).mp hz_cone
  rw [decisionLineSlope_def, div_mul_eq_mul_div, div_le_iff₀ hα₀] at hcone_sl
  have hz1_nonneg : 0 ≤ z 1 - x₀ 2 := by
    have h0 : 0 ≤ β * |z 0| := mul_nonneg hβ_pos.le (abs_nonneg _)
    have h1 : β * |z 0| ≤ (z 1 - x₀ 2) * α := hcone_sl
    exact nonneg_of_mul_nonneg_left (h0.trans h1) hα₀
  have hsq_R : (x₀ 0 - z 0) ^ 2 + (x₀ 1 - z 1) ^ 2 = R ^ 2 := by
    have hs : dist z (observerPos x₀) = R := hz_sph
    rw [← sq_eq_sq₀ dist_nonneg hR.le, rcb_planar_dist_sq] at hs
    simp only [observerPos_apply_zero, observerPos_apply_one] at hs
    linarith
  rcases lt_or_ge (z 0) 0 with hz0_neg | hz0_nonneg
  · have hdx_sq : x₀ 0 ^ 2 ≤ (x₀ 0 - z 0) ^ 2 :=
      (sq_le_sq₀ hx₀ (by linarith)).mpr (by linarith)
    have hdy_sq : (x₀ 1 - x₀ 2) ^ 2 ≤ (x₀ 1 - z 1) ^ 2 := by
      have hsq := (sq_le_sq₀ (by linarith : 0 ≤ -(x₀ 1 - x₀ 2))
        (by linarith : 0 ≤ -(x₀ 1 - z 1))).mpr (by linarith)
      linarith [neg_sq (x₀ 1 - x₀ 2), neg_sq (x₀ 1 - z 1)]
    have hR_gt : R ^ 2 < x₀ 0 ^ 2 + (x₀ 1 - x₀ 2) ^ 2 := by
      rw [← dist_observerPos_targetPos_sq]
      exact (sq_lt_sq₀ hR.le dist_nonneg).mpr hesc
    linarith
  · let vz : ℝ := α * z 0 + β * (z 1 - x₀ 2)
    let uz : ℝ := β * z 0 - α * (z 1 - x₀ 2)
    have hvz_nonneg : 0 ≤ vz :=
      add_nonneg (mul_nonneg hα₀.le hz0_nonneg) (mul_nonneg hβ_pos.le hz1_nonneg)
    have huz_nonpos : uz ≤ 0 := by
      rw [abs_of_nonneg hz0_nonneg] at hcone_sl
      have h1 : β * z 0 ≤ (z 1 - x₀ 2) * α := hcone_sl
      dsimp [uz]
      linarith
    have hisom : (uz - u) ^ 2 + (vz - v) ^ 2 = R ^ 2 := by
      have hu_sub : uz - u = -(β * (x₀ 0 - z 0) - α * (x₀ 1 - z 1)) := by
        dsimp [uz, u, β]
        rw [decisionLineSignedDist_apply]
        ring
      have hv_sub : vz - v = -(α * (x₀ 0 - z 0) + β * (x₀ 1 - z 1)) := by
        dsimp [vz, v, decisionLineAlongCoord, β]
        ring
      rw [hu_sub, hv_sub, neg_sq, neg_sq, rcb_orth_rot_sq hα₀.le hα₁.le, hsq_R]
    have hv_sq : v ^ 2 ≤ (vz - v) ^ 2 := rcb_sq_le_sub_sq_of_nonpos_of_nonneg hv_le hvz_nonneg
    have hu_sq : u ^ 2 ≤ (uz - u) ^ 2 := by
      have heq_sub : (uz - u) ^ 2 = (u - uz) ^ 2 := by ring
      rw [heq_sub]
      exact (sq_le_sq₀ hu_nonneg (by linarith)).mpr (by linarith)
    linarith

/-- **Sharp geometric characterization of `ℬ₁`**: for `0 < α < 1`, `0 < R`, `0 ≤ x₀ 0`, and
`R < dist (observerPos x₀) (targetPos x₀)`, the state `x₀` belongs to `regionB1 α R` if and only if
either `R ≤ decisionLineSignedDist α x₀` or
`α * x₀ 0 + Real.sqrt (1 - α ^ 2) * (x₀ 1 - x₀ 2) ≤ 0`. -/
theorem mem_regionB1_iff_geom {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hx₀ : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀)) :
    x₀ ∈ regionB1 α R ↔
      R ≤ decisionLineSignedDist α x₀ ∨
        α * x₀ 0 + Real.sqrt (1 - α ^ 2) * (x₀ 1 - x₀ 2) ≤ 0 := by
  refine ⟨mem_regionB1_imp_geom hα₀ hα₁ hR hx₀ hesc, fun hor ↦ ?_⟩
  rw [mem_regionB1_iff]
  apply le_antisymm _ (optimalObservationTime_nonneg hα₀.le hα₁ hR.le x₀)
  rw [optimalObservationTime_le_iff hα₀.le hα₁ hR.le le_rfl]
  intro d hd
  obtain ⟨z, hz_sph, hz_cone, hd_le⟩ :=
    achievableObservationDurations_upper_bound_via_sphere hα₀ hα₁ hR hesc hd
  rcases hor with hu_ge | hv_le
  · let β : ℝ := Real.sqrt (1 - α ^ 2)
    have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by nlinarith)
    have hβ_sq : β ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by nlinarith)
    have hcone_sl := (mem_reachableCone_iff_slope hα₀ hα₁).mp hz_cone
    rw [decisionLineSlope_def, div_mul_eq_mul_div, div_le_iff₀ hα₀] at hcone_sl
    let dx : ℝ := x₀ 0 - z 0
    let dy : ℝ := x₀ 1 - z 1
    have hsq_R : dx ^ 2 + dy ^ 2 = R ^ 2 := (rcb_sphere_observerPos_iff_sq hR).mp hz_sph
    have hdiff_ge : R ≤ β * dx - α * dy := by
      have hz_le_abs : β * z 0 ≤ β * |z 0| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hβ_pos.le
      have h1 : β * |z 0| ≤ (z 1 - x₀ 2) * α := hcone_sl
      rw [decisionLineSignedDist_apply] at hu_ge
      dsimp [dx, dy, β] at hz_le_abs h1 ⊢
      linarith
    have horth_id : (β * dx - α * dy) ^ 2 + (α * dx + β * dy) ^ 2 = R ^ 2 := by
      dsimp [β]
      rw [rcb_orth_rot_sq hα₀.le hα₁.le, hsq_R]
    have hdiff_eq : β * dx - α * dy = R := by
      have hsq_ge : R ^ 2 ≤ (β * dx - α * dy) ^ 2 :=
        (sq_le_sq₀ hR.le (le_trans hR.le hdiff_ge)).mpr hdiff_ge
      have hsq_eq : (β * dx - α * dy) ^ 2 = R ^ 2 := by nlinarith [sq_nonneg (α * dx + β * dy)]
      exact (sq_eq_sq₀ (le_trans hR.le hdiff_ge) hR.le).mp hsq_eq
    have hsum_eq : α * dx + β * dy = 0 := by
      have hsq0 : (α * dx + β * dy) ^ 2 = 0 := by
        rw [hdiff_eq] at horth_id
        linarith
      exact sq_eq_zero_iff.mp hsq0
    have hdy_eq : x₀ 1 - z 1 = -α * R := by
      have hcomb : (α ^ 2 + β ^ 2) * dy = β * (α * dx + β * dy) - α * (β * dx - α * dy) := by
        ring
      rw [hβ_sq, hsum_eq, hdiff_eq] at hcomb
      dsimp [dy] at hcomb
      linarith
    have hcos_eq : Real.cos (planarBearing dx dy) = -α := by
      rw [rcb_cos_planarBearing_of_sphere_observerPos hR hz_sph, hdy_eq]
      field_simp [hR.ne']
    exact hd_le.trans_eq (phase2ObservationTime_of_nonpos hα₀.le hα₁ hR.le (by linarith))
  · exact False.elim (empty_sphere_cone_of_along_nonpos hα₀ hα₁ hR hx₀ hesc hv_le hz_sph hz_cone)

/-- Specialization of `mem_regionB1_iff_geom` when `0 < α * x₀ 0 + √(1 - α²) * (x₀ 1 - x₀ 2)`
(for instance whenever `x₀ 2 ≤ x₀ 1`): `x₀ ∈ regionB1 α R ↔ R ≤ decisionLineSignedDist α x₀`. -/
theorem mem_regionB1_iff_le_decisionLineSignedDist_of_pos {α R : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    (hx₀ : 0 ≤ x₀ 0) (hesc : R < dist (observerPos x₀) (targetPos x₀))
    (hpos : 0 < α * x₀ 0 + Real.sqrt (1 - α ^ 2) * (x₀ 1 - x₀ 2)) :
    x₀ ∈ regionB1 α R ↔ R ≤ decisionLineSignedDist α x₀ := by
  rw [mem_regionB1_iff_geom hα₀ hα₁ hR hx₀ hesc, or_iff_left (not_le.mpr hpos)]

/-- **Sharp geometric characterization of `ℬ₂`**: for `0 < α < 1`, `0 < R`, `0 ≤ x₀ 0`, and
`R < dist (observerPos x₀) (targetPos x₀)`, the state `x₀` belongs to `regionB2 α R` if and only if
`decisionLineSignedDist α x₀ < R`, `0 < α * x₀ 0 + √(1 - α²) * (x₀ 1 - x₀ 2)`, and
`(x₀ 1 - x₀ 2) - R < decisionLineSlope α * x₀ 0`. -/
theorem mem_regionB2_iff_geom {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hx₀ : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀)) :
    x₀ ∈ regionB2 α R ↔
      decisionLineSignedDist α x₀ < R ∧
        0 < α * x₀ 0 + Real.sqrt (1 - α ^ 2) * (x₀ 1 - x₀ 2) ∧
        (x₀ 1 - x₀ 2) - R < decisionLineSlope α * x₀ 0 := by
  rw [regionB2_eq_compl_regionB1_union_regionB3 hα₀.le hα₁ hR, mem_compl_iff, mem_union,
    mem_regionB1_iff_geom hα₀ hα₁ hR hx₀ hesc, mem_regionB3_iff_geom hα₀ hα₁ hR hx₀ hesc]
  push Not
  exact and_assoc

end Papers.arxiv_2209_11289
end
