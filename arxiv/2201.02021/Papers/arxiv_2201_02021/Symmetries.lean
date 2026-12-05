module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Wang, Zheng Chen, Han Wang, Jun Li,
   "Nonlinear Optimal Guidance for Fixed-Time Impact on a Stationary Target",
   arXiv:2201.02021v1, https://arxiv.org/abs/2201.02021, DOI: https://doi.org/10.2514/1.G006666.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02021.Kinematics

/-!
# Frame Symmetries, Polar Command Symmetry, and Speed-Time Normalization

This module formalizes the geometric symmetries of Problem 1, the
set-valued polar optimal control relation `IsOptimalInitialControl` together with Lemma 3, and
the general constant-speed formulation and speed-time scaling
Lemma 6 (, Eq. ) of Kun Wang, Zheng Chen, Han Wang, and
Jun Li, *Nonlinear Optimal Guidance for Fixed-Time Impact on a Stationary Target*
(`arXiv:2201.02021v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_02021.posXOf_rotate`, `Papers.arxiv_2201_02021.posYOf_rotate`,
  `Papers.arxiv_2201_02021.isOptimalControl_rotate_iff`: planar rotation invariance of
  Eq. and Problem 1.
* `Papers.arxiv_2201_02021.headingOf_neg`, `Papers.arxiv_2201_02021.posXOf_neg`,
  `Papers.arxiv_2201_02021.posYOf_neg`, `Papers.arxiv_2201_02021.isOptimalControl_neg_iff`:
  reflection across the horizontal axis.
* `Papers.arxiv_2201_02021.headingOf_scale`, `Papers.arxiv_2201_02021.posXOf_scale`,
  `Papers.arxiv_2201_02021.posYOf_scale`, `Papers.arxiv_2201_02021.controlEffort_scale`,
  `Papers.arxiv_2201_02021.isOptimalControl_scale_iff`: space-time scaling invariance.
* `Papers.arxiv_2201_02021.IsOptimalInitialControl`,
  `Papers.arxiv_2201_02021.isOptimalInitialControl_neg_iff`,
  `Papers.arxiv_2201_02021.polar_trajectory_neg`: set-valued optimal guidance command relation
  and Lemma 3.
* `Papers.arxiv_2201_02021.headingOfSpeed`, `Papers.arxiv_2201_02021.posXOfSpeed`,
  `Papers.arxiv_2201_02021.posYOfSpeed`, `Papers.arxiv_2201_02021.IsFeasibleSpeedControl`,
  `Papers.arxiv_2201_02021.IsOptimalSpeedControl`,
  `Papers.arxiv_2201_02021.isOptimalSpeedControl_iff_normalized`,
  `Papers.arxiv_2201_02021.lemma6_speed_scaling`: general constant-speed kinematics and
  Lemma 6 (, Eq. ).

## Source correspondence

* `main.tex`:
  * Section 3.3 & Appendix A: `IsOptimalInitialControl`,
    `isOptimalInitialControl_neg_iff`, `polar_trajectory_neg`.
  * Section 4 & Appendix B (, Eq. ,
    Eq. ):
    `headingOfSpeed`, `posXOfSpeed`, `posYOfSpeed`, `IsFeasibleSpeedControl`,
    `IsOptimalSpeedControl`, `isOptimalSpeedControl_iff_normalized`, `lemma6_speed_scaling`,
    `lemma6_isOptimalInitialControl`.

## Formalization Notes

None in the statements of frame invariance, speed-time normalization (Lemma 6 ),
or trajectory reflection. The set-valued relation `IsOptimalInitialControl` faithfully models
the optimal control command relation in Lemma 3 without assuming
uniqueness.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2201_02021

/-! ### Planar Rotation Invariance -/

theorem headingOf_add_const (θ₀ φ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    headingOf (θ₀ + φ) u t = headingOf θ₀ u t + φ := by
  simp only [headingOf_def]
  ring

theorem posXOf_rotate {t_f : ℝ} (htf : 0 ≤ t_f) (x₀ y₀ θ₀ φ : ℝ) {u : ℝ → ℝ}
    (hu : IsL2Control t_f u) {t : ℝ} (ht : t ∈ Icc 0 t_f) :
    posXOf (x₀ * Real.cos φ - y₀ * Real.sin φ) (θ₀ + φ) u t =
      posXOf x₀ θ₀ u t * Real.cos φ - posYOf y₀ θ₀ u t * Real.sin φ := by
  have hc : ContinuousOn (fun s ↦ Real.cos (headingOf θ₀ u s)) (Icc 0 t_f) :=
    Real.continuous_cos.comp_continuousOn (continuousOn_headingOf htf θ₀ hu)
  have hs : ContinuousOn (fun s ↦ Real.sin (headingOf θ₀ u s)) (Icc 0 t_f) :=
    Real.continuous_sin.comp_continuousOn (continuousOn_headingOf htf θ₀ hu)
  have hci : IntervalIntegrable (fun s ↦ Real.cos (headingOf θ₀ u s)) volume 0 t :=
    (hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hsi : IntervalIntegrable (fun s ↦ Real.sin (headingOf θ₀ u s)) volume 0 t :=
    (hs.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1
  simp only [posXOf_def, posYOf_def, headingOf_add_const]
  have hcongr : ∫ s in (0 : ℝ)..t, Real.cos (headingOf θ₀ u s + φ) =
      (∫ s in (0 : ℝ)..t, Real.cos (headingOf θ₀ u s)) * Real.cos φ -
        (∫ s in (0 : ℝ)..t, Real.sin (headingOf θ₀ u s)) * Real.sin φ := by
    have hpt : ∀ s, Real.cos (headingOf θ₀ u s + φ) =
        Real.cos (headingOf θ₀ u s) * Real.cos φ -
          Real.sin (headingOf θ₀ u s) * Real.sin φ :=
      fun s ↦ Real.cos_add _ _
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub (hci.mul_const _) (hsi.mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  rw [hcongr]
  ring

theorem posYOf_rotate {t_f : ℝ} (htf : 0 ≤ t_f) (x₀ y₀ θ₀ φ : ℝ) {u : ℝ → ℝ}
    (hu : IsL2Control t_f u) {t : ℝ} (ht : t ∈ Icc 0 t_f) :
    posYOf (x₀ * Real.sin φ + y₀ * Real.cos φ) (θ₀ + φ) u t =
      posXOf x₀ θ₀ u t * Real.sin φ + posYOf y₀ θ₀ u t * Real.cos φ := by
  have hc : ContinuousOn (fun s ↦ Real.cos (headingOf θ₀ u s)) (Icc 0 t_f) :=
    Real.continuous_cos.comp_continuousOn (continuousOn_headingOf htf θ₀ hu)
  have hs : ContinuousOn (fun s ↦ Real.sin (headingOf θ₀ u s)) (Icc 0 t_f) :=
    Real.continuous_sin.comp_continuousOn (continuousOn_headingOf htf θ₀ hu)
  have hci : IntervalIntegrable (fun s ↦ Real.cos (headingOf θ₀ u s)) volume 0 t :=
    (hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hsi : IntervalIntegrable (fun s ↦ Real.sin (headingOf θ₀ u s)) volume 0 t :=
    (hs.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1
  simp only [posXOf_def, posYOf_def, headingOf_add_const]
  have hcongr : ∫ s in (0 : ℝ)..t, Real.sin (headingOf θ₀ u s + φ) =
      (∫ s in (0 : ℝ)..t, Real.sin (headingOf θ₀ u s)) * Real.cos φ +
        (∫ s in (0 : ℝ)..t, Real.cos (headingOf θ₀ u s)) * Real.sin φ := by
    have hpt : ∀ s, Real.sin (headingOf θ₀ u s + φ) =
        Real.sin (headingOf θ₀ u s) * Real.cos φ +
          Real.cos (headingOf θ₀ u s) * Real.sin φ :=
      fun s ↦ Real.sin_add _ _
    simp_rw [hpt]
    rw [intervalIntegral.integral_add (hsi.mul_const _) (hci.mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  rw [hcongr]
  ring

theorem isFeasibleControl_rotate_iff {t_f x₀ y₀ θ₀ : ℝ} (φ : ℝ) {u : ℝ → ℝ} :
    IsFeasibleControl t_f (x₀ * Real.cos φ - y₀ * Real.sin φ)
      (x₀ * Real.sin φ + y₀ * Real.cos φ) (θ₀ + φ) u ↔
      IsFeasibleControl t_f x₀ y₀ θ₀ u := by
  constructor <;> intro hu
  · refine isFeasibleControl_mk hu.pos hu.l2 ?_ ?_
    · have h1 := hu.posX
      have h2 := hu.posY
      rw [posXOf_rotate hu.pos.le x₀ y₀ θ₀ φ hu.l2 (right_mem_Icc.mpr hu.pos.le)] at h1
      rw [posYOf_rotate hu.pos.le x₀ y₀ θ₀ φ hu.l2 (right_mem_Icc.mpr hu.pos.le)] at h2
      have hcs := Real.cos_sq_add_sin_sq φ
      linear_combination Real.cos φ * h1 + Real.sin φ * h2 - posXOf x₀ θ₀ u t_f * hcs
    · have h1 := hu.posX
      have h2 := hu.posY
      rw [posXOf_rotate hu.pos.le x₀ y₀ θ₀ φ hu.l2 (right_mem_Icc.mpr hu.pos.le)] at h1
      rw [posYOf_rotate hu.pos.le x₀ y₀ θ₀ φ hu.l2 (right_mem_Icc.mpr hu.pos.le)] at h2
      have hcs := Real.cos_sq_add_sin_sq φ
      linear_combination -Real.sin φ * h1 + Real.cos φ * h2 - posYOf y₀ θ₀ u t_f * hcs
  · refine isFeasibleControl_mk hu.pos hu.l2 ?_ ?_
    · rw [posXOf_rotate hu.pos.le x₀ y₀ θ₀ φ hu.l2 (right_mem_Icc.mpr hu.pos.le),
        hu.posX, hu.posY]
      ring
    · rw [posYOf_rotate hu.pos.le x₀ y₀ θ₀ φ hu.l2 (right_mem_Icc.mpr hu.pos.le),
        hu.posX, hu.posY]
      ring

theorem isOptimalControl_rotate_iff {t_f x₀ y₀ θ₀ : ℝ} (φ : ℝ) {u : ℝ → ℝ} :
    IsOptimalControl t_f (x₀ * Real.cos φ - y₀ * Real.sin φ)
      (x₀ * Real.sin φ + y₀ * Real.cos φ) (θ₀ + φ) u ↔
      IsOptimalControl t_f x₀ y₀ θ₀ u := by
  simp only [isOptimalControl_iff, isFeasibleControl_rotate_iff]

lemma polarRadius_rotate (x y φ : ℝ) :
    polarRadius (x * Real.cos φ - y * Real.sin φ) (x * Real.sin φ + y * Real.cos φ) =
      polarRadius x y := by
  rw [polarRadius_def, polarRadius_def]
  congr 1
  have hcs := Real.cos_sq_add_sin_sq φ
  linear_combination (x ^ 2 + y ^ 2) * hcs

lemma cosLookAngle_rotate (x y θ φ : ℝ) :
    cosLookAngle (x * Real.cos φ - y * Real.sin φ)
      (x * Real.sin φ + y * Real.cos φ) (θ + φ) = cosLookAngle x y θ := by
  rw [cosLookAngle_def, cosLookAngle_def, polarRadius_rotate, Real.cos_add, Real.sin_add]
  have hcs := Real.cos_sq_add_sin_sq φ
  congr 1
  linear_combination -(x * Real.cos θ + y * Real.sin θ) * hcs

lemma sinLookAngle_rotate (x y θ φ : ℝ) :
    sinLookAngle (x * Real.cos φ - y * Real.sin φ)
      (x * Real.sin φ + y * Real.cos φ) (θ + φ) = sinLookAngle x y θ := by
  rw [sinLookAngle_def, sinLookAngle_def, polarRadius_rotate, Real.cos_add, Real.sin_add]
  have hcs := Real.cos_sq_add_sin_sq φ
  congr 1
  linear_combination (x * Real.sin θ - y * Real.cos θ) * hcs

/-! ### Reflection Symmetry Across the Horizontal Axis -/

@[simp]
theorem headingOf_neg (θ₀ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    headingOf (-θ₀) (fun s ↦ -u s) t = -headingOf θ₀ u t := by
  simp only [headingOf_def, intervalIntegral.integral_neg]
  ring

@[simp]
theorem posXOf_neg (x₀ θ₀ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    posXOf x₀ (-θ₀) (fun s ↦ -u s) t = posXOf x₀ θ₀ u t := by
  simp only [posXOf_def, headingOf_neg, Real.cos_neg]

@[simp]
theorem posYOf_neg (y₀ θ₀ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    posYOf (-y₀) (-θ₀) (fun s ↦ -u s) t = -posYOf y₀ θ₀ u t := by
  simp only [posYOf_def, headingOf_neg, Real.sin_neg, intervalIntegral.integral_neg]
  ring

theorem isFeasibleControl_neg_iff {t_f x₀ y₀ θ₀ : ℝ} {u : ℝ → ℝ} :
    IsFeasibleControl t_f x₀ (-y₀) (-θ₀) (fun s ↦ -u s) ↔
      IsFeasibleControl t_f x₀ y₀ θ₀ u := by
  constructor <;> intro h
  · refine isFeasibleControl_mk h.pos ?_ ?_ ?_
    · simpa only [neg_neg] using h.l2.neg
    · simpa only [posXOf_neg] using h.posX
    · have hy := h.posY
      rw [posYOf_neg] at hy
      linarith
  · refine isFeasibleControl_mk h.pos h.l2.neg ?_ ?_
    · rw [posXOf_neg]
      exact h.posX
    · rw [posYOf_neg, h.posY, neg_zero]

theorem isOptimalControl_neg_iff {t_f x₀ y₀ θ₀ : ℝ} {u : ℝ → ℝ} :
    IsOptimalControl t_f x₀ (-y₀) (-θ₀) (fun s ↦ -u s) ↔
      IsOptimalControl t_f x₀ y₀ θ₀ u := by
  constructor <;> intro h
  · refine isOptimalControl_mk (isFeasibleControl_neg_iff.mp h.feasible) fun v hv ↦ ?_
    have hle := h.effort_le (isFeasibleControl_neg_iff.mpr hv)
    simpa only [controlEffort_neg] using hle
  · refine isOptimalControl_mk (isFeasibleControl_neg_iff.mpr h.feasible) fun v hv ↦ ?_
    have hv' : IsFeasibleControl t_f x₀ y₀ θ₀ (fun s ↦ -v s) := by
      rw [← isFeasibleControl_neg_iff]
      simpa only [neg_neg] using hv
    have hle := h.effort_le hv'
    simpa only [controlEffort_neg] using hle

/-! ### Space-Time Scaling Invariance -/

theorem headingOf_scale {t_f c : ℝ} (htf : 0 ≤ t_f) (hc : 0 < c) (θ₀ : ℝ) {u : ℝ → ℝ}
    (hu : IsL2Control t_f u) {τ : ℝ} (hτ : τ ∈ Icc 0 (c * t_f)) :
    headingOf θ₀ (fun s ↦ c⁻¹ * u (s / c)) τ = headingOf θ₀ u (τ / c) := by
  simp only [headingOf_def]
  congr 1
  have hu_int : IntervalIntegrable u volume 0 (τ / c) :=
    hu.intervalIntegrable (left_mem_Icc.mpr htf)
      ⟨div_nonneg hτ.1 hc.le, (div_le_iff₀ hc).mpr (by linarith [hτ.2])⟩
  have hcomp := intervalIntegral.integral_comp_div u hc.ne' (a := 0) (b := τ)
  rw [zero_div] at hcomp
  rw [intervalIntegral.integral_const_mul, hcomp, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hc.ne', one_mul]

theorem posXOf_scale {t_f c : ℝ} (htf : 0 ≤ t_f) (hc : 0 < c) (x₀ θ₀ : ℝ) {u : ℝ → ℝ}
    (hu : IsL2Control t_f u) {τ : ℝ} (hτ : τ ∈ Icc 0 (c * t_f)) :
    posXOf (c * x₀) θ₀ (fun s ↦ c⁻¹ * u (s / c)) τ = c * posXOf x₀ θ₀ u (τ / c) := by
  simp only [posXOf_def]
  have hcongr : ∫ s in (0 : ℝ)..τ, Real.cos (headingOf θ₀ (fun r ↦ c⁻¹ * u (r / c)) s) =
      ∫ s in (0 : ℝ)..τ, Real.cos (headingOf θ₀ u (s / c)) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hτ.1] at hs
      exact congrArg Real.cos (headingOf_scale htf hc θ₀ hu ⟨hs.1, hs.2.trans hτ.2⟩)
  rw [hcongr]
  have hcomp := intervalIntegral.integral_comp_div
    (fun r ↦ Real.cos (headingOf θ₀ u r)) hc.ne' (a := 0) (b := τ)
  rw [zero_div, smul_eq_mul] at hcomp
  rw [hcomp]
  ring

theorem posYOf_scale {t_f c : ℝ} (htf : 0 ≤ t_f) (hc : 0 < c) (y₀ θ₀ : ℝ) {u : ℝ → ℝ}
    (hu : IsL2Control t_f u) {τ : ℝ} (hτ : τ ∈ Icc 0 (c * t_f)) :
    posYOf (c * y₀) θ₀ (fun s ↦ c⁻¹ * u (s / c)) τ = c * posYOf y₀ θ₀ u (τ / c) := by
  simp only [posYOf_def]
  have hcongr : ∫ s in (0 : ℝ)..τ, Real.sin (headingOf θ₀ (fun r ↦ c⁻¹ * u (r / c)) s) =
      ∫ s in (0 : ℝ)..τ, Real.sin (headingOf θ₀ u (s / c)) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hτ.1] at hs
      exact congrArg Real.sin (headingOf_scale htf hc θ₀ hu ⟨hs.1, hs.2.trans hτ.2⟩)
  rw [hcongr]
  have hcomp := intervalIntegral.integral_comp_div
    (fun r ↦ Real.sin (headingOf θ₀ u r)) hc.ne' (a := 0) (b := τ)
  rw [zero_div, smul_eq_mul] at hcomp
  rw [hcomp]
  ring

theorem controlEffort_scale {t_f c : ℝ} (hc : 0 < c) (u : ℝ → ℝ) :
    controlEffort (c * t_f) (fun s ↦ c⁻¹ * u (s / c)) = c⁻¹ * controlEffort t_f u := by
  simp only [controlEffort_def]
  have hpt : ∀ s, (1 / 2 : ℝ) * (c⁻¹ * u (s / c)) ^ 2 =
      c⁻¹ ^ 2 * ((1 / 2 : ℝ) * (u (s / c)) ^ 2) := fun s ↦ by ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_div
    (fun r ↦ (1 / 2 : ℝ) * (u r) ^ 2) hc.ne' (a := 0) (b := c * t_f)
  rw [zero_div, mul_div_cancel_left₀ t_f hc.ne', smul_eq_mul] at hcomp
  rw [hcomp]
  field_simp [hc.ne']

theorem isFeasibleControl_scale_iff {t_f c x₀ y₀ θ₀ : ℝ} (hc : 0 < c) {u : ℝ → ℝ} :
    IsFeasibleControl (c * t_f) (c * x₀) (c * y₀) θ₀ (fun s ↦ c⁻¹ * u (s / c)) ↔
      IsFeasibleControl t_f x₀ y₀ θ₀ u := by
  constructor
  · intro h
    have htf : 0 < t_f := by nlinarith [h.pos]
    have hL2 : IsL2Control t_f u := by
      have hsc := h.l2.scale h.pos.le (inv_pos.mpr hc)
      have hct : c⁻¹ * (c * t_f) = t_f := by field_simp [hc.ne']
      rw [hct] at hsc
      refine hsc.congr_ae (ae_of_all _ fun s ↦ ?_)
      simp [hc.ne']
    refine isFeasibleControl_mk htf hL2 ?_ ?_
    · have hx := h.posX
      rw [posXOf_scale htf.le hc x₀ θ₀ hL2 (right_mem_Icc.mpr h.pos.le),
        mul_div_cancel_left₀ t_f hc.ne'] at hx
      exact (mul_eq_zero.mp hx).resolve_left hc.ne'
    · have hy := h.posY
      rw [posYOf_scale htf.le hc y₀ θ₀ hL2 (right_mem_Icc.mpr h.pos.le),
        mul_div_cancel_left₀ t_f hc.ne'] at hy
      exact (mul_eq_zero.mp hy).resolve_left hc.ne'
  · intro h
    refine isFeasibleControl_mk (mul_pos hc h.pos) (h.l2.scale h.pos.le hc) ?_ ?_
    · rw [posXOf_scale h.pos.le hc x₀ θ₀ h.l2 (right_mem_Icc.mpr (mul_pos hc h.pos).le),
        mul_div_cancel_left₀ t_f hc.ne', h.posX, mul_zero]
    · rw [posYOf_scale h.pos.le hc y₀ θ₀ h.l2 (right_mem_Icc.mpr (mul_pos hc h.pos).le),
        mul_div_cancel_left₀ t_f hc.ne', h.posY, mul_zero]

theorem isOptimalControl_scale_iff {t_f c x₀ y₀ θ₀ : ℝ} (hc : 0 < c) {u : ℝ → ℝ} :
    IsOptimalControl (c * t_f) (c * x₀) (c * y₀) θ₀ (fun s ↦ c⁻¹ * u (s / c)) ↔
      IsOptimalControl t_f x₀ y₀ θ₀ u := by
  constructor <;> intro h
  · refine isOptimalControl_mk (isFeasibleControl_scale_iff hc |>.mp h.feasible) fun v hv ↦ ?_
    have hle := h.effort_le (isFeasibleControl_scale_iff hc |>.mpr hv)
    rw [controlEffort_scale hc u, controlEffort_scale hc v] at hle
    exact (mul_le_mul_iff_right₀ (inv_pos.mpr hc)).mp hle
  · refine isOptimalControl_mk (isFeasibleControl_scale_iff hc |>.mpr h.feasible) fun w hw ↦ ?_
    let v : ℝ → ℝ := fun t ↦ c * w (c * t)
    have hweq : w = fun s ↦ c⁻¹ * v (s / c) := by
      ext s
      simp only [v]
      field_simp [hc.ne']
    have hv_feas : IsFeasibleControl t_f x₀ y₀ θ₀ v := by
      rw [← isFeasibleControl_scale_iff hc, ← hweq]
      exact hw
    have hle := h.effort_le hv_feas
    rw [controlEffort_scale hc u, hweq, controlEffort_scale hc v]
    exact mul_le_mul_of_nonneg_left hle (inv_pos.mpr hc).le

lemma polarRadius_scale {c : ℝ} (hc : 0 ≤ c) (x y : ℝ) :
    polarRadius (c * x) (c * y) = c * polarRadius x y := by
  rw [polarRadius_def, polarRadius_def,
    show (c * x) ^ 2 + (c * y) ^ 2 = c ^ 2 * (x ^ 2 + y ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

lemma cosLookAngle_scale {c : ℝ} (hc : 0 < c) (x y θ : ℝ) :
    cosLookAngle (c * x) (c * y) θ = cosLookAngle x y θ := by
  rw [cosLookAngle_def, cosLookAngle_def, polarRadius_scale hc.le]
  have hnum : -(c * x * Real.cos θ + c * y * Real.sin θ) =
      c * (-(x * Real.cos θ + y * Real.sin θ)) := by ring
  rw [hnum, mul_div_mul_left _ _ hc.ne']

lemma sinLookAngle_scale {c : ℝ} (hc : 0 < c) (x y θ : ℝ) :
    sinLookAngle (c * x) (c * y) θ = sinLookAngle x y θ := by
  rw [sinLookAngle_def, sinLookAngle_def, polarRadius_scale hc.le]
  have hnum : c * x * Real.sin θ - c * y * Real.cos θ =
      c * (x * Real.sin θ - y * Real.cos θ) := by ring
  rw [hnum, mul_div_mul_left _ _ hc.ne']

/-! ### Polar Optimal Control Command Relation & Set-Valued Lemma 3 -/

/-- Set-valued optimal guidance command relation `IsOptimalInitialControl r_c σ_c t_g u_c`:
there exists a continuous optimal control `u` on `[0, t_g]` from some Cartesian initial state
`(x₀, y₀, θ₀)` with polar range `r_c` and look angle `(cos σ_c, sin σ_c)` whose initial value
is `u 0 = u_c`. -/
def IsOptimalInitialControl (r_c σ_c t_g u_c : ℝ) : Prop :=
  ∃ x₀ y₀ θ₀ u,
    polarRadius x₀ y₀ = r_c ∧
      cosLookAngle x₀ y₀ θ₀ = Real.cos σ_c ∧
      sinLookAngle x₀ y₀ θ₀ = Real.sin σ_c ∧
      IsOptimalControl t_g x₀ y₀ θ₀ u ∧
      ContinuousOn u (Icc 0 t_g) ∧
      u 0 = u_c

lemma isOptimalInitialControl_def (r_c σ_c t_g u_c : ℝ) :
    IsOptimalInitialControl r_c σ_c t_g u_c =
      (∃ x₀ y₀ θ₀ u,
        polarRadius x₀ y₀ = r_c ∧
          cosLookAngle x₀ y₀ θ₀ = Real.cos σ_c ∧
          sinLookAngle x₀ y₀ θ₀ = Real.sin σ_c ∧
          IsOptimalControl t_g x₀ y₀ θ₀ u ∧
          ContinuousOn u (Icc 0 t_g) ∧
          u 0 = u_c) := by rfl

@[simp, grind =]
lemma isOptimalInitialControl_iff (r_c σ_c t_g u_c : ℝ) :
    IsOptimalInitialControl r_c σ_c t_g u_c ↔
      ∃ x₀ y₀ θ₀ u,
        polarRadius x₀ y₀ = r_c ∧
          cosLookAngle x₀ y₀ θ₀ = Real.cos σ_c ∧
          sinLookAngle x₀ y₀ θ₀ = Real.sin σ_c ∧
          IsOptimalControl t_g x₀ y₀ θ₀ u ∧
          ContinuousOn u (Icc 0 t_g) ∧
          u 0 = u_c := by exact Iff.rfl

theorem isOptimalInitialControl_mk {r_c σ_c t_g u_c x₀ y₀ θ₀ : ℝ} {u : ℝ → ℝ}
    (hr : polarRadius x₀ y₀ = r_c)
    (hcos : cosLookAngle x₀ y₀ θ₀ = Real.cos σ_c)
    (hsin : sinLookAngle x₀ y₀ θ₀ = Real.sin σ_c)
    (hopt : IsOptimalControl t_g x₀ y₀ θ₀ u)
    (hcont : ContinuousOn u (Icc 0 t_g)) (hu0 : u 0 = u_c) :
    IsOptimalInitialControl r_c σ_c t_g u_c :=
  ⟨x₀, y₀, θ₀, u, hr, hcos, hsin, hopt, hcont, hu0⟩

theorem IsOptimalInitialControl.tg_pos {r_c σ_c t_g u_c : ℝ}
    (h : IsOptimalInitialControl r_c σ_c t_g u_c) : 0 < t_g := by
  obtain ⟨_, _, _, _, _, _, _, hopt, _⟩ := h
  exact hopt.feasible.pos

theorem IsOptimalInitialControl.r_nonneg {r_c σ_c t_g u_c : ℝ}
    (h : IsOptimalInitialControl r_c σ_c t_g u_c) : 0 ≤ r_c := by
  obtain ⟨x₀, y₀, _, _, hr, _⟩ := h
  rw [← hr]
  exact polarRadius_nonneg x₀ y₀

theorem IsOptimalInitialControl.r_le {r_c σ_c t_g u_c : ℝ}
    (h : IsOptimalInitialControl r_c σ_c t_g u_c) : r_c ≤ t_g := by
  obtain ⟨x₀, y₀, _, _, hr, _, _, hopt, _⟩ := h
  rw [← hr, polarRadius_def]
  exact dist_le_time_of_isFeasibleControl hopt.feasible

lemma polarRadius_neg_y (x y : ℝ) : polarRadius x (-y) = polarRadius x y := by
  rw [polarRadius_def, polarRadius_def, neg_sq]

lemma cosLookAngle_neg (x y θ : ℝ) :
    cosLookAngle x (-y) (-θ) = cosLookAngle x y θ := by
  simp only [cosLookAngle_def, polarRadius_neg_y, Real.cos_neg, Real.sin_neg]
  ring

lemma sinLookAngle_neg (x y θ : ℝ) :
    sinLookAngle x (-y) (-θ) = -sinLookAngle x y θ := by
  simp only [sinLookAngle_def, polarRadius_neg_y, Real.cos_neg, Real.sin_neg]
  ring

lemma lookAngle_neg (x y θ : ℝ) : lookAngle x (-y) (-θ) = lookAngle x y θ := by
  rw [lookAngle_def, lookAngle_def, cosLookAngle_neg]

lemma signedLookAngle_neg {x y θ : ℝ} (hr : polarRadius x y ≠ 0)
    (hcos : cosLookAngle x y θ ≠ -1) :
    signedLookAngle x (-y) (-θ) = -signedLookAngle x y θ := by
  rw [signedLookAngle_def, signedLookAngle_def, sinLookAngle_neg, lookAngle_neg]
  rcases lt_trichotomy (sinLookAngle x y θ) 0 with hlt | heq | hgt
  · have hpos : 0 ≤ -sinLookAngle x y θ := by linarith
    have hnot : ¬(0 ≤ sinLookAngle x y θ) := by linarith
    simp [hpos, hnot]
  · have hsq : cosLookAngle x y θ ^ 2 = 1 := by
      have h := cosLookAngle_sq_add_sinLookAngle_sq hr θ
      rw [heq] at h
      linarith
    have hcos1 : cosLookAngle x y θ = 1 := (sq_eq_one_iff.mp hsq).resolve_right hcos
    have hlook : lookAngle x y θ = 0 := by rw [lookAngle_def, hcos1, Real.arccos_one]
    simp [heq, hlook]
  · have hneg : ¬(0 ≤ -sinLookAngle x y θ) := by linarith
    have hpos : 0 ≤ sinLookAngle x y θ := hgt.le
    simp [hneg, hpos]

private lemma isOptimalInitialControl_neg_imp {r_c σ_c t_g u_c : ℝ}
    (h : IsOptimalInitialControl r_c σ_c t_g u_c) :
    IsOptimalInitialControl r_c (-σ_c) t_g (-u_c) := by
  obtain ⟨x₀, y₀, θ₀, u, hr, hcos, hsin, hopt, hcont, hu0⟩ := h
  refine isOptimalInitialControl_mk ?_ ?_ ?_ (isOptimalControl_neg_iff.mpr hopt) hcont.neg ?_
  · rw [polarRadius_neg_y, hr]
  · rw [cosLookAngle_neg, Real.cos_neg, hcos]
  · rw [sinLookAngle_neg, Real.sin_neg, hsin]
  · simp [hu0]

/-- Set-valued Lemma 3: negating the look angle negates the set of
optimal initial controls. -/
theorem isOptimalInitialControl_neg_iff (r_c σ_c t_g u_c : ℝ) :
    IsOptimalInitialControl r_c (-σ_c) t_g (-u_c) ↔
      IsOptimalInitialControl r_c σ_c t_g u_c := by
  constructor
  · intro h
    simpa only [neg_neg] using isOptimalInitialControl_neg_imp h
  · exact isOptimalInitialControl_neg_imp

/-- Trajectory reflection lemma (Lemma 3, ): reflecting `(x₀, y₀, θ₀, u)` to
`(x₀, -y₀, -θ₀, -u)` preserves optimality, keeps `polarRadius` and `cosLookAngle` invariant,
and negates `sinLookAngle` (and `signedLookAngle` away from `cosLookAngle = -1`). -/
theorem polar_trajectory_neg {t_f x₀ y₀ θ₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsOptimalControl t_f x₀ y₀ θ₀ u) :
    IsOptimalControl t_f x₀ (-y₀) (-θ₀) (fun s ↦ -u s) ∧
      ∀ t : ℝ,
        polarRadius (posXOf x₀ (-θ₀) (fun s ↦ -u s) t)
            (posYOf (-y₀) (-θ₀) (fun s ↦ -u s) t) =
          polarRadius (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t) ∧
        cosLookAngle (posXOf x₀ (-θ₀) (fun s ↦ -u s) t)
            (posYOf (-y₀) (-θ₀) (fun s ↦ -u s) t) (headingOf (-θ₀) (fun s ↦ -u s) t) =
          cosLookAngle (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t) (headingOf θ₀ u t) ∧
        sinLookAngle (posXOf x₀ (-θ₀) (fun s ↦ -u s) t)
            (posYOf (-y₀) (-θ₀) (fun s ↦ -u s) t) (headingOf (-θ₀) (fun s ↦ -u s) t) =
          -sinLookAngle (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t) (headingOf θ₀ u t) ∧
        (polarRadius (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t) ≠ 0 →
          cosLookAngle (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t) (headingOf θ₀ u t) ≠ -1 →
          signedLookAngle (posXOf x₀ (-θ₀) (fun s ↦ -u s) t)
              (posYOf (-y₀) (-θ₀) (fun s ↦ -u s) t) (headingOf (-θ₀) (fun s ↦ -u s) t) =
            -signedLookAngle (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t) (headingOf θ₀ u t)) := by
  refine ⟨isOptimalControl_neg_iff.mpr hu, fun t ↦ ?_⟩
  simp only [posXOf_neg, posYOf_neg, headingOf_neg]
  exact ⟨polarRadius_neg_y _ _, cosLookAngle_neg _ _ _, sinLookAngle_neg _ _ _,
    fun hr hcos ↦ signedLookAngle_neg hr hcos⟩

/-! ### General Constant-Speed OCP & Lemma 6 (, Eq. ) -/

/-- Heading angle `θ̄(t) = θ₀ + ∫₀ᵗ (u(s) / V) ds` for an interceptor moving at speed `V`. -/
noncomputable def headingOfSpeed (V θ₀ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  θ₀ + ∫ s in (0 : ℝ)..t, u s / V

/-- East position `x̄(t) = x₀ + ∫₀ᵗ V cos(θ̄(s)) ds` at constant speed `V`. -/
noncomputable def posXOfSpeed (V x₀ θ₀ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  x₀ + ∫ s in (0 : ℝ)..t, V * Real.cos (headingOfSpeed V θ₀ u s)

/-- North position `ȳ(t) = y₀ + ∫₀ᵗ V sin(θ̄(s)) ds` at constant speed `V`. -/
noncomputable def posYOfSpeed (V y₀ θ₀ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  y₀ + ∫ s in (0 : ℝ)..t, V * Real.sin (headingOfSpeed V θ₀ u s)

lemma headingOfSpeed_def (V θ₀ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    headingOfSpeed V θ₀ u t = θ₀ + ∫ s in (0 : ℝ)..t, u s / V := by rfl

lemma posXOfSpeed_def (V x₀ θ₀ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    posXOfSpeed V x₀ θ₀ u t =
      x₀ + ∫ s in (0 : ℝ)..t, V * Real.cos (headingOfSpeed V θ₀ u s) := by rfl

lemma posYOfSpeed_def (V y₀ θ₀ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    posYOfSpeed V y₀ θ₀ u t =
      y₀ + ∫ s in (0 : ℝ)..t, V * Real.sin (headingOfSpeed V θ₀ u s) := by rfl

@[simp, grind =]
lemma headingOfSpeed_zero (V θ₀ : ℝ) (u : ℝ → ℝ) : headingOfSpeed V θ₀ u 0 = θ₀ := by
  simp [headingOfSpeed_def]

@[simp, grind =]
lemma posXOfSpeed_zero (V x₀ θ₀ : ℝ) (u : ℝ → ℝ) : posXOfSpeed V x₀ θ₀ u 0 = x₀ := by
  simp [posXOfSpeed_def]

@[simp, grind =]
lemma posYOfSpeed_zero (V y₀ θ₀ : ℝ) (u : ℝ → ℝ) : posYOfSpeed V y₀ θ₀ u 0 = y₀ := by
  simp [posYOfSpeed_def]

@[simp]
lemma headingOfSpeed_one (θ₀ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    headingOfSpeed 1 θ₀ u t = headingOf θ₀ u t := by
  simp [headingOfSpeed_def, headingOf_def]

@[simp]
lemma posXOfSpeed_one (x₀ θ₀ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    posXOfSpeed 1 x₀ θ₀ u t = posXOf x₀ θ₀ u t := by
  simp [posXOfSpeed_def, posXOf_def]

@[simp]
lemma posYOfSpeed_one (y₀ θ₀ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    posYOfSpeed 1 y₀ θ₀ u t = posYOf y₀ θ₀ u t := by
  simp [posYOfSpeed_def, posYOf_def]

lemma headingOfSpeed_eq_headingOf (V θ₀ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    headingOfSpeed V θ₀ u t = headingOf θ₀ (fun s ↦ u s / V) t := by
  rw [headingOfSpeed_def, headingOf_def]

lemma posXOfSpeed_eq_posXOf {V : ℝ} (hV : V ≠ 0) (x₀ θ₀ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    posXOfSpeed V x₀ θ₀ u t = V * posXOf (x₀ / V) θ₀ (fun s ↦ u s / V) t := by
  rw [posXOfSpeed_def, posXOf_def, intervalIntegral.integral_const_mul]
  have hcongr : ∫ s in (0 : ℝ)..t, Real.cos (headingOfSpeed V θ₀ u s) =
      ∫ s in (0 : ℝ)..t, Real.cos (headingOf θ₀ (fun r ↦ u r / V) s) :=
    intervalIntegral.integral_congr fun s _ ↦
      congrArg Real.cos (headingOfSpeed_eq_headingOf V θ₀ u s)
  rw [hcongr]
  field_simp [hV]

lemma posYOfSpeed_eq_posYOf {V : ℝ} (hV : V ≠ 0) (y₀ θ₀ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    posYOfSpeed V y₀ θ₀ u t = V * posYOf (y₀ / V) θ₀ (fun s ↦ u s / V) t := by
  rw [posYOfSpeed_def, posYOf_def, intervalIntegral.integral_const_mul]
  have hcongr : ∫ s in (0 : ℝ)..t, Real.sin (headingOfSpeed V θ₀ u s) =
      ∫ s in (0 : ℝ)..t, Real.sin (headingOf θ₀ (fun r ↦ u r / V) s) :=
    intervalIntegral.integral_congr fun s _ ↦
      congrArg Real.sin (headingOfSpeed_eq_headingOf V θ₀ u s)
  rw [hcongr]
  field_simp [hV]

/-- Feasibility for the fixed-time optimal interception problem at constant speed `V > 0`. -/
def IsFeasibleSpeedControl (V t_f x₀ y₀ θ₀ : ℝ) (u : ℝ → ℝ) : Prop :=
  0 < V ∧ 0 < t_f ∧ IsL2Control t_f u ∧
    posXOfSpeed V x₀ θ₀ u t_f = 0 ∧ posYOfSpeed V y₀ θ₀ u t_f = 0

lemma isFeasibleSpeedControl_def (V t_f x₀ y₀ θ₀ : ℝ) (u : ℝ → ℝ) :
    IsFeasibleSpeedControl V t_f x₀ y₀ θ₀ u =
      (0 < V ∧ 0 < t_f ∧ IsL2Control t_f u ∧
        posXOfSpeed V x₀ θ₀ u t_f = 0 ∧ posYOfSpeed V y₀ θ₀ u t_f = 0) := by rfl

@[simp, grind =]
lemma isFeasibleSpeedControl_iff (V t_f x₀ y₀ θ₀ : ℝ) (u : ℝ → ℝ) :
    IsFeasibleSpeedControl V t_f x₀ y₀ θ₀ u ↔
      0 < V ∧ 0 < t_f ∧ IsL2Control t_f u ∧
        posXOfSpeed V x₀ θ₀ u t_f = 0 ∧ posYOfSpeed V y₀ θ₀ u t_f = 0 := by exact Iff.rfl

theorem isFeasibleSpeedControl_mk {V t_f x₀ y₀ θ₀ : ℝ} {u : ℝ → ℝ}
    (hV : 0 < V) (htf : 0 < t_f) (hl2 : IsL2Control t_f u)
    (hx : posXOfSpeed V x₀ θ₀ u t_f = 0) (hy : posYOfSpeed V y₀ θ₀ u t_f = 0) :
    IsFeasibleSpeedControl V t_f x₀ y₀ θ₀ u := ⟨hV, htf, hl2, hx, hy⟩

theorem IsFeasibleSpeedControl.speed_pos {V t_f x₀ y₀ θ₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsFeasibleSpeedControl V t_f x₀ y₀ θ₀ u) : 0 < V := hu.1

theorem IsFeasibleSpeedControl.pos {V t_f x₀ y₀ θ₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsFeasibleSpeedControl V t_f x₀ y₀ θ₀ u) : 0 < t_f := hu.2.1

theorem IsFeasibleSpeedControl.l2 {V t_f x₀ y₀ θ₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsFeasibleSpeedControl V t_f x₀ y₀ θ₀ u) : IsL2Control t_f u := hu.2.2.1

theorem IsFeasibleSpeedControl.posX {V t_f x₀ y₀ θ₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsFeasibleSpeedControl V t_f x₀ y₀ θ₀ u) : posXOfSpeed V x₀ θ₀ u t_f = 0 := hu.2.2.2.1

theorem IsFeasibleSpeedControl.posY {V t_f x₀ y₀ θ₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsFeasibleSpeedControl V t_f x₀ y₀ θ₀ u) : posYOfSpeed V y₀ θ₀ u t_f = 0 := hu.2.2.2.2

lemma isFeasibleSpeedControl_one_iff (t_f x₀ y₀ θ₀ : ℝ) (u : ℝ → ℝ) :
    IsFeasibleSpeedControl 1 t_f x₀ y₀ θ₀ u ↔ IsFeasibleControl t_f x₀ y₀ θ₀ u := by
  simp [isFeasibleSpeedControl_iff, isFeasibleControl_iff]

/-- Optimality for the fixed-time optimal interception problem at constant speed `V > 0`. -/
def IsOptimalSpeedControl (V t_f x₀ y₀ θ₀ : ℝ) (u : ℝ → ℝ) : Prop :=
  IsFeasibleSpeedControl V t_f x₀ y₀ θ₀ u ∧
    ∀ v : ℝ → ℝ, IsFeasibleSpeedControl V t_f x₀ y₀ θ₀ v →
      controlEffort t_f u ≤ controlEffort t_f v

lemma isOptimalSpeedControl_def (V t_f x₀ y₀ θ₀ : ℝ) (u : ℝ → ℝ) :
    IsOptimalSpeedControl V t_f x₀ y₀ θ₀ u =
      (IsFeasibleSpeedControl V t_f x₀ y₀ θ₀ u ∧
        ∀ v : ℝ → ℝ, IsFeasibleSpeedControl V t_f x₀ y₀ θ₀ v →
          controlEffort t_f u ≤ controlEffort t_f v) := by rfl

@[simp, grind =]
lemma isOptimalSpeedControl_iff (V t_f x₀ y₀ θ₀ : ℝ) (u : ℝ → ℝ) :
    IsOptimalSpeedControl V t_f x₀ y₀ θ₀ u ↔
      IsFeasibleSpeedControl V t_f x₀ y₀ θ₀ u ∧
        ∀ v : ℝ → ℝ, IsFeasibleSpeedControl V t_f x₀ y₀ θ₀ v →
          controlEffort t_f u ≤ controlEffort t_f v := by exact Iff.rfl

theorem isOptimalSpeedControl_mk {V t_f x₀ y₀ θ₀ : ℝ} {u : ℝ → ℝ}
    (hf : IsFeasibleSpeedControl V t_f x₀ y₀ θ₀ u)
    (hmin : ∀ v : ℝ → ℝ, IsFeasibleSpeedControl V t_f x₀ y₀ θ₀ v →
      controlEffort t_f u ≤ controlEffort t_f v) :
    IsOptimalSpeedControl V t_f x₀ y₀ θ₀ u := ⟨hf, hmin⟩

theorem IsOptimalSpeedControl.feasible {V t_f x₀ y₀ θ₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsOptimalSpeedControl V t_f x₀ y₀ θ₀ u) :
    IsFeasibleSpeedControl V t_f x₀ y₀ θ₀ u := hu.1

theorem IsOptimalSpeedControl.effort_le {V t_f x₀ y₀ θ₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsOptimalSpeedControl V t_f x₀ y₀ θ₀ u) {v : ℝ → ℝ}
    (hv : IsFeasibleSpeedControl V t_f x₀ y₀ θ₀ v) :
    controlEffort t_f u ≤ controlEffort t_f v := hu.2 v hv

lemma isOptimalSpeedControl_one_iff (t_f x₀ y₀ θ₀ : ℝ) (u : ℝ → ℝ) :
    IsOptimalSpeedControl 1 t_f x₀ y₀ θ₀ u ↔ IsOptimalControl t_f x₀ y₀ θ₀ u := by
  simp [isOptimalSpeedControl_iff, isOptimalControl_iff]

private lemma controlEffort_smul (c t_f : ℝ) (u : ℝ → ℝ) :
    controlEffort t_f (fun s ↦ c * u s) = c ^ 2 * controlEffort t_f u := by
  simp only [controlEffort_def]
  have hpt : ∀ s, (1 / 2 : ℝ) * (c * u s) ^ 2 = c ^ 2 * ((1 / 2 : ℝ) * (u s) ^ 2) :=
    fun s ↦ by ring
  simp_rw [hpt]
  exact intervalIntegral.integral_const_mul _ _

private lemma isFeasibleSpeedControl_iff_unitSpeed {V t_f x₀ y₀ θ₀ : ℝ} (hV : 0 < V)
    {u : ℝ → ℝ} :
    IsFeasibleSpeedControl V t_f x₀ y₀ θ₀ u ↔
      IsFeasibleControl t_f (x₀ / V) (y₀ / V) θ₀ (fun s ↦ u s / V) := by
  constructor <;> intro h
  · have hl2 : IsL2Control t_f (fun s ↦ u s / V) := by
      simpa only [div_eq_mul_inv, mul_comm (u _) V⁻¹] using h.l2.smul V⁻¹
    refine isFeasibleControl_mk h.pos hl2 ?_ ?_
    · have hx := h.posX
      rw [posXOfSpeed_eq_posXOf hV.ne'] at hx
      exact (mul_eq_zero.mp hx).resolve_left hV.ne'
    · have hy := h.posY
      rw [posYOfSpeed_eq_posYOf hV.ne'] at hy
      exact (mul_eq_zero.mp hy).resolve_left hV.ne'
  · have hl2 : IsL2Control t_f u := by
      have hsm := h.l2.smul V
      have hfun : (fun s ↦ V * (u s / V)) = u := by
        ext s
        field_simp [hV.ne']
      rwa [hfun] at hsm
    refine isFeasibleSpeedControl_mk hV h.pos hl2 ?_ ?_
    · rw [posXOfSpeed_eq_posXOf hV.ne', h.posX, mul_zero]
    · rw [posYOfSpeed_eq_posYOf hV.ne', h.posY, mul_zero]

private lemma isOptimalSpeedControl_iff_unitSpeed {V t_f x₀ y₀ θ₀ : ℝ} (hV : 0 < V)
    {u : ℝ → ℝ} :
    IsOptimalSpeedControl V t_f x₀ y₀ θ₀ u ↔
      IsOptimalControl t_f (x₀ / V) (y₀ / V) θ₀ (fun s ↦ u s / V) := by
  have hVinv_sq : (0 : ℝ) < (V⁻¹) ^ 2 := sq_pos_of_pos (inv_pos.mpr hV)
  constructor <;> intro h
  · refine isOptimalControl_mk ((isFeasibleSpeedControl_iff_unitSpeed hV).mp h.feasible)
      fun v hv ↦ ?_
    let v_bar : ℝ → ℝ := fun s ↦ V * v s
    have hv_eq : v = fun s ↦ v_bar s / V := by
      ext s
      simp only [v_bar]
      field_simp [hV.ne']
    have hv_feas : IsFeasibleSpeedControl V t_f x₀ y₀ θ₀ v_bar := by
      rw [isFeasibleSpeedControl_iff_unitSpeed hV, ← hv_eq]
      exact hv
    have hle := h.effort_le hv_feas
    have he1 : controlEffort t_f (fun s ↦ u s / V) = (V⁻¹) ^ 2 * controlEffort t_f u := by
      simpa only [div_eq_mul_inv, mul_comm (u _) V⁻¹] using controlEffort_smul V⁻¹ t_f u
    have he2 : controlEffort t_f v = (V⁻¹) ^ 2 * controlEffort t_f v_bar := by
      rw [hv_eq]
      simpa only [div_eq_mul_inv, mul_comm (v_bar _) V⁻¹] using controlEffort_smul V⁻¹ t_f v_bar
    rw [he1, he2]
    exact mul_le_mul_of_nonneg_left hle hVinv_sq.le
  · refine isOptimalSpeedControl_mk ((isFeasibleSpeedControl_iff_unitSpeed hV).mpr h.feasible)
      fun w hw ↦ ?_
    have hle := h.effort_le ((isFeasibleSpeedControl_iff_unitSpeed hV).mp hw)
    have he1 : controlEffort t_f (fun s ↦ u s / V) = (V⁻¹) ^ 2 * controlEffort t_f u := by
      simpa only [div_eq_mul_inv, mul_comm (u _) V⁻¹] using controlEffort_smul V⁻¹ t_f u
    have he2 : controlEffort t_f (fun s ↦ w s / V) = (V⁻¹) ^ 2 * controlEffort t_f w := by
      simpa only [div_eq_mul_inv, mul_comm (w _) V⁻¹] using controlEffort_smul V⁻¹ t_f w
    rw [he1, he2] at hle
    exact (mul_le_mul_iff_right₀ hVinv_sq).mp hle

/-- Speed-and-time normalization equivalence (Lemma 6, ): for any `V > 0`,
`t_bar > 0`, and `t_g > 0`, optimality at constant speed `V` over `[0, t_bar]` is equivalent to
unit-speed optimality over `[0, t_g]` with rescaled initial position
`(t_g / (V * t_bar)) * (x₀, y₀)` and rescaled control
`τ ↦ (t_bar / (V * t_g)) * u_bar (τ * t_bar / t_g)`. -/
theorem isOptimalSpeedControl_iff_normalized {V t_bar t_g x₀ y₀ θ₀ : ℝ}
    (hV : 0 < V) (htb : 0 < t_bar) (htg : 0 < t_g) {u_bar : ℝ → ℝ} :
    IsOptimalSpeedControl V t_bar x₀ y₀ θ₀ u_bar ↔
      IsOptimalControl t_g ((t_g / (V * t_bar)) * x₀) ((t_g / (V * t_bar)) * y₀) θ₀
        (fun τ ↦ (t_bar / (V * t_g)) * u_bar (τ * t_bar / t_g)) := by
  let c := t_g / t_bar
  have hc : 0 < c := div_pos htg htb
  rw [isOptimalSpeedControl_iff_unitSpeed hV, ← isOptimalControl_scale_iff hc]
  have hct : c * t_bar = t_g := by
    simp only [c]
    field_simp [htb.ne']
  have hcx : c * (x₀ / V) = (t_g / (V * t_bar)) * x₀ := by
    simp only [c]
    ring
  have hcy : c * (y₀ / V) = (t_g / (V * t_bar)) * y₀ := by
    simp only [c]
    ring
  have hcu : (fun τ ↦ c⁻¹ * (u_bar (τ / c) / V)) =
      (fun τ ↦ (t_bar / (V * t_g)) * u_bar (τ * t_bar / t_g)) := by
    ext τ
    simp only [c]
    have harg : τ / (t_g / t_bar) = τ * t_bar / t_g := by
      field_simp [htb.ne', htg.ne']
    rw [harg]
    field_simp [hV.ne', htb.ne', htg.ne']
  rw [hct, hcx, hcy, hcu]

/-- Lemma 6 (, Eq. ): any optimal speed-`V` trajectory on
`[0, t_bar]` rescales for every `t_g > 0` to an optimal unit-speed trajectory on `[0, t_g]` with
matched polar look angles, scaled range `r(τ) = (t_g / (V * t_bar)) * r_bar(t)`, matching
remaining horizon `t_g - t * (t_g / t_bar) = (t_bar - t) * (t_g / t_bar)`, and control scaling
`u_bar t = (V * t_g / t_bar) * u (t * t_g / t_bar)`. -/
theorem lemma6_speed_scaling {V t_bar t_g x₀ y₀ θ₀ : ℝ}
    (hV : 0 < V) (htb : 0 < t_bar) (htg : 0 < t_g) {u_bar : ℝ → ℝ}
    (hu : IsOptimalSpeedControl V t_bar x₀ y₀ θ₀ u_bar) :
    let u : ℝ → ℝ := fun τ ↦ (t_bar / (V * t_g)) * u_bar (τ * t_bar / t_g)
    let x_n : ℝ := (t_g / (V * t_bar)) * x₀
    let y_n : ℝ := (t_g / (V * t_bar)) * y₀
    IsOptimalControl t_g x_n y_n θ₀ u ∧
      ∀ t ∈ Icc 0 t_bar,
        let τ := t * t_g / t_bar
        polarRadius (posXOf x_n θ₀ u τ) (posYOf y_n θ₀ u τ) =
          (t_g / (V * t_bar)) *
            polarRadius (posXOfSpeed V x₀ θ₀ u_bar t) (posYOfSpeed V y₀ θ₀ u_bar t) ∧
        cosLookAngle (posXOf x_n θ₀ u τ) (posYOf y_n θ₀ u τ) (headingOf θ₀ u τ) =
          cosLookAngle (posXOfSpeed V x₀ θ₀ u_bar t) (posYOfSpeed V y₀ θ₀ u_bar t)
            (headingOfSpeed V θ₀ u_bar t) ∧
        sinLookAngle (posXOf x_n θ₀ u τ) (posYOf y_n θ₀ u τ) (headingOf θ₀ u τ) =
          sinLookAngle (posXOfSpeed V x₀ θ₀ u_bar t) (posYOfSpeed V y₀ θ₀ u_bar t)
            (headingOfSpeed V θ₀ u_bar t) ∧
        t_g - t * (t_g / t_bar) = (t_bar - t) * (t_g / t_bar) ∧
        u_bar t = (V * t_g / t_bar) * u (t * t_g / t_bar) := by
  intro u x_n y_n
  have hu_norm : IsOptimalControl t_g x_n y_n θ₀ u :=
    (isOptimalSpeedControl_iff_normalized hV htb htg).mp hu
  refine ⟨hu_norm, fun t ht ↦ ?_⟩
  intro τ
  let c : ℝ := t_g / t_bar
  have hc : 0 < c := div_pos htg htb
  have hu1 : IsOptimalControl t_bar (x₀ / V) (y₀ / V) θ₀ (fun s ↦ u_bar s / V) :=
    (isOptimalSpeedControl_iff_unitSpeed hV).mp hu
  have hct : c * t_bar = t_g := by
    simp only [c]
    field_simp [htb.ne']
  have hτ_mem : τ ∈ Icc 0 (c * t_bar) := by
    rw [hct]
    refine ⟨div_nonneg (mul_nonneg ht.1 htg.le) htb.le, ?_⟩
    rw [div_le_iff₀ htb]
    nlinarith [ht.2, htg]
  have hτ_div : τ / c = t := by
    simp only [τ, c]
    field_simp [htb.ne', htg.ne']
  have hu_eq : u = fun s ↦ c⁻¹ * (u_bar (s / c) / V) := by
    ext s
    simp only [u, c]
    have harg : s / (t_g / t_bar) = s * t_bar / t_g := by
      field_simp [htb.ne', htg.ne']
    rw [harg]
    field_simp [hV.ne', htb.ne', htg.ne']
  have hx_eq : x_n = c * (x₀ / V) := by
    simp only [x_n, c]
    ring
  have hy_eq : y_n = c * (y₀ / V) := by
    simp only [y_n, c]
    ring
  have hθ : headingOf θ₀ u τ = headingOfSpeed V θ₀ u_bar t := by
    rw [hu_eq, headingOf_scale htb.le hc θ₀ hu1.feasible.l2 hτ_mem, hτ_div,
      headingOfSpeed_eq_headingOf]
  have hx : posXOf x_n θ₀ u τ = (t_g / (V * t_bar)) * posXOfSpeed V x₀ θ₀ u_bar t := by
    rw [hx_eq, hu_eq, posXOf_scale htb.le hc (x₀ / V) θ₀ hu1.feasible.l2 hτ_mem, hτ_div,
      posXOfSpeed_eq_posXOf hV.ne']
    simp only [c]
    field_simp [hV.ne', htb.ne']
  have hy : posYOf y_n θ₀ u τ = (t_g / (V * t_bar)) * posYOfSpeed V y₀ θ₀ u_bar t := by
    rw [hy_eq, hu_eq, posYOf_scale htb.le hc (y₀ / V) θ₀ hu1.feasible.l2 hτ_mem, hτ_div,
      posYOfSpeed_eq_posYOf hV.ne']
    simp only [c]
    field_simp [hV.ne', htb.ne']
  have hk : 0 < t_g / (V * t_bar) := div_pos htg (mul_pos hV htb)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hx, hy, polarRadius_scale hk.le]
  · rw [hx, hy, hθ, cosLookAngle_scale hk]
  · rw [hx, hy, hθ, sinLookAngle_scale hk]
  · field_simp [htb.ne']
  · simp only [u]
    have harg : t * t_g / t_bar * t_bar / t_g = t := by
      field_simp [htb.ne', htg.ne']
    rw [harg]
    field_simp [hV.ne', htb.ne', htg.ne']

/-- Set-valued command form of Lemma 6 (, Eq. ): along any
continuous optimal speed-`V` control `u_bar` on `[0, t_bar]`, at every time `t ∈ [0, t_bar)` with
nonzero range `r_bar(t) ≠ 0`, the rescaled control `(t_bar / (V * t_g)) * u_bar t` belongs to the
normalized optimal initial control relation `IsOptimalInitialControl`. -/
theorem lemma6_isOptimalInitialControl {V t_bar t_g x₀ y₀ θ₀ t : ℝ}
    (hV : 0 < V) (htb : 0 < t_bar) (htg : 0 < t_g) (ht : t ∈ Ico 0 t_bar)
    {u_bar : ℝ → ℝ} (hu : IsOptimalSpeedControl V t_bar x₀ y₀ θ₀ u_bar)
    (hcont : ContinuousOn u_bar (Icc 0 t_bar))
    (hr : polarRadius (posXOfSpeed V x₀ θ₀ u_bar t) (posYOfSpeed V y₀ θ₀ u_bar t) ≠ 0) :
    IsOptimalInitialControl
      ((t_g / (V * t_bar)) *
        polarRadius (posXOfSpeed V x₀ θ₀ u_bar t) (posYOfSpeed V y₀ θ₀ u_bar t))
      (signedLookAngle (posXOfSpeed V x₀ θ₀ u_bar t) (posYOfSpeed V y₀ θ₀ u_bar t)
        (headingOfSpeed V θ₀ u_bar t))
      (t_g - t * (t_g / t_bar))
      ((t_bar / (V * t_g)) * u_bar t) := by
  have h6 := lemma6_speed_scaling hV htb htg hu
  set u : ℝ → ℝ := fun τ ↦ (t_bar / (V * t_g)) * u_bar (τ * t_bar / t_g)
  set x_n : ℝ := (t_g / (V * t_bar)) * x₀
  set y_n : ℝ := (t_g / (V * t_bar)) * y₀
  have hopt_norm : IsOptimalControl t_g x_n y_n θ₀ u := h6.1
  obtain ⟨hr_eq, hcos_eq, hsin_eq, _, hu_eq⟩ := h6.2 t ⟨ht.1, ht.2.le⟩
  set τ : ℝ := t * t_g / t_bar
  have hτ0 : 0 ≤ τ := div_nonneg (mul_nonneg ht.1 htg.le) htb.le
  have hτ_lt : τ < t_g := by
    rw [div_lt_iff₀ htb]
    nlinarith [ht.2, htg]
  have htail := hopt_norm.tail hτ0 hτ_lt
  have htg_sub : t_g - τ = t_g - t * (t_g / t_bar) := by
    simp only [τ]
    ring
  have hcont_tail : ContinuousOn (fun s ↦ u (τ + s)) (Icc 0 (t_g - τ)) := by
    have hmap : ContinuousOn (fun s ↦ (τ + s) * t_bar / t_g) (Icc 0 (t_g - τ)) :=
      ((continuousOn_const.add continuousOn_id).mul continuousOn_const).div_const t_g
    have hmaps : MapsTo (fun s ↦ (τ + s) * t_bar / t_g) (Icc 0 (t_g - τ)) (Icc 0 t_bar) := by
      intro s hs
      refine ⟨div_nonneg (mul_nonneg (by linarith [hτ0, hs.1]) htb.le) htg.le, ?_⟩
      rw [div_le_iff₀ htg]
      nlinarith [hs.2, htb]
    exact continuousOn_const.mul (hcont.comp hmap hmaps)
  have hu0 : (fun s ↦ u (τ + s)) 0 = (t_bar / (V * t_g)) * u_bar t := by
    simp only [add_zero, u, τ]
    congr 2
    field_simp [htb.ne', htg.ne']
  refine isOptimalInitialControl_mk hr_eq ?_ ?_ (htg_sub ▸ htail) (htg_sub ▸ hcont_tail) hu0
  · rw [hcos_eq, cos_signedLookAngle hr]
  · rw [hsin_eq, sin_signedLookAngle hr]

end Papers.arxiv_2201_02021
