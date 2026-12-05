module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Amir Tafrishi, Ankit A. Ravankar,
   Jose Salazar, Yasuhisa Hirata, "A Novel Assistive Controller Based on Differential Geometry
   for Users of the Differential-Drive Wheeled Mobile Robots", arXiv:2202.01969 (v1),
   https://arxiv.org/abs/2202.01969. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_01969.DarbouxKinematics
public import Papers.arxiv_2202_01969.IncircleGeometry
public import Papers.arxiv_2202_01969.SphereSurface
public import Papers.arxiv_2202_01969.SphericalCapGeometry

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Assistive Controller Norm Bounds, Shared-Control Stability, and Wheelchair Verification

This module establishes the regularity and decay properties of `arcLengthStep` ($\lambda_s$) and
`rollingRate` ($\delta$), sharp Euclidean norm bounds for `assistiveController` ($\mathbf{u}_c$),
Cauchy–Schwarz stability criteria and large-$n$ asymptotics for `sharedControl` ($\mathbf{u}$), the
forward-speed safety threshold for `LinearVelocitySafety`, counterexamples for literal statement
discrepancies, and joint verification on the Whill Model C wheelchair parameters.

## Main declarations

* `Papers.arxiv_2202_01969.arcLengthStep_eq_mul_exp_max`,
  `Papers.arxiv_2202_01969.continuous_rollingRate`,
  `Papers.arxiv_2202_01969.contDiffOn_rollingRate_Iio`,
  `Papers.arxiv_2202_01969.contDiffOn_rollingRate_Ioi`,
  `Papers.arxiv_2202_01969.not_differentiableAt_rollingRate_critical`,
  `Papers.arxiv_2202_01969.abs_rollingRate_strictAnti_above_critical`,
  `Papers.arxiv_2202_01969.rollingRate_mono_vmax`,
  `Papers.arxiv_2202_01969.tendsto_rollingRate_sq_atTop`: piecewise regularity, corner
  non-differentiability at $v_c$, bounds, monotonicity in $v_m$, and high-speed decay of $\delta$.
* `Papers.arxiv_2202_01969.proposition_geometric_controller_norm_bound`,
  `Papers.arxiv_2202_01969.proposition_weighted_controller_norm_bound`,
  `Papers.arxiv_2202_01969.norm_sq_sharedControl_le`,
  `Papers.arxiv_2202_01969.sharedControl_user_terms_le_controller_term_iff`,
  `Papers.arxiv_2202_01969.remark_four_large_n_stability`,
  `Papers.arxiv_2202_01969.remark_four_authority_vanishes_atTop`,
  `Papers.arxiv_2202_01969.linearVelocitySafety_of_speed_bound`: sharp controller norm bounds,
  shared-control stability, user-dominance equivalence, large-$n$ asymptotics, and speed safety.
* `Papers.arxiv_2202_01969.counterexample_literal_norm_bound_factor_and_gamma`,
  `Papers.arxiv_2202_01969.counterexample_sharedControl_user_dominance`,
  `Papers.arxiv_2202_01969.counterexample_linearVelocitySafety_at_rest`,
  `Papers.arxiv_2202_01969.whill_wheelchair_joint_verification`: counterexamples and joint
  intended-domain verification on the Whill Model C wheelchair parameters.

## Source correspondence

* `Motion_Dar_Differential_Arxiv.tex` (`arXiv:2202.01969v1`), Section III, safety condition (iii)
  (line 252); Section IV, Proposition 2 (Eqs. (14), (15), (24), (25), (26), lines 306–409) and
  Remarks 3–4 (lines 424–429); Section V, Whill Model C wheelchair parameters (line 435).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_01969

open scoped ContDiff

/-! ### Rolling Rate Regularity, Monotonicity, and Asymptotics -/

/-- Unified single-branch expression $u_{v,u} \exp(-\max(0, v_v - v_c) / T)$ for `arcLengthStep`. -/
theorem arcLengthStep_eq_mul_exp_max {v_c T u_vu v_v : ℝ} :
    arcLengthStep v_c T u_vu v_v = u_vu * Real.exp (-max 0 (v_v - v_c) / T) := by
  by_cases h : v_v ≤ v_c
  · rw [arcLengthStep_of_le h, max_eq_left (sub_nonpos.mpr h)]; simp
  · have hgt : v_c < v_v := lt_of_not_ge h
    rw [arcLengthStep_of_gt hgt, max_eq_right (sub_nonneg.mpr hgt.le)]

/-- Continuity of `v_v ↦ arcLengthStep v_c T u_vu v_v` on `ℝ`. -/
theorem continuous_arcLengthStep (v_c T u_vu : ℝ) :
    Continuous (arcLengthStep v_c T u_vu) := by
  have h : arcLengthStep v_c T u_vu = fun v_v ↦ u_vu * Real.exp (-max 0 (v_v - v_c) / T) :=
    funext fun _ ↦ arcLengthStep_eq_mul_exp_max
  rw [h]
  exact continuous_const.mul
    (Real.continuous_exp.comp
      (((continuous_const.max (continuous_id.sub continuous_const)).neg).div_const T))

/-- Continuity of `v_v ↦ rollingRate v_c T lamT u_vu v_v` on `ℝ`. -/
theorem continuous_rollingRate (v_c T lamT u_vu : ℝ) :
    Continuous (rollingRate v_c T lamT u_vu) := by
  have h : rollingRate v_c T lamT u_vu = fun v_v ↦ arcLengthStep v_c T u_vu v_v / lamT :=
    funext (rollingRate_def v_c T lamT u_vu)
  exact h ▸ (continuous_arcLengthStep v_c T u_vu).div_const lamT

/-- Smoothness ($C^\infty$) of `arcLengthStep v_c T u_vu` on `(-∞, v_c)`. -/
theorem contDiffOn_arcLengthStep_Iio (v_c T u_vu : ℝ) :
    ContDiffOn ℝ ⊤ (arcLengthStep v_c T u_vu) (Set.Iio v_c) :=
  contDiffOn_const.congr fun _ hv ↦ arcLengthStep_of_le hv.out.le T u_vu

/-- Smoothness ($C^\infty$) of `arcLengthStep v_c T u_vu` on `(v_c, +∞)`. -/
theorem contDiffOn_arcLengthStep_Ioi (v_c T u_vu : ℝ) :
    ContDiffOn ℝ ⊤ (arcLengthStep v_c T u_vu) (Set.Ioi v_c) :=
  (contDiff_const.mul
    (Real.contDiff_exp.comp (((contDiff_id.sub contDiff_const).neg).div_const T))).contDiffOn.congr
    fun _ hv ↦ arcLengthStep_of_gt hv.out T u_vu

/-- Smoothness ($C^\infty$) of `rollingRate v_c T lamT u_vu` on `(-∞, v_c)`. -/
theorem contDiffOn_rollingRate_Iio (v_c T lamT u_vu : ℝ) :
    ContDiffOn ℝ ⊤ (rollingRate v_c T lamT u_vu) (Set.Iio v_c) :=
  ((contDiffOn_arcLengthStep_Iio v_c T u_vu).div_const lamT).congr fun v_v _ ↦
    rollingRate_def v_c T lamT u_vu v_v

/-- Smoothness ($C^\infty$) of `rollingRate v_c T lamT u_vu` on `(v_c, +∞)`. -/
theorem contDiffOn_rollingRate_Ioi (v_c T lamT u_vu : ℝ) :
    ContDiffOn ℝ ⊤ (rollingRate v_c T lamT u_vu) (Set.Ioi v_c) :=
  ((contDiffOn_arcLengthStep_Ioi v_c T u_vu).div_const lamT).congr fun v_v _ ↦
    rollingRate_def v_c T lamT u_vu v_v

/-- Left-hand derivative of `arcLengthStep v_c T u_vu` at `v_c` equals `0`. -/
theorem hasDerivWithinAt_arcLengthStep_Iio (v_c T u_vu : ℝ) :
    HasDerivWithinAt (arcLengthStep v_c T u_vu) 0 (Set.Iio v_c) v_c :=
  (hasDerivWithinAt_const v_c (Set.Iio v_c) u_vu).congr
    (fun _ hv ↦ arcLengthStep_of_le hv.out.le T u_vu) (arcLengthStep_of_le le_rfl T u_vu)

/-- Right-hand derivative of `arcLengthStep v_c T u_vu` at `v_c` equals `-(u_vu / T)`. -/
theorem hasDerivWithinAt_arcLengthStep_Ioi (v_c T u_vu : ℝ) :
    HasDerivWithinAt (arcLengthStep v_c T u_vu) (-(u_vu / T)) (Set.Ioi v_c) v_c := by
  have hexp : HasDerivAt (fun v_v : ℝ ↦ u_vu * Real.exp (-(v_v - v_c) / T)) (-(u_vu / T)) v_c := by
    have hlin : HasDerivAt (fun v_v : ℝ ↦ -(v_v - v_c) / T) (-1 / T) v_c := by
      simpa using (((hasDerivAt_id v_c).sub_const v_c).neg).div_const T
    convert hlin.exp.const_mul u_vu using 1
    simp; ring
  exact hexp.hasDerivWithinAt.congr (fun _ hv ↦ arcLengthStep_of_gt hv.out T u_vu) (by simp)

/-- Non-differentiability of `arcLengthStep v_c T u_vu` at `v_c` when `0 < T` and `u_vu ≠ 0`. -/
theorem not_differentiableAt_arcLengthStep_critical {T u_vu : ℝ} (hT : 0 < T) (hu : u_vu ≠ 0)
    (v_c : ℝ) :
    ¬ DifferentiableAt ℝ (arcLengthStep v_c T u_vu) v_c := by
  intro hd
  have hleft := congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) <| (uniqueDiffWithinAt_Iio v_c).eq
    (hasDerivWithinAt_arcLengthStep_Iio v_c T u_vu) hd.hasDerivAt.hasDerivWithinAt
  have hright := congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) <| (uniqueDiffWithinAt_Ioi v_c).eq
    (hasDerivWithinAt_arcLengthStep_Ioi v_c T u_vu) hd.hasDerivAt.hasDerivWithinAt
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul] at hleft hright
  exact div_ne_zero hu hT.ne' (by linarith)

/-- Non-differentiability of `rollingRate v_c T lamT u_vu` at `v_c` when `0 < T`, `lamT ≠ 0`, and
`u_vu ≠ 0`. -/
theorem not_differentiableAt_rollingRate_critical {T lamT u_vu : ℝ} (hT : 0 < T)
    (hlam : lamT ≠ 0) (hu : u_vu ≠ 0) (v_c : ℝ) :
    ¬ DifferentiableAt ℝ (rollingRate v_c T lamT u_vu) v_c := by
  intro hd
  have heq : (fun v_v ↦ rollingRate v_c T lamT u_vu v_v * lamT) = arcLengthStep v_c T u_vu := by
    funext v_v; rw [rollingRate_def, div_mul_cancel₀ _ hlam]
  exact not_differentiableAt_arcLengthStep_critical hT hu v_c (heq ▸ hd.mul_const lamT)

/-- Magnitude bound `|arcLengthStep v_c T u_vu v_v| ≤ |u_vu|` for `0 < T`. -/
theorem abs_arcLengthStep_le {T : ℝ} (hT : 0 < T) (v_c u_vu v_v : ℝ) :
    |arcLengthStep v_c T u_vu v_v| ≤ |u_vu| := by
  rw [arcLengthStep_eq_mul_exp_max, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg u_vu)
    (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_left _ _)) hT.le))

/-- Magnitude bound `|rollingRate v_c T lamT u_vu v_v| ≤ |u_vu| / lamT` for `0 < T`, `0 < lamT`. -/
theorem abs_rollingRate_le {T lamT : ℝ} (hT : 0 < T) (hlam : 0 < lamT) (v_c u_vu v_v : ℝ) :
    |rollingRate v_c T lamT u_vu v_v| ≤ |u_vu| / lamT := by
  rw [rollingRate_def, abs_div, abs_of_pos hlam]
  exact div_le_div_of_nonneg_right (abs_arcLengthStep_le hT v_c u_vu v_v) hlam.le

/-- Strict exponential damping of `|rollingRate v_c T lamT u_vu v_v|` for speeds above `v_c`. -/
theorem abs_rollingRate_strictAnti_above_critical {T lamT u_vu v_c v₁ v₂ : ℝ} (hT : 0 < T)
    (hlam : 0 < lamT) (hu : u_vu ≠ 0) (hv₁ : v_c ≤ v₁) (hlt : v₁ < v₂) :
    |rollingRate v_c T lamT u_vu v₂| < |rollingRate v_c T lamT u_vu v₁| := by
  rw [rollingRate_def, rollingRate_def, arcLengthStep_eq_mul_exp_max, arcLengthStep_eq_mul_exp_max,
    max_eq_right (sub_nonneg.mpr hv₁), max_eq_right (sub_nonneg.mpr (hv₁.trans hlt.le)),
    abs_div, abs_div, abs_mul, abs_mul, abs_of_pos hlam,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-(v₂ - v_c) / T) < Real.exp (-(v₁ - v_c) / T) :=
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) hT)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hexp (abs_pos.mpr hu)) hlam

/-- Factorization scaling both channels of `assistiveController` by `rollingRate`. -/
theorem assistiveController_eq_rollingRate_smul (R_v μ_r v_c T lamT u_vu φ v_v ψ : ℝ) :
    assistiveController R_v μ_r v_c T lamT u_vu φ v_v ψ =
      rollingRate v_c T lamT u_vu v_v •
        WithLp.toLp 2 ![1 + R_v * normalCurvatureInput R_v μ_r φ,
          geodesicCurvatureInput R_v μ_r φ ψ] := by
  ext i; fin_cases i <;> simp

/-- Increasing the maximum velocity allowance `v_m` increases `rollingRate` whenever `0 < T`,
`0 < lamT`, `σ ≤ 1`, and `0 ≤ u_vu`. -/
theorem rollingRate_mono_vmax {T lamT σ u_vu v_m1 v_m2 : ℝ} (hT : 0 < T) (hlam : 0 < lamT)
    (hσ : σ ≤ 1) (hu : 0 ≤ u_vu) (hvm : v_m1 ≤ v_m2) (v_v : ℝ) :
    rollingRate (criticalVelocity v_m1 σ) T lamT u_vu v_v ≤
      rollingRate (criticalVelocity v_m2 σ) T lamT u_vu v_v := by
  rw [rollingRate_def, rollingRate_def, arcLengthStep_eq_mul_exp_max, arcLengthStep_eq_mul_exp_max]
  have hvc : criticalVelocity v_m1 σ ≤ criticalVelocity v_m2 σ := by
    rw [criticalVelocity_def, criticalVelocity_def]
    exact mul_le_mul_of_nonneg_right hvm (sub_nonneg.mpr hσ)
  have hexp := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (neg_le_neg (max_le_max_left 0 (sub_le_sub_left hvc v_v))) hT.le)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hu) hlam.le

/-- High-velocity asymptotic decay `lim_{v_v → +∞} rollingRate(...)^2 = 0` for `0 < T`. -/
theorem tendsto_rollingRate_sq_atTop {T : ℝ} (hT : 0 < T) (v_c lamT u_vu : ℝ) :
    Filter.Tendsto (fun v_v : ℝ ↦ (rollingRate v_c T lamT u_vu v_v) ^ 2) Filter.atTop (nhds 0) := by
  have harg : Filter.Tendsto (fun v_v : ℝ ↦ -(v_v - v_c) / T) Filter.atTop Filter.atBot :=
    (Filter.tendsto_neg_atTop_atBot.comp
      (Filter.tendsto_atTop_add_const_right Filter.atTop (-v_c) Filter.tendsto_id)).atBot_div_const
      hT
  have hexp : Filter.Tendsto (fun v_v ↦ u_vu * Real.exp (-(v_v - v_c) / T) / lamT)
      Filter.atTop (nhds 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp harg).const_mul u_vu).div_const lamT
  have hrate : Filter.Tendsto (rollingRate v_c T lamT u_vu) Filter.atTop (nhds 0) := by
    refine hexp.congr' ?_; filter_upwards [Filter.eventually_gt_atTop v_c] with v_v hv
    rw [rollingRate_def, arcLengthStep_of_gt hv]
  simpa using hrate.pow 2

/-! ### Sharp Controller Norm Bounds and Shared-Control Stability -/

/-- Exact squared Euclidean norm of `assistiveController`. -/
theorem norm_sq_assistiveController (R_v μ_r v_c T lamT u_vu φ v_v ψ : ℝ) :
    ‖assistiveController R_v μ_r v_c T lamT u_vu φ v_v ψ‖ ^ 2 =
      (rollingRate v_c T lamT u_vu v_v) ^ 2 *
        ((1 + R_v * normalCurvatureInput R_v μ_r φ) ^ 2 +
          (geodesicCurvatureInput R_v μ_r φ ψ) ^ 2) := by
  rw [assistiveController_def, norm_sq_geometricController]

/-- Sharp geometric upper bound on `‖assistiveController ...‖ ^ 2` attained at minimum curvature
radius `R_i(0)` and maximum angle difference `Δ_max < 2π`. -/
theorem proposition_geometric_controller_norm_bound {R_v μ_r φ ψ Δ_max : ℝ} (hR : 0 < R_v)
    (hμ : 0 < μ_r) (hφ : |φ| < Real.pi / 2) (hdiff : |φ - ψ| ≤ Δ_max)
    (hΔ : Δ_max < 2 * Real.pi) (v_c T lamT u_vu v_v : ℝ) :
    ‖assistiveController R_v μ_r v_c T lamT u_vu φ v_v ψ‖ ^ 2 ≤
      (rollingRate v_c T lamT u_vu v_v) ^ 2 *
        ((1 + R_v * normalCurvatureInput R_v μ_r 0) ^ 2 +
          (Real.tan (projectionAngleZeta R_v Δ_max 0) / curvatureRadiusRi R_v μ_r 0) ^ 2) := by
  rw [norm_sq_assistiveController]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (sq_nonneg _)
  · have hγ_pos : 0 < normalCurvatureInput R_v μ_r φ := normalCurvatureInput_pos hR hμ hφ
    have hγ_le := (normalCurvatureInput_mem_Icc_of_abs_le hR hμ le_rfl hφ).2
    exact pow_le_pow_left₀ (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_left hγ_le hR.le) 1) 2
  · have hRi0_pos : 0 < curvatureRadiusRi R_v μ_r 0 :=
      curvatureRadiusRi_pos hR hμ (by simpa using Real.pi_div_two_pos)
    have hRi_mono := curvatureRadiusRi_mono_abs (μ_r := μ_r) (φ₁ := 0) hR.le (by simp) hφ
    obtain ⟨hα_nonneg, hα_le⟩ :=
      geodesicCurvatureInput_le_of_angle_diff_le hR (curvatureRadiusRi_pos hR hμ hφ) hdiff hΔ
    have hζ_lt : projectionAngleZeta R_v Δ_max 0 < Real.pi / 2 :=
      projectionAngleZeta_lt_pi_div_two hR
        (by rwa [sub_zero, abs_of_nonneg ((abs_nonneg _).trans hdiff)])
    have htan_nonneg := Real.tan_nonneg_of_nonneg_of_le_pi_div_two
      (projectionAngleZeta_nonneg hR Δ_max 0) hζ_lt.le
    exact pow_le_pow_left₀ hα_nonneg
      (hα_le.trans (div_le_div_of_nonneg_left htan_nonneg hRi0_pos hRi_mono)) 2

/-- Sharp squared-norm bound for `‖(1 - 1 / n) • assistiveController ...‖ ^ 2`. -/
theorem proposition_weighted_controller_norm_bound {R_v μ_r φ ψ Δ_max : ℝ} (hR : 0 < R_v)
    (hμ : 0 < μ_r) (hφ : |φ| < Real.pi / 2) (hdiff : |φ - ψ| ≤ Δ_max)
    (hΔ : Δ_max < 2 * Real.pi) (n v_c T lamT u_vu v_v : ℝ) :
    ‖(1 - 1 / n) • assistiveController R_v μ_r v_c T lamT u_vu φ v_v ψ‖ ^ 2 ≤
      (1 - 1 / n) ^ 2 * (rollingRate v_c T lamT u_vu v_v) ^ 2 *
        ((1 + R_v * normalCurvatureInput R_v μ_r 0) ^ 2 +
          (Real.tan (projectionAngleZeta R_v Δ_max 0) / curvatureRadiusRi R_v μ_r 0) ^ 2) := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (proposition_geometric_controller_norm_bound hR hμ hφ hdiff hΔ v_c T lamT u_vu v_v)
    (sq_nonneg _)

/-- Cauchy–Schwarz quadratic upper bound on `‖sharedControl n u_u u_c‖ ^ 2` for `1 ≤ n`. -/
theorem norm_sq_sharedControl_le {n : ℝ} (hn : 1 ≤ n) (u_u u_c : EuclideanSpace ℝ (Fin 2)) :
    ‖sharedControl n u_u u_c‖ ^ 2 ≤
      (1 / n) ^ 2 * ‖u_u‖ ^ 2 + 2 * (1 / n) * (1 - 1 / n) * ‖u_u‖ * ‖u_c‖ +
        (1 - 1 / n) ^ 2 * ‖u_c‖ ^ 2 := by
  have hn0 : 0 < n := by linarith
  have hm0 : 0 ≤ 1 / n := by positivity
  have hm1 : 0 ≤ 1 - 1 / n := sub_nonneg.mpr ((div_le_one hn0).mpr hn)
  rw [sharedControl_eq_convex_comb hn0.ne' u_u u_c]
  have htri := (norm_add_le ((1 / n) • u_u) ((1 - 1 / n) • u_c)).trans_eq
    (by rw [norm_smul, norm_smul, Real.norm_of_nonneg hm0, Real.norm_of_nonneg hm1])
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans_eq (by ring)

/-- Sufficient quadratic norm bound guaranteeing `‖sharedControl n u_u u_c‖ ^ 2 < ‖u_b‖ ^ 2`. -/
theorem sharedControl_norm_sq_lt_of_quadratic_bound {n : ℝ} (hn : 1 ≤ n)
    {u_u u_c u_b : EuclideanSpace ℝ (Fin 2)}
    (hbound : (1 / n) ^ 2 * ‖u_u‖ ^ 2 + 2 * (1 / n) * (1 - 1 / n) * ‖u_u‖ * ‖u_c‖ +
      (1 - 1 / n) ^ 2 * ‖u_c‖ ^ 2 < ‖u_b‖ ^ 2) :
    ‖sharedControl n u_u u_c‖ ^ 2 < ‖u_b‖ ^ 2 :=
  (norm_sq_sharedControl_le hn u_u u_c).trans_lt hbound

/-- Sufficient quadratic norm bound guaranteeing that `‖sharedControl n u_u u_c‖ ^ 2` lies strictly
below `referenceVelocityEnvelopeSq a_ρ b_ρ τ u_ref`. -/
theorem sharedControl_norm_sq_lt_referenceVelocityEnvelopeSq {n a_ρ b_ρ τ : ℝ} (hn : 1 ≤ n)
    {u_u u_c u_ref : EuclideanSpace ℝ (Fin 2)}
    (hbound : (1 / n) ^ 2 * ‖u_u‖ ^ 2 + 2 * (1 / n) * (1 - 1 / n) * ‖u_u‖ * ‖u_c‖ +
      (1 - 1 / n) ^ 2 * ‖u_c‖ ^ 2 < referenceVelocityEnvelopeSq a_ρ b_ρ τ u_ref) :
    ‖sharedControl n u_u u_c‖ ^ 2 < referenceVelocityEnvelopeSq a_ρ b_ρ τ u_ref :=
  (norm_sq_sharedControl_le hn u_u u_c).trans_lt hbound

/-- Necessary and sufficient condition under `1 < n` for the user-dependent quadratic and cross
terms in the shared-control norm expansion to be bounded by the squared controller term. -/
theorem sharedControl_user_terms_le_controller_term_iff {n : ℝ} (hn : 1 < n)
    (u_u u_c : EuclideanSpace ℝ (Fin 2)) :
    (1 / n) ^ 2 * ‖u_u‖ ^ 2 + 2 * (1 / n) * (1 - 1 / n) * ‖u_u‖ * ‖u_c‖ ≤
        (1 - 1 / n) ^ 2 * ‖u_c‖ ^ 2 ↔
      (1 / n) * ‖u_u‖ ≤ (Real.sqrt 2 - 1) * (1 - 1 / n) * ‖u_c‖ := by
  set x : ℝ := (1 / n) * ‖u_u‖; set y : ℝ := (1 - 1 / n) * ‖u_c‖
  have hn0 : 0 < n := by linarith
  have hx : 0 ≤ x := mul_nonneg (by positivity) (norm_nonneg _)
  have hy : 0 ≤ y := mul_nonneg (sub_nonneg.mpr ((div_le_one hn0).mpr hn.le)) (norm_nonneg _)
  have hsq2 : (Real.sqrt 2 * y) ^ 2 = 2 * y ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hiff1 : (1 / n) ^ 2 * ‖u_u‖ ^ 2 + 2 * (1 / n) * (1 - 1 / n) * ‖u_u‖ * ‖u_c‖ ≤
      (1 - 1 / n) ^ 2 * ‖u_c‖ ^ 2 ↔ (x + y) ^ 2 ≤ (Real.sqrt 2 * y) ^ 2 := by
    rw [hsq2]; constructor <;> intro h <;> linarith [show x ^ 2 + 2 * x * y + y ^ 2 = (x + y) ^ 2 by
      ring, show (1 / n) ^ 2 * ‖u_u‖ ^ 2 + 2 * (1 / n) * (1 - 1 / n) * ‖u_u‖ * ‖u_c‖ =
      x ^ 2 + 2 * x * y by ring, show (1 - 1 / n) ^ 2 * ‖u_c‖ ^ 2 = y ^ 2 by ring]
  rw [hiff1, sq_le_sq, abs_of_nonneg (add_nonneg hx hy),
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hy)]
  constructor <;> intro h <;> linarith [show (Real.sqrt 2 - 1) * y = Real.sqrt 2 * y - y by ring]

/-- Under the user-term dominance condition and `2 * (1 - 1 / n) ^ 2 * ‖u_c‖ ^ 2 < ‖u_b‖ ^ 2`,
the shared control satisfies `‖sharedControl n u_u u_c‖ ^ 2 < ‖u_b‖ ^ 2`. -/
theorem sharedControl_norm_sq_lt_of_user_dominance_bound {n : ℝ} (hn : 1 < n)
    {u_u u_c u_b : EuclideanSpace ℝ (Fin 2)}
    (hdom : (1 / n) * ‖u_u‖ ≤ (Real.sqrt 2 - 1) * (1 - 1 / n) * ‖u_c‖)
    (hctrl : 2 * (1 - 1 / n) ^ 2 * ‖u_c‖ ^ 2 < ‖u_b‖ ^ 2) :
    ‖sharedControl n u_u u_c‖ ^ 2 < ‖u_b‖ ^ 2 := by
  linarith [(sharedControl_user_terms_le_controller_term_iff hn u_u u_c).mpr hdom,
    norm_sq_sharedControl_le hn.le u_u u_c]

/-- Whenever `‖u_c‖ < ‖u_b‖`, for every fixed user input `u_u` there exists a reliance threshold
`N ≥ 1` above which `‖sharedControl n u_u u_c‖ ^ 2 < ‖u_b‖ ^ 2`. -/
theorem remark_four_large_n_stability (u_u : EuclideanSpace ℝ (Fin 2))
    {u_c u_b : EuclideanSpace ℝ (Fin 2)} (hcb : ‖u_c‖ < ‖u_b‖) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ n : ℝ, N ≤ n → ‖sharedControl n u_u u_c‖ ^ 2 < ‖u_b‖ ^ 2 := by
  have hsq : ‖u_c‖ ^ 2 < ‖u_b‖ ^ 2 := by
    rwa [sq_lt_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
  have htend := ((continuous_norm.pow 2).tendsto u_c).comp (tendsto_sharedControl_atTop u_u u_c)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hsq))
  exact ⟨max 1 M, le_max_left 1 M, fun n hn ↦ hM n ((le_max_right 1 M).trans hn)⟩

/-- Asymptotic disappearance of direct user authority `‖sharedControl n u_u u_c - u_c‖ → 0` as
`n → +∞`, paired with the positive user-weight lower bound `1 / n_max ≤ 1 / n` on `[1, n_max]`. -/
theorem remark_four_authority_vanishes_atTop (u_u u_c : EuclideanSpace ℝ (Fin 2)) :
    Filter.Tendsto (fun n : ℝ ↦ ‖sharedControl n u_u u_c - u_c‖) Filter.atTop (nhds 0) ∧
      ∀ ⦃n n_max : ℝ⦄, 1 ≤ n → n ≤ n_max → 1 / n_max ≤ 1 / n := by
  refine ⟨?_, fun n n_max hn hle ↦ one_div_le_one_div_of_le (by linarith) hle⟩
  simpa using ((tendsto_sharedControl_atTop u_u u_c).sub_const u_c).norm

/-- Sharp sufficient forward-speed lower bound guaranteeing `LinearVelocitySafety` for the
assistive geometric controller across all steering angles `|φ| < π / 2`. -/
theorem linearVelocitySafety_of_speed_bound {R_v μ_r T lamT n φ v_v : ℝ}
    {u_u : EuclideanSpace ℝ (Fin 2)} (hR : 0 < R_v) (hμ : 0 < μ_r) (hT : 0 < T)
    (hlam : 0 < lamT) (hn : 1 ≤ n) (hφ : |φ| < Real.pi / 2)
    (hspeed : |u_u 0| * (1 / n + ((n - 1) / (n * lamT)) * (1 + μ_r)) ≤ |v_v|) (v_c ψ : ℝ) :
    LinearVelocitySafety n u_u (assistiveController R_v μ_r v_c T lamT (u_u 0) φ v_v ψ) v_v := by
  rw [linearVelocitySafety_iff, assistiveController_apply_zero]
  have hn0 : 0 < n := by linarith
  have hn1 : 0 ≤ n - 1 := by linarith
  have hγ_pos : 0 < normalCurvatureInput R_v μ_r φ := normalCurvatureInput_pos hR hμ hφ
  have hγ_le : 1 + R_v * normalCurvatureInput R_v μ_r φ ≤ 1 + μ_r := by
    have hmul := mul_le_mul_of_nonneg_left (normalCurvatureInput_le_div hR hμ hφ) hR.le
    rw [mul_div_cancel₀ _ hR.ne'] at hmul; linarith
  have huc_le :
      |rollingRate v_c T lamT (u_u 0) v_v * (1 + R_v * normalCurvatureInput R_v μ_r φ)| ≤
        (|u_u 0| / lamT) * (1 + μ_r) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 + R_v * normalCurvatureInput R_v μ_r φ)]
    exact mul_le_mul (abs_rollingRate_le hT hlam v_c (u_u 0) v_v) hγ_le (by positivity)
      (div_nonneg (abs_nonneg _) hlam.le)
  have h1 : |(1 / n) * (u_u 0 + (n - 1) *
      (rollingRate v_c T lamT (u_u 0) v_v * (1 + R_v * normalCurvatureInput R_v μ_r φ)))| ≤
      (1 / n) * (|u_u 0| + (n - 1) * ((|u_u 0| / lamT) * (1 + μ_r))) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / n)]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add_right (by rw [abs_mul, abs_of_nonneg hn1]; gcongr) _)) (by positivity)
  have h2 : (1 / n) * (|u_u 0| + (n - 1) * ((|u_u 0| / lamT) * (1 + μ_r))) =
      |u_u 0| * (1 / n + ((n - 1) / (n * lamT)) * (1 + μ_r)) := by
    field_simp [hn0.ne', hlam.ne']
  exact (h1.trans_eq h2).trans hspeed

/-! ### Discrepancy Counterexamples and Whill Model C Joint Non-Vacuity -/

private theorem whill_low_speed_eval :
    rollingRate 2 2 25 25 1 = 1 ∧ normalCurvatureInput (133 / 1000) 1 0 = 1000 / 133 ∧
      ‖assistiveController (133 / 1000) 1 2 2 25 25 0 1 0‖ ^ 2 = 4 := by
  have hδ : rollingRate 2 2 25 25 1 = 1 := by
    rw [rollingRate_def, arcLengthStep_of_le (by norm_num : (1 : ℝ) ≤ 2)]; norm_num
  have hγ0 : normalCurvatureInput (133 / 1000) 1 0 = 1000 / 133 := by
    rw [normalCurvatureInput_zero (133 / 1000) 1 (by norm_num)]; norm_num
  refine ⟨hδ, hγ0, ?_⟩
  rw [norm_sq_assistiveController, hδ, hγ0, geodesicCurvatureInput_diag]; norm_num

/-- Counterexample on Whill Model C parameters (`R_v = 133 / 1000`, `μ_r = 1`, `v_c = 2`, `T = 2`,
`lamT = 25`, `u_vu = 25`, `φ = 0`, `v_v = 1`, `ψ = 0`, `n = 2`, `φ_max = π / 6`, `Δ_max = 0`)
showing that evaluating the normal-curvature bound at `φ_max` instead of `0` underestimates
`‖assistiveController ...‖ ^ 2`, both with and without the `(1 - 1 / n) ^ 2` factor. -/
theorem counterexample_literal_norm_bound_factor_and_gamma :
    ¬ (‖assistiveController (133 / 1000) 1 2 2 25 25 0 1 0‖ ^ 2 ≤
        (1 - 1 / (2 : ℝ)) ^ 2 * (rollingRate 2 2 25 25 1) ^ 2 *
          ((1 + (133 / 1000) * normalCurvatureInput (133 / 1000) 1 (Real.pi / 6)) ^ 2 +
            (Real.tan (projectionAngleZeta (133 / 1000) 0 0) /
              curvatureRadiusRi (133 / 1000) 1 0) ^ 2)) ∧
      ¬ (‖assistiveController (133 / 1000) 1 2 2 25 25 0 1 0‖ ^ 2 ≤
          (rollingRate 2 2 25 25 1) ^ 2 *
            ((1 + (133 / 1000) * normalCurvatureInput (133 / 1000) 1 (Real.pi / 6)) ^ 2 +
              (Real.tan (projectionAngleZeta (133 / 1000) 0 0) /
                curvatureRadiusRi (133 / 1000) 1 0) ^ 2)) := by
  obtain ⟨hδ, hγ0, hlhs⟩ := whill_low_speed_eval
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs : |Real.pi / 6| < Real.pi / 2 := by
    rw [abs_of_pos (by linarith : (0 : ℝ) < Real.pi / 6)]; linarith
  have hγ_lt : normalCurvatureInput (133 / 1000) 1 (Real.pi / 6) < 1000 / 133 :=
    hγ0 ▸ normalCurvatureInput_strictAnti_abs (by norm_num) (by norm_num)
      (by simp [abs_of_pos (by linarith : (0 : ℝ) < Real.pi / 6), hpi]) habs
  have hγ_pos := normalCurvatureInput_pos (R_v := 133 / 1000) (μ_r := 1)
    (by norm_num) (by norm_num) habs
  set rhs := (rollingRate 2 2 25 25 1) ^ 2 *
    ((1 + (133 / 1000) * normalCurvatureInput (133 / 1000) 1 (Real.pi / 6)) ^ 2 +
      (Real.tan (projectionAngleZeta (133 / 1000) 0 0) / curvatureRadiusRi (133 / 1000) 1 0) ^ 2)
  have hrhs_lt : rhs < 4 := by
    dsimp [rhs]; rw [hδ, projectionAngleZeta_diag, Real.tan_zero, zero_div]; nlinarith
  have hrhs_nonneg : 0 ≤ rhs := by dsimp [rhs]; positivity
  refine ⟨?_, ?_⟩
  · rw [hlhs, mul_assoc]; change ¬ (4 ≤ (1 - 1 / (2 : ℝ)) ^ 2 * rhs); linarith
  · rw [hlhs]; linarith

/-- Counterexample on Whill Model C parameters (`n = 2`, `u_u = (25, 0)`, `u_b = (2, 0)`) showing
that `(1 - 1 / 2) ^ 2 * ‖u_c‖ ^ 2 < ‖u_b‖ ^ 2` can hold while the user-input terms strictly exceed
`(1 - 1 / 2) ^ 2 * ‖u_c‖ ^ 2` and `‖sharedControl 2 u_u u_c‖ ^ 2 < ‖u_b‖ ^ 2` fails. -/
theorem counterexample_sharedControl_user_dominance :
    let u_u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![25, 0]
    let u_c : EuclideanSpace ℝ (Fin 2) := assistiveController (133 / 1000) 1 2 2 25 25 0 1 0
    let u_b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    (1 - 1 / (2 : ℝ)) ^ 2 * ‖u_c‖ ^ 2 < ‖u_b‖ ^ 2 ∧
      (1 / (2 : ℝ)) ^ 2 * ‖u_u‖ ^ 2 + 2 * (1 / (2 : ℝ)) * (1 - 1 / (2 : ℝ)) * ‖u_u‖ * ‖u_c‖ >
        (1 - 1 / (2 : ℝ)) ^ 2 * ‖u_c‖ ^ 2 ∧
      ¬ (‖sharedControl 2 u_u u_c‖ ^ 2 < ‖u_b‖ ^ 2) := by
  dsimp only
  obtain ⟨hδ, hγ0, huc_sq⟩ := whill_low_speed_eval
  have huu_sq : ‖(WithLp.toLp 2 ![25, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 625 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num
  have hub_sq : ‖(WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 4 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num
  have hsc_sq :
      ‖sharedControl 2 (WithLp.toLp 2 ![25, 0])
          (assistiveController (133 / 1000) 1 2 2 25 25 0 1 0)‖ ^ 2 = 729 / 4 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [hδ, hγ0]; norm_num
  have hprod_nonneg := mul_nonneg (norm_nonneg (WithLp.toLp 2 ![25, 0] : EuclideanSpace ℝ (Fin 2)))
    (norm_nonneg (assistiveController (133 / 1000) 1 2 2 25 25 0 1 0))
  exact ⟨by linarith, by nlinarith, by linarith⟩

/-- Counterexample on Whill Model C parameters at rest (`v_v = 0`) with nonzero forward user input
`u_u = (1, 0)` showing that `LinearVelocitySafety` does not hold at zero vehicle speed. -/
theorem counterexample_linearVelocitySafety_at_rest :
    ¬ LinearVelocitySafety 2 (WithLp.toLp 2 ![1, 0])
        (assistiveController (133 / 1000) 1 (criticalVelocity 3 (38 / 100)) 2 25 1 0 0 0) 0 := by
  rw [linearVelocitySafety_iff, assistiveController_apply_zero, rollingRate_def]
  have hvc : (0 : ℝ) ≤ criticalVelocity 3 (38 / 100) := by rw [criticalVelocity_def]; norm_num
  rw [arcLengthStep_of_le hvc, normalCurvatureInput_zero (133 / 1000) 1 (by norm_num)]
  simp only [Matrix.cons_val_zero, abs_zero]; norm_num

/-- Joint intended-domain verification on the physical Whill Model C wheelchair parameters
(`l = 1 / 2`, `R_v = 133 / 1000`, `μ_r = 1`, `v_m = 3`, `σ = 38 / 100`, `T = 2`, `lamT = 25`,
`n = 2`, `φ = π / 6`, `ψ = π / 12`, `v_v = 2`, `u_u = (1, 1 / 5)`, `u_b = (2, 0)`), confirming
nonsingular wheel-to-body kinematics, interior angle bounds, Euclidean tangent-triangle inradius
and Gauss–Bonnet spherical-cap curvature identities, above-critical damped rolling rate, Darboux
no-sliding and spin matching, shared-control norm stability, and forward-velocity safety. -/
theorem whill_wheelchair_joint_verification :
    let l : ℝ := 1 / 2; let R_v : ℝ := 133 / 1000; let μ_r : ℝ := 1
    let v_c : ℝ := criticalVelocity 3 (38 / 100); let T : ℝ := 2; let lamT : ℝ := 25
    let n : ℝ := 2; let φ : ℝ := Real.pi / 6; let ψ : ℝ := Real.pi / 12; let v_v : ℝ := 2
    let u_u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 5]
    let u_b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let u_c : EuclideanSpace ℝ (Fin 2) := assistiveController R_v μ_r v_c T lamT (u_u 0) φ v_v ψ
    (wheelToBodyMatrix l).det ≠ 0 ∧
      (|φ| < Real.pi / 2 ∧ 0 < |φ - ψ| ∧ |φ - ψ| < Real.pi / 2) ∧
      (curvatureRadiusRi R_v μ_r φ = R_v / μ_r +
          (tangentTriangle (R_v := R_v) (θ := φ) (by norm_num)
            (div_pos Real.pi_pos (by norm_num))
            (by dsimp [φ]; linarith [Real.pi_pos])).inradius ∧
        ∫ θ in (0 : ℝ)..sphericalCapColatitude φ ψ, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          ParametricSurface.gaussCurvature (sphereParam R_v) (WithLp.toLp 2 ![θ, φ']) *
            ‖ParametricSurface.normalCross (sphereParam R_v) (WithLp.toLp 2 ![θ, φ'])‖ =
          |φ - ψ|) ∧
      (v_c < v_v ∧ 0 < rollingRate v_c T lamT (u_u 0) v_v) ∧
      (planarVelocityVec ψ (u_c 0) =
          virtualWheelLinearVel R_v (rollingRate v_c T lamT (u_u 0) v_v)
            (normalCurvatureInput R_v μ_r φ) (geodesicCurvatureInput R_v μ_r φ ψ) ψ ∧
        u_c 1 = inner ℝ (virtualWheelAngularVel R_v (rollingRate v_c T lamT (u_u 0) v_v)
          (normalCurvatureInput R_v μ_r φ) (geodesicCurvatureInput R_v μ_r φ ψ) ψ) darbouxE3) ∧
      ‖sharedControl n u_u u_c‖ ^ 2 < ‖u_b‖ ^ 2 ∧
      LinearVelocitySafety n u_u u_c v_v := by
  dsimp only
  set v_c : ℝ := criticalVelocity 3 (38 / 100)
  set u_u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 5]
  set u_b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  set u_c : EuclideanSpace ℝ (Fin 2) :=
    assistiveController (133 / 1000) 1 v_c 2 25 (u_u 0) (Real.pi / 6) 2 (Real.pi / 12)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hφ_abs : |Real.pi / 6| < Real.pi / 2 := by
    rw [abs_of_pos (by linarith : (0 : ℝ) < Real.pi / 6)]; linarith
  have hdiff_eq : |Real.pi / 6 - Real.pi / 12| = Real.pi / 12 := by
    rw [show Real.pi / 6 - Real.pi / 12 = Real.pi / 12 by ring, abs_of_pos (by linarith)]
  have hinr := curvatureRadiusRi_eq_div_add_inradius (R_v := 133 / 1000) (μ_r := 1)
    (θ := Real.pi / 6) (by norm_num) (div_pos Real.pi_pos (by norm_num)) (by linarith)
  have hgb := gaussBonnet_sphericalCap_eq_abs_angle_diff (by norm_num : (0 : ℝ) < 133 / 1000)
    (φ := Real.pi / 6) (ψ := Real.pi / 12) (by rw [hdiff_eq]; linarith)
  have hvc_lt : v_c < 2 := by dsimp [v_c]; rw [criticalVelocity_def]; norm_num
  have hδ_pos : 0 < rollingRate v_c 2 25 (u_u 0) 2 := by
    rw [rollingRate_def, arcLengthStep_of_gt hvc_lt]
    simp only [u_u, Matrix.cons_val_zero, one_mul]; positivity
  have hdarboux := (proposition_darboux_control_input (by norm_num : (133 / 1000 : ℝ) ≠ 0)
    (rollingRate v_c 2 25 (u_u 0) 2) (normalCurvatureInput (133 / 1000) 1 (Real.pi / 6))
    (geodesicCurvatureInput (133 / 1000) 1 (Real.pi / 6) (Real.pi / 12))
    (Real.pi / 12) u_c).mpr (assistiveController_def _ _ _ _ _ _ _ _ _)
  have hstab : ‖sharedControl 2 u_u u_c‖ ^ 2 < ‖u_b‖ ^ 2 := by
    have huu_sq : ‖u_u‖ ^ 2 = 26 / 25 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num [u_u]
    have hub_sq : ‖u_b‖ ^ 2 = 4 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num [u_b]
    have htan_le : Real.tan (projectionAngleZeta (133 / 1000) (Real.pi / 12) 0) ≤ 1 := by
      rw [projectionAngleZeta_eq_two_arctan_sqrt (by norm_num), sub_zero,
        abs_of_pos (by linarith : (0 : ℝ) < Real.pi / 12), Real.tan_two_mul, Real.tan_arctan]
      have hrad : Real.pi / 12 / Real.pi - (Real.pi / 12 / (2 * Real.pi)) ^ 2 = 47 / 576 := by
        field_simp [Real.pi_ne_zero]; norm_num
      rw [hrad, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 47 / 576), div_le_one (by norm_num)]
      have hsqrt_le : Real.sqrt (47 / 576) ≤ 1 / 3 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have htan_nonneg : 0 ≤ Real.tan (projectionAngleZeta (133 / 1000) (Real.pi / 12) 0) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two (projectionAngleZeta_nonneg (by norm_num) _ _)
        (projectionAngleZeta_lt_pi_div_two (by norm_num)
          (by rw [sub_zero, abs_of_pos (by linarith)]; linarith)).le
    have hδ_le : (rollingRate v_c 2 25 (u_u 0) 2) ^ 2 ≤ (1 / 25 : ℝ) ^ 2 := by
      have habs := abs_rollingRate_le (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 25)
        v_c (u_u 0) 2
      rw [show |u_u 0| = 1 by norm_num [u_u]] at habs
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have huc_bound : ‖u_c‖ ^ 2 ≤ (rollingRate v_c 2 25 (u_u 0) 2) ^ 2 *
        ((1 + (133 / 1000) * normalCurvatureInput (133 / 1000) 1 0) ^ 2 +
          (Real.tan (projectionAngleZeta (133 / 1000) (Real.pi / 12) 0) /
            curvatureRadiusRi (133 / 1000) 1 0) ^ 2) :=
      proposition_geometric_controller_norm_bound (by norm_num) (by norm_num) hφ_abs hdiff_eq.le
        (by linarith) v_c 2 25 (u_u 0) 2
    rw [normalCurvatureInput_zero (133 / 1000) 1 (by norm_num),
      curvatureRadiusRi_zero (by norm_num)] at huc_bound
    have hdiv_sq :
        (Real.tan (projectionAngleZeta (133 / 1000) (Real.pi / 12) 0) / ((133 / 1000) / 1)) ^ 2 ≤
          (1 / ((133 / 1000 : ℝ) / 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right htan_le (by norm_num)) 2
    have hsum : (1 + (133 / 1000 : ℝ) * (1 / (133 / 1000))) ^ 2 +
        (Real.tan (projectionAngleZeta (133 / 1000) (Real.pi / 12) 0) / ((133 / 1000) / 1)) ^ 2 ≤
        61 := by nlinarith
    have huc_sq_le : ‖u_c‖ ^ 2 ≤ 1 / 4 :=
      huc_bound.trans ((mul_le_mul hδ_le hsum (by positivity) (by norm_num)).trans (by norm_num))
    have huu_le : ‖u_u‖ ≤ 6 / 5 := by nlinarith [norm_nonneg u_u]
    have huc_le : ‖u_c‖ ≤ 1 / 2 := by nlinarith [norm_nonneg u_c]
    refine sharedControl_norm_sq_lt_of_quadratic_bound (by norm_num) ?_
    rw [huu_sq, hub_sq]; nlinarith [norm_nonneg u_u, norm_nonneg u_c]
  have hsafety : LinearVelocitySafety 2 u_u u_c 2 :=
    linearVelocitySafety_of_speed_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hφ_abs (by norm_num [u_u]) v_c (Real.pi / 12)
  exact ⟨det_wheelToBodyMatrix_ne_zero (by norm_num),
    ⟨hφ_abs, by rw [hdiff_eq]; linarith, by rw [hdiff_eq]; linarith⟩,
    ⟨hinr, hgb⟩, ⟨hvc_lt, hδ_pos⟩, hdarboux, hstab, hsafety⟩

end Papers.arxiv_2202_01969

end
