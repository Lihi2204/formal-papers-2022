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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2202_01969.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Spherical-Cap Projection Angle, Geodesic Curvature Input, and Cusp Regularity

This module establishes the closed-form properties, monotonicity, strict $\pi/2$ bounds,
piecewise $C^\infty$ regularity, and diagonal cusp non-differentiability of the spherical-cap
projection angle `projectionAngleZeta` ($\zeta$) and geodesic-curvature controller channel
`geodesicCurvatureInput` ($\alpha_s$).

## Main declarations

* `Papers.arxiv_2202_01969.sphericalCapRadicand_nonneg`,
  `Papers.arxiv_2202_01969.sphericalCapBaseDiam_div_two_radius`,
  `Papers.arxiv_2202_01969.projectionAngleZeta_strictMonoOn_abs_diff`,
  `Papers.arxiv_2202_01969.projectionAngleZeta_lt_pi_div_two`,
  `Papers.arxiv_2202_01969.projectionAngleZeta_lt_of_angle_diff_lt_pi_div_two`,
  `Papers.arxiv_2202_01969.geodesicCurvatureInput_le_of_angle_diff_le`,
  `Papers.arxiv_2202_01969.remark_two_angle_diff_increases_alpha`: closed-form identities,
  bounds, and monotonicity for `projectionAngleZeta` and `geodesicCurvatureInput`.
* `Papers.arxiv_2202_01969.continuous_projectionAngleZeta`,
  `Papers.arxiv_2202_01969.contDiffOn_projectionAngleZeta_Ioo_right`,
  `Papers.arxiv_2202_01969.contDiffOn_projectionAngleZeta_Ioo_left`,
  `Papers.arxiv_2202_01969.not_differentiableAt_projectionAngleZeta_diag`,
  `Papers.arxiv_2202_01969.not_differentiableAt_geodesicCurvatureInput_diag`: global continuity,
  piecewise $C^\infty$ regularity, and diagonal cusp non-differentiability.

## Source correspondence

* `Motion_Dar_Differential_Arxiv.tex` (`arXiv:2202.01969v1`), Section IV,
  ,
  , and Remark 2.

## Formalization Notes

* In  vs. , writing
  $\Delta\psi = u'_{\psi,u} - \psi(t) = S_c / R_v^2$ yields a negative signed difference when
  $u'_{\psi,u} < \psi(t)$, whereas  uses
  $S_c = R_v^2 |u'_{\psi,u} - \psi(t)|$ (`gaussBonnet_signed_diff_ne_capArea_div_sq`).
* Because $S_c$ depends on $|u'_{\psi,u} - \psi|$, the projection angle $\zeta(u'_{\psi,u}, \psi)$
  and geodesic input $\alpha_s(u'_{\psi,u}, \psi)$ have a square-root cusp along
  $u'_{\psi,u} = \psi$: both are continuous and $C^\infty$ for $0 < |u'_{\psi,u} - \psi| < 2\pi$,
  yet fail to be differentiable at $u'_{\psi,u} = \psi$
  (`not_differentiableAt_projectionAngleZeta_diag`,
  `not_differentiableAt_geodesicCurvatureInput_diag`).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_01969

open scoped ContDiff

/-! ### Projection Angle $\zeta$, Geodesic Curvature $\alpha_s$, and Bounds -/

private def normalizedCapRadicand (d : ℝ) : ℝ :=
  d / Real.pi - (d / (2 * Real.pi)) ^ 2

private theorem normalizedCapRadicand_eq (d : ℝ) :
    normalizedCapRadicand d = 1 - (1 - d / (2 * Real.pi)) ^ 2 := by
  unfold normalizedCapRadicand
  field_simp [Real.pi_ne_zero]
  ring

private theorem normalizedCapRadicand_nonneg {d : ℝ} (hd0 : 0 ≤ d) (hd4 : d ≤ 4 * Real.pi) :
    0 ≤ normalizedCapRadicand d := by
  have h : normalizedCapRadicand d = d * (4 * Real.pi - d) / (4 * Real.pi ^ 2) := by
    unfold normalizedCapRadicand
    field_simp [Real.pi_ne_zero]
    ring
  rw [h]
  have hsub : 0 ≤ 4 * Real.pi - d := sub_nonneg.mpr hd4
  positivity

private theorem normalizedCapRadicand_pos {d : ℝ} (hd0 : 0 < d) (hd4 : d < 4 * Real.pi) :
    0 < normalizedCapRadicand d := by
  have h : normalizedCapRadicand d = d * (4 * Real.pi - d) / (4 * Real.pi ^ 2) := by
    unfold normalizedCapRadicand
    field_simp [Real.pi_ne_zero]
    ring
  rw [h]
  have hsub : 0 < 4 * Real.pi - d := sub_pos.mpr hd4
  positivity

private theorem normalizedCapRadicand_le_one (d : ℝ) :
    normalizedCapRadicand d ≤ 1 := by
  rw [normalizedCapRadicand_eq]
  linarith [sq_nonneg (1 - d / (2 * Real.pi))]

private theorem normalizedCapRadicand_lt_one_of_lt_two_pi {d : ℝ} (hd : d < 2 * Real.pi) :
    normalizedCapRadicand d < 1 := by
  rw [normalizedCapRadicand_eq]
  have hpos : 0 < 1 - d / (2 * Real.pi) := by
    rw [sub_pos, div_lt_one (by positivity)]
    exact hd
  linarith [sq_pos_of_pos hpos]

private theorem normalizedCapRadicand_strictMonoOn :
    StrictMonoOn normalizedCapRadicand (Set.Icc 0 (2 * Real.pi)) := by
  intro d₁ hd₁ d₂ hd₂ hlt
  rw [normalizedCapRadicand_eq, normalizedCapRadicand_eq]
  have hnonneg : 0 ≤ 1 - d₂ / (2 * Real.pi) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hd₂.2
  have hsub_lt : 1 - d₂ / (2 * Real.pi) < 1 - d₁ / (2 * Real.pi) := by
    gcongr
  have hsq : (1 - d₂ / (2 * Real.pi)) ^ 2 < (1 - d₁ / (2 * Real.pi)) ^ 2 := by
    rw [sq_lt_sq, abs_of_nonneg hnonneg, abs_of_pos (hnonneg.trans_lt hsub_lt)]
    exact hsub_lt
  linarith

/-- Nonnegativity of the spherical-cap radicand $S_c / \pi - h_c^2$ for $0 \le R_v$ and
$|u'_{\psi,u} - \psi| \le 4\pi$. -/
theorem sphericalCapRadicand_nonneg {R_v φ ψ : ℝ} (hR : 0 ≤ R_v)
    (hdiff : |φ - ψ| ≤ 4 * Real.pi) :
    0 ≤ sphericalCapArea R_v φ ψ / Real.pi - sphericalCapHeight R_v φ ψ ^ 2 := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · simp [sphericalCapArea_def, sphericalCapHeight_def]
  · have hfac :
        sphericalCapArea R_v φ ψ / Real.pi - sphericalCapHeight R_v φ ψ ^ 2 =
          R_v ^ 2 * normalizedCapRadicand |φ - ψ| := by
      rw [sphericalCapHeight_def, sphericalCapArea_def]
      unfold normalizedCapRadicand
      field_simp [hR_pos.ne', Real.pi_ne_zero]
    rw [hfac]
    exact mul_nonneg (sq_nonneg R_v) (normalizedCapRadicand_nonneg (abs_nonneg _) hdiff)

/-- Normalized spherical-cap base diameter ratio $a_c / (2 R_v)$ for $R_v > 0$, independent of
the virtual wheel radius $R_v$. -/
theorem sphericalCapBaseDiam_div_two_radius {R_v : ℝ} (hR : 0 < R_v) (φ ψ : ℝ) :
    sphericalCapBaseDiam R_v φ ψ / (2 * R_v) =
      Real.sqrt (|φ - ψ| / Real.pi - (|φ - ψ| / (2 * Real.pi)) ^ 2) := by
  have hfac :
      sphericalCapArea R_v φ ψ / Real.pi - sphericalCapHeight R_v φ ψ ^ 2 =
        (|φ - ψ| / Real.pi - (|φ - ψ| / (2 * Real.pi)) ^ 2) * R_v ^ 2 := by
    rw [sphericalCapHeight_def, sphericalCapArea_def]
    field_simp [hR.ne', Real.pi_ne_zero]
  rw [sphericalCapBaseDiam_def, hfac, Real.sqrt_mul' _ (sq_nonneg R_v), Real.sqrt_sq hR.le]
  field_simp [hR.ne']

/-- Closed-form expression for `projectionAngleZeta R_v φ ψ` when $R_v > 0$. -/
theorem projectionAngleZeta_eq_two_arctan_sqrt {R_v : ℝ} (hR : 0 < R_v) (φ ψ : ℝ) :
    projectionAngleZeta R_v φ ψ =
      2 * Real.arctan (Real.sqrt (|φ - ψ| / Real.pi - (|φ - ψ| / (2 * Real.pi)) ^ 2)) := by
  rw [projectionAngleZeta_def, sphericalCapBaseDiam_div_two_radius hR]

/-- Scale invariance of `projectionAngleZeta R_v φ ψ` with respect to $R_v > 0$. -/
theorem projectionAngleZeta_radius_indep {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (φ ψ : ℝ) :
    projectionAngleZeta R₁ φ ψ = projectionAngleZeta R₂ φ ψ := by
  rw [projectionAngleZeta_eq_two_arctan_sqrt hR₁, projectionAngleZeta_eq_two_arctan_sqrt hR₂]

/-- Along the diagonal $u'_{\psi,u} = \psi$, the projection angle $\zeta$ vanishes. -/
@[simp]
theorem projectionAngleZeta_diag (R_v ψ : ℝ) :
    projectionAngleZeta R_v ψ ψ = 0 := by
  simp [projectionAngleZeta_def, sphericalCapBaseDiam_def, sphericalCapHeight_def,
    sphericalCapArea_def]

/-- Along the diagonal $u'_{\psi,u} = \psi$, the geodesic-curvature input $\alpha_s$ vanishes. -/
@[simp]
theorem geodesicCurvatureInput_diag (R_v μ_r ψ : ℝ) :
    geodesicCurvatureInput R_v μ_r ψ ψ = 0 := by
  simp [geodesicCurvatureInput_def]

/-- Nonnegativity of `projectionAngleZeta R_v φ ψ` for $R_v > 0$. -/
theorem projectionAngleZeta_nonneg {R_v : ℝ} (hR : 0 < R_v) (φ ψ : ℝ) :
    0 ≤ projectionAngleZeta R_v φ ψ := by
  rw [projectionAngleZeta_eq_two_arctan_sqrt hR]
  have h : 0 ≤ Real.arctan (Real.sqrt (|φ - ψ| / Real.pi - (|φ - ψ| / (2 * Real.pi)) ^ 2)) :=
    Real.arctan_nonneg.mpr (Real.sqrt_nonneg _)
  linarith

/-- Strict monotonicity of `projectionAngleZeta R_v φ ψ` with respect to $|u'_{\psi,u} - \psi|$
on $[0, 2\pi]$ for $R_v > 0$. -/
theorem projectionAngleZeta_strictMonoOn_abs_diff {R_v : ℝ} (hR : 0 < R_v) {φ₁ ψ₁ φ₂ ψ₂ : ℝ}
    (hlt : |φ₁ - ψ₁| < |φ₂ - ψ₂|) (hle : |φ₂ - ψ₂| ≤ 2 * Real.pi) :
    projectionAngleZeta R_v φ₁ ψ₁ < projectionAngleZeta R_v φ₂ ψ₂ := by
  rw [projectionAngleZeta_eq_two_arctan_sqrt hR, projectionAngleZeta_eq_two_arctan_sqrt hR]
  have hd₁ : |φ₁ - ψ₁| ∈ Set.Icc 0 (2 * Real.pi) := ⟨abs_nonneg _, hlt.le.trans hle⟩
  have hd₂ : |φ₂ - ψ₂| ∈ Set.Icc 0 (2 * Real.pi) := ⟨abs_nonneg _, hle⟩
  have hq_nonneg : 0 ≤ normalizedCapRadicand |φ₁ - ψ₁| :=
    normalizedCapRadicand_nonneg hd₁.1 (hd₁.2.trans (by linarith [Real.pi_pos]))
  have hq_lt : normalizedCapRadicand |φ₁ - ψ₁| < normalizedCapRadicand |φ₂ - ψ₂| :=
    normalizedCapRadicand_strictMonoOn hd₁ hd₂ hlt
  have hsqrt : Real.sqrt (normalizedCapRadicand |φ₁ - ψ₁|) <
      Real.sqrt (normalizedCapRadicand |φ₂ - ψ₂|) :=
    Real.sqrt_lt_sqrt hq_nonneg hq_lt
  have hatan := Real.arctan_lt_arctan_iff.mpr hsqrt
  change 2 * Real.arctan (Real.sqrt (normalizedCapRadicand |φ₁ - ψ₁|)) <
    2 * Real.arctan (Real.sqrt (normalizedCapRadicand |φ₂ - ψ₂|))
  linarith

/-- When $R_v > 0$ and $|u'_{\psi,u} - \psi| < 2\pi$, the projection angle satisfies
$\zeta < \pi / 2$. -/
theorem projectionAngleZeta_lt_pi_div_two {R_v : ℝ} (hR : 0 < R_v) {φ ψ : ℝ}
    (hdiff : |φ - ψ| < 2 * Real.pi) :
    projectionAngleZeta R_v φ ψ < Real.pi / 2 := by
  rw [projectionAngleZeta_eq_two_arctan_sqrt hR]
  have hq_nonneg : 0 ≤ normalizedCapRadicand |φ - ψ| :=
    normalizedCapRadicand_nonneg (abs_nonneg _) (by linarith [Real.pi_pos])
  have hq_lt : normalizedCapRadicand |φ - ψ| < 1 :=
    normalizedCapRadicand_lt_one_of_lt_two_pi hdiff
  have hsqrt : Real.sqrt (normalizedCapRadicand |φ - ψ|) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hq_nonneg hq_lt
  have hatan : Real.arctan (Real.sqrt (normalizedCapRadicand |φ - ψ|)) < Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_lt_arctan_iff.mpr hsqrt
  change 2 * Real.arctan (Real.sqrt (normalizedCapRadicand |φ - ψ|)) < Real.pi / 2
  linarith

/-- Explicit bound $\zeta(u'_{\psi,u}, \psi) < 2 \arctan(\sqrt{7}/4) < \pi / 2$ when
$|u'_{\psi,u} - \psi| < \pi / 2$ and $R_v > 0$. -/
theorem projectionAngleZeta_lt_of_angle_diff_lt_pi_div_two {R_v : ℝ} (hR : 0 < R_v) {φ ψ : ℝ}
    (hdiff : |φ - ψ| < Real.pi / 2) :
    projectionAngleZeta R_v φ ψ < 2 * Real.arctan (Real.sqrt 7 / 4) ∧
      2 * Real.arctan (Real.sqrt 7 / 4) < Real.pi / 2 := by
  have hval : projectionAngleZeta R_v (Real.pi / 2) 0 = 2 * Real.arctan (Real.sqrt 7 / 4) := by
    rw [projectionAngleZeta_eq_two_arctan_sqrt hR]
    congr 2
    have hpi : |Real.pi / 2 - 0| = Real.pi / 2 := by
      rw [sub_zero, abs_of_pos (half_pos Real.pi_pos)]
    rw [hpi]
    have hrad : Real.pi / 2 / Real.pi - (Real.pi / 2 / (2 * Real.pi)) ^ 2 = 7 / 16 := by
      field_simp [Real.pi_ne_zero]
      norm_num
    rw [hrad, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 7), show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  have hlt1 : projectionAngleZeta R_v φ ψ < 2 * Real.arctan (Real.sqrt 7 / 4) := by
    rw [← hval]
    refine projectionAngleZeta_strictMonoOn_abs_diff hR ?_ ?_
    · rw [sub_zero, abs_of_pos (half_pos Real.pi_pos)]
      exact hdiff
    · rw [sub_zero, abs_of_pos (half_pos Real.pi_pos)]
      linarith [Real.pi_pos]
  have hlt2 : 2 * Real.arctan (Real.sqrt 7 / 4) < Real.pi / 2 := by
    have hs : Real.sqrt 7 / 4 < 1 := by
      rw [div_lt_one (by norm_num : (0 : ℝ) < 4)]
      calc
        Real.sqrt 7 < Real.sqrt 16 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    have hatan : Real.arctan (Real.sqrt 7 / 4) < Real.pi / 4 := by
      rw [← Real.arctan_one]
      exact Real.arctan_lt_arctan_iff.mpr hs
    linarith
  exact ⟨hlt1, hlt2⟩

/-- Nonnegativity and upper bound for `geodesicCurvatureInput R_v μ_r φ ψ` whenever
$|u'_{\psi,u} - \psi| \le \Delta_{\max} < 2\pi$, $R_v > 0$, and $R_i(u'_{\psi,u}) > 0$. -/
theorem geodesicCurvatureInput_le_of_angle_diff_le {R_v μ_r φ ψ Δ_max : ℝ} (hR : 0 < R_v)
    (hRi : 0 < curvatureRadiusRi R_v μ_r φ) (hdiff : |φ - ψ| ≤ Δ_max)
    (hΔ : Δ_max < 2 * Real.pi) :
    0 ≤ geodesicCurvatureInput R_v μ_r φ ψ ∧
      geodesicCurvatureInput R_v μ_r φ ψ ≤
        Real.tan (projectionAngleZeta R_v Δ_max 0) / curvatureRadiusRi R_v μ_r φ := by
  have hΔ_nonneg : 0 ≤ Δ_max := (abs_nonneg _).trans hdiff
  have hζ_nonneg : 0 ≤ projectionAngleZeta R_v φ ψ := projectionAngleZeta_nonneg hR φ ψ
  have hζ_max_lt : projectionAngleZeta R_v Δ_max 0 < Real.pi / 2 := by
    refine projectionAngleZeta_lt_pi_div_two hR ?_
    rw [sub_zero, abs_of_nonneg hΔ_nonneg]
    exact hΔ
  have hζ_le : projectionAngleZeta R_v φ ψ ≤ projectionAngleZeta R_v Δ_max 0 := by
    rcases eq_or_lt_of_le hdiff with heq | hlt
    · rw [projectionAngleZeta_eq_two_arctan_sqrt hR, projectionAngleZeta_eq_two_arctan_sqrt hR,
        sub_zero, abs_of_nonneg hΔ_nonneg, heq]
    · exact (projectionAngleZeta_strictMonoOn_abs_diff hR
        (by rwa [sub_zero, abs_of_nonneg hΔ_nonneg])
        (by rw [sub_zero, abs_of_nonneg hΔ_nonneg]; exact hΔ.le)).le
  have htan_nonneg : 0 ≤ Real.tan (projectionAngleZeta R_v φ ψ) :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two hζ_nonneg (hζ_le.trans hζ_max_lt.le)
  have htan_le :
      Real.tan (projectionAngleZeta R_v φ ψ) ≤ Real.tan (projectionAngleZeta R_v Δ_max 0) :=
    Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [Real.pi_pos], hζ_le.trans_lt hζ_max_lt⟩
      ⟨by linarith [Real.pi_pos, projectionAngleZeta_nonneg hR Δ_max 0], hζ_max_lt⟩
      hζ_le
  simp only [geodesicCurvatureInput_def]
  exact ⟨div_nonneg htan_nonneg hRi.le, div_le_div_of_nonneg_right htan_le hRi.le⟩

/-- For a fixed steering angle $u'_{\psi,u}$ with $R_v > 0$ and $R_i(u'_{\psi,u}) > 0$, larger
angular separation $|u'_{\psi,u} - \psi| < 2\pi$ strictly increases the geodesic-curvature input
$\alpha_s(u'_{\psi,u}, \psi)$. -/
theorem remark_two_angle_diff_increases_alpha {R_v μ_r φ ψ₁ ψ₂ : ℝ} (hR : 0 < R_v)
    (hRi : 0 < curvatureRadiusRi R_v μ_r φ) (hlt : |φ - ψ₁| < |φ - ψ₂|)
    (hle : |φ - ψ₂| < 2 * Real.pi) :
    geodesicCurvatureInput R_v μ_r φ ψ₁ < geodesicCurvatureInput R_v μ_r φ ψ₂ := by
  have hζ_lt : projectionAngleZeta R_v φ ψ₁ < projectionAngleZeta R_v φ ψ₂ :=
    projectionAngleZeta_strictMonoOn_abs_diff hR hlt hle.le
  have hζ₂_lt : projectionAngleZeta R_v φ ψ₂ < Real.pi / 2 :=
    projectionAngleZeta_lt_pi_div_two hR hle
  have hmem₁ : projectionAngleZeta R_v φ ψ₁ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, projectionAngleZeta_nonneg hR φ ψ₁], hζ_lt.trans hζ₂_lt⟩
  have hmem₂ : projectionAngleZeta R_v φ ψ₂ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, projectionAngleZeta_nonneg hR φ ψ₂], hζ₂_lt⟩
  simp only [geodesicCurvatureInput_def]
  exact div_lt_div_of_pos_right (Real.strictMonoOn_tan hmem₁ hmem₂ hζ_lt) hRi

/-- Sign discrepancy between the signed Gauss–Bonnet display $\Delta\psi = u'_{\psi,u} - \psi$ and
the positive cap-area ratio $S_c / R_v^2 = |u'_{\psi,u} - \psi|$ whenever $u'_{\psi,u} < \psi$ and
$R_v > 0$. -/
theorem gaussBonnet_signed_diff_ne_capArea_div_sq {R_v φ ψ : ℝ} (hR : 0 < R_v)
    (hlt : φ < ψ) :
    φ - ψ ≠ sphericalCapArea R_v φ ψ / R_v ^ 2 := by
  have hpos : 0 < sphericalCapArea R_v φ ψ / R_v ^ 2 := by
    rw [sphericalCapArea_def]
    have habs : 0 < |φ - ψ| := abs_pos.mpr (sub_ne_zero.mpr hlt.ne)
    positivity
  linarith

/-! ### Continuity, Piecewise $C^\infty$ Regularity, and Diagonal Cusp Counterexample -/

/-- Global joint continuity of `(φ, ψ) ↦ projectionAngleZeta R_v φ ψ` for $R_v > 0$. -/
theorem continuous_projectionAngleZeta {R_v : ℝ} (hR : 0 < R_v) :
    Continuous (fun p : ℝ × ℝ ↦ projectionAngleZeta R_v p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ projectionAngleZeta R_v p.1 p.2) = fun p : ℝ × ℝ ↦
      2 * Real.arctan
        (Real.sqrt (|p.1 - p.2| / Real.pi - (|p.1 - p.2| / (2 * Real.pi)) ^ 2)) := by
    funext p
    exact projectionAngleZeta_eq_two_arctan_sqrt hR p.1 p.2
  rw [hfun]
  have habs : Continuous (fun p : ℝ × ℝ ↦ |p.1 - p.2|) :=
    (continuous_fst.sub continuous_snd).abs
  have hrad : Continuous (fun p : ℝ × ℝ ↦
      |p.1 - p.2| / Real.pi - (|p.1 - p.2| / (2 * Real.pi)) ^ 2) :=
    (habs.div_const _).sub ((habs.div_const _).pow 2)
  exact continuous_const.mul (Real.continuous_arctan.comp hrad.sqrt)

/-- Smoothness ($C^\infty$) of `φ ↦ projectionAngleZeta R_v φ ψ` on the right open interval
$(\psi, \psi + 2\pi)$ for $R_v > 0$. -/
theorem contDiffOn_projectionAngleZeta_Ioo_right {R_v : ℝ} (hR : 0 < R_v) (ψ : ℝ) :
    ContDiffOn ℝ ⊤ (fun φ ↦ projectionAngleZeta R_v φ ψ) (Set.Ioo ψ (ψ + 2 * Real.pi)) := by
  let g : ℝ → ℝ := fun φ ↦
    (φ - ψ) / Real.pi - ((φ - ψ) / (2 * Real.pi)) ^ 2
  have hg_cd : ContDiff ℝ ⊤ g :=
    ((contDiff_id.sub contDiff_const).div_const _).sub
      (((contDiff_id.sub contDiff_const).div_const _).pow 2)
  have hg_ne : ∀ φ ∈ Set.Ioo ψ (ψ + 2 * Real.pi), g φ ≠ 0 := by
    intro φ hφ
    have hpos : 0 < normalizedCapRadicand (φ - ψ) :=
      normalizedCapRadicand_pos (sub_pos.mpr hφ.1) (by linarith [hφ.2, Real.pi_pos])
    exact hpos.ne'
  have hcd : ContDiffOn ℝ ⊤
      (fun φ ↦ 2 * Real.arctan (Real.sqrt (g φ))) (Set.Ioo ψ (ψ + 2 * Real.pi)) :=
    contDiffOn_const.mul (Real.contDiff_arctan.comp_contDiffOn (hg_cd.contDiffOn.sqrt hg_ne))
  refine hcd.congr fun φ hφ ↦ ?_
  rw [projectionAngleZeta_eq_two_arctan_sqrt hR, abs_of_pos (sub_pos.mpr hφ.1)]

/-- Smoothness ($C^\infty$) of `φ ↦ projectionAngleZeta R_v φ ψ` on the left open interval
$(\psi - 2\pi, \psi)$ for $R_v > 0$. -/
theorem contDiffOn_projectionAngleZeta_Ioo_left {R_v : ℝ} (hR : 0 < R_v) (ψ : ℝ) :
    ContDiffOn ℝ ⊤ (fun φ ↦ projectionAngleZeta R_v φ ψ) (Set.Ioo (ψ - 2 * Real.pi) ψ) := by
  let g : ℝ → ℝ := fun φ ↦
    (ψ - φ) / Real.pi - ((ψ - φ) / (2 * Real.pi)) ^ 2
  have hg_cd : ContDiff ℝ ⊤ g :=
    ((contDiff_const.sub contDiff_id).div_const _).sub
      (((contDiff_const.sub contDiff_id).div_const _).pow 2)
  have hg_ne : ∀ φ ∈ Set.Ioo (ψ - 2 * Real.pi) ψ, g φ ≠ 0 := by
    intro φ hφ
    have hpos : 0 < normalizedCapRadicand (ψ - φ) :=
      normalizedCapRadicand_pos (sub_pos.mpr hφ.2) (by linarith [hφ.1, Real.pi_pos])
    exact hpos.ne'
  have hcd : ContDiffOn ℝ ⊤
      (fun φ ↦ 2 * Real.arctan (Real.sqrt (g φ))) (Set.Ioo (ψ - 2 * Real.pi) ψ) :=
    contDiffOn_const.mul (Real.contDiff_arctan.comp_contDiffOn (hg_cd.contDiffOn.sqrt hg_ne))
  refine hcd.congr fun φ hφ ↦ ?_
  rw [projectionAngleZeta_eq_two_arctan_sqrt hR, abs_of_neg (sub_neg.mpr hφ.2), neg_sub]

/-- Smoothness ($C^\infty$) of `φ ↦ Real.tan (projectionAngleZeta R_v φ ψ)` on the right open
interval $(\psi, \psi + 2\pi)$ for $R_v > 0$. -/
theorem contDiffOn_tan_projectionAngleZeta_Ioo_right {R_v : ℝ} (hR : 0 < R_v) (ψ : ℝ) :
    ContDiffOn ℝ ⊤ (fun φ ↦ Real.tan (projectionAngleZeta R_v φ ψ))
      (Set.Ioo ψ (ψ + 2 * Real.pi)) := by
  have hcd := contDiffOn_projectionAngleZeta_Ioo_right hR ψ
  have hcos : ∀ φ ∈ Set.Ioo ψ (ψ + 2 * Real.pi),
      Real.cos (projectionAngleZeta R_v φ ψ) ≠ 0 := by
    intro φ hφ
    have hlt : projectionAngleZeta R_v φ ψ < Real.pi / 2 := by
      refine projectionAngleZeta_lt_pi_div_two hR ?_
      rw [abs_of_pos (sub_pos.mpr hφ.1)]
      linarith [hφ.2]
    exact (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, projectionAngleZeta_nonneg hR φ ψ], hlt⟩).ne'
  refine ((Real.contDiff_sin.comp_contDiffOn hcd).div
    (Real.contDiff_cos.comp_contDiffOn hcd) hcos).congr fun φ _ ↦ ?_
  simp only [Pi.div_apply, Function.comp_apply, Real.tan_eq_sin_div_cos]

/-- Smoothness ($C^\infty$) of `φ ↦ Real.tan (projectionAngleZeta R_v φ ψ)` on the left open
interval $(\psi - 2\pi, \psi)$ for $R_v > 0$. -/
theorem contDiffOn_tan_projectionAngleZeta_Ioo_left {R_v : ℝ} (hR : 0 < R_v) (ψ : ℝ) :
    ContDiffOn ℝ ⊤ (fun φ ↦ Real.tan (projectionAngleZeta R_v φ ψ))
      (Set.Ioo (ψ - 2 * Real.pi) ψ) := by
  have hcd := contDiffOn_projectionAngleZeta_Ioo_left hR ψ
  have hcos : ∀ φ ∈ Set.Ioo (ψ - 2 * Real.pi) ψ,
      Real.cos (projectionAngleZeta R_v φ ψ) ≠ 0 := by
    intro φ hφ
    have hlt : projectionAngleZeta R_v φ ψ < Real.pi / 2 := by
      refine projectionAngleZeta_lt_pi_div_two hR ?_
      rw [abs_of_neg (sub_neg.mpr hφ.2)]
      linarith [hφ.1]
    exact (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, projectionAngleZeta_nonneg hR φ ψ], hlt⟩).ne'
  refine ((Real.contDiff_sin.comp_contDiffOn hcd).div
    (Real.contDiff_cos.comp_contDiffOn hcd) hcos).congr fun φ _ ↦ ?_
  simp only [Pi.div_apply, Function.comp_apply, Real.tan_eq_sin_div_cos]

/-- **Diagonal cusp counterexample**: for any $R_v > 0$ and $\psi \in \mathbb{R}$,
`φ ↦ projectionAngleZeta R_v φ ψ` is not differentiable at $\varphi = \psi$. -/
theorem not_differentiableAt_projectionAngleZeta_diag {R_v : ℝ} (hR : 0 < R_v) (ψ : ℝ) :
    ¬ DifferentiableAt ℝ (fun φ ↦ projectionAngleZeta R_v φ ψ) ψ := by
  intro hf
  let f : ℝ → ℝ := fun φ ↦ projectionAngleZeta R_v φ ψ
  let g : ℝ → ℝ := fun φ ↦ Real.tan (f φ / 2)
  have hf0 : f ψ = 0 := projectionAngleZeta_diag R_v ψ
  have hcos0 : Real.cos (f ψ / 2) ≠ 0 := by simp [hf0]
  have htan0 : DifferentiableAt ℝ Real.tan (f ψ / 2) :=
    (Real.hasDerivAt_tan hcos0).differentiableAt
  have hf2 : DifferentiableAt ℝ (fun φ ↦ f φ / 2) ψ := hf.div_const 2
  have hg_diff : DifferentiableAt ℝ g ψ := DifferentiableAt.comp (g := Real.tan) ψ htan0 hf2
  have hg0 : g ψ = 0 := by simp [g, hf0]
  have hg2_deriv : HasDerivAt (fun φ ↦ g φ ^ 2) 0 ψ := by
    simpa [hg0] using hg_diff.hasDerivAt.fun_pow 2
  have hg2_within_zero : HasDerivWithinAt (fun φ ↦ g φ ^ 2) 0 (Set.Ioi ψ) ψ :=
    hg2_deriv.hasDerivWithinAt
  let P : ℝ → ℝ := fun φ ↦ (φ - ψ) / Real.pi - ((φ - ψ) / (2 * Real.pi)) ^ 2
  have hP_deriv : HasDerivAt P (1 / Real.pi) ψ := by
    have hsub : HasDerivAt (fun φ ↦ φ - ψ) 1 ψ := (hasDerivAt_id ψ).sub_const ψ
    have hlin : HasDerivAt (fun φ ↦ (φ - ψ) / Real.pi) (1 / Real.pi) ψ := hsub.div_const _
    have hquad : HasDerivAt (fun φ ↦ ((φ - ψ) / (2 * Real.pi)) ^ 2) 0 ψ := by
      simpa using ((hsub.div_const (2 * Real.pi)).fun_pow 2)
    simpa [P] using hlin.fun_sub hquad
  have hev : (fun φ ↦ g φ ^ 2) =ᶠ[nhdsWithin ψ (Set.Ioi ψ)] P := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : ψ < ψ + 2 * Real.pi)] with φ hφ
    have hpos : 0 < φ - ψ := sub_pos.mpr hφ.1
    have hlt2 : φ - ψ < 2 * Real.pi := by linarith [hφ.2]
    have hq_nonneg : 0 ≤ normalizedCapRadicand (φ - ψ) :=
      normalizedCapRadicand_nonneg hpos.le (by linarith [Real.pi_pos])
    have hfφ : f φ / 2 = Real.arctan (Real.sqrt (normalizedCapRadicand (φ - ψ))) := by
      dsimp [f]
      rw [projectionAngleZeta_eq_two_arctan_sqrt hR, abs_of_pos hpos]
      change (2 * Real.arctan (Real.sqrt (normalizedCapRadicand (φ - ψ)))) / 2 = _
      ring
    dsimp [g, P]
    rw [hfφ, Real.tan_arctan, Real.sq_sqrt hq_nonneg]
    rfl
  have hg2_within_pi : HasDerivWithinAt (fun φ ↦ g φ ^ 2) (1 / Real.pi) (Set.Ioi ψ) ψ :=
    hP_deriv.hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [g, P, hf0])
  have heq := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
    ((uniqueDiffWithinAt_Ioi ψ).eq hg2_within_pi hg2_within_zero)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul] at heq
  exact one_div_ne_zero Real.pi_ne_zero heq

private theorem continuousAt_curvatureRadiusRi {R_v μ_r ψ : ℝ} (hR : 0 < R_v)
    (hψ : |ψ| < Real.pi / 2) :
    ContinuousAt (fun φ ↦ curvatureRadiusRi R_v μ_r φ) ψ := by
  have hcos : Real.cos |ψ| ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg ψ, Real.pi_pos], hψ⟩).ne'
  have habs : Continuous (fun φ : ℝ ↦ |φ|) := continuous_abs
  have hcos_cont : ContinuousAt (fun φ : ℝ ↦ Real.cos |φ|) ψ :=
    (Real.continuous_cos.comp habs).continuousAt
  have hsin_cont : ContinuousAt (fun φ : ℝ ↦ Real.sin |φ|) ψ :=
    (Real.continuous_sin.comp habs).continuousAt
  have htan_cont : ContinuousAt (fun φ : ℝ ↦ Real.tan |φ|) ψ := by
    have heq : (fun φ : ℝ ↦ Real.tan |φ|) = fun φ ↦ Real.sin |φ| / Real.cos |φ| := by
      funext φ; exact Real.tan_eq_sin_div_cos _
    rw [heq]
    exact hsin_cont.div hcos_cont hcos
  have hr_cont : ContinuousAt (fun φ : ℝ ↦ R_v / Real.cos |φ|) ψ :=
    continuousAt_const.div hcos_cont hcos
  have hl_cont : ContinuousAt (fun φ : ℝ ↦ 2 * R_v * Real.tan |φ|) ψ :=
    continuousAt_const.mul htan_cont
  have hs_cont : ContinuousAt (fun φ ↦ incircleSemiperimeter R_v φ) ψ := by
    have heq : (fun φ : ℝ ↦ incircleSemiperimeter R_v φ) = fun φ ↦
        (2 * (R_v / Real.cos |φ|) + 2 * R_v * Real.tan |φ|) / 2 := by
      funext φ; exact incircleSemiperimeter_def R_v φ
    rw [heq]
    exact ((continuousAt_const.mul hr_cont).add hl_cont).div_const 2
  have heqR : (fun φ ↦ curvatureRadiusRi R_v μ_r φ) = fun φ ↦
      R_v / μ_r +
        Real.sqrt ((incircleSemiperimeter R_v φ - R_v / Real.cos |φ|) ^ 2 *
          (incircleSemiperimeter R_v φ - 2 * R_v * Real.tan |φ|) /
          incircleSemiperimeter R_v φ) := by
    funext φ; exact curvatureRadiusRi_def R_v μ_r φ
  rw [heqR]
  refine continuousAt_const.add
    ((((hs_cont.sub hr_cont).pow 2).mul (hs_cont.sub hl_cont)).div hs_cont ?_).sqrt
  have hpos : 0 < incircleSemiperimeter R_v ψ := by
    rw [incircleSemiperimeter_def]
    have hcos_pos : 0 < Real.cos |ψ| :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg ψ, Real.pi_pos], hψ⟩
    have htan_nonneg : 0 ≤ Real.tan |ψ| :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two (abs_nonneg _) hψ.le
    positivity
  exact hpos.ne'

/-- **Geodesic-curvature input cusp counterexample**: for $R_v > 0$, $\mu_r > 0$, and
$|\psi| < \pi / 2$, `φ ↦ geodesicCurvatureInput R_v μ_r φ ψ` is not differentiable at
$\varphi = \psi$. -/
theorem not_differentiableAt_geodesicCurvatureInput_diag {R_v μ_r ψ : ℝ} (hR : 0 < R_v)
    (hμ : 0 < μ_r) (hψ : |ψ| < Real.pi / 2) :
    ¬ DifferentiableAt ℝ (fun φ ↦ geodesicCurvatureInput R_v μ_r φ ψ) ψ := by
  intro hα
  let f : ℝ → ℝ := fun φ ↦ projectionAngleZeta R_v φ ψ
  let α : ℝ → ℝ := fun φ ↦ geodesicCurvatureInput R_v μ_r φ ψ
  let Ri : ℝ → ℝ := fun φ ↦ curvatureRadiusRi R_v μ_r φ
  have hRi_pos : 0 < Ri ψ := by
    dsimp [Ri]
    rw [curvatureRadiusRi_def]
    linarith [div_pos hR hμ, Real.sqrt_nonneg
      ((incircleSemiperimeter R_v ψ - R_v / Real.cos |ψ|) ^ 2 *
        (incircleSemiperimeter R_v ψ - 2 * R_v * Real.tan |ψ|) /
        incircleSemiperimeter R_v ψ)]
  have hRi_cont : ContinuousAt Ri ψ := continuousAt_curvatureRadiusRi hR hψ
  have hα0 : α ψ = 0 := geodesicCurvatureInput_diag R_v μ_r ψ
  have hprod_deriv : HasDerivAt (fun φ ↦ α φ * Ri φ) (deriv α ψ * Ri ψ) ψ := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope : (fun t : ℝ ↦ t⁻¹ • (α (ψ + t) * Ri (ψ + t) - α ψ * Ri ψ)) =
        fun t : ℝ ↦ (t⁻¹ • (α (ψ + t) - α ψ)) * Ri (ψ + t) := by
      funext t; simp [hα0, smul_eq_mul]; ring
    rw [hslope]
    have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hα.hasDerivAt
    have hshift : ContinuousAt (fun t : ℝ ↦ ψ + t) 0 :=
      continuousAt_const.fun_add continuousAt_id
    have hRi_shift : ContinuousAt (fun t : ℝ ↦ Ri (ψ + t)) 0 := by
      have hRi_add : ContinuousAt Ri (ψ + 0) := by simpa using hRi_cont
      exact hRi_add.comp (x := 0) hshift
    have h2 : Filter.Tendsto (fun t : ℝ ↦ Ri (ψ + t)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (Ri ψ)) := by
      simpa using hRi_shift.tendsto.mono_left nhdsWithin_le_nhds
    exact h1.mul h2
  have hev_prod : (fun φ ↦ α φ * Ri φ) =ᶠ[nhds ψ] fun φ ↦ Real.tan (f φ) := by
    filter_upwards [hRi_cont.eventually_ne hRi_pos.ne'] with φ hne
    dsimp [α, Ri, f]
    rw [geodesicCurvatureInput_def, div_mul_cancel₀ _ hne]
  have htan_diff : DifferentiableAt ℝ (fun φ ↦ Real.tan (f φ)) ψ :=
    (hprod_deriv.congr_of_eventuallyEq hev_prod.symm).differentiableAt
  have hf_cont : ContinuousAt f ψ :=
    ((continuous_projectionAngleZeta hR).comp
      (continuous_id.prodMk continuous_const)).continuousAt
  have hev_f : (fun φ ↦ Real.arctan (Real.tan (f φ))) =ᶠ[nhds ψ] f := by
    have hlt : f ψ < Real.pi / 2 := by
      dsimp [f]; rw [projectionAngleZeta_diag]; exact half_pos Real.pi_pos
    filter_upwards [hf_cont.eventually_lt continuousAt_const hlt] with φ hφ_lt
    exact Real.arctan_tan
      (by linarith [Real.pi_pos, projectionAngleZeta_nonneg hR φ ψ]) hφ_lt
  have hatan_diff : DifferentiableAt ℝ (fun φ ↦ Real.arctan (Real.tan (f φ))) ψ :=
    DifferentiableAt.comp (g := Real.arctan) ψ
      (Real.differentiableAt_arctan (Real.tan (f ψ))) htan_diff
  have hf_diff : DifferentiableAt ℝ f ψ := hatan_diff.congr_of_eventuallyEq hev_f.symm
  exact not_differentiableAt_projectionAngleZeta_diag hR ψ hf_diff

end Papers.arxiv_2202_01969

end
