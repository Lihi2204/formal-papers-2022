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
public import Papers.arxiv_2202_01969.Defs
public import Papers.arxiv_2202_01969.TangentTriangle

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Curvature Radius Monotonicity, Regularity, and Incircle Counterexamples

Building on the closed-form trigonometric representation in `TangentTriangle`, this module proves
even symmetry, strict monotonicity, sharp bounds, velocity-reduction monotonicity, piecewise
$C^\infty$ regularity, and non-differentiability / asymmetry counterexamples for
`curvatureRadiusRi`, `literalRadiusRi`, and `normalCurvatureInput`.

## Main declarations

* `Papers.arxiv_2202_01969.curvatureRadiusRi_strictMono_abs`,
  `Papers.arxiv_2202_01969.normalCurvatureInput_strictAnti_abs`,
  `Papers.arxiv_2202_01969.curvatureRadiusRi_mem_Icc_of_abs_le`,
  `Papers.arxiv_2202_01969.normalCurvatureInput_mem_Icc_of_abs_le`: monotonicity in
  $|u'_{\psi,u}|$ and sharp compact-interval bounds for $R_i$ and $\gamma_s$.
* `Papers.arxiv_2202_01969.remark_one_steering_reduces_velocity`,
  `Papers.arxiv_2202_01969.remark_one_sharedControl_reduces_velocity`: decrease of forward
  commanded velocity under larger steering angle magnitude.
* `Papers.arxiv_2202_01969.continuousOn_curvatureRadiusRi`,
  `Papers.arxiv_2202_01969.contDiffOn_curvatureRadiusRi_Ioo_pos`,
  `Papers.arxiv_2202_01969.contDiffOn_curvatureRadiusRi_Ioo_neg`,
  `Papers.arxiv_2202_01969.not_differentiableAt_curvatureRadiusRi_zero`,
  `Papers.arxiv_2202_01969.literalRadiusRi_unbounded_left`,
  `Papers.arxiv_2202_01969.normalCurvatureInput_sq_zero_gt_pi_div_six`: continuity on
  $(-\pi/2, \pi/2)$, smoothness away from $0$, non-differentiability at $0$, and counterexamples
  for the unsigned literal expression and inverted $\gamma_s^2$ bound.

## Source correspondence

* `Motion_Dar_Differential_Arxiv.tex` (`arXiv:2202.01969v1`), Section IV,
  , ,
  , , and Remark 1.

## Formalization Notes

* Taking $|u'_{\psi,u}|$ in `curvatureRadiusRi` creates a corner at $u'_{\psi,u} = 0$ with
  one-sided derivatives $\pm R_v$, so $R_i$ and $\gamma_s$ are $C^\infty$ on $(-\pi/2, 0)$ and
  $(0, \pi/2)$ rather than globally $C^\infty$ on $(-\pi/2, \pi/2)$.
* Evaluating $l_i = 2 R_v \tan u'_{\psi,u}$ without absolute value (`literalRadiusRi`) makes
  $R_i$ asymmetric and unbounded above as $u'_{\psi,u} \to (-\pi/2)^+$, and since
  $\gamma_s = 1/R_i$ decreases with $R_i$, the upper bound on $\gamma_s^2$ occurs at
  $\min \{R_i\}$ ($u'_{\psi,u} = 0$) rather than $\max \{R_i\}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_01969

/-- At zero steering angle $\varphi = 0$, the curvature radius reduces to $R_v / \mu_r$. -/
theorem curvatureRadiusRi_zero {R_v μ_r : ℝ} (hR : 0 ≤ R_v) :
    curvatureRadiusRi R_v μ_r 0 = R_v / μ_r := by
  rw [curvatureRadiusRi_eq_sin_div hR (by simpa using Real.pi_div_two_pos)]
  simp

/-- At zero steering angle $\varphi = 0$, the normal curvature input $\gamma_s$ equals
$\mu_r / R_v$. -/
theorem normalCurvatureInput_zero (R_v μ_r : ℝ) (hR : 0 ≤ R_v) :
    normalCurvatureInput R_v μ_r 0 = μ_r / R_v := by
  rw [normalCurvatureInput_def, curvatureRadiusRi_zero hR, one_div_div]

/-- Even symmetry of the curvature radius: $R_i(-\varphi) = R_i(\varphi)$. -/
theorem curvatureRadiusRi_neg (R_v μ_r φ : ℝ) :
    curvatureRadiusRi R_v μ_r (-φ) = curvatureRadiusRi R_v μ_r φ := by
  simp only [curvatureRadiusRi_def, incircleSemiperimeter_def, abs_neg]

/-- Even symmetry of the normal curvature input: $\gamma_s(-\varphi) = \gamma_s(\varphi)$. -/
theorem normalCurvatureInput_neg (R_v μ_r φ : ℝ) :
    normalCurvatureInput R_v μ_r (-φ) = normalCurvatureInput R_v μ_r φ := by
  rw [normalCurvatureInput_def, normalCurvatureInput_def, curvatureRadiusRi_neg]

/-- On nonnegative steering angles $\varphi \ge 0$, `curvatureRadiusRi` agrees with the literal
signed expression `literalRadiusRi`. -/
theorem curvatureRadiusRi_eq_literalRadiusRi_of_nonneg (R_v μ_r : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    curvatureRadiusRi R_v μ_r φ = literalRadiusRi R_v μ_r φ := by
  rw [curvatureRadiusRi_def, literalRadiusRi_def, incircleSemiperimeter_def, abs_of_nonneg hφ]

/-- Strict monotonicity of $R_i(\varphi)$ in $|\varphi|$ on $[0, \pi/2)$ when $R_v > 0$. -/
theorem curvatureRadiusRi_strictMono_abs {R_v μ_r φ₁ φ₂ : ℝ} (hR : 0 < R_v)
    (h₁₂ : |φ₁| < |φ₂|) (h₂ : |φ₂| < Real.pi / 2) :
    curvatureRadiusRi R_v μ_r φ₁ < curvatureRadiusRi R_v μ_r φ₂ := by
  have h₁ : |φ₁| < Real.pi / 2 := h₁₂.trans h₂
  rw [curvatureRadiusRi_eq_sin_div hR.le h₁, curvatureRadiusRi_eq_sin_div hR.le h₂,
    add_lt_add_iff_left]
  have hsin_lt : Real.sin |φ₁| < Real.sin |φ₂| :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [abs_nonneg φ₁]) h₂.le h₁₂
  have hs₁ : 0 ≤ Real.sin |φ₁| :=
    Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg φ₁) (by linarith [Real.pi_pos])
  have hs₂ : 0 ≤ Real.sin |φ₂| := hs₁.trans hsin_lt.le
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Monotonicity of $R_i(\varphi)$ in $|\varphi|$ on $[0, \pi/2)$ when $R_v \ge 0$. -/
theorem curvatureRadiusRi_mono_abs {R_v μ_r φ₁ φ₂ : ℝ} (hR : 0 ≤ R_v)
    (h₁₂ : |φ₁| ≤ |φ₂|) (h₂ : |φ₂| < Real.pi / 2) :
    curvatureRadiusRi R_v μ_r φ₁ ≤ curvatureRadiusRi R_v μ_r φ₂ := by
  rcases hR.eq_or_lt with rfl | hRpos
  · simp [curvatureRadiusRi_eq_sin_div le_rfl (h₁₂.trans_lt h₂),
      curvatureRadiusRi_eq_sin_div le_rfl h₂]
  · rcases h₁₂.eq_or_lt with heq | hlt
    · rw [curvatureRadiusRi_eq_sin_div hR (h₁₂.trans_lt h₂),
        curvatureRadiusRi_eq_sin_div hR h₂, heq]
    · exact (curvatureRadiusRi_strictMono_abs hRpos hlt h₂).le

/-- Strict antitonicity of $\gamma_s(\varphi) = 1 / R_i(\varphi)$ in $|\varphi|$ on $[0, \pi/2)$
when $R_v > 0$ and $\mu_r > 0$. -/
theorem normalCurvatureInput_strictAnti_abs {R_v μ_r φ₁ φ₂ : ℝ} (hR : 0 < R_v) (hμ : 0 < μ_r)
    (h₁₂ : |φ₁| < |φ₂|) (h₂ : |φ₂| < Real.pi / 2) :
    normalCurvatureInput R_v μ_r φ₂ < normalCurvatureInput R_v μ_r φ₁ := by
  have h₁ : |φ₁| < Real.pi / 2 := h₁₂.trans h₂
  have h0 : |(0 : ℝ)| ≤ |φ₁| := by simp
  have hpos₁ : 0 < curvatureRadiusRi R_v μ_r φ₁ := by
    have hge := curvatureRadiusRi_mono_abs (μ_r := μ_r) hR.le h0 h₁
    rw [curvatureRadiusRi_zero hR.le] at hge
    exact lt_of_lt_of_le (by positivity) hge
  rw [normalCurvatureInput_def, normalCurvatureInput_def]
  exact one_div_lt_one_div_of_lt hpos₁ (curvatureRadiusRi_strictMono_abs hR h₁₂ h₂)

/-- Lower bound $R_v / \mu_r \le R_i(\varphi)$ for $R_v \ge 0$ and $|\varphi| < \pi/2$. -/
theorem div_le_curvatureRadiusRi {R_v μ_r φ : ℝ} (hR : 0 ≤ R_v) (hφ : |φ| < Real.pi / 2) :
    R_v / μ_r ≤ curvatureRadiusRi R_v μ_r φ := by
  have h0 : |(0 : ℝ)| ≤ |φ| := by simp
  have h := curvatureRadiusRi_mono_abs (μ_r := μ_r) hR h0 hφ
  rwa [curvatureRadiusRi_zero hR] at h

/-- Positivity of $R_i(\varphi)$ for $R_v > 0$, $\mu_r > 0$, and $|\varphi| < \pi/2$. -/
theorem curvatureRadiusRi_pos {R_v μ_r φ : ℝ} (hR : 0 < R_v) (hμ : 0 < μ_r)
    (hφ : |φ| < Real.pi / 2) :
    0 < curvatureRadiusRi R_v μ_r φ :=
  lt_of_lt_of_le (by positivity) (div_le_curvatureRadiusRi hR.le hφ)

/-- Strict upper bound $R_i(\varphi) < R_v / \mu_r + R_v / 2$ for $R_v > 0$ and
$|\varphi| < \pi/2$. -/
theorem curvatureRadiusRi_lt_div_add_half {R_v μ_r φ : ℝ} (hR : 0 < R_v)
    (hφ : |φ| < Real.pi / 2) :
    curvatureRadiusRi R_v μ_r φ < R_v / μ_r + R_v / 2 := by
  rw [curvatureRadiusRi_eq_sin_div hR.le hφ, add_lt_add_iff_left]
  have hpi2 : Real.pi / 2 ≤ Real.pi / 2 := le_rfl
  have hsin₁ : Real.sin |φ| < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [abs_nonneg φ]) hpi2 hφ
  have h1s : 0 < 1 + Real.sin |φ| :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg φ) (by linarith [Real.pi_pos]))
  rw [div_lt_div_iff₀ h1s zero_lt_two]
  nlinarith

/-- Positivity of $\gamma_s(\varphi)$ for $R_v > 0$, $\mu_r > 0$, and $|\varphi| < \pi/2$. -/
theorem normalCurvatureInput_pos {R_v μ_r φ : ℝ} (hR : 0 < R_v) (hμ : 0 < μ_r)
    (hφ : |φ| < Real.pi / 2) :
    0 < normalCurvatureInput R_v μ_r φ := by
  rw [normalCurvatureInput_def]
  exact one_div_pos.mpr (curvatureRadiusRi_pos hR hμ hφ)

/-- Strict lower bound $1 / (R_v / \mu_r + R_v / 2) < \gamma_s(\varphi)$ for $R_v > 0$,
$\mu_r > 0$, and $|\varphi| < \pi/2$. -/
theorem inv_div_add_half_lt_normalCurvatureInput {R_v μ_r φ : ℝ} (hR : 0 < R_v) (hμ : 0 < μ_r)
    (hφ : |φ| < Real.pi / 2) :
    1 / (R_v / μ_r + R_v / 2) < normalCurvatureInput R_v μ_r φ := by
  rw [normalCurvatureInput_def]
  exact one_div_lt_one_div_of_lt (curvatureRadiusRi_pos hR hμ hφ)
    (curvatureRadiusRi_lt_div_add_half hR hφ)

/-- Sharp upper bound $\gamma_s(\varphi) \le \mu_r / R_v$ attained at $\varphi = 0$. -/
theorem normalCurvatureInput_le_div {R_v μ_r φ : ℝ} (hR : 0 < R_v) (hμ : 0 < μ_r)
    (hφ : |φ| < Real.pi / 2) :
    normalCurvatureInput R_v μ_r φ ≤ μ_r / R_v := by
  have hge : curvatureRadiusRi R_v μ_r 0 ≤ curvatureRadiusRi R_v μ_r φ := by
    rw [curvatureRadiusRi_zero hR.le]
    exact div_le_curvatureRadiusRi hR.le hφ
  rw [normalCurvatureInput_def, ← normalCurvatureInput_zero R_v μ_r hR.le, normalCurvatureInput_def]
  exact one_div_le_one_div_of_le (by rw [curvatureRadiusRi_zero hR.le]; positivity) hge

/-- Compact-interval attainment of $R_i$ on $|\varphi| \le \varphi_{\max} < \pi/2$. -/
theorem curvatureRadiusRi_mem_Icc_of_abs_le {R_v μ_r φ φ_max : ℝ} (hR : 0 ≤ R_v)
    (hφ : |φ| ≤ φ_max) (hmax : φ_max < Real.pi / 2) :
    curvatureRadiusRi R_v μ_r 0 ≤ curvatureRadiusRi R_v μ_r φ ∧
      curvatureRadiusRi R_v μ_r φ ≤ curvatureRadiusRi R_v μ_r φ_max := by
  have hmax₀ : 0 ≤ φ_max := (abs_nonneg φ).trans hφ
  have hmax_abs : |φ_max| < Real.pi / 2 := by rwa [abs_of_nonneg hmax₀]
  refine ⟨curvatureRadiusRi_mono_abs hR (by simp) (hφ.trans_lt hmax), ?_⟩
  exact curvatureRadiusRi_mono_abs hR (by rwa [abs_of_nonneg hmax₀]) hmax_abs

/-- Compact-interval attainment of $\gamma_s = 1 / R_i$ on $|\varphi| \le \varphi_{\max} < \pi/2$:
the minimum occurs at $|\varphi| = \varphi_{\max}$ and the maximum occurs at $\varphi = 0$. -/
theorem normalCurvatureInput_mem_Icc_of_abs_le {R_v μ_r φ φ_max : ℝ} (hR : 0 < R_v)
    (hμ : 0 < μ_r) (hφ : |φ| ≤ φ_max) (hmax : φ_max < Real.pi / 2) :
    normalCurvatureInput R_v μ_r φ_max ≤ normalCurvatureInput R_v μ_r φ ∧
      normalCurvatureInput R_v μ_r φ ≤ normalCurvatureInput R_v μ_r 0 := by
  have hri := curvatureRadiusRi_mem_Icc_of_abs_le (μ_r := μ_r) hR.le hφ hmax
  rw [normalCurvatureInput_def, normalCurvatureInput_def, normalCurvatureInput_def]
  exact ⟨one_div_le_one_div_of_le (curvatureRadiusRi_pos hR hμ (hφ.trans_lt hmax)) hri.2,
    one_div_le_one_div_of_le (curvatureRadiusRi_pos hR hμ (by simpa using Real.pi_div_two_pos))
      hri.1⟩

/-- Increasing the steering angle magnitude $|\varphi_1| < |\varphi_2| < \pi/2$ strictly decreases
the geometric controller's forward velocity component $u_{v,c}$. -/
theorem remark_one_steering_reduces_velocity {R_v μ_r δ φ₁ φ₂ α₁ α₂ : ℝ} (hR : 0 < R_v)
    (hμ : 0 < μ_r) (hδ : 0 < δ) (h₁₂ : |φ₁| < |φ₂|) (h₂ : |φ₂| < Real.pi / 2) :
    geometricController R_v δ (normalCurvatureInput R_v μ_r φ₂) α₂ 0 <
      geometricController R_v δ (normalCurvatureInput R_v μ_r φ₁) α₁ 0 := by
  simp only [geometricController_apply_zero]
  have hγ := normalCurvatureInput_strictAnti_abs hR hμ h₁₂ h₂
  exact mul_lt_mul_of_pos_left (add_lt_add_right (mul_lt_mul_of_pos_left hγ hR) 1) hδ

/-- For reliance level $n > 1$ and positive rolling rate $\delta > 0$, increasing the steering angle
magnitude $|\varphi_1| < |\varphi_2| < \pi/2$ strictly decreases the blended forward velocity
command $u_v$. -/
theorem remark_one_sharedControl_reduces_velocity {R_v μ_r δ n φ₁ φ₂ α₁ α₂ : ℝ}
    {u_u : EuclideanSpace ℝ (Fin 2)} (hR : 0 < R_v) (hμ : 0 < μ_r) (hδ : 0 < δ) (hn : 1 < n)
    (h₁₂ : |φ₁| < |φ₂|) (h₂ : |φ₂| < Real.pi / 2) :
    sharedControl n u_u (geometricController R_v δ (normalCurvatureInput R_v μ_r φ₂) α₂) 0 <
      sharedControl n u_u (geometricController R_v δ (normalCurvatureInput R_v μ_r φ₁) α₁) 0 := by
  simp only [sharedControl_apply]
  have huc := remark_one_steering_reduces_velocity hR hμ hδ h₁₂ h₂ (α₁ := α₁) (α₂ := α₂)
  have hn₀ : 0 < 1 / n := by positivity
  have hn₁ : 0 < n - 1 := by linarith
  exact mul_lt_mul_of_pos_left (add_lt_add_right (mul_lt_mul_of_pos_left huc hn₁) _) hn₀

/-! ### Piecewise Smoothness and Signed-Angle Counterexamples -/

/-- Continuity of $R_i$ on $(-\pi/2, \pi/2)$ for $R_v \ge 0$. -/
theorem continuousOn_curvatureRadiusRi {R_v μ_r : ℝ} (hR : 0 ≤ R_v) :
    ContinuousOn (curvatureRadiusRi R_v μ_r) (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  have hcongr :
      Set.EqOn (curvatureRadiusRi R_v μ_r)
        (fun φ ↦ R_v / μ_r + R_v * Real.sin |φ| / (1 + Real.sin |φ|))
        (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    fun _ hφ ↦ curvatureRadiusRi_eq_sin_div hR (abs_lt.mpr hφ)
  refine ContinuousOn.congr ?_ hcongr
  refine continuousOn_const.add ((continuousOn_const.mul ?_).div (continuousOn_const.add ?_) ?_)
  · exact (Real.continuous_sin.comp continuous_abs).continuousOn
  · exact (Real.continuous_sin.comp continuous_abs).continuousOn
  · intro φ hφ
    have hpos : 0 < 1 + Real.sin |φ| :=
      add_pos_of_pos_of_nonneg zero_lt_one
        (Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg φ)
          (by linarith [abs_lt.mpr hφ, Real.pi_pos]))
    exact hpos.ne'

/-- Continuity of $\gamma_s = 1 / R_i$ on $(-\pi/2, \pi/2)$ for $R_v > 0$ and $\mu_r > 0$. -/
theorem continuousOn_normalCurvatureInput {R_v μ_r : ℝ} (hR : 0 < R_v) (hμ : 0 < μ_r) :
    ContinuousOn (normalCurvatureInput R_v μ_r) (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  have hcongr :
      Set.EqOn (normalCurvatureInput R_v μ_r) (fun φ ↦ 1 / curvatureRadiusRi R_v μ_r φ)
        (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    fun _ _ ↦ normalCurvatureInput_def R_v μ_r _
  refine ContinuousOn.congr ?_ hcongr
  exact continuousOn_const.div (continuousOn_curvatureRadiusRi hR.le)
    (fun _ hφ ↦ (curvatureRadiusRi_pos hR hμ (abs_lt.mpr hφ)).ne')

/-- Smoothness ($C^\infty$) of $R_i$ on the positive open half-interval $(0, \pi/2)$. -/
theorem contDiffOn_curvatureRadiusRi_Ioo_pos {R_v μ_r : ℝ} (hR : 0 ≤ R_v) :
    ContDiffOn ℝ ⊤ (curvatureRadiusRi R_v μ_r) (Set.Ioo 0 (Real.pi / 2)) := by
  have hcongr :
      Set.EqOn (curvatureRadiusRi R_v μ_r)
        (fun φ ↦ R_v / μ_r + R_v * Real.sin φ / (1 + Real.sin φ))
        (Set.Ioo 0 (Real.pi / 2)) := by
    intro φ hφ
    rw [curvatureRadiusRi_eq_sin_div hR (abs_lt.mpr ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩),
      abs_of_pos hφ.1]
  refine ContDiffOn.congr ?_ hcongr
  refine contDiffOn_const.add ((contDiffOn_const.mul Real.contDiff_sin.contDiffOn).div
    (contDiffOn_const.add Real.contDiff_sin.contDiffOn) ?_)
  intro φ hφ
  have hpos : 0 < 1 + Real.sin φ :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1.le (by linarith [hφ.2, Real.pi_pos]))
  exact hpos.ne'

/-- Smoothness ($C^\infty$) of $R_i$ on the negative open half-interval $(-\pi/2, 0)$. -/
theorem contDiffOn_curvatureRadiusRi_Ioo_neg {R_v μ_r : ℝ} (hR : 0 ≤ R_v) :
    ContDiffOn ℝ ⊤ (curvatureRadiusRi R_v μ_r) (Set.Ioo (-(Real.pi / 2)) 0) := by
  have hcongr :
      Set.EqOn (curvatureRadiusRi R_v μ_r)
        (fun φ ↦ R_v / μ_r + R_v * Real.sin (-φ) / (1 + Real.sin (-φ)))
        (Set.Ioo (-(Real.pi / 2)) 0) := by
    intro φ hφ
    rw [curvatureRadiusRi_eq_sin_div hR (abs_lt.mpr ⟨hφ.1, by linarith [hφ.2, Real.pi_pos]⟩),
      abs_of_neg hφ.2]
  refine ContDiffOn.congr ?_ hcongr
  have hsin_neg : ContDiff ℝ ⊤ (fun φ : ℝ ↦ Real.sin (-φ)) :=
    Real.contDiff_sin.comp contDiff_neg
  refine contDiffOn_const.add ((contDiffOn_const.mul hsin_neg.contDiffOn).div
    (contDiffOn_const.add hsin_neg.contDiffOn) ?_)
  intro φ hφ
  have hpos : 0 < 1 + Real.sin (-φ) :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.2]) (by linarith [hφ.1, Real.pi_pos]))
  exact hpos.ne'

/-- Smoothness ($C^\infty$) of $\gamma_s$ on $(0, \pi/2)$ for $R_v > 0$ and $\mu_r > 0$. -/
theorem contDiffOn_normalCurvatureInput_Ioo_pos {R_v μ_r : ℝ} (hR : 0 < R_v) (hμ : 0 < μ_r) :
    ContDiffOn ℝ ⊤ (normalCurvatureInput R_v μ_r) (Set.Ioo 0 (Real.pi / 2)) := by
  have hcongr :
      Set.EqOn (normalCurvatureInput R_v μ_r) (fun φ ↦ 1 / curvatureRadiusRi R_v μ_r φ)
        (Set.Ioo 0 (Real.pi / 2)) :=
    fun _ _ ↦ normalCurvatureInput_def R_v μ_r _
  refine ContDiffOn.congr ?_ hcongr
  exact contDiffOn_const.div (contDiffOn_curvatureRadiusRi_Ioo_pos hR.le)
    (fun _ hφ ↦ (curvatureRadiusRi_pos hR hμ
      (abs_lt.mpr ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩)).ne')

/-- Smoothness ($C^\infty$) of $\gamma_s$ on $(-\pi/2, 0)$ for $R_v > 0$ and $\mu_r > 0$. -/
theorem contDiffOn_normalCurvatureInput_Ioo_neg {R_v μ_r : ℝ} (hR : 0 < R_v) (hμ : 0 < μ_r) :
    ContDiffOn ℝ ⊤ (normalCurvatureInput R_v μ_r) (Set.Ioo (-(Real.pi / 2)) 0) := by
  have hcongr :
      Set.EqOn (normalCurvatureInput R_v μ_r) (fun φ ↦ 1 / curvatureRadiusRi R_v μ_r φ)
        (Set.Ioo (-(Real.pi / 2)) 0) :=
    fun _ _ ↦ normalCurvatureInput_def R_v μ_r _
  refine ContDiffOn.congr ?_ hcongr
  exact contDiffOn_const.div (contDiffOn_curvatureRadiusRi_Ioo_neg hR.le)
    (fun _ hφ ↦ (curvatureRadiusRi_pos hR hμ
      (abs_lt.mpr ⟨hφ.1, by linarith [hφ.2, Real.pi_pos]⟩)).ne')

/-- Right-hand derivative of $R_i$ at $\varphi = 0$ equals $R_v$. -/
theorem hasDerivWithinAt_curvatureRadiusRi_Ioi_zero {R_v μ_r : ℝ} (hR : 0 ≤ R_v) :
    HasDerivWithinAt (curvatureRadiusRi R_v μ_r) R_v (Set.Ioi 0) 0 := by
  let g : ℝ → ℝ := fun φ ↦ R_v / μ_r + R_v * Real.sin φ / (1 + Real.sin φ)
  have hg : HasDerivAt g R_v 0 := by
    have hnum : HasDerivAt (fun φ ↦ R_v * Real.sin φ) (R_v * Real.cos 0) 0 :=
      (Real.hasDerivAt_sin 0).const_mul R_v
    have hden : HasDerivAt (fun φ ↦ 1 + Real.sin φ) (Real.cos 0) 0 :=
      (Real.hasDerivAt_sin 0).const_add 1
    convert ((hnum.div hden (by simp)).const_add (R_v / μ_r)) using 1
    simp
  refine hg.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [g, curvatureRadiusRi_zero hR])
  filter_upwards [Ioo_mem_nhdsGT Real.pi_div_two_pos] with φ hφ
  rw [curvatureRadiusRi_eq_sin_div hR (abs_lt.mpr ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩),
    abs_of_pos hφ.1]

/-- Left-hand derivative of $R_i$ at $\varphi = 0$ equals $-R_v$. -/
theorem hasDerivWithinAt_curvatureRadiusRi_Iio_zero {R_v μ_r : ℝ} (hR : 0 ≤ R_v) :
    HasDerivWithinAt (curvatureRadiusRi R_v μ_r) (-R_v) (Set.Iio 0) 0 := by
  let g : ℝ → ℝ := fun φ ↦ R_v / μ_r + R_v * Real.sin (-φ) / (1 + Real.sin (-φ))
  have hsin_neg : HasDerivAt (fun φ : ℝ ↦ Real.sin (-φ)) (Real.cos (-0) * -1) 0 :=
    (Real.hasDerivAt_sin (-0)).comp 0 (hasDerivAt_neg 0)
  have hg : HasDerivAt g (-R_v) 0 := by
    have hnum : HasDerivAt (fun φ ↦ R_v * Real.sin (-φ)) (R_v * (Real.cos (-0) * -1)) 0 :=
      hsin_neg.const_mul R_v
    have hden : HasDerivAt (fun φ ↦ 1 + Real.sin (-φ)) (Real.cos (-0) * -1) 0 :=
      hsin_neg.const_add 1
    convert ((hnum.div hden (by simp)).const_add (R_v / μ_r)) using 1
    simp
  refine hg.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [g, curvatureRadiusRi_zero hR])
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr Real.pi_div_two_pos)] with φ hφ
  rw [curvatureRadiusRi_eq_sin_div hR (abs_lt.mpr ⟨hφ.1, by linarith [hφ.2, Real.pi_pos]⟩),
    abs_of_neg hφ.2]

/-- Non-differentiability of $R_i$ at $\varphi = 0$ when $R_v > 0$, because its right-hand and
left-hand derivatives are $R_v$ and $-R_v$. -/
theorem not_differentiableAt_curvatureRadiusRi_zero {R_v μ_r : ℝ} (hR : 0 < R_v) :
    ¬ DifferentiableAt ℝ (curvatureRadiusRi R_v μ_r) 0 := by
  intro hd
  have hpos := congr_arg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) <| (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq
    (hasDerivWithinAt_curvatureRadiusRi_Ioi_zero hR.le) hd.hasDerivAt.hasDerivWithinAt
  have hneg := congr_arg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) <| (uniqueDiffWithinAt_Iio (0 : ℝ)).eq
    (hasDerivWithinAt_curvatureRadiusRi_Iio_zero hR.le) hd.hasDerivAt.hasDerivWithinAt
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hpos hneg
  linarith

/-- Non-differentiability of $\gamma_s = 1 / R_i$ at $\varphi = 0$ when $R_v > 0$ and
$\mu_r > 0$. -/
theorem not_differentiableAt_normalCurvatureInput_zero {R_v μ_r : ℝ} (hR : 0 < R_v)
    (hμ : 0 < μ_r) :
    ¬ DifferentiableAt ℝ (normalCurvatureInput R_v μ_r) 0 := by
  intro hd
  have hne : normalCurvatureInput R_v μ_r 0 ≠ 0 := by
    rw [normalCurvatureInput_zero R_v μ_r hR.le]
    positivity
  have hinv : DifferentiableAt ℝ (fun φ ↦ 1 / normalCurvatureInput R_v μ_r φ) 0 :=
    (differentiableAt_const (1 : ℝ)).div hd hne
  have heq :
      (fun φ ↦ 1 / normalCurvatureInput R_v μ_r φ) =ᶠ[nhds 0] curvatureRadiusRi R_v μ_r := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_div_two_pos) Real.pi_div_two_pos]
      with φ _
    rw [normalCurvatureInput_def, one_div_one_div]
  exact not_differentiableAt_curvatureRadiusRi_zero hR (hinv.congr_of_eventuallyEq heq.symm)

/-- On $(-\pi/2, 0)$, the un-symmetrized literal expression `literalRadiusRi` evaluates to
$R_v / \mu_r + R_v (-\sin\varphi) / (1 + \sin\varphi)$. -/
theorem literalRadiusRi_eq_neg_sin_div {R_v μ_r φ : ℝ} (hR : 0 ≤ R_v)
    (hφ : φ ∈ Set.Ioo (-(Real.pi / 2)) 0) :
    literalRadiusRi R_v μ_r φ = R_v / μ_r + R_v * (-Real.sin φ) / (1 + Real.sin φ) := by
  rw [literalRadiusRi_def]
  dsimp only
  have hcos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨hφ.1, by linarith [hφ.2, Real.pi_pos]⟩
  have hsin_neg : Real.sin φ < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt hφ.2 (by linarith [hφ.1, Real.pi_pos])
  have hnsin : 0 < -Real.sin φ := neg_pos.mpr hsin_neg
  have hle : φ ≤ Real.pi / 2 := by linarith [hφ.2, Real.pi_pos]
  have hsin_gt : -1 < Real.sin φ := by
    rw [← Real.sin_pi_div_two, ← Real.sin_neg]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hle hφ.1
  have h1s : 0 < 1 + Real.sin φ := by linarith
  have hcos2 : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  have hrad :
      (((2 * (R_v / Real.cos φ) + 2 * R_v * Real.tan φ) / 2 - R_v / Real.cos φ) ^ 2 *
          ((2 * (R_v / Real.cos φ) + 2 * R_v * Real.tan φ) / 2 - 2 * R_v * Real.tan φ) /
            ((2 * (R_v / Real.cos φ) + 2 * R_v * Real.tan φ) / 2)) =
        (R_v * (-Real.sin φ) / (1 + Real.sin φ)) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    rw [hcos2]
    ring
  rw [hrad, Real.sqrt_sq (by positivity)]

/-- Asymmetry of `literalRadiusRi` between $-\pi/6$ and $\pi/6$ when $R_v > 0$. -/
theorem literalRadiusRi_asymmetric {R_v μ_r : ℝ} (hR : 0 < R_v) :
    literalRadiusRi R_v μ_r (-(Real.pi / 6)) ≠ literalRadiusRi R_v μ_r (Real.pi / 6) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hneg : -(Real.pi / 6) ∈ Set.Ioo (-(Real.pi / 2)) 0 := ⟨by linarith, by linarith⟩
  rw [literalRadiusRi_eq_neg_sin_div hR.le hneg,
    ← curvatureRadiusRi_eq_literalRadiusRi_of_nonneg R_v μ_r (by linarith),
    curvatureRadiusRi_eq_sin_div hR.le (abs_lt.mpr ⟨by linarith, by linarith⟩),
    abs_of_pos (by linarith : (0 : ℝ) < Real.pi / 6), Real.sin_neg, Real.sin_pi_div_six]
  intro heq
  norm_num at heq
  linarith

/-- Unboundedness from above of `literalRadiusRi` on $(-\pi/2, 0)$ when $R_v > 0$, refuting the
existence of a finite $\max \{R_i\}$ for the un-symmetrized formula. -/
theorem literalRadiusRi_unbounded_left {R_v μ_r : ℝ} (hR : 0 < R_v) (M : ℝ) :
    ∃ φ ∈ Set.Ioo (-(Real.pi / 2)) 0, M < literalRadiusRi R_v μ_r φ := by
  set C : ℝ := max (M - R_v / μ_r) 0 + 1
  have hC : 0 < C := by positivity
  set d : ℝ := min (1 / 2) (R_v / (2 * C))
  have hd_pos : 0 < d := lt_min (by norm_num) (by positivity)
  have hd_half : d ≤ 1 / 2 := min_le_left _ _
  have hd_bound : d ≤ R_v / (2 * C) := min_le_right _ _
  set y : ℝ := -1 + d
  have hy_gt : -1 < y := by linarith
  have hy_lt : y < 0 := by linarith
  refine ⟨Real.arcsin y, ⟨Real.neg_pi_div_two_lt_arcsin.mpr hy_gt, Real.arcsin_lt_zero.mpr hy_lt⟩,
    ?_⟩
  rw [literalRadiusRi_eq_neg_sin_div hR.le
      ⟨Real.neg_pi_div_two_lt_arcsin.mpr hy_gt, Real.arcsin_lt_zero.mpr hy_lt⟩,
    Real.sin_arcsin (by linarith) (by linarith)]
  have h1y : 1 + y = d := by ring
  have hny : 1 / 2 ≤ -y := by linarith
  have hfrac : C ≤ R_v * (-y) / (1 + y) := by
    rw [h1y, le_div_iff₀ hd_pos]
    have hmul : C * d ≤ R_v / 2 := by
      have := mul_le_mul_of_nonneg_left hd_bound hC.le
      have hsimpl : C * (R_v / (2 * C)) = R_v / 2 := by field_simp
      linarith
    nlinarith
  have hM : M - R_v / μ_r < C := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  linarith

/-- At $\varphi_{\max} = \pi/6$ with $R_v > 0$ and $\mu_r > 0$, $\gamma_s(0)^2 > \gamma_s(\pi/6)^2$,
refuting the direction of the squared-curvature bound $\gamma_s(s)^2 < \gamma_s(\max \{R_i\})^2$. -/
theorem normalCurvatureInput_sq_zero_gt_pi_div_six {R_v μ_r : ℝ} (hR : 0 < R_v) (hμ : 0 < μ_r) :
    (normalCurvatureInput R_v μ_r (Real.pi / 6)) ^ 2 < (normalCurvatureInput R_v μ_r 0) ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs : |Real.pi / 6| < Real.pi / 2 := by
    rw [abs_of_pos (by linarith : (0 : ℝ) < Real.pi / 6)]
    linarith
  have hlt : normalCurvatureInput R_v μ_r (Real.pi / 6) < normalCurvatureInput R_v μ_r 0 := by
    apply normalCurvatureInput_strictAnti_abs hR hμ _ habs
    simp [abs_of_pos (by linarith : (0 : ℝ) < Real.pi / 6), hpi]
  have hpos : 0 < normalCurvatureInput R_v μ_r (Real.pi / 6) :=
    normalCurvatureInput_pos hR hμ habs
  nlinarith

end Papers.arxiv_2202_01969

end
