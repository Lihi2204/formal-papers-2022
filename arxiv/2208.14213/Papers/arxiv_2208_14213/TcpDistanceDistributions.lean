module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Harpreet
   S. Dhillon, Leandros Tassiulas, "Fundamentals of Clustered Molecular Nanonetworks",
   arXiv:2208.14213 (v1), https://arxiv.org/abs/2208.14213. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_14213.DistanceDistributions

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Three-Dimensional Thomas Cluster Process Distance Distributions and Tail Integrability

Specializes `DistanceDistributions` to the 3D Thomas cluster process (TCP) (`arXiv:2208.14213v1`,
Section III & Appendix A): closed-form PDFs `tcpConditionalDistancePdf` (Eq. (7)) and
`tcpOriginDistancePdf` (Eq. (9)), Theorem 1, Corollary 1 (L'Hôpital limit `r → 0`), unit
normalization and tail positivity on `(0, ∞)` and `(r₀, ∞)`, uniform tail lower bound for
`x > 2 * r₀`, and Gaussian spatial decay integrability against `slotObservationProb` for Sections
IV–V.

## Main declarations

- `Papers.arxiv_2208_14213.tcpConditionalDistancePdf`,
  `Papers.arxiv_2208_14213.tcpOriginDistancePdf`,
  `Papers.arxiv_2208_14213.pcpConditionalDistancePdf_tcpOffspringPdf`,
  `Papers.arxiv_2208_14213.pcpOriginDistancePdf_tcpOffspringPdf`,
  `Papers.arxiv_2208_14213.tendsto_tcpConditionalDistancePdf_zero`: Theorem 1 (Eq. (7)) and
  Corollary 1 (Eq. (9)) closed-form 3D TCP distance densities and origin limit.
- `Papers.arxiv_2208_14213.integral_Ioi_tcpOriginDistancePdf`,
  `Papers.arxiv_2208_14213.integral_Ioi_tcpConditionalDistancePdf`,
  `integrableOn_Ioi_tcpConditionalDistancePdf_mul_slotObservationProb_pow`:
  unit normalization and Gaussian spatial decay integrability bounds.

## Source correspondence

- `Bio_Nano_SG_Revised.tex` (`arXiv:2208.14213v1`, Section III &
  Appendix A): Theorem 1 Eq. (7) and Corollary 1 Eq. (9).

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2208_14213

open Filter MeasureTheory Real Set
open scoped Topology

/-! ### 1. Closed-form 3D TCP conditional and origin distance PDFs (Eqs. (7) and (9)) -/

/-- Closed-form conditional distance PDF `f_d(y | r)` for the 3D Thomas cluster process (Theorem 1,
Eq. (7)) with cluster spread `σ > 0`, parent distance `r > 0`, and radius `y ≥ 0`. -/
def tcpConditionalDistancePdf (σ r y : ℝ) : ℝ :=
  (y / (Real.sqrt (2 * π) * σ * r)) *
    (Real.exp (-(y - r) ^ 2 / (2 * σ ^ 2)) - Real.exp (-(y + r) ^ 2 / (2 * σ ^ 2)))

/-- Unfolding lemma for `tcpConditionalDistancePdf`. -/
theorem tcpConditionalDistancePdf_def (σ r y : ℝ) :
    tcpConditionalDistancePdf σ r y =
      (y / (Real.sqrt (2 * π) * σ * r)) *
        (Real.exp (-(y - r) ^ 2 / (2 * σ ^ 2)) - Real.exp (-(y + r) ^ 2 / (2 * σ ^ 2))) := by
  rfl

@[simp]
theorem tcpConditionalDistancePdf_zero_right (σ r : ℝ) :
    tcpConditionalDistancePdf σ r 0 = 0 := by
  rw [tcpConditionalDistancePdf_def]; simp

/-- For `0 < σ`, `0 < r`, and `0 < y`, `tcpConditionalDistancePdf σ r y > 0`. -/
theorem tcpConditionalDistancePdf_pos {σ r y : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hy : 0 < y) :
    0 < tcpConditionalDistancePdf σ r y := by
  rw [tcpConditionalDistancePdf_def]
  refine mul_pos (by positivity) (sub_pos.2 (Real.exp_lt_exp.2 ?_))
  rw [div_lt_div_iff_of_pos_right (by positivity)]; nlinarith

/-- For `0 < σ`, `0 < r`, and `0 ≤ y`, `0 ≤ tcpConditionalDistancePdf σ r y`. -/
theorem tcpConditionalDistancePdf_nonneg {σ r y : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hy : 0 ≤ y) :
    0 ≤ tcpConditionalDistancePdf σ r y := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp
  · exact (tcpConditionalDistancePdf_pos hσ hr hy_pos).le

/-- Continuity of `y ↦ tcpConditionalDistancePdf σ r y` for any `σ, r : ℝ`. -/
@[fun_prop]
theorem continuous_tcpConditionalDistancePdf (σ r : ℝ) :
    Continuous (tcpConditionalDistancePdf σ r) := by
  rw [funext (tcpConditionalDistancePdf_def σ r)]; fun_prop

/-- Joint continuity of `(r, y) ↦ tcpConditionalDistancePdf σ r y` on `{p : ℝ × ℝ | p.1 ≠ 0}`. -/
theorem continuousOn_tcpConditionalDistancePdf (σ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ tcpConditionalDistancePdf σ p.1 p.2)
      {p : ℝ × ℝ | p.1 ≠ 0} := by
  simp only [tcpConditionalDistancePdf_def]
  by_cases hσ : σ = 0
  · simp only [hσ, mul_zero, zero_mul, div_zero]; exact continuousOn_const
  · refine ContinuousOn.mul (continuousOn_snd.div (by fun_prop) fun p hp ↦ ?_) ?_
    · exact mul_ne_zero (mul_ne_zero (Real.sqrt_pos.2 (by positivity)).ne' hσ) hp
    · exact ((continuous_exp.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          -(p.2 - p.1) ^ 2 / (2 * σ ^ 2))).sub
        (continuous_exp.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          -(p.2 + p.1) ^ 2 / (2 * σ ^ 2)))).continuousOn

/-- Joint measurability of `(r, y) ↦ tcpConditionalDistancePdf σ r y`. -/
@[fun_prop]
theorem measurable_tcpConditionalDistancePdf (σ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ tcpConditionalDistancePdf σ p.1 p.2) := by
  simp only [tcpConditionalDistancePdf_def]; fun_prop

/-- Closed-form reference-cluster distance PDF `f_d(y | 0)` for the 3D Thomas cluster process
(Corollary 1, Eq. (9)): `√(2 / π) * (y² / σ³) * exp (-y² / (2σ²))`. -/
def tcpOriginDistancePdf (σ y : ℝ) : ℝ :=
  Real.sqrt (2 / π) * (y ^ 2 / σ ^ 3) * Real.exp (-y ^ 2 / (2 * σ ^ 2))

/-- Unfolding lemma for `tcpOriginDistancePdf`. -/
theorem tcpOriginDistancePdf_def (σ y : ℝ) :
    tcpOriginDistancePdf σ y =
      Real.sqrt (2 / π) * (y ^ 2 / σ ^ 3) * Real.exp (-y ^ 2 / (2 * σ ^ 2)) := by
  rfl

@[simp]
theorem tcpOriginDistancePdf_zero_right (σ : ℝ) : tcpOriginDistancePdf σ 0 = 0 := by
  rw [tcpOriginDistancePdf_def]; simp

/-- For `0 < σ` and `0 < y`, `tcpOriginDistancePdf σ y > 0`. -/
theorem tcpOriginDistancePdf_pos {σ y : ℝ} (hσ : 0 < σ) (hy : 0 < y) :
    0 < tcpOriginDistancePdf σ y := by
  rw [tcpOriginDistancePdf_def]; positivity

/-- For `0 < σ` and `0 ≤ y`, `0 ≤ tcpOriginDistancePdf σ y`. -/
theorem tcpOriginDistancePdf_nonneg {σ y : ℝ} (hσ : 0 < σ) (hy : 0 ≤ y) :
    0 ≤ tcpOriginDistancePdf σ y := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp
  · exact (tcpOriginDistancePdf_pos hσ hy_pos).le

/-- Continuity of `tcpOriginDistancePdf σ` for any `σ : ℝ`. -/
@[fun_prop]
theorem continuous_tcpOriginDistancePdf (σ : ℝ) : Continuous (tcpOriginDistancePdf σ) := by
  rw [funext (tcpOriginDistancePdf_def σ)]; fun_prop

/-- Measurability of `tcpOriginDistancePdf σ` for any `σ : ℝ`. -/
@[fun_prop]
theorem measurable_tcpOriginDistancePdf (σ : ℝ) : Measurable (tcpOriginDistancePdf σ) :=
  (continuous_tcpOriginDistancePdf σ).measurable

/-! ### 2. Derivations of Eqs. (7) and (9) and L'Hôpital limit `r → 0` -/

private lemma two_mul_pi_rpow_three_halves :
    (2 * π) ^ ((3 : ℝ) / 2) = Real.sqrt (2 * π) * (2 * π) := by
  rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add (by positivity),
    Real.rpow_one, ← Real.sqrt_eq_rpow]

private lemma pcpConditionalDistancePdf_tcpOffspringPdf_eq {σ y : ℝ} (hσ : 0 < σ) (hy : 0 < y)
    (r : ℝ) :
    pcpConditionalDistancePdf (tcpOffspringPdf σ) r y =
      ((2 * y * π) / ((2 * π) ^ ((3 : ℝ) / 2) * σ ^ 3) *
        Real.exp (-(y ^ 2 + r ^ 2) / (2 * σ ^ 2))) *
        ∫ z₁ in (-y)..y, Real.exp (r * z₁ / σ ^ 2) := by
  rw [pcpConditionalDistancePdf_def]
  let C : ℝ := (2 * y * π) / ((2 * π) ^ ((3 : ℝ) / 2) * σ ^ 3) *
    Real.exp (-(y ^ 2 + r ^ 2) / (2 * σ ^ 2))
  have hinner : ∀ z₁ ∈ Ioo (-y) y,
      (∫ z₂ in (-Real.sqrt (y ^ 2 - z₁ ^ 2))..(Real.sqrt (y ^ 2 - z₁ ^ 2)),
        (y / Real.sqrt (y ^ 2 - z₁ ^ 2 - z₂ ^ 2)) *
          (tcpOffspringPdf σ
              (point3OfCoords (z₁ - r) z₂ (Real.sqrt (y ^ 2 - z₁ ^ 2 - z₂ ^ 2))) +
            tcpOffspringPdf σ
              (point3OfCoords (z₁ - r) z₂ (-Real.sqrt (y ^ 2 - z₁ ^ 2 - z₂ ^ 2))))) =
      C * Real.exp (r * z₁ / σ ^ 2) := by
    intro z₁ hz₁
    have ha_sq : 0 < y ^ 2 - z₁ ^ 2 := by
      have := abs_lt.2 hz₁; nlinarith [sq_abs z₁, abs_nonneg z₁]
    let a : ℝ := Real.sqrt (y ^ 2 - z₁ ^ 2)
    have ha2 : a ^ 2 = y ^ 2 - z₁ ^ 2 := Real.sq_sqrt ha_sq.le
    have hcongr : ∀ z₂ ∈ uIcc (-a) a,
        (y / Real.sqrt (y ^ 2 - z₁ ^ 2 - z₂ ^ 2)) *
          (tcpOffspringPdf σ
              (point3OfCoords (z₁ - r) z₂ (Real.sqrt (y ^ 2 - z₁ ^ 2 - z₂ ^ 2))) +
            tcpOffspringPdf σ
              (point3OfCoords (z₁ - r) z₂ (-Real.sqrt (y ^ 2 - z₁ ^ 2 - z₂ ^ 2)))) =
        ((2 * y) / ((2 * π) ^ ((3 : ℝ) / 2) * σ ^ 3) *
          Real.exp (-(y ^ 2 + r ^ 2) / (2 * σ ^ 2)) * Real.exp (r * z₁ / σ ^ 2)) *
          (Real.sqrt (a ^ 2 - z₂ ^ 2))⁻¹ := by
      intro z₂ hz₂
      rw [uIcc_of_le (by linarith [Real.sqrt_nonneg (y ^ 2 - z₁ ^ 2)])] at hz₂
      have hnn : 0 ≤ a ^ 2 - z₂ ^ 2 := by
        have := abs_le.2 hz₂; nlinarith [sq_abs z₂, abs_nonneg z₂]
      have hrem : y ^ 2 - z₁ ^ 2 - z₂ ^ 2 = a ^ 2 - z₂ ^ 2 := by rw [ha2]
      have hnorm1 : ‖point3OfCoords (z₁ - r) z₂ (Real.sqrt (y ^ 2 - z₁ ^ 2 - z₂ ^ 2))‖ ^ 2 =
          y ^ 2 + r ^ 2 - 2 * r * z₁ := by
        rw [norm_sq_point3OfCoords, hrem, Real.sq_sqrt hnn, ha2]; ring
      have hnorm2 : ‖point3OfCoords (z₁ - r) z₂ (-Real.sqrt (y ^ 2 - z₁ ^ 2 - z₂ ^ 2))‖ ^ 2 =
          y ^ 2 + r ^ 2 - 2 * r * z₁ := by
        rw [norm_sq_point3OfCoords, neg_sq, hrem, Real.sq_sqrt hnn, ha2]; ring
      have hexp_eq : Real.exp (-(y ^ 2 + r ^ 2 - 2 * r * z₁) / (2 * σ ^ 2)) =
          Real.exp (-(y ^ 2 + r ^ 2) / (2 * σ ^ 2)) * Real.exp (r * z₁ / σ ^ 2) := by
        rw [← Real.exp_add]; congr 1; field_simp [hσ.ne']; ring
      rw [tcpOffspringPdf_def, tcpOffspringPdf_def, hnorm1, hnorm2, hexp_eq, hrem, div_eq_mul_inv]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      integral_one_div_sqrt_sq_sub_sq (Real.sqrt_pos.2 ha_sq)]
    dsimp [C]; ring
  have houter :
      (∫ z₁ in (-y)..y, ∫ z₂ in (-Real.sqrt (y ^ 2 - z₁ ^ 2))..(Real.sqrt (y ^ 2 - z₁ ^ 2)),
        (y / Real.sqrt (y ^ 2 - z₁ ^ 2 - z₂ ^ 2)) *
          (tcpOffspringPdf σ
              (point3OfCoords (z₁ - r) z₂ (Real.sqrt (y ^ 2 - z₁ ^ 2 - z₂ ^ 2))) +
            tcpOffspringPdf σ
              (point3OfCoords (z₁ - r) z₂ (-Real.sqrt (y ^ 2 - z₁ ^ 2 - z₂ ^ 2))))) =
      ∫ z₁ in (-y)..y, C * Real.exp (r * z₁ / σ ^ 2) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ z₁ : ℝ, z₁ ≠ y := ae_iff.2 (by simp)
    filter_upwards [hne] with z₁ hne_y hz₁
    rw [uIoc_of_le (by linarith)] at hz₁
    exact hinner z₁ ⟨hz₁.1, lt_of_le_of_ne hz₁.2 hne_y⟩
  rw [houter, intervalIntegral.integral_const_mul]

/-- **Theorem 1 (TCP specialization, Eq. (7))**: for the 3D isotropic Gaussian offspring density
`tcpOffspringPdf σ` (`σ > 0`), `pcpConditionalDistancePdf (tcpOffspringPdf σ) r y =
tcpConditionalDistancePdf σ r y` for every `r = ‖x‖ > 0` and `y ≥ 0`. -/
theorem pcpConditionalDistancePdf_tcpOffspringPdf {σ r y : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) (hy : 0 ≤ y) :
    pcpConditionalDistancePdf (tcpOffspringPdf σ) r y = tcpConditionalDistancePdf σ r y := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp
  rw [pcpConditionalDistancePdf_tcpOffspringPdf_eq hσ hy_pos r, tcpConditionalDistancePdf_def]
  have hexp_int : ∫ z₁ in (-y)..y, Real.exp (r * z₁ / σ ^ 2) =
      (σ ^ 2 / r) * (Real.exp (r * y / σ ^ 2) - Real.exp (-r * y / σ ^ 2)) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -y) (b := y)
      (f := fun t : ℝ ↦ (σ ^ 2 / r) * Real.exp (r * t / σ ^ 2)) (fun t _ ↦ by
        refine ((((hasDerivAt_id' t).const_mul r).div_const (σ ^ 2)).exp.const_mul
          (σ ^ 2 / r)).congr_deriv ?_
        field_simp [hσ.ne', hr.ne'])
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (r * t / σ ^ 2)).intervalIntegrable _ _)
    convert hftc using 1; ring_nf
  rw [hexp_int, two_mul_pi_rpow_three_halves]
  have hexp_sub : Real.exp (-(y ^ 2 + r ^ 2) / (2 * σ ^ 2)) *
      (Real.exp (r * y / σ ^ 2) - Real.exp (-r * y / σ ^ 2)) =
      Real.exp (-(y - r) ^ 2 / (2 * σ ^ 2)) - Real.exp (-(y + r) ^ 2 / (2 * σ ^ 2)) := by
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
    congr 1 <;> · congr 1; field_simp [hσ.ne']; ring
  have hsqrt_ne : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  calc (2 * y * π) / (Real.sqrt (2 * π) * (2 * π) * σ ^ 3) *
          Real.exp (-(y ^ 2 + r ^ 2) / (2 * σ ^ 2)) *
          ((σ ^ 2 / r) * (Real.exp (r * y / σ ^ 2) - Real.exp (-r * y / σ ^ 2)))
      = (y / (Real.sqrt (2 * π) * σ * r)) * (Real.exp (-(y ^ 2 + r ^ 2) / (2 * σ ^ 2)) *
          (Real.exp (r * y / σ ^ 2) - Real.exp (-r * y / σ ^ 2))) := by
        field_simp [hsqrt_ne, Real.pi_ne_zero, hσ.ne', hr.ne']
    _ = _ := by rw [hexp_sub]

/-- **Corollary 1 (TCP origin distance PDF, Eq. (9))**: for the reference cluster centered at
the origin (`r = 0`), `pcpOriginDistancePdf (tcpOffspringPdf σ) y = tcpOriginDistancePdf σ y` for
every `σ > 0` and `y ≥ 0`. -/
theorem pcpOriginDistancePdf_tcpOffspringPdf {σ y : ℝ} (hσ : 0 < σ) (hy : 0 ≤ y) :
    pcpOriginDistancePdf (tcpOffspringPdf σ) y = tcpOriginDistancePdf σ y := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp
  rw [pcpOriginDistancePdf_def, pcpConditionalDistancePdf_tcpOffspringPdf_eq hσ hy_pos 0,
    tcpOriginDistancePdf_def]
  simp only [zero_mul, zero_div, Real.exp_zero, intervalIntegral.integral_const, smul_eq_mul,
    mul_one, sq, add_zero, sub_neg_eq_add]
  rw [two_mul_pi_rpow_three_halves, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  have hsqrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
  have hsqrtpi : Real.sqrt π * Real.sqrt π = π := Real.mul_self_sqrt Real.pi_pos.le
  field_simp [(Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 2)).ne',
    (Real.sqrt_pos.2 Real.pi_pos).ne', hσ.ne']
  nlinarith [hsqrt2, hsqrtpi]

/-- **Corollary 1 (L'Hôpital limit as `‖x‖ → 0`)**:
`lim_{r → 0} tcpConditionalDistancePdf σ r y = tcpOriginDistancePdf σ y` for every `σ > 0`
and `y : ℝ`. -/
theorem tendsto_tcpConditionalDistancePdf_zero {σ y : ℝ} (hσ : 0 < σ) :
    Tendsto (fun r : ℝ ↦ tcpConditionalDistancePdf σ r y) (𝓝[≠] 0)
      (𝓝 (tcpOriginDistancePdf σ y)) := by
  let g : ℝ → ℝ := fun r ↦
    Real.exp (-(y - r) ^ 2 / (2 * σ ^ 2)) - Real.exp (-(y + r) ^ 2 / (2 * σ ^ 2))
  have hg0 : g 0 = 0 := by simp [g]
  have hg_deriv : HasDerivAt g ((2 * y / σ ^ 2) * Real.exp (-y ^ 2 / (2 * σ ^ 2))) 0 := by
    have hd1 : HasDerivAt (fun r : ℝ ↦ -(y - r) ^ 2 / (2 * σ ^ 2)) (y / σ ^ 2) 0 :=
      ((((hasDerivAt_id' (0 : ℝ)).const_sub y).pow 2).neg.div_const (2 * σ ^ 2)).congr_deriv
        (by field_simp [hσ.ne']; ring)
    have hd2 : HasDerivAt (fun r : ℝ ↦ -(y + r) ^ 2 / (2 * σ ^ 2)) (-y / σ ^ 2) 0 :=
      ((((hasDerivAt_id' (0 : ℝ)).const_add y).pow 2).neg.div_const (2 * σ ^ 2)).congr_deriv
        (by field_simp [hσ.ne']; ring)
    convert hd1.exp.sub hd2.exp using 1; simp only [sub_zero, add_zero]; ring
  have hmul : Tendsto (fun r : ℝ ↦ (y / (Real.sqrt (2 * π) * σ)) * (r⁻¹ • (g r - g 0))) (𝓝[≠] 0)
      (𝓝 ((y / (Real.sqrt (2 * π) * σ)) * ((2 * y / σ ^ 2) * Real.exp (-y ^ 2 / (2 * σ ^ 2))))) :=
    tendsto_const_nhds.mul (by simpa only [zero_add] using hg_deriv.tendsto_slope_zero)
  have hlim_eq : (y / (Real.sqrt (2 * π) * σ)) *
      ((2 * y / σ ^ 2) * Real.exp (-y ^ 2 / (2 * σ ^ 2))) = tcpOriginDistancePdf σ y := by
    rw [tcpOriginDistancePdf_def, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
    have hsqrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
    field_simp [(Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 2)).ne',
      (Real.sqrt_pos.2 Real.pi_pos).ne', hσ.ne']
    nlinarith [hsqrt2]
  rw [hlim_eq] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [hg0, sub_zero, smul_eq_mul, tcpConditionalDistancePdf_def, g]; field_simp [hr]

/-- Specialization of `pcpConditionalDistanceCdf` to `tcpOffspringPdf σ` for `x ≠ 0` and
`0 ≤ y`. -/
theorem pcpConditionalDistanceCdf_tcpOffspringPdf_ne_zero {σ : ℝ} (hσ : 0 < σ)
    {x : Point3} (hx : x ≠ 0) {y : ℝ} (hy : 0 ≤ y) :
    pcpConditionalDistanceCdf (tcpOffspringPdf σ) x y =
      ∫ t in (0 : ℝ)..y, tcpConditionalDistancePdf σ ‖x‖ t := by
  rw [pcpConditionalDistanceCdf_eq_norm (isRotationallyInvariantPdf_tcpOffspringPdf σ) x y,
    pcpConditionalDistanceCdf_eq_intervalIntegral_pdf (continuous_tcpOffspringPdf σ) ‖x‖ hy]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hy] at ht
  exact pcpConditionalDistancePdf_tcpOffspringPdf hσ (norm_pos_iff.2 hx) ht.1

/-- Specialization of `pcpConditionalDistanceCdf` to `tcpOffspringPdf σ` at the origin `x = 0`
for `0 ≤ y`. -/
theorem pcpConditionalDistanceCdf_tcpOffspringPdf_zero {σ : ℝ} (hσ : 0 < σ)
    {y : ℝ} (hy : 0 ≤ y) :
    pcpConditionalDistanceCdf (tcpOffspringPdf σ) 0 y =
      ∫ t in (0 : ℝ)..y, tcpOriginDistancePdf σ t := by
  have h0 : (0 : Point3) = point3OfCoords 0 0 0 := by ext i; fin_cases i <;> simp
  conv_lhs => rw [h0]
  rw [pcpConditionalDistanceCdf_eq_intervalIntegral_pdf (continuous_tcpOffspringPdf σ) 0 hy]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hy] at ht
  exact (pcpOriginDistancePdf_def _ _).symm.trans (pcpOriginDistancePdf_tcpOffspringPdf hσ ht.1)

/-- Specialization of `pcpConditionalDistanceCdf` to `tcpOffspringPdf σ` via
`tcpConditionalDistancePdf σ ‖x‖ t` (for `x ≠ 0`) and `tcpOriginDistancePdf σ t` (for `x = 0`).
-/
theorem pcpConditionalDistanceCdf_tcpOffspringPdf_eq_integral {σ : ℝ} (hσ : 0 < σ)
    (x : Point3) {y : ℝ} (hy : 0 ≤ y) :
    (x ≠ 0 → pcpConditionalDistanceCdf (tcpOffspringPdf σ) x y =
        ∫ t in (0 : ℝ)..y, tcpConditionalDistancePdf σ ‖x‖ t) ∧
      (x = 0 → pcpConditionalDistanceCdf (tcpOffspringPdf σ) x y =
        ∫ t in (0 : ℝ)..y, tcpOriginDistancePdf σ t) :=
  ⟨fun hx ↦ pcpConditionalDistanceCdf_tcpOffspringPdf_ne_zero hσ hx hy,
    fun hx ↦ hx ▸ pcpConditionalDistanceCdf_tcpOffspringPdf_zero hσ hy⟩

/-! ### 3. Unit normalization and tail positivity on `(0, ∞)` and `(r₀, ∞)` -/

/-- Unit normalization of the 3D TCP origin distance PDF on `(0, ∞)` for `0 < σ`. -/
theorem integral_Ioi_tcpOriginDistancePdf {σ : ℝ} (hσ : 0 < σ) :
    ∫ y in Ioi (0 : ℝ), tcpOriginDistancePdf σ y = 1 := by
  let g : ℝ → ℝ := fun y ↦
    (1 / ((2 * π) ^ ((3 : ℝ) / 2) * σ ^ 3)) * Real.exp (-y ^ 2 / (2 * σ ^ 2))
  have hrad := integral_point3_radial g
  have hfun : (fun x : Point3 ↦ g ‖x‖) = tcpOffspringPdf σ :=
    funext fun x ↦ (tcpOffspringPdf_def σ x).symm
  rw [hfun, integral_tcpOffspringPdf hσ, ← integral_const_mul] at hrad
  have hcongr : EqOn (fun y : ℝ ↦ (4 * π) * (y ^ 2 * g y))
      (tcpOriginDistancePdf σ) (Ioi (0 : ℝ)) := by
    intro y _; dsimp [g]; rw [tcpOriginDistancePdf_def]
    rw [two_mul_pi_rpow_three_halves, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
    have hsqrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
    have hsqrtpi : Real.sqrt π * Real.sqrt π = π := Real.mul_self_sqrt Real.pi_pos.le
    field_simp [(Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 2)).ne',
      (Real.sqrt_pos.2 Real.pi_pos).ne', hσ.ne']
    nlinarith [hsqrt2, hsqrtpi]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr] at hrad; exact hrad.symm

/-- Integrability of `tcpOriginDistancePdf σ` on `(0, ∞)` for `0 < σ`. -/
theorem integrableOn_tcpOriginDistancePdf {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (tcpOriginDistancePdf σ) (Ioi (0 : ℝ)) :=
  integrable_of_integral_eq_one (integral_Ioi_tcpOriginDistancePdf hσ)

/-- Integrability of `tcpOriginDistancePdf σ` on `(r₀, ∞)` for `0 < σ` and `0 ≤ r₀`. -/
theorem integrableOn_tcpOriginDistancePdf_Ioi {σ r₀ : ℝ} (hσ : 0 < σ) (hr₀ : 0 ≤ r₀) :
    IntegrableOn (tcpOriginDistancePdf σ) (Ioi r₀) :=
  (integrableOn_tcpOriginDistancePdf hσ).mono_set (Ioi_subset_Ioi hr₀)

/-- Strict positivity of the tail mass `∫ y in Ioi r₀, tcpOriginDistancePdf σ y` for `0 < σ` and
`0 ≤ r₀`. -/
theorem integral_Ioi_tcpOriginDistancePdf_pos {σ r₀ : ℝ} (hσ : 0 < σ) (hr₀ : 0 ≤ r₀) :
    0 < ∫ y in Ioi r₀, tcpOriginDistancePdf σ y := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
      tcpOriginDistancePdf_nonneg hσ (hr₀.trans (mem_Ioi.1 hy).le))
    (integrableOn_tcpOriginDistancePdf_Ioi hσ hr₀)]
  exact lt_of_lt_of_le (by simp) (measure_mono fun y hy ↦
    ⟨ne_of_gt (tcpOriginDistancePdf_pos hσ (hr₀.trans_lt (mem_Ioi.1 hy))), hy⟩)

/-- Upper bound `∫ y in Ioi r₀, tcpOriginDistancePdf σ y ≤ 1` for `0 < σ` and `0 ≤ r₀`. -/
theorem integral_Ioi_tcpOriginDistancePdf_le_one {σ r₀ : ℝ} (hσ : 0 < σ) (hr₀ : 0 ≤ r₀) :
    ∫ y in Ioi r₀, tcpOriginDistancePdf σ y ≤ 1 := by
  calc ∫ y in Ioi r₀, tcpOriginDistancePdf σ y
      ≤ ∫ y in Ioi (0 : ℝ), tcpOriginDistancePdf σ y :=
        setIntegral_mono_set (integrableOn_tcpOriginDistancePdf hσ)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
            tcpOriginDistancePdf_nonneg hσ (mem_Ioi.1 hy).le)
          (Filter.Eventually.of_forall fun _ hy ↦ Ioi_subset_Ioi hr₀ hy)
    _ = 1 := integral_Ioi_tcpOriginDistancePdf hσ

private lemma integrable_tcpConditionalDistancePdf {σ : ℝ} (hσ : 0 < σ) (r : ℝ) :
    Integrable (tcpConditionalDistancePdf σ r) := by
  let b : ℝ := (2 * σ ^ 2)⁻¹
  have hb : 0 < b := by positivity
  let g (s y : ℝ) := Real.exp (-(y + s) ^ 2 / (2 * σ ^ 2))
  have hg (s : ℝ) : Integrable (g s) :=
    (funext fun y ↦ by dsimp [g, b]; congr 2; ring :
      g s = fun y ↦ Real.exp (-b * (y + s) ^ 2)) ▸ (integrable_exp_neg_mul_sq hb).comp_add_right s
  have hm (s : ℝ) : Integrable (fun y ↦ (y + s) * g s y) :=
    (funext fun y ↦ by dsimp [g, b]; congr 3; ring :
      (fun y ↦ (y + s) * g s y) = fun y ↦ (y + s) * Real.exp (-b * (y + s) ^ 2)) ▸
      (integrable_mul_exp_neg_mul_sq hb).comp_add_right s
  rw [show tcpConditionalDistancePdf σ r = fun y ↦ (Real.sqrt (2 * π) * σ * r)⁻¹ *
      (((y + (-r)) * g (-r) y - (y + r) * g r y) + r * (g (-r) y + g r y)) from
    funext fun y ↦ by rw [tcpConditionalDistancePdf_def]; dsimp [g]; ring]
  exact (((hm (-r)).sub (hm r)).add (((hg (-r)).add (hg r)).const_mul r)).const_mul _

private def tcpCdfAntideriv (σ r y : ℝ) : ℝ :=
  (1 / 2) * (TauCeti.Real.erf ((y - r) / (Real.sqrt 2 * σ)) +
      TauCeti.Real.erf ((y + r) / (Real.sqrt 2 * σ))) +
    (σ / (Real.sqrt (2 * π) * r)) *
      (Real.exp (-(y + r) ^ 2 / (2 * σ ^ 2)) - Real.exp (-(y - r) ^ 2 / (2 * σ ^ 2)))

private lemma tcpCdfAntideriv_zero (σ r : ℝ) : tcpCdfAntideriv σ r 0 = 0 := by
  simp only [tcpCdfAntideriv, zero_sub, zero_add]
  rw [show -r / (Real.sqrt 2 * σ) = -(r / (Real.sqrt 2 * σ)) by ring, TauCeti.Real.erf_neg,
    show (-r) ^ 2 = r ^ 2 by ring]
  ring

private lemma hasDerivAt_tcpCdfAntideriv {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) (y : ℝ) :
    HasDerivAt (tcpCdfAntideriv σ r) (tcpConditionalDistancePdf σ r y) y := by
  let s : ℝ := Real.sqrt 2 * σ
  have hs : 0 < s := by positivity
  have hsq1 : -((y - r) / s) ^ 2 = -(y - r) ^ 2 / (2 * σ ^ 2) := by
    dsimp [s]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hsq2 : -((y + r) / s) ^ 2 = -(y + r) ^ 2 / (2 * σ ^ 2) := by
    dsimp [s]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hd1 : HasDerivAt (fun t : ℝ ↦ TauCeti.Real.erf ((t - r) / s))
      ((2 / Real.sqrt π * Real.exp (-(y - r) ^ 2 / (2 * σ ^ 2))) * (1 / s)) y := by
    refine HasDerivAt.congr_deriv
      ((TauCeti.Real.hasDerivAt_erf ((y - r) / s)).comp y
        (((hasDerivAt_id' y).sub_const r).div_const s)) ?_
    rw [hsq1]
  have hd2 : HasDerivAt (fun t : ℝ ↦ TauCeti.Real.erf ((t + r) / s))
      ((2 / Real.sqrt π * Real.exp (-(y + r) ^ 2 / (2 * σ ^ 2))) * (1 / s)) y := by
    refine HasDerivAt.congr_deriv
      ((TauCeti.Real.hasDerivAt_erf ((y + r) / s)).comp y
        (((hasDerivAt_id' y).add_const r).div_const s)) ?_
    rw [hsq2]
  have he1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t + r) ^ 2 / (2 * σ ^ 2)))
      ((-(y + r) / σ ^ 2) * Real.exp (-(y + r) ^ 2 / (2 * σ ^ 2))) y := by
    have hin : HasDerivAt (fun t : ℝ ↦ -(t + r) ^ 2 / (2 * σ ^ 2)) (-(y + r) / σ ^ 2) y := by
      refine HasDerivAt.congr_deriv
        ((((hasDerivAt_id' y).add_const r).pow 2).neg.div_const (2 * σ ^ 2)) ?_
      field_simp [hσ.ne']; ring
    simpa [mul_comm] using hin.exp
  have he2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t - r) ^ 2 / (2 * σ ^ 2)))
      ((-(y - r) / σ ^ 2) * Real.exp (-(y - r) ^ 2 / (2 * σ ^ 2))) y := by
    have hin : HasDerivAt (fun t : ℝ ↦ -(t - r) ^ 2 / (2 * σ ^ 2)) (-(y - r) / σ ^ 2) y := by
      refine HasDerivAt.congr_deriv
        ((((hasDerivAt_id' y).sub_const r).pow 2).neg.div_const (2 * σ ^ 2)) ?_
      field_simp [hσ.ne']; ring
    simpa [mul_comm] using hin.exp
  have hsum : HasDerivAt (tcpCdfAntideriv σ r)
      ((1 / 2 : ℝ) * ((2 / Real.sqrt π * Real.exp (-(y - r) ^ 2 / (2 * σ ^ 2))) * (1 / s) +
          (2 / Real.sqrt π * Real.exp (-(y + r) ^ 2 / (2 * σ ^ 2))) * (1 / s)) +
        (σ / (Real.sqrt (2 * π) * r)) *
          ((-(y + r) / σ ^ 2) * Real.exp (-(y + r) ^ 2 / (2 * σ ^ 2)) -
            (-(y - r) / σ ^ 2) * Real.exp (-(y - r) ^ 2 / (2 * σ ^ 2)))) y :=
    ((hd1.add hd2).const_mul (1 / 2 : ℝ)).add
      ((he1.sub he2).const_mul (σ / (Real.sqrt (2 * π) * r)))
  refine hsum.congr_deriv ?_
  rw [tcpConditionalDistancePdf_def, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
  dsimp [s]
  field_simp [(Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 2)).ne',
    (Real.sqrt_pos.2 Real.pi_pos).ne', hσ.ne', hr.ne']
  ring

private lemma tendsto_tcpCdfAntideriv_atTop {σ r : ℝ} (hσ : 0 < σ) :
    Tendsto (tcpCdfAntideriv σ r) atTop (𝓝 1) := by
  have hdiv (c : ℝ) : Tendsto (fun y : ℝ ↦ (y + c) / (Real.sqrt 2 * σ)) atTop atTop :=
    (Filter.tendsto_atTop_add_const_right atTop c tendsto_id).atTop_div_const (by positivity)
  have herf1 : Tendsto (fun y : ℝ ↦ TauCeti.Real.erf ((y - r) / (Real.sqrt 2 * σ)))
      atTop (𝓝 1) :=
    (TauCeti.Real.tendsto_erf_atTop.comp (hdiv (-r))).congr (fun y ↦ by simp [sub_eq_add_neg])
  have herf2 : Tendsto (fun y : ℝ ↦ TauCeti.Real.erf ((y + r) / (Real.sqrt 2 * σ)))
      atTop (𝓝 1) :=
    TauCeti.Real.tendsto_erf_atTop.comp (hdiv r)
  have hexp (c : ℝ) : Tendsto (fun y : ℝ ↦ Real.exp (-(y + c) ^ 2 / (2 * σ ^ 2))) atTop (𝓝 0) := by
    rw [show (fun y : ℝ ↦ Real.exp (-(y + c) ^ 2 / (2 * σ ^ 2))) =
        fun y ↦ Real.exp (-(2 * σ ^ 2)⁻¹ * (y + c) ^ 2) from funext fun y ↦ by congr 2; ring]
    exact Real.tendsto_exp_atBot.comp (((tendsto_pow_atTop two_ne_zero).comp
      (Filter.tendsto_atTop_add_const_right atTop c tendsto_id)).const_mul_atTop_of_neg
      (neg_neg_iff_pos.mpr (by positivity)))
  have hexp' (c : ℝ) : Tendsto (fun y : ℝ ↦ Real.exp (-(y - c) ^ 2 / (2 * σ ^ 2))) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using hexp (-c)
  have hlim : Tendsto (tcpCdfAntideriv σ r) atTop
      (𝓝 ((1 / 2 : ℝ) * (1 + 1) + (σ / (Real.sqrt (2 * π) * r)) * (0 - 0))) :=
    ((herf1.add herf2).const_mul (1 / 2 : ℝ)).add
      (((hexp r).sub (hexp' r)).const_mul (σ / (Real.sqrt (2 * π) * r)))
  have h1 : (1 / 2 : ℝ) * (1 + 1) + (σ / (Real.sqrt (2 * π) * r)) * (0 - 0) = 1 := by ring
  rwa [h1] at hlim

/-- Closed-form CDF `∫ t in (0 : ℝ)..y, tcpConditionalDistancePdf σ r t` on `(0, y]` in terms
of `TauCeti.Real.erf` for `0 < σ` and `0 < r`. -/
theorem intervalIntegral_tcpConditionalDistancePdf_eq_erf {σ r : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) (y : ℝ) :
    ∫ t in (0 : ℝ)..y, tcpConditionalDistancePdf σ r t =
      (1 / 2) * (TauCeti.Real.erf ((y - r) / (Real.sqrt 2 * σ)) +
          TauCeti.Real.erf ((y + r) / (Real.sqrt 2 * σ))) +
        (σ / (Real.sqrt (2 * π) * r)) *
          (Real.exp (-(y + r) ^ 2 / (2 * σ ^ 2)) - Real.exp (-(y - r) ^ 2 / (2 * σ ^ 2))) := by
  have hint : IntervalIntegrable (tcpConditionalDistancePdf σ r) volume 0 y :=
    (continuous_tcpConditionalDistancePdf σ r).intervalIntegrable 0 y
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := y)
    (f := tcpCdfAntideriv σ r) (fun t _ ↦ hasDerivAt_tcpCdfAntideriv hσ hr t) hint
  rwa [tcpCdfAntideriv_zero, sub_zero] at hftc

/-- Exact closed-form tail integral `∫ y in Ioi r₀, tcpConditionalDistancePdf σ r y` on
`(r₀, ∞)` in terms of `TauCeti.Real.erf` for `0 < σ` and `0 < r`. -/
theorem integral_Ioi_tcpConditionalDistancePdf_eq_erf {σ r : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) (r₀ : ℝ) :
    ∫ y in Ioi r₀, tcpConditionalDistancePdf σ r y =
      1 - (1 / 2) * (TauCeti.Real.erf ((r₀ - r) / (Real.sqrt 2 * σ)) +
          TauCeti.Real.erf ((r₀ + r) / (Real.sqrt 2 * σ))) +
        (σ / (Real.sqrt (2 * π) * r)) *
          (Real.exp (-(r₀ - r) ^ 2 / (2 * σ ^ 2)) - Real.exp (-(r₀ + r) ^ 2 / (2 * σ ^ 2))) := by
  have hcont : Continuous (tcpCdfAntideriv σ r) := by
    have := TauCeti.Real.continuous_erf
    rw [show tcpCdfAntideriv σ r =
      fun y ↦ (1 / 2) * (TauCeti.Real.erf ((y - r) / (Real.sqrt 2 * σ)) +
        TauCeti.Real.erf ((y + r) / (Real.sqrt 2 * σ))) +
      (σ / (Real.sqrt (2 * π) * r)) *
        (Real.exp (-(y + r) ^ 2 / (2 * σ ^ 2)) - Real.exp (-(y - r) ^ 2 / (2 * σ ^ 2))) from rfl]
    fun_prop
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (a := r₀) hcont.continuousWithinAt
    (fun y _ ↦ hasDerivAt_tcpCdfAntideriv hσ hr y)
    (integrable_tcpConditionalDistancePdf hσ r).integrableOn
    (tendsto_tcpCdfAntideriv_atTop hσ)
  rw [hftc]
  change 1 - ((1 / 2) * _ + _) = _
  ring

/-- Unit normalization of the 3D TCP conditional distance PDF on `(0, ∞)` for `0 < σ` and
`0 < r`. -/
theorem integral_Ioi_tcpConditionalDistancePdf {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    ∫ y in Ioi (0 : ℝ), tcpConditionalDistancePdf σ r y = 1 := by
  rw [integral_Ioi_tcpConditionalDistancePdf_eq_erf hσ hr 0, zero_sub, zero_add,
    show -r / (Real.sqrt 2 * σ) = -(r / (Real.sqrt 2 * σ)) by ring, TauCeti.Real.erf_neg,
    show (-r) ^ 2 = r ^ 2 by ring]
  ring

/-- Integrability of `tcpConditionalDistancePdf σ r` on `(0, ∞)` for `0 < σ` and `0 < r`. -/
theorem integrableOn_tcpConditionalDistancePdf {σ r : ℝ} (hσ : 0 < σ) (_hr : 0 < r) :
    IntegrableOn (tcpConditionalDistancePdf σ r) (Ioi (0 : ℝ)) :=
  (integrable_tcpConditionalDistancePdf hσ r).integrableOn

/-- Integrability of `tcpConditionalDistancePdf σ r` on `(r₀, ∞)` for `0 < σ`, `0 < r`, and
`0 ≤ r₀`. -/
theorem integrableOn_tcpConditionalDistancePdf_Ioi {σ r r₀ : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) (hr₀ : 0 ≤ r₀) :
    IntegrableOn (tcpConditionalDistancePdf σ r) (Ioi r₀) :=
  (integrableOn_tcpConditionalDistancePdf hσ hr).mono_set (Ioi_subset_Ioi hr₀)

/-- Strict positivity of the tail mass `∫ y in Ioi r₀, tcpConditionalDistancePdf σ r y` for
`0 < σ`, `0 < r`, and `0 ≤ r₀`. -/
theorem integral_Ioi_tcpConditionalDistancePdf_pos {σ r r₀ : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) (hr₀ : 0 ≤ r₀) :
    0 < ∫ y in Ioi r₀, tcpConditionalDistancePdf σ r y := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
      tcpConditionalDistancePdf_nonneg hσ hr (hr₀.trans (mem_Ioi.1 hy).le))
    (integrableOn_tcpConditionalDistancePdf_Ioi hσ hr hr₀)]
  exact lt_of_lt_of_le (by simp) (measure_mono fun y hy ↦
    ⟨ne_of_gt (tcpConditionalDistancePdf_pos hσ hr (hr₀.trans_lt (mem_Ioi.1 hy))), hy⟩)

/-- Upper bound `∫ y in Ioi r₀, tcpConditionalDistancePdf σ r y ≤ 1` for `0 < σ`, `0 < r`,
and `0 ≤ r₀`. -/
theorem integral_Ioi_tcpConditionalDistancePdf_le_one {σ r r₀ : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) (hr₀ : 0 ≤ r₀) :
    ∫ y in Ioi r₀, tcpConditionalDistancePdf σ r y ≤ 1 := by
  calc ∫ y in Ioi r₀, tcpConditionalDistancePdf σ r y
      ≤ ∫ y in Ioi (0 : ℝ), tcpConditionalDistancePdf σ r y :=
        setIntegral_mono_set (integrableOn_tcpConditionalDistancePdf hσ hr)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
            tcpConditionalDistancePdf_nonneg hσ hr (mem_Ioi.1 hy).le)
          (Filter.Eventually.of_forall fun _ hy ↦ Ioi_subset_Ioi hr₀ hy)
    _ = 1 := integral_Ioi_tcpConditionalDistancePdf hσ hr

/-! ### 4. Uniform tail lower bound and Gaussian decay bounds with `slotObservationProb` -/

/-- Strict positivity of the uniform tail lower bound constant
`(1 / 2) * (1 - exp (-8 * r₀ ^ 2 / σ ^ 2))` for `0 < σ` and `0 < r₀`. -/
theorem tcpConditionalDistancePdf_tail_lower_bound_pos {σ r₀ : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀) :
    0 < (1 / 2) * (1 - Real.exp (-8 * r₀ ^ 2 / σ ^ 2)) := by
  have hexp : Real.exp (-8 * r₀ ^ 2 / σ ^ 2) < 1 :=
    Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos hσ))
  linarith

private lemma tcpConditionalDistancePdf_tail_lower_bound {σ r₀ x : ℝ}
    (hσ : 0 < σ) (hr₀ : 0 < r₀) (hx : 2 * r₀ < x) :
    (1 / 2) * (1 - Real.exp (-8 * r₀ ^ 2 / σ ^ 2)) ≤
      ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y := by
  have hx_pos : 0 < x := by linarith
  have hsub : Ioi x ⊆ Ioi r₀ := Ioi_subset_Ioi (by linarith)
  let c : ℝ := 1 - Real.exp (-8 * r₀ ^ 2 / σ ^ 2)
  have hc_pos : 0 < c := by
    have : Real.exp (-8 * r₀ ^ 2 / σ ^ 2) < 1 :=
      Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos hσ))
    linarith
  let lower (y : ℝ) := (c / (Real.sqrt (2 * π) * σ)) * Real.exp (-(y - x) ^ 2 / (2 * σ ^ 2))
  have hlower_int : IntegrableOn lower (Ioi x) := by
    exact (((integrable_exp_neg_mul_sq (by positivity : 0 < (2 * σ ^ 2)⁻¹)).comp_sub_right
      x).const_mul (c / (Real.sqrt (2 * π) * σ))).integrableOn.congr_fun
      (fun y _ ↦ by dsimp [lower]; congr 2; ring) measurableSet_Ioi
  have hlower_val : ∫ y in Ioi x, lower y = (1 / 2) * c := by
    have hpre : (fun u : ℝ ↦ u + x) ⁻¹' Ioi x = Ioi (0 : ℝ) := by ext u; simp
    have htr : ∫ y in Ioi x, Real.exp (-(y - x) ^ 2 / (2 * σ ^ 2)) =
        ∫ u in Ioi (0 : ℝ), Real.exp (-(2 * σ ^ 2)⁻¹ * u ^ 2) := by
      have hmp := (measurePreserving_add_right (volume : Measure ℝ) x).setIntegral_preimage_emb
        (MeasurableEquiv.addRight x).measurableEmbedding
        (fun y ↦ Real.exp (-(y - x) ^ 2 / (2 * σ ^ 2))) (Ioi x)
      rw [hpre] at hmp; rw [← hmp]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by congr 1; ring
    have hmul_eq : ∫ y in Ioi x, lower y =
        (c / (Real.sqrt (2 * π) * σ)) * ∫ y in Ioi x, Real.exp (-(y - x) ^ 2 / (2 * σ ^ 2)) :=
      integral_const_mul _ _
    rw [hmul_eq, htr, integral_gaussian_Ioi,
      show π / (2 * σ ^ 2)⁻¹ = (2 * π) * σ ^ 2 by field_simp,
      show Real.sqrt ((2 * π) * σ ^ 2) = Real.sqrt (2 * π) * σ by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]]
    field_simp [(Real.sqrt_pos.2 (by positivity : 0 < 2 * π)).ne', hσ.ne']
  have hpt : ∀ y ∈ Ioi x, lower y ≤ tcpConditionalDistancePdf σ x y := by
    intro y hy
    have hxy : x < y := mem_Ioi.1 hy
    have h_diff : Real.exp (-(y - x) ^ 2 / (2 * σ ^ 2)) -
        Real.exp (-(y + x) ^ 2 / (2 * σ ^ 2)) =
        Real.exp (-(y - x) ^ 2 / (2 * σ ^ 2)) * (1 - Real.exp (-2 * x * y / σ ^ 2)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; field_simp [hσ.ne']; ring
    have hexp_le : Real.exp (-2 * x * y / σ ^ 2) ≤ Real.exp (-8 * r₀ ^ 2 / σ ^ 2) := by
      rw [Real.exp_le_exp, div_le_div_iff_of_pos_right (sq_pos_of_pos hσ)]; nlinarith
    have hc_le : c ≤ 1 - Real.exp (-2 * x * y / σ ^ 2) := by dsimp [c]; linarith
    have h_yx : 1 ≤ y / x := (one_le_div hx_pos).2 hxy.le
    rw [tcpConditionalDistancePdf_def, h_diff]
    calc lower y = (1 * (Real.sqrt (2 * π) * σ)⁻¹) *
            (Real.exp (-(y - x) ^ 2 / (2 * σ ^ 2)) * c) := by dsimp [lower]; ring
      _ ≤ ((y / x) * (Real.sqrt (2 * π) * σ)⁻¹) *
            (Real.exp (-(y - x) ^ 2 / (2 * σ ^ 2)) * (1 - Real.exp (-2 * x * y / σ ^ 2))) := by
          gcongr
      _ = _ := by ring
  calc (1 / 2) * c = ∫ y in Ioi x, lower y := hlower_val.symm
    _ ≤ ∫ y in Ioi x, tcpConditionalDistancePdf σ x y :=
        setIntegral_mono_on hlower_int (integrableOn_tcpConditionalDistancePdf_Ioi hσ hx_pos
          hx_pos.le) measurableSet_Ioi hpt
    _ ≤ ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y :=
        setIntegral_mono_set (integrableOn_tcpConditionalDistancePdf_Ioi hσ hx_pos hr₀.le)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
            tcpConditionalDistancePdf_nonneg hσ hx_pos (hr₀.le.trans (mem_Ioi.1 hy).le))
          (Filter.Eventually.of_forall fun _ hy ↦ hsub hy)

/-- Uniform positive lower bound on the conditional distance tail integral
`∫ y in Ioi r₀, tcpConditionalDistancePdf σ ‖p‖ y` for any parent FC `p : Point3` outside the
exclusion ball (`2 * r₀ < ‖p‖`). -/
theorem tcpConditionalDistancePdf_norm_tail_lower_bound {σ r₀ : ℝ}
    (hσ : 0 < σ) (hr₀ : 0 < r₀) {p : Point3} (hp : 2 * r₀ < ‖p‖) :
    (1 / 2) * (1 - Real.exp (-8 * r₀ ^ 2 / σ ^ 2)) ≤
      ∫ y in Ioi r₀, tcpConditionalDistancePdf σ ‖p‖ y :=
  tcpConditionalDistancePdf_tail_lower_bound hσ hr₀ hp

/-- Gaussian upper bound on `tcpConditionalDistancePdf σ x y` for `0 < σ`, `0 < x`, and `0 ≤ y`. -/
theorem tcpConditionalDistancePdf_le_exp_sub_sq {σ x y : ℝ}
    (hσ : 0 < σ) (hx : 0 < x) (hy : 0 ≤ y) :
    tcpConditionalDistancePdf σ x y ≤
      (y / (Real.sqrt (2 * π) * σ * x)) * Real.exp (-(y - x) ^ 2 / (2 * σ ^ 2)) := by
  rw [tcpConditionalDistancePdf_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith [Real.exp_pos (-(y + x) ^ 2 / (2 * σ ^ 2))]

private lemma measurable_slotObservationProb (r₀ D μ T : ℝ) (L i : ℕ) :
    Measurable (slotObservationProb r₀ D μ T L i) := by
  have hfun : slotObservationProb r₀ D μ T L i = fun d ↦
      Real.exp (-μ * (((L - i + 1 : ℕ) : ℝ) * T)) *
        ((1 / 2) * (TauCeti.Real.erf ((r₀ - d) /
            (2 * Real.sqrt (D * (((L - i + 1 : ℕ) : ℝ) * T)))) +
          TauCeti.Real.erf ((r₀ + d) /
            (2 * Real.sqrt (D * (((L - i + 1 : ℕ) : ℝ) * T))))) +
          (Real.sqrt (D * (((L - i + 1 : ℕ) : ℝ) * T)) / (Real.sqrt π * d)) *
            (Real.exp (-(r₀ + d) ^ 2 / (4 * D * (((L - i + 1 : ℕ) : ℝ) * T))) -
              Real.exp (-(r₀ - d) ^ 2 / (4 * D * (((L - i + 1 : ℕ) : ℝ) * T))))) :=
    funext fun d ↦
      (slotObservationProb_def r₀ D μ T L i d).trans (channelObservationProb_def _ _ _ _ _)
  rw [hfun]; have := TauCeti.Real.continuous_erf.measurable; fun_prop

/-- Uniform Gaussian spatial decay bound on the conditional moment integral
`∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y * slotObservationProb r₀ D μ T L i y ^ m`
for `m ≥ 1` and `2 * r₀ < x`. -/
theorem exists_tcpConditionalDistancePdf_mul_slotObservationProb_pow_bound
    {σ r₀ D μ T : ℝ} {L i m : ℕ}
    (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (hm : 1 ≤ m) :
    ∃ C > 0, ∃ β > 0, ∀ x : ℝ, 2 * r₀ < x →
      IntegrableOn
        (fun y ↦ tcpConditionalDistancePdf σ x y * slotObservationProb r₀ D μ T L i y ^ m)
        (Ioi r₀) ∧
      ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y * slotObservationProb r₀ D μ T L i y ^ m ≤
        C * Real.exp (-β * (x - r₀) ^ 2) := by
  let t : ℝ := (((L - i + 1 : ℕ) : ℝ) * T)
  have ht : 0 < t := by positivity
  let A₀ : ℝ := (r₀ / (4 * Real.sqrt π * Real.sqrt (D * t))) * Real.exp (-μ * t)
  have hA₀_pos : 0 < A₀ := by positivity
  let β : ℝ := min (1 / (4 * σ ^ 2)) (1 / (4 * D * t)) / 2
  have hβ_pos : 0 < β := by positivity
  let b₄ : ℝ := (4 * σ ^ 2)⁻¹
  have hb₄_pos : 0 < b₄ := by positivity
  let H (u : ℝ) := (|u| / (2 * r₀) + 1) * Real.exp (-u ^ 2 / (4 * σ ^ 2))
  have hH_int : Integrable H := by
    have h1 : Integrable (fun u : ℝ ↦ |u| * Real.exp (-u ^ 2 / (4 * σ ^ 2))) :=
      (funext fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        congr 2; dsimp [b₄]; ring :
        (fun u : ℝ ↦ |u| * Real.exp (-u ^ 2 / (4 * σ ^ 2))) =
          fun u ↦ ‖u * Real.exp (-b₄ * u ^ 2)‖) ▸ (integrable_mul_exp_neg_mul_sq hb₄_pos).norm
    have h2 : Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2 / (4 * σ ^ 2))) :=
      (funext fun u ↦ by congr 2; dsimp [b₄]; ring :
        (fun u : ℝ ↦ Real.exp (-u ^ 2 / (4 * σ ^ 2))) = fun u ↦ Real.exp (-b₄ * u ^ 2)) ▸
        integrable_exp_neg_mul_sq hb₄_pos
    rw [show H = fun u ↦ (2 * r₀)⁻¹ * (|u| * Real.exp (-u ^ 2 / (4 * σ ^ 2))) +
        Real.exp (-u ^ 2 / (4 * σ ^ 2)) from funext fun u ↦ by dsimp [H]; ring]
    exact (h1.const_mul (2 * r₀)⁻¹).add h2
  have hIH_pos : 0 < ∫ u : ℝ, H u := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun u ↦ mul_nonneg (by positivity) (Real.exp_pos _).le) hH_int]
    refine ENNReal.zero_lt_top.trans_le ?_
    rw [← Real.volume_univ]
    exact measure_mono fun u _ ↦ ne_of_gt (mul_pos (by positivity) (Real.exp_pos _))
  let K : ℝ := A₀ ^ m / (Real.sqrt (2 * π) * σ)
  have hK_pos : 0 < K := by positivity
  refine ⟨K * ∫ u : ℝ, H u, mul_pos hK_pos hIH_pos, β, hβ_pos, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hbound_pt : ∀ y ∈ Ioi r₀,
      tcpConditionalDistancePdf σ x y * slotObservationProb r₀ D μ T L i y ^ m ≤
        (K * Real.exp (-β * (x - r₀) ^ 2)) * H (y - x) := by
    intro y hy
    have hy_r₀ : r₀ < y := mem_Ioi.1 hy
    have hy_pos : 0 < y := hr₀.trans hy_r₀
    have hpdf := tcpConditionalDistancePdf_le_exp_sub_sq hσ hx_pos hy_pos.le
    have hprob := slotObservationProb_le_exp_sub_sq (μ := μ) (L := L) (i := i) hr₀ hD hT hy_r₀
    have hprob_nn : 0 ≤ slotObservationProb r₀ D μ T L i y :=
      (slotObservationProb_pos hr₀ hD hT hy_pos).le
    have hprob_pow : slotObservationProb r₀ D μ T L i y ^ m ≤
        A₀ ^ m * Real.exp (-(y - r₀) ^ 2 / (4 * D * t)) := by
      have hexp_m : (Real.exp (-(y - r₀) ^ 2 / (4 * D * t))) ^ m ≤
          Real.exp (-(y - r₀) ^ 2 / (4 * D * t)) := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hm_le := le_mul_of_one_le_left
          (by positivity : 0 ≤ (y - r₀) ^ 2 / (4 * D * t)) hm_real
        calc (m : ℝ) * (-(y - r₀) ^ 2 / (4 * D * t))
            = -((m : ℝ) * ((y - r₀) ^ 2 / (4 * D * t))) := by ring
          _ ≤ -((y - r₀) ^ 2 / (4 * D * t)) := neg_le_neg hm_le
          _ = -(y - r₀) ^ 2 / (4 * D * t) := by ring
      calc slotObservationProb r₀ D μ T L i y ^ m
          ≤ (A₀ * Real.exp (-(y - r₀) ^ 2 / (4 * D * t))) ^ m := by
            simpa [t, A₀, mul_assoc] using pow_le_pow_left₀ hprob_nn hprob m
        _ = A₀ ^ m * (Real.exp (-(y - r₀) ^ 2 / (4 * D * t))) ^ m := mul_pow _ _ m
        _ ≤ A₀ ^ m * Real.exp (-(y - r₀) ^ 2 / (4 * D * t)) :=
            mul_le_mul_of_nonneg_left hexp_m (pow_nonneg hA₀_pos.le m)
    have hyx_div : y / x ≤ |y - x| / (2 * r₀) + 1 := by
      have h1 : y ≤ |y - x| + x := by linarith [le_abs_self (y - x)]
      have h2 : y / x ≤ |y - x| / x + 1 := by
        rw [div_le_iff₀ hx_pos, add_mul, one_mul, div_mul_cancel₀ _ hx_pos.ne']; exact h1
      have h3 : |y - x| / x ≤ |y - x| / (2 * r₀) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hx.le
      linarith
    have hexp_split : Real.exp (-(y - x) ^ 2 / (2 * σ ^ 2)) *
        Real.exp (-(y - r₀) ^ 2 / (4 * D * t)) ≤
        Real.exp (-(y - x) ^ 2 / (4 * σ ^ 2)) * Real.exp (-β * (x - r₀) ^ 2) := by
      have hle_sum : (x - r₀) ^ 2 / 2 ≤ (y - r₀) ^ 2 + (y - x) ^ 2 := by
        nlinarith [sq_nonneg (y - (x + r₀) / 2)]
      have hβ1 : 2 * β ≤ 1 / (4 * σ ^ 2) := by
        dsimp [β]; linarith [min_le_left (1 / (4 * σ ^ 2)) (1 / (4 * D * t))]
      have hβ2 : 2 * β ≤ 1 / (4 * D * t) := by
        dsimp [β]; linarith [min_le_right (1 / (4 * σ ^ 2)) (1 / (4 * D * t))]
      have hexp_ineq : β * (x - r₀) ^ 2 ≤
          (y - x) ^ 2 / (4 * σ ^ 2) + (y - r₀) ^ 2 / (4 * D * t) := by
        calc β * (x - r₀) ^ 2 = (2 * β) * ((x - r₀) ^ 2 / 2) := by ring
          _ ≤ (2 * β) * ((y - r₀) ^ 2 + (y - x) ^ 2) :=
              mul_le_mul_of_nonneg_left hle_sum (by positivity)
          _ = (2 * β) * (y - x) ^ 2 + (2 * β) * (y - r₀) ^ 2 := by ring
          _ ≤ (1 / (4 * σ ^ 2)) * (y - x) ^ 2 + (1 / (4 * D * t)) * (y - r₀) ^ 2 := by gcongr
          _ = (y - x) ^ 2 / (4 * σ ^ 2) + (y - r₀) ^ 2 / (4 * D * t) := by ring
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      calc -(y - x) ^ 2 / (2 * σ ^ 2) + -(y - r₀) ^ 2 / (4 * D * t)
          = -(y - x) ^ 2 / (4 * σ ^ 2) -
              ((y - x) ^ 2 / (4 * σ ^ 2) + (y - r₀) ^ 2 / (4 * D * t)) := by ring
        _ ≤ -(y - x) ^ 2 / (4 * σ ^ 2) - β * (x - r₀) ^ 2 := by linarith [hexp_ineq]
        _ = -(y - x) ^ 2 / (4 * σ ^ 2) + -β * (x - r₀) ^ 2 := by ring
    calc tcpConditionalDistancePdf σ x y * slotObservationProb r₀ D μ T L i y ^ m
        ≤ ((y / (Real.sqrt (2 * π) * σ * x)) * Real.exp (-(y - x) ^ 2 / (2 * σ ^ 2))) *
            (A₀ ^ m * Real.exp (-(y - r₀) ^ 2 / (4 * D * t))) :=
          mul_le_mul hpdf hprob_pow (pow_nonneg hprob_nn m) (by positivity)
      _ = (K * (y / x)) *
            (Real.exp (-(y - x) ^ 2 / (2 * σ ^ 2)) * Real.exp (-(y - r₀) ^ 2 / (4 * D * t))) := by
          dsimp [K]; ring
      _ ≤ (K * (|y - x| / (2 * r₀) + 1)) *
            (Real.exp (-(y - x) ^ 2 / (4 * σ ^ 2)) * Real.exp (-β * (x - r₀) ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hyx_div hK_pos.le) hexp_split (by positivity)
            (by positivity)
      _ = (K * Real.exp (-β * (x - r₀) ^ 2)) * H (y - x) := by dsimp [H]; ring
  have hdom_int : Integrable (fun y : ℝ ↦ (K * Real.exp (-β * (x - r₀) ^ 2)) * H (y - x)) :=
    (hH_int.comp_sub_right x).const_mul (K * Real.exp (-β * (x - r₀) ^ 2))
  have hmeas : Measurable
      (fun y : ℝ ↦ tcpConditionalDistancePdf σ x y * slotObservationProb r₀ D μ T L i y ^ m) :=
    ((continuous_tcpConditionalDistancePdf σ x).measurable).mul
      ((measurable_slotObservationProb r₀ D μ T L i).pow_const m)
  have hint_prod : IntegrableOn
      (fun y ↦ tcpConditionalDistancePdf σ x y * slotObservationProb r₀ D μ T L i y ^ m)
      (Ioi r₀) := by
    refine hdom_int.integrableOn.mono' hmeas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg
      (tcpConditionalDistancePdf_nonneg hσ hx_pos (hr₀.le.trans (mem_Ioi.1 hy).le))
      (pow_nonneg (slotObservationProb_pos hr₀ hD hT (hr₀.trans (mem_Ioi.1 hy))).le m))]
    exact hbound_pt y hy
  refine ⟨hint_prod, ?_⟩
  calc ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y * slotObservationProb r₀ D μ T L i y ^ m
      ≤ ∫ y in Ioi r₀, (K * Real.exp (-β * (x - r₀) ^ 2)) * H (y - x) :=
        setIntegral_mono_on hint_prod hdom_int.integrableOn measurableSet_Ioi hbound_pt
    _ ≤ ∫ y : ℝ, (K * Real.exp (-β * (x - r₀) ^ 2)) * H (y - x) :=
        setIntegral_le_integral hdom_int (ae_of_all _ fun y ↦
          mul_nonneg (by positivity) (mul_nonneg (by positivity) (Real.exp_pos _).le))
    _ = (K * ∫ u : ℝ, H u) * Real.exp (-β * (x - r₀) ^ 2) := by
        rw [integral_const_mul, integral_sub_right_eq_self]; ring

/-- Integrability on `(2 * r₀, ∞)` of `x ^ k * (∫ y in Ioi r₀, f_d(y | x) p_{iL}(y)^m dy) /
(∫ y in Ioi r₀, f_d(y | x) dy)^a` for all `k, a : ℕ` and `m ≥ 1`. -/
theorem integrableOn_Ioi_tcpConditionalDistancePdf_mul_slotObservationProb_pow_div
    {σ r₀ D μ T : ℝ} {L i m k a : ℕ}
    (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (hm : 1 ≤ m) :
    IntegrableOn
      (fun x : ℝ ↦
        x ^ k * (∫ y in Ioi r₀,
          tcpConditionalDistancePdf σ x y * slotObservationProb r₀ D μ T L i y ^ m) /
        (∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y) ^ a)
      (Ioi (2 * r₀)) := by
  obtain ⟨C, _, β, hβ_pos, hbound⟩ :=
    exists_tcpConditionalDistancePdf_mul_slotObservationProb_pow_bound
      (μ := μ) (L := L) (i := i) hσ hr₀ hD hT hm
  let δ : ℝ := (1 / 2) * (1 - Real.exp (-8 * r₀ ^ 2 / σ ^ 2))
  have hδ_pos : 0 < δ := tcpConditionalDistancePdf_tail_lower_bound_pos hσ hr₀
  have hnum_meas : Measurable (fun x : ℝ ↦ ∫ y in Ioi r₀,
      tcpConditionalDistancePdf σ x y * slotObservationProb r₀ D μ T L i y ^ m) :=
    ((measurable_tcpConditionalDistancePdf σ).mul
      (((measurable_slotObservationProb r₀ D μ T L i).comp
        measurable_snd).pow_const m)).stronglyMeasurable.integral_prod_right'.measurable
  have hden_meas : Measurable (fun x : ℝ ↦ ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y) :=
    (measurable_tcpConditionalDistancePdf σ).stronglyMeasurable.integral_prod_right'.measurable
  have hf_meas : Measurable (fun x : ℝ ↦
      x ^ k * (∫ y in Ioi r₀,
        tcpConditionalDistancePdf σ x y * slotObservationProb r₀ D μ T L i y ^ m) /
      (∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y) ^ a) :=
    ((measurable_id.pow_const k).mul hnum_meas).div (hden_meas.pow_const a)
  let M : ℝ := C * δ⁻¹ ^ a * 2 ^ k
  have hk_neg : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdom : Integrable (fun x : ℝ ↦ M * ((x - r₀) ^ (k : ℝ) * Real.exp (-β * (x - r₀) ^ 2))) :=
    ((integrable_rpow_mul_exp_neg_mul_sq hβ_pos hk_neg).comp_sub_right r₀).const_mul M
  refine hdom.integrableOn.mono' hf_meas.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx_lt : 2 * r₀ < x := mem_Ioi.1 hx
  have hx_pos : 0 < x := by linarith
  have hxr_pos : 0 < x - r₀ := by linarith
  have htail := tcpConditionalDistancePdf_tail_lower_bound hσ hr₀ hx_lt
  have hnum_nn : 0 ≤ ∫ y in Ioi r₀,
      tcpConditionalDistancePdf σ x y * slotObservationProb r₀ D μ T L i y ^ m :=
    setIntegral_nonneg measurableSet_Ioi fun y hy ↦
      mul_nonneg (tcpConditionalDistancePdf_nonneg hσ hx_pos (hr₀.le.trans (mem_Ioi.1 hy).le))
        (pow_nonneg (slotObservationProb_pos hr₀ hD hT (hr₀.trans (mem_Ioi.1 hy))).le m)
  have hden_pos : 0 < (∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y) ^ a :=
    pow_pos (hδ_pos.trans_le htail) a
  have hden_inv : ((∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y) ^ a)⁻¹ ≤ δ⁻¹ ^ a := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.2 (hδ_pos.trans_le htail).le)
      ((inv_le_inv₀ (hδ_pos.trans_le htail) hδ_pos).2 htail) a
  have hxk : x ^ k ≤ 2 ^ k * (x - r₀) ^ (k : ℝ) := by
    rw [Real.rpow_natCast, ← mul_pow]; exact pow_le_pow_left₀ hx_pos.le (by linarith) k
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (pow_nonneg hx_pos.le k) hnum_nn) hden_pos.le),
    div_eq_mul_inv]
  calc x ^ k * (∫ y in Ioi r₀,
          tcpConditionalDistancePdf σ x y * slotObservationProb r₀ D μ T L i y ^ m) *
          ((∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y) ^ a)⁻¹
      ≤ (2 ^ k * (x - r₀) ^ (k : ℝ)) * (C * Real.exp (-β * (x - r₀) ^ 2)) * (δ⁻¹ ^ a) := by
        gcongr; exact (hbound x hx_lt).2
    _ = M * ((x - r₀) ^ (k : ℝ) * Real.exp (-β * (x - r₀) ^ 2)) := by dsimp [M]; ring

/-- Integrability on `(2 * r₀, ∞)` of `x ^ k * ∫ y in Ioi r₀, f_d(y | x) p_{iL}(y)^m dy`
for every `k : ℕ` and `m ≥ 1`. -/
theorem integrableOn_Ioi_tcpConditionalDistancePdf_mul_slotObservationProb_pow
    {σ r₀ D μ T : ℝ} {L i m k : ℕ}
    (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (hm : 1 ≤ m) :
    IntegrableOn
      (fun x : ℝ ↦ x ^ k * ∫ y in Ioi r₀,
        tcpConditionalDistancePdf σ x y * slotObservationProb r₀ D μ T L i y ^ m)
      (Ioi (2 * r₀)) := by
  simpa using integrableOn_Ioi_tcpConditionalDistancePdf_mul_slotObservationProb_pow_div
    (σ := σ) (r₀ := r₀) (D := D) (μ := μ) (T := T) (L := L) (i := i) (m := m) (k := k) (a := 0)
    hσ hr₀ hD hT hm

/-- Integrability on `(r₀, ∞)` of
`tcpOriginDistancePdf σ y * slotObservationProb r₀ D μ T L i y ^ m` for every `m : ℕ`. -/
theorem integrableOn_Ioi_tcpOriginDistancePdf_mul_slotObservationProb_pow
    {σ r₀ D μ T : ℝ} {L i m : ℕ}
    (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) :
    IntegrableOn
      (fun y ↦ tcpOriginDistancePdf σ y * slotObservationProb r₀ D μ T L i y ^ m)
      (Ioi r₀) := by
  let t : ℝ := (((L - i + 1 : ℕ) : ℝ) * T)
  have hmeas : Measurable
      (fun y ↦ tcpOriginDistancePdf σ y * slotObservationProb r₀ D μ T L i y ^ m) :=
    (measurable_tcpOriginDistancePdf σ).mul
      ((measurable_slotObservationProb r₀ D μ T L i).pow_const m)
  refine ((integrableOn_tcpOriginDistancePdf_Ioi hσ hr₀.le).const_mul
    (Real.exp (-μ * t) ^ m)).mono' hmeas.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy_pos : 0 < y := hr₀.trans (mem_Ioi.1 hy)
  have hprob_pos := slotObservationProb_pos (μ := μ) (L := L) (i := i) hr₀ hD hT hy_pos
  have hprob_le := slotObservationProb_le_exp_neg (μ := μ) (L := L) (i := i) hr₀ hD hT hy_pos
  have hpdf_nn := tcpOriginDistancePdf_nonneg hσ hy_pos.le
  rw [Real.norm_of_nonneg (mul_nonneg hpdf_nn (pow_nonneg hprob_pos.le m))]
  calc tcpOriginDistancePdf σ y * slotObservationProb r₀ D μ T L i y ^ m
      ≤ tcpOriginDistancePdf σ y * Real.exp (-μ * t) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hprob_pos.le hprob_le m) hpdf_nn
    _ = Real.exp (-μ * t) ^ m * tcpOriginDistancePdf σ y := mul_comm _ _

end Papers.arxiv_2208_14213
