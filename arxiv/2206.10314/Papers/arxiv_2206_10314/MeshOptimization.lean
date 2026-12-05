module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joakim Beck, Yang Liu, Erik von Schwerin,
   Raúl Tempone, "Goal-Oriented Adaptive Finite Element Multilevel Monte Carlo with Convergence
   Rates", arXiv:2206.10314, https://arxiv.org/abs/2206.10314, DOI:
   https://doi.org/10.1016/j.cma.2022.115582. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2206_10314.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Optimal Single-Level Mesh Strategies and Quasi-Norm Hierarchy

Formalization of Section 3.1 and Appendix B of Beck, Liu, von Schwerin, and Tempone,
*Goal-Oriented Adaptive Finite Element Multilevel Monte Carlo with Convergence Rates*
(`arXiv:2206.10314`), under standard Lean axioms.

## Main results

- **Appendix B**: `hasDerivAt_meshLagrangianPointwise`, `meshLagrangian_stationary_iff`,
  `optStochAdaptiveMesh_eq_lagrange`, `optStochUniformMesh_eq_lagrange`.
- **Section 3.1 optimal strategies**: bias attainment, closed-form work, samplewise error
  profiles, and global optimality for `optStochAdaptiveMesh`, `optStochUniformMesh`,
  `optDetAdaptiveMesh`, and `optDetUniformMesh`.
- **Section 3.1 quasi-norm hierarchy & scaling factor**:
  `errorDensityQuasiNorm_le_spatialL1QuasiNorm`, `errorDensityQuasiNorm_le_probL1QuasiNorm`,
  `errorDensitySpatialL1QuasiNorm_le_L1Norm`, `errorDensityProbL1QuasiNorm_le_L1Norm`,
  `optMeshWork_hierarchy`, `optMeshWork_eq_of_const_density`,
  `exists_finite_quasiNorm_infinite_L1Norm`, `stochScalingFactor_nonneg`,
  `integral_stochScalingFactor_eq_one`, `variance_stochScalingFactor_eq_coeffOfVariation_sq`.
-/

public section

namespace Papers.arxiv_2206_10314

open MeasureTheory ProbabilityTheory

variable {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω] (ν : Measure D) (μ : Measure Ω)

/-! ### Private Algebraic and Analytic Helpers -/

private lemma rpow_mesh_bias_pt {d p a b r : ℝ} (hd : 0 < d) (hp : 0 < p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    r * ((a ^ (1 / p) / b ^ (1 / p)) * r ^ (-(1 / (p + d)))) ^ p =
      (a / b) * r ^ (d / (p + d)) := by
  have hpd : 0 < p + d := by linarith
  have he : 1 + -(1 / (p + d)) * p = d / (p + d) := by field_simp [hpd.ne']; ring
  rcases eq_or_lt_of_le hr with rfl | _
  · rw [zero_mul, Real.zero_rpow (div_ne_zero hd.ne' hpd.ne'), mul_zero]
  · rw [Real.mul_rpow (div_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _))
        (Real.rpow_nonneg hr _),
      Real.div_rpow (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _), ← Real.rpow_mul ha,
      ← Real.rpow_mul hb, one_div_mul_cancel hp.ne', Real.rpow_one, Real.rpow_one,
      ← Real.rpow_mul hr,
      show r * (a / b * r ^ (-(1 / (p + d)) * p)) = a / b * (r * r ^ (-(1 / (p + d)) * p)) by ring,
      ← Real.rpow_one_add' hr (by rw [he]; exact div_ne_zero hd.ne' hpd.ne'), he]

private lemma rpow_mesh_work_pt {d p a b r : ℝ} (hd : 0 < d) (hp : 0 < p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    ((a ^ (1 / p) / b ^ (1 / p)) * r ^ (-(1 / (p + d)))) ^ (-d) =
      (b ^ (d / p) / a ^ (d / p)) * r ^ (d / (p + d)) := by
  have hpd : 0 < p + d := by linarith
  rcases eq_or_lt_of_le hr with rfl | _
  · rw [Real.zero_rpow (neg_ne_zero.mpr (one_div_ne_zero hpd.ne')), mul_zero,
      Real.zero_rpow (neg_ne_zero.mpr hd.ne'), Real.zero_rpow (div_ne_zero hd.ne' hpd.ne'),
      mul_zero]
  · rw [Real.mul_rpow (div_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _))
        (Real.rpow_nonneg hr _),
      Real.div_rpow (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _), ← Real.rpow_mul ha,
      ← Real.rpow_mul hb, show 1 / p * (-d) = -(d / p) by ring, Real.rpow_neg ha, Real.rpow_neg hb,
      inv_div_inv, ← Real.rpow_mul hr,
      show -(1 / (p + d)) * (-d) = d / (p + d) by field_simp [hpd.ne']]

private lemma rpow_work_combine {d p a b : ℝ} (hd : 0 < d) (hp : 0 < p) (hb : 0 < b) :
    (b ^ (d / p) / a ^ (d / p)) * b = b ^ ((p + d) / p) / a ^ (d / p) := by
  have he : 1 + d / p = (p + d) / p := by field_simp [hp.ne']
  rw [div_mul_eq_mul_div, mul_comm (b ^ (d / p)) b,
    ← Real.rpow_one_add' hb.le (by rw [he]; positivity), he]

private lemma rpow_quasi_to_work {d p a b : ℝ} (hd : 0 < d) (hp : 0 < p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (b ^ ((p + d) / d) / a) ^ (d / p) = b ^ ((p + d) / p) / a ^ (d / p) := by
  rw [Real.div_rpow (Real.rpow_nonneg hb _) ha, ← Real.rpow_mul hb,
    show (p + d) / d * (d / p) = (p + d) / p by field_simp [hd.ne', hp.ne']]

private lemma rpow_lagrange_scale {d p tol J r : ℝ} (hd : 0 < d) (hp : 0 < p)
    (htol : 0 < tol) (hJ : 0 < J) (hr : 0 < r) :
    ((tol / J) ^ ((p + d) / p) * r⁻¹) ^ (1 / (p + d)) =
      (tol ^ (1 / p) / J ^ (1 / p)) * r ^ (-(1 / (p + d))) := by
  have hpd : 0 < p + d := by linarith
  rw [Real.mul_rpow (Real.rpow_nonneg (div_nonneg htol.le hJ.le) _) (inv_nonneg.mpr hr.le),
    ← Real.rpow_mul (div_nonneg htol.le hJ.le),
    show (p + d) / p * (1 / (p + d)) = 1 / p by field_simp [hp.ne', hpd.ne'],
    Real.div_rpow htol.le hJ.le, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]

private lemma rpow_le_weighted_amgm {w₁ w₂ a b α : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hw : w₁ + w₂ = 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 < α) :
    a ^ w₁ * b ^ w₂ ≤ w₁ * α ^ w₂ * a + w₂ * α ^ (-w₁) * b := by
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le
    (mul_nonneg (Real.rpow_nonneg hα.le w₂) ha) (mul_nonneg (Real.rpow_nonneg hα.le (-w₁)) hb) hw
  have hmul : (α ^ w₂ * a) ^ w₁ * (α ^ (-w₁) * b) ^ w₂ = a ^ w₁ * b ^ w₂ := by
    rw [Real.mul_rpow (Real.rpow_nonneg hα.le w₂) ha,
      Real.mul_rpow (Real.rpow_nonneg hα.le (-w₁)) hb,
      ← Real.rpow_mul hα.le, ← Real.rpow_mul hα.le,
      show α ^ (w₂ * w₁) * a ^ w₁ * (α ^ (-w₁ * w₂) * b ^ w₂) =
        (α ^ (w₂ * w₁) * α ^ (-w₁ * w₂)) * (a ^ w₁ * b ^ w₂) by ring,
      ← Real.rpow_add hα, show w₂ * w₁ + -w₁ * w₂ = 0 by ring, Real.rpow_zero, one_mul]
  rw [hmul] at hgm; linarith

private lemma rpow_weighted_amgm_mesh {d p r h α : ℝ} (hd : 0 < d) (hp : 0 < p)
    (hr : 0 ≤ r) (hh : 0 < h) (hα : 0 < α) :
    r ^ (d / (p + d)) ≤
      (p / (p + d)) * α ^ (d / (p + d)) * h ^ (-d) +
        (d / (p + d)) * α ^ (-(p / (p + d))) * (r * h ^ p) := by
  have hpd : 0 < p + d := by linarith
  have hgm := rpow_le_weighted_amgm (div_pos hp hpd) (div_pos hd hpd) (by field_simp [hpd.ne'])
    (Real.rpow_nonneg hh.le (-d)) (mul_nonneg hr (Real.rpow_nonneg hh.le p)) hα
  have hlhs : (h ^ (-d)) ^ (p / (p + d)) * (r * h ^ p) ^ (d / (p + d)) = r ^ (d / (p + d)) := by
    rw [Real.mul_rpow hr (Real.rpow_nonneg hh.le p), ← Real.rpow_mul hh.le, ← Real.rpow_mul hh.le,
      show h ^ (-d * (p / (p + d))) * (r ^ (d / (p + d)) * h ^ (p * (d / (p + d)))) =
        (h ^ (-d * (p / (p + d))) * h ^ (p * (d / (p + d)))) * r ^ (d / (p + d)) by ring,
      ← Real.rpow_add hh, show -d * (p / (p + d)) + p * (d / (p + d)) = 0 by ring,
      Real.rpow_zero, one_mul]
  rwa [hlhs] at hgm

private lemma eq_zero_of_le_mul_rpow {I c w Y : ℝ} (hw : 0 < w) (hI : 0 ≤ I) (hc : c < 1)
    (hY : 0 ≤ Y) (hbound : ∀ α > 0, I ≤ c * α ^ w * Y) : I = 0 := by
  by_contra hIne
  have hI_pos : 0 < I := lt_of_le_of_ne hI (Ne.symm hIne)
  have hstep := hbound ((I / (Y + 1)) ^ (1 / w))
    (Real.rpow_pos_of_pos (div_pos hI_pos (by linarith)) _)
  rw [← Real.rpow_mul (div_nonneg hI_pos.le (by linarith)), one_div_mul_cancel hw.ne',
    Real.rpow_one] at hstep
  have hlt : c * (Y / (Y + 1)) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc.le (div_nonneg hY (by linarith)))
      (by simpa using (div_lt_one (by linarith : (0 : ℝ) < Y + 1)).mpr (by linarith))
  have : c * (I / (Y + 1)) * Y = c * (Y / (Y + 1)) * I := by ring
  nlinarith

private lemma le_rpow_mul_rpow_of_amgm {w₁ w₂ I X Y : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hw : w₁ + w₂ = 1) (hI : 0 ≤ I) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hbound : ∀ α > 0, I ≤ w₁ * α ^ w₂ * X + w₂ * α ^ (-w₁) * Y) :
    I ≤ X ^ w₁ * Y ^ w₂ := by
  rcases eq_or_lt_of_le hX with rfl | hX_pos
  · have hI0 := eq_zero_of_le_mul_rpow hw₁ hI (by linarith : w₂ < 1) hY fun β hβ ↦ by
      have hs := hbound β⁻¹ (inv_pos.mpr hβ)
      rwa [mul_zero, zero_add, Real.inv_rpow hβ.le, ← Real.rpow_neg hβ.le, neg_neg] at hs
    rw [hI0, Real.zero_rpow hw₁.ne', zero_mul]
  · rcases eq_or_lt_of_le hY with rfl | hY_pos
    · have hI0 := eq_zero_of_le_mul_rpow hw₂ hI (by linarith : w₁ < 1) hX_pos.le fun β hβ ↦ by
        have hs := hbound β hβ; rwa [mul_zero, add_zero] at hs
      rw [hI0, Real.zero_rpow hw₂.ne', mul_zero]
    · have hstep := hbound (Y / X) (div_pos hY_pos hX_pos)
      have he1 : 1 + -w₂ = w₁ := by linarith
      have he2 : 1 + -w₁ = w₂ := by linarith
      have ht1 : (Y / X) ^ w₂ * X = X ^ w₁ * Y ^ w₂ := by
        rw [Real.div_rpow hY_pos.le hX_pos.le, div_mul_eq_mul_div, div_eq_mul_inv,
          ← Real.rpow_neg hX_pos.le, mul_assoc,
          ← Real.rpow_one_add' hX_pos.le (by rw [he1]; exact hw₁.ne'), he1, mul_comm]
      have ht2 : (Y / X) ^ (-w₁) * Y = X ^ w₁ * Y ^ w₂ := by
        rw [Real.div_rpow hY_pos.le hX_pos.le, div_mul_eq_mul_div, div_eq_mul_inv,
          ← Real.rpow_neg hX_pos.le, neg_neg, mul_comm (Y ^ (-w₁)) Y,
          ← Real.rpow_one_add' hY_pos.le (by rw [he2]; exact hw₂.ne'), he2, mul_comm]
      calc
        I ≤ w₁ * ((Y / X) ^ w₂ * X) + w₂ * ((Y / X) ^ (-w₁) * Y) := by linarith
        _ = (w₁ + w₂) * (X ^ w₁ * Y ^ w₂) := by rw [ht1, ht2]; ring
        _ = X ^ w₁ * Y ^ w₂ := by rw [hw, one_mul]

private lemma pow_le_work_of_amgm {d p I W B tolBias : ℝ} (hd : 0 < d) (hp : 0 < p)
    (htol : 0 < tolBias) (hI : 0 ≤ I) (hW : 0 ≤ W) (hBtol : B ≤ tolBias)
    (hbound : ∀ α > 0, I ≤ (p / (p + d)) * α ^ (d / (p + d)) * W +
      (d / (p + d)) * α ^ (-(p / (p + d))) * B) :
    I ^ ((p + d) / p) / tolBias ^ (d / p) ≤ W := by
  have hpd : 0 < p + d := by linarith
  have hI_le : I ≤ W ^ (p / (p + d)) * tolBias ^ (d / (p + d)) :=
    le_rpow_mul_rpow_of_amgm (div_pos hp hpd) (div_pos hd hpd) (by field_simp [hpd.ne'])
      hI hW htol.le fun α hα ↦ by
        have hc : 0 ≤ (d / (p + d)) * α ^ (-(p / (p + d))) :=
          mul_nonneg (div_nonneg hd.le hpd.le) (Real.rpow_nonneg hα.le _)
        linarith [hbound α hα, mul_le_mul_of_nonneg_left hBtol hc]
  have hpow := Real.rpow_le_rpow hI hI_le (div_nonneg hpd.le hp.le)
  rw [Real.mul_rpow (Real.rpow_nonneg hW _) (Real.rpow_nonneg htol.le _),
    ← Real.rpow_mul hW, ← Real.rpow_mul htol.le,
    show p / (p + d) * ((p + d) / p) = 1 by field_simp [hp.ne', hpd.ne'],
    show d / (p + d) * ((p + d) / p) = d / p by field_simp [hp.ne', hpd.ne'],
    Real.rpow_one] at hpow
  exact (div_le_iff₀ (Real.rpow_pos_of_pos htol _)).mpr hpow

private lemma integral_rpow_amgm_bound {α : Type*} [MeasurableSpace α] {m : Measure α}
    {d p a : ℝ} {r h : α → ℝ} (hd : 0 < d) (hp : 0 < p) (ha : 0 < a)
    (hr : ∀ z, 0 ≤ r z) (hh : ∀ z, 0 < h z)
    (hr_int : Integrable (fun z ↦ (r z) ^ (d / (p + d))) m)
    (hW_int : Integrable (fun z ↦ (h z) ^ (-d)) m)
    (hB_int : Integrable (fun z ↦ r z * (h z) ^ p) m) :
    ∫ z, (r z) ^ (d / (p + d)) ∂m ≤
      (p / (p + d)) * a ^ (d / (p + d)) * (∫ z, (h z) ^ (-d) ∂m) +
        (d / (p + d)) * a ^ (-(p / (p + d))) * (∫ z, r z * (h z) ^ p ∂m) := by
  calc
    ∫ z, (r z) ^ (d / (p + d)) ∂m
        ≤ ∫ z, ((p / (p + d)) * a ^ (d / (p + d)) * (h z) ^ (-d) +
            (d / (p + d)) * a ^ (-(p / (p + d))) * (r z * (h z) ^ p)) ∂m :=
          integral_mono hr_int ((hW_int.const_mul _).add (hB_int.const_mul _)) fun z ↦
            rpow_weighted_amgm_mesh hd hp (hr z) (hh z) ha
    _ = _ := by
        rw [integral_add (hW_int.const_mul _) (hB_int.const_mul _),
          integral_const_mul, integral_const_mul]

private lemma integrable_rpow_of_integrable {α : Type*} [MeasurableSpace α] {m : Measure α}
    [IsFiniteMeasure m] {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : α → ℝ}
    (hf_nn : ∀ z, 0 ≤ f z) (hf : Integrable f m) :
    Integrable (fun z ↦ (f z) ^ q) m := by
  refine ((integrable_const (1 : ℝ)).add hf).mono'
    ((Real.continuous_rpow_const hq0.le).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf_nn z) q)]
  change (f z) ^ q ≤ 1 + f z
  by_cases h1 : f z ≤ 1
  · have hle := Real.rpow_le_rpow (hf_nn z) h1 hq0.le; rw [Real.one_rpow] at hle; linarith [hf_nn z]
  · push Not at h1
    have hle := Real.rpow_le_rpow_of_exponent_le h1.le hq1.le; rw [Real.rpow_one] at hle; linarith

private lemma integral_rpow_le_rpow_integral {α : Type*} [MeasurableSpace α] {m : Measure α}
    [IsFiniteMeasure m] {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : α → ℝ}
    (hf_nn : ∀ z, 0 ≤ f z) (hf : Integrable f m) :
    ∫ z, (f z) ^ q ∂m ≤ (m.real Set.univ) ^ (1 - q) * (∫ z, f z ∂m) ^ q := by
  refine le_rpow_mul_rpow_of_amgm (by linarith) hq0 (by ring)
    (integral_nonneg fun z ↦ Real.rpow_nonneg (hf_nn z) q) measureReal_nonneg
    (integral_nonneg hf_nn) fun α hα ↦ ?_
  calc
    ∫ z, (f z) ^ q ∂m ≤ ∫ z, ((1 - q) * α ^ q + q * α ^ (-(1 - q)) * f z) ∂m :=
      integral_mono (integrable_rpow_of_integrable hq0 hq1 hf_nn hf)
        ((integrable_const _).add (hf.const_mul _)) fun z ↦ by
          simpa only [Real.one_rpow, one_mul, mul_one] using
            rpow_le_weighted_amgm (by linarith : 0 < 1 - q) hq0 (by ring) zero_le_one (hf_nn z) hα
    _ = (1 - q) * α ^ q * m.real Set.univ + q * α ^ (-(1 - q)) * ∫ z, f z ∂m := by
      rw [integral_add (integrable_const _) (hf.const_mul _),
        integral_const, smul_eq_mul, integral_const_mul]; ring

private lemma rpow_quasi_lift {d p a b c : ℝ} (hd : 0 < d) (hp : 0 < p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hle : a ≤ c ^ (p / (p + d)) * b) :
    (a ^ ((p + d) / d)) ^ (d / p) ≤ (b ^ ((p + d) / d)) ^ (d / p) * c := by
  have hpd : 0 < p + d := by linarith
  have hpow := Real.rpow_le_rpow ha hle (div_nonneg hpd.le hp.le)
  rw [Real.mul_rpow (Real.rpow_nonneg hc _) hb, ← Real.rpow_mul hc,
    show p / (p + d) * ((p + d) / p) = 1 by field_simp [hp.ne', hpd.ne'],
    Real.rpow_one, mul_comm] at hpow
  rwa [← Real.rpow_mul ha, ← Real.rpow_mul hb,
    show (p + d) / d * (d / p) = (p + d) / p by field_simp [hd.ne', hp.ne']]

private lemma pos_of_rpow_pos {x r : ℝ} (hx : 0 ≤ x) (hr : r ≠ 0) (hxr : 0 < x ^ r) : 0 < x :=
  lt_of_le_of_ne hx fun h0 ↦ by rw [← h0, Real.zero_rpow hr] at hxr; exact lt_irrefl 0 hxr

/-! ### Appendix B: Euler--Lagrange Pointwise Optimality -/

/-- Pointwise derivative of the mesh optimization Lagrangian
$t \mapsto t^{-d} + \lambda r t^p$ at $h > 0$. -/
theorem hasDerivAt_meshLagrangianPointwise {h d p lam r : ℝ} (hh : 0 < h) :
    HasDerivAt (fun t : ℝ ↦ t ^ (-d) + lam * r * t ^ p)
      (-d / h ^ (d + 1) + lam * r * p * h ^ (p - 1)) h := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (-d)) (-d / h ^ (d + 1)) h := by
    have hd1 := (hasDerivAt_id h).rpow_const (p := -d) (Or.inl hh.ne')
    rwa [show 1 * (-d) * id h ^ (-d - 1) = -d / h ^ (d + 1) by
      rw [id_eq, one_mul, show -d - 1 = -(d + 1) by ring, Real.rpow_neg hh.le, div_eq_mul_inv]]
      at hd1
  have h2 : HasDerivAt (fun t : ℝ ↦ lam * r * t ^ p) (lam * r * p * h ^ (p - 1)) h := by
    have hp1 := ((hasDerivAt_id h).rpow_const (p := p) (Or.inl hh.ne')).const_mul (lam * r)
    rwa [show lam * r * (1 * p * id h ^ (p - 1)) = lam * r * p * h ^ (p - 1) by
      rw [id_eq]; ring] at hp1
  exact h1.add h2

/-- Stationarity equivalence for the pointwise Euler--Lagrange equation of the mesh Lagrangian:
$-d / h^{d+1} + \lambda r p h^{p-1} = 0 \iff h = (\lambda^{-1} (d / p) r^{-1})^{1/(p+d)}$. -/
theorem meshLagrangian_stationary_iff {d p h lam r : ℝ} (hd : 0 < d) (hp : 0 < p)
    (hh : 0 < h) (hlam : 0 < lam) (hr : 0 < r) :
    -d / h ^ (d + 1) + lam * r * p * h ^ (p - 1) = 0 ↔
      h = ((1 / lam) * (d / p) * r⁻¹) ^ (1 / (p + d)) := by
  have hpd : 0 < p + d := by linarith
  have hhd1 : 0 < h ^ (d + 1) := Real.rpow_pos_of_pos hh (d + 1)
  have hmul : h ^ (p - 1) * h ^ (d + 1) = h ^ (p + d) := by rw [← Real.rpow_add hh]; congr 1; ring
  have hc_pos : 0 < (1 / lam) * (d / p) * r⁻¹ :=
    mul_pos (mul_pos (one_div_pos.mpr hlam) (div_pos hd hp)) (inv_pos.mpr hr)
  constructor
  · intro hstat; rw [neg_div] at hstat
    have h2 : lam * r * p * h ^ (p + d) = d := by
      rw [show lam * r * p * h ^ (p + d) = (lam * r * p * h ^ (p - 1)) * h ^ (d + 1) by
          rw [← hmul]; ring,
        show lam * r * p * h ^ (p - 1) = d / h ^ (d + 1) by linarith, div_mul_cancel₀ d hhd1.ne']
    have hpow : h ^ (p + d) = (1 / lam) * (d / p) * r⁻¹ := by
      field_simp [hlam.ne', hp.ne', hr.ne']; linarith
    rw [← hpow, ← Real.rpow_mul hh.le, mul_one_div_cancel hpd.ne', Real.rpow_one]
  · intro heq
    have hpow : h ^ (p + d) = (1 / lam) * (d / p) * r⁻¹ := by
      rw [heq, ← Real.rpow_mul hc_pos.le, one_div_mul_cancel hpd.ne', Real.rpow_one]
    have h1 : lam * r * p * h ^ (p - 1) = d / h ^ (d + 1) := by
      rw [eq_div_iff hhd1.ne', show lam * r * p * h ^ (p - 1) * h ^ (d + 1) =
        lam * r * p * (h ^ (p - 1) * h ^ (d + 1)) by ring, hmul, hpow]
      field_simp [hlam.ne', hp.ne', hr.ne']
    rw [neg_div]; linarith

/-- Substituting the Lagrange multiplier determined by the bias constraint recovers
`optStochAdaptiveMesh`. -/
theorem optStochAdaptiveMesh_eq_lagrange {d p tolBias : ℝ} {ρ : D → Ω → ℝ} {x : D} {ω : Ω}
    (hd : 0 < d) (hp : 0 < p) (htol : 0 < tolBias)
    (hI : 0 < ∫ x', (∫ ω', (ρ x' ω') ^ (d / (p + d)) ∂μ) ∂ν) (hρ : 0 < ρ x ω) :
    let lam := (d / p) *
      ((∫ x', (∫ ω', (ρ x' ω') ^ (d / (p + d)) ∂μ) ∂ν) / tolBias) ^ ((p + d) / p)
    ((1 / lam) * (d / p) * (ρ x ω)⁻¹) ^ (1 / (p + d)) =
      optStochAdaptiveMesh ν μ d p tolBias ρ x ω := by
  intro lam; set I := ∫ x', (∫ ω', (ρ x' ω') ^ (d / (p + d)) ∂μ) ∂ν
  have hItol : 0 < I / tolBias := div_pos hI htol
  have hsimp : (1 / lam) * (d / p) = (tolBias / I) ^ ((p + d) / p) := by
    rw [show lam = d / p * (I / tolBias) ^ ((p + d) / p) from rfl,
      show 1 / (d / p * (I / tolBias) ^ ((p + d) / p)) * (d / p) =
        ((I / tolBias) ^ ((p + d) / p))⁻¹ by
          field_simp [div_ne_zero hd.ne' hp.ne', (Real.rpow_pos_of_pos hItol _).ne'],
      ← Real.inv_rpow hItol.le, inv_div]
  rw [hsimp, optStochAdaptiveMesh_apply, rpow_lagrange_scale hd hp htol hI hρ]

/-- Substituting the Lagrange multiplier for spatially uniform meshes recovers
`optStochUniformMesh`. -/
theorem optStochUniformMesh_eq_lagrange {d p tolBias : ℝ} {ρ : D → Ω → ℝ} {ω : Ω}
    (hd : 0 < d) (hp : 0 < p) (htol : 0 < tolBias)
    (hA : 0 < ∫ _ : D, (1 : ℝ) ∂ν) (hR : 0 < ∫ x, ρ x ω ∂ν)
    (hJ : 0 < ∫ ω', (∫ x, ρ x ω' ∂ν) ^ (d / (p + d)) ∂μ) :
    let A := ∫ _ : D, (1 : ℝ) ∂ν
    let R := ∫ x, ρ x ω ∂ν
    let lam := (d / p) * A *
      ((∫ ω', (∫ x, ρ x ω' ∂ν) ^ (d / (p + d)) ∂μ) / tolBias) ^ ((p + d) / p)
    ((1 / lam) * (d / p) * (A / R)) ^ (1 / (p + d)) =
      optStochUniformMesh ν μ d p tolBias ρ ω := by
  intro A R lam; set J := ∫ ω', (∫ x, ρ x ω' ∂ν) ^ (d / (p + d)) ∂μ
  have hJtol : 0 < J / tolBias := div_pos hJ htol
  have hsimp : (1 / lam) * (d / p) * (A / R) = (tolBias / J) ^ ((p + d) / p) * R⁻¹ := by
    rw [show lam = d / p * A * (J / tolBias) ^ ((p + d) / p) from rfl,
      show 1 / (d / p * A * (J / tolBias) ^ ((p + d) / p)) * (d / p) * (A / R) =
        ((J / tolBias) ^ ((p + d) / p))⁻¹ * R⁻¹ by
          field_simp [div_ne_zero hd.ne' hp.ne', hA.ne', hR.ne', (Real.rpow_pos_of_pos hJtol _).ne']
          rw [div_mul_eq_div_div, div_self hA.ne'],
      ← Real.inv_rpow hJtol.le, inv_div]
  rw [hsimp, optStochUniformMesh_apply, rpow_lagrange_scale hd hp htol hJ hR]; ring

/-! ### Section 3.1: Optimal Stochastic Adaptive Mesh -/

/-- Samplewise leading-order error estimate for `optStochAdaptiveMesh`. -/
theorem sampleBias_optStochAdaptiveMesh {d p tolBias : ℝ} {ρ : D → Ω → ℝ}
    (hd : 0 < d) (hp : 0 < p) (htol : 0 < tolBias) (hρ : ∀ x ω, 0 ≤ ρ x ω)
    (hI : 0 < ∫ x', (∫ ω', (ρ x' ω') ^ (d / (p + d)) ∂μ) ∂ν) (ω : Ω) :
    ∫ x, ρ x ω * (optStochAdaptiveMesh ν μ d p tolBias ρ x ω) ^ p ∂ν =
      (tolBias / ∫ x', (∫ ω', (ρ x' ω') ^ (d / (p + d)) ∂μ) ∂ν) *
        ∫ x, (ρ x ω) ^ (d / (p + d)) ∂ν := by
  simp_rw [optStochAdaptiveMesh_apply, fun x ↦ rpow_mesh_bias_pt hd hp htol.le hI.le (hρ x ω),
    integral_const_mul]

/-- The optimal stochastic adaptive mesh attains the prescribed bias tolerance `tolBias`. -/
theorem meshBiasModel_optStochAdaptiveMesh {d p tolBias : ℝ} {ρ : D → Ω → ℝ}
    (hd : 0 < d) (hp : 0 < p) (htol : 0 < tolBias) (hρ : ∀ x ω, 0 ≤ ρ x ω)
    (hI : 0 < ∫ x', (∫ ω', (ρ x' ω') ^ (d / (p + d)) ∂μ) ∂ν) :
    meshBiasModel ν μ p ρ (optStochAdaptiveMesh ν μ d p tolBias ρ) = tolBias := by
  rw [meshBiasModel_apply]
  simp_rw [optStochAdaptiveMesh_apply, fun x ω ↦ rpow_mesh_bias_pt hd hp htol.le hI.le (hρ x ω),
    integral_const_mul]
  exact div_mul_cancel₀ tolBias hI.ne'

/-- Intermediate closed form for the expected work of `optStochAdaptiveMesh`. -/
theorem meshWorkModel_optStochAdaptiveMesh_eq {d p tolBias : ℝ} {ρ : D → Ω → ℝ}
    (hd : 0 < d) (hp : 0 < p) (htol : 0 < tolBias) (hρ : ∀ x ω, 0 ≤ ρ x ω)
    (hI : 0 < ∫ x', (∫ ω', (ρ x' ω') ^ (d / (p + d)) ∂μ) ∂ν) :
    meshWorkModel ν μ d (optStochAdaptiveMesh ν μ d p tolBias ρ) =
      (∫ x, (∫ ω, (ρ x ω) ^ (d / (p + d)) ∂μ) ∂ν) ^ ((p + d) / p) / tolBias ^ (d / p) := by
  rw [meshWorkModel_apply]
  simp_rw [optStochAdaptiveMesh_apply, fun x ω ↦ rpow_mesh_work_pt hd hp htol.le hI.le (hρ x ω),
    integral_const_mul]
  exact rpow_work_combine hd hp hI

/-- Expected work of `optStochAdaptiveMesh` in terms of `errorDensityQuasiNorm`. -/
theorem meshWorkModel_optStochAdaptiveMesh {d p tolBias : ℝ} {ρ : D → Ω → ℝ}
    (hd : 0 < d) (hp : 0 < p) (htol : 0 < tolBias) (hρ : ∀ x ω, 0 ≤ ρ x ω)
    (hI : 0 < ∫ x', (∫ ω', (ρ x' ω') ^ (d / (p + d)) ∂μ) ∂ν) :
    meshWorkModel ν μ d (optStochAdaptiveMesh ν μ d p tolBias ρ) =
      (errorDensityQuasiNorm ν μ d p ρ / tolBias) ^ (d / p) := by
  rw [meshWorkModel_optStochAdaptiveMesh_eq ν μ hd hp htol hρ hI, errorDensityQuasiNorm_apply]
  simp_rw [fun x ω ↦ abs_of_nonneg (hρ x ω)]
  exact (rpow_quasi_to_work hd hp htol.le hI.le).symm

/-- Global optimality of `optStochAdaptiveMesh` among strictly positive stochastic adaptive
mesh functions satisfying the bias constraint. -/
theorem meshWorkModel_optStochAdaptiveMesh_le {d p tolBias : ℝ} {ρ h : D → Ω → ℝ}
    (hd : 0 < d) (hp : 0 < p) (htol : 0 < tolBias) (hρ : ∀ x ω, 0 ≤ ρ x ω)
    (hI : 0 < ∫ x', (∫ ω', (ρ x' ω') ^ (d / (p + d)) ∂μ) ∂ν) (hh : ∀ x ω, 0 < h x ω)
    (hρ_int_ω : ∀ x, Integrable (fun ω ↦ (ρ x ω) ^ (d / (p + d))) μ)
    (hρ_int_x : Integrable (fun x ↦ ∫ ω, (ρ x ω) ^ (d / (p + d)) ∂μ) ν)
    (hW_int_ω : ∀ x, Integrable (fun ω ↦ (h x ω) ^ (-d)) μ)
    (hW_int_x : Integrable (fun x ↦ ∫ ω, (h x ω) ^ (-d) ∂μ) ν)
    (hB_int_ω : ∀ x, Integrable (fun ω ↦ ρ x ω * (h x ω) ^ p) μ)
    (hB_int_x : Integrable (fun x ↦ ∫ ω, ρ x ω * (h x ω) ^ p ∂μ) ν)
    (hbias : meshBiasModel ν μ p ρ h ≤ tolBias) :
    meshWorkModel ν μ d (optStochAdaptiveMesh ν μ d p tolBias ρ) ≤ meshWorkModel ν μ d h := by
  rw [meshWorkModel_optStochAdaptiveMesh_eq ν μ hd hp htol hρ hI]
  refine pow_le_work_of_amgm hd hp htol hI.le
    (by rw [meshWorkModel_apply]; exact integral_nonneg fun x ↦ integral_nonneg fun ω ↦
      Real.rpow_nonneg (hh x ω).le _) hbias fun α hα ↦ ?_
  calc
    ∫ x, (∫ ω, (ρ x ω) ^ (d / (p + d)) ∂μ) ∂ν
        ≤ ∫ x, ((p / (p + d)) * α ^ (d / (p + d)) * (∫ ω, (h x ω) ^ (-d) ∂μ) +
            (d / (p + d)) * α ^ (-(p / (p + d))) * (∫ ω, ρ x ω * (h x ω) ^ p ∂μ)) ∂ν :=
          integral_mono hρ_int_x ((hW_int_x.const_mul _).add (hB_int_x.const_mul _)) fun x ↦
            integral_rpow_amgm_bound hd hp hα (hρ x) (hh x) (hρ_int_ω x) (hW_int_ω x) (hB_int_ω x)
    _ = _ := by
        rw [integral_add (hW_int_x.const_mul _) (hB_int_x.const_mul _),
          integral_const_mul, integral_const_mul, meshWorkModel_apply, meshBiasModel_apply]

/-! ### Section 3.1: Optimal Stochastic Uniform Mesh -/

/-- Samplewise leading-order error estimate for `optStochUniformMesh`. -/
theorem sampleBias_optStochUniformMesh {d p tolBias : ℝ} {ρ : D → Ω → ℝ}
    (hd : 0 < d) (hp : 0 < p) (htol : 0 < tolBias) (hρ : ∀ x ω, 0 ≤ ρ x ω)
    (hJ : 0 < ∫ ω', (∫ x, ρ x ω' ∂ν) ^ (d / (p + d)) ∂μ) (ω : Ω) :
    (optStochUniformMesh ν μ d p tolBias ρ ω) ^ p * (∫ x, ρ x ω ∂ν) =
      (tolBias / ∫ ω', (∫ x, ρ x ω' ∂ν) ^ (d / (p + d)) ∂μ) *
        (∫ x, ρ x ω ∂ν) ^ (d / (p + d)) := by
  rw [show optStochUniformMesh ν μ d p tolBias ρ ω =
      (tolBias ^ (1 / p) / (∫ ω', (∫ x, ρ x ω' ∂ν) ^ (d / (p + d)) ∂μ) ^ (1 / p)) *
        (∫ x, ρ x ω ∂ν) ^ (-(1 / (p + d))) by rw [optStochUniformMesh_apply]; ring,
    mul_comm, rpow_mesh_bias_pt hd hp htol.le hJ.le (integral_nonneg fun x ↦ hρ x ω)]

/-- The optimal stochastic uniform mesh attains the prescribed bias tolerance `tolBias`. -/
theorem meshBiasModel_optStochUniformMesh [SFinite ν] [SFinite μ]
    {d p tolBias : ℝ} {ρ : D → Ω → ℝ} (hd : 0 < d) (hp : 0 < p) (htol : 0 < tolBias)
    (hρ : ∀ x ω, 0 ≤ ρ x ω) (hJ : 0 < ∫ ω', (∫ x, ρ x ω' ∂ν) ^ (d / (p + d)) ∂μ)
    (hint : Integrable (Function.uncurry fun x ω ↦
      ρ x ω * (optStochUniformMesh ν μ d p tolBias ρ ω) ^ p) (ν.prod μ)) :
    meshBiasModel ν μ p ρ (fun _ ω ↦ optStochUniformMesh ν μ d p tolBias ρ ω) = tolBias := by
  rw [meshBiasModel_apply, integral_integral_swap hint]
  simp_rw [integral_mul_const, mul_comm (∫ x, ρ x _ ∂ν),
    fun ω ↦ sampleBias_optStochUniformMesh ν μ hd hp htol hρ hJ ω, integral_const_mul]
  exact div_mul_cancel₀ tolBias hJ.ne'

/-- Intermediate closed form for the expected work of `optStochUniformMesh`. -/
theorem meshWorkModel_optStochUniformMesh_eq {d p tolBias : ℝ} {ρ : D → Ω → ℝ}
    (hd : 0 < d) (hp : 0 < p) (htol : 0 < tolBias) (hρ : ∀ x ω, 0 ≤ ρ x ω)
    (hJ : 0 < ∫ ω', (∫ x, ρ x ω' ∂ν) ^ (d / (p + d)) ∂μ) :
    meshWorkModel ν μ d (fun _ ω ↦ optStochUniformMesh ν μ d p tolBias ρ ω) =
      ((∫ ω', (∫ x, ρ x ω' ∂ν) ^ (d / (p + d)) ∂μ) ^ ((p + d) / p) / tolBias ^ (d / p)) *
        ∫ _ : D, (1 : ℝ) ∂ν := by
  rw [meshWorkModel_apply, integral_const, integral_const, smul_eq_mul, smul_eq_mul, mul_one,
    mul_comm]
  congr 1
  simp_rw [fun ω ↦ show (optStochUniformMesh ν μ d p tolBias ρ ω) ^ (-d) =
      ((∫ ω', (∫ x, ρ x ω' ∂ν) ^ (d / (p + d)) ∂μ) ^ (d / p) / tolBias ^ (d / p)) *
        (∫ x, ρ x ω ∂ν) ^ (d / (p + d)) by
      rw [show optStochUniformMesh ν μ d p tolBias ρ ω =
        (tolBias ^ (1 / p) / (∫ ω', (∫ x, ρ x ω' ∂ν) ^ (d / (p + d)) ∂μ) ^ (1 / p)) *
          (∫ x, ρ x ω ∂ν) ^ (-(1 / (p + d))) by rw [optStochUniformMesh_apply]; ring,
        rpow_mesh_work_pt hd hp htol.le hJ.le (integral_nonneg fun x ↦ hρ x ω)],
    integral_const_mul]
  exact rpow_work_combine hd hp hJ

/-- Expected work of `optStochUniformMesh` in terms of `errorDensitySpatialL1QuasiNorm`. -/
theorem meshWorkModel_optStochUniformMesh {d p tolBias : ℝ} {ρ : D → Ω → ℝ}
    (hd : 0 < d) (hp : 0 < p) (htol : 0 < tolBias) (hρ : ∀ x ω, 0 ≤ ρ x ω)
    (hJ : 0 < ∫ ω', (∫ x, ρ x ω' ∂ν) ^ (d / (p + d)) ∂μ) :
    meshWorkModel ν μ d (fun _ ω ↦ optStochUniformMesh ν μ d p tolBias ρ ω) =
      (errorDensitySpatialL1QuasiNorm ν μ d p ρ / tolBias) ^ (d / p) *
        ∫ _ : D, (1 : ℝ) ∂ν := by
  rw [meshWorkModel_optStochUniformMesh_eq ν μ hd hp htol hρ hJ,
    errorDensitySpatialL1QuasiNorm_apply]
  simp_rw [fun x ω ↦ abs_of_nonneg (hρ x ω)]
  rw [rpow_quasi_to_work hd hp htol.le hJ.le]

/-- Global optimality of `optStochUniformMesh` among strictly positive spatially uniform
stochastic mesh functions satisfying the bias constraint. -/
theorem meshWorkModel_optStochUniformMesh_le [SFinite ν] [SFinite μ]
    {d p tolBias : ℝ} {ρ : D → Ω → ℝ} {h : Ω → ℝ}
    (hd : 0 < d) (hp : 0 < p) (htol : 0 < tolBias) (hρ : ∀ x ω, 0 ≤ ρ x ω)
    (hJ : 0 < ∫ ω', (∫ x, ρ x ω' ∂ν) ^ (d / (p + d)) ∂μ) (hh : ∀ ω, 0 < h ω)
    (hJ_int : Integrable (fun ω ↦ (∫ x, ρ x ω ∂ν) ^ (d / (p + d))) μ)
    (hW_int : Integrable (fun ω ↦ (h ω) ^ (-d)) μ)
    (hB_prod : Integrable (Function.uncurry fun x ω ↦ ρ x ω * (h ω) ^ p) (ν.prod μ))
    (hbias : meshBiasModel ν μ p ρ (fun _ ω ↦ h ω) ≤ tolBias) :
    meshWorkModel ν μ d (fun _ ω ↦ optStochUniformMesh ν μ d p tolBias ρ ω) ≤
      meshWorkModel ν μ d (fun _ ω ↦ h ω) := by
  rw [meshWorkModel_optStochUniformMesh_eq ν μ hd hp htol hρ hJ, meshWorkModel_apply,
    integral_const, integral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_comm (ν.real Set.univ)]
  refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
  have hB_swap : ∫ ω, (∫ x, ρ x ω ∂ν) * (h ω) ^ p ∂μ ≤ tolBias := by
    rw [meshBiasModel_apply, integral_integral_swap hB_prod] at hbias
    simpa only [integral_mul_const] using hbias
  have hB_int : Integrable (fun ω ↦ (∫ x, ρ x ω ∂ν) * (h ω) ^ p) μ := by
    have h1 := hB_prod.integral_prod_right
    rwa [show (fun ω ↦ ∫ x, (Function.uncurry fun x ω ↦ ρ x ω * (h ω) ^ p) (x, ω) ∂ν) =
      fun ω ↦ (∫ x, ρ x ω ∂ν) * (h ω) ^ p by
        ext ω; dsimp only [Function.uncurry]; exact integral_mul_const _ _] at h1
  exact pow_le_work_of_amgm hd hp htol hJ.le
    (integral_nonneg fun ω ↦ Real.rpow_nonneg (hh ω).le _) hB_swap fun α hα ↦
      integral_rpow_amgm_bound hd hp hα (fun ω ↦ integral_nonneg fun x ↦ hρ x ω) hh
        hJ_int hW_int hB_int

/-! ### Section 3.1: Optimal Deterministic Adaptive and Uniform Meshes -/

/-- The optimal deterministic adaptive mesh attains the prescribed bias tolerance `tolBias`. -/
theorem meshBiasModel_optDetAdaptiveMesh {d p tolBias : ℝ} {ρ : D → Ω → ℝ}
    (hd : 0 < d) (hp : 0 < p) (htol : 0 < tolBias) (hρ : ∀ x ω, 0 ≤ ρ x ω)
    (hK : 0 < ∫ x', (∫ ω, ρ x' ω ∂μ) ^ (d / (p + d)) ∂ν) :
    meshBiasModel ν μ p ρ (fun x _ ↦ optDetAdaptiveMesh ν μ d p tolBias ρ x) = tolBias := by
  rw [meshBiasModel_apply]
  simp_rw [fun x ↦ show ∫ ω, ρ x ω * (optDetAdaptiveMesh ν μ d p tolBias ρ x) ^ p ∂μ =
      (tolBias / ∫ x', (∫ ω, ρ x' ω ∂μ) ^ (d / (p + d)) ∂ν) * (∫ ω, ρ x ω ∂μ) ^ (d / (p + d)) by
      rw [integral_mul_const, optDetAdaptiveMesh_apply,
        rpow_mesh_bias_pt hd hp htol.le hK.le (integral_nonneg fun ω ↦ hρ x ω)],
    integral_const_mul]
  exact div_mul_cancel₀ tolBias hK.ne'

/-- Expected work of `optDetAdaptiveMesh` in terms of `errorDensityProbL1QuasiNorm`. -/
theorem meshWorkModel_optDetAdaptiveMesh [IsProbabilityMeasure μ]
    {d p tolBias : ℝ} {ρ : D → Ω → ℝ} (hd : 0 < d) (hp : 0 < p) (htol : 0 < tolBias)
    (hρ : ∀ x ω, 0 ≤ ρ x ω) (hK : 0 < ∫ x', (∫ ω, ρ x' ω ∂μ) ^ (d / (p + d)) ∂ν) :
    meshWorkModel ν μ d (fun x _ ↦ optDetAdaptiveMesh ν μ d p tolBias ρ x) =
      (errorDensityProbL1QuasiNorm ν μ d p ρ / tolBias) ^ (d / p) := by
  rw [meshWorkModel_apply, errorDensityProbL1QuasiNorm_apply]
  simp_rw [fun x ↦ show ∫ _ : Ω, (optDetAdaptiveMesh ν μ d p tolBias ρ x) ^ (-d) ∂μ =
      ((∫ x', (∫ ω, ρ x' ω ∂μ) ^ (d / (p + d)) ∂ν) ^ (d / p) / tolBias ^ (d / p)) *
        (∫ ω, ρ x ω ∂μ) ^ (d / (p + d)) by
      rw [integral_const, probReal_univ, one_smul, optDetAdaptiveMesh_apply,
        rpow_mesh_work_pt hd hp htol.le hK.le (integral_nonneg fun ω ↦ hρ x ω)],
    integral_const_mul, fun x ω ↦ abs_of_nonneg (hρ x ω)]
  rw [rpow_work_combine hd hp hK, rpow_quasi_to_work hd hp htol.le hK.le]

/-- Global optimality of `optDetAdaptiveMesh` among strictly positive deterministic adaptive
mesh functions satisfying the bias constraint. -/
theorem meshWorkModel_optDetAdaptiveMesh_le [IsProbabilityMeasure μ]
    {d p tolBias : ℝ} {ρ : D → Ω → ℝ} {h : D → ℝ}
    (hd : 0 < d) (hp : 0 < p) (htol : 0 < tolBias) (hρ : ∀ x ω, 0 ≤ ρ x ω)
    (hK : 0 < ∫ x', (∫ ω, ρ x' ω ∂μ) ^ (d / (p + d)) ∂ν) (hh : ∀ x, 0 < h x)
    (hK_int : Integrable (fun x ↦ (∫ ω, ρ x ω ∂μ) ^ (d / (p + d))) ν)
    (hW_int : Integrable (fun x ↦ (h x) ^ (-d)) ν)
    (hB_int : Integrable (fun x ↦ (∫ ω, ρ x ω ∂μ) * (h x) ^ p) ν)
    (hbias : meshBiasModel ν μ p ρ (fun x _ ↦ h x) ≤ tolBias) :
    meshWorkModel ν μ d (fun x _ ↦ optDetAdaptiveMesh ν μ d p tolBias ρ x) ≤
      meshWorkModel ν μ d (fun x _ ↦ h x) := by
  rw [meshWorkModel_optDetAdaptiveMesh ν μ hd hp htol hρ hK, errorDensityProbL1QuasiNorm_apply]
  simp_rw [fun x ω ↦ abs_of_nonneg (hρ x ω)]
  rw [rpow_quasi_to_work hd hp htol.le hK.le, meshWorkModel_apply]
  simp_rw [integral_const, probReal_univ, one_smul]
  rw [meshBiasModel_apply] at hbias; simp_rw [integral_mul_const] at hbias
  exact pow_le_work_of_amgm hd hp htol hK.le
    (integral_nonneg fun x ↦ Real.rpow_nonneg (hh x).le _) hbias fun α hα ↦
      integral_rpow_amgm_bound hd hp hα (fun x ↦ integral_nonneg fun ω ↦ hρ x ω) hh
        hK_int hW_int hB_int

/-- The optimal deterministic uniform mesh attains the prescribed bias tolerance `tolBias`. -/
theorem meshBiasModel_optDetUniformMesh {p tolBias : ℝ} {ρ : D → Ω → ℝ}
    (hp : 0 < p) (htol : 0 < tolBias) (hL : 0 < ∫ x, (∫ ω, ρ x ω ∂μ) ∂ν) :
    meshBiasModel ν μ p ρ (fun _ _ ↦ optDetUniformMesh ν μ p tolBias ρ) = tolBias := by
  rw [meshBiasModel_apply]; simp_rw [integral_mul_const]
  rw [optDetUniformMesh_apply, ← Real.rpow_mul (div_nonneg htol.le hL.le),
    one_div_mul_cancel hp.ne', Real.rpow_one]
  exact mul_div_cancel₀ tolBias hL.ne'

/-- Expected work of `optDetUniformMesh` in terms of `errorDensityL1Norm`. -/
theorem meshWorkModel_optDetUniformMesh [IsProbabilityMeasure μ]
    {d p tolBias : ℝ} {ρ : D → Ω → ℝ} (htol : 0 < tolBias) (hρ : ∀ x ω, 0 ≤ ρ x ω)
    (hL : 0 < ∫ x, (∫ ω, ρ x ω ∂μ) ∂ν) :
    meshWorkModel ν μ d (fun _ _ ↦ optDetUniformMesh ν μ p tolBias ρ) =
      (errorDensityL1Norm ν μ ρ / tolBias) ^ (d / p) * ∫ _ : D, (1 : ℝ) ∂ν := by
  rw [meshWorkModel_apply]; simp_rw [integral_const, probReal_univ, one_smul]
  rw [smul_eq_mul, smul_eq_mul, mul_one, mul_comm (ν.real Set.univ)]; congr 1
  rw [optDetUniformMesh_apply, errorDensityL1Norm_apply]; simp_rw [fun x ω ↦ abs_of_nonneg (hρ x ω)]
  rw [← Real.rpow_mul (div_nonneg htol.le hL.le), show 1 / p * (-d) = -(d / p) by ring,
    Real.rpow_neg (div_nonneg htol.le hL.le), ← Real.inv_rpow (div_nonneg htol.le hL.le), inv_div]

/-- Global optimality of `optDetUniformMesh` among strictly positive constant mesh sizes
satisfying the bias constraint. -/
theorem meshWorkModel_optDetUniformMesh_le [IsProbabilityMeasure μ]
    {d p tolBias h : ℝ} {ρ : D → Ω → ℝ}
    (hd : 0 < d) (hp : 0 < p) (hL : 0 < ∫ x, (∫ ω, ρ x ω ∂μ) ∂ν) (hh : 0 < h)
    (hbias : meshBiasModel ν μ p ρ (fun _ _ ↦ h) ≤ tolBias) :
    meshWorkModel ν μ d (fun _ _ ↦ optDetUniformMesh ν μ p tolBias ρ) ≤
      meshWorkModel ν μ d (fun _ _ ↦ h) := by
  rw [meshBiasModel_apply] at hbias; simp_rw [integral_mul_const] at hbias
  have hh_le : h ≤ optDetUniformMesh ν μ p tolBias ρ := by
    rw [optDetUniformMesh_apply]
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hh.le p) ((le_div_iff₀' hL).mpr hbias)
      (one_div_nonneg.mpr hp.le)
    rwa [← Real.rpow_mul hh.le, mul_one_div_cancel hp.ne', Real.rpow_one] at hpow
  rw [meshWorkModel_apply, meshWorkModel_apply]
  simp_rw [integral_const, probReal_univ, one_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hh hh_le (by linarith))
    measureReal_nonneg

/-! ### Section 3.1: Jensen Quasi-Norm Hierarchy, Constant Density, and Singularity Separation -/

/-- First Jensen inequality in the quasi-norm hierarchy: joint $L^{d/(p+d)}$ quasi-norm is
bounded by the spatial-$L^1$ stochastic-$L^{d/(p+d)}$ quasi-norm times the domain measure. -/
theorem errorDensityQuasiNorm_le_spatialL1QuasiNorm [IsFiniteMeasure ν] [SFinite μ]
    {d p : ℝ} {ρ : D → Ω → ℝ} (hd : 0 < d) (hp : 0 < p)
    (h_int_ν : ∀ᵐ ω ∂μ, Integrable (fun x ↦ |ρ x ω|) ν)
    (hq_prod : Integrable (Function.uncurry fun x ω ↦ |ρ x ω| ^ (d / (p + d))) (ν.prod μ))
    (h_rhs : Integrable (fun ω ↦ (∫ x, |ρ x ω| ∂ν) ^ (d / (p + d))) μ) :
    errorDensityQuasiNorm ν μ d p ρ ^ (d / p) ≤
      errorDensitySpatialL1QuasiNorm ν μ d p ρ ^ (d / p) * ∫ _ : D, (1 : ℝ) ∂ν := by
  have hpd : 0 < p + d := by linarith
  rw [errorDensityQuasiNorm_apply, errorDensitySpatialL1QuasiNorm_apply,
    integral_const, smul_eq_mul, mul_one]
  refine rpow_quasi_lift hd hp
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) _)
    measureReal_nonneg ?_
  rw [integral_integral_swap hq_prod, ← integral_const_mul]
  refine integral_mono_ae hq_prod.integral_prod_right (h_rhs.const_mul _) ?_
  filter_upwards [h_int_ν] with ω hω
  simpa only [show 1 - d / (p + d) = p / (p + d) by field_simp [hpd.ne']; ring] using
    integral_rpow_le_rpow_integral (div_pos hd hpd) ((div_lt_one hpd).mpr (by linarith))
      (fun x ↦ abs_nonneg (ρ x ω)) hω

/-- Second Jensen inequality in the quasi-norm hierarchy: joint $L^{d/(p+d)}$ quasi-norm is
bounded by the probability-$L^1$ spatial-$L^{d/(p+d)}$ quasi-norm. -/
theorem errorDensityQuasiNorm_le_probL1QuasiNorm [IsProbabilityMeasure μ]
    {d p : ℝ} {ρ : D → Ω → ℝ} (hd : 0 < d) (hp : 0 < p)
    (h_int_μ : ∀ᵐ x ∂ν, Integrable (fun ω ↦ |ρ x ω|) μ)
    (h_lhs : Integrable (fun x ↦ ∫ ω, |ρ x ω| ^ (d / (p + d)) ∂μ) ν)
    (h_rhs : Integrable (fun x ↦ (∫ ω, |ρ x ω| ∂μ) ^ (d / (p + d))) ν) :
    errorDensityQuasiNorm ν μ d p ρ ^ (d / p) ≤
      errorDensityProbL1QuasiNorm ν μ d p ρ ^ (d / p) := by
  have hpd : 0 < p + d := by linarith
  rw [errorDensityQuasiNorm_apply, errorDensityProbL1QuasiNorm_apply,
    ← mul_one (((∫ x, (∫ ω, |ρ x ω| ∂μ) ^ (d / (p + d)) ∂ν) ^ ((p + d) / d)) ^ (d / p))]
  refine rpow_quasi_lift hd hp
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) _)
    zero_le_one ?_
  rw [Real.one_rpow, one_mul]; refine integral_mono_ae h_lhs h_rhs ?_
  filter_upwards [h_int_μ] with x hx
  simpa only [probReal_univ, Real.one_rpow, one_mul] using
    integral_rpow_le_rpow_integral (div_pos hd hpd) ((div_lt_one hpd).mpr (by linarith))
      (fun ω ↦ abs_nonneg (ρ x ω)) hx

/-- Third Jensen inequality in the quasi-norm hierarchy: spatial-$L^1$ stochastic-$L^{d/(p+d)}$
quasi-norm is bounded by the joint $L^1$ norm. -/
theorem errorDensitySpatialL1QuasiNorm_le_L1Norm [SFinite ν] [IsProbabilityMeasure μ]
    {d p : ℝ} {ρ : D → Ω → ℝ} (hd : 0 < d) (hp : 0 < p)
    (h_prod : Integrable (Function.uncurry fun x ω ↦ |ρ x ω|) (ν.prod μ)) :
    errorDensitySpatialL1QuasiNorm ν μ d p ρ ^ (d / p) * ∫ _ : D, (1 : ℝ) ∂ν ≤
      errorDensityL1Norm ν μ ρ ^ (d / p) * ∫ _ : D, (1 : ℝ) ∂ν := by
  have hpd : 0 < p + d := by linarith
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ zero_le_one)
  have hL_nn : 0 ≤ errorDensityL1Norm ν μ ρ := by
    rw [errorDensityL1Norm_apply]
    exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have hlift := rpow_quasi_lift hd hp
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) _)
    (Real.rpow_nonneg hL_nn _) zero_le_one (by
      rw [Real.one_rpow, one_mul]
      have hjen := integral_rpow_le_rpow_integral (div_pos hd hpd)
        ((div_lt_one hpd).mpr (by linarith)) (fun ω ↦ integral_nonneg fun x ↦ abs_nonneg (ρ x ω))
        h_prod.integral_prod_right
      rwa [probReal_univ, Real.one_rpow, one_mul, ← integral_integral_swap h_prod,
        ← errorDensityL1Norm_apply] at hjen)
  rw [errorDensitySpatialL1QuasiNorm_apply]
  rwa [← Real.rpow_mul hL_nn, show d / (p + d) * ((p + d) / d) = 1 by field_simp [hd.ne', hpd.ne'],
    Real.rpow_one, mul_one] at hlift

/-- Fourth Jensen inequality in the quasi-norm hierarchy: probability-$L^1$ spatial-$L^{d/(p+d)}$
quasi-norm is bounded by the joint $L^1$ norm times the domain measure. -/
theorem errorDensityProbL1QuasiNorm_le_L1Norm [IsFiniteMeasure ν]
    {d p : ℝ} {ρ : D → Ω → ℝ} (hd : 0 < d) (hp : 0 < p)
    (h_int_ν : Integrable (fun x ↦ ∫ ω, |ρ x ω| ∂μ) ν) :
    errorDensityProbL1QuasiNorm ν μ d p ρ ^ (d / p) ≤
      errorDensityL1Norm ν μ ρ ^ (d / p) * ∫ _ : D, (1 : ℝ) ∂ν := by
  have hpd : 0 < p + d := by linarith
  have hL_nn : 0 ≤ errorDensityL1Norm ν μ ρ := by
    rw [errorDensityL1Norm_apply]
    exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have hlift := rpow_quasi_lift hd hp
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) _)
    (Real.rpow_nonneg hL_nn _) measureReal_nonneg (by
      simpa only [show 1 - d / (p + d) = p / (p + d) by field_simp [hpd.ne']; ring,
        errorDensityL1Norm_apply] using integral_rpow_le_rpow_integral (div_pos hd hpd)
        ((div_lt_one hpd).mpr (by linarith)) (fun x ↦ integral_nonneg fun ω ↦ abs_nonneg (ρ x ω))
        h_int_ν)
  rw [errorDensityProbL1QuasiNorm_apply, integral_const, smul_eq_mul, mul_one]
  rwa [← Real.rpow_mul hL_nn, show d / (p + d) * ((p + d) / d) = 1 by field_simp [hd.ne', hpd.ne'],
    Real.rpow_one] at hlift

/-- Complete diamond hierarchy of expected computational work for the four optimal single-level
mesh strategies. -/
theorem optMeshWork_hierarchy [IsFiniteMeasure ν] [IsProbabilityMeasure μ]
    {d p tolBias : ℝ} {ρ : D → Ω → ℝ} (hd : 0 < d) (hp : 0 < p) (htol : 0 < tolBias)
    (hρ : ∀ x ω, 0 ≤ ρ x ω) (hρ_prod : Integrable (Function.uncurry ρ) (ν.prod μ))
    (hI : 0 < ∫ x, (∫ ω, (ρ x ω) ^ (d / (p + d)) ∂μ) ∂ν) :
    let Wsa := meshWorkModel ν μ d (optStochAdaptiveMesh ν μ d p tolBias ρ)
    let Wsu := meshWorkModel ν μ d (fun _ ω ↦ optStochUniformMesh ν μ d p tolBias ρ ω)
    let Wda := meshWorkModel ν μ d (fun x _ ↦ optDetAdaptiveMesh ν μ d p tolBias ρ x)
    let Wdu := meshWorkModel ν μ d (fun _ _ ↦ optDetUniformMesh ν μ p tolBias ρ)
    (Wsa ≤ Wsu ∧ Wsa ≤ Wda) ∧ (Wsu ≤ Wdu ∧ Wda ≤ Wdu) := by
  have hpd : 0 < p + d := by linarith
  have hq0 : 0 < d / (p + d) := div_pos hd hpd
  have hq1 : d / (p + d) < 1 := (div_lt_one hpd).mpr (by linarith)
  have habs : ∀ x ω, |ρ x ω| = ρ x ω := fun x ω ↦ abs_of_nonneg (hρ x ω)
  have h_abs : Integrable (Function.uncurry fun x ω ↦ |ρ x ω|) (ν.prod μ) := by
    rwa [show (Function.uncurry fun x ω ↦ |ρ x ω|) = Function.uncurry ρ by
      ext ⟨x, ω⟩; exact habs x ω]
  have hq := integrable_rpow_of_integrable hq0 hq1 (fun _ ↦ abs_nonneg _) h_abs
  have h1 := errorDensityQuasiNorm_le_spatialL1QuasiNorm ν μ hd hp h_abs.prod_left_ae hq
    (integrable_rpow_of_integrable hq0 hq1 (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      h_abs.integral_prod_right)
  have h2 := errorDensityQuasiNorm_le_probL1QuasiNorm ν μ hd hp h_abs.prod_right_ae
    hq.integral_prod_left (integrable_rpow_of_integrable hq0 hq1
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) h_abs.integral_prod_left)
  have h3 := errorDensitySpatialL1QuasiNorm_le_L1Norm ν μ hd hp h_abs
  have h4 := errorDensityProbL1QuasiNorm_le_L1Norm ν μ hd hp h_abs.integral_prod_left
  have hQN_nn : 0 ≤ errorDensityQuasiNorm ν μ d p ρ := by
    rw [errorDensityQuasiNorm_apply]
    exact Real.rpow_nonneg (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
      Real.rpow_nonneg (abs_nonneg _) _) _
  have hS_nn : 0 ≤ errorDensitySpatialL1QuasiNorm ν μ d p ρ := by
    rw [errorDensitySpatialL1QuasiNorm_apply]
    exact Real.rpow_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) _) _
  have hP_nn : 0 ≤ errorDensityProbL1QuasiNorm ν μ d p ρ := by
    rw [errorDensityProbL1QuasiNorm_apply]
    exact Real.rpow_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) _) _
  have hL_nn : 0 ≤ errorDensityL1Norm ν μ ρ := by
    rw [errorDensityL1Norm_apply]
    exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have hQN_pos : 0 < errorDensityQuasiNorm ν μ d p ρ ^ (d / p) := by
    rw [errorDensityQuasiNorm_apply]; simp_rw [habs]
    exact Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hI _) _
  have hJ_pos : 0 < ∫ ω', (∫ x, ρ x ω' ∂ν) ^ (d / (p + d)) ∂μ := by
    have hS := pos_of_rpow_pos hS_nn (div_ne_zero hd.ne' hp.ne')
      (pos_of_mul_pos_left (lt_of_lt_of_le hQN_pos h1) (integral_nonneg fun _ ↦ zero_le_one))
    rw [errorDensitySpatialL1QuasiNorm_apply] at hS; simp_rw [habs] at hS
    exact pos_of_rpow_pos (integral_nonneg fun _ ↦ Real.rpow_nonneg (integral_nonneg fun _ ↦
      hρ _ _) _) (div_ne_zero hpd.ne' hd.ne') hS
  have hK_pos : 0 < ∫ x', (∫ ω, ρ x' ω ∂μ) ^ (d / (p + d)) ∂ν := by
    have hP := pos_of_rpow_pos hP_nn (div_ne_zero hd.ne' hp.ne') (lt_of_lt_of_le hQN_pos h2)
    rw [errorDensityProbL1QuasiNorm_apply] at hP; simp_rw [habs] at hP
    exact pos_of_rpow_pos (integral_nonneg fun _ ↦ Real.rpow_nonneg (integral_nonneg fun _ ↦
      hρ _ _) _) (div_ne_zero hpd.ne' hd.ne') hP
  have hL_pos : 0 < ∫ x, (∫ ω, ρ x ω ∂μ) ∂ν := by
    have hL := pos_of_rpow_pos hL_nn (div_ne_zero hd.ne' hp.ne')
      (pos_of_mul_pos_left (lt_of_lt_of_le (lt_of_lt_of_le hQN_pos h2) h4)
        (integral_nonneg fun _ ↦ zero_le_one))
    rw [errorDensityL1Norm_apply] at hL; simpa only [habs] using hL
  dsimp only
  rw [meshWorkModel_optStochAdaptiveMesh ν μ hd hp htol hρ hI,
    meshWorkModel_optStochUniformMesh ν μ hd hp htol hρ hJ_pos,
    meshWorkModel_optDetAdaptiveMesh ν μ hd hp htol hρ hK_pos,
    meshWorkModel_optDetUniformMesh ν μ htol hρ hL_pos,
    Real.div_rpow hQN_nn htol.le, Real.div_rpow hS_nn htol.le,
    Real.div_rpow hP_nn htol.le, Real.div_rpow hL_nn htol.le]
  have htn := Real.rpow_nonneg htol.le (d / p)
  refine ⟨⟨?_, div_le_div_of_nonneg_right h2 htn⟩, ⟨?_, ?_⟩⟩
  · rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right h1 htn
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right h3 htn
  · rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right h4 htn

/-- When $\rho \equiv c > 0$ is constant on $\mathcal{D} \times \Omega$, all four optimal work
estimates coincide and equal
$(c / \mathrm{TOL}_{\mathrm{bias}})^{d/p} (\int_{\mathcal{D}} 1\,dx)^{(p+d)/p}$. -/
theorem optMeshWork_eq_of_const_density [IsProbabilityMeasure μ]
    {d p tolBias c : ℝ} (hd : 0 < d) (hp : 0 < p) (htol : 0 < tolBias) (hc : 0 < c)
    (hA : 0 < ∫ _ : D, (1 : ℝ) ∂ν) :
    let ρ : D → Ω → ℝ := fun _ _ ↦ c
    let W := (c / tolBias) ^ (d / p) * (∫ _ : D, (1 : ℝ) ∂ν) ^ ((p + d) / p)
    meshWorkModel ν μ d (optStochAdaptiveMesh ν μ d p tolBias ρ) = W ∧
    meshWorkModel ν μ d (fun _ ω ↦ optStochUniformMesh ν μ d p tolBias ρ ω) = W ∧
    meshWorkModel ν μ d (fun x _ ↦ optDetAdaptiveMesh ν μ d p tolBias ρ x) = W ∧
    meshWorkModel ν μ d (fun _ _ ↦ optDetUniformMesh ν μ p tolBias ρ) = W := by
  intro ρ W; set A := ∫ _ : D, (1 : ℝ) ∂ν
  have hA_eq : ν.real Set.univ = A := by dsimp only [A]; rw [integral_const, smul_eq_mul, mul_one]
  have hpd : 0 < p + d := by linarith
  have hρ_nn : ∀ x ω, 0 ≤ ρ x ω := fun _ _ ↦ hc.le
  have hI_val : ∫ x, (∫ ω, (ρ x ω) ^ (d / (p + d)) ∂μ) ∂ν = A * c ^ (d / (p + d)) := by
    dsimp only [ρ]; simp_rw [integral_const, probReal_univ, one_smul, smul_eq_mul, hA_eq]
  have hJ_val : ∫ ω', (∫ x, ρ x ω' ∂ν) ^ (d / (p + d)) ∂μ = (A * c) ^ (d / (p + d)) := by
    dsimp only [ρ]; simp_rw [integral_const, smul_eq_mul, hA_eq, probReal_univ, one_mul]
  have hL_val : ∫ x, (∫ ω, ρ x ω ∂μ) ∂ν = A * c := by
    dsimp only [ρ]; simp_rw [integral_const, probReal_univ, one_smul, smul_eq_mul, hA_eq]
  have hAc_eq : (A * c ^ (d / (p + d))) ^ ((p + d) / p) / tolBias ^ (d / p) = W := by
    dsimp only [W]
    rw [Real.mul_rpow hA.le (Real.rpow_nonneg hc.le _), ← Real.rpow_mul hc.le,
      show d / (p + d) * ((p + d) / p) = d / p by field_simp [hp.ne', hpd.ne'],
      Real.div_rpow hc.le htol.le]; ring
  have hAc_uni : ((A * c) / tolBias) ^ (d / p) * A = W := by
    have he : 1 + d / p = (p + d) / p := by field_simp [hp.ne']
    dsimp only [W]
    rw [Real.div_rpow (mul_nonneg hA.le hc.le) htol.le, Real.mul_rpow hA.le hc.le,
      Real.div_rpow hc.le htol.le,
      show A ^ (d / p) * c ^ (d / p) / tolBias ^ (d / p) * A =
        (c ^ (d / p) / tolBias ^ (d / p)) * (A * A ^ (d / p)) by ring,
      ← Real.rpow_one_add' hA.le (by rw [he]; positivity), he]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [meshWorkModel_optStochAdaptiveMesh_eq ν μ hd hp htol hρ_nn
      (by rw [hI_val]; exact mul_pos hA (Real.rpow_pos_of_pos hc _)), hI_val, hAc_eq]
  · rw [meshWorkModel_optStochUniformMesh_eq ν μ hd hp htol hρ_nn
      (by rw [hJ_val]; exact Real.rpow_pos_of_pos (mul_pos hA hc) _), hJ_val,
      ← Real.rpow_mul (mul_nonneg hA.le hc.le),
      show d / (p + d) * ((p + d) / p) = d / p by field_simp [hp.ne', hpd.ne'],
      ← Real.div_rpow (mul_nonneg hA.le hc.le) htol.le, hAc_uni]
  · have hK_val : ∫ x', (∫ ω, ρ x' ω ∂μ) ^ (d / (p + d)) ∂ν = A * c ^ (d / (p + d)) := by
      dsimp only [ρ]; simp_rw [integral_const, probReal_univ, one_smul, smul_eq_mul, hA_eq]
    rw [meshWorkModel_optDetAdaptiveMesh ν μ hd hp htol hρ_nn
      (by rw [hK_val]; exact mul_pos hA (Real.rpow_pos_of_pos hc _)),
      errorDensityProbL1QuasiNorm_apply]
    simp_rw [fun x ω ↦ abs_of_nonneg (hρ_nn x ω), hK_val]
    rw [rpow_quasi_to_work hd hp htol.le (mul_nonneg hA.le (Real.rpow_nonneg hc.le _)), hAc_eq]
  · rw [meshWorkModel_optDetUniformMesh ν μ htol hρ_nn (by rw [hL_val]; exact mul_pos hA hc),
      errorDensityL1Norm_apply]
    simp_rw [fun x ω ↦ abs_of_nonneg (hρ_nn x ω), hL_val]; exact hAc_uni

/-- Singularity separation example: for $d = 2$, $p = 2$ on $(0, 1)$ with
$\rho(x; \omega) = x^{-1}$, the $L^1$ norm diverges while the $L^{1/2}$ quasi-norm equals $4$. -/
theorem exists_finite_quasiNorm_infinite_L1Norm [IsProbabilityMeasure μ] :
    ¬ Integrable (fun x : ℝ ↦ |x⁻¹|) (volume.restrict (Set.Ioo (0 : ℝ) 1)) ∧
    Integrable (fun x : ℝ ↦ |x⁻¹| ^ ((2 : ℝ) / (2 + 2))) (volume.restrict (Set.Ioo (0 : ℝ) 1)) ∧
    ∫ x in Set.Ioo (0 : ℝ) 1, |x⁻¹| ^ ((2 : ℝ) / (2 + 2)) = 2 ∧
    errorDensityQuasiNorm (volume.restrict (Set.Ioo (0 : ℝ) 1)) μ 2 2 (fun x _ ↦ x⁻¹) = 4 := by
  have hcongr_half : Set.EqOn (fun x : ℝ ↦ |x⁻¹| ^ ((2 : ℝ) / (2 + 2)))
      (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (Set.Ioo (0 : ℝ) 1) := fun x hx ↦ by
    dsimp only; rw [abs_of_pos (inv_pos.mpr hx.1), Real.inv_rpow hx.1.le, ← Real.rpow_neg hx.1.le]
    congr 1; norm_num
  have hval : ∫ x in Set.Ioo (0 : ℝ) 1, |x⁻¹| ^ ((2 : ℝ) / (2 + 2)) = 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr_half, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by norm_num))]
    norm_num
  refine ⟨fun hint ↦ ?_,
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).mono_set
        Set.Ioo_subset_Ioc_self).congr_fun hcongr_half.symm measurableSet_Ioo,
    hval, ?_⟩
  · have h1 : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioc (0 : ℝ) 1) volume := by
      rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact IntegrableOn.congr_fun hint (fun x hx ↦ abs_of_pos (inv_pos.mpr hx.1))
        measurableSet_Ioo
    rcases intervalIntegrable_inv_iff.mp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h1) with h01 | h0not
    · norm_num at h01
    · exact h0not Set.left_mem_uIcc
  · rw [errorDensityQuasiNorm_apply]; simp_rw [integral_const, probReal_univ, one_smul]
    rw [hval]; norm_num

/-! ### Section 3.1: Stochastic Scaling Factor -/

/-- Nonnegativity of the stochastic scaling factor for a nonnegative error density. -/
theorem stochScalingFactor_nonneg {d p : ℝ} {ρ : D → Ω → ℝ}
    (hρ : ∀ x ω, 0 ≤ ρ x ω) (ω : Ω) :
    0 ≤ stochScalingFactor ν μ d p ρ ω := by
  rw [stochScalingFactor_apply]
  exact div_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hρ x ω) _)
    (integral_nonneg fun x ↦ integral_nonneg fun ω' ↦ Real.rpow_nonneg (hρ x ω') _)

/-- The stochastic scaling factor has unit expectation $\mathbb{E}[S] = 1$. -/
theorem integral_stochScalingFactor_eq_one [SFinite ν] [SFinite μ]
    {d p : ℝ} {ρ : D → Ω → ℝ}
    (hint : Integrable (Function.uncurry fun x ω ↦ (ρ x ω) ^ (d / (p + d))) (ν.prod μ))
    (hI : ∫ x, (∫ ω', (ρ x ω') ^ (d / (p + d)) ∂μ) ∂ν ≠ 0) :
    ∫ ω, stochScalingFactor ν μ d p ρ ω ∂μ = 1 := by
  set I : ℝ := ∫ x, (∫ ω', (ρ x ω') ^ (d / (p + d)) ∂μ) ∂ν
  have hswap : ∫ ω, (∫ x, (ρ x ω) ^ (d / (p + d)) ∂ν) ∂μ = I := (integral_integral_swap hint).symm
  simp_rw [stochScalingFactor_apply]; rw [integral_div, hswap, div_self hI]

/-- The variance of the stochastic scaling factor equals the squared coefficient of variation of
$\omega \mapsto \int_{\mathcal{D}} \rho(x; \omega)^{d/(p+d)}\,dx$. -/
theorem variance_stochScalingFactor_eq_coeffOfVariation_sq [SFinite ν] [IsProbabilityMeasure μ]
    {d p : ℝ} {ρ : D → Ω → ℝ}
    (hint : Integrable (Function.uncurry fun x ω ↦ (ρ x ω) ^ (d / (p + d))) (ν.prod μ)) :
    variance (stochScalingFactor ν μ d p ρ) μ =
      (coeffOfVariation μ (fun ω ↦ ∫ x, (ρ x ω) ^ (d / (p + d)) ∂ν)) ^ 2 := by
  set Y : Ω → ℝ := fun ω ↦ ∫ x, (ρ x ω) ^ (d / (p + d)) ∂ν
  set I : ℝ := ∫ x, (∫ ω', (ρ x ω') ^ (d / (p + d)) ∂μ) ∂ν
  have hmean : ∫ ω, Y ω ∂μ = I := (integral_integral_swap hint).symm
  have hfun : stochScalingFactor ν μ d p ρ = fun ω ↦ I⁻¹ * Y ω := by
    ext ω; rw [stochScalingFactor_apply, div_eq_inv_mul]
  rw [hfun, variance_const_mul, coeffOfVariation_apply, hmean, div_pow,
    Real.sq_sqrt (variance_nonneg Y μ), inv_pow, div_eq_inv_mul]

end Papers.arxiv_2206_10314

end
