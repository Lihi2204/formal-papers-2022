module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustin G. Nogales, "Consistency of the
   Bayes Estimator of a Regression Curve", arXiv:2207.09573, https://arxiv.org/abs/2207.09573.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.DoobConsistency
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Source Discrepancy 3: Second-Moment Hypothesis and SLLN Consistency in Example 1

Formalization of the genuine-carrier non-integrability witness and strong law consistency theorem
for Section 4, Example 1 (`main.tex`, lines 336–343) of
Agustin G. Nogales, *Consistency of the Bayes Estimator of a Regression Curve* (`arXiv:2207.09573`).

## Main results

* `Papers.arxiv_2207_09573.isProbabilityMeasure_gammaJointMeasure`: for every $\theta > 0$,
  the joint density $f_\theta(x_1, x_2) = \theta^2 x_1 e^{-\theta x_1(1 + x_2)}
  \mathbf{1}_{(0,\infty)^2}$ defines a probability measure on $\mathbb{R} \times \mathbb{R}$.
* `Papers.arxiv_2207_09573.not_integrable_snd_gammaJointMeasure` and
  `Papers.arxiv_2207_09573.not_integrable_sq_snd_gammaJointMeasure`: neither $X_2$ nor $X_2^2$
  is integrable under $R_\theta$ for any $\theta > 0$.
* `Papers.arxiv_2207_09573.tendsto_ae_gammaEx1Est`: the sufficient statistic $X_1(1 + X_2)$ is
  integrable with mean $2 / \theta$, yielding $R_\theta^{\mathbb{N}}$-almost sure convergence of the
  Bayes estimator to $(\theta x_1)^{-1}$ for every $\theta > 0$ and $x_1 \ne 0$.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2207_09573

section Discrepancy3

/-- Joint density `f_θ(x₁, x₂) = θ² x₁ exp(-θ x₁ (1 + x₂)) 1_{(0, ∞)²}(x₁, x₂)` of Example 1. -/
noncomputable def gammaJointDensity (θ : ℝ) (x : ℝ × ℝ) : ℝ :=
  if 0 < x.1 ∧ 0 < x.2 then θ ^ 2 * x.1 * Real.exp (-θ * x.1 * (1 + x.2)) else 0

/-- Joint probability measure of Example 1 on `ℝ × ℝ` for parameter `θ : ℝ`. -/
noncomputable def gammaJointMeasure (θ : ℝ) : Measure (ℝ × ℝ) :=
  (volume.prod volume).withDensity (fun x ↦ ENNReal.ofReal (gammaJointDensity θ x))

private lemma exponentialPDFReal_of_pos {r x : ℝ} (hx : 0 < x) :
    exponentialPDFReal r x = r * Real.exp (-(r * x)) := by
  rw [exponentialPDFReal, gammaPDFReal, ite_eq_left_iff.mpr (fun h ↦ absurd hx.le h)]
  simp

private lemma exponentialPDFReal_of_neg {r x : ℝ} (hx : x < 0) :
    exponentialPDFReal r x = 0 := by
  rw [exponentialPDFReal, gammaPDFReal, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 hx))]

private lemma gammaJointDensity_eq_prod_of_pos (θ : ℝ) {x : ℝ × ℝ} (hx1 : 0 < x.1) (hx2 : 0 < x.2) :
    gammaJointDensity θ x = exponentialPDFReal θ x.1 * exponentialPDFReal (θ * x.1) x.2 := by
  rw [gammaJointDensity, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx1, hx2⟩ h),
    exponentialPDFReal_of_pos hx1, exponentialPDFReal_of_pos hx2]
  have hexp : Real.exp (-θ * x.1 * (1 + x.2)) =
      Real.exp (-(θ * x.1)) * Real.exp (-(θ * x.1 * x.2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

private lemma gammaJointDensity_nonneg (θ : ℝ) (x : ℝ × ℝ) :
    0 ≤ gammaJointDensity θ x := by
  unfold gammaJointDensity
  split_ifs with hx
  · exact mul_nonneg (mul_nonneg (sq_nonneg _) hx.1.le) (Real.exp_nonneg _)
  · exact le_rfl

private lemma measurable_gammaJointDensity (θ : ℝ) : Measurable (gammaJointDensity θ) := by
  unfold gammaJointDensity
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const measurable_snd)) (by fun_prop) measurable_const

private lemma ae_ne_zero_volume : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
  rw [ae_iff]
  simp

/-- For every `θ > 0`, `gammaJointMeasure θ` is a probability measure (`total mass = 1`). -/
theorem gammaJointMeasure_univ {θ : ℝ} (hθ : 0 < θ) : gammaJointMeasure θ Set.univ = 1 := by
  rw [gammaJointMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_prod _ (measurable_gammaJointDensity θ).ennreal_ofReal.aemeasurable]
  have h_inner : ∀ᵐ x₁ : ℝ ∂volume,
      ∫⁻ x₂ : ℝ, ENNReal.ofReal (gammaJointDensity θ (x₁, x₂)) ∂volume =
        exponentialPDF θ x₁ := by
    filter_upwards [ae_ne_zero_volume] with x₁ hx0
    rcases lt_trichotomy x₁ 0 with hx1 | rfl | hx1
    · have hzero : (fun x₂ : ℝ ↦ ENNReal.ofReal (gammaJointDensity θ (x₁, x₂))) = 0 := by
        ext x₂; simp [gammaJointDensity, not_lt.2 hx1.le]
      rw [hzero]
      simp [exponentialPDF_of_neg hx1, Pi.zero_def]
    · exact absurd rfl hx0
    · have h_eq : (fun x₂ : ℝ ↦ ENNReal.ofReal (gammaJointDensity θ (x₁, x₂))) =ᵐ[volume]
          fun x₂ ↦ ENNReal.ofReal (exponentialPDFReal θ x₁) *
            exponentialPDF (θ * x₁) x₂ := by
        filter_upwards [ae_ne_zero_volume] with x₂ hx2_0
        rcases lt_trichotomy x₂ 0 with hx2 | rfl | hx2
        · simp [gammaJointDensity, not_lt.2 hx2.le, exponentialPDF_of_neg hx2]
        · exact absurd rfl hx2_0
        · rw [gammaJointDensity_eq_prod_of_pos θ hx1 hx2,
            ENNReal.ofReal_mul (exponentialPDFReal_nonneg hθ x₁), exponentialPDF]
      rw [lintegral_congr_ae h_eq,
        lintegral_const_mul _ (show Measurable (exponentialPDF (θ * x₁)) from
          (measurable_exponentialPDFReal (θ * x₁)).ennreal_ofReal),
        lintegral_exponentialPDF_eq_one (mul_pos hθ hx1), mul_one, exponentialPDF]
  rw [lintegral_congr_ae h_inner, lintegral_exponentialPDF_eq_one hθ]

/-- `IsProbabilityMeasure` instance for `gammaJointMeasure θ` whenever `0 < θ`. -/
theorem isProbabilityMeasure_gammaJointMeasure {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (gammaJointMeasure θ) :=
  ⟨gammaJointMeasure_univ hθ⟩

/-- For every `θ > 0`, the response coordinate `x.2` is NOT integrable under
`gammaJointMeasure θ`. -/
theorem not_integrable_snd_gammaJointMeasure {θ : ℝ} (hθ : 0 < θ) :
    ¬ Integrable (fun x : ℝ × ℝ ↦ x.2) (gammaJointMeasure θ) := by
  intro hint
  have h_prod : Integrable (fun x : ℝ × ℝ ↦ gammaJointDensity θ x * x.2) (volume.prod volume) := by
    have heq : (fun x : ℝ × ℝ ↦ gammaJointDensity θ x * x.2) =
        fun x ↦ x.2 * (ENNReal.ofReal (gammaJointDensity θ x)).toReal := by
      ext x; rw [ENNReal.toReal_ofReal (gammaJointDensity_nonneg θ x), mul_comm]
    rw [heq]
    exact (integrable_withDensity_iff
      (measurable_gammaJointDensity θ).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).1 hint
  have h_int_fst := h_prod.integral_prod_left
  have h_eval : (fun x₁ : ℝ ↦ ∫ x₂ : ℝ, gammaJointDensity θ (x₁, x₂) * x₂ ∂volume) =ᵐ[volume]
      fun x₁ : ℝ ↦ exponentialPDFReal θ x₁ * (θ⁻¹ * x₁⁻¹) := by
    filter_upwards [ae_ne_zero_volume] with x₁ hx0
    rcases lt_trichotomy x₁ 0 with hx1 | rfl | hx1
    · have h0 : (fun x₂ : ℝ ↦ gammaJointDensity θ (x₁, x₂) * x₂) = 0 := by
        ext x₂; simp [gammaJointDensity, not_lt.2 hx1.le]
      rw [h0]
      simp [exponentialPDFReal_of_neg hx1]
    · exact absurd rfl hx0
    · have h_eq : (fun x₂ : ℝ ↦ gammaJointDensity θ (x₁, x₂) * x₂) =ᵐ[volume]
          fun x₂ ↦ exponentialPDFReal θ x₁ * (exponentialPDFReal (θ * x₁) x₂ * x₂) := by
        filter_upwards [ae_ne_zero_volume] with x₂ hx2_0
        rcases lt_trichotomy x₂ 0 with hx2 | rfl | hx2
        · simp [gammaJointDensity, not_lt.2 hx2.le, exponentialPDFReal_of_neg hx2]
        · exact absurd rfl hx2_0
        · rw [gammaJointDensity_eq_prod_of_pos θ hx1 hx2]; ring
      rw [integral_congr_ae h_eq, integral_const_mul]
      congr 1
      have h_exp := TauCeti.Probability.integral_expMeasure_eq (mul_pos hθ hx1) (fun x₂ : ℝ ↦ x₂)
      simp only [smul_eq_mul] at h_exp
      rw [← h_exp, TauCeti.Probability.integral_id_expMeasure (mul_pos hθ hx1), mul_inv]
  have h_int_fst' : Integrable (fun x₁ : ℝ ↦ exponentialPDFReal θ x₁ * (θ⁻¹ * x₁⁻¹)) volume :=
    h_int_fst.congr h_eval
  have h_exp_int : Integrable (fun x₁ : ℝ ↦ θ⁻¹ * x₁⁻¹) (expMeasure θ) :=
    (TauCeti.Probability.integrable_expMeasure_iff hθ).2 h_int_fst'
  have h_inv_int : Integrable (fun x₁ : ℝ ↦ x₁ ^ (-1 : ℝ)) (expMeasure θ) := by
    have h_eq : (fun x₁ : ℝ ↦ x₁ ^ (-1 : ℝ)) = fun x₁ : ℝ ↦ θ * (θ⁻¹ * x₁⁻¹) := by
      ext x₁; rw [Real.rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hθ.ne', one_mul]
    rw [h_eq]
    exact h_exp_int.const_mul θ
  exact (TauCeti.Probability.integrable_rpow_expMeasure_iff hθ (-1)).not.mpr (by norm_num) h_inv_int

/-- For every `θ > 0`, the squared response `x.2 ^ 2` is NOT integrable under
`gammaJointMeasure θ`. -/
theorem not_integrable_sq_snd_gammaJointMeasure {θ : ℝ} (hθ : 0 < θ) :
    ¬ Integrable (fun x : ℝ × ℝ ↦ x.2 ^ 2) (gammaJointMeasure θ) := by
  intro hsq
  have _ := isProbabilityMeasure_gammaJointMeasure hθ
  have hsnd : Integrable (fun x : ℝ × ℝ ↦ x.2) (gammaJointMeasure θ) := by
    refine ((integrable_const 1).add hsq).mono measurable_snd.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (|x.2| - 1), sq_abs x.2]
  exact not_integrable_snd_gammaJointMeasure hθ hsnd

/-- Sampling Markov kernel of Example 1 parameterized by `θ : Set.Ioi (0 : ℝ)`. -/
noncomputable def gammaJointKernel : Kernel (Set.Ioi (0 : ℝ)) (ℝ × ℝ) where
  toFun θ := gammaJointMeasure θ.1
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp_rw [gammaJointMeasure, withDensity_apply _ hs]
    refine (Measurable.ennreal_ofReal (Measurable.ite ?_ (by fun_prop)
      measurable_const)).lintegral_prod_right
    exact (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd))

instance instIsMarkovKernelGammaJointKernel : IsMarkovKernel gammaJointKernel :=
  ⟨fun θ ↦ isProbabilityMeasure_gammaJointMeasure θ.2⟩

/-- Bayes estimator of Example 1 with prior shape `1` and rate `lam > 0`. -/
noncomputable def gammaEx1Est (lam : ℝ) (x' : ℕ → ℝ × ℝ) (n : ℕ) (x₁ : ℝ) : ℝ :=
  (lam + x₁ + ∑ i ∈ Finset.range n, (x' i).1 * (1 + (x' i).2)) / ((2 * (n : ℝ) + 1) * x₁)

private lemma integral_gammaJointDensity_mul_phi_of_pos {θ x₁ : ℝ} (hθ : 0 < θ) (hx1 : 0 < x₁) :
    ∫ x₂ : ℝ, gammaJointDensity θ (x₁, x₂) * (x₁ * (1 + x₂)) ∂volume =
      exponentialPDFReal θ x₁ * (x₁ + θ⁻¹) := by
  have h_eq : (fun x₂ : ℝ ↦ gammaJointDensity θ (x₁, x₂) * (x₁ * (1 + x₂))) =ᵐ[volume]
      fun x₂ ↦ exponentialPDFReal θ x₁ *
        (exponentialPDFReal (θ * x₁) x₂ * (x₁ * (1 + x₂))) := by
    filter_upwards [ae_ne_zero_volume] with x₂ hx2_0
    rcases lt_trichotomy x₂ 0 with hx2 | rfl | hx2
    · simp [gammaJointDensity, not_lt.2 hx2.le, exponentialPDFReal_of_neg hx2]
    · exact absurd rfl hx2_0
    · rw [gammaJointDensity_eq_prod_of_pos θ hx1 hx2]; ring
  rw [integral_congr_ae h_eq, integral_const_mul]
  congr 1
  have h_exp := TauCeti.Probability.integral_expMeasure_eq (mul_pos hθ hx1)
    (fun x₂ : ℝ ↦ x₁ * (1 + x₂))
  simp only [smul_eq_mul] at h_exp
  have hid : Integrable (fun x : ℝ ↦ x) (expMeasure (θ * x₁)) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure (mul_pos hθ hx1) 1
  have _ := isProbabilityMeasure_expMeasure (mul_pos hθ hx1)
  rw [← h_exp, integral_const_mul, integral_add (integrable_const 1) hid,
    integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_mul, TauCeti.Probability.integral_id_expMeasure (mul_pos hθ hx1)]
  field_simp

private lemma ae_integral_gammaJointDensity_mul_phi {θ : ℝ} (hθ : 0 < θ) :
    (fun y₁ : ℝ ↦ ∫ y₂ : ℝ, gammaJointDensity θ (y₁, y₂) * (y₁ * (1 + y₂)) ∂volume) =ᵐ[volume]
      fun y₁ : ℝ ↦ exponentialPDFReal θ y₁ * (y₁ + θ⁻¹) := by
  filter_upwards [ae_ne_zero_volume] with y₁ hy0
  rcases lt_trichotomy y₁ 0 with hy1 | rfl | hy1
  · have h0 : (fun y₂ : ℝ ↦ gammaJointDensity θ (y₁, y₂) * (y₁ * (1 + y₂))) = 0 := by
      ext y₂; simp [gammaJointDensity, not_lt.2 hy1.le]
    rw [h0]
    simp [exponentialPDFReal_of_neg hy1]
  · exact absurd rfl hy0
  · exact integral_gammaJointDensity_mul_phi_of_pos hθ hy1

/-- Repaired strong consistency for Example 1: even though `X₂` and `X₂²` fail to be integrable,
the sufficient statistic `X₁ * (1 + X₂)` is integrable with mean `2 / θ`, so `gammaEx1Est`
converges almost surely to `(θ * x₁)⁻¹` for every `θ > 0` and every `x₁ ≠ 0`. -/
theorem tendsto_ae_gammaEx1Est (θ : Set.Ioi (0 : ℝ)) (lam : ℝ) {x₁ : ℝ} (hx₁ : x₁ ≠ 0) :
    ∀ᵐ x' ∂(Kernel.iidSample gammaJointKernel θ),
      Tendsto (fun n : ℕ ↦ gammaEx1Est lam x' n x₁) atTop (𝓝 ((θ.1 * x₁)⁻¹)) := by
  have hθ : 0 < θ.1 := θ.2
  let φ : ℝ × ℝ → ℝ := fun x ↦ x.1 * (1 + x.2)
  have hφ_meas : Measurable φ := by fun_prop
  have hφ_nonneg : ∀ x : ℝ × ℝ, 0 ≤ gammaJointDensity θ.1 x * φ x := fun x ↦ by
    unfold gammaJointDensity φ
    split_ifs with hx
    · exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hx.1.le) (Real.exp_nonneg _))
        (mul_nonneg hx.1.le (by linarith))
    · simp
  have hidθ : Integrable (fun x : ℝ ↦ x) (expMeasure θ.1) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure hθ 1
  have h_prod_int : Integrable (fun x : ℝ × ℝ ↦ gammaJointDensity θ.1 x * φ x)
      (volume.prod volume) := by
    refine (integrable_prod_iff
      ((measurable_gammaJointDensity θ.1).mul hφ_meas).aestronglyMeasurable).2
      ⟨ae_of_all _ fun y₁ ↦ ?_, ?_⟩
    · by_cases hy1 : 0 < y₁
      · have h_eq : (fun y₂ : ℝ ↦ (gammaJointDensity θ.1 * φ) (y₁, y₂)) =ᵐ[volume]
            fun y₂ ↦ exponentialPDFReal θ.1 y₁ *
              (exponentialPDFReal (θ.1 * y₁) y₂ * y₁ +
                exponentialPDFReal (θ.1 * y₁) y₂ * (y₁ * y₂)) := by
          filter_upwards [ae_ne_zero_volume] with y₂ hy2_0
          rcases lt_trichotomy y₂ 0 with hy2 | rfl | hy2
          · simp [gammaJointDensity, not_lt.2 hy2.le, exponentialPDFReal_of_neg hy2]
          · exact absurd rfl hy2_0
          · rw [Pi.mul_apply, gammaJointDensity_eq_prod_of_pos θ.1 hy1 hy2]; simp only [φ]; ring
        have _ := isProbabilityMeasure_expMeasure (mul_pos hθ hy1)
        have hid2 : Integrable (fun x : ℝ ↦ x) (expMeasure (θ.1 * y₁)) := by
          simpa using TauCeti.Probability.integrable_pow_expMeasure (mul_pos hθ hy1) 1
        have hi1 : Integrable (fun y₂ : ℝ ↦ exponentialPDFReal (θ.1 * y₁) y₂ * y₁) volume :=
          ((TauCeti.Probability.integrable_expMeasure_iff (mul_pos hθ hy1)).1
            (integrable_const y₁)).congr (ae_of_all _ fun y₂ ↦ by simp [smul_eq_mul, mul_comm])
        have hi2 : Integrable (fun y₂ : ℝ ↦ exponentialPDFReal (θ.1 * y₁) y₂ * (y₁ * y₂))
            volume :=
          ((TauCeti.Probability.integrable_expMeasure_iff (mul_pos hθ hy1)).1
            (hid2.const_mul y₁)).congr (ae_of_all _ fun y₂ ↦ by simp [smul_eq_mul, mul_comm])
        exact ((hi1.add hi2).const_mul _).congr h_eq.symm
      · have h0 : (fun y₂ : ℝ ↦ (gammaJointDensity θ.1 * φ) (y₁, y₂)) = 0 := by
          ext y₂; simp [gammaJointDensity, hy1]
        rw [h0]
        exact integrable_zero _ _ _
    · have _ := isProbabilityMeasure_expMeasure hθ
      have h_norm_eq : (fun y₁ : ℝ ↦ ∫ y₂ : ℝ, ‖gammaJointDensity θ.1 (y₁, y₂) * φ (y₁, y₂)‖
          ∂volume) =ᵐ[volume] fun y₁ : ℝ ↦ exponentialPDFReal θ.1 y₁ * (y₁ + θ.1⁻¹) := by
        have heq1 : (fun y₁ : ℝ ↦ ∫ y₂ : ℝ, ‖gammaJointDensity θ.1 (y₁, y₂) * φ (y₁, y₂)‖
            ∂volume) =
            fun y₁ : ℝ ↦ ∫ y₂ : ℝ, gammaJointDensity θ.1 (y₁, y₂) * φ (y₁, y₂) ∂volume := by
          ext y₁; simp_rw [Real.norm_of_nonneg (hφ_nonneg (y₁, _))]
        rw [heq1]
        exact ae_integral_gammaJointDensity_mul_phi hθ
      exact ((TauCeti.Probability.integrable_expMeasure_iff hθ).1
        (hidθ.add (integrable_const θ.1⁻¹))).congr h_norm_eq.symm
  have hφ_int : Integrable φ (gammaJointMeasure θ.1) := by
    refine (integrable_withDensity_iff
      (measurable_gammaJointDensity θ.1).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).2 ?_
    have heq : (fun x : ℝ × ℝ ↦ φ x * (ENNReal.ofReal (gammaJointDensity θ.1 x)).toReal) =
        fun x ↦ gammaJointDensity θ.1 x * φ x := by
      ext x; rw [ENNReal.toReal_ofReal (gammaJointDensity_nonneg θ.1 x), mul_comm]
    rwa [heq]
  have hφ_exp : ∫ x : ℝ × ℝ, φ x ∂(gammaJointMeasure θ.1) = 2 / θ.1 := by
    rw [gammaJointMeasure, TauCeti.Probability.integral_withDensity_ofReal
      (measurable_gammaJointDensity θ.1).aemeasurable
      (ae_of_all _ (gammaJointDensity_nonneg θ.1)) φ]
    simp_rw [smul_eq_mul]
    rw [integral_prod _ h_prod_int]
    have _ := isProbabilityMeasure_expMeasure hθ
    have hexp_eq := TauCeti.Probability.integral_expMeasure_eq hθ (fun y₁ : ℝ ↦ y₁ + θ.1⁻¹)
    simp only [smul_eq_mul] at hexp_eq
    rw [integral_congr_ae (ae_integral_gammaJointDensity_mul_phi hθ), ← hexp_eq,
      integral_add hidθ (integrable_const θ.1⁻¹),
      TauCeti.Probability.integral_id_expMeasure hθ,
      integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
    ring
  let Z : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i x' ↦ φ (x' i)
  have hZ0_int : Integrable (Z 0) (Kernel.iidSample gammaJointKernel θ) := by
    rw [Kernel.iidSample_apply]
    change Integrable (φ ∘ fun x' : ℕ → ℝ × ℝ ↦ x' 0)
      (Measure.infinitePi fun _ : ℕ ↦ gammaJointKernel θ)
    rw [← integrable_map_measure hφ_meas.aestronglyMeasurable (measurable_pi_apply 0).aemeasurable,
      Measure.infinitePi_map_eval]
    exact hφ_int
  have hZ_iIndep : iIndepFun Z (Kernel.iidSample gammaJointKernel θ) := by
    rw [Kernel.iidSample_apply]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ gammaJointKernel θ) (X := fun _ ↦ φ)
      (fun _ ↦ hφ_meas)
  have hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0)
      (Kernel.iidSample gammaJointKernel θ) (Kernel.iidSample gammaJointKernel θ) := fun i ↦ by
    refine ⟨(hφ_meas.comp (measurable_pi_apply i)).aemeasurable,
      (hφ_meas.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    rw [Kernel.iidSample_apply]
    change (Measure.infinitePi fun _ : ℕ ↦ gammaJointKernel θ).map (φ ∘ fun x' ↦ x' i) =
      (Measure.infinitePi fun _ : ℕ ↦ gammaJointKernel θ).map (φ ∘ fun x' ↦ x' 0)
    rw [← Measure.map_map hφ_meas (measurable_pi_apply i),
      ← Measure.map_map hφ_meas (measurable_pi_apply 0),
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hZ0_exp : ∫ x', Z 0 x' ∂(Kernel.iidSample gammaJointKernel θ) = 2 / θ.1 := by
    rw [Kernel.iidSample_apply]
    change ∫ x', φ (x' 0) ∂(Measure.infinitePi fun _ : ℕ ↦ gammaJointKernel θ) = 2 / θ.1
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hφ_meas.aestronglyMeasurable,
      Measure.infinitePi_map_eval]
    exact hφ_exp
  filter_upwards [ProbabilityTheory.strong_law_ae Z hZ0_int
    (fun _ _ hij ↦ hZ_iIndep.indepFun hij) hZ_ident] with x' hx'
  rw [hZ0_exp] at hx'
  simp_rw [smul_eq_mul, Z, φ] at hx'
  have ht1 : Tendsto (fun n : ℕ ↦ (lam + x₁) / ((2 * (n : ℝ) + 1) * x₁)) atTop (𝓝 0) := by
    have hden1 : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds)
    have heq : (fun n : ℕ ↦ (lam + x₁) / ((2 * (n : ℝ) + 1) * x₁)) =
        fun n : ℕ ↦ (lam + x₁) * x₁⁻¹ * (2 * (n : ℝ) + 1)⁻¹ := by
      ext n; rw [div_eq_mul_inv, mul_inv]; ring
    rw [heq]
    simpa using tendsto_const_nhds.mul hden1
  have ht2 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((2 * (n : ℝ) + 1) * x₁)) atTop (𝓝 ((2 * x₁)⁻¹)) := by
    have hev : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) / ((2 * (n : ℝ) + 1) * x₁) = (2 * x₁ + x₁ * (n : ℝ)⁻¹)⁻¹ := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      field_simp
    refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm)
      (Tendsto.inv₀ ?_ (mul_ne_zero (by norm_num) hx₁))
    simpa using (tendsto_const_nhds (x := 2 * x₁)).add
      ((tendsto_const_nhds (x := x₁)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
  have hlim : 0 + (2 * x₁)⁻¹ * (2 / θ.1) = (θ.1 * x₁)⁻¹ := by
    field_simp [hθ.ne', hx₁]; simp
  rw [← hlim]
  refine (ht1.add (ht2.mul hx')).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  unfold gammaEx1Est
  field_simp

end Discrepancy3

end Papers.arxiv_2207_09573
