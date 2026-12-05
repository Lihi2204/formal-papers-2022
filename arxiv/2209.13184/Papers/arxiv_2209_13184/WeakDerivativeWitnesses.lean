module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Jie, Michael C Fu, "Using Importance
   Samping in Estimating Weak Derivative", arXiv:2209.13184 (v1),
   https://arxiv.org/abs/2209.13184. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_13184.WeakDerivativeExpectation
public import Papers.arxiv_2209_13184.ImportanceSampling
public import Mathlib.Probability.Distributions.Gamma
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Non-Vacuity Witnesses for Weak Derivative and ISWD Estimators

Provides unconditional, non-degenerate joint-hypothesis witnesses instantiating the CDF weak
derivative identity (`hasDerivAt_cdfOfDensity`), coordinatewise WD/ISWD sensitivity identities
(`hasDerivAt_integral_prodDensity_coord`, `integral_iswdCoordEstimator_eq_deriv`), and full
probability-space WD/ISWD expectation and unbiasedness identities
(`integral_wdCoordEstimator_eq`, `integral_wdCoordEstimator_eq_integral_iswdCoordEstimator`,
`integral_wdSumEstimator_eq_integral_iswdSumEstimator`,
`integral_wdIidEstimator_eq_integral_iswdIidEstimator`, `hasDerivAt_integral_wdCoordEstimator`,
`hasDerivAt_integral_wdIidEstimator`, `integral_iswdIidEstimator_eq_deriv`) from Cheng Jie and
Michael C. Fu, *Using Importance Sampling in Estimating Weak Derivative* (`arXiv:2209.13184v1`,
Sections 2.1, 2.2, and 3.2).
-/

public section

namespace Papers.arxiv_2209_13184

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

section DensityMoments

private lemma exponentialPDFReal_of_nonneg {r u : ℝ} (hu : 0 ≤ u) :
    exponentialPDFReal r u = r * Real.exp (-(r * u)) := by
  simp [exponentialPDFReal, gammaPDFReal, hu]

private lemma exponentialPDFReal_of_neg {r u : ℝ} (hu : ¬ 0 ≤ u) :
    exponentialPDFReal r u = 0 := by
  simp [exponentialPDFReal, gammaPDFReal, hu]

private lemma expPosDensity_of_nonneg {t u : ℝ} (hu : 0 ≤ u) :
    expPosDensity t u = t⁻¹ ^ 2 * u * Real.exp (-(t⁻¹ * u)) := by
  have hgam2 : Real.Gamma 2 = 1 := by simp
  have hrpow : u ^ ((2 : ℝ) - 1) = u := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  rw [expPosDensity_apply]
  simp only [gammaPDFReal, hu, ite_true, hgam2, div_one, hrpow, Real.rpow_two]

private lemma expPosDensity_of_neg {t u : ℝ} (hu : ¬ 0 ≤ u) : expPosDensity t u = 0 := by
  rw [expPosDensity_apply]; simp [gammaPDFReal, hu]

private lemma gammaPDFReal_integrable_and_integral {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (gammaPDFReal a r) ∧ ∫ x, gammaPDFReal a r x = 1 := by
  have hcongr : (fun x ↦ ENNReal.ofReal (gammaPDFReal a r x)) = gammaPDF a r := by
    ext x; simp only [gammaPDF, gammaPDFReal]
  have hint : Integrable (gammaPDFReal a r) := by
    refine ⟨(measurable_gammaPDFReal a r).aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral, Real.eNorm_of_nonneg (gammaPDFReal_nonneg ha hr _)]
    rw [hcongr, lintegral_gammaPDF_eq_one ha hr]; exact ENNReal.one_lt_top
  have hof := ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (gammaPDFReal_nonneg ha hr))
  rw [hcongr, lintegral_gammaPDF_eq_one ha hr] at hof
  exact ⟨hint, ENNReal.ofReal_eq_one.mp hof⟩

private lemma pow_mul_exponentialPDFReal_eq (n : ℕ) {r : ℝ} (hr : 0 < r) (u : ℝ) :
    u ^ n * exponentialPDFReal r u =
      ((n.factorial : ℝ) / r ^ n) * gammaPDFReal ((n + 1 : ℕ) : ℝ) r u := by
  by_cases hu : 0 ≤ u
  · have hr_ne : r ≠ 0 := ne_of_gt hr
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hgam : Real.Gamma ((n + 1 : ℕ) : ℝ) = (n.factorial : ℝ) := by
      simpa using Real.Gamma_nat_eq_factorial n
    have hrpow_r : r ^ ((n + 1 : ℕ) : ℝ) = r ^ n * r := by
      push_cast; rw [Real.rpow_add_one hr_ne n, Real.rpow_natCast]
    have hrpow_u : u ^ (((n + 1 : ℕ) : ℝ) - 1) = u ^ n := by
      push_cast; rw [add_sub_cancel_right, Real.rpow_natCast]
    have hgam_eq : gammaPDFReal ((n + 1 : ℕ) : ℝ) r u =
        r ^ ((n + 1 : ℕ) : ℝ) / Real.Gamma ((n + 1 : ℕ) : ℝ) *
          u ^ (((n + 1 : ℕ) : ℝ) - 1) * Real.exp (-(r * u)) := by simp [gammaPDFReal, hu]
    rw [exponentialPDFReal_of_nonneg hu, hgam_eq, hgam, hrpow_r, hrpow_u]
    field_simp [hr_ne, hfac_ne]
  · simp [exponentialPDFReal_of_neg hu, gammaPDFReal, hu]

private lemma integrable_pow_mul_exponentialPDFReal (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun u : ℝ ↦ u ^ n * exponentialPDFReal r u) := by
  rw [show (fun u : ℝ ↦ u ^ n * exponentialPDFReal r u) =
      fun u ↦ ((n.factorial : ℝ) / r ^ n) * gammaPDFReal ((n + 1 : ℕ) : ℝ) r u from
    funext (pow_mul_exponentialPDFReal_eq n hr)]
  exact (gammaPDFReal_integrable_and_integral (by positivity) hr).1.const_mul _

private lemma integrable_fin2_mul {u v : ℝ → ℝ}
    (hu : Integrable u volume) (hv : Integrable v volume) :
    Integrable (fun x : Fin 2 → ℝ ↦ u (x 0) * v (x 1)) volume :=
  ((measurePreserving_piFinTwo (fun _ : Fin 2 ↦ (volume : Measure ℝ))).integrable_comp_emb
    (MeasurableEquiv.piFinTwo _).measurableEmbedding
    (g := fun p : ℝ × ℝ ↦ u p.1 * v p.2)).mpr (hu.mul_prod hv)

private lemma integral_fin2_mul (u v : ℝ → ℝ) :
    ∫ x : Fin 2 → ℝ, u (x 0) * v (x 1) = (∫ a : ℝ, u a) * ∫ b : ℝ, v b := by
  rw [← integral_prod_mul u v]
  exact (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ (volume : Measure ℝ))).integral_comp'
    (fun p : ℝ × ℝ ↦ u p.1 * v p.2)

private lemma fin2_exp_linear_integrable_and_integral {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    Integrable (fun x : Fin 2 → ℝ ↦
      (x 0 + x 1) * (exponentialPDFReal t⁻¹ (x 0) * exponentialPDFReal r⁻¹ (x 1))) volume ∧
    (∫ x : Fin 2 → ℝ,
      (x 0 + x 1) * (exponentialPDFReal t⁻¹ (x 0) * exponentialPDFReal r⁻¹ (x 1))) = t + r := by
  have h1 := integrable_fin2_mul
    (by simpa using integrable_pow_mul_exponentialPDFReal 1 (inv_pos.mpr ht))
    (by simpa using integrable_pow_mul_exponentialPDFReal 0 (inv_pos.mpr hr))
  have h2 := integrable_fin2_mul
    (by simpa using integrable_pow_mul_exponentialPDFReal 0 (inv_pos.mpr ht))
    (by simpa using integrable_pow_mul_exponentialPDFReal 1 (inv_pos.mpr hr))
  have hint0 : ∀ s : ℝ, 0 < s → ∫ u : ℝ, exponentialPDFReal s u = 1 := fun s hs ↦ by
    have h0 : (fun u : ℝ ↦ exponentialPDFReal s u) = gammaPDFReal ((0 + 1 : ℕ) : ℝ) s := by
      ext u; simpa using pow_mul_exponentialPDFReal_eq 0 hs u
    rw [h0]; exact (gammaPDFReal_integrable_and_integral (by positivity) hs).2
  have hint1 : ∀ s : ℝ, 0 < s → ∫ u : ℝ, u * exponentialPDFReal s u = s⁻¹ := fun s hs ↦ by
    have h1' : (fun u : ℝ ↦ u * exponentialPDFReal s u) =
        fun u ↦ s⁻¹ * gammaPDFReal ((1 + 1 : ℕ) : ℝ) s u := by
      ext u; simpa using pow_mul_exponentialPDFReal_eq 1 hs u
    rw [h1', integral_const_mul,
      (gammaPDFReal_integrable_and_integral (by positivity) hs).2, mul_one]
  rw [show (fun x : Fin 2 → ℝ ↦
      (x 0 + x 1) * (exponentialPDFReal t⁻¹ (x 0) * exponentialPDFReal r⁻¹ (x 1))) =
      fun x ↦ (x 0 * exponentialPDFReal t⁻¹ (x 0)) * exponentialPDFReal r⁻¹ (x 1) +
        exponentialPDFReal t⁻¹ (x 0) * (x 1 * exponentialPDFReal r⁻¹ (x 1)) by ext x; ring]
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2,
    integral_fin2_mul (fun u ↦ u * exponentialPDFReal t⁻¹ u) (exponentialPDFReal r⁻¹),
    integral_fin2_mul (exponentialPDFReal t⁻¹) (fun v ↦ v * exponentialPDFReal r⁻¹ v),
    hint1 _ (inv_pos.mpr ht), hint0 _ (inv_pos.mpr hr),
    hint0 _ (inv_pos.mpr ht), hint1 _ (inv_pos.mpr hr)]
  simp

private lemma integrable_withDensity_of_mul {N : ℕ} {g : Fin N → ℝ → ℝ} {Y : (Fin N → ℝ) → ℝ}
    (hg_nonneg : ∀ j y, 0 ≤ g j y) (hg_meas : ∀ j, Measurable (g j))
    (h_int : Integrable (fun x : Fin N → ℝ ↦ Y x * prodDensity g x) volume) :
    Integrable Y (volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity g x))) := by
  have hprod_meas : Measurable (prodDensity g) := by
    rw [prodDensity_def]
    exact Finset.measurable_prod Finset.univ fun j _ ↦ (hg_meas j).comp (measurable_pi_apply j)
  rw [integrable_withDensity_iff hprod_meas.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine h_int.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hnn : 0 ≤ prodDensity g x := by
    rw [prodDensity_apply]; exact Finset.prod_nonneg fun j _ ↦ hg_nonneg j (x j)
  rw [ENNReal.toReal_ofReal hnn, mul_comm]

end DensityMoments

section CdfAndCoordinateWitnesses

/-- **Unconditional Witness for `hasDerivAt_cdfOfDensity` (Exponential Family)**:
For any scale $\theta > 0$ and $x \ge 0$, the Exponential CDF $F(x; \theta) =
\int_{-\infty}^x \theta^{-1} e^{-t/\theta}\,dt$ is differentiable at $\theta$ with
$\frac{\partial}{\partial \theta} F(x; \theta) =
\frac{1}{\theta} \int_{-\infty}^x \bigl(f^+(t; \theta) - f^-(t; \theta)\bigr)\,dt$. -/
theorem hasDerivAt_cdfOfDensity_exponential {θ x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) :
    HasDerivAt (fun t ↦ cdfOfDensity (fun y s ↦ exponentialPDFReal s⁻¹ y) t x)
      (expWeakCoeff θ * ∫ t in Set.Iic x, (expPosDensity θ t - expNegDensity θ t)) θ := by
  let C : ℝ := (2 / θ) * ((2 / θ) ^ 2 * x + 2 / θ)
  let bound : ℝ → ℝ := Set.indicator (Set.Icc 0 x) (fun _ ↦ C)
  have hint0 : Integrable (fun y ↦ exponentialPDFReal θ⁻¹ y) := by
    simpa using integrable_pow_mul_exponentialPDFReal 0 (inv_pos.mpr hθ)
  have hconst : IntegrableOn (fun _ : ℝ ↦ C) (Set.Icc 0 x ∩ Set.Iic x) volume :=
    integrableOn_const ((measure_mono Set.inter_subset_left).trans_lt measure_Icc_lt_top).ne
  refine hasDerivAt_cdfOfDensity (bound := bound) (hasWeakDensityDeriv_exponential hθ)
    (half_pos hθ) (fun t _ ↦ (measurable_exponentialPDFReal t⁻¹).aestronglyMeasurable.restrict)
    hint0.integrableOn
    ((integrableOn_indicator_iff measurableSet_Icc.nullMeasurableSet).mpr hconst) ?_
  intro y hyx hy0 t ht
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
  have ht_pos : 0 < t := by linarith
  have ht_inv_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
  have ht_inv_le : t⁻¹ ≤ 2 / θ := by
    have h2 : t⁻¹ < (θ / 2)⁻¹ := inv_strictAnti₀ (half_pos hθ) (by linarith)
    have h3 : (θ / 2)⁻¹ = 2 / θ := by ring
    linarith
  refine ⟨expWeakCoeff t * (expPosDensity t y - expNegDensity t y),
    hasDerivAt_exponentialPDFReal ht_pos hy0, ?_⟩
  dsimp only [bound]
  rcases lt_or_gt_of_ne hy0 with hy_neg | hy_pos
  · rw [expPosDensity_of_neg (not_le.mpr hy_neg), expNegDensity_apply,
      exponentialPDFReal_of_neg (not_le.mpr hy_neg), sub_self, mul_zero, norm_zero]
    exact Set.indicator_nonneg (fun _ _ ↦ by positivity) y
  · rw [Set.indicator_of_mem (show y ∈ Set.Icc 0 x from ⟨le_of_lt hy_pos, hyx⟩)]
    have hpos_nn : 0 ≤ expPosDensity t y := by
      rw [expPosDensity_apply]; exact gammaPDFReal_nonneg (by norm_num) ht_inv_pos y
    have hneg_nn : 0 ≤ expNegDensity t y := by
      rw [expNegDensity_apply]; exact exponentialPDFReal_nonneg ht_inv_pos y
    have hexp_le : Real.exp (-(t⁻¹ * y)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (le_of_lt ht_inv_pos) (le_of_lt hy_pos)))
    have habs : ‖expWeakCoeff t * (expPosDensity t y - expNegDensity t y)‖ ≤
        t⁻¹ * (expPosDensity t y + expNegDensity t y) := by
      rw [Real.norm_eq_abs, abs_mul, expWeakCoeff_apply, abs_of_pos ht_inv_pos]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq
        (by rw [abs_of_nonneg hpos_nn, abs_of_nonneg hneg_nn])) (le_of_lt ht_inv_pos)
    refine habs.trans ?_
    rw [expPosDensity_of_nonneg (le_of_lt hy_pos), expNegDensity_apply,
      exponentialPDFReal_of_nonneg (le_of_lt hy_pos)]
    have hterm1 : t⁻¹ ^ 2 * y * Real.exp (-(t⁻¹ * y)) ≤ (2 / θ) ^ 2 * x := by
      calc t⁻¹ ^ 2 * y * Real.exp (-(t⁻¹ * y)) ≤ t⁻¹ ^ 2 * y * 1 := by gcongr
        _ = t⁻¹ ^ 2 * y := mul_one _
        _ ≤ (2 / θ) ^ 2 * x := mul_le_mul
            (pow_le_pow_left₀ (le_of_lt ht_inv_pos) ht_inv_le 2) hyx
            (le_of_lt hy_pos) (sq_nonneg _)
    have hterm2 : t⁻¹ * Real.exp (-(t⁻¹ * y)) ≤ 2 / θ := by
      calc t⁻¹ * Real.exp (-(t⁻¹ * y)) ≤ t⁻¹ * 1 := by gcongr
        _ = t⁻¹ := mul_one _
        _ ≤ 2 / θ := ht_inv_le
    calc t⁻¹ * (t⁻¹ ^ 2 * y * Real.exp (-(t⁻¹ * y)) + t⁻¹ * Real.exp (-(t⁻¹ * y)))
        ≤ (2 / θ) * ((2 / θ) ^ 2 * x + 2 / θ) := by gcongr
      _ = C := rfl

private lemma exp_ball_one_half_props {t : ℝ} (ht : t ∈ Metric.ball (1 : ℝ) (1 / 2)) :
    0 < t ∧ t⁻¹ < 2 ∧ 2 / 3 < t⁻¹ := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
  have ht_pos : 0 < t := by linarith
  have ht_inv_lt : t⁻¹ < 2 := by
    have h2 := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : (1 : ℝ) / 2 < t)
    norm_num at h2; exact h2
  have ht_inv_gt : 2 / 3 < t⁻¹ := by
    have h2 := inv_strictAnti₀ ht_pos (by linarith : t < 3 / 2)
    norm_num at h2; exact h2
  exact ⟨ht_pos, ht_inv_lt, ht_inv_gt⟩

private lemma abs_exp_weak_deriv_le (u : ℝ) {t : ℝ} (ht : t ∈ Metric.ball (1 : ℝ) (1 / 2)) :
    |expWeakCoeff t * (expPosDensity t u - expNegDensity t u)| ≤
      (12 * u + 6) * exponentialPDFReal (2 / 3) u := by
  obtain ⟨ht_pos, ht_inv_lt, ht_inv_gt⟩ := exp_ball_one_half_props ht
  have ht_inv_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
  by_cases hu : 0 ≤ u
  · have hpos_nn : 0 ≤ expPosDensity t u := by
      rw [expPosDensity_apply]; exact gammaPDFReal_nonneg (by norm_num) ht_inv_pos u
    have hneg_nn : 0 ≤ expNegDensity t u := by
      rw [expNegDensity_apply]; exact exponentialPDFReal_nonneg ht_inv_pos u
    have hexp_le : Real.exp (-(t⁻¹ * u)) ≤ Real.exp (-(2 / 3 * u)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h1 : |expPosDensity t u - expNegDensity t u| ≤
        (4 * u + 2) * Real.exp (-(2 / 3 * u)) := by
      have hsub := (abs_sub (expPosDensity t u) (expNegDensity t u)).trans_eq
        (by rw [abs_of_nonneg hpos_nn, abs_of_nonneg hneg_nn])
      rw [expPosDensity_of_nonneg hu, expNegDensity_apply, exponentialPDFReal_of_nonneg hu]
        at hsub ⊢
      have hp1 : t⁻¹ ^ 2 * u * Real.exp (-(t⁻¹ * u)) ≤ 4 * u * Real.exp (-(2 / 3 * u)) := by
        have hsq : t⁻¹ ^ 2 ≤ 4 := by nlinarith
        calc t⁻¹ ^ 2 * u * Real.exp (-(t⁻¹ * u)) ≤ 4 * u * Real.exp (-(t⁻¹ * u)) := by gcongr
          _ ≤ 4 * u * Real.exp (-(2 / 3 * u)) := by gcongr
      have hp2 : t⁻¹ * Real.exp (-(t⁻¹ * u)) ≤ 2 * Real.exp (-(2 / 3 * u)) := by
        calc t⁻¹ * Real.exp (-(t⁻¹ * u)) ≤ 2 * Real.exp (-(t⁻¹ * u)) := by gcongr
          _ ≤ 2 * Real.exp (-(2 / 3 * u)) := by gcongr
      calc |t⁻¹ ^ 2 * u * Real.exp (-(t⁻¹ * u)) - t⁻¹ * Real.exp (-(t⁻¹ * u))|
          ≤ t⁻¹ ^ 2 * u * Real.exp (-(t⁻¹ * u)) + t⁻¹ * Real.exp (-(t⁻¹ * u)) := hsub
        _ ≤ 4 * u * Real.exp (-(2 / 3 * u)) + 2 * Real.exp (-(2 / 3 * u)) := add_le_add hp1 hp2
        _ = (4 * u + 2) * Real.exp (-(2 / 3 * u)) := by ring
    rw [abs_mul, expWeakCoeff_apply, abs_of_pos ht_inv_pos, exponentialPDFReal_of_nonneg hu]
    calc t⁻¹ * |expPosDensity t u - expNegDensity t u| ≤
          2 * ((4 * u + 2) * Real.exp (-(2 / 3 * u))) := by gcongr
      _ = (12 * u + 6) * ((2 / 3) * Real.exp (-(2 / 3 * u))) := by ring
  · simp only [expPosDensity_of_neg hu, expNegDensity_apply, exponentialPDFReal_of_neg hu,
      sub_self, mul_zero, abs_zero]
    exact le_rfl

private lemma exp_linear_coord_deriv_bound {r : ℝ} (hr : 0 < r) (u v : ℝ)
    {t : ℝ} (ht : t ∈ Metric.ball (1 : ℝ) (1 / 2)) :
    ‖((u + v) * exponentialPDFReal r v) *
        (expWeakCoeff t * (expPosDensity t u - expNegDensity t u))‖ ≤
      ((12 * u ^ 2 + 18 * u + 6) * exponentialPDFReal (2 / 3) u) *
        ((v + 1) * exponentialPDFReal r v) := by
  have hg₀_nn : 0 ≤ (12 * u ^ 2 + 18 * u + 6) * exponentialPDFReal (2 / 3) u := by
    by_cases hu : 0 ≤ u
    · exact mul_nonneg (by nlinarith) (exponentialPDFReal_nonneg (by norm_num) u)
    · rw [exponentialPDFReal_of_neg hu, mul_zero]
  have hg₁_nn : 0 ≤ (v + 1) * exponentialPDFReal r v := by
    by_cases hv : 0 ≤ v
    · exact mul_nonneg (by linarith) (exponentialPDFReal_nonneg hr v)
    · rw [exponentialPDFReal_of_neg hv, mul_zero]
  by_cases hu : 0 ≤ u
  · by_cases hv : 0 ≤ v
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ u + v),
        abs_of_nonneg (exponentialPDFReal_nonneg hr v)]
      have hY : u + v ≤ (u + 1) * (v + 1) := by nlinarith
      have hd := abs_exp_weak_deriv_le u ht
      have hfr := exponentialPDFReal_nonneg hr v
      calc (u + v) * exponentialPDFReal r v *
            |expWeakCoeff t * (expPosDensity t u - expNegDensity t u)|
          ≤ ((u + 1) * (v + 1)) * exponentialPDFReal r v *
              ((12 * u + 6) * exponentialPDFReal (2 / 3) u) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hY hfr) hd (abs_nonneg _)
              (mul_nonneg (by nlinarith) hfr)
        _ = _ := by ring
    · simp only [exponentialPDFReal_of_neg hv, mul_zero, zero_mul, norm_zero]
      exact le_rfl
  · rw [expPosDensity_of_neg hu, expNegDensity_apply, exponentialPDFReal_of_neg hu,
      sub_self, mul_zero, mul_zero, norm_zero]
    exact mul_nonneg hg₀_nn hg₁_nn

private lemma integrable_poly2_mul_exp23 :
    Integrable (fun u : ℝ ↦ (12 * u ^ 2 + 18 * u + 6) * exponentialPDFReal (2 / 3) u) := by
  have h2 := (integrable_pow_mul_exponentialPDFReal 2 (by norm_num : (0 : ℝ) < 2 / 3)).const_mul 12
  have h1 := (integrable_pow_mul_exponentialPDFReal 1 (by norm_num : (0 : ℝ) < 2 / 3)).const_mul 18
  have h0 := (integrable_pow_mul_exponentialPDFReal 0 (by norm_num : (0 : ℝ) < 2 / 3)).const_mul 6
  rw [show (fun u : ℝ ↦ (12 * u ^ 2 + 18 * u + 6) * exponentialPDFReal (2 / 3) u) =
      fun u ↦ 12 * (u ^ 2 * exponentialPDFReal (2 / 3) u) +
        18 * (u ^ 1 * exponentialPDFReal (2 / 3) u) +
        6 * (u ^ 0 * exponentialPDFReal (2 / 3) u) by ext u; ring]
  exact (h2.add h1).add h0

private lemma integrable_lin1_mul_exp {r : ℝ} (hr : 0 < r) :
    Integrable (fun v : ℝ ↦ (v + 1) * exponentialPDFReal r v) := by
  rw [show (fun v : ℝ ↦ (v + 1) * exponentialPDFReal r v) =
      fun v ↦ v ^ 1 * exponentialPDFReal r v + v ^ 0 * exponentialPDFReal r v by ext v; ring]
  exact (integrable_pow_mul_exponentialPDFReal 1 hr).add
    (integrable_pow_mul_exponentialPDFReal 0 hr)

private lemma exp_supp_fin2 (i : Fin 2) (x : Fin 2 → ℝ)
    (hx : (x 0 + x 1) * (expPosDensity 1 (x i) - expNegDensity 1 (x i)) *
      prodDensityExcept (fun _ y ↦ exponentialPDFReal 1⁻¹ y) i x ≠ 0) :
    exponentialPDFReal 1⁻¹ (x i) ≠ 0 := by
  by_cases hxi : 0 ≤ x i
  · rw [exponentialPDFReal_of_nonneg hxi]; exact mul_ne_zero (by norm_num) (Real.exp_ne_zero _)
  · have hpos0 : expPosDensity 1 (x i) = 0 := expPosDensity_of_neg hxi
    have hneg0 : expNegDensity 1 (x i) = 0 := by
      rw [expNegDensity_apply, exponentialPDFReal_of_neg hxi]
    rw [hpos0, hneg0, sub_self, mul_zero, zero_mul] at hx
    exact False.elim (hx rfl)

private lemma exp_fin2_coord0_dom_hyps {r : ℝ} (hr : 0 < r) :
    let f : Fin 2 → ℝ → ℝ → ℝ := fun _ y t ↦ exponentialPDFReal t⁻¹ y
    let fPos : Fin 2 → ℝ → ℝ → ℝ := fun _ y t ↦ expPosDensity t y
    let fNeg : Fin 2 → ℝ → ℝ → ℝ := fun _ y t ↦ expNegDensity t y
    let c : Fin 2 → ℝ → ℝ := fun _ t ↦ expWeakCoeff t
    let Θ : Fin 2 → ℝ := ![1, r]
    let Y : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + x 1
    let bound : (Fin 2 → ℝ) → ℝ := fun x ↦
      ((12 * x 0 ^ 2 + 18 * x 0 + 6) * exponentialPDFReal (2 / 3) (x 0)) *
        ((x 1 + 1) * exponentialPDFReal r⁻¹ (x 1))
    (∀ t ∈ Metric.ball (Θ 0) (1 / 2), AEStronglyMeasurable
      (fun x : Fin 2 → ℝ ↦ Y x * prodDensity
        (Function.update (fun j y ↦ f j y (Θ j)) 0 (fun y ↦ f 0 y t)) x) volume) ∧
    Integrable (fun x : Fin 2 → ℝ ↦ Y x * prodDensity (fun j y ↦ f j y (Θ j)) x) volume ∧
    AEStronglyMeasurable
      (fun x : Fin 2 → ℝ ↦ c 0 (Θ 0) * (Y x *
        (prodDensity (Function.update (fun j y ↦ f j y (Θ j)) 0 (fun y ↦ fPos 0 y (Θ 0))) x -
         prodDensity (Function.update (fun j y ↦ f j y (Θ j)) 0 (fun y ↦ fNeg 0 y (Θ 0))) x)))
      volume ∧
    Integrable bound volume ∧
    (∀ x : Fin 2 → ℝ, x 0 ∉ ({0} : Set ℝ) → ∀ t ∈ Metric.ball (Θ 0) (1 / 2),
      ∃ d, HasDerivAt
        (fun s ↦ Y x * prodDensity
          (Function.update (fun j y ↦ f j y (Θ j)) 0 (fun y ↦ f 0 y s)) x) d t ∧
        ‖d‖ ≤ bound x) := by
  intro f fPos fNeg c Θ Y bound
  have hΘ0 : Θ 0 = 1 := rfl
  have hΘ1 : Θ 1 = r := rfl
  have hprod_eq : ∀ t : ℝ, ∀ x : Fin 2 → ℝ,
      Y x * prodDensity (Function.update (fun j y ↦ f j y (Θ j)) 0 (fun y ↦ f 0 y t)) x =
      (x 0 + x 1) * (exponentialPDFReal t⁻¹ (x 0) * exponentialPDFReal r⁻¹ (x 1)) := fun t x ↦ by
    simp only [Y, prodDensity_apply, Fin.prod_univ_two, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), f, hΘ1]
  refine ⟨?_, ?_, ?_,
    integrable_fin2_mul integrable_poly2_mul_exp23 (integrable_lin1_mul_exp (inv_pos.mpr hr)), ?_⟩
  · intro t _; simp_rw [hprod_eq t]
    exact (((measurable_pi_apply 0).add (measurable_pi_apply 1)).mul
      (((measurable_exponentialPDFReal t⁻¹).comp (measurable_pi_apply 0)).mul
        ((measurable_exponentialPDFReal r⁻¹).comp (measurable_pi_apply 1)))).aestronglyMeasurable
  · have hupd : Function.update (fun j y ↦ f j y (Θ j)) 0 (fun y ↦ f 0 y (Θ 0)) =
        fun j y ↦ f j y (Θ j) := Function.update_eq_self_iff.mpr rfl
    rw [← hupd]; simp_rw [hprod_eq (Θ 0)]
    exact (fin2_exp_linear_integrable_and_integral (by rw [hΘ0]; exact zero_lt_one) hr).1
  · have hm : Measurable (fun x : Fin 2 → ℝ ↦ (Θ 0)⁻¹ * ((x 0 + x 1) *
        (gammaPDFReal 2 (Θ 0)⁻¹ (x 0) * exponentialPDFReal r⁻¹ (x 1) -
         exponentialPDFReal (Θ 0)⁻¹ (x 0) * exponentialPDFReal r⁻¹ (x 1)))) :=
      (((measurable_pi_apply 0).add (measurable_pi_apply 1)).mul
        ((((measurable_gammaPDFReal 2 (Θ 0)⁻¹).comp (measurable_pi_apply 0)).mul
          ((measurable_exponentialPDFReal r⁻¹).comp (measurable_pi_apply 1))).sub
          (((measurable_exponentialPDFReal (Θ 0)⁻¹).comp (measurable_pi_apply 0)).mul
            ((measurable_exponentialPDFReal r⁻¹).comp (measurable_pi_apply 1))))).const_mul _
    simpa only [c, expWeakCoeff_apply, Y, prodDensity_apply, Fin.prod_univ_two,
      Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      fPos, expPosDensity_apply, fNeg, expNegDensity_apply, f, hΘ1] using hm.aestronglyMeasurable
  · intro x hx0 t ht; rw [hΘ0] at ht
    obtain ⟨ht_pos, _, _⟩ := exp_ball_one_half_props ht
    rw [show (fun s ↦ Y x * prodDensity
        (Function.update (fun j y ↦ f j y (Θ j)) 0 (fun y ↦ f 0 y s)) x) =
        fun s ↦ (Y x * exponentialPDFReal r⁻¹ (x 1)) * exponentialPDFReal s⁻¹ (x 0) by
      ext s; rw [hprod_eq s x]; ring]
    exact ⟨(Y x * exponentialPDFReal r⁻¹ (x 1)) *
        (expWeakCoeff t * (expPosDensity t (x 0) - expNegDensity t (x 0))),
      (hasDerivAt_exponentialPDFReal ht_pos hx0).const_mul _,
      exp_linear_coord_deriv_bound (inv_pos.mpr hr) (x 0) (x 1) ht⟩

/-- **Unconditional Non-Degenerate Witness for Coordinatewise WD and ISWD** (`main.tex`,
Sections 2.1, 2.2, and 3.2):
For $N = 2$ independent Exponential coordinates with $\Theta = (1, 2)$, $i = 0$, and linear
payoff $Y(x) = x_0 + x_1$, the coordinatewise WD derivative identity
(`hasDerivAt_integral_prodDensity_coord`) and ISWD unbiasedness identity
(`integral_iswdCoordEstimator_eq_deriv`) hold jointly and evaluate to
$\frac{\partial}{\partial \theta_0}\mathbb{E}[X_0 + X_1] = 1$. -/
theorem coordinatewise_iswd_nonvacuity_witness :
    let f : Fin 2 → ℝ → ℝ → ℝ := fun _ y t ↦ exponentialPDFReal t⁻¹ y
    let fPos : Fin 2 → ℝ → ℝ → ℝ := fun _ y t ↦ expPosDensity t y
    let fNeg : Fin 2 → ℝ → ℝ → ℝ := fun _ y t ↦ expNegDensity t y
    let c : Fin 2 → ℝ → ℝ := fun _ t ↦ expWeakCoeff t
    let Θ : Fin 2 → ℝ := ![1, 2]
    let Y : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + x 1
    HasDerivAt
      (fun t ↦ ∫ x : Fin 2 → ℝ, Y x * prodDensity
        (Function.update (fun j y ↦ f j y (Θ j)) 0 (fun y ↦ f 0 y t)) x)
      (∫ x : Fin 2 → ℝ, iswdCoordEstimator (fun j ↦ c j (Θ j))
        (fun j y ↦ f j y (Θ j)) (fun j y ↦ fPos j y (Θ j)) (fun j y ↦ fNeg j y (Θ j)) Y 0 x *
        prodDensity (fun j y ↦ f j y (Θ j)) x)
      (Θ 0) ∧
    (∫ x : Fin 2 → ℝ, iswdCoordEstimator (fun j ↦ c j (Θ j))
        (fun j y ↦ f j y (Θ j)) (fun j y ↦ fPos j y (Θ j)) (fun j y ↦ fNeg j y (Θ j)) Y 0 x *
        prodDensity (fun j y ↦ f j y (Θ j)) x) = 1 := by
  intro f fPos fNeg c Θ Y
  have hwd : HasWeakDensityDeriv (f 0) (fPos 0) (fNeg 0) (c 0) {0} (Θ 0) :=
    hasWeakDensityDeriv_exponential zero_lt_one
  have hsupp : ∀ x : Fin 2 → ℝ,
      Y x * (fPos 0 (x 0) (Θ 0) - fNeg 0 (x 0) (Θ 0)) *
        prodDensityExcept (fun j y ↦ f j y (Θ j)) 0 x ≠ 0 → f 0 (x 0) (Θ 0) ≠ 0 := by
    intro x hx
    by_cases hx0 : 0 ≤ x 0
    · dsimp only [f, Θ]; rw [exponentialPDFReal_of_nonneg hx0]
      exact mul_ne_zero (inv_ne_zero one_ne_zero) (Real.exp_ne_zero _)
    · have hpos0 : fPos 0 (x 0) (Θ 0) = 0 := expPosDensity_of_neg hx0
      have hneg0 : fNeg 0 (x 0) (Θ 0) = 0 := by
        dsimp only [fNeg, Θ]; rw [expNegDensity_apply, exponentialPDFReal_of_neg hx0]
      rw [hpos0, hneg0, sub_self, mul_zero, zero_mul] at hx
      exact False.elim (hx rfl)
  obtain ⟨h_meas, h_int, hd_meas, hbound_int, hderiv⟩ :=
    exp_fin2_coord0_dom_hyps (by norm_num : (0 : ℝ) < 2)
  have h_wd := hasDerivAt_integral_prodDensity_coord f fPos fNeg c Θ 0 hwd Y
    (by norm_num) h_meas h_int hd_meas hbound_int hderiv
  have h_iswd := integral_iswdCoordEstimator_eq_deriv f fPos fNeg c Θ 0 hwd Y hsupp
    (by norm_num) h_meas h_int hd_meas hbound_int hderiv
  refine ⟨h_iswd, ?_⟩
  have h_eval : ∀ t ∈ Metric.ball (Θ 0) (1 / 2),
      (∫ x : Fin 2 → ℝ, Y x * prodDensity
        (Function.update (fun j y ↦ f j y (Θ j)) 0 (fun y ↦ f 0 y t)) x) = t + 2 := by
    intro t ht; obtain ⟨ht_pos, _, _⟩ := exp_ball_one_half_props ht
    rw [show (fun x : Fin 2 → ℝ ↦ Y x * prodDensity
        (Function.update (fun j y ↦ f j y (Θ j)) 0 (fun y ↦ f 0 y t)) x) =
        fun x ↦ (x 0 + x 1) * (exponentialPDFReal t⁻¹ (x 0) * exponentialPDFReal 2⁻¹ (x 1)) by
      ext x; simp only [Y, prodDensity_apply, Fin.prod_univ_two, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), f, Θ, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]]
    exact (fin2_exp_linear_integrable_and_integral ht_pos (by norm_num)).2
  have h_one : HasDerivAt
      (fun t ↦ ∫ x : Fin 2 → ℝ, Y x * prodDensity
        (Function.update (fun j y ↦ f j y (Θ j)) 0 (fun y ↦ f 0 y t)) x)
      1 (Θ 0) :=
    ((hasDerivAt_id (Θ 0)).add_const 2).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.ball_mem_nhds (Θ 0) (by norm_num)) h_eval)
  exact (h_iswd.unique h_wd).trans (h_wd.unique h_one)

end CdfAndCoordinateWitnesses

section FullSpaceIidWitness

private lemma map_prod_pi_update_withDensity {N : ℕ} {β : Type*} [MeasurableSpace β]
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (ν : Measure β) [IsProbabilityMeasure ν]
    (g : β → Fin N → ℝ) (hg_meas : Measurable g) (f₀ gᵢ : ℝ → ℝ)
    (hf₀_nn : ∀ y, 0 ≤ f₀ y) (hgᵢ_nn : ∀ y, 0 ≤ gᵢ y)
    (hf₀_m : Measurable f₀) (hgᵢ_m : Measurable gᵢ)
    (hμ₀ : μ₀ = volume.withDensity (fun y ↦ ENNReal.ofReal (f₀ y)))
    (hνi : ∀ i : Fin N, ν.map (fun b ↦ g b i) = volume.withDensity (fun y ↦ ENNReal.ofReal (gᵢ y)))
    (i : Fin N) :
    ((Measure.pi (fun _ : Fin N ↦ μ₀)).prod ν).map
      (fun ω : (Fin N → ℝ) × β ↦ Function.update ω.1 i (g ω.2 i)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal
        (prodDensity (Function.update (fun _ ↦ f₀) i gᵢ) x)) := by
  let P₀ := Measure.pi (fun _ : Fin N ↦ μ₀)
  let μ' := ν.map (fun b ↦ g b i)
  have hgi_meas : Measurable (fun b : β ↦ g b i) := (measurable_pi_apply i).comp hg_meas
  have hμ'_prob : IsProbabilityMeasure μ' := by dsimp only [μ']; infer_instance
  have hpi_inst : ∀ j : Fin N, IsProbabilityMeasure (Function.update (fun _ : Fin N ↦ μ₀) i μ' j) :=
    fun j ↦ by by_cases hj : j = i <;> simp [hj, ‹IsProbabilityMeasure μ₀›, hμ'_prob]
  have hupd_meas : Measurable (fun p : (Fin N → ℝ) × ℝ ↦ Function.update p.1 i p.2) :=
    measurable_pi_iff.mpr fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa using measurable_snd
      · simp only [Function.update_of_ne hj]; exact (measurable_pi_apply j).comp measurable_fst
  have hmap_base : (P₀.prod μ').map (fun p ↦ Function.update p.1 i p.2) =
      Measure.pi (Function.update (fun _ : Fin N ↦ μ₀) i μ') := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    have hpre : (fun p : (Fin N → ℝ) × ℝ ↦ Function.update p.1 i p.2) ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi (Function.update s i Set.univ)) ×ˢ s i := by
      ext p; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
      refine ⟨fun h ↦ ⟨fun j ↦ ?_, by simpa using h i⟩, fun ⟨h1, h2⟩ j ↦ ?_⟩
      · by_cases hj : j = i
        · subst hj; simp
        · simpa [hj] using h j
      · by_cases hj : j = i
        · subst hj; simpa using h2
        · simpa [hj] using h1 j
    have hs_upd : ∀ j, MeasurableSet (Function.update s i Set.univ j) := fun j ↦ by
      by_cases hj : j = i <;> simp [hj, hs j]
    rw [Measure.map_apply hupd_meas (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod,
      Measure.pi_pi _ (Function.update s i Set.univ)]
    have hprod_upd : ∏ j : Fin N, μ₀ (Function.update s i Set.univ j) =
        ∏ j ∈ univ.erase i, μ₀ (s j) := by
      rw [← Finset.mul_prod_erase univ _ (mem_univ i), Function.update_self, measure_univ, one_mul]
      exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    rw [hprod_upd, ← Finset.mul_prod_erase univ (fun j ↦ Function.update (fun _ ↦ μ₀) i μ' j (s j))
      (mem_univ i), Function.update_self, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  have hpair : (P₀.prod ν).map (fun ω : (Fin N → ℝ) × β ↦ (ω.1, g ω.2 i)) = P₀.prod μ' :=
    ((MeasurePreserving.id P₀).prod
      (⟨hgi_meas, rfl⟩ : MeasurePreserving (fun b ↦ g b i) ν μ')).map_eq
  have hpair_meas : Measurable (fun ω : (Fin N → ℝ) × β ↦ (ω.1, g ω.2 i)) :=
    measurable_fst.prodMk (hgi_meas.comp measurable_snd)
  have hcomp : (fun ω : (Fin N → ℝ) × β ↦ Function.update ω.1 i (g ω.2 i)) =
      (fun p : (Fin N → ℝ) × ℝ ↦ Function.update p.1 i p.2) ∘
        (fun ω : (Fin N → ℝ) × β ↦ (ω.1, g ω.2 i)) := rfl
  have hmap : ((Measure.pi (fun _ : Fin N ↦ μ₀)).prod ν).map
      (fun ω : (Fin N → ℝ) × β ↦ Function.update ω.1 i (g ω.2 i)) =
      Measure.pi (Function.update (fun _ : Fin N ↦ μ₀) i μ') := by
    rw [hcomp, ← Measure.map_map hupd_meas hpair_meas, hpair, hmap_base]
  rw [hmap]; dsimp only [μ']; rw [hμ₀, hνi i]
  have hpi : Measure.pi (Function.update
      (fun _ : Fin N ↦ volume.withDensity (fun y ↦ ENNReal.ofReal (f₀ y)))
      i (volume.withDensity (fun y ↦ ENNReal.ofReal (gᵢ y)))) =
      Measure.pi (fun j ↦ volume.withDensity (fun y ↦ ENNReal.ofReal
        (Function.update (fun _ ↦ f₀) i gᵢ j y))) := by
    congr 1; funext j; by_cases hj : j = i <;> simp [hj]
  rw [hpi, TauCeti.pi_withDensity (fun _ : Fin N ↦ (volume : Measure ℝ)) fun j ↦ ?_]
  · congr 1; ext x; simp only [prodDensity_apply]
    refine (ENNReal.ofReal_prod_of_nonneg fun j _ ↦ ?_).symm
    by_cases hj : j = i <;> simp [hj, hf₀_nn, hgᵢ_nn]
  · by_cases hj : j = i <;> simp [hj, hf₀_m.ennreal_ofReal, hgᵢ_m.ennreal_ofReal]

private lemma integrable_fin2_linear_gamma_exp (i : Fin 2) :
    Integrable (fun x : Fin 2 → ℝ ↦
      (x 0 + x 1) * prodDensity
        (Function.update (fun _ y ↦ exponentialPDFReal 1⁻¹ y) i (fun y ↦ expPosDensity 1 y)) x)
      volume := by
  have hexpPos1 : ∀ u, expPosDensity 1 u = u * exponentialPDFReal 1 u := fun u ↦ by
    by_cases hu : 0 ≤ u
    · rw [expPosDensity_of_nonneg hu, exponentialPDFReal_of_nonneg hu]; simp
    · rw [expPosDensity_of_neg hu, exponentialPDFReal_of_neg hu, mul_zero]
  have h2 := integrable_pow_mul_exponentialPDFReal 2 zero_lt_one
  have h1 := integrable_pow_mul_exponentialPDFReal 1 zero_lt_one
  have h0 : Integrable (exponentialPDFReal 1) volume := by
    simpa using integrable_pow_mul_exponentialPDFReal 0 zero_lt_one
  fin_cases i
  · change Integrable (fun x : Fin 2 → ℝ ↦
        (x 0 + x 1) * prodDensity
          (Function.update (fun _ y ↦ exponentialPDFReal 1⁻¹ y) 0 (fun y ↦ expPosDensity 1 y)) x)
      volume
    rw [show (fun x : Fin 2 → ℝ ↦
        (x 0 + x 1) * prodDensity
          (Function.update (fun _ y ↦ exponentialPDFReal 1⁻¹ y) 0 (fun y ↦ expPosDensity 1 y)) x) =
        fun x ↦ (x 0 ^ 2 * exponentialPDFReal 1 (x 0)) * exponentialPDFReal 1 (x 1) +
          (x 0 ^ 1 * exponentialPDFReal 1 (x 0)) * (x 1 ^ 1 * exponentialPDFReal 1 (x 1)) by
      ext x; simp only [prodDensity_apply, Fin.prod_univ_two, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), inv_one, hexpPos1]; ring]
    exact (integrable_fin2_mul h2 h0).add (integrable_fin2_mul h1 h1)
  · change Integrable (fun x : Fin 2 → ℝ ↦
        (x 0 + x 1) * prodDensity
          (Function.update (fun _ y ↦ exponentialPDFReal 1⁻¹ y) 1 (fun y ↦ expPosDensity 1 y)) x)
      volume
    rw [show (fun x : Fin 2 → ℝ ↦
        (x 0 + x 1) * prodDensity
          (Function.update (fun _ y ↦ exponentialPDFReal 1⁻¹ y) 1 (fun y ↦ expPosDensity 1 y)) x) =
        fun x ↦ (x 0 ^ 1 * exponentialPDFReal 1 (x 0)) * (x 1 ^ 1 * exponentialPDFReal 1 (x 1)) +
          exponentialPDFReal 1 (x 0) * (x 1 ^ 2 * exponentialPDFReal 1 (x 1)) by
      ext x; simp only [prodDensity_apply, Fin.prod_univ_two, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), inv_one, hexpPos1]; ring]
    exact (integrable_fin2_mul h1 h1).add (integrable_fin2_mul h0 h2)

private lemma exp_fin2_iid_dom_hyps :
    let f : ℝ → ℝ → ℝ := fun y t ↦ exponentialPDFReal t⁻¹ y
    let Y : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + x 1
    let boundIid : (Fin 2 → ℝ) → ℝ := fun x ↦
      ((12 * x 0 ^ 2 + 18 * x 0 + 6) * exponentialPDFReal (2 / 3) (x 0)) *
        ((3 * x 1 + 3) * exponentialPDFReal (2 / 3) (x 1)) +
      ((3 * x 0 + 3) * exponentialPDFReal (2 / 3) (x 0)) *
        ((12 * x 1 ^ 2 + 18 * x 1 + 6) * exponentialPDFReal (2 / 3) (x 1))
    (∀ t ∈ Metric.ball (1 : ℝ) (1 / 2), AEStronglyMeasurable
      (fun x : Fin 2 → ℝ ↦ Y x * prodDensity (fun _ y ↦ f y t) x) volume) ∧
    Integrable boundIid volume ∧
    (∀ x : Fin 2 → ℝ, (∀ i : Fin 2, x i ∉ ({0} : Set ℝ)) →
      ∀ t ∈ Metric.ball (1 : ℝ) (1 / 2),
      ∃ d, HasDerivAt (fun s ↦ Y x * prodDensity (fun _ y ↦ f y s) x) d t ∧
        ‖d‖ ≤ boundIid x) := by
  intro f Y boundIid
  have hlin3 : Integrable (fun v : ℝ ↦ (3 * v + 3) * exponentialPDFReal (2 / 3) v) volume := by
    rw [show (fun v : ℝ ↦ (3 * v + 3) * exponentialPDFReal (2 / 3) v) =
        fun v ↦ 3 * ((v + 1) * exponentialPDFReal (2 / 3) v) by ext v; ring]
    exact (integrable_lin1_mul_exp (by norm_num)).const_mul 3
  refine ⟨?_, (integrable_fin2_mul integrable_poly2_mul_exp23 hlin3).add
      (integrable_fin2_mul hlin3 integrable_poly2_mul_exp23), ?_⟩
  · intro t _
    rw [show (fun x : Fin 2 → ℝ ↦ Y x * prodDensity (fun _ y ↦ f y t) x) =
        fun x ↦ (x 0 + x 1) * (exponentialPDFReal t⁻¹ (x 0) * exponentialPDFReal t⁻¹ (x 1)) by
      ext x; simp only [Y, prodDensity_apply, Fin.prod_univ_two, f]]
    exact (((measurable_pi_apply 0).add (measurable_pi_apply 1)).mul
      (((measurable_exponentialPDFReal t⁻¹).comp (measurable_pi_apply 0)).mul
        ((measurable_exponentialPDFReal t⁻¹).comp (measurable_pi_apply 1)))).aestronglyMeasurable
  · intro x hx t ht
    obtain ⟨ht_pos, ht_inv_lt, _⟩ := exp_ball_one_half_props ht
    rw [show (fun s ↦ Y x * prodDensity (fun _ y ↦ f y s) x) =
        fun s ↦ (x 0 + x 1) * (exponentialPDFReal s⁻¹ (x 0) * exponentialPDFReal s⁻¹ (x 1)) by
      ext s; simp only [Y, prodDensity_apply, Fin.prod_univ_two, f]]
    refine ⟨(x 0 + x 1) *
        ((expWeakCoeff t * (expPosDensity t (x 0) - expNegDensity t (x 0))) *
            exponentialPDFReal t⁻¹ (x 1) +
          exponentialPDFReal t⁻¹ (x 0) *
            (expWeakCoeff t * (expPosDensity t (x 1) - expNegDensity t (x 1)))),
      ((hasDerivAt_exponentialPDFReal ht_pos (hx 0)).mul
        (hasDerivAt_exponentialPDFReal ht_pos (hx 1))).const_mul (x 0 + x 1), ?_⟩
    have hf_le : ∀ v, 0 ≤ exponentialPDFReal t⁻¹ v ∧
        exponentialPDFReal t⁻¹ v ≤ 3 * exponentialPDFReal (2 / 3) v := fun v ↦ by
      refine ⟨exponentialPDFReal_nonneg (inv_pos.mpr ht_pos) v, ?_⟩
      by_cases hv : 0 ≤ v
      · rw [exponentialPDFReal_of_nonneg hv, exponentialPDFReal_of_nonneg hv]
        have hexp : Real.exp (-(t⁻¹ * v)) ≤ Real.exp (-(2 / 3 * v)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        calc t⁻¹ * Real.exp (-(t⁻¹ * v)) ≤ 2 * Real.exp (-(2 / 3 * v)) :=
              mul_le_mul (le_of_lt ht_inv_lt) hexp (Real.exp_nonneg _) (by positivity)
          _ = 3 * ((2 / 3) * Real.exp (-(2 / 3 * v))) := by ring
      · rw [exponentialPDFReal_of_neg hv, exponentialPDFReal_of_neg hv, mul_zero]
    have hterm : ∀ u v,
        ‖((u + v) * exponentialPDFReal t⁻¹ v) *
            (expWeakCoeff t * (expPosDensity t u - expNegDensity t u))‖ ≤
          ((12 * u ^ 2 + 18 * u + 6) * exponentialPDFReal (2 / 3) u) *
            ((3 * v + 3) * exponentialPDFReal (2 / 3) v) := fun u v ↦ by
      have hb := exp_linear_coord_deriv_bound (by norm_num : (0 : ℝ) < 2 / 3) u v ht
      have hf23_nn := exponentialPDFReal_nonneg (by norm_num : (0 : ℝ) < 2 / 3) v
      have h3 : ‖((u + v) * exponentialPDFReal t⁻¹ v) *
            (expWeakCoeff t * (expPosDensity t u - expNegDensity t u))‖ ≤
          3 * ‖((u + v) * exponentialPDFReal (2 / 3) v) *
            (expWeakCoeff t * (expPosDensity t u - expNegDensity t u))‖ := by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_le v).1, abs_of_nonneg hf23_nn]
        calc |u + v| * exponentialPDFReal t⁻¹ v *
                (|expWeakCoeff t| * |expPosDensity t u - expNegDensity t u|)
            ≤ |u + v| * (3 * exponentialPDFReal (2 / 3) v) *
                (|expWeakCoeff t| * |expPosDensity t u - expNegDensity t u|) := by
              have := (hf_le v).2; gcongr
          _ = 3 * (|u + v| * exponentialPDFReal (2 / 3) v *
                (|expWeakCoeff t| * |expPosDensity t u - expNegDensity t u|)) := by ring
      calc _ ≤ 3 * (((12 * u ^ 2 + 18 * u + 6) * exponentialPDFReal (2 / 3) u) *
            ((v + 1) * exponentialPDFReal (2 / 3) v)) :=
          h3.trans (mul_le_mul_of_nonneg_left hb (by norm_num))
        _ = _ := by ring
    rw [show (x 0 + x 1) *
        ((expWeakCoeff t * (expPosDensity t (x 0) - expNegDensity t (x 0))) *
            exponentialPDFReal t⁻¹ (x 1) +
          exponentialPDFReal t⁻¹ (x 0) *
            (expWeakCoeff t * (expPosDensity t (x 1) - expNegDensity t (x 1)))) =
        ((x 0 + x 1) * exponentialPDFReal t⁻¹ (x 1)) *
            (expWeakCoeff t * (expPosDensity t (x 0) - expNegDensity t (x 0))) +
          ((x 1 + x 0) * exponentialPDFReal t⁻¹ (x 0)) *
            (expWeakCoeff t * (expPosDensity t (x 1) - expNegDensity t (x 1))) by ring]
    exact (norm_add_le _ _).trans (add_le_add (hterm (x 0) (x 1))
      ((hterm (x 1) (x 0)).trans_eq (by ring)))

/-- **Unconditional Non-Degenerate Full-Space Witness for I.i.d. WD and ISWD** (`main.tex`,
Sections 2.1, 2.2, and 3.2):
On $\Omega = (\mathbb{R}^2)^3$ equipped with $P = \mathrm{Exp}(1)^{\otimes 2} \otimes
\mathrm{Erlang}(2, 1)^{\otimes 2} \otimes \mathrm{Exp}(1)^{\otimes 2}$, nominal parameter
$\theta = 1$, and linear payoff $Y(x) = x_0 + x_1$, the coordinatewise, summed, and i.i.d.
classical WD and ISWD expectation and unbiasedness theorems hold jointly and evaluate to
$\frac{d}{d\theta}\mathbb{E}_\theta[X_0 + X_1]\big|_{\theta=1} = 2$. -/
theorem iid_wd_iswd_nonvacuity_witness :
    let Ω := (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)
    let P : Measure Ω :=
      (Measure.pi (fun _ : Fin 2 ↦ expMeasure 1)).prod
        ((Measure.pi (fun _ : Fin 2 ↦ gammaMeasure 2 1)).prod
          (Measure.pi (fun _ : Fin 2 ↦ expMeasure 1)))
    let X : Fin 2 → Ω → ℝ := fun j ω ↦ ω.1 j
    let XPos : Fin 2 → Ω → ℝ := fun i ω ↦ ω.2.1 i
    let XNeg : Fin 2 → Ω → ℝ := fun i ω ↦ ω.2.2 i
    let f : ℝ → ℝ → ℝ := fun y t ↦ exponentialPDFReal t⁻¹ y
    let fPos : ℝ → ℝ → ℝ := fun y t ↦ expPosDensity t y
    let fNeg : ℝ → ℝ → ℝ := fun y t ↦ expNegDensity t y
    let c : ℝ → ℝ := fun t ↦ expWeakCoeff t
    let θ : ℝ := 1
    let Y : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + x 1
    (∫ ω, wdCoordEstimator (fun _ : Fin 2 ↦ c θ) Y 0
        (fun j ↦ X j ω) (fun j ↦ XPos j ω) (fun j ↦ XNeg j ω) ∂P =
      c θ * ∫ x : Fin 2 → ℝ, Y x *
        (prodDensity (Function.update (fun _ y ↦ f y θ) 0 (fun y ↦ fPos y θ)) x -
         prodDensity (Function.update (fun _ y ↦ f y θ) 0 (fun y ↦ fNeg y θ)) x)) ∧
    (∫ ω, wdCoordEstimator (fun _ : Fin 2 ↦ c θ) Y 0
        (fun j ↦ X j ω) (fun j ↦ XPos j ω) (fun j ↦ XNeg j ω) ∂P =
      ∫ ω, iswdCoordEstimator (fun _ : Fin 2 ↦ c θ) (fun _ y ↦ f y θ)
        (fun _ y ↦ fPos y θ) (fun _ y ↦ fNeg y θ) Y 0 (fun j ↦ X j ω) ∂P) ∧
    (∫ ω, wdSumEstimator (fun _ : Fin 2 ↦ c θ) Y
        (fun j ↦ X j ω) (fun j ↦ XPos j ω) (fun j ↦ XNeg j ω) ∂P =
      ∫ ω, iswdSumEstimator (fun _ : Fin 2 ↦ c θ) (fun _ y ↦ f y θ)
        (fun _ y ↦ fPos y θ) (fun _ y ↦ fNeg y θ) Y (fun j ↦ X j ω) ∂P) ∧
    (∫ ω, wdIidEstimator (c θ) Y
        (fun j ↦ X j ω) (fun j ↦ XPos j ω) (fun j ↦ XNeg j ω) ∂P =
      ∫ ω, iswdIidEstimator (c θ) (fun y ↦ f y θ)
        (fun y ↦ fPos y θ) (fun y ↦ fNeg y θ) Y (fun j ↦ X j ω) ∂P) ∧
    HasDerivAt
      (fun t ↦ ∫ x : Fin 2 → ℝ, Y x * prodDensity
        (Function.update (fun _ y ↦ f y θ) 0 (fun y ↦ f y t)) x)
      (∫ ω, wdCoordEstimator (fun _ : Fin 2 ↦ c θ) Y 0
        (fun j ↦ X j ω) (fun j ↦ XPos j ω) (fun j ↦ XNeg j ω) ∂P)
      θ ∧
    HasDerivAt
      (fun t ↦ ∫ x : Fin 2 → ℝ, Y x * prodDensity (fun _ y ↦ f y t) x)
      (∫ ω, wdIidEstimator (c θ) Y
        (fun j ↦ X j ω) (fun j ↦ XPos j ω) (fun j ↦ XNeg j ω) ∂P)
      θ ∧
    HasDerivAt
      (fun t ↦ ∫ x : Fin 2 → ℝ, Y x * prodDensity (fun _ y ↦ f y t) x)
      (∫ x : Fin 2 → ℝ, iswdIidEstimator (c θ) (fun y ↦ f y θ)
        (fun y ↦ fPos y θ) (fun y ↦ fNeg y θ) Y x *
        prodDensity (fun _ y ↦ f y θ) x)
      θ ∧
    (∫ ω, iswdIidEstimator (expWeakCoeff 1) (fun y ↦ exponentialPDFReal 1⁻¹ y)
      (expPosDensity 1) (expNegDensity 1) Y (fun j ↦ X j ω) ∂P = 2) := by
  intro Ω P X XPos XNeg f fPos fNeg c θ Y
  have hexp_prob : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have hgam_prob : IsProbabilityMeasure (gammaMeasure 2 1) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) zero_lt_one
  have hwd : HasWeakDensityDeriv f fPos fNeg c {0} θ := hasWeakDensityDeriv_exponential zero_lt_one
  have hexp1_dens : expMeasure 1 = volume.withDensity (fun y ↦ ENNReal.ofReal (f y θ)) := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity]
    congr 1; ext y; simp only [f, θ, inv_one, exponentialPDF]
  have hgam1_dens : gammaMeasure 2 1 = volume.withDensity (fun y ↦ ENNReal.ofReal (fPos y θ)) := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
    congr 1; ext y; simp only [fPos, θ, expPosDensity_apply, inv_one]
  have hneg1_dens : expMeasure 1 = volume.withDensity (fun y ↦ ENNReal.ofReal (fNeg y θ)) := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity]
    congr 1; ext y; simp only [fNeg, θ, expNegDensity_apply, inv_one, exponentialPDF]
  have hX : ∀ j : Fin 2, AEMeasurable (X j) P :=
    fun j ↦ ((measurable_pi_apply j).comp measurable_fst).aemeasurable
  have hXPos : ∀ i : Fin 2, AEMeasurable (XPos i) P :=
    fun i ↦ ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).aemeasurable
  have hXNeg : ∀ i : Fin 2, AEMeasurable (XNeg i) P :=
    fun i ↦ ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)).aemeasurable
  have hf_nn : ∀ y, 0 ≤ f y θ := fun y ↦ exponentialPDFReal_nonneg (by positivity) y
  have hf_m : Measurable (fun y ↦ f y θ) := measurable_exponentialPDFReal 1⁻¹
  have hY_meas : Measurable Y := (measurable_pi_apply 0).add (measurable_pi_apply 1)
  have hX_law : P.map (fun ω j ↦ X j ω) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity (fun _ y ↦ f y θ) x)) := by
    have hfst : P.map Prod.fst = Measure.pi (fun _ : Fin 2 ↦ expMeasure 1) := by simp [P]
    rw [show (fun ω j ↦ X j ω) = (Prod.fst : Ω → Fin 2 → ℝ) from rfl, hfst,
      show (Measure.pi fun _ : Fin 2 ↦ expMeasure 1) =
        Measure.pi fun _ : Fin 2 ↦ volume.withDensity (fun y ↦ ENNReal.ofReal (f y θ)) by
        congr 1; funext _; exact hexp1_dens,
      TauCeti.pi_withDensity (fun _ : Fin 2 ↦ (volume : Measure ℝ)) fun _ ↦ hf_m.ennreal_ofReal]
    congr 1; ext x; simp only [prodDensity_apply]
    exact (ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hf_nn (x j)).symm
  have hPos_law : ∀ i : Fin 2, P.map (fun ω ↦ Function.update (fun j ↦ X j ω) i (XPos i ω)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal
        (prodDensity (Function.update (fun _ y ↦ f y θ) i (fun y ↦ fPos y θ)) x)) :=
    map_prod_pi_update_withDensity (expMeasure 1)
      ((Measure.pi (fun _ : Fin 2 ↦ gammaMeasure 2 1)).prod
        (Measure.pi (fun _ : Fin 2 ↦ expMeasure 1)))
      Prod.fst measurable_fst (fun y ↦ f y θ) (fun y ↦ fPos y θ)
      hf_nn hwd.pos_nonneg hf_m hwd.pos_measurable hexp1_dens fun i ↦ by
        have hfst : ((Measure.pi (fun _ : Fin 2 ↦ gammaMeasure 2 1)).prod
            (Measure.pi (fun _ : Fin 2 ↦ expMeasure 1))).map Prod.fst =
            Measure.pi (fun _ : Fin 2 ↦ gammaMeasure 2 1) := by simp
        calc ((Measure.pi (fun _ : Fin 2 ↦ gammaMeasure 2 1)).prod
              (Measure.pi (fun _ : Fin 2 ↦ expMeasure 1))).map (fun b ↦ b.1 i)
            = (((Measure.pi (fun _ : Fin 2 ↦ gammaMeasure 2 1)).prod
                (Measure.pi (fun _ : Fin 2 ↦ expMeasure 1))).map Prod.fst).map
                (fun x : Fin 2 → ℝ ↦ x i) := by
              rw [Measure.map_map (measurable_pi_apply i) measurable_fst]; rfl
          _ = (Measure.pi (fun _ : Fin 2 ↦ gammaMeasure 2 1)).map
                (fun x : Fin 2 → ℝ ↦ x i) := by rw [hfst]
          _ = gammaMeasure 2 1 :=
              (measurePreserving_eval (fun _ : Fin 2 ↦ gammaMeasure 2 1) i).map_eq
          _ = volume.withDensity (fun y ↦ ENNReal.ofReal (fPos y θ)) := hgam1_dens
  have hNeg_law : ∀ i : Fin 2, P.map (fun ω ↦ Function.update (fun j ↦ X j ω) i (XNeg i ω)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal
        (prodDensity (Function.update (fun _ y ↦ f y θ) i (fun y ↦ fNeg y θ)) x)) :=
    map_prod_pi_update_withDensity (expMeasure 1)
      ((Measure.pi (fun _ : Fin 2 ↦ gammaMeasure 2 1)).prod
        (Measure.pi (fun _ : Fin 2 ↦ expMeasure 1)))
      Prod.snd measurable_snd (fun y ↦ f y θ) (fun y ↦ fNeg y θ)
      hf_nn hwd.neg_nonneg hf_m hwd.neg_measurable hexp1_dens fun i ↦ by
        have hsnd : ((Measure.pi (fun _ : Fin 2 ↦ gammaMeasure 2 1)).prod
            (Measure.pi (fun _ : Fin 2 ↦ expMeasure 1))).map Prod.snd =
            Measure.pi (fun _ : Fin 2 ↦ expMeasure 1) := by simp
        calc ((Measure.pi (fun _ : Fin 2 ↦ gammaMeasure 2 1)).prod
              (Measure.pi (fun _ : Fin 2 ↦ expMeasure 1))).map (fun b ↦ b.2 i)
            = (((Measure.pi (fun _ : Fin 2 ↦ gammaMeasure 2 1)).prod
                (Measure.pi (fun _ : Fin 2 ↦ expMeasure 1))).map Prod.snd).map
                (fun x : Fin 2 → ℝ ↦ x i) := by
              rw [Measure.map_map (measurable_pi_apply i) measurable_snd]; rfl
          _ = (Measure.pi (fun _ : Fin 2 ↦ expMeasure 1)).map
                (fun x : Fin 2 → ℝ ↦ x i) := by rw [hsnd]
          _ = expMeasure 1 :=
              (measurePreserving_eval (fun _ : Fin 2 ↦ expMeasure 1) i).map_eq
          _ = volume.withDensity (fun y ↦ ENNReal.ofReal (fNeg y θ)) := hneg1_dens
  have hY_neg_mul_int : ∀ i : Fin 2, Integrable (fun x : Fin 2 → ℝ ↦
      Y x * prodDensity (Function.update (fun _ y ↦ f y θ) i (fun y ↦ fNeg y θ)) x) volume :=
        fun i ↦ by
    rw [show (fun x : Fin 2 → ℝ ↦
        Y x * prodDensity (Function.update (fun _ y ↦ f y θ) i (fun y ↦ fNeg y θ)) x) =
        fun x ↦ (x 0 + x 1) * (exponentialPDFReal 1⁻¹ (x 0) * exponentialPDFReal 1⁻¹ (x 1)) by
      ext x; simp only [Y, prodDensity_apply, Fin.prod_univ_two, f, fNeg, expNegDensity_apply, θ]
      fin_cases i <;> simp]
    exact (fin2_exp_linear_integrable_and_integral zero_lt_one zero_lt_one).1
  have hY_pos_int : ∀ i : Fin 2, Integrable Y (volume.withDensity (fun x ↦ ENNReal.ofReal
      (prodDensity (Function.update (fun _ y ↦ f y θ) i (fun y ↦ fPos y θ)) x))) := fun i ↦
    integrable_withDensity_of_mul
      (fun j y ↦ by by_cases hj : j = i <;> simp [hj, hf_nn y, hwd.pos_nonneg y])
      (fun j ↦ by by_cases hj : j = i <;> simp [hj, hf_m, hwd.pos_measurable])
      (integrable_fin2_linear_gamma_exp i)
  have hY_neg_int : ∀ i : Fin 2, Integrable Y (volume.withDensity (fun x ↦ ENNReal.ofReal
      (prodDensity (Function.update (fun _ y ↦ f y θ) i (fun y ↦ fNeg y θ)) x))) := fun i ↦
    integrable_withDensity_of_mul
      (fun j y ↦ by by_cases hj : j = i <;> simp [hj, hf_nn y, hwd.neg_nonneg y])
      (fun j ↦ by by_cases hj : j = i <;> simp [hj, hf_m, hwd.neg_measurable])
      (hY_neg_mul_int i)
  have hsupp : ∀ i : Fin 2, ∀ x : Fin 2 → ℝ,
      Y x * (fPos (x i) θ - fNeg (x i) θ) *
        prodDensityExcept (fun _ y ↦ f y θ) i x ≠ 0 → f (x i) θ ≠ 0 :=
    fun i x hx ↦ exp_supp_fin2 i x hx
  have hint_iswd : ∀ i : Fin 2, Integrable
      (fun x : Fin 2 → ℝ ↦ iswdCoordEstimator (fun _ ↦ c θ) (fun _ y ↦ f y θ)
        (fun _ y ↦ fPos y θ) (fun _ y ↦ fNeg y θ) Y i x *
        prodDensity (fun _ y ↦ f y θ) x) volume := fun i ↦ by
    rw [show (fun x : Fin 2 → ℝ ↦ iswdCoordEstimator (fun _ ↦ c θ) (fun _ y ↦ f y θ)
        (fun _ y ↦ fPos y θ) (fun _ y ↦ fNeg y θ) Y i x *
        prodDensity (fun _ y ↦ f y θ) x) =
        fun x ↦ c θ *
          (Y x * prodDensity (Function.update (fun _ y ↦ f y θ) i (fun y ↦ fPos y θ)) x -
            Y x * prodDensity (Function.update (fun _ y ↦ f y θ) i (fun y ↦ fNeg y θ)) x) by
      ext x; rw [iswdCoordEstimator_mul_prodDensity_eq (fun _ ↦ c θ) (fun _ y ↦ f y θ)
        (fun _ y ↦ fPos y θ) (fun _ y ↦ fNeg y θ) Y i (hsupp i) x]; ring]
    exact ((integrable_fin2_linear_gamma_exp i).sub (hY_neg_mul_int i)).const_mul (c θ)
  have hiswd_int : ∀ i : Fin 2, Integrable
      (iswdCoordEstimator (fun _ ↦ c θ) (fun _ y ↦ f y θ)
        (fun _ y ↦ fPos y θ) (fun _ y ↦ fNeg y θ) Y i)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (prodDensity (fun _ y ↦ f y θ) x))) :=
    fun i ↦ integrable_withDensity_of_mul (fun _ ↦ hf_nn) (fun _ ↦ hf_m) (hint_iswd i)
  have hΘ_one : (![1, 1] : Fin 2 → ℝ) = fun _ : Fin 2 ↦ θ := by ext j; fin_cases j <;> rfl
  obtain ⟨h_meas_c, h_int_c, _, hbound₀_int, hderiv_c⟩ := exp_fin2_coord0_dom_hyps zero_lt_one
  rw [hΘ_one] at h_meas_c h_int_c hderiv_c
  obtain ⟨h_meas_iid, hboundIid_int, hderiv_iid⟩ := exp_fin2_iid_dom_hyps
  have h1 := integral_wdCoordEstimator_eq (fun _ : Fin 2 ↦ c θ) (fun _ y ↦ f y θ)
    (fun _ y ↦ fPos y θ) (fun _ y ↦ fNeg y θ) Y 0 hX (hXPos 0) (hXNeg 0)
    (hPos_law 0) (hNeg_law 0) (fun _ ↦ hf_nn) hwd.pos_nonneg hwd.neg_nonneg
    (fun _ ↦ hf_m) hwd.pos_measurable hwd.neg_measurable (hY_pos_int 0) (hY_neg_int 0)
  have h2 := integral_wdCoordEstimator_eq_integral_iswdCoordEstimator
    (fun _ : Fin 2 ↦ c θ) (fun _ y ↦ f y θ) (fun _ y ↦ fPos y θ) (fun _ y ↦ fNeg y θ) Y 0
    hX (hXPos 0) (hXNeg 0) hX_law (hPos_law 0) (hNeg_law 0)
    (fun _ ↦ hf_nn) hwd.pos_nonneg hwd.neg_nonneg
    (fun _ ↦ hf_m) hwd.pos_measurable hwd.neg_measurable
    (hY_pos_int 0) (hY_neg_int 0) (hiswd_int 0).aestronglyMeasurable (hsupp 0)
  have h3 := integral_wdSumEstimator_eq_integral_iswdSumEstimator
    (fun _ : Fin 2 ↦ c θ) (fun _ y ↦ f y θ) (fun _ y ↦ fPos y θ) (fun _ y ↦ fNeg y θ) Y
    hX hXPos hXNeg hX_law hPos_law hNeg_law
    (fun _ ↦ hf_nn) (fun _ ↦ hwd.pos_nonneg) (fun _ ↦ hwd.neg_nonneg)
    (fun _ ↦ hf_m) (fun _ ↦ hwd.pos_measurable) (fun _ ↦ hwd.neg_measurable)
    hY_pos_int hY_neg_int hiswd_int hsupp
  have h4 := integral_wdIidEstimator_eq_integral_iswdIidEstimator
    (c θ) (fun y ↦ f y θ) (fun y ↦ fPos y θ) (fun y ↦ fNeg y θ) Y
    hX hXPos hXNeg hX_law hPos_law hNeg_law
    hf_nn hwd.pos_nonneg hwd.neg_nonneg hf_m hwd.pos_measurable hwd.neg_measurable
    hY_pos_int hY_neg_int hiswd_int hsupp
  have h5 := hasDerivAt_integral_wdCoordEstimator
    (fun _ ↦ f) (fun _ ↦ fPos) (fun _ ↦ fNeg) (fun _ ↦ c) (fun _ : Fin 2 ↦ θ) 0
    hwd Y hX (hXPos 0) (hXNeg 0) (hPos_law 0) (hNeg_law 0)
    (fun _ ↦ hf_nn) (fun _ ↦ hf_m) (hY_pos_int 0) (hY_neg_int 0)
    (by norm_num) h_meas_c h_int_c hbound₀_int hderiv_c
  have h6 := hasDerivAt_integral_wdIidEstimator
    f fPos fNeg c θ hwd Y hX hXPos hXNeg hPos_law hNeg_law
    hf_nn hf_m hY_pos_int hY_neg_int (by norm_num) h_meas_iid h_int_c hboundIid_int hderiv_iid
  have h7 := integral_iswdIidEstimator_eq_deriv
    f fPos fNeg c θ hwd Y hsupp (by norm_num) h_meas_iid h_int_c hboundIid_int hderiv_iid hint_iswd
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
  have h_eval : ∀ t ∈ Metric.ball θ (1 / 2),
      (∫ x : Fin 2 → ℝ, Y x * prodDensity (fun _ y ↦ f y t) x) = 2 * t := by
    intro t ht; obtain ⟨ht_pos, _, _⟩ := exp_ball_one_half_props ht
    rw [show (fun x : Fin 2 → ℝ ↦ Y x * prodDensity (fun _ y ↦ f y t) x) =
        fun x ↦ (x 0 + x 1) * (exponentialPDFReal t⁻¹ (x 0) * exponentialPDFReal t⁻¹ (x 1)) by
      ext x; simp only [Y, prodDensity_apply, Fin.prod_univ_two, f]]
    rw [(fin2_exp_linear_integrable_and_integral ht_pos ht_pos).2]; ring
  have h_two : HasDerivAt
      (fun t ↦ ∫ x : Fin 2 → ℝ, Y x * prodDensity (fun _ y ↦ f y t) x) 2 θ :=
    (((hasDerivAt_id θ).const_mul 2).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.ball_mem_nhds θ (by norm_num)) h_eval)
  exact h4.symm.trans (h6.unique h_two)

end FullSpaceIidWitness

end Papers.arxiv_2209_13184
