module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea M. Tonello, Nunzio A. Letizia,
   "MIND: Maximum Mutual Information Based Neural Decoder", arXiv:2205.07061 (v2),
   https://arxiv.org/abs/2205.07061. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2205_07061.Defs
public import Papers.arxiv_2205_07061.Discriminator
public import Papers.arxiv_2205_07061.Supervised
public import Papers.arxiv_2205_07061.SupervisedDecoding
public import Papers.arxiv_2205_07061.Estimation
public import Papers.arxiv_2205_07061.MonteCarlo

import Mathlib.Tactic.FinCases

/-!
# Representative Communication Scenarios: Non-Uniform 4-PAM and Non-Linear Amplifier

Formalization under standard Lean axioms of Subsections 6.1 and 6.2 of
Tonello & Letizia, *MIND: Maximum Mutual Information Based Neural Decoder* (`arXiv:2205.07061v2`):
non-uniform 4-PAM over real AWGN (MAP vs. MaxL, strict SER separation, MIND optimality, Monte
Carlo convergence) and odd square-root amplifier distortion over real AWGN (CSI vs. No-CSI MaxL,
strict SER separation, MIND optimality, Monte Carlo convergence).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07061

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

section Helpers
private noncomputable abbrev fin4OutPDF (pX c : Fin 4 → ℝ) (v : ℝ≥0) (y : ℝ) : ℝ :=
  ∑ i : Fin 4, pX i * gaussianPDFReal (c i) v y
private noncomputable abbrev fin4OutMeas (pX c : Fin 4 → ℝ) (v : ℝ≥0) : Measure ℝ :=
  volume.withDensity fun y ↦ ENNReal.ofReal (fin4OutPDF pX c v y)
private noncomputable abbrev fin4ChMeas (c : Fin 4 → ℝ) (v : ℝ≥0) (i : Fin 4) : Measure ℝ :=
  volume.withDensity fun y ↦ ENNReal.ofReal (gaussianPDFReal (c i) v y)
private lemma fin4_outPos {pX c : Fin 4 → ℝ} (hpX : ∀ i, 0 < pX i) {v : ℝ≥0} (hv : v ≠ 0)
    (y : ℝ) : 0 < fin4OutPDF pX c v y :=
  Finset.sum_pos (fun i _ ↦ mul_pos (hpX i) (gaussianPDFReal_pos (c i) v y hv)) Finset.univ_nonempty
private lemma fin4_chProb (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsProbabilityMeasure (volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (gaussianPDFReal μ v y)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← gaussianPDF_def,
    lintegral_gaussianPDF_eq_one μ hv]⟩
private lemma fin4_isProb {pX : Fin 4 → ℝ} (hnn : ∀ i, 0 ≤ pX i) (hsum : ∑ i, pX i = 1)
    (c : Fin 4 → ℝ) {v : ℝ≥0} (hv : v ≠ 0) : IsProbabilityMeasure (fin4OutMeas pX c v) := by
  let p : PMF (Fin 4) := PMF.ofFintype (fun i ↦ ENNReal.ofReal (pX i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hnn i), hsum, ENNReal.ofReal_one])
  have hm : fin4OutMeas pX c v =
      supervisedMarginalMeasure volume p (fun i ↦ gaussianPDFReal (c i) v) := by
    rw [supervisedMarginalMeasure_def]
    refine congrArg volume.withDensity (funext fun y ↦ congrArg ENNReal.ofReal ?_)
    rw [supervisedMarginalDensity_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [p, ENNReal.toReal_ofReal (hnn i)]
  rw [hm]; exact isProbabilityMeasure_supervisedMarginalMeasure p
    (fun i ↦ measurable_gaussianPDFReal (c i) v) (fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)
    (fun i ↦ fin4_chProb (c i) hv)
private lemma fin4_postProps {pX : Fin 4 → ℝ} (hpX : ∀ i, 0 < pX i) (c : Fin 4 → ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) : let q := fun i y ↦ pX i * gaussianPDFReal (c i) v y / fin4OutPDF pX c v y
    (∀ i, Measurable (q i)) ∧ (∀ i y, 0 ≤ q i y) ∧ (∀ y, ∑ i, q i y = 1) :=
  ⟨fun i ↦ ((measurable_gaussianPDFReal (c i) v).const_mul _).div (Finset.measurable_sum Finset.univ
      fun j _ ↦ (measurable_gaussianPDFReal (c j) v).const_mul _),
    fun i y ↦ div_nonneg (mul_nonneg (hpX i).le (gaussianPDFReal_nonneg _ _ _))
      (fin4_outPos hpX hv y).le,
    fun y ↦ by simp only [← Finset.sum_div]; exact div_self (fin4_outPos hpX hv y).ne'⟩
private lemma fin4_prior_int {pX : Fin 4 → ℝ} (hpX : ∀ i, 0 < pX i) (c : Fin 4 → ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (i : Fin 4) : pX i = ∫ y : ℝ, pX i * gaussianPDFReal (c i) v y /
      fin4OutPDF pX c v y ∂(fin4OutMeas pX c v) := by
  have hm : Measurable (fin4OutPDF pX c v) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_gaussianPDFReal (c j) v).const_mul _
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal (Eventually.of_forall fun _ ↦
      ENNReal.ofReal_lt_top), show (fun y : ℝ ↦ (ENNReal.ofReal (fin4OutPDF pX c v y)).toReal •
      (pX i * gaussianPDFReal (c i) v y / fin4OutPDF pX c v y)) = fun y ↦ pX i *
      gaussianPDFReal (c i) v y from funext fun y ↦ by rw [ENNReal.toReal_ofReal
      (fin4_outPos hpX hv y).le, smul_eq_mul, mul_div_cancel₀ _ (fin4_outPos hpX hv y).ne'],
    integral_const_mul, integral_gaussianPDFReal_eq_one (c i) hv, mul_one]
private lemma fin4_opt_facts {pX : PMF (Fin 4)} {pX₀ : Fin 4 → ℝ} (c : Fin 4 → ℝ) {v : ℝ≥0}
    (hpX : ∀ i, 0 < pX₀ i) (hpri : (fun i ↦ (pX i).toReal) = pX₀) (hv : v ≠ 0)
    {D : Fin 4 → ℝ → ℝ} (hD : ∀ i y, D i y ∈ Set.Ioo (0 : ℝ) 1)
    (h1 : ∀ i, Integrable (fun y ↦ Real.log (D i y)) (fin4OutMeas pX₀ c v))
    (h2 : ∀ i, Integrable (fun y ↦ Real.log (1 - D i y)) (fin4ChMeas c v i)) :
    let DStar := optimalSupervisedDiscriminator (fin4OutPDF pX₀ c v) pX₀
      (fun i ↦ gaussianPDFReal (c i) v)
    supervisedVectorValue pX (fin4OutMeas pX₀ c v) (fin4ChMeas c v) D ≤
      supervisedVectorValue pX (fin4OutMeas pX₀ c v) (fin4ChMeas c v) DStar ∧
      (supervisedVectorValue pX (fin4OutMeas pX₀ c v) (fin4ChMeas c v) D =
        supervisedVectorValue pX (fin4OutMeas pX₀ c v) (fin4ChMeas c v) DStar →
        ∀ᵐ y ∂volume, D 0 y = DStar 0 y) := by
  subst hpri
  refine ⟨supervisedVectorValue_le_optimal_of_marginal pX (fun i ↦ gaussianPDFReal (c i) v)
      (fun i ↦ measurable_gaussianPDFReal (c i) v) (fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)
      (fun i ↦ fin4_chProb (c i) hv) (fun i y _ ↦ hD i y) h1 h2, fun heq ↦ ?_⟩
  have hae := ((supervisedVectorValue_eq_optimal_iff_of_marginal pX
    (fun i ↦ gaussianPDFReal (c i) v) (fun i ↦ measurable_gaussianPDFReal (c i) v)
    (fun _ _ ↦ gaussianPDFReal_nonneg _ _ _) (fun i ↦ fin4_chProb (c i) hv)
    (fun i y _ ↦ hD i y) h1 h2).mp heq) 0
  rwa [show {y : ℝ | 0 < supervisedMarginalDensity pX (fun i ↦ gaussianPDFReal (c i) v) y} =
    Set.univ from Set.eq_univ_of_forall fun y ↦ fin4_outPos hpX hv y, Measure.restrict_univ] at hae
private lemma fin4_half_lt_opt {pX : PMF (Fin 4)} {pX₀ : Fin 4 → ℝ} (c : Fin 4 → ℝ) {v : ℝ≥0}
    (hpX : ∀ i, 0 < pX₀ i) (hsum : ∑ i, pX₀ i = 1) (hpri : (fun i ↦ (pX i).toReal) = pX₀)
    (hv : v ≠ 0) : supervisedVectorValue pX (fin4OutMeas pX₀ c v) (fin4ChMeas c v)
      (fun _ _ ↦ (1 / 2 : ℝ)) < supervisedVectorValue pX (fin4OutMeas pX₀ c v) (fin4ChMeas c v)
      (optimalSupervisedDiscriminator (fin4OutPDF pX₀ c v) pX₀
        (fun i ↦ gaussianPDFReal (c i) v)) := by
  have : IsProbabilityMeasure (fin4OutMeas pX₀ c v) := fin4_isProb (fun i ↦ (hpX i).le) hsum c hv
  have : ∀ i, IsFiniteMeasure (fin4ChMeas c v i) :=
    fun i ↦ let _ := fin4_chProb (c i) hv; inferInstance
  obtain ⟨hle, heq⟩ := fin4_opt_facts c hpX hpri hv (D := fun _ _ ↦ (1 / 2 : ℝ))
    (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ ↦ integrable_const _) (fun _ ↦ integrable_const _)
  refine lt_of_le_of_ne hle fun h ↦ ?_
  have hnull := ae_iff.mp (heq h)
  have hz : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) = 0 := by
    refine measure_mono_null ?_ hnull
    intro y _ hy
    rw [optimalSupervisedDiscriminator_apply] at hy
    have hp : ∀ i, 0 < pX₀ i * gaussianPDFReal (c i) v y :=
      fun i ↦ mul_pos (hpX i) (gaussianPDFReal_pos (c i) v y hv)
    have hlt : pX₀ 0 * gaussianPDFReal (c 0) v y < fin4OutPDF pX₀ c v y := by
      dsimp only [fin4OutPDF]; rw [Fin.sum_univ_four]; linarith [hp 1, hp 2, hp 3]
    rw [div_eq_div_iff (by norm_num) (by linarith [hp 0] :
      0 < fin4OutPDF pX₀ c v y + pX₀ 0 * gaussianPDFReal (c 0) v y).ne'] at hy; linarith
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one] at hz; exact one_ne_zero hz
private lemma fin4_mc_ae {pX c : Fin 4 → ℝ} {v : ℝ≥0} (g : ℝ → Fin 4) (hpX : ∀ i, 0 < pX i)
    (hsum : ∑ i, pX i = 1) (hv : v ≠ 0) (hMAP : IsLogMAPDecoder
      (fun i y ↦ pX i * gaussianPDFReal (c i) v y / fin4OutPDF pX c v y) id g) :
    let q := fun i y ↦ pX i * gaussianPDFReal (c i) v y / fin4OutPDF pX c v y
    let post := discriminatorPosterior (optimalSupervisedDiscriminator
      (fin4OutPDF pX c v) pX (fun i ↦ gaussianPDFReal (c i) v))
    (∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ fin4OutMeas pX c v), Tendsto (fun N : ℕ ↦
      mcCondEntropyEst post N ys) atTop (𝓝 (conditionalEntropyBits (fin4OutMeas pX c v) q))) ∧
    (∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ fin4OutMeas pX c v), Tendsto (fun N : ℕ ↦
      mcErrorProbEst post N ys) atTop (𝓝 (posteriorDecodingErrorProb (fin4OutMeas pX c v) q g)))
        := by
  intro q post; have : IsProbabilityMeasure (fin4OutMeas pX c v) :=
    fin4_isProb (fun i ↦ (hpX i).le) hsum c hv; obtain ⟨hm, hnn, hsum'⟩ := fin4_postProps hpX c hv
  exact ⟨tendsto_mcCondEntropyEst_optimalDiscriminator_ae _ _ pX _ q (fin4_outPos hpX hv)
      (fun i y ↦ mul_nonneg (hpX i).le (gaussianPDFReal_nonneg _ _ _)) (fun _ y ↦ div_mul_cancel₀ _
        (fin4_outPos hpX hv y).ne') (integrable_condEntropyIntegrand _ q hm hnn hsum'),
    tendsto_mcErrorProbEst_optimalDiscriminator_ae _ _ pX _ q g (fin4_outPos hpX hv)
      (fun i y ↦ mul_nonneg (hpX i).le (gaussianPDFReal_nonneg _ _ _)) (fun _ y ↦ div_mul_cancel₀ _
        (fin4_outPos hpX hv y).ne') ((isLogMAPDecoder_iff q id g).mp hMAP)
      (integrable_supPosterior _ q hm hnn hsum')⟩
private lemma fin4_errorProb_lt {pX c : Fin 4 → ℝ} {v : ℝ≥0} (gStar g : ℝ → Fin 4) (a b : ℝ)
    (hpX : ∀ i, 0 < pX i) (hsum : ∑ i, pX i = 1) (hv : v ≠ 0) (hMAP : IsLogMAPDecoder
      (fun i y ↦ pX i * gaussianPDFReal (c i) v y / fin4OutPDF pX c v y) id gStar)
    (hgStar : Measurable gStar) (hg : Measurable g) (hab : a < b) (hstrict : ∀ y ∈ Set.Ioo a b,
      pX (g y) * gaussianPDFReal (c (g y)) v y / fin4OutPDF pX c v y <
        pX (gStar y) * gaussianPDFReal (c (gStar y)) v y / fin4OutPDF pX c v y) :
    let q := fun i y ↦ pX i * gaussianPDFReal (c i) v y / fin4OutPDF pX c v y
    posteriorDecodingErrorProb (fin4OutMeas pX c v) q gStar <
      posteriorDecodingErrorProb (fin4OutMeas pX c v) q g := by
  intro q; obtain ⟨hm, hnn, hsum'⟩ := fin4_postProps hpX c hv
  have : IsProbabilityMeasure (fin4OutMeas pX c v) := fin4_isProb (fun i ↦ (hpX i).le) hsum c hv
  have hmPDF : Measurable (fin4OutPDF pX c v) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_gaussianPDFReal (c i) v).const_mul _
  have hS : 0 < fin4OutMeas pX c v (Set.Ioo a b) := by
    rw [pos_iff_ne_zero, withDensity_apply _ measurableSet_Ioo]; intro hz
    have hvol : (volume : Measure ℝ) (Set.Ioo a b) = 0 := (Measure.restrict_apply_self _ _
      ).symm.trans (measure_mono_null (fun y _ ↦ (ENNReal.ofReal_pos.mpr
        (fin4_outPos hpX hv y)).ne')
          (ae_iff.mp ((lintegral_eq_zero_iff hmPDF.ennreal_ofReal).mp hz)))
    rw [Real.volume_Ioo] at hvol; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hvol
  exact posteriorDecodingErrorProb_lt_of_strict_on_pos_measure _ q gStar g
    ((isLogMAPDecoder_iff q id gStar).mp hMAP)
      (integrable_condPosterior_eval _ q hm hnn hsum' hgStar)
    (integrable_condPosterior_eval _ q hm hnn hsum' hg) measurableSet_Ioo hS hstrict
private lemma mul_gaussianPDFReal_iff {a b μ₁ μ₂ : ℝ} {v : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    (hv : v ≠ 0) (hμ : μ₁ < μ₂) (y : ℝ) :
    (a * gaussianPDFReal μ₁ v y ≤ b * gaussianPDFReal μ₂ v y ↔
      (μ₁ + μ₂) / 2 + (v : ℝ) / (μ₂ - μ₁) * Real.log (a / b) ≤ y) ∧
    (a * gaussianPDFReal μ₁ v y < b * gaussianPDFReal μ₂ v y ↔
      (μ₁ + μ₂) / 2 + (v : ℝ) / (μ₂ - μ₁) * Real.log (a / b) < y) := by
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsqrt : 0 < (√(2 * π * (v : ℝ)))⁻¹ := by positivity
  have hm : ∀ (k μ : ℝ), 0 < k → k * gaussianPDFReal μ v y = (√(2 * π * (v : ℝ)))⁻¹ *
      Real.exp (Real.log k + -(y - μ) ^ 2 / (2 * (v : ℝ))) := fun k μ hk ↦ by
    rw [gaussianPDFReal_def, mul_left_comm k]; conv_lhs => rw [← Real.exp_log hk, ← Real.exp_add]
  have h3 : (Real.log b + -(y - μ₂) ^ 2 / (2 * (v : ℝ))) - (Real.log a + -(y - μ₁) ^ 2 /
      (2 * (v : ℝ))) = ((μ₂ - μ₁) / (v : ℝ)) * (y - ((μ₁ + μ₂) / 2 + (v : ℝ) / (μ₂ - μ₁) *
        Real.log (a / b))) := by
    rw [Real.log_div ha.ne' hb.ne']; field_simp [hvpos.ne', sub_ne_zero.mpr hμ.ne']; ring
  exact ⟨by rw [hm a μ₁ ha, hm b μ₂ hb, mul_le_mul_iff_of_pos_left hsqrt, Real.exp_le_exp,
      ← sub_nonneg, h3, mul_nonneg_iff_of_pos_left (div_pos (sub_pos.mpr hμ) hvpos), sub_nonneg],
    by rw [hm a μ₁ ha, hm b μ₂ hb, mul_lt_mul_iff_of_pos_left hsqrt, Real.exp_lt_exp,
      ← sub_pos, h3, mul_pos_iff_of_pos_left (div_pos (sub_pos.mpr hμ) hvpos), sub_pos]⟩
private lemma fin4_gauss_pair {a b μ₁ μ₂ : ℝ} {v : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hv : v ≠ 0)
    (hμ : μ₁ < μ₂) {t y : ℝ} (ht : t = (μ₁ + μ₂) / 2 + (v : ℝ) / (μ₂ - μ₁) * Real.log (a / b)) :
    (t ≤ y → a * gaussianPDFReal μ₁ v y ≤ b * gaussianPDFReal μ₂ v y) ∧
      (y ≤ t → b * gaussianPDFReal μ₂ v y ≤ a * gaussianPDFReal μ₁ v y) :=
  ⟨fun hy ↦ (mul_gaussianPDFReal_iff ha hb hv hμ y).1.mpr (ht ▸ hy),
    fun hy ↦ le_of_not_gt fun h ↦ hy.not_gt <| ht ▸ (mul_gaussianPDFReal_iff ha hb hv hμ y).2.mp h⟩
private lemma fin4_max_of_le (w : Fin 4 → ℝ) (k : Fin 4) (h0 : w 0 ≤ w k) (h1 : w 1 ≤ w k)
    (h2 : w 2 ≤ w k) (h3 : w 3 ≤ w k) : ∀ m : Fin 4, w m ≤ w k :=
      fun m ↦ by fin_cases m <;> assumption
private lemma fin4_uniform_isLogMAPDecoder (c : Fin 4 → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hc₀₁ : c 0 < c 1) (hc₁₂ : c 1 < c 2) (hc₂₃ : c 2 < c 3) : IsLogMAPDecoder
      (fun i y ↦ (4 : ℝ)⁻¹ * gaussianPDFReal (c i) v y / fin4OutPDF (fun _ ↦ (4 : ℝ)⁻¹) c v y) id
      (fun y : ℝ ↦ if y < (c 0 + c 1) / 2 then (0 : Fin 4) else if y < (c 1 + c 2) / 2 then 1
        else if y < (c 2 + c 3) / 2 then 2 else 3) := by
  have h4 : (0 : ℝ) < (4 : ℝ)⁻¹ := by norm_num
  rw [isLogMAPDecoder_iff]; intro y m; simp only [id_eq]
  rw [div_le_div_iff_of_pos_right (fin4_outPos (fun _ ↦ h4) hv y)]
  let w : Fin 4 → ℝ := fun i ↦ (4 : ℝ)⁻¹ * gaussianPDFReal (c i) v y
  have hp : ∀ {i j : Fin 4}, c i < c j → ((c i + c j) / 2 ≤ y → w i ≤ w j) ∧
      (y ≤ (c i + c j) / 2 → w j ≤ w i) := fun hij ↦ fin4_gauss_pair h4 h4 hv hij (by simp)
  change w m ≤ _; split_ifs with h₁ h₂ h₃
  · exact fin4_max_of_le w 0 le_rfl ((hp hc₀₁).2 h₁.le) ((hp (hc₀₁.trans hc₁₂)).2
      (by linarith [hc₁₂])) ((hp ((hc₀₁.trans hc₁₂).trans hc₂₃)).2 (by linarith [hc₁₂, hc₂₃])) m
  · exact fin4_max_of_le w 1 ((hp hc₀₁).1 (not_lt.mp h₁)) le_rfl ((hp hc₁₂).2 h₂.le)
      ((hp (hc₁₂.trans hc₂₃)).2 (by linarith [hc₂₃])) m
  · exact fin4_max_of_le w 2 ((hp (hc₀₁.trans hc₁₂)).1 (by linarith [not_lt.mp h₁, hc₀₁]))
      ((hp hc₁₂).1 (not_lt.mp h₂)) le_rfl ((hp hc₂₃).2 h₃.le) m
  · exact fin4_max_of_le w 3 ((hp ((hc₀₁.trans hc₁₂).trans hc₂₃)).1
      (by linarith [not_lt.mp h₂, hc₀₁, hc₁₂])) ((hp (hc₁₂.trans hc₂₃)).1
      (by linarith [not_lt.mp h₂, hc₁₂])) ((hp hc₂₃).1 (not_lt.mp h₃)) le_rfl m
private lemma measurable_four_lt (t₁ t₂ t₃ : ℝ) : Measurable (fun y : ℝ ↦
    if y < t₁ then (0 : Fin 4) else if y < t₂ then 1 else if y < t₃ then 2 else 3) := by
  repeat' refine Measurable.ite (measurableSet_lt measurable_id measurable_const) ?_ ?_
  all_goals exact measurable_const
end Helpers

/-! ### Non-Uniform 4-PAM Source and AWGN Channel (Section 6.1) -/

section NonUniformSource
/-- Ordered 4-PAM constellation vector `![-3, -1, 1, 3]`. -/
def fourPAMSymbol : Fin 4 → ℝ := ![-3, -1, 1, 3]
theorem fourPAMSymbol_def : fourPAMSymbol = ![-3, -1, 1, 3] := rfl
@[simp, grind =] theorem fourPAMSymbol_zero : fourPAMSymbol 0 = -3 := rfl
@[simp, grind =] theorem fourPAMSymbol_one : fourPAMSymbol 1 = -1 := rfl
@[simp, grind =] theorem fourPAMSymbol_two : fourPAMSymbol 2 = 1 := rfl
@[simp, grind =] theorem fourPAMSymbol_three : fourPAMSymbol 3 = 3 := rfl
theorem strictMono_fourPAMSymbol : StrictMono fourPAMSymbol := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
theorem fourPAMSymbol_injective : Function.Injective fourPAMSymbol :=
  strictMono_fourPAMSymbol.injective
theorem fourPAMSymbol_range : Set.range fourPAMSymbol = ({-3, -1, 1, 3} : Set ℝ) := by
  ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp, by rintro (rfl | rfl | rfl | rfl) <;>
    [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩]⟩
theorem fourPAMSymbol_range_eq_fourPAMEncoder :
    Set.range fourPAMSymbol = Set.range (fun b : Fin 2 → ZMod 2 ↦ fourPAMEncoder.encode b 0) :=
  fourPAMSymbol_range.trans fourPAMEncoder_symbol_range.symm
/-- Parameterized non-uniform 4-PAM prior `![(1 - P)/2, P/2, (1 - P)/2, P/2]`. -/
noncomputable def nonUniformFourPAMPrior (P : ℝ) : Fin 4 → ℝ :=
  ![(1 - P) / 2, P / 2, (1 - P) / 2, P / 2]
theorem nonUniformFourPAMPrior_def (P : ℝ) :
    nonUniformFourPAMPrior P = ![(1 - P) / 2, P / 2, (1 - P) / 2, P / 2] := rfl
@[simp, grind =] theorem nonUniformFourPAMPrior_zero (P : ℝ) :
    nonUniformFourPAMPrior P 0 = (1 - P) / 2 := rfl
@[simp, grind =] theorem nonUniformFourPAMPrior_one (P : ℝ) :
    nonUniformFourPAMPrior P 1 = P / 2 := rfl
@[simp, grind =] theorem nonUniformFourPAMPrior_two (P : ℝ) :
    nonUniformFourPAMPrior P 2 = (1 - P) / 2 := rfl
@[simp, grind =] theorem nonUniformFourPAMPrior_three (P : ℝ) :
    nonUniformFourPAMPrior P 3 = P / 2 := rfl
theorem nonUniformFourPAMPrior_nonneg {P : ℝ} (hP₀ : 0 ≤ P) (hP₁ : P ≤ 1) (i : Fin 4) :
    0 ≤ nonUniformFourPAMPrior P i := by fin_cases i <;> simp <;> linarith
theorem nonUniformFourPAMPrior_pos {P : ℝ} (hP : P ∈ Set.Ioo 0 1) (i : Fin 4) :
    0 < nonUniformFourPAMPrior P i := by rcases hP with ⟨_, _⟩; fin_cases i <;> simp <;> linarith
theorem sum_nonUniformFourPAMPrior (P : ℝ) : ∑ i : Fin 4, nonUniformFourPAMPrior P i = 1 := by
  rw [Fin.sum_univ_four]; simp; ring
/-- Closed-form source entropy `-P * log_2(P/2) - (1-P) * log_2((1-P)/2)`. -/
theorem sourceEntropyBits_nonUniformFourPAMPrior (P : ℝ) :
    sourceEntropyBits (nonUniformFourPAMPrior P) =
      -P * Real.logb 2 (P / 2) - (1 - P) * Real.logb 2 ((1 - P) / 2) := by
  rw [sourceEntropyBits_apply, Fin.sum_univ_four]; simp; ring
theorem sourceEntropyBits_nonUniformFourPAMPrior_eq_one_add {P : ℝ} (hP : P ∈ Set.Ioo 0 1) :
    sourceEntropyBits (nonUniformFourPAMPrior P) =
      1 - P * Real.logb 2 P - (1 - P) * Real.logb 2 (1 - P) := by
  rw [sourceEntropyBits_nonUniformFourPAMPrior, Real.logb_div hP.1.ne' two_ne_zero,
    Real.logb_div (sub_pos.mpr hP.2).ne' two_ne_zero, Real.logb_self_eq_one one_lt_two]; ring
theorem sourceEntropyBits_nonUniformFourPAMPrior_half :
    sourceEntropyBits (nonUniformFourPAMPrior (1 / 2)) = 2 := by
  rw [sourceEntropyBits_nonUniformFourPAMPrior_eq_one_add ⟨by norm_num, by norm_num⟩,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.logb_inv,
    Real.logb_self_eq_one one_lt_two]; ring
theorem one_lt_sourceEntropyBits_nonUniformFourPAMPrior {P : ℝ} (hP : P ∈ Set.Ioo 0 1) :
    1 < sourceEntropyBits (nonUniformFourPAMPrior P) := by
  rw [sourceEntropyBits_nonUniformFourPAMPrior_eq_one_add hP]
  nlinarith [hP.1, hP.2, Real.logb_neg one_lt_two hP.1 hP.2, Real.logb_neg one_lt_two
    (sub_pos.mpr hP.2) (by linarith [hP.1])]
theorem sourceEntropyBits_nonUniformFourPAMPrior_lt_two {P : ℝ} (hP : P ∈ Set.Ioo 0 1)
    (hne : P ≠ 1 / 2) : sourceEntropyBits (nonUniformFourPAMPrior P) < 2 := by
  rw [sourceEntropyBits_nonUniformFourPAMPrior_eq_one_add hP]; have h1P : 0 < 1 - P :=
    sub_pos.mpr hP.2
  have hb : ∀ {x : ℝ}, 0 < x → x ≠ 1 / 2 → -x * Real.log x < 1 / 2 - x + Real.log 2 * x := by
    intro x hx hxne
    have hlt := mul_lt_mul_of_pos_left
      (Real.log_lt_sub_one_of_pos (inv_pos.mpr (mul_pos two_pos hx))
        fun h ↦ hxne (by linarith [inv_eq_one.mp h])) hx
    rw [Real.log_inv, Real.log_mul two_ne_zero hx.ne'] at hlt
    nlinarith [show x * ((2 * x)⁻¹ - 1) = 1 / 2 - x by field_simp [hx.ne']]
  have h1 := hb hP.1 hne; have h2 := hb h1P fun h ↦ hne (by linarith)
  have hdiv := (div_lt_one (Real.log_pos one_lt_two)).mpr (by linarith :
    -P * Real.log P - (1 - P) * Real.log (1 - P) < Real.log 2)
  simp only [Real.logb]; linarith [show (-P * Real.log P - (1 - P) * Real.log (1 - P)) /
    Real.log 2 = -P * (Real.log P / Real.log 2) - (1 - P) * (Real.log (1 - P) / Real.log 2) by ring]
theorem sourceEntropyBits_nonUniformFourPAMPrior_benchmark :
    (∀ i : Fin 4, 0 < nonUniformFourPAMPrior (1 / 20) i) ∧
    (∑ i : Fin 4, nonUniformFourPAMPrior (1 / 20) i = 1) ∧
    0 < sourceEntropyBits (nonUniformFourPAMPrior (1 / 20)) ∧
    sourceEntropyBits (nonUniformFourPAMPrior (1 / 20)) < 2 :=
  have hmem : (1 / 20 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  ⟨nonUniformFourPAMPrior_pos hmem, sum_nonUniformFourPAMPrior _, by
    linarith [one_lt_sourceEntropyBits_nonUniformFourPAMPrior hmem],
    sourceEntropyBits_nonUniformFourPAMPrior_lt_two hmem (by norm_num)⟩
/-- `PMF (Fin 4)` packaging `nonUniformFourPAMPrior P` for `0 ≤ P ≤ 1`. -/
noncomputable def nonUniformFourPAMPriorPMF {P : ℝ} (hP₀ : 0 ≤ P) (hP₁ : P ≤ 1) : PMF (Fin 4) :=
  PMF.ofFintype (fun i : Fin 4 ↦ ENNReal.ofReal (nonUniformFourPAMPrior P i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ nonUniformFourPAMPrior_nonneg hP₀ hP₁ i),
      sum_nonUniformFourPAMPrior, ENNReal.ofReal_one])
@[simp] theorem nonUniformFourPAMPriorPMF_toReal {P : ℝ} (hP₀ : 0 ≤ P) (hP₁ : P ≤ 1) (i : Fin 4) :
    (nonUniformFourPAMPriorPMF hP₀ hP₁ i).toReal = nonUniformFourPAMPrior P i := by
  simp [nonUniformFourPAMPriorPMF, ENNReal.toReal_ofReal (nonUniformFourPAMPrior_nonneg hP₀ hP₁ i)]
/-- Conditional Gaussian channel PDF `gaussianPDFReal (fourPAMSymbol i) v y`. -/
noncomputable def fourPAMAwgnChannelPDF (v : ℝ≥0) (i : Fin 4) (y : ℝ) : ℝ :=
  gaussianPDFReal (fourPAMSymbol i) v y
@[simp, grind =] theorem fourPAMAwgnChannelPDF_apply (v : ℝ≥0) (i : Fin 4) (y : ℝ) :
    fourPAMAwgnChannelPDF v i y = gaussianPDFReal (fourPAMSymbol i) v y := rfl
/-- Marginal output PDF for non-uniform 4-PAM over real AWGN. -/
noncomputable def fourPAMAwgnOutputPDF (P : ℝ) (v : ℝ≥0) (y : ℝ) : ℝ :=
  ∑ i : Fin 4, nonUniformFourPAMPrior P i * fourPAMAwgnChannelPDF v i y
@[simp, grind =] theorem fourPAMAwgnOutputPDF_apply (P : ℝ) (v : ℝ≥0) (y : ℝ) :
    fourPAMAwgnOutputPDF P v y =
      ∑ i : Fin 4, nonUniformFourPAMPrior P i * fourPAMAwgnChannelPDF v i y := rfl
/-- Marginal output probability measure on `ℝ` for non-uniform 4-PAM over real AWGN. -/
noncomputable def fourPAMAwgnOutputMeasure (P : ℝ) (v : ℝ≥0) : Measure ℝ :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (fourPAMAwgnOutputPDF P v y))
theorem fourPAMAwgnOutputMeasure_def (P : ℝ) (v : ℝ≥0) : fourPAMAwgnOutputMeasure P v =
    volume.withDensity (fun y ↦ ENNReal.ofReal (fourPAMAwgnOutputPDF P v y)) := rfl
theorem isProbabilityMeasure_fourPAMAwgnOutputMeasure {P : ℝ} (hP₀ : 0 ≤ P) (hP₁ : P ≤ 1)
    {v : ℝ≥0} (hv : v ≠ 0) : IsProbabilityMeasure (fourPAMAwgnOutputMeasure P v) :=
  fin4_isProb (nonUniformFourPAMPrior_nonneg hP₀ hP₁)
    (sum_nonUniformFourPAMPrior P) fourPAMSymbol hv
/-- Bayes posterior `P_{X|Y}(x_i | y)` for non-uniform 4-PAM over real AWGN. -/
noncomputable def fourPAMAwgnPosterior (P : ℝ) (v : ℝ≥0) (i : Fin 4) (y : ℝ) : ℝ :=
  nonUniformFourPAMPrior P i * fourPAMAwgnChannelPDF v i y / fourPAMAwgnOutputPDF P v y
@[simp, grind =] theorem fourPAMAwgnPosterior_apply (P : ℝ) (v : ℝ≥0) (i : Fin 4) (y : ℝ) :
    fourPAMAwgnPosterior P v i y =
      nonUniformFourPAMPrior P i * fourPAMAwgnChannelPDF v i y / fourPAMAwgnOutputPDF P v y := rfl
/-- Optimal multi-output supervised MIND discriminator for non-uniform 4-PAM over real AWGN. -/
noncomputable def fourPAMAwgnOptimalDiscriminator (P : ℝ) (v : ℝ≥0) : Fin 4 → ℝ → ℝ :=
  optimalSupervisedDiscriminator (fourPAMAwgnOutputPDF P v)
    (nonUniformFourPAMPrior P) (fourPAMAwgnChannelPDF v)
@[simp, grind =] theorem fourPAMAwgnOptimalDiscriminator_apply (P : ℝ) (v : ℝ≥0) (i : Fin 4)
    (y : ℝ) : fourPAMAwgnOptimalDiscriminator P v i y = optimalSupervisedDiscriminator
      (fourPAMAwgnOutputPDF P v) (nonUniformFourPAMPrior P) (fourPAMAwgnChannelPDF v) i y := rfl
/-- Uniform 4-PAM MaxL decoder with thresholds `{-2, 0, 2}`. -/
noncomputable def fourPAMMaxLDecoder (y : ℝ) : Fin 4 :=
  if y < -2 then 0 else if y < 0 then 1 else if y < 2 then 2 else 3
@[simp, grind =] theorem fourPAMMaxLDecoder_apply (y : ℝ) : fourPAMMaxLDecoder y =
    if y < -2 then 0 else if y < 0 then 1 else if y < 2 then 2 else 3 := rfl
/-- At `P = 1 / 2`, `fourPAMMaxLDecoder` is an exact log-MAP decoder. -/
theorem isLogMAPDecoder_fourPAMMaxLDecoder_uniform {v : ℝ≥0} (hv : v ≠ 0) :
    IsLogMAPDecoder (fourPAMAwgnPosterior (1 / 2) v) id fourPAMMaxLDecoder := by
  have hpri : ∀ i : Fin 4, nonUniformFourPAMPrior (1 / 2) i = (4 : ℝ)⁻¹ := fun i ↦ by
    fin_cases i <;> norm_num [nonUniformFourPAMPrior_zero, nonUniformFourPAMPrior_one,
      nonUniformFourPAMPrior_two, nonUniformFourPAMPrior_three]
  rw [show fourPAMAwgnPosterior (1 / 2) v = fun i y ↦ (4 : ℝ)⁻¹ * gaussianPDFReal (fourPAMSymbol i)
      v y / fin4OutPDF (fun _ ↦ (4 : ℝ)⁻¹) fourPAMSymbol v y from funext fun i ↦ funext fun y ↦ by
        simp only [fourPAMAwgnPosterior_apply, fourPAMAwgnOutputPDF_apply,
          fourPAMAwgnChannelPDF_apply, hpri],
    show fourPAMMaxLDecoder = fun y : ℝ ↦ if y < (fourPAMSymbol 0 + fourPAMSymbol 1) / 2 then
      (0 : Fin 4) else if y < (fourPAMSymbol 1 + fourPAMSymbol 2) / 2 then 1 else
      if y < (fourPAMSymbol 2 + fourPAMSymbol 3) / 2 then 2 else 3 from funext fun y ↦ by
        norm_num [fourPAMMaxLDecoder_apply]]
  exact fin4_uniform_isLogMAPDecoder fourPAMSymbol hv (by norm_num) (by norm_num) (by norm_num)
/-- MAP decision threshold `-2 + (v / 2) * log ((1 - P) / P)` between symbols `-3` and `-1`. -/
noncomputable def fourPAMMAPThreshold (P : ℝ) (v : ℝ≥0) : ℝ :=
  -2 + (v : ℝ) / 2 * Real.log ((1 - P) / P)
@[simp, grind =] theorem fourPAMMAPThreshold_apply (P : ℝ) (v : ℝ≥0) :
    fourPAMMAPThreshold P v = -2 + (v : ℝ) / 2 * Real.log ((1 - P) / P) := rfl
/-- Exact Bayes MAP decoder for non-uniform 4-PAM over real AWGN for all `P ∈ (0, 1)`. -/
noncomputable def fourPAMMAPDecoder (P : ℝ) (v : ℝ≥0) (y : ℝ) : Fin 4 :=
  let θ := fourPAMMAPThreshold P v
  if y ≤ -1 then (if y ≤ θ then 0 else 1)
  else if y ≤ 1 then (if y ≤ -(θ + 2) then 1 else 2) else (if y ≤ θ + 4 then 2 else 3)
@[simp, grind =] theorem fourPAMMAPDecoder_apply (P : ℝ) (v : ℝ≥0) (y : ℝ) :
    fourPAMMAPDecoder P v y = let θ := fourPAMMAPThreshold P v
      if y ≤ -1 then (if y ≤ θ then 0 else 1)
      else if y ≤ 1 then (if y ≤ -(θ + 2) then 1 else 2) else (if y ≤ θ + 4 then 2 else 3) := rfl
/-- `fourPAMMAPDecoder P v` is an exact log-MAP decoder for ALL `P ∈ (0, 1)` and `v ≠ 0`. -/
theorem isLogMAPDecoder_fourPAMMAPDecoder {P : ℝ} (hP : P ∈ Set.Ioo 0 1) {v : ℝ≥0} (hv : v ≠ 0) :
    IsLogMAPDecoder (fourPAMAwgnPosterior P v) id (fourPAMMAPDecoder P v) := by
  rw [isLogMAPDecoder_iff]; intro y m; simp only [id_eq, fourPAMAwgnPosterior_apply,
    fourPAMAwgnOutputPDF_apply, fourPAMAwgnChannelPDF_apply,
    div_le_div_iff_of_pos_right (fin4_outPos (nonUniformFourPAMPrior_pos hP) hv y)]
  let w : Fin 4 → ℝ := fun i ↦ nonUniformFourPAMPrior P i * gaussianPDFReal (fourPAMSymbol i) v y
  have hp : ∀ {i j : Fin 4} (_ : i < j) {t : ℝ}, t = (fourPAMSymbol i + fourPAMSymbol j) / 2 +
      (v : ℝ) / (fourPAMSymbol j - fourPAMSymbol i) * Real.log (nonUniformFourPAMPrior P i /
        nonUniformFourPAMPrior P j) → (t ≤ y → w i ≤ w j) ∧ (y ≤ t → w j ≤ w i) :=
    fun {i j} hij {t} ht ↦ fin4_gauss_pair (nonUniformFourPAMPrior_pos hP i)
      (nonUniformFourPAMPrior_pos hP j) hv (strictMono_fourPAMSymbol hij) ht
  have ⟨h02, h20⟩ := hp (by decide : (0 : Fin 4) < 2) (t := -1)
    (by simp [(sub_pos.mpr hP.2).ne']; norm_num)
  have ⟨h13, h31⟩ := hp (by decide : (1 : Fin 4) < 3) (t := 1) (by simp [hP.1.ne']; norm_num)
  have ⟨h01, h10⟩ := hp (by decide : (0 : Fin 4) < 1) (t := fourPAMMAPThreshold P v)
    (by simp; field_simp; ring)
  have ⟨h12, h21⟩ := hp (by decide : (1 : Fin 4) < 2) (t := -(fourPAMMAPThreshold P v + 2))
    (by have hr : nonUniformFourPAMPrior P 1 / nonUniformFourPAMPrior P 2 = ((1 - P) / P)⁻¹ := by
          simp; field_simp
        rw [hr, Real.log_inv, fourPAMMAPThreshold_apply, fourPAMSymbol_one,
          fourPAMSymbol_two]; ring)
  have ⟨h23, h32⟩ := hp (by decide : (2 : Fin 4) < 3) (t := fourPAMMAPThreshold P v + 4)
    (by simp; field_simp; ring)
  change w m ≤ w (fourPAMMAPDecoder P v y); rw [fourPAMMAPDecoder_apply]; dsimp only
  split_ifs with hA hB hC hD hE
  · exact fin4_max_of_le w 0 le_rfl (h10 hB) (h20 hA) ((h31 (by linarith)).trans (h10 hB)) m
  · exact fin4_max_of_le w 1 (h01 (not_le.mp hB).le) le_rfl ((h20 hA).trans (h01 (not_le.mp hB).le))
      (h31 (by linarith)) m
  · exact fin4_max_of_le w 1 ((h02 (not_le.mp hA).le).trans (h21 hD)) le_rfl (h21 hD) (h31 hC) m
  · exact fin4_max_of_le w 2 (h02 (not_le.mp hA).le) (h12 (not_le.mp hD).le) le_rfl
      ((h31 hC).trans (h12 (not_le.mp hD).le)) m
  · exact fin4_max_of_le w 2 (h02 (by linarith)) ((h13 (not_le.mp hC).le).trans (h32 hE))
      le_rfl (h32 hE) m
  · exact fin4_max_of_le w 3 ((h02 (by linarith)).trans (h23 (not_le.mp hE).le))
      (h13 (not_le.mp hC).le) (h23 (not_le.mp hE).le) le_rfl m
/-- Strict error-probability separation between MAP and MaxL for `P ∈ (0, 1 / 2)` and `v ≠ 0`. -/
theorem fourPAMAwgn_map_errorProb_lt_maxL {P : ℝ} (hP : P ∈ Set.Ioo 0 (1 / 2)) {v : ℝ≥0}
    (hv : v ≠ 0) : posteriorDecodingErrorProb (fourPAMAwgnOutputMeasure P v)
      (fourPAMAwgnPosterior P v) (fourPAMMAPDecoder P v) < posteriorDecodingErrorProb
      (fourPAMAwgnOutputMeasure P v) (fourPAMAwgnPosterior P v) fourPAMMaxLDecoder := by
  have hP01 : P ∈ Set.Ioo 0 1 := ⟨hP.1, hP.2.trans (by norm_num)⟩
  have hθ : -2 < fourPAMMAPThreshold P v := by
    rw [fourPAMMAPThreshold_apply, lt_add_iff_pos_right]
    exact mul_pos (div_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)) two_pos)
      (Real.log_pos ((one_lt_div hP.1).mpr (by linarith [hP.2])))
  have hmMap : Measurable (fourPAMMAPDecoder P v) := by
    rw [show fourPAMMAPDecoder P v = fun y ↦ if y ≤ -1 then (if y ≤ fourPAMMAPThreshold P v then 0
      else 1) else if y ≤ 1 then (if y ≤ -(fourPAMMAPThreshold P v + 2) then 1 else 2) else
      (if y ≤ fourPAMMAPThreshold P v + 4 then 2 else 3) from funext (fourPAMMAPDecoder_apply P v)]
    repeat' refine Measurable.ite (measurableSet_le measurable_id measurable_const) ?_ ?_
    all_goals exact measurable_const
  refine fin4_errorProb_lt (fourPAMMAPDecoder P v) fourPAMMaxLDecoder (-2)
    (min (-1) (fourPAMMAPThreshold P v)) (nonUniformFourPAMPrior_pos hP01)
    (sum_nonUniformFourPAMPrior P) hv (isLogMAPDecoder_fourPAMMAPDecoder hP01 hv) hmMap
    (measurable_four_lt (-2) 0 2) (lt_min (by norm_num) hθ) fun y ⟨hy1, hy2⟩ ↦ ?_
  have hy_le1 : y ≤ -1 := le_trans hy2.le (min_le_left _ _)
  have hy_ltθ : y < fourPAMMAPThreshold P v := lt_of_lt_of_le hy2 (min_le_right _ _)
  rw [show fourPAMMaxLDecoder y = 1 from by rw [fourPAMMaxLDecoder_apply]; split_ifs <;>
        first | rfl | linarith,
    show fourPAMMAPDecoder P v y = 0 from by rw [fourPAMMAPDecoder_apply]; dsimp only; split_ifs <;>
        first | rfl | linarith]
  simp only [fourPAMSymbol_one, fourPAMSymbol_zero]
  rw [div_lt_div_iff_of_pos_right (fin4_outPos (nonUniformFourPAMPrior_pos hP01) hv y)]
  exact lt_of_not_ge fun hle ↦ hy_ltθ.not_ge (by
    have h := (mul_gaussianPDFReal_iff (nonUniformFourPAMPrior_pos hP01 0)
      (nonUniformFourPAMPrior_pos hP01 1) hv (by norm_num : (-3 : ℝ) < -1) y).1.mp hle
    rw [show nonUniformFourPAMPrior P 0 / nonUniformFourPAMPrior P 1 = (1 - P) / P by
      simp; field_simp] at h; rw [fourPAMMAPThreshold_apply]; norm_num at h; linarith)
/-- Global optimality of `fourPAMAwgnOptimalDiscriminator` for `supervisedVectorValue`. -/
theorem fourPAMAwgn_supervisedVectorValue_le_optimal {P : ℝ} (hP : P ∈ Set.Ioo 0 1)
    {v : ℝ≥0} (hv : v ≠ 0) {D : Fin 4 → ℝ → ℝ}
    (hD_Ioo : ∀ (i : Fin 4) (y : ℝ), D i y ∈ Set.Ioo (0 : ℝ) 1)
    (hint1 : ∀ i : Fin 4, Integrable (fun y : ℝ ↦ Real.log (D i y)) (fourPAMAwgnOutputMeasure P v))
    (hint2 : ∀ i : Fin 4, Integrable (fun y : ℝ ↦ Real.log (1 - D i y))
      (volume.withDensity (fun y ↦ ENNReal.ofReal (fourPAMAwgnChannelPDF v i y)))) :
    supervisedVectorValue (nonUniformFourPAMPriorPMF hP.1.le hP.2.le) (fourPAMAwgnOutputMeasure P v)
      (fun i ↦ volume.withDensity (fun y ↦ ENNReal.ofReal (fourPAMAwgnChannelPDF v i y))) D ≤
      supervisedVectorValue (nonUniformFourPAMPriorPMF hP.1.le hP.2.le)
        (fourPAMAwgnOutputMeasure P v) (fun i ↦ volume.withDensity fun y ↦
          ENNReal.ofReal (fourPAMAwgnChannelPDF v i y)) (fourPAMAwgnOptimalDiscriminator P v) :=
  (fin4_opt_facts fourPAMSymbol (nonUniformFourPAMPrior_pos hP)
    (funext (nonUniformFourPAMPriorPMF_toReal hP.1.le hP.2.le)) hv hD_Ioo hint1 hint2).1
/-- Four-way MIND/MAP decoding equivalence for non-uniform 4-PAM over real AWGN. -/
theorem fourPAMAwgn_isSupervisedMINDDecoder_tfae {P : ℝ} (hP : P ∈ Set.Ioo 0 1)
    {v : ℝ≥0} (hv : v ≠ 0) (g : ℝ → Fin 4) :
    List.TFAE [IsSupervisedMINDDecoder (fourPAMAwgnOptimalDiscriminator P v) g,
      IsMinPosteriorInfoDecoder (posteriorInfo (fourPAMAwgnPosterior P v)) id g,
      IsMaxLogPosteriorDecoder (fourPAMAwgnPosterior P v) id g,
      IsLogMAPDecoder (fourPAMAwgnPosterior P v) id g] :=
  isSupervisedMINDDecoder_optimal_tfae (fourPAMAwgnOutputPDF P v) (nonUniformFourPAMPrior P)
    (fourPAMAwgnChannelPDF v) (fourPAMAwgnPosterior P v) g
    (fin4_outPos (nonUniformFourPAMPrior_pos hP) hv)
    (fun i y ↦ mul_pos (nonUniformFourPAMPrior_pos hP i) (gaussianPDFReal_pos _ v y hv))
    fun _ y ↦ div_mul_cancel₀ _ (fin4_outPos (nonUniformFourPAMPrior_pos hP) hv y).ne'
/-- `fourPAMMAPDecoder P v` is an optimal supervised MIND decoder. -/
theorem isSupervisedMINDDecoder_fourPAMMAPDecoder {P : ℝ} (hP : P ∈ Set.Ioo 0 1) {v : ℝ≥0}
    (hv : v ≠ 0) : IsSupervisedMINDDecoder (fourPAMAwgnOptimalDiscriminator P v)
      (fourPAMMAPDecoder P v) :=
  ((fourPAMAwgn_isSupervisedMINDDecoder_tfae hP hv (fourPAMMAPDecoder P v)).out 1 4).mpr
    (isLogMAPDecoder_fourPAMMAPDecoder hP hv)
/-- Almost-sure convergence of `mcCondEntropyEst` on `fourPAMAwgnOutputMeasure P v`. -/
theorem fourPAMAwgn_tendsto_mcCondEntropyEst_ae {P : ℝ} (hP : P ∈ Set.Ioo 0 1) {v : ℝ≥0}
    (hv : v ≠ 0) : ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ fourPAMAwgnOutputMeasure P v),
      Tendsto (fun N : ℕ ↦ mcCondEntropyEst
        (discriminatorPosterior (fourPAMAwgnOptimalDiscriminator P v)) N ys) atTop
        (𝓝 (conditionalEntropyBits (fourPAMAwgnOutputMeasure P v) (fourPAMAwgnPosterior P v))) :=
  (fin4_mc_ae (fourPAMMAPDecoder P v) (nonUniformFourPAMPrior_pos hP) (sum_nonUniformFourPAMPrior P)
    hv (isLogMAPDecoder_fourPAMMAPDecoder hP hv)).1
/-- Almost-sure convergence of `mcErrorProbEst` to the MAP decoding error probability. -/
theorem fourPAMAwgn_tendsto_mcErrorProbEst_ae {P : ℝ} (hP : P ∈ Set.Ioo 0 1) {v : ℝ≥0}
    (hv : v ≠ 0) : ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ fourPAMAwgnOutputMeasure P v),
      Tendsto (fun N : ℕ ↦ mcErrorProbEst
        (discriminatorPosterior (fourPAMAwgnOptimalDiscriminator P v)) N ys) atTop
        (𝓝 (posteriorDecodingErrorProb (fourPAMAwgnOutputMeasure P v)
          (fourPAMAwgnPosterior P v) (fourPAMMAPDecoder P v))) :=
  (fin4_mc_ae (fourPAMMAPDecoder P v) (nonUniformFourPAMPrior_pos hP) (sum_nonUniformFourPAMPrior P)
    hv (isLogMAPDecoder_fourPAMMAPDecoder hP hv)).2
/-- Almost-sure convergence of `mcSourceEntropyEst` to `sourceEntropyBits`. -/
theorem fourPAMAwgn_tendsto_mcSourceEntropyEst_ae {P : ℝ} (hP : P ∈ Set.Ioo 0 1) {v : ℝ≥0}
    (hv : v ≠ 0) : ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ fourPAMAwgnOutputMeasure P v),
      Tendsto (fun N : ℕ ↦ mcSourceEntropyEst
        (discriminatorPosterior (fourPAMAwgnOptimalDiscriminator P v)) N ys) atTop
        (𝓝 (sourceEntropyBits (nonUniformFourPAMPrior P))) := by
  have : IsProbabilityMeasure (fourPAMAwgnOutputMeasure P v) :=
    isProbabilityMeasure_fourPAMAwgnOutputMeasure hP.1.le hP.2.le hv
  have hpp := fin4_postProps (nonUniformFourPAMPrior_pos hP) fourPAMSymbol hv
  exact tendsto_mcSourceEntropyEst_optimalDiscriminator_ae _ _ _ _ _
    (fin4_prior_int (nonUniformFourPAMPrior_pos hP) fourPAMSymbol hv)
    (fin4_outPos (nonUniformFourPAMPrior_pos hP) hv)
    (fun i y ↦ mul_nonneg (nonUniformFourPAMPrior_pos hP i).le (gaussianPDFReal_nonneg _ _ _))
    (fun _ y ↦ div_mul_cancel₀ _ (fin4_outPos (nonUniformFourPAMPrior_pos hP) hv y).ne')
    (fun i ↦ integrable_condPosterior _ _ hpp.1 hpp.2.1 hpp.2.2 i)
/-- Joint benchmark non-vacuity and end-to-end summary for Section 6.1 at `P = 1 / 20`, `v ≠ 0`. -/
theorem fourPAMAwgn_benchmark_joint_summary {v : ℝ≥0} (hv : v ≠ 0) :
    have hP01 : (1 / 20 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    let μ := fourPAMAwgnOutputMeasure (1 / 20) v; let post := fourPAMAwgnPosterior (1 / 20) v
    let D := fourPAMAwgnOptimalDiscriminator (1 / 20) v; let g := fourPAMMAPDecoder (1 / 20) v
    IsProbabilityMeasure μ ∧ supervisedVectorValue (nonUniformFourPAMPriorPMF hP01.1.le hP01.2.le) μ
        (fun i ↦ volume.withDensity fun y ↦ ENNReal.ofReal (fourPAMAwgnChannelPDF v i y))
        (fun _ _ ↦ (1 / 2 : ℝ)) <
      supervisedVectorValue (nonUniformFourPAMPriorPMF hP01.1.le hP01.2.le) μ
        (fun i ↦ volume.withDensity fun y ↦ ENNReal.ofReal (fourPAMAwgnChannelPDF v i y)) D ∧
      IsSupervisedMINDDecoder D g ∧ IsLogMAPDecoder post id g ∧
      posteriorDecodingErrorProb μ post g < posteriorDecodingErrorProb μ post fourPAMMaxLDecoder ∧
      (∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ μ), Tendsto (fun N : ℕ ↦ mcCondEntropyEst
        (discriminatorPosterior D) N ys) atTop (𝓝 (conditionalEntropyBits μ post))) ∧
      (∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ μ), Tendsto (fun N : ℕ ↦ mcErrorProbEst
        (discriminatorPosterior D) N ys) atTop (𝓝 (posteriorDecodingErrorProb μ post g))) ∧
      (∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ μ), Tendsto (fun N : ℕ ↦ mcSourceEntropyEst
        (discriminatorPosterior D) N ys) atTop
        (𝓝 (sourceEntropyBits (nonUniformFourPAMPrior (1 / 20))))) := by
  intro hP01; have hP02 : (1 / 20 : ℝ) ∈ Set.Ioo 0 (1 / 2) := ⟨by norm_num, by norm_num⟩
  exact ⟨isProbabilityMeasure_fourPAMAwgnOutputMeasure hP01.1.le hP01.2.le hv,
    fin4_half_lt_opt fourPAMSymbol (nonUniformFourPAMPrior_pos hP01) (sum_nonUniformFourPAMPrior _)
      (funext (nonUniformFourPAMPriorPMF_toReal _ _)) hv,
    isSupervisedMINDDecoder_fourPAMMAPDecoder hP01 hv, isLogMAPDecoder_fourPAMMAPDecoder hP01 hv,
    fourPAMAwgn_map_errorProb_lt_maxL hP02 hv, fourPAMAwgn_tendsto_mcCondEntropyEst_ae hP01 hv,
    fourPAMAwgn_tendsto_mcErrorProbEst_ae hP01 hv,
    fourPAMAwgn_tendsto_mcSourceEntropyEst_ae hP01 hv⟩
end NonUniformSource

/-! ### Memoryless Non-Linear Amplifier and Uniform 4-PAM AWGN Channel (Section 6.2) -/

section NonlinearChannel
/-- Memoryless non-linear amplifier distortion map `sign(x) * √|x|`. -/
noncomputable def nonlinearAmpMap (x : ℝ) : ℝ := Real.sign x * Real.sqrt |x|
theorem nonlinearAmpMap_def : nonlinearAmpMap = fun x ↦ Real.sign x * Real.sqrt |x| := rfl
@[simp, grind =] theorem nonlinearAmpMap_apply (x : ℝ) :
    nonlinearAmpMap x = Real.sign x * Real.sqrt |x| := rfl
theorem nonlinearAmpMap_of_pos {x : ℝ} (hx : 0 < x) : nonlinearAmpMap x = Real.sqrt x := by
  rw [nonlinearAmpMap_apply, Real.sign_of_pos hx, abs_of_pos hx, one_mul]
theorem nonlinearAmpMap_of_neg {x : ℝ} (hx : x < 0) : nonlinearAmpMap x = -Real.sqrt (-x) := by
  rw [nonlinearAmpMap_apply, Real.sign_of_neg hx, abs_of_neg hx, neg_one_mul]
theorem nonlinearAmpMap_zero : nonlinearAmpMap 0 = 0 := by simp [Real.sign_zero]
theorem nonlinearAmpMap_eq_ite (x : ℝ) :
    nonlinearAmpMap x = if 0 < x then Real.sqrt x else if x < 0 then -Real.sqrt (-x) else 0 := by
  split_ifs with h1 h2
  · exact nonlinearAmpMap_of_pos h1
  · exact nonlinearAmpMap_of_neg h2
  · rw [le_antisymm (not_lt.mp h1) (not_lt.mp h2), nonlinearAmpMap_zero]
theorem nonlinearAmpMap_neg (x : ℝ) : nonlinearAmpMap (-x) = -nonlinearAmpMap x := by
  rw [nonlinearAmpMap_apply, nonlinearAmpMap_apply, Real.sign_neg, abs_neg, neg_mul]
theorem strictMono_nonlinearAmpMap : StrictMono nonlinearAmpMap := by
  intro x y hxy; rcases lt_trichotomy x 0 with hx | rfl | hx <;>
    rcases lt_trichotomy y 0 with hy | rfl | hy <;> try linarith
  · rw [nonlinearAmpMap_of_neg hx, nonlinearAmpMap_of_neg hy, neg_lt_neg_iff]
    exact Real.sqrt_lt_sqrt (neg_nonneg.mpr hy.le) (neg_lt_neg hxy)
  · rw [nonlinearAmpMap_of_neg hx, nonlinearAmpMap_zero]
    exact neg_neg_of_pos (Real.sqrt_pos.mpr (neg_pos.mpr hx))
  · rw [nonlinearAmpMap_of_neg hx, nonlinearAmpMap_of_pos hy]
    exact (neg_neg_of_pos (Real.sqrt_pos.mpr (neg_pos.mpr hx))).trans (Real.sqrt_pos.mpr hy)
  · rw [nonlinearAmpMap_zero, nonlinearAmpMap_of_pos hxy]; positivity
  · rw [nonlinearAmpMap_of_pos hx, nonlinearAmpMap_of_pos hy]; exact Real.sqrt_lt_sqrt hx.le hxy
theorem nonlinearAmpMap_injective : Function.Injective nonlinearAmpMap :=
  strictMono_nonlinearAmpMap.injective
theorem nonlinearAmpMap_one : nonlinearAmpMap 1 = 1 := by
  rw [nonlinearAmpMap_of_pos zero_lt_one, Real.sqrt_one]
theorem nonlinearAmpMap_neg_one : nonlinearAmpMap (-1) = -1 := by
  rw [nonlinearAmpMap_neg, nonlinearAmpMap_one]
theorem nonlinearAmpMap_three : nonlinearAmpMap 3 = Real.sqrt 3 :=
    nonlinearAmpMap_of_pos (by norm_num)
theorem nonlinearAmpMap_neg_three : nonlinearAmpMap (-3) = -Real.sqrt 3 := by
  rw [nonlinearAmpMap_neg, nonlinearAmpMap_three]
theorem nonlinearAmpMap_comp_fourPAMSymbol :
    nonlinearAmpMap ∘ fourPAMSymbol = ![-Real.sqrt 3, -1, 1, Real.sqrt 3] := by
  ext i; fin_cases i <;> [exact nonlinearAmpMap_neg_three; exact nonlinearAmpMap_neg_one;
    exact nonlinearAmpMap_one; exact nonlinearAmpMap_three]
/-- Memoryless non-linear vector channel `nonlinearAmpMap (x k) + noise k`. -/
noncomputable def nonlinearAdditiveChannel {n : ℕ} (x noise : Fin n → ℝ) : Fin n → ℝ :=
  fun k ↦ nonlinearAmpMap (x k) + noise k
theorem nonlinearAdditiveChannel_def {n : ℕ} (x noise : Fin n → ℝ) :
    nonlinearAdditiveChannel x noise = fun k ↦ nonlinearAmpMap (x k) + noise k := rfl
@[simp, grind =] theorem nonlinearAdditiveChannel_apply {n : ℕ} (x noise : Fin n → ℝ)
    (k : Fin n) : nonlinearAdditiveChannel x noise k = nonlinearAmpMap (x k) + noise k := rfl
theorem nonlinearAdditiveChannel_zero_injective {n : ℕ} :
    Function.Injective (fun x : Fin n → ℝ ↦ nonlinearAdditiveChannel x 0) := fun _ _ h ↦ funext
  fun k ↦ nonlinearAmpMap_injective (by simpa using congrFun h k)
/-- Conditional Gaussian channel PDF for uniform 4-PAM over the non-linear AWGN channel. -/
noncomputable def nonlinearAwgnChannelPDF (v : ℝ≥0) (i : Fin 4) (y : ℝ) : ℝ :=
  gaussianPDFReal (nonlinearAmpMap (fourPAMSymbol i)) v y
@[simp, grind =] theorem nonlinearAwgnChannelPDF_apply (v : ℝ≥0) (i : Fin 4) (y : ℝ) :
    nonlinearAwgnChannelPDF v i y = gaussianPDFReal (nonlinearAmpMap (fourPAMSymbol i)) v y := rfl
/-- Marginal output PDF for uniform 4-PAM over the non-linear AWGN channel. -/
noncomputable def nonlinearAwgnOutputPDF (v : ℝ≥0) (y : ℝ) : ℝ :=
  ∑ i : Fin 4, (4 : ℝ)⁻¹ * nonlinearAwgnChannelPDF v i y
@[simp, grind =] theorem nonlinearAwgnOutputPDF_apply (v : ℝ≥0) (y : ℝ) :
    nonlinearAwgnOutputPDF v y = ∑ i : Fin 4, (4 : ℝ)⁻¹ * nonlinearAwgnChannelPDF v i y := rfl
/-- Marginal output measure on `ℝ` for uniform 4-PAM over the non-linear AWGN channel. -/
noncomputable def nonlinearAwgnOutputMeasure (v : ℝ≥0) : Measure ℝ :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (nonlinearAwgnOutputPDF v y))
theorem nonlinearAwgnOutputMeasure_def (v : ℝ≥0) : nonlinearAwgnOutputMeasure v =
    volume.withDensity (fun y ↦ ENNReal.ofReal (nonlinearAwgnOutputPDF v y)) := rfl
theorem isProbabilityMeasure_nonlinearAwgnOutputMeasure {v : ℝ≥0} (hv : v ≠ 0) :
    IsProbabilityMeasure (nonlinearAwgnOutputMeasure v) :=
  fin4_isProb (fun _ ↦ by norm_num) (by simp) (nonlinearAmpMap ∘ fourPAMSymbol) hv
/-- Bayes posterior `P_{X|Y}(x_i | y)` for uniform 4-PAM over the non-linear AWGN channel. -/
noncomputable def nonlinearAwgnPosterior (v : ℝ≥0) (i : Fin 4) (y : ℝ) : ℝ :=
  (4 : ℝ)⁻¹ * nonlinearAwgnChannelPDF v i y / nonlinearAwgnOutputPDF v y
@[simp, grind =] theorem nonlinearAwgnPosterior_apply (v : ℝ≥0) (i : Fin 4) (y : ℝ) :
    nonlinearAwgnPosterior v i y =
      (4 : ℝ)⁻¹ * nonlinearAwgnChannelPDF v i y / nonlinearAwgnOutputPDF v y := rfl
/-- Optimal multi-output supervised MIND discriminator for uniform 4-PAM over non-linear AWGN. -/
noncomputable def nonlinearAwgnOptimalDiscriminator (v : ℝ≥0) : Fin 4 → ℝ → ℝ :=
  optimalSupervisedDiscriminator (nonlinearAwgnOutputPDF v)
    (fun _ : Fin 4 ↦ (4 : ℝ)⁻¹) (nonlinearAwgnChannelPDF v)
@[simp, grind =] theorem nonlinearAwgnOptimalDiscriminator_apply (v : ℝ≥0) (i : Fin 4) (y : ℝ) :
    nonlinearAwgnOptimalDiscriminator v i y = optimalSupervisedDiscriminator
      (nonlinearAwgnOutputPDF v) (fun _ : Fin 4 ↦ (4 : ℝ)⁻¹) (nonlinearAwgnChannelPDF v) i y := rfl
/-- CSI-aware MaxL decoder for the distorted constellation `[-√3, -1, 1, √3]`. -/
noncomputable def nonlinearCSIMaxLDecoder (y : ℝ) : Fin 4 :=
  if y < -(Real.sqrt 3 + 1) / 2 then 0
  else if y < 0 then 1 else if y < (Real.sqrt 3 + 1) / 2 then 2 else 3
@[simp, grind =] theorem nonlinearCSIMaxLDecoder_apply (y : ℝ) : nonlinearCSIMaxLDecoder y =
    if y < -(Real.sqrt 3 + 1) / 2 then 0
    else if y < 0 then 1 else if y < (Real.sqrt 3 + 1) / 2 then 2 else 3 := rfl
/-- No-CSI MaxL decoder ignoring the non-linear amplifier distortion. -/
noncomputable def nonlinearNoCSIMaxLDecoder (y : ℝ) : Fin 4 := fourPAMMaxLDecoder y
@[simp, grind =] theorem nonlinearNoCSIMaxLDecoder_apply (y : ℝ) :
    nonlinearNoCSIMaxLDecoder y = fourPAMMaxLDecoder y := rfl
/-- `nonlinearCSIMaxLDecoder` is an exact log-MAP decoder for the non-linear AWGN channel. -/
theorem isLogMAPDecoder_nonlinearCSIMaxLDecoder {v : ℝ≥0} (hv : v ≠ 0) :
    IsLogMAPDecoder (nonlinearAwgnPosterior v) id nonlinearCSIMaxLDecoder := by
  have hsqrt1 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  let c := nonlinearAmpMap ∘ fourPAMSymbol
  have hc : c = ![-Real.sqrt 3, -1, 1, Real.sqrt 3] := nonlinearAmpMap_comp_fourPAMSymbol
  rw [show nonlinearAwgnPosterior v = fun i y ↦ (4 : ℝ)⁻¹ * gaussianPDFReal (c i) v y /
      fin4OutPDF (fun _ ↦ (4 : ℝ)⁻¹) c v y from rfl,
    show nonlinearCSIMaxLDecoder = fun y : ℝ ↦ if y < (c 0 + c 1) / 2 then (0 : Fin 4) else
      if y < (c 1 + c 2) / 2 then 1 else if y < (c 2 + c 3) / 2 then 2 else 3 from by
        ext y; simp [hc, show (-Real.sqrt 3 + -1) / 2 = -(Real.sqrt 3 + 1) / 2 by ring,
          add_comm (1 : ℝ) (Real.sqrt 3)]]
  exact fin4_uniform_isLogMAPDecoder c hv (by simp [hc]; linarith) (by simp [hc])
    (by simp [hc]; linarith)
/-- Strict error-probability separation between CSI MaxL and No-CSI MaxL decoders for `v ≠ 0`. -/
theorem nonlinearAwgn_csi_errorProb_lt_noCSI {v : ℝ≥0} (hv : v ≠ 0) :
    posteriorDecodingErrorProb (nonlinearAwgnOutputMeasure v) (nonlinearAwgnPosterior v)
        nonlinearCSIMaxLDecoder <
      posteriorDecodingErrorProb (nonlinearAwgnOutputMeasure v) (nonlinearAwgnPosterior v)
        nonlinearNoCSIMaxLDecoder := by
  have h4 : (0 : ℝ) < (4 : ℝ)⁻¹ := by norm_num
  have hsqrt1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsqrt_lt : Real.sqrt 3 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤
      3)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine fin4_errorProb_lt nonlinearCSIMaxLDecoder nonlinearNoCSIMaxLDecoder
    ((Real.sqrt 3 + 1) / 2) 2 (fun _ ↦ h4) (by simp) hv
    (isLogMAPDecoder_nonlinearCSIMaxLDecoder hv) (measurable_four_lt _ 0 _)
    (measurable_four_lt (-2) 0 2) (by linarith) fun y ⟨hy1, hy2⟩ ↦ ?_
  rw [show nonlinearCSIMaxLDecoder y = 3 from by
      rw [nonlinearCSIMaxLDecoder_apply]; split_ifs <;> first | rfl | linarith,
    show nonlinearNoCSIMaxLDecoder y = 2 from by
      rw [nonlinearNoCSIMaxLDecoder_apply, fourPAMMaxLDecoder_apply]; split_ifs <;>
        first | rfl | linarith]
  simp only [fourPAMSymbol_two, fourPAMSymbol_three, nonlinearAmpMap_one, nonlinearAmpMap_three]
  rw [div_lt_div_iff_of_pos_right (fin4_outPos (fun _ ↦ h4) hv y)]
  exact (mul_gaussianPDFReal_iff h4 h4 hv hsqrt1 y).2.mpr (by simp; linarith)
/-- Global optimality of `nonlinearAwgnOptimalDiscriminator` for `supervisedVectorValue`. -/
theorem nonlinearAwgn_supervisedVectorValue_le_optimal {v : ℝ≥0} (hv : v ≠ 0)
    {D : Fin 4 → ℝ → ℝ} (hD_Ioo : ∀ (i : Fin 4) (y : ℝ), D i y ∈ Set.Ioo (0 : ℝ) 1)
    (hint1 : ∀ i : Fin 4, Integrable (fun y : ℝ ↦ Real.log (D i y)) (nonlinearAwgnOutputMeasure v))
    (hint2 : ∀ i : Fin 4, Integrable (fun y : ℝ ↦ Real.log (1 - D i y))
      (volume.withDensity (fun y ↦ ENNReal.ofReal (nonlinearAwgnChannelPDF v i y)))) :
    supervisedVectorValue (PMF.uniformFintype (Fin 4)) (nonlinearAwgnOutputMeasure v)
      (fun i ↦ volume.withDensity (fun y ↦ ENNReal.ofReal (nonlinearAwgnChannelPDF v i y))) D ≤
      supervisedVectorValue (PMF.uniformFintype (Fin 4)) (nonlinearAwgnOutputMeasure v)
        (fun i ↦ volume.withDensity (fun y ↦ ENNReal.ofReal (nonlinearAwgnChannelPDF v i y)))
        (nonlinearAwgnOptimalDiscriminator v) :=
  (fin4_opt_facts (nonlinearAmpMap ∘ fourPAMSymbol) (fun _ : Fin 4 ↦ by norm_num)
    (funext fun i ↦ by simp [PMF.uniformFintype_apply]) hv hD_Ioo hint1 hint2).1
/-- Four-way MIND/MAP decoding equivalence for uniform 4-PAM over non-linear AWGN. -/
theorem nonlinearAwgn_isSupervisedMINDDecoder_tfae {v : ℝ≥0} (hv : v ≠ 0) (g : ℝ → Fin 4) :
    List.TFAE [IsSupervisedMINDDecoder (nonlinearAwgnOptimalDiscriminator v) g,
      IsMinPosteriorInfoDecoder (posteriorInfo (nonlinearAwgnPosterior v)) id g,
      IsMaxLogPosteriorDecoder (nonlinearAwgnPosterior v) id g,
      IsLogMAPDecoder (nonlinearAwgnPosterior v) id g] :=
  isSupervisedMINDDecoder_optimal_tfae (nonlinearAwgnOutputPDF v) (fun _ : Fin 4 ↦ (4 : ℝ)⁻¹)
    (nonlinearAwgnChannelPDF v) (nonlinearAwgnPosterior v) g
    (fin4_outPos (fun _ : Fin 4 ↦ by norm_num) hv)
    (fun _ y ↦ mul_pos (by norm_num) (gaussianPDFReal_pos _ v y hv))
    fun _ y ↦ div_mul_cancel₀ _ (fin4_outPos (fun _ : Fin 4 ↦ by norm_num) hv y).ne'
/-- `nonlinearCSIMaxLDecoder` is an optimal supervised MIND decoder. -/
theorem isSupervisedMINDDecoder_nonlinearCSIMaxLDecoder {v : ℝ≥0} (hv : v ≠ 0) :
    IsSupervisedMINDDecoder (nonlinearAwgnOptimalDiscriminator v) nonlinearCSIMaxLDecoder :=
  ((nonlinearAwgn_isSupervisedMINDDecoder_tfae hv nonlinearCSIMaxLDecoder).out 1 4).mpr
    (isLogMAPDecoder_nonlinearCSIMaxLDecoder hv)
/-- Almost-sure convergence of `mcCondEntropyEst` on `nonlinearAwgnOutputMeasure v`. -/
theorem nonlinearAwgn_tendsto_mcCondEntropyEst_ae {v : ℝ≥0} (hv : v ≠ 0) :
    ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ nonlinearAwgnOutputMeasure v),
      Tendsto (fun N : ℕ ↦ mcCondEntropyEst
        (discriminatorPosterior (nonlinearAwgnOptimalDiscriminator v)) N ys) atTop
        (𝓝 (conditionalEntropyBits (nonlinearAwgnOutputMeasure v) (nonlinearAwgnPosterior v))) :=
  (fin4_mc_ae nonlinearCSIMaxLDecoder (fun _ : Fin 4 ↦ by norm_num) (by simp) hv
    (isLogMAPDecoder_nonlinearCSIMaxLDecoder hv)).1
/-- Almost-sure convergence of `mcErrorProbEst` to the CSI MAP decoding error probability. -/
theorem nonlinearAwgn_tendsto_mcErrorProbEst_ae {v : ℝ≥0} (hv : v ≠ 0) :
    ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ nonlinearAwgnOutputMeasure v),
      Tendsto (fun N : ℕ ↦ mcErrorProbEst
        (discriminatorPosterior (nonlinearAwgnOptimalDiscriminator v)) N ys) atTop
        (𝓝 (posteriorDecodingErrorProb (nonlinearAwgnOutputMeasure v)
          (nonlinearAwgnPosterior v) nonlinearCSIMaxLDecoder)) :=
  (fin4_mc_ae nonlinearCSIMaxLDecoder (fun _ : Fin 4 ↦ by norm_num) (by simp) hv
    (isLogMAPDecoder_nonlinearCSIMaxLDecoder hv)).2
/-- Joint non-vacuity and end-to-end summary for Section 6.2 for every `v ≠ 0`. -/
theorem nonlinearAwgn_joint_summary {v : ℝ≥0} (hv : v ≠ 0) :
    let μ := nonlinearAwgnOutputMeasure v; let post := nonlinearAwgnPosterior v
    let D := nonlinearAwgnOptimalDiscriminator v
    IsProbabilityMeasure μ ∧ supervisedVectorValue (PMF.uniformFintype (Fin 4)) μ
        (fun i ↦ volume.withDensity fun y ↦ ENNReal.ofReal (nonlinearAwgnChannelPDF v i y))
        (fun _ _ ↦ (1 / 2 : ℝ)) <
      supervisedVectorValue (PMF.uniformFintype (Fin 4)) μ
        (fun i ↦ volume.withDensity fun y ↦ ENNReal.ofReal (nonlinearAwgnChannelPDF v i y)) D ∧
      IsSupervisedMINDDecoder D nonlinearCSIMaxLDecoder ∧
      IsLogMAPDecoder post id nonlinearCSIMaxLDecoder ∧
      posteriorDecodingErrorProb μ post nonlinearCSIMaxLDecoder <
        posteriorDecodingErrorProb μ post nonlinearNoCSIMaxLDecoder ∧
      (∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ μ), Tendsto (fun N : ℕ ↦
        mcCondEntropyEst (discriminatorPosterior D) N ys) atTop
        (𝓝 (conditionalEntropyBits μ post))) ∧
      (∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ μ), Tendsto (fun N : ℕ ↦
        mcErrorProbEst (discriminatorPosterior D) N ys) atTop
        (𝓝 (posteriorDecodingErrorProb μ post nonlinearCSIMaxLDecoder))) :=
  ⟨isProbabilityMeasure_nonlinearAwgnOutputMeasure hv,
    fin4_half_lt_opt (nonlinearAmpMap ∘ fourPAMSymbol) (fun _ : Fin 4 ↦ by norm_num) (by simp)
      (funext fun i ↦ by simp [PMF.uniformFintype_apply]) hv,
    isSupervisedMINDDecoder_nonlinearCSIMaxLDecoder hv,
    isLogMAPDecoder_nonlinearCSIMaxLDecoder hv, nonlinearAwgn_csi_errorProb_lt_noCSI hv,
    nonlinearAwgn_tendsto_mcCondEntropyEst_ae hv, nonlinearAwgn_tendsto_mcErrorProbEst_ae hv⟩
end NonlinearChannel

end Papers.arxiv_2205_07061
