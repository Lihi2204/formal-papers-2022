module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Harpreet
   S. Dhillon, Leandros Tassiulas, "Fundamentals of Clustered Molecular Nanonetworks",
   arXiv:2208.14213 (v2), https://arxiv.org/abs/2208.14213. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertWBranches
public import Papers.arxiv_2208_14213.ErrorProbability

/-!
# Lemma 3: ON/OFF Keying Threshold, Error Probability, and End-to-End Non-Vacuity

Formalizes Section V (Lemma 3, Eqs. (30)–(33)) and Appendix E of Azimi-Abarghouyi, Dhillon, and
Tassiulas (`arXiv:2208.14213v2`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), together with joint Table 1 and Lemma 3 3D TCP non-vacuity witnesses.

## Formalization notes

See `Papers/arxiv_2208_14213/README.md` (`## Formalization Notes`): when `1 ≤ E_I + λ₀ T`,
`onOffKeyingThresholdBound` equals `0` (`onOffKeyingThresholdBound_eq_zero_of_one_le`) and
`th₁ ≥ 2` for every `ξ > 0`; `onOffKeying_threshold_eq_one_iff` and
`onOffKeying_detectorThresholds_eq_one_iff` capture the unconditional equivalence.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2208_14213

private lemma totalInterferenceRV_meas_and_nn_tcp {M : ℕ} (const : ModulationConstellation M)
    {σ : ℝ} (lamP : ℝ) {r₀ D : ℝ} (μ : ℝ) {T : ℝ}
    (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (L : ℕ) :
    AEStronglyMeasurable (totalInterferenceRV const r₀ D μ T L)
        (totalInterferenceMeasure const (tcpOriginDistancePdf σ)
          (tcpConditionalDistancePdf σ) lamP r₀ L) ∧
      0 ≤ᵐ[totalInterferenceMeasure const (tcpOriginDistancePdf σ)
          (tcpConditionalDistancePdf σ) lamP r₀ L]
        totalInterferenceRV const r₀ D μ T L := by
  have := isFiniteMeasure_conditionalDistanceMeasure_of_pos
    (integral_Ioi_tcpOriginDistancePdf_pos hσ hr₀.le)
  exact ⟨(integrable_totalInterferenceRV_tcp const hσ hr₀ hD hT lamP L).aestronglyMeasurable,
    ae_nonneg_totalInterferenceRV const (tcpOriginDistancePdf σ)
      (tcpConditionalDistancePdf σ) lamP hr₀ hD hT L⟩

private lemma singleCluster_E_I_and_laplace {M : ℕ} (const : ModulationConstellation M)
    (σ r₀ D μ T : ℝ) :
    expectedTotalInterference const (tcpOriginDistancePdf σ) (tcpConditionalDistancePdf σ)
      0 r₀ D μ T 1 = 0 ∧
      ∀ s : ℝ, totalInterferenceLaplace const (tcpOriginDistancePdf σ)
        (tcpConditionalDistancePdf σ) 0 r₀ D μ T 1 s = 1 :=
  ⟨by simp [expectedTotalInterference_def, expectedIntraClusterInterference_def,
      expectedInterClusterInterference_zero_intensity],
   fun _ ↦ by simp [totalInterferenceLaplace_def, intraClusterInterferenceLaplace_def,
      interClusterInterferenceLaplace_zero_intensity]⟩

private lemma pLL_div_two_lt_log_one_add {pLL : ℝ} (hpLL_pos : 0 < pLL) (hpLL_lt : pLL < 1) :
    pLL / 2 < Real.log (1 + pLL) := by
  set u : ℝ := pLL / 2
  have hexp_le : Real.exp u ≤ (1 - u)⁻¹ := by
    rw [le_inv_comm₀ (Real.exp_pos u) (by dsimp [u]; linarith), ← Real.exp_neg]
    linarith [Real.add_one_le_exp (-u)]
  have hinv_lt : (1 - u)⁻¹ < 1 + 2 * u := by
    rw [inv_lt_iff_one_lt_mul₀ (by dsimp [u]; linarith)]
    have hsq : (1 - u) * (1 + 2 * u) = 1 + u * (1 - 2 * u) := by ring
    nlinarith [show 0 < u from half_pos hpLL_pos, show u < 1 / 2 by dsimp [u]; linarith]
  rw [← Real.log_exp u]
  exact Real.log_lt_log (Real.exp_pos u) ((hexp_le.trans_lt hinv_lt).trans_eq (by dsimp [u]; ring))

/-! ### 3. Lemma 3: ON/OFF keying threshold and error probability (Eqs. (30)–(33), Appendix E) -/

/-- Upper threshold bound `ξ₀ = -(𝔼{ℐ_L} + λ₀ T) / p_{LL} - (1 / p_{LL}) W_{-1}(-(𝔼{ℐ_L} + λ₀ T)
exp(-(𝔼{ℐ_L} + λ₀ T)))` from Lemma 3 (, Eq. (30)). -/
def onOffKeyingThresholdBound (pLL E_I lam0 T : ℝ) : ℝ :=
  -((E_I + lam0 * T) / pLL) -
    (1 / pLL) * Real.lambertWNeg (-(E_I + lam0 * T) * Real.exp (-(E_I + lam0 * T)))

/-- Unfolding lemma for `onOffKeyingThresholdBound`. -/
theorem onOffKeyingThresholdBound_def (pLL E_I lam0 T : ℝ) :
    onOffKeyingThresholdBound pLL E_I lam0 T = -((E_I + lam0 * T) / pLL) -
      (1 / pLL) * Real.lambertWNeg (-(E_I + lam0 * T) * Real.exp (-(E_I + lam0 * T))) := by rfl

/-- When `1 ≤ E_I + λ₀ T`, `onOffKeyingThresholdBound pLL E_I lam0 T = 0`. -/
theorem onOffKeyingThresholdBound_eq_zero_of_one_le (pLL : ℝ) {E_I lam0 T : ℝ}
    (hb_ge : 1 ≤ E_I + lam0 * T) :
    onOffKeyingThresholdBound pLL E_I lam0 T = 0 := by
  rw [onOffKeyingThresholdBound_def, Real.lambertWNeg_mul_exp_self (by linarith)]; ring

/-- When `1 ≤ E_I + λ₀ T`, `th₁ ≥ 2` for every `ξ > 0` (`pLL * ξ ≥ ln((pLL * ξ + b) / b)`). -/
theorem onOffKeying_threshold_ge_two_of_one_le {pLL E_I lam0 T ξ : ℝ}
    (hpLL : 0 < pLL) (hb_ge : 1 ≤ E_I + lam0 * T) (hξ : 0 < ξ) :
    1 ≤ (pLL * ξ) / Real.log ((pLL * ξ + (E_I + lam0 * T)) / (E_I + lam0 * T)) := by
  set b : ℝ := E_I + lam0 * T
  have hb_pos : 0 < b := by linarith
  have haξ : 0 < pLL * ξ := mul_pos hpLL hξ
  have hlog_pos : 0 < Real.log ((pLL * ξ + b) / b) :=
    Real.log_pos ((one_lt_div hb_pos).2 (by linarith))
  rw [le_div_iff₀ hlog_pos, one_mul, ← Real.exp_le_exp, Real.exp_log (by positivity),
    div_le_iff₀ hb_pos]
  nlinarith [Real.add_one_le_exp (pLL * ξ)]

private lemma onOffKeying_sub_one_iff {pLL b ξ : ℝ}
    (hpLL : 0 < pLL) (hb_pos : 0 < b) (hb_lt : b < 1) (hξ : 0 < ξ) :
    let q := (pLL * ξ) / Real.log ((pLL * ξ + b) / b)
    let ξ₀ := -(b / pLL) - (1 / pLL) * Real.lambertWNeg (-b * Real.exp (-b))
    (q < 1 ↔ ξ < ξ₀) ∧ (q ≤ 1 ↔ ξ ≤ ξ₀) := by
  intro q ξ₀
  set c : ℝ := -b * Real.exp (-b); set w : ℝ := -(pLL * ξ + b)
  have haξ : 0 < pLL * ξ := mul_pos hpLL hξ
  have hlog_pos : 0 < Real.log ((pLL * ξ + b) / b) :=
    Real.log_pos ((one_lt_div hb_pos).2 (by linarith))
  have hc_lt_zero : c < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.2 hb_pos) (Real.exp_pos _)
  have hc_gt_branch : -Real.exp (-1) < c := by
    have hmono : StrictMonoOn (fun u : ℝ ↦ u * Real.exp (-u)) (Iic 1) :=
      strictMonoOn_of_deriv_pos (convex_Iic 1) (by fun_prop) fun t ht ↦ by
        rw [interior_Iic] at ht
        have hexp_neg : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
          simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg
        have hd : HasDerivAt (fun u : ℝ ↦ u * Real.exp (-u)) ((1 - t) * Real.exp (-t)) t := by
          convert (hasDerivAt_id' t).mul hexp_neg using 1; ring
        rw [hd.deriv]; exact mul_pos (by linarith [mem_Iio.1 ht]) (Real.exp_pos _)
    have hlt := hmono hb_lt.le le_rfl hb_lt; dsimp [c]; linarith
  have hW_lt := Real.lambertWNeg_lt_neg_one hc_gt_branch hc_lt_zero
  have hW_eq := Real.lambertWNeg_mul_exp hc_gt_branch.le hc_lt_zero
  have hmul_exp : Real.exp w = Real.exp (-(pLL * ξ)) * Real.exp (-b) := by
    dsimp [w]; rw [← Real.exp_add]; congr 1; ring
  have hpe : 0 < Real.exp (pLL * ξ) := Real.exp_pos _
  have hbe : 0 < Real.exp (-b) := Real.exp_pos _
  have hderiv (t : ℝ) : HasDerivAt (fun u : ℝ ↦ u * Real.exp u) ((t + 1) * Real.exp t) t := by
    convert (hasDerivAt_id' t).mul (Real.hasDerivAt_exp t) using 1; ring
  have hstrict : StrictAntiOn (fun u : ℝ ↦ u * Real.exp u) (Iic (-1)) :=
    strictAntiOn_of_deriv_neg (convex_Iic (-1)) (by fun_prop) fun t ht ↦ by
      rw [interior_Iic] at ht; rw [(hderiv t).deriv]
      exact mul_neg_of_neg_of_pos (by linarith [mem_Iio.1 ht]) (Real.exp_pos _)
  have hw_lt_iff : w * Real.exp w < c ↔ Real.lambertWNeg c < w := by
    refine ⟨fun hw_lt ↦ by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hw_lt; linarith
      · have := hstrict (hle.trans hW_lt.le) hW_lt.le hlt; linarith,
      fun hw_gt ↦ by
      by_cases hw_le1 : w ≤ -1
      · rw [← hW_eq]; exact hstrict hW_lt.le hw_le1 hw_gt
      · push Not at hw_le1
        have hmono : StrictMonoOn (fun u : ℝ ↦ u * Real.exp u) (Icc (-1) 0) :=
          strictMonoOn_of_deriv_pos (convex_Icc (-1) 0) (by fun_prop) fun t ht ↦ by
            rw [interior_Icc] at ht; rw [(hderiv t).deriv]
            exact mul_pos (by linarith [ht.1]) (Real.exp_pos _)
        exact hmono ⟨hw_le1.le, by dsimp [w]; linarith⟩ ⟨by linarith, by linarith⟩
          (by dsimp [w]; linarith)⟩
  have hw_le_iff : w * Real.exp w ≤ c ↔ Real.lambertWNeg c ≤ w := by
    refine ⟨fun hw_le ↦ by
      by_contra hlt; push Not at hlt
      have := hstrict (hlt.le.trans hW_lt.le) hW_lt.le hlt; linarith,
      fun hw_ge ↦ by rcases eq_or_lt_of_le hw_ge with heq | hlt
                     · rw [← heq, hW_eq]
                     · exact (hw_lt_iff.2 hlt).le⟩
  have hmul : pLL * ξ₀ = -b - Real.lambertWNeg c := by dsimp [ξ₀, c]; field_simp [hpLL.ne']
  have hξ_lt : Real.lambertWNeg c < w ↔ ξ < ξ₀ := by
    rw [show (ξ < ξ₀) ↔ pLL * ξ < pLL * ξ₀ from (mul_lt_mul_iff_right₀ hpLL).symm, hmul]
    dsimp [w]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hξ_le : Real.lambertWNeg c ≤ w ↔ ξ ≤ ξ₀ := by
    rw [show (ξ ≤ ξ₀) ↔ pLL * ξ ≤ pLL * ξ₀ from (mul_le_mul_iff_right₀ hpLL).symm, hmul]
    dsimp [w]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hq_lt : q < 1 ↔ w * Real.exp w < c := by
    dsimp [q, c, w]
    rw [div_lt_one hlog_pos, ← Real.exp_lt_exp, Real.exp_log (by positivity), lt_div_iff₀ hb_pos,
      hmul_exp, show (Real.exp (pLL * ξ) * b < pLL * ξ + b) ↔
        b < (pLL * ξ + b) * Real.exp (-(pLL * ξ)) by
        rw [Real.exp_neg, lt_mul_inv_iff₀ hpe, mul_comm b],
      ← mul_lt_mul_iff_left₀ hbe]
    constructor <;> intro h <;> linarith
  have hq_le : q ≤ 1 ↔ w * Real.exp w ≤ c := by
    dsimp [q, c, w]
    rw [div_le_one hlog_pos, ← Real.exp_le_exp, Real.exp_log (by positivity), le_div_iff₀ hb_pos,
      hmul_exp, show (Real.exp (pLL * ξ) * b ≤ pLL * ξ + b) ↔
        b ≤ (pLL * ξ + b) * Real.exp (-(pLL * ξ)) by
        rw [Real.exp_neg, le_mul_inv_iff₀ hpe, mul_comm b],
      ← mul_le_mul_iff_left₀ hbe]
    constructor <;> intro h <;> linarith
  exact ⟨hq_lt.trans (hw_lt_iff.trans hξ_lt), hq_le.trans (hw_le_iff.trans hξ_le)⟩

/-- **Lemma 3 & Appendix E, Eq. (30)**: in binary ON/OFF keying `{0, ξ}` with
`pLL > 0`, `E_I + λ₀ T > 0`, and `ξ > 0`, `(pLL ξ) / ln((pLL ξ + b) / b) < 1` iff
`ξ < onOffKeyingThresholdBound pLL E_I lam0 T` (without needing `E_I + λ₀ T < 1`). -/
theorem onOffKeying_threshold_eq_one_iff {pLL E_I lam0 T ξ : ℝ}
    (hpLL : 0 < pLL) (hb_pos : 0 < E_I + lam0 * T) (hξ : 0 < ξ) :
    (pLL * ξ) / Real.log ((pLL * ξ + (E_I + lam0 * T)) / (E_I + lam0 * T)) < 1 ↔
      ξ < onOffKeyingThresholdBound pLL E_I lam0 T := by
  by_cases hb_lt : E_I + lam0 * T < 1
  · rw [onOffKeyingThresholdBound_def]; exact (onOffKeying_sub_one_iff hpLL hb_pos hb_lt hξ).1
  · have hb_ge : 1 ≤ E_I + lam0 * T := le_of_not_gt hb_lt
    exact iff_of_false (not_lt.2 (onOffKeying_threshold_ge_two_of_one_le hpLL hb_ge hξ))
      (by rw [onOffKeyingThresholdBound_eq_zero_of_one_le pLL hb_ge]; exact not_lt.2 hξ.le)

/-- **Lemma 3 threshold characterization on `detectorThresholds`**:
`detectorThresholds (onOffConstellation hξ) pLL E_I lam0 T 0 = 1 ↔
  ξ ≤ onOffKeyingThresholdBound pLL E_I lam0 T`. -/
theorem onOffKeying_detectorThresholds_eq_one_iff {pLL E_I lam0 T ξ : ℝ}
    (hpLL : 0 < pLL) (hb_pos : 0 < E_I + lam0 * T) (hξ : 0 < ξ) :
    detectorThresholds (onOffConstellation hξ) pLL E_I lam0 T 0 = 1 ↔
      ξ ≤ onOffKeyingThresholdBound pLL E_I lam0 T := by
  set b : ℝ := E_I + lam0 * T
  set q : ℝ := (pLL * ξ) / Real.log ((pLL * ξ + b) / b)
  have hq_pos : 0 < q := hb_pos.trans (by
    simpa [q, b] using (lt_div_log_lt hb_pos (by linarith [mul_pos hpLL hξ] : b < pLL * ξ + b)).1)
  have hth_eq : detectorThresholds (onOffConstellation hξ) pLL E_I lam0 T 0 = Nat.ceil q := by
    rw [detectorThresholds_def, approxMlThreshold_def]
    rw [show (⟨(0 : Fin (2 - 1)).1, by omega⟩ : Fin 2) = 0 from rfl,
      show (⟨(0 : Fin (2 - 1)).1 + 1, by omega⟩ : Fin 2) = 1 from rfl,
      onOffConstellation_levels_zero, onOffConstellation_levels_one]
    dsimp [q, b]; congr 1; congr 1
    · ring
    · congr 1; congr 1 <;> ring
  rw [hth_eq, Nat.ceil_eq_iff (by norm_num : 1 ≠ 0)]
  have hle_iff : q ≤ 1 ↔ ξ ≤ onOffKeyingThresholdBound pLL E_I lam0 T := by
    by_cases hb_lt : b < 1
    · rw [onOffKeyingThresholdBound_def]; exact (onOffKeying_sub_one_iff hpLL hb_pos hb_lt hξ).2
    · have hb_ge : 1 ≤ b := le_of_not_gt hb_lt
      have haξ : 0 < pLL * ξ := mul_pos hpLL hξ
      have hlog_pos : 0 < Real.log ((pLL * ξ + b) / b) :=
        Real.log_pos ((one_lt_div hb_pos).2 (by linarith))
      have hq_gt : 1 < q := by
        dsimp [q]
        rw [lt_div_iff₀ hlog_pos, one_mul, ← Real.exp_lt_exp, Real.exp_log (by positivity),
          div_lt_iff₀ hb_pos]
        nlinarith [Real.add_one_lt_exp haξ.ne']
      exact iff_of_false (not_le.2 hq_gt)
        (by rw [onOffKeyingThresholdBound_eq_zero_of_one_le pLL hb_ge]; exact not_le.2 hξ)
  exact ⟨fun h ↦ hle_iff.1 (by simpa using h.2), fun h ↦ ⟨by simpa using hq_pos,
    by simpa using hle_iff.2 h⟩⟩

/-- Strict sufficient condition `ξ < onOffKeyingThresholdBound pLL E_I lam0 T` implying
`detectorThresholds (onOffConstellation hξ) pLL E_I lam0 T 0 = 1`. -/
theorem onOffKeying_detectorThresholds_eq_one_of_lt {pLL E_I lam0 T ξ : ℝ}
    (hpLL : 0 < pLL) (hb_pos : 0 < E_I + lam0 * T) (hξ : 0 < ξ)
    (hbound : ξ < onOffKeyingThresholdBound pLL E_I lam0 T) :
    detectorThresholds (onOffConstellation hξ) pLL E_I lam0 T 0 = 1 :=
  (onOffKeying_detectorThresholds_eq_one_iff hpLL hb_pos hξ).2 hbound.le

/-- **Lemma 3, Eqs. (31)–(33)**: closed-form ON/OFF keying error probabilities when `th 0 = 1`. -/
theorem onOffKeying_error_probs {ξ pLL lam0 T : ℝ} (hξ : 0 < ξ)
    (th : Fin 1 → ℕ) (hth : th 0 = 1) (laplaceI : ℝ → ℝ) :
    conditionalErrorProbFromLaplace (onOffConstellation hξ) pLL lam0 T th laplaceI 0 =
        1 - Real.exp (-lam0 * T) * laplaceI 1 ∧
      conditionalErrorProbFromLaplace (onOffConstellation hξ) pLL lam0 T th laplaceI 1 =
        Real.exp (-(pLL * ξ + lam0 * T)) * laplaceI 1 ∧
      averageErrorProb (onOffConstellation hξ) pLL lam0 T th laplaceI =
        (1 / 2) * (1 - Real.exp (-lam0 * T) * laplaceI 1) +
          (1 / 2) * (Real.exp (-(pLL * ξ + lam0 * T)) * laplaceI 1) := by
  have h0 : conditionalErrorProbFromLaplace (onOffConstellation hξ) pLL lam0 T th laplaceI 0 =
      1 - Real.exp (-lam0 * T) * laplaceI 1 := by simp [conditionalErrorProbFromLaplace_def, hth]
  have h1 : conditionalErrorProbFromLaplace (onOffConstellation hξ) pLL lam0 T th laplaceI 1 =
      Real.exp (-(pLL * ξ + lam0 * T)) * laplaceI 1 := by
        simp [conditionalErrorProbFromLaplace_def, hth]
  refine ⟨h0, h1, ?_⟩; rw [averageErrorProb_def, Fin.sum_univ_two, h0, h1]; ring

/-- **Lemma 3, Eqs. (30)–(33) for arbitrary non-negative RV `I ≥ 0`**: proves `th 0 = 1` and
Eqs. (31)–(33) on `conditionalErrorProbFromLaplace`/`averageErrorProb` and integrated
probabilities. -/
theorem onOffKeying_error_probs_of_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Ω → ℝ} {pLL E_I lam0 T ξ : ℝ} (hpLL : 0 < pLL) (hb_pos : 0 < E_I + lam0 * T)
    (hξ : 0 < ξ) (hbound : ξ < onOffKeyingThresholdBound pLL E_I lam0 T)
    (hlam0T : 0 ≤ lam0 * T) (hI_meas : AEStronglyMeasurable I P) (hI_nn : 0 ≤ᵐ[P] I) :
    let th := detectorThresholds (onOffConstellation hξ) pLL E_I lam0 T
    let laplaceI : ℝ → ℝ := fun s ↦ ∫ ω, Real.exp (-s * I ω) ∂P
    th 0 = 1 ∧
      conditionalErrorProbFromLaplace (onOffConstellation hξ) pLL lam0 T th laplaceI 0 =
        1 - Real.exp (-lam0 * T) * laplaceI 1 ∧
      conditionalErrorProbFromLaplace (onOffConstellation hξ) pLL lam0 T th laplaceI 1 =
        Real.exp (-(pLL * ξ + lam0 * T)) * laplaceI 1 ∧
      averageErrorProb (onOffConstellation hξ) pLL lam0 T th laplaceI =
        (1 / 2) * (1 - Real.exp (-lam0 * T) * laplaceI 1) +
          (1 / 2) * (Real.exp (-(pLL * ξ + lam0 * T)) * laplaceI 1) ∧
      (∫ ω, (receivedMoleculeLaw (Real.toNNReal
            (pLL * (onOffConstellation hξ).levels 0 + I ω + lam0 * T))).real
          {y : ℕ | thresholdDetector (onOffConstellation hξ) th y ≠
            (onOffConstellation hξ).levels 0} ∂P) = 1 - Real.exp (-lam0 * T) * laplaceI 1 ∧
      (∫ ω, (receivedMoleculeLaw (Real.toNNReal
            (pLL * (onOffConstellation hξ).levels 1 + I ω + lam0 * T))).real
          {y : ℕ | thresholdDetector (onOffConstellation hξ) th y ≠
            (onOffConstellation hξ).levels 1} ∂P) =
        Real.exp (-(pLL * ξ + lam0 * T)) * laplaceI 1 ∧
      (1 / (2 : ℝ)) * ∑ j : Fin 2, ∫ ω, (receivedMoleculeLaw (Real.toNNReal
            (pLL * (onOffConstellation hξ).levels j + I ω + lam0 * T))).real
          {y : ℕ | thresholdDetector (onOffConstellation hξ) th y ≠
            (onOffConstellation hξ).levels j} ∂P =
        (1 / 2) * (1 - Real.exp (-lam0 * T) * laplaceI 1) +
          (1 / 2) * (Real.exp (-(pLL * ξ + lam0 * T)) * laplaceI 1) := by
  intro th laplaceI
  have hth1 : th 0 = 1 := onOffKeying_detectorThresholds_eq_one_of_lt hpLL hb_pos hξ hbound
  have hth_mono : Monotone th := fun a b _ ↦ by fin_cases a; fin_cases b; rfl
  obtain ⟨hc0, hc1, havg⟩ := onOffKeying_error_probs (pLL := pLL) (lam0 := lam0) (T := T) hξ th hth1
    laplaceI
  exact ⟨hth1, hc0, hc1, havg,
    (integral_detectorErrorProb_eq_conditionalErrorProbFromLaplace
      (onOffConstellation hξ) hth_mono hpLL.le hlam0T hI_meas hI_nn 0).trans hc0,
    (integral_detectorErrorProb_eq_conditionalErrorProbFromLaplace
      (onOffConstellation hξ) hth_mono hpLL.le hlam0T hI_meas hI_nn 1).trans hc1,
    (average_detectorErrorProb_eq_averageErrorProb
      (onOffConstellation hξ) hth_mono hpLL.le hlam0T hI_meas hI_nn).trans havg⟩

/-- **Unconditional 3D TCP Lemma 3 (Eqs. (30)–(33))**: instantiates `E_I` with
`expectedTotalInterference` and connects integrated 3D TCP error probabilities to
`totalInterferenceLaplace ... 1`. -/
theorem onOffKeying_error_probs_tcp {σ lamP r₀ D μ T pLL lam0 ξ : ℝ}
    (hσ : 0 < σ) (hlamP : 0 ≤ lamP) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T)
    (hpLL : 0 < pLL) (hlam0T : 0 ≤ lam0 * T) (L : ℕ) (hξ : 0 < ξ)
    (hb_pos : 0 < expectedTotalInterference (onOffConstellation hξ) (tcpOriginDistancePdf σ)
      (tcpConditionalDistancePdf σ) lamP r₀ D μ T L + lam0 * T)
    (hbound : ξ < onOffKeyingThresholdBound pLL
      (expectedTotalInterference (onOffConstellation hξ) (tcpOriginDistancePdf σ)
        (tcpConditionalDistancePdf σ) lamP r₀ D μ T L) lam0 T) :
    let const := onOffConstellation hξ
    let E_I := expectedTotalInterference const (tcpOriginDistancePdf σ)
      (tcpConditionalDistancePdf σ) lamP r₀ D μ T L
    let th := detectorThresholds const pLL E_I lam0 T
    let laplaceI := totalInterferenceLaplace const (tcpOriginDistancePdf σ)
      (tcpConditionalDistancePdf σ) lamP r₀ D μ T L
    th 0 = 1 ∧
      conditionalErrorProbFromLaplace const pLL lam0 T th laplaceI 0 =
        1 - Real.exp (-lam0 * T) * laplaceI 1 ∧
      conditionalErrorProbFromLaplace const pLL lam0 T th laplaceI 1 =
        Real.exp (-(pLL * ξ + lam0 * T)) * laplaceI 1 ∧
      averageErrorProb const pLL lam0 T th laplaceI =
        (1 / 2) * (1 - Real.exp (-lam0 * T) * laplaceI 1) +
          (1 / 2) * (Real.exp (-(pLL * ξ + lam0 * T)) * laplaceI 1) ∧
      (∫ ω, (receivedMoleculeLaw (Real.toNNReal
            (pLL * const.levels 0 + totalInterferenceRV const r₀ D μ T L ω + lam0 * T))).real
          {y : ℕ | thresholdDetector const th y ≠ const.levels 0}
          ∂totalInterferenceMeasure const (tcpOriginDistancePdf σ)
            (tcpConditionalDistancePdf σ) lamP r₀ L) = 1 - Real.exp (-lam0 * T) * laplaceI 1 ∧
      (∫ ω, (receivedMoleculeLaw (Real.toNNReal
            (pLL * const.levels 1 + totalInterferenceRV const r₀ D μ T L ω + lam0 * T))).real
          {y : ℕ | thresholdDetector const th y ≠ const.levels 1}
          ∂totalInterferenceMeasure const (tcpOriginDistancePdf σ)
            (tcpConditionalDistancePdf σ) lamP r₀ L) =
        Real.exp (-(pLL * ξ + lam0 * T)) * laplaceI 1 ∧
      (1 / (2 : ℝ)) * ∑ j : Fin 2, ∫ ω, (receivedMoleculeLaw (Real.toNNReal
            (pLL * const.levels j + totalInterferenceRV const r₀ D μ T L ω + lam0 * T))).real
          {y : ℕ | thresholdDetector const th y ≠ const.levels j}
          ∂totalInterferenceMeasure const (tcpOriginDistancePdf σ)
            (tcpConditionalDistancePdf σ) lamP r₀ L =
        (1 / 2) * (1 - Real.exp (-lam0 * T) * laplaceI 1) +
          (1 / 2) * (Real.exp (-(pLL * ξ + lam0 * T)) * laplaceI 1) := by
  intro const E_I th laplaceI
  have := isProbabilityMeasure_totalInterferenceMeasure_tcp const hσ hr₀ lamP L
  obtain ⟨hmeas, hnn⟩ := totalInterferenceRV_meas_and_nn_tcp const lamP μ hσ hr₀ hD hT L
  obtain ⟨hth1, _, _, _, hi0, hi1, hiavg⟩ := onOffKeying_error_probs_of_lt
    (P := totalInterferenceMeasure const (tcpOriginDistancePdf σ)
      (tcpConditionalDistancePdf σ) lamP r₀ L)
    hpLL hb_pos hξ hbound hlam0T hmeas hnn
  have hlap1 : (∫ ω, Real.exp (-1 * totalInterferenceRV const r₀ D μ T L ω)
      ∂totalInterferenceMeasure const (tcpOriginDistancePdf σ)
        (tcpConditionalDistancePdf σ) lamP r₀ L) = laplaceI 1 :=
    laplace_totalInterferenceRV_tcp const hσ hlamP hr₀ hD hT L zero_le_one
  obtain ⟨hc0, hc1, havg⟩ := onOffKeying_error_probs (pLL := pLL) (lam0 := lam0) (T := T) hξ th hth1
    laplaceI
  dsimp only at hi0 hi1 hiavg; rw [hlap1] at hi0 hi1 hiavg
  exact ⟨hth1, hc0, hc1, havg, hi0, hi1, hiavg⟩

/-! ### 4. End-to-end Table 1 and Lemma 3 non-vacuity witnesses -/

/-- Joint end-to-end consistency witness on Table 1 (`r₀ = 5`, `D = 40`, `μ = 0.1`, `T = 0.5`,
`L = 5`, `M = 2`, `x = {0, 60}`, `‖y₀‖ = 10`, `λ_p = 2e-6`, `λ₀ = 0.1`) using the actual 3D TCP
channel gain `pLL` and expected interference `E_I`. -/
theorem table1_detector_nonvacuous :
    let pLL := slotObservationProb 5 40 0.1 0.5 5 5 10
    let E_I := expectedTotalInterference table1Constellation
      (tcpOriginDistancePdf 20) (tcpConditionalDistancePdf 20) 2e-6 5 40 0.1 0.5 5
    0 < pLL ∧ 0 < E_I ∧ constellationMeanLevel table1Constellation = 30 ∧
      1 ≤ detectorThresholds table1Constellation pLL E_I 0.1 0.5 0 ∧
      ∀ (y : ℕ) (j : Fin 2),
        approxPoissonLikelihood (pLL * table1Constellation.levels j + E_I + 0.1 * 0.5) y ≤
          approxPoissonLikelihood
            (pLL * table1Constellation.levels
              (thresholdDetectorIndex table1Constellation.two_le
                (detectorThresholds table1Constellation pLL E_I 0.1 0.5) y) +
              E_I + 0.1 * 0.5) y := by
  intro pLL E_I
  have hpLL : 0 < pLL :=
    slotObservationProb_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hEI : 0 < E_I := table1_interference_nonvacuous.2.2.1
  have hbg : 0 < E_I + 0.1 * 0.5 := by linarith
  have hmean : constellationMeanLevel table1Constellation = 30 := by
    simp [constellationMeanLevel_def, Fin.sum_univ_two]; norm_num
  have hth_pos : 1 ≤ detectorThresholds table1Constellation pLL E_I 0.1 0.5 0 := by
    rw [detectorThresholds_def, approxMlThreshold_def, Nat.one_le_iff_ne_zero, ne_eq,
      Nat.ceil_eq_zero, not_le]
    have hα₁ : 0 < pLL * table1Constellation.levels 0 + E_I + 0.1 * 0.5 := by simp; linarith
    have hlt : pLL * table1Constellation.levels 0 + E_I + 0.1 * 0.5 <
        pLL * table1Constellation.levels 1 + E_I + 0.1 * 0.5 := by simp; nlinarith
    exact lt_trans hα₁ (lt_div_log_lt hα₁ hlt).1
  exact ⟨hpLL, hEI, hmean, hth_pos,
    fun y j ↦ approxMlDetector_optimality table1Constellation hpLL hbg y j⟩

/-- End-to-end 3D TCP non-vacuity witness for Lemma 3 (`r₀ = 5`, `D = 40`, `μ = 0.1`, `σ = 20`,
`T = 0.5`, `L = 1`, `λ_p = 0`, `λ₀ = 1`, `y₀ = (10, 0, 0)`, `ξ = 1 / 2`). -/
theorem lemma3_onOffKeying_nonvacuous :
    let hξ : (0 : ℝ) < 1 / 2 := by norm_num
    let const := onOffConstellation hξ
    let y₀ := point3OfCoords 10 0 0
    let pLL := slotObservationProb 5 40 0.1 0.5 1 1 ‖y₀‖
    let E_I := expectedTotalInterference const (tcpOriginDistancePdf 20)
      (tcpConditionalDistancePdf 20) 0 5 40 0.1 0.5 1
    let th := detectorThresholds const pLL E_I 1 0.5
    let laplaceI := totalInterferenceLaplace const (tcpOriginDistancePdf 20)
      (tcpConditionalDistancePdf 20) 0 5 40 0.1 0.5 1
    0 < E_I + 1 * 0.5 ∧ E_I + 1 * 0.5 < 1 ∧
      (1 / 2 : ℝ) < onOffKeyingThresholdBound pLL E_I 1 0.5 ∧ th 0 = 1 ∧
      (∫ ω, (receivedMoleculeLaw (Real.toNNReal
            (pLL * const.levels 0 + totalInterferenceRV const 5 40 0.1 0.5 1 ω + 1 * 0.5))).real
          {y : ℕ | thresholdDetector const th y ≠ const.levels 0}
          ∂totalInterferenceMeasure const (tcpOriginDistancePdf 20)
            (tcpConditionalDistancePdf 20) 0 5 1) = 1 - Real.exp (-1 * 0.5) * laplaceI 1 ∧
      (∫ ω, (receivedMoleculeLaw (Real.toNNReal
            (pLL * const.levels 1 + totalInterferenceRV const 5 40 0.1 0.5 1 ω + 1 * 0.5))).real
          {y : ℕ | thresholdDetector const th y ≠ const.levels 1}
          ∂totalInterferenceMeasure const (tcpOriginDistancePdf 20)
            (tcpConditionalDistancePdf 20) 0 5 1) =
        Real.exp (-(pLL * (1 / 2) + 1 * 0.5)) * laplaceI 1 ∧
      (1 / (2 : ℝ)) * ∑ j : Fin 2, ∫ ω, (receivedMoleculeLaw (Real.toNNReal
            (pLL * const.levels j + totalInterferenceRV const 5 40 0.1 0.5 1 ω + 1 * 0.5))).real
          {y : ℕ | thresholdDetector const th y ≠ const.levels j}
          ∂totalInterferenceMeasure const (tcpOriginDistancePdf 20)
            (tcpConditionalDistancePdf 20) 0 5 1 =
        (1 / 2) * (1 - Real.exp (-1 * 0.5) * laplaceI 1) +
          (1 / 2) * (Real.exp (-(pLL * (1 / 2) + 1 * 0.5)) * laplaceI 1) := by
  intro hξ const y₀ pLL E_I th laplaceI
  have hy₀ : ‖y₀‖ = 10 := norm_point3OfCoords_fst (by norm_num)
  have hpLL_pos : 0 < pLL := by
    dsimp [pLL]; rw [hy₀]; exact slotObservationProb_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hpLL_lt : pLL < 1 := by
    dsimp [pLL]; rw [hy₀]
    exact slotObservationProb_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hEI := (singleCluster_E_I_and_laplace const 20 5 40 0.1 0.5).1
  have hEI' : E_I = 0 := hEI
  have hb_pos : 0 < E_I + 1 * 0.5 := by rw [hEI']; norm_num
  have hb_lt : E_I + 1 * 0.5 < 1 := by rw [hEI']; norm_num
  have hbound : (1 / 2 : ℝ) < onOffKeyingThresholdBound pLL E_I 1 0.5 := by
    rw [← onOffKeying_threshold_eq_one_iff hpLL_pos hb_pos hξ, hEI']
    have hlog_pos : 0 < Real.log (1 + pLL) := Real.log_pos (by linarith)
    have harg : (pLL * (1 / 2) + (0 + 1 * 0.5)) / (0 + 1 * 0.5) = 1 + pLL := by ring
    rw [harg, show (pLL * (1 / 2)) / Real.log (1 + pLL) = (pLL / 2) / Real.log (1 + pLL) by ring,
      div_lt_one hlog_pos]
    exact pLL_div_two_lt_log_one_add hpLL_pos hpLL_lt
  obtain ⟨hth1, _, _, _, hi0, hi1, hiavg⟩ := onOffKeying_error_probs_tcp (by norm_num) le_rfl
    (by norm_num) (by norm_num) (by norm_num) hpLL_pos (by norm_num) 1 hξ hb_pos hbound
  exact ⟨hb_pos, hb_lt, hbound, hth1, hi0, hi1, hiavg⟩

end Papers.arxiv_2208_14213
