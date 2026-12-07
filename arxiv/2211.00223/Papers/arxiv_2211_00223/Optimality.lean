module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Quickest Change Detection with Leave-one-out Density Estimation", arXiv:2211.00223 (v2),
   https://arxiv.org/abs/2211.00223. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2211_00223.DelayBound

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Moments.SubGaussian

/-!
# First-Order Asymptotic Optimality (Theorem III.3) and Gaussian Mean-Shift Benchmark

This module formalizes the main optimality theorem (Theorem III.3, `main.tex:675–685`) and the
Section IV Gaussian mean-shift benchmark of
Yuchen Liang and Venugopal V. Veeravalli,
*"Quickest Change Detection with Leave-one-out Density Estimation"* (`arXiv:2211.00223v2`),
together with a complete intended-domain joint non-vacuity witness on `ℕ → ℝ`:

1. **First-Order Asymptotic Optimality — Theorem III.3**:
   - `eventually_one_le_and_mul_le_two_of_isValidWindowSchedule`: proves that any window schedule
     satisfying Eq. (18) (`main.tex:338`) automatically satisfies `1 ≤ m α`,
     `0 ≤ looThreshold α (m α)`, and `α * m α ≤ 2` for all sufficiently small `α > 0`.
   - `theorem_opt` (`main.tex:675–685`): combines `looCusumStoppingTime_mem_falseAlarmClass`
     (repaired Lemma III.1), `lemma_delay_looThreshold` (unconditional Lemma III.2), and
     `lai_inf_waddENNReal_lower_bound` (Lai 1998 Theorem 1) with zero callback hypotheses to prove:
     - eventually `τ̂(b_α) ∈ falseAlarmClass (obsFiltration X hX) P_inf α` and `FAR ≤ α`,
     - `wadd P ℱ (τ̂(b_α)) / (|log α| / D(p₁ ‖ p₀)) → 1`,
     - `(⨅ τ ∈ C_α, waddENNReal P ℱ τ).toReal / (|log α| / D(p₁ ‖ p₀)) → 1`, and
     - `wadd P ℱ (τ̂(b_α)) / (⨅ τ ∈ C_α, waddENNReal P ℱ τ).toReal → 1`.
2. **Section IV Gaussian Mean-Shift Benchmark**:
   - `isDensityWithRespectTo_gaussianPDFReal`, `gaussianMeanShiftLLR_eq`,
     `densityKL_gaussianPDFReal_unit`, `densityKL_gaussianMeanShift`
     (`D(𝒩(1/2, 1) ‖ 𝒩(0, 1)) = 1/8`),
     `wlGlrWindowStat`, `wlGlrWindowStat_ge`, `wlGlrWindowStat_attained_of_pos`,
     `fig1Bandwidth`, `fig1Bandwidth_pos_and_eq_of_le`, `gaussianWindowSchedule`, and
     `isValidWindowSchedule_gaussianWindowSchedule`.
3. **Joint Intended-Domain Non-Vacuity Witness** (`exists_theorem_opt_joint_witness`):
   - Constructs the canonical infinite-product Gaussian mean-shift model on `ℕ → ℝ`
     (`p₀ = 𝒩(0, 1)`, `p₁ = 𝒩(1/2, 1)`, `m_α = gaussianWindowSchedule α`) with a genuinely
     data-dependent window leave-one-out estimator `pHat` and variance exponent `β₂ = 3 / 2`
     (`1 < β₂ < 2`), and proves **every** hypothesis of `theorem_opt` simultaneously, including
     `SatisfiesLaiUpper` and `SatisfiesLaiLower` via sub-Gaussian concentration.

## Main declarations

- `Papers.arxiv_2211_00223.eventually_one_le_and_mul_le_two_of_isValidWindowSchedule`
- `Papers.arxiv_2211_00223.theorem_opt`
- `Papers.arxiv_2211_00223.isDensityWithRespectTo_gaussianPDFReal`
- `Papers.arxiv_2211_00223.gaussianMeanShiftLLR_eq`
- `Papers.arxiv_2211_00223.densityKL_gaussianPDFReal_unit`
- `Papers.arxiv_2211_00223.densityKL_gaussianMeanShift`
- `Papers.arxiv_2211_00223.wlGlrWindowStat`
- `Papers.arxiv_2211_00223.wlGlrWindowStat_ge`
- `Papers.arxiv_2211_00223.wlGlrWindowStat_attained_of_pos`
- `Papers.arxiv_2211_00223.fig1Bandwidth`
- `Papers.arxiv_2211_00223.gaussianWindowSchedule`
- `Papers.arxiv_2211_00223.isValidWindowSchedule_gaussianWindowSchedule`
- `Papers.arxiv_2211_00223.exists_theorem_opt_joint_witness`

## Source correspondence

- Theorem III.3 (`main.tex:675–685`):
  `eventually_one_le_and_mul_le_two_of_isValidWindowSchedule`, `theorem_opt`,
  `exists_theorem_opt_joint_witness`.
- Section IV and Fig. 1 (`main.tex:812–830`):
  `isDensityWithRespectTo_gaussianPDFReal`, `gaussianMeanShiftLLR_eq`,
  `densityKL_gaussianPDFReal_unit`, `densityKL_gaussianMeanShift`, `wlGlrWindowStat`,
  `wlGlrWindowStat_ge`, `wlGlrWindowStat_attained_of_pos`, `fig1Bandwidth`,
  `gaussianWindowSchedule`, `isValidWindowSchedule_gaussianWindowSchedule`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2211_00223

/-! ### First-Order Asymptotic Optimality — Theorem III.3 -/

section TheoremOptimality

variable {Ω α : Type*}

/-- Any window schedule `m : ℝ → ℕ` satisfying Eq. (18) (`main.tex:338`,
`IsValidWindowSchedule m f I`) automatically satisfies `1 ≤ m α`, `0 ≤ looThreshold α (m α)`, and
`α * m α ≤ 2` for all sufficiently small `α > 0`. -/
theorem eventually_one_le_and_mul_le_two_of_isValidWindowSchedule {m : ℝ → ℕ} {f I : ℝ}
    (hm : IsValidWindowSchedule m f I) :
    ∀ᶠ α in 𝓝[>] (0 : ℝ),
      1 ≤ m α ∧ 0 ≤ looThreshold α (m α) ∧ α * (m α : ℝ) ≤ 2 := by
  rw [isValidWindowSchedule_def] at hm
  rcases hm with ⟨hf, hI, ⟨c, hc_gt, hc_ev⟩, hlog_lim⟩
  have hc_pos : 0 < c := (mul_pos (zero_lt_one.trans hf) (inv_pos.mpr hI)).trans hc_gt
  have hlog_atTop : Tendsto (fun α : ℝ ↦ |Real.log α|) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hlog_ev : ∀ᶠ α in 𝓝[>] (0 : ℝ), c⁻¹ ≤ |Real.log α| :=
    hlog_atTop.eventually (eventually_ge_atTop c⁻¹)
  have hratio_ev :
      ∀ᶠ α in 𝓝[>] (0 : ℝ), Real.log (m α : ℝ) / |Real.log α| < 1 / 2 :=
    hlog_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hc_ev, hlog_ev, hratio_ev,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α hα_c hα_log hα_rat hα_Ioo
  have hα_pos : 0 < α := hα_Ioo.1
  have hα_lt_one : α < 1 := hα_Ioo.2.trans (by norm_num)
  have hlog_neg : Real.log α < 0 := Real.log_neg hα_pos hα_lt_one
  have habs_pos : 0 < |Real.log α| := abs_pos.mpr hlog_neg.ne
  have hm_ge_one_real : (1 : ℝ) ≤ (m α : ℝ) := by
    calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc_pos.ne').symm
      _ ≤ c * |Real.log α| := mul_le_mul_of_nonneg_left hα_log hc_pos.le
      _ ≤ (m α : ℝ) := (le_div_iff₀ habs_pos).mp hα_c
  have hm_ge_one : 1 ≤ m α := by exact_mod_cast hm_ge_one_real
  have hthresh_nn : 0 ≤ looThreshold α (m α) := by
    rw [looThreshold_def]
    have h8m : (1 : ℝ) ≤ 8 * (m α : ℝ) := by linarith
    exact add_nonneg (abs_nonneg _) (Real.log_nonneg h8m)
  have hαm_le : α * (m α : ℝ) ≤ 2 := by
    have hm_pos : 0 < (m α : ℝ) := zero_lt_one.trans_le hm_ge_one_real
    have hlog_m_lt : Real.log (m α : ℝ) < |Real.log α| / 2 := by
      have := (div_lt_iff₀ habs_pos).mp hα_rat
      linarith
    have habs_eq : |Real.log α| = -Real.log α := abs_of_neg hlog_neg
    have hlog_prod : Real.log (α * (m α : ℝ)) < 0 := by
      rw [Real.log_mul hα_pos.ne' hm_pos.ne']
      linarith
    have hprod_lt_one : α * (m α : ℝ) < 1 := by
      have hexp := Real.exp_lt_exp.mpr hlog_prod
      rwa [Real.exp_log (mul_pos hα_pos hm_pos), Real.exp_zero] at hexp
    linarith
  exact ⟨hm_ge_one, hthresh_nn, hαm_le⟩

/-- **Theorem III.3 (`main.tex:675–685` of `arXiv:2211.00223v2`) — First-Order
Asymptotic Optimality of the Leave-One-Out CuSum Test**:
Under the paper's pre- and post-change density model (`p₀, p₁` densities w.r.t. `μ` satisfying
support containment `0 < p₁ x → 0 < p₀ x` and `I = D(p₁ ‖ p₀) > 0`), a window leave-one-out
density estimator `pHat` (`IsWindowLOOEstimator X pHat`) positive on `densitySupport p₀`
satisfying the repaired window e-variable bound of Lemma III.1 (`hprod`), the KL-loss and total
variance decay rates Eq. (1) (`main.tex:139`) and Eq. (2) (`main.tex:151`)
(`C₁ > 0, β₁ > 0, C₂ > 0, β₂ < 2`) eventually as `n_b → ∞` (`main.tex:138`),
a valid window schedule `m` (Eq. (18), `main.tex:338`), and Lai's
tail conditions Eq. (12) (`main.tex:300`) and Eq. (13) (`main.tex:305`), the LOO-CuSum rule
`τ̂(b_α)` with `b_α = looThreshold α (m α) = |log α| + log(8 * m_α)` satisfies as `α → 0^+`:
- (a) `τ̂(b_α) ∈ falseAlarmClass (obsFiltration X hX) P_inf α` and
      `falseAlarmRate P_inf (τ̂(b_α)) ≤ α` eventually,
- (b) `wadd P (obsFiltration X hX) (τ̂(b_α)) / (|log α| / D(p₁ ‖ p₀)) → 1`,
- (c) `(⨅ τ ∈ falseAlarmClass (obsFiltration X hX) P_inf α, waddENNReal P ℱ τ).toReal /
      (|log α| / D(p₁ ‖ p₀)) → 1`, and
- (d) `wadd P (obsFiltration X hX) (τ̂(b_α)) /
      (⨅ τ ∈ falseAlarmClass (obsFiltration X hX) P_inf α, waddENNReal P ℱ τ).toReal → 1`. -/
theorem theorem_opt {m0 : MeasurableSpace Ω} [MeasurableSpace α]
    {P_inf : Measure Ω} [IsProbabilityMeasure P_inf]
    {P : ℕ → Measure Ω} [∀ ν, IsProbabilityMeasure (P ν)] {μ : Measure α}
    {p₀ p₁ : α → ℝ} (hp₀ : IsDensityWithRespectTo μ p₀) (hp₁ : IsDensityWithRespectTo μ p₁)
    (hsupp : ∀ x, 0 < p₁ x → 0 < p₀ x)
    {X : ℕ → Ω → α} (hX : ∀ i, Measurable (X i))
    (hind_inf : iIndepFun X P_inf) (hind_P : ∀ ν, 1 ≤ ν → iIndepFun X (P ν))
    (hinf_law : ∀ i, 1 ≤ i → P_inf.map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₀ x))
    (hpre_law : ∀ ν, 1 ≤ ν → ∀ i, 1 ≤ i → i < ν →
      (P ν).map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₀ x))
    (hpost_law : ∀ ν, 1 ≤ ν → ∀ i, ν ≤ i →
      (P ν).map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₁ x))
    {pHat : ℕ → ℕ → ℕ → Ω → α → ℝ} (hwin : IsWindowLOOEstimator X pHat)
    (hpHat_pos : ∀ n k i ω x, 1 ≤ k → k ≤ i → i ≤ n → 0 < p₀ x → 0 < pHat n k i ω x)
    (hprod : ∀ k n, 1 ≤ k → k + 1 ≤ n →
      ∫⁻ ω, (∏ i ∈ Finset.Icc k n,
        ENNReal.ofReal (pHat n k i ω (X i ω) / p₀ (X i ω))) ∂P_inf ≤ 1)
    {C₁ β₁ C₂ β₂ : ℝ} (hβ₁ : 0 < β₁) (hC₂ : 0 < C₂) (hβ₂ : β₂ < 2)
    (hlog_memLp : ∀ᶠ n_b in atTop, ∀ i ∈ Finset.Icc 1 n_b,
      MemLp (fun ω ↦ Real.log (p₁ (X i ω) / pHat n_b 1 i ω (X i ω))) 2 (P 1))
    (hm1 : ∀ᶠ n_b in atTop, SatisfiesKLLossRate (P 1) μ p₁ pHat C₁ β₁ n_b 1)
    (hm2 : ∀ᶠ n_b in atTop, SatisfiesTotalVarianceRate (P 1) X p₁ pHat C₂ β₂ n_b 1)
    {m : ℝ → ℕ} {f : ℝ} (hm : IsValidWindowSchedule m f (densityKL μ p₁ p₀))
    (hlai_upper : SatisfiesLaiUpper P (trueLLR p₀ p₁ X) (densityKL μ p₁ p₀))
    (hlai_lower : SatisfiesLaiLower P (trueLLR p₀ p₁ X) (densityKL μ p₁ p₀)) :
    (∀ᶠ α_fa in 𝓝[>] (0 : ℝ),
      looCusumStoppingTime p₀ pHat X (m α_fa) (looThreshold α_fa (m α_fa)) ∈
        falseAlarmClass (obsFiltration X hX) P_inf α_fa ∧
      falseAlarmRate P_inf
        (looCusumStoppingTime p₀ pHat X (m α_fa) (looThreshold α_fa (m α_fa))) ≤ α_fa) ∧
    Tendsto
      (fun α_fa : ℝ ↦
        wadd P (obsFiltration X hX)
          (looCusumStoppingTime p₀ pHat X (m α_fa) (looThreshold α_fa (m α_fa))) /
          (|Real.log α_fa| / densityKL μ p₁ p₀))
      (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
    Tendsto
      (fun α_fa : ℝ ↦
        (⨅ τ ∈ falseAlarmClass (obsFiltration X hX) P_inf α_fa,
          waddENNReal P (obsFiltration X hX) τ).toReal /
          (|Real.log α_fa| / densityKL μ p₁ p₀))
      (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
    Tendsto
      (fun α_fa : ℝ ↦
        wadd P (obsFiltration X hX)
          (looCusumStoppingTime p₀ pHat X (m α_fa) (looThreshold α_fa (m α_fa))) /
          (⨅ τ ∈ falseAlarmClass (obsFiltration X hX) P_inf α_fa,
            waddENNReal P (obsFiltration X hX) τ).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let I := densityKL μ p₁ p₀
  have hI : 0 < I := (isValidWindowSchedule_def _ _ _ ▸ hm).2.1
  have hm_ev := eventually_one_le_and_mul_le_two_of_isValidWindowSchedule hm
  have hfa_ev :
      ∀ᶠ α_fa in 𝓝[>] (0 : ℝ),
        looCusumStoppingTime p₀ pHat X (m α_fa) (looThreshold α_fa (m α_fa)) ∈
          falseAlarmClass (obsFiltration X hX) P_inf α_fa ∧
        falseAlarmRate P_inf
          (looCusumStoppingTime p₀ pHat X (m α_fa) (looThreshold α_fa (m α_fa))) ≤ α_fa := by
    filter_upwards [hm_ev, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α_fa hm_α hIoo
    exact looCusumStoppingTime_mem_falseAlarmClass hp₀ hX hinf_law hwin hpHat_pos
      hIoo.1 (hIoo.2.trans (by norm_num)).le hm_α.1
      (fun k n hk hkn _ ↦ hprod k n hk hkn)
  rcases lemma_delay_looThreshold hp₀.measurable hp₁.measurable hp₁.nonneg hsupp hX hind_P
    hpost_law hwin
    (fun n k i ω x hk hki hin hp1 ↦ hpHat_pos n k i ω x hk hki hin (hsupp x hp1))
    hβ₁ hC₂ hβ₂ hlog_memLp hm1 hm2 hm hlai_lower with
    ⟨r, hr_lim, hr_ev⟩
  have hlai_inf := lai_inf_waddENNReal_lower_bound hp₀ hp₁ hsupp hX
    hind_inf hind_P hinf_law hpre_law hpost_law hI hlai_upper
  have hlim_inf :
      Tendsto
        (fun α_fa : ℝ ↦
          (⨅ τ ∈ falseAlarmClass (obsFiltration X hX) P_inf α_fa,
            waddENNReal P (obsFiltration X hX) τ).toReal /
            (|Real.log α_fa| / I))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hr_small : ∀ᶠ α_fa in 𝓝[>] (0 : ℝ), r α_fa < ε / 2 :=
      hr_lim.eventually (Iio_mem_nhds (half_pos hε))
    filter_upwards [hfa_ev, hr_ev, hr_small, hlai_inf (ε / 2) (half_pos hε),
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α_fa hfa_α hr_α hr_lt hlai_α hIoo
    have habs_pos : 0 < |Real.log α_fa| :=
      abs_pos.mpr (Real.log_neg hIoo.1 (hIoo.2.trans (by norm_num))).ne
    have hopt_pos : 0 < |Real.log α_fa| / I := div_pos habs_pos hI
    let τ_hat := looCusumStoppingTime p₀ pHat X (m α_fa) (looThreshold α_fa (m α_fa))
    have hτ_ne_top : waddENNReal P (obsFiltration X hX) τ_hat ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hr_α.1
    have hinf_le_τ :
        (⨅ τ ∈ falseAlarmClass (obsFiltration X hX) P_inf α_fa,
          waddENNReal P (obsFiltration X hX) τ) ≤ waddENNReal P (obsFiltration X hX) τ_hat :=
      biInf_le (fun τ ↦ waddENNReal P (obsFiltration X hX) τ) hfa_α.1
    have hinf_ne_top :
        (⨅ τ ∈ falseAlarmClass (obsFiltration X hX) P_inf α_fa,
          waddENNReal P (obsFiltration X hX) τ) ≠ ⊤ :=
      ne_top_of_le_ne_top hτ_ne_top hinf_le_τ
    have hinf_ge :
        (1 - ε / 2) * (|Real.log α_fa| / I) ≤
          (⨅ τ ∈ falseAlarmClass (obsFiltration X hX) P_inf α_fa,
            waddENNReal P (obsFiltration X hX) τ).toReal := by
      rcases le_or_gt 0 ((1 - ε / 2) * (|Real.log α_fa| / I)) with hnn | hneg
      · have h1 := ENNReal.toReal_mono hinf_ne_top hlai_α
        rwa [ENNReal.toReal_ofReal hnn] at h1
      · exact hneg.le.trans ENNReal.toReal_nonneg
    have hinf_le :
        (⨅ τ ∈ falseAlarmClass (obsFiltration X hX) P_inf α_fa,
          waddENNReal P (obsFiltration X hX) τ).toReal ≤
          (|Real.log α_fa| / I) * (1 + r α_fa) :=
      (ENNReal.toReal_mono hτ_ne_top hinf_le_τ).trans (by rw [← wadd_def]; exact hr_α.2)
    have hlow : 1 - ε / 2 ≤
        (⨅ τ ∈ falseAlarmClass (obsFiltration X hX) P_inf α_fa,
          waddENNReal P (obsFiltration X hX) τ).toReal / (|Real.log α_fa| / I) :=
      (le_div_iff₀ hopt_pos).mpr hinf_ge
    have hhigh :
        (⨅ τ ∈ falseAlarmClass (obsFiltration X hX) P_inf α_fa,
          waddENNReal P (obsFiltration X hX) τ).toReal / (|Real.log α_fa| / I) ≤ 1 + r α_fa :=
      (div_le_iff₀ hopt_pos).mpr (by linarith)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hlim_wadd :
      Tendsto
        (fun α_fa : ℝ ↦
          wadd P (obsFiltration X hX)
            (looCusumStoppingTime p₀ pHat X (m α_fa) (looThreshold α_fa (m α_fa))) /
            (|Real.log α_fa| / I))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hhigh_lim : Tendsto (fun α_fa : ℝ ↦ 1 + r α_fa) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using tendsto_const_nhds (x := (1 : ℝ)).add hr_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_inf hhigh_lim ?_ ?_
    · filter_upwards [hfa_ev, hr_ev,
        Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α_fa hfa_α hr_α hIoo
      have habs_pos : 0 < |Real.log α_fa| :=
        abs_pos.mpr (Real.log_neg hIoo.1 (hIoo.2.trans (by norm_num))).ne
      have hopt_pos : 0 < |Real.log α_fa| / I := div_pos habs_pos hI
      let τ_hat := looCusumStoppingTime p₀ pHat X (m α_fa) (looThreshold α_fa (m α_fa))
      have hτ_ne_top : waddENNReal P (obsFiltration X hX) τ_hat ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hr_α.1
      have hinf_le_τ :
          (⨅ τ ∈ falseAlarmClass (obsFiltration X hX) P_inf α_fa,
            waddENNReal P (obsFiltration X hX) τ).toReal ≤ wadd P (obsFiltration X hX) τ_hat := by
        rw [wadd_def]
        exact ENNReal.toReal_mono hτ_ne_top
          (biInf_le (fun τ ↦ waddENNReal P (obsFiltration X hX) τ) hfa_α.1)
      exact div_le_div_of_nonneg_right hinf_le_τ hopt_pos.le
    · filter_upwards [hr_ev, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α_fa hr_α hIoo
      have habs_pos : 0 < |Real.log α_fa| :=
        abs_pos.mpr (Real.log_neg hIoo.1 (hIoo.2.trans (by norm_num))).ne
      have hopt_pos : 0 < |Real.log α_fa| / I := div_pos habs_pos hI
      exact (div_le_iff₀ hopt_pos).mpr (by linarith [hr_α.2])
  have hlim_ratio :
      Tendsto
        (fun α_fa : ℝ ↦
          wadd P (obsFiltration X hX)
            (looCusumStoppingTime p₀ pHat X (m α_fa) (looThreshold α_fa (m α_fa))) /
            (⨅ τ ∈ falseAlarmClass (obsFiltration X hX) P_inf α_fa,
              waddENNReal P (obsFiltration X hX) τ).toReal)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hquot :
        Tendsto
          (fun α_fa : ℝ ↦
            (wadd P (obsFiltration X hX)
              (looCusumStoppingTime p₀ pHat X (m α_fa) (looThreshold α_fa (m α_fa))) /
              (|Real.log α_fa| / I)) /
            ((⨅ τ ∈ falseAlarmClass (obsFiltration X hX) P_inf α_fa,
              waddENNReal P (obsFiltration X hX) τ).toReal /
              (|Real.log α_fa| / I)))
          (𝓝[>] (0 : ℝ)) (𝓝 (1 / 1)) :=
      Filter.Tendsto.div hlim_wadd hlim_inf one_ne_zero
    rw [div_one] at hquot
    refine hquot.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α_fa hIoo
    have habs_pos : 0 < |Real.log α_fa| :=
      abs_pos.mpr (Real.log_neg hIoo.1 (hIoo.2.trans (by norm_num))).ne
    have hopt_ne : (|Real.log α_fa| / I) ≠ 0 := (div_pos habs_pos hI).ne'
    exact div_div_div_cancel_right₀ hopt_ne _ _
  exact ⟨hfa_ev, hlim_wadd, hlim_inf, hlim_ratio⟩

end TheoremOptimality

/-! ### Section IV: Numerical Benchmark — Gaussian Mean-Shift Model and WL-GLR-CuSum -/

section GaussianMeanShiftBenchmark

/-- Every non-degenerate Gaussian density `gaussianPDFReal μ v` (`v ≠ 0`) is a valid probability
density with respect to Lebesgue measure `volume` (`IsDensityWithRespectTo volume`). -/
theorem isDensityWithRespectTo_gaussianPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsDensityWithRespectTo (volume : Measure ℝ) (gaussianPDFReal μ v) := by
  rw [isDensityWithRespectTo_def]
  exact ⟨measurable_gaussianPDFReal μ v, gaussianPDFReal_nonneg μ v,
    integral_gaussianPDFReal_eq_one μ hv⟩

/-- **Pointwise log-likelihood ratio of unit-variance Gaussian mean shift**
(Section IV, `main.tex:815–819` of `arXiv:2211.00223v2`):
for pre-change density `p₀ = gaussianPDFReal 0 1` (`𝒩(0, 1)`) and post-change density
`p_θ = gaussianPDFReal θ 1` (`𝒩(θ, 1)`),
`log(p_θ(x) / p₀(x)) = θ * x - θ ^ 2 / 2`. -/
theorem gaussianMeanShiftLLR_eq (θ x : ℝ) :
    Real.log (gaussianPDFReal θ 1 x / gaussianPDFReal 0 1 x) = θ * x - θ ^ 2 / 2 := by
  have hc_pos : 0 < (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ := by positivity
  rw [gaussianPDFReal_def, gaussianPDFReal_def,
    mul_div_mul_left _ _ hc_pos.ne', ← Real.exp_sub, Real.log_exp]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  ring

/-- **Exact Kullback–Leibler divergence for unit-variance Gaussian mean shift**:
`densityKL volume (gaussianPDFReal θ 1) (gaussianPDFReal 0 1) = θ ^ 2 / 2`. -/
theorem densityKL_gaussianPDFReal_unit (θ : ℝ) :
    densityKL (volume : Measure ℝ) (gaussianPDFReal θ 1) (gaussianPDFReal 0 1) = θ ^ 2 / 2 := by
  rw [densityKL_def]
  simp_rw [gaussianMeanShiftLLR_eq θ]
  have hsmul :=
    (integral_gaussianReal_eq_integral_smul (μ := θ) (v := 1)
      (f := fun x : ℝ ↦ θ * x - θ ^ 2 / 2) one_ne_zero).symm
  simp only [smul_eq_mul] at hsmul
  rw [hsmul]
  have hint_id : Integrable (fun x : ℝ ↦ x) (gaussianReal θ 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rw [integral_sub (hint_id.const_mul θ) (integrable_const _),
    integral_const_mul, integral_id_gaussianReal, integral_const, probReal_univ, smul_eq_mul]
  ring

/-- **Section IV Gaussian mean-shift KL divergence (`main.tex:815` of
`arXiv:2211.00223v2`)**: for pre-change distribution `𝒩(0, 1)` and post-change distribution
`𝒩(0.5, 1) = 𝒩(1 / 2, 1)`, `D(p₁ ‖ p₀) = 1 / 8`. -/
theorem densityKL_gaussianMeanShift :
    densityKL (volume : Measure ℝ) (gaussianPDFReal (1 / 2) 1) (gaussianPDFReal 0 1) = 1 / 8 := by
  rw [densityKL_gaussianPDFReal_unit (1 / 2)]
  norm_num

/-- The closed-form Window-Limited Generalized Likelihood Ratio (WL-GLR) window statistic
`sup_{θ > 0} ∑_{i=k}^n log(p_θ(X_i) / p₀(X_i)) = (max 0 S_{k,n})^2 / (2 * N)` for the Gaussian
mean-shift family `{𝒩(θ, 1)}_{θ > 0}` with window sum `S = ∑_{i=k}^n X_i` and window sample size
`N = n - k + 1` (`main.tex:316` and Section IV item 2, `main.tex:818` of `arXiv:2211.00223v2`). -/
def wlGlrWindowStat (S : ℝ) (N : ℕ) : ℝ :=
  (max 0 S) ^ 2 / (2 * (N : ℝ))

/-- Unfolding lemma for `wlGlrWindowStat`. -/
lemma wlGlrWindowStat_def (S : ℝ) (N : ℕ) :
    wlGlrWindowStat S N = (max 0 S) ^ 2 / (2 * (N : ℝ)) := by rfl

/-- **Exact maximization of the Gaussian WL-GLR window log-likelihood ratio over `{θ > 0}`**
(`main.tex:316` & `818` of `arXiv:2211.00223v2`): for any window sample size `N ≥ 1`, window sum
`S`, and post-change mean parameter `θ > 0`,
`θ * S - N * θ^2 / 2 ≤ wlGlrWindowStat S N`. -/
theorem wlGlrWindowStat_ge {S θ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hθ : 0 < θ) :
    θ * S - (N : ℝ) * θ ^ 2 / 2 ≤ wlGlrWindowStat S N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [wlGlrWindowStat_def]
  rcases le_or_gt S 0 with hS | hS
  · rw [max_eq_left hS, show (0 : ℝ) ^ 2 / (2 * (N : ℝ)) = 0 by ring]
    have h1 : θ * S ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ.le hS
    have h2 : 0 ≤ (N : ℝ) * θ ^ 2 / 2 := by positivity
    linarith
  · rw [max_eq_right hS.le, le_div_iff₀ (by positivity)]
    have hsq : 0 ≤ ((N : ℝ) * θ - S) ^ 2 := sq_nonneg _
    nlinarith

/-- When the window sum `S > 0` and `N ≥ 1`, `wlGlrWindowStat S N` is attained at the constrained
maximum-likelihood estimate `θ̂ = S / N > 0`. -/
theorem wlGlrWindowStat_attained_of_pos {S : ℝ} {N : ℕ} (hN : 1 ≤ N) (hS : 0 < S) :
    0 < S / (N : ℝ) ∧
      (S / (N : ℝ)) * S - (N : ℝ) * (S / (N : ℝ)) ^ 2 / 2 = wlGlrWindowStat S N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨div_pos hS hN_pos, ?_⟩
  rw [wlGlrWindowStat_def, max_eq_right hS.le]
  field_simp [hN_pos.ne']
  ring

/-- The kernel bandwidth schedule `h(m, n) = (min(n, m) - 1)^{-1/5}` from Figure 1
(Fig. 1, `main.tex:827` of `arXiv:2211.00223v2`). -/
def fig1Bandwidth (m n : ℕ) : ℝ :=
  (((min n m : ℕ) : ℝ) - 1) ^ (-(1 : ℝ) / 5)

/-- Unfolding lemma for `fig1Bandwidth`. -/
lemma fig1Bandwidth_def (m n : ℕ) :
    fig1Bandwidth m n = (((min n m : ℕ) : ℝ) - 1) ^ (-(1 : ℝ) / 5) := by rfl

/-- Whenever `2 ≤ n` and `2 ≤ m`, the Figure 1 bandwidth `fig1Bandwidth m n` is strictly positive,
and for `m ≤ n` it equals `(m - 1)^{-1/5}`. -/
theorem fig1Bandwidth_pos_and_eq_of_le {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    0 < fig1Bandwidth m n ∧ fig1Bandwidth m n = ((m : ℝ) - 1) ^ (-(1 : ℝ) / 5) := by
  have hmin : min n m = m := Nat.min_eq_right hmn
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  rw [fig1Bandwidth_def, hmin]
  exact ⟨Real.rpow_pos_of_pos hm1_pos _, rfl⟩

/-- Concrete valid window schedule `m_α = max 1 ⌈16 * |log α|⌉₊` for the Section IV Gaussian
mean-shift model with `I = D(𝒩(1/2, 1) ‖ 𝒩(0, 1)) = 1 / 8` and `f = 3 / 2 > 1`
(`f * I⁻¹ = 12 < 16`). -/
def gaussianWindowSchedule (α : ℝ) : ℕ :=
  max 1 ⌈16 * |Real.log α|⌉₊

/-- Unfolding lemma for `gaussianWindowSchedule`. -/
lemma gaussianWindowSchedule_def (α : ℝ) :
    gaussianWindowSchedule α = max 1 ⌈16 * |Real.log α|⌉₊ := by rfl

private lemma tendsto_log_div_self_atTop :
    Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
  have hhigh : Tendsto (fun u : ℝ ↦ 2 / Real.sqrt u) atTop (𝓝 0) := by
    have hrpow_atTop : Tendsto (fun u : ℝ ↦ u ^ ((1 : ℝ) / 2)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    simpa only [Real.sqrt_eq_rpow] using tendsto_const_nhds.div_atTop hrpow_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhigh ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    exact div_nonneg (Real.log_nonneg hu) (zero_lt_one.trans_le hu).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu_pos : 0 < u := zero_lt_one.trans_le hu
    have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have hlog_le : Real.log u ≤ 2 * Real.sqrt u := by
      have h1 : Real.log u = 2 * Real.log (Real.sqrt u) := by
        conv_lhs => rw [← Real.sq_sqrt hu_pos.le, Real.log_pow, Nat.cast_ofNat]
      have h2 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 :=
        Real.log_le_sub_one_of_pos hsqrt_pos
      linarith
    calc Real.log u / u ≤ (2 * Real.sqrt u) / u :=
          div_le_div_of_nonneg_right hlog_le hu_pos.le
      _ = 2 / Real.sqrt u := by
          rw [div_eq_div_iff hu_pos.ne' hsqrt_pos.ne']
          calc 2 * Real.sqrt u * Real.sqrt u = 2 * (Real.sqrt u ^ 2) := by ring
            _ = 2 * u := by rw [Real.sq_sqrt hu_pos.le]

/-- **Joint intended-domain window-schedule verification**: `gaussianWindowSchedule` satisfies
`IsValidWindowSchedule` for `f = 3 / 2`
and `I = densityKL volume (gaussianPDFReal (1 / 2) 1) (gaussianPDFReal 0 1) = 1 / 8`. -/
theorem isValidWindowSchedule_gaussianWindowSchedule :
    IsValidWindowSchedule gaussianWindowSchedule (3 / 2)
      (densityKL (volume : Measure ℝ) (gaussianPDFReal (1 / 2) 1) (gaussianPDFReal 0 1)) := by
  rw [densityKL_gaussianMeanShift, isValidWindowSchedule_def]
  refine ⟨by norm_num, by norm_num, ⟨16, by norm_num, ?_⟩, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α hIoo
    have habs_pos : 0 < |Real.log α| :=
      abs_pos.mpr (Real.log_neg hIoo.1 (hIoo.2.trans (by norm_num))).ne
    rw [le_div_iff₀ habs_pos, gaussianWindowSchedule_def]
    calc 16 * |Real.log α| ≤ (⌈16 * |Real.log α|⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ ((max 1 ⌈16 * |Real.log α|⌉₊ : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_max_right 1 ⌈16 * |Real.log α|⌉₊
  · have hlog_atTop : Tendsto (fun α : ℝ ↦ |Real.log α|) (𝓝[>] (0 : ℝ)) atTop :=
      tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have hupper :
        Tendsto (fun α : ℝ ↦ Real.log 17 / |Real.log α| + Real.log |Real.log α| / |Real.log α|)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using
        (tendsto_const_nhds.div_atTop hlog_atTop).add
          (tendsto_log_div_self_atTop.comp hlog_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α hIoo
      have habs_pos : 0 < |Real.log α| :=
        abs_pos.mpr (Real.log_neg hIoo.1 (hIoo.2.trans (by norm_num))).ne
      have hm_ge_one : (1 : ℝ) ≤ (gaussianWindowSchedule α : ℝ) := by
        rw [gaussianWindowSchedule_def]
        exact_mod_cast Nat.le_max_left 1 ⌈16 * |Real.log α|⌉₊
      exact div_nonneg (Real.log_nonneg hm_ge_one) habs_pos.le
    · filter_upwards [hlog_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with α hα_ge
      have habs_pos : 0 < |Real.log α| := zero_lt_one.trans_le hα_ge
      have hceil_pos : 0 < 16 * |Real.log α| := by positivity
      have hm_le : (gaussianWindowSchedule α : ℝ) ≤ 17 * |Real.log α| := by
        rw [gaussianWindowSchedule_def, Nat.cast_max, Nat.cast_one]
        refine max_le (by linarith) ?_
        have hlt := (Nat.ceil_lt_add_one hceil_pos.le).le
        linarith
      have hm_pos : 0 < (gaussianWindowSchedule α : ℝ) := by
        rw [gaussianWindowSchedule_def]
        have : 1 ≤ max 1 ⌈16 * |Real.log α|⌉₊ := Nat.le_max_left 1 _
        exact_mod_cast this
      have hlog_le :
          Real.log (gaussianWindowSchedule α : ℝ) ≤ Real.log 17 + Real.log |Real.log α| := by
        calc Real.log (gaussianWindowSchedule α : ℝ)
            ≤ Real.log (17 * |Real.log α|) := Real.log_le_log hm_pos hm_le
          _ = Real.log 17 + Real.log |Real.log α| :=
              Real.log_mul (by norm_num) habs_pos.ne'
      calc Real.log (gaussianWindowSchedule α : ℝ) / |Real.log α|
          ≤ (Real.log 17 + Real.log |Real.log α|) / |Real.log α| :=
            div_le_div_of_nonneg_right hlog_le habs_pos.le
        _ = Real.log 17 / |Real.log α| + Real.log |Real.log α| / |Real.log α| :=
            add_div _ _ _

end GaussianMeanShiftBenchmark

/-! ### Joint Intended-Domain Non-Vacuity Witness for `theorem_opt` -/

section JointNonVacuityWitness

private lemma tendsto_nat_mul_exp_neg_const' {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
  have hdom : Tendsto (fun n : ℕ ↦ 4 / (c ^ 2 * (n : ℝ))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ c ^ 2 * (n : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (sq_pos_of_pos hc) tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
  · exact Eventually.of_forall fun n ↦ by positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hcn_nn : 0 ≤ c * (n : ℝ) := by positivity
    have hexp_ge : (c * (n : ℝ)) ^ 2 / 2 ≤ Real.exp (c * (n : ℝ)) := by
      have hsum := Real.sum_le_exp_of_nonneg hcn_nn 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      nlinarith
    have hinv : Real.exp (-c * (n : ℝ)) ≤ 2 / (c * (n : ℝ)) ^ 2 := by
      rw [show -c * (n : ℝ) = -(c * (n : ℝ)) by ring, Real.exp_neg,
        show 2 / (c * (n : ℝ)) ^ 2 = ((c * (n : ℝ)) ^ 2 / 2)⁻¹ by ring]
      exact inv_anti₀ (by positivity) hexp_ge
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; linarith
    calc ((n + 1 : ℕ) : ℝ) * Real.exp (-c * (n : ℝ))
        ≤ (2 * (n : ℝ)) * (2 / (c * (n : ℝ)) ^ 2) :=
          mul_le_mul hn1_le hinv (Real.exp_pos _).le (by positivity)
      _ = 4 / (c ^ 2 * (n : ℝ)) := by field_simp [hc.ne', hn_pos.ne']; ring

private lemma log_gaussianPDFReal_div_gaussianPDFReal (a c x : ℝ) :
    Real.log (gaussianPDFReal a 1 x / gaussianPDFReal c 1 x) =
      (a - c) * (x - a) + (a - c) ^ 2 / 2 := by
  have hc_pos : 0 < (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ := by positivity
  rw [gaussianPDFReal_def, gaussianPDFReal_def,
    mul_div_mul_left _ _ hc_pos.ne', ← Real.exp_sub, Real.log_exp]
  simp only [NNReal.coe_one, mul_one]
  ring

private lemma densityKL_gaussianPDFReal_unit_general (a c : ℝ) :
    densityKL (volume : Measure ℝ) (gaussianPDFReal a 1) (gaussianPDFReal c 1) =
      (a - c) ^ 2 / 2 := by
  rw [densityKL_def]
  simp_rw [log_gaussianPDFReal_div_gaussianPDFReal a c]
  have hsmul :=
    (integral_gaussianReal_eq_integral_smul (μ := a) (v := 1)
      (f := fun x : ℝ ↦ (a - c) * (x - a) + (a - c) ^ 2 / 2) one_ne_zero).symm
  simp only [smul_eq_mul] at hsmul
  rw [hsmul]
  have hint_id : Integrable (fun x : ℝ ↦ x) (gaussianReal a 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hint_sub : Integrable (fun x : ℝ ↦ x - a) (gaussianReal a 1) :=
    hint_id.sub (integrable_const a)
  rw [integral_add (hint_sub.const_mul (a - c)) (integrable_const _),
    integral_const_mul, integral_sub hint_id (integrable_const a),
    integral_id_gaussianReal, integral_const, integral_const, probReal_univ,
    smul_eq_mul, smul_eq_mul]
  ring

/-- **Joint intended-domain non-vacuity witness for `theorem_opt`**:
on the canonical infinite-product probability space `(ℕ → ℝ, volume)` with unit-variance Gaussian
mean-shift densities `p₀ = 𝒩(0, 1)` and `p₁ = 𝒩(1/2, 1)` (`D(p₁ ‖ p₀) = 1 / 8`), coordinate
observations `X i ω = ω i`, a genuinely data-dependent window leave-one-out density estimator
`pHat` (`pHat n k k ω = p₁` and `pHat n k i ω = 𝒩(1/2 ± 1/(n - k), 1)` for `i ≠ k` according to
the sign of `X k ω`), KL-loss decay parameters `C₁ = 1, β₁ = 1`, total-variance parameters
`C₂ = 2, β₂ = 3 / 2` (`1 < β₂ < 2`), and window schedule `m_α = gaussianWindowSchedule α`
(`f = 3 / 2`), **every** hypothesis of `theorem_opt` holds jointly (including
`IsWindowLOOEstimator`, data-dependence, `hprod ≤ 1`, `SatisfiesKLLossRate`,
`SatisfiesTotalVarianceRate`, `IsValidWindowSchedule`, `SatisfiesLaiUpper`, and
`SatisfiesLaiLower`), and `theorem_opt` yields all four asymptotic optimality conclusions. -/
theorem exists_theorem_opt_joint_witness :
    ∃ (P_inf : Measure (ℕ → ℝ)) (P : ℕ → Measure (ℕ → ℝ))
      (X : ℕ → (ℕ → ℝ) → ℝ) (p₀ p₁ : ℝ → ℝ)
      (pHat : ℕ → ℕ → ℕ → (ℕ → ℝ) → ℝ → ℝ)
      (m : ℝ → ℕ) (f C₁ β₁ C₂ β₂ : ℝ),
      IsProbabilityMeasure P_inf ∧
      (∀ ν, IsProbabilityMeasure (P ν)) ∧
      IsDensityWithRespectTo (volume : Measure ℝ) p₀ ∧
      IsDensityWithRespectTo (volume : Measure ℝ) p₁ ∧
      (∀ x, 0 < p₀ x) ∧ (∀ x, 0 < p₁ x) ∧
      (∀ i, Measurable (X i)) ∧
      iIndepFun X P_inf ∧
      (∀ ν, 1 ≤ ν → iIndepFun X (P ν)) ∧
      (∀ i, 1 ≤ i → P_inf.map (X i) =
        (volume : Measure ℝ).withDensity fun x ↦ ENNReal.ofReal (p₀ x)) ∧
      (∀ ν, 1 ≤ ν → ∀ i, 1 ≤ i → i < ν → (P ν).map (X i) =
        (volume : Measure ℝ).withDensity fun x ↦ ENNReal.ofReal (p₀ x)) ∧
      (∀ ν, 1 ≤ ν → ∀ i, ν ≤ i → (P ν).map (X i) =
        (volume : Measure ℝ).withDensity fun x ↦ ENNReal.ofReal (p₁ x)) ∧
      IsWindowLOOEstimator X pHat ∧
      (∃ n k i ω₁ ω₂, 1 ≤ k ∧ k < n ∧ k ≤ i ∧ i ≤ n ∧
        pHat n k i ω₁ ≠ pHat n k i ω₂ ∧ pHat n k i ω₁ ≠ p₁) ∧
      (∀ n k i ω x, 1 ≤ k → k ≤ i → i ≤ n → 0 < pHat n k i ω x) ∧
      (∀ k n, 1 ≤ k → k + 1 ≤ n →
        ∫⁻ ω, (∏ i ∈ Finset.Icc k n,
          ENNReal.ofReal (pHat n k i ω (X i ω) / p₀ (X i ω))) ∂P_inf ≤ 1) ∧
      0 < C₁ ∧ 0 < β₁ ∧ 0 < C₂ ∧ 1 < β₂ ∧ β₂ < 2 ∧
      (∀ n_b, 2 ≤ n_b → ∀ i ∈ Finset.Icc 1 n_b,
        MemLp (fun ω ↦ Real.log (p₁ (X i ω) / pHat n_b 1 i ω (X i ω))) 2 (P 1)) ∧
      (∀ n_b, 2 ≤ n_b → SatisfiesKLLossRate (P 1) (volume : Measure ℝ) p₁ pHat C₁ β₁ n_b 1) ∧
      (∀ n_b, 2 ≤ n_b → SatisfiesTotalVarianceRate (P 1) X p₁ pHat C₂ β₂ n_b 1) ∧
      IsValidWindowSchedule m f (densityKL (volume : Measure ℝ) p₁ p₀) ∧
      SatisfiesLaiUpper P (trueLLR p₀ p₁ X) (densityKL (volume : Measure ℝ) p₁ p₀) ∧
      SatisfiesLaiLower P (trueLLR p₀ p₁ X) (densityKL (volume : Measure ℝ) p₁ p₀) ∧
      (∀ hX : ∀ i, Measurable (X i),
        (∀ᶠ α_fa in 𝓝[>] (0 : ℝ),
          looCusumStoppingTime p₀ pHat X (m α_fa) (looThreshold α_fa (m α_fa)) ∈
            falseAlarmClass (obsFiltration X hX) P_inf α_fa ∧
          falseAlarmRate P_inf
            (looCusumStoppingTime p₀ pHat X (m α_fa) (looThreshold α_fa (m α_fa))) ≤ α_fa) ∧
        Tendsto
          (fun α_fa : ℝ ↦
            wadd P (obsFiltration X hX)
              (looCusumStoppingTime p₀ pHat X (m α_fa) (looThreshold α_fa (m α_fa))) /
              (|Real.log α_fa| / densityKL (volume : Measure ℝ) p₁ p₀))
          (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
        Tendsto
          (fun α_fa : ℝ ↦
            (⨅ τ ∈ falseAlarmClass (obsFiltration X hX) P_inf α_fa,
              waddENNReal P (obsFiltration X hX) τ).toReal /
              (|Real.log α_fa| / densityKL (volume : Measure ℝ) p₁ p₀))
          (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
        Tendsto
          (fun α_fa : ℝ ↦
            wadd P (obsFiltration X hX)
              (looCusumStoppingTime p₀ pHat X (m α_fa) (looThreshold α_fa (m α_fa))) /
              (⨅ τ ∈ falseAlarmClass (obsFiltration X hX) P_inf α_fa,
                waddENNReal P (obsFiltration X hX) τ).toReal)
          (𝓝[>] (0 : ℝ)) (𝓝 1)) := by
  let p₀ : ℝ → ℝ := gaussianPDFReal 0 1
  let p₁ : ℝ → ℝ := gaussianPDFReal (1 / 2) 1
  let Q₀ : Measure ℝ := gaussianReal 0 1
  let Q₁ : Measure ℝ := gaussianReal (1 / 2) 1
  let P_inf : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ Q₀
  let P : ℕ → Measure (ℕ → ℝ) := fun ν ↦
    Measure.infinitePi fun i ↦ if i < ν then Q₀ else Q₁
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  let θ : ℕ → ℝ → ℝ := fun L y ↦
    if L = 0 then 1 / 2 else 1 / 2 + (if 0 ≤ y then (1 : ℝ) else -1) / (L : ℝ)
  let pHat : ℕ → ℕ → ℕ → (ℕ → ℝ) → ℝ → ℝ := fun n k i ω x ↦
    if i = k then p₁ x else gaussianPDFReal (θ (n - k) (ω k)) 1 x
  have hQ₀_eq : Q₀ = (volume : Measure ℝ).withDensity fun x ↦ ENNReal.ofReal (p₀ x) := by
    dsimp [Q₀, p₀]
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    rfl
  have hQ₁_eq : Q₁ = (volume : Measure ℝ).withDensity fun x ↦ ENNReal.ofReal (p₁ x) := by
    dsimp [Q₁, p₁]
    rw [gaussianReal_of_var_ne_zero (1 / 2) one_ne_zero]
    rfl
  have hp₀ : IsDensityWithRespectTo (volume : Measure ℝ) p₀ :=
    isDensityWithRespectTo_gaussianPDFReal 0 one_ne_zero
  have hp₁ : IsDensityWithRespectTo (volume : Measure ℝ) p₁ :=
    isDensityWithRespectTo_gaussianPDFReal (1 / 2) one_ne_zero
  have hp₀_pos : ∀ x, 0 < p₀ x := fun x ↦ gaussianPDFReal_pos 0 1 x one_ne_zero
  have hp₁_pos : ∀ x, 0 < p₁ x := fun x ↦ gaussianPDFReal_pos (1 / 2) 1 x one_ne_zero
  have hX : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hPinf_prob : IsProbabilityMeasure P_inf := inferInstance
  have hcoord_prob (ν i : ℕ) : IsProbabilityMeasure (if i < ν then Q₀ else Q₁) := by
    split_ifs <;> infer_instance
  have hP_prob : ∀ ν, IsProbabilityMeasure (P ν) := fun ν ↦ by
    have _inst := hcoord_prob ν
    exact inferInstance
  have hind_inf : iIndepFun X P_inf := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hind_P : ∀ ν, 1 ≤ ν → iIndepFun X (P ν) := fun ν _ ↦ by
    have _inst := hcoord_prob ν
    exact iIndepFun_infinitePi fun _ ↦ measurable_id
  have hinf_law : ∀ i, 1 ≤ i → P_inf.map (X i) =
      (volume : Measure ℝ).withDensity fun x ↦ ENNReal.ofReal (p₀ x) := fun i _ ↦ by
    rw [← hQ₀_eq]; exact Measure.infinitePi_map_eval (μ := fun _ ↦ Q₀) i
  have hpre_law : ∀ ν, 1 ≤ ν → ∀ i, 1 ≤ i → i < ν → (P ν).map (X i) =
      (volume : Measure ℝ).withDensity fun x ↦ ENNReal.ofReal (p₀ x) := fun ν _ i _ hi ↦ by
    have _inst := hcoord_prob ν
    rw [← hQ₀_eq]
    simpa [hi] using Measure.infinitePi_map_eval (μ := fun j ↦ if j < ν then Q₀ else Q₁) i
  have hpost_law : ∀ ν, 1 ≤ ν → ∀ i, ν ≤ i → (P ν).map (X i) =
      (volume : Measure ℝ).withDensity fun x ↦ ENNReal.ofReal (p₁ x) := fun ν _ i hi ↦ by
    have _inst := hcoord_prob ν
    have hnot : ¬ i < ν := not_lt.mpr hi
    rw [← hQ₁_eq]
    simpa [hnot] using Measure.infinitePi_map_eval (μ := fun j ↦ if j < ν then Q₀ else Q₁) i
  -- Centered standard normal coordinates W i ω = X i ω - 1 / 2
  let W : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ X i ω - 1 / 2
  have hlaw_W : ∀ ν, 1 ≤ ν → ∀ i, ν ≤ i → HasLaw (W i) (gaussianReal 0 1) (P ν) := by
    intro ν hν i hi
    refine ⟨((hX i).sub measurable_const).aemeasurable, ?_⟩
    have hcomp : W i = (fun x : ℝ ↦ x + -(1 / 2 : ℝ)) ∘ X i := by
      ext ω; simp [W, sub_eq_add_neg]
    rw [hcomp, ← Measure.map_map (measurable_add_const _) (hX i),
      hpost_law ν hν i hi, ← hQ₁_eq]
    simpa [Q₁] using gaussianReal_map_add_const (μ := (1 / 2 : ℝ)) (v := 1) (-(1 / 2 : ℝ))
  have hW_memLp (i : ℕ) (hi : 1 ≤ i) : MemLp (W i) 2 (P 1) := by
    have hlaw := hlaw_W 1 le_rfl i hi
    have hid : MemLp (id : ℝ → ℝ) 2 ((P 1).map (W i)) := by
      rw [hlaw.map_eq]; exact memLp_id_gaussianReal 2
    exact (memLp_map_measure_iff hid.aestronglyMeasurable
      ((hX i).sub measurable_const).aemeasurable).mp hid
  have hW_sq_int (i : ℕ) (hi : 1 ≤ i) : ∫ ω, (W i ω) ^ 2 ∂(P 1) = 1 := by
    have hlaw := hlaw_W 1 le_rfl i hi
    have hmap : ∫ ω, (W i ω) ^ 2 ∂(P 1) = ∫ x, x ^ 2 ∂(gaussianReal 0 1) := by
      rw [← hlaw.map_eq]
      exact (integral_map ((hX i).sub measurable_const).aemeasurable
        (measurable_id.pow_const 2).aestronglyMeasurable).symm
    rw [hmap]
    have hvar : Var[(id : ℝ → ℝ); gaussianReal 0 1] = (1 : ℝ) := by simp
    rw [variance_eq_integral measurable_id.aemeasurable] at hvar
    simpa only [id_eq, integral_id_gaussianReal, sub_zero] using hvar
  have hW_subG : ∀ ν, 1 ≤ ν → ∀ i, ν ≤ i → HasSubgaussianMGF (W i) 1 (P ν) :=
    fun ν hν i hi ↦ (hlaw_W ν hν i hi).hasSubgaussianMGF
  have hW_ind : ∀ ν, 1 ≤ ν → iIndepFun W (P ν) := fun ν hν ↦
    (hind_P ν hν).comp (fun _ x ↦ x - 1 / 2) (fun _ ↦ measurable_id.sub measurable_const)
  have hZ_eq (i : ℕ) (ω : ℕ → ℝ) : trueLLR p₀ p₁ X i ω = (1 / 2) * W i ω + 1 / 8 := by
    rw [trueLLR_def]
    dsimp only [p₀, p₁, W]
    rw [gaussianMeanShiftLLR_eq (1 / 2) (X i ω)]
    ring
  have hdata_dep : ∃ n k i ω₁ ω₂, 1 ≤ k ∧ k < n ∧ k ≤ i ∧ i ≤ n ∧
      pHat n k i ω₁ ≠ pHat n k i ω₂ ∧ pHat n k i ω₁ ≠ p₁ := by
    refine ⟨2, 1, 2, fun _ ↦ (1 : ℝ), fun _ ↦ (-1 : ℝ), by omega, by omega, by omega, by omega,
      fun h ↦ ?_, fun h ↦ ?_⟩
    · have hx := congr_fun h 1
      have hc_pos : 0 < (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ := by positivity
      simp only [pHat, θ, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
        show (2 : ℕ) - 1 = 1 by decide, show (1 : ℕ) ≠ 0 by decide,
        show (0 : ℝ) ≤ 1 by norm_num, show ¬ ((0 : ℝ) ≤ -1) by norm_num,
        Nat.cast_one, div_one] at hx
      rw [gaussianPDFReal_def, gaussianPDFReal_def] at hx
      have hexp := Real.exp_injective (mul_left_cancel₀ hc_pos.ne' hx)
      simp only [NNReal.coe_one, mul_one] at hexp
      norm_num at hexp
    · have hx := congr_fun h 0
      have hc_pos : 0 < (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ := by positivity
      simp only [pHat, p₁, θ, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
        show (2 : ℕ) - 1 = 1 by decide, show (1 : ℕ) ≠ 0 by decide,
        show (0 : ℝ) ≤ 1 by norm_num, Nat.cast_one, div_one] at hx
      rw [gaussianPDFReal_def, gaussianPDFReal_def] at hx
      have hexp := Real.exp_injective (mul_left_cancel₀ hc_pos.ne' hx)
      simp only [NNReal.coe_one, mul_one] at hexp
      norm_num at hexp
  have hwin : IsWindowLOOEstimator X pHat := by
    rw [isWindowLOOEstimator_def]
    let Φ : (L : ℕ) → Fin (L + 1) → (Fin (L + 1) → ℝ) → ℝ → ℝ := fun L r u x ↦
      if r.1 = 0 then p₁ x else gaussianPDFReal (θ L (u ⟨0, Nat.succ_pos L⟩)) 1 x
    refine ⟨Φ, ?_, ?_, ?_⟩
    · intro L r
      by_cases hr : r.1 = 0
      · have heq : Function.uncurry (Φ L r) = fun z ↦ p₁ z.2 := by
          ext ⟨u, x⟩
          dsimp only [Function.uncurry, Φ]
          exact ite_eq_left_iff.mpr fun h ↦ absurd hr h
        rw [heq]
        exact hp₁.measurable.comp measurable_snd
      · by_cases hL : L = 0
        · have heq : Function.uncurry (Φ L r) = fun z ↦ gaussianPDFReal (1 / 2) 1 z.2 := by
            ext ⟨u, x⟩
            dsimp only [Function.uncurry, Φ, θ]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr,
              ite_eq_left_iff.mpr fun h ↦ absurd hL h]
          rw [heq]
          exact (measurable_gaussianPDFReal (1 / 2) 1).comp measurable_snd
        · have heq : Function.uncurry (Φ L r) = fun z ↦
              if 0 ≤ z.1 ⟨0, Nat.succ_pos L⟩ then
                gaussianPDFReal (1 / 2 + (1 : ℝ) / (L : ℝ)) 1 z.2
              else gaussianPDFReal (1 / 2 + (-1 : ℝ) / (L : ℝ)) 1 z.2 := by
            ext ⟨u, x⟩
            dsimp only [Function.uncurry, Φ, θ]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr,
              ite_eq_right_iff.mpr fun h ↦ absurd h hL]
            split_ifs <;> rfl
          rw [heq]
          refine Measurable.ite ?_
            ((measurable_gaussianPDFReal _ 1).comp measurable_snd)
            ((measurable_gaussianPDFReal _ 1).comp measurable_snd)
          exact measurableSet_le measurable_const
            ((measurable_pi_apply (⟨0, Nat.succ_pos L⟩ : Fin (L + 1))).comp measurable_fst)
    · intro L r u v huv
      ext x
      dsimp only [Φ]
      split_ifs with hr
      · rfl
      · have hne : (⟨0, Nat.succ_pos L⟩ : Fin (L + 1)) ≠ r := fun heq ↦
          hr (congr_arg Fin.val heq).symm
        rw [huv ⟨0, Nat.succ_pos L⟩ hne]
    · intro k L r ω x
      dsimp only [pHat, Φ, X]
      simp
  have hpHat_pos : ∀ n k i ω x, 1 ≤ k → k ≤ i → i ≤ n → 0 < pHat n k i ω x := by
    intro n k i ω x _ _ _
    dsimp only [pHat]
    split_ifs
    · exact hp₁_pos x
    · exact gaussianPDFReal_pos _ 1 x one_ne_zero
  have hprod : ∀ k n, 1 ≤ k → k + 1 ≤ n →
      ∫⁻ ω, (∏ i ∈ Finset.Icc k n,
        ENNReal.ofReal (pHat n k i ω (X i ω) / p₀ (X i ω))) ∂P_inf ≤ 1 := by
    intro k n hk hkn
    let L : ℕ := n - k
    have hL_ne : n - k ≠ 0 := by omega
    have hk_mem : k ∈ Finset.Icc k n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hsingle_gauss (c : ℝ) (i : ℕ) :
        ∫⁻ ω, ENNReal.ofReal (gaussianPDFReal c 1 (X i ω) / p₀ (X i ω)) ∂P_inf = 1 := by
      have hmeas_c : Measurable (gaussianPDFReal c 1) := measurable_gaussianPDFReal c 1
      have hmeas_r : Measurable fun x ↦ ENNReal.ofReal (gaussianPDFReal c 1 x / p₀ x) :=
        (hmeas_c.div hp₀.measurable).ennreal_ofReal
      have hlaw_i : P_inf.map (X i) =
          (volume : Measure ℝ).withDensity fun x ↦ ENNReal.ofReal (p₀ x) := by
        rw [← hQ₀_eq]; exact Measure.infinitePi_map_eval (μ := fun _ ↦ Q₀) i
      rw [← lintegral_map hmeas_r (hX i), hlaw_i,
        lintegral_withDensity_eq_lintegral_mul _ hp₀.measurable.ennreal_ofReal hmeas_r]
      simp_rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hp₀_pos _).le,
        mul_div_cancel₀ _ (hp₀_pos _).ne']
      have h1 : (gaussianReal c 1) Set.univ = 1 := measure_univ
      rwa [gaussianReal_of_var_ne_zero c one_ne_zero, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ] at h1
    let c_pos : ℝ := 1 / 2 + 1 / (L : ℝ)
    let c_neg : ℝ := 1 / 2 + (-1 : ℝ) / (L : ℝ)
    let φ_pos : ℕ → ℝ → ℝ≥0∞ := fun i x ↦
      if i = k then (Set.Ici (0 : ℝ)).indicator (fun y ↦ ENNReal.ofReal (p₁ y / p₀ y)) x
      else ENNReal.ofReal (gaussianPDFReal c_pos 1 x / p₀ x)
    let φ_neg : ℕ → ℝ → ℝ≥0∞ := fun i x ↦
      if i = k then (Set.Iio (0 : ℝ)).indicator (fun y ↦ ENNReal.ofReal (p₁ y / p₀ y)) x
      else ENNReal.ofReal (gaussianPDFReal c_neg 1 x / p₀ x)
    have hφ_pos_meas (i : ℕ) : Measurable (φ_pos i) := by
      dsimp only [φ_pos]
      split_ifs
      · exact ((hp₁.measurable.div hp₀.measurable).ennreal_ofReal).indicator measurableSet_Ici
      · exact ((measurable_gaussianPDFReal c_pos 1).div hp₀.measurable).ennreal_ofReal
    have hφ_neg_meas (i : ℕ) : Measurable (φ_neg i) := by
      dsimp only [φ_neg]
      split_ifs
      · exact ((hp₁.measurable.div hp₀.measurable).ennreal_ofReal).indicator measurableSet_Iio
      · exact ((measurable_gaussianPDFReal c_neg 1).div hp₀.measurable).ennreal_ofReal
    have hsplit (ω : ℕ → ℝ) :
        (∏ i ∈ Finset.Icc k n, ENNReal.ofReal (pHat n k i ω (X i ω) / p₀ (X i ω))) =
          (∏ i ∈ Finset.Icc k n, φ_pos i (X i ω)) + (∏ i ∈ Finset.Icc k n, φ_neg i (X i ω)) := by
      by_cases h0 : 0 ≤ X k ω
      · have hneg0 : ∏ i ∈ Finset.Icc k n, φ_neg i (X i ω) = 0 := by
          refine Finset.prod_eq_zero hk_mem ?_
          have hnot : X k ω ∉ Set.Iio (0 : ℝ) := not_lt.mpr h0
          simp [φ_neg, Set.indicator_of_notMem hnot]
        rw [hneg0, add_zero]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hik : i = k
        · subst hik
          simp [pHat, φ_pos, Set.indicator_of_mem (Set.mem_Ici.mpr h0)]
        · have hX0 : 0 ≤ ω k := h0
          simp [pHat, φ_pos, θ, hik, hL_ne, hX0, c_pos, L]
      · have hpos0 : ∏ i ∈ Finset.Icc k n, φ_pos i (X i ω) = 0 := by
          refine Finset.prod_eq_zero hk_mem ?_
          have hnot : X k ω ∉ Set.Ici (0 : ℝ) := h0
          simp [φ_pos, Set.indicator_of_notMem hnot]
        rw [hpos0, zero_add]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hik : i = k
        · subst hik
          have hlt : X i ω ∈ Set.Iio (0 : ℝ) := lt_of_not_ge h0
          simp [pHat, φ_neg, Set.indicator_of_mem hlt]
        · have hX0 : ¬ (0 ≤ ω k) := h0
          simp [pHat, φ_neg, θ, hik, hL_ne, hX0, c_neg, L]
    have hint_pos :
        ∫⁻ ω, (∏ i ∈ Finset.Icc k n, φ_pos i (X i ω)) ∂P_inf =
          ∫⁻ ω, φ_pos k (X k ω) ∂P_inf := by
      have hind_pos : iIndepFun (fun i ω ↦ φ_pos i (X i ω)) P_inf :=
        hind_inf.comp φ_pos hφ_pos_meas
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.Icc k n) _ hind_pos
        fun i ↦ (hφ_pos_meas i).comp (hX i)]
      refine Finset.prod_eq_single_of_mem k hk_mem fun i _ hik ↦ ?_
      simp only [φ_pos, hik, ↓reduceIte]
      exact hsingle_gauss c_pos i
    have hint_neg :
        ∫⁻ ω, (∏ i ∈ Finset.Icc k n, φ_neg i (X i ω)) ∂P_inf =
          ∫⁻ ω, φ_neg k (X k ω) ∂P_inf := by
      have hind_neg : iIndepFun (fun i ω ↦ φ_neg i (X i ω)) P_inf :=
        hind_inf.comp φ_neg hφ_neg_meas
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.Icc k n) _ hind_neg
        fun i ↦ (hφ_neg_meas i).comp (hX i)]
      refine Finset.prod_eq_single_of_mem k hk_mem fun i _ hik ↦ ?_
      simp only [φ_neg, hik, ↓reduceIte]
      exact hsingle_gauss c_neg i
    have hmeas_prod_pos : Measurable fun ω ↦ ∏ i ∈ Finset.Icc k n, φ_pos i (X i ω) :=
      Finset.measurable_prod _ fun i _ ↦ (hφ_pos_meas i).comp (hX i)
    have hprod_one :
        ∫⁻ ω, (∏ i ∈ Finset.Icc k n,
          ENNReal.ofReal (pHat n k i ω (X i ω) / p₀ (X i ω))) ∂P_inf = 1 := by
      simp_rw [hsplit]
      rw [lintegral_add_left hmeas_prod_pos, hint_pos, hint_neg,
        ← lintegral_add_left (f := fun ω ↦ φ_pos k (X k ω)) ((hφ_pos_meas k).comp (hX k))]
      have hsum_k (ω : ℕ → ℝ) :
          φ_pos k (X k ω) + φ_neg k (X k ω) = ENNReal.ofReal (p₁ (X k ω) / p₀ (X k ω)) := by
        by_cases h0 : 0 ≤ X k ω
        · have hnot : X k ω ∉ Set.Iio (0 : ℝ) := not_lt.mpr h0
          simp [φ_pos, φ_neg, Set.indicator_of_mem (Set.mem_Ici.mpr h0),
            Set.indicator_of_notMem hnot]
        · have hlt : X k ω ∈ Set.Iio (0 : ℝ) := lt_of_not_ge h0
          have hnot : X k ω ∉ Set.Ici (0 : ℝ) := h0
          simp [φ_pos, φ_neg, Set.indicator_of_notMem hnot, Set.indicator_of_mem hlt]
      simp_rw [hsum_k]
      exact hsingle_gauss (1 / 2) k
    exact hprod_one.le
  -- Sign factor s ω = ±1 determined by X 1 ω
  let s : (ℕ → ℝ) → ℝ := fun ω ↦ if 0 ≤ X 1 ω then 1 else -1
  have hs_meas : Measurable s :=
    Measurable.ite (measurableSet_le measurable_const (hX 1)) measurable_const measurable_const
  have hs_sq (ω : ℕ → ℝ) : s ω ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hs_abs (ω : ℕ → ℝ) : |s ω| = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hlog_eq (n_b : ℕ) (hn_b : 2 ≤ n_b) (i : ℕ) (hi_ne : i ≠ 1) (ω : ℕ → ℝ) :
      Real.log (p₁ (X i ω) / pHat n_b 1 i ω (X i ω)) =
        (-(s ω) / ((n_b - 1 : ℕ) : ℝ)) * W i ω + 1 / (2 * ((n_b - 1 : ℕ) : ℝ) ^ 2) := by
    have hL_ne : n_b - 1 ≠ 0 := by omega
    have hθ_eq : 1 / 2 - θ (n_b - 1) (ω 1) = -(s ω) / ((n_b - 1 : ℕ) : ℝ) := by
      dsimp only [θ, s, X]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hL_ne]
      ring
    have hsq_eq : (1 / 2 - θ (n_b - 1) (ω 1)) ^ 2 / 2 =
        1 / (2 * ((n_b - 1 : ℕ) : ℝ) ^ 2) := by
      rw [hθ_eq, div_pow, neg_sq, hs_sq ω]
      ring
    dsimp only [pHat, p₁]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi_ne, log_gaussianPDFReal_div_gaussianPDFReal,
      hsq_eq, hθ_eq]
  have hlog_memLp : ∀ n_b, 2 ≤ n_b → ∀ i ∈ Finset.Icc 1 n_b,
      MemLp (fun ω ↦ Real.log (p₁ (X i ω) / pHat n_b 1 i ω (X i ω))) 2 (P 1) := by
    intro n_b hn_b i hi
    by_cases hi1 : i = 1
    · subst hi1
      have h0 : (fun ω ↦ Real.log (p₁ (X 1 ω) / pHat n_b 1 1 ω (X 1 ω))) = fun _ ↦ 0 := by
        ext ω; simp [pHat, div_self (hp₁_pos _).ne']
      rw [h0]
      exact memLp_const 0
    · have hi_ge : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hL_ge : (1 : ℝ) ≤ ((n_b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n_b - 1)
      have hL_pos : (0 : ℝ) < ((n_b - 1 : ℕ) : ℝ) := zero_lt_one.trans_le hL_ge
      have hdom : MemLp (fun ω ↦ |W i ω| + 1) 2 (P 1) :=
        (hW_memLp i hi_ge).abs.add (memLp_const 1)
      refine hdom.mono' ?_ (ae_of_all _ fun ω ↦ ?_)
      · have hfun : (fun ω ↦ Real.log (p₁ (X i ω) / pHat n_b 1 i ω (X i ω))) =
            fun ω ↦ (-(s ω) / ((n_b - 1 : ℕ) : ℝ)) * W i ω +
              1 / (2 * ((n_b - 1 : ℕ) : ℝ) ^ 2) := by
          ext ω; exact hlog_eq n_b hn_b i hi1 ω
        rw [hfun]
        exact (((hs_meas.neg.div_const _).mul ((hX i).sub measurable_const)).add
          measurable_const).aestronglyMeasurable
      · rw [hlog_eq n_b hn_b i hi1 ω, Real.norm_eq_abs]
        have hinv_le : 1 / ((n_b - 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one hL_pos]; exact hL_ge
        have hconst_nn : 0 ≤ 1 / (2 * ((n_b - 1 : ℕ) : ℝ) ^ 2) := by positivity
        have hconst_le : 1 / (2 * ((n_b - 1 : ℕ) : ℝ) ^ 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith
        have habs_coeff : |-(s ω) / ((n_b - 1 : ℕ) : ℝ)| = 1 / ((n_b - 1 : ℕ) : ℝ) := by
          rw [abs_div, abs_neg, hs_abs ω, abs_of_pos hL_pos]
        calc |(-(s ω) / ((n_b - 1 : ℕ) : ℝ)) * W i ω + 1 / (2 * ((n_b - 1 : ℕ) : ℝ) ^ 2)|
            ≤ |(-(s ω) / ((n_b - 1 : ℕ) : ℝ)) * W i ω| +
                |1 / (2 * ((n_b - 1 : ℕ) : ℝ) ^ 2)| := abs_add_le _ _
          _ = (1 / ((n_b - 1 : ℕ) : ℝ)) * |W i ω| + 1 / (2 * ((n_b - 1 : ℕ) : ℝ) ^ 2) := by
              rw [abs_mul, habs_coeff, abs_of_nonneg hconst_nn]
          _ ≤ 1 * |W i ω| + 1 :=
              add_le_add (mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)) hconst_le
          _ = |W i ω| + 1 := by ring
  have hm1 : ∀ n_b, 2 ≤ n_b →
      SatisfiesKLLossRate (P 1) (volume : Measure ℝ) p₁ pHat 1 1 n_b 1 := by
    intro n_b hn_b
    rw [satisfiesKLLossRate_def]
    intro i _
    have hL_ne : n_b - 1 ≠ 0 := by omega
    have hL_ge : (1 : ℝ) ≤ ((n_b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n_b - 1)
    have hL_pos : (0 : ℝ) < ((n_b - 1 : ℕ) : ℝ) := zero_lt_one.trans_le hL_ge
    by_cases hi1 : i = 1
    · subst hi1
      have hkl0 : klLoss (P 1) (volume : Measure ℝ) p₁ (pHat n_b 1 1) = 0 := by
        rw [klLoss_def]
        have h0 (ω : ℕ → ℝ) : densityKL (volume : Measure ℝ) p₁ (pHat n_b 1 1 ω) = 0 := by
          simp only [pHat, ↓reduceIte, densityKL_self]
        simp [h0]
      rw [hkl0]
      positivity
    · have hkl_const (ω : ℕ → ℝ) :
          densityKL (volume : Measure ℝ) p₁ (pHat n_b 1 i ω) =
            1 / (2 * ((n_b - 1 : ℕ) : ℝ) ^ 2) := by
        have hp_eq : pHat n_b 1 i ω = gaussianPDFReal (θ (n_b - 1) (ω 1)) 1 := by
          ext x; simp [pHat, hi1]
        rw [hp_eq]
        dsimp only [p₁]
        rw [densityKL_gaussianPDFReal_unit_general]
        have hθ_eq : 1 / 2 - θ (n_b - 1) (ω 1) = -(s ω) / ((n_b - 1 : ℕ) : ℝ) := by
          dsimp only [θ, s, X]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hL_ne]
          ring
        rw [hθ_eq, div_pow, neg_sq, hs_sq ω]
        ring
      rw [klLoss_def]
      simp_rw [hkl_const]
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul, Real.rpow_one]
      exact div_le_div_of_nonneg_left (by norm_num) hL_pos (by nlinarith)
  have hm2 : ∀ n_b, 2 ≤ n_b →
      SatisfiesTotalVarianceRate (P 1) X p₁ pHat 2 (3 / 2) n_b 1 := by
    intro n_b hn_b
    rw [satisfiesTotalVarianceRate_def, totalLogRatioVariance_def]
    have hL_ge : (1 : ℝ) ≤ ((n_b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n_b - 1)
    have hL_pos : (0 : ℝ) < ((n_b - 1 : ℕ) : ℝ) := zero_lt_one.trans_le hL_ge
    have hcs := variance_finset_sum_le_card_mul_sum (P := P 1) (Finset.Icc 1 n_b)
      (hlog_memLp n_b hn_b)
    have hterm_le (i : ℕ) (hi : i ∈ Finset.Icc 1 n_b) :
        Var[fun ω ↦ Real.log (p₁ (X i ω) / pHat n_b 1 i ω (X i ω)); P 1] ≤
          if i = 1 then 0 else 1 / ((n_b - 1 : ℕ) : ℝ) ^ 2 := by
      by_cases hi1 : i = 1
      · subst hi1
        have h0 : (fun ω ↦ Real.log (p₁ (X 1 ω) / pHat n_b 1 1 ω (X 1 ω))) = 0 := by
          ext ω; simp [pHat, div_self (hp₁_pos _).ne']
        rw [h0, variance_zero]
        simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi1]
        have hi_ge : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hfun : (fun ω ↦ Real.log (p₁ (X i ω) / pHat n_b 1 i ω (X i ω))) =
            fun ω ↦ (-(s ω) / ((n_b - 1 : ℕ) : ℝ)) * W i ω +
              1 / (2 * ((n_b - 1 : ℕ) : ℝ) ^ 2) := by
          ext ω; exact hlog_eq n_b hn_b i hi1 ω
        have hmeas_g : AEStronglyMeasurable
            (fun ω ↦ (-(s ω) / ((n_b - 1 : ℕ) : ℝ)) * W i ω) (P 1) :=
          ((hs_meas.neg.div_const _).mul ((hX i).sub measurable_const)).aestronglyMeasurable
        rw [hfun, variance_add_const hmeas_g]
        calc Var[fun ω ↦ (-(s ω) / ((n_b - 1 : ℕ) : ℝ)) * W i ω; P 1]
            ≤ ∫ ω, ((fun ω ↦ (-(s ω) / ((n_b - 1 : ℕ) : ℝ)) * W i ω) ^ 2) ω ∂(P 1) :=
              variance_le_expectation_sq hmeas_g
          _ = ∫ ω, (1 / ((n_b - 1 : ℕ) : ℝ) ^ 2) * (W i ω) ^ 2 ∂(P 1) := by
              refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
              simp only [Pi.pow_apply]
              rw [mul_pow, div_pow, neg_sq, hs_sq ω]
          _ = (1 / ((n_b - 1 : ℕ) : ℝ) ^ 2) * ∫ ω, (W i ω) ^ 2 ∂(P 1) := integral_const_mul _ _
          _ = 1 / ((n_b - 1 : ℕ) : ℝ) ^ 2 := by rw [hW_sq_int i hi_ge, mul_one]
    have hsum_le :
        ∑ i ∈ Finset.Icc 1 n_b,
          Var[fun ω ↦ Real.log (p₁ (X i ω) / pHat n_b 1 i ω (X i ω)); P 1] ≤
          1 / ((n_b - 1 : ℕ) : ℝ) := by
      have h1_mem : 1 ∈ Finset.Icc 1 n_b := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      calc ∑ i ∈ Finset.Icc 1 n_b,
              Var[fun ω ↦ Real.log (p₁ (X i ω) / pHat n_b 1 i ω (X i ω)); P 1]
          ≤ ∑ i ∈ Finset.Icc 1 n_b,
              (if i = 1 then (0 : ℝ) else 1 / ((n_b - 1 : ℕ) : ℝ) ^ 2) :=
            Finset.sum_le_sum hterm_le
        _ = ∑ i ∈ (Finset.Icc 1 n_b).erase 1, (1 / ((n_b - 1 : ℕ) : ℝ) ^ 2) := by
            rw [← Finset.add_sum_erase _ _ h1_mem]
            simp only [↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi)
        _ = ((n_b - 1 : ℕ) : ℝ) * (1 / ((n_b - 1 : ℕ) : ℝ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem h1_mem, Nat.card_Icc,
              show n_b + 1 - 1 = n_b by omega, nsmul_eq_mul]
        _ = 1 / ((n_b - 1 : ℕ) : ℝ) := by
            field_simp [hL_pos.ne']
    have hcard : ((Finset.Icc 1 n_b).card : ℝ) = (n_b : ℝ) := by
      rw [Nat.card_Icc, show n_b + 1 - 1 = n_b by omega]
    have hratio_le : (n_b : ℝ) * (1 / ((n_b - 1 : ℕ) : ℝ)) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ hL_pos]
      have hcast : ((n_b - 1 : ℕ) : ℝ) = (n_b : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n_b), Nat.cast_one]
      have hn_real : (2 : ℝ) ≤ (n_b : ℝ) := by exact_mod_cast hn_b
      linarith
    have hrpow_ge : (1 : ℝ) ≤ ((n_b - 1 + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
      have hge1 : (1 : ℝ) ≤ ((n_b - 1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ n_b - 1 + 1)
      exact Real.one_le_rpow hge1 (by norm_num)
    calc Var[fun ω ↦ ∑ i ∈ Finset.Icc 1 n_b,
            Real.log (p₁ (X i ω) / pHat n_b 1 i ω (X i ω)); P 1]
        ≤ ((Finset.Icc 1 n_b).card : ℝ) *
            ∑ i ∈ Finset.Icc 1 n_b,
              Var[fun ω ↦ Real.log (p₁ (X i ω) / pHat n_b 1 i ω (X i ω)); P 1] := hcs
      _ ≤ (n_b : ℝ) * (1 / ((n_b - 1 : ℕ) : ℝ)) := by
            rw [hcard]
            exact mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg n_b)
      _ ≤ 2 := hratio_le
      _ ≤ 2 * ((n_b - 1 + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by linarith
  have hm_sched : IsValidWindowSchedule gaussianWindowSchedule (3 / 2)
      (densityKL (volume : Measure ℝ) p₁ p₀) := isValidWindowSchedule_gaussianWindowSchedule
  have hI_eq : densityKL (volume : Measure ℝ) p₁ p₀ = 1 / 8 := densityKL_gaussianMeanShift
  -- Verify SatisfiesLaiUpper
  have hlai_upper :
      SatisfiesLaiUpper P (trueLLR p₀ p₁ X) (densityKL (volume : Measure ℝ) p₁ p₀) := by
    rw [hI_eq, satisfiesLaiUpper_def]
    intro δ hδ
    let c : ℝ := δ ^ 2 / 256
    have hc : 0 < c := by positivity
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_nat_mul_exp_neg_const' hc) ?_ ?_
    · exact Eventually.of_forall fun n ↦
        Real.iSup_nonneg fun _ ↦ measureReal_nonneg
    · filter_upwards [eventually_ge_atTop (max 2 (⌈2 / δ⌉₊ + 1))] with n hn
      have hn2 : 2 ≤ n := (le_max_left 2 _).trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hδn : 2 ≤ δ * (n : ℝ) := by
        have h1 : ⌈2 / δ⌉₊ ≤ n := by have := (le_max_right 2 _).trans hn; omega
        have h2 : 2 / δ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
        linarith [(div_le_iff₀ hδ).mp h2]
      refine ciSup_le fun ⟨ν, hν⟩ ↦ ?_
      have hunion :
          {ω | ∃ t ≤ n, (1 + δ) * (n : ℝ) * (1 / 8) ≤
              ∑ i ∈ Finset.Icc ν (ν + t), trueLLR p₀ p₁ X i ω} ⊆
            ⋃ t ∈ Finset.range (n + 1),
              {ω | (δ / 8) * (n : ℝ) ≤ ∑ i ∈ Finset.Icc ν (ν + t), W i ω} := by
        intro ω hω
        rcases hω with ⟨t, ht_le, hsum_ge⟩
        refine Set.mem_iUnion₂.mpr ⟨t, Finset.mem_range.mpr (Nat.lt_succ_of_le ht_le), ?_⟩
        rw [Set.mem_ofPred_eq]
        have hsum_eq :
            ∑ i ∈ Finset.Icc ν (ν + t), trueLLR p₀ p₁ X i ω =
              (1 / 2) * (∑ i ∈ Finset.Icc ν (ν + t), W i ω) + ((t + 1 : ℕ) : ℝ) * (1 / 8) := by
          simp_rw [hZ_eq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Nat.card_Icc, show ν + t + 1 - ν = t + 1 by omega, nsmul_eq_mul]
        have ht_real : ((t + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
          have : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht_le
          push_cast; linarith
        linarith
      have hmeas_union :
          (P ν).real {ω | ∃ t ≤ n, (1 + δ) * (n : ℝ) * (1 / 8) ≤
              ∑ i ∈ Finset.Icc ν (ν + t), trueLLR p₀ p₁ X i ω} ≤
            ∑ t ∈ Finset.range (n + 1),
              (P ν).real {ω | (δ / 8) * (n : ℝ) ≤ ∑ i ∈ Finset.Icc ν (ν + t), W i ω} :=
        (measureReal_mono hunion (measure_ne_top (P ν) _)).trans
          (measureReal_biUnion_finset_le (Finset.range (n + 1)) _)
      have hterm_le : ∀ t ∈ Finset.range (n + 1),
          (P ν).real {ω | (δ / 8) * (n : ℝ) ≤ ∑ i ∈ Finset.Icc ν (ν + t), W i ω} ≤
            Real.exp (-c * (n : ℝ)) := by
        intro t ht
        have ht_le : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have hsubG := HasSubgaussianMGF.sum_of_iIndepFun (hW_ind ν hν)
          (s := Finset.Icc ν (ν + t)) (c := fun _ ↦ (1 : ℝ≥0))
          fun i hi ↦ hW_subG ν hν i (Finset.mem_Icc.mp hi).1
        have htail := hsubG.measure_ge_le (ε := (δ / 8) * (n : ℝ)) (by positivity)
        have hcard : ∑ _ ∈ Finset.Icc ν (ν + t), (1 : ℝ≥0) = (t + 1 : ℕ) := by
          rw [Finset.sum_const, Nat.card_Icc, show ν + t + 1 - ν = t + 1 by omega, nsmul_eq_mul,
            mul_one]
        rw [hcard] at htail
        refine htail.trans (Real.exp_le_exp.mpr ?_)
        have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos t)
        have ht1_le : ((t + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
          have : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht_le
          have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          push_cast; linarith
        have hnum_nn : 0 ≤ ((δ / 8) * (n : ℝ)) ^ 2 := sq_nonneg _
        have hstep1 : ((δ / 8) * (n : ℝ)) ^ 2 / (2 * (2 * (n : ℝ))) ≤
            ((δ / 8) * (n : ℝ)) ^ 2 / (2 * ((t + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left hnum_nn (by positivity) (by linarith)
        have heq_c : ((δ / 8) * (n : ℝ)) ^ 2 / (2 * (2 * (n : ℝ))) = c * (n : ℝ) := by
          dsimp only [c]; field_simp [hn_pos.ne']; ring
        have hcoe : ((((t + 1 : ℕ) : ℝ≥0) : ℝ)) = ((t + 1 : ℕ) : ℝ) := by simp
        rw [hcoe, neg_div]
        linarith
      calc (P ν).real {ω | ∃ t ≤ n, (1 + δ) * (n : ℝ) * (1 / 8) ≤
              ∑ i ∈ Finset.Icc ν (ν + t), trueLLR p₀ p₁ X i ω}
          ≤ ∑ t ∈ Finset.range (n + 1),
              (P ν).real {ω | (δ / 8) * (n : ℝ) ≤ ∑ i ∈ Finset.Icc ν (ν + t), W i ω} :=
            hmeas_union
        _ ≤ ∑ _ ∈ Finset.range (n + 1), Real.exp (-c * (n : ℝ)) :=
            Finset.sum_le_sum hterm_le
        _ = ((n + 1 : ℕ) : ℝ) * Real.exp (-c * (n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Verify SatisfiesLaiLower
  have hlai_lower :
      SatisfiesLaiLower P (trueLLR p₀ p₁ X) (densityKL (volume : Measure ℝ) p₁ p₀) := by
    rw [hI_eq, satisfiesLaiLower_def]
    intro δ hδ
    let c : ℝ := δ ^ 2 / 64
    have hc : 0 < c := by positivity [hδ.1]
    have hlim_exp : Tendsto (fun n : ℕ ↦ Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
      have hmul : Tendsto (fun n : ℕ ↦ c * (n : ℝ)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
      exact (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul)).congr fun n ↦ by
        simp [neg_mul]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp ?_ ?_
    · exact Eventually.of_forall fun n ↦
        Real.iSup_nonneg fun _ ↦ measureReal_nonneg
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have : Nonempty {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2} := ⟨⟨(1, 1), le_rfl, le_rfl⟩⟩
      refine ciSup_le fun ⟨⟨ν, t⟩, hν, hνt⟩ ↦ ?_
      have hsub :
          {ω | ∑ i ∈ Finset.Icc t (t + n), trueLLR p₀ p₁ X i ω ≤ (1 - δ) * (n : ℝ) * (1 / 8)} ⊆
            {ω | (δ / 4) * (n : ℝ) ≤ ∑ i ∈ Finset.Icc t (t + n), (-W i ω)} := by
        intro ω hω
        rw [Set.mem_ofPred_eq] at hω ⊢
        have hsum_eq :
            ∑ i ∈ Finset.Icc t (t + n), trueLLR p₀ p₁ X i ω =
              (1 / 2) * (∑ i ∈ Finset.Icc t (t + n), W i ω) + ((n + 1 : ℕ) : ℝ) * (1 / 8) := by
          simp_rw [hZ_eq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Nat.card_Icc, show t + n + 1 - t = n + 1 by omega, nsmul_eq_mul]
        have hneg_sum : ∑ i ∈ Finset.Icc t (t + n), (-W i ω) =
            -(∑ i ∈ Finset.Icc t (t + n), W i ω) := Finset.sum_neg_distrib (f := fun i ↦ W i ω)
        have hn1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
        linarith
      have hneg_ind : iIndepFun (fun i ω ↦ -W i ω) (P ν) :=
        (hW_ind ν hν).comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
      have hsubG := HasSubgaussianMGF.sum_of_iIndepFun hneg_ind
        (s := Finset.Icc t (t + n)) (c := fun _ ↦ (1 : ℝ≥0))
        fun i hi ↦ (hW_subG ν hν i (hνt.trans (Finset.mem_Icc.mp hi).1)).neg
      have htail := hsubG.measure_ge_le (ε := (δ / 4) * (n : ℝ)) (by positivity [hδ.1])
      have hcard : ∑ _ ∈ Finset.Icc t (t + n), (1 : ℝ≥0) = (n + 1 : ℕ) := by
        rw [Finset.sum_const, Nat.card_Icc, show t + n + 1 - t = n + 1 by omega, nsmul_eq_mul,
          mul_one]
      rw [hcard] at htail
      refine ((measureReal_mono hsub (measure_ne_top (P ν) _)).trans htail).trans
        (Real.exp_le_exp.mpr ?_)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        push_cast; linarith
      have hnum_nn : 0 ≤ ((δ / 4) * (n : ℝ)) ^ 2 := sq_nonneg _
      have hstep1 : ((δ / 4) * (n : ℝ)) ^ 2 / (2 * (2 * (n : ℝ))) ≤
          ((δ / 4) * (n : ℝ)) ^ 2 / (2 * ((n + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left hnum_nn (by positivity) (by linarith)
      have heq_c : ((δ / 4) * (n : ℝ)) ^ 2 / (2 * (2 * (n : ℝ))) = c * (n : ℝ) := by
        dsimp only [c]; field_simp [hn_pos.ne']; ring
      have hcoe : ((((n + 1 : ℕ) : ℝ≥0) : ℝ)) = ((n + 1 : ℕ) : ℝ) := by simp
      rw [hcoe, neg_div]
      linarith
  refine ⟨P_inf, P, X, p₀, p₁, pHat, gaussianWindowSchedule, 3 / 2, 1, 1, 2, 3 / 2,
    hPinf_prob, hP_prob, hp₀, hp₁, hp₀_pos, hp₁_pos, hX, hind_inf, hind_P,
    hinf_law, hpre_law, hpost_law, hwin, hdata_dep,
    hpHat_pos, hprod, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hlog_memLp, hm1, hm2, hm_sched, hlai_upper, hlai_lower, fun hX' ↦ ?_⟩
  exact theorem_opt hp₀ hp₁ (fun x _ ↦ hp₀_pos x) hX' hind_inf hind_P hinf_law hpre_law hpost_law
    hwin (fun n k i ω x hk hki hin _ ↦ hpHat_pos n k i ω x hk hki hin) hprod (by norm_num)
    (by norm_num) (by norm_num) (eventually_atTop.2 ⟨2, hlog_memLp⟩)
    (eventually_atTop.2 ⟨2, hm1⟩) (eventually_atTop.2 ⟨2, hm2⟩)
    hm_sched hlai_upper hlai_lower

end JointNonVacuityWitness

end Papers.arxiv_2211_00223
