module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Shaodan Ma, Kam-Weng Tam,
   "Outage Analysis on Type I HARQ over Time-Correlated Rayleigh Fading Channels",
   arXiv:2209.12784, https://arxiv.org/abs/2209.12784. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Shaodan Ma, Kam-Weng Tam,
"Outage Analysis on Type I HARQ over Time-Correlated Rayleigh Fading Channels",
arXiv:2209.12784 (v1), https://arxiv.org/abs/2209.12784.
Original paper copyright (c) 2022 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12784.AmplitudeLaw
public import Papers.arxiv_2209_12784.FadingSpace
public import Papers.arxiv_2209_12784.SystemModel
public import TauCeti.Probability.Density
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.NoncentralChi.Basic
import TauCeti.Probability.Distributions.NoncentralChi.PDF

/-!
# Joint SNR Law (Lemma 1), Genuine Outage Probabilities, and `K`-Monotonicity

This module completes the probabilistic bridge from the canonical complex Gaussian fading model
(`FadingSpace.lean`, `AmplitudeLaw.lean`) to the received SNR vector `(γ_1, ..., γ_K)` with
`γ_k = P_k ‖h_k‖^2`, formalizing Section III-A Lemma 1 (`\label{lemm:pdf}`, Eq. (7)),
Section III Eqs. (5)–(6) genuine outage event probabilities, and Section IV Fig. 1 monotonicity in
the maximum number of HARQ rounds `K` from `arXiv:2209.12784v1`.

## Main declarations

* `Papers.«arxiv-2209.12784».map_snrCondPdf_eq`,
  `Papers.«arxiv-2209.12784».map_receivedSnr_amplitudeJointPdf_eq`: **Lemma 1** measure-level
  Jacobian pushforward `r_k = P_k x_k^2` transforming the Eq. (3) joint amplitude law into the
  Eq. (7) joint SNR law with PDF `snrJointPdf`.
* `Papers.«arxiv-2209.12784».hasLaw_receivedSnr_fadingChannelCoeff`,
  `Papers.«arxiv-2209.12784».hasPDF_receivedSnr_fadingChannelCoeff`,
  `Papers.«arxiv-2209.12784».pdf_receivedSnr_fadingChannelCoeff_eq`,
  `Papers.«arxiv-2209.12784».integral_snrJointPdf_eq_one`: genuine probability-space law and
  unit total integral of `snrJointPdf`.
* `Papers.«arxiv-2209.12784».measureReal_receivedSnr_Ioc_eq_snrJointCdf`,
  `Papers.«arxiv-2209.12784».measureReal_receivedSnr_le_eq_snrJointCdf`,
  `Papers.«arxiv-2209.12784».measureReal_receivedSnr_lt_eq_snrJointCdf`: identification of
  `snrJointCdf` with genuine lower-orthant probabilities `P.real {ω | ∀ k, γ_k(ω) < z_k}`.
* `Papers.«arxiv-2209.12784».measureReal_outageEvent_fadingChannelCoeff_eq_outageProb`: genuine
  `K`-round mutual-information outage event probability
  `P.real {ω | ∀ k, log₂(1 + γ_k(ω)) < R} = outageProb ρ δ P σ R` (Eqs. (5)–(6)).
* `Papers.«arxiv-2209.12784».snrJointCdf_succ_le`,
  `Papers.«arxiv-2209.12784».outageProb_succ_le`: nonincrease of `snrJointCdf` and `outageProb`
  under increasing maximum HARQ rounds `K` (Section IV, Fig. 1).

## Source correspondence

* Section III, Eqs. (5)–(6) (`\label{eqn:out_k_harq}`, `\label{eqn:out_k_harq_fur}`) ↔
  `Papers.«arxiv-2209.12784».measureReal_receivedSnr_lt_eq_snrJointCdf`,
  `Papers.«arxiv-2209.12784».measureReal_outageEvent_fadingChannelCoeff_eq_outageProb`
* Section III-A, Lemma 1, Eq. (7) (`\label{lemm:pdf}`, `\label{eqn:joint_pdf_snrs}`) ↔
  `Papers.«arxiv-2209.12784».map_snrCondPdf_eq`,
  `Papers.«arxiv-2209.12784».map_receivedSnr_amplitudeJointPdf_eq`,
  `Papers.«arxiv-2209.12784».hasLaw_receivedSnr_fadingChannelCoeff`,
  `Papers.«arxiv-2209.12784».hasPDF_receivedSnr_fadingChannelCoeff`,
  `Papers.«arxiv-2209.12784».integral_snrJointPdf_eq_one`
* Section IV, Fig. 1 (`\label{fig:1}`, reduction of outage probability with `K`) ↔
  `Papers.«arxiv-2209.12784».snrJointCdf_succ_le`,
  `Papers.«arxiv-2209.12784».outageProb_succ_le`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2209_12784

variable {K : ℕ}

/-! ### 1. Lemma 1 Jacobian Pushforward and Joint SNR Law `f_{γ_1, ..., γ_K}` (Eq. (7)) -/

/-- Completing-the-square uniform upper bound on `snrCondPdf ρ δ P σ t k r_k` for `t ≥ 0` and
all `r_k : ℝ`. -/
theorem snrCondPdf_le_of_nonneg {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (P σ : Fin K → ℝ) {k : Fin K} (hP : 0 < P k) (hσ : σ k ≠ 0) {t : ℝ} (ht : 0 ≤ t)
    (r_k : ℝ) :
    snrCondPdf ρ δ P σ t k r_k ≤
      1 / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k))) := by
  have h1 : 0 < 1 - ρ ^ (2 * roundDelayExp δ k) :=
    one_sub_rpow_two_mul_roundDelayExp_pos hρ0 hρ1 hδ k
  have hσ2 : 0 < (σ k) ^ 2 := sq_pos_of_ne_zero hσ
  by_cases hr : 0 < r_k
  · rw [← snrCondPdf_eq_amplitudeCondPdf_mul_jacobian hρ0 hρ1 hδ P σ ht k hP hσ hr]
    have hamp := amplitudeCondPdf_le_of_nonneg hρ0 hρ1 hδ σ hσ ht (Real.sqrt (r_k / P k))
    have hx_pos : 0 < Real.sqrt (r_k / P k) := Real.sqrt_pos.mpr (div_pos hr hP)
    rw [max_eq_left hx_pos.le] at hamp
    have hjac0 : 0 ≤ 1 / (2 * P k * Real.sqrt (r_k / P k)) := by positivity
    refine (mul_le_mul_of_nonneg_right hamp hjac0).trans_eq ?_
    have hsqrt_ne : Real.sqrt (r_k / P k) ≠ 0 := hx_pos.ne'
    have hP_ne : P k ≠ 0 := hP.ne'
    have h1_ne : 1 - ρ ^ (2 * roundDelayExp δ k) ≠ 0 := h1.ne'
    field_simp
  · rw [snrCondPdf_of_nonpos ρ δ P σ t k (not_lt.mp hr)]
    exact div_nonneg zero_le_one (by positivity)

/-- Joint measurability of `(t, r_k) ↦ snrCondPdf ρ δ P σ t k r_k`. -/
@[fun_prop]
theorem measurable_snrCondPdf_uncurry (ρ δ : ℝ) (P σ : Fin K → ℝ) (k : Fin K) :
    Measurable (fun p : ℝ × ℝ ↦ snrCondPdf ρ δ P σ p.1 k p.2) := by
  have h : (fun p : ℝ × ℝ ↦ snrCondPdf ρ δ P σ p.1 k p.2) = fun p : ℝ × ℝ ↦
      if 0 < p.2 then snrCondPdfKernel ρ δ P σ p.1 k p.2 else 0 := by
    ext p
    rw [snrCondPdf_def, snrCondPdfKernel_def]
  rw [h]
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  have hk : (fun p : ℝ × ℝ ↦ snrCondPdfKernel ρ δ P σ p.1 k p.2) = fun p : ℝ × ℝ ↦
      (1 / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)))) *
        Real.exp (-((p.2 + P k * (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k) * p.1) /
          (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k))))) *
        hypergeom0F1One
          (ρ ^ (2 * roundDelayExp δ k) * p.1 * p.2 /
            (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)) ^ 2)) := by
    ext p
    rw [snrCondPdfKernel_def]
  rw [hk]
  refine (by fun_prop : Measurable fun p : ℝ × ℝ ↦
    (1 / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)))) *
      Real.exp (-((p.2 + P k * (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k) * p.1) /
        (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)))))).mul ?_
  exact continuous_hypergeom0F1One.measurable.comp (by fun_prop)

/-- Integrability of the Eq. (7) joint SNR PDF integrand over `t ∈ (0, ∞)` for every
`r : Fin K → ℝ`. -/
theorem integrableOn_snrIntegrand {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (P σ : Fin K → ℝ) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (r : Fin K → ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * ∏ k : Fin K, snrCondPdf ρ δ P σ t k (r k))
      (Set.Ioi (0 : ℝ)) := by
  let C : ℝ := ∏ k : Fin K, (1 / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k))))
  have hexp : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-t)) (Set.Ioi (0 : ℝ)) := by
    have h0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-1 * t)) (Set.Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0
    have h1 := Integrable.const_mul h0 C
    simpa [IntegrableOn, neg_one_mul] using h1
  have hm : AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-t) * ∏ k : Fin K, snrCondPdf ρ δ P σ t k (r k))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine Measurable.aestronglyMeasurable ?_
    refine (by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-t)).mul ?_
    exact Finset.measurable_prod Finset.univ fun k _ ↦
      (measurable_snrCondPdf_uncurry ρ δ P σ k).comp (measurable_id.prodMk measurable_const)
  refine hexp.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
  have hnonneg : 0 ≤ Real.exp (-t) * ∏ k : Fin K, snrCondPdf ρ δ P σ t k (r k) :=
    mul_nonneg (Real.exp_nonneg _)
      (Finset.prod_nonneg fun k _ ↦ snrCondPdf_nonneg hρ0 hρ1 hδ P σ ht0 k (hP k).le (r k))
  rw [Real.norm_of_nonneg hnonneg, mul_comm C]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  refine Finset.prod_le_prod₀
    (fun k _ ↦ snrCondPdf_nonneg hρ0 hρ1 hδ P σ ht0 k (hP k).le (r k))
    fun k _ ↦ snrCondPdf_le_of_nonneg hρ0 hρ1 hδ P σ (hP k) (hσ k) ht0 (r k)

/-- Nonnegativity of `snrJointPdf ρ δ P σ r` for `0 ≤ ρ < 1`, `δ > 0`, and `0 ≤ P_k`. -/
theorem snrJointPdf_nonneg {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (P σ : Fin K → ℝ) (hP : ∀ k, 0 ≤ P k) (r : Fin K → ℝ) :
    0 ≤ snrJointPdf ρ δ P σ r := by
  rw [snrJointPdf_def]
  exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (Real.exp_nonneg _)
      (Finset.prod_nonneg fun k _ ↦ snrCondPdf_nonneg hρ0 hρ1 hδ P σ (mem_Ioi.mp ht).le k
        (hP k) (r k))

/-- Measurability of `snrJointPdf ρ δ P σ`. -/
@[fun_prop]
theorem measurable_snrJointPdf (ρ δ : ℝ) (P σ : Fin K → ℝ) :
    Measurable (snrJointPdf ρ δ P σ) := by
  have hdef : snrJointPdf ρ δ P σ = fun r ↦ ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-t) * ∏ k : Fin K, snrCondPdf ρ δ P σ t k (r k) := by
    ext r
    exact snrJointPdf_def ρ δ P σ r
  rw [hdef]
  have hm : StronglyMeasurable (Function.uncurry fun (t : ℝ) (r : Fin K → ℝ) ↦
      Real.exp (-t) * ∏ k : Fin K, snrCondPdf ρ δ P σ t k (r k)) := by
    refine Measurable.stronglyMeasurable ?_
    refine (by fun_prop : Measurable fun p : ℝ × (Fin K → ℝ) ↦ Real.exp (-p.1)).mul ?_
    exact Finset.measurable_prod Finset.univ fun k _ ↦
      (measurable_snrCondPdf_uncurry ρ δ P σ k).comp
        (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))
  exact hm.integral_prod_left.measurable

/-- Pointwise `ENNReal.ofReal` integral representation of `snrJointPdf`. -/
theorem ofReal_snrJointPdf_eq_lintegral {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (P σ : Fin K → ℝ) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (r : Fin K → ℝ) :
    ENNReal.ofReal (snrJointPdf ρ δ P σ r) =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-t) * ∏ k : Fin K, snrCondPdf ρ δ P σ t k (r k)) := by
  have hint := integrableOn_snrIntegrand hρ0 hρ1 hδ P σ hP hσ r
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ ↦ Real.exp (-t) * ∏ k : Fin K, snrCondPdf ρ δ P σ t k (r k) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.exp_nonneg _)
      (Finset.prod_nonneg fun k _ ↦ snrCondPdf_nonneg hρ0 hρ1 hδ P σ (mem_Ioi.mp ht).le k
        (hP k).le (r k))
  rw [snrJointPdf_def]
  exact ofReal_integral_eq_lintegral_ofReal hint hnn

/-- **Lemma 1 (1D measure Jacobian)**: pushing the conditional amplitude measure forward under
`x_k ↦ P_k x_k^2` yields the conditional SNR measure with density `snrCondPdf ρ δ P σ t k`. -/
theorem map_snrCondPdf_eq {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (P σ : Fin K → ℝ) {k : Fin K} (hP : 0 < P k) (hσ : σ k ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (volume.withDensity fun x_k : ℝ ↦ ENNReal.ofReal (amplitudeCondPdf ρ δ σ t k x_k)).map
        (fun x_k : ℝ ↦ P k * x_k ^ 2) =
      volume.withDensity fun r_k : ℝ ↦ ENNReal.ofReal (snrCondPdf ρ δ P σ t k r_k) := by
  let φ : ℝ → ℝ := fun x_k ↦ P k * x_k ^ 2
  have himage : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext r_k
    refine ⟨fun ⟨x, hx, hxr⟩ ↦ hxr ▸ mem_Ioi.mpr (mul_pos hP (pow_pos (mem_Ioi.mp hx) 2)),
      fun hr ↦ ⟨Real.sqrt (r_k / P k), Real.sqrt_pos.mpr (div_pos hr hP), ?_⟩⟩
    dsimp [φ]
    rw [Real.sq_sqrt (div_nonneg (mem_Ioi.mp hr).le hP.le), mul_div_cancel₀ _ hP.ne']
  have hinj : InjOn φ (Set.Ioi (0 : ℝ)) := fun x hx y hy hxy ↦ by
    dsimp [φ] at hxy
    have hsq : x ^ 2 = y ^ 2 := mul_left_cancel₀ hP.ne' hxy
    exact (sq_eq_sq₀ (mem_Ioi.mp hx).le (mem_Ioi.mp hy).le).mp hsq
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (2 * P k * x) (Set.Ioi (0 : ℝ)) x :=
    fun x _ ↦ (((hasDerivAt_pow 2 x).const_mul (P k)).congr_deriv (by ring)).hasDerivWithinAt
  have hsrc :
      volume.withDensity (fun x_k : ℝ ↦ ENNReal.ofReal (amplitudeCondPdf ρ δ σ t k x_k)) =
        (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
          fun x_k : ℝ ↦ ENNReal.ofReal |2 * P k * x_k| *
            ENNReal.ofReal (snrCondPdf ρ δ P σ t k (φ x_k)) := by
    rw [← withDensity_indicator measurableSet_Ioi]
    refine withDensity_congr_ae (ae_of_all _ fun x_k ↦ ?_)
    dsimp only
    by_cases hx : 0 < x_k
    · have h2Px : 0 < 2 * P k * x_k := mul_pos (mul_pos two_pos hP) hx
      rw [indicator_of_mem (mem_Ioi.mpr hx), abs_of_pos h2Px,
        ← ENNReal.ofReal_mul h2Px.le]
      have hφ_pos : 0 < φ x_k := mul_pos hP (pow_pos hx 2)
      have hjac := snrCondPdf_eq_amplitudeCondPdf_mul_jacobian hρ0 hρ1 hδ P σ ht k hP hσ hφ_pos
      have hsqrt : Real.sqrt (φ x_k / P k) = x_k := by
        dsimp [φ]
        rw [mul_div_cancel_left₀ _ hP.ne', Real.sqrt_sq hx.le]
      rw [hsqrt] at hjac
      congr 1
      rw [← hjac]
      have hP_ne : P k ≠ 0 := hP.ne'
      have hx_ne : x_k ≠ 0 := hx.ne'
      field_simp
    · rw [indicator_of_notMem (by simpa using hx),
        amplitudeCondPdf_of_nonpos ρ δ σ t k (not_lt.mp hx), ENNReal.ofReal_zero]
  have hdst :
      volume.withDensity (fun r_k : ℝ ↦ ENNReal.ofReal (snrCondPdf ρ δ P σ t k r_k)) =
        (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
          fun r_k : ℝ ↦ ENNReal.ofReal (snrCondPdf ρ δ P σ t k r_k) := by
    rw [← withDensity_indicator measurableSet_Ioi]
    refine withDensity_congr_ae (ae_of_all _ fun r_k ↦ ?_)
    dsimp only
    by_cases hr : 0 < r_k
    · rw [indicator_of_mem (mem_Ioi.mpr hr)]
    · rw [indicator_of_notMem (by simpa using hr), snrCondPdf_of_nonpos ρ δ P σ t k (not_lt.mp hr),
        ENNReal.ofReal_zero]
  rw [hsrc, hdst]
  have hchange := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (f := fun r_k : ℝ ↦ ENNReal.ofReal (snrCondPdf ρ δ P σ t k r_k)) measurableSet_Ioi hderiv hinj
  rwa [himage] at hchange

/-- **Lemma 1 (`\label{lemm:pdf}`, Eq. (7))**: applying the `K`-dimensional SNR transformation
`r_k = P_k x_k^2` to the joint amplitude law with PDF `amplitudeJointPdf` produces the joint SNR
law with PDF `snrJointPdf`. -/
theorem map_receivedSnr_amplitudeJointPdf_eq {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (P σ : Fin K → ℝ) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) :
    (volume.withDensity fun x : Fin K → ℝ ↦ ENNReal.ofReal (amplitudeJointPdf ρ δ σ x)).map
        (fun x (k : Fin K) ↦ P k * (x k) ^ 2) =
      volume.withDensity fun r : Fin K → ℝ ↦ ENNReal.ofReal (snrJointPdf ρ δ P σ r) := by
  let T : (Fin K → ℝ) → (Fin K → ℝ) := fun x k ↦ P k * (x k) ^ 2
  have hT_meas : Measurable T := Measurable.of_eval fun k ↦ by
    change Measurable fun x : Fin K → ℝ ↦ P k * (x k) ^ 2
    fun_prop
  ext A hA
  rw [Measure.map_apply hT_meas hA, withDensity_apply _ (hT_meas hA), withDensity_apply _ hA]
  have hlhs_swap :
      (∫⁻ x in T ⁻¹' A, ENNReal.ofReal (amplitudeJointPdf ρ δ σ x) ∂volume) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) *
          (∫⁻ x in T ⁻¹' A,
            ENNReal.ofReal (∏ k : Fin K, amplitudeCondPdf ρ δ σ t k (x k)) ∂volume) ∂volume := by
    have hcongr :
        (∫⁻ x in T ⁻¹' A, ENNReal.ofReal (amplitudeJointPdf ρ δ σ x) ∂volume) =
          ∫⁻ x in T ⁻¹' A, ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-t) * ∏ k : Fin K, amplitudeCondPdf ρ δ σ t k (x k))
              ∂volume ∂volume :=
      setLIntegral_congr_fun (hT_meas hA) fun x _ ↦
        ofReal_amplitudeJointPdf_eq_lintegral hρ0 hρ1 hδ σ hσ x
    have hjoint_meas : Measurable (fun p : (Fin K → ℝ) × ℝ ↦
        ENNReal.ofReal (Real.exp (-p.2) * ∏ k : Fin K, amplitudeCondPdf ρ δ σ p.2 k (p.1 k))) := by
      have hrexp : Measurable (fun p : (Fin K → ℝ) × ℝ ↦ Real.exp (-p.2)) := by fun_prop
      refine Measurable.ennreal_ofReal (hrexp.mul ?_)
      exact Finset.measurable_prod Finset.univ fun k _ ↦
        (measurable_amplitudeCondPdf_uncurry ρ δ σ k).comp
          (measurable_snd.prodMk ((measurable_pi_apply k).comp measurable_fst))
    rw [hcongr, lintegral_lintegral_swap hjoint_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hm_t : Measurable (fun x : Fin K → ℝ ↦
        ENNReal.ofReal (∏ k : Fin K, amplitudeCondPdf ρ δ σ t k (x k))) :=
      (Finset.measurable_prod Finset.univ fun k _ ↦
        (measurable_amplitudeCondPdf_uncurry ρ δ σ k).comp
          (measurable_const.prodMk (measurable_pi_apply k))).ennreal_ofReal
    rw [← lintegral_const_mul _ hm_t]
    refine setLIntegral_congr_fun (hT_meas hA) fun x _ ↦ ?_
    exact ENNReal.ofReal_mul (Real.exp_nonneg _)
  have hinner_t : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∫⁻ x in T ⁻¹' A,
          ENNReal.ofReal (∏ k : Fin K, amplitudeCondPdf ρ δ σ t k (x k)) ∂volume) =
        ∫⁻ r in A, ENNReal.ofReal (∏ k : Fin K, snrCondPdf ρ δ P σ t k (r k)) ∂volume := by
    intro t ht
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
    have hm_amp : ∀ k : Fin K, Measurable
        (fun x_k : ℝ ↦ ENNReal.ofReal (amplitudeCondPdf ρ δ σ t k x_k)) := fun k ↦
      ((measurable_amplitudeCondPdf_uncurry ρ δ σ k).comp
        (measurable_const.prodMk measurable_id)).ennreal_ofReal
    have hm_snr : ∀ k : Fin K, Measurable
        (fun r_k : ℝ ↦ ENNReal.ofReal (snrCondPdf ρ δ P σ t k r_k)) := fun k ↦
      ((measurable_snrCondPdf_uncurry ρ δ P σ k).comp
        (measurable_const.prodMk measurable_id)).ennreal_ofReal
    have hprob_amp : ∀ k : Fin K,
        IsProbabilityMeasure
          (volume.withDensity fun x_k : ℝ ↦ ENNReal.ofReal (amplitudeCondPdf ρ δ σ t k x_k)) :=
      fun k ↦ by
        let s := Real.sqrt ((σ k) ^ 2 * ((1 - ρ ^ (2 * roundDelayExp δ k)) / 2))
        let ν := (Real.sqrt (t * (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k))).toNNReal
        have h1 := one_sub_rpow_two_mul_roundDelayExp_pos hρ0 hρ1 hδ k
        have hσ2 : 0 < (σ k) ^ 2 := sq_pos_of_ne_zero (hσ k)
        have hs_pos : 0 < s := by dsimp [s]; positivity
        have hcongr_nc :
            (volume.withDensity fun x_k : ℝ ↦ ENNReal.ofReal (amplitudeCondPdf ρ δ σ t k x_k)) =
              TauCeti.Probability.noncentralChiMeasure 2 (ν / s.toNNReal) s := by
          rw [TauCeti.Probability.noncentralChiMeasure_eq_withDensity (by norm_num) hs_pos]
          refine withDensity_congr_ae (ae_of_all _ fun x_k ↦ ?_)
          dsimp only
          rw [TauCeti.Probability.noncentralChiPDF_eq_ofReal,
            ← amplitudeCondPdf_eq_noncentralChiPDFReal_two hρ0 hρ1 hδ σ ht0 k (hσ k) x_k]
        rw [hcongr_nc]
        exact TauCeti.Probability.isProbabilityMeasure_noncentralChiMeasure (by norm_num) hs_pos
    have hsf_amp : ∀ k : Fin K,
        SigmaFinite
          (volume.withDensity fun x_k : ℝ ↦ ENNReal.ofReal (amplitudeCondPdf ρ δ σ t k x_k)) :=
      fun k ↦ inferInstance
    have hprob_snr : ∀ k : Fin K,
        IsProbabilityMeasure
          (volume.withDensity fun r_k : ℝ ↦ ENNReal.ofReal (snrCondPdf ρ δ P σ t k r_k)) :=
      fun k ↦ by
        rw [← map_snrCondPdf_eq hρ0 hρ1 hδ P σ (hP k) (hσ k) ht0]
        exact (Measure.isProbabilityMeasure_map_iff
          (by fun_prop : Continuous fun x : ℝ ↦ P k * x ^ 2).measurable.aemeasurable).mpr
            (hprob_amp k)
    have hsf_snr : ∀ k : Fin K,
        SigmaFinite
          (volume.withDensity fun r_k : ℝ ↦ ENNReal.ofReal (snrCondPdf ρ δ P σ t k r_k)) :=
      fun k ↦ inferInstance
    have hprod_amp :
        (volume.withDensity fun x : Fin K → ℝ ↦
            ENNReal.ofReal (∏ k : Fin K, amplitudeCondPdf ρ δ σ t k (x k))) =
          Measure.pi fun k : Fin K ↦
            volume.withDensity fun x_k : ℝ ↦ ENNReal.ofReal (amplitudeCondPdf ρ δ σ t k x_k) := by
      rw [TauCeti.pi_withDensity (μ := fun _ : Fin K ↦ (volume : Measure ℝ))
        (f := fun k (x_k : ℝ) ↦ ENNReal.ofReal (amplitudeCondPdf ρ δ σ t k x_k)) hm_amp]
      refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
      exact ENNReal.ofReal_prod_of_nonneg fun k _ ↦ amplitudeCondPdf_nonneg hρ0 hρ1 hδ σ t k (x k)
    have hprod_snr :
        (volume.withDensity fun r : Fin K → ℝ ↦
            ENNReal.ofReal (∏ k : Fin K, snrCondPdf ρ δ P σ t k (r k))) =
          Measure.pi fun k : Fin K ↦
            volume.withDensity fun r_k : ℝ ↦ ENNReal.ofReal (snrCondPdf ρ δ P σ t k r_k) := by
      rw [TauCeti.pi_withDensity (μ := fun _ : Fin K ↦ (volume : Measure ℝ))
        (f := fun k (r_k : ℝ) ↦ ENNReal.ofReal (snrCondPdf ρ δ P σ t k r_k)) hm_snr]
      refine withDensity_congr_ae (ae_of_all _ fun r ↦ ?_)
      exact ENNReal.ofReal_prod_of_nonneg fun k _ ↦
        snrCondPdf_nonneg hρ0 hρ1 hδ P σ ht0 k (hP k).le (r k)
    have hmap_pi :
        ((Measure.pi fun k : Fin K ↦
            volume.withDensity fun x_k : ℝ ↦
              ENNReal.ofReal (amplitudeCondPdf ρ δ σ t k x_k)).map T) =
          Measure.pi fun k : Fin K ↦
            volume.withDensity fun r_k : ℝ ↦ ENNReal.ofReal (snrCondPdf ρ δ P σ t k r_k) := by
      have hmT : ∀ k : Fin K,
          AEMeasurable (fun x_k : ℝ ↦ P k * x_k ^ 2)
            (volume.withDensity fun x_k : ℝ ↦ ENNReal.ofReal (amplitudeCondPdf ρ δ σ t k x_k)) :=
        fun k ↦ (by fun_prop : Continuous fun x_k : ℝ ↦ P k * x_k ^ 2).measurable.aemeasurable
      have hsf_map : ∀ k : Fin K, SigmaFinite
          ((volume.withDensity fun x_k : ℝ ↦ ENNReal.ofReal (amplitudeCondPdf ρ δ σ t k x_k)).map
            (fun x_k : ℝ ↦ P k * x_k ^ 2)) := fun k ↦ by
        rw [map_snrCondPdf_eq hρ0 hρ1 hδ P σ (hP k) (hσ k) ht0]
        exact hsf_snr k
      rw [Measure.pi_map_pi (f := fun k (x_k : ℝ) ↦ P k * x_k ^ 2) hmT]
      congr 1
      ext k : 1
      exact map_snrCondPdf_eq hρ0 hρ1 hδ P σ (hP k) (hσ k) ht0
    rw [← withDensity_apply _ (hT_meas hA), ← Measure.map_apply hT_meas hA, hprod_amp, hmap_pi,
      ← hprod_snr, withDensity_apply _ hA]
  have hmid :
      (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) *
          (∫⁻ x in T ⁻¹' A,
            ENNReal.ofReal (∏ k : Fin K, amplitudeCondPdf ρ δ σ t k (x k)) ∂volume) ∂volume) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) *
          (∫⁻ r in A,
            ENNReal.ofReal (∏ k : Fin K, snrCondPdf ρ δ P σ t k (r k)) ∂volume) ∂volume :=
    setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hinner_t t ht]
  have hrhs_swap :
      (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) *
          (∫⁻ r in A,
            ENNReal.ofReal (∏ k : Fin K, snrCondPdf ρ δ P σ t k (r k)) ∂volume) ∂volume) =
        ∫⁻ r in A, ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-t) * ∏ k : Fin K, snrCondPdf ρ δ P σ t k (r k))
            ∂volume ∂volume := by
    have hjoint_meas : Measurable (fun p : ℝ × (Fin K → ℝ) ↦
        ENNReal.ofReal (Real.exp (-p.1) * ∏ k : Fin K, snrCondPdf ρ δ P σ p.1 k (p.2 k))) := by
      have hrexp : Measurable (fun p : ℝ × (Fin K → ℝ) ↦ Real.exp (-p.1)) := by fun_prop
      refine Measurable.ennreal_ofReal (hrexp.mul ?_)
      exact Finset.measurable_prod Finset.univ fun k _ ↦
        (measurable_snrCondPdf_uncurry ρ δ P σ k).comp
          (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))
    rw [← lintegral_lintegral_swap hjoint_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hm_t : Measurable (fun r : Fin K → ℝ ↦
        ENNReal.ofReal (∏ k : Fin K, snrCondPdf ρ δ P σ t k (r k))) :=
      (Finset.measurable_prod Finset.univ fun k _ ↦
        (measurable_snrCondPdf_uncurry ρ δ P σ k).comp
          (measurable_const.prodMk (measurable_pi_apply k))).ennreal_ofReal
    rw [← lintegral_const_mul _ hm_t]
    refine setLIntegral_congr_fun hA fun r _ ↦ ?_
    exact (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm
  rw [hlhs_swap, hmid, hrhs_swap]
  refine setLIntegral_congr_fun hA fun r _ ↦ ?_
  exact (ofReal_snrJointPdf_eq_lintegral hρ0 hρ1 hδ P σ hP hσ r).symm

/-- Measurability of `(h₀, w) ↦ receivedSnr P (fadingChannelCoeff ρ δ σ h₀ w)`. -/
theorem measurable_receivedSnr_fadingChannelCoeff (ρ δ : ℝ) (P σ : Fin K → ℝ) :
    Measurable (fun p : ℂ × (Fin K → ℂ) ↦
      receivedSnr P (fadingChannelCoeff ρ δ σ p.1 p.2)) := by
  refine Measurable.of_eval fun k ↦ ?_
  have hc : (fun p : ℂ × (Fin K → ℂ) ↦
      receivedSnr P (fadingChannelCoeff ρ δ σ p.1 p.2) k) =
      fun p : ℂ × (Fin K → ℂ) ↦ P k * ‖fadingChannelCoeff ρ δ σ p.1 p.2 k‖ ^ 2 := by
    ext p
    rw [receivedSnr_def]
  rw [hc]
  exact (((measurable_pi_apply k).comp
    (measurable_norm_fadingChannelCoeff ρ δ σ)).pow_const 2).const_mul (P k)

/-- On the canonical fading space, the received SNR vector `(γ₁, ..., γ_K)` has joint law
`volume.withDensity (ENNReal.ofReal ∘ snrJointPdf ρ δ P σ)`. -/
theorem map_receivedSnr_fadingChannelCoeff_eq_withDensity {ρ δ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (P σ : Fin K → ℝ)
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) :
    (canonicalFadingMeasure K).map
        (fun p : ℂ × (Fin K → ℂ) ↦
          receivedSnr P (fadingChannelCoeff ρ δ σ p.1 p.2)) =
      volume.withDensity (fun r : Fin K → ℝ ↦ ENNReal.ofReal (snrJointPdf ρ δ P σ r)) := by
  have hcomp :
      (fun p : ℂ × (Fin K → ℂ) ↦ receivedSnr P (fadingChannelCoeff ρ δ σ p.1 p.2)) =
        (fun x (k : Fin K) ↦ P k * (x k) ^ 2) ∘
          (fun p : ℂ × (Fin K → ℂ) ↦ fun k : Fin K ↦ ‖fadingChannelCoeff ρ δ σ p.1 p.2 k‖) := by
    ext p k
    rw [Function.comp_apply, receivedSnr_def]
  have hmT : Measurable (fun (x : Fin K → ℝ) (k : Fin K) ↦ P k * (x k) ^ 2) :=
    Measurable.of_eval fun k ↦ by
      change Measurable fun x : Fin K → ℝ ↦ P k * (x k) ^ 2
      fun_prop
  rw [hcomp, ← Measure.map_map hmT (measurable_norm_fadingChannelCoeff ρ δ σ),
    map_norm_fadingChannelCoeff_eq_withDensity hρ0 hρ1 hδ σ hσ,
    map_receivedSnr_amplitudeJointPdf_eq hρ0 hρ1 hδ P σ hP hσ]

/-- On any probability space carrying jointly independent `h₀, w₁, ..., w_K ~ CN(0, 1)`, the
received SNR vector `(γ₁, ..., γ_K)` has joint law
`volume.withDensity (ENNReal.ofReal ∘ snrJointPdf ρ δ P σ)` (Lemma 1, Eq. (7)). -/
theorem hasLaw_receivedSnr_fadingChannelCoeff {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (P σ : Fin K → ℝ) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P_meas)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P_meas)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P_meas) :
    HasLaw (fun ω ↦ receivedSnr P (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)))
      (volume.withDensity fun r : Fin K → ℝ ↦ ENNReal.ofReal (snrJointPdf ρ δ P σ r)) P_meas := by
  have hcomp : (fun ω ↦ receivedSnr P (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω))) =
      (fun x (k : Fin K) ↦ P k * (x k) ^ 2) ∘
        (fun ω (k : Fin K) ↦ ‖fadingChannelCoeff ρ δ σ (h₀ ω) (w ω) k‖) := by
    ext ω k
    rw [Function.comp_apply, receivedSnr_def]
  have hmT : Measurable (fun (x : Fin K → ℝ) (k : Fin K) ↦ P k * (x k) ^ 2) :=
    Measurable.of_eval fun k ↦ by
      change Measurable fun x : Fin K → ℝ ↦ P k * (x k) ^ 2
      fun_prop
  rw [hcomp]
  exact (HasLaw.mk hmT.aemeasurable
    (map_receivedSnr_amplitudeJointPdf_eq hρ0 hρ1 hδ P σ hP hσ)).comp
    (hasLaw_norm_fadingChannelCoeff hρ0 hρ1 hδ σ hσ hh₀ hw hind)

/-- The received SNR vector `(γ₁, ..., γ_K)` admits a Lebesgue PDF on `Fin K → ℝ`. -/
theorem hasPDF_receivedSnr_fadingChannelCoeff {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (P σ : Fin K → ℝ) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P_meas)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P_meas)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P_meas) :
    HasPDF (fun ω ↦ receivedSnr P (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω))) P_meas volume :=
  hasPDF_of_hasLaw_withDensity (measurable_snrJointPdf ρ δ P σ).ennreal_ofReal.aemeasurable
    (hasLaw_receivedSnr_fadingChannelCoeff hρ0 hρ1 hδ P σ hP hσ hh₀ hw hind)

/-- The canonical PDF of `(γ₁, ..., γ_K)` agrees `volume`-a.e. with `snrJointPdf`
(Lemma 1, Eq. (7), `\label{lemm:pdf}`). -/
theorem pdf_receivedSnr_fadingChannelCoeff_eq {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (P σ : Fin K → ℝ) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P_meas)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P_meas)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P_meas) :
    pdf (fun ω ↦ receivedSnr P (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω))) P_meas volume =ᵐ[volume]
      fun r : Fin K → ℝ ↦ ENNReal.ofReal (snrJointPdf ρ δ P σ r) :=
  pdf_eq_of_hasLaw_withDensity (measurable_snrJointPdf ρ δ P σ).ennreal_ofReal.aemeasurable
    (hasLaw_receivedSnr_fadingChannelCoeff hρ0 hρ1 hδ P σ hP hσ hh₀ hw hind)

/-- The joint SNR PDF `snrJointPdf ρ δ P σ` is Lebesgue integrable on `Fin K → ℝ`. -/
theorem integrable_snrJointPdf {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (P σ : Fin K → ℝ) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) :
    Integrable (snrJointPdf ρ δ P σ) (volume : Measure (Fin K → ℝ)) := by
  have hprob : IsProbabilityMeasure
      (volume.withDensity fun r : Fin K → ℝ ↦ ENNReal.ofReal (snrJointPdf ρ δ P σ r)) := by
    rw [← map_receivedSnr_fadingChannelCoeff_eq_withDensity hρ0 hρ1 hδ P σ hP hσ]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_receivedSnr_fadingChannelCoeff ρ δ P σ).aemeasurable).mpr inferInstance
  exact integrable_of_eq_withDensity rfl (measurable_snrJointPdf ρ δ P σ).aemeasurable
    (ae_of_all _ fun r ↦ snrJointPdf_nonneg hρ0 hρ1 hδ P σ (fun k ↦ (hP k).le) r)

private lemma measureReal_withDensity_ofReal_eq_setIntegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hnn : ∀ x, 0 ≤ f x) {s : Set α} (hs : MeasurableSet s)
    (hint : IntegrableOn f s μ) :
    (μ.withDensity fun x ↦ ENNReal.ofReal (f x)).real s = ∫ x in s, f x ∂μ := by
  rw [measureReal_def, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun x _ ↦ hnn x)]

/-- Total mass of the Lemma 1 joint SNR PDF `snrJointPdf` equals `1`. -/
theorem integral_snrJointPdf_eq_one {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (P σ : Fin K → ℝ) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) :
    ∫ r : Fin K → ℝ, snrJointPdf ρ δ P σ r = 1 := by
  have hlaw := hasLaw_receivedSnr_fadingChannelCoeff hρ0 hρ1 hδ P σ hP hσ
    (hasLaw_fst_canonicalFadingMeasure K) (hasLaw_eval_snd_canonicalFadingMeasure K)
    (iIndepFun_canonicalFadingMeasure K)
  have hprob : IsProbabilityMeasure
      (volume.withDensity fun r : Fin K → ℝ ↦ ENNReal.ofReal (snrJointPdf ρ δ P σ r)) :=
    hlaw.isProbabilityMeasure_iff.mp (isProbabilityMeasure_canonicalFadingMeasure K)
  have hmass :
      (volume.withDensity fun r : Fin K → ℝ ↦ ENNReal.ofReal (snrJointPdf ρ δ P σ r)).real
        Set.univ = 1 := by
    simp [measureReal_def]
  rw [measureReal_withDensity_ofReal_eq_setIntegral
    (fun r ↦ snrJointPdf_nonneg hρ0 hρ1 hδ P σ (fun k ↦ (hP k).le) r)
    MeasurableSet.univ (integrable_snrJointPdf hρ0 hρ1 hδ P σ hP hσ).integrableOn,
    setIntegral_univ] at hmass
  exact hmass

/-! ### 2. Genuine Outage Event Probabilities (Eqs. (5)–(6)) and Fig. 1 Monotonicity in `K` -/

/-- The joint SNR probability over the open-closed hyperrectangle `∏ k, (0, z_k]` equals
`snrJointCdf ρ δ P σ z`. -/
theorem measureReal_receivedSnr_Ioc_eq_snrJointCdf {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (P σ : Fin K → ℝ) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P_meas)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P_meas)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P_meas)
    (z : Fin K → ℝ) :
    P_meas.real {ω | ∀ k : Fin K,
        receivedSnr P (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) k ∈ Set.Ioc (0 : ℝ) (z k)} =
      snrJointCdf ρ δ P σ z := by
  have hlaw := hasLaw_receivedSnr_fadingChannelCoeff hρ0 hρ1 hδ P σ hP hσ hh₀ hw hind
  let B : Set (Fin K → ℝ) := Set.pi Set.univ fun k : Fin K ↦ Set.Ioc (0 : ℝ) (z k)
  have hB : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hev :
      {ω | ∀ k : Fin K,
          receivedSnr P (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) k ∈ Set.Ioc (0 : ℝ) (z k)} =
        {ω | receivedSnr P (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) ∈ B} :=
    Set.ext fun ω ↦ by simp [B]
  rw [hev, hlaw.measureReal_eq (p := fun r ↦ r ∈ B) hB]
  have hmr := measureReal_withDensity_ofReal_eq_setIntegral
    (fun r ↦ snrJointPdf_nonneg hρ0 hρ1 hδ P σ (fun k ↦ (hP k).le) r)
    hB (integrable_snrJointPdf hρ0 hρ1 hδ P σ hP hσ).integrableOn
  change (volume.withDensity fun r ↦ ENNReal.ofReal (snrJointPdf ρ δ P σ r)).real B = _
  rw [hmr, ← snrJointCdf_def]

/-- The lower-orthant probability `P(∀ k, γ_k ≤ z_k)` equals `snrJointCdf ρ δ P σ z` for all
thresholds `z : Fin K → ℝ`. -/
theorem measureReal_receivedSnr_le_eq_snrJointCdf {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (P σ : Fin K → ℝ) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P_meas)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P_meas)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P_meas)
    (z : Fin K → ℝ) :
    P_meas.real {ω | ∀ k : Fin K,
        receivedSnr P (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) k ≤ z k} =
      snrJointCdf ρ δ P σ z := by
  have hlaw := hasLaw_receivedSnr_fadingChannelCoeff hρ0 hρ1 hδ P σ hP hσ hh₀ hw hind
  let B₁ : Set (Fin K → ℝ) := Set.pi Set.univ fun k : Fin K ↦ Set.Iic (z k)
  let B₂ : Set (Fin K → ℝ) := Set.pi Set.univ fun k : Fin K ↦ Set.Ioc (0 : ℝ) (z k)
  have hB₁ : MeasurableSet B₁ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  have hB₂ : MeasurableSet B₂ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hev :
      {ω | ∀ k : Fin K,
          receivedSnr P (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) k ≤ z k} =
        {ω | receivedSnr P (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) ∈ B₁} :=
    Set.ext fun ω ↦ by simp [B₁, Pi.le_def]
  rw [hev, hlaw.measureReal_eq (p := fun r ↦ r ∈ B₁) hB₁]
  have hmr := measureReal_withDensity_ofReal_eq_setIntegral
    (fun r ↦ snrJointPdf_nonneg hρ0 hρ1 hδ P σ (fun k ↦ (hP k).le) r)
    hB₁ (integrable_snrJointPdf hρ0 hρ1 hδ P σ hP hσ).integrableOn
  change (volume.withDensity fun r ↦ ENNReal.ofReal (snrJointPdf ρ δ P σ r)).real B₁ = _
  rw [hmr, snrJointCdf_def, ← integral_indicator hB₁, ← integral_indicator hB₂]
  refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
  by_cases hr₁ : r ∈ B₁
  · by_cases hrpos : ∀ k : Fin K, 0 < r k
    · have hr₂ : r ∈ B₂ := fun k _ ↦ ⟨hrpos k, hr₁ k (mem_univ k)⟩
      rw [indicator_of_mem hr₁, indicator_of_mem hr₂]
    · push Not at hrpos
      obtain ⟨k₀, hk₀⟩ := hrpos
      have hr₂ : r ∉ B₂ := fun h ↦ not_lt.mpr hk₀ (h k₀ (mem_univ k₀)).1
      rw [indicator_of_mem hr₁, indicator_of_notMem hr₂,
        snrJointPdf_eq_zero_of_nonpos ρ δ P σ hk₀]
  · have hr₂ : r ∉ B₂ := fun h ↦ hr₁ fun k hk ↦ (h k hk).2
    rw [indicator_of_notMem hr₁, indicator_of_notMem hr₂]

/-- The strict lower-orthant probability `P(∀ k, γ_k < z_k)` equals `snrJointCdf ρ δ P σ z` for all
thresholds `z : Fin K → ℝ`. -/
theorem measureReal_receivedSnr_lt_eq_snrJointCdf {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (P σ : Fin K → ℝ) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P_meas)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P_meas)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P_meas)
    (z : Fin K → ℝ) :
    P_meas.real {ω | ∀ k : Fin K,
        receivedSnr P (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) k < z k} =
      snrJointCdf ρ δ P σ z := by
  have hlaw := hasLaw_receivedSnr_fadingChannelCoeff hρ0 hρ1 hδ P σ hP hσ hh₀ hw hind
  let B₀ : Set (Fin K → ℝ) := Set.pi Set.univ fun k : Fin K ↦ Set.Iio (z k)
  let B₁ : Set (Fin K → ℝ) := Set.pi Set.univ fun k : Fin K ↦ Set.Iic (z k)
  have hB₀ : MeasurableSet B₀ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Iio
  have hB₁ : MeasurableSet B₁ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  have hev₀ :
      {ω | ∀ k : Fin K,
          receivedSnr P (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) k < z k} =
        {ω | receivedSnr P (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) ∈ B₀} :=
    Set.ext fun ω ↦ by simp [B₀]
  have hev₁ :
      {ω | ∀ k : Fin K,
          receivedSnr P (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) k ≤ z k} =
        {ω | receivedSnr P (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) ∈ B₁} :=
    Set.ext fun ω ↦ by simp [B₁, Pi.le_def]
  have hae : B₀ =ᵐ[volume] B₁ := by
    change B₀ =ᵐ[Measure.pi fun _ : Fin K ↦ (volume : Measure ℝ)] B₁
    exact Measure.pi_Iio_ae_eq_pi_Iic
  rw [hev₀, hlaw.measureReal_eq (p := fun r ↦ r ∈ B₀) hB₀]
  change (volume.withDensity fun r ↦ ENNReal.ofReal (snrJointPdf ρ δ P σ r)).real B₀ = _
  rw [measureReal_withDensity_ofReal_eq_setIntegral
      (fun r ↦ snrJointPdf_nonneg hρ0 hρ1 hδ P σ (fun k ↦ (hP k).le) r)
      hB₀ (integrable_snrJointPdf hρ0 hρ1 hδ P σ hP hσ).integrableOn,
    setIntegral_congr_set hae,
    ← measureReal_withDensity_ofReal_eq_setIntegral
      (fun r ↦ snrJointPdf_nonneg hρ0 hρ1 hδ P σ (fun k ↦ (hP k).le) r)
      hB₁ (integrable_snrJointPdf hρ0 hρ1 hδ P σ hP hσ).integrableOn]
  have hmr₁ := hlaw.measureReal_eq (p := fun r ↦ r ∈ B₁) hB₁
  change P_meas.real {ω | receivedSnr P (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) ∈ B₁} =
    (volume.withDensity fun r ↦ ENNReal.ofReal (snrJointPdf ρ δ P σ r)).real B₁ at hmr₁
  rw [← hmr₁, ← hev₁]
  exact measureReal_receivedSnr_le_eq_snrJointCdf hρ0 hρ1 hδ P σ hP hσ hh₀ hw hind z

/-- **Eqs. (5)–(6) genuine outage probability**: on any probability space carrying jointly
independent `h₀, w₁, ..., w_K ~ CN(0, 1)`, the probability of the `K`-round Type I HARQ mutual
information outage event `{ω | ∀ k, log₂(1 + γ_k(ω)) < R}` equals `outageProb ρ δ P σ R`. -/
theorem measureReal_outageEvent_fadingChannelCoeff_eq_outageProb {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (P σ : Fin K → ℝ) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P_meas)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P_meas)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P_meas)
    (R : ℝ) :
    P_meas.real {ω | ∀ k : Fin K,
        roundMutualInfo (receivedSnr P (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) k) < R} =
      outageProb ρ δ P σ R := by
  have hγ : ∀ ω k, 0 ≤ receivedSnr P (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) k :=
    fun ω k ↦ receivedSnr_nonneg _ k (hP k).le
  rw [outageEvent_eq_snrThreshold_event _ R hγ, outageProb_def]
  exact measureReal_receivedSnr_lt_eq_snrJointCdf hρ0 hρ1 hδ P σ hP hσ hh₀ hw hind
    (fun _ ↦ snrThreshold R)

/-- Monotonicity of `snrJointCdf` in the number of HARQ rounds `K`: adding an extra round
restricts the outage event and therefore cannot increase the joint CDF. -/
theorem snrJointCdf_succ_le {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (P σ z : Fin (K + 1) → ℝ) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) :
    snrJointCdf ρ δ P σ z ≤
      snrJointCdf ρ δ (fun k : Fin K ↦ P k.castSucc) (fun k : Fin K ↦ σ k.castSucc)
        (fun k : Fin K ↦ z k.castSucc) := by
  let P' : Fin K → ℝ := fun k ↦ P k.castSucc
  let σ' : Fin K → ℝ := fun k ↦ σ k.castSucc
  let z' : Fin K → ℝ := fun k ↦ z k.castSucc
  let μ := canonicalFadingMeasure (K + 1)
  let h₀ : ℂ × (Fin (K + 1) → ℂ) → ℂ := Prod.fst
  let w : ℂ × (Fin (K + 1) → ℂ) → Fin (K + 1) → ℂ := Prod.snd
  let w' : ℂ × (Fin (K + 1) → ℂ) → Fin K → ℂ := fun p k ↦ p.2 k.castSucc
  have hh₀ : HasLaw h₀ stdComplexGaussianMeasure μ := hasLaw_fst_canonicalFadingMeasure (K + 1)
  have hw : ∀ k : Fin (K + 1), HasLaw (fun p ↦ w p k) stdComplexGaussianMeasure μ :=
    hasLaw_eval_snd_canonicalFadingMeasure (K + 1)
  have hind : iIndepFun (fun (i : Option (Fin (K + 1))) p ↦ i.elim (h₀ p) (w p)) μ :=
    iIndepFun_canonicalFadingMeasure (K + 1)
  have hw' : ∀ k : Fin K, HasLaw (fun p ↦ w' p k) stdComplexGaussianMeasure μ :=
    fun k ↦ hw k.castSucc
  have hind' : iIndepFun (fun (i : Option (Fin K)) p ↦ i.elim (h₀ p) (w' p)) μ := by
    let f : Option (Fin K) → Option (Fin (K + 1)) := Option.map Fin.castSucc
    have hf : Function.Injective f := Option.map_injective (Fin.castSucc_injective K)
    have hpre := hind.precomp hf
    convert hpre using 2 with i p
    cases i <;> rfl
  rw [← measureReal_receivedSnr_lt_eq_snrJointCdf hρ0 hρ1 hδ P σ hP hσ hh₀ hw hind z,
    ← measureReal_receivedSnr_lt_eq_snrJointCdf hρ0 hρ1 hδ P' σ'
      (fun k ↦ hP k.castSucc) (fun k ↦ hσ k.castSucc) hh₀ hw' hind' z']
  refine measureReal_mono (fun p hp k ↦ ?_)
  have hcast : fadingChannelCoeff ρ δ σ' (h₀ p) (w' p) k =
      fadingChannelCoeff ρ δ σ (h₀ p) (w p) k.castSucc := by
    simp only [fadingChannelCoeff_def, roundDelayExp_eq, Fin.val_castSucc, σ', w']
    rfl
  have hsnr : receivedSnr P' (fadingChannelCoeff ρ δ σ' (h₀ p) (w' p)) k =
      receivedSnr P (fadingChannelCoeff ρ δ σ (h₀ p) (w p)) k.castSucc := by
    rw [receivedSnr_def, receivedSnr_def, hcast]
  rw [hsnr]
  exact hp k.castSucc

/-- **Section IV, Fig. 1 (`\label{fig:1}`)**: Increasing the maximum number of HARQ rounds from
`K` to `K + 1` reduces (non-strictly) the outage probability `P_out(K + 1) ≤ P_out(K)`. -/
theorem outageProb_succ_le {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (P σ : Fin (K + 1) → ℝ) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (R : ℝ) :
    outageProb ρ δ P σ R ≤
      outageProb ρ δ (fun k : Fin K ↦ P k.castSucc) (fun k : Fin K ↦ σ k.castSucc) R := by
  rw [outageProb_def, outageProb_def]
  exact snrJointCdf_succ_le hρ0 hρ1 hδ P σ (fun _ ↦ snrThreshold R) hP hσ

end Papers.arxiv_2209_12784

end
