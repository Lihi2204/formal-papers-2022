module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Daniel Abreu, "Local maxima of white
   noise spectrograms and Gaussian Entire Functions", arXiv:2210.06721,
   https://arxiv.org/abs/2210.06721, DOI: https://doi.org/10.1007/s00041-022-09979-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06721.ChernHessian
public import Papers.arxiv_2210_06721.GaussianJetLaws
public import Papers.arxiv_2210_06721.PlanarKacRice
public import Papers.arxiv_2210_06721.StftBargmannHermite

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Gaussian Weyl–Heisenberg Functions and White-Noise Window STFTs

This module formalizes `L²` white-noise series convergence, Gaussian Weyl–Heisenberg random fields
(Section 5.3), and Short-Time Fourier Transforms with white-noise windows (Section 5.4) from
Luis Daniel Abreu, *Local maxima of white noise spectrograms and Gaussian Entire Functions*
(`arXiv:2210.06721`), under standard Lean axioms only.

## Main declarations

* `Papers.«arxiv-2210.06721».whiteNoiseSeriesLp`,
  `Papers.«arxiv-2210.06721».inner_whiteNoiseSeriesLp`,
  `Papers.«arxiv-2210.06721».integral_whiteNoiseSeriesLp`,
  `Papers.«arxiv-2210.06721».coeFn_whiteNoiseSeriesLp_of_ae_summable`: general `L²` convergence,
  Hilbert inner product, mean-zero, and a.e. series representation over `whiteNoiseMeasure`.
* `Papers.«arxiv-2210.06721».weylHeisenbergPartialSum`,
  `Papers.«arxiv-2210.06721».weylHeisenbergL2`,
  `Papers.«arxiv-2210.06721».inner_weylHeisenbergL2`,
  `Papers.«arxiv-2210.06721».integral_weylHeisenbergL2_mul_conj`,
  `Papers.«arxiv-2210.06721».hasLaw_weylHeisenbergL2_pair`: `L²` construction, covariance kernel
  identity, and proper complex Gaussian law of Gaussian Weyl–Heisenberg functions for arbitrary
  windows `g ∈ L²(ℝ, ℂ)` and Hermite windows `hermiteFunLp r`.
* `Papers.«arxiv-2210.06721».whiteNoiseWindowStft`,
  `Papers.«arxiv-2210.06721».whiteNoiseWindowStft_eq_phase_conj`,
  `Papers.«arxiv-2210.06721».norm_whiteNoiseWindowStft`,
  `Papers.«arxiv-2210.06721».whiteNoiseWindowL2`,
  `Papers.«arxiv-2210.06721».ae_norm_whiteNoiseWindowL2_eq`: STFT with a white-noise window and
  its repaired window–signal modulus swap symmetry.

## Source correspondence

* Section 5.3 (`21136FIN.tex:1364-1399`): `weylHeisenbergPartialSum`, `weylHeisenbergL2`,
  `inner_weylHeisenbergL2`, `integral_weylHeisenbergL2_mul_conj`, `hasLaw_weylHeisenbergL2_pair`,
  `inner_weylHeisenbergL2_hermiteFunZero`, `inner_weylHeisenbergL2_hermiteFunLp`.
* Section 5.4 (`21136FIN.tex:1412-1431`): `whiteNoiseWindowStft`,
  `whiteNoiseWindowStft_eq_phase_conj`, `norm_whiteNoiseWindowStft`, `whiteNoiseWindowL2`,
  `ae_norm_whiteNoiseWindowL2_eq`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open TauCeti TauCeti.Probability
open scoped ComplexConjugate ComplexOrder ENNReal NNReal BigOperators
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2210_06721

/-! ### 1. General `L²` White-Noise Series Infrastructure -/

private lemma memLp_finsetSum {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    (f : ι → α → ℂ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) : MemLp (fun a ↦ ∑ i ∈ s, f i a) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Every white-noise coordinate `a ↦ a k` belongs to `L²(whiteNoiseMeasure)`. -/
theorem memLp_eval_whiteNoiseMeasure (k : ℕ) :
    MemLp (fun a : ℕ → ℂ ↦ a k) 2 whiteNoiseMeasure := by
  have hstd : MemLp (id : ℂ → ℂ) 2 stdComplexGaussianMeasure := by
    have hfin := IsGaussian.memLp_id (properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1) 2 (by simp)
    rw [stdComplexGaussianMeasure_def]
    exact (memLp_map_measure_iff continuous_id.aestronglyMeasurable
      (continuous_apply 0).aemeasurable).mpr
      (hfin.mono (continuous_apply 0).aestronglyMeasurable
        (Filter.Eventually.of_forall fun w ↦ norm_le_pi_norm w 0))
  have hlaw := hasLaw_eval_whiteNoiseMeasure k
  rw [← hlaw.map_eq] at hstd
  exact (memLp_map_measure_iff continuous_id.aestronglyMeasurable hlaw.aemeasurable).mp hstd

private def whiteNoiseCoordLp (k : ℕ) : Lp ℂ 2 whiteNoiseMeasure :=
  (memLp_eval_whiteNoiseMeasure k).toLp (fun a ↦ a k)

private lemma coeFn_whiteNoiseCoordLp (k : ℕ) :
    (⇑(whiteNoiseCoordLp k) : (ℕ → ℂ) → ℂ) =ᵐ[whiteNoiseMeasure] fun a ↦ a k :=
  (memLp_eval_whiteNoiseMeasure k).coeFn_toLp

private lemma inner_whiteNoiseCoordLp (l k : ℕ) :
    ⟪whiteNoiseCoordLp l, whiteNoiseCoordLp k⟫_ℂ = if k = l then 1 else 0 := by
  rw [L2.inner_def, ← integral_eval_mul_conj_eval_whiteNoiseMeasure]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_whiteNoiseCoordLp l, coeFn_whiteNoiseCoordLp k] with a hl hk
  rw [hl, hk, RCLike.inner_apply]

private lemma coeFn_finsetSum_lp {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → Lp ℂ 2 μ) :
    (⇑(∑ i ∈ s, f i) : α → ℂ) =ᵐ[μ] fun a ↦ ∑ i ∈ s, (f i : α → ℂ) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 μ
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with a hadd hsum
    simp only [Pi.add_apply] at hadd; rw [hadd, hsum]

private lemma memLp_whiteNoiseFinSum (c : ℕ → ℂ) (N : ℕ) :
    MemLp (fun a : ℕ → ℂ ↦ ∑ k ∈ Finset.range N, a k * c k) 2 whiteNoiseMeasure :=
  memLp_finsetSum (Finset.range N) (fun k (a : ℕ → ℂ) ↦ a k * c k) fun k _ ↦ by
    have heq : (fun a : ℕ → ℂ ↦ a k * c k) = fun a ↦ c k • a k := funext fun _ ↦ mul_comm _ _
    rw [heq]; exact (memLp_eval_whiteNoiseMeasure k).const_smul (c k)

private lemma toLp_whiteNoiseFinSum_eq (c : ℕ → ℂ) (N : ℕ) :
    (memLp_whiteNoiseFinSum c N).toLp (fun a : ℕ → ℂ ↦ ∑ k ∈ Finset.range N, a k * c k) =
      ∑ k ∈ Finset.range N, c k • whiteNoiseCoordLp k := by
  apply Lp.ext
  have hsmul : ∀ k ∈ Finset.range N,
      (⇑(c k • whiteNoiseCoordLp k) : (ℕ → ℂ) → ℂ) =ᵐ[whiteNoiseMeasure] fun a ↦ a k * c k :=
    fun k _ ↦ by
      filter_upwards [Lp.coeFn_smul (c k) (whiteNoiseCoordLp k),
        coeFn_whiteNoiseCoordLp k] with a hs hc
      rw [hs, Pi.smul_apply, smul_eq_mul, hc, mul_comm]
  filter_upwards [(memLp_whiteNoiseFinSum c N).coeFn_toLp,
    coeFn_finsetSum_lp (Finset.range N) (fun k ↦ c k • whiteNoiseCoordLp k),
    (eventually_all_finset (Finset.range N)).2 hsmul] with a hto hsum hall
  rw [hto, hsum]; exact Finset.sum_congr rfl fun k hk ↦ (hall k hk).symm

private lemma inner_whiteNoiseFinSum_set (s : Finset ℕ) (c d : ℕ → ℂ) :
    ⟪∑ k ∈ s, d k • whiteNoiseCoordLp k, ∑ k ∈ s, c k • whiteNoiseCoordLp k⟫_ℂ =
      ∑ k ∈ s, c k * conj (d k) := by
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_whiteNoiseCoordLp,
    mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [Ne.symm hlk]) (fun h ↦ absurd hk h)]
  simp only [↓reduceIte]

private lemma norm_sq_sub_whiteNoiseFinSum (c : ℕ → ℂ) {N M : ℕ} (hNM : N ≤ M) :
    ‖(∑ k ∈ Finset.range M, c k • whiteNoiseCoordLp k) -
      (∑ k ∈ Finset.range N, c k • whiteNoiseCoordLp k)‖ ^ 2 =
      ∑ k ∈ Finset.Ico N M, ‖c k‖ ^ 2 := by
  rw [show (∑ k ∈ Finset.range M, c k • whiteNoiseCoordLp k) -
      (∑ k ∈ Finset.range N, c k • whiteNoiseCoordLp k) =
      ∑ k ∈ Finset.Ico N M, c k • whiteNoiseCoordLp k by
    rw [← Finset.sum_range_add_sum_Ico _ hNM, add_sub_cancel_left]]
  apply Complex.ofReal_injective
  have h := inner_whiteNoiseFinSum_set (Finset.Ico N M) c c
  rw [inner_self_eq_norm_sq_to_K] at h
  rw [Complex.ofReal_pow, Complex.ofReal_sum]
  exact h.trans (Finset.sum_congr rfl fun k _ ↦ by rw [Complex.mul_conj', Complex.ofReal_pow])

private lemma cauchySeq_whiteNoiseFinSum {c : ℕ → ℂ} (hc : Summable (fun k : ℕ ↦ ‖c k‖ ^ 2)) :
    CauchySeq (fun N : ℕ ↦ ∑ k ∈ Finset.range N, c k • whiteNoiseCoordLp k) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hc.hasSum.tendsto_sum_nat.cauchySeq
    (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨K, fun m hm n hn ↦ ?_⟩
  have hle : ∀ a b : ℕ, K ≤ a → a ≤ b →
      ‖(∑ k ∈ Finset.range b, c k • whiteNoiseCoordLp k) -
        (∑ k ∈ Finset.range a, c k • whiteNoiseCoordLp k)‖ < ε := fun a b ha hab ↦ by
    have hba := hK b (ha.trans hab) a ha
    rw [Real.dist_eq, ← Finset.sum_range_add_sum_Ico _ hab, add_sub_cancel_left,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      ← norm_sq_sub_whiteNoiseFinSum c hab] at hba
    nlinarith [norm_nonneg ((∑ k ∈ Finset.range b, c k • whiteNoiseCoordLp k) -
      (∑ k ∈ Finset.range a, c k • whiteNoiseCoordLp k))]
  rw [dist_eq_norm]
  rcases le_total m n with hmn | hnm
  · rw [norm_sub_rev]; exact hle m n hm hmn
  · exact hle n m hn hnm

/-- `L²` white-noise linear series `lim_{N → ∞} ∑_{k < N} c k • a k` in
`Lp ℂ 2 whiteNoiseMeasure`. -/
def whiteNoiseSeriesLp (c : ℕ → ℂ) : Lp ℂ 2 whiteNoiseMeasure :=
  limUnder atTop (fun N : ℕ ↦ ∑ k ∈ Finset.range N, c k • whiteNoiseCoordLp k)

private lemma tendsto_whiteNoiseSeriesLp {c : ℕ → ℂ} (hc : Summable (fun k : ℕ ↦ ‖c k‖ ^ 2)) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, c k • whiteNoiseCoordLp k) atTop
      (𝓝 (whiteNoiseSeriesLp c)) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_whiteNoiseFinSum hc)
  rw [whiteNoiseSeriesLp, hL.limUnder_eq]; exact hL

/-- Exact Hilbert-space inner product of two `L²` white-noise series `whiteNoiseSeriesLp d` and
`whiteNoiseSeriesLp c`. -/
theorem inner_whiteNoiseSeriesLp {c d : ℕ → ℂ} (hc : Summable (fun k : ℕ ↦ ‖c k‖ ^ 2))
    (hd : Summable (fun k : ℕ ↦ ‖d k‖ ^ 2)) :
    ⟪whiteNoiseSeriesLp d, whiteNoiseSeriesLp c⟫_ℂ = ∑' k : ℕ, c k * conj (d k) :=
  tendsto_nhds_unique
    (Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_whiteNoiseSeriesLp hd) (tendsto_whiteNoiseSeriesLp hc))
    (by
      simp_rw [inner_whiteNoiseFinSum_set]
      exact (summable_mul_conj_of_summable_norm_sq hc hd).hasSum.tendsto_sum_nat)

private lemma integral_norm_le_lp_norm (u : Lp ℂ 2 whiteNoiseMeasure) :
    ∫ a : ℕ → ℂ, ‖(u : (ℕ → ℂ) → ℂ) a‖ ∂whiteNoiseMeasure ≤ ‖u‖ := by
  have hint_eq : ∫ a : ℕ → ℂ, ‖(u : (ℕ → ℂ) → ℂ) a‖ ∂whiteNoiseMeasure =
      (eLpNorm (u : (ℕ → ℂ) → ℂ) 1 whiteNoiseMeasure).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u),
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Lp.aestronglyMeasurable u).norm]
    congr 1; exact lintegral_congr fun a ↦ by rw [← ofReal_norm]
  rw [hint_eq, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))

private lemma tendstoInMeasure_of_tendsto_lp {u : ℕ → Lp ℂ 2 whiteNoiseMeasure}
    {v : Lp ℂ 2 whiteNoiseMeasure} (h : Tendsto u atTop (𝓝 v)) :
    TendstoInMeasure whiteNoiseMeasure (fun N ↦ (u N : (ℕ → ℂ) → ℂ)) atTop
      (v : (ℕ → ℂ) → ℂ) := by
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) ?_
  have hnorm : Tendsto (fun N ↦ ENNReal.ofReal ‖u N - v‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.mp h)
  refine hnorm.congr fun N ↦ ?_
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)

/-- Centered expectation `∫ a, whiteNoiseSeriesLp c a ∂whiteNoiseMeasure = 0` for `ℓ²` `c`. -/
theorem integral_whiteNoiseSeriesLp {c : ℕ → ℂ} (hc : Summable (fun k : ℕ ↦ ‖c k‖ ^ 2)) :
    ∫ a : ℕ → ℂ, (whiteNoiseSeriesLp c : (ℕ → ℂ) → ℂ) a ∂whiteNoiseMeasure = 0 := by
  have hzero : ∀ N : ℕ,
      ∫ a : ℕ → ℂ, ((∑ k ∈ Finset.range N, c k • whiteNoiseCoordLp k :
        Lp ℂ 2 whiteNoiseMeasure) : (ℕ → ℂ) → ℂ) a ∂whiteNoiseMeasure = 0 := fun N ↦ by
    rw [← toLp_whiteNoiseFinSum_eq, integral_congr_ae (memLp_whiteNoiseFinSum c N).coeFn_toLp,
      MeasureTheory.integral_finsetSum _ fun k _ ↦
        (integrable_eval_whiteNoiseMeasure k).mul_const (c k)]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [integral_mul_const, integral_eval_whiteNoiseMeasure k, zero_mul]
  have htend : Tendsto (fun N : ℕ ↦
      ∫ a : ℕ → ℂ, ((∑ k ∈ Finset.range N, c k • whiteNoiseCoordLp k :
        Lp ℂ 2 whiteNoiseMeasure) : (ℕ → ℂ) → ℂ) a ∂whiteNoiseMeasure)
      atTop (𝓝 (∫ a : ℕ → ℂ, (whiteNoiseSeriesLp c : (ℕ → ℂ) → ℂ) a ∂whiteNoiseMeasure)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_whiteNoiseSeriesLp hc))
    let S : Lp ℂ 2 whiteNoiseMeasure := ∑ k ∈ Finset.range N, c k • whiteNoiseCoordLp k
    have heq : (fun a ↦ (S : (ℕ → ℂ) → ℂ) a - (whiteNoiseSeriesLp c : (ℕ → ℂ) → ℂ) a) =ᵐ[
        whiteNoiseMeasure] (⇑(S - whiteNoiseSeriesLp c) : (ℕ → ℂ) → ℂ) :=
      (Lp.coeFn_sub S (whiteNoiseSeriesLp c)).symm
    rw [← integral_sub ((Lp.memLp S).integrable one_le_two)
        ((Lp.memLp (whiteNoiseSeriesLp c)).integrable one_le_two),
      integral_congr_ae heq]
    exact (norm_integral_le_integral_norm _).trans (integral_norm_le_lp_norm _)
  simp_rw [hzero] at htend; exact tendsto_nhds_unique htend tendsto_const_nhds

/-- Almost-everywhere identification of `whiteNoiseSeriesLp c` with the pointwise series
`a ↦ ∑' k, a k * c k` whenever the series converges almost surely. -/
theorem coeFn_whiteNoiseSeriesLp_of_ae_summable {c : ℕ → ℂ}
    (hc : Summable (fun k : ℕ ↦ ‖c k‖ ^ 2))
    (ha_sum : ∀ᵐ a ∂whiteNoiseMeasure, Summable (fun k : ℕ ↦ a k * c k)) :
    (⇑(whiteNoiseSeriesLp c) : (ℕ → ℂ) → ℂ) =ᵐ[whiteNoiseMeasure]
      fun a ↦ ∑' k : ℕ, a k * c k := by
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_lp (tendsto_whiteNoiseSeriesLp hc)).exists_seq_tendsto_ae
  have hfin_ae : ∀ᵐ a ∂whiteNoiseMeasure, ∀ N : ℕ,
      ((∑ k ∈ Finset.range N, c k • whiteNoiseCoordLp k : Lp ℂ 2 whiteNoiseMeasure) :
        (ℕ → ℂ) → ℂ) a = ∑ k ∈ Finset.range N, a k * c k :=
    ae_all_iff.mpr fun N ↦ by
      rw [← toLp_whiteNoiseFinSum_eq]; exact (memLp_whiteNoiseFinSum c N).coeFn_toLp
  filter_upwards [hns_ae, hfin_ae, ha_sum] with a hlim hfin hsum
  exact tendsto_nhds_unique (hlim.congr fun j ↦ hfin (ns j))
    (hsum.hasSum.tendsto_sum_nat.comp hns_mono.tendsto_atTop)

/-! ### 2. Gaussian Weyl–Heisenberg Functions (`Section 5.3`) -/

/-- `L²` membership of the finite Weyl–Heisenberg partial sum for `g ∈ L²(ℝ, ℂ)`. -/
theorem memLp_weylHeisenbergPartialSum (g : Lp ℂ 2 (volume : Measure ℝ)) (N : ℕ) (z : ℂ) :
    MemLp (fun a : ℕ → ℂ ↦ ∑ k ∈ Finset.range N, a k * Gabor.stft g (hermiteFunLp k)
        (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi)) 2 whiteNoiseMeasure :=
  memLp_whiteNoiseFinSum _ N

/-- Finite Hermite partial sum `a ↦ ∑_{k < N} a_k V_g h_k (conj z / √π)` as an element of
`Lp ℂ 2 whiteNoiseMeasure`. -/
def weylHeisenbergPartialSum (g : Lp ℂ 2 (volume : Measure ℝ)) (N : ℕ) (z : ℂ) :
    Lp ℂ 2 whiteNoiseMeasure :=
  (memLp_weylHeisenbergPartialSum g N z).toLp
    (fun a ↦ ∑ k ∈ Finset.range N,
      a k * Gabor.stft g (hermiteFunLp k) (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi))

/-- Unapplied definitional unfolding of `weylHeisenbergPartialSum`. -/
theorem weylHeisenbergPartialSum_def (g : Lp ℂ 2 (volume : Measure ℝ)) (N : ℕ) (z : ℂ) :
    weylHeisenbergPartialSum g N z =
      (memLp_weylHeisenbergPartialSum g N z).toLp
        (fun a ↦ ∑ k ∈ Finset.range N, a k * Gabor.stft g (hermiteFunLp k)
          (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi)) := by rfl

/-- Almost-everywhere representative of `weylHeisenbergPartialSum g N z`. -/
theorem coeFn_weylHeisenbergPartialSum (g : Lp ℂ 2 (volume : Measure ℝ)) (N : ℕ) (z : ℂ) :
    (⇑(weylHeisenbergPartialSum g N z) : (ℕ → ℂ) → ℂ) =ᵐ[whiteNoiseMeasure]
      fun a ↦ ∑ k ∈ Finset.range N, a k * Gabor.stft g (hermiteFunLp k)
        (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi) :=
  (memLp_weylHeisenbergPartialSum g N z).coeFn_toLp

private lemma weylHeisenbergPartialSum_eq_sum (g : Lp ℂ 2 (volume : Measure ℝ)) (N : ℕ) (z : ℂ) :
    weylHeisenbergPartialSum g N z =
      ∑ k ∈ Finset.range N,
        Gabor.stft g (hermiteFunLp k) (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi) •
          whiteNoiseCoordLp k :=
  toLp_whiteNoiseFinSum_eq _ N

/-- The partial sums `weylHeisenbergPartialSum g · z` form a Cauchy sequence in
`Lp ℂ 2 whiteNoiseMeasure` for every window `g ∈ L²(ℝ, ℂ)` and point `z : ℂ`. -/
theorem cauchySeq_weylHeisenbergPartialSum (g : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    CauchySeq (fun N : ℕ ↦ weylHeisenbergPartialSum g N z) := by
  simp_rw [weylHeisenbergPartialSum_eq_sum]
  exact cauchySeq_whiteNoiseFinSum (hasSum_stft_hermiteFunLp_norm_sq g _ _).summable

/-- Gaussian Weyl–Heisenberg random field `V_g W (conj z / √π)` constructed as the `L²` limit of
`weylHeisenbergPartialSum g N z` in `Lp ℂ 2 whiteNoiseMeasure`. -/
def weylHeisenbergL2 (g : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) : Lp ℂ 2 whiteNoiseMeasure :=
  limUnder atTop (fun N : ℕ ↦ weylHeisenbergPartialSum g N z)

/-- Unapplied definitional unfolding of `weylHeisenbergL2`. -/
theorem weylHeisenbergL2_def (g : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    weylHeisenbergL2 g z = limUnder atTop (fun N : ℕ ↦ weylHeisenbergPartialSum g N z) := by rfl

/-- `L²` convergence of `weylHeisenbergPartialSum g N z` to `weylHeisenbergL2 g z`. -/
theorem tendsto_weylHeisenbergPartialSum (g : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    Tendsto (fun N : ℕ ↦ weylHeisenbergPartialSum g N z) atTop (𝓝 (weylHeisenbergL2 g z)) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_weylHeisenbergPartialSum g z)
  rw [weylHeisenbergL2_def, hL.limUnder_eq]; exact hL

private lemma weylHeisenbergL2_eq_whiteNoiseSeriesLp (g : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    weylHeisenbergL2 g z =
      whiteNoiseSeriesLp (fun k ↦
        Gabor.stft g (hermiteFunLp k) (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi)) := by
  simp_rw [weylHeisenbergL2_def, weylHeisenbergPartialSum_eq_sum, whiteNoiseSeriesLp]

/-- Exact Hilbert-space covariance identity
`⟪weylHeisenbergL2 g z', weylHeisenbergL2 g z⟫_ℂ = weylHeisenbergKernel g z z'`. -/
theorem inner_weylHeisenbergL2 (g : Lp ℂ 2 (volume : Measure ℝ)) (z z' : ℂ) :
    ⟪weylHeisenbergL2 g z', weylHeisenbergL2 g z⟫_ℂ = weylHeisenbergKernel g z z' := by
  rw [weylHeisenbergL2_eq_whiteNoiseSeriesLp, weylHeisenbergL2_eq_whiteNoiseSeriesLp,
    inner_whiteNoiseSeriesLp (hasSum_stft_hermiteFunLp_norm_sq g _ _).summable
      (hasSum_stft_hermiteFunLp_norm_sq g _ _).summable, weylHeisenbergKernel_apply]

/-- Bochner-integral covariance identity for the Gaussian Weyl–Heisenberg random field
`weylHeisenbergL2 g`. -/
theorem integral_weylHeisenbergL2_mul_conj (g : Lp ℂ 2 (volume : Measure ℝ)) (z z' : ℂ) :
    ∫ a : ℕ → ℂ, (weylHeisenbergL2 g z : (ℕ → ℂ) → ℂ) a *
        conj ((weylHeisenbergL2 g z' : (ℕ → ℂ) → ℂ) a) ∂whiteNoiseMeasure =
      weylHeisenbergKernel g z z' := by
  rw [← inner_weylHeisenbergL2 g z z', L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp only [RCLike.inner_apply])

private lemma norm_exp_ofReal_mul_I_sub_le (r s : ℝ) :
    ‖Complex.exp ((r : ℂ) * Complex.I) - Complex.exp ((s : ℂ) * Complex.I)‖ ≤ |r - s| := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I)
  have hf : ∀ t : ℝ, HasDerivAt f (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := fun t ↦ by
    simpa [f, mul_comm] using ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp
  simpa [f, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (f := f)
    (C := 1) (fun t _ ↦ (hf t).differentiableAt)
    (fun t _ ↦ by rw [(hf t).deriv, norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I]; simp)
    convex_univ (mem_univ s) (mem_univ r)

/-- For every `g ∈ L²(ℝ, ℂ)` and `z, z' : ℂ`, the pair
`(weylHeisenbergL2 g z, weylHeisenbergL2 g z')` is centered proper complex Gaussian with
covariance matrix `K_g` evaluated at `(z, z')`. -/
theorem hasLaw_weylHeisenbergL2_pair (g : Lp ℂ 2 (volume : Measure ℝ)) (z z' : ℂ) :
    HasLaw
      (fun a : ℕ → ℂ ↦ ![(weylHeisenbergL2 g z : (ℕ → ℂ) → ℂ) a,
        (weylHeisenbergL2 g z' : (ℕ → ℂ) → ℂ) a])
      (properComplexGaussianMeasure 0
        (Matrix.of ![![weylHeisenbergKernel g z z, weylHeisenbergKernel g z z'],
          ![weylHeisenbergKernel g z' z, weylHeisenbergKernel g z' z']]))
      whiteNoiseMeasure := by
  let v : ℕ → Fin 2 → ℂ := fun k ↦
    ![Gabor.stft g (hermiteFunLp k) (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi),
      Gabor.stft g (hermiteFunLp k) (z'.re / Real.sqrt Real.pi) (-z'.im / Real.sqrt Real.pi)]
  have hv_l2 : ∀ i : Fin 2, Summable (fun k : ℕ ↦ ‖v k i‖ ^ 2) := fun i ↦ by
    fin_cases i <;> exact (hasSum_stft_hermiteFunLp_norm_sq g _ _).summable
  let K : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![weylHeisenbergKernel g z z, weylHeisenbergKernel g z z'],
      ![weylHeisenbergKernel g z' z, weylHeisenbergKernel g z' z']]
  have hK_eq : seriesCov v = K := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [seriesCov_apply, K, v, weylHeisenbergKernel_apply]
  let Z : (ℕ → ℂ) → Fin 2 → ℂ := fun a ↦
    ![(weylHeisenbergL2 g z : (ℕ → ℂ) → ℂ) a, (weylHeisenbergL2 g z' : (ℕ → ℂ) → ℂ) a]
  let ZN : ℕ → (ℕ → ℂ) → Fin 2 → ℂ := fun N a i ↦ ∑ k ∈ Finset.range N, a k * v k i
  have hZ_ae : AEMeasurable Z whiteNoiseMeasure :=
    aemeasurable_pi_iff.mpr fun i ↦ by
      fin_cases i
      · exact (Lp.aestronglyMeasurable (weylHeisenbergL2 g z)).aemeasurable
      · exact (Lp.aestronglyMeasurable (weylHeisenbergL2 g z')).aemeasurable
  have hZN_meas : ∀ N : ℕ, Measurable (ZN N) := fun N ↦
    Measurable.of_eval fun i ↦
      Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).mul measurable_const
  refine ⟨hZ_ae, ?_⟩
  let e := complexToRealEuclidean (Fin 2)
  have he_meas : Measurable (e : (Fin 2 → ℂ) → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) :=
    e.continuous.measurable
  let covN : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun N ↦
    Matrix.of fun i j ↦ ∑ k ∈ Finset.range N, v k i * conj (v k j)
  have hcovN_fac : ∀ N : ℕ,
      (Matrix.of fun (i : Fin 2) (k : Fin N) ↦ v k.1 i) *
        (1 : Matrix (Fin N) (Fin N) ℂ) *
        (Matrix.of fun (i : Fin 2) (k : Fin N) ↦ v k.1 i)ᴴ = covN N := fun N ↦ by
    ext i j; rw [Matrix.mul_one]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def,
      covN, Fin.sum_univ_eq_sum_range (fun k ↦ v k i * conj (v k j))]
  have hZN_law : ∀ N : ℕ,
      HasLaw (ZN N) (properComplexGaussianMeasure 0 (covN N)) whiteNoiseMeasure := fun N ↦ by
    have hpi : HasLaw (fun a (k : Fin N) ↦ a k)
        (properComplexGaussianMeasure (0 : Fin N → ℂ) 1) whiteNoiseMeasure := by
      rw [properComplexGaussianMeasure_zero_one_eq_pi (Fin N)]
      exact (iIndepFun_eval_whiteNoiseMeasure.precomp Fin.val_injective).hasLaw_pi
        fun k ↦ hasLaw_eval_whiteNoiseMeasure k.1
    let L : Matrix (Fin 2) (Fin N) ℂ := Matrix.of fun i k ↦ v k.1 i
    have haff := hpi.affine_properComplexGaussianMeasure Matrix.PosSemidef.one L 0
    have hfun : (fun a : ℕ → ℂ ↦ L *ᵥ (fun k : Fin N ↦ a k.1) + 0) = ZN N := by
      funext a i
      simp only [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct, L,
        Matrix.of_apply, ZN, Fin.sum_univ_eq_sum_range (fun k ↦ v k i * a k)]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rwa [hfun, hcovN_fac N, Matrix.mulVec_zero, add_zero] at haff
  have hmap_e : (whiteNoiseMeasure.map Z).map e =
      multivariateGaussian (e 0) (complexGaussianRealCovariance K) := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have hlim_rhs : Tendsto (fun N : ℕ ↦ charFun ((whiteNoiseMeasure.map (ZN N)).map e) t) atTop
        (𝓝 (charFun (multivariateGaussian (e 0) (complexGaussianRealCovariance K)) t)) := by
      have hchar_N : ∀ N : ℕ, charFun ((whiteNoiseMeasure.map (ZN N)).map e) t =
          Complex.exp (↑(⟪t, e 0⟫_ℝ) * Complex.I -
            (t ⬝ᵥ (complexGaussianRealCovariance (covN N)) *ᵥ t : ℝ) / 2) := fun N ↦ by
        rw [(hZN_law N).map_eq, map_complexToRealEuclidean_properComplexGaussianMeasure]
        exact charFun_multivariateGaussian
          ((posSemidef_complexGaussianRealCovariance_iff (covN N)).2
            (hcovN_fac N ▸ Matrix.PosSemidef.one.mul_mul_conjTranspose_same _)) t
      have hchar_lim : charFun (multivariateGaussian (e 0) (complexGaussianRealCovariance K)) t =
          Complex.exp (↑(⟪t, e 0⟫_ℝ) * Complex.I -
            (t ⬝ᵥ (complexGaussianRealCovariance K) *ᵥ t : ℝ) / 2) :=
        hK_eq ▸ charFun_multivariateGaussian
          ((posSemidef_complexGaussianRealCovariance_iff (seriesCov v)).2
            (posSemidef_seriesCov hv_l2)) t
      simp_rw [hchar_N, hchar_lim]
      have hcov_lim : Tendsto covN atTop (𝓝 K) := by
        rw [← hK_eq, seriesCov_def]
        let ofLM : (Fin 2 → Fin 2 → ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
          { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        exact ofLM.continuous_of_finiteDimensional.continuousAt.tendsto.comp
          (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
            (summable_mul_conj_of_summable_norm_sq (hv_l2 i) (hv_l2 j)).hasSum.tendsto_sum_nat)
      let q : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ →ₗ[ℝ] ℝ :=
        { toFun := fun S ↦ t ⬝ᵥ S *ᵥ t
          map_add' := fun S₁ S₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
          map_smul' := fun r S ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
      have hrcov_lim := continuous_complexGaussianRealCovariance.continuousAt.tendsto.comp hcov_lim
      have hq_lim := q.continuous_of_finiteDimensional.continuousAt.tendsto.comp hrcov_lim
      exact Complex.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.sub
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hq_lim).div_const 2))
    have hlim_lhs : Tendsto (fun N : ℕ ↦ charFun ((whiteNoiseMeasure.map (ZN N)).map e) t) atTop
        (𝓝 (charFun ((whiteNoiseMeasure.map Z).map e) t)) := by
      let φ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → ℂ := fun x ↦ Complex.exp (↑⟪x, t⟫_ℝ * Complex.I)
      have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
      have hlhs_N : ∀ N : ℕ, charFun ((whiteNoiseMeasure.map (ZN N)).map e) t =
          ∫ a : ℕ → ℂ, φ (e (ZN N a)) ∂whiteNoiseMeasure := fun N ↦ by
        rw [charFun_apply, Measure.map_map he_meas (hZN_meas N),
          integral_map (he_meas.comp (hZN_meas N)).aemeasurable hφ_cont.aestronglyMeasurable]; rfl
      have hlhs_Z : charFun ((whiteNoiseMeasure.map Z).map e) t =
          ∫ a : ℕ → ℂ, φ (e (Z a)) ∂whiteNoiseMeasure := by
        rw [charFun_apply, AEMeasurable.map_map_of_aemeasurable he_meas.aemeasurable hZ_ae,
          integral_map (he_meas.comp_aemeasurable hZ_ae) hφ_cont.aestronglyMeasurable]; rfl
      simp_rw [hlhs_N, hlhs_Z]; rw [tendsto_iff_norm_sub_tendsto_zero]
      let C : ℝ := ‖t‖ * ‖(e : (Fin 2 → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))‖
      have hC : 0 ≤ C := by dsimp [C]; positivity
      have ht_z := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_weylHeisenbergPartialSum g z)
      have ht_z' := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_weylHeisenbergPartialSum g z')
      have hzero_lim : Tendsto (fun N : ℕ ↦
          C * (‖weylHeisenbergPartialSum g N z - weylHeisenbergL2 g z‖ +
            ‖weylHeisenbergPartialSum g N z' - weylHeisenbergL2 g z'‖)) atTop (𝓝 0) := by
        simpa using (ht_z.add ht_z').const_mul C
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hzero_lim
      have hint_N : Integrable (fun a ↦ φ (e (ZN N a))) whiteNoiseMeasure :=
        Integrable.of_bound
          (hφ_cont.measurable.comp (he_meas.comp (hZN_meas N))).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun _ ↦ by simp [φ, Complex.norm_exp_ofReal_mul_I])
      have hint_Z : Integrable (fun a ↦ φ (e (Z a))) whiteNoiseMeasure :=
        Integrable.of_bound
          (hφ_cont.measurable.comp_aemeasurable
            (he_meas.comp_aemeasurable hZ_ae)).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun _ ↦ by simp [φ, Complex.norm_exp_ofReal_mul_I])
      let d0 : Lp ℂ 2 whiteNoiseMeasure := weylHeisenbergPartialSum g N z - weylHeisenbergL2 g z
      let d1 : Lp ℂ 2 whiteNoiseMeasure := weylHeisenbergPartialSum g N z' - weylHeisenbergL2 g z'
      have hint_d0 : Integrable (fun a ↦ ‖(d0 : (ℕ → ℂ) → ℂ) a‖) whiteNoiseMeasure :=
        ((Lp.memLp d0).integrable one_le_two).norm
      have hint_d1 : Integrable (fun a ↦ ‖(d1 : (ℕ → ℂ) → ℂ) a‖) whiteNoiseMeasure :=
        ((Lp.memLp d1).integrable one_le_two).norm
      rw [← integral_sub hint_N hint_Z]
      calc ‖∫ a, (φ (e (ZN N a)) - φ (e (Z a))) ∂whiteNoiseMeasure‖
          ≤ ∫ a, ‖φ (e (ZN N a)) - φ (e (Z a))‖ ∂whiteNoiseMeasure :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ a, C * (‖(d0 : (ℕ → ℂ) → ℂ) a‖ + ‖(d1 : (ℕ → ℂ) → ℂ) a‖) ∂whiteNoiseMeasure := by
            refine integral_mono_ae (hint_N.sub hint_Z).norm
              ((hint_d0.fun_add hint_d1).const_mul C) ?_
            filter_upwards [coeFn_weylHeisenbergPartialSum g N z,
              coeFn_weylHeisenbergPartialSum g N z',
              Lp.coeFn_sub (weylHeisenbergPartialSum g N z) (weylHeisenbergL2 g z),
              Lp.coeFn_sub (weylHeisenbergPartialSum g N z') (weylHeisenbergL2 g z')]
              with a hz0 hz1 hd0 hd1
            have hsub_ip : ⟪e (ZN N a), t⟫_ℝ - ⟪e (Z a), t⟫_ℝ = ⟪e (ZN N a - Z a), t⟫_ℝ := by
              rw [map_sub, inner_sub_left]
            have hpi_le : ‖ZN N a - Z a‖ ≤
                ‖(d0 : (ℕ → ℂ) → ℂ) a‖ + ‖(d1 : (ℕ → ℂ) → ℂ) a‖ := by
              refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
              fin_cases i
              · simp only [Pi.sub_apply, ZN, Z, v, Fin.mk_zero, Matrix.cons_val_zero]
                rw [hd0, Pi.sub_apply, hz0]; exact le_add_of_nonneg_right (norm_nonneg _)
              · simp only [Pi.sub_apply, ZN, Z, v, Fin.mk_one, Matrix.cons_val_one,
                  Matrix.cons_val_fin_one]
                rw [hd1, Pi.sub_apply, hz1]; exact le_add_of_nonneg_left (norm_nonneg _)
            calc ‖φ (e (ZN N a)) - φ (e (Z a))‖
                ≤ |⟪e (ZN N a - Z a), t⟫_ℝ| := by
                  simpa only [φ, hsub_ip] using
                    norm_exp_ofReal_mul_I_sub_le ⟪e (ZN N a), t⟫_ℝ ⟪e (Z a), t⟫_ℝ
              _ ≤ ‖e (ZN N a - Z a)‖ * ‖t‖ := abs_real_inner_le_norm _ _
              _ ≤ (‖(e : (Fin 2 → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))‖ *
                    ‖ZN N a - Z a‖) * ‖t‖ :=
                  mul_le_mul_of_nonneg_right
                    ((e : (Fin 2 → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)).le_opNorm _)
                    (norm_nonneg _)
              _ ≤ C * (‖(d0 : (ℕ → ℂ) → ℂ) a‖ + ‖(d1 : (ℕ → ℂ) → ℂ) a‖) := by
                  rw [show (‖(e : (Fin 2 → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))‖ *
                      ‖ZN N a - Z a‖) * ‖t‖ = C * ‖ZN N a - Z a‖ by dsimp [C]; ring]
                  exact mul_le_mul_of_nonneg_left hpi_le hC
        _ = C * ((∫ a, ‖(d0 : (ℕ → ℂ) → ℂ) a‖ ∂whiteNoiseMeasure) +
              (∫ a, ‖(d1 : (ℕ → ℂ) → ℂ) a‖ ∂whiteNoiseMeasure)) := by
            rw [integral_const_mul, integral_add hint_d0 hint_d1]
        _ ≤ C * (‖d0‖ + ‖d1‖) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (integral_norm_le_lp_norm d0) (integral_norm_le_lp_norm d1)) hC
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  have hinv := congrArg (Measure.map e.symm) hmap_e
  rw [Measure.map_map e.symm.continuous.measurable he_meas,
    show (⇑e.symm ∘ ⇑e) = id from funext e.symm_apply_apply, Measure.map_id] at hinv
  rw [properComplexGaussianMeasure_def]; exact hinv

/-- Specialization of `inner_weylHeisenbergL2` to the Gaussian window `hermiteFunLp 0`. -/
theorem inner_weylHeisenbergL2_hermiteFunZero (z z' : ℂ) :
    ⟪weylHeisenbergL2 (hermiteFunLp 0) z', weylHeisenbergL2 (hermiteFunLp 0) z⟫_ℂ =
      Complex.exp (Complex.I * ((z.re * z.im - z'.re * z'.im : ℝ) : ℂ)) *
        ((Real.exp (-(‖z‖ ^ 2 + ‖z'‖ ^ 2) / 2) : ℝ) : ℂ) * Complex.exp (z * conj z') := by
  rw [inner_weylHeisenbergL2, weylHeisenbergKernel_hermiteFunZero]

/-- Specialization of `inner_weylHeisenbergL2` to the `r`-th Hermite window `hermiteFunLp r`. -/
theorem inner_weylHeisenbergL2_hermiteFunLp (r : ℕ) (z z' : ℂ) :
    ⟪weylHeisenbergL2 (hermiteFunLp r) z', weylHeisenbergL2 (hermiteFunLp r) z⟫_ℂ =
      Complex.exp (Complex.I * ((z.re * z.im - z'.re * z'.im : ℝ) : ℂ)) *
        ((Real.exp (-(‖z‖ ^ 2 + ‖z'‖ ^ 2) / 2) : ℝ) : ℂ) * Complex.exp (z * conj z') *
        (((Polynomial.genLaguerre ℝ 0 r).eval (‖z - z'‖ ^ 2) : ℝ) : ℂ) := by
  rw [inner_weylHeisenbergL2, weylHeisenbergKernel_hermiteFunLp]

/-! ### 3. Short-Time Fourier Transform with White-Noise Window (`Section 5.4`) -/

/-- Formal STFT of a signal `f ∈ L²(ℝ, ℂ)` with a white-noise window `∑ a_k h_k`:
`V_W f (x, ξ) = ∑' k, conj (a k) * V_{h_k} f (x, ξ)`. -/
def whiteNoiseWindowStft (f : Lp ℂ 2 (volume : Measure ℝ)) (a : ℕ → ℂ) (x ξ : ℝ) : ℂ :=
  ∑' k : ℕ, conj (a k) * Gabor.stft (hermiteFunLp k) f x ξ

/-- Unapplied definitional unfolding of `whiteNoiseWindowStft`. -/
theorem whiteNoiseWindowStft_def (f : Lp ℂ 2 (volume : Measure ℝ)) (a : ℕ → ℂ) :
    whiteNoiseWindowStft f a = fun x ξ ↦
      ∑' k : ℕ, conj (a k) * Gabor.stft (hermiteFunLp k) f x ξ := by rfl

/-- Pointwise evaluation of `whiteNoiseWindowStft`. -/
@[simp, grind =]
theorem whiteNoiseWindowStft_apply (f : Lp ℂ 2 (volume : Measure ℝ)) (a : ℕ → ℂ) (x ξ : ℝ) :
    whiteNoiseWindowStft f a x ξ = ∑' k : ℕ, conj (a k) * Gabor.stft (hermiteFunLp k) f x ξ := by
  rfl

/-- Repaired swap identity relating `whiteNoiseWindowStft` to `whiteNoiseStft`:
`V_W f (x, ξ) = exp(-2π i ξ x) * conj (V_f W (-x, -ξ))`. -/
theorem whiteNoiseWindowStft_eq_phase_conj (f : Lp ℂ 2 (volume : Measure ℝ)) (a : ℕ → ℂ)
    (x ξ : ℝ) :
    whiteNoiseWindowStft f a x ξ =
      Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) *
        conj (whiteNoiseStft f a (-x) (-ξ)) := by
  rw [whiteNoiseWindowStft_apply, whiteNoiseStft_apply]
  change ∑' k : ℕ, conj (a k) * Gabor.stft (hermiteFunLp k) f x ξ =
    Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) *
      Complex.conjCLE (∑' k : ℕ, a k * Gabor.stft f (hermiteFunLp k) (-x) (-ξ))
  rw [Complex.conjCLE.map_tsum, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [stft_swap_symm (hermiteFunLp k) f x ξ, Complex.conjCLE_apply, map_mul]; ring

/-- Repaired modulus swap symmetry for the white-noise window STFT:
`‖V_W f (x, ξ)‖ = ‖V_f W (-x, -ξ)‖`. -/
theorem norm_whiteNoiseWindowStft (f : Lp ℂ 2 (volume : Measure ℝ)) (a : ℕ → ℂ) (x ξ : ℝ) :
    ‖whiteNoiseWindowStft f a x ξ‖ = ‖whiteNoiseStft f a (-x) (-ξ)‖ := by
  rw [whiteNoiseWindowStft_eq_phase_conj, norm_mul, RCLike.norm_conj,
    show -2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ) =
      ((-2 * Real.pi * ξ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- `L²` membership of the finite white-noise window STFT partial sum. -/
theorem memLp_whiteNoiseWindowPartialSum (f : Lp ℂ 2 (volume : Measure ℝ)) (N : ℕ) (z : ℂ) :
    MemLp (fun a : ℕ → ℂ ↦ ∑ k ∈ Finset.range N, conj (a k) * Gabor.stft (hermiteFunLp k) f
        (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi)) 2 whiteNoiseMeasure :=
  memLp_finsetSum (Finset.range N) _ fun k _ ↦ by
    have hconj : MemLp (fun a : ℕ → ℂ ↦ conj (a k)) 2 whiteNoiseMeasure :=
      (memLp_eval_whiteNoiseMeasure k).mono
        (Complex.continuous_conj.measurable.comp (measurable_pi_apply k)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦ by simp only [Complex.norm_conj, le_rfl])
    let c : ℂ :=
      Gabor.stft (hermiteFunLp k) f (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi)
    have heq : (fun a : ℕ → ℂ ↦ conj (a k) * c) = fun a ↦ c • conj (a k) :=
      funext fun _ ↦ mul_comm _ _
    exact heq ▸ hconj.const_smul c

/-- Finite Hermite partial sum `a ↦ ∑_{k < N} conj (a_k) * V_{h_k} f (conj z / √π)` as an element
of `Lp ℂ 2 whiteNoiseMeasure`. -/
def whiteNoiseWindowPartialSum (f : Lp ℂ 2 (volume : Measure ℝ)) (N : ℕ) (z : ℂ) :
    Lp ℂ 2 whiteNoiseMeasure :=
  (memLp_whiteNoiseWindowPartialSum f N z).toLp
    (fun a : ℕ → ℂ ↦ ∑ k ∈ Finset.range N, conj (a k) * Gabor.stft (hermiteFunLp k) f
      (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi))

/-- Unapplied definitional unfolding of `whiteNoiseWindowPartialSum`. -/
theorem whiteNoiseWindowPartialSum_def (f : Lp ℂ 2 (volume : Measure ℝ)) (N : ℕ) (z : ℂ) :
    whiteNoiseWindowPartialSum f N z =
      (memLp_whiteNoiseWindowPartialSum f N z).toLp
        (fun a : ℕ → ℂ ↦ ∑ k ∈ Finset.range N, conj (a k) * Gabor.stft (hermiteFunLp k) f
          (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi)) := by rfl

/-- Almost-everywhere representative of `whiteNoiseWindowPartialSum f N z`. -/
theorem coeFn_whiteNoiseWindowPartialSum (f : Lp ℂ 2 (volume : Measure ℝ)) (N : ℕ) (z : ℂ) :
    (⇑(whiteNoiseWindowPartialSum f N z) : (ℕ → ℂ) → ℂ) =ᵐ[whiteNoiseMeasure]
      fun a ↦ ∑ k ∈ Finset.range N, conj (a k) * Gabor.stft (hermiteFunLp k) f
        (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi) :=
  (memLp_whiteNoiseWindowPartialSum f N z).coeFn_toLp

private def windowSwapPhase (z : ℂ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * ((-z.im / Real.sqrt Real.pi : ℝ) : ℂ) *
    ((z.re / Real.sqrt Real.pi : ℝ) : ℂ))

private lemma norm_windowSwapPhase (z : ℂ) : ‖windowSwapPhase z‖ = 1 := by
  rw [windowSwapPhase,
    show -2 * (Real.pi : ℂ) * Complex.I * ((-z.im / Real.sqrt Real.pi : ℝ) : ℂ) *
        ((z.re / Real.sqrt Real.pi : ℝ) : ℂ) =
      ((-2 * Real.pi * (-z.im / Real.sqrt Real.pi) * (z.re / Real.sqrt Real.pi) : ℝ) : ℂ) *
        Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma coeFn_whiteNoiseWindowPartialSum_eq_phase_conj
    (f : Lp ℂ 2 (volume : Measure ℝ)) (N : ℕ) (z : ℂ) :
    (⇑(whiteNoiseWindowPartialSum f N z) : (ℕ → ℂ) → ℂ) =ᵐ[whiteNoiseMeasure]
      fun a ↦ windowSwapPhase z * conj ((weylHeisenbergPartialSum f N (-z) : (ℕ → ℂ) → ℂ) a) := by
  filter_upwards [coeFn_whiteNoiseWindowPartialSum f N z,
    coeFn_weylHeisenbergPartialSum f N (-z)] with a hw hwh
  rw [hw, hwh, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [stft_swap_symm (hermiteFunLp k) f (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi),
    map_mul, windowSwapPhase]
  simp only [Complex.neg_re, Complex.neg_im, neg_div]; ring

private lemma norm_sub_whiteNoiseWindowPartialSum (f : Lp ℂ 2 (volume : Measure ℝ)) (m n : ℕ)
    (z : ℂ) :
    ‖whiteNoiseWindowPartialSum f m z - whiteNoiseWindowPartialSum f n z‖ =
      ‖weylHeisenbergPartialSum f m (-z) - weylHeisenbergPartialSum f n (-z)‖ := by
  rw [Lp.norm_def, Lp.norm_def]; congr 1
  have hnorm : ∀ᵐ a ∂whiteNoiseMeasure,
      ‖((whiteNoiseWindowPartialSum f m z - whiteNoiseWindowPartialSum f n z :
          Lp ℂ 2 whiteNoiseMeasure) : (ℕ → ℂ) → ℂ) a‖ =
        ‖((weylHeisenbergPartialSum f m (-z) - weylHeisenbergPartialSum f n (-z) :
          Lp ℂ 2 whiteNoiseMeasure) : (ℕ → ℂ) → ℂ) a‖ := by
    filter_upwards
      [Lp.coeFn_sub (whiteNoiseWindowPartialSum f m z) (whiteNoiseWindowPartialSum f n z),
      Lp.coeFn_sub (weylHeisenbergPartialSum f m (-z)) (weylHeisenbergPartialSum f n (-z)),
      coeFn_whiteNoiseWindowPartialSum_eq_phase_conj f m z,
      coeFn_whiteNoiseWindowPartialSum_eq_phase_conj f n z] with a hsub1 hsub2 hm hn
    rw [hsub1, hsub2, Pi.sub_apply, Pi.sub_apply, hm, hn, ← mul_sub, ← map_sub, norm_mul,
      norm_windowSwapPhase, one_mul, RCLike.norm_conj]
  exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) hnorm

/-- The white-noise window partial sums `whiteNoiseWindowPartialSum f · z` form a Cauchy sequence
in `Lp ℂ 2 whiteNoiseMeasure`. -/
theorem cauchySeq_whiteNoiseWindowPartialSum (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    CauchySeq (fun N : ℕ ↦ whiteNoiseWindowPartialSum f N z) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp (cauchySeq_weylHeisenbergPartialSum f (-z)) ε hε
  refine ⟨K, fun m hm n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_whiteNoiseWindowPartialSum]
  simpa [dist_eq_norm] using hK m hm n hn

/-- `L²` random field `V_W f (conj z / √π)` for a deterministic signal `f ∈ L²(ℝ, ℂ)` analyzed
with a white-noise window. -/
def whiteNoiseWindowL2 (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) : Lp ℂ 2 whiteNoiseMeasure :=
  limUnder atTop (fun N : ℕ ↦ whiteNoiseWindowPartialSum f N z)

/-- Unapplied definitional unfolding of `whiteNoiseWindowL2`. -/
theorem whiteNoiseWindowL2_def (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    whiteNoiseWindowL2 f z = limUnder atTop (fun N : ℕ ↦ whiteNoiseWindowPartialSum f N z) := by
  rfl

/-- `L²` convergence of `whiteNoiseWindowPartialSum f N z` to `whiteNoiseWindowL2 f z`. -/
theorem tendsto_whiteNoiseWindowPartialSum (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    Tendsto (fun N : ℕ ↦ whiteNoiseWindowPartialSum f N z) atTop (𝓝 (whiteNoiseWindowL2 f z)) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_whiteNoiseWindowPartialSum f z)
  rw [whiteNoiseWindowL2_def, hL.limUnder_eq]; exact hL

/-- Almost-sure modulus swap symmetry for the `L²` white-noise window random field:
`‖V_W f (conj z / √π)‖ = ‖V_f W (-conj z / √π)‖` almost surely under `whiteNoiseMeasure`. -/
theorem ae_norm_whiteNoiseWindowL2_eq (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    ∀ᵐ a ∂whiteNoiseMeasure,
      ‖(whiteNoiseWindowL2 f z : (ℕ → ℂ) → ℂ) a‖ =
        ‖(weylHeisenbergL2 f (-z) : (ℕ → ℂ) → ℂ) a‖ := by
  obtain ⟨ns, hns_mono, hns_ae1⟩ :=
    (tendstoInMeasure_of_tendsto_lp (tendsto_whiteNoiseWindowPartialSum f z)).exists_seq_tendsto_ae
  obtain ⟨ms, hms_mono, hms_ae2⟩ := (tendstoInMeasure_of_tendsto_lp
    ((tendsto_weylHeisenbergPartialSum f (-z)).comp hns_mono.tendsto_atTop)).exists_seq_tendsto_ae
  have hswap_all : ∀ᵐ a ∂whiteNoiseMeasure, ∀ N : ℕ,
      ‖(whiteNoiseWindowPartialSum f N z : (ℕ → ℂ) → ℂ) a‖ =
        ‖(weylHeisenbergPartialSum f N (-z) : (ℕ → ℂ) → ℂ) a‖ :=
    ae_all_iff.mpr fun N ↦ by
      filter_upwards [coeFn_whiteNoiseWindowPartialSum_eq_phase_conj f N z] with a ha
      rw [ha, norm_mul, norm_windowSwapPhase, one_mul, RCLike.norm_conj]
  filter_upwards [hns_ae1, hms_ae2, hswap_all] with a ha1 ha2 hswap
  exact tendsto_nhds_unique
    (((ha1.comp hms_mono.tendsto_atTop).norm).congr fun j ↦ hswap (ns (ms j))) ha2.norm

end Papers.arxiv_2210_06721
