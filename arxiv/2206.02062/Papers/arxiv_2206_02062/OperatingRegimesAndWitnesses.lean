module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenjie Huang, Yichen Li, Cheng Chen,
   Mohammad Dehghani Soltani, Robert Henderson, Majid Safari, Harald Haas, "Performance Analysis
   of SPAD-Based Optical Wireless Communication with OFDM", arXiv:2206.02062 (v1),
   https://arxiv.org/abs/2206.02062. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02062.OfdmWaveformAndClt
public import Papers.arxiv_2206_02062.PerformanceMetricsAndCapacity

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Operating Regimes, Frequency-Domain Orthogonality, and Joint Non-Vacuity Witnesses

Formalization of the explicit FFT formula, frequency-domain signal/distortion orthogonality,
end-to-end Proposition 4 shot-noise variance, capacity specialization, analytical operating
regimes (Section 4, Figs. 3–6 and 10), and concrete joint non-vacuity witnesses for
*Performance Analysis of SPAD-Based Optical Wireless Communication with OFDM* (`arXiv:2206.02062v1`)
under standard Lean axioms.

## Source correspondence

`SPAD_OFDM.tex` (Section 2, Eq. (19), line 154; Section 3,
Proposition 4, lines 316–395; Section 4, lines 407–503, Table I, Figs. 3–6 and 10).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2206_02062

/-! ### 1. Explicit FFT Formula, Frequency-Domain Orthogonality, and Capacity Specialization -/

section FrequencyDomainAndCapacity

private lemma stdAddChar_neg_natCast_mul {K : ℕ} [NeZero K] (n k : ℕ) :
    ZMod.stdAddChar (-((n : ZMod K) * (k : ZMod K))) =
      Complex.exp (-(2 * Real.pi * Complex.I * n * k / K)) := by
  have hcast : -((n : ZMod K) * (k : ZMod K)) = (((-(n * k : ℤ)) : ℤ) : ZMod K) := by
    push_cast
    rfl
  rw [hcast, ZMod.stdAddChar_coe]
  push_cast
  ring_nf

/-- Explicit exponential-sum evaluation of the OFDM FFT at natural-number indices (Eq. (19)). -/
public theorem ofdmFFT_apply_nat (K : ℕ) [NeZero K] (y : EuclideanSpace ℂ (ZMod K)) (k : ℕ) :
    ofdmFFT K y (k : ZMod K) = (Real.sqrt K : ℂ)⁻¹ *
      ∑ n ∈ Finset.range K, y (n : ZMod K) *
        Complex.exp (-(2 * Real.pi * Complex.I * n * k / K)) := by
  rw [ofdmFFT_apply]
  congr 1
  symm
  refine Finset.sum_bij (fun (n : ℕ) _ ↦ (n : ZMod K)) (fun _ _ ↦ Finset.mem_univ _)
    (fun a ha b hb h ↦ ?_) (fun z _ ↦ ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), by simp⟩)
    (fun n _ ↦ by rw [stdAddChar_neg_natCast_mul])
  rw [Finset.mem_range] at ha hb
  have hval := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval

/-- Frequency-domain signal/distortion orthogonality: if real-valued time-domain signal samples
`x` and distortion-noise samples `wd` are square-integrable and pairwise orthogonal, then their
FFTs are orthogonal on every subcarrier ($\mathbb{E}[X[k] \overline{W_{\mathrm{d}}[k]}] = 0$). -/
public theorem ofdmFFT_signal_distortNoise_orthogonal {K : ℕ} [NeZero K] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {x wd : ZMod K → Ω → ℝ} (hx : ∀ n, MemLp (x n) 2 P) (hwd : ∀ n, MemLp (wd n) 2 P)
    (horth : ∀ n m, ∫ ω, x n ω * wd m ω ∂P = 0) (k : ZMod K) :
    ∫ ω, ofdmFFT K (WithLp.toLp 2 fun n ↦ (x n ω : ℂ)) k *
        starRingEnd ℂ (ofdmFFT K (WithLp.toLp 2 fun n ↦ (wd n ω : ℂ)) k) ∂P = 0 := by
  have hprod : ∀ ω,
      ofdmFFT K (WithLp.toLp 2 fun n ↦ (x n ω : ℂ)) k *
        starRingEnd ℂ (ofdmFFT K (WithLp.toLp 2 fun n ↦ (wd n ω : ℂ)) k) =
      ((Real.sqrt K : ℂ)⁻¹ * (Real.sqrt K : ℂ)⁻¹) *
        ∑ n : ZMod K, ∑ m : ZMod K,
          ((x n ω * wd m ω : ℝ) : ℂ) *
            (ZMod.stdAddChar (-(n * k)) * starRingEnd ℂ (ZMod.stdAddChar (-(m * k)))) := by
    intro ω
    rw [ofdmFFT_apply, ofdmFFT_apply, map_mul, map_inv₀, Complex.conj_ofReal, map_sum,
      mul_mul_mul_comm]
    congr 1
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hint : ∀ n m : ZMod K,
      Integrable (fun ω ↦ ((x n ω * wd m ω : ℝ) : ℂ) *
        (ZMod.stdAddChar (-(n * k)) * starRingEnd ℂ (ZMod.stdAddChar (-(m * k))))) P :=
    fun n m ↦ (((hx n).integrable_mul (hwd m)).ofReal).mul_const _
  have hint_outer : ∀ n ∈ (Finset.univ : Finset (ZMod K)),
      Integrable (fun ω ↦ ∑ m : ZMod K, ((x n ω * wd m ω : ℝ) : ℂ) *
        (ZMod.stdAddChar (-(n * k)) * starRingEnd ℂ (ZMod.stdAddChar (-(m * k))))) P :=
    fun n _ ↦ integrable_finsetSum _ fun m _ ↦ hint n m
  simp_rw [hprod]
  rw [integral_const_mul, integral_finsetSum _ hint_outer]
  have hzero : ∑ n : ZMod K, ∫ ω, ∑ m : ZMod K, ((x n ω * wd m ω : ℝ) : ℂ) *
      (ZMod.stdAddChar (-(n * k)) * starRingEnd ℂ (ZMod.stdAddChar (-(m * k)))) ∂P = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [integral_finsetSum _ fun m _ ↦ hint n m]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [integral_mul_const, integral_complex_ofReal, horth n m, Complex.ofReal_zero, zero_mul]
  rw [hzero, mul_zero]

/-- Frequency-domain signal/distortion orthogonality for the clipped PQ-SPAD Bussgang noise
under jointly bivariate standard Gaussian time-domain samples `(x m, x n)`. -/
public theorem ofdmFFT_spadDistortNoise_orthogonal_of_bivariateGaussian
    {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : ZMod K → Ω → ℝ} {ρ : ZMod K → ZMod K → ℝ}
    {ψ₁ ψ₂ κb κt : ℝ} (hκ : κb ≤ κt) (Ts τd : ℝ) (Na : ℕ)
    (hρ : ∀ m n, ρ m n ∈ Set.Icc (-1 : ℝ) 1)
    (hbiv : ∀ m n, HasLaw (fun ω ↦ (x m ω, x n ω)) (bivariateStdGaussian (ρ m n)) P)
    (k : ZMod K) :
    ∫ ω, ofdmFFT K (WithLp.toLp 2 fun n ↦ (x n ω : ℂ)) k *
        starRingEnd ℂ (ofdmFFT K (WithLp.toLp 2 fun n ↦
          (spadDistortNoise ψ₁ ψ₂ κb κt hκ Ts τd Na (x n ω) : ℂ)) k) ∂P = 0 := by
  have hxLaw : ∀ n, HasLaw (x n) (gaussianReal 0 1) P := fun n ↦ by
    have hfst := (measurePreserving_fst_bivariateStdGaussian (ρ n n)).hasLaw
    have hcomp := hfst.comp (hbiv n n)
    simpa [Function.comp_def] using hcomp
  have hmem_of : ∀ {f : ℝ → ℝ}, Continuous f → MemLp f 2 (gaussianReal 0 1) →
      ∀ n, MemLp (fun ω ↦ f (x n ω)) 2 P := by
    intro f hf_cont hf_mem n
    change MemLp (f ∘ x n) 2 P
    rw [memLp_two_iff_integrable_sq
      (hf_cont.measurable.comp_aemeasurable (hxLaw n).aemeasurable).aestronglyMeasurable]
    exact (integrable_map_measure (hf_cont.pow 2).aestronglyMeasurable
      (hxLaw n).aemeasurable).mp ((hxLaw n).map_eq.symm ▸ hf_mem.integrable_sq)
  have hxMem : ∀ n, MemLp (x n) 2 P :=
    hmem_of continuous_id (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top)
  have hwdMem : ∀ n, MemLp (fun ω ↦ spadDistortNoise ψ₁ ψ₂ κb κt hκ Ts τd Na (x n ω)) 2 P :=
    hmem_of (continuous_spadDistortNoise ψ₁ ψ₂ κb κt hκ Ts τd Na)
      (memLp_two_spadDistortNoise ψ₁ ψ₂ κb κt hκ Ts τd Na)
  have horth : ∀ n m,
      ∫ ω, x n ω * spadDistortNoise ψ₁ ψ₂ κb κt hκ Ts τd Na (x m ω) ∂P = 0 := fun n m ↦ by
    simp_rw [mul_comm (x n _), spadDistortNoise_apply]
    exact bussgang_bivariate_noise_integral_mul (hbiv m n) (hρ m n)
      (memLp_two_spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na)
  exact ofdmFFT_signal_distortNoise_orthogonal hxMem hwdMem horth k

/-- End-to-end closed-form frequency-domain shot-noise variance (Proposition 4): for zero-mean,
pairwise uncorrelated, square-integrable time-domain shot noise whose variance equals the
expectation of `spadCondVar` under standard Gaussian pre-clipping samples, every subcarrier has
frequency-domain shot-noise variance `spadShotNoiseVarClosed`. -/
public theorem ofdmFFT_shotNoise_sq_mean_eq_spadShotNoiseVarClosed {K : ℕ} [NeZero K] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x ws : ZMod K → Ω → ℝ} {ψ₁ ψ₂ κb κt Ts τd : ℝ} {Na : ℕ}
    (hκ : κb ≤ κt) (hTs : Ts ≠ 0) (hNa : 0 < Na)
    (hx : ∀ n, HasLaw (x n) (gaussianReal 0 1) P)
    (hmem : ∀ n, MemLp (ws n) 2 P)
    (hmean : ∀ n, ∫ ω, ws n ω ∂P = 0)
    (huncorr : ∀ n m, n ≠ m → ProbabilityTheory.covariance (ws n) (ws m) P = 0)
    (hcondVar : ∀ n, ProbabilityTheory.variance (ws n) P =
      ∫ ω, spadCondVar ψ₁ ψ₂ κb κt hκ Ts τd Na (x n ω) ∂P) (k : ZMod K) :
    ∫ ω, ‖ofdmFFT K (WithLp.toLp 2 fun n ↦ (ws n ω : ℂ)) k‖ ^ 2 ∂P =
      spadShotNoiseVarClosed ψ₁ ψ₂ κb κt Ts τd Na := by
  refine ofdmFFT_shotNoise_sq_mean_of_eq hmem hmean huncorr (fun n ↦ ?_) k
  rw [hcondVar n]
  change ∫ ω, (spadCondVar ψ₁ ψ₂ κb κt hκ Ts τd Na ∘ x n) ω ∂P = _
  rw [(hx n).integral_comp
      (continuous_spadCondVar ψ₁ ψ₂ κb κt hκ Ts τd Na).measurable.aestronglyMeasurable,
    integral_spadCondVar_eq_spadShotNoiseVarClosed ψ₁ ψ₂ hκ hTs τd hNa]

/-- Frequency-domain distortion-noise variance derived from pairwise independent standard
Gaussian time-domain samples `x`: pairwise uncorrelatedness of `spadDistortNoise ... ∘ x n`
follows from pairwise independence. -/
public theorem ofdmFFT_spadDistortNoise_sq_mean_of_pairwiseIndep {K : ℕ} [NeZero K] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : ZMod K → Ω → ℝ} {ψ₁ ψ₂ κb κt Ts τd : ℝ} {Na : ℕ}
    (hκ : κb ≤ κt) (hNa : 0 < Na)
    (hx : ∀ n, HasLaw (x n) (gaussianReal 0 1) P)
    (hindep : Pairwise fun n m ↦ IndepFun (x n) (x m) P)
    {k : ZMod K} (hk : k ≠ 0) :
    ∫ ω, ‖ofdmFFT K (WithLp.toLp 2 fun n ↦
        (spadDistortNoise ψ₁ ψ₂ κb κt hκ Ts τd Na (x n ω) : ℂ)) k‖ ^ 2 ∂P =
      spadDistortNoiseVar ψ₁ ψ₂ κb κt Ts τd Na := by
  let g := spadDistortNoise ψ₁ ψ₂ κb κt hκ Ts τd Na
  have hg_cont : Continuous g := continuous_spadDistortNoise ψ₁ ψ₂ κb κt hκ Ts τd Na
  have hmem_g : MemLp g 2 (gaussianReal 0 1) :=
    memLp_two_spadDistortNoise ψ₁ ψ₂ κb κt hκ Ts τd Na
  have hmem : ∀ n, MemLp (fun ω ↦ g (x n ω)) 2 P := fun n ↦ by
    change MemLp (g ∘ x n) 2 P
    rw [memLp_two_iff_integrable_sq
      (hg_cont.measurable.comp_aemeasurable (hx n).aemeasurable).aestronglyMeasurable]
    exact (integrable_map_measure (hg_cont.pow 2).aestronglyMeasurable
      (hx n).aemeasurable).mp ((hx n).map_eq.symm ▸ hmem_g.integrable_sq)
  have hmean : ∀ n, ∫ ω, g (x n ω) ∂P = spadMeanClosed ψ₁ ψ₂ κb κt Ts τd Na := fun n ↦ by
    change ∫ ω, (g ∘ x n) ω ∂P = _
    rw [(hx n).integral_comp hg_cont.measurable.aestronglyMeasurable]
    have hsplit : ∀ y : ℝ, g y =
        spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na y -
          spadBussgangGain ψ₁ ψ₂ κb κt hκ Ts τd Na * y := fun y ↦ by
      dsimp [g]; rw [spadDistortNoise_apply]
      change ProbabilityTheory.bussgangNoise (spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na) y = _
      rw [ProbabilityTheory.bussgangNoise_apply, spadBussgangGain_def]
    simp_rw [hsplit]
    have hid_int : Integrable (fun y : ℝ ↦ spadBussgangGain ψ₁ ψ₂ κb κt hκ Ts τd Na * y)
        (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).integrable
        one_le_two).const_mul _
    rw [integral_sub (integrable_spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na) hid_int,
      integral_spadDistort_eq_spadMeanClosed ψ₁ ψ₂ hκ Ts τd hNa,
      integral_const_mul, integral_id_gaussianReal, mul_zero, sub_zero]
  have hvar : ∀ n, ProbabilityTheory.variance (fun ω ↦ g (x n ω)) P =
      spadDistortNoiseVar ψ₁ ψ₂ κb κt Ts τd Na := fun n ↦ by
    rw [← variance_spadDistortNoise_eq ψ₁ ψ₂ hκ Ts τd hNa,
      ProbabilityTheory.variance_eq_integral (hmem n).aemeasurable,
      ProbabilityTheory.variance_eq_integral hmem_g.aemeasurable]
    have hm : ∫ ω, g (x n ω) ∂P = ∫ t, g t ∂(gaussianReal 0 1) :=
      (hx n).integral_comp hg_cont.measurable.aestronglyMeasurable
    let c : ℝ := ∫ t, g t ∂(gaussianReal 0 1)
    rw [hm]
    change ∫ ω, ((fun t : ℝ ↦ (g t - c) ^ 2) ∘ x n) ω ∂P = _
    exact (hx n).integral_comp
      ((hg_cont.sub continuous_const).pow 2).measurable.aestronglyMeasurable
  have huncorr : ∀ n m, n ≠ m →
      ProbabilityTheory.covariance (fun ω ↦ g (x n ω)) (fun ω ↦ g (x m ω)) P = 0 :=
    fun n m hnm ↦ ((hindep hnm).comp hg_cont.measurable hg_cont.measurable).covariance_eq_zero
      (hmem n) (hmem m)
  exact ofdmFFT_distortNoise_sq_mean hmem hmean hvar huncorr hk

/-- End-to-end closed-form frequency-domain shot-noise variance (Proposition 4) derived from
pairwise independent zero-mean time-domain shot-noise samples `ws`. -/
public theorem ofdmFFT_shotNoise_sq_mean_eq_spadShotNoiseVarClosed_of_pairwiseIndep
    {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x ws : ZMod K → Ω → ℝ} {ψ₁ ψ₂ κb κt Ts τd : ℝ} {Na : ℕ}
    (hκ : κb ≤ κt) (hTs : Ts ≠ 0) (hNa : 0 < Na)
    (hx : ∀ n, HasLaw (x n) (gaussianReal 0 1) P)
    (hmem : ∀ n, MemLp (ws n) 2 P)
    (hmean : ∀ n, ∫ ω, ws n ω ∂P = 0)
    (hindep : Pairwise fun n m ↦ IndepFun (ws n) (ws m) P)
    (hcondVar : ∀ n, ProbabilityTheory.variance (ws n) P =
      ∫ ω, spadCondVar ψ₁ ψ₂ κb κt hκ Ts τd Na (x n ω) ∂P) (k : ZMod K) :
    ∫ ω, ‖ofdmFFT K (WithLp.toLp 2 fun n ↦ (ws n ω : ℂ)) k‖ ^ 2 ∂P =
      spadShotNoiseVarClosed ψ₁ ψ₂ κb κt Ts τd Na :=
  ofdmFFT_shotNoise_sq_mean_eq_spadShotNoiseVarClosed hκ hTs hNa hx hmem hmean
    (fun _ _ hnm ↦ (hindep hnm).covariance_eq_zero (hmem _) (hmem _)) hcondVar k

/-- Specialization of the complex-subcarrier Gaussian capacity upper bound (Eq. (57)) to the
DCO-OFDM frequency-domain channel $Y[k] = \alpha X[k] + W[k]$: if `X : Ω → ℂ` satisfies the
subcarrier power budget $\mathbb{E}[\|X\|^2] \le K / (K - 2)$ (`2 < K`) and `W : Ω → ℂ` is
independent circularly symmetric complex Gaussian noise of total variance
$\sigma_{W_{\mathrm{d}}}^2 + \sigma_{W_{\mathrm{s}}}^2 > 0$, then the mutual information
`I(X; α • X + W)` (in nats) is at most
`ENNReal.ofReal (Real.log 2 * ofdmSpectralEfficiencyUpper (ofdmSNR α σWd2 σWs2 K))`. -/
public theorem ofdmSubcarrier_mutualInfo_le_spectralEfficiencyUpper
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X W : Ω → ℂ} (hX2 : MemLp X 2 P) (hindep : IndepFun X W P)
    {α σWd2 σWs2 : ℝ} {K : ℕ} (hK : 2 < K) (hσ : 0 < σWd2 + σWs2)
    (hpow : ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ (K : ℝ) / ((K : ℝ) - 2))
    (hW : P.map (fun ω ↦ complexToR2 (W ω)) =
      multivariateGaussian 0 (((σWd2 + σWs2) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) :
    InformationTheory.mutualInfoRV X (fun ω ↦ (α : ℂ) * X ω + W ω) P ≤
      ENNReal.ofReal (Real.log 2 * ofdmSpectralEfficiencyUpper (ofdmSNR α σWd2 σWs2 K)) := by
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hK2 : 0 < (K : ℝ) - 2 := by
    have : (2 : ℝ) < K := by exact_mod_cast hK
    linarith
  have hP : 0 ≤ (K : ℝ) / ((K : ℝ) - 2) := by positivity
  rw [ofdmSNR_def]
  exact complexSubcarrier_scaled_mutualInfo_le_ofdmSpectralEfficiencyUpper
    hX2 hindep α hP hσ hpow hW

/-- Bit-rate specialization of `ofdmSubcarrier_mutualInfo_le_spectralEfficiencyUpper` (Eq. (57)):
under the hypotheses above, `I(X; α • X + W).toReal / Real.log 2 ≤ ofdmSpectralEfficiencyUpper
(ofdmSNR α σWd2 σWs2 K)`. -/
public theorem ofdmSubcarrier_toReal_mutualInfo_le_spectralEfficiencyUpper
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X W : Ω → ℂ} (hX2 : MemLp X 2 P) (hindep : IndepFun X W P)
    {α σWd2 σWs2 : ℝ} {K : ℕ} (hK : 2 < K) (hσ : 0 < σWd2 + σWs2)
    (hpow : ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ (K : ℝ) / ((K : ℝ) - 2))
    (hW : P.map (fun ω ↦ complexToR2 (W ω)) =
      multivariateGaussian 0 (((σWd2 + σWs2) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) :
    (InformationTheory.mutualInfoRV X (fun ω ↦ (α : ℂ) * X ω + W ω) P).toReal / Real.log 2 ≤
      ofdmSpectralEfficiencyUpper (ofdmSNR α σWd2 σWs2 K) := by
  have hmi := ofdmSubcarrier_mutualInfo_le_spectralEfficiencyUpper (α := α) hX2 hindep hK hσ hpow hW
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hK2 : 0 < (K : ℝ) - 2 := by
    have : (2 : ℝ) < K := by exact_mod_cast hK
    linarith
  have hsnr_nn : 0 ≤ ofdmSNR α σWd2 σWs2 K := by rw [ofdmSNR_def]; positivity
  have htoReal : (InformationTheory.mutualInfoRV X (fun ω ↦ (α : ℂ) * X ω + W ω) P).toReal ≤
      Real.log 2 * ofdmSpectralEfficiencyUpper (ofdmSNR α σWd2 σWs2 K) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmi
    have hnn : 0 ≤ Real.log 2 * ofdmSpectralEfficiencyUpper (ofdmSNR α σWd2 σWs2 K) := by
      have hlog : 0 ≤ ofdmSpectralEfficiencyUpper (ofdmSNR α σWd2 σWs2 K) := by
        rw [ofdmSpectralEfficiencyUpper_def]
        exact Real.logb_nonneg one_lt_two (by linarith)
      exact mul_nonneg (Real.log_pos one_lt_two).le hlog
    rwa [ENNReal.toReal_ofReal hnn] at h1
  exact (div_le_iff₀' (Real.log_pos one_lt_two)).mpr htoReal

end FrequencyDomainAndCapacity

/-! ### 2. Analytical Operating Regimes (Section 4, Figs. 3–6 and 10) -/

section OperatingRegimes

/-- Negative Bussgang gain in the fully paralyzed operating regime (Regime 3): when the minimum
clipped incident photon rate exceeds $N_{\mathrm{a}} / \tau_{\mathrm{d}}$, $\alpha < 0$. -/
public theorem spadGainClosed_neg_of_paralyzed {ψ₁ ψ₂ κb κt Ts τd : ℝ} {Na : ℕ}
    (hκ : κb < κt) (hψ₁ : 0 < ψ₁) (hTs : 0 < Ts) (hτ : 0 < τd) (hNa : 0 < Na)
    (hpar : (Na : ℝ) / τd < ψ₁ * κb + ψ₂) :
    spadGainClosed ψ₁ ψ₂ κb κt Ts τd Na < 0 := by
  have hNaR : (0 : ℝ) < Na := Nat.cast_pos.mpr hNa
  rw [← spadBussgangGain_eq_spadGainClosed ψ₁ ψ₂ hκ.le Ts τd hNa,
    spadBussgangGain_eq_integral_deriv]
  have hneg_pos : ∀ x ∈ Set.Icc κb κt,
      0 < -(ψ₁ * Ts * (1 - (ψ₁ * x + ψ₂) * τd / Na) *
        Real.exp (-((ψ₁ * x + ψ₂) * τd / Na)) * stdGaussPDF x) := by
    intro x hx
    have hrate_gt : (Na : ℝ) / τd < ψ₁ * x + ψ₂ := by nlinarith [hx.1]
    have hdiv_gt : 1 < (ψ₁ * x + ψ₂) * τd / Na := by
      rw [one_lt_div hNaR]
      exact (div_lt_iff₀ hτ).mp hrate_gt
    have hfac : 0 < (ψ₁ * x + ψ₂) * τd / Na - 1 := by linarith
    have hpdf : 0 < stdGaussPDF x := by rw [stdGaussPDF_eq]; positivity
    have hrew : -(ψ₁ * Ts * (1 - (ψ₁ * x + ψ₂) * τd / Na) *
        Real.exp (-((ψ₁ * x + ψ₂) * τd / Na)) * stdGaussPDF x) =
        ψ₁ * Ts * ((ψ₁ * x + ψ₂) * τd / Na - 1) *
          Real.exp (-((ψ₁ * x + ψ₂) * τd / Na)) * stdGaussPDF x := by ring
    rw [hrew]
    positivity
  have hcont : Continuous (fun x : ℝ ↦
      -(ψ₁ * Ts * (1 - (ψ₁ * x + ψ₂) * τd / Na) *
        Real.exp (-((ψ₁ * x + ψ₂) * τd / Na)) * stdGaussPDF x)) := by
    simp_rw [stdGaussPDF_eq]
    fun_prop
  have hint_pos : 0 < ∫ x in κb..κt,
      -(ψ₁ * Ts * (1 - (ψ₁ * x + ψ₂) * τd / Na) *
        Real.exp (-((ψ₁ * x + ψ₂) * τd / Na)) * stdGaussPDF x) :=
    intervalIntegral.integral_pos hκ hcont.continuousOn
      (fun x hx ↦ (hneg_pos x (Set.Ioc_subset_Icc_self hx)).le)
      ⟨κb, left_mem_Icc.mpr hκ.le, hneg_pos κb (left_mem_Icc.mpr hκ.le)⟩
  rw [intervalIntegral.integral_neg] at hint_pos
  linarith

private lemma tendsto_pqArraySpadMean_affine {a b Ts τd : ℝ} {Na : ℕ}
    (ha : 0 < a) (hτ : 0 < τd) (hNa : 0 < Na) :
    Tendsto (fun cs : ℝ ↦ pqArraySpadMean (cs * a + b) Ts τd Na) atTop (𝓝 0) := by
  have hNaR : (0 : ℝ) < Na := Nat.cast_pos.mpr hNa
  have hlin : Tendsto (fun cs : ℝ ↦ (cs * a + b) * τd / Na) atTop atTop := by
    have h1 : Tendsto (fun cs : ℝ ↦ cs * (a * τd / Na) + b * τd / Na) atTop atTop :=
      (tendsto_id.atTop_mul_const (by positivity : 0 < a * τd / Na)).atTop_add tendsto_const_nhds
    exact h1.congr fun cs ↦ by ring
  have hbase : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hmul : Tendsto (fun cs : ℝ ↦
      ((Na : ℝ) * Ts / τd) * (((cs * a + b) * τd / Na) *
        Real.exp (-((cs * a + b) * τd / Na)))) atTop (𝓝 0) := by
    simpa using (hbase.comp hlin).const_mul ((Na : ℝ) * Ts / τd)
  refine hmul.congr fun cs ↦ ?_
  rw [pqArraySpadMean_def]
  field_simp [hτ.ne', hNaR.ne']

private lemma tendsto_spadW_atTop {pMin pMax κb κt cn Ts τd : ℝ} {Na : ℕ}
    (hκ : κb < κt) (hpMin : 0 ≤ pMin) (hp : pMin < pMax)
    (hcn : 0 ≤ cn) (hTs : 0 < Ts) (hτ : 0 < τd) (hNa : 0 < Na) :
    Tendsto (fun cs ↦ spadW (spadCoeffPsi1 cs (txScale pMin pMax κb κt))
      (spadCoeffPsi2 cs (txBias pMin pMax κb κt) cn) κb κt Ts τd Na) atTop (𝓝 0) := by
  set δ := txScale pMin pMax κb κt
  set pBias := txBias pMin pMax κb κt
  have hδ : 0 < δ := by
    dsimp [δ]
    rw [txScale_def]
    exact div_pos (sub_pos.mpr hp) (sub_pos.mpr hκ)
  have hlin_eq : ∀ cs x : ℝ,
      spadCoeffPsi1 cs δ * x + spadCoeffPsi2 cs pBias cn = cs * (δ * x + pBias) + cn :=
        fun cs x ↦ by
    rw [spadCoeffPsi1_def, spadCoeffPsi2_def]
    ring
  have hpos_x : ∀ x ∈ Set.Ioc κb κt, 0 < δ * x + pBias := fun x hx ↦ by
    have hb : δ * κb + pBias = pMin := txScale_mul_bot_add_txBias hκ.ne
    nlinarith [hx.1, hδ, hpMin, hb]
  let F : ℝ → ℝ → ℝ := fun cs x ↦
    x * spadDistortCore (spadCoeffPsi1 cs δ) (spadCoeffPsi2 cs pBias cn) Ts τd Na x *
      stdGaussPDF x
  let bound : ℝ → ℝ := fun x ↦
    |x| * ((Na : ℝ) * Ts / (Real.exp 1 * τd)) * stdGaussPDF x
  have hF_meas : ∀ᶠ cs : ℝ in atTop,
      AEStronglyMeasurable (F cs) (volume.restrict (Set.Ioc κb κt)) :=
    Eventually.of_forall fun cs ↦ by
      have hcont : Continuous (F cs) := by
        dsimp [F]
        simp_rw [stdGaussPDF_eq]
        fun_prop
      exact hcont.aestronglyMeasurable
  have hbound_int : Integrable bound (volume.restrict (Set.Ioc κb κt)) := by
    have hcont : Continuous bound := by
      dsimp [bound]
      simp_rw [stdGaussPDF_eq]
      fun_prop
    exact (hcont.intervalIntegrable κb κt).1
  have hF_bound : ∀ᶠ cs : ℝ in atTop,
      ∀ᵐ x ∂(volume.restrict (Set.Ioc κb κt)), ‖F cs x‖ ≤ bound x := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with cs hcs
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hrate_nn : 0 ≤ cs * (δ * x + pBias) + cn := by
      have hxpos := hpos_x x hx
      positivity
    have hcore_eq :
        spadDistortCore (spadCoeffPsi1 cs δ) (spadCoeffPsi2 cs pBias cn) Ts τd Na x =
          pqArraySpadMean (cs * (δ * x + pBias) + cn) Ts τd Na := by
      rw [spadDistortCore_apply, pqArraySpadMean_def, hlin_eq]
    have hcore_nn :
        0 ≤ spadDistortCore (spadCoeffPsi1 cs δ) (spadCoeffPsi2 cs pBias cn) Ts τd Na x := by
      rw [hcore_eq, pqArraySpadMean_def]
      positivity
    have hcore_le :
        spadDistortCore (spadCoeffPsi1 cs δ) (spadCoeffPsi2 cs pBias cn) Ts τd Na x ≤
          (Na : ℝ) * Ts / (Real.exp 1 * τd) := by
      rw [hcore_eq]
      exact pqArraySpadMean_le_peak _ hTs hτ hNa
    have hpdf_nn : 0 ≤ stdGaussPDF x := by rw [stdGaussPDF_eq]; positivity
    change ‖x * spadDistortCore (spadCoeffPsi1 cs δ) (spadCoeffPsi2 cs pBias cn) Ts τd Na x *
        stdGaussPDF x‖ ≤ |x| * ((Na : ℝ) * Ts / (Real.exp 1 * τd)) * stdGaussPDF x
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hcore_nn, abs_of_nonneg hpdf_nn]
    gcongr
  have hF_lim : ∀ᵐ x ∂(volume.restrict (Set.Ioc κb κt)),
      Tendsto (fun cs ↦ F cs x) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hlim_core :
        Tendsto (fun cs ↦
          spadDistortCore (spadCoeffPsi1 cs δ) (spadCoeffPsi2 cs pBias cn) Ts τd Na x)
          atTop (𝓝 0) := by
      refine (tendsto_pqArraySpadMean_affine (b := cn) (Ts := Ts)
        (hpos_x x hx) hτ hNa).congr fun cs ↦ ?_
      rw [spadDistortCore_apply, pqArraySpadMean_def, hlin_eq]
    have hlim := (hlim_core.const_mul x).mul_const (stdGaussPDF x)
    simpa [F] using hlim
  have hdom := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    bound hF_meas hF_bound hbound_int hF_lim
  simp only [integral_zero] at hdom
  refine hdom.congr fun cs ↦ ?_
  rw [spadW_def, intervalIntegral.integral_of_le hκ.le]

private lemma spadGainClosed_eq_boundary_add_spadW {pMin pMax κb κt cn Ts τd : ℝ} {Na : ℕ}
    (hκ : κb < κt) (hNa : 0 < Na) (cs : ℝ) :
    spadGainClosed (spadCoeffPsi1 cs (txScale pMin pMax κb κt))
        (spadCoeffPsi2 cs (txBias pMin pMax κb κt) cn) κb κt Ts τd Na =
      pqArraySpadMean (cs * pMax + cn) Ts τd Na * stdGaussPDF κt -
        pqArraySpadMean (cs * pMin + cn) Ts τd Na * stdGaussPDF κb +
        spadW (spadCoeffPsi1 cs (txScale pMin pMax κb κt))
          (spadCoeffPsi2 cs (txBias pMin pMax κb κt) cn) κb κt Ts τd Na := by
  have hb : txScale pMin pMax κb κt * κb + txBias pMin pMax κb κt = pMin :=
    txScale_mul_bot_add_txBias hκ.ne
  have ht : txScale pMin pMax κb κt * κt + txBias pMin pMax κb κt = pMax :=
    txScale_mul_top_add_txBias hκ.ne
  have hψb : spadCoeffPsi1 cs (txScale pMin pMax κb κt) * κb +
      spadCoeffPsi2 cs (txBias pMin pMax κb κt) cn = cs * pMin + cn := by
    rw [spadCoeffPsi1_def, spadCoeffPsi2_def]; linear_combination cs * hb
  have hψt : spadCoeffPsi1 cs (txScale pMin pMax κb κt) * κt +
      spadCoeffPsi2 cs (txBias pMin pMax κb κt) cn = cs * pMax + cn := by
    rw [spadCoeffPsi1_def, spadCoeffPsi2_def]; linear_combination cs * ht
  have hterm (lam κ : ℝ) :
      lam * Ts / Real.sqrt (2 * Real.pi) * Real.exp (-(lam * τd / Na) - 1 / 2 * κ ^ 2) =
        pqArraySpadMean lam Ts τd Na * stdGaussPDF κ := by
    rw [pqArraySpadMean_def, stdGaussPDF_eq,
      show -(lam * τd / Na) - 1 / 2 * κ ^ 2 = -(lam * τd / Na) + (-κ ^ 2 / 2) by ring,
      Real.exp_add]
    ring
  rw [← spadBussgangGain_eq_spadGainClosed _ _ hκ.le Ts τd hNa,
    spadBussgangGain_eq_add_spadW, hψb, hψt, hterm _ κt, hterm _ κb]

/-- High-power asymptotic limit of the Bussgang linear gain when $P_{\min} = 0$ (Regime 4): as
$\mathcal{C}_{\mathrm{s}} \to \infty$, $\alpha \to -\mathcal{C}_{\mathrm{n}} T_{\mathrm{s}}
\exp(-\mathcal{C}_{\mathrm{n}} \tau_{\mathrm{d}} / N_{\mathrm{a}}) f(\kappa_{\mathrm{b}})$. -/
public theorem tendsto_spadGainClosed_atTop_pMin_zero {pMax κb κt cn Ts τd : ℝ} {Na : ℕ}
    (hκ : κb < κt) (hpMax : 0 < pMax) (hcn : 0 ≤ cn)
    (hTs : 0 < Ts) (hτ : 0 < τd) (hNa : 0 < Na) :
    Tendsto (fun cs ↦ spadGainClosed (spadCoeffPsi1 cs (txScale 0 pMax κb κt))
      (spadCoeffPsi2 cs (txBias 0 pMax κb κt) cn) κb κt Ts τd Na) atTop
      (𝓝 (-(cn * Ts * Real.exp (-(cn * τd / Na)) * stdGaussPDF κb))) := by
  have ht_lim : Tendsto (fun cs ↦ pqArraySpadMean (cs * pMax + cn) Ts τd Na * stdGaussPDF κt)
      atTop (𝓝 0) := by
    simpa using (tendsto_pqArraySpadMean_affine hpMax hτ hNa).mul_const (stdGaussPDF κt)
  have hW_lim := tendsto_spadW_atTop hκ le_rfl hpMax hcn hTs hτ hNa
  have hcomb := (ht_lim.sub_const (pqArraySpadMean cn Ts τd Na * stdGaussPDF κb)).add hW_lim
  rw [zero_sub, add_zero] at hcomb
  rw [← show pqArraySpadMean cn Ts τd Na * stdGaussPDF κb =
      cn * Ts * Real.exp (-(cn * τd / Na)) * stdGaussPDF κb by rw [pqArraySpadMean_def]]
  refine hcomb.congr fun cs ↦ ?_
  rw [spadGainClosed_eq_boundary_add_spadW hκ hNa cs, mul_zero, zero_add]

/-- High-power asymptotic limit of the Bussgang linear gain when $P_{\min} > 0$ (Regime 4): as
$\mathcal{C}_{\mathrm{s}} \to \infty$, $\alpha \to 0$. -/
public theorem tendsto_spadGainClosed_atTop_pMin_pos {pMin pMax κb κt cn Ts τd : ℝ} {Na : ℕ}
    (hκ : κb < κt) (hpMin : 0 < pMin) (hp : pMin < pMax) (hcn : 0 ≤ cn)
    (hTs : 0 < Ts) (hτ : 0 < τd) (hNa : 0 < Na) :
    Tendsto (fun cs ↦ spadGainClosed (spadCoeffPsi1 cs (txScale pMin pMax κb κt))
      (spadCoeffPsi2 cs (txBias pMin pMax κb κt) cn) κb κt Ts τd Na) atTop (𝓝 0) := by
  have hpMax : 0 < pMax := hpMin.trans hp
  have ht_lim : Tendsto (fun cs ↦ pqArraySpadMean (cs * pMax + cn) Ts τd Na * stdGaussPDF κt)
      atTop (𝓝 0) := by
    simpa using (tendsto_pqArraySpadMean_affine hpMax hτ hNa).mul_const (stdGaussPDF κt)
  have hb_lim : Tendsto (fun cs ↦ pqArraySpadMean (cs * pMin + cn) Ts τd Na * stdGaussPDF κb)
      atTop (𝓝 0) := by
    simpa using (tendsto_pqArraySpadMean_affine hpMin hτ hNa).mul_const (stdGaussPDF κb)
  have hW_lim := tendsto_spadW_atTop hκ hpMin.le hp hcn hTs hτ hNa
  have hcomb := (ht_lim.sub hb_lim).add hW_lim
  simp only [sub_zero, add_zero] at hcomb
  refine hcomb.congr fun cs ↦ ?_
  rw [spadGainClosed_eq_boundary_add_spadW hκ hNa cs]

/-- Existence of a high-power channel loss $\zeta > 5 \times 10^{-5}$ at which the Table I
benchmark Bussgang gain becomes strictly negative (saturation folding regime). -/
public theorem exists_benchmarkGain_neg :
    ∃ ζ > (5e-5 : ℝ),
      spadGainClosed (benchmarkPsi1 ζ) (benchmarkPsi2 ζ) benchmarkTransmitter.κb
        benchmarkTransmitter.κt benchmarkSpadReceiver.sampleDuration
        benchmarkSpadReceiver.deadTime benchmarkSpadReceiver.arraySize < 0 := by
  set c0 : ℝ := 0.35 * (1 + 0.0075 + 0.025) / benchmarkPhotonEnergy
  set cn0 : ℝ := (5e5 + 0.35 * 1e-8 / benchmarkPhotonEnergy) * (1 + 0.0075 + 0.025)
  have hc0 : 0 < c0 := by dsimp [c0]; rw [benchmarkPhotonEnergy_def]; positivity
  have hcn0 : 0 < cn0 := by dsimp [cn0]; rw [benchmarkPhotonEnergy_def]; positivity
  have hlim_cs := tendsto_spadGainClosed_atTop_pMin_zero
    (pMax := (0.01 : ℝ)) (κb := (-3 : ℝ)) (κt := (3 : ℝ)) (cn := cn0)
    (Ts := (2e-8 : ℝ)) (τd := (1e-8 : ℝ)) (Na := 8192)
    (by norm_num) (by norm_num) hcn0.le (by norm_num) (by norm_num) (by norm_num)
  have hlim_ζ := hlim_cs.comp (tendsto_id.const_mul_atTop hc0)
  have hL_neg : -(cn0 * (2e-8 : ℝ) * Real.exp (-(cn0 * (1e-8 : ℝ) / (8192 : ℕ))) *
      stdGaussPDF (-3)) < 0 := by
    have hpdf : 0 < stdGaussPDF (-3) := by rw [stdGaussPDF_eq]; positivity
    have hpos : 0 < cn0 * (2e-8 : ℝ) * Real.exp (-(cn0 * (1e-8 : ℝ) / (8192 : ℕ))) *
        stdGaussPDF (-3) := by positivity
    linarith
  have hev : ∀ᶠ ζ in atTop,
      spadGainClosed (spadCoeffPsi1 (c0 * ζ) (txScale 0 0.01 (-3) 3))
        (spadCoeffPsi2 (c0 * ζ) (txBias 0 0.01 (-3) 3) cn0) (-3) 3 2e-8 1e-8 8192 < 0 :=
    hlim_ζ.eventually (Iio_mem_nhds hL_neg)
  obtain ⟨ζ₀, hζ₀⟩ := eventually_atTop.mp hev
  refine ⟨max ζ₀ 1, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  have hlt := hζ₀ (max ζ₀ 1) (le_max_left _ _)
  have hψ₁ : benchmarkPsi1 (max ζ₀ 1) =
      spadCoeffPsi1 (c0 * max ζ₀ 1) (txScale 0 0.01 (-3) 3) := by
    rw [benchmarkPsi1_def, benchmarkTransmitter_def, benchmarkSpadReceiver_def]
    dsimp only [c0]
    rw [spadCoeffPsi1_def, spadCoeffPsi1_def, signalCoeffCs_def]
    ring
  have hψ₂ : benchmarkPsi2 (max ζ₀ 1) =
      spadCoeffPsi2 (c0 * max ζ₀ 1) (txBias 0 0.01 (-3) 3) cn0 := by
    rw [benchmarkPsi2_def, benchmarkTransmitter_def, benchmarkSpadReceiver_def]
    dsimp only [c0, cn0]
    rw [spadCoeffPsi2_def, spadCoeffPsi2_def, signalCoeffCs_def, noiseCoeffCn_def]
    ring
  rw [hψ₁, hψ₂, benchmarkTransmitter_def, benchmarkSpadReceiver_def]
  exact hlt

/-- Existence of a positive zero-crossing $\zeta > 0$ at which the Table I benchmark Bussgang
linear gain vanishes ($\alpha(\zeta) = 0$), marking the saturation-induced SNR notch. -/
public theorem exists_benchmarkGain_eq_zero :
    ∃ ζ > (0 : ℝ),
      spadGainClosed (benchmarkPsi1 ζ) (benchmarkPsi2 ζ) benchmarkTransmitter.κb
        benchmarkTransmitter.κt benchmarkSpadReceiver.sampleDuration
        benchmarkSpadReceiver.deadTime benchmarkSpadReceiver.arraySize = 0 := by
  let g : ℝ → ℝ := fun ζ ↦
    spadGainClosed (benchmarkPsi1 ζ) (benchmarkPsi2 ζ) benchmarkTransmitter.κb
      benchmarkTransmitter.κt benchmarkSpadReceiver.sampleDuration
      benchmarkSpadReceiver.deadTime benchmarkSpadReceiver.arraySize
  have hpos_lo : 0 < g (5e-5 : ℝ) := by
    dsimp [g]
    rw [benchmarkTransmitter_def, benchmarkSpadReceiver_def]
    dsimp only
    rw [← spadBussgangGain_eq_spadGainClosed _ _ (by norm_num : (-3 : ℝ) ≤ 3) 2e-8 1e-8
      (by norm_num), spadBussgangGain_eq_integral_deriv]
    have hψ₁ : 0 < benchmarkPsi1 5e-5 := by
      rw [benchmarkPsi1_def, benchmarkTransmitter_def, benchmarkSpadReceiver_def]
      dsimp only
      rw [spadCoeffPsi1_def, signalCoeffCs_def, txScale_def, benchmarkPhotonEnergy_def]
      positivity
    have hmax : (benchmarkPsi1 5e-5 * 3 + benchmarkPsi2 5e-5) * 1e-8 / (8192 : ℕ) < 1 := by
      rw [benchmarkPsi1_def, benchmarkPsi2_def, benchmarkTransmitter_def, benchmarkSpadReceiver_def]
      dsimp only
      rw [spadCoeffPsi1_def, spadCoeffPsi2_def, signalCoeffCs_def, noiseCoeffCn_def,
        txScale_def, txBias_def, benchmarkPhotonEnergy_def]
      norm_num
    have hcont_int : Continuous (fun x : ℝ ↦
        benchmarkPsi1 5e-5 * 2e-8 *
          (1 - (benchmarkPsi1 5e-5 * x + benchmarkPsi2 5e-5) * 1e-8 / (8192 : ℕ)) *
          Real.exp (-((benchmarkPsi1 5e-5 * x + benchmarkPsi2 5e-5) * 1e-8 / (8192 : ℕ))) *
          stdGaussPDF x) := by
      simp_rw [stdGaussPDF_eq]
      fun_prop
    refine intervalIntegral.integral_pos (by norm_num) hcont_int.continuousOn ?_ ?_
    · intro x hx
      have hrate : (benchmarkPsi1 5e-5 * x + benchmarkPsi2 5e-5) * 1e-8 / (8192 : ℕ) ≤
          (benchmarkPsi1 5e-5 * 3 + benchmarkPsi2 5e-5) * 1e-8 / (8192 : ℕ) := by
        gcongr; exact hx.2
      have hfac : 0 < 1 - (benchmarkPsi1 5e-5 * x + benchmarkPsi2 5e-5) * 1e-8 / (8192 : ℕ) := by
        linarith
      have hpdf : 0 < stdGaussPDF x := by rw [stdGaussPDF_eq]; positivity
      positivity
    · refine ⟨0, by norm_num, ?_⟩
      have hrate : (benchmarkPsi1 5e-5 * 0 + benchmarkPsi2 5e-5) * 1e-8 / (8192 : ℕ) ≤
          (benchmarkPsi1 5e-5 * 3 + benchmarkPsi2 5e-5) * 1e-8 / (8192 : ℕ) := by
        gcongr; norm_num
      have hfac : 0 < 1 - (benchmarkPsi1 5e-5 * 0 + benchmarkPsi2 5e-5) * 1e-8 / (8192 : ℕ) := by
        linarith
      have hpdf : 0 < stdGaussPDF 0 := by rw [stdGaussPDF_eq]; positivity
      positivity
  obtain ⟨ζ_hi, hζ_hi, hneg_hi⟩ := exists_benchmarkGain_neg
  have hcont_g : Continuous g := by
    have hQcont : Continuous gaussianQ :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_gaussianQ x).continuousAt
    have h1 : Continuous benchmarkPsi1 := by
      rw [show benchmarkPsi1 = fun ζ ↦
        spadCoeffPsi1 (signalCoeffCs benchmarkSpadReceiver.pde ζ
          benchmarkSpadReceiver.afterpulsingProb benchmarkSpadReceiver.crosstalkProb
          benchmarkSpadReceiver.photonEnergy)
          (txScale benchmarkTransmitter.pMin benchmarkTransmitter.pMax
            benchmarkTransmitter.κb benchmarkTransmitter.κt) from funext benchmarkPsi1_def]
      simp_rw [spadCoeffPsi1_def, signalCoeffCs_def]
      fun_prop
    have h2 : Continuous benchmarkPsi2 := by
      rw [show benchmarkPsi2 = fun ζ ↦
        spadCoeffPsi2 (signalCoeffCs benchmarkSpadReceiver.pde ζ
          benchmarkSpadReceiver.afterpulsingProb benchmarkSpadReceiver.crosstalkProb
          benchmarkSpadReceiver.photonEnergy)
          (txBias benchmarkTransmitter.pMin benchmarkTransmitter.pMax
            benchmarkTransmitter.κb benchmarkTransmitter.κt)
          (noiseCoeffCn benchmarkSpadReceiver.dcr benchmarkSpadReceiver.bgPhotonRate
            benchmarkSpadReceiver.afterpulsingProb benchmarkSpadReceiver.crosstalkProb)
        from funext benchmarkPsi2_def]
      simp_rw [spadCoeffPsi2_def, signalCoeffCs_def]
      fun_prop
    dsimp [g]
    simp_rw [spadGainClosed_def]
    fun_prop
  obtain ⟨ζ, hζ_mem, hζ_eq⟩ := intermediate_value_Icc' hζ_hi.le hcont_g.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (g ζ_hi) (g 5e-5) from ⟨hneg_hi.le, hpos_lo.le⟩)
  exact ⟨ζ, lt_of_lt_of_le (by norm_num) hζ_mem.1, hζ_eq⟩

private lemma spadShotNoiseVarIdeal_linear (cs cn pMin pMax κb κt Ts : ℝ) :
    spadShotNoiseVarIdeal (spadCoeffPsi1 cs (txScale pMin pMax κb κt))
        (spadCoeffPsi2 cs (txBias pMin pMax κb κt) cn) κb κt Ts =
      cs * spadShotNoiseVarIdeal (txScale pMin pMax κb κt) (txBias pMin pMax κb κt) κb κt Ts +
        cn * Ts := by
  rw [spadShotNoiseVarIdeal_def, spadShotNoiseVarIdeal_def, spadCoeffPsi1_def, spadCoeffPsi2_def]
  ring

/-- Strict monotonicity of the ideal-receiver ($\tau_{\mathrm{d}} = 0$) signal-to-shot-noise
ratio $\gamma_{\mathrm{s}}$ with respect to $\mathcal{C}_{\mathrm{s}} > 0$ (Fig. 5). -/
public theorem ofdmSSNR_ideal_strictMonoOn {pMin pMax κb κt cn Ts : ℝ} {K : ℕ}
    (hκ : κb < κt) (hpMin : 0 ≤ pMin) (hp : pMin < pMax) (hcn : 0 ≤ cn)
    (hTs : 0 < Ts) (hK : 2 < K) :
    StrictMonoOn
      (fun cs ↦ ofdmSSNR
        (spadGainIdeal (spadCoeffPsi1 cs (txScale pMin pMax κb κt)) Ts κb κt)
        (spadShotNoiseVarIdeal (spadCoeffPsi1 cs (txScale pMin pMax κb κt))
          (spadCoeffPsi2 cs (txBias pMin pMax κb κt) cn) κb κt Ts) K)
      (Set.Ioi 0) := by
  set δ := txScale pMin pMax κb κt
  set pBias := txBias pMin pMax κb κt
  have hδ : 0 < δ := by
    dsimp [δ]; rw [txScale_def]; exact div_pos (sub_pos.mpr hp) (sub_pos.mpr hκ)
  have hA : 0 < δ * Ts * (gaussianQ κb - gaussianQ κt) :=
    mul_pos (mul_pos hδ hTs) (sub_pos.mpr (strictAnti_gaussianQ hκ))
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hK2 : 0 < (K : ℝ) - 2 := by
    have : (2 : ℝ) < K := by exact_mod_cast hK
    linarith
  have hC : 0 < (δ * Ts * (gaussianQ κb - gaussianQ κt)) ^ 2 * ((K : ℝ) / ((K : ℝ) - 2)) := by
    positivity
  have hB : 0 < spadShotNoiseVarIdeal δ pBias κb κt Ts := by
    rw [← spadShotNoiseVarClosed_ideal δ pBias κb κt Ts 1]
    exact spadShotNoiseVarClosed_pos hκ hδ.ne'
      (by rw [txScale_mul_bot_add_txBias hκ.ne]; exact hpMin)
      (by rw [txScale_mul_top_add_txBias hκ.ne]; exact hpMin.trans hp.le)
      le_rfl hTs.le hTs one_pos
  set B := spadShotNoiseVarIdeal δ pBias κb κt Ts
  set D := cn * Ts
  have hD : 0 ≤ D := mul_nonneg hcn hTs.le
  intro cs₁ hcs₁ cs₂ hcs₂ hlt
  have h1 : 0 < cs₁ := hcs₁
  have h2 : 0 < cs₂ := hcs₂
  have hden1 : 0 < cs₁ * B + D := by nlinarith
  have hden2 : 0 < cs₂ * B + D := by nlinarith
  have heq (cs : ℝ) :
      ofdmSSNR (spadGainIdeal (spadCoeffPsi1 cs δ) Ts κb κt)
        (spadShotNoiseVarIdeal (spadCoeffPsi1 cs δ) (spadCoeffPsi2 cs pBias cn) κb κt Ts) K =
      ((δ * Ts * (gaussianQ κb - gaussianQ κt)) ^ 2 * ((K : ℝ) / ((K : ℝ) - 2))) *
        (cs ^ 2 / (cs * B + D)) := by
    dsimp only [δ, pBias, B, D]
    rw [ofdmSSNR_def, spadGainIdeal_def, spadShotNoiseVarIdeal_linear, spadCoeffPsi1_def]
    ring
  dsimp only
  rw [heq cs₁, heq cs₂]
  refine mul_lt_mul_of_pos_left ?_ hC
  rw [div_lt_div_iff₀ hden1 hden2]
  have hdiff : cs₂ ^ 2 * (cs₁ * B + D) - cs₁ ^ 2 * (cs₂ * B + D) =
      B * cs₁ * cs₂ * (cs₂ - cs₁) + D * (cs₂ - cs₁) * (cs₂ + cs₁) := by ring
  have hpos1 : 0 < B * cs₁ * cs₂ * (cs₂ - cs₁) := by
    have : 0 < cs₂ - cs₁ := sub_pos.mpr hlt
    positivity
  have hnn2 : 0 ≤ D * (cs₂ - cs₁) * (cs₂ + cs₁) := by
    have : 0 < cs₂ - cs₁ := sub_pos.mpr hlt
    positivity
  linarith

/-- Strict monotonicity of the ideal-receiver ($\tau_{\mathrm{d}} = 0$) total frequency-domain
SNR $\gamma$ with respect to $\mathcal{C}_{\mathrm{s}} > 0$ (Fig. 6). -/
public theorem ofdmSNR_ideal_strictMonoOn {pMin pMax κb κt cn Ts : ℝ} {K : ℕ}
    (hκ : κb < κt) (hpMin : 0 ≤ pMin) (hp : pMin < pMax) (hcn : 0 ≤ cn)
    (hTs : 0 < Ts) (hK : 2 < K) :
    StrictMonoOn
      (fun cs ↦ ofdmSNR
        (spadGainIdeal (spadCoeffPsi1 cs (txScale pMin pMax κb κt)) Ts κb κt)
        (spadDistortNoiseVarIdeal (spadCoeffPsi1 cs (txScale pMin pMax κb κt)) κb κt Ts)
        (spadShotNoiseVarIdeal (spadCoeffPsi1 cs (txScale pMin pMax κb κt))
          (spadCoeffPsi2 cs (txBias pMin pMax κb κt) cn) κb κt Ts) K)
      (Set.Ioi 0) := by
  set δ := txScale pMin pMax κb κt
  set pBias := txBias pMin pMax κb κt
  have hδ : 0 < δ := by
    dsimp [δ]; rw [txScale_def]; exact div_pos (sub_pos.mpr hp) (sub_pos.mpr hκ)
  have hQ : 0 < gaussianQ κb - gaussianQ κt := sub_pos.mpr (strictAnti_gaussianQ hκ)
  have hssnr_mono := ofdmSSNR_ideal_strictMonoOn hκ hpMin hp hcn hTs hK (K := K)
  have hB : 0 < spadShotNoiseVarIdeal δ pBias κb κt Ts := by
    rw [← spadShotNoiseVarClosed_ideal δ pBias κb κt Ts 1]
    exact spadShotNoiseVarClosed_pos hκ hδ.ne'
      (by rw [txScale_mul_bot_add_txBias hκ.ne]; exact hpMin)
      (by rw [txScale_mul_top_add_txBias hκ.ne]; exact hpMin.trans hp.le)
      le_rfl hTs.le hTs one_pos
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hK2 : 0 < (K : ℝ) - 2 := by
    have : (2 : ℝ) < K := by exact_mod_cast hK
    linarith
  have hpos_of (cs : ℝ) (hcs : 0 < cs) :
      spadGainIdeal (spadCoeffPsi1 cs δ) Ts κb κt ≠ 0 ∧
      0 < spadDistortNoiseVarIdeal (spadCoeffPsi1 cs δ) κb κt Ts ∧
      0 < spadShotNoiseVarIdeal (spadCoeffPsi1 cs δ) (spadCoeffPsi2 cs pBias cn) κb κt Ts ∧
      0 < ofdmSDNR (spadGainIdeal (spadCoeffPsi1 cs δ) Ts κb κt)
        (spadDistortNoiseVarIdeal (spadCoeffPsi1 cs δ) κb κt Ts) K ∧
      0 < ofdmSSNR (spadGainIdeal (spadCoeffPsi1 cs δ) Ts κb κt)
        (spadShotNoiseVarIdeal (spadCoeffPsi1 cs δ) (spadCoeffPsi2 cs pBias cn) κb κt Ts) K := by
    have hα : 0 < spadGainIdeal (spadCoeffPsi1 cs δ) Ts κb κt := by
      rw [spadGainIdeal_def, spadCoeffPsi1_def]; positivity
    have hwd : 0 < spadDistortNoiseVarIdeal (spadCoeffPsi1 cs δ) κb κt Ts := by
      rw [spadCoeffPsi1_def]
      exact spadDistortNoiseVarIdeal_pos hκ (mul_ne_zero hcs.ne' hδ.ne') hTs.ne'
    have hws : 0 < spadShotNoiseVarIdeal (spadCoeffPsi1 cs δ)
        (spadCoeffPsi2 cs pBias cn) κb κt Ts := by
      rw [spadShotNoiseVarIdeal_linear]; positivity
    refine ⟨hα.ne', hwd, hws, ?_, ?_⟩
    · rw [ofdmSDNR_def]; positivity
    · rw [ofdmSSNR_def]; positivity
  intro cs₁ hcs₁ cs₂ hcs₂ hlt
  obtain ⟨hα₁, hwd₁, hws₁, hsd₁, hss₁⟩ := hpos_of cs₁ hcs₁
  obtain ⟨hα₂, hwd₂, hws₂, hsd₂, hss₂⟩ := hpos_of cs₂ hcs₂
  dsimp only
  rw [ofdmSNR_eq_harmonic hα₁ hwd₁ hws₁ hK, ofdmSNR_eq_harmonic hα₂ hwd₂ hws₂ hK]
  have hsd_eq :
      ofdmSDNR (spadGainIdeal (spadCoeffPsi1 cs₁ δ) Ts κb κt)
        (spadDistortNoiseVarIdeal (spadCoeffPsi1 cs₁ δ) κb κt Ts) K =
      ofdmSDNR (spadGainIdeal (spadCoeffPsi1 cs₂ δ) Ts κb κt)
        (spadDistortNoiseVarIdeal (spadCoeffPsi1 cs₂ δ) κb κt Ts) K := by
    simp_rw [spadCoeffPsi1_def]
    rw [ofdmSDNR_ideal_eq_normalized hcs₁.ne' hδ.ne' hTs.ne' hκ hK,
      ofdmSDNR_ideal_eq_normalized hcs₂.ne' hδ.ne' hTs.ne' hκ hK]
  have hss_lt := hssnr_mono hcs₁ hcs₂ hlt
  have hinv_lt :
      (ofdmSSNR (spadGainIdeal (spadCoeffPsi1 cs₂ δ) Ts κb κt)
        (spadShotNoiseVarIdeal (spadCoeffPsi1 cs₂ δ) (spadCoeffPsi2 cs₂ pBias cn) κb κt Ts) K)⁻¹ <
      (ofdmSSNR (spadGainIdeal (spadCoeffPsi1 cs₁ δ) Ts κb κt)
        (spadShotNoiseVarIdeal (spadCoeffPsi1 cs₁ δ) (spadCoeffPsi2 cs₁ pBias cn) κb κt Ts) K)⁻¹ :=
    inv_strictAnti₀ hss₁ hss_lt
  rw [hsd_eq]
  exact inv_strictAnti₀ (add_pos (inv_pos.mpr hsd₂) (inv_pos.mpr hss₂))
    (add_lt_add_right hinv_lt _)

private lemma foldl_max_mono (l : List ℕ) (p₁ p₂ : ℕ → Prop) [DecidablePred p₁] [DecidablePred p₂]
    (f : ℕ → ℝ) {a₁ a₂ : ℝ} (ha : a₁ ≤ a₂) (hp : ∀ M ∈ l, p₁ M → p₂ M) :
    l.foldl (fun a M ↦ if p₁ M then max a (f M) else a) a₁ ≤
      l.foldl (fun a M ↦ if p₂ M then max a (f M) else a) a₂ := by
  induction l generalizing a₁ a₂ with
  | nil => exact ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    refine ih ?_ (fun M hM ↦ hp M (List.mem_cons_of_mem x hM))
    split_ifs with h1 h2 h2
    · exact max_le_max_right (f x) ha
    · exact absurd (hp x List.mem_cons_self h1) h2
    · exact le_max_of_le_left ha
    · exact ha

/-- Monotonicity of the adaptive $M$-QAM achievable spectral efficiency `achievableQamSE` in the
nonnegative SNR $\gamma \ge 0$ (Fig. 10). -/
public theorem achievableQamSE_monoOn (berTarget : ℝ) :
    MonotoneOn (fun γ ↦ achievableQamSE γ berTarget) (Set.Ici 0) := by
  classical
  intro γ₁ hγ₁ γ₂ hγ₂ hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  dsimp only
  rw [achievableQamSE_def, achievableQamSE_def]
  refine foldl_max_mono qamModulationOrders (fun M ↦ qamBER M γ₁ < berTarget)
    (fun M ↦ qamBER M γ₂ < berTarget) (fun M ↦ Real.logb 2 M) le_rfl fun M hM hber ↦ ?_
  have hM4 : 4 ≤ M := by
    rw [qamModulationOrders_def] at hM
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    omega
  exact (qamBER_strictAntiOn hM4 hγ₁ hγ₂ hlt).trans hber

/-- Convergence of the symmetric-clipping SNR to the hard-switching limit
`symmClippingSNRLimitZero` as $\kappa \to 0^+$. -/
public theorem tendsto_symmClippingSNR_nhdsGT_zero {cs cn pMin pMax Ts τd : ℝ} {Na K : ℕ}
    (hNa : 0 < Na) (hτ0 : 0 ≤ τd) (hτTs : τd ≤ Ts) (hTs : 0 < Ts) (hp0 : 0 ≤ pMin)
    (hp : pMin < pMax) (hcs : 0 < cs) (hcn : 0 ≤ cn) :
    Tendsto (symmClippingSNR cs cn pMin pMax Ts τd Na K) (𝓝[>] 0)
      (𝓝 (symmClippingSNRLimitZero cs cn pMin pMax Ts τd Na K)) := by
  let mMin := pqArraySpadMean (incidentPhotonRate cs cn pMin) Ts τd Na
  let mMax := pqArraySpadMean (incidentPhotonRate cs cn pMax) Ts τd Na
  let vMin := pqArraySpadVar (incidentPhotonRate cs cn pMin) Ts τd Na
  let vMax := pqArraySpadVar (incidentPhotonRate cs cn pMax) Ts τd Na
  have hopt : ∀ᵐ x ∂(gaussianReal 0 1),
      Tendsto (fun κ ↦ symmOptSig pMin pMax κ x) (𝓝[>] 0)
        (𝓝 (if 0 < x then pMax else pMin)) := by
    filter_upwards [ae_ne_zero_gaussianReal] with x hx
    exact tendsto_symmOptSig_nhdsGT_zero pMin pMax hx
  obtain ⟨htM, htG, htS, htV⟩ := tendsto_symmClip_integrals (cs := cs) (cn := cn) (Ts := Ts)
    (τd := τd) hNa hTs.ne' hp.le
    (show ∀ᶠ κ in 𝓝[>] (0 : ℝ), (0 : ℝ) < κ from self_mem_nhdsWithin) hopt
  dsimp only at htM htG htS htV
  have heqM : ∫ x, pqArraySpadMean (incidentPhotonRate cs cn (if 0 < x then pMax else pMin))
      Ts τd Na ∂(gaussianReal 0 1) = (mMax + mMin) / 2 :=
    (integral_congr_ae (.of_forall fun x ↦ by split_ifs <;> rfl)).trans
      (integral_if_pos_gaussianReal mMax mMin)
  have heqG : ∫ x, x * pqArraySpadMean (incidentPhotonRate cs cn (if 0 < x then pMax else pMin))
      Ts τd Na ∂(gaussianReal 0 1) = (mMax - mMin) / Real.sqrt (2 * Real.pi) :=
    (integral_congr_ae (.of_forall fun x ↦ by split_ifs <;> rfl)).trans
      (integral_mul_if_pos_gaussianReal mMax mMin)
  have heqS : ∫ x, pqArraySpadMean (incidentPhotonRate cs cn (if 0 < x then pMax else pMin))
      Ts τd Na ^ 2 ∂(gaussianReal 0 1) = (mMax ^ 2 + mMin ^ 2) / 2 :=
    (integral_congr_ae (.of_forall fun x ↦ by split_ifs <;> rfl)).trans
      (integral_if_pos_gaussianReal (mMax ^ 2) (mMin ^ 2))
  have heqV : ∫ x, pqArraySpadVar (incidentPhotonRate cs cn (if 0 < x then pMax else pMin))
      Ts τd Na ∂(gaussianReal 0 1) = (vMax + vMin) / 2 :=
    (integral_congr_ae (.of_forall fun x ↦ by split_ifs <;> rfl)).trans
      (integral_if_pos_gaussianReal vMax vMin)
  rw [heqM] at htM; rw [heqG] at htG; rw [heqS] at htS; rw [heqV] at htV
  have hwd : Tendsto (fun κ ↦ spadDistortNoiseVar (spadCoeffPsi1 cs (txScale pMin pMax (-κ) κ))
      (spadCoeffPsi2 cs (txBias pMin pMax (-κ) κ) cn) (-κ) κ Ts τd Na) (𝓝[>] 0)
      (𝓝 ((mMax - mMin) ^ 2 * (1 / 4 - 1 / (2 * Real.pi)))) := by
    have halg : (mMax ^ 2 + mMin ^ 2) / 2 - ((mMax + mMin) / 2) ^ 2 -
        ((mMax - mMin) / Real.sqrt (2 * Real.pi)) ^ 2 =
        (mMax - mMin) ^ 2 * (1 / 4 - 1 / (2 * Real.pi)) := by
      simp only [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]; ring
    simpa only [spadDistortNoiseVar_def, halg] using (htS.sub (htM.pow 2)).sub (htG.pow 2)
  have hden_pos : 0 < (mMax - mMin) ^ 2 * (1 / 4 - 1 / (2 * Real.pi)) + (vMin + vMax) / 2 := by
    have hvMin_nn := pqArraySpadVar_nonneg
      (show 0 ≤ incidentPhotonRate cs cn pMin by rw [incidentPhotonRate_def]; positivity)
      hτ0 hτTs hTs hNa
    have hvMax_pos := pqArraySpadVar_pos (show 0 < incidentPhotonRate cs cn pMax by
      rw [incidentPhotonRate_def]; have : 0 < pMax := hp0.trans_lt hp; positivity) hτ0 hτTs hTs hNa
    have hpi : (0 : ℝ) < 1 / 4 - 1 / (2 * Real.pi) := by
      have : (4 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_d2]
      rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    positivity
  have hden : Tendsto (fun κ ↦ spadDistortNoiseVar (spadCoeffPsi1 cs (txScale pMin pMax (-κ) κ))
      (spadCoeffPsi2 cs (txBias pMin pMax (-κ) κ) cn) (-κ) κ Ts τd Na +
      spadShotNoiseVarClosed (spadCoeffPsi1 cs (txScale pMin pMax (-κ) κ))
        (spadCoeffPsi2 cs (txBias pMin pMax (-κ) κ) cn) (-κ) κ Ts τd Na)
      (𝓝[>] 0) (𝓝 ((mMax - mMin) ^ 2 * (1 / 4 - 1 / (2 * Real.pi)) + (vMin + vMax) / 2)) := by
    simpa [add_comm vMin vMax] using hwd.add htV
  have hres := ((htG.pow 2).mul (tendsto_const_nhds (x := (K : ℝ) / ((K : ℝ) - 2)))).div
    hden hden_pos.ne'
  rw [symmClippingSNRLimitZero_def]; dsimp only [mMin, mMax, vMin, vMax] at hres ⊢; rw [ofdmSNR_def]
  exact hres.congr fun κ ↦ by simp only [Pi.div_apply, symmClippingSNR_def, ofdmSNR_def]

/-- Convergence of the symmetric-clipping SNR to $0$ as $\kappa \to \infty$. -/
public theorem tendsto_symmClippingSNR_atTop {cs cn pMin pMax Ts τd : ℝ} {Na K : ℕ}
    (hNa : 0 < Na) (hτ0 : 0 ≤ τd) (hτTs : τd ≤ Ts) (hTs : 0 < Ts) (hp0 : 0 ≤ pMin)
    (hp : pMin < pMax) (hcs : 0 < cs) (hcn : 0 ≤ cn) :
    Tendsto (symmClippingSNR cs cn pMin pMax Ts τd Na K) atTop (𝓝 0) := by
  let pMid := (pMin + pMax) / 2
  let mMid := pqArraySpadMean (incidentPhotonRate cs cn pMid) Ts τd Na
  let vMid := pqArraySpadVar (incidentPhotonRate cs cn pMid) Ts τd Na
  have hopt : ∀ᵐ x ∂(gaussianReal 0 1),
      Tendsto (fun κ ↦ symmOptSig pMin pMax κ x) atTop (𝓝 pMid) :=
    .of_forall fun x ↦ tendsto_symmOptSig_atTop pMin pMax x
  obtain ⟨htM, htG, htS, htV⟩ := tendsto_symmClip_integrals (cs := cs) (cn := cn) (Ts := Ts)
    (τd := τd) hNa hTs.ne' hp.le (eventually_gt_atTop (0 : ℝ)) hopt
  dsimp only at htM htG htS htV
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at htM htS htV
  rw [show ∫ x : ℝ, x * mMid ∂(gaussianReal 0 1) = 0 from by
    rw [integral_mul_const, integral_id_gaussianReal, zero_mul]] at htG
  have hvMid_pos : 0 < vMid := pqArraySpadVar_pos (show 0 < incidentPhotonRate cs cn pMid by
    dsimp [pMid]; rw [incidentPhotonRate_def]; have : 0 < (pMin + pMax) / 2 := by linarith
    positivity) hτ0 hτTs hTs hNa
  have hwd : Tendsto (fun κ ↦ spadDistortNoiseVar (spadCoeffPsi1 cs (txScale pMin pMax (-κ) κ))
      (spadCoeffPsi2 cs (txBias pMin pMax (-κ) κ) cn) (-κ) κ Ts τd Na) atTop (𝓝 0) := by
    have hsub : mMid ^ 2 - mMid ^ 2 - (0 : ℝ) ^ 2 = 0 := by ring
    dsimp only [mMid] at hsub
    simpa only [spadDistortNoiseVar_def, hsub] using (htS.sub (htM.pow 2)).sub (htG.pow 2)
  have hden : Tendsto (fun κ ↦ spadDistortNoiseVar (spadCoeffPsi1 cs (txScale pMin pMax (-κ) κ))
      (spadCoeffPsi2 cs (txBias pMin pMax (-κ) κ) cn) (-κ) κ Ts τd Na +
      spadShotNoiseVarClosed (spadCoeffPsi1 cs (txScale pMin pMax (-κ) κ))
        (spadCoeffPsi2 cs (txBias pMin pMax (-κ) κ) cn) (-κ) κ Ts τd Na) atTop (𝓝 vMid) := by
    simpa using hwd.add htV
  have hnum : Tendsto (fun κ ↦ (spadGainClosed (spadCoeffPsi1 cs (txScale pMin pMax (-κ) κ))
      (spadCoeffPsi2 cs (txBias pMin pMax (-κ) κ) cn) (-κ) κ Ts τd Na) ^ 2 *
      ((K : ℝ) / ((K : ℝ) - 2))) atTop (𝓝 0) := by
    simpa using (htG.pow 2).mul tendsto_const_nhds
  have hdiv := hnum.div hden hvMid_pos.ne'
  rw [zero_div] at hdiv
  exact hdiv.congr fun κ ↦ by simp only [Pi.div_apply, symmClippingSNR_def, ofdmSNR_def]

/-- Global boundedness above of `symmClippingSNR` over all positive symmetric clipping levels
$\kappa \in (0, \infty)$. -/
public theorem bddAbove_symmClippingSNR_Ioi {cs cn pMin pMax Ts τd : ℝ} {Na K : ℕ}
    (hNa : 0 < Na) (hτ0 : 0 ≤ τd) (hτTs : τd ≤ Ts) (hTs : 0 < Ts) (hp0 : 0 ≤ pMin)
    (hp : pMin < pMax) (hcs : 0 < cs) (hcn : 0 ≤ cn) :
    BddAbove (symmClippingSNR cs cn pMin pMax Ts τd Na K '' Set.Ioi 0) := by
  let L₀ := symmClippingSNRLimitZero cs cn pMin pMax Ts τd Na K
  have hlim0 := tendsto_symmClippingSNR_nhdsGT_zero (K := K) hNa hτ0 hτTs hTs hp0 hp hcs hcn
  have hlimInf := tendsto_symmClippingSNR_atTop (K := K) hNa hτ0 hτTs hTs hp0 hp hcs hcn
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hlim0.eventually (Iio_mem_nhds (by linarith : L₀ < L₀ + 1))))
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp (hlimInf.eventually (Iio_mem_nhds zero_lt_one))
  let a := min (δ / 2) 1
  let b := max M0 2
  have ha0 : 0 < a := lt_min (half_pos hδ0) zero_lt_one
  have hcont := (continuousOn_symmClippingSNR (K := K) hNa hτ0 hτTs hTs hp0 hp hcs hcn).mono
    (fun κ (hκm : κ ∈ Set.Icc a b) ↦ (ha0.trans_le hκm.1 : κ ∈ Set.Ioi 0))
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hcont
  refine ⟨max C (max (L₀ + 1) 1), ?_⟩
  rintro _ ⟨κ, hκ : 0 < κ, rfl⟩
  rcases lt_or_ge κ a with hlt | hge
  · have hmem : dist κ (0 : ℝ) < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hκ]
      exact hlt.trans_le ((min_le_left _ _).trans (half_lt_self hδ0).le)
    exact ((hδ hmem hκ).le.trans (le_max_left _ _)).trans (le_max_right _ _)
  · rcases le_or_gt κ b with hle | hgt
    · exact (hC ⟨κ, ⟨hge, hle⟩, rfl⟩).trans (le_max_left _ _)
    · exact ((hM0 κ ((le_max_left M0 2).trans hgt.le)).le.trans (le_max_right _ _)).trans
        (le_max_right _ _)

/-- **Global optimal symmetric clipping on $(0, \infty)$ under improvement over the hard-switching
limit**: whenever there exists a positive clipping level $\kappa_1 > 0$ strictly outperforming the
$\kappa \to 0^+$ hard-switching limit $L_0$, a global maximizer $\kappa^* \in (0, \infty)$ exists
and is attained on $(0, \infty)$. (Note that for certain saturated PQ-SPAD parameters with
positive dead time $\tau_{\mathrm{d}} > 0$, $L_0$ can strictly dominate all $\kappa > 0$, so this
condition is sharp.) -/
public theorem exists_global_optimal_symm_clipping_snr_of_lt {cs cn pMin pMax Ts τd : ℝ}
    {Na K : ℕ} (hNa : 0 < Na) (hτ0 : 0 ≤ τd) (hτTs : τd ≤ Ts) (hTs : 0 < Ts) (hp0 : 0 ≤ pMin)
    (hp : pMin < pMax) (hcs : 0 < cs) (hcn : 0 ≤ cn) (hK : 2 < K)
    (hgt : ∃ κ₁ > 0, symmClippingSNRLimitZero cs cn pMin pMax Ts τd Na K <
      symmClippingSNR cs cn pMin pMax Ts τd Na K κ₁) :
    ∃ κOpt ∈ Set.Ioi 0,
      IsMaxOn (symmClippingSNR cs cn pMin pMax Ts τd Na K) (Set.Ioi 0) κOpt ∧
        0 < symmClippingSNR cs cn pMin pMax Ts τd Na K κOpt := by
  obtain ⟨κ₁, hκ₁0, hκ₁_gt⟩ := hgt
  let L₀ := symmClippingSNRLimitZero cs cn pMin pMax Ts τd Na K
  let γ₁ := symmClippingSNR cs cn pMin pMax Ts τd Na K κ₁
  have hL₀_nn : 0 ≤ L₀ := by
    dsimp [L₀]; rw [symmClippingSNRLimitZero_def]; dsimp only; rw [ofdmSNR_def]
    have hvMin_nn := pqArraySpadVar_nonneg
      (show 0 ≤ incidentPhotonRate cs cn pMin by rw [incidentPhotonRate_def]; positivity)
      hτ0 hτTs hTs hNa
    have hvMax_nn := pqArraySpadVar_nonneg (show 0 ≤ incidentPhotonRate cs cn pMax by
      rw [incidentPhotonRate_def]; have : 0 ≤ pMax := hp0.trans hp.le; positivity) hτ0 hτTs hTs hNa
    have hpi : (0 : ℝ) ≤ 1 / 4 - 1 / (2 * Real.pi) := by
      have : (4 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_d2]
      rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
    have hK2 : 0 < (K : ℝ) - 2 := by
      have : (2 : ℝ) < K := by exact_mod_cast hK
      linarith
    positivity
  have hγ₁_pos : 0 < γ₁ := hL₀_nn.trans_lt hκ₁_gt
  have hlim0 := tendsto_symmClippingSNR_nhdsGT_zero (K := K) hNa hτ0 hτTs hTs hp0 hp hcs hcn
  have hlimInf := tendsto_symmClippingSNR_atTop (K := K) hNa hτ0 hτTs hTs hp0 hp hcs hcn
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hlim0.eventually (Iio_mem_nhds hκ₁_gt)))
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp (hlimInf.eventually (Iio_mem_nhds hγ₁_pos))
  let a := min (δ / 2) κ₁
  let b := max M0 κ₁
  have ha0 : 0 < a := lt_min (half_pos hδ0) hκ₁0
  obtain ⟨κOpt, hκOpt_mem, hκOpt_max, _⟩ := exists_optimal_symm_clipping_snr (cs := cs)
    (cn := cn) (pMin := pMin) (pMax := pMax) (Ts := Ts) (τd := τd) (κMin := a) (κMax := b)
    (Na := Na) (K := K) hNa hτ0 hτTs hTs hp0 hp hcs hcn hK ha0
    ((min_le_right _ _).trans (le_max_right _ _))
  have hγ₁_le : γ₁ ≤ symmClippingSNR cs cn pMin pMax Ts τd Na K κOpt :=
    hκOpt_max ⟨min_le_right _ _, le_max_right _ _⟩
  refine ⟨κOpt, ha0.trans_le hκOpt_mem.1, fun κ (hκ : 0 < κ) ↦ ?_, hγ₁_pos.trans_le hγ₁_le⟩
  rcases lt_or_ge κ a with hlt | hge
  · have hmem : dist κ (0 : ℝ) < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hκ]
      exact hlt.trans_le ((min_le_left _ _).trans (half_lt_self hδ0).le)
    exact (hδ hmem hκ).le.trans hγ₁_le
  · rcases le_or_gt κ b with hle | hgt'
    · exact hκOpt_max ⟨hge, hle⟩
    · exact (hM0 κ ((le_max_left M0 κ₁).trans hgt'.le)).le.trans hγ₁_le

/-- **Unconditional global optimal symmetric clipping on $(0, \infty)$ for ideal receivers**
($\tau_{\mathrm{d}} = 0$): in the absence of dead-time paralysis, `symmClippingSNR` always strictly
exceeds its hard-switching $\kappa \to 0^+$ limit at an explicit positive clipping level, and
hence attains a global maximum over all $\kappa \in (0, \infty)$. -/
public theorem exists_global_optimal_symm_clipping_snr_ideal {cs cn pMin pMax Ts : ℝ}
    {Na K : ℕ} (hNa : 0 < Na) (hTs : 0 < Ts) (hp0 : 0 ≤ pMin) (hp : pMin < pMax)
    (hcs : 0 < cs) (hcn : 0 ≤ cn) (hK : 2 < K) :
    ∃ κOpt ∈ Set.Ioi 0,
      IsMaxOn (symmClippingSNR cs cn pMin pMax Ts 0 Na K) (Set.Ioi 0) κOpt ∧
        0 < symmClippingSNR cs cn pMin pMax Ts 0 Na K κOpt := by
  let Δ := cs * (pMax - pMin) * Ts
  let σs2 := (cs * ((pMin + pMax) / 2) + cn) * Ts
  have hΔ : 0 < Δ := by dsimp [Δ]; exact mul_pos (mul_pos hcs (sub_pos.mpr hp)) hTs
  have hσs2 : 0 < σs2 := by dsimp [σs2]; have : 0 < pMax := hp0.trans_lt hp; positivity
  let κ₁ := min (1 / 2 : ℝ) (7 / 32 * Δ ^ 2 / (Real.sqrt (2 * Real.pi) * (Δ ^ 2 / 4 + σs2)))
  have hκ₁_pos : 0 < κ₁ := lt_min (by norm_num) (by positivity)
  have hκ₁_half : κ₁ ≤ 1 / 2 := min_le_left _ _
  have hκ₁_lt : κ₁ * (Δ ^ 2 / 4 + σs2) < 7 / 16 * Δ ^ 2 / Real.sqrt (2 * Real.pi) := by
    have hmul := mul_le_mul_of_nonneg_right
      (min_le_right (1 / 2 : ℝ) (7 / 32 * Δ ^ 2 / (Real.sqrt (2 * Real.pi) * (Δ ^ 2 / 4 + σs2))))
      (show 0 ≤ Δ ^ 2 / 4 + σs2 by positivity)
    rw [show 7 / 32 * Δ ^ 2 / (Real.sqrt (2 * Real.pi) * (Δ ^ 2 / 4 + σs2)) *
        (Δ ^ 2 / 4 + σs2) = 7 / 32 * Δ ^ 2 / Real.sqrt (2 * Real.pi) by
      field_simp [(by positivity : Δ ^ 2 / 4 + σs2 ≠ 0)]] at hmul
    exact hmul.trans_lt (div_lt_div_of_pos_right (by linarith [sq_pos_of_pos hΔ])
      (Real.sqrt_pos.mpr (by positivity)))
  refine exists_global_optimal_symm_clipping_snr_of_lt hNa le_rfl hTs.le hTs hp0 hp hcs hcn hK
    ⟨κ₁, hκ₁_pos, ?_⟩
  let ψ₁ := spadCoeffPsi1 cs (txScale pMin pMax (-κ₁) κ₁)
  let ψ₂ := spadCoeffPsi2 cs (txBias pMin pMax (-κ₁) κ₁) cn
  let α₀ := Δ / Real.sqrt (2 * Real.pi)
  have hα₀ : 0 < α₀ := by dsimp [α₀]; positivity
  obtain ⟨hα_sq_lb, hshot_eq, hwd_ub⟩ :=
    idealSymmClipping_moments_bound (cn := cn) hNa hTs hp hcs hκ₁_pos hκ₁_half
  have hα₀_sq : α₀ ^ 2 = Δ ^ 2 / (2 * Real.pi) := by
    dsimp [α₀]; rw [div_pow, Real.sq_sqrt (by positivity)]
  have hcross : α₀ ^ 2 * (spadDistortNoiseVar ψ₁ ψ₂ (-κ₁) κ₁ Ts 0 Na + σs2) <
      spadGainClosed ψ₁ ψ₂ (-κ₁) κ₁ Ts 0 Na ^ 2 *
        (Δ ^ 2 * (1 / 4 - 1 / (2 * Real.pi)) + σs2) := by
    have hstrict : α₀ ^ 2 * (Δ ^ 2 / 4 * (1 - 7 / 12 * (Real.sqrt (2 * Real.pi))⁻¹ * κ₁) + σs2) <
        α₀ ^ 2 * (1 - κ₁ ^ 2 / 3) * (Δ ^ 2 / 4 + σs2) := by
      have hstep : κ₁ ^ 2 / 3 * (Δ ^ 2 / 4 + σs2) <
          Δ ^ 2 / 4 * (7 / 12 * (Real.sqrt (2 * Real.pi))⁻¹ * κ₁) := by
        have h1 := mul_lt_mul_of_pos_left hκ₁_lt hκ₁_pos
        rw [div_eq_mul_inv (7 / 16 * Δ ^ 2)] at h1
        linarith
      nlinarith [sq_pos_of_pos hα₀]
    have hleft : α₀ ^ 2 * (spadDistortNoiseVar ψ₁ ψ₂ (-κ₁) κ₁ Ts 0 Na +
        spadGainClosed ψ₁ ψ₂ (-κ₁) κ₁ Ts 0 Na ^ 2 + σs2) ≤
        α₀ ^ 2 * (Δ ^ 2 / 4 * (1 - 7 / 12 * (Real.sqrt (2 * Real.pi))⁻¹ * κ₁) + σs2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg α₀)
    have hright : α₀ ^ 2 * (1 - κ₁ ^ 2 / 3) * (Δ ^ 2 / 4 + σs2) ≤
        spadGainClosed ψ₁ ψ₂ (-κ₁) κ₁ Ts 0 Na ^ 2 * (Δ ^ 2 / 4 + σs2) :=
      mul_le_mul_of_nonneg_right hα_sq_lb (by positivity)
    have hmid := hleft.trans_lt (hstrict.trans_le hright)
    have hL : α₀ ^ 2 * (spadDistortNoiseVar ψ₁ ψ₂ (-κ₁) κ₁ Ts 0 Na + σs2) =
        α₀ ^ 2 * (spadDistortNoiseVar ψ₁ ψ₂ (-κ₁) κ₁ Ts 0 Na +
          spadGainClosed ψ₁ ψ₂ (-κ₁) κ₁ Ts 0 Na ^ 2 + σs2) -
          α₀ ^ 2 * spadGainClosed ψ₁ ψ₂ (-κ₁) κ₁ Ts 0 Na ^ 2 := by ring
    have hR : spadGainClosed ψ₁ ψ₂ (-κ₁) κ₁ Ts 0 Na ^ 2 *
          (Δ ^ 2 * (1 / 4 - 1 / (2 * Real.pi)) + σs2) =
        spadGainClosed ψ₁ ψ₂ (-κ₁) κ₁ Ts 0 Na ^ 2 * (Δ ^ 2 / 4 + σs2) -
          α₀ ^ 2 * spadGainClosed ψ₁ ψ₂ (-κ₁) κ₁ Ts 0 Na ^ 2 := by
      rw [hα₀_sq]; ring
    linarith
  have hL₀_eq : symmClippingSNRLimitZero cs cn pMin pMax Ts 0 Na K =
      ofdmSNR α₀ (Δ ^ 2 * (1 / 4 - 1 / (2 * Real.pi))) σs2 K := by
    rw [symmClippingSNRLimitZero_def]; dsimp only
    rw [pqArraySpadMean_ideal, pqArraySpadMean_ideal, pqArraySpadVar_ideal, pqArraySpadVar_ideal]
    have hm : incidentPhotonRate cs cn pMax * Ts - incidentPhotonRate cs cn pMin * Ts = Δ := by
      rw [incidentPhotonRate_def, incidentPhotonRate_def]; dsimp [Δ]; ring
    have hv : (incidentPhotonRate cs cn pMin * Ts + incidentPhotonRate cs cn pMax * Ts) / 2 =
        σs2 := by
      rw [incidentPhotonRate_def, incidentPhotonRate_def]; dsimp [σs2]; ring
    rw [hm, hv]
  have hden0_pos : 0 < Δ ^ 2 * (1 / 4 - 1 / (2 * Real.pi)) + σs2 := by
    have hpi : (0 : ℝ) < 1 / 4 - 1 / (2 * Real.pi) := by
      have : (4 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_d2]
      rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    positivity
  have hden1_pos : 0 < spadDistortNoiseVar ψ₁ ψ₂ (-κ₁) κ₁ Ts 0 Na + σs2 :=
    add_pos_of_nonneg_of_pos (spadDistortNoiseVar_nonneg ψ₁ ψ₂ (by linarith) Ts 0 hNa) hσs2
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hK2 : 0 < (K : ℝ) - 2 := by
    have : (2 : ℝ) < K := by exact_mod_cast hK
    linarith
  rw [hL₀_eq, symmClippingSNR_def]; dsimp only
  rw [hshot_eq, ofdmSNR_def, ofdmSNR_def, div_lt_div_iff₀ hden0_pos hden1_pos,
    mul_right_comm _ ((K : ℝ) / ((K : ℝ) - 2)), mul_right_comm _ ((K : ℝ) / ((K : ℝ) - 2))]
  exact mul_lt_mul_of_pos_right hcross (div_pos hKR hK2)

end OperatingRegimes

/-! ### 3. Concrete Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma integral_uniformBool {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂InformationTheory.uniformBoolMeasure =
      (2 : ℝ)⁻¹ • (f false + f true) := by
  rw [InformationTheory.uniformBoolMeasure_def,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac,
    ← smul_add]
  norm_num; rfl

private lemma integral_uniformBoolPair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool × Bool → E) :
    ∫ b, f b ∂(InformationTheory.uniformBoolMeasure.prod InformationTheory.uniformBoolMeasure) =
      (4 : ℝ)⁻¹ • ∑ b : Bool × Bool, f b := by
  rw [MeasureTheory.integral_prod _ Integrable.of_finite]
  simp_rw [integral_uniformBool, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [smul_add, smul_add, smul_add, smul_smul]
  norm_num
  module

private def qamSign (b : Bool) : ℝ := if b then 1 else -1

/-- Concrete joint non-vacuity witness for the DCO-OFDM time-domain variance identity
`ofdmTimeSampleVariance_eq_one` and Lyapunov Gaussian CLT
`ofdmTimeSample_tendstoInDistribution_gaussianReal`. -/
public theorem exists_dcoOfdm_clt_witness :
    ∃ (Ω : ℕ → Type) (_mΩ : ∀ m, MeasurableSpace (Ω m))
      (P : (m : ℕ) → Measure (Ω m)) (_ : ∀ m, IsProbabilityMeasure (P m))
      (X : (m : ℕ) → ℕ → Ω m → ℂ) (B : ℝ),
      (∀ m, ∀ k ∈ Finset.Icc 1 (m + 1), AEStronglyMeasurable (X m k) (P m)) ∧
      (∀ m, ProbabilityTheory.iIndepFun ((Finset.Icc 1 (m + 1)).restrict (X m)) (P m)) ∧
      (∀ m, ∀ k ∈ Finset.Icc 1 (m + 1), ∫ ω, X m k ω ∂P m = 0) ∧
      (∀ m, ∀ k ∈ Finset.Icc 1 (m + 1),
        ∫ ω, (X m k ω).re ^ 2 ∂P m =
          (((2 * m + 4 : ℕ) : ℝ) / (((2 * m + 4 : ℕ) : ℝ) - 2)) / 2) ∧
      (∀ m, ∀ k ∈ Finset.Icc 1 (m + 1),
        ∫ ω, (X m k ω).im ^ 2 ∂P m =
          (((2 * m + 4 : ℕ) : ℝ) / (((2 * m + 4 : ℕ) : ℝ) - 2)) / 2) ∧
      (∀ m, ∀ k ∈ Finset.Icc 1 (m + 1),
        ∫ ω, (X m k ω).re * (X m k ω).im ∂P m = 0) ∧
      (∀ m, ∀ k ∈ Finset.Icc 1 (m + 1), ∀ ω, ‖X m k ω‖ ≤ B) ∧
      (∀ (n m : ℕ), ProbabilityTheory.variance
        (fun ω ↦ (2 / Real.sqrt ((2 * m + 4 : ℕ) : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (m + 1),
            (X m k ω *
              Complex.exp (2 * Real.pi * Complex.I * n * k / ((2 * m + 4 : ℕ) : ℂ))).re)
        (P m) = 1) ∧
      (∀ (n : ℕ), MeasureTheory.TendstoInDistribution
        (fun m ω ↦ (2 / Real.sqrt ((2 * m + 4 : ℕ) : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (m + 1),
            (X m k ω *
              Complex.exp (2 * Real.pi * Complex.I * n * k / ((2 * m + 4 : ℕ) : ℂ))).re)
        atTop (id : ℝ → ℝ) P (gaussianReal 0 1)) := by
  let μpair : Measure (Bool × Bool) :=
    InformationTheory.uniformBoolMeasure.prod InformationTheory.uniformBoolMeasure
  let Ω : ℕ → Type := fun m ↦ Fin (m + 1) → Bool × Bool
  let P : (m : ℕ) → Measure (Ω m) := fun m ↦ Measure.pi (fun _ : Fin (m + 1) ↦ μpair)
  let s : ℕ → ℝ := fun m ↦
    Real.sqrt ((((2 * m + 4 : ℕ) : ℝ) / (((2 * m + 4 : ℕ) : ℝ) - 2)) / 2)
  let sym : (m : ℕ) → Bool × Bool → ℂ := fun m b ↦ ⟨s m * qamSign b.1, s m * qamSign b.2⟩
  let X : (m : ℕ) → ℕ → Ω m → ℂ := fun m k ω ↦
    if hk : k ∈ Finset.Icc 1 (m + 1) then
      sym m (ω ⟨k - 1, by simp only [Finset.mem_Icc] at hk; omega⟩)
    else 0
  have hs_arg_pos : ∀ m : ℕ,
      0 ≤ (((2 * m + 4 : ℕ) : ℝ) / (((2 * m + 4 : ℕ) : ℝ) - 2)) / 2 := fun m ↦ by
    have hden : (0 : ℝ) < ((2 * m + 4 : ℕ) : ℝ) - 2 := by push_cast; linarith
    positivity
  have hs_sq : ∀ m : ℕ,
      s m ^ 2 = (((2 * m + 4 : ℕ) : ℝ) / (((2 * m + 4 : ℕ) : ℝ) - 2)) / 2 :=
    fun m ↦ Real.sq_sqrt (hs_arg_pos m)
  have hmeas : ∀ m, ∀ k ∈ Finset.Icc 1 (m + 1), AEStronglyMeasurable (X m k) (P m) :=
    fun m k _ ↦ (measurable_of_finite (X m k)).aestronglyMeasurable
  have hindep : ∀ m, ProbabilityTheory.iIndepFun ((Finset.Icc 1 (m + 1)).restrict (X m)) (P m) := by
    intro m
    have hpi : ProbabilityTheory.iIndepFun (fun (i : Fin (m + 1)) (ω : Ω m) ↦ sym m (ω i)) (P m) :=
      ProbabilityTheory.iIndepFun_pi fun _ ↦ (measurable_of_finite (sym m)).aemeasurable
    let e : (Finset.Icc 1 (m + 1) : Set ℕ) → Fin (m + 1) :=
      fun k ↦ ⟨k.1 - 1, by have hk := k.2; simp only [Finset.mem_coe, Finset.mem_Icc] at hk; omega⟩
    have he_inj : Function.Injective e := by
      intro a b hab
      ext
      have ha := a.2; have hb := b.2
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      have hv := congrArg Fin.val hab
      dsimp [e] at hv
      omega
    have hpre := hpi.precomp he_inj
    refine hpre.congr fun k ↦ Eventually.of_forall fun ω ↦ ?_
    have hk : k.1 ∈ Finset.Icc 1 (m + 1) := k.2
    change sym m (ω ⟨k.1 - 1, _⟩) =
      if hk' : k.1 ∈ Finset.Icc 1 (m + 1) then
        sym m (ω ⟨k.1 - 1, by simp only [Finset.mem_Icc] at hk'; omega⟩)
      else 0
    rw [dite_eq_left hk]
  have heval_int : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
      (m : ℕ) (i : Fin (m + 1)) (g : Bool × Bool → E),
      ∫ ω, g (ω i) ∂P m = (4 : ℝ)⁻¹ • ∑ b : Bool × Bool, g b := by
    intro E _ _ _ _ _ _ m i g
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin (m + 1) ↦ μpair) i
    rw [← integral_uniformBoolPair g]
    exact hmp.hasLaw.integral_comp (measurable_of_finite g).aestronglyMeasurable
  have hmean : ∀ m, ∀ k ∈ Finset.Icc 1 (m + 1), ∫ ω, X m k ω ∂P m = 0 := by
    intro m k hk
    have hEq : (fun ω ↦ X m k ω) = fun ω ↦ sym m (ω ⟨k - 1, by
        simp only [Finset.mem_Icc] at hk; omega⟩) := by
      ext ω; dsimp only [X]; rw [dite_eq_left hk]
    rw [hEq]
    refine (heval_int m _ (sym m)).trans ?_
    simp only [sym, qamSign, Fintype.sum_prod_type, Fintype.sum_bool]
    apply Complex.ext <;> simp
  have hre : ∀ m, ∀ k ∈ Finset.Icc 1 (m + 1),
      ∫ ω, (X m k ω).re ^ 2 ∂P m =
        (((2 * m + 4 : ℕ) : ℝ) / (((2 * m + 4 : ℕ) : ℝ) - 2)) / 2 := by
    intro m k hk
    have hEq : (fun ω ↦ (X m k ω).re ^ 2) = fun ω ↦ (sym m (ω ⟨k - 1, by
        simp only [Finset.mem_Icc] at hk; omega⟩)).re ^ 2 := by
      ext ω; dsimp only [X]; rw [dite_eq_left hk]
    rw [hEq]
    refine (heval_int m _ (fun b ↦ (sym m b).re ^ 2)).trans ?_
    simp only [sym, qamSign, Fintype.sum_prod_type, Fintype.sum_bool, smul_eq_mul, ← hs_sq m]
    norm_num
    ring
  have him : ∀ m, ∀ k ∈ Finset.Icc 1 (m + 1),
      ∫ ω, (X m k ω).im ^ 2 ∂P m =
        (((2 * m + 4 : ℕ) : ℝ) / (((2 * m + 4 : ℕ) : ℝ) - 2)) / 2 := by
    intro m k hk
    have hEq : (fun ω ↦ (X m k ω).im ^ 2) = fun ω ↦ (sym m (ω ⟨k - 1, by
        simp only [Finset.mem_Icc] at hk; omega⟩)).im ^ 2 := by
      ext ω; dsimp only [X]; rw [dite_eq_left hk]
    rw [hEq]
    refine (heval_int m _ (fun b ↦ (sym m b).im ^ 2)).trans ?_
    simp only [sym, qamSign, Fintype.sum_prod_type, Fintype.sum_bool, smul_eq_mul, ← hs_sq m]
    norm_num
    ring
  have hcross : ∀ m, ∀ k ∈ Finset.Icc 1 (m + 1),
      ∫ ω, (X m k ω).re * (X m k ω).im ∂P m = 0 := by
    intro m k hk
    have hEq : (fun ω ↦ (X m k ω).re * (X m k ω).im) = fun ω ↦
        (sym m (ω ⟨k - 1, by simp only [Finset.mem_Icc] at hk; omega⟩)).re *
          (sym m (ω ⟨k - 1, by simp only [Finset.mem_Icc] at hk; omega⟩)).im := by
      ext ω; dsimp only [X]; rw [dite_eq_left hk]
    rw [hEq]
    refine (heval_int m _ (fun b ↦ (sym m b).re * (sym m b).im)).trans ?_
    simp only [sym, qamSign, Fintype.sum_prod_type, Fintype.sum_bool, smul_eq_mul]
    norm_num
  have hbound : ∀ m, ∀ k ∈ Finset.Icc 1 (m + 1), ∀ ω, ‖X m k ω‖ ≤ Real.sqrt 2 := by
    intro m k hk ω
    have hXω : X m k ω = sym m (ω ⟨k - 1, by simp only [Finset.mem_Icc] at hk; omega⟩) := by
      dsimp only [X]; rw [dite_eq_left hk]
    rw [hXω]
    rw [Complex.norm_def, Complex.normSq_apply]
    refine Real.sqrt_le_sqrt ?_
    have hsq1 : qamSign (ω ⟨k - 1, by simp only [Finset.mem_Icc] at hk; omega⟩).1 ^ 2 = 1 := by
      cases (ω ⟨k - 1, by simp only [Finset.mem_Icc] at hk; omega⟩).1 <;> simp [qamSign]
    have hsq2 : qamSign (ω ⟨k - 1, by simp only [Finset.mem_Icc] at hk; omega⟩).2 ^ 2 = 1 := by
      cases (ω ⟨k - 1, by simp only [Finset.mem_Icc] at hk; omega⟩).2 <;> simp [qamSign]
    have h2s : 2 * s m ^ 2 ≤ 2 := by
      rw [hs_sq m]
      have hden : (0 : ℝ) < ((2 * m + 4 : ℕ) : ℝ) - 2 := by push_cast; linarith
      rw [show 2 * ((((2 * m + 4 : ℕ) : ℝ) / (((2 * m + 4 : ℕ) : ℝ) - 2)) / 2) =
          ((2 * m + 4 : ℕ) : ℝ) / (((2 * m + 4 : ℕ) : ℝ) - 2) by ring, div_le_iff₀ hden]
      push_cast
      linarith
    dsimp [sym]
    nlinarith [hsq1, hsq2]
  refine ⟨Ω, fun _ ↦ inferInstance, P, fun _ ↦ inferInstance, X, Real.sqrt 2,
    hmeas, hindep, hmean, hre, him, hcross, hbound, ?_, ?_⟩
  · intro n m
    exact ofdmTimeSampleVariance_eq_one n hmeas hindep hmean hre him hcross hbound m
  · intro n
    exact ofdmTimeSample_tendstoInDistribution_gaussianReal n hmeas hindep hmean hre him hcross
      hbound HasLaw.id

private lemma spadCondVar_nonneg {ψ₁ ψ₂ κb κt Ts τd : ℝ} {Na : ℕ}
    (hκ : κb ≤ κt) (hb : 0 ≤ ψ₁ * κb + ψ₂) (ht : 0 ≤ ψ₁ * κt + ψ₂)
    (hτ0 : 0 ≤ τd) (hτTs : τd ≤ Ts) (hTs : 0 < Ts) (hNa : 0 < Na) (x : ℝ) :
    0 ≤ spadCondVar ψ₁ ψ₂ κb κt hκ Ts τd Na x := by
  have hmem := ofdmClip_mem_Icc κb κt hκ x
  have hlam : 0 ≤ ψ₁ * ofdmClip κb κt hκ x + ψ₂ := by
    by_cases hψ : 0 ≤ ψ₁
    · exact hb.trans (by nlinarith [hmem.1])
    · exact ht.trans (by nlinarith [hmem.2])
  have heq : spadCondVar ψ₁ ψ₂ κb κt hκ Ts τd Na x =
      pqArraySpadVar (ψ₁ * ofdmClip κb κt hκ x + ψ₂) Ts τd Na := by
    rw [spadCondVar_apply, spadCondVarCore_apply, pqArraySpadVar_def]
    ring
  rw [heq]
  exact pqArraySpadVar_nonneg hlam hτ0 hτTs hTs hNa

/-- Concrete joint non-vacuity witness for the entire frequency-domain OFDM SPAD channel model. -/
public theorem exists_ofdmFFT_channel_noise_witness {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {ψ₁ ψ₂ κb κt Ts τd : ℝ} {Na : ℕ} (hκ : κb < κt) (hψ₁ : ψ₁ ≠ 0)
    (hb : 0 ≤ ψ₁ * κb + ψ₂) (ht : 0 ≤ ψ₁ * κt + ψ₂)
    (hτ0 : 0 ≤ τd) (hτTs : τd ≤ Ts) (hTs : 0 < Ts) (hNa : 0 < Na) :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (x wd ws : ZMod K → Ω → ℝ),
      (∃ k : ZMod K, k ≠ 0) ∧
      0 < spadDistortNoiseVar ψ₁ ψ₂ κb κt Ts τd Na ∧
      0 < spadShotNoiseVarClosed ψ₁ ψ₂ κb κt Ts τd Na ∧
      (∀ n, HasLaw (x n) (gaussianReal 0 1) P) ∧
      (∀ k : ZMod K, k ≠ 0 →
        ∫ ω, ofdmFFT K (WithLp.toLp 2 fun n ↦ (wd n ω : ℂ)) k ∂P = 0) ∧
      (∀ k : ZMod K, k ≠ 0 →
        ∫ ω, ‖ofdmFFT K (WithLp.toLp 2 fun n ↦ (wd n ω : ℂ)) k‖ ^ 2 ∂P =
          spadDistortNoiseVar ψ₁ ψ₂ κb κt Ts τd Na) ∧
      (∀ k : ZMod K,
        ∫ ω, ofdmFFT K (WithLp.toLp 2 fun n ↦ (x n ω : ℂ)) k *
            starRingEnd ℂ (ofdmFFT K (WithLp.toLp 2 fun n ↦ (wd n ω : ℂ)) k) ∂P = 0) ∧
      (∀ k : ZMod K,
        ∫ ω, ‖ofdmFFT K (WithLp.toLp 2 fun n ↦ (ws n ω : ℂ)) k‖ ^ 2 ∂P =
          spadShotNoiseVarClosed ψ₁ ψ₂ κb κt Ts τd Na) := by
  let ν : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let Ω : Type := ZMod K → ℝ × ℝ
  let P : Measure Ω := Measure.pi (fun _ : ZMod K ↦ ν)
  let x : ZMod K → Ω → ℝ := fun n ω ↦ (ω n).1
  let wd : ZMod K → Ω → ℝ := fun n ω ↦ spadDistortNoise ψ₁ ψ₂ κb κt hκ.le Ts τd Na (x n ω)
  let g_ws : ℝ × ℝ → ℝ := fun p ↦
    Real.sqrt (spadCondVar ψ₁ ψ₂ κb κt hκ.le Ts τd Na p.1) * p.2
  let ws : ZMod K → Ω → ℝ := fun n ω ↦ g_ws (ω n)
  have hmp_eval : ∀ n : ZMod K, MeasurePreserving (Function.eval n) P ν :=
    fun n ↦ MeasureTheory.measurePreserving_eval (fun _ : ZMod K ↦ ν) n
  have hmp_x : ∀ n : ZMod K, MeasurePreserving (x n) P (gaussianReal 0 1) :=
    fun n ↦ MeasureTheory.measurePreserving_fst.comp (hmp_eval n)
  have hxLaw : ∀ n : ZMod K, HasLaw (x n) (gaussianReal 0 1) P :=
    fun n ↦ (hmp_x n).hasLaw
  have hindep_coord : ProbabilityTheory.iIndepFun (fun (n : ZMod K) (ω : Ω) ↦ ω n) P :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have hxMem : ∀ n : ZMod K, MemLp (x n) 2 P := fun n ↦
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).comp_measurePreserving
      (hmp_x n)
  have hwdMem : ∀ n : ZMod K, MemLp (wd n) 2 P := fun n ↦
    (memLp_two_spadDistortNoise ψ₁ ψ₂ κb κt hκ.le Ts τd Na).comp_measurePreserving (hmp_x n)
  have hwdMean : ∀ n : ZMod K,
      ∫ ω, wd n ω ∂P = ∫ t, spadDistortNoise ψ₁ ψ₂ κb κt hκ.le Ts τd Na t ∂(gaussianReal 0 1) :=
    fun n ↦ (hxLaw n).integral_comp
      (continuous_spadDistortNoise ψ₁ ψ₂ κb κt hκ.le Ts τd Na).measurable.aestronglyMeasurable
  have hwdVar : ∀ n : ZMod K,
      ProbabilityTheory.variance (wd n) P = spadDistortNoiseVar ψ₁ ψ₂ κb κt Ts τd Na := by
    intro n
    rw [← variance_spadDistortNoise_eq ψ₁ ψ₂ hκ.le Ts τd hNa,
      ProbabilityTheory.variance_eq_integral (hwdMem n).aemeasurable,
      ProbabilityTheory.variance_eq_integral
        (memLp_two_spadDistortNoise ψ₁ ψ₂ κb κt hκ.le Ts τd Na).aemeasurable,
      hwdMean n]
    let c : ℝ := ∫ t, spadDistortNoise ψ₁ ψ₂ κb κt hκ.le Ts τd Na t ∂(gaussianReal 0 1)
    change ∫ ω, ((fun t : ℝ ↦ (spadDistortNoise ψ₁ ψ₂ κb κt hκ.le Ts τd Na t - c) ^ 2) ∘ x n) ω ∂P =
      ∫ t, (spadDistortNoise ψ₁ ψ₂ κb κt hκ.le Ts τd Na t - c) ^ 2 ∂(gaussianReal 0 1)
    exact (hxLaw n).integral_comp
      (((continuous_spadDistortNoise ψ₁ ψ₂ κb κt hκ.le Ts τd Na).sub
        continuous_const).pow 2).measurable.aestronglyMeasurable
  have hwdUncorr : ∀ n m : ZMod K, n ≠ m → ProbabilityTheory.covariance (wd n) (wd m) P = 0 := by
    intro n m hnm
    have hind : ProbabilityTheory.IndepFun (wd n) (wd m) P :=
      (hindep_coord.indepFun hnm).comp
        ((continuous_spadDistortNoise ψ₁ ψ₂ κb κt hκ.le Ts τd Na).measurable.comp measurable_fst)
        ((continuous_spadDistortNoise ψ₁ ψ₂ κb κt hκ.le Ts τd Na).measurable.comp measurable_fst)
    exact hind.covariance_eq_zero (hwdMem n) (hwdMem m)
  have horth : ∀ n m : ZMod K, ∫ ω, x n ω * wd m ω ∂P = 0 := by
    intro n m
    by_cases hnm : n = m
    · subst hnm
      have hcomp := (hxLaw n).integral_comp
        (f := fun t : ℝ ↦ t * spadDistortNoise ψ₁ ψ₂ κb κt hκ.le Ts τd Na t)
        (continuous_id.mul
          (continuous_spadDistortNoise ψ₁ ψ₂ κb κt hκ.le Ts τd Na)).measurable.aestronglyMeasurable
      change ∫ ω, ((fun t : ℝ ↦ t * spadDistortNoise ψ₁ ψ₂ κb κt hκ.le Ts τd Na t) ∘ x n) ω ∂P = 0
      rw [hcomp]
      simp_rw [spadDistortNoise_apply]
      exact bussgang_orthogonality
        ((memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).integrable_mul
          (memLp_two_spadDistort ψ₁ ψ₂ κb κt hκ.le Ts τd Na))
    · have hind : ProbabilityTheory.IndepFun (x n) (wd m) P :=
        (hindep_coord.indepFun hnm).comp measurable_fst
          ((continuous_spadDistortNoise ψ₁ ψ₂ κb κt hκ.le Ts τd Na).measurable.comp measurable_fst)
      have hcov := ProbabilityTheory.covariance_eq_sub (hxMem n) (hwdMem m)
      have hx0 : ∫ ω, x n ω ∂P = 0 := by
        change ∫ ω, (id ∘ x n) ω ∂P = 0
        rw [(hxLaw n).integral_comp measurable_id.aestronglyMeasurable]
        simp only [id_eq]
        exact integral_id_gaussianReal
      rw [hind.covariance_eq_zero (hxMem n) (hwdMem m), hx0, zero_mul, sub_zero] at hcov
      exact hcov.symm
  have hg_cont : Continuous g_ws :=
    ((continuous_spadCondVar ψ₁ ψ₂ κb κt hκ.le Ts τd Na).comp continuous_fst).sqrt.mul
      continuous_snd
  have hg_mem : MemLp g_ws 2 ν := by
    have hbdd : ∃ C : ℝ, ∀ u : ℝ, ‖Real.sqrt (spadCondVar ψ₁ ψ₂ κb κt hκ.le Ts τd Na u)‖ ≤ C := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((continuous_spadCondVarCore ψ₁ ψ₂ Ts τd Na).sqrt.continuousOn (s := Set.Icc κb κt))
      refine ⟨C, fun u ↦ ?_⟩
      rw [spadCondVar_apply]
      exact hC (ofdmClip κb κt hκ.le u) (ofdmClip_mem_Icc κb κt hκ.le u)
    obtain ⟨C, hC⟩ := hbdd
    have hsnd : MemLp (fun p : ℝ × ℝ ↦ p.2) 2 ν :=
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).comp_measurePreserving
        MeasureTheory.measurePreserving_snd
    exact MeasureTheory.MemLp.of_le_mul hsnd hg_cont.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        change |Real.sqrt (spadCondVar ψ₁ ψ₂ κb κt hκ.le Ts τd Na p.1) * p.2| ≤ C * |p.2|
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hC p.1) (abs_nonneg _))
  have hwsMem : ∀ n : ZMod K, MemLp (ws n) 2 P :=
    fun n ↦ hg_mem.comp_measurePreserving (hmp_eval n)
  have hwsMean : ∀ n : ZMod K, ∫ ω, ws n ω ∂P = 0 := by
    intro n
    change ∫ ω, (g_ws ∘ Function.eval n) ω ∂P = 0
    rw [(hmp_eval n).hasLaw.integral_comp hg_cont.aestronglyMeasurable]
    change ∫ p : ℝ × ℝ, Real.sqrt (spadCondVar ψ₁ ψ₂ κb κt hκ.le Ts τd Na p.1) * p.2 ∂ν = 0
    dsimp only [ν]
    rw [MeasureTheory.integral_prod_mul
        (fun u : ℝ ↦ Real.sqrt (spadCondVar ψ₁ ψ₂ κb κt hκ.le Ts τd Na u)) (fun v : ℝ ↦ v),
      integral_id_gaussianReal, mul_zero]
  have hwsUncorr : ∀ n m : ZMod K, n ≠ m → ProbabilityTheory.covariance (ws n) (ws m) P = 0 := by
    intro n m hnm
    have hind : ProbabilityTheory.IndepFun (ws n) (ws m) P :=
      (hindep_coord.indepFun hnm).comp hg_cont.measurable hg_cont.measurable
    exact hind.covariance_eq_zero (hwsMem n) (hwsMem m)
  have hwsCondVar : ∀ n : ZMod K,
      ProbabilityTheory.variance (ws n) P =
        ∫ ω, spadCondVar ψ₁ ψ₂ κb κt hκ.le Ts τd Na (x n ω) ∂P := by
    intro n
    rw [ProbabilityTheory.variance_of_integral_eq_zero (hwsMem n).aemeasurable (hwsMean n)]
    change ∫ ω, ((g_ws ^ 2) ∘ Function.eval n) ω ∂P = _
    rw [(hmp_eval n).hasLaw.integral_comp (hg_cont.pow 2).aestronglyMeasurable]
    have hsq_eq : (fun p : ℝ × ℝ ↦ g_ws p ^ 2) =
        fun p : ℝ × ℝ ↦ spadCondVar ψ₁ ψ₂ κb κt hκ.le Ts τd Na p.1 * p.2 ^ 2 := by
      ext p
      change (Real.sqrt (spadCondVar ψ₁ ψ₂ κb κt hκ.le Ts τd Na p.1) * p.2) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt (spadCondVar_nonneg hκ.le hb ht hτ0 hτTs hTs hNa p.1)]
    have hvar_std : ∫ v : ℝ, v ^ 2 ∂(gaussianReal 0 1) = 1 := by
      have hv := ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := 1)
      rw [ProbabilityTheory.variance_of_integral_eq_zero aemeasurable_id integral_id_gaussianReal]
        at hv
      simpa using hv
    change ∫ p : ℝ × ℝ, g_ws p ^ 2 ∂ν = _
    dsimp only [ν]
    rw [hsq_eq, MeasureTheory.integral_prod_mul (spadCondVar ψ₁ ψ₂ κb κt hκ.le Ts τd Na)
        (fun v : ℝ ↦ v ^ 2), hvar_std, mul_one]
    exact ((hxLaw n).integral_comp
      (continuous_spadCondVar ψ₁ ψ₂ κb κt hκ.le Ts τd Na).measurable.aestronglyMeasurable).symm
  have hex_k : ∃ k : ZMod K, k ≠ 0 := by
    refine ⟨(1 : ZMod K), ?_⟩
    have : Fact (1 < K) := ⟨by omega⟩
    exact one_ne_zero
  refine ⟨Ω, inferInstance, P, inferInstance, x, wd, ws, hex_k,
    spadDistortNoiseVar_pos hκ hψ₁ hTs.ne' hNa,
    spadShotNoiseVarClosed_pos hκ hψ₁ hb ht hτ0 hτTs hTs hNa, hxLaw,
    fun k hk ↦ ofdmFFT_distortNoise_integral_eq_zero hwdMem hwdMean hk,
    fun k hk ↦ ofdmFFT_distortNoise_sq_mean hwdMem hwdMean hwdVar hwdUncorr hk,
    fun k ↦ ofdmFFT_signal_distortNoise_orthogonal hxMem hwdMem horth k,
    fun k ↦ ofdmFFT_shotNoise_sq_mean_eq_spadShotNoiseVarClosed hκ.le hTs.ne' hNa hxLaw hwsMem
      hwsMean hwsUncorr hwsCondVar k⟩

/-- Joint non-vacuity witness for well-posed DCO-OFDM + PQ-SPAD system parameters and positive
communication SNR. -/
public theorem exists_wellPosed_spad_ofdm_system :
    ∃ (tx : DcoOfdmTransmitter) (rx : SpadReceiver) (ζ : ℝ),
      tx.IsWellPosed ∧ rx.IsWellPosed ∧ 0 < ζ ∧
        0 < ofdmSNR
          (spadGainClosed
            (spadCoeffPsi1 (signalCoeffCs rx.pde ζ rx.afterpulsingProb rx.crosstalkProb
              rx.photonEnergy) (txScale tx.pMin tx.pMax tx.κb tx.κt))
            (spadCoeffPsi2 (signalCoeffCs rx.pde ζ rx.afterpulsingProb rx.crosstalkProb
              rx.photonEnergy) (txBias tx.pMin tx.pMax tx.κb tx.κt)
              (noiseCoeffCn rx.dcr rx.bgPhotonRate rx.afterpulsingProb rx.crosstalkProb))
            tx.κb tx.κt rx.sampleDuration rx.deadTime rx.arraySize)
          (spadDistortNoiseVar
            (spadCoeffPsi1 (signalCoeffCs rx.pde ζ rx.afterpulsingProb rx.crosstalkProb
              rx.photonEnergy) (txScale tx.pMin tx.pMax tx.κb tx.κt))
            (spadCoeffPsi2 (signalCoeffCs rx.pde ζ rx.afterpulsingProb rx.crosstalkProb
              rx.photonEnergy) (txBias tx.pMin tx.pMax tx.κb tx.κt)
              (noiseCoeffCn rx.dcr rx.bgPhotonRate rx.afterpulsingProb rx.crosstalkProb))
            tx.κb tx.κt rx.sampleDuration rx.deadTime rx.arraySize)
          (spadShotNoiseVarClosed
            (spadCoeffPsi1 (signalCoeffCs rx.pde ζ rx.afterpulsingProb rx.crosstalkProb
              rx.photonEnergy) (txScale tx.pMin tx.pMax tx.κb tx.κt))
            (spadCoeffPsi2 (signalCoeffCs rx.pde ζ rx.afterpulsingProb rx.crosstalkProb
              rx.photonEnergy) (txBias tx.pMin tx.pMax tx.κb tx.κt)
              (noiseCoeffCn rx.dcr rx.bgPhotonRate rx.afterpulsingProb rx.crosstalkProb))
            tx.κb tx.κt rx.sampleDuration rx.deadTime rx.arraySize)
          tx.fftSize := by
  refine ⟨benchmarkTransmitter, benchmarkSpadReceiver, 1e-5,
    benchmarkTransmitter_isWellPosed, benchmarkSpadReceiver_isWellPosed, by norm_num, ?_⟩
  rw [← benchmarkPsi1_def, ← benchmarkPsi2_def, ← benchmarkSystemSNR_def]
  exact (benchmarkSystem_wellPosed (ζ := 1e-5) (by norm_num) (by norm_num)).2.2.1

end NonVacuityWitnesses

end Papers.arxiv_2206_02062
