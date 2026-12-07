module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangfang Liu, Wanjie Tong, Yang Yang,
   Zhengfen Sun, Caili Guo, "Task-Oriented Image Semantic Communication Based on Rate-Distortion
   Theory", arXiv:2201.10929 (v3), https://arxiv.org/abs/2201.10929. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Kernel.DensityFilter
public import Papers.arxiv_2201_10929.TaskDistortion

import PaperLib.Statistics.Bayesian.NormalInverseGamma

/-!
# Variational Loss Relaxation and Mutual Information Interpretation

Formalization of Section IV-A, Section IV-B, and Section V-C of *Task-Oriented Image Semantic
Communication Based on Rate-Distortion Theory* (`arXiv:2201.10929v3`):
1. Uniform additive quantization noise unbiasedness (`quantizer_noise_expectation_zero`,
   `quantizer_unbiased_integral`, `quantizer_rv_unbiased`), factorized Gaussian mixture bin
   probabilities and base-2 rate loss (`gmmBinProb_pos_and_le_one`,
   `gmmRateLossBase2_eq_sum_neg_logb`, `gmmRateLossBase2_nonneg`), and the deterministic-encoder
   entropy rate bound (`rate_le_latentEntropy_of_deterministic_encoder`).
2. Variational cross-entropy decomposition
   (`neg_expectedLogCondRV_eq_condKL_add_condEntropy_paper`), Barber–Agakov downstream mutual
   information lower bound (`downstreamMutualInfo_ge_entropy_add_expectedLogCond`), variational
   upper bound on task-relevant distortion (`taskDistortion_le_variational_upper`), and the
   coupled headline TOSC-SR relaxed loss inequality (`toscSrObjective_le_relaxedLoss`) with exact
   attainment (`toscSrObjective_eq_relaxedLoss_of_latent_recovery`,
   `toscSrObjective_eq_relaxedLoss`).
3. Mutual information interpretation: isotropic Gaussian semantic decoder negative log-likelihood
   and MSE identity on `TauCeti.Probability.multivariateGaussianPDFReal` over
   `EuclideanSpace ℝ (Fin D)` (`gaussianDecoder_negLogLik_eq_pixelDistortion`,
   `gaussianDecoder_negLogLik_eq_expectedPixelDistortion`), end-to-end `SemanticCodec` data
   processing chain (`downstream_task_dpi_chain`), and MINE / CLUB mutual information bounds
   (`mineLowerBound_rv_le_toReal_mutualInfo`, `mine_and_club_bounds`).
4. Non-degenerate witnesses on `EuclideanSpace ℝ (Fin 2)` and `ℂ`
   (`exists_variationalLoss_nonvacuity_witness`) covering both strictly lossy noisy/deterministic
   compression and exact latent recovery.

## Source correspondence

In `main.tex` (`arXiv:2201.10929v3`):
- Section IV-A (Eqs. (24)–(27), `main.tex:445–459`):
  `quantizer_noise_expectation_zero`, `quantizer_unbiased_integral`, `quantizer_rv_unbiased`,
  `integrable_gaussianMixturePDFReal`, `integral_gaussianMixturePDFReal_eq_one`,
  `gmmBinProb_pos_and_le_one`, `gmmRateLossBase2_eq_sum_neg_logb`, `gmmRateLossBase2_nonneg`.
- Section IV-B1 (Eqs. (28)–(35), `main.tex:474–515`):
  `rate_le_latentEntropy_of_deterministic_encoder`,
  `neg_expectedLogCondRV_eq_condKL_add_condEntropy_paper`,
  `downstreamMutualInfo_ge_entropy_add_expectedLogCond`, `taskDistortion_le_variational_upper`,
  `toscSrObjective_le_relaxedLoss`, `toscSrObjective_eq_relaxedLoss_of_latent_recovery`,
  `toscSrObjective_eq_relaxedLoss`.
- Section IV-B2 & Section V-C (Eqs. (36)–(44), `main.tex:523–609`, `918–932`):
  `gaussianDecoder_negLogLik_eq_pixelDistortion`,
  `gaussianDecoder_negLogLik_eq_expectedPixelDistortion`, `downstream_task_dpi_chain`,
  `mineLowerBound_rv_le_toReal_mutualInfo`, `mine_and_club_bounds`.

## Formalization Notes

See `Papers/arxiv_2201_10929/Errata.lean` and `README.md#formalization-notes` for compiled
discrepancies in `arXiv:2201.10929v3` (repaired Eq. (25) Gaussian mixture density, repaired
Eqs. (40)–(41) isotropic Gaussian decoder variance scaling, and repaired Eq. (44) CLUB contrastive
subtraction sign).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Convexity MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2201_10929

section QuantizerAndRate

/-- Zero expectation of the uniform additive quantization noise $\mathcal{U}(-1/2, 1/2)$
(Section IV-A, Eq. (24), `main.tex:445–447`). -/
theorem quantizer_noise_expectation_zero :
    ∫ u in Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ), u = 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  have hderiv : ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
      HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := fun x _ ↦ by
    simpa using ((hasDerivAt_pow 2 x).div_const 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuous_id.intervalIntegrable _ _)]
  norm_num

/-- Unbiasedness of the uniform-noise proxy quantizer $\bm{z} = \bm{e} + \mathcal{U}(-1/2, 1/2)$:
integrating $e + u$ against Lebesgue measure on $[-1/2, 1/2]$ recovers $e$ (Section IV-A,
Eq. (24), `main.tex:445–447`). -/
theorem quantizer_unbiased_integral (e : ℝ) :
    ∫ u in Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ), (e + u) = e := by
  have hs : IntegrableOn (fun _ : ℝ ↦ e) (Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hid : IntegrableOn (fun u : ℝ ↦ u) (Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)) :=
    continuous_id.continuousOn.integrableOn_Icc
  rw [integral_add hs hid, quantizer_noise_expectation_zero, add_zero, setIntegral_const,
    Real.volume_real_Icc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  norm_num

/-- Random-variable unbiasedness of the uniform-noise proxy quantizer: if `U` has uniform law
on `[-1/2, 1/2]` under `P`, then `∫ ω, (e + U ω) ∂P = e` (Section IV-A, Eq. (24)). -/
theorem quantizer_rv_unbiased {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {U : Ω → ℝ} (hU_meas : AEMeasurable U P)
    (hU_law : P.map U = volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ))) (e : ℝ) :
    ∫ ω, (e + U ω) ∂P = e := by
  have hcont : AEStronglyMeasurable (fun u : ℝ ↦ e + u) (P.map U) :=
    (continuous_const.add continuous_id).aestronglyMeasurable
  rw [← integral_map hU_meas hcont, hU_law]
  exact quantizer_unbiased_integral e

/-- Lebesgue integrability of the canonical univariate Gaussian mixture density
`TauCeti.Probability.gaussianMixturePDFReal p m v` on `ℝ` (Section IV-A, repaired Eq. (25)). -/
theorem integrable_gaussianMixturePDFReal {ι : Type*} [Fintype ι]
    (p : StdSimplex ℝ≥0 ι) (m : ι → ℝ) (v : ι → ℝ≥0) :
    Integrable (gaussianMixturePDFReal p m v) volume := by
  have hfun : gaussianMixturePDFReal p m v =
      fun x ↦ ∑ i : ι, (p.weights i : ℝ) * gaussianPDFReal (m i) (v i) x :=
    funext (gaussianMixturePDFReal_def p m v)
  rw [hfun]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_gaussianPDFReal (m i) (v i)).const_mul (p.weights i : ℝ)

/-- Total mass `1` of `TauCeti.Probability.gaussianMixturePDFReal p m v` on `ℝ` when every
active component has nonzero variance `v i ≠ 0` (Section IV-A, repaired Eq. (25)). -/
theorem integral_gaussianMixturePDFReal_eq_one {ι : Type*} [Fintype ι]
    (p : StdSimplex ℝ≥0 ι) (m : ι → ℝ) {v : ι → ℝ≥0}
    (hv : ∀ i, 0 < p.weights i → v i ≠ 0) :
    ∫ x : ℝ, gaussianMixturePDFReal p m v x = 1 := by
  have hfun : gaussianMixturePDFReal p m v =
      fun x ↦ ∑ i : ι, (p.weights i : ℝ) * gaussianPDFReal (m i) (v i) x :=
    funext (gaussianMixturePDFReal_def p m v)
  rw [hfun, integral_finsetSum Finset.univ fun i _ ↦
    (integrable_gaussianPDFReal (m i) (v i)).const_mul (p.weights i : ℝ)]
  have hterm : ∀ i : ι,
      (∫ x : ℝ, (p.weights i : ℝ) * gaussianPDFReal (m i) (v i) x) = (p.weights i : ℝ) :=
    fun i ↦ by
      by_cases hw : p.weights i = 0
      · simp [hw]
      · have hw_pos : 0 < p.weights i := pos_iff_ne_zero.mpr hw
        rw [integral_const_mul, integral_gaussianPDFReal_eq_one (m i) (hv i hw_pos), mul_one]
  simp_rw [hterm]
  exact_mod_cast p.total_of_fintype

/-- Unit-bin quantized probability `gmmBinProb p m v z` lies strictly in `(0, 1]` whenever all
active mixture components have nonzero variance (Section IV-A, Eq. (26), lines 453–455). -/
theorem gmmBinProb_pos_and_le_one {ι : Type*} [Fintype ι]
    (p : StdSimplex ℝ≥0 ι) (m : ι → ℝ) {v : ι → ℝ≥0}
    (hv : ∀ i, 0 < p.weights i → v i ≠ 0) (z : ℝ) :
    0 < gmmBinProb p m v z ∧ gmmBinProb p m v z ≤ 1 := by
  have hex : ∃ i : ι, 0 < p.weights i ∧ v i ≠ 0 := by
    have hsum : ∑ i : ι, p.weights i = 1 := p.total_of_fintype
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [hsum]; exact one_ne_zero : (∑ i : ι, p.weights i) ≠ 0)
    have hw_pos : 0 < p.weights i₀ := pos_iff_ne_zero.mpr hi₀
    exact ⟨i₀, hw_pos, hv i₀ hw_pos⟩
  have hint := integrable_gaussianMixturePDFReal p m v
  rw [gmmBinProb_def]
  refine ⟨?_, ?_⟩
  · have hmeas : 0 < (volume : Measure ℝ) (Set.Icc (z - 1 / 2) (z + 1 / 2)) := by
      rw [Real.volume_Icc]
      norm_num
    exact (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ (gaussianMixturePDFReal_nonneg p m v)) hint.integrableOn).2 (by
        have hsup : Function.support (gaussianMixturePDFReal p m v) ∩
            Set.Icc (z - 1 / 2) (z + 1 / 2) = Set.Icc (z - 1 / 2) (z + 1 / 2) := by
          ext x
          simp [(gaussianMixturePDFReal_pos hex x).ne']
        rwa [hsup])
  · rw [← integral_gaussianMixturePDFReal_eq_one p m hv]
    exact setIntegral_le_integral hint (ae_of_all _ (gaussianMixturePDFReal_nonneg p m v))

/-- Additive coordinate decomposition of the base-2 factorized Gaussian mixture rate loss
$L_R(\bm{z}) = -\log_2 \prod_i p(z_i) = \sum_i (-\log_2 p(z_i))$ (Section IV-A, Eq. (27),
lines 457–459). -/
theorem gmmRateLossBase2_eq_sum_neg_logb {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : StdSimplex ℝ≥0 ι) (m : ι → ℝ) {v : ι → ℝ≥0}
    (hv : ∀ i, 0 < p.weights i → v i ≠ 0) (z : κ → ℝ) :
    gmmRateLossBase2 p m v z = ∑ k : κ, (- Real.logb 2 (gmmBinProb p m v (z k))) := by
  rw [gmmRateLossBase2_def, Real.logb, Real.log_prod fun k _ ↦
    (gmmBinProb_pos_and_le_one p m hv (z k)).1.ne', Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.logb]

/-- Nonnegativity of `gmmRateLossBase2 p m v z` when active mixture components have positive
variance, since each bin probability satisfies $0 < p(z_k) \le 1$ (Section IV-A, Eq. (27)). -/
theorem gmmRateLossBase2_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : StdSimplex ℝ≥0 ι) (m : ι → ℝ) {v : ι → ℝ≥0}
    (hv : ∀ i, 0 < p.weights i → v i ≠ 0) (z : κ → ℝ) :
    0 ≤ gmmRateLossBase2 p m v z := by
  rw [gmmRateLossBase2_eq_sum_neg_logb p m hv z]
  refine Finset.sum_nonneg fun k _ ↦ neg_nonneg.mpr ?_
  obtain ⟨hpos, hle⟩ := gmmBinProb_pos_and_le_one p m hv (z k)
  exact Real.logb_nonpos one_lt_two hpos.le hle

/-- **Entropy Rate Bound under Deterministic Semantic Encoding** (Section IV-B1, Eq. (29),
lines 478–481): under the Markov chain `X - Z - XHat` and a deterministic encoder `Z = enc ∘ X`,
data processing gives `I(X; XHat) ≤ I(X; Z)`, determinism gives `H(Z | X) = 0` and
`I(X; Z) = H(Z)`, and hence `I(X; XHat) ≤ H(Z)`. -/
theorem rate_le_latentEntropy_of_deterministic_encoder
    {Ω ιX ιZ ιXHat : Type*} [MeasurableSpace Ω]
    [Fintype ιX] [Fintype ιZ] [Finite ιXHat]
    [MeasurableSpace ιX] [MeasurableSingletonClass ιX]
    [MeasurableSpace ιZ] [MeasurableSingletonClass ιZ]
    [MeasurableSpace ιXHat] [MeasurableSingletonClass ιXHat]
    {X : Ω → ιX} {Z : Ω → ιZ} {XHat : Ω → ιXHat} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hXHat : AEMeasurable XHat P)
    (hmarkov : IsMarkovTriple X Z XHat P) (enc : ιX → ιZ) (hdet : Z = enc ∘ X) :
    (mutualInfoRV X XHat P).toReal ≤ (mutualInfoRV X Z P).toReal ∧
      condEntropyRVReal Z X P = 0 ∧
      (mutualInfoRV X Z P).toReal = shannonEntropyRVReal Z P ∧
      (mutualInfoRV X XHat P).toReal ≤ shannonEntropyRVReal Z P := by
  have hZ : AEMeasurable Z P := hdet ▸ Measurable.of_discrete.comp_aemeasurable hX
  have hdpi : (mutualInfoRV X XHat P).toReal ≤ (mutualInfoRV X Z P).toReal :=
    toReal_mutualInfoRV_le_of_isMarkovTriple hX hZ hXHat hmarkov
  have hcond : condEntropyRVReal Z X P = 0 := by
    rw [hdet]
    exact condEntropyRVReal_comp_self Measurable.of_discrete hX
  have hmi : (mutualInfoRV X Z P).toReal = shannonEntropyRVReal Z P := by
    rw [mutualInfoRV_comm hX hZ, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZ hX,
      hcond, sub_zero]
  exact ⟨hdpi, hcond, hmi, hdpi.trans_eq hmi⟩

end QuantizerAndRate

section VariationalRelaxation

/-- **Variational cross-entropy decomposition** (Section IV-B1, Eq. (32), line 497):
$-\mathbb{E}_{P(\hat{X}, Y)}[\log q(\bm{y} \mid \hat{\bm{x}})] =
D_{\mathrm{KL}}(p(\bm{y} \mid \hat{\bm{x}}) \Vert q(\bm{y} \mid \hat{\bm{x}})) +
H(Y \mid \hat{X})$. -/
theorem neg_expectedLogCondRV_eq_condKL_add_condEntropy_paper
    {Ω ιXHat ιY : Type*} [MeasurableSpace Ω]
    [Fintype ιXHat] [Fintype ιY]
    [MeasurableSpace ιXHat] [MeasurableSingletonClass ιXHat]
    [MeasurableSpace ιY] [MeasurableSingletonClass ιY]
    {XHat : Ω → ιXHat} {Y : Ω → ιY} {P : Measure Ω} [IsFiniteMeasure P]
    (hXHat : AEMeasurable XHat P) (hY : AEMeasurable Y P) (qVar : ιXHat → ιY → ℝ)
    (hsupp : ∀ xHat y, qVar xHat y = 0 → P.real {ω | XHat ω = xHat ∧ Y ω = y} = 0) :
    - expectedLogCondRV XHat Y P qVar =
      (∑ xHat : ιXHat, P.real {ω | XHat ω = xHat} *
        discreteKLDiv (fun y ↦ condProbRV Y XHat P y xHat) (qVar xHat)) +
        condEntropyRVReal Y XHat P :=
  neg_expectedLogCondRV_eq_condKL_add_condEntropy hXHat hY qVar hsupp

/-- **Barber–Agakov downstream mutual information lower bound** (Section IV-B1, Eqs. (30)–(31),
lines 483–493): for any sub-normalized variational recognition distribution `qVar` compatible
with the support of `(XHat, Y)`, `shannonEntropyRVReal Y P + expectedLogCondRV XHat Y P qVar ≤
(mutualInfoRV XHat Y P).toReal`. -/
theorem downstreamMutualInfo_ge_entropy_add_expectedLogCond
    {Ω ιXHat ιY : Type*} [MeasurableSpace Ω]
    [Fintype ιXHat] [Fintype ιY]
    [MeasurableSpace ιXHat] [MeasurableSingletonClass ιXHat]
    [MeasurableSpace ιY] [MeasurableSingletonClass ιY]
    {XHat : Ω → ιXHat} {Y : Ω → ιY} {P : Measure Ω} [IsProbabilityMeasure P]
    (hXHat : AEMeasurable XHat P) (hY : AEMeasurable Y P) (qVar : ιXHat → ιY → ℝ)
    (hq_nn : ∀ xHat y, 0 ≤ qVar xHat y)
    (hq_sum : ∀ xHat, (∑ y : ιY, qVar xHat y) ≤ 1)
    (hsupp : ∀ xHat y, qVar xHat y = 0 → P.real {ω | XHat ω = xHat ∧ Y ω = y} = 0) :
    shannonEntropyRVReal Y P + expectedLogCondRV XHat Y P qVar ≤
      (mutualInfoRV XHat Y P).toReal := by
  have hkl_nn : 0 ≤ ∑ xHat : ιXHat, P.real {ω | XHat ω = xHat} *
      discreteKLDiv (fun y ↦ condProbRV Y XHat P y xHat) (qVar xHat) := by
    refine Finset.sum_nonneg fun xHat _ ↦ ?_
    by_cases hxh0 : P.real {ω | XHat ω = xHat} = 0
    · simp [hxh0]
    · refine mul_nonneg measureReal_nonneg (discreteKLDiv_nonneg_of_sum_le
        (fun y ↦ condProbRV_nonneg Y XHat P y xHat) (hq_nn xHat)
        ((hq_sum xHat).trans (sum_condProbRV_eq_one Y XHat P hY hXHat hxh0).symm.le)
        fun y hqy ↦ ?_)
      have hcomm : {ω | Y ω = y ∧ XHat ω = xHat} = {ω | XHat ω = xHat ∧ Y ω = y} := by
        ext ω; exact and_comm
      rw [condProbRV_def, hcomm, hsupp xHat y hqy, zero_div]
  have hid := neg_expectedLogCondRV_eq_condKL_add_condEntropy_paper hXHat hY qVar hsupp
  rw [mutualInfoRV_comm hXHat hY, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY hXHat]
  linarith

/-- **Variational upper bound on task-relevant distortion** (Section IV-B1, Eq. (33),
lines 501–506): under the Markov chain `Y - X - XHat`,
`expectedCondKLDiv X XHat Y P ≤ (mutualInfoRV X Y P).toReal - shannonEntropyRVReal Y P -
expectedLogCondRV XHat Y P qVar`. -/
theorem taskDistortion_le_variational_upper
    {Ω ιX ιXHat ιY : Type*} [MeasurableSpace Ω]
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    [MeasurableSpace ιX] [MeasurableSingletonClass ιX]
    [MeasurableSpace ιXHat] [MeasurableSingletonClass ιXHat]
    [MeasurableSpace ιY] [MeasurableSingletonClass ιY]
    {X : Ω → ιX} {XHat : Ω → ιXHat} {Y : Ω → ιY} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hXHat : AEMeasurable XHat P) (hY : AEMeasurable Y P)
    (hmarkov : IsMarkovTriple Y X XHat P) (qVar : ιXHat → ιY → ℝ)
    (hq_nn : ∀ xHat y, 0 ≤ qVar xHat y)
    (hq_sum : ∀ xHat, (∑ y : ιY, qVar xHat y) ≤ 1)
    (hsupp : ∀ xHat y, qVar xHat y = 0 → P.real {ω | XHat ω = xHat ∧ Y ω = y} = 0) :
    expectedCondKLDiv X XHat Y P ≤
      (mutualInfoRV X Y P).toReal - shannonEntropyRVReal Y P -
        expectedLogCondRV XHat Y P qVar := by
  have hdt := expectedCondKLDiv_eq_sub_mutualInfoRV hX hXHat hY hmarkov
  have hba := downstreamMutualInfo_ge_entropy_add_expectedLogCond hXHat hY qVar hq_nn hq_sum hsupp
  linarith

/-- **Headline Section IV-B1 TOSC-SR variational relaxation inequality** (Eqs. (28), (34)–(35),
`main.tex:474–515`): for `0 ≤ β` and
coupled pixel embeddings `embedX : ιX → EuclideanSpace ℝ (Fin d)` and
`embedXHat : ιXHat → EuclideanSpace ℝ (Fin d)`, combining the deterministic-encoder rate bound
`I(X; XHat) ≤ H(Z)` with the variational upper bound on `D_T(X, XHat)` bounds the TOSC-SR
objective from above by `relaxedToscSrLoss` up to the data constant `β * (I(X; Y) - H(Y))`. -/
theorem toscSrObjective_le_relaxedLoss
    {Ω ιX ιZ ιXHat ιY : Type*} [MeasurableSpace Ω]
    [Fintype ιX] [Fintype ιZ] [Fintype ιXHat] [Fintype ιY]
    [MeasurableSpace ιX] [MeasurableSingletonClass ιX]
    [MeasurableSpace ιZ] [MeasurableSingletonClass ιZ]
    [MeasurableSpace ιXHat] [MeasurableSingletonClass ιXHat]
    [MeasurableSpace ιY] [MeasurableSingletonClass ιY] {d : ℕ}
    (embedX : ιX → EuclideanSpace ℝ (Fin d))
    (embedXHat : ιXHat → EuclideanSpace ℝ (Fin d))
    (X : Ω → ιX) (Z : Ω → ιZ) (XHat : Ω → ιXHat)
    (Y : Ω → ιY) (P : Measure Ω)
    [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hXHat : AEMeasurable XHat P) (hY : AEMeasurable Y P)
    (hmarkovRate : IsMarkovTriple X Z XHat P)
    (enc : ιX → ιZ) (hdet : Z = enc ∘ X)
    (hmarkovTask : IsMarkovTriple Y X XHat P)
    (qVar : ιXHat → ιY → ℝ) (hq_nn : ∀ xHat y, 0 ≤ qVar xHat y)
    (hq_sum : ∀ xHat, (∑ y : ιY, qVar xHat y) ≤ 1)
    (hsupp : ∀ xHat y, qVar xHat y = 0 → P.real {ω | XHat ω = xHat ∧ Y ω = y} = 0)
    (lam : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    (mutualInfoRV X XHat P).toReal +
        lam * expectedPixelDistortionRV (embedX ∘ X) (embedXHat ∘ XHat) P +
        β * expectedCondKLDiv X XHat Y P ≤
      relaxedToscSrLoss embedX embedXHat X Z XHat Y P qVar lam β +
        β * ((mutualInfoRV X Y P).toReal - shannonEntropyRVReal Y P) := by
  have hrate := (rate_le_latentEntropy_of_deterministic_encoder hX hXHat hmarkovRate enc hdet).2.2.2
  have htask := taskDistortion_le_variational_upper hX hXHat hY hmarkovTask qVar hq_nn hq_sum hsupp
  have hmul : β * expectedCondKLDiv X XHat Y P ≤
      β * ((mutualInfoRV X Y P).toReal - shannonEntropyRVReal Y P -
        expectedLogCondRV XHat Y P qVar) :=
    mul_le_mul_of_nonneg_left htask hβ
  rw [relaxedToscSrLoss_def]
  linarith

/-- **Exact attainment in the Section IV-B1 TOSC-SR variational relaxation** (Eqs. (28), (34)–(35),
`main.tex:474–515`) under lossless latent recovery
`Z = inv ∘ XHat` (`XHat = dec ∘ Z`, `Z = enc ∘ X`) and exact variational posterior
`qVar xHat y = condProbRV Y XHat P y xHat`. -/
theorem toscSrObjective_eq_relaxedLoss_of_latent_recovery
    {Ω ιX ιZ ιXHat ιY : Type*} [MeasurableSpace Ω]
    [Fintype ιX] [Fintype ιZ] [Fintype ιXHat] [Fintype ιY]
    [MeasurableSpace ιX] [MeasurableSingletonClass ιX]
    [MeasurableSpace ιZ] [MeasurableSingletonClass ιZ]
    [MeasurableSpace ιXHat] [MeasurableSingletonClass ιXHat]
    [MeasurableSpace ιY] [MeasurableSingletonClass ιY] {d : ℕ}
    (embedX : ιX → EuclideanSpace ℝ (Fin d))
    (embedXHat : ιXHat → EuclideanSpace ℝ (Fin d))
    (X : Ω → ιX) (Z : Ω → ιZ) (XHat : Ω → ιXHat)
    (Y : Ω → ιY) (P : Measure Ω)
    [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (enc : ιX → ιZ) (hdetZ : Z = enc ∘ X)
    (dec : ιZ → ιXHat) (hdetXHat : XHat = dec ∘ Z)
    (inv : ιXHat → ιZ) (hinvZ : Z = inv ∘ XHat)
    (lam β : ℝ) :
    (mutualInfoRV X XHat P).toReal +
        lam * expectedPixelDistortionRV (embedX ∘ X) (embedXHat ∘ XHat) P +
        β * expectedCondKLDiv X XHat Y P =
      relaxedToscSrLoss embedX embedXHat X Z XHat Y P
        (fun xHat y ↦ condProbRV Y XHat P y xHat) lam β +
        β * ((mutualInfoRV X Y P).toReal - shannonEntropyRVReal Y P) := by
  have hZ : AEMeasurable Z P := hdetZ ▸ Measurable.of_discrete.comp_aemeasurable hX
  have hXHat : AEMeasurable XHat P := hdetXHat ▸ Measurable.of_discrete.comp_aemeasurable hZ
  have hmarkovRate1 : IsMarkovTriple X Z XHat P := by
    rw [hdetXHat]
    exact isMarkovTriple_comp_right X Z dec P
  have hmarkovRate2 : IsMarkovTriple X XHat Z P := by
    rw [hinvZ]
    exact isMarkovTriple_comp_right X XHat inv P
  have hle1 : (mutualInfoRV X XHat P).toReal ≤ (mutualInfoRV X Z P).toReal :=
    toReal_mutualInfoRV_le_of_isMarkovTriple hX hZ hXHat hmarkovRate1
  have hle2 : (mutualInfoRV X Z P).toReal ≤ (mutualInfoRV X XHat P).toReal :=
    toReal_mutualInfoRV_le_of_isMarkovTriple hX hXHat hZ hmarkovRate2
  have hmiZ : (mutualInfoRV X Z P).toReal = shannonEntropyRVReal Z P :=
    (rate_le_latentEntropy_of_deterministic_encoder hX hXHat hmarkovRate1 enc hdetZ).2.2.1
  have hrate_eq : (mutualInfoRV X XHat P).toReal = shannonEntropyRVReal Z P :=
    (le_antisymm hle1 hle2).trans hmiZ
  have hmarkovTask : IsMarkovTriple Y X XHat P := by
    have hcomp : XHat = (dec ∘ enc) ∘ X := by rw [hdetXHat, hdetZ]; rfl
    rw [hcomp]
    exact isMarkovTriple_comp_right Y X (dec ∘ enc) P
  have hdt := expectedCondKLDiv_eq_sub_mutualInfoRV hX hXHat hY hmarkovTask
  have hba := shannonEntropyRVReal_add_expectedLogCondRV_eq_mutualInfoRV hXHat hY
  rw [relaxedToscSrLoss_def, hrate_eq, hdt, ← hba]
  ring

/-- **Exact attainment in the Section IV-B1 TOSC-SR variational relaxation** (Eqs. (28), (34)–(35),
`main.tex:474–515`): when `Z = enc ∘ X`, `XHat = dec ∘ Z`
with injective `dec`, and `qVar xHat y = condProbRV Y XHat P y xHat`, the coupled relaxed TOSC-SR
objective matches the exact TOSC-SR objective up to the data constant `β * (I(X; Y) - H(Y))`. -/
theorem toscSrObjective_eq_relaxedLoss
    {Ω ιX ιZ ιXHat ιY : Type*} [MeasurableSpace Ω]
    [Fintype ιX] [Fintype ιZ] [Fintype ιXHat] [Fintype ιY]
    [MeasurableSpace ιX] [MeasurableSingletonClass ιX]
    [MeasurableSpace ιZ] [MeasurableSingletonClass ιZ]
    [MeasurableSpace ιXHat] [MeasurableSingletonClass ιXHat]
    [MeasurableSpace ιY] [MeasurableSingletonClass ιY] {d : ℕ}
    (embedX : ιX → EuclideanSpace ℝ (Fin d))
    (embedXHat : ιXHat → EuclideanSpace ℝ (Fin d))
    (X : Ω → ιX) (Z : Ω → ιZ) (XHat : Ω → ιXHat)
    (Y : Ω → ιY) (P : Measure Ω)
    [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (enc : ιX → ιZ) (hdetZ : Z = enc ∘ X)
    (dec : ιZ → ιXHat) (hdetXHat : XHat = dec ∘ Z) (hdec : Function.Injective dec)
    (lam β : ℝ) :
    (mutualInfoRV X XHat P).toReal +
        lam * expectedPixelDistortionRV (embedX ∘ X) (embedXHat ∘ XHat) P +
        β * expectedCondKLDiv X XHat Y P =
      relaxedToscSrLoss embedX embedXHat X Z XHat Y P
        (fun xHat y ↦ condProbRV Y XHat P y xHat) lam β +
        β * ((mutualInfoRV X Y P).toReal - shannonEntropyRVReal Y P) := by
  have hω₀ : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have : Nonempty ιZ := ⟨Z hω₀.some⟩
  refine toscSrObjective_eq_relaxedLoss_of_latent_recovery embedX embedXHat X Z XHat Y P hX hY
    enc hdetZ dec hdetXHat (Function.invFun dec) ?_ lam β
  ext ω
  rw [Function.comp_apply, hdetXHat, Function.comp_apply]
  exact (Function.leftInverse_invFun hdec (Z ω)).symm

end VariationalRelaxation

section MutualInfoInterpretation

/-- **Pointwise isotropic Gaussian semantic decoder negative log-likelihood** (Section IV-B2,
Eq. (39) & repaired Eq. (41), `main.tex:544–570`): on `EuclideanSpace ℝ (Fin D)` with
canonical `TauCeti.Probability.multivariateGaussianPDFReal μ ((σ ^ 2) • 1) x` and `0 < σ`,
`-\ln \mathcal{N}(\bm{x}; \bm{\mu}, \sigma^2 I_D) = \frac{D}{2}\ln(2\pi\sigma^2) +
\frac{1}{2\sigma^2} \|\bm{x} - \bm{\mu}\|^2$. -/
theorem gaussianDecoder_negLogLik_eq_pixelDistortion {D : ℕ}
    (μ x : EuclideanSpace ℝ (Fin D)) {σ : ℝ} (hσ : 0 < σ) :
    - Real.log (multivariateGaussianPDFReal μ ((σ ^ 2) • (1 : Matrix (Fin D) (Fin D) ℝ)) x) =
      (D : ℝ) / 2 * Real.log (2 * Real.pi * σ ^ 2) + pixelDistortion D x μ / (2 * σ ^ 2) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hbase : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  rw [ProbabilityTheory.multivariateGaussianPDFReal_smul_one μ hσ2 x, Fintype.card_fin,
    Real.log_mul (Real.rpow_pos_of_pos hbase _).ne' (Real.exp_pos _).ne',
    Real.log_rpow hbase, Real.log_exp, pixelDistortion_def]
  ring

/-- **Expected isotropic Gaussian semantic decoder negative log-likelihood and MSE identity**
(Section IV-B2, Eqs. (38)–(39) & repaired Eq. (41), `main.tex:532–570`):
for `X, XHatVec : Ω → EuclideanSpace ℝ (Fin D)` and `0 < σ`, expected negative
log-likelihood under `multivariateGaussianPDFReal (XHatVec ω) ((σ ^ 2) • 1) (X ω)` equals
$\frac{D}{2}\ln(2\pi\sigma^2) + \frac{1}{2\sigma^2} D_R(\bm{X}, \hat{\bm{X}})$. -/
theorem gaussianDecoder_negLogLik_eq_expectedPixelDistortion {Ω : Type*} [MeasurableSpace Ω]
    {D : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X XHatVec : Ω → EuclideanSpace ℝ (Fin D)) {σ : ℝ} (hσ : 0 < σ)
    (hint : Integrable (fun ω ↦ pixelDistortion D (X ω) (XHatVec ω)) P) :
    (∫ ω, - Real.log (multivariateGaussianPDFReal (XHatVec ω)
        ((σ ^ 2) • (1 : Matrix (Fin D) (Fin D) ℝ)) (X ω)) ∂P) =
      (D : ℝ) / 2 * Real.log (2 * Real.pi * σ ^ 2) +
        expectedPixelDistortionRV X XHatVec P / (2 * σ ^ 2) := by
  simp_rw [gaussianDecoder_negLogLik_eq_pixelDistortion _ _ hσ]
  rw [integral_add (integrable_const _) (hint.div_const (2 * σ ^ 2)), integral_const,
    probReal_univ, one_smul, integral_div, expectedPixelDistortionRV_def]

/-- **Downstream Task & Rate Data Processing Chain** (Section IV-B2 & Section V-C,
Eqs. (36), (42), lines 523–525, 579–581, and 918–932): for a `SemanticCodec c`, downstream task
mutual information satisfies $I(\hat{Y}; Y) \le I(\hat{X}; Y) \le I(X; Y)$ and encoder-decoder
rate satisfies $I(X; \hat{X}) \le I(X; Z) = H(Z)$. -/
theorem downstream_task_dpi_chain
    {Ω ιImg ιLat ιRec ιLbl : Type*} [MeasurableSpace Ω]
    [Finite ιImg] [Fintype ιLat] [Finite ιRec] [Finite ιLbl]
    [MeasurableSpace ιImg] [MeasurableSingletonClass ιImg]
    [MeasurableSpace ιLat] [MeasurableSingletonClass ιLat]
    [MeasurableSpace ιRec] [MeasurableSingletonClass ιRec]
    [MeasurableSpace ιLbl] [MeasurableSingletonClass ιLbl]
    (c : SemanticCodec ιImg ιLat ιRec ιLbl)
    {X : Ω → ιImg} {Y : Ω → ιLbl} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    (mutualInfoRV (c.predict ∘ X) Y P).toReal ≤ (mutualInfoRV (c.reconstruct ∘ X) Y P).toReal ∧
      (mutualInfoRV (c.reconstruct ∘ X) Y P).toReal ≤ (mutualInfoRV X Y P).toReal ∧
      (mutualInfoRV X (c.reconstruct ∘ X) P).toReal ≤
        (mutualInfoRV X (c.encoder ∘ X) P).toReal ∧
      (mutualInfoRV X (c.encoder ∘ X) P).toReal = shannonEntropyRVReal (c.encoder ∘ X) P := by
  obtain ⟨_⟩ := nonempty_fintype ιImg
  obtain ⟨_⟩ := nonempty_fintype ιRec
  obtain ⟨_⟩ := nonempty_fintype ιLbl
  have hXHat : AEMeasurable (c.reconstruct ∘ X) P := Measurable.of_discrete.comp_aemeasurable hX
  have hYHat : AEMeasurable (c.predict ∘ X) P := Measurable.of_discrete.comp_aemeasurable hX
  have hmarkovPred : IsMarkovTriple (c.predict ∘ X) (c.reconstruct ∘ X) Y P := by
    rw [c.predict_def, Function.comp_assoc]
    exact isMarkovTriple_comp_left c.classifier (c.reconstruct ∘ X) Y P
  have hdpi1 : (mutualInfoRV (c.predict ∘ X) Y P).toReal ≤
      (mutualInfoRV (c.reconstruct ∘ X) Y P).toReal :=
    toReal_mutualInfoRV_le_of_isMarkovTriple_right hYHat hXHat hY hmarkovPred
  have hmarkovTask : IsMarkovTriple Y X (c.reconstruct ∘ X) P :=
    isMarkovTriple_comp_right Y X c.reconstruct P
  have hdt_nn : 0 ≤ expectedCondKLDiv X (c.reconstruct ∘ X) Y P :=
    expectedCondKLDiv_nonneg hX hXHat hY hmarkovTask
  have hdt_eq : expectedCondKLDiv X (c.reconstruct ∘ X) Y P =
      (mutualInfoRV X Y P).toReal - (mutualInfoRV (c.reconstruct ∘ X) Y P).toReal :=
    expectedCondKLDiv_eq_sub_mutualInfoRV hX hXHat hY hmarkovTask
  have hdpi2 : (mutualInfoRV (c.reconstruct ∘ X) Y P).toReal ≤ (mutualInfoRV X Y P).toReal := by
    linarith
  have hmarkovRate : IsMarkovTriple X (c.encoder ∘ X) (c.reconstruct ∘ X) P := by
    rw [c.reconstruct_def, Function.comp_assoc]
    exact isMarkovTriple_comp_right X (c.encoder ∘ X) c.decoder P
  have hrate := rate_le_latentEntropy_of_deterministic_encoder hX hXHat hmarkovRate c.encoder rfl
  exact ⟨hdpi1, hdpi2, hrate.1, hrate.2.2.1⟩

/-- **MINE Random-Variable Mutual Information Lower Bound** (Section IV-B2 & Section V-C,
Eq. (43), line 592): for random variables `X : Ω → α` and `Z : Ω → β` under `P`, `mineLowerBound`
on the joint pushforward law `P.map fun ω ↦ (X ω, Z ω)` lower-bounds `(mutualInfoRV X Z P).toReal`.
-/
theorem mineLowerBound_rv_le_toReal_mutualInfo
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → α} {Z : Ω → β}
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (T : α × β → ℝ)
    (hT : Integrable T (P.map fun ω ↦ (X ω, Z ω)))
    (hexp : Integrable (fun z ↦ Real.exp (T z))
      ((P.map fun ω ↦ (X ω, Z ω)).fst.prod (P.map fun ω ↦ (X ω, Z ω)).snd))
    (hfin : mutualInfoRV X Z P ≠ ∞) :
    mineLowerBound (P.map fun ω ↦ (X ω, Z ω)) T ≤ (mutualInfoRV X Z P).toReal := by
  have : IsProbabilityMeasure (P.map fun ω ↦ (X ω, Z ω)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (hX.prodMk hZ) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  rw [mutualInfoRV_def] at hfin ⊢
  exact mineLowerBound_le_toReal_mutualInfo (P.map fun ω ↦ (X ω, Z ω)) T hT hexp hfin

/-- **MINE and CLUB Mutual Information Bounds** (Section IV-B2, Eq. (43), repaired Eq. (44),
and Algorithm 4 line 14 at `main.tex:695`): bridges the Donsker–Varadhan / MINE variational lower
bound and both the exact and variational Contrastive Log-Ratio Upper Bounds (CLUB). -/
theorem mine_and_club_bounds
    {α β ιX ιY : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype ιX] [Fintype ιY]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (T : α × β → ℝ)
    (hT : Integrable T ρ)
    (hexp : Integrable (fun z ↦ Real.exp (T z)) (ρ.fst.prod ρ.snd))
    (hfin : mutualInfo ρ ≠ ∞)
    (p : ιX × ιY → ℝ) (qExact qVar : ιX → ιY → ℝ)
    (hp₀ : ∀ z, 0 ≤ p z) (hp₁ : (∑ z, p z) = 1)
    (hsupp : ∀ x y, p (x, y) = 0 → (∑ y', p (x, y')) * (∑ x', p (x', y)) = 0)
    (hqExact : ∀ x y, qExact x y = p (x, y) / ∑ y', p (x, y'))
    (hqVar : ∀ x y, qVar x y = 0 → (∑ y', p (x, y')) * (∑ x', p (x', y)) = 0)
    (hkl : discreteKLDiv p (fun z : ιX × ιY ↦ (∑ y', p (z.1, y')) * qVar z.1 z.2) ≤
      discreteKLDiv (fun z : ιX × ιY ↦ (∑ y', p (z.1, y')) * (∑ x', p (x', z.2)))
        (fun z : ιX × ιY ↦ (∑ y', p (z.1, y')) * qVar z.1 z.2)) :
    mineLowerBound ρ T ≤ (mutualInfo ρ).toReal ∧
      mutualInfoSum p ≤ clubUpperBound p qExact ∧
      mutualInfoSum p ≤ clubUpperBound p qVar :=
  ⟨mineLowerBound_le_toReal_mutualInfo ρ T hT hexp hfin,
    mutualInfoSum_le_clubUpperBound_exact p qExact hp₀ hp₁ hsupp hqExact,
    mutualInfoSum_le_clubUpperBound_of_klDiv_le p qVar hp₀ hp₁ hqVar hkl⟩

end MutualInfoInterpretation

section NonVacuityWitness

private def lossyCodecMeasure : Measure (Bool × Bool) :=
  (4⁻¹ : ℝ≥0) • Measure.dirac (false, false) +
    (4⁻¹ : ℝ≥0) • Measure.dirac (false, true) +
    (4⁻¹ : ℝ≥0) • Measure.dirac (true, false) +
    (4⁻¹ : ℝ≥0) • Measure.dirac (true, true)

private lemma smul_dirac_pair_apply (c : ℝ≥0) (a : Bool × Bool) (S : Set (Bool × Bool))
    [Decidable (a ∈ S)] :
    ((c • Measure.dirac a) S).toReal = if a ∈ S then (c : ℝ) else 0 := by
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Set.indicator_apply, Pi.one_apply]
  split_ifs <;> simp

private lemma isProbabilityMeasure_lossyCodecMeasure :
    IsProbabilityMeasure lossyCodecMeasure := by
  refine ⟨?_⟩
  simp only [lossyCodecMeasure, FunLike.coe_add, Pi.add_apply, smul_apply, measure_univ,
    ENNReal.smul_def, smul_eq_mul, mul_one]
  rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_one]
  congr 1
  norm_num

private lemma lossyCodecMeasure_real (S : Set (Bool × Bool)) [DecidablePred (· ∈ S)] :
    lossyCodecMeasure.real S =
      (if (false, false) ∈ S then (4⁻¹ : ℝ) else 0) +
      (if (false, true) ∈ S then (4⁻¹ : ℝ) else 0) +
      (if (true, false) ∈ S then (4⁻¹ : ℝ) else 0) +
      (if (true, true) ∈ S then (4⁻¹ : ℝ) else 0) := by
  rw [Measure.real, lossyCodecMeasure]
  simp only [FunLike.coe_add, Pi.add_apply]
  rw [ENNReal.toReal_add
      (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩,
        measure_ne_top _ _⟩)
      (measure_ne_top _ _),
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    smul_dirac_pair_apply, smul_dirac_pair_apply, smul_dirac_pair_apply, smul_dirac_pair_apply]
  norm_num

/-- **Non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` and `Bool × Bool`** verifying:
1. Genuinely lossy coupled satisfaction of `toscSrObjective_le_relaxedLoss` on `Bool × Bool`
   with positive latent entropy `0 < H(Z)`, strictly positive coupled pixel distortion
   `0 < D_R(embedX ∘ X, embedXHat ∘ XHat)`, and strictly positive task KL distortion
   `0 < D_T(X, XHat)`.
2. Positive-entropy coupled exact attainment `toscSrObjective_eq_relaxedLoss` with positive
   coupled pixel distortion `0 < D_R(embedX ∘ X, embedXHat ∘ XHat)`.
3. Strictly positive base-2 Gaussian mixture rate loss `0 < gmmRateLossBase2` on
   `sampleGmmSimplex`. -/
theorem exists_variationalLoss_nonvacuity_witness :
    (∃ (P : Measure (Bool × Bool))
        (embedX : (Bool × Bool) → EuclideanSpace ℝ (Fin 2))
        (embedXHat : Bool → EuclideanSpace ℝ (Fin 2))
        (X : (Bool × Bool) → Bool × Bool) (Z XHat Y : (Bool × Bool) → Bool),
      IsProbabilityMeasure P ∧
      0 < shannonEntropyRVReal Z P ∧
      0 < expectedPixelDistortionRV (embedX ∘ X) (embedXHat ∘ XHat) P ∧
      0 < expectedCondKLDiv X XHat Y P ∧
      (mutualInfoRV X XHat P).toReal +
          expectedPixelDistortionRV (embedX ∘ X) (embedXHat ∘ XHat) P +
          expectedCondKLDiv X XHat Y P ≤
        relaxedToscSrLoss embedX embedXHat X Z XHat Y P (fun _ _ ↦ 1 / 2) 1 1 +
          ((mutualInfoRV X Y P).toReal - shannonEntropyRVReal Y P)) ∧
    (∃ (P : Measure Bool)
        (embedX embedXHat : Bool → EuclideanSpace ℝ (Fin 2))
        (X Z XHat Y : Bool → Bool),
      IsProbabilityMeasure P ∧
      0 < shannonEntropyRVReal Z P ∧
      0 < expectedPixelDistortionRV (embedX ∘ X) (embedXHat ∘ XHat) P ∧
      (mutualInfoRV X XHat P).toReal +
          expectedPixelDistortionRV (embedX ∘ X) (embedXHat ∘ XHat) P +
          expectedCondKLDiv X XHat Y P =
        relaxedToscSrLoss embedX embedXHat X Z XHat Y P
          (fun xHat y ↦ condProbRV Y XHat P y xHat) 1 1 +
          ((mutualInfoRV X Y P).toReal - shannonEntropyRVReal Y P)) ∧
    0 < gmmRateLossBase2 sampleGmmSimplex ![-1, 1] ![1, 4] ![0] := by
  refine ⟨?_, ?_, ?_⟩
  · have : IsProbabilityMeasure lossyCodecMeasure := isProbabilityMeasure_lossyCodecMeasure
    let embedX : (Bool × Bool) → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ !₂[if p.1 then 1 else 0, if p.2 then 1 else 0]
    let embedXHat : Bool → EuclideanSpace ℝ (Fin 2) :=
      fun b ↦ !₂[if b then 1 else 0, 0]
    let X : (Bool × Bool) → Bool × Bool := id
    let enc : (Bool × Bool) → Bool := Prod.fst
    let Z : (Bool × Bool) → Bool := enc ∘ X
    let XHat : (Bool × Bool) → Bool := Z
    let Y : (Bool × Bool) → Bool := Prod.snd
    have hX : AEMeasurable X lossyCodecMeasure := aemeasurable_id
    have hZ : AEMeasurable Z lossyCodecMeasure := measurable_fst.aemeasurable
    have hXHat : AEMeasurable XHat lossyCodecMeasure := hZ
    have hY : AEMeasurable Y lossyCodecMeasure := measurable_snd.aemeasurable
    have hmarkovRate : IsMarkovTriple X Z XHat lossyCodecMeasure :=
      isMarkovTriple_comp_right X Z id lossyCodecMeasure
    have hmarkovTask : IsMarkovTriple Y X XHat lossyCodecMeasure :=
      isMarkovTriple_comp_right Y X enc lossyCodecMeasure
    refine ⟨lossyCodecMeasure, embedX, embedXHat, X, Z, XHat, Y, inferInstance, ?_, ?_, ?_, ?_⟩
    · rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_bool]
      have hmap_f : (lossyCodecMeasure.map Z).real {false} = 1 / 2 := by
        dsimp only [Z, X, enc, Function.comp_id]
        rw [map_measureReal_apply measurable_fst (measurableSet_singleton false)]
        classical
        rw [lossyCodecMeasure_real]
        simp
        norm_num
      have hmap_t : (lossyCodecMeasure.map Z).real {true} = 1 / 2 := by
        dsimp only [Z, X, enc, Function.comp_id]
        rw [map_measureReal_apply measurable_fst (measurableSet_singleton true)]
        classical
        rw [lossyCodecMeasure_real]
        simp
        norm_num
      rw [hmap_f, hmap_t, Real.negMulLog, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      linarith [Real.log_pos one_lt_two]
    · rw [expectedPixelDistortionRV_def, integral_fintype Integrable.of_finite]
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, smul_eq_mul, Function.comp_apply,
        pixelDistortion_eq_sum_sq, Fin.sum_univ_two]
      have hm_ff : lossyCodecMeasure.real {(false, false)} = 1 / 4 := by
        rw [lossyCodecMeasure_real]; simp
      have hm_ft : lossyCodecMeasure.real {(false, true)} = 1 / 4 := by
        rw [lossyCodecMeasure_real]; simp
      have hm_tf : lossyCodecMeasure.real {(true, false)} = 1 / 4 := by
        rw [lossyCodecMeasure_real]; simp
      have hm_tt : lossyCodecMeasure.real {(true, true)} = 1 / 4 := by
        rw [lossyCodecMeasure_real]; simp
      rw [hm_ff, hm_ft, hm_tf, hm_tt]
      simp [embedX, embedXHat, X, XHat, Z, enc]
    · rw [expectedCondKLDiv_def]
      simp_rw [discreteKLDiv_eq_sum, condProbRV_def, Fintype.sum_prod_type, Fintype.sum_bool,
        lossyCodecMeasure_real]
      simp only [Set.mem_ofPred_eq, X, XHat, Z, enc, Y, id_eq, Bool.false_eq_true,
        Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte, Prod.mk.injEq]
      norm_num
      exact Real.log_pos one_lt_two
    · have hineq := toscSrObjective_le_relaxedLoss embedX embedXHat X Z XHat Y lossyCodecMeasure
        hX hXHat hY hmarkovRate enc rfl hmarkovTask (fun _ _ ↦ 1 / 2)
        (fun _ _ ↦ by norm_num) (fun _ ↦ by rw [Fintype.sum_bool]; norm_num)
        (fun _ _ h0 ↦ by norm_num at h0) 1 zero_le_one
      simpa using hineq
  · let pBool : PMF Bool :=
      PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal (3 / 4) else ENNReal.ofReal (1 / 4))
        (by
          simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
            show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, ENNReal.ofReal_one])
    let P : Measure Bool := pBool.toMeasure
    let embedX : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ if b then !₂[1, 1] else !₂[0, 1]
    let embedXHat : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ if b then !₂[1, 0] else !₂[0, 0]
    refine ⟨P, embedX, embedXHat, id, id, id, id, inferInstance, ?_, ?_, ?_⟩
    · rw [shannonEntropyRVReal_def, Measure.map_id, shannonEntropyReal_toMeasure,
        pmfShannonEntropyReal_def, Fintype.sum_bool]
      have ht : (pBool true).toReal = 3 / 4 := by
        simp only [pBool, PMF.ofFintype_apply, ↓reduceIte]
        exact ENNReal.toReal_ofReal (by norm_num)
      have hf : (pBool false).toReal = 1 / 4 := by
        simp only [pBool, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
        exact ENNReal.toReal_ofReal (by norm_num)
      rw [ht, hf, Real.negMulLog, Real.negMulLog]
      have h1 : Real.log (3 / 4) = Real.log 3 - Real.log 4 :=
        Real.log_div (by norm_num) (by norm_num)
      have h2 : Real.log (1 / 4) = - Real.log 4 := by
        rw [one_div, Real.log_inv]
      have h3 : Real.log (256 / 27) = 4 * Real.log 4 - 3 * Real.log 3 := by
        rw [Real.log_div (by norm_num) (by norm_num), show (256 : ℝ) = 4 ^ 4 by norm_num,
          show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow, Real.log_pow]
        ring
      have hcomb : -(3 / 4 : ℝ) * Real.log (3 / 4) + -(1 / 4 : ℝ) * Real.log (1 / 4) =
          (1 / 4 : ℝ) * Real.log (256 / 27) := by
        rw [h1, h2, h3]
        ring
      rw [hcomb]
      exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
    · have hconst : ∀ b : Bool, pixelDistortion 2 (embedX b) (embedXHat b) = 1 := fun b ↦ by
        rw [pixelDistortion_eq_sum_sq, Fin.sum_univ_two]
        cases b <;> simp [embedX, embedXHat]
      rw [expectedPixelDistortionRV_def]
      simp_rw [Function.comp_apply, id_eq, hconst]
      rw [integral_const, probReal_univ, one_smul]
      exact zero_lt_one
    · have hid := toscSrObjective_eq_relaxedLoss embedX embedXHat id id id id P
        aemeasurable_id aemeasurable_id id rfl id rfl Function.injective_id 1 1
      simpa using hid
  · have hv : ∀ i : Fin 2, 0 < sampleGmmSimplex.weights i → (![1, 4] : Fin 2 → ℝ≥0) i ≠ 0 := by
      intro i _; fin_cases i <;> simp
    rw [gmmRateLossBase2_eq_sum_neg_logb sampleGmmSimplex ![-1, 1] hv ![0], Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, neg_pos]
    obtain ⟨hpos, _⟩ := gmmBinProb_pos_and_le_one sampleGmmSimplex ![-1, 1] hv 0
    have hlt1 : gmmBinProb sampleGmmSimplex ![-1, 1] ![1, 4] 0 < 1 := by
      have hex : ∃ i : Fin 2, 0 < sampleGmmSimplex.weights i ∧ (![1, 4] : Fin 2 → ℝ≥0) i ≠ 0 :=
        ⟨0, NNReal.coe_pos.mp (by
          rw [sampleGmmSimplex_weights_zero]
          push_cast; norm_num), by simp⟩
      have hint := integrable_gaussianMixturePDFReal sampleGmmSimplex ![-1, 1] ![1, 4]
      have htail_pos : 0 < ∫ x in Set.Icc (1 : ℝ) 2,
          gaussianMixturePDFReal sampleGmmSimplex ![-1, 1] ![1, 4] x := by
        refine (setIntegral_pos_iff_support_of_nonneg_ae
          (ae_of_all _ (gaussianMixturePDFReal_nonneg _ _ _)) hint.integrableOn).2 ?_
        have hsup : Function.support (gaussianMixturePDFReal sampleGmmSimplex ![-1, 1] ![1, 4]) ∩
            Set.Icc (1 : ℝ) 2 = Set.Icc (1 : ℝ) 2 := by
          ext x; simp [(gaussianMixturePDFReal_pos hex x).ne']
        rw [hsup, Real.volume_Icc]
        norm_num
      have hdisj : Disjoint (Set.Icc (0 - 1 / 2 : ℝ) (0 + 1 / 2)) (Set.Icc (1 : ℝ) 2) := by
        rw [Set.disjoint_iff_inter_eq_empty]
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩
        linarith
      have hunion_le : (∫ x in Set.Icc (0 - 1 / 2 : ℝ) (0 + 1 / 2) ∪ Set.Icc (1 : ℝ) 2,
          gaussianMixturePDFReal sampleGmmSimplex ![-1, 1] ![1, 4] x) ≤ 1 := by
        have hle := setIntegral_le_integral
          (s := Set.Icc (0 - 1 / 2 : ℝ) (0 + 1 / 2) ∪ Set.Icc (1 : ℝ) 2)
          hint (ae_of_all _ (gaussianMixturePDFReal_nonneg _ _ _))
        exact hle.trans_eq (integral_gaussianMixturePDFReal_eq_one sampleGmmSimplex ![-1, 1] hv)
      rw [setIntegral_union hdisj measurableSet_Icc hint.integrableOn hint.integrableOn,
        ← gmmBinProb_def] at hunion_le
      linarith
    exact Real.logb_neg one_lt_two hpos hlt1

end NonVacuityWitness

end Papers.arxiv_2201_10929

end
