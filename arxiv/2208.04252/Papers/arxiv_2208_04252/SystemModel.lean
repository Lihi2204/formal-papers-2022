module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Hao Xu, Xujie Zang,
   Hongwen Yang, "Capacity Scaling Law in Massive MIMO with Antenna Selection", arXiv:2208.04252
   (v1), https://arxiv.org/abs/2208.04252. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Matrix.HadamardProduct
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.HasLaw
public import TauCeti.Analysis.Matrix.PosSemidef.Determinant
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Nakagami.Basic
public import TauCeti.Probability.Distributions.OrderStatistic.Joint

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# System Model, Receive Antenna Selection, and Sum-Rate Capacity Upper Bound

This module formalizes the multiuser massive MIMO uplink channel model under Nakagami-$m$ fast
fading, exhaustive-search receive antenna selection, and the order-statistic sum-rate capacity
upper bound and characteristic-function mean representation from Sections II and III-A of Chongjun
Ouyang, Hao Xu, Xujie Zang, and Hongwen Yang, *Capacity Scaling Law in Massive MIMO with Antenna
Selection* (`arXiv:2208.04252v1`).

## Main declarations

- `Papers.arxiv_2208_04252.largeScaleDiag`, `Papers.arxiv_2208_04252.largeScaleSqrtDiag`,
  `Papers.arxiv_2208_04252.channelMatrix`, `Papers.arxiv_2208_04252.uplinkSignal`,
  `Papers.arxiv_2208_04252.uplinkInputMeasure`, `Papers.arxiv_2208_04252.uplinkNoiseMeasure`,
  `Papers.arxiv_2208_04252.integral_mul_conj_properComplexGaussianMeasure`,
  `Papers.arxiv_2208_04252.integral_uplinkSignal_eq_zero`:
  diagonal large-scale attenuation matrices $\mathbf{D}$ and $\mathbf{D}^{1/2}$, composite uplink
  channel matrix $\mathbf{G} = \mathbf{H}\mathbf{D}^{1/2}$, received signal vector
  $\mathbf{y} = \sqrt{p_u}\mathbf{G}\mathbf{x} + \mathbf{n}$, and the circularly symmetric
  complex Gaussian input/AWGN distributions $\mathbf{x} \sim \mathcal{CN}(\mathbf{0},
  \mathbf{I}_K)$ and $\mathbf{n} \sim \mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I}_N)$ with
  their zero-mean and covariance identities.
- `Papers.arxiv_2208_04252.fadingPowerPDF`,
  `Papers.arxiv_2208_04252.fadingPowerPDF_eq_gammaPDFReal`,
  `Papers.arxiv_2208_04252.integral_fadingPowerPDF_eq_one`,
  `Papers.arxiv_2208_04252.map_sq_nakagamiMeasure_eq_gammaMeasure`:
  the small-scale fading power density
  $f_{n,k}(x) = \Gamma(m_k)^{-1} m_k^{m_k} x^{m_k - 1}\exp(-m_k x)$ for $x \ge 0$ and its
  identification with the $\mathrm{Gamma}(m_k, m_k)$ distribution of a squared unit-spread
  Nakagami-$m_k$ fading magnitude.
- `Papers.arxiv_2208_04252.snr`, `Papers.arxiv_2208_04252.fullArrayCapacity`,
  `Papers.arxiv_2208_04252.fullArrayCapacity_eq_dual`,
  `Papers.arxiv_2208_04252.fullArrayCapacity_nonneg`:
  transmit signal-to-noise ratio $\rho_u = p_u / \sigma^2$, full-array uplink sum-rate capacity
  $\mathcal{R} = \log_2\det(\mathbf{I}_N + \rho_u \mathbf{G}\mathbf{G}^{\mathsf{H}})$, Sylvester
  duality, and nonnegativity.
- `Papers.arxiv_2208_04252.candidateSubsets`, `Papers.arxiv_2208_04252.subchannelMatrix`,
  `Papers.arxiv_2208_04252.subsetCapacity`,
  `Papers.arxiv_2208_04252.optimalSelectionCapacity`,
  `Papers.arxiv_2208_04252.exists_optimal_subset`:
  the $\binom{N}{L}$ candidate receive antenna subsets, selected subchannel matrices
  $\overline{\mathbf{G}} \in \mathbb{C}^{L \times K}$, and capacity-optimal exhaustive-search
  receive antenna selection capacity $\mathcal{R}_{\mathrm{o}}^{(K)}$.
- `Papers.arxiv_2208_04252.descOrderStat`, `Papers.arxiv_2208_04252.topLSum`,
  `Papers.arxiv_2208_04252.sum_le_topLSum_of_mem_candidateSubsets`,
  `Papers.arxiv_2208_04252.exists_mem_candidateSubsets_sum_eq_topLSum`,
  `Papers.arxiv_2208_04252.topLSum_eq_sup_candidateSubsets`:
  descending order statistics $|\bar{h}_{1,k}|^2 \ge \cdots \ge |\bar{h}_{N,k}|^2$ and the
  identity equating the sum of the $L$ largest entries to the maximum over $L$-element subsets.
- `Papers.arxiv_2208_04252.userChannelGainSq`, `Papers.arxiv_2208_04252.userCapacityBound`,
  `Papers.arxiv_2208_04252.capacityUpperBound`,
  `Papers.arxiv_2208_04252.optimalSelectionCapacity_le_capacityUpperBound`,
  `Papers.arxiv_2208_04252.optimalSelectionCapacity_eq_capacityUpperBound_fin_one`,
  `Papers.arxiv_2208_04252.singleUserCapacity_le_optimalSelectionCapacity`:
  the sum-rate capacity upper bound $\mathcal{R}_{\mathrm{u}} = \sum_{k=1}^K \mathcal{R}_k \ge
  \mathcal{R}_{\mathrm{o}}^{(K)}$ (via Hadamard's determinant inequality), exact equality for
  $K = 1$, and the single-user rank-one Loewner lower bound
  $\mathcal{R}_{k_0} \le \mathcal{R}_{\mathrm{o}}^{(K)}$.
- `Papers.arxiv_2208_04252.map_descOrderStat_pi`,
  `Papers.arxiv_2208_04252.map_descOrderStat_gammaMeasure`,
  `Papers.arxiv_2208_04252.map_descOrderStat_gammaMeasure_eq_withDensity`,
  `Papers.arxiv_2208_04252.charFunRV`, `Papers.arxiv_2208_04252.userCapacityCharFun`,
  `Papers.arxiv_2208_04252.userCapacityCharFun_eq_density_integral`,
  `Papers.arxiv_2208_04252.integrable_userCapacityBound_gammaMeasure`,
  `Papers.arxiv_2208_04252.hasDerivAt_userCapacityCharFun_zero`,
  `Papers.arxiv_2208_04252.integral_capacityUpperBound_eq_sum_deriv_userCapacityCharFun`:
  joint density of descending order statistics on the strictly decreasing chamber, characteristic
  function $\Phi_k(\omega) = \mathbb{E}[\exp(\mathrm{j}\omega \mathcal{R}_k)]$, and
  differentiation under the integral sign yielding
  $\mathbb{E}[\mathcal{R}_{\mathrm{u}}] = \sum_{k=1}^K \frac{1}{\mathrm{j}}\Phi_k'(0)$.

## Source correspondence

- Section II-A, Equation (1): `largeScaleDiag`, `largeScaleSqrtDiag`,
  `largeScaleSqrtDiag_mul_self`, `channelMatrix`, `channelMatrix_apply`,
  `normSq_channelMatrix_apply`, `uplinkSignal`, `uplinkSignal_channelMatrix`,
  `uplinkNoiseMeasure`, `uplinkInputMeasure`, `isProbabilityMeasure_uplinkNoiseMeasure`,
  `integral_uplinkNoise_zero`, `isProbabilityMeasure_uplinkInputMeasure`,
  `integral_uplinkInput_zero`, `integral_mul_conj_properComplexGaussianMeasure`,
  `integral_uplinkNoise_mul_conj`, `integral_uplinkInput_mul_conj`,
  `integral_mul_conj_of_hasLaw_uplinkNoise`, `integral_mul_conj_of_hasLaw_uplinkInput`,
  `integral_uplinkSignal_eq_zero`.
- Section II-A, Equation (2): `fadingPowerPDF`,
  `fadingPowerPDF_eq_gammaPDFReal`, `ae_fadingPowerPDF_eq_gammaPDFReal`,
  `integral_fadingPowerPDF_eq_one`, `map_sq_nakagamiMeasure_eq_gammaMeasure`.
- Section II-A, Equation (3): `snr`, `posDef_one_add_smul_mul_conjTranspose`,
  `posSemidef_one_add_smul_mul_conjTranspose`, `posDef_one_add_smul_conjTranspose_mul`,
  `posSemidef_one_add_smul_conjTranspose_mul`, `one_le_re_det_one_add_smul_mul_conjTranspose`,
  `one_le_re_det_one_add_smul_conjTranspose_mul`, `det_one_add_smul_mul_conjTranspose_eq_dual`,
  `fullArrayCapacity`, `fullArrayCapacity_eq_dual`, `fullArrayCapacity_nonneg`.
- Section II-B, Equation (4): `candidateSubsets`, `mem_candidateSubsets_iff`,
  `card_candidateSubsets`, `subchannelMatrix`, `subsetCapacity`, `subsetCapacity_eq_dual`,
  `optimalSelectionCapacity`, `subsetCapacity_le_optimalSelectionCapacity`,
  `exists_optimal_subset`, `optimalSelectionCapacity_nonneg`.
- Section III-A, Equation (5): `descOrderStat`, `antitone_descOrderStat`,
  `topLSum`, `sum_le_topLSum_of_mem_candidateSubsets`,
  `exists_mem_candidateSubsets_sum_eq_topLSum`, `topLSum_eq_sup_candidateSubsets`,
  `userChannelGainSq`, `userCapacityBound`, `capacityUpperBound`,
  `optimalSelectionCapacity_le_capacityUpperBound`,
  `optimalSelectionCapacity_eq_capacityUpperBound_fin_one`,
  `singleUserCapacity_le_optimalSelectionCapacity`.
- Section III-A, Equation (6): `map_descOrderStat_pi`, `map_descOrderStat_gammaMeasure`,
  `map_descOrderStat_gammaMeasure_eq_withDensity`.
- Section III-A, Equations (7)–(8): `charFunRV`,
  `userCapacityCharFun`, `userCapacityCharFun_eq_chamber_integral`,
  `userCapacityCharFun_eq_charFunRV_pi`, `userCapacityCharFun_eq_density_integral`,
  `hasDerivAt_charFunRV_zero`, `deriv_charFunRV_zero`, `re_inv_I_mul_deriv_charFunRV_zero`,
  `integral_sum_eq_sum_re_inv_I_mul_deriv_charFunRV_zero`,
  `integrable_userCapacityBound_gammaMeasure`, `hasDerivAt_userCapacityCharFun_zero`,
  `deriv_userCapacityCharFun_zero`, `re_inv_I_mul_deriv_userCapacityCharFun_zero`,
  `integral_capacityUpperBound_eq_sum_deriv_userCapacityCharFun`.

## Formalization Notes

None in Section II or Section III-A (note the minor typographical exponent $m_k^{m_j}$ for
$m_k^{m_k}$ in display (2) and line 132, which represents the standard normalized
$\mathrm{Gamma}(m_k, m_k)$ fading power density).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Matrix
open scoped ENNReal Matrix ComplexOrder Topology

namespace Papers.arxiv_2208_04252

noncomputable section

/-! ### Section II-A: Uplink Massive MIMO Channel and Nakagami-$m$ Fading Power Law -/

/-- The $K \times K$ diagonal large-scale fading matrix
$\mathbf{D} = \mathrm{diag}(\beta_1, \dots, \beta_K) \in \mathbb{C}^{K \times K}$ modeling
geometric attenuation and shadowing across the $K$ single-antenna users. -/
def largeScaleDiag {K : ℕ} (β : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal fun k ↦ (β k : ℂ)

/-- Definitional expansion of `largeScaleDiag`. -/
theorem largeScaleDiag_def {K : ℕ} (β : Fin K → ℝ) :
    largeScaleDiag β = Matrix.diagonal fun k ↦ (β k : ℂ) := by rfl

/-- Diagonal entry of `largeScaleDiag`. -/
@[simp, grind =] theorem largeScaleDiag_apply_self {K : ℕ} (β : Fin K → ℝ) (k : Fin K) :
    largeScaleDiag β k k = (β k : ℂ) := Matrix.diagonal_apply_eq _ k

/-- Off-diagonal entries of `largeScaleDiag` vanish. -/
theorem largeScaleDiag_apply_of_ne {K : ℕ} (β : Fin K → ℝ) {j k : Fin K} (h : j ≠ k) :
    largeScaleDiag β j k = 0 := Matrix.diagonal_apply_ne _ h

/-- The $K \times K$ diagonal square-root large-scale fading matrix
$\mathbf{D}^{1/2} = \mathrm{diag}(\sqrt{\beta_1}, \dots, \sqrt{\beta_K}) \in
\mathbb{C}^{K \times K}$. -/
def largeScaleSqrtDiag {K : ℕ} (β : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal fun k ↦ (Real.sqrt (β k) : ℂ)

/-- Definitional expansion of `largeScaleSqrtDiag`. -/
theorem largeScaleSqrtDiag_def {K : ℕ} (β : Fin K → ℝ) :
    largeScaleSqrtDiag β = Matrix.diagonal fun k ↦ (Real.sqrt (β k) : ℂ) := by rfl

/-- Diagonal entry of `largeScaleSqrtDiag`. -/
@[simp, grind =] theorem largeScaleSqrtDiag_apply_self {K : ℕ} (β : Fin K → ℝ) (k : Fin K) :
    largeScaleSqrtDiag β k k = (Real.sqrt (β k) : ℂ) := Matrix.diagonal_apply_eq _ k

/-- Off-diagonal entries of `largeScaleSqrtDiag` vanish. -/
theorem largeScaleSqrtDiag_apply_of_ne {K : ℕ} (β : Fin K → ℝ) {j k : Fin K} (h : j ≠ k) :
    largeScaleSqrtDiag β j k = 0 := Matrix.diagonal_apply_ne _ h

/-- `largeScaleSqrtDiag` is Hermitian since its diagonal entries are real. -/
@[simp] theorem largeScaleSqrtDiag_conjTranspose {K : ℕ} (β : Fin K → ℝ) :
    (largeScaleSqrtDiag β)ᴴ = largeScaleSqrtDiag β := by
  ext j k
  by_cases h : j = k
  · subst h; simp [largeScaleSqrtDiag]
  · rw [conjTranspose_apply, largeScaleSqrtDiag_apply_of_ne β (Ne.symm h),
      largeScaleSqrtDiag_apply_of_ne β h, star_zero]

/-- For nonnegative large-scale fading coefficients $\beta_k \ge 0$,
$\mathbf{D}^{1/2} \mathbf{D}^{1/2} = \mathbf{D}$. -/
@[simp] theorem largeScaleSqrtDiag_mul_self {K : ℕ} {β : Fin K → ℝ} (hβ : ∀ k, 0 ≤ β k) :
    largeScaleSqrtDiag β * largeScaleSqrtDiag β = largeScaleDiag β := by
  rw [largeScaleSqrtDiag, Matrix.diagonal_mul_diagonal, largeScaleDiag]
  congr 1; ext k
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hβ k)]

/-- The composite $N \times K$ uplink channel matrix $\mathbf{G} = \mathbf{H}\mathbf{D}^{1/2}$
combining the $N \times K$ small-scale fast-fading matrix $\mathbf{H}$ and the diagonal
large-scale fading factor $\mathbf{D}^{1/2}$. -/
def channelMatrix {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℂ) (β : Fin K → ℝ) :
    Matrix (Fin N) (Fin K) ℂ :=
  H * largeScaleSqrtDiag β

/-- Definitional expansion of `channelMatrix`. -/
theorem channelMatrix_def {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℂ) (β : Fin K → ℝ) :
    channelMatrix H β = H * largeScaleSqrtDiag β := by rfl

/-- Entrywise formula $g_{n,k} = h_{n,k}\sqrt{\beta_k}$ for the composite channel matrix
$\mathbf{G} = \mathbf{H}\mathbf{D}^{1/2}$. -/
@[simp, grind =] theorem channelMatrix_apply {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℂ)
    (β : Fin K → ℝ) (n : Fin N) (k : Fin K) :
    channelMatrix H β n k = H n k * (Real.sqrt (β k) : ℂ) := by
  simp [channelMatrix, largeScaleSqrtDiag, Matrix.mul_diagonal]

/-- For $\beta_k \ge 0$, the squared magnitude of the $(n, k)$ entry of $\mathbf{G}$ satisfies
$|g_{n,k}|^2 = \beta_k |h_{n,k}|^2$. -/
theorem normSq_channelMatrix_apply {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℂ) (β : Fin K → ℝ)
    (n : Fin N) {k : Fin K} (hβ : 0 ≤ β k) :
    Complex.normSq (channelMatrix H β n k) = β k * Complex.normSq (H n k) := by
  rw [channelMatrix_apply, map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hβ, mul_comm]

/-- The $N \times 1$ received uplink baseband signal vector
$\mathbf{y} = \sqrt{p_u}\mathbf{G}\mathbf{x} + \mathbf{n}$ at the base station, where $p_u$ is the
per-user average transmit power, $\mathbf{x} \in \mathbb{C}^K$ is the transmitted symbol vector,
and $\mathbf{n} \in \mathbb{C}^N$ is the additive noise vector. -/
def uplinkSignal {N K : ℕ} (p_u : ℝ) (G : Matrix (Fin N) (Fin K) ℂ)
    (x : Fin K → ℂ) (w : Fin N → ℂ) : Fin N → ℂ :=
  (Real.sqrt p_u : ℂ) • G.mulVec x + w

/-- Definitional expansion of `uplinkSignal`. -/
theorem uplinkSignal_def {N K : ℕ} (p_u : ℝ) (G : Matrix (Fin N) (Fin K) ℂ)
    (x : Fin K → ℂ) (w : Fin N → ℂ) :
    uplinkSignal p_u G x w = (Real.sqrt p_u : ℂ) • G.mulVec x + w := by rfl

/-- Coordinatewise evaluation of `uplinkSignal`. -/
@[simp, grind =] theorem uplinkSignal_apply {N K : ℕ} (p_u : ℝ) (G : Matrix (Fin N) (Fin K) ℂ)
    (x : Fin K → ℂ) (w : Fin N → ℂ) (n : Fin N) :
    uplinkSignal p_u G x w n = (Real.sqrt p_u : ℂ) * G.mulVec x n + w n := by rfl

/-- Factorized uplink signal model
$\mathbf{y} = \sqrt{p_u}\mathbf{G}\mathbf{x} + \mathbf{n} =
\sqrt{p_u}(\mathbf{H}\mathbf{D}^{1/2})\mathbf{x} + \mathbf{n}$ for
$\mathbf{G} = \mathbf{H}\mathbf{D}^{1/2}$. -/
theorem uplinkSignal_channelMatrix {N K : ℕ} (p_u : ℝ) (H : Matrix (Fin N) (Fin K) ℂ)
    (β : Fin K → ℝ) (x : Fin K → ℂ) (w : Fin N → ℂ) :
    uplinkSignal p_u (channelMatrix H β) x w =
      (Real.sqrt p_u : ℂ) • (H * largeScaleSqrtDiag β).mulVec x + w := by rfl

/-- The circularly symmetric complex additive white Gaussian noise (AWGN) distribution
$\mathbf{n} \sim \mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I}_N)$ on $\mathbb{C}^N$. -/
def uplinkNoiseMeasure (N : ℕ) (σ_sq : ℝ) : MeasureTheory.Measure (Fin N → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
    ((σ_sq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))

/-- Definitional expansion of `uplinkNoiseMeasure`. -/
theorem uplinkNoiseMeasure_def (N : ℕ) (σ_sq : ℝ) :
    uplinkNoiseMeasure N σ_sq =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
        ((σ_sq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by rfl

/-- The standard circularly symmetric complex Gaussian transmitted symbol distribution
$\mathbf{x} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_K)$ with covariance
$\mathbf{R}_x = \mathbf{I}_K$. -/
def uplinkInputMeasure (K : ℕ) : MeasureTheory.Measure (Fin K → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K → ℂ)
    (1 : Matrix (Fin K) (Fin K) ℂ)

/-- Definitional expansion of `uplinkInputMeasure`. -/
theorem uplinkInputMeasure_def (K : ℕ) :
    uplinkInputMeasure K =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K → ℂ)
        (1 : Matrix (Fin K) (Fin K) ℂ) := by rfl

/-- Probability-measure instance for `uplinkNoiseMeasure N σ_sq`. -/
instance isProbabilityMeasure_uplinkNoiseMeasure (N : ℕ) (σ_sq : ℝ) :
    MeasureTheory.IsProbabilityMeasure (uplinkNoiseMeasure N σ_sq) := by
  rw [uplinkNoiseMeasure_def]; infer_instance

/-- The AWGN vector $\mathbf{n} \sim \mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I}_N)$ has zero
mean: $\mathbb{E}[\mathbf{n}] = \mathbf{0}$. -/
theorem integral_uplinkNoise_zero (N : ℕ) (σ_sq : ℝ) :
    ∫ w, w ∂uplinkNoiseMeasure N σ_sq = 0 := by
  rw [uplinkNoiseMeasure_def, TauCeti.Probability.integral_id_properComplexGaussianMeasure]

/-- Probability-measure instance for `uplinkInputMeasure K`. -/
instance isProbabilityMeasure_uplinkInputMeasure (K : ℕ) :
    MeasureTheory.IsProbabilityMeasure (uplinkInputMeasure K) := by
  rw [uplinkInputMeasure_def]; infer_instance

/-- The transmitted symbol vector $\mathbf{x} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_K)$ has
zero mean: $\mathbb{E}[\mathbf{x}] = \mathbf{0}$. -/
theorem integral_uplinkInput_zero (K : ℕ) :
    ∫ x, x ∂uplinkInputMeasure K = 0 := by
  rw [uplinkInputMeasure_def, TauCeti.Probability.integral_id_properComplexGaussianMeasure]

private lemma memLp_eval_multivariateGaussian_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (c : ι) :
    MemLp (fun x : EuclideanSpace ℝ ι ↦ x.ofLp c) 2
      (ProbabilityTheory.multivariateGaussian 0 S) :=
  (ProbabilityTheory.memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
    (ProbabilityTheory.measurePreserving_eval_multivariateGaussian hS)

private lemma integrable_id_properComplexGaussianMeasure_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] (C : Matrix ι ι ℂ) :
    Integrable (id : (ι → ℂ) → (ι → ℂ))
      (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) C) := by
  by_cases hC : C.PosSemidef
  · let e := TauCeti.complexToRealEuclidean ι
    let S := TauCeti.Probability.complexGaussianRealCovariance C
    have hS : S.PosSemidef :=
      (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff C).mpr hC
    have hint_real : Integrable (id : EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι))
        (ProbabilityTheory.multivariateGaussian 0 S) := by
      rw [show (id : EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι)) =
          fun x ↦ ∑ c : ι ⊕ ι, x.ofLp c • EuclideanSpace.single c (1 : ℝ) from
        funext fun x ↦ PiLp.ext fun k ↦ by
          cases k <;> simp [EuclideanSpace.single, Pi.single_apply]]
      exact MeasureTheory.integrable_finsetSum Finset.univ fun c _ ↦
        ((memLp_eval_multivariateGaussian_zero hS c).integrable one_le_two).smul_const _
    rw [TauCeti.Probability.properComplexGaussianMeasure_def, map_zero,
      integrable_map_measure aestronglyMeasurable_id e.symm.continuous.measurable.aemeasurable]
    exact e.symm.toContinuousLinearMap.integrable_comp hint_real
  · rw [TauCeti.Probability.properComplexGaussianMeasure_of_not_posSemidef 0 hC]
    exact integrable_dirac (by simp)

/-- **Proper complex Gaussian covariance identity**: for any Hermitian positive semidefinite
covariance matrix $C \in \mathbb{C}^{\iota \times \iota}$, a centered proper complex Gaussian
vector $\mathbf{z} \sim \mathcal{CN}(\mathbf{0}, C)$ satisfies
$\mathbb{E}[z_i \overline{z_j}] = C_{i,j}$. -/
theorem integral_mul_conj_properComplexGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i j : ι) :
    ∫ z : ι → ℂ, z i * star (z j)
      ∂TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) C = C i j := by
  let e := TauCeti.complexToRealEuclidean ι
  let S := TauCeti.Probability.complexGaussianRealCovariance C
  have hS : S.PosSemidef :=
    (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff C).mpr hC
  have hmem := memLp_eval_multivariateGaussian_zero hS
  have hint : ∀ a b : ι ⊕ ι, Integrable (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ x.ofLp a * x.ofLp b)
      (ProbabilityTheory.multivariateGaussian 0 S) := fun a b ↦ (hmem a).integrable_mul (hmem b)
  have hcov : ∀ a b : ι ⊕ ι, ∫ x : EuclideanSpace ℝ (ι ⊕ ι), x.ofLp a * x.ofLp b
      ∂ProbabilityTheory.multivariateGaussian 0 S = S a b := fun a b ↦ by
    have h1 : cov[fun x ↦ x.ofLp a, fun x ↦ x.ofLp b;
        ProbabilityTheory.multivariateGaussian 0 S] = S a b := by
      rw [← TauCeti.covMatrix_apply, TauCeti.Probability.covMatrix_multivariateGaussian 0 hS]
    rw [ProbabilityTheory.covariance_eq_sub (hmem a) (hmem b),
      TauCeti.Probability.integral_eval_multivariateGaussian 0 S a,
      TauCeti.Probability.integral_eval_multivariateGaussian 0 S b] at h1
    simpa using h1
  rw [TauCeti.Probability.properComplexGaussianMeasure_def,
    MeasureTheory.integral_map e.symm.continuous.measurable.aemeasurable
      (by fun_prop : Continuous fun z : ι → ℂ ↦ z i * star (z j)).aestronglyMeasurable, map_zero]
  let f1 : EuclideanSpace ℝ (ι ⊕ ι) → ℂ := fun x ↦
    ((x.ofLp (Sum.inl i) * x.ofLp (Sum.inl j) +
      x.ofLp (Sum.inr i) * x.ofLp (Sum.inr j) : ℝ) : ℂ)
  let f2 : EuclideanSpace ℝ (ι ⊕ ι) → ℂ := fun x ↦
    ((x.ofLp (Sum.inr i) * x.ofLp (Sum.inl j) -
      x.ofLp (Sum.inl i) * x.ofLp (Sum.inr j) : ℝ) : ℂ) * Complex.I
  have hexp : (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ e.symm x i * star (e.symm x j)) =
      fun x ↦ f1 x + f2 x := funext fun x ↦ by
    simp only [f1, f2, e, TauCeti.complexToRealEuclidean_symm_apply, Complex.star_def, map_add,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring_nf; simp [Complex.I_sq]
  have hi1 : Integrable f1 (ProbabilityTheory.multivariateGaussian 0 S) :=
    ((hint _ _).add (hint _ _)).ofReal
  have hi2 : Integrable f2 (ProbabilityTheory.multivariateGaussian 0 S) :=
    (((hint _ _).sub (hint _ _)).ofReal).mul_const Complex.I
  change ∫ x : EuclideanSpace ℝ (ι ⊕ ι), e.symm x i * star (e.symm x j)
    ∂ProbabilityTheory.multivariateGaussian 0 S = C i j
  rw [hexp, MeasureTheory.integral_add hi1 hi2]
  dsimp only [f1, f2]
  rw [MeasureTheory.integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
    MeasureTheory.integral_add (hint _ _) (hint _ _),
    MeasureTheory.integral_sub (hint _ _) (hint _ _), hcov, hcov, hcov, hcov]
  simp only [S, TauCeti.Probability.complexGaussianRealCovariance_inl_inl,
    TauCeti.Probability.complexGaussianRealCovariance_inr_inr,
    TauCeti.Probability.complexGaussianRealCovariance_inr_inl,
    TauCeti.Probability.complexGaussianRealCovariance_inl_inr]
  (apply Complex.ext <;> simp); ring

/-- Covariance matrix entry $\mathbb{E}[n_i \overline{n_j}] = \sigma^2 \delta_{i,j}$ of the
AWGN vector $\mathbf{n} \sim \mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I}_N)$. -/
theorem integral_uplinkNoise_mul_conj {N : ℕ} {σ_sq : ℝ} (hσ : 0 ≤ σ_sq) (i j : Fin N) :
    ∫ w, w i * star (w j) ∂uplinkNoiseMeasure N σ_sq =
      ((σ_sq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) i j := by
  rw [uplinkNoiseMeasure_def]
  exact integral_mul_conj_properComplexGaussianMeasure
    (Matrix.PosDef.one.posSemidef.smul (RCLike.ofReal_nonneg.mpr hσ)) i j

/-- Input covariance matrix entry $\mathbb{E}[x_i \overline{x_j}] = (\mathbf{I}_K)_{i,j}$ of
the transmitted symbol vector $\mathbf{x} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_K)$. -/
theorem integral_uplinkInput_mul_conj {K : ℕ} (i j : Fin K) :
    ∫ x, x i * star (x j) ∂uplinkInputMeasure K = (1 : Matrix (Fin K) (Fin K) ℂ) i j := by
  rw [uplinkInputMeasure_def]
  exact integral_mul_conj_properComplexGaussianMeasure Matrix.PosDef.one.posSemidef i j

/-- For any random vector $\mathbf{n} : \Omega \to \mathbb{C}^N$ distributed according to
`uplinkNoiseMeasure N σ_sq` with $\sigma^2 \ge 0$,
$\mathbb{E}[n_i \overline{n_j}] = (\sigma^2 \mathbf{I}_N)_{i,j}$. -/
theorem integral_mul_conj_of_hasLaw_uplinkNoise {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {N : ℕ} {σ_sq : ℝ} (hσ : 0 ≤ σ_sq)
    {w : Ω → Fin N → ℂ} (hw : ProbabilityTheory.HasLaw w (uplinkNoiseMeasure N σ_sq) P)
    (i j : Fin N) :
    ∫ ω, w ω i * star (w ω j) ∂P = ((σ_sq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) i j := by
  simpa only [Function.comp_def] using (hw.integral_comp
    (by fun_prop : Continuous fun z : Fin N → ℂ ↦ z i * star (z j)).aestronglyMeasurable).trans
    (integral_uplinkNoise_mul_conj hσ i j)

/-- For any random vector $\mathbf{x} : \Omega \to \mathbb{C}^K$ distributed according to
`uplinkInputMeasure K`, $\mathbb{E}[x_i \overline{x_j}] = (\mathbf{I}_K)_{i,j}$. -/
theorem integral_mul_conj_of_hasLaw_uplinkInput {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {K : ℕ} {x : Ω → Fin K → ℂ}
    (hx : ProbabilityTheory.HasLaw x (uplinkInputMeasure K) P) (i j : Fin K) :
    ∫ ω, x ω i * star (x ω j) ∂P = (1 : Matrix (Fin K) (Fin K) ℂ) i j := by
  simpa only [Function.comp_def] using (hx.integral_comp
    (by fun_prop : Continuous fun z : Fin K → ℂ ↦ z i * star (z j)).aestronglyMeasurable).trans
    (integral_uplinkInput_mul_conj i j)

/-- For transmitted symbol vector $\mathbf{x} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_K)$ and
additive noise vector $\mathbf{n} \sim \mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I}_N)$, the
received uplink signal $\mathbf{y} = \sqrt{p_u}\mathbf{G}\mathbf{x} + \mathbf{n}$ has zero mean
$\mathbb{E}[\mathbf{y}] = \mathbf{0}$. -/
theorem integral_uplinkSignal_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {N K : ℕ} (p_u σ_sq : ℝ) (G : Matrix (Fin N) (Fin K) ℂ)
    {x : Ω → Fin K → ℂ} {w : Ω → Fin N → ℂ}
    (hx : ProbabilityTheory.HasLaw x (uplinkInputMeasure K) P)
    (hw : ProbabilityTheory.HasLaw w (uplinkNoiseMeasure N σ_sq) P) :
    ∫ ω, uplinkSignal p_u G (x ω) (w ω) ∂P = 0 := by
  let L : (Fin K → ℂ) →L[ℝ] (Fin N → ℂ) :=
    (((Real.sqrt p_u : ℂ) • G).mulVecLin.restrictScalars ℝ).toContinuousLinearMap
  have hx_int : Integrable x P :=
    (uplinkInputMeasure_def K ▸ hx).integrable (integrable_id_properComplexGaussianMeasure_zero _)
  have hw_int : Integrable w P :=
    (uplinkNoiseMeasure_def N σ_sq ▸ hw).integrable
      (integrable_id_properComplexGaussianMeasure_zero _)
  rw [show (fun ω ↦ uplinkSignal p_u G (x ω) (w ω)) = fun ω ↦ L (x ω) + w ω from
      funext fun ω ↦ by simp [L, uplinkSignal],
    MeasureTheory.integral_add (L.integrable_comp hx_int) hw_int, L.integral_comp_comm hx_int,
    hx.integral_eq, hw.integral_eq, integral_uplinkInput_zero, integral_uplinkNoise_zero,
    map_zero, zero_add]

/-- The small-scale fading power probability density function
$f(x) = \frac{1}{\Gamma(m)} m^m x^{m - 1}\exp(-m x)$ on $[0, \infty)$ (and $0$ for $x < 0$) for
the squared magnitude $|h_{n,k}|^2$ of a unit-spread Nakagami-$m$ fading coefficient. -/
def fadingPowerPDF (m x : ℝ) : ℝ :=
  if 0 ≤ x then (Real.Gamma m)⁻¹ * m ^ m * x ^ (m - 1) * Real.exp (-(m * x)) else 0

/-- Definitional expansion of `fadingPowerPDF`. -/
theorem fadingPowerPDF_def (m x : ℝ) :
    fadingPowerPDF m x =
      if 0 ≤ x then (Real.Gamma m)⁻¹ * m ^ m * x ^ (m - 1) * Real.exp (-(m * x)) else 0 := by rfl

/-- Evaluation of `fadingPowerPDF` on $[0, \infty)$. -/
@[simp] theorem fadingPowerPDF_of_nonneg (m : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    fadingPowerPDF m x = (Real.Gamma m)⁻¹ * m ^ m * x ^ (m - 1) * Real.exp (-(m * x)) := by
  simp [fadingPowerPDF, hx]

/-- `fadingPowerPDF` vanishes on $(-\infty, 0)$. -/
@[simp] theorem fadingPowerPDF_of_neg (m : ℝ) {x : ℝ} (hx : x < 0) :
    fadingPowerPDF m x = 0 := by simp [fadingPowerPDF, not_le.mpr hx]

/-- `fadingPowerPDF m` coincides pointwise with the $\mathrm{Gamma}(m, m)$ density
`ProbabilityTheory.gammaPDFReal m m`. -/
theorem fadingPowerPDF_eq_gammaPDFReal (m x : ℝ) :
    fadingPowerPDF m x = ProbabilityTheory.gammaPDFReal m m x := by
  simp only [fadingPowerPDF, ProbabilityTheory.gammaPDFReal, inv_mul_eq_div]

/-- `fadingPowerPDF m` agrees almost everywhere with `ProbabilityTheory.gammaPDFReal m m`. -/
theorem ae_fadingPowerPDF_eq_gammaPDFReal (m : ℝ) :
    fadingPowerPDF m =ᵐ[MeasureTheory.volume] ProbabilityTheory.gammaPDFReal m m :=
  Filter.Eventually.of_forall (fadingPowerPDF_eq_gammaPDFReal m)

/-- For $m > 0$, `fadingPowerPDF m` is nonnegative everywhere on $\mathbb{R}$. -/
theorem fadingPowerPDF_nonneg {m : ℝ} (hm : 0 < m) (x : ℝ) : 0 ≤ fadingPowerPDF m x := by
  rw [fadingPowerPDF_eq_gammaPDFReal]; exact ProbabilityTheory.gammaPDFReal_nonneg hm hm x

/-- For $m > 0$, `fadingPowerPDF m` is a normalized probability density on $\mathbb{R}$:
$\int_{-\infty}^{\infty} f(x)\,\mathrm{d}x = 1$. -/
theorem integral_fadingPowerPDF_eq_one {m : ℝ} (hm : 0 < m) :
    ∫ x, fadingPowerPDF m x = 1 := by
  simp_rw [fadingPowerPDF_eq_gammaPDFReal]
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (ProbabilityTheory.gammaPDFReal_nonneg hm hm))
    (ProbabilityTheory.measurable_gammaPDFReal m m).aestronglyMeasurable]
  change ENNReal.toReal (∫⁻ x, ProbabilityTheory.gammaPDF m m x) = 1
  rw [ProbabilityTheory.lintegral_gammaPDF_eq_one hm hm, ENNReal.toReal_one]

/-- Squaring a Nakagami-$m$ random variable with unit spread ($\Omega = 1$) produces the
$\mathrm{Gamma}(m, m)$ distribution with density `fadingPowerPDF m`. -/
theorem map_sq_nakagamiMeasure_eq_gammaMeasure {m : ℝ} (hm : 0 < m) :
    (TauCeti.Probability.nakagamiMeasure m 1).map (fun x : ℝ ↦ x ^ 2) =
      ProbabilityTheory.gammaMeasure m m := by
  simpa only [div_one] using TauCeti.Probability.nakagamiMeasure_map_sq hm zero_lt_one

/-- The normalized per-user transmit signal-to-noise ratio $\rho_u = p_u / \sigma^2$. -/
def snr (p_u σ_sq : ℝ) : ℝ := p_u / σ_sq

/-- Definitional expansion of `snr`. -/
theorem snr_def (p_u σ_sq : ℝ) : snr p_u σ_sq = p_u / σ_sq := by rfl

/-- For $\rho_u \ge 0$ and any finite complex matrix $A \in \mathbb{C}^{m \times n}$,
$\mathbf{I}_m + \rho_u A A^{\mathsf{H}}$ is positive definite. -/
theorem posDef_one_add_smul_mul_conjTranspose {m n : Type*} [Finite m] [DecidableEq m]
    [Fintype n] {ρ_u : ℝ} (hρ : 0 ≤ ρ_u) (A : Matrix m n ℂ) :
    (1 + (ρ_u : ℂ) • (A * Aᴴ)).PosDef :=
  Matrix.PosDef.one.add_posSemidef
    ((Matrix.posSemidef_self_mul_conjTranspose A).smul (RCLike.ofReal_nonneg.mpr hρ))

/-- For $\rho_u \ge 0$ and any finite complex matrix $A \in \mathbb{C}^{m \times n}$,
$\mathbf{I}_m + \rho_u A A^{\mathsf{H}}$ is positive semidefinite. -/
theorem posSemidef_one_add_smul_mul_conjTranspose {m n : Type*} [Finite m] [DecidableEq m]
    [Fintype n] {ρ_u : ℝ} (hρ : 0 ≤ ρ_u) (A : Matrix m n ℂ) :
    (1 + (ρ_u : ℂ) • (A * Aᴴ)).PosSemidef :=
  (posDef_one_add_smul_mul_conjTranspose hρ A).posSemidef

/-- For $\rho_u \ge 0$ and any finite complex matrix $A \in \mathbb{C}^{m \times n}$,
$\mathbf{I}_n + \rho_u A^{\mathsf{H}} A$ is positive definite. -/
theorem posDef_one_add_smul_conjTranspose_mul {m n : Type*} [Fintype m] [Finite n]
    [DecidableEq n] {ρ_u : ℝ} (hρ : 0 ≤ ρ_u) (A : Matrix m n ℂ) :
    (1 + (ρ_u : ℂ) • (Aᴴ * A)).PosDef :=
  Matrix.PosDef.one.add_posSemidef
    ((Matrix.posSemidef_conjTranspose_mul_self A).smul (RCLike.ofReal_nonneg.mpr hρ))

/-- For $\rho_u \ge 0$ and any finite complex matrix $A \in \mathbb{C}^{m \times n}$,
$\mathbf{I}_n + \rho_u A^{\mathsf{H}} A$ is positive semidefinite. -/
theorem posSemidef_one_add_smul_conjTranspose_mul {m n : Type*} [Fintype m] [Finite n]
    [DecidableEq n] {ρ_u : ℝ} (hρ : 0 ≤ ρ_u) (A : Matrix m n ℂ) :
    (1 + (ρ_u : ℂ) • (Aᴴ * A)).PosSemidef :=
  (posDef_one_add_smul_conjTranspose_mul hρ A).posSemidef

/-- For $\rho_u \ge 0$, the determinant of $\mathbf{I}_m + \rho_u A A^{\mathsf{H}}$ is real and at
least $1$. -/
theorem one_le_re_det_one_add_smul_mul_conjTranspose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {ρ_u : ℝ} (hρ : 0 ≤ ρ_u) (A : Matrix m n ℂ) :
    1 ≤ (1 + (ρ_u : ℂ) • (A * Aᴴ)).det.re := by
  have hB : ((ρ_u : ℂ) • (A * Aᴴ)).PosSemidef :=
    (Matrix.posSemidef_self_mul_conjTranspose A).smul (RCLike.ofReal_nonneg.mpr hρ)
  simpa using (Complex.le_def.mp hB.one_le_det_one_add).1

/-- For $\rho_u \ge 0$, the determinant of $\mathbf{I}_n + \rho_u A^{\mathsf{H}} A$ is real and at
least $1$. -/
theorem one_le_re_det_one_add_smul_conjTranspose_mul {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {ρ_u : ℝ} (hρ : 0 ≤ ρ_u) (A : Matrix m n ℂ) :
    1 ≤ (1 + (ρ_u : ℂ) • (Aᴴ * A)).det.re := by
  have hB : ((ρ_u : ℂ) • (Aᴴ * A)).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self A).smul (RCLike.ofReal_nonneg.mpr hρ)
  simpa using (Complex.le_def.mp hB.one_le_det_one_add).1

/-- Sylvester's determinant identity (Weinstein–Aronszajn identity) for scaled Gram matrices:
$\det(\mathbf{I}_m + \rho_u A A^{\mathsf{H}}) = \det(\mathbf{I}_n + \rho_u A^{\mathsf{H}} A)$. -/
theorem det_one_add_smul_mul_conjTranspose_eq_dual {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ_u : ℝ) (A : Matrix m n ℂ) :
    (1 + (ρ_u : ℂ) • (A * Aᴴ)).det = (1 + (ρ_u : ℂ) • (Aᴴ * A)).det := by
  rw [← Matrix.smul_mul, Matrix.det_one_add_mul_comm, Matrix.mul_smul]

/-- The full-array uplink sum-rate capacity
$\mathcal{R} = \log_2\det(\mathbf{I}_N + \rho_u \mathbf{G}\mathbf{G}^{\mathsf{H}})$ when all $N$
base station receive antennas are active. -/
def fullArrayCapacity {N K : ℕ} (ρ_u : ℝ) (G : Matrix (Fin N) (Fin K) ℂ) : ℝ :=
  Real.logb 2 ((1 + (ρ_u : ℂ) • (G * Gᴴ)).det.re)

/-- Definitional expansion of `fullArrayCapacity`. -/
theorem fullArrayCapacity_def {N K : ℕ} (ρ_u : ℝ) (G : Matrix (Fin N) (Fin K) ℂ) :
    fullArrayCapacity ρ_u G = Real.logb 2 ((1 + (ρ_u : ℂ) • (G * Gᴴ)).det.re) := by rfl

/-- Dual $K \times K$ Gram determinant representation of the full-array uplink capacity:
$\mathcal{R} = \log_2\det(\mathbf{I}_K + \rho_u \mathbf{G}^{\mathsf{H}}\mathbf{G})$. -/
theorem fullArrayCapacity_eq_dual {N K : ℕ} (ρ_u : ℝ) (G : Matrix (Fin N) (Fin K) ℂ) :
    fullArrayCapacity ρ_u G = Real.logb 2 ((1 + (ρ_u : ℂ) • (Gᴴ * G)).det.re) := by
  rw [fullArrayCapacity, det_one_add_smul_mul_conjTranspose_eq_dual]

/-- For $\rho_u \ge 0$, the full-array uplink sum-rate capacity is nonnegative. -/
theorem fullArrayCapacity_nonneg {N K : ℕ} {ρ_u : ℝ} (hρ : 0 ≤ ρ_u)
    (G : Matrix (Fin N) (Fin K) ℂ) :
    0 ≤ fullArrayCapacity ρ_u G :=
  Real.logb_nonneg one_lt_two (one_le_re_det_one_add_smul_mul_conjTranspose hρ G)

/-! ### Section II-B: Receive Antenna Selection -/

/-- The family $\mathcal{S} = \binom{[N]}{L}$ of all $L$-element receive antenna subsets of the
$N$-element base station array. -/
def candidateSubsets (N L : ℕ) : Finset (Finset (Fin N)) :=
  (Finset.univ : Finset (Fin N)).powersetCard L

/-- Definitional expansion of `candidateSubsets`. -/
theorem candidateSubsets_def (N L : ℕ) :
    candidateSubsets N L = (Finset.univ : Finset (Fin N)).powersetCard L := by rfl

/-- A subset $S \subseteq \mathrm{Fin}\,N$ belongs to `candidateSubsets N L` if and only if
$|S| = L$. -/
@[simp, grind =]
theorem mem_candidateSubsets_iff {N L : ℕ} {S : Finset (Fin N)} :
    S ∈ candidateSubsets N L ↔ S.card = L := by
  simp [candidateSubsets]

/-- The number of candidate $L$-antenna subsets of an $N$-antenna array is $\binom{N}{L}$. -/
@[simp]
theorem card_candidateSubsets (N L : ℕ) :
    (candidateSubsets N L).card = N.choose L := by
  simp [candidateSubsets]

/-- When $L \le N$, the family `candidateSubsets N L` of $L$-antenna subsets is nonempty. -/
theorem candidateSubsets_nonempty {N L : ℕ} (hLN : L ≤ N) :
    (candidateSubsets N L).Nonempty := by
  rw [candidateSubsets, Finset.powersetCard_nonempty, Finset.card_fin]
  exact hLN

/-- The $S \times K$ subchannel matrix $\overline{\mathbf{G}}_S \in \mathbb{C}^{S \times K}$
obtained by selecting the rows of $\mathbf{G}$ indexed by a receive antenna subset
$S \subseteq \mathrm{Fin}\,N$. -/
def subchannelMatrix {N K : ℕ} (G : Matrix (Fin N) (Fin K) ℂ) (S : Finset (Fin N)) :
    Matrix S (Fin K) ℂ :=
  G.submatrix (fun i : S ↦ (i : Fin N)) id

/-- Definitional expansion of `subchannelMatrix`. -/
theorem subchannelMatrix_def {N K : ℕ} (G : Matrix (Fin N) (Fin K) ℂ) (S : Finset (Fin N)) :
    subchannelMatrix G S = G.submatrix (fun i : S ↦ (i : Fin N)) id := by rfl

/-- Entrywise evaluation of `subchannelMatrix`. -/
@[simp, grind =]
theorem subchannelMatrix_apply {N K : ℕ} (G : Matrix (Fin N) (Fin K) ℂ) (S : Finset (Fin N))
    (i : S) (k : Fin K) :
    subchannelMatrix G S i k = G (i : Fin N) k := by rfl

/-- The uplink sum-rate capacity
$\log_2\det(\mathbf{I}_L + \rho_u \overline{\mathbf{G}}_S \overline{\mathbf{G}}_S^{\mathsf{H}})$
achieved by activating the receive antenna subset $S$. -/
def subsetCapacity {N K : ℕ} (ρ_u : ℝ) (G : Matrix (Fin N) (Fin K) ℂ) (S : Finset (Fin N)) : ℝ :=
  Real.logb 2 ((1 + (ρ_u : ℂ) • (subchannelMatrix G S * (subchannelMatrix G S)ᴴ)).det.re)

/-- Definitional expansion of `subsetCapacity`. -/
theorem subsetCapacity_def {N K : ℕ} (ρ_u : ℝ) (G : Matrix (Fin N) (Fin K) ℂ)
    (S : Finset (Fin N)) :
    subsetCapacity ρ_u G S =
      Real.logb 2
        ((1 + (ρ_u : ℂ) • (subchannelMatrix G S * (subchannelMatrix G S)ᴴ)).det.re) := by
  rfl

/-- Dual $K \times K$ Gram determinant representation of `subsetCapacity`:
$\log_2\det(\mathbf{I}_K +
\rho_u \overline{\mathbf{G}}_S^{\mathsf{H}}\overline{\mathbf{G}}_S)$. -/
theorem subsetCapacity_eq_dual {N K : ℕ} (ρ_u : ℝ) (G : Matrix (Fin N) (Fin K) ℂ)
    (S : Finset (Fin N)) :
    subsetCapacity ρ_u G S =
      Real.logb 2
        ((1 + (ρ_u : ℂ) • ((subchannelMatrix G S)ᴴ * subchannelMatrix G S)).det.re) := by
  rw [subsetCapacity, det_one_add_smul_mul_conjTranspose_eq_dual]

/-- For $\rho_u \ge 0$, the capacity of any selected antenna subset $S$ is nonnegative. -/
theorem subsetCapacity_nonneg {N K : ℕ} {ρ_u : ℝ} (hρ : 0 ≤ ρ_u) (G : Matrix (Fin N) (Fin K) ℂ)
    (S : Finset (Fin N)) :
    0 ≤ subsetCapacity ρ_u G S :=
  Real.logb_nonneg one_lt_two
    (one_le_re_det_one_add_smul_mul_conjTranspose hρ (subchannelMatrix G S))

/-- The optimal exhaustive-search receive antenna selection sum-rate capacity
$\mathcal{R}_{\mathrm{o}}^{(K)} = \max_{S \in \binom{[N]}{L}}
\log_2\det(\mathbf{I}_L + \rho_u \overline{\mathbf{G}}_S \overline{\mathbf{G}}_S^{\mathsf{H}})$
(and $0$ when $L > N$). -/
def optimalSelectionCapacity {N K : ℕ} (ρ_u : ℝ) (G : Matrix (Fin N) (Fin K) ℂ) (L : ℕ) : ℝ :=
  if h : (candidateSubsets N L).Nonempty then
    (candidateSubsets N L).sup' h (subsetCapacity ρ_u G)
  else 0

/-- Definitional expansion of `optimalSelectionCapacity`. -/
theorem optimalSelectionCapacity_def {N K : ℕ} (ρ_u : ℝ) (G : Matrix (Fin N) (Fin K) ℂ) (L : ℕ) :
    optimalSelectionCapacity ρ_u G L =
      if h : (candidateSubsets N L).Nonempty then
        (candidateSubsets N L).sup' h (subsetCapacity ρ_u G)
      else 0 := by rfl

/-- When $L \le N$, `optimalSelectionCapacity` is the supremum of `subsetCapacity` over
`candidateSubsets N L`. -/
theorem optimalSelectionCapacity_of_le {N K L : ℕ} (hLN : L ≤ N) (ρ_u : ℝ)
    (G : Matrix (Fin N) (Fin K) ℂ) :
    optimalSelectionCapacity ρ_u G L =
      (candidateSubsets N L).sup' (candidateSubsets_nonempty hLN) (subsetCapacity ρ_u G) := by
  simp [optimalSelectionCapacity, candidateSubsets_nonempty hLN]

/-- The capacity of any candidate $L$-antenna subset $S \in \binom{[N]}{L}$ is bounded above by
`optimalSelectionCapacity`. -/
theorem subsetCapacity_le_optimalSelectionCapacity {N K L : ℕ} (ρ_u : ℝ)
    (G : Matrix (Fin N) (Fin K) ℂ) {S : Finset (Fin N)} (hS : S ∈ candidateSubsets N L) :
    subsetCapacity ρ_u G S ≤ optimalSelectionCapacity ρ_u G L := by
  have hne : (candidateSubsets N L).Nonempty := ⟨S, hS⟩
  simp only [optimalSelectionCapacity, hne, ↓reduceDIte]
  exact Finset.le_sup' (subsetCapacity ρ_u G) hS

/-- For $L \le N$, there exists an optimal $L$-antenna subset
$S_{\mathrm{opt}} \in \binom{[N]}{L}$ attaining $\mathcal{R}_{\mathrm{o}}^{(K)}$. -/
theorem exists_optimal_subset {N K L : ℕ} (hLN : L ≤ N) (ρ_u : ℝ)
    (G : Matrix (Fin N) (Fin K) ℂ) :
    ∃ S ∈ candidateSubsets N L,
      subsetCapacity ρ_u G S = optimalSelectionCapacity ρ_u G L ∧
        ∀ T ∈ candidateSubsets N L, subsetCapacity ρ_u G T ≤ subsetCapacity ρ_u G S := by
  obtain ⟨S, hS, hSup⟩ :=
    Finset.exists_mem_eq_sup' (candidateSubsets_nonempty hLN) (subsetCapacity ρ_u G)
  refine ⟨S, hS, ?_, fun T hT ↦ ?_⟩
  · rw [optimalSelectionCapacity_of_le hLN, hSup]
  · rw [← hSup]; exact Finset.le_sup' (subsetCapacity ρ_u G) hT

/-- For $\rho_u \ge 0$, the optimal antenna-selection capacity $\mathcal{R}_{\mathrm{o}}^{(K)}$ is
nonnegative. -/
theorem optimalSelectionCapacity_nonneg {N K L : ℕ} {ρ_u : ℝ} (hρ : 0 ≤ ρ_u)
    (G : Matrix (Fin N) (Fin K) ℂ) :
    0 ≤ optimalSelectionCapacity ρ_u G L := by
  rw [optimalSelectionCapacity_def]
  split_ifs with h
  · obtain ⟨S, hS⟩ := h
    exact (subsetCapacity_nonneg hρ G S).trans (Finset.le_sup' (subsetCapacity ρ_u G) hS)
  · exact le_rfl

/-! ### Section III-A: Descending Order Statistics and Sum-Rate Capacity Upper Bound -/

/-- The descending order statistics $x_{(1)} \ge x_{(2)} \ge \cdots \ge x_{(N)}$ of a tuple
$x : \mathrm{Fin}\,N \to \mathbb{R}$, indexed from $0$ so that `descOrderStat x 0` is the largest
entry and `descOrderStat x l` is the $(N - 1 - l)$-th ascending order statistic. -/
def descOrderStat {N : ℕ} (x : Fin N → ℝ) (l : Fin N) : ℝ :=
  TauCeti.orderStatistic ⟨N - 1 - (l : ℕ), by omega⟩ x

/-- Definitional expansion of `descOrderStat`. -/
theorem descOrderStat_def {N : ℕ} (x : Fin N → ℝ) (l : Fin N) :
    descOrderStat x l = TauCeti.orderStatistic ⟨N - 1 - (l : ℕ), by omega⟩ x := by rfl

/-- `descOrderStat x l` is `TauCeti.orderStatistic l.rev x`. -/
theorem descOrderStat_eq_orderStatistic_rev {N : ℕ} (x : Fin N → ℝ) (l : Fin N) :
    descOrderStat x l = TauCeti.orderStatistic l.rev x := by
  rw [descOrderStat]; congr 1; ext; simp only [Fin.val_rev]; omega

/-- `descOrderStat x` is the composition of `x` with the permutation
`(Tuple.sort x) ∘ Fin.revPerm`. -/
theorem descOrderStat_eq_apply_sort_rev {N : ℕ} (x : Fin N → ℝ) (l : Fin N) :
    descOrderStat x l = x (Tuple.sort x (Fin.revPerm l)) := by
  rw [descOrderStat_eq_orderStatistic_rev, TauCeti.orderStatistic_def, Fin.revPerm_apply]

/-- The descending order statistics of any tuple $x : \mathrm{Fin}\,N \to \mathbb{R}$ are
antitone: $i \le j \implies x_{(j)} \le x_{(i)}$. -/
theorem antitone_descOrderStat {N : ℕ} (x : Fin N → ℝ) :
    Antitone (descOrderStat x) := fun i j hij ↦ by
  simp only [descOrderStat_eq_orderStatistic_rev, TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort x (Fin.rev_le_rev.mpr hij)

/-- If $x : \mathrm{Fin}\,N \to \mathbb{R}$ is already antitone, then `descOrderStat x = x`. -/
@[simp]
theorem descOrderStat_of_antitone {N : ℕ} {x : Fin N → ℝ} (hx : Antitone x) :
    descOrderStat x = x := by
  funext l
  rw [descOrderStat_eq_orderStatistic_rev, TauCeti.orderStatistic_def]
  have hmono : Monotone (x ∘ Fin.revPerm) := fun i j hij ↦ hx (Fin.rev_le_rev.mpr hij)
  simpa [Function.comp_apply] using congrFun (Tuple.unique_monotone (Tuple.monotone_sort x) hmono)
    l.rev

/-- Measurability of `descOrderStat` as a map $(\mathrm{Fin}\,N \to \mathbb{R}) \to
(\mathrm{Fin}\,N \to \mathbb{R})$. -/
@[fun_prop]
theorem measurable_descOrderStat {N : ℕ} :
    Measurable (descOrderStat : (Fin N → ℝ) → (Fin N → ℝ)) :=
  Measurable.of_eval fun l ↦ by
    simpa only [descOrderStat_eq_orderStatistic_rev] using TauCeti.measurable_orderStatistic l.rev

/-- The sum $\sum_{l=1}^L x_{(l)}$ of the $L$ largest entries of a tuple
$x : \mathrm{Fin}\,N \to \mathbb{R}$. -/
def topLSum {N : ℕ} (x : Fin N → ℝ) (L : ℕ) : ℝ :=
  ∑ l ∈ Finset.filter (fun l : Fin N ↦ (l : ℕ) < L) Finset.univ, descOrderStat x l

/-- Definitional expansion of `topLSum`. -/
theorem topLSum_def {N : ℕ} (x : Fin N → ℝ) (L : ℕ) :
    topLSum x L =
      ∑ l ∈ Finset.filter (fun l : Fin N ↦ (l : ℕ) < L) Finset.univ, descOrderStat x l := by rfl

/-- If all entries of $x$ are nonnegative, then `topLSum x L` is nonnegative. -/
theorem topLSum_nonneg {N : ℕ} {x : Fin N → ℝ} (hx : ∀ n, 0 ≤ x n) (L : ℕ) :
    0 ≤ topLSum x L :=
  Finset.sum_nonneg fun l _ ↦ by rw [descOrderStat_eq_apply_sort_rev]; exact hx _

private lemma card_filter_val_lt (N L : ℕ) :
    (Finset.filter (fun l : Fin N ↦ (l : ℕ) < L) Finset.univ).card = min L N := by
  have hmap : (Finset.filter (fun l : Fin N ↦ (l : ℕ) < L) Finset.univ).map
      ⟨Fin.val, Fin.val_injective⟩ = Finset.range (min L N) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_range, lt_inf_iff]
    exact ⟨fun ⟨l, hlL, h⟩ ↦ h ▸ ⟨hlL, l.isLt⟩, fun ⟨hkL, hkN⟩ ↦ ⟨⟨k, hkN⟩, hkL, rfl⟩⟩
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, Finset.card_range]

private lemma sum_le_sum_filter_lt_of_antitone {N L : ℕ} {f : Fin N → ℝ} (hf : Antitone f)
    {T : Finset (Fin N)} (hT : T.card = L) :
    ∑ l ∈ T, f l ≤ ∑ l ∈ Finset.filter (fun l : Fin N ↦ (l : ℕ) < L) Finset.univ, f l := by
  set I_L : Finset (Fin N) := Finset.filter (fun l : Fin N ↦ (l : ℕ) < L) Finset.univ
  have hLN : L ≤ N := by rw [← hT]; simpa using Finset.card_le_univ T
  have hIL_card : I_L.card = L := by rw [card_filter_val_lt, Nat.min_eq_left hLN]
  rcases Nat.eq_zero_or_pos L with rfl | hLpos
  · rw [Finset.card_eq_zero.mp hT, Finset.card_eq_zero.mp hIL_card]
  · let l₀ : Fin N := ⟨L - 1, by omega⟩
    have hdiff_card : (T \ I_L).card = (I_L \ T).card := by
      have h1 := Finset.card_sdiff_add_card_inter T I_L
      have h2 := Finset.card_sdiff_add_card_inter I_L T
      rw [Finset.inter_comm] at h1; omega
    have hle_c : ∀ l ∈ T \ I_L, f l ≤ f l₀ := fun l hl ↦ by
      have : ¬ ((l : ℕ) < L) := by simpa [I_L] using (Finset.mem_sdiff.mp hl).2
      exact hf (show l₀ ≤ l by change L - 1 ≤ (l : ℕ); omega)
    have hc_le : ∀ l ∈ I_L \ T, f l₀ ≤ f l := fun l hl ↦ by
      have : (l : ℕ) < L := by simpa [I_L] using (Finset.mem_sdiff.mp hl).1
      exact hf (show l ≤ l₀ by change (l : ℕ) ≤ L - 1; omega)
    have hsdiff : ∑ l ∈ T \ I_L, f l ≤ ∑ l ∈ I_L \ T, f l := calc
      ∑ l ∈ T \ I_L, f l ≤ ∑ _l ∈ T \ I_L, f l₀ := Finset.sum_le_sum hle_c
      _ = (T \ I_L).card • f l₀ := Finset.sum_const (f l₀)
      _ = (I_L \ T).card • f l₀ := by rw [hdiff_card]
      _ = ∑ _l ∈ I_L \ T, f l₀ := (Finset.sum_const (f l₀)).symm
      _ ≤ ∑ l ∈ I_L \ T, f l := Finset.sum_le_sum hc_le
    rw [← Finset.sum_inter_add_sum_sdiff T I_L f, ← Finset.sum_inter_add_sum_sdiff I_L T f,
      Finset.inter_comm T I_L]
    linarith

/-- For every $L$-element subset $S \in \binom{[N]}{L}$, the sum $\sum_{n \in S} x_n$ is bounded
above by the sum `topLSum x L` of the $L$ largest entries of $x$. -/
theorem sum_le_topLSum_of_mem_candidateSubsets {N L : ℕ} (x : Fin N → ℝ)
    {S : Finset (Fin N)} (hS : S ∈ candidateSubsets N L) :
    ∑ n ∈ S, x n ≤ topLSum x L := by
  let σ : Equiv.Perm (Fin N) := Fin.revPerm.trans (Tuple.sort x)
  let T : Finset (Fin N) := S.map σ.symm.toEmbedding
  have hT_card : T.card = L := by rw [Finset.card_map, mem_candidateSubsets_iff.mp hS]
  have hsum_eq : ∑ n ∈ S, x n = ∑ l ∈ T, descOrderStat x l := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [σ, descOrderStat_eq_apply_sort_rev]
  rw [hsum_eq, topLSum]
  exact sum_le_sum_filter_lt_of_antitone (antitone_descOrderStat x) hT_card

/-- For $L \le N$, there exists an $L$-element subset $S \in \binom{[N]}{L}$ whose entries sum to
`topLSum x L`, namely the indices of the $L$ largest entries of $x$. -/
theorem exists_mem_candidateSubsets_sum_eq_topLSum {N L : ℕ} (hLN : L ≤ N) (x : Fin N → ℝ) :
    ∃ S ∈ candidateSubsets N L, ∑ n ∈ S, x n = topLSum x L := by
  let σ : Equiv.Perm (Fin N) := Fin.revPerm.trans (Tuple.sort x)
  let I_L : Finset (Fin N) := Finset.filter (fun l : Fin N ↦ (l : ℕ) < L) Finset.univ
  refine ⟨I_L.map σ.toEmbedding, ?_, ?_⟩
  · rw [mem_candidateSubsets_iff, Finset.card_map, card_filter_val_lt, Nat.min_eq_left hLN]
  · rw [Finset.sum_map, topLSum]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [σ, descOrderStat_eq_apply_sort_rev]

/-- For $L \le N$, `topLSum x L` is the maximum of $\sum_{n \in S} x_n$ over all $L$-element
subsets $S \in \binom{[N]}{L}$. -/
theorem topLSum_eq_sup_candidateSubsets {N L : ℕ} (hLN : L ≤ N) (x : Fin N → ℝ) :
    topLSum x L =
      (candidateSubsets N L).sup' (candidateSubsets_nonempty hLN) (fun S ↦ ∑ n ∈ S, x n) := by
  obtain ⟨S₀, hS₀, hsum₀⟩ := exists_mem_candidateSubsets_sum_eq_topLSum hLN x
  refine le_antisymm (hsum₀ ▸ Finset.le_sup' (fun S ↦ ∑ n ∈ S, x n) hS₀) ?_
  exact Finset.sup'_le _ _ fun S hS ↦ sum_le_topLSum_of_mem_candidateSubsets x hS

/-- The $N$-tuple of small-scale fading channel power gains $(|h_{1,k}|^2, \dots, |h_{N,k}|^2)$
for user $k \in \mathrm{Fin}\,K$. -/
def userChannelGainSq {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℂ) (k : Fin K) : Fin N → ℝ :=
  fun n ↦ Complex.normSq (H n k)

/-- Definitional expansion of `userChannelGainSq`. -/
theorem userChannelGainSq_def {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℂ) (k : Fin K) :
    userChannelGainSq H k = fun n ↦ Complex.normSq (H n k) := by rfl

/-- Coordinatewise evaluation of `userChannelGainSq`. -/
@[simp, grind =]
theorem userChannelGainSq_apply {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℂ) (k : Fin K)
    (n : Fin N) :
    userChannelGainSq H k n = Complex.normSq (H n k) := by rfl

/-- Nonnegativity of `userChannelGainSq`. -/
theorem userChannelGainSq_nonneg {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℂ) (k : Fin K)
    (n : Fin N) :
    0 ≤ userChannelGainSq H k n :=
  Complex.normSq_nonneg (H n k)

/-- The single-user maximal-ratio combining capacity upper bound term
$\mathcal{R}_k = \log_2\bigl(1 + \rho_u \beta_k \sum_{l=1}^L |\bar{h}_{l,k}|^2\bigr)$ formed from
the $L$ strongest antenna gains of user $k$. -/
def userCapacityBound {N : ℕ} (ρ_u β_k : ℝ) (x_k : Fin N → ℝ) (L : ℕ) : ℝ :=
  Real.logb 2 (1 + ρ_u * β_k * topLSum x_k L)

/-- Definitional expansion of `userCapacityBound`. -/
theorem userCapacityBound_def {N : ℕ} (ρ_u β_k : ℝ) (x_k : Fin N → ℝ) (L : ℕ) :
    userCapacityBound ρ_u β_k x_k L = Real.logb 2 (1 + ρ_u * β_k * topLSum x_k L) := by rfl

/-- The multiuser sum-rate capacity upper bound
$\mathcal{R}_{\mathrm{u}} = \sum_{k=1}^K \log_2\bigl(1 + \rho_u \beta_k \sum_{l=1}^L
|\bar{h}_{l,k}|^2\bigr)$. -/
def capacityUpperBound {N K : ℕ} (ρ_u : ℝ) (H : Matrix (Fin N) (Fin K) ℂ) (β : Fin K → ℝ)
    (L : ℕ) : ℝ :=
  ∑ k : Fin K, userCapacityBound ρ_u (β k) (userChannelGainSq H k) L

/-- Definitional expansion of `capacityUpperBound`. -/
theorem capacityUpperBound_def {N K : ℕ} (ρ_u : ℝ) (H : Matrix (Fin N) (Fin K) ℂ) (β : Fin K → ℝ)
    (L : ℕ) :
    capacityUpperBound ρ_u H β L =
      ∑ k : Fin K, userCapacityBound ρ_u (β k) (userChannelGainSq H k) L := by rfl

private lemma re_diag_dual_subchannelMatrix {N K : ℕ} (ρ_u : ℝ) (H : Matrix (Fin N) (Fin K) ℂ)
    {β : Fin K → ℝ} (hβ : ∀ k, 0 ≤ β k) (S : Finset (Fin N)) (k : Fin K) :
    (((1 : Matrix (Fin K) (Fin K) ℂ) +
      (ρ_u : ℂ) • ((subchannelMatrix (channelMatrix H β) S)ᴴ *
        subchannelMatrix (channelMatrix H β) S)) k k).re =
        1 + ρ_u * β k * ∑ n ∈ S, userChannelGainSq H k n := by
  have hmul :
      ((subchannelMatrix (channelMatrix H β) S)ᴴ *
        subchannelMatrix (channelMatrix H β) S) k k =
          ((β k * ∑ n ∈ S, userChannelGainSq H k n : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    have hterm : ∀ i : S, (subchannelMatrix (channelMatrix H β) S)ᴴ k i *
        subchannelMatrix (channelMatrix H β) S i k =
          ((β k * userChannelGainSq H k (i : Fin N) : ℝ) : ℂ) := fun i ↦ by
      rw [Matrix.conjTranspose_apply, subchannelMatrix_apply, mul_comm, Complex.star_def,
        Complex.mul_conj, normSq_channelMatrix_apply H β _ (hβ k), userChannelGainSq_apply]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Complex.ofReal_sum, ← Finset.mul_sum,
      Finset.sum_coe_sort S]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, hmul, smul_eq_mul,
    Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

/-- For every candidate $L$-antenna subset $S \in \binom{[N]}{L}$, the subset sum-rate capacity is
bounded above by `capacityUpperBound`. -/
theorem subsetCapacity_le_capacityUpperBound {N K L : ℕ} {ρ_u : ℝ} (hρ : 0 ≤ ρ_u)
    (H : Matrix (Fin N) (Fin K) ℂ) {β : Fin K → ℝ} (hβ : ∀ k, 0 ≤ β k)
    {S : Finset (Fin N)} (hS : S ∈ candidateSubsets N L) :
    subsetCapacity ρ_u (channelMatrix H β) S ≤ capacityUpperBound ρ_u H β L := by
  let G_S := subchannelMatrix (channelMatrix H β) S
  let M : Matrix (Fin K) (Fin K) ℂ := 1 + (ρ_u : ℂ) • (G_Sᴴ * G_S)
  have hdet_pos : 0 < M.det.re :=
    lt_of_lt_of_le zero_lt_one (one_le_re_det_one_add_smul_conjTranspose_mul hρ G_S)
  have hhad := (posSemidef_one_add_smul_conjTranspose_mul hρ G_S).re_det_le_prod_re_diag
  have hdiag_le : ∀ k : Fin K,
      (M k k).re ≤ 1 + ρ_u * β k * topLSum (userChannelGainSq H k) L := fun k ↦ by
    rw [re_diag_dual_subchannelMatrix ρ_u H hβ S k]
    have hsum_le := sum_le_topLSum_of_mem_candidateSubsets (userChannelGainSq H k) hS
    nlinarith [mul_nonneg hρ (hβ k)]
  have hdiag_nonneg : ∀ k : Fin K, 0 ≤ (M k k).re := fun k ↦ by
    rw [re_diag_dual_subchannelMatrix ρ_u H hβ S k]
    have hβk := hβ k
    have hsum_nn : 0 ≤ ∑ n ∈ S, userChannelGainSq H k n :=
      Finset.sum_nonneg fun n _ ↦ userChannelGainSq_nonneg H k n
    positivity
  have hbound_pos : ∀ k : Fin K, 1 + ρ_u * β k * topLSum (userChannelGainSq H k) L ≠ 0 :=
    fun k ↦ by
      linarith [mul_nonneg (mul_nonneg hρ (hβ k))
        (topLSum_nonneg (userChannelGainSq_nonneg H k) L)]
  have hprod_le :
      M.det.re ≤ ∏ k : Fin K, (1 + ρ_u * β k * topLSum (userChannelGainSq H k) L) :=
    hhad.trans (Finset.prod_le_prod₀ (fun k _ ↦ hdiag_nonneg k) (fun k _ ↦ hdiag_le k))
  rw [subsetCapacity_eq_dual, capacityUpperBound]
  calc
    Real.logb 2 M.det.re ≤
        Real.logb 2 (∏ k : Fin K, (1 + ρ_u * β k * topLSum (userChannelGainSq H k) L)) :=
      (Real.strictMonoOn_logb one_lt_two).monotoneOn hdet_pos (lt_of_lt_of_le hdet_pos hprod_le)
        hprod_le
    _ = ∑ k : Fin K, userCapacityBound ρ_u (β k) (userChannelGainSq H k) L := by
      rw [Real.logb_prod _ _ fun k _ ↦ hbound_pos k]; rfl

/-- **Sum-rate capacity upper bound**: for $L \le N$, $\rho_u \ge 0$, and $\beta_k \ge 0$, the
optimal exhaustive-search antenna-selection sum-rate capacity satisfies
$\mathcal{R}_{\mathrm{o}}^{(K)} \le \mathcal{R}_{\mathrm{u}}$. -/
theorem optimalSelectionCapacity_le_capacityUpperBound {N K L : ℕ} (hLN : L ≤ N)
    {ρ_u : ℝ} (hρ : 0 ≤ ρ_u) (H : Matrix (Fin N) (Fin K) ℂ) {β : Fin K → ℝ} (hβ : ∀ k, 0 ≤ β k) :
    optimalSelectionCapacity ρ_u (channelMatrix H β) L ≤ capacityUpperBound ρ_u H β L := by
  rw [optimalSelectionCapacity_of_le hLN]
  exact Finset.sup'_le _ _ fun S hS ↦ subsetCapacity_le_capacityUpperBound hρ H hβ hS

/-- **Single-user lower bound**: for any user $k_0 \in \mathrm{Fin}\,K$, $L \le N$,
$\rho_u \ge 0$, and $\beta_k \ge 0$, the single-user optimal selection capacity
$\mathcal{R}_{k_0}$ is a lower bound on the multiuser optimal selection capacity:
$\mathcal{R}_{k_0} \le \mathcal{R}_{\mathrm{o}}^{(K)}$. -/
theorem singleUserCapacity_le_optimalSelectionCapacity {N K L : ℕ} (hLN : L ≤ N)
    {ρ_u : ℝ} (hρ : 0 ≤ ρ_u) (H : Matrix (Fin N) (Fin K) ℂ) {β : Fin K → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (k₀ : Fin K) :
    userCapacityBound ρ_u (β k₀) (userChannelGainSq H k₀) L ≤
      optimalSelectionCapacity ρ_u (channelMatrix H β) L := by
  obtain ⟨S, hS, hsum⟩ :=
    exists_mem_candidateSubsets_sum_eq_topLSum hLN (userChannelGainSq H k₀)
  let G_S := subchannelMatrix (channelMatrix H β) S
  let P : Fin K → Matrix S S ℂ := fun k ↦
    Matrix.vecMulVec (fun i : S ↦ G_S i k) (star fun i : S ↦ G_S i k)
  have hP_psd : ∀ k : Fin K, (P k).PosSemidef := fun k ↦
    Matrix.posSemidef_vecMulVec_self_star (fun i : S ↦ G_S i k)
  have hdecomp : G_S * G_Sᴴ = ∑ k : Fin K, P k := by
    ext i j; simp [Matrix.mul_apply, Matrix.sum_apply, P, Matrix.vecMulVec_apply]
  let A₀ : Matrix S S ℂ := 1 + (ρ_u : ℂ) • P k₀
  let B₀ : Matrix S S ℂ := (ρ_u : ℂ) • ∑ k ∈ Finset.univ.erase k₀, P k
  have hA₀_psd : A₀.PosSemidef :=
    (Matrix.PosDef.one.add_posSemidef ((hP_psd k₀).smul (RCLike.ofReal_nonneg.mpr hρ))).posSemidef
  have hB₀_psd : B₀.PosSemidef :=
    (Matrix.posSemidef_sum _ fun k _ ↦ hP_psd k).smul (RCLike.ofReal_nonneg.mpr hρ)
  have hdet_le : A₀.det.re ≤ (1 + (ρ_u : ℂ) • (G_S * G_Sᴴ)).det.re := by
    rw [hdecomp, ← Finset.add_sum_erase Finset.univ P (Finset.mem_univ k₀), smul_add, ← add_assoc]
    exact (Complex.le_def.mp (hA₀_psd.det_le_det_add hB₀_psd)).1
  let H₀ : Matrix (Fin N) (Fin 1) ℂ := Matrix.of fun n _ ↦ H n k₀
  let β₀ : Fin 1 → ℝ := fun _ ↦ β k₀
  have hP_eq : P k₀ =
      subchannelMatrix (channelMatrix H₀ β₀) S * (subchannelMatrix (channelMatrix H₀ β₀) S)ᴴ := by
    ext i j; simp [P, G_S, H₀, β₀, Matrix.vecMulVec_apply, Matrix.mul_apply]
  have hA₀_det : A₀.det.re = 1 + ρ_u * β k₀ * topLSum (userChannelGainSq H k₀) L := by
    change (1 + (ρ_u : ℂ) • P k₀).det.re = _
    rw [hP_eq, det_one_add_smul_mul_conjTranspose_eq_dual, Matrix.det_fin_one,
      re_diag_dual_subchannelMatrix ρ_u H₀ (fun _ ↦ hβ k₀) S 0]
    have hgain : (∑ n ∈ S, userChannelGainSq H₀ 0 n) = ∑ n ∈ S, userChannelGainSq H k₀ n :=
      Finset.sum_congr rfl fun n _ ↦ by simp [userChannelGainSq, H₀]
    rw [hgain, hsum]
  have hA₀_pos : 0 < A₀.det.re := by
    rw [hA₀_det]
    linarith [mul_nonneg (mul_nonneg hρ (hβ k₀))
      (topLSum_nonneg (userChannelGainSq_nonneg H k₀) L)]
  calc
    userCapacityBound ρ_u (β k₀) (userChannelGainSq H k₀) L
      = Real.logb 2 A₀.det.re := by rw [userCapacityBound, ← hA₀_det]
    _ ≤ Real.logb 2 ((1 + (ρ_u : ℂ) • (G_S * G_Sᴴ)).det.re) :=
      (Real.strictMonoOn_logb one_lt_two).monotoneOn hA₀_pos
        (lt_of_lt_of_le hA₀_pos hdet_le) hdet_le
    _ = subsetCapacity ρ_u (channelMatrix H β) S := rfl
    _ ≤ optimalSelectionCapacity ρ_u (channelMatrix H β) L :=
      subsetCapacity_le_optimalSelectionCapacity ρ_u (channelMatrix H β) hS

/-- For a single user ($K = 1$), the sum-rate capacity upper bound $\mathcal{R}_{\mathrm{u}}$
holds with exact equality: $\mathcal{R}_{\mathrm{o}}^{(1)} = \mathcal{R}_{\mathrm{u}}$. -/
theorem optimalSelectionCapacity_eq_capacityUpperBound_fin_one {N L : ℕ} (hLN : L ≤ N)
    {ρ_u : ℝ} (hρ : 0 ≤ ρ_u) (H : Matrix (Fin N) (Fin 1) ℂ) {β : Fin 1 → ℝ} (hβ : 0 ≤ β 0) :
    optimalSelectionCapacity ρ_u (channelMatrix H β) L = capacityUpperBound ρ_u H β L := by
  have hβ_all : ∀ k : Fin 1, 0 ≤ β k := fun k ↦ Fin.eq_zero k ▸ hβ
  refine le_antisymm (optimalSelectionCapacity_le_capacityUpperBound hLN hρ H hβ_all) ?_
  rw [capacityUpperBound, Fin.sum_univ_one]
  exact singleUserCapacity_le_optimalSelectionCapacity hLN hρ H hβ_all 0

/-! ### Section III-A: Joint Distribution of Descending Order Statistics -/

/-- Strictly decreasing finite tuples form a measurable set in
$\mathrm{Fin}\,N \to \mathbb{R}$. -/
theorem measurableSet_setOf_strictAnti (N : ℕ) :
    MeasurableSet {x : Fin N → ℝ | StrictAnti x} := by
  have hpre : {x : Fin N → ℝ | StrictAnti x} =
      (fun x : Fin N → ℝ ↦ x ∘ Fin.revPerm) ⁻¹' {y : Fin N → ℝ | StrictMono y} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    refine ⟨fun hx i j hij ↦ hx (Fin.rev_lt_rev.mpr hij), fun hx i j hij ↦ ?_⟩
    simpa [Function.comp_apply] using hx (Fin.rev_lt_rev.mpr hij)
  rw [hpre]; exact TauCeti.measurableSet_setOf_strictMono.preimage (by fun_prop)

/-- Sorting an i.i.d. sample from an atomless probability measure $\mu$ on $\mathbb{R}$ in
descending order pushes the product measure $\mu^{\otimes N}$ forward to $N!$ times its
restriction to the strictly decreasing chamber $\{x : \mathrm{Fin}\,N \to \mathbb{R} \mid
x_0 > x_1 > \cdots > x_{N-1}\}$. -/
theorem map_descOrderStat_pi {N : ℕ} (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.NullSingletonClass μ] :
    (MeasureTheory.Measure.pi fun _ : Fin N ↦ μ).map descOrderStat =
      N.factorial • (MeasureTheory.Measure.pi fun _ : Fin N ↦ μ).restrict
        {x : Fin N → ℝ | StrictAnti x} := by
  let R : (Fin N → ℝ) → (Fin N → ℝ) := fun y ↦ y ∘ Fin.revPerm
  have hR_meas : Measurable R := by fun_prop
  have hS_meas : Measurable (fun x : Fin N → ℝ ↦ fun i ↦ TauCeti.orderStatistic i x) := by
    fun_prop
  have hcomp : (descOrderStat : (Fin N → ℝ) → (Fin N → ℝ)) =
      R ∘ (fun x : Fin N → ℝ ↦ fun i ↦ TauCeti.orderStatistic i x) :=
    funext fun x ↦ funext fun l ↦ descOrderStat_eq_orderStatistic_rev x l
  have hR_eq : R = MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) Fin.revPerm.symm :=
    funext fun y ↦ funext fun l ↦ by
      simp [R, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  have hperm : MeasureTheory.MeasurePreserving R (MeasureTheory.Measure.pi fun _ : Fin N ↦ μ)
      (MeasureTheory.Measure.pi fun _ : Fin N ↦ μ) :=
    hR_eq ▸ MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin N ↦ μ) Fin.revPerm.symm
  have hpre : R ⁻¹' {y : Fin N → ℝ | StrictAnti y} = {x : Fin N → ℝ | StrictMono x} := by
    ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, R]
    refine ⟨fun hx i j hij ↦ ?_, fun hx i j hij ↦ hx (Fin.rev_lt_rev.mpr hij)⟩
    simpa [Function.comp_apply] using hx (Fin.rev_lt_rev.mpr hij)
  rw [hcomp, ← MeasureTheory.Measure.map_map hR_meas hS_meas,
    TauCeti.Probability.map_orderStatistics_pi,
    MeasureTheory.Measure.map_smul N.factorial hR_meas.aemeasurable]
  congr 1; conv_rhs => rw [← hperm.map_eq]
  rw [MeasureTheory.Measure.restrict_map hR_meas (measurableSet_setOf_strictAnti N), hpre]

/-- For $m > 0$, sorting an i.i.d. sample of $N$ Nakagami-$m$ fading power gains
$|h_{n,k}|^2 \sim \mathrm{Gamma}(m, m)$ in descending order yields $N!$ times the product measure
$\mathrm{Gamma}(m, m)^{\otimes N}$ restricted to the strictly decreasing chamber
$x_{1,k} > x_{2,k} > \cdots > x_{N,k} > 0$. -/
theorem map_descOrderStat_gammaMeasure {N : ℕ} {m : ℝ} (hm : 0 < m) :
    (MeasureTheory.Measure.pi fun _ : Fin N ↦ ProbabilityTheory.gammaMeasure m m).map
      descOrderStat =
      N.factorial •
        (MeasureTheory.Measure.pi fun _ : Fin N ↦ ProbabilityTheory.gammaMeasure m m).restrict
          {x : Fin N → ℝ | StrictAnti x} := by
  let _ : MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.gammaMeasure m m) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hm hm
  let _ : MeasureTheory.NullSingletonClass (ProbabilityTheory.gammaMeasure m m) := by
    rw [ProbabilityTheory.gammaMeasure]; infer_instance
  exact map_descOrderStat_pi (ProbabilityTheory.gammaMeasure m m)

private lemma prod_ofReal_fadingPowerPDF {N : ℕ} {m : ℝ} (hm : 0 < m)
    (s : Finset (Fin N)) (x : Fin N → ℝ) :
    ∏ n ∈ s, ENNReal.ofReal (fadingPowerPDF m (x n)) =
      ENNReal.ofReal (∏ n ∈ s, fadingPowerPDF m (x n)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
      ← ENNReal.ofReal_mul (fadingPowerPDF_nonneg hm (x a))]

/-- Joint PDF of descending order statistics: for $m > 0$, sorting $N$ i.i.d. $\mathrm{Gamma}(m, m)$
fading power variables in descending order yields density $N! \prod_{n=1}^N f(x_n)$ on the
strictly decreasing chamber $\{x : \mathrm{Fin}\,N \to \mathbb{R} \mid x_0 > \cdots > x_{N-1}\}$
relative to product Lebesgue measure. -/
theorem map_descOrderStat_gammaMeasure_eq_withDensity {N : ℕ} {m : ℝ} (hm : 0 < m) :
    (MeasureTheory.Measure.pi fun _ : Fin N ↦ ProbabilityTheory.gammaMeasure m m).map
        descOrderStat =
      (MeasureTheory.Measure.pi fun _ : Fin N ↦ MeasureTheory.volume).withDensity
        ({x : Fin N → ℝ | StrictAnti x}.indicator fun x ↦
          ENNReal.ofReal ((N.factorial : ℝ) * ∏ n : Fin N, fadingPowerPDF m (x n))) := by
  have h_eq : ProbabilityTheory.gammaMeasure m m =
      MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (fadingPowerPDF m x) := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
    simp only [fadingPowerPDF_eq_gammaPDFReal]
  have : SigmaFinite
      (MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (fadingPowerPDF m x)) := by
    rw [← h_eq]; infer_instance
  have hf_meas : Measurable fun x ↦ ENNReal.ofReal (fadingPowerPDF m x) := by
    rw [show fadingPowerPDF m = ProbabilityTheory.gammaPDFReal m m from
      funext (fadingPowerPDF_eq_gammaPDFReal m)]
    exact (ProbabilityTheory.measurable_gammaPDFReal m m).ennreal_ofReal
  have hprod_meas : Measurable fun x : Fin N → ℝ ↦
      ∏ n : Fin N, ENNReal.ofReal (fadingPowerPDF m (x n)) :=
    Finset.measurable_prod Finset.univ fun n _ ↦ hf_meas.comp (measurable_pi_apply n)
  rw [map_descOrderStat_gammaMeasure hm]
  conv_lhs => rw [h_eq]
  rw [TauCeti.pi_withDensity (fun _ : Fin N ↦ MeasureTheory.volume) (fun _ ↦ hf_meas),
    MeasureTheory.restrict_withDensity (measurableSet_setOf_strictAnti N),
    ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
    ← MeasureTheory.withDensity_indicator (measurableSet_setOf_strictAnti N),
    ← MeasureTheory.withDensity_smul (N.factorial : ℝ≥0∞)
      (hprod_meas.indicator (measurableSet_setOf_strictAnti N))]
  congr 1; funext x
  by_cases hx : StrictAnti x
  · simp [Set.indicator_of_mem (Set.mem_ofPred.mpr hx), prod_ofReal_fadingPowerPDF hm,
      ENNReal.ofReal_mul (Nat.cast_nonneg N.factorial)]
  · simp [Set.indicator_of_notMem (Set.notMem_ofPred_iff.mpr hx)]

/-! ### Section III-A: Characteristic Function and Mean Formula (Equations 7–8) -/

/-- The characteristic function
$\Phi_R(\omega) = \mathbb{E}[\exp(\mathrm{j}\omega R)] =
\int \exp(\mathrm{j}\omega R(x))\,\mathrm{d}P(x)$
of a real random variable $R : \Omega \to \mathbb{R}$ on a measure space $(\Omega, P)$. -/
def charFunRV {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (R : Ω → ℝ)
    (ω : ℝ) : ℂ :=
  ∫ x, Complex.exp (Complex.I * (ω : ℂ) * (R x : ℂ)) ∂P

/-- Definitional expansion of `charFunRV`. -/
theorem charFunRV_def {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (R : Ω → ℝ)
    (ω : ℝ) :
    charFunRV P R ω = ∫ x, Complex.exp (Complex.I * (ω : ℂ) * (R x : ℂ)) ∂P := by rfl

/-- At $\omega = 0$, the characteristic function of any random variable on a probability space
evaluates to $1$. -/
@[simp] theorem charFunRV_zero {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (R : Ω → ℝ) :
    charFunRV P R 0 = 1 := by simp [charFunRV]

/-- The characteristic function $\Phi_k(\omega) =
\mathbb{E}[\exp(\mathrm{j}\omega \mathcal{R}_k)]$ of the $k$-th user's ordered-gain capacity
variable $\mathcal{R}_k = \log_2(1 + \rho_u \beta_k \sum_{l=1}^L x_{l,k})$ under the joint
descending order-statistic law of $N$ i.i.d. $\mathrm{Gamma}(m_k, m_k)$ fading power variables. -/
def userCapacityCharFun (ρ_u β_k m_k : ℝ) (N L : ℕ) (ω : ℝ) : ℂ :=
  charFunRV
    ((MeasureTheory.Measure.pi fun _ : Fin N ↦ ProbabilityTheory.gammaMeasure m_k m_k).map
      descOrderStat)
    (fun x ↦ Real.logb 2 (1 + ρ_u * β_k *
      ∑ l ∈ Finset.filter (fun l : Fin N ↦ (l : ℕ) < L) Finset.univ, x l)) ω

/-- Definitional expansion of `userCapacityCharFun`. -/
theorem userCapacityCharFun_def (ρ_u β_k m_k : ℝ) (N L : ℕ) (ω : ℝ) :
    userCapacityCharFun ρ_u β_k m_k N L ω =
      charFunRV
        ((MeasureTheory.Measure.pi fun _ : Fin N ↦ ProbabilityTheory.gammaMeasure m_k m_k).map
          descOrderStat)
        (fun x ↦ Real.logb 2 (1 + ρ_u * β_k *
          ∑ l ∈ Finset.filter (fun l : Fin N ↦ (l : ℕ) < L) Finset.univ, x l)) ω := by rfl

/-- Chamber-integral representation of $\Phi_k(\omega)$ over the strictly decreasing domain
$x_{1,k} > x_{2,k} > \cdots > x_{N,k}$ with factor $N!$. -/
theorem userCapacityCharFun_eq_chamber_integral (ρ_u β_k : ℝ) {m_k : ℝ} (hm : 0 < m_k)
    (N L : ℕ) (ω : ℝ) :
    userCapacityCharFun ρ_u β_k m_k N L ω =
      (N.factorial : ℂ) *
        ∫ x in {x : Fin N → ℝ | StrictAnti x},
          Complex.exp (Complex.I * (ω : ℂ) *
            (Real.logb 2 (1 + ρ_u * β_k *
              ∑ l ∈ Finset.filter (fun l : Fin N ↦ (l : ℕ) < L) Finset.univ, x l) : ℂ))
          ∂(MeasureTheory.Measure.pi fun _ : Fin N ↦ ProbabilityTheory.gammaMeasure m_k m_k) := by
  rw [userCapacityCharFun, charFunRV, map_descOrderStat_gammaMeasure hm,
    ← Nat.cast_smul_eq_nsmul ℝ≥0∞, MeasureTheory.integral_smul_measure, ENNReal.toReal_natCast,
    Complex.real_smul, Complex.ofReal_natCast]

/-- Equality of `userCapacityCharFun` with the characteristic function of `userCapacityBound` on
the unordered i.i.d. product space $\mathrm{Gamma}(m_k, m_k)^{\otimes N}$. -/
theorem userCapacityCharFun_eq_charFunRV_pi (ρ_u β_k : ℝ) (m_k : ℝ) (N L : ℕ) (ω : ℝ) :
    userCapacityCharFun ρ_u β_k m_k N L ω =
      charFunRV (MeasureTheory.Measure.pi fun _ : Fin N ↦ ProbabilityTheory.gammaMeasure m_k m_k)
        (fun x ↦ userCapacityBound ρ_u β_k x L) ω := by
  rw [userCapacityCharFun, charFunRV, charFunRV]
  have hmeas_g : Measurable (fun x : Fin N → ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) *
      (Real.logb 2 (1 + ρ_u * β_k *
        ∑ l ∈ Finset.filter (fun l : Fin N ↦ (l : ℕ) < L) Finset.univ, x l) : ℂ))) := by
    simp only [Real.logb]; fun_prop
  rw [MeasureTheory.integral_map measurable_descOrderStat.aemeasurable
    hmeas_g.aestronglyMeasurable]
  rfl

/-- Density-integral representation of $\Phi_k(\omega)$ over the strictly descending positive
chamber $x_0 > x_1 > \cdots > x_{N-1} > 0$ against product Lebesgue measure. -/
theorem userCapacityCharFun_eq_density_integral (ρ_u β_k : ℝ) {m_k : ℝ} (hm : 0 < m_k)
    (N L : ℕ) (ω : ℝ) :
    userCapacityCharFun ρ_u β_k m_k N L ω =
      ∫ x in {x : Fin N → ℝ | StrictAnti x ∧ ∀ n, 0 < x n},
        Complex.exp (Complex.I * (ω : ℂ) * (userCapacityBound ρ_u β_k x L : ℂ)) *
          (((N.factorial : ℝ) * ∏ n : Fin N, fadingPowerPDF m_k (x n) : ℝ) : ℂ)
        ∂(MeasureTheory.Measure.pi fun _ : Fin N ↦ MeasureTheory.volume) := by
  let μpi := MeasureTheory.Measure.pi fun _ : Fin N ↦ (MeasureTheory.volume : Measure ℝ)
  let s : Set (Fin N → ℝ) := {x | StrictAnti x}
  let u : Set (Fin N → ℝ) := s ∩ ⋂ n : Fin N, {x | 0 ≤ x n}
  let t : Set (Fin N → ℝ) := s ∩ ⋂ n : Fin N, {x | 0 < x n}
  let w : (Fin N → ℝ) → ℝ := fun x ↦ (N.factorial : ℝ) * ∏ n : Fin N, fadingPowerPDF m_k (x n)
  let g : (Fin N → ℝ) → ℂ := fun x ↦ Complex.exp (Complex.I * (ω : ℂ) *
    (Real.logb 2 (1 + ρ_u * β_k *
      ∑ l ∈ Finset.filter (fun l : Fin N ↦ (l : ℕ) < L) Finset.univ, x l) : ℂ))
  have hs_meas : MeasurableSet s := measurableSet_setOf_strictAnti N
  have hu_meas : MeasurableSet u := hs_meas.inter
    (MeasurableSet.iInter fun n ↦ measurableSet_le measurable_const (measurable_pi_apply n))
  have ht_meas : MeasurableSet t := hs_meas.inter
    (MeasurableSet.iInter fun n ↦ measurableSet_lt measurable_const (measurable_pi_apply n))
  have hf_meas : Measurable (fadingPowerPDF m_k) := (funext (fadingPowerPDF_eq_gammaPDFReal m_k) ▸
    ProbabilityTheory.measurable_gammaPDFReal m_k m_k)
  have hw_meas : Measurable w := measurable_const.mul
    (Finset.measurable_prod Finset.univ fun n _ ↦ hf_meas.comp (measurable_pi_apply n))
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦
    mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun n _ ↦ fadingPowerPDF_nonneg hm (x n))
  have hdiff : u \ t ⊆ ⋃ n : Fin N, {x : Fin N → ℝ | x n = 0} := by
    rintro x ⟨⟨hxs, hle⟩, hnt⟩
    have hnot : ¬∀ n : Fin N, 0 < x n := fun h ↦ hnt ⟨hxs, Set.mem_iInter.mpr h⟩
    push Not at hnot; obtain ⟨n, hn⟩ := hnot
    exact Set.mem_iUnion.mpr ⟨n, le_antisymm hn (Set.mem_iInter.mp hle n)⟩
  have h_ae_eq : t =ᵐ[μpi] u := by
    have htu : t \ u = ∅ := Set.sdiff_eq_empty.mpr fun x hx ↦
      ⟨hx.1, Set.mem_iInter.mpr fun n ↦ Set.mem_ofPred.mpr (le_of_lt (Set.mem_iInter.mp hx.2 n))⟩
    refine MeasureTheory.ae_eq_set.mpr ⟨by rw [htu, measure_empty],
      measure_mono_null hdiff (measure_iUnion_null fun n ↦ ?_)⟩
    rw [show {x : Fin N → ℝ | x n = 0} =
        Set.univ.pi (Function.update (fun _ ↦ Set.univ) n {0}) from
      by ext x; simp [Function.update_apply], MeasureTheory.Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ n) (by simp)
  have hind_su : s.indicator (fun x ↦ w x • g x) = u.indicator (fun x ↦ w x • g x) := by
    funext x
    by_cases hxu : x ∈ u
    · simp [Set.indicator_of_mem hxu, Set.indicator_of_mem hxu.1]
    · by_cases hxs : x ∈ s
      · have hnot : ¬∀ n : Fin N, 0 ≤ x n := fun h ↦ hxu ⟨hxs, Set.mem_iInter.mpr h⟩
        push Not at hnot; obtain ⟨n, hn⟩ := hnot
        have hw0 : w x = 0 := mul_eq_zero_of_right _
          (Finset.prod_eq_zero (Finset.mem_univ n) (fadingPowerPDF_of_neg m_k hn))
        simp [Set.indicator_of_mem hxs, Set.indicator_of_notMem hxu, hw0]
      · simp [Set.indicator_of_notMem hxs, Set.indicator_of_notMem fun (hu : x ∈ u) ↦ hxs hu.1]
  rw [userCapacityCharFun_def, charFunRV_def, map_descOrderStat_gammaMeasure_eq_withDensity hm,
    show s.indicator (fun x ↦ ENNReal.ofReal (w x)) =
        fun x ↦ ENNReal.ofReal (s.indicator w x) from
      funext fun x ↦ by by_cases hx : x ∈ s <;> simp [hx],
    TauCeti.Probability.integral_withDensity_ofReal (hw_meas.indicator hs_meas).aemeasurable
      (Filter.Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ hw_nn _) x),
    show (fun x ↦ s.indicator w x • g x) = s.indicator (fun x ↦ w x • g x) from
      funext fun x ↦ by by_cases hx : x ∈ s <;> simp [hx],
    hind_su, MeasureTheory.integral_indicator hu_meas,
    ← MeasureTheory.Measure.restrict_congr_set h_ae_eq,
    show {x : Fin N → ℝ | StrictAnti x ∧ ∀ n, 0 < x n} = t from by ext x; simp [t, s]]
  refine MeasureTheory.setIntegral_congr_fun ht_meas fun x hx ↦ ?_
  have hsum : topLSum x L =
      ∑ l ∈ Finset.filter (fun l : Fin N ↦ (l : ℕ) < L) Finset.univ, x l := by
    simp [topLSum, descOrderStat_of_antitone hx.1.antitone]
  rw [Complex.real_smul, mul_comm]; congr 1; simp [g, userCapacityBound, hsum]

/-- For any integrable real random variable $R : \Omega \to \mathbb{R}$ on a finite measure space
$(\Omega, P)$, the characteristic function $\Phi_R(\omega) = \mathbb{E}[\exp(\mathrm{j}\omega R)]$
is differentiable at $\omega = 0$ with derivative
$\Phi_R'(0) = \mathrm{j}\,\mathbb{E}[R]$. -/
theorem hasDerivAt_charFunRV_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure P]
    {R : Ω → ℝ} (hR : MeasureTheory.Integrable R P) :
    HasDerivAt (charFunRV P R) (Complex.I * Complex.ofReal (∫ x, R x ∂P)) 0 := by
  let F : ℝ → Ω → ℂ := fun ω x ↦ Complex.exp (Complex.I * (ω : ℂ) * (R x : ℂ))
  let F' : ℝ → Ω → ℂ := fun ω x ↦
    Complex.I * (R x : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (R x : ℂ))
  have hF_meas : ∀ᶠ ω in 𝓝 (0 : ℝ), AEStronglyMeasurable (F ω) P :=
    Filter.Eventually.of_forall fun ω ↦ (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))).comp_aestronglyMeasurable
      hR.aestronglyMeasurable
  have hF0_int : Integrable (F 0) P :=
    (show F 0 = fun _ ↦ (1 : ℂ) from funext fun x ↦ by simp [F]) ▸
      MeasureTheory.integrable_const (1 : ℂ)
  have hF'0_meas : AEStronglyMeasurable (F' 0) P := (by fun_prop : Continuous fun t : ℝ ↦
    Complex.I * (t : ℂ) * Complex.exp (Complex.I * (0 : ℂ) * (t : ℂ))).comp_aestronglyMeasurable
    hR.aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂P, ∀ ω ∈ (Set.univ : Set ℝ), ‖F' ω x‖ ≤ ‖R x‖ :=
    Filter.Eventually.of_forall fun x ω _ ↦ by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        show Complex.I * (ω : ℂ) * (R x : ℂ) = ((ω * R x : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h_diff : ∀ᵐ x ∂P, ∀ ω ∈ (Set.univ : Set ℝ), HasDerivAt (F · x) (F' ω x) ω :=
    Filter.Eventually.of_forall fun x ω _ ↦ by
      have h1 := (((hasDerivAt_id ω).ofReal_comp.const_mul Complex.I).mul_const (R x : ℂ)).cexp
      convert h1 using 1
      · rfl
      · change Complex.I * (R x : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (R x : ℂ)) = _
        rw [id_eq]; push_cast; ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    hF_meas hF0_int hF'0_meas h_bound hR.norm h_diff).2
  rwa [show ∫ x, F' 0 x ∂P = Complex.I * Complex.ofReal (∫ x, R x ∂P) from by
    rw [show F' 0 = fun x ↦ Complex.I * (R x : ℂ) from funext fun x ↦ by simp [F'],
      MeasureTheory.integral_const_mul, integral_complex_ofReal]] at hmain

/-- Derivative formula $\Phi_R'(0) = \mathrm{j}\,\mathbb{E}[R]$ for the characteristic function of
an integrable real random variable $R$. -/
theorem deriv_charFunRV_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure P]
    {R : Ω → ℝ} (hR : MeasureTheory.Integrable R P) :
    deriv (charFunRV P R) 0 = Complex.I * Complex.ofReal (∫ x, R x ∂P) :=
  (hasDerivAt_charFunRV_zero P hR).deriv

/-- Mean recovery formula $\mathbb{E}[R] = \mathrm{Re}\bigl(\frac{1}{\mathrm{j}}\Phi_R'(0)\bigr)$
from the derivative of the characteristic function at $\omega = 0$. -/
theorem re_inv_I_mul_deriv_charFunRV_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure P]
    {R : Ω → ℝ} (hR : MeasureTheory.Integrable R P) :
    (Complex.I⁻¹ * deriv (charFunRV P R) 0).re = ∫ x, R x ∂P := by
  rw [deriv_charFunRV_zero P hR, ← mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, one_mul,
    Complex.ofReal_re]

/-- **Characteristic-function mean representation of the sum-rate capacity upper bound**: for any
family of integrable per-user capacity random variables $\{R_k\}_{k=1}^K$ on $(\Omega, P)$,
$\mathbb{E}\bigl[\sum_{k=1}^K R_k\bigr] = \sum_{k=1}^K \mathrm{Re}\bigl(\frac{1}{\mathrm{j}}
\Phi_{R_k}'(0)\bigr)$. -/
theorem integral_sum_eq_sum_re_inv_I_mul_deriv_charFunRV_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure P]
    {K : ℕ} {R : Fin K → Ω → ℝ} (hR : ∀ k : Fin K, MeasureTheory.Integrable (R k) P) :
    ∫ x, (∑ k : Fin K, R k x) ∂P =
      ∑ k : Fin K, (Complex.I⁻¹ * deriv (charFunRV P (R k)) 0).re := by
  rw [MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hR k]
  refine Finset.sum_congr rfl fun k _ ↦ (re_inv_I_mul_deriv_charFunRV_zero P (hR k)).symm

/-- For $\rho_u \ge 0$, $\beta_k \ge 0$, and $m_k > 0$, the single-user capacity upper bound
`userCapacityBound ρ_u β_k · L` is integrable under $\mathrm{Gamma}(m_k, m_k)^{\otimes N}$. -/
theorem integrable_userCapacityBound_gammaMeasure {ρ_u β_k m_k : ℝ}
    (hρ : 0 ≤ ρ_u) (hβ : 0 ≤ β_k) (hm : 0 < m_k) (N L : ℕ) :
    MeasureTheory.Integrable (fun x : Fin N → ℝ ↦ userCapacityBound ρ_u β_k x L)
      (MeasureTheory.Measure.pi fun _ : Fin N ↦ ProbabilityTheory.gammaMeasure m_k m_k) := by
  let γ := ProbabilityTheory.gammaMeasure m_k m_k
  let _ : IsProbabilityMeasure γ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hm hm
  let μpi := MeasureTheory.Measure.pi fun _ : Fin N ↦ γ
  have hmeas : Measurable (fun x : Fin N → ℝ ↦ userCapacityBound ρ_u β_k x L) := by
    simp only [userCapacityBound, topLSum, Real.logb]; fun_prop
  have hcoord : ∀ n : Fin N, Integrable (fun x : Fin N → ℝ ↦ x n) μpi := fun n ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ γ) n).integrable_comp_of_integrable
      ((TauCeti.Probability.memLp_id_gammaMeasure hm hm).integrable one_le_two)
  have hdom : Integrable
      (fun x : Fin N → ℝ ↦ (Real.log 2)⁻¹ * (ρ_u * β_k) * ∑ n : Fin N, x n) μpi :=
    (MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ hcoord n).const_mul _
  have hpos : ∀ᵐ x ∂μpi, ∀ n : Fin N, 0 < x n := ae_all_iff.mpr fun n ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ γ) n).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_pos_gammaMeasure m_k m_k)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [hpos] with x hx
  have hx_nn : ∀ n, 0 ≤ x n := fun n ↦ (hx n).le
  have htop_nn : 0 ≤ topLSum x L := topLSum_nonneg hx_nn L
  have htop_le : topLSum x L ≤ ∑ n : Fin N, x n := by
    rw [topLSum]
    calc ∑ l ∈ Finset.filter (fun l : Fin N ↦ (l : ℕ) < L) Finset.univ, descOrderStat x l
      _ ≤ ∑ l : Fin N, descOrderStat x l := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun l _ _ ↦ by
            rw [descOrderStat_eq_apply_sort_rev]; exact hx_nn _
      _ = ∑ n : Fin N, x n := by
          simp_rw [descOrderStat_eq_apply_sort_rev]
          exact Equiv.sum_comp (Fin.revPerm.trans (Tuple.sort x)) fun n ↦ x n
  have hub_nn : 0 ≤ userCapacityBound ρ_u β_k x L :=
    Real.logb_nonneg one_lt_two (by linarith [mul_nonneg (mul_nonneg hρ hβ) htop_nn])
  rw [Real.norm_of_nonneg hub_nn, userCapacityBound, Real.logb, div_eq_inv_mul]
  have hlog : Real.log (1 + ρ_u * β_k * topLSum x L) ≤ ρ_u * β_k * topLSum x L := by
    have hpos_arg : 0 < 1 + ρ_u * β_k * topLSum x L := by
      linarith [mul_nonneg (mul_nonneg hρ hβ) htop_nn]
    simpa using Real.log_le_sub_one_of_pos hpos_arg
  calc (Real.log 2)⁻¹ * Real.log (1 + ρ_u * β_k * topLSum x L)
    _ ≤ (Real.log 2)⁻¹ * (ρ_u * β_k * topLSum x L) :=
        mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr (Real.log_pos one_lt_two).le)
    _ ≤ (Real.log 2)⁻¹ * (ρ_u * β_k * ∑ n : Fin N, x n) := by gcongr
    _ = (Real.log 2)⁻¹ * (ρ_u * β_k) * ∑ n : Fin N, x n := (mul_assoc _ _ _).symm

/-- Differentiability at $\omega = 0$ of $\Phi_k(\omega)$ with derivative
$\Phi_k'(0) = \mathrm{j}\,\mathbb{E}[\mathcal{R}_k]$ on $\mathrm{Gamma}(m_k, m_k)^{\otimes N}$. -/
theorem hasDerivAt_userCapacityCharFun_zero {ρ_u β_k m_k : ℝ}
    (hρ : 0 ≤ ρ_u) (hβ : 0 ≤ β_k) (hm : 0 < m_k) (N L : ℕ) :
    HasDerivAt (userCapacityCharFun ρ_u β_k m_k N L)
      (Complex.I * Complex.ofReal (∫ x : Fin N → ℝ, userCapacityBound ρ_u β_k x L
        ∂(MeasureTheory.Measure.pi
          fun _ : Fin N ↦ ProbabilityTheory.gammaMeasure m_k m_k))) 0 := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure m_k m_k) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hm hm
  rw [show userCapacityCharFun ρ_u β_k m_k N L = charFunRV
      (MeasureTheory.Measure.pi fun _ : Fin N ↦ ProbabilityTheory.gammaMeasure m_k m_k)
      (fun x ↦ userCapacityBound ρ_u β_k x L) from
    funext (userCapacityCharFun_eq_charFunRV_pi ρ_u β_k m_k N L)]
  exact hasDerivAt_charFunRV_zero _ (integrable_userCapacityBound_gammaMeasure hρ hβ hm N L)

/-- Derivative formula $\Phi_k'(0) = \mathrm{j}\,\mathbb{E}[\mathcal{R}_k]$ on
$\mathrm{Gamma}(m_k, m_k)^{\otimes N}$. -/
theorem deriv_userCapacityCharFun_zero {ρ_u β_k m_k : ℝ}
    (hρ : 0 ≤ ρ_u) (hβ : 0 ≤ β_k) (hm : 0 < m_k) (N L : ℕ) :
    deriv (userCapacityCharFun ρ_u β_k m_k N L) 0 =
      Complex.I * Complex.ofReal (∫ x : Fin N → ℝ, userCapacityBound ρ_u β_k x L
        ∂(MeasureTheory.Measure.pi fun _ : Fin N ↦ ProbabilityTheory.gammaMeasure m_k m_k)) :=
  (hasDerivAt_userCapacityCharFun_zero hρ hβ hm N L).deriv

/-- Single-user mean extraction $\mathbb{E}[\mathcal{R}_k] =
\mathrm{Re}\bigl(\frac{1}{\mathrm{j}}\Phi_k'(0)\bigr)$ on
$\mathrm{Gamma}(m_k, m_k)^{\otimes N}$. -/
theorem re_inv_I_mul_deriv_userCapacityCharFun_zero {ρ_u β_k m_k : ℝ}
    (hρ : 0 ≤ ρ_u) (hβ : 0 ≤ β_k) (hm : 0 < m_k) (N L : ℕ) :
    (Complex.I⁻¹ * deriv (userCapacityCharFun ρ_u β_k m_k N L) 0).re =
      ∫ x : Fin N → ℝ, userCapacityBound ρ_u β_k x L
        ∂(MeasureTheory.Measure.pi fun _ : Fin N ↦ ProbabilityTheory.gammaMeasure m_k m_k) := by
  rw [deriv_userCapacityCharFun_zero hρ hβ hm N L, ← mul_assoc,
    inv_mul_cancel₀ Complex.I_ne_zero, one_mul, Complex.ofReal_re]

/-- Mean of the sum-rate capacity upper bound: for independent Nakagami-$m$ fading power gains
$|h_{n,k}|^2 \sim \mathrm{Gamma}(m_k, m_k)$ across antennas,
$\mathbb{E}\{\mathcal{R}_{\mathrm{u}}\} = \sum_{k=1}^K \mathrm{Re}\bigl(\frac{1}{\mathrm{j}}
\Phi_k'(0)\bigr)$. -/
theorem integral_capacityUpperBound_eq_sum_deriv_userCapacityCharFun {Ω : Type*}
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {K N L : ℕ} {ρ_u : ℝ} (hρ : 0 ≤ ρ_u) {β m : Fin K → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (hm : ∀ k, 0 < m k) {H : Fin N → Fin K → Ω → ℂ}
    (hindep : ∀ k : Fin K, ProbabilityTheory.iIndepFun (fun n ω ↦ Complex.normSq (H n k ω)) P)
    (hH : ∀ (n : Fin N) (k : Fin K), ProbabilityTheory.HasLaw (fun ω ↦ Complex.normSq (H n k ω))
      (ProbabilityTheory.gammaMeasure (m k) (m k)) P) :
    ∫ ω, capacityUpperBound ρ_u (Matrix.of fun i k ↦ H i k ω) β L ∂P =
      ∑ k : Fin K, (Complex.I⁻¹ * deriv (userCapacityCharFun ρ_u (β k) (m k) N L) 0).re := by
  have hlaw : ∀ k : Fin K, ProbabilityTheory.HasLaw (fun ω n ↦ Complex.normSq (H n k ω))
      (MeasureTheory.Measure.pi fun _ : Fin N ↦ ProbabilityTheory.gammaMeasure (m k) (m k)) P :=
    fun k ↦ (hindep k).hasLaw_pi fun n ↦ hH n k
  have hmeas : ∀ k : Fin K, Measurable fun x : Fin N → ℝ ↦ userCapacityBound ρ_u (β k) x L :=
    fun k ↦ by simp only [userCapacityBound, topLSum, Real.logb]; fun_prop
  have hint : ∀ k : Fin K, Integrable (fun ω ↦ userCapacityBound ρ_u (β k)
      (fun n ↦ Complex.normSq (H n k ω)) L) P := fun k ↦
    (hlaw k).integrable_comp (integrable_userCapacityBound_gammaMeasure hρ (hβ k) (hm k) N L)
  have hcf : ∀ k : Fin K, charFunRV P
      (fun ω ↦ userCapacityBound ρ_u (β k) (fun n ↦ Complex.normSq (H n k ω)) L) =
      userCapacityCharFun ρ_u (β k) (m k) N L := fun k ↦ funext fun ω ↦ by
    rw [userCapacityCharFun_eq_charFunRV_pi, charFunRV, charFunRV]
    have hcexp : Measurable fun x : Fin N → ℝ ↦
        Complex.exp (Complex.I * (ω : ℂ) * (userCapacityBound ρ_u (β k) x L : ℂ)) :=
      ((continuous_const.mul Complex.continuous_ofReal).cexp).measurable.comp (hmeas k)
    simpa only [Function.comp_def] using (hlaw k).integral_comp hcexp.aestronglyMeasurable
  rw [show (fun ω ↦ capacityUpperBound ρ_u (Matrix.of fun i k ↦ H i k ω) β L) =
      fun ω ↦ ∑ k : Fin K, userCapacityBound ρ_u (β k) (fun n ↦ Complex.normSq (H n k ω)) L from
      funext fun ω ↦ by simp [capacityUpperBound_def, userChannelGainSq_def],
    integral_sum_eq_sum_re_inv_I_mul_deriv_charFunRV_zero P hint]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hcf k]

end

end Papers.arxiv_2208_04252
