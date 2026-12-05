module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucia Falconi, Augusto Ferrante, Mattia
   Zorzi, "Mean-square consistency of the $f$-truncated $\text{M}^2$-periodogram",
   arXiv:2208.11980, https://arxiv.org/abs/2208.11980. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2208_11980.SampleEstimators

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Applications: Impulse Response Estimation, Graphical Models, and Automotive Radar

Formalizes the three concrete spectral estimation applications from Lucia Falconi, Augusto
Ferrante, and Mattia Zorzi, *Mean-square consistency of the $f$-truncated
$\mathrm{M}^2$-periodogram* (`arXiv:2208.11980`):

1. **Impulse response estimation (`\label{sec:ETFE}`, Subsection 2.1)**: the SISO transfer function
   $G(e^{i\theta})$ (`sisoTransferFunction`), the smoothed Empirical Transfer Function Estimate
   $\hat{G}_1(e^{i\theta}) = \hat{\Phi}_{yu}(e^{i\theta}) / \hat{\Phi}_u(e^{i\theta})$
   (`smoothedETFE`), asymptotic non-vanishing in probability of the denominator under input
   coercivity via Markov/Chebyshev's inequality (`tendsto_prob_norm_ge_half_of_mse_tendsto`,
   `tendsto_prob_smoothedETFE_denom_ne_zero`), and the $\ell^1$ stability and coercivity bounds for
   the translated Runge benchmark impulse response (`rungeImpulseResponse`) and the test low-pass
   filter $H(z) = (z + 0.35)/(z - 0.45)$ (`lowPassImpulseResponse`, `lowPassTransferFunction`).
2. **Learning undirected graphical models (`\label{sec:NET}`, Subsection 2.2)**: the conditional
   dependence graph $\mathcal{G}$ (`graphicalModelGraph`) defined by off-diagonal non-vanishing
   of $\Phi^{-1}(e^{i\theta})$ on $[0, 2\pi)$, the $L^1([0, 2\pi))$ entry norm
   (`spectralEntryL1Norm`) and thresholded inverse-spectrum graph estimator
   (`thresholdedGraphicalModelGraph`), positive definiteness of consistent Hermitian spectral
   estimators under coercivity (`posDef_of_isHermitian_coercive_norm_sub_lt`,
   `tendsto_prob_posDef_of_mse_tendsto`), matrix inversion perturbation bounds under coercivity
   (`frobenius_norm_inv_sub_inv_le_of_coercive`), asymptotic recovery in probability of
   `graphicalModelGraph` from uniform spectral coercivity, known $\|R_k\|$ tail decay, radial
   envelope Markov bounds, and slow-vanishing threshold $g(N) \to 0$
   (`tendsto_prob_support_recovery_of_threshold`, `exists_threshold_tendsto_prob_support_recovery`,
   `polyTailBound`, Remark on lines 413–423), and the 5-node rational Cholesky benchmark
   $\Phi^{-1} = W^{-*} W^{-1}$ (`benchmarkWInv`, `benchmarkPhiInv`) realizing Figure
   `\label{fig:network}`.
3. **Automotive target parameter estimation (`\label{sec:RAD}`, Subsection 3.1)**: the 3D radar
   power spectral density $\Phi(e^{i\theta}) = |1 - \langle \alpha, e^{-i\theta}\rangle|^{-2} +
   \lambda^2$ (`radarSpectrum`) and proof that $\Phi$ achieves its strict global maximum on
   $\mathbb{T}^3 = [0, 2\pi)^3$ uniquely at the true target frequency vector
   $\omega = (\omega_1, \omega_2, \omega_3)$ (`radarSpectrum_le_peak`,
   `radarSpectrum_eq_peak_iff`).

## Main declarations

- `Papers.«arxiv-2208.11980».sisoTransferFunction`, `Papers.«arxiv-2208.11980».smoothedETFE`,
  `Papers.«arxiv-2208.11980».tendsto_prob_norm_ge_half_of_mse_tendsto`,
  `Papers.«arxiv-2208.11980».tendsto_prob_smoothedETFE_denom_ne_zero`,
  `Papers.«arxiv-2208.11980».rungeImpulseResponse`,
  `Papers.«arxiv-2208.11980».rungeImpulseResponse_pos`,
  `Papers.«arxiv-2208.11980».summable_norm_rungeImpulseResponse`,
  `Papers.«arxiv-2208.11980».lowPassImpulseResponse`,
  `Papers.«arxiv-2208.11980».lowPassTransferFunction`,
  `Papers.«arxiv-2208.11980».summable_norm_lowPassImpulseResponse`,
  `Papers.«arxiv-2208.11980».lowPassTransferFunction_norm_sq_ge`.
- `Papers.«arxiv-2208.11980».graphicalModelGraph`,
  `Papers.«arxiv-2208.11980».graphicalModelGraph_adj_iff_of_isHermitian`,
  `Papers.«arxiv-2208.11980».spectralEntryL1Norm`,
  `Papers.«arxiv-2208.11980».thresholdedGraphicalModelGraph`,
  `Papers.«arxiv-2208.11980».thresholdedGraphicalModelGraph_adj_iff_of_isHermitian`,
  `Papers.«arxiv-2208.11980».graphicalModelGraph_adj_iff_spectralEntryL1Norm_pos`,
  `Papers.«arxiv-2208.11980».posDef_of_isHermitian_coercive_norm_sub_lt`,
  `Papers.«arxiv-2208.11980».tendsto_prob_posDef_of_mse_tendsto`,
  `Papers.«arxiv-2208.11980».tendsto_prob_posDef_complexBiasedPeriodogram`,
  `Papers.«arxiv-2208.11980».isUnit_of_coercive`,
  `Papers.«arxiv-2208.11980».frobenius_norm_inv_le_of_coercive`,
  `Papers.«arxiv-2208.11980».frobenius_norm_inv_sub_inv_le_of_coercive`,
  `Papers.«arxiv-2208.11980».tendsto_prob_support_recovery_of_threshold`,
  `Papers.«arxiv-2208.11980».exists_threshold_tendsto_prob_support_recovery`,
  `Papers.«arxiv-2208.11980».polyTailBound`,
  `Papers.«arxiv-2208.11980».summable_and_tail_le_polyTailBound_of_rpow_decay`,
  `Papers.«arxiv-2208.11980».tendsto_polyTailBound_zero`,
  `Papers.«arxiv-2208.11980».benchmarkWInv`, `Papers.«arxiv-2208.11980».benchmarkPhiInv`,
  `Papers.«arxiv-2208.11980».isHermitian_benchmarkPhiInv`,
  `Papers.«arxiv-2208.11980».benchmarkPhiInv_adj_iff`.
- `Papers.«arxiv-2208.11980».radarSpectrum`, `Papers.«arxiv-2208.11980».radarSpectrum_le_peak`,
  `Papers.«arxiv-2208.11980».radarSpectrum_eq_peak_iff`.

## Source correspondence

- `consistency.tex` (`arXiv:2208.11980`):
  - Subsection 2.1 (`\label{sec:ETFE}`, lines 297–364), `\eqref{eq:etfe_G1}`:
    `sisoTransferFunction`, `smoothedETFE`, `tendsto_prob_norm_ge_half_of_mse_tendsto`,
    `tendsto_prob_smoothedETFE_denom_ne_zero`, `rungeImpulseResponse`,
    `lowPassImpulseResponse`, `lowPassTransferFunction`.
  - Subsection 2.2 (`\label{sec:NET}`, lines 367–451), Remark 3 (lines 413–423), and Figure
    `\label{fig:network}` (lines 427–437): `graphicalModelGraph`, `spectralEntryL1Norm`,
    `thresholdedGraphicalModelGraph`, `graphicalModelGraph_adj_iff_spectralEntryL1Norm_pos`,
    `posDef_of_isHermitian_coercive_norm_sub_lt`, `tendsto_prob_posDef_of_mse_tendsto`,
    `isUnit_of_coercive`, `frobenius_norm_inv_le_of_coercive`,
    `frobenius_norm_inv_sub_inv_le_of_coercive`, `tendsto_prob_support_recovery_of_threshold`,
    `exists_threshold_tendsto_prob_support_recovery`, `polyTailBound`,
    `summable_and_tail_le_polyTailBound_of_rpow_decay`, `tendsto_polyTailBound_zero`,
    `benchmarkWInv`, `benchmarkPhiInv`, `benchmarkPhiInv_adj_iff`.
  - Subsection 3.1 (`\label{sec:RAD}`, lines 692–760), `\eqref{eq:radar_AR}`:
    `radarSpectrum`, `radarSpectrum_le_peak`, `radarSpectrum_eq_peak_iff`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Matrix Matrix.Norms.Frobenius
  NNReal Topology

namespace Papers.arxiv_2208_11980

/-! ### 1. Probability Helpers via Markov/Chebyshev's Inequality -/

section ProbabilityHelpers

private lemma prob_ge_le_integral_sq_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hint : Integrable (fun ω ↦ (X ω) ^ 2) P) {δ : ℝ} (hδ : 0 < δ) :
    (P {ω | δ ≤ X ω}).toReal ≤ (∫ ω, (X ω) ^ 2 ∂P) / δ ^ 2 := by
  let f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal ((X ω) ^ 2)
  let ε : ℝ≥0∞ := ENNReal.ofReal (δ ^ 2)
  have hε0 : ε ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hδ)).ne'
  have hεtop : ε ≠ ∞ := ENNReal.ofReal_ne_top
  have hsub : {ω | δ ≤ X ω} ⊆ {ω | ε ≤ f ω} := fun ω hω ↦
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hδ.le hω 2)
  have hmarkov : P {ω | δ ≤ X ω} ≤ (∫⁻ ω, f ω ∂P) / ε :=
    (measure_mono hsub).trans
      (MeasureTheory.meas_ge_le_lintegral_div hint.aemeasurable.ennreal_ofReal hε0 hεtop)
  have hlint : ∫⁻ ω, f ω ∂P = ENNReal.ofReal (∫ ω, (X ω) ^ 2 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ω ↦ sq_nonneg (X ω))).symm
  rw [hlint, ← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hδ)] at hmarkov
  have hnn : 0 ≤ (∫ ω, (X ω) ^ 2 ∂P) / δ ^ 2 :=
    div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov).trans_eq (ENNReal.toReal_ofReal hnn)

private lemma tendsto_prob_ge_zero_of_mse_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hint : ∀ N, Integrable (fun ω ↦ (X N ω) ^ 2) P)
    (hmse : Tendsto (fun N ↦ ∫ ω, (X N ω) ^ 2 ∂P) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N ↦ (P {ω | δ ≤ X N ω}).toReal) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hmse.div_const (δ ^ 2)) ?_ ?_
  · exact Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
  · exact Filter.Eventually.of_forall fun N ↦ prob_ge_le_integral_sq_div (hint N) hδ

private lemma prob_toReal_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : Set Ω) : (P s).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P) (s := s))

private lemma tendsto_prob_one_of_compl_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Set Ω}
    (hcompl : Tendsto (fun N ↦ (P (A N)ᶜ).toReal) atTop (𝓝 0)) :
    Tendsto (fun N ↦ (P (A N)).toReal) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hcompl) tendsto_const_nhds ?_ ?_
  · refine Filter.Eventually.of_forall fun N ↦ ?_
    have huniv : (P Set.univ).toReal ≤ (P (A N)).toReal + (P (A N)ᶜ).toReal := by
      have hu : P Set.univ ≤ P (A N) + P (A N)ᶜ := by
        simpa [Set.union_compl_self] using measure_union_le (μ := P) (A N) (A N)ᶜ
      have hfin : P (A N) + P (A N)ᶜ ≠ ∞ :=
        ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩
      exact (ENNReal.toReal_mono hfin hu).trans_eq (ENNReal.toReal_add (measure_ne_top P _)
        (measure_ne_top P _))
    simp only [measure_univ, ENNReal.toReal_one] at huniv
    linarith
  · exact Filter.Eventually.of_forall fun N ↦ prob_toReal_le_one P (A N)

private lemma frobenius_norm_finOne (A : Matrix (Fin 1) (Fin 1) ℂ) : ‖A‖ = ‖A 0 0‖ := by
  rw [Matrix.frobenius_norm_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_div]
  exact Real.rpow_rpow_inv (norm_nonneg (A 0 0)) (two_ne_zero (α := ℝ))

end ProbabilityHelpers

/-! ### 2. Subsection 2.1: Impulse Response Estimation (`\label{sec:ETFE}`) -/

section ETFE

/-- Frequency-domain transfer function $G(e^{i\theta}) = \sum_{\sigma \in \mathbb{Z}}
g(\sigma) e^{-i \sigma \theta}$ of a SISO system with real impulse response `g`. -/
noncomputable def sisoTransferFunction (g : ℤ → ℝ) (θ : ℝ) : ℂ :=
  ∑' σ : ℤ, (g σ : ℂ) * Complex.exp (-Complex.I * ((σ : ℝ) * θ : ℝ))

/-- Definitional unfolding of `sisoTransferFunction`. -/
theorem sisoTransferFunction_def (g : ℤ → ℝ) (θ : ℝ) :
    sisoTransferFunction g θ =
      ∑' σ : ℤ, (g σ : ℂ) * Complex.exp (-Complex.I * ((σ : ℝ) * θ : ℝ)) := rfl

/-- Smoothed Empirical Transfer Function Estimate (`\eqref{eq:etfe_G1}`):
$\hat{G}_1(e^{i\theta}) = \hat{\Phi}_{yu}(e^{i\theta}) / \hat{\Phi}_u(e^{i\theta})$. -/
noncomputable def smoothedETFE (Phi_yu Phi_u : ℂ) : ℂ := Phi_yu / Phi_u

/-- Definitional unfolding of `smoothedETFE`. -/
theorem smoothedETFE_def (Phi_yu Phi_u : ℂ) : smoothedETFE Phi_yu Phi_u = Phi_yu / Phi_u := rfl

/-- If `c > 0`, `c ≤ ‖Phi_u‖`, and `PhiHat N` is mean-square consistent for `Phi_u`, then
`ℙ(‖PhiHat N‖ ≥ c / 2) → 1` as `N → ∞`. -/
theorem tendsto_prob_norm_ge_half_of_mse_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c)
    {Phi_u : Matrix (Fin 1) (Fin 1) ℂ} (hPhi : c ≤ ‖Phi_u‖)
    {PhiHat : ℕ → Ω → Matrix (Fin 1) (Fin 1) ℂ}
    (hint : ∀ N, Integrable (fun ω ↦ ‖Phi_u - PhiHat N ω‖ ^ 2) P)
    (hmse : Tendsto (fun N ↦ ∫ ω, ‖Phi_u - PhiHat N ω‖ ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun N ↦ (P {ω | c / 2 ≤ ‖PhiHat N ω‖}).toReal) atTop (𝓝 1) := by
  refine tendsto_prob_one_of_compl_tendsto_zero ?_
  have hzero := tendsto_prob_ge_zero_of_mse_tendsto hint hmse (half_pos hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (Filter.Eventually.of_forall fun N ↦ ?_)
  refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω hω ↦ ?_)
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
  have htri : ‖Phi_u‖ ≤ ‖Phi_u - PhiHat N ω‖ + ‖PhiHat N ω‖ := by
    simpa using norm_add_le (Phi_u - PhiHat N ω) (PhiHat N ω)
  linarith

/-- Under input spectral coercivity (`0 < ‖Phi_u 0 0‖`), mean-square consistency of `PhiHat`
implies that the smoothed ETFE denominator `PhiHat N ω 0 0` is nonzero with probability
tending to `1` as `N → ∞` (Subsection `\label{sec:ETFE}`, line 315). -/
theorem tendsto_prob_smoothedETFE_denom_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Phi_u : Matrix (Fin 1) (Fin 1) ℂ} (hPhi0 : 0 < ‖Phi_u 0 0‖)
    {PhiHat : ℕ → Ω → Matrix (Fin 1) (Fin 1) ℂ}
    (hint : ∀ N, Integrable (fun ω ↦ ‖Phi_u - PhiHat N ω‖ ^ 2) P)
    (hmse : Tendsto (fun N ↦ ∫ ω, ‖Phi_u - PhiHat N ω‖ ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun N ↦ (P {ω | PhiHat N ω 0 0 ≠ 0}).toReal) atTop (𝓝 1) := by
  have hc : 0 < ‖Phi_u‖ := by rwa [frobenius_norm_finOne]
  have hhalf := tendsto_prob_norm_ge_half_of_mse_tendsto hc le_rfl hint hmse
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hhalf tendsto_const_nhds
    (Filter.Eventually.of_forall fun N ↦ ?_)
    (Filter.Eventually.of_forall fun N ↦ prob_toReal_le_one P _)
  refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  intro h0
  have hfn := frobenius_norm_finOne (PhiHat N ω)
  rw [hfn, h0, norm_zero] at hω
  linarith [half_pos hc]

/-- Translated and scaled Runge benchmark impulse response (Subsection `\label{sec:ETFE}`,
line 319): $g(t) = (1 + 25 ((t - 20)/20)^2)^{-1}$ for $t \ge 0$ and $0$ for $t < 0$. -/
noncomputable def rungeImpulseResponse (t : ℤ) : ℝ :=
  if 0 ≤ t then (1 + 25 * (((t : ℝ) - 20) / 20) ^ 2)⁻¹ else 0

/-- Definitional unfolding of `rungeImpulseResponse`. -/
theorem rungeImpulseResponse_def (t : ℤ) :
    rungeImpulseResponse t =
      if 0 ≤ t then (1 + 25 * (((t : ℝ) - 20) / 20) ^ 2)⁻¹ else 0 := rfl

/-- Evaluation of `rungeImpulseResponse` at nonnegative lags. -/
@[simp, grind =]
theorem rungeImpulseResponse_apply_of_nonneg {t : ℤ} (ht : 0 ≤ t) :
    rungeImpulseResponse t = (1 + 25 * (((t : ℝ) - 20) / 20) ^ 2)⁻¹ := by
  simp [rungeImpulseResponse_def, ht]

/-- Evaluation of `rungeImpulseResponse` at negative lags. -/
@[simp, grind =]
theorem rungeImpulseResponse_apply_of_neg {t : ℤ} (ht : t < 0) :
    rungeImpulseResponse t = 0 := by
  simp [rungeImpulseResponse_def, ht.not_ge]

/-- `rungeImpulseResponse` is strictly positive for all `0 ≤ t`. -/
theorem rungeImpulseResponse_pos {t : ℤ} (ht : 0 ≤ t) : 0 < rungeImpulseResponse t := by
  rw [rungeImpulseResponse_apply_of_nonneg ht]
  positivity

/-- `rungeImpulseResponse` is nonnegative everywhere. -/
theorem rungeImpulseResponse_nonneg (t : ℤ) : 0 ≤ rungeImpulseResponse t := by
  by_cases ht : 0 ≤ t
  · exact (rungeImpulseResponse_pos ht).le
  · rw [rungeImpulseResponse_apply_of_neg (not_le.mp ht)]

/-- The translated Runge benchmark impulse response belongs to $\ell^1(\mathbb{Z})$. -/
theorem summable_norm_rungeImpulseResponse :
    Summable (fun t : ℤ ↦ ‖rungeImpulseResponse t‖) := by
  rw [← (Nat.cast_injective (R := ℤ)).summable_iff fun t ht ↦ by
    have hlt : t < 0 := not_le.mp fun h0 ↦
      let ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
      ht ⟨n, hn.symm⟩
    simp [rungeImpulseResponse_apply_of_neg hlt], ← summable_nat_add_iff 40]
  have hp : Summable (fun n : ℕ ↦ (64 : ℝ) * (1 / ((n + 40 : ℕ) : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective
      (add_left_injective 40)).mul_left 64
  refine hp.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have hn0 : (0 : ℤ) ≤ ((n + 40 : ℕ) : ℤ) := Int.natCast_nonneg _
  rw [Function.comp_apply, Real.norm_of_nonneg (rungeImpulseResponse_nonneg _),
    rungeImpulseResponse_apply_of_nonneg hn0]
  have hx : (40 : ℝ) ≤ ((n + 40 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 40 n
  have hpos : (0 : ℝ) < ((n + 40 : ℕ) : ℝ) := by linarith
  have hden : ((n + 40 : ℕ) : ℝ) ^ 2 / 64 ≤
      1 + 25 * ((((n + 40 : ℕ) : ℝ) - 20) / 20) ^ 2 := by nlinarith
  calc (1 + 25 * ((((n + 40 : ℕ) : ℝ) - 20) / 20) ^ 2)⁻¹
      ≤ (((n + 40 : ℕ) : ℝ) ^ 2 / 64)⁻¹ := inv_anti₀ (by positivity) hden
    _ = 64 * (1 / ((n + 40 : ℕ) : ℝ) ^ 2) := by field_simp

/-- Impulse response of the causal low-pass test filter $H(z) = \frac{z + 0.35}{z - 0.45}
= 1 + \sum_{t=1}^\infty \frac{4}{5}\left(\frac{9}{20}\right)^{t-1} z^{-t}$
(Subsection `\label{sec:ETFE}`, line 322). -/
noncomputable def lowPassImpulseResponse (t : ℤ) : ℝ :=
  if t < 0 then 0 else if t = 0 then 1 else (4 / 5 : ℝ) * (9 / 20 : ℝ) ^ (t.toNat - 1)

/-- Definitional unfolding of `lowPassImpulseResponse`. -/
theorem lowPassImpulseResponse_def (t : ℤ) :
    lowPassImpulseResponse t =
      if t < 0 then 0 else if t = 0 then 1 else (4 / 5 : ℝ) * (9 / 20 : ℝ) ^ (t.toNat - 1) :=
  rfl

/-- Frequency response $H(e^{i\theta}) = \frac{e^{i\theta} + 7/20}{e^{i\theta} - 9/20}$ of the
low-pass test filter in Subsection `\label{sec:ETFE}`. -/
noncomputable def lowPassTransferFunction (θ : ℝ) : ℂ :=
  (Complex.exp (Complex.I * θ) + 7 / 20) / (Complex.exp (Complex.I * θ) - 9 / 20)

/-- Definitional unfolding of `lowPassTransferFunction`. -/
theorem lowPassTransferFunction_def (θ : ℝ) :
    lowPassTransferFunction θ =
      (Complex.exp (Complex.I * θ) + 7 / 20) / (Complex.exp (Complex.I * θ) - 9 / 20) := rfl

/-- The low-pass test filter impulse response is $\ell^1$-summable on $\mathbb{Z}$. -/
theorem summable_norm_lowPassImpulseResponse :
    Summable (fun t : ℤ ↦ ‖lowPassImpulseResponse t‖) := by
  rw [← (Nat.cast_injective (R := ℤ)).summable_iff fun t ht ↦ by
    have hlt : t < 0 := not_le.mp fun h0 ↦
      let ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
      ht ⟨n, hn.symm⟩
    simp [lowPassImpulseResponse_def, hlt]]
  have hgeom : Summable (fun n : ℕ ↦ (16 / 9 : ℝ) * (9 / 20 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (16 / 9)
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rcases n with _ | n
  · simp [lowPassImpulseResponse_def]
    norm_num
  · have hpos : ¬ ((n + 1 : ℕ) : ℤ) < 0 := by omega
    have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
    simp only [Function.comp_apply, lowPassImpulseResponse_def, hpos, ↓reduceIte, hne,
      Int.toNat_natCast, Nat.add_sub_cancel]
    rw [Real.norm_of_nonneg (by positivity), pow_succ']
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 20) n]

/-- Coercivity lower bound $\frac{169}{841} = (13/29)^2 \le |H(e^{i\theta})|^2$ for the
low-pass test filter across all frequencies $\theta \in \mathbb{R}$. -/
theorem lowPassTransferFunction_norm_sq_ge (θ : ℝ) :
    (13 / 29 : ℝ) ^ 2 ≤ ‖lowPassTransferFunction θ‖ ^ 2 := by
  have hexp : ‖Complex.exp (Complex.I * θ)‖ = 1 := by simp
  have hnum_c : ‖(7 / 20 : ℂ)‖ = 7 / 20 := by
    norm_cast
    norm_num
  have hden_c : ‖(9 / 20 : ℂ)‖ = 9 / 20 := by
    norm_cast
    norm_num
  have hnum : (13 / 20 : ℝ) ≤ ‖Complex.exp (Complex.I * θ) + 7 / 20‖ := by
    have h1 := norm_sub_norm_le (Complex.exp (Complex.I * θ)) (-(7 / 20 : ℂ))
    simp only [sub_neg_eq_add, norm_neg, hexp, hnum_c] at h1
    linarith
  have hden_le : ‖Complex.exp (Complex.I * θ) - 9 / 20‖ ≤ 29 / 20 := by
    calc ‖Complex.exp (Complex.I * θ) - 9 / 20‖
        ≤ ‖Complex.exp (Complex.I * θ)‖ + ‖(9 / 20 : ℂ)‖ := norm_sub_le _ _
      _ = 29 / 20 := by rw [hexp, hden_c]; norm_num
  have hden_pos : 0 < ‖Complex.exp (Complex.I * θ) - 9 / 20‖ := by
    have h1 := norm_sub_norm_le (Complex.exp (Complex.I * θ)) (9 / 20 : ℂ)
    rw [hexp, hden_c] at h1
    linarith
  have hquo : (13 / 29 : ℝ) ≤ ‖lowPassTransferFunction θ‖ := by
    rw [lowPassTransferFunction_def, norm_div]
    calc (13 / 29 : ℝ) = (13 / 20) / (29 / 20) := by norm_num
      _ ≤ ‖Complex.exp (Complex.I * θ) + 7 / 20‖ / (29 / 20) :=
          div_le_div_of_nonneg_right hnum (by norm_num)
      _ ≤ ‖Complex.exp (Complex.I * θ) + 7 / 20‖ /
            ‖Complex.exp (Complex.I * θ) - 9 / 20‖ :=
          div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
  exact pow_le_pow_left₀ (by norm_num) hquo 2

/-- Strict positivity $0 < |H(e^{i\theta})|$ for all $\theta \in \mathbb{R}$. -/
theorem lowPassTransferFunction_norm_pos (θ : ℝ) : 0 < ‖lowPassTransferFunction θ‖ := by
  have hsq := lowPassTransferFunction_norm_sq_ge θ
  nlinarith [norm_nonneg (lowPassTransferFunction θ)]

end ETFE

/-! ### 3. Subsection 2.2: Learning Undirected Graphical Models (`\label{sec:NET}`) -/

section GraphicalModels

/-- Undirected conditional-dependence graph associated with an inverse spectral density
`PhiInv : ℝ → Matrix (Fin m) (Fin m) ℂ` on `[0, 2π)`: distinct nodes `i` and `j` are adjacent
if and only if `PhiInv θ i j ≠ 0` or `PhiInv θ j i ≠ 0` for some `θ ∈ [0, 2π)`
(Subsection `\label{sec:NET}`, line 370). -/
def graphicalModelGraph {m : ℕ} (PhiInv : ℝ → Matrix (Fin m) (Fin m) ℂ) :
    SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
    PhiInv θ i j ≠ 0 ∨ PhiInv θ j i ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨θ, hθ, hor⟩ := h.2; ⟨θ, hθ, hor.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional adjacency characterization for `graphicalModelGraph`. -/
theorem graphicalModelGraph_adj_iff {m : ℕ} (PhiInv : ℝ → Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin m) :
    (graphicalModelGraph PhiInv).Adj i j ↔
      i ≠ j ∧ ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), PhiInv θ i j ≠ 0 ∨ PhiInv θ j i ≠ 0 :=
  Iff.rfl

/-- When `PhiInv θ` is Hermitian for every `θ`, `(graphicalModelGraph PhiInv).Adj i j` holds if
and only if `i ≠ j` and `∃ θ ∈ [0, 2π), PhiInv θ i j ≠ 0`. -/
theorem graphicalModelGraph_adj_iff_of_isHermitian {m : ℕ}
    {PhiInv : ℝ → Matrix (Fin m) (Fin m) ℂ} (hHerm : ∀ θ, (PhiInv θ).IsHermitian)
    (i j : Fin m) :
    (graphicalModelGraph PhiInv).Adj i j ↔
      i ≠ j ∧ ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), PhiInv θ i j ≠ 0 := by
  rw [graphicalModelGraph_adj_iff]
  refine and_congr_right fun _ ↦ exists_congr fun θ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun hor ↦ hor.elim id fun hji h0 ↦ hji ?_, Or.inl⟩
  have h := congr_fun (congr_fun (hHerm θ) j) i
  simp only [Matrix.conjTranspose_apply, Complex.star_def, h0, map_zero] at h
  exact h.symm

private lemma hermitian_dotProduct_mulVec_im_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) (v : Fin m → ℂ) : (star v ⬝ᵥ (A *ᵥ v)).im = 0 := by
  have hconj : star (star v ⬝ᵥ (A *ᵥ v)) = star v ⬝ᵥ (A *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, map_sum, map_mul,
      starRingEnd_self_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : (starRingEnd ℂ) (A i j) = A j i := hA.apply j i
    rw [hij]
    ring
  exact Complex.conj_eq_iff_im.mp hconj

private lemma norm_dotProduct_mulVec_le_frobenius {m : ℕ} (E : Matrix (Fin m) (Fin m) ℂ)
    (v : Fin m → ℂ) : ‖star v ⬝ᵥ (E *ᵥ v)‖ ≤ ‖E‖ * ∑ i : Fin m, ‖v i‖ ^ 2 := by
  set S : ℝ := ∑ i : Fin m, ‖v i‖ ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_le : ‖star v ⬝ᵥ (E *ᵥ v)‖ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖E i j‖ * (‖v i‖ * ‖v j‖) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, norm_mul, norm_star]
    exact le_of_eq (by ring)
  refine hsum_le.trans ?_
  refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    (mul_nonneg (norm_nonneg E) hS0)).mp ?_
  rw [mul_pow, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin m))
    (fun p ↦ ‖E p.1 p.2‖) (fun p ↦ ‖v p.1‖ * ‖v p.2‖)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hcs
  have hv_sq : ∑ i : Fin m, ∑ j : Fin m, (‖v i‖ * ‖v j‖) ^ 2 = S ^ 2 := by
    simp_rw [mul_pow, ← Finset.sum_mul_sum, ← sq, S]
  rwa [hv_sq] at hcs

/-- If `Phi : Matrix (Fin m) (Fin m) ℂ` is Hermitian and coercive with constant `c > 0`, and
`PhiHat` is Hermitian with Frobenius distance `‖Phi - PhiHat‖ < c / 2`, then `PhiHat` is
positive definite (Subsection `\label{sec:NET}`, line 381). -/
theorem posDef_of_isHermitian_coercive_norm_sub_lt {m : ℕ}
    {Phi PhiHat : Matrix (Fin m) (Fin m) ℂ} (hPhi : Phi.IsHermitian)
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : Fin m → ℂ, c * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (Phi *ᵥ v)).re)
    (hPhiHat : PhiHat.IsHermitian) (hdist : ‖Phi - PhiHat‖ < c / 2) :
    PhiHat.PosDef := by
  let _ := hPhi
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hPhiHat fun v hv ↦ ?_
  have him : (star v ⬝ᵥ (PhiHat *ᵥ v)).im = 0 := hermitian_dotProduct_mulVec_im_zero hPhiHat v
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  set S : ℝ := ∑ i : Fin m, ‖v i‖ ^ 2
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi₀))
      (Finset.single_le_sum (f := fun i ↦ ‖v i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  have hdiff : star v ⬝ᵥ ((Phi - PhiHat) *ᵥ v) =
      star v ⬝ᵥ (Phi *ᵥ v) - star v ⬝ᵥ (PhiHat *ᵥ v) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
  have hre_diff : (star v ⬝ᵥ (Phi *ᵥ v)).re - (star v ⬝ᵥ (PhiHat *ᵥ v)).re ≤
      ‖Phi - PhiHat‖ * S := by
    have hsub : (star v ⬝ᵥ (Phi *ᵥ v)).re - (star v ⬝ᵥ (PhiHat *ᵥ v)).re =
        (star v ⬝ᵥ ((Phi - PhiHat) *ᵥ v)).re := by
      rw [hdiff, Complex.sub_re]
    rw [hsub]
    exact (Complex.re_le_norm _).trans (norm_dotProduct_mulVec_le_frobenius (Phi - PhiHat) v)
  have herr_lt : ‖Phi - PhiHat‖ * S < (c / 2) * S := mul_lt_mul_of_pos_right hdist hS_pos
  have hre_pos : 0 < (star v ⬝ᵥ (PhiHat *ᵥ v)).re := by
    have hcS := hcoerc v
    have hhalf_pos : 0 < (c / 2) * S := mul_pos (half_pos hc) hS_pos
    linarith
  exact Complex.lt_def.mpr ⟨hre_pos, him.symm⟩

/-- If `Phi` is Hermitian and coercive (`c > 0`) and `PhiHat N` is Hermitian and mean-square
consistent for `Phi`, then `ℙ((PhiHat N).PosDef) → 1` as `N → ∞`
(Subsection `\label{sec:NET}`, line 381). -/
theorem tendsto_prob_posDef_of_mse_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {Phi : Matrix (Fin m) (Fin m) ℂ}
    (hPhi : Phi.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : Fin m → ℂ, c * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (Phi *ᵥ v)).re)
    {PhiHat : ℕ → Ω → Matrix (Fin m) (Fin m) ℂ}
    (hPhiHat : ∀ N ω, (PhiHat N ω).IsHermitian)
    (hint : ∀ N, Integrable (fun ω ↦ ‖Phi - PhiHat N ω‖ ^ 2) P)
    (hmse : Tendsto (fun N ↦ ∫ ω, ‖Phi - PhiHat N ω‖ ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun N ↦ (P {ω | (PhiHat N ω).PosDef}).toReal) atTop (𝓝 1) := by
  refine tendsto_prob_one_of_compl_tendsto_zero ?_
  have hzero := tendsto_prob_ge_zero_of_mse_tendsto hint hmse (half_pos hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (Filter.Eventually.of_forall fun N ↦ ?_)
  refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω hω ↦ ?_)
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt
  push Not at hlt
  exact hω (posDef_of_isHermitian_coercive_norm_sub_lt hPhi hc hcoerc (hPhiHat N ω) hlt)

/-- Direct specialization of `tendsto_prob_posDef_of_mse_tendsto` to the complex biased
$f$-truncated $\mathrm{M}^2$-periodogram `complexBiasedPeriodogram`, using its unconditional
Hermitian property `isHermitian_complexBiasedPeriodogram`. -/
theorem tendsto_prob_posDef_complexBiasedPeriodogram {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d m : ℕ}
    (y : (Fin d → ℤ) → Ω → Fin m → ℂ) (f : ℕ → ℕ) (θ : Fin d → ℝ)
    {Phi : Matrix (Fin m) (Fin m) ℂ} (hPhi : Phi.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : Fin m → ℂ, c * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (Phi *ᵥ v)).re)
    (hint : ∀ N, Integrable (fun ω ↦ ‖Phi - complexBiasedPeriodogram y (f N) N θ ω‖ ^ 2) P)
    (hmse : Tendsto (fun N ↦ ∫ ω, ‖Phi - complexBiasedPeriodogram y (f N) N θ ω‖ ^ 2 ∂P)
      atTop (𝓝 0)) :
    Tendsto (fun N ↦ (P {ω | (complexBiasedPeriodogram y (f N) N θ ω).PosDef}).toReal)
      atTop (𝓝 1) :=
  tendsto_prob_posDef_of_mse_tendsto hPhi hc hcoerc
    (fun N ω ↦ isHermitian_complexBiasedPeriodogram y (f N) N θ ω) hint hmse

/-- `L¹([0, 2π))` function norm `∫_{0}^{2π} ‖PhiInv θ i j‖ dθ` of the `(i, j)`-entry of a
matrix-valued frequency function on `[0, 2π)` (`consistency.tex`, lines 218 and 374). -/
noncomputable def spectralEntryL1Norm {m : ℕ}
    (PhiInv : ℝ → Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) : ℝ :=
  ∫ θ in Set.Ico (0 : ℝ) (2 * Real.pi), ‖PhiInv θ i j‖

/-- Definitional unfolding of `spectralEntryL1Norm`. -/
theorem spectralEntryL1Norm_def {m : ℕ}
    (PhiInv : ℝ → Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    spectralEntryL1Norm PhiInv i j =
      ∫ θ in Set.Ico (0 : ℝ) (2 * Real.pi), ‖PhiInv θ i j‖ := rfl

/-- Nonnegativity of `spectralEntryL1Norm`. -/
theorem spectralEntryL1Norm_nonneg {m : ℕ}
    (PhiInv : ℝ → Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    0 ≤ spectralEntryL1Norm PhiInv i j :=
  integral_nonneg fun _ ↦ norm_nonneg _

/-- Estimated undirected graphical model obtained by thresholding the `L¹([0, 2π))` entry norms
of an estimated inverse spectrum `PhiInvHat` at level `c` (`consistency.tex`, line 374). -/
noncomputable def thresholdedGraphicalModelGraph {m : ℕ}
    (PhiInvHat : ℝ → Matrix (Fin m) (Fin m) ℂ) (c : ℝ) : SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧
    (c ≤ spectralEntryL1Norm PhiInvHat i j ∨ c ≤ spectralEntryL1Norm PhiInvHat j i)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional adjacency characterization for `thresholdedGraphicalModelGraph`. -/
theorem thresholdedGraphicalModelGraph_adj_iff {m : ℕ}
    (PhiInvHat : ℝ → Matrix (Fin m) (Fin m) ℂ) (c : ℝ) (i j : Fin m) :
    (thresholdedGraphicalModelGraph PhiInvHat c).Adj i j ↔
      i ≠ j ∧
        (c ≤ spectralEntryL1Norm PhiInvHat i j ∨ c ≤ spectralEntryL1Norm PhiInvHat j i) :=
  Iff.rfl

/-- Symmetry of `spectralEntryL1Norm` when `PhiInv θ` is pointwise Hermitian. -/
theorem spectralEntryL1Norm_symm_of_isHermitian {m : ℕ}
    {PhiInv : ℝ → Matrix (Fin m) (Fin m) ℂ} (hHerm : ∀ θ, (PhiInv θ).IsHermitian)
    (i j : Fin m) :
    spectralEntryL1Norm PhiInv j i = spectralEntryL1Norm PhiInv i j := by
  simp only [spectralEntryL1Norm_def]
  congr 1 with θ
  have h := congr_fun (congr_fun (hHerm θ) i) j
  simp only [Matrix.conjTranspose_apply] at h
  rw [← h, norm_star]

/-- When `PhiInvHat θ` is pointwise Hermitian, adjacency in
`thresholdedGraphicalModelGraph PhiInvHat c` holds iff `i ≠ j` and
`c ≤ spectralEntryL1Norm PhiInvHat i j` (`line 374`). -/
theorem thresholdedGraphicalModelGraph_adj_iff_of_isHermitian {m : ℕ}
    {PhiInvHat : ℝ → Matrix (Fin m) (Fin m) ℂ} (hHerm : ∀ θ, (PhiInvHat θ).IsHermitian)
    (c : ℝ) (i j : Fin m) :
    (thresholdedGraphicalModelGraph PhiInvHat c).Adj i j ↔
      i ≠ j ∧ c ≤ spectralEntryL1Norm PhiInvHat i j := by
  rw [thresholdedGraphicalModelGraph_adj_iff, spectralEntryL1Norm_symm_of_isHermitian hHerm i j,
    or_self]

private lemma continuous_integrableOn_Ico {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntegrableOn f (Set.Ico a b) :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ico_subset_Icc_self

private lemma pos_integral_Ico_two_pi_iff {f : ℝ → ℝ} (hf : Continuous f) (hnn : ∀ θ, 0 ≤ f θ) :
    0 < ∫ θ in Set.Ico (0 : ℝ) (2 * Real.pi), f θ ↔
      ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), f θ ≠ 0 := by
  constructor
  · intro hpos
    by_contra hall
    push Not at hall
    rw [setIntegral_eq_zero_of_forall_eq_zero hall] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨θ₀, ⟨hθ₀_ge, hθ₀_lt⟩, hne⟩
    have hf0 : 0 < f θ₀ := lt_of_le_of_ne (hnn θ₀) (Ne.symm hne)
    obtain ⟨r, hr_pos, hr⟩ :=
      Metric.continuousAt_iff.mp hf.continuousAt (f θ₀ / 2) (half_pos hf0)
    let δ : ℝ := min (r / 2) ((2 * Real.pi - θ₀) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by linarith)
    have hsub : Set.Ico θ₀ (θ₀ + δ) ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := fun θ ⟨h1, h2⟩ ↦
      ⟨by linarith, by linarith [min_le_right (r / 2) ((2 * Real.pi - θ₀) / 2)]⟩
    have hlow_on : ∀ θ ∈ Set.Ico θ₀ (θ₀ + δ), f θ₀ / 2 ≤ f θ := fun θ ⟨h1, h2⟩ ↦ by
      have hdist : dist θ θ₀ < r := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith [min_le_left (r / 2) ((2 * Real.pi - θ₀) / 2)]
      have hlt := hr hdist
      rw [Real.dist_eq, abs_lt] at hlt
      linarith
    have hint_full : IntegrableOn f (Set.Ico (0 : ℝ) (2 * Real.pi)) :=
      continuous_integrableOn_Ico hf 0 (2 * Real.pi)
    have hint_sub : IntegrableOn f (Set.Ico θ₀ (θ₀ + δ)) := hint_full.mono_set hsub
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ f θ₀ / 2) (Set.Ico θ₀ (θ₀ + δ)) :=
      integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    have h1 := setIntegral_mono_on hconst_int hint_sub measurableSet_Ico hlow_on
    have h2 := setIntegral_mono_set hint_full (Filter.Eventually.of_forall hnn)
      (Filter.Eventually.of_forall hsub)
    rw [setIntegral_const, measureReal_def, Real.volume_Ico, show θ₀ + δ - θ₀ = δ by ring,
      ENNReal.toReal_ofReal hδ_pos.le, smul_eq_mul] at h1
    nlinarith [mul_pos hδ_pos (half_pos hf0)]

/-- For a continuous inverse spectral density `PhiInv`, off-diagonal non-vanishing on `[0, 2π)` in
`graphicalModelGraph PhiInv` is equivalent to strict positivity of the `L¹([0, 2π))` entry norm
`spectralEntryL1Norm` (`consistency.tex`, lines 218, 370, 374). -/
theorem graphicalModelGraph_adj_iff_spectralEntryL1Norm_pos {m : ℕ}
    {PhiInv : ℝ → Matrix (Fin m) (Fin m) ℂ} (hcont : Continuous PhiInv) (i j : Fin m) :
    (graphicalModelGraph PhiInv).Adj i j ↔
      i ≠ j ∧ (0 < spectralEntryL1Norm PhiInv i j ∨ 0 < spectralEntryL1Norm PhiInv j i) := by
  rw [graphicalModelGraph_adj_iff]
  refine and_congr_right fun _ ↦ ?_
  have hc (a b : Fin m) : Continuous fun θ ↦ ‖PhiInv θ a b‖ := by fun_prop
  rw [spectralEntryL1Norm_def, spectralEntryL1Norm_def,
    pos_integral_Ico_two_pi_iff (hc i j) (fun _ ↦ norm_nonneg _),
    pos_integral_Ico_two_pi_iff (hc j i) (fun _ ↦ norm_nonneg _)]
  simp only [ne_eq, norm_eq_zero]
  exact ⟨fun ⟨θ, hθ, hor⟩ ↦ hor.elim (fun h ↦ Or.inl ⟨θ, hθ, h⟩) (fun h ↦ Or.inr ⟨θ, hθ, h⟩),
    fun hor ↦ hor.elim (fun ⟨θ, hθ, h⟩ ↦ ⟨θ, hθ, Or.inl h⟩) (fun ⟨θ, hθ, h⟩ ↦ ⟨θ, hθ, Or.inr h⟩)⟩

private lemma isUnit_det_of_coercive {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} {μ : ℝ} (hμ : 0 < μ)
    (hcoerc : ∀ v : Fin m → ℂ, μ * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (A *ᵥ v)).re) :
    IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
  have hS_pos : 0 < ∑ i : Fin m, ‖v i‖ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi₀))
      (Finset.single_le_sum (f := fun i ↦ ‖v i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  have hc := hcoerc v
  rw [hv0, dotProduct_zero, Complex.zero_re] at hc
  nlinarith

/-- Any coercive matrix `A : Matrix (Fin m) (Fin m) ℂ` (`0 < μ`,
`∀ v, μ * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (A *ᵥ v)).re`) is invertible (`IsUnit A`). -/
theorem isUnit_of_coercive {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} {μ : ℝ} (hμ : 0 < μ)
    (hcoerc : ∀ v : Fin m → ℂ, μ * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (A *ᵥ v)).re) :
    IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_det_of_coercive hμ hcoerc)

/-- Frobenius norm bound `‖A⁻¹‖ ≤ √m / μ` for any coercive matrix `A : Matrix (Fin m) (Fin m) ℂ`
with coercivity constant `0 < μ`. -/
theorem frobenius_norm_inv_le_of_coercive {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} {μ : ℝ}
    (hμ : 0 < μ)
    (hcoerc : ∀ v : Fin m → ℂ, μ * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (A *ᵥ v)).re) :
    ‖A⁻¹‖ ≤ Real.sqrt (m : ℝ) / μ := by
  have hdet : IsUnit A.det := isUnit_det_of_coercive hμ hcoerc
  have hcol (j : Fin m) : ∑ i : Fin m, ‖A⁻¹ i j‖ ^ 2 ≤ 1 / μ ^ 2 := by
    let u : Fin m → ℂ := A⁻¹ *ᵥ Pi.single j 1
    have hu_eq (i : Fin m) : u i = A⁻¹ i j := by simp [u, Matrix.mulVec_single]
    have hAu : A *ᵥ u = Pi.single j 1 := by
      dsimp [u]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
    set S : ℝ := ∑ i : Fin m, ‖u i‖ ^ 2
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hc : μ * S ≤ ‖u j‖ := by
      have h1 := hcoerc u
      rw [hAu, dotProduct_single, mul_one] at h1
      exact h1.trans ((Complex.re_le_norm _).trans_eq (norm_star (u j)))
    have hsq1 : (μ * S) ^ 2 ≤ ‖u j‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg hμ.le hS0) hc 2
    have hsq2 : ‖u j‖ ^ 2 ≤ S :=
      Finset.single_le_sum (f := fun i ↦ ‖u i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hprod : S * (μ ^ 2 * S - 1) ≤ 0 := by nlinarith
    have hS_le : S ≤ 1 / μ ^ 2 := by
      rcases eq_or_lt_of_le hS0 with h0 | hpos
      · rw [← h0]; positivity
      · have h2 : μ ^ 2 * S - 1 ≤ 0 := nonpos_of_mul_nonpos_right hprod hpos
        exact (le_div_iff₀ (sq_pos_of_pos hμ)).mpr (by linarith)
    simpa [S, hu_eq] using hS_le
  have hnorm_sq : ‖A⁻¹‖ ^ 2 ≤ (Real.sqrt (m : ℝ) / μ) ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp only [Real.rpow_two]
    rw [Finset.sum_comm]
    calc ∑ j : Fin m, ∑ i : Fin m, ‖A⁻¹ i j‖ ^ 2
        ≤ ∑ _j : Fin m, (1 / μ ^ 2) := Finset.sum_le_sum fun j _ ↦ hcol j
      _ = (m : ℝ) / μ ^ 2 := by simp [div_eq_mul_inv]
      _ = (Real.sqrt (m : ℝ) / μ) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq

/-- Resolvent perturbation bound for matrix inversion under coercivity: if `Phi` has coercivity
constant `c > 0` and `‖Phi - PhiHat‖ ≤ c / 2`, then both `Phi` and `PhiHat` are invertible and
`‖Phi⁻¹ - PhiHat⁻¹‖ ≤ (2 * m / c ^ 2) * ‖Phi - PhiHat‖` (Remark on lines 418–423). -/
theorem frobenius_norm_inv_sub_inv_le_of_coercive {m : ℕ}
    {Phi PhiHat : Matrix (Fin m) (Fin m) ℂ} {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : Fin m → ℂ, c * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (Phi *ᵥ v)).re)
    (hdist : ‖Phi - PhiHat‖ ≤ c / 2) :
    ‖Phi⁻¹ - PhiHat⁻¹‖ ≤ (2 * (m : ℝ) / c ^ 2) * ‖Phi - PhiHat‖ := by
  have hcoerc_hat : ∀ v : Fin m → ℂ, (c / 2) * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (PhiHat *ᵥ v)).re := by
    intro v
    set S : ℝ := ∑ i : Fin m, ‖v i‖ ^ 2
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsub : (star v ⬝ᵥ (Phi *ᵥ v)).re - (star v ⬝ᵥ (PhiHat *ᵥ v)).re ≤
        ‖Phi - PhiHat‖ * S := by
      have heq : (star v ⬝ᵥ (Phi *ᵥ v)).re - (star v ⬝ᵥ (PhiHat *ᵥ v)).re =
          (star v ⬝ᵥ ((Phi - PhiHat) *ᵥ v)).re := by
        rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
      rw [heq]
      exact (Complex.re_le_norm _).trans (norm_dotProduct_mulVec_le_frobenius (Phi - PhiHat) v)
    linarith [hcoerc v, mul_le_mul_of_nonneg_right hdist hS0]
  have hdet1 : IsUnit Phi.det := isUnit_det_of_coercive hc hcoerc
  have hdet2 : IsUnit PhiHat.det := isUnit_det_of_coercive (half_pos hc) hcoerc_hat
  have hres : Phi⁻¹ - PhiHat⁻¹ = Phi⁻¹ * (PhiHat - Phi) * PhiHat⁻¹ := by
    symm
    calc Phi⁻¹ * (PhiHat - Phi) * PhiHat⁻¹
        = Phi⁻¹ * (PhiHat * PhiHat⁻¹) - (Phi⁻¹ * Phi) * PhiHat⁻¹ := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = Phi⁻¹ - PhiHat⁻¹ := by
            rw [Matrix.mul_nonsing_inv PhiHat hdet2, Matrix.mul_one,
              Matrix.nonsing_inv_mul Phi hdet1, Matrix.one_mul]
  have hinv1 := frobenius_norm_inv_le_of_coercive hc hcoerc
  have hinv2 : ‖PhiHat⁻¹‖ ≤ 2 * Real.sqrt (m : ℝ) / c :=
    (frobenius_norm_inv_le_of_coercive (half_pos hc) hcoerc_hat).trans_eq (by ring)
  rw [hres]
  calc ‖Phi⁻¹ * (PhiHat - Phi) * PhiHat⁻¹‖
      ≤ ‖Phi⁻¹ * (PhiHat - Phi)‖ * ‖PhiHat⁻¹‖ := frobenius_norm_mul_le _ _
    _ ≤ (‖Phi⁻¹‖ * ‖PhiHat - Phi‖) * ‖PhiHat⁻¹‖ :=
        mul_le_mul_of_nonneg_right (frobenius_norm_mul_le _ _) (norm_nonneg _)
    _ = (‖Phi⁻¹‖ * ‖PhiHat⁻¹‖) * ‖Phi - PhiHat‖ := by rw [norm_sub_rev]; ring
    _ ≤ ((Real.sqrt (m : ℝ) / c) * (2 * Real.sqrt (m : ℝ) / c)) * ‖Phi - PhiHat‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hinv1 hinv2 (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = (2 * (m : ℝ) / c ^ 2) * ‖Phi - PhiHat‖ := by
        have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg m)
        calc ((Real.sqrt (m : ℝ) / c) * (2 * Real.sqrt (m : ℝ) / c)) * ‖Phi - PhiHat‖
            = (2 * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) / c ^ 2) * ‖Phi - PhiHat‖ := by ring
          _ = (2 * (m : ℝ) / c ^ 2) * ‖Phi - PhiHat‖ := by rw [hsq]

private lemma continuous_inv_of_continuous_coercive {m : ℕ}
    {Phi : ℝ → Matrix (Fin m) (Fin m) ℂ} (hcont : Continuous Phi) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ θ : ℝ, ∀ v : Fin m → ℂ, c * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (Phi θ *ᵥ v)).re) :
    Continuous (fun θ ↦ (Phi θ)⁻¹) := by
  refine continuous_matrix fun i j ↦ ?_
  rw [Metric.continuous_iff]
  intro θ₀ ε hε
  let L : ℝ := 2 * (m : ℝ) / c ^ 2 + 1
  have hL : 0 < L := by positivity
  let δ_y : ℝ := min (c / 2) (ε / L)
  have hδ_y : 0 < δ_y := lt_min (half_pos hc) (div_pos hε hL)
  have hnorm_cont : Continuous (fun θ : ℝ ↦ ‖Phi θ₀ - Phi θ‖) := by
    have heq : (fun θ : ℝ ↦ ‖Phi θ₀ - Phi θ‖) = fun θ : ℝ ↦
        Real.sqrt (∑ a : Fin m, ∑ b : Fin m, ‖Phi θ₀ a b - Phi θ a b‖ ^ 2) := by
      ext θ; rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; simp
    rw [heq]
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun a _ ↦
      continuous_finsetSum _ fun b _ ↦
        ((continuous_const.sub (hcont.matrix_elem a b)).norm.pow 2))
  have hnorm0 : ‖Phi θ₀ - Phi θ₀‖ = 0 := by rw [sub_self, norm_zero]
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hnorm_cont.continuousAt δ_y hδ_y
  refine ⟨δ, hδ, fun θ hθ ↦ ?_⟩
  have hlt := hclose hθ
  rw [hnorm0, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
  have hle_half : ‖Phi θ₀ - Phi θ‖ ≤ c / 2 := hlt.le.trans (min_le_left _ _)
  have hlt_eps : ‖Phi θ₀ - Phi θ‖ < ε / L := hlt.trans_le (min_le_right _ _)
  rw [dist_eq_norm, norm_sub_rev]
  calc ‖(Phi θ₀)⁻¹ i j - (Phi θ)⁻¹ i j‖
      ≤ ‖(Phi θ₀)⁻¹ - (Phi θ)⁻¹‖ := by
        simpa only [Matrix.sub_apply] using
          Matrix.norm_apply_le_frobenius_norm ((Phi θ₀)⁻¹ - (Phi θ)⁻¹) i j
    _ ≤ (2 * (m : ℝ) / c ^ 2) * ‖Phi θ₀ - Phi θ‖ :=
        frobenius_norm_inv_sub_inv_le_of_coercive hc (hcoerc θ₀) hle_half
    _ ≤ L * ‖Phi θ₀ - Phi θ‖ :=
        mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _)
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hlt_eps hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

private lemma fourierSeries1D_periodic {m : ℕ} (R : ℤ → Matrix (Fin m) (Fin m) ℂ) (θ : ℝ) :
    ∃ θ' ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      (∑' k : ℤ, Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) • R k) =
        ∑' k : ℤ, Complex.exp (-Complex.I * ((k : ℝ) * θ' : ℝ)) • R k := by
  have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  let q : ℤ := Int.floor (θ / (2 * Real.pi))
  let θ' : ℝ := θ - (q : ℝ) * (2 * Real.pi)
  have hθ'_ge : 0 ≤ θ' := by
    have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (θ / (2 * Real.pi)))
    dsimp [θ']; linarith
  have hθ'_lt : θ' < 2 * Real.pi := by
    have h1 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
    dsimp [θ']; linarith
  refine ⟨θ', ⟨hθ'_ge, hθ'_lt⟩, tsum_congr fun k ↦ ?_⟩
  congr 1
  have hexp_split : (-Complex.I * (((k : ℝ) * θ : ℝ) : ℂ)) =
      (-Complex.I * (((k : ℝ) * θ' : ℝ) : ℂ)) +
        ((-k * q : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    dsimp [θ']; push_cast; ring
  rw [hexp_split, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma continuous_fourierSeries1D {m : ℕ} {R : ℤ → Matrix (Fin m) (Fin m) ℂ}
    (hR : Summable fun k : ℤ ↦ ‖R k‖) :
    Continuous (fun θ : ℝ ↦ ∑' k : ℤ, Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) • R k) := by
  refine continuous_tsum (fun k ↦ ?_) hR (fun k θ ↦ ?_)
  · have hphase : Continuous fun θ : ℝ ↦ -Complex.I * (((k : ℝ) * θ : ℝ) : ℂ) :=
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
    exact (Complex.continuous_exp.comp hphase).smul continuous_const
  · rw [norm_smul,
      show -Complex.I * (((k : ℝ) * θ : ℝ) : ℂ) = (((-(k : ℝ) * θ : ℝ) : ℂ)) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma norm_fourierSeries1D_sub_truncated_le {m n : ℕ}
    {R : ℤ → Matrix (Fin m) (Fin m) ℂ} (hR : Summable fun k : ℤ ↦ ‖R k‖)
    (A : ℤ → Matrix (Fin m) (Fin m) ℂ) (θ : ℝ) :
    ‖(∑' k : ℤ, Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) • R k) -
      ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) • A k‖ ≤
      (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ‖R k - A k‖) +
        ∑' k : ℤ, if k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then 0 else ‖R k‖ := by
  let eqv : ℤ ≃ (Fin 1 → ℤ) :=
    { toFun := fun k _ ↦ k
      invFun := fun v ↦ v 0
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ by ext j; rw [Fin.eq_zero j] }
  have hR' : Summable fun k : Fin 1 → ℤ ↦ ‖R (k 0)‖ := eqv.symm.summable_iff.mpr hR
  have hmain := norm_spectrum_sub_truncated_le (d := 1) (n := n) hR' (fun k ↦ A (k 0)) (fun _ ↦ θ)
  have hlhs1 : (∑' k : Fin 1 → ℤ,
      Complex.exp (-Complex.I * ((∑ j : Fin 1, (k j : ℝ) * θ : ℝ) : ℂ)) • R (k 0)) =
      ∑' k : ℤ, Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) • R k := by
    simpa [eqv] using eqv.symm.tsum_eq
      (fun k : ℤ ↦ Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) • R k)
  have hlhs2 : (∑ k ∈ lambdaBox 1 n,
      Complex.exp (-Complex.I * ((∑ j : Fin 1, (k j : ℝ) * θ : ℝ) : ℂ)) • A (k 0)) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) • A k := by
    rw [lambdaBox_def]
    refine Finset.sum_bij (fun (k : Fin 1 → ℤ) _ ↦ k 0)
      (fun k hk ↦ (Fintype.mem_piFinset.mp hk) 0)
      (fun k₁ _ k₂ _ h ↦ by ext j; rw [Fin.eq_zero j]; exact h)
      (fun k hk ↦ ⟨fun _ ↦ k, Fintype.mem_piFinset.mpr fun _ ↦ hk, rfl⟩)
      (fun k _ ↦ by simp)
  have hrhs1 : (∑ k ∈ lambdaBox 1 n, ‖R (k 0) - A (k 0)‖) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ‖R k - A k‖ := by
    rw [lambdaBox_def]
    refine Finset.sum_bij (fun (k : Fin 1 → ℤ) _ ↦ k 0)
      (fun k hk ↦ (Fintype.mem_piFinset.mp hk) 0)
      (fun k₁ _ k₂ _ h ↦ by ext j; rw [Fin.eq_zero j]; exact h)
      (fun k hk ↦ ⟨fun _ ↦ k, Fintype.mem_piFinset.mpr fun _ ↦ hk, rfl⟩)
      (fun _ _ ↦ rfl)
  have hrhs2 : (∑' k : Fin 1 → ℤ, if k ∈ lambdaBox 1 n then 0 else ‖R (k 0)‖) =
      ∑' k : ℤ, if k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then 0 else ‖R k‖ := by
    have hmem (k : Fin 1 → ℤ) : k ∈ lambdaBox 1 n ↔ k 0 ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
      rw [mem_lambdaBox, Finset.mem_Icc]
      exact ⟨fun h ↦ h 0, fun h j ↦ by rw [Fin.eq_zero j]; exact h⟩
    simp_rw [hmem]
    exact eqv.symm.tsum_eq (fun k : ℤ ↦ if k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then 0 else ‖R k‖)
  rwa [hlhs1, hlhs2, hrhs1, hrhs2] at hmain

private lemma spectralEntryL1Norm_inv_sub_le {m : ℕ}
    {Phi PhiHat : ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hcont_Phi : Continuous Phi) (hcont_Hat : Continuous PhiHat)
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ θ : ℝ, ∀ v : Fin m → ℂ, c * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (Phi θ *ᵥ v)).re)
    {E : ℝ} (_hE_nn : 0 ≤ E) (hE_half : E ≤ c / 2) (hunif : ∀ θ : ℝ, ‖Phi θ - PhiHat θ‖ ≤ E)
    (i j : Fin m) :
    |spectralEntryL1Norm (fun θ ↦ (Phi θ)⁻¹) i j -
        spectralEntryL1Norm (fun θ ↦ (PhiHat θ)⁻¹) i j| ≤
      (4 * Real.pi * (m : ℝ) / c ^ 2) * E := by
  have hcoerc_hat : ∀ θ : ℝ, ∀ v : Fin m → ℂ,
      (c / 2) * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (PhiHat θ *ᵥ v)).re := by
    intro θ v
    set S : ℝ := ∑ i : Fin m, ‖v i‖ ^ 2
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsub : (star v ⬝ᵥ (Phi θ *ᵥ v)).re - (star v ⬝ᵥ (PhiHat θ *ᵥ v)).re ≤
        ‖Phi θ - PhiHat θ‖ * S := by
      have heq : (star v ⬝ᵥ (Phi θ *ᵥ v)).re - (star v ⬝ᵥ (PhiHat θ *ᵥ v)).re =
          (star v ⬝ᵥ ((Phi θ - PhiHat θ) *ᵥ v)).re := by
        rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
      rw [heq]
      exact (Complex.re_le_norm _).trans
        (norm_dotProduct_mulVec_le_frobenius (Phi θ - PhiHat θ) v)
    linarith [hcoerc θ v, mul_le_mul_of_nonneg_right ((hunif θ).trans hE_half) hS0]
  have hc_inv1 : Continuous (fun θ ↦ ‖(Phi θ)⁻¹ i j‖) := by
    have h := continuous_inv_of_continuous_coercive hcont_Phi hc hcoerc
    fun_prop
  have hc_inv2 : Continuous (fun θ ↦ ‖(PhiHat θ)⁻¹ i j‖) := by
    have h := continuous_inv_of_continuous_coercive hcont_Hat (half_pos hc) hcoerc_hat
    fun_prop
  have hint1 : IntegrableOn (fun θ ↦ ‖(Phi θ)⁻¹ i j‖) (Set.Ico (0 : ℝ) (2 * Real.pi)) :=
    continuous_integrableOn_Ico hc_inv1 0 (2 * Real.pi)
  have hint2 : IntegrableOn (fun θ ↦ ‖(PhiHat θ)⁻¹ i j‖) (Set.Ico (0 : ℝ) (2 * Real.pi)) :=
    continuous_integrableOn_Ico hc_inv2 0 (2 * Real.pi)
  let M_const : ℝ := (2 * (m : ℝ) / c ^ 2) * E
  have hpt (θ : ℝ) : |‖(Phi θ)⁻¹ i j‖ - ‖(PhiHat θ)⁻¹ i j‖| ≤ M_const := by
    calc |‖(Phi θ)⁻¹ i j‖ - ‖(PhiHat θ)⁻¹ i j‖|
        ≤ ‖(Phi θ)⁻¹ i j - (PhiHat θ)⁻¹ i j‖ := abs_norm_sub_norm_le _ _
      _ ≤ ‖(Phi θ)⁻¹ - (PhiHat θ)⁻¹‖ :=
          Matrix.norm_apply_le_frobenius_norm ((Phi θ)⁻¹ - (PhiHat θ)⁻¹) i j
      _ ≤ (2 * (m : ℝ) / c ^ 2) * ‖Phi θ - PhiHat θ‖ :=
          frobenius_norm_inv_sub_inv_le_of_coercive hc (hcoerc θ) ((hunif θ).trans hE_half)
      _ ≤ M_const := mul_le_mul_of_nonneg_left (hunif θ) (by positivity)
  rw [spectralEntryL1Norm_def, spectralEntryL1Norm_def, ← integral_sub hint1 hint2]
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ M_const) (Set.Ico (0 : ℝ) (2 * Real.pi)) :=
    integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  calc |∫ θ in Set.Ico (0 : ℝ) (2 * Real.pi), (‖(Phi θ)⁻¹ i j‖ - ‖(PhiHat θ)⁻¹ i j‖)|
      ≤ ∫ θ in Set.Ico (0 : ℝ) (2 * Real.pi), |‖(Phi θ)⁻¹ i j‖ - ‖(PhiHat θ)⁻¹ i j‖| :=
        by simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm fun θ ↦ ‖(Phi θ)⁻¹ i j‖ - ‖(PhiHat θ)⁻¹ i j‖
    _ ≤ ∫ _θ in Set.Ico (0 : ℝ) (2 * Real.pi), M_const :=
        setIntegral_mono_on (hint1.sub hint2).abs hconst_int measurableSet_Ico fun θ _ ↦ hpt θ
    _ = (4 * Real.pi * (m : ℝ) / c ^ 2) * E := by
        rw [setIntegral_const, measureReal_def, Real.volume_Ico, sub_zero,
          ENNReal.toReal_ofReal (mul_pos two_pos Real.pi_pos).le, smul_eq_mul]
        dsimp [M_const]; ring

/-- Asymptotic topology recovery in probability under vanishing thresholding (Remark on
lines 413–423 of `arXiv:2208.11980`, connected directly to `graphicalModelGraph` on `[0, 2π)` and
the `L¹([0, 2π))` entry norm `thresholdedGraphicalModelGraph` from lines 218, 370, 374):
given an `ℓ¹`-summable covariance sequence `R` whose spectrum `Phi` is uniformly coercive on
`[0, 2π)` with constant `c > 0`, a known tail-decay upper bound `τ n` on `∑_{|k| > n} ‖R_k‖`, a
truncated sample covariance estimator `Rhat N` whose finite-box radial sum has mean square bounded
by `v N`, and a threshold `g N > 0` with `g N → 0` and `(v N + (τ (f N))²) / g(N)² → 0`, the
thresholded inverse-spectrum graph converges in probability to `graphicalModelGraph (Phi ·)⁻¹`. -/
theorem tendsto_prob_support_recovery_of_threshold {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    {R : ℤ → Matrix (Fin m) (Fin m) ℂ} (hR : Summable fun k : ℤ ↦ ‖R k‖)
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∀ v : Fin m → ℂ,
      c * ∑ i, ‖v i‖ ^ 2 ≤
        (star v ⬝ᵥ ((∑' k : ℤ, Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) • R k) *ᵥ v)).re)
    {f : ℕ → ℕ} {τ : ℕ → ℝ}
    (hτ : ∀ n : ℕ, (∑' k : ℤ, if k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then 0 else ‖R k‖) ≤ τ n)
    {Rhat : ℕ → ℤ → Ω → Matrix (Fin m) (Fin m) ℂ}
    (hLp : ∀ N k, k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ) →
      MemLp (fun ω ↦ ‖R k - Rhat N k ω‖) 2 P)
    {v : ℕ → ℝ}
    (hv_bound : ∀ᶠ N in atTop,
      ∫ ω, (∑ k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ), ‖R k - Rhat N k ω‖) ^ 2 ∂P ≤ v N)
    {g : ℕ → ℝ} (hg_pos : ∀ N, 0 < g N) (hg_lim : Tendsto g atTop (𝓝 0))
    (hrate : Tendsto (fun N ↦ (v N + (τ (f N)) ^ 2) / (g N) ^ 2) atTop (𝓝 0)) :
    let Phi : ℝ → Matrix (Fin m) (Fin m) ℂ :=
      fun θ ↦ ∑' k : ℤ, Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) • R k
    let PhiHat : ℕ → ℝ → Ω → Matrix (Fin m) (Fin m) ℂ :=
      fun N θ ω ↦ ∑ k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ),
        Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) • Rhat N k ω
    Tendsto (fun N ↦ (P {ω |
      thresholdedGraphicalModelGraph (fun θ ↦ (PhiHat N θ ω)⁻¹) (g N) =
        graphicalModelGraph (fun θ ↦ (Phi θ)⁻¹)}).toReal) atTop (𝓝 1) := by
  classical
  intro Phi PhiHat
  refine tendsto_prob_one_of_compl_tendsto_zero ?_
  have hcoerc_all : ∀ θ : ℝ, ∀ u : Fin m → ℂ,
      c * ∑ i, ‖u i‖ ^ 2 ≤ (star u ⬝ᵥ (Phi θ *ᵥ u)).re := by
    intro θ u
    obtain ⟨θ', hθ', heq⟩ := fourierSeries1D_periodic R θ
    dsimp [Phi]; rw [heq]; exact hcoerc θ' hθ' u
  have hcont_Phi : Continuous Phi := continuous_fourierSeries1D hR
  have hcont_PhiInv : Continuous (fun θ ↦ (Phi θ)⁻¹) :=
    continuous_inv_of_continuous_coercive hcont_Phi hc hcoerc_all
  have hcont_Hat (N : ℕ) (ω : Ω) : Continuous (fun θ ↦ PhiHat N θ ω) := by
    have hterm : ∀ k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ), Continuous fun θ : ℝ ↦
        Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) • Rhat N k ω := fun k _ ↦ by
      have hphase : Continuous fun θ : ℝ ↦ -Complex.I * (((k : ℝ) * θ : ℝ) : ℂ) :=
        continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
      exact (Complex.continuous_exp.comp hphase).smul continuous_const
    dsimp [PhiHat]; fun_prop
  let Env (N : ℕ) (ω : Ω) : ℝ :=
    (∑ k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ), ‖R k - Rhat N k ω‖) +
      ∑' k : ℤ, if k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ) then 0 else ‖R k‖
  let κ : ℝ := c ^ 2 / (4 * Real.pi * ((m : ℝ) + 1))
  have hκ_pos : 0 < κ := by positivity
  let edgePairs : Finset (Fin m × Fin m) :=
    (Finset.univ : Finset (Fin m × Fin m)).filter
      fun p ↦ (graphicalModelGraph (fun θ ↦ (Phi θ)⁻¹)).Adj p.1 p.2
  let pairStrength (p : Fin m × Fin m) : ℝ :=
    max (spectralEntryL1Norm (fun θ ↦ (Phi θ)⁻¹) p.1 p.2)
      (spectralEntryL1Norm (fun θ ↦ (Phi θ)⁻¹) p.2 p.1)
  have hstrength_pos : ∀ p ∈ edgePairs, 0 < pairStrength p := by
    intro p hp
    have hadj : (graphicalModelGraph (fun θ ↦ (Phi θ)⁻¹)).Adj p.1 p.2 :=
      (Finset.mem_filter.mp hp).2
    rw [graphicalModelGraph_adj_iff_spectralEntryL1Norm_pos hcont_PhiInv] at hadj
    rcases hadj.2 with h1 | h2
    · exact lt_of_lt_of_le h1 (le_max_left _ _)
    · exact lt_of_lt_of_le h2 (le_max_right _ _)
  have hev_small_κg : ∀ᶠ N in atTop, κ * g N ≤ c / 2 := by
    have hlim0 : Tendsto (fun N ↦ κ * g N) atTop (𝓝 0) := by simpa using hg_lim.const_mul κ
    exact (hlim0.eventually (gt_mem_nhds (half_pos hc))).mono fun _ h ↦ h.le
  have hev_edge_gap : ∀ᶠ N in atTop, ∀ p ∈ edgePairs, 2 * g N ≤ pairStrength p := by
    by_cases hne : edgePairs.Nonempty
    · let η : ℝ := edgePairs.inf' hne pairStrength
      have hη_pos : 0 < η := (Finset.lt_inf'_iff _).mpr hstrength_pos
      filter_upwards [hg_lim.eventually (gt_mem_nhds (half_pos hη_pos))] with N hgN p hp
      have hle : η ≤ pairStrength p := Finset.inf'_le pairStrength hp
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      filter_upwards with N p hp; simp [hne] at hp
  have hev_sub : ∀ᶠ N in atTop,
      {ω | thresholdedGraphicalModelGraph (fun θ ↦ (PhiHat N θ ω)⁻¹) (g N) =
        graphicalModelGraph (fun θ ↦ (Phi θ)⁻¹)}ᶜ ⊆ {ω | κ * g N ≤ Env N ω} := by
    filter_upwards [hev_small_κg, hev_edge_gap] with N hκg hedge ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω ⊢
    by_contra hlt
    push Not at hlt
    refine hω (SimpleGraph.ext ?_)
    ext i j
    have hEnv_nn : 0 ≤ Env N ω := add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (tsum_nonneg fun k ↦ by split_ifs <;> positivity)
    have hunif (θ : ℝ) : ‖Phi θ - PhiHat N θ ω‖ ≤ Env N ω :=
      norm_fourierSeries1D_sub_truncated_le hR (fun k ↦ Rhat N k ω) θ
    have hEnv_half : Env N ω ≤ c / 2 := hlt.le.trans hκg
    have herr_lt (a b : Fin m) :
        |spectralEntryL1Norm (fun θ ↦ (Phi θ)⁻¹) a b -
          spectralEntryL1Norm (fun θ ↦ (PhiHat N θ ω)⁻¹) a b| < g N := by
      have hle := spectralEntryL1Norm_inv_sub_le hcont_Phi (hcont_Hat N ω) hc hcoerc_all
        hEnv_nn hEnv_half hunif a b
      have hcoeff : (4 * Real.pi * (m : ℝ) / c ^ 2) * Env N ω < g N := by
        have h1 : 4 * Real.pi * (m : ℝ) / c ^ 2 ≤ 1 / κ := by
          dsimp [κ]
          rw [one_div_div]
          exact div_le_div_of_nonneg_right
            (by nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) m]) (sq_nonneg c)
        have h2 : (1 / κ) * Env N ω < (1 / κ) * (κ * g N) :=
          mul_lt_mul_of_pos_left hlt (one_div_pos.mpr hκ_pos)
        have h3 : (1 / κ) * (κ * g N) = g N := by field_simp [hκ_pos.ne']
        exact (mul_le_mul_of_nonneg_right h1 hEnv_nn).trans_lt (h2.trans_eq h3)
      exact hle.trans_lt hcoeff
    rw [thresholdedGraphicalModelGraph_adj_iff]
    by_cases hij : i = j
    · subst hij; simp
    · constructor
      · rintro ⟨_, hge | hge⟩
        · by_contra hnot
          rw [graphicalModelGraph_adj_iff_spectralEntryL1Norm_pos hcont_PhiInv] at hnot
          have h0 : spectralEntryL1Norm (fun θ ↦ (Phi θ)⁻¹) i j = 0 := by
            have hnp : ¬ 0 < spectralEntryL1Norm (fun θ ↦ (Phi θ)⁻¹) i j :=
              fun hp ↦ hnot ⟨hij, Or.inl hp⟩
            linarith [spectralEntryL1Norm_nonneg (fun θ ↦ (Phi θ)⁻¹) i j]
          have hlt_ij := herr_lt i j
          rw [h0, zero_sub, abs_neg, abs_of_nonneg (spectralEntryL1Norm_nonneg _ _ _)] at hlt_ij
          linarith
        · by_contra hnot
          rw [graphicalModelGraph_adj_iff_spectralEntryL1Norm_pos hcont_PhiInv] at hnot
          have h0 : spectralEntryL1Norm (fun θ ↦ (Phi θ)⁻¹) j i = 0 := by
            have hnp : ¬ 0 < spectralEntryL1Norm (fun θ ↦ (Phi θ)⁻¹) j i :=
              fun hp ↦ hnot ⟨hij, Or.inr hp⟩
            linarith [spectralEntryL1Norm_nonneg (fun θ ↦ (Phi θ)⁻¹) j i]
          have hlt_ji := herr_lt j i
          rw [h0, zero_sub, abs_neg, abs_of_nonneg (spectralEntryL1Norm_nonneg _ _ _)] at hlt_ji
          linarith
      · intro hadj
        refine ⟨hij, ?_⟩
        have hmem : (i, j) ∈ edgePairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hadj⟩
        have hgap := hedge (i, j) hmem
        rcases le_max_iff.mp hgap with hle_ij | hle_ji
        · left
          have hlt_ij := (abs_lt.mp (herr_lt i j)).2
          linarith
        · right
          have hlt_ji := (abs_lt.mp (herr_lt j i)).2
          linarith
  have hEnv_int (N : ℕ) : Integrable (fun ω ↦ (Env N ω) ^ 2) P :=
    ((memLp_finsetSum _ fun k hk ↦ hLp N k hk).add (memLp_const _)).integrable_sq
  have hupper_lim : Tendsto
      (fun N ↦ (2 / κ ^ 2) * ((v N + (τ (f N)) ^ 2) / (g N) ^ 2)) atTop (𝓝 0) := by
    simpa using hrate.const_mul (2 / κ ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [hev_sub, hv_bound] with N hsub hvN
  have hprob_le := (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)).trans
    (prob_ge_le_integral_sq_div (hEnv_int N) (mul_pos hκ_pos (hg_pos N)))
  let bN : ℝ := ∑' k : ℤ, if k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ) then 0 else ‖R k‖
  have hbN_nn : 0 ≤ bN := tsum_nonneg fun k ↦ by split_ifs <;> positivity
  have hbN_sq : bN ^ 2 ≤ (τ (f N)) ^ 2 :=
    pow_le_pow_left₀ hbN_nn (hτ (f N)) 2
  let S1N : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ), ‖R k - Rhat N k ω‖
  have hS1Lp : MemLp S1N 2 P := memLp_finsetSum _ fun k hk ↦ hLp N k hk
  have hEnv_mse : ∫ ω, (Env N ω) ^ 2 ∂P ≤ 2 * (v N + (τ (f N)) ^ 2) := by
    have h1 : ∫ ω, (S1N ω + bN) ^ 2 ∂P ≤ 2 * ∫ ω, (S1N ω) ^ 2 ∂P + 2 * bN ^ 2 := by
      calc ∫ ω, (S1N ω + bN) ^ 2 ∂P
          ≤ ∫ ω, (2 * (S1N ω) ^ 2 + 2 * bN ^ 2) ∂P :=
            integral_mono (hS1Lp.add (memLp_const bN)).integrable_sq
              ((hS1Lp.integrable_sq.const_mul 2).add (integrable_const _))
              fun ω ↦ by nlinarith [sq_nonneg (S1N ω - bN)]
        _ = 2 * ∫ ω, (S1N ω) ^ 2 ∂P + 2 * bN ^ 2 := by
            rw [integral_add (hS1Lp.integrable_sq.const_mul 2) (integrable_const _),
              integral_const_mul, integral_const, probReal_univ, one_smul]
    dsimp [Env]
    linarith
  refine hprob_le.trans ?_
  calc (∫ ω, (Env N ω) ^ 2 ∂P) / (κ * g N) ^ 2
      ≤ (2 * (v N + (τ (f N)) ^ 2)) / (κ * g N) ^ 2 :=
        div_le_div_of_nonneg_right hEnv_mse (sq_nonneg _)
    _ = (2 / κ ^ 2) * ((v N + (τ (f N)) ^ 2) / (g N) ^ 2) := by ring

/-- Automatic selection of a slow-vanishing threshold `c = g(N)` guaranteeing topology recovery in
probability whenever the finite-box variance proxy `v N` and squared tail bound `(τ (f N))²`
converge to `0` (`consistency.tex`, lines 421–423). -/
theorem exists_threshold_tendsto_prob_support_recovery {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    {R : ℤ → Matrix (Fin m) (Fin m) ℂ} (hR : Summable fun k : ℤ ↦ ‖R k‖)
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∀ v : Fin m → ℂ,
      c * ∑ i, ‖v i‖ ^ 2 ≤
        (star v ⬝ᵥ ((∑' k : ℤ, Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) • R k) *ᵥ v)).re)
    {f : ℕ → ℕ} {τ : ℕ → ℝ}
    (hτ : ∀ n : ℕ, (∑' k : ℤ, if k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then 0 else ‖R k‖) ≤ τ n)
    (hτ_lim : Tendsto (fun N ↦ (τ (f N)) ^ 2) atTop (𝓝 0))
    {Rhat : ℕ → ℤ → Ω → Matrix (Fin m) (Fin m) ℂ}
    (hLp : ∀ N k, k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ) →
      MemLp (fun ω ↦ ‖R k - Rhat N k ω‖) 2 P)
    {v : ℕ → ℝ} (hv_nn : ∀ N, 0 ≤ v N) (hv_lim : Tendsto v atTop (𝓝 0))
    (hv_bound : ∀ᶠ N in atTop,
      ∫ ω, (∑ k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ), ‖R k - Rhat N k ω‖) ^ 2 ∂P ≤ v N) :
    ∃ g : ℕ → ℝ, (∀ N, 0 < g N) ∧ Tendsto g atTop (𝓝 0) ∧
      Tendsto (fun N ↦ (P {ω |
        thresholdedGraphicalModelGraph
          (fun θ ↦ (∑ k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ),
            Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) • Rhat N k ω)⁻¹) (g N) =
          graphicalModelGraph
            (fun θ ↦ (∑' k : ℤ, Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) • R k)⁻¹)}).toReal)
        atTop (𝓝 1) := by
  let w : ℕ → ℝ := fun N ↦ v N + (τ (f N)) ^ 2 + 1 / ((N : ℝ) + 1)
  have hw_pos (N : ℕ) : 0 < w N := by
    have h1 : 0 ≤ v N := hv_nn N
    have h2 : 0 < 1 / ((N : ℝ) + 1) := by positivity
    dsimp [w]; positivity
  have hw_lim : Tendsto w atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [w] using (hv_lim.add hτ_lim).add hinv
  let g : ℕ → ℝ := fun N ↦ (w N) ^ ((1 : ℝ) / 4)
  have hg_pos (N : ℕ) : 0 < g N := Real.rpow_pos_of_pos (hw_pos N) _
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have hc4 : Continuous fun x : ℝ ↦ x ^ ((1 : ℝ) / 4) :=
      Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)
    simpa [Function.comp_def, g, Real.zero_rpow (by norm_num : ((1 : ℝ) / 4) ≠ 0)] using
      (hc4.tendsto 0).comp hw_lim
  have hrate : Tendsto (fun N ↦ (v N + (τ (f N)) ^ 2) / (g N) ^ 2) atTop (𝓝 0) := by
    have hw_sqrt : Tendsto (fun N ↦ (w N) ^ ((1 : ℝ) / 2)) atTop (𝓝 0) := by
      have hc2 : Continuous fun x : ℝ ↦ x ^ ((1 : ℝ) / 2) :=
        Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : ((1 : ℝ) / 2) ≠ 0)] using
        (hc2.tendsto 0).comp hw_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw_sqrt
      (Filter.Eventually.of_forall fun N ↦ div_nonneg (add_nonneg (hv_nn N) (sq_nonneg _))
        (sq_nonneg _))
      (Filter.Eventually.of_forall fun N ↦ ?_)
    have hnum_le : v N + (τ (f N)) ^ 2 ≤ w N := by
      dsimp [w]; linarith [show (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) by positivity]
    have hg2 : (g N) ^ 2 = (w N) ^ ((1 : ℝ) / 2) := by
      dsimp [g]
      rw [← Real.rpow_natCast ((w N) ^ _), ← Real.rpow_mul (hw_pos N).le]
      norm_num
    rw [hg2]
    calc (v N + (τ (f N)) ^ 2) / (w N) ^ ((1 : ℝ) / 2)
        ≤ w N / (w N) ^ ((1 : ℝ) / 2) :=
          div_le_div_of_nonneg_right hnum_le (Real.rpow_nonneg (hw_pos N).le _)
      _ = (w N) ^ ((1 : ℝ) / 2) := by
          nth_rw 1 [← Real.rpow_one (w N)]
          rw [← Real.rpow_sub (hw_pos N)]; norm_num
  exact ⟨g, hg_pos, hg_lim, tendsto_prob_support_recovery_of_threshold hR hc hcoerc hτ hLp
    hv_bound hg_pos hg_lim hrate⟩

/-- Explicit polynomial-decay tail bound `2 ∑_{j = 0}^∞ B / (j + n + 1)^M` for covariance
sequences decaying as `‖R_k‖ ≤ B / |k|^M` with `M > 1` (`consistency.tex`, lines 420–421). -/
noncomputable def polyTailBound (B M_exp : ℝ) (n : ℕ) : ℝ :=
  2 * ∑' j : ℕ, B / ((j + n + 1 : ℕ) : ℝ) ^ M_exp

/-- If `1 < M_exp`, `0 ≤ B`, and `‖R k‖ ≤ B / |k|^M_exp` for all `k ≠ 0`, then `R` is `ℓ¹`-summable
and its tail outside `[-n, n]` is bounded by `polyTailBound B M_exp n`. -/
theorem summable_and_tail_le_polyTailBound_of_rpow_decay {m : ℕ}
    {R : ℤ → Matrix (Fin m) (Fin m) ℂ} {B M_exp : ℝ} (hB : 0 ≤ B) (hM : 1 < M_exp)
    (hdecay : ∀ k : ℤ, k ≠ 0 → ‖R k‖ ≤ B / (k.natAbs : ℝ) ^ M_exp) :
    (Summable fun k : ℤ ↦ ‖R k‖) ∧
      ∀ n : ℕ, (∑' k : ℤ, if k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then 0 else ‖R k‖) ≤
        polyTailBound B M_exp n := by
  have hsum_base : Summable (fun j : ℕ ↦ B / ((j + 1 : ℕ) : ℝ) ^ M_exp) := by
    have hp := (Real.summable_nat_rpow_inv.mpr hM).mul_left B
    refine ((summable_nat_add_iff 1).mpr hp).congr fun j ↦ ?_
    simp [div_eq_mul_inv]
  have hR_nat : Summable (fun k : ℕ ↦ ‖R (k : ℤ)‖) := by
    rw [← summable_nat_add_iff 1]
    exact hsum_base.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ by
      have hne : ((j + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have habs : (((j + 1 : ℕ) : ℤ).natAbs : ℝ) = ((j + 1 : ℕ) : ℝ) := by
        exact_mod_cast Int.natAbs_natCast (j + 1)
      rw [← habs]; exact hdecay ((j + 1 : ℕ) : ℤ) hne
  have hR_neg : Summable (fun k : ℕ ↦ ‖R (-(k : ℤ))‖) := by
    rw [← summable_nat_add_iff 1]
    exact hsum_base.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ by
      have hne : (-((j + 1 : ℕ) : ℤ)) ≠ 0 := by omega
      have habs : ((-((j + 1 : ℕ) : ℤ)).natAbs : ℝ) = ((j + 1 : ℕ) : ℝ) := by
        rw [Int.natAbs_neg]; exact_mod_cast Int.natAbs_natCast (j + 1)
      rw [← habs]; exact hdecay (-((j + 1 : ℕ) : ℤ)) hne
  have hR_sum : Summable (fun k : ℤ ↦ ‖R k‖) :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨hR_nat, hR_neg⟩
  refine ⟨hR_sum, fun n ↦ ?_⟩
  let g : ℤ → ℝ := fun k ↦ if k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then 0 else ‖R k‖
  have hg_sum : Summable g := hR_sum.of_nonneg_of_le
    (fun k ↦ by dsimp [g]; split_ifs <;> positivity)
    (fun k ↦ by dsimp [g]; split_ifs <;> [exact norm_nonneg _; exact le_rfl])
  have hg0 : g 0 = 0 := by simp [g]
  let g_pos : ℕ → ℝ := fun j ↦ g ((j + 1 : ℕ) : ℤ)
  let g_neg : ℕ → ℝ := fun j ↦ g (-((j + 1 : ℕ) : ℤ))
  have hg_nat : Summable (fun k : ℕ ↦ g (k : ℤ)) := hg_sum.comp_injective Nat.cast_injective
  have hg_pos : Summable g_pos := (summable_nat_add_iff 1).mpr hg_nat
  have hg_neg : Summable g_neg :=
    hg_sum.comp_injective fun a b h ↦ Nat.succ.inj (Nat.cast_injective (neg_inj.mp h))
  have htsum_split : (∑' k : ℤ, g k) = (∑' j : ℕ, g_pos j) + ∑' j : ℕ, g_neg j := by
    have hneg' : Summable (fun k : ℕ ↦ g (-(k + 1 : ℤ))) :=
      hg_neg.congr fun j ↦ by dsimp [g_neg]
    rw [tsum_of_nat_of_neg_add_one hg_nat hneg', hg_nat.tsum_eq_zero_add]
    simp only [Nat.cast_zero, hg0, zero_add]
    congr 1
  have hsum_shift : Summable (fun j : ℕ ↦ B / ((j + n + 1 : ℕ) : ℝ) ^ M_exp) := by
    simpa [Nat.add_assoc, Nat.add_comm n 1] using (summable_nat_add_iff n).mpr hsum_base
  have hpos_tail : (∑' j : ℕ, g_pos j) ≤ ∑' j : ℕ, B / ((j + n + 1 : ℕ) : ℝ) ^ M_exp := by
    have h1 := hg_pos.sum_add_tsum_nat_add n
    have hrange0 : ∑ j ∈ Finset.range n, g_pos j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_range] at hj
        have hmem : ((j + 1 : ℕ) : ℤ) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        simp only [g_pos, g, hmem, ↓reduceIte]
    rw [hrange0, zero_add] at h1
    rw [← h1]
    refine Summable.tsum_le_tsum (fun j ↦ ?_) ((summable_nat_add_iff n).mpr hg_pos) hsum_shift
    dsimp [g_pos, g]
    split_ifs with hmem
    · exact div_nonneg hB (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · have hne : (((j + n + 1 : ℕ) : ℤ)) ≠ 0 := by omega
      have habs : ((((j + n + 1 : ℕ) : ℤ)).natAbs : ℝ) = ((j + n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Int.natAbs_natCast (j + n + 1)
      rw [Nat.add_assoc, ← Nat.add_assoc j n 1, ← habs]
      exact hdecay (((j + n + 1 : ℕ) : ℤ)) hne
  have hneg_tail : (∑' j : ℕ, g_neg j) ≤ ∑' j : ℕ, B / ((j + n + 1 : ℕ) : ℝ) ^ M_exp := by
    have h1 := hg_neg.sum_add_tsum_nat_add n
    have hrange0 : ∑ j ∈ Finset.range n, g_neg j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_range] at hj
        have hmem : (-((j + 1 : ℕ) : ℤ)) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        simp only [g_neg, g, hmem, ↓reduceIte]
    rw [hrange0, zero_add] at h1
    rw [← h1]
    refine Summable.tsum_le_tsum (fun j ↦ ?_) ((summable_nat_add_iff n).mpr hg_neg) hsum_shift
    dsimp [g_neg, g]
    split_ifs with hmem
    · exact div_nonneg hB (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · have hne : (-(((j + n + 1 : ℕ) : ℤ))) ≠ 0 := by omega
      have habs : ((-(((j + n + 1 : ℕ) : ℤ))).natAbs : ℝ) = ((j + n + 1 : ℕ) : ℝ) := by
        rw [Int.natAbs_neg]; exact_mod_cast Int.natAbs_natCast (j + n + 1)
      rw [Nat.add_assoc, ← Nat.add_assoc j n 1, ← habs]
      exact hdecay (-(((j + n + 1 : ℕ) : ℤ))) hne
  change (∑' k : ℤ, g k) ≤ polyTailBound B M_exp n
  rw [htsum_split, polyTailBound]
  linarith

/-- For `1 < M_exp`, `polyTailBound B M_exp n → 0` as `n → ∞`. -/
theorem tendsto_polyTailBound_zero {B M_exp : ℝ} (hM : 1 < M_exp) :
    Tendsto (polyTailBound B M_exp) atTop (𝓝 0) := by
  let g : ℕ → ℝ := fun j ↦ B / ((j + 1 : ℕ) : ℝ) ^ M_exp
  have hg : Summable g := by
    have hp := (Real.summable_nat_rpow_inv.mpr hM).mul_left B
    exact ((summable_nat_add_iff 1).mpr hp).congr fun j ↦ by simp [g, div_eq_mul_inv]
  have hrew : polyTailBound B M_exp =
      fun n ↦ 2 * ((∑' j : ℕ, g j) - ∑ j ∈ Finset.range n, g j) := by
    ext n
    have h1 := hg.sum_add_tsum_nat_add n
    have h2 : (∑' j : ℕ, B / ((j + n + 1 : ℕ) : ℝ) ^ M_exp) = ∑' j : ℕ, g (j + n) := rfl
    rw [polyTailBound, h2]; linarith
  rw [hrew]
  have hsub : Tendsto (fun n ↦ (∑' j : ℕ, g j) - ∑ j ∈ Finset.range n, g j) atTop (𝓝 0) := by
    rw [← sub_self (∑' j : ℕ, g j)]
    exact tendsto_const_nhds.sub hg.hasSum.tendsto_sum_nat
  simpa only [mul_zero] using hsub.const_mul 2

/-- 5-node upper-triangular spectral factor $W^{-1}(e^{i\theta})$ from Subsection `\label{sec:NET}`
(lines 393–399 of `arXiv:2208.11980`). -/
noncomputable def benchmarkWInv (θ : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  let z : ℂ := Complex.exp (Complex.I * θ)
  !![(z - 3 / 5) / (z + 1 / 2), 0, 0, (z + 1 / 5) / (z - 3 / 10), 0;
     0, z / (z - 3 / 10), 1 / (z + 1 / 2), 0, 0;
     0, 0, (z + 7 / 10) / (z - 3 / 10), 0, (z + 3 / 10) / (z - 3 / 10);
     0, 0, 0, (z + 1 / 10) / (z + 1 / 2), 0;
     0, 0, 0, 0, (z + 1 / 10) / (z - 1 / 10)]

/-- Benchmark inverse power spectral density $\Phi^{-1}(e^{i\theta}) = W^{-*}(e^{i\theta})
W^{-1}(e^{i\theta})$ for the 5-node Gaussian graphical model in Subsection `\label{sec:NET}`
(lines 391–399). -/
noncomputable def benchmarkPhiInv (θ : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  (benchmarkWInv θ)ᴴ * benchmarkWInv θ

/-- Definitional unfolding of `benchmarkPhiInv`. -/
theorem benchmarkPhiInv_def (θ : ℝ) :
    benchmarkPhiInv θ = (benchmarkWInv θ)ᴴ * benchmarkWInv θ := rfl

/-- `benchmarkPhiInv θ` is Hermitian at every frequency `θ`. -/
theorem isHermitian_benchmarkPhiInv (θ : ℝ) : (benchmarkPhiInv θ).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_self (benchmarkWInv θ)

/-- Exact edge characterization of `graphicalModelGraph benchmarkPhiInv`, matching the 5-node
graphical model in Figure `\label{fig:network}` (edges `{1,4}`, `{2,3}`, `{3,5}` in 1-based
indexing, i.e., `{0,3}`, `{1,2}`, `{2,4}` in `Fin 5`). -/
theorem benchmarkPhiInv_adj_iff (i j : Fin 5) :
    (graphicalModelGraph benchmarkPhiInv).Adj i j ↔
      ({i, j} : Finset (Fin 5)) = {0, 3} ∨
      ({i, j} : Finset (Fin 5)) = {1, 2} ∨
      ({i, j} : Finset (Fin 5)) = {2, 4} := by
  classical
  rw [graphicalModelGraph_adj_iff_of_isHermitian isHermitian_benchmarkPhiInv]
  have h0_mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
    ⟨le_rfl, mul_pos two_pos Real.pi_pos⟩
  fin_cases i <;> fin_cases j <;> dsimp only
  all_goals
    first
    | exact ⟨fun h ↦ False.elim (h.1 rfl), fun h ↦ by revert h; decide⟩
    | refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨by decide, 0, h0_mem, ?_⟩⟩
      simp only [benchmarkPhiInv_def, benchmarkWInv, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_five, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero]
      norm_num
    | refine ⟨fun h ↦ False.elim ?_, fun h ↦ by revert h; decide⟩
      rcases h with ⟨_, θ, _, hne⟩
      apply hne
      simp [benchmarkPhiInv_def, benchmarkWInv, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_five]

end GraphicalModels

/-! ### 4. Subsection 3.1: Automotive Target Parameter Estimation (`\label{sec:RAD}`) -/

section Radar

/-- True 3D automotive radar power spectral density (`\label{sec:RAD}`, lines 712–713):
$\Phi(e^{i\theta}) = |1 - \sum_{j=1}^3 \rho_j e^{i(\omega_j - \theta_j)}|^{-2} + \lambda^2$. -/
noncomputable def radarSpectrum (ρ ω : Fin 3 → ℝ) (lam : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  ‖1 - ∑ j : Fin 3, (ρ j : ℂ) * Complex.exp (Complex.I * ((ω j - θ j : ℝ) : ℂ))‖⁻¹ ^ 2 +
    lam ^ 2

/-- Definitional unfolding of `radarSpectrum`. -/
theorem radarSpectrum_def (ρ ω : Fin 3 → ℝ) (lam : ℝ) (θ : Fin 3 → ℝ) :
    radarSpectrum ρ ω lam θ =
      ‖1 - ∑ j : Fin 3, (ρ j : ℂ) * Complex.exp (Complex.I * ((ω j - θ j : ℝ) : ℂ))‖⁻¹ ^ 2 +
        lam ^ 2 := rfl

private noncomputable def radarPhaseSum (ρ ω θ : Fin 3 → ℝ) : ℂ :=
  ∑ j : Fin 3, (ρ j : ℂ) * Complex.exp (Complex.I * ((ω j - θ j : ℝ) : ℂ))

private lemma radarPhaseSum_self {ρ ω : Fin 3 → ℝ} :
    radarPhaseSum ρ ω ω = ((∑ j : Fin 3, ρ j : ℝ) : ℂ) := by
  simp [radarPhaseSum]

private lemma norm_radarPhaseSum_le {ρ ω θ : Fin 3 → ℝ} (hρ_pos : ∀ j, 0 < ρ j) :
    ‖radarPhaseSum ρ ω θ‖ ≤ ∑ j : Fin 3, ρ j := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ_pos j),
    show Complex.I * ((ω j - θ j : ℝ) : ℂ) = ((ω j - θ j : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma radarSpectrum_at_peak {ρ ω : Fin 3 → ℝ} (hρ_sum : ∑ j : Fin 3, ρ j < 1)
    (lam : ℝ) :
    radarSpectrum ρ ω lam ω = (1 - ∑ j : Fin 3, ρ j)⁻¹ ^ 2 + lam ^ 2 := by
  rw [radarSpectrum_def]
  change ‖1 - radarPhaseSum ρ ω ω‖⁻¹ ^ 2 + lam ^ 2 = _
  rw [radarPhaseSum_self, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hρ_sum)]

/-- Global peak upper bound: for `0 < ρ j` with `∑ j, ρ j < 1`, the radar spectrum
`radarSpectrum ρ ω lam θ` attains its global maximum at `θ = ω`
(Subsection `\label{sec:RAD}`, line 714). -/
theorem radarSpectrum_le_peak {ρ ω : Fin 3 → ℝ} (hρ_pos : ∀ j, 0 < ρ j)
    (hρ_sum : ∑ j : Fin 3, ρ j < 1) (lam : ℝ) (θ : Fin 3 → ℝ) :
    radarSpectrum ρ ω lam θ ≤ radarSpectrum ρ ω lam ω := by
  rw [radarSpectrum_at_peak hρ_sum, radarSpectrum_def]
  change ‖1 - radarPhaseSum ρ ω θ‖⁻¹ ^ 2 + lam ^ 2 ≤ (1 - ∑ j : Fin 3, ρ j)⁻¹ ^ 2 + lam ^ 2
  have h1s_pos : 0 < 1 - ∑ j : Fin 3, ρ j := sub_pos.mpr hρ_sum
  have hlow : 1 - ∑ j : Fin 3, ρ j ≤ ‖1 - radarPhaseSum ρ ω θ‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (radarPhaseSum ρ ω θ)
    rw [norm_one] at h1
    linarith [norm_radarPhaseSum_le (ω := ω) (θ := θ) hρ_pos]
  have hsq : ‖1 - radarPhaseSum ρ ω θ‖⁻¹ ^ 2 ≤ (1 - ∑ j : Fin 3, ρ j)⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ h1s_pos hlow) 2
  linarith

private lemma cos_eq_one_iff_of_abs_lt_two_pi {x : ℝ} (hx : |x| < 2 * Real.pi) :
    Real.cos x = 1 ↔ x = 0 := by
  refine ⟨fun hcos ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hsin2 : Real.sin x ^ 2 = 0 := by nlinarith [Real.sin_sq_add_cos_sq x]
  have hsin : Real.sin x = 0 := sq_eq_zero_iff.mp hsin2
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [← hk, abs_mul, abs_of_pos hpi] at hx
  have hk_abs : |(k : ℝ)| < 2 := by nlinarith
  have hk_int : -2 < k ∧ k < 2 := by
    rw [abs_lt] at hk_abs
    exact ⟨by exact_mod_cast hk_abs.1, by exact_mod_cast hk_abs.2⟩
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · simp [← hk] at hcos
    norm_num at hcos
  · simp [← hk]
  · simp [← hk] at hcos
    norm_num at hcos

/-- Uniqueness of the spectral peak on the 3D torus $\mathbb{T}^3 = [0, 2\pi)^3$:
for `ω ∈ torusCube 3` and `θ ∈ torusCube 3`, `radarSpectrum ρ ω lam θ = radarSpectrum ρ ω lam ω`
if and only if `θ = ω` (Subsection `\label{sec:RAD}`, lines 714 and 723). -/
theorem radarSpectrum_eq_peak_iff {ρ ω : Fin 3 → ℝ} (hρ_pos : ∀ j, 0 < ρ j)
    (hρ_sum : ∑ j : Fin 3, ρ j < 1) (lam : ℝ) (hω : ω ∈ torusCube 3)
    {θ : Fin 3 → ℝ} (hθ : θ ∈ torusCube 3) :
    radarSpectrum ρ ω lam θ = radarSpectrum ρ ω lam ω ↔ θ = ω := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  rw [radarSpectrum_at_peak hρ_sum, radarSpectrum_def] at heq
  change ‖1 - radarPhaseSum ρ ω θ‖⁻¹ ^ 2 + lam ^ 2 = (1 - ∑ j : Fin 3, ρ j)⁻¹ ^ 2 + lam ^ 2 at heq
  have hinv_sq : ‖1 - radarPhaseSum ρ ω θ‖⁻¹ ^ 2 = (1 - ∑ j : Fin 3, ρ j)⁻¹ ^ 2 :=
    add_right_cancel heq
  have h1s_pos : 0 < 1 - ∑ j : Fin 3, ρ j := sub_pos.mpr hρ_sum
  have hinv_eq : ‖1 - radarPhaseSum ρ ω θ‖⁻¹ = (1 - ∑ j : Fin 3, ρ j)⁻¹ := by
    have h1 := sq_eq_sq₀ (inv_nonneg.mpr (norm_nonneg (1 - radarPhaseSum ρ ω θ)))
      (inv_nonneg.mpr h1s_pos.le)
    exact h1.mp hinv_sq
  have hnorm_eq : ‖1 - radarPhaseSum ρ ω θ‖ = 1 - ∑ j : Fin 3, ρ j :=
    (inv_inj (a := ‖1 - radarPhaseSum ρ ω θ‖) (b := 1 - ∑ j : Fin 3, ρ j)).mp hinv_eq
  set z : ℂ := radarPhaseSum ρ ω θ
  set s : ℝ := ∑ j : Fin 3, ρ j
  have hz_le : ‖z‖ ≤ s := norm_radarPhaseSum_le hρ_pos
  have hre_ge : s ≤ z.re := by
    have hre1 : (1 - z).re ≤ ‖1 - z‖ := Complex.re_le_norm (1 - z)
    rw [Complex.sub_re, Complex.one_re, hnorm_eq] at hre1
    linarith
  have hre_eq : z.re = s := le_antisymm ((Complex.re_le_norm z).trans hz_le) hre_ge
  have hz_re : z.re = ∑ j : Fin 3, ρ j * Real.cos (ω j - θ j) := by
    simp only [z, radarPhaseSum, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show Complex.I * ((ω j - θ j : ℝ) : ℂ) = ((ω j - θ j : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I_re]
  have hsum_zero : ∑ j : Fin 3, ρ j * (1 - Real.cos (ω j - θ j)) = 0 := by
    have h1 : ∑ j : Fin 3, ρ j * (1 - Real.cos (ω j - θ j)) = s - z.re := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hz_re, s]
    linarith
  have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      0 ≤ ρ j * (1 - Real.cos (ω j - θ j)) := fun j _ ↦
    mul_nonneg (hρ_pos j).le (sub_nonneg.mpr (Real.cos_le_one _))
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero
  rw [mem_torusCube] at hω hθ
  ext j
  have hj := hall j (Finset.mem_univ j)
  have hcos1 : Real.cos (ω j - θ j) = 1 := by
    rcases mul_eq_zero.mp hj with hρ0 | h1c
    · exact False.elim ((hρ_pos j).ne' hρ0)
    · linarith
  have habs : |ω j - θ j| < 2 * Real.pi := by
    rw [abs_lt]
    exact ⟨by linarith [(hω j).1, (hθ j).2], by linarith [(hω j).2, (hθ j).1]⟩
  have hsub0 : ω j - θ j = 0 := (cos_eq_one_iff_of_abs_lt_two_pi habs).mp hcos1
  linarith

end Radar

end Papers.arxiv_2208_11980
