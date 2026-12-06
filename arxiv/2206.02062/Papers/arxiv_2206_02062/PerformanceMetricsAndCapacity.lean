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

public import Papers.arxiv_2206_02062.DistortionAndShotNoise
public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.InformationTheory.KullbackLeibler.AdditiveGaussianChannel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Compact

/-!
# System Performance Metrics, Capacity Upper Bound, BER, and Clipping Optimization

Formalization of Section 3 (Eqs. (57)–(60)) and Section 4 (clipping optimization, adaptive $M$-QAM
spectral efficiency, and Table I benchmark system evaluation) of *Performance Analysis of
SPAD-Based Optical Wireless Communication with OFDM* (`arXiv:2206.02062v1`) under standard Lean
axioms.

## Source correspondence

`SPAD_OFDM.tex` (Section 3, lines 390–406, Eqs. (57)–(60);
Section 4, lines 407–503, Table I, Figs. 4–10).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2206_02062

/-! ### 1. SDNR, SSNR, SNR, and Spectral Efficiency Upper Bound -/

section SnrAndCapacity

/-- Signal-to-distortion-noise ratio
$\gamma_{\mathrm{d}} = \alpha^2 \frac{K}{K-2} / \sigma_{W_{\mathrm{d}}}^2$ (Eq. (59)). -/
@[nolint defsWithUnderscore]
public def ofdmSDNR (α σWd2 : ℝ) (K : ℕ) : ℝ := α ^ 2 * ((K : ℝ) / ((K : ℝ) - 2)) / σWd2

/-- Definitional formula for `ofdmSDNR`. -/
public theorem ofdmSDNR_def (α σWd2 : ℝ) (K : ℕ) :
    ofdmSDNR α σWd2 K = α ^ 2 * ((K : ℝ) / ((K : ℝ) - 2)) / σWd2 := by rfl

/-- Signal-to-shot-noise ratio
$\gamma_{\mathrm{s}} = \alpha^2 \frac{K}{K-2} / \sigma_{W_{\mathrm{s}}}^2$ (Eq. (59)). -/
@[nolint defsWithUnderscore]
public def ofdmSSNR (α σWs2 : ℝ) (K : ℕ) : ℝ := α ^ 2 * ((K : ℝ) / ((K : ℝ) - 2)) / σWs2

/-- Definitional formula for `ofdmSSNR`. -/
public theorem ofdmSSNR_def (α σWs2 : ℝ) (K : ℕ) :
    ofdmSSNR α σWs2 K = α ^ 2 * ((K : ℝ) / ((K : ℝ) - 2)) / σWs2 := by rfl

/-- Total frequency-domain signal-to-noise ratio
$\gamma = \alpha^2 \frac{K}{K-2} / (\sigma_{W_{\mathrm{d}}}^2 + \sigma_{W_{\mathrm{s}}}^2)$
(Eq. (58)). -/
@[nolint defsWithUnderscore]
public def ofdmSNR (α σWd2 σWs2 : ℝ) (K : ℕ) : ℝ :=
  α ^ 2 * ((K : ℝ) / ((K : ℝ) - 2)) / (σWd2 + σWs2)

/-- Definitional formula for `ofdmSNR`. -/
public theorem ofdmSNR_def (α σWd2 σWs2 : ℝ) (K : ℕ) :
    ofdmSNR α σWd2 σWs2 K = α ^ 2 * ((K : ℝ) / ((K : ℝ) - 2)) / (σWd2 + σWs2) := by rfl

/-- Harmonic combination identity
$\gamma = (\gamma_{\mathrm{d}}^{-1} + \gamma_{\mathrm{s}}^{-1})^{-1}$ (Eq. (58)). -/
public theorem ofdmSNR_eq_harmonic {α σWd2 σWs2 : ℝ} {K : ℕ} (hα : α ≠ 0)
    (hWd : 0 < σWd2) (hWs : 0 < σWs2) (hK : 2 < K) :
    ofdmSNR α σWd2 σWs2 K =
      ((ofdmSDNR α σWd2 K)⁻¹ + (ofdmSSNR α σWs2 K)⁻¹)⁻¹ := by
  have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK2 : (K : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < K := by exact_mod_cast hK
    linarith
  have hsum : σWd2 + σWs2 ≠ 0 := (add_pos hWd hWs).ne'
  rw [ofdmSNR_def, ofdmSDNR_def, ofdmSSNR_def]
  field_simp [hα, hWd.ne', hWs.ne', hKR, hK2, hsum]

/-- Strict positivity of `ofdmSNR` under nonzero gain, positive noise variances, and `2 < K`. -/
public theorem ofdmSNR_pos {α σWd2 σWs2 : ℝ} {K : ℕ} (hα : α ≠ 0)
    (hWd : 0 < σWd2) (hWs : 0 < σWs2) (hK : 2 < K) :
    0 < ofdmSNR α σWd2 σWs2 K := by
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hK2 : 0 < (K : ℝ) - 2 := by
    have : (2 : ℝ) < K := by exact_mod_cast hK
    linarith
  rw [ofdmSNR_def]
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  positivity

/-- Total SNR is strictly bounded above by the distortion-noise ratio `ofdmSDNR`. -/
public theorem ofdmSNR_lt_ofdmSDNR {α σWd2 σWs2 : ℝ} {K : ℕ} (hα : α ≠ 0)
    (hWd : 0 < σWd2) (hWs : 0 < σWs2) (hK : 2 < K) :
    ofdmSNR α σWd2 σWs2 K < ofdmSDNR α σWd2 K := by
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hK2 : 0 < (K : ℝ) - 2 := by
    have : (2 : ℝ) < K := by exact_mod_cast hK
    linarith
  have hnum : 0 < α ^ 2 * ((K : ℝ) / ((K : ℝ) - 2)) :=
    mul_pos (sq_pos_of_ne_zero hα) (div_pos hKR hK2)
  rw [ofdmSNR_def, ofdmSDNR_def]
  exact div_lt_div_of_pos_left hnum hWd (by linarith)

/-- Total SNR is strictly bounded above by the shot-noise ratio `ofdmSSNR`. -/
public theorem ofdmSNR_lt_ofdmSSNR {α σWd2 σWs2 : ℝ} {K : ℕ} (hα : α ≠ 0)
    (hWd : 0 < σWd2) (hWs : 0 < σWs2) (hK : 2 < K) :
    ofdmSNR α σWd2 σWs2 K < ofdmSSNR α σWs2 K := by
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hK2 : 0 < (K : ℝ) - 2 := by
    have : (2 : ℝ) < K := by exact_mod_cast hK
    linarith
  have hnum : 0 < α ^ 2 * ((K : ℝ) / ((K : ℝ) - 2)) :=
    mul_pos (sq_pos_of_ne_zero hα) (div_pos hKR hK2)
  rw [ofdmSNR_def, ofdmSSNR_def]
  exact div_lt_div_of_pos_left hnum hWs (by linarith)

/-- Ideal-receiver SDNR invariance: for an ideal linear photon-counting receiver
($\tau_{\mathrm{d}} = 0$), the SDNR depends only on $(\kappa_{\mathrm{b}}, \kappa_{\mathrm{t}})$
and $K$, and is independent of optical power scaling, channel loss, $T_{\mathrm{s}}$, and
offset $\psi_2$. -/
public theorem ofdmSDNR_ideal_eq_normalized {cs δ κb κt Ts : ℝ} {K : ℕ}
    (hcs : cs ≠ 0) (hδ : δ ≠ 0) (hTs : Ts ≠ 0) (hκ : κb < κt) (hK : 2 < K) :
    ofdmSDNR (spadGainIdeal (cs * δ) Ts κb κt) (spadDistortNoiseVarIdeal (cs * δ) κb κt Ts) K =
      ofdmSDNR (spadGainIdeal 1 1 κb κt) (spadDistortNoiseVarIdeal 1 κb κt 1) K := by
  let c : ℝ := cs * δ * Ts
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero hcs hδ) hTs
  have hden : spadDistortNoiseVarIdeal 1 κb κt 1 ≠ 0 :=
    (spadDistortNoiseVarIdeal_pos hκ one_ne_zero one_ne_zero).ne'
  have hK2 : (K : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < K := by exact_mod_cast hK
    linarith
  have hg : spadGainIdeal (cs * δ) Ts κb κt = c * spadGainIdeal 1 1 κb κt := by
    rw [spadGainIdeal_def, spadGainIdeal_def]
    ring
  have hv : spadDistortNoiseVarIdeal (cs * δ) κb κt Ts =
      c ^ 2 * spadDistortNoiseVarIdeal 1 κb κt 1 := by
    rw [spadDistortNoiseVarIdeal_def, spadDistortNoiseVarIdeal_def]
    dsimp [c]
    ring
  rw [ofdmSDNR_def, ofdmSDNR_def, hg, hv, mul_pow]
  field_simp [hc, hden, hK2]

/-- Achievable spectral efficiency upper bound $\varsigma_{\mathrm{upper}} = \log_2(1 + \gamma)$
for the equivalent additive Gaussian noise subcarrier channel (Eq. (57)). -/
@[nolint defsWithUnderscore]
public def ofdmSpectralEfficiencyUpper (γ : ℝ) : ℝ := Real.logb 2 (1 + γ)

/-- Definitional formula for `ofdmSpectralEfficiencyUpper`. -/
public theorem ofdmSpectralEfficiencyUpper_def (γ : ℝ) :
    ofdmSpectralEfficiencyUpper γ = Real.logb 2 (1 + γ) := by rfl

/-- Real-channel Gaussian maximum-entropy upper bound: if `P_Y` is a square-integrable
probability measure on `ℝ` with `Var[id; P_Y] ≤ P_sig + σ2` (`0 ≤ P_sig`, `0 < σ2`), then its
differential entropy excess over `N(0, σ2)` is at most `(1 / 2) * log(1 + P_sig / σ2)`. -/
public theorem diffEntropy_sub_gaussianReal_le {P_Y : Measure ℝ} [IsProbabilityMeasure P_Y]
    (h2 : MemLp id 2 P_Y) {P_sig σ2 : ℝ} (hP : 0 ≤ P_sig) (hσ : 0 < σ2)
    (hvar : Var[id; P_Y] ≤ P_sig + σ2) :
    InformationTheory.diffEntropy P_Y - InformationTheory.diffEntropy (gaussianReal 0 σ2.toNNReal) ≤
      ((1 / 2 * Real.log (1 + P_sig / σ2) : ℝ) : EReal) := by
  have hv_pos : 0 < P_sig + σ2 := by linarith
  have hv_nn : σ2.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hσ).ne'
  have hbound := InformationTheory.diffEntropy_le_of_variance_le h2 hv_pos hvar
  have hgauss := InformationTheory.diffEntropy_gaussianReal 0 hv_nn
  rw [Real.coe_toNNReal σ2 hσ.le] at hgauss
  rw [hgauss]
  refine EReal.sub_le_of_le_add (hbound.trans_eq ?_)
  rw [← EReal.coe_add]
  congr 1
  have hratio : (1 + P_sig / σ2) * (2 * Real.pi * Real.exp 1 * σ2) =
      2 * Real.pi * Real.exp 1 * (P_sig + σ2) := by
    field_simp [hσ.ne']
    ring
  have hlog : Real.log (1 + P_sig / σ2) + Real.log (2 * Real.pi * Real.exp 1 * σ2) =
      Real.log (2 * Real.pi * Real.exp 1 * (P_sig + σ2)) := by
    rw [← Real.log_mul (by positivity) (by positivity), hratio]
  linarith

/-- Isometric identification of $\mathbb{C}$ with `EuclideanSpace ℝ (Fin 2)` via real and
imaginary parts. -/
@[nolint defsWithUnderscore]
public def complexToR2 : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 ![z.re, z.im]
  invFun v := ⟨v 0, v 1⟩
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' r z := by ext i; fin_cases i <;> simp
  left_inv z := Complex.ext rfl rfl
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' z := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply, ← sq]

private lemma aemeasurable_complexToR2_of_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℂ} {SigmaW : Matrix (Fin 2) (Fin 2) ℝ}
    (hSigmaW : SigmaW.PosDef)
    (hW : P.map (fun ω ↦ complexToR2 (W ω)) = multivariateGaussian 0 SigmaW) :
    AEMeasurable (fun ω ↦ complexToR2 (W ω)) P := by
  by_contra hnot
  have hmap : P.map (fun ω ↦ complexToR2 (W ω)) =
      Measure.dirac (Classical.ofNonempty : EuclideanSpace ℝ (Fin 2)) := by
    simp [hnot, IsProbabilityMeasure.ne_zero P]
  have h1 : multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) SigmaW
      ({(Classical.ofNonempty : EuclideanSpace ℝ (Fin 2))} :
        Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
    rw [← hW, hmap, Measure.dirac_apply' _ (MeasurableSet.singleton _)]; simp
  have : Nontrivial (EuclideanSpace ℝ (Fin 2)) := ⟨⟨0, EuclideanSpace.single 0 1, fun h0 ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp at h⟩⟩
  exact one_ne_zero (h1.symm.trans
    (InformationTheory.multivariateGaussian_absolutelyContinuous_volume 0 hSigmaW
      (measure_singleton _)))

/-- Complex-subcarrier capacity upper bound (Eq. (57)): for a square-integrable complex channel
input `X : Ω → ℂ` with total average power `∫ ω, ‖X ω‖ ^ 2 ∂P ≤ P_sig` (`0 ≤ P_sig`) and
independent circularly symmetric complex additive Gaussian noise `W : Ω → ℂ` of total variance
`σ2 > 0` (`P.map (complexToR2 ∘ W) = multivariateGaussian 0 ((σ2 / 2) • 1)`), the mutual
information `I(X; X + W)` (in nats) is bounded above by
`ENNReal.ofReal (Real.log 2 * ofdmSpectralEfficiencyUpper (P_sig / σ2))`. -/
public theorem complexSubcarrier_mutualInfo_le_ofdmSpectralEfficiencyUpper
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X W : Ω → ℂ} (hX2 : MemLp X 2 P) (hindep : IndepFun X W P)
    {P_sig σ2 : ℝ} (hP : 0 ≤ P_sig) (hσ : 0 < σ2)
    (hpow : ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ P_sig)
    (hW : P.map (fun ω ↦ complexToR2 (W ω)) =
      multivariateGaussian 0 ((σ2 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) :
    InformationTheory.mutualInfoRV X (fun ω ↦ X ω + W ω) P ≤
      ENNReal.ofReal (Real.log 2 * ofdmSpectralEfficiencyUpper (P_sig / σ2)) := by
  let Xv : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ complexToR2 (X ω)
  let Wv : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ complexToR2 (W ω)
  let SigmaW : Matrix (Fin 2) (Fin 2) ℝ := (σ2 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let SigmaX : Matrix (Fin 2) (Fin 2) ℝ := TauCeti.covMatrix (P.map Xv)
  have hXv2 : MemLp Xv 2 P :=
    hX2.mono (complexToR2.continuous.aestronglyMeasurable.comp_aemeasurable
      hX2.aestronglyMeasurable.aemeasurable) (.of_forall fun ω ↦ by
        change ‖complexToR2 (X ω)‖ ≤ ‖X ω‖
        rw [complexToR2.norm_map])
  have hSigmaW : SigmaW.PosDef := Matrix.PosDef.one.smul (by positivity)
  have hWm : AEMeasurable Wv P := aemeasurable_complexToR2_of_multivariateGaussian hSigmaW hW
  have hind_v : IndepFun Xv Wv P :=
    hindep.comp complexToR2.continuous.measurable complexToR2.continuous.measurable
  have hmi_eq : InformationTheory.mutualInfoRV X (fun ω ↦ X ω + W ω) P ≤
      InformationTheory.mutualInfoRV Xv (fun ω ↦ Xv ω + Wv ω) P := by
    have h1 : X = complexToR2.symm ∘ Xv := by ext ω; simp [Xv]
    have h2 : (fun ω ↦ X ω + W ω) = complexToR2.symm ∘ (fun ω ↦ Xv ω + Wv ω) := by
      ext ω; simp [Xv, Wv, ← map_add]
    calc InformationTheory.mutualInfoRV X (fun ω ↦ X ω + W ω) P
        = InformationTheory.mutualInfoRV (complexToR2.symm ∘ Xv)
            (complexToR2.symm ∘ (fun ω ↦ Xv ω + Wv ω)) P := by rw [← h1, ← h2]
      _ ≤ InformationTheory.mutualInfoRV Xv (fun ω ↦ Xv ω + Wv ω) P :=
        InformationTheory.mutualInfoRV_comp_le hXv2.aestronglyMeasurable.aemeasurable
          (hXv2.aestronglyMeasurable.aemeasurable.add hWm)
          complexToR2.symm.continuous.measurable complexToR2.symm.continuous.measurable
  have hmi_bound := InformationTheory.mutualInfoRV_add_gaussian_le hind_v hXv2 hSigmaW hW
  have hmapX : MemLp id 2 (P.map Xv) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hXv2.aestronglyMeasurable.aemeasurable).2 hXv2
  have hSigmaX_psd : SigmaX.PosSemidef := TauCeti.posSemidef_covMatrix (P.map Xv) hmapX
  have hSigmaX_symm : SigmaX 1 0 = SigmaX 0 1 :=
    (hSigmaX_psd.isHermitian.apply 1 0).symm
  have hcoord_mem : ∀ i : Fin 2, MemLp (fun ω ↦ Xv ω i) 2 P := fun i ↦ by
    refine hXv2.mono ((EuclideanSpace.proj i).continuous.aestronglyMeasurable.comp_aemeasurable
      hXv2.aestronglyMeasurable.aemeasurable) (.of_forall fun ω ↦ ?_)
    exact PiLp.norm_apply_le (Xv ω) i
  have hdiag_var : ∀ i : Fin 2,
      SigmaX i i = ProbabilityTheory.covariance (fun ω ↦ Xv ω i) (fun ω ↦ Xv ω i) P :=
    fun i ↦ by
      change TauCeti.covMatrix (P.map Xv) i i =
        ProbabilityTheory.covariance (fun ω ↦ Xv ω i) (fun ω ↦ Xv ω i) P
      rw [TauCeti.covMatrix_apply (P.map Xv) i i]
      exact covariance_map (μ := P) (EuclideanSpace.proj i).continuous.aestronglyMeasurable
        (EuclideanSpace.proj i).continuous.aestronglyMeasurable
        hXv2.aestronglyMeasurable.aemeasurable
  have hdiag_le : ∀ i : Fin 2,
      SigmaX i i ≤ ∫ ω, (Xv ω i) ^ 2 ∂P := fun i ↦ by
    rw [hdiag_var i, ProbabilityTheory.covariance_eq_sub (hcoord_mem i) (hcoord_mem i)]
    have hsq : ∀ ω, ((fun ω ↦ Xv ω i) * fun ω ↦ Xv ω i) ω = (Xv ω i) ^ 2 :=
      fun ω ↦ (sq _).symm
    simp_rw [hsq]
    exact sub_le_self _ (mul_self_nonneg _)
  have htrace_le : SigmaX 0 0 + SigmaX 1 1 ≤ P_sig := by
    have h0 := hdiag_le 0
    have h1 := hdiag_le 1
    have hsum_int :
        (∫ ω, (Xv ω 0) ^ 2 ∂P) + (∫ ω, (Xv ω 1) ^ 2 ∂P) = ∫ ω, ‖X ω‖ ^ 2 ∂P := by
      have hi0 : Integrable (fun ω ↦ (Xv ω 0) ^ 2) P := (hcoord_mem 0).integrable_sq
      have hi1 : Integrable (fun ω ↦ (Xv ω 1) ^ 2) P := (hcoord_mem 1).integrable_sq
      rw [← integral_add hi0 hi1]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
      rfl
    linarith
  have h00_nn : 0 ≤ SigmaX 0 0 := hSigmaX_psd.diag_nonneg
  have h11_nn : 0 ≤ SigmaX 1 1 := hSigmaX_psd.diag_nonneg
  have hdet_W : SigmaW.det = (σ2 / 2) ^ 2 := by
    rw [Matrix.det_fin_two]
    simp [SigmaW]
    ring
  have hdet_XW_le : (SigmaX + SigmaW).det ≤ ((P_sig + σ2) / 2) ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.add_apply, SigmaW, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.isValue]
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, add_zero, hSigmaX_symm]
    have h1 : (SigmaX 0 0 + σ2 / 2) * (SigmaX 1 1 + σ2 / 2) - SigmaX 0 1 * SigmaX 0 1 ≤
        (SigmaX 0 0 + σ2 / 2) * (SigmaX 1 1 + σ2 / 2) :=
      sub_le_self _ (mul_self_nonneg _)
    have h2 : (SigmaX 0 0 + σ2 / 2) * (SigmaX 1 1 + σ2 / 2) ≤
        ((SigmaX 0 0 + SigmaX 1 1 + σ2) / 2) ^ 2 := by
      have hdiff : ((SigmaX 0 0 + SigmaX 1 1 + σ2) / 2) ^ 2 -
          (SigmaX 0 0 + σ2 / 2) * (SigmaX 1 1 + σ2 / 2) =
          ((SigmaX 0 0 - SigmaX 1 1) / 2) ^ 2 := by ring
      linarith [sq_nonneg ((SigmaX 0 0 - SigmaX 1 1) / 2)]
    have h3 : ((SigmaX 0 0 + SigmaX 1 1 + σ2) / 2) ^ 2 ≤ ((P_sig + σ2) / 2) ^ 2 := by
      have ha : 0 ≤ (SigmaX 0 0 + SigmaX 1 1 + σ2) / 2 := by linarith
      have hb : (SigmaX 0 0 + SigmaX 1 1 + σ2) / 2 ≤ (P_sig + σ2) / 2 := by linarith
      nlinarith
    linarith
  have hdet_XW_pos : 0 < (SigmaX + SigmaW).det :=
    (InformationTheory.posDef_covMatrix_add_of_posDef hXv2 hSigmaW).det_pos
  have hdet_W_pos : 0 < SigmaW.det := hSigmaW.det_pos
  have hratio_le : (SigmaX + SigmaW).det / SigmaW.det ≤ (1 + P_sig / σ2) ^ 2 := by
    have hdiv_eq : ((P_sig + σ2) / 2) ^ 2 / (σ2 / 2) ^ 2 = (1 + P_sig / σ2) ^ 2 := by
      field_simp [hσ.ne']
      ring
    rw [← hdiv_eq, ← hdet_W]
    exact div_le_div_of_nonneg_right hdet_XW_le hdet_W_pos.le
  have hlog_le : 2⁻¹ * Real.log ((SigmaX + SigmaW).det / SigmaW.det) ≤
      Real.log 2 * ofdmSpectralEfficiencyUpper (P_sig / σ2) := by
    have hlog1 : Real.log ((SigmaX + SigmaW).det / SigmaW.det) ≤
        Real.log ((1 + P_sig / σ2) ^ 2) :=
      Real.log_le_log (div_pos hdet_XW_pos hdet_W_pos) hratio_le
    rw [Real.log_pow, Nat.cast_ofNat] at hlog1
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hse : Real.log 2 * ofdmSpectralEfficiencyUpper (P_sig / σ2) =
        Real.log (1 + P_sig / σ2) := by
      rw [ofdmSpectralEfficiencyUpper_def, Real.logb, mul_div_cancel₀ _ hlog2]
    rw [hse]
    linarith
  exact hmi_eq.trans (hmi_bound.trans (ENNReal.ofReal_le_ofReal hlog_le))

/-- Real-valued bit-rate form of the complex-subcarrier Gaussian capacity upper bound (Eq. (57)):
under the hypotheses of `complexSubcarrier_mutualInfo_le_ofdmSpectralEfficiencyUpper`, the mutual
information in bits satisfies
`I(X; X + W).toReal / Real.log 2 ≤ ofdmSpectralEfficiencyUpper (P_sig / σ2)`. -/
public theorem complexSubcarrier_toReal_mutualInfo_le_ofdmSpectralEfficiencyUpper
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X W : Ω → ℂ} (hX2 : MemLp X 2 P) (hindep : IndepFun X W P)
    {P_sig σ2 : ℝ} (hP : 0 ≤ P_sig) (hσ : 0 < σ2)
    (hpow : ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ P_sig)
    (hW : P.map (fun ω ↦ complexToR2 (W ω)) =
      multivariateGaussian 0 ((σ2 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) :
    (InformationTheory.mutualInfoRV X (fun ω ↦ X ω + W ω) P).toReal / Real.log 2 ≤
      ofdmSpectralEfficiencyUpper (P_sig / σ2) := by
  have hmi := complexSubcarrier_mutualInfo_le_ofdmSpectralEfficiencyUpper
    hX2 hindep hP hσ hpow hW
  have htoReal : (InformationTheory.mutualInfoRV X (fun ω ↦ X ω + W ω) P).toReal ≤
      Real.log 2 * ofdmSpectralEfficiencyUpper (P_sig / σ2) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmi
    have hnn : 0 ≤ Real.log 2 * ofdmSpectralEfficiencyUpper (P_sig / σ2) := by
      have hlog : 0 ≤ ofdmSpectralEfficiencyUpper (P_sig / σ2) := by
        rw [ofdmSpectralEfficiencyUpper_def]
        exact Real.logb_nonneg one_lt_two (by linarith [div_nonneg hP hσ.le])
      exact mul_nonneg (Real.log_pos one_lt_two).le hlog
    rwa [ENNReal.toReal_ofReal hnn] at h1
  exact (div_le_iff₀' (Real.log_pos one_lt_two)).mpr htoReal

/-- Scaled complex-subcarrier capacity upper bound for channel $Y = \alpha X + W$: for
square-integrable `X : Ω → ℂ` with `∫ ω, ‖X ω‖ ^ 2 ∂P ≤ P_sig` and independent circularly
symmetric Gaussian noise `W` of total variance `σ2 > 0`,
`I(X; α • X + W) ≤ ENNReal.ofReal (Real.log 2 * ofdmSpectralEfficiencyUpper (α ^ 2 * P_sig / σ2))`.
-/
public theorem complexSubcarrier_scaled_mutualInfo_le_ofdmSpectralEfficiencyUpper
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X W : Ω → ℂ} (hX2 : MemLp X 2 P) (hindep : IndepFun X W P)
    (α : ℝ) {P_sig σ2 : ℝ} (hP : 0 ≤ P_sig) (hσ : 0 < σ2)
    (hpow : ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ P_sig)
    (hW : P.map (fun ω ↦ complexToR2 (W ω)) =
      multivariateGaussian 0 ((σ2 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) :
    InformationTheory.mutualInfoRV X (fun ω ↦ (α : ℂ) * X ω + W ω) P ≤
      ENNReal.ofReal (Real.log 2 * ofdmSpectralEfficiencyUpper (α ^ 2 * P_sig / σ2)) := by
  have hSigmaW : ((σ2 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by positivity)
  have hWvm : AEMeasurable (fun ω ↦ complexToR2 (W ω)) P :=
    aemeasurable_complexToR2_of_multivariateGaussian hSigmaW hW
  have hWm : AEMeasurable W P := by
    have hcomp : W = complexToR2.symm ∘ (fun ω ↦ complexToR2 (W ω)) := by ext ω; simp
    rw [hcomp]
    exact complexToR2.symm.continuous.measurable.comp_aemeasurable hWvm
  by_cases hα : α = 0
  · subst hα
    have hzero : (fun ω ↦ (0 : ℂ) * X ω + W ω) = W := by ext ω; simp
    simp only [Complex.ofReal_zero]
    rw [hzero, (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun
      hX2.aestronglyMeasurable.aemeasurable hWm).mpr hindep]
    positivity
  · let S : Ω → ℂ := fun ω ↦ (α : ℂ) * X ω
    have hS2 : MemLp S 2 P := hX2.const_mul (α : ℂ)
    have hind_S : IndepFun S W P := hindep.comp (measurable_const_mul _) measurable_id
    have hpow_S : ∫ ω, ‖S ω‖ ^ 2 ∂P ≤ α ^ 2 * P_sig := by
      have hnorm : ∀ ω, ‖S ω‖ ^ 2 = α ^ 2 * ‖X ω‖ ^ 2 := fun ω ↦ by
        simp [S, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      simp_rw [hnorm]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hpow (sq_nonneg α)
    have hmi_S := complexSubcarrier_mutualInfo_le_ofdmSpectralEfficiencyUpper
      hS2 hind_S (mul_nonneg (sq_nonneg α) hP) hσ hpow_S hW
    have hmi_le : InformationTheory.mutualInfoRV X (fun ω ↦ S ω + W ω) P ≤
        InformationTheory.mutualInfoRV S (fun ω ↦ S ω + W ω) P := by
      have hX_eq : X = (fun z : ℂ ↦ ((α : ℂ)⁻¹) * z) ∘ S := by
        ext ω; simp [S, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hα)]
      rw [hX_eq]
      exact InformationTheory.mutualInfoRV_comp_le hS2.aestronglyMeasurable.aemeasurable
        (hS2.aestronglyMeasurable.aemeasurable.add hWm) (measurable_const_mul _) measurable_id
    exact hmi_le.trans hmi_S

end SnrAndCapacity

/-! ### 2. $M$-QAM BER and Symmetric Clipping Optimization -/

section BerAndOptimization

/-- Analytical bit error rate (BER) formula for $M$-QAM transmission at SNR $\gamma$
(Eq. (60)). -/
@[nolint defsWithUnderscore]
public def qamBER (M : ℕ) (γ : ℝ) : ℝ :=
  4 * (Real.sqrt M - 1) / (Real.sqrt M * Real.logb 2 M) *
      gaussianQ (Real.sqrt (3 * γ / ((M : ℝ) - 1))) +
    4 * (Real.sqrt M - 2) / (Real.sqrt M * Real.logb 2 M) *
      gaussianQ (3 * Real.sqrt (3 * γ / ((M : ℝ) - 1)))

/-- Definitional formula for `qamBER`. -/
public theorem qamBER_def (M : ℕ) (γ : ℝ) :
    qamBER M γ =
      4 * (Real.sqrt M - 1) / (Real.sqrt M * Real.logb 2 M) *
          gaussianQ (Real.sqrt (3 * γ / ((M : ℝ) - 1))) +
        4 * (Real.sqrt M - 2) / (Real.sqrt M * Real.logb 2 M) *
          gaussianQ (3 * Real.sqrt (3 * γ / ((M : ℝ) - 1))) := by rfl

/-- Specialization of `qamBER` to $4$-QAM: $P_e(4, \gamma) = Q(\sqrt{\gamma})$. -/
public theorem qamBER_four (γ : ℝ) : qamBER 4 γ = gaussianQ (Real.sqrt γ) := by
  have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog4 : Real.logb 2 ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, Nat.cast_ofNat, mul_one]
  rw [qamBER_def, hsqrt4, hlog4]
  have harg : (3 * γ / (((4 : ℕ) : ℝ) - 1)) = γ := by norm_num
  rw [harg]
  ring

/-- Nonnegativity of `qamBER` for every constellation size $M \ge 4$. -/
public theorem qamBER_nonneg {M : ℕ} (hM : 4 ≤ M) (γ : ℝ) : 0 ≤ qamBER M γ := by
  have hMR : (4 : ℝ) ≤ M := by exact_mod_cast hM
  have hsqrt_ge : 2 ≤ Real.sqrt M := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlog_pos : 0 < Real.logb 2 M := Real.logb_pos one_lt_two (by linarith)
  have hq1 : 0 ≤ gaussianQ (Real.sqrt (3 * γ / ((M : ℝ) - 1))) := gaussianQ_nonneg _
  have hq2 : 0 ≤ gaussianQ (3 * Real.sqrt (3 * γ / ((M : ℝ) - 1))) := gaussianQ_nonneg _
  rw [qamBER_def]
  have hc1 : 0 ≤ 4 * (Real.sqrt M - 1) / (Real.sqrt M * Real.logb 2 M) := by
    have hs : 0 < Real.sqrt M := by linarith
    have hs1 : 0 ≤ Real.sqrt M - 1 := by linarith
    positivity
  have hc2 : 0 ≤ 4 * (Real.sqrt M - 2) / (Real.sqrt M * Real.logb 2 M) := by
    have hs : 0 < Real.sqrt M := by linarith
    have hs2 : 0 ≤ Real.sqrt M - 2 := by linarith
    positivity
  exact add_nonneg (mul_nonneg hc1 hq1) (mul_nonneg hc2 hq2)

/-- For every constellation size $M \ge 4$, the $M$-QAM BER is strictly decreasing with respect to
SNR $\gamma \in [0, \infty)$. -/
public theorem qamBER_strictAntiOn {M : ℕ} (hM : 4 ≤ M) :
    StrictAntiOn (qamBER M) (Set.Ici 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  have hMR : (4 : ℝ) ≤ M := by exact_mod_cast hM
  have hM1 : 0 < (M : ℝ) - 1 := by linarith
  have hsqrt_ge : 2 ≤ Real.sqrt M := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs : 0 < Real.sqrt M := by linarith
  have hlog_pos : 0 < Real.logb 2 M := Real.logb_pos one_lt_two (by linarith)
  have hc1_pos : 0 < 4 * (Real.sqrt M - 1) / (Real.sqrt M * Real.logb 2 M) := by
    have hs1 : 0 < Real.sqrt M - 1 := by linarith
    positivity
  have hc2_nn : 0 ≤ 4 * (Real.sqrt M - 2) / (Real.sqrt M * Real.logb 2 M) := by
    have hs2 : 0 ≤ Real.sqrt M - 2 := by linarith
    positivity
  have harg_lt : 3 * γ₁ / ((M : ℝ) - 1) < 3 * γ₂ / ((M : ℝ) - 1) :=
    div_lt_div_of_pos_right (by linarith) hM1
  have harg1_nn : 0 ≤ 3 * γ₁ / ((M : ℝ) - 1) := div_nonneg (mul_nonneg (by norm_num) hγ₁) hM1.le
  have hsqrt_lt : Real.sqrt (3 * γ₁ / ((M : ℝ) - 1)) < Real.sqrt (3 * γ₂ / ((M : ℝ) - 1)) :=
    Real.sqrt_lt_sqrt harg1_nn harg_lt
  have hq1_lt : gaussianQ (Real.sqrt (3 * γ₂ / ((M : ℝ) - 1))) <
      gaussianQ (Real.sqrt (3 * γ₁ / ((M : ℝ) - 1))) :=
    strictAnti_gaussianQ hsqrt_lt
  have hq2_lt : gaussianQ (3 * Real.sqrt (3 * γ₂ / ((M : ℝ) - 1))) <
      gaussianQ (3 * Real.sqrt (3 * γ₁ / ((M : ℝ) - 1))) :=
    strictAnti_gaussianQ (by linarith)
  rw [qamBER_def, qamBER_def]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hq1_lt hc1_pos)
    (mul_le_mul_of_nonneg_left hq2_lt.le hc2_nn)

/-- Comparison between $16$-QAM and $32$-QAM BER (Figs. 8–9): at high SNR ($\gamma \ge 1$),
increasing modulation order from $16$-QAM to $32$-QAM yields strictly higher bit error rate
($P_e(16, \gamma) < P_e(32, \gamma)$). (Note: at very small $\gamma \to 0^+$, the prefactor
dominates so the inequality reverses: $P_e(32, 0) < P_e(16, 0)$.) -/
public theorem qamBER_16_lt_32_of_one_le {γ : ℝ} (hγ : 1 ≤ γ) : qamBER 16 γ < qamBER 32 γ := by
  have hs16 : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hl16 : Real.logb 2 (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, Nat.cast_ofNat, mul_one]
  have hs32 : Real.sqrt (32 : ℝ) = 4 * Real.sqrt 2 := by
    rw [show (32 : ℝ) = (4 : ℝ) ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hl32 : Real.logb 2 (32 : ℝ) = 5 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, Nat.cast_ofNat, mul_one]
  have hs2_gt : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.414)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := by positivity
  have hinv : (Real.sqrt 2)⁻¹ < (1.414 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hs2_gt
  set c1_16 : ℝ := 4 * (Real.sqrt 16 - 1) / (Real.sqrt 16 * Real.logb 2 16)
  set c2_16 : ℝ := 4 * (Real.sqrt 16 - 2) / (Real.sqrt 16 * Real.logb 2 16)
  set c1_32 : ℝ := 4 * (Real.sqrt 32 - 1) / (Real.sqrt 32 * Real.logb 2 32)
  set c2_32 : ℝ := 4 * (Real.sqrt 32 - 2) / (Real.sqrt 32 * Real.logb 2 32)
  have hc1_16_eq : c1_16 = 3 / 4 := by dsimp [c1_16]; rw [hs16, hl16]; norm_num
  have hc2_16_eq : c2_16 = 1 / 2 := by dsimp [c2_16]; rw [hs16, hl16]; norm_num
  have hc1_32_gt : (0.6585 : ℝ) < c1_32 := by
    have heq : c1_32 = 4 / 5 - (Real.sqrt 2)⁻¹ / 5 := by
      dsimp [c1_32]; rw [hs32, hl32]; field_simp [hs2_pos.ne']
    linarith
  have hc2_lt : c2_16 < c2_32 := by
    have heq : c2_32 = 4 / 5 - 2 * (Real.sqrt 2)⁻¹ / 5 := by
      dsimp [c2_32]; rw [hs32, hl32]; field_simp [hs2_pos.ne']
    linarith [hc2_16_eq]
  set a16 : ℝ := Real.sqrt (3 * γ / (16 - 1))
  set a32 : ℝ := Real.sqrt (3 * γ / (32 - 1))
  have ha16_sq : a16 ^ 2 = γ / 5 := by
    dsimp [a16]; rw [Real.sq_sqrt (by positivity)]; norm_num; ring
  have ha16_lo : (0.447 : ℝ) < a16 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.447)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [ha16_sq])
  have hγ0 : 0 ≤ γ := by linarith
  have ha32_hi : a32 < Real.sqrt γ * 0.312 := by
    have h32 : a32 = Real.sqrt γ * Real.sqrt (3 / 31) := by
      dsimp [a32]
      rw [show 3 * γ / ((32 : ℝ) - 1) = γ * (3 / 31) by norm_num; ring, Real.sqrt_mul hγ0]
    rw [h32]
    refine mul_lt_mul_of_pos_left ?_ (Real.sqrt_pos.mpr (by linarith))
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.312)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ha16_fac : Real.sqrt γ * 0.447 < a16 := by
    have h16 : a16 = Real.sqrt γ * Real.sqrt (1 / 5) := by
      dsimp [a16]
      rw [show 3 * γ / ((16 : ℝ) - 1) = γ * (1 / 5) by norm_num; ring, Real.sqrt_mul hγ0]
    rw [h16]
    refine mul_lt_mul_of_pos_left ?_ (Real.sqrt_pos.mpr (by linarith))
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.447)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsγ_ge : 1 ≤ Real.sqrt γ := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hγ
  have hdiff_lo : (0.135 : ℝ) < a16 - a32 := by linarith
  have ha32_pos : 0 < a32 := by dsimp [a32]; positivity
  have ha32_lt_a16 : a32 < a16 := by linarith
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope gaussianQ (fun x ↦ -gaussianPDFReal 0 1 x)
    ha32_lt_a16 (fun x _ ↦ continuous_gaussianQ.continuousAt.continuousWithinAt)
    (fun x _ ↦ hasDerivAt_gaussianQ x)
  have hslope : gaussianQ a32 - gaussianQ a16 = (a16 - a32) * gaussianPDFReal 0 1 c := by
    have h0 : a16 - a32 ≠ 0 := (sub_pos.mpr ha32_lt_a16).ne'
    have h1 := (eq_div_iff h0).mp hc_eq
    linarith
  have hpdf_mono : gaussianPDFReal 0 1 a16 ≤ gaussianPDFReal 0 1 c := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hc_pos : 0 < c := ha32_pos.trans hc_mem.1
    have hsq : c ^ 2 ≤ a16 ^ 2 := pow_le_pow_left₀ hc_pos.le hc_mem.2.le 2
    linarith
  have hmit := gaussianQ_lt_mitrinovic (by linarith : 0 < a16)
  have hrad_lo : (1.65 : ℝ) < Real.sqrt (a16 ^ 2 + 8 / Real.pi) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.65)]
    refine Real.sqrt_lt_sqrt (by norm_num) ?_
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have h8pi : (8 / 3.15 : ℝ) < 8 / Real.pi :=
      div_lt_div_of_pos_left (by norm_num) Real.pi_pos hpi
    linarith [ha16_sq]
  have hq16_pos : 0 < gaussianQ a16 := gaussianQ_pos a16
  have hmit_mul : (a16 + 1.65) * gaussianQ a16 < 2 * gaussianPDFReal 0 1 a16 := by
    have hden_pos : 0 < a16 + Real.sqrt (a16 ^ 2 + 8 / Real.pi) := by positivity
    have h1 := (lt_div_iff₀ hden_pos).mp hmit
    have h2 : gaussianQ a16 * (a16 + 1.65) <
        gaussianQ a16 * (a16 + Real.sqrt (a16 ^ 2 + 8 / Real.pi)) :=
      mul_lt_mul_of_pos_left (by linarith) hq16_pos
    linarith
  have hqdiff_gt : (0.1415 : ℝ) * gaussianQ a16 < gaussianQ a32 - gaussianQ a16 := by
    have hpdf_diff : (a16 - a32) * gaussianPDFReal 0 1 a16 ≤ gaussianQ a32 - gaussianQ a16 := by
      rw [hslope]
      exact mul_le_mul_of_nonneg_left hpdf_mono (sub_pos.mpr ha32_lt_a16).le
    have hmid_pos : 0 < (0.447 + 1.65) / 2 * gaussianQ a16 := by positivity
    have h1 : (0.135 : ℝ) * ((0.447 + 1.65) / 2 * gaussianQ a16) <
        (a16 - a32) * ((0.447 + 1.65) / 2 * gaussianQ a16) :=
      mul_lt_mul_of_pos_right hdiff_lo hmid_pos
    have h2 : (a16 - a32) * ((0.447 + 1.65) / 2 * gaussianQ a16) <
        (a16 - a32) * ((a16 + 1.65) / 2 * gaussianQ a16) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (by linarith) hq16_pos)
        (sub_pos.mpr ha32_lt_a16)
    have h3 : (a16 - a32) * ((a16 + 1.65) / 2 * gaussianQ a16) <
        (a16 - a32) * gaussianPDFReal 0 1 a16 :=
      mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr ha32_lt_a16)
    linarith
  have hterm1 : c1_16 * gaussianQ a16 < c1_32 * gaussianQ a32 := by
    have hq32_pos : 0 < gaussianQ a32 := gaussianQ_pos a32
    have hq_ratio : (1.1415 : ℝ) * gaussianQ a16 < gaussianQ a32 := by linarith
    have h3 : c1_16 * gaussianQ a16 < (0.6585 * 1.1415 : ℝ) * gaussianQ a16 := by
      rw [hc1_16_eq]
      exact mul_lt_mul_of_pos_right (by norm_num) hq16_pos
    have h4 : (0.6585 * 1.1415 : ℝ) * gaussianQ a16 < (0.6585 : ℝ) * gaussianQ a32 := by
      simpa [mul_assoc] using mul_lt_mul_of_pos_left hq_ratio (by norm_num : (0 : ℝ) < 0.6585)
    have h5 : (0.6585 : ℝ) * gaussianQ a32 < c1_32 * gaussianQ a32 :=
      mul_lt_mul_of_pos_right hc1_32_gt hq32_pos
    linarith
  have hq2_lt : gaussianQ (3 * a16) < gaussianQ (3 * a32) :=
    strictAnti_gaussianQ (by linarith)
  have hterm2 : c2_16 * gaussianQ (3 * a16) < c2_32 * gaussianQ (3 * a32) := by
    have hq2_nn : 0 ≤ gaussianQ (3 * a16) := gaussianQ_nonneg _
    have hc2_32_pos : 0 < c2_32 := by linarith [hc2_lt, hc2_16_eq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc2_lt.le hq2_nn)
      (mul_lt_mul_of_pos_left hq2_lt hc2_32_pos)
  rw [qamBER_def, qamBER_def]
  simp only [Nat.cast_ofNat]
  exact add_lt_add hterm1 hterm2

/-- System SNR as a function of symmetric clipping level $\kappa$ ($\kappa_{\mathrm{t}} =
-\kappa_{\mathrm{b}} = \kappa$). -/
@[nolint defsWithUnderscore]
public def symmClippingSNR (cs cn pMin pMax Ts τd : ℝ) (Na K : ℕ) (κ : ℝ) : ℝ :=
  let δ := txScale pMin pMax (-κ) κ
  let pBias := txBias pMin pMax (-κ) κ
  let ψ₁ := spadCoeffPsi1 cs δ
  let ψ₂ := spadCoeffPsi2 cs pBias cn
  ofdmSNR
    (spadGainClosed ψ₁ ψ₂ (-κ) κ Ts τd Na)
    (spadDistortNoiseVar ψ₁ ψ₂ (-κ) κ Ts τd Na)
    (spadShotNoiseVarClosed ψ₁ ψ₂ (-κ) κ Ts τd Na)
    K

/-- Definitional formula for `symmClippingSNR`. -/
public theorem symmClippingSNR_def (cs cn pMin pMax Ts τd : ℝ) (Na K : ℕ) (κ : ℝ) :
    symmClippingSNR cs cn pMin pMax Ts τd Na K κ =
      let δ := txScale pMin pMax (-κ) κ
      let pBias := txBias pMin pMax (-κ) κ
      let ψ₁ := spadCoeffPsi1 cs δ
      let ψ₂ := spadCoeffPsi2 cs pBias cn
      ofdmSNR
        (spadGainClosed ψ₁ ψ₂ (-κ) κ Ts τd Na)
        (spadDistortNoiseVar ψ₁ ψ₂ (-κ) κ Ts τd Na)
        (spadShotNoiseVarClosed ψ₁ ψ₂ (-κ) κ Ts τd Na)
        K := by rfl

private lemma continuous_spadGainClosed_comp {s : Set ℝ} {ψ₁ ψ₂ κb κt : ℝ → ℝ}
    (hψ₁ : ContinuousOn ψ₁ s) (hψ₂ : ContinuousOn ψ₂ s)
    (hκb : ContinuousOn κb s) (hκt : ContinuousOn κt s) (Ts τd : ℝ) (Na : ℕ) :
    ContinuousOn (fun x ↦ spadGainClosed (ψ₁ x) (ψ₂ x) (κb x) (κt x) Ts τd Na) s := by
  simp_rw [spadGainClosed_def]
  fun_prop

private lemma continuous_spadMeanClosed_comp {s : Set ℝ} {ψ₁ ψ₂ κb κt : ℝ → ℝ}
    (hψ₁ : ContinuousOn ψ₁ s) (hψ₂ : ContinuousOn ψ₂ s)
    (hκb : ContinuousOn κb s) (hκt : ContinuousOn κt s) (Ts τd : ℝ) (Na : ℕ) :
    ContinuousOn (fun x ↦ spadMeanClosed (ψ₁ x) (ψ₂ x) (κb x) (κt x) Ts τd Na) s := by
  simp_rw [spadMeanClosed_def]
  fun_prop

private lemma continuous_spadSecondMomentClosed_comp {s : Set ℝ} {ψ₁ ψ₂ κb κt : ℝ → ℝ}
    (hψ₁ : ContinuousOn ψ₁ s) (hψ₂ : ContinuousOn ψ₂ s)
    (hκb : ContinuousOn κb s) (hκt : ContinuousOn κt s) (Ts τd : ℝ) (Na : ℕ) :
    ContinuousOn (fun x ↦ spadSecondMomentClosed (ψ₁ x) (ψ₂ x) (κb x) (κt x) Ts τd Na) s := by
  simp_rw [spadSecondMomentClosed_def]
  fun_prop

private lemma continuous_spadShotNoiseVarClosed_comp {s : Set ℝ} {ψ₁ ψ₂ κb κt : ℝ → ℝ}
    (hψ₁ : ContinuousOn ψ₁ s) (hψ₂ : ContinuousOn ψ₂ s)
    (hκb : ContinuousOn κb s) (hκt : ContinuousOn κt s) (Ts τd : ℝ) (Na : ℕ) :
    ContinuousOn (fun x ↦ spadShotNoiseVarClosed (ψ₁ x) (ψ₂ x) (κb x) (κt x) Ts τd Na) s := by
  simp_rw [spadShotNoiseVarClosed_def, spadCondVarCore_apply]
  fun_prop

/-- Hard-switching limit $L_0 = \lim_{\kappa \to 0^+} \gamma(\kappa)$ of the symmetric-clipping
SNR as the clipping window collapses to $0$. -/
@[nolint defsWithUnderscore]
public def symmClippingSNRLimitZero (cs cn pMin pMax Ts τd : ℝ) (Na K : ℕ) : ℝ :=
  let mMin := pqArraySpadMean (incidentPhotonRate cs cn pMin) Ts τd Na
  let mMax := pqArraySpadMean (incidentPhotonRate cs cn pMax) Ts τd Na
  let vMin := pqArraySpadVar (incidentPhotonRate cs cn pMin) Ts τd Na
  let vMax := pqArraySpadVar (incidentPhotonRate cs cn pMax) Ts τd Na
  ofdmSNR ((mMax - mMin) / Real.sqrt (2 * Real.pi))
    ((mMax - mMin) ^ 2 * (1 / 4 - 1 / (2 * Real.pi))) ((vMin + vMax) / 2) K

/-- Definitional formula for `symmClippingSNRLimitZero`. -/
public theorem symmClippingSNRLimitZero_def (cs cn pMin pMax Ts τd : ℝ) (Na K : ℕ) :
    symmClippingSNRLimitZero cs cn pMin pMax Ts τd Na K =
      let mMin := pqArraySpadMean (incidentPhotonRate cs cn pMin) Ts τd Na
      let mMax := pqArraySpadMean (incidentPhotonRate cs cn pMax) Ts τd Na
      let vMin := pqArraySpadVar (incidentPhotonRate cs cn pMin) Ts τd Na
      let vMax := pqArraySpadVar (incidentPhotonRate cs cn pMax) Ts τd Na
      ofdmSNR ((mMax - mMin) / Real.sqrt (2 * Real.pi))
        ((mMax - mMin) ^ 2 * (1 / 4 - 1 / (2 * Real.pi))) ((vMin + vMax) / 2) K := by rfl

private lemma symmClippingSNR_den_pos {cs cn pMin pMax Ts τd κ : ℝ} {Na : ℕ}
    (hNa : 0 < Na) (hτ0 : 0 ≤ τd) (hτTs : τd ≤ Ts) (hTs : 0 < Ts) (hp0 : 0 ≤ pMin)
    (hp : pMin < pMax) (hcs : 0 < cs) (hcn : 0 ≤ cn) (hκ : 0 < κ) :
    0 < spadDistortNoiseVar (spadCoeffPsi1 cs (txScale pMin pMax (-κ) κ))
        (spadCoeffPsi2 cs (txBias pMin pMax (-κ) κ) cn) (-κ) κ Ts τd Na +
      spadShotNoiseVarClosed (spadCoeffPsi1 cs (txScale pMin pMax (-κ) κ))
        (spadCoeffPsi2 cs (txBias pMin pMax (-κ) κ) cn) (-κ) κ Ts τd Na := by
  have hκlt : -κ < κ := by linarith
  have hδp : 0 < txScale pMin pMax (-κ) κ := by
    rw [txScale_def]; exact div_pos (sub_pos.mpr hp) (sub_pos.mpr hκlt)
  have hψ₁p : spadCoeffPsi1 cs (txScale pMin pMax (-κ) κ) ≠ 0 := by
    rw [spadCoeffPsi1_def]; exact (mul_pos hcs hδp).ne'
  have hb0 : 0 ≤ spadCoeffPsi1 cs (txScale pMin pMax (-κ) κ) * (-κ) +
      spadCoeffPsi2 cs (txBias pMin pMax (-κ) κ) cn := by
    rw [spadCoeffPsi1_def, spadCoeffPsi2_def,
      show cs * txScale pMin pMax (-κ) κ * (-κ) + (cs * txBias pMin pMax (-κ) κ + cn) =
        cs * (txScale pMin pMax (-κ) κ * (-κ) + txBias pMin pMax (-κ) κ) + cn by ring,
      txScale_mul_bot_add_txBias hκlt.ne]
    positivity
  have hpMax : 0 ≤ pMax := hp0.trans hp.le
  have ht0 : 0 ≤ spadCoeffPsi1 cs (txScale pMin pMax (-κ) κ) * κ +
      spadCoeffPsi2 cs (txBias pMin pMax (-κ) κ) cn := by
    rw [spadCoeffPsi1_def, spadCoeffPsi2_def,
      show cs * txScale pMin pMax (-κ) κ * κ + (cs * txBias pMin pMax (-κ) κ + cn) =
        cs * (txScale pMin pMax (-κ) κ * κ + txBias pMin pMax (-κ) κ) + cn by ring,
      txScale_mul_top_add_txBias hκlt.ne]
    positivity
  exact add_pos
    (spadDistortNoiseVar_pos (ψ₂ := spadCoeffPsi2 cs (txBias pMin pMax (-κ) κ) cn)
      (τd := τd) hκlt hψ₁p hTs.ne' hNa)
    (spadShotNoiseVarClosed_pos hκlt hψ₁p hb0 ht0 hτ0 hτTs hTs hNa)

/-- Continuity of `symmClippingSNR` on the entire positive half-line `(0, \infty)`. -/
public theorem continuousOn_symmClippingSNR {cs cn pMin pMax Ts τd : ℝ} {Na K : ℕ}
    (hNa : 0 < Na) (hτ0 : 0 ≤ τd) (hτTs : τd ≤ Ts) (hTs : 0 < Ts) (hp0 : 0 ≤ pMin)
    (hp : pMin < pMax) (hcs : 0 < cs) (hcn : 0 ≤ cn) :
    ContinuousOn (symmClippingSNR cs cn pMin pMax Ts τd Na K) (Set.Ioi 0) := by
  have hδ_cont : ContinuousOn (fun κ : ℝ ↦ txScale pMin pMax (-κ) κ) (Set.Ioi 0) := by
    simp_rw [txScale_def]
    exact ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_id.neg)
      (fun κ (hκp : 0 < κ) ↦ by linarith)
  have hbias_cont : ContinuousOn (fun κ : ℝ ↦ txBias pMin pMax (-κ) κ) (Set.Ioi 0) := by
    simp_rw [txBias_def]
    exact ContinuousOn.div
      ((continuousOn_const.mul continuousOn_id).sub (continuousOn_const.mul continuousOn_id.neg))
      (continuousOn_id.sub continuousOn_id.neg) (fun κ (hκp : 0 < κ) ↦ by linarith)
  have hψ₁_cont : ContinuousOn (fun κ : ℝ ↦ spadCoeffPsi1 cs (txScale pMin pMax (-κ) κ))
      (Set.Ioi 0) := by
    simp_rw [spadCoeffPsi1_def]; exact continuousOn_const.mul hδ_cont
  have hψ₂_cont : ContinuousOn (fun κ : ℝ ↦ spadCoeffPsi2 cs (txBias pMin pMax (-κ) κ) cn)
      (Set.Ioi 0) := by
    simp_rw [spadCoeffPsi2_def]; exact (continuousOn_const.mul hbias_cont).add continuousOn_const
  have hg_cont := continuous_spadGainClosed_comp hψ₁_cont hψ₂_cont continuousOn_id.neg
    continuousOn_id Ts τd Na
  have hm_cont := continuous_spadMeanClosed_comp hψ₁_cont hψ₂_cont continuousOn_id.neg
    continuousOn_id Ts τd Na
  have hu_cont := continuous_spadSecondMomentClosed_comp hψ₁_cont hψ₂_cont continuousOn_id.neg
    continuousOn_id Ts τd Na
  have hwd_cont : ContinuousOn (fun κ : ℝ ↦
      spadDistortNoiseVar (spadCoeffPsi1 cs (txScale pMin pMax (-κ) κ))
        (spadCoeffPsi2 cs (txBias pMin pMax (-κ) κ) cn) (-κ) κ Ts τd Na) (Set.Ioi 0) := by
    simp_rw [spadDistortNoiseVar_def]; exact (hu_cont.sub (hm_cont.pow 2)).sub (hg_cont.pow 2)
  have hws_cont := continuous_spadShotNoiseVarClosed_comp hψ₁_cont hψ₂_cont continuousOn_id.neg
    continuousOn_id Ts τd Na
  have hfun : symmClippingSNR cs cn pMin pMax Ts τd Na K = fun κ ↦
      (spadGainClosed (spadCoeffPsi1 cs (txScale pMin pMax (-κ) κ))
        (spadCoeffPsi2 cs (txBias pMin pMax (-κ) κ) cn) (-κ) κ Ts τd Na) ^ 2 *
        ((K : ℝ) / ((K : ℝ) - 2)) /
        (spadDistortNoiseVar (spadCoeffPsi1 cs (txScale pMin pMax (-κ) κ))
          (spadCoeffPsi2 cs (txBias pMin pMax (-κ) κ) cn) (-κ) κ Ts τd Na +
        spadShotNoiseVarClosed (spadCoeffPsi1 cs (txScale pMin pMax (-κ) κ))
          (spadCoeffPsi2 cs (txBias pMin pMax (-κ) κ) cn) (-κ) κ Ts τd Na) := by
    ext κ; rw [symmClippingSNR_def, ofdmSNR_def]
  rw [hfun]
  exact ((hg_cont.pow 2).mul continuousOn_const).div (hwd_cont.add hws_cont)
    (fun κ (hκp : 0 < κ) ↦ (symmClippingSNR_den_pos hNa hτ0 hτTs hTs hp0 hp hcs hcn hκp).ne')

/-- Nonnegativity of `symmClippingSNR` for every positive clipping level $\kappa > 0$. -/
public theorem symmClippingSNR_nonneg_of_pos {cs cn pMin pMax Ts τd κ : ℝ} {Na K : ℕ}
    (hNa : 0 < Na) (hτ0 : 0 ≤ τd) (hτTs : τd ≤ Ts) (hTs : 0 < Ts) (hp0 : 0 ≤ pMin)
    (hp : pMin < pMax) (hcs : 0 < cs) (hcn : 0 ≤ cn) (hK : 2 < K) (hκ : 0 < κ) :
    0 ≤ symmClippingSNR cs cn pMin pMax Ts τd Na K κ := by
  have hden := symmClippingSNR_den_pos hNa hτ0 hτTs hTs hp0 hp hcs hcn hκ
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hK2 : 0 < (K : ℝ) - 2 := by
    have : (2 : ℝ) < K := by exact_mod_cast hK
    linarith
  rw [symmClippingSNR_def, ofdmSNR_def]
  positivity

/-- **Existence of an optimal symmetric clipping level $\kappa^*$**: on any compact positive
clipping range $[\kappa_{\min}, \kappa_{\max}]$, the symmetric-clipping SNR is continuous and
attains its maximum at some $\kappa^* \in [\kappa_{\min}, \kappa_{\max}]$ (corresponding to the
bounded exhaustive search in Section 4). See `exists_global_optimal_symm_clipping_snr_of_lt` and
`exists_global_optimal_symm_clipping_snr_ideal` in `OperatingRegimesAndWitnesses` for the global
analysis over all $\kappa \in (0, \infty)$. -/
public theorem exists_optimal_symm_clipping_snr {cs cn pMin pMax Ts τd κMin κMax : ℝ} {Na K : ℕ}
    (hNa : 0 < Na) (hτ0 : 0 ≤ τd) (hτTs : τd ≤ Ts) (hTs : 0 < Ts) (hp0 : 0 ≤ pMin)
    (hp : pMin < pMax) (hcs : 0 < cs) (hcn : 0 ≤ cn) (hK : 2 < K)
    (hκ0 : 0 < κMin) (hκ : κMin ≤ κMax) :
    ∃ κOpt ∈ Set.Icc κMin κMax,
      IsMaxOn (symmClippingSNR cs cn pMin pMax Ts τd Na K) (Set.Icc κMin κMax) κOpt ∧
        0 ≤ symmClippingSNR cs cn pMin pMax Ts τd Na K κOpt := by
  have hsnr_cont := (continuousOn_symmClippingSNR (K := K) hNa hτ0 hτTs hTs hp0 hp hcs hcn).mono
    (fun κ (hκm : κ ∈ Set.Icc κMin κMax) ↦ (hκ0.trans_le hκm.1 : κ ∈ Set.Ioi 0))
  obtain ⟨κOpt, hκOpt_mem, hκOpt_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hκ) hsnr_cont
  exact ⟨κOpt, hκOpt_mem, hκOpt_max, symmClippingSNR_nonneg_of_pos hNa hτ0 hτTs hTs hp0 hp hcs
    hcn hK (hκ0.trans_le hκOpt_mem.1)⟩

/-- Integral representations of the closed-form symmetric-clipping SPAD moments for $\kappa > 0$
using `symmOptSig`. -/
public theorem symmClip_integral_eq {cs cn pMin pMax Ts τd : ℝ} {Na : ℕ}
    (hNa : 0 < Na) (hTs : Ts ≠ 0) {κ : ℝ} (hκ : 0 < κ) :
    let ψ₁ := spadCoeffPsi1 cs (txScale pMin pMax (-κ) κ)
    let ψ₂ := spadCoeffPsi2 cs (txBias pMin pMax (-κ) κ) cn
    let fM := fun x ↦
      pqArraySpadMean (incidentPhotonRate cs cn (symmOptSig pMin pMax κ x)) Ts τd Na
    let fV := fun x ↦
      pqArraySpadVar (incidentPhotonRate cs cn (symmOptSig pMin pMax κ x)) Ts τd Na
    spadMeanClosed ψ₁ ψ₂ (-κ) κ Ts τd Na = ∫ x, fM x ∂(gaussianReal 0 1) ∧
      spadGainClosed ψ₁ ψ₂ (-κ) κ Ts τd Na = ∫ x, x * fM x ∂(gaussianReal 0 1) ∧
      spadSecondMomentClosed ψ₁ ψ₂ (-κ) κ Ts τd Na = ∫ x, fM x ^ 2 ∂(gaussianReal 0 1) ∧
      spadShotNoiseVarClosed ψ₁ ψ₂ (-κ) κ Ts τd Na = ∫ x, fV x ∂(gaussianReal 0 1) := by
  intro ψ₁ ψ₂ fM fV
  have hκle : -κ ≤ κ := by linarith
  have hfM_eq : fM = spadDistort ψ₁ ψ₂ (-κ) κ hκle Ts τd Na := by
    ext x
    change pqArraySpadMean (incidentPhotonRate cs cn (symmOptSig pMin pMax κ x)) Ts τd Na =
      spadDistort (spadCoeffPsi1 cs (txScale pMin pMax (-κ) κ))
        (spadCoeffPsi2 cs (txBias pMin pMax (-κ) κ) cn) (-κ) κ hκle Ts τd Na x
    rw [symmOptSig_eq_txOpticalSignal hκ,
      ← spadDistort_eq_pqArraySpadMean cs cn pMin pMax (-κ) κ hκle Ts τd Na x]
  have hfV_eq : fV = spadCondVar ψ₁ ψ₂ (-κ) κ hκle Ts τd Na := by
    ext x
    change pqArraySpadVar (incidentPhotonRate cs cn (symmOptSig pMin pMax κ x)) Ts τd Na =
      spadCondVar (spadCoeffPsi1 cs (txScale pMin pMax (-κ) κ))
        (spadCoeffPsi2 cs (txBias pMin pMax (-κ) κ) cn) (-κ) κ hκle Ts τd Na x
    rw [symmOptSig_eq_txOpticalSignal hκ,
      ← spadCondVar_eq_pqArraySpadVar cs cn pMin pMax (-κ) κ hκle Ts τd Na x]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfM_eq, integral_spadDistort_eq_spadMeanClosed ψ₁ ψ₂ hκle Ts τd hNa]
  · rw [hfM_eq, ← spadBussgangGain_eq_spadGainClosed ψ₁ ψ₂ hκle Ts τd hNa, spadBussgangGain_def]
    exact ProbabilityTheory.bussgangGain_def _
  · rw [hfM_eq, integral_spadDistort_sq_eq_spadSecondMomentClosed ψ₁ ψ₂ hκle Ts τd hNa]
  · rw [hfV_eq, integral_spadCondVar_eq_spadShotNoiseVarClosed ψ₁ ψ₂ hκle hTs τd hNa]

/-- Dominated convergence of the symmetric-clipping SPAD moments along any countably generated
filter `l` where `0 < κ` eventually holds and `symmOptSig` converges a.e. to `optLim`. -/
public theorem tendsto_symmClip_integrals {l : Filter ℝ} [l.IsCountablyGenerated]
    {cs cn pMin pMax Ts τd : ℝ} {Na : ℕ} (hNa : 0 < Na) (hTs : Ts ≠ 0) (hp : pMin ≤ pMax)
    (hl0 : ∀ᶠ κ in l, (0 : ℝ) < κ) {optLim : ℝ → ℝ}
    (hopt_lim : ∀ᵐ x ∂(gaussianReal 0 1),
      Tendsto (fun κ ↦ symmOptSig pMin pMax κ x) l (𝓝 (optLim x))) :
    let mLim := fun x ↦ pqArraySpadMean (incidentPhotonRate cs cn (optLim x)) Ts τd Na
    let vLim := fun x ↦ pqArraySpadVar (incidentPhotonRate cs cn (optLim x)) Ts τd Na
    Tendsto (fun κ ↦ spadMeanClosed (spadCoeffPsi1 cs (txScale pMin pMax (-κ) κ))
        (spadCoeffPsi2 cs (txBias pMin pMax (-κ) κ) cn) (-κ) κ Ts τd Na) l
      (𝓝 (∫ x, mLim x ∂(gaussianReal 0 1))) ∧
    Tendsto (fun κ ↦ spadGainClosed (spadCoeffPsi1 cs (txScale pMin pMax (-κ) κ))
        (spadCoeffPsi2 cs (txBias pMin pMax (-κ) κ) cn) (-κ) κ Ts τd Na) l
      (𝓝 (∫ x, x * mLim x ∂(gaussianReal 0 1))) ∧
    Tendsto (fun κ ↦ spadSecondMomentClosed (spadCoeffPsi1 cs (txScale pMin pMax (-κ) κ))
        (spadCoeffPsi2 cs (txBias pMin pMax (-κ) κ) cn) (-κ) κ Ts τd Na) l
      (𝓝 (∫ x, mLim x ^ 2 ∂(gaussianReal 0 1))) ∧
    Tendsto (fun κ ↦ spadShotNoiseVarClosed (spadCoeffPsi1 cs (txScale pMin pMax (-κ) κ))
        (spadCoeffPsi2 cs (txBias pMin pMax (-κ) κ) cn) (-κ) κ Ts τd Na) l
      (𝓝 (∫ x, vLim x ∂(gaussianReal 0 1))) := by
  intro mLim vLim
  let gM : ℝ → ℝ := fun u ↦ pqArraySpadMean (incidentPhotonRate cs cn u) Ts τd Na
  let gV : ℝ → ℝ := fun u ↦ pqArraySpadVar (incidentPhotonRate cs cn u) Ts τd Na
  have hcM : Continuous gM := by simp_rw [gM, pqArraySpadMean_def, incidentPhotonRate_def]; fun_prop
  have hcV : Continuous gV := by simp_rw [gV, pqArraySpadVar_def, incidentPhotonRate_def]; fun_prop
  obtain ⟨Cm0, hCm0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcM.continuousOn (s := Set.Icc pMin pMax))
  obtain ⟨Cv0, hCv0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcV.continuousOn (s := Set.Icc pMin pMax))
  let Cm := max Cm0 0
  let Cv := max Cv0 0
  have hBdd : ∀ {κ : ℝ}, 0 < κ → ∀ x : ℝ,
      |gM (symmOptSig pMin pMax κ x)| ≤ Cm ∧ |gV (symmOptSig pMin pMax κ x)| ≤ Cv := by
    intro κ hκ x
    have hmem := symmOptSig_mem_Icc hp hκ x
    exact ⟨le_trans (by simpa [Real.norm_eq_abs] using hCm0 _ hmem) (le_max_left _ _),
      le_trans (by simpa [Real.norm_eq_abs] using hCv0 _ hmem) (le_max_left _ _)⟩
  let FM : ℝ → ℝ → ℝ := fun κ x ↦ gM (symmOptSig pMin pMax κ x)
  let FG : ℝ → ℝ → ℝ := fun κ x ↦ x * FM κ x
  let FS : ℝ → ℝ → ℝ := fun κ x ↦ FM κ x ^ 2
  let FV : ℝ → ℝ → ℝ := fun κ x ↦ gV (symmOptSig pMin pMax κ x)
  have hsig_meas : ∀ {κ : ℝ}, 0 < κ → Continuous (fun x ↦ symmOptSig pMin pMax κ x) := by
    intro κ hκ
    rw [show (fun x ↦ symmOptSig pMin pMax κ x) =
        txOpticalSignal pMin pMax (-κ) κ (by linarith) from
      funext (symmOptSig_eq_txOpticalSignal hκ)]
    simp_rw [txOpticalSignal_def]
    exact (continuous_const.mul (continuous_ofdmClip (-κ) κ (by linarith))).add continuous_const
  have hFM_meas : ∀ᶠ κ in l, AEStronglyMeasurable (FM κ) (gaussianReal 0 1) := by
    filter_upwards [hl0] with κ hκ; exact (hcM.comp (hsig_meas hκ)).aestronglyMeasurable
  have hFV_meas : ∀ᶠ κ in l, AEStronglyMeasurable (FV κ) (gaussianReal 0 1) := by
    filter_upwards [hl0] with κ hκ; exact (hcV.comp (hsig_meas hκ)).aestronglyMeasurable
  have hFM_lim : ∀ᵐ x ∂(gaussianReal 0 1), Tendsto (fun κ ↦ FM κ x) l (𝓝 (mLim x)) := by
    filter_upwards [hopt_lim] with x hx; exact hcM.continuousAt.tendsto.comp hx
  have hFV_lim : ∀ᵐ x ∂(gaussianReal 0 1), Tendsto (fun κ ↦ FV κ x) l (𝓝 (vLim x)) := by
    filter_upwards [hopt_lim] with x hx; exact hcV.continuousAt.tendsto.comp hx
  have htM : Tendsto (fun κ ↦ ∫ x, FM κ x ∂(gaussianReal 0 1)) l
      (𝓝 (∫ x, mLim x ∂(gaussianReal 0 1))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Cm) hFM_meas ?_
      (integrable_const Cm) hFM_lim
    filter_upwards [hl0] with κ hκ
    exact .of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using (hBdd hκ x).1
  have htG : Tendsto (fun κ ↦ ∫ x, FG κ x ∂(gaussianReal 0 1)) l
      (𝓝 (∫ x, x * mLim x ∂(gaussianReal 0 1))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ Cm * |x|) ?_ ?_
      (((memLp_id_gaussianReal 1).integrable le_rfl).abs.const_mul Cm) ?_
    · filter_upwards [hFM_meas] with κ hκ; exact continuous_id.aestronglyMeasurable.mul hκ
    · filter_upwards [hl0] with κ hκ
      exact .of_forall fun x ↦ by
        dsimp only [FG]; rw [Real.norm_eq_abs, abs_mul, mul_comm |x|]
        exact mul_le_mul_of_nonneg_right (hBdd hκ x).1 (abs_nonneg _)
    · filter_upwards [hFM_lim] with x hx; exact tendsto_const_nhds.mul hx
  have htS : Tendsto (fun κ ↦ ∫ x, FS κ x ∂(gaussianReal 0 1)) l
      (𝓝 (∫ x, mLim x ^ 2 ∂(gaussianReal 0 1))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Cm ^ 2) ?_ ?_
      (integrable_const (Cm ^ 2)) ?_
    · filter_upwards [hFM_meas] with κ hκ; exact hκ.pow 2
    · filter_upwards [hl0] with κ hκ
      exact .of_forall fun x ↦ by
        dsimp only [FS]; rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hBdd hκ x).1 2
    · filter_upwards [hFM_lim] with x hx; exact hx.pow 2
  have htV : Tendsto (fun κ ↦ ∫ x, FV κ x ∂(gaussianReal 0 1)) l
      (𝓝 (∫ x, vLim x ∂(gaussianReal 0 1))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Cv) hFV_meas ?_
      (integrable_const Cv) hFV_lim
    filter_upwards [hl0] with κ hκ
    exact .of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using (hBdd hκ x).2
  refine ⟨htM.congr' ?_, htG.congr' ?_, htS.congr' ?_, htV.congr' ?_⟩
  all_goals filter_upwards [hl0] with κ hκ
  · exact (symmClip_integral_eq hNa hTs hκ).1.symm
  · exact (symmClip_integral_eq hNa hTs hκ).2.1.symm
  · exact (symmClip_integral_eq hNa hTs hκ).2.2.1.symm
  · exact (symmClip_integral_eq hNa hTs hκ).2.2.2.symm

/-- Adaptive QAM constellation sizes $[4, 8, 16, 32, 64]$ (Section 4). -/
@[nolint defsWithUnderscore]
public def qamModulationOrders : List ℕ := [4, 8, 16, 32, 64]

/-- Definitional formula for `qamModulationOrders`. -/
public theorem qamModulationOrders_def : qamModulationOrders = [4, 8, 16, 32, 64] := by rfl

/-- Achievable adaptive $M$-QAM spectral efficiency at SNR $\gamma$ under a BER threshold
`berTarget`. -/
@[nolint defsWithUnderscore]
public def achievableQamSE (γ berTarget : ℝ) : ℝ :=
  qamModulationOrders.foldl
    (fun acc M ↦ if qamBER M γ < berTarget then max acc (Real.logb 2 M) else acc) 0

/-- Definitional formula for `achievableQamSE`. -/
public theorem achievableQamSE_def (γ berTarget : ℝ) :
    achievableQamSE γ berTarget =
      qamModulationOrders.foldl
        (fun acc M ↦ if qamBER M γ < berTarget then max acc (Real.logb 2 M) else acc) 0 := by rfl

private lemma foldl_max_nonneg (l : List ℕ) (p : ℕ → Prop) [DecidablePred p]
    {acc : ℝ} (hacc : 0 ≤ acc) (hl : ∀ M ∈ l, 0 ≤ Real.logb 2 M) :
    0 ≤ l.foldl (fun a M ↦ if p M then max a (Real.logb 2 M) else a) acc := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    refine ih ?_ (fun M hM ↦ hl M (List.mem_cons_of_mem x hM))
    split_ifs
    · exact le_max_of_le_left hacc
    · exact hacc

private lemma foldl_max_le (l : List ℕ) (p : ℕ → Prop) [DecidablePred p]
    {acc B : ℝ} (hacc : acc ≤ B) (hl : ∀ M ∈ l, Real.logb 2 M ≤ B) :
    l.foldl (fun a M ↦ if p M then max a (Real.logb 2 M) else a) acc ≤ B := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    refine ih ?_ (fun M hM ↦ hl M (List.mem_cons_of_mem x hM))
    split_ifs
    · exact max_le hacc (hl x List.mem_cons_self)
    · exact hacc

private lemma qamModulationOrders_bounds {M : ℕ} (hM : M ∈ qamModulationOrders) :
    4 ≤ M ∧ M ≤ 64 := by
  rw [qamModulationOrders_def] at hM
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
  omega

/-- Nonnegativity of the adaptive $M$-QAM achievable spectral efficiency. -/
public theorem achievableQamSE_nonneg (γ berTarget : ℝ) : 0 ≤ achievableQamSE γ berTarget := by
  classical
  rw [achievableQamSE_def]
  refine foldl_max_nonneg qamModulationOrders (fun M ↦ qamBER M γ < berTarget) le_rfl ?_
  intro M hM
  have ⟨hM4, _⟩ := qamModulationOrders_bounds hM
  exact Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ M))

/-- Upper bound `achievableQamSE γ berTarget ≤ 6` (matching 64-QAM = 6 bits/symbol). -/
public theorem achievableQamSE_le_six (γ berTarget : ℝ) : achievableQamSE γ berTarget ≤ 6 := by
  classical
  rw [achievableQamSE_def]
  refine foldl_max_le qamModulationOrders (fun M ↦ qamBER M γ < berTarget) (by norm_num) ?_
  intro M hM
  have hlog64 : Real.logb 2 (64 : ℕ) = 6 := by
    rw [show ((64 : ℕ) : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  have ⟨hM4, hM64⟩ := qamModulationOrders_bounds hM
  rw [← hlog64]
  exact Real.logb_le_logb_of_le one_lt_two
    (by exact_mod_cast (by omega : 0 < M)) (by exact_mod_cast hM64)

private lemma three_e_neg_three_lt_qamBER_of_le {M : ℕ} (hM4 : 4 ≤ M) (hM64 : M ≤ 64)
    {γ : ℝ} (hγ : γ ≤ (M : ℝ) - 1) : (3e-3 : ℝ) < qamBER M γ := by
  have hMR : (4 : ℝ) ≤ M := by exact_mod_cast hM4
  have hM64R : (M : ℝ) ≤ 64 := by exact_mod_cast hM64
  have hM1 : 0 < (M : ℝ) - 1 := by linarith
  have hsqrt_ge : 2 ≤ Real.sqrt M := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_le : Real.sqrt M ≤ 8 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlog_pos : 0 < Real.logb 2 M := Real.logb_pos one_lt_two (by linarith)
  have hlog_le : Real.logb 2 M ≤ 6 := by
    have hlog64 : Real.logb 2 (64 : ℝ) = 6 := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two, Nat.cast_ofNat, mul_one]
    rw [← hlog64]
    exact Real.logb_le_logb_of_le one_lt_two (by linarith) hM64R
  have hc1_ge : (1 / 3 : ℝ) ≤ 4 * (Real.sqrt M - 1) / (Real.sqrt M * Real.logb 2 M) := by
    have hs1 : (1 / 2 : ℝ) ≤ (Real.sqrt M - 1) / Real.sqrt M := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hl : (2 / 3 : ℝ) ≤ 4 / Real.logb 2 M := by
      rw [le_div_iff₀ hlog_pos]
      linarith
    calc
      (1 / 3 : ℝ) = (4 / Real.logb 2 M) * ((Real.sqrt M - 1) / Real.sqrt M) -
          ((4 / Real.logb 2 M) * ((Real.sqrt M - 1) / Real.sqrt M) - 1 / 3) := by ring
      _ ≤ (4 / Real.logb 2 M) * ((Real.sqrt M - 1) / Real.sqrt M) := by
        nlinarith [mul_le_mul hl hs1 (by norm_num) (div_nonneg (by norm_num) hlog_pos.le)]
      _ = 4 * (Real.sqrt M - 1) / (Real.sqrt M * Real.logb 2 M) := by ring
  have hc2_nn : 0 ≤ 4 * (Real.sqrt M - 2) / (Real.sqrt M * Real.logb 2 M) := by
    have hs : 0 < Real.sqrt M := by linarith
    have hs2 : 0 ≤ Real.sqrt M - 2 := by linarith
    positivity
  have harg_le : 3 * γ / ((M : ℝ) - 1) ≤ 3 :=
    (div_le_iff₀ hM1).mpr (by nlinarith)
  have hsqrt_arg : Real.sqrt (3 * γ / ((M : ℝ) - 1)) ≤ Real.sqrt 3 :=
    Real.sqrt_le_sqrt harg_le
  have hq_ge : gaussianQ (Real.sqrt 3) ≤ gaussianQ (Real.sqrt (3 * γ / ((M : ℝ) - 1))) :=
    antitone_gaussianQ hsqrt_arg
  have hbirn := two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ (Real.sqrt 3)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_le : Real.sqrt 3 < 1.74 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.74)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt7_le : Real.sqrt (Real.sqrt 3 ^ 2 + 4) < 2.65 := by
    rw [hsqrt3_sq, show (3 : ℝ) + 4 = 7 by norm_num, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.65)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpi_le : Real.sqrt (2 * Real.pi) < 2.51 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.51)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_lt_d2])
  have hexp_ge : (0.22 : ℝ) < Real.exp (-(Real.sqrt 3 ^ 2 / 2)) := by
    rw [hsqrt3_sq, show -(3 / 2 : ℝ) = -((3 : ℝ) / 2) by ring, Real.exp_neg,
      lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    have hexp1 : Real.exp (1.5 : ℝ) = Real.exp 1 * Real.sqrt (Real.exp 1) := by
      rw [← Real.exp_half, ← Real.exp_add]
      norm_num
    have hs_e : Real.sqrt (Real.exp 1) < 1.65 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.65)]
      exact Real.sqrt_lt_sqrt (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9])
    have he_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    rw [show (3 : ℝ) / 2 = 1.5 by norm_num, hexp1]
    nlinarith [Real.exp_pos 1, Real.sqrt_nonneg (Real.exp 1)]
  have hpdf_ge : (0.087 : ℝ) < gaussianPDFReal 0 1 (Real.sqrt 3) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have hinv : (2.51 : ℝ)⁻¹ < (Real.sqrt (2 * Real.pi))⁻¹ :=
      inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity)) hpi_le
    nlinarith [Real.exp_pos (-(Real.sqrt 3 ^ 2 / 2))]
  have hq3_gt : (0.039 : ℝ) < gaussianQ (Real.sqrt 3) := by
    have hden_pos : 0 < Real.sqrt (Real.sqrt 3 ^ 2 + 4) + Real.sqrt 3 := by positivity
    have hnum : (0.174 : ℝ) < 2 * gaussianPDFReal 0 1 (Real.sqrt 3) := by linarith
    have hdiv : (0.174 : ℝ) / (2.65 + 1.74) <
        2 * gaussianPDFReal 0 1 (Real.sqrt 3) / (Real.sqrt (Real.sqrt 3 ^ 2 + 4) + Real.sqrt 3) :=
      calc
        (0.174 : ℝ) / (2.65 + 1.74)
            ≤ (0.174 : ℝ) / (Real.sqrt (Real.sqrt 3 ^ 2 + 4) + Real.sqrt 3) :=
          div_le_div_of_nonneg_left (by norm_num) hden_pos (by linarith)
        _ < 2 * gaussianPDFReal 0 1 (Real.sqrt 3) /
              (Real.sqrt (Real.sqrt 3 ^ 2 + 4) + Real.sqrt 3) :=
          div_lt_div_of_pos_right hnum hden_pos
    linarith
  have hterm1 : (0.013 : ℝ) < 4 * (Real.sqrt M - 1) / (Real.sqrt M * Real.logb 2 M) *
      gaussianQ (Real.sqrt (3 * γ / ((M : ℝ) - 1))) := by
    have hq_pos : 0 < gaussianQ (Real.sqrt 3) := by linarith
    nlinarith
  have hterm2 : 0 ≤ 4 * (Real.sqrt M - 2) / (Real.sqrt M * Real.logb 2 M) *
      gaussianQ (3 * Real.sqrt (3 * γ / ((M : ℝ) - 1))) :=
    mul_nonneg hc2_nn (gaussianQ_nonneg _)
  rw [qamBER_def]
  linarith

/-- Capacity dominance for adaptive $M$-QAM at the Section 4 target BER of $3 \times 10^{-3}$
(Fig. 10): for every positive SNR $\gamma > 0$, the achievable adaptive QAM spectral efficiency is
strictly below the Gaussian channel upper bound $\log_2(1 + \gamma)$. -/
public theorem achievableQamSE_lt_ofdmSpectralEfficiencyUpper {γ : ℝ} (hγ : 0 < γ) :
    achievableQamSE γ 3e-3 < ofdmSpectralEfficiencyUpper γ := by
  classical
  have hlt : ∀ M ∈ qamModulationOrders, qamBER M γ < (3e-3 : ℝ) →
      Real.logb 2 M < ofdmSpectralEfficiencyUpper γ := by
    intro M hM hber
    have ⟨hM4, hM64⟩ := qamModulationOrders_bounds hM
    have hM_lt : (M : ℝ) < 1 + γ := by
      by_contra hle
      push Not at hle
      exact absurd hber (not_lt_of_ge (three_e_neg_three_lt_qamBER_of_le hM4 hM64 (by linarith)).le)
    rw [ofdmSpectralEfficiencyUpper_def]
    exact Real.logb_lt_logb one_lt_two (by exact_mod_cast (by omega : 0 < M)) hM_lt
  have hse_pos : 0 < ofdmSpectralEfficiencyUpper γ := by
    rw [ofdmSpectralEfficiencyUpper_def]
    exact Real.logb_pos one_lt_two (by linarith)
  have foldl_lt : ∀ (l : List ℕ) {acc B : ℝ}, acc < B →
      (∀ M ∈ l, qamBER M γ < (3e-3 : ℝ) → Real.logb 2 M < B) →
      l.foldl (fun a M ↦ if qamBER M γ < 3e-3 then max a (Real.logb 2 M) else a) acc < B := by
    intro l
    induction l with
    | nil => intro _ _ h _; exact h
    | cons x xs ih =>
      intro acc B hacc hl
      simp only [List.foldl_cons]
      refine ih ?_ (fun M hM ↦ hl M (List.mem_cons_of_mem x hM))
      split_ifs with hx
      · exact max_lt hacc (hl x List.mem_cons_self hx)
      · exact hacc
  rw [achievableQamSE_def]
  exact foldl_lt qamModulationOrders hse_pos hlt

/-- Non-strict capacity bound for adaptive $M$-QAM at the Section 4 target BER of $3 \times 10^{-3}$
over all $\gamma \ge 0$ (Fig. 10). -/
public theorem achievableQamSE_le_ofdmSpectralEfficiencyUpper {γ : ℝ} (hγ : 0 ≤ γ) :
    achievableQamSE γ 3e-3 ≤ ofdmSpectralEfficiencyUpper γ := by
  rcases eq_or_lt_of_le hγ with rfl | hpos
  · have h0 : achievableQamSE 0 3e-3 = 0 := by
      classical
      have hno : ∀ M ∈ qamModulationOrders, ¬(qamBER M 0 < (3e-3 : ℝ)) := by
        intro M hM
        have ⟨hM4, hM64⟩ := qamModulationOrders_bounds hM
        exact not_lt_of_ge (three_e_neg_three_lt_qamBER_of_le hM4 hM64 (by
          have : (4 : ℝ) ≤ M := by exact_mod_cast hM4
          linarith)).le
      have foldl_eq : ∀ (l : List ℕ) (acc : ℝ),
          (∀ M ∈ l, ¬(qamBER M 0 < (3e-3 : ℝ))) →
          l.foldl (fun a M ↦ if qamBER M 0 < 3e-3 then max a (Real.logb 2 M) else a) acc = acc := by
        intro l acc hl
        induction l generalizing acc with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.foldl_cons]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hl x List.mem_cons_self)]
          exact ih acc (fun M hM ↦ hl M (List.mem_cons_of_mem x hM))
      rw [achievableQamSE_def]
      exact foldl_eq qamModulationOrders 0 hno
    rw [h0, ofdmSpectralEfficiencyUpper_def, add_zero, Real.logb_one]
  · exact (achievableQamSE_lt_ofdmSpectralEfficiencyUpper hpos).le

end BerAndOptimization

/-! ### 3. Table I Benchmark System SNR, Peak Count, and Well-Posedness -/

section BenchmarkSystem

/-- Effective benchmark signal photon-rate slope $\psi_1(\zeta)$ as a function of channel path loss
$\zeta$. -/
@[nolint defsWithUnderscore]
public def benchmarkPsi1 (ζ : ℝ) : ℝ :=
  spadCoeffPsi1
    (signalCoeffCs benchmarkSpadReceiver.pde ζ benchmarkSpadReceiver.afterpulsingProb
      benchmarkSpadReceiver.crosstalkProb benchmarkSpadReceiver.photonEnergy)
    (txScale benchmarkTransmitter.pMin benchmarkTransmitter.pMax
      benchmarkTransmitter.κb benchmarkTransmitter.κt)

/-- Definitional formula for `benchmarkPsi1`. -/
public theorem benchmarkPsi1_def (ζ : ℝ) :
    benchmarkPsi1 ζ =
      spadCoeffPsi1
        (signalCoeffCs benchmarkSpadReceiver.pde ζ benchmarkSpadReceiver.afterpulsingProb
          benchmarkSpadReceiver.crosstalkProb benchmarkSpadReceiver.photonEnergy)
        (txScale benchmarkTransmitter.pMin benchmarkTransmitter.pMax
          benchmarkTransmitter.κb benchmarkTransmitter.κt) := by rfl

/-- Effective benchmark photon-rate offset $\psi_2(\zeta)$ as a function of channel path loss
$\zeta$. -/
@[nolint defsWithUnderscore]
public def benchmarkPsi2 (ζ : ℝ) : ℝ :=
  spadCoeffPsi2
    (signalCoeffCs benchmarkSpadReceiver.pde ζ benchmarkSpadReceiver.afterpulsingProb
      benchmarkSpadReceiver.crosstalkProb benchmarkSpadReceiver.photonEnergy)
    (txBias benchmarkTransmitter.pMin benchmarkTransmitter.pMax
      benchmarkTransmitter.κb benchmarkTransmitter.κt)
    (noiseCoeffCn benchmarkSpadReceiver.dcr benchmarkSpadReceiver.bgPhotonRate
      benchmarkSpadReceiver.afterpulsingProb benchmarkSpadReceiver.crosstalkProb)

/-- Definitional formula for `benchmarkPsi2`. -/
public theorem benchmarkPsi2_def (ζ : ℝ) :
    benchmarkPsi2 ζ =
      spadCoeffPsi2
        (signalCoeffCs benchmarkSpadReceiver.pde ζ benchmarkSpadReceiver.afterpulsingProb
          benchmarkSpadReceiver.crosstalkProb benchmarkSpadReceiver.photonEnergy)
        (txBias benchmarkTransmitter.pMin benchmarkTransmitter.pMax
          benchmarkTransmitter.κb benchmarkTransmitter.κt)
        (noiseCoeffCn benchmarkSpadReceiver.dcr benchmarkSpadReceiver.bgPhotonRate
          benchmarkSpadReceiver.afterpulsingProb benchmarkSpadReceiver.crosstalkProb) := by rfl

/-- Full benchmark system SNR as a function of optical channel path loss $\zeta$. -/
@[nolint defsWithUnderscore]
public def benchmarkSystemSNR (ζ : ℝ) : ℝ :=
  ofdmSNR
    (spadGainClosed (benchmarkPsi1 ζ) (benchmarkPsi2 ζ) benchmarkTransmitter.κb
      benchmarkTransmitter.κt benchmarkSpadReceiver.sampleDuration
      benchmarkSpadReceiver.deadTime benchmarkSpadReceiver.arraySize)
    (spadDistortNoiseVar (benchmarkPsi1 ζ) (benchmarkPsi2 ζ) benchmarkTransmitter.κb
      benchmarkTransmitter.κt benchmarkSpadReceiver.sampleDuration
      benchmarkSpadReceiver.deadTime benchmarkSpadReceiver.arraySize)
    (spadShotNoiseVarClosed (benchmarkPsi1 ζ) (benchmarkPsi2 ζ) benchmarkTransmitter.κb
      benchmarkTransmitter.κt benchmarkSpadReceiver.sampleDuration
      benchmarkSpadReceiver.deadTime benchmarkSpadReceiver.arraySize)
    benchmarkTransmitter.fftSize

/-- Definitional formula for `benchmarkSystemSNR`. -/
public theorem benchmarkSystemSNR_def (ζ : ℝ) :
    benchmarkSystemSNR ζ =
      ofdmSNR
        (spadGainClosed (benchmarkPsi1 ζ) (benchmarkPsi2 ζ) benchmarkTransmitter.κb
          benchmarkTransmitter.κt benchmarkSpadReceiver.sampleDuration
          benchmarkSpadReceiver.deadTime benchmarkSpadReceiver.arraySize)
        (spadDistortNoiseVar (benchmarkPsi1 ζ) (benchmarkPsi2 ζ) benchmarkTransmitter.κb
          benchmarkTransmitter.κt benchmarkSpadReceiver.sampleDuration
          benchmarkSpadReceiver.deadTime benchmarkSpadReceiver.arraySize)
        (spadShotNoiseVarClosed (benchmarkPsi1 ζ) (benchmarkPsi2 ζ) benchmarkTransmitter.κb
          benchmarkTransmitter.κt benchmarkSpadReceiver.sampleDuration
          benchmarkSpadReceiver.deadTime benchmarkSpadReceiver.arraySize)
        benchmarkTransmitter.fftSize := by rfl

private lemma benchmarkPsi1_pos {ζ : ℝ} (hζ : 0 < ζ) : 0 < benchmarkPsi1 ζ := by
  rw [benchmarkPsi1_def, benchmarkTransmitter_def, benchmarkSpadReceiver_def]
  dsimp only
  rw [spadCoeffPsi1_def, signalCoeffCs_def, txScale_def, benchmarkPhotonEnergy_def]
  positivity

private lemma benchmarkPsi_endpoints_nonneg {ζ : ℝ} (hζ : 0 < ζ) :
    0 ≤ benchmarkPsi1 ζ * benchmarkTransmitter.κb + benchmarkPsi2 ζ ∧
      0 ≤ benchmarkPsi1 ζ * benchmarkTransmitter.κt + benchmarkPsi2 ζ := by
  rw [benchmarkPsi1_def, benchmarkPsi2_def, benchmarkTransmitter_def, benchmarkSpadReceiver_def]
  dsimp only
  rw [spadCoeffPsi1_def, spadCoeffPsi2_def, signalCoeffCs_def, noiseCoeffCn_def,
    txScale_def, txBias_def, benchmarkPhotonEnergy_def]
  constructor
  · have hlin :
        (0.35 * ζ * (1 + 0.0075 + 0.025) / (6.62607015e-34 * 299792458 / 450e-9)) *
            ((0.01 - 0) / (3 - -3)) * (-3) +
          ((0.35 * ζ * (1 + 0.0075 + 0.025) / (6.62607015e-34 * 299792458 / 450e-9)) *
              ((0 * 3 - 0.01 * -3) / (3 - -3)) +
            (5e5 + 0.35 * 1e-8 / (6.62607015e-34 * 299792458 / 450e-9)) *
              (1 + 0.0075 + 0.025)) =
          (5e5 + 0.35 * 1e-8 / (6.62607015e-34 * 299792458 / 450e-9)) *
            (1 + 0.0075 + 0.025) := by ring
    rw [hlin]
    norm_num
  · positivity

/-- Nonnegativity of the benchmark system noise variances and SNR for every positive channel
loss $\zeta > 0$. -/
public theorem benchmarkSystem_variances_pos {ζ : ℝ} (hζ : 0 < ζ) :
    0 < spadDistortNoiseVar (benchmarkPsi1 ζ) (benchmarkPsi2 ζ) benchmarkTransmitter.κb
        benchmarkTransmitter.κt benchmarkSpadReceiver.sampleDuration
        benchmarkSpadReceiver.deadTime benchmarkSpadReceiver.arraySize ∧
      0 < spadShotNoiseVarClosed (benchmarkPsi1 ζ) (benchmarkPsi2 ζ) benchmarkTransmitter.κb
        benchmarkTransmitter.κt benchmarkSpadReceiver.sampleDuration
        benchmarkSpadReceiver.deadTime benchmarkSpadReceiver.arraySize ∧
      0 ≤ benchmarkSystemSNR ζ ∧
      0 ≤ ofdmSpectralEfficiencyUpper (benchmarkSystemSNR ζ) := by
  have hψ₁ : benchmarkPsi1 ζ ≠ 0 := (benchmarkPsi1_pos hζ).ne'
  obtain ⟨hb0, ht0⟩ := benchmarkPsi_endpoints_nonneg hζ
  rw [benchmarkTransmitter_def] at hb0 ht0 ⊢
  rw [benchmarkSpadReceiver_def]
  dsimp only at hb0 ht0 ⊢
  have hwd_pos := spadDistortNoiseVar_pos (ψ₁ := benchmarkPsi1 ζ) (ψ₂ := benchmarkPsi2 ζ)
    (κb := -3) (κt := 3) (Ts := 2e-8) (τd := 1e-8) (Na := 8192)
    (by norm_num) hψ₁ (by norm_num) (by norm_num)
  have hws_pos := spadShotNoiseVarClosed_pos (ψ₁ := benchmarkPsi1 ζ) (ψ₂ := benchmarkPsi2 ζ)
    (κb := -3) (κt := 3) (Ts := 2e-8) (τd := 1e-8) (Na := 8192)
    (by norm_num) hψ₁ hb0 ht0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsnr_nn : 0 ≤ benchmarkSystemSNR ζ := by
    rw [benchmarkSystemSNR_def, benchmarkTransmitter_def, benchmarkSpadReceiver_def]
    dsimp only
    rw [ofdmSNR_def]
    have hsum_pos : 0 < spadDistortNoiseVar (benchmarkPsi1 ζ) (benchmarkPsi2 ζ) (-3) 3 2e-8
        1e-8 8192 +
        spadShotNoiseVarClosed (benchmarkPsi1 ζ) (benchmarkPsi2 ζ) (-3) 3 2e-8 1e-8 8192 :=
      add_pos hwd_pos hws_pos
    positivity
  have hse_nn : 0 ≤ ofdmSpectralEfficiencyUpper (benchmarkSystemSNR ζ) := by
    rw [ofdmSpectralEfficiencyUpper_def]
    exact Real.logb_nonneg one_lt_two (by linarith)
  exact ⟨hwd_pos, hws_pos, hsnr_nn, hse_nn⟩

/-- Joint non-vacuity and well-posedness of the benchmark system in the unsaturated operating
regime ($0 < \zeta \le 5 \times 10^{-5}$): both noise variances, the total SNR, and the spectral
efficiency upper bound are strictly positive. -/
public theorem benchmarkSystem_wellPosed {ζ : ℝ} (hζ0 : 0 < ζ) (hζ_hi : ζ ≤ 5e-5) :
    0 < spadDistortNoiseVar (benchmarkPsi1 ζ) (benchmarkPsi2 ζ) benchmarkTransmitter.κb
        benchmarkTransmitter.κt benchmarkSpadReceiver.sampleDuration
        benchmarkSpadReceiver.deadTime benchmarkSpadReceiver.arraySize ∧
      0 < spadShotNoiseVarClosed (benchmarkPsi1 ζ) (benchmarkPsi2 ζ) benchmarkTransmitter.κb
        benchmarkTransmitter.κt benchmarkSpadReceiver.sampleDuration
        benchmarkSpadReceiver.deadTime benchmarkSpadReceiver.arraySize ∧
      0 < benchmarkSystemSNR ζ ∧
      0 < ofdmSpectralEfficiencyUpper (benchmarkSystemSNR ζ) := by
  obtain ⟨hwd_pos, hws_pos, _, _⟩ := benchmarkSystem_variances_pos hζ0
  have hψ₁_pos := benchmarkPsi1_pos hζ0
  have hmax_rate : (benchmarkPsi1 ζ * 3 + benchmarkPsi2 ζ) * 1e-8 / (8192 : ℕ) < 1 := by
    rw [benchmarkPsi1_def, benchmarkPsi2_def, benchmarkTransmitter_def, benchmarkSpadReceiver_def]
    dsimp only
    rw [spadCoeffPsi1_def, spadCoeffPsi2_def, signalCoeffCs_def, noiseCoeffCn_def,
      txScale_def, txBias_def, benchmarkPhotonEnergy_def]
    have hlin : (0.35 * ζ * (1 + 0.0075 + 0.025) / (6.62607015e-34 * 299792458 / 450e-9)) *
          ((0.01 - 0) / (3 - -3)) * 3 +
        ((0.35 * ζ * (1 + 0.0075 + 0.025) / (6.62607015e-34 * 299792458 / 450e-9)) *
            ((0 * 3 - 0.01 * -3) / (3 - -3)) +
          (5e5 + 0.35 * 1e-8 / (6.62607015e-34 * 299792458 / 450e-9)) *
            (1 + 0.0075 + 0.025)) =
        (0.35 * ζ * (1 + 0.0075 + 0.025) / (6.62607015e-34 * 299792458 / 450e-9)) * 0.01 +
          (5e5 + 0.35 * 1e-8 / (6.62607015e-34 * 299792458 / 450e-9)) *
            (1 + 0.0075 + 0.025) := by ring
    have hcs_ub : 0.35 * ζ * (1 + 0.0075 + 0.025) / (6.62607015e-34 * 299792458 / 450e-9) ≤
        0.35 * 5e-5 * (1 + 0.0075 + 0.025) / (6.62607015e-34 * 299792458 / 450e-9) := by gcongr
    rw [hlin]
    norm_num at hcs_ub ⊢
    nlinarith
  have hcont_integrand : Continuous (fun x : ℝ ↦
      benchmarkPsi1 ζ * 2e-8 * (1 - (benchmarkPsi1 ζ * x + benchmarkPsi2 ζ) * 1e-8 / (8192 : ℕ)) *
        Real.exp (-((benchmarkPsi1 ζ * x + benchmarkPsi2 ζ) * 1e-8 / (8192 : ℕ))) *
        stdGaussPDF x) := by
    simp_rw [stdGaussPDF_eq]
    fun_prop
  have hgain_pos :
      0 < spadGainClosed (benchmarkPsi1 ζ) (benchmarkPsi2 ζ) (-3) 3 2e-8 1e-8 8192 := by
    rw [← spadBussgangGain_eq_spadGainClosed (benchmarkPsi1 ζ) (benchmarkPsi2 ζ)
      (by norm_num : (-3 : ℝ) ≤ 3) 2e-8 1e-8 (by norm_num), spadBussgangGain_eq_integral_deriv]
    refine intervalIntegral.integral_pos (by norm_num) hcont_integrand.continuousOn ?_ ?_
    · intro x hx
      have hx3 : x ≤ 3 := hx.2
      have hrate : (benchmarkPsi1 ζ * x + benchmarkPsi2 ζ) * 1e-8 / (8192 : ℕ) ≤
          (benchmarkPsi1 ζ * 3 + benchmarkPsi2 ζ) * 1e-8 / (8192 : ℕ) := by gcongr
      have hfac : 0 < 1 - (benchmarkPsi1 ζ * x + benchmarkPsi2 ζ) * 1e-8 / (8192 : ℕ) := by
        linarith
      have hpdf : 0 < stdGaussPDF x := by rw [stdGaussPDF_eq]; positivity
      positivity
    · refine ⟨0, by norm_num, ?_⟩
      have hrate : (benchmarkPsi1 ζ * 0 + benchmarkPsi2 ζ) * 1e-8 / (8192 : ℕ) ≤
          (benchmarkPsi1 ζ * 3 + benchmarkPsi2 ζ) * 1e-8 / (8192 : ℕ) := by gcongr; norm_num
      have hfac : 0 < 1 - (benchmarkPsi1 ζ * 0 + benchmarkPsi2 ζ) * 1e-8 / (8192 : ℕ) := by
        linarith
      have hpdf : 0 < stdGaussPDF 0 := by rw [stdGaussPDF_eq]; positivity
      positivity
  have hsnr_pos : 0 < benchmarkSystemSNR ζ := by
    rw [benchmarkSystemSNR_def, benchmarkTransmitter_def, benchmarkSpadReceiver_def]
    exact ofdmSNR_pos hgain_pos.ne' (by simpa [benchmarkTransmitter_def, benchmarkSpadReceiver_def]
      using hwd_pos) (by simpa [benchmarkTransmitter_def, benchmarkSpadReceiver_def]
      using hws_pos) (by norm_num)
  have hse_pos : 0 < ofdmSpectralEfficiencyUpper (benchmarkSystemSNR ζ) := by
    rw [ofdmSpectralEfficiencyUpper_def]
    exact Real.logb_pos one_lt_two (by linarith)
  exact ⟨hwd_pos, hws_pos, hsnr_pos, hse_pos⟩

/-- For any positive channel path loss $\zeta > 0$ at which the benchmark Bussgang gain is nonzero
($\alpha(\zeta) \neq 0$), both `benchmarkSystemSNR ζ` and
`ofdmSpectralEfficiencyUpper (benchmarkSystemSNR ζ)` are strictly positive. -/
public theorem benchmarkSystem_wellPosed_of_gain_ne_zero {ζ : ℝ} (hζ0 : 0 < ζ)
    (hgain : spadGainClosed (benchmarkPsi1 ζ) (benchmarkPsi2 ζ) benchmarkTransmitter.κb
      benchmarkTransmitter.κt benchmarkSpadReceiver.sampleDuration benchmarkSpadReceiver.deadTime
      benchmarkSpadReceiver.arraySize ≠ 0) :
    0 < benchmarkSystemSNR ζ ∧ 0 < ofdmSpectralEfficiencyUpper (benchmarkSystemSNR ζ) := by
  obtain ⟨hwd_pos, hws_pos, _, _⟩ := benchmarkSystem_variances_pos hζ0
  have hsnr_pos : 0 < benchmarkSystemSNR ζ := by
    rw [benchmarkSystemSNR_def]
    exact ofdmSNR_pos hgain hwd_pos hws_pos (by rw [benchmarkTransmitter_def]; norm_num)
  have hse_pos : 0 < ofdmSpectralEfficiencyUpper (benchmarkSystemSNR ζ) := by
    rw [ofdmSpectralEfficiencyUpper_def]
    exact Real.logb_pos one_lt_two (by linarith)
  exact ⟨hsnr_pos, hse_pos⟩

/-- Maximal average detected photon count $N_{\mathrm{a}} T_{\mathrm{s}} / (e \tau_{\mathrm{d}})$
for `benchmarkSpadReceiver`. -/
@[nolint defsWithUnderscore]
public def benchmarkSpadPeakCount : ℝ :=
  (benchmarkSpadReceiver.arraySize : ℝ) * benchmarkSpadReceiver.sampleDuration /
    (Real.exp 1 * benchmarkSpadReceiver.deadTime)

/-- Definitional formula for `benchmarkSpadPeakCount`. -/
public theorem benchmarkSpadPeakCount_def :
    benchmarkSpadPeakCount =
      (benchmarkSpadReceiver.arraySize : ℝ) * benchmarkSpadReceiver.sampleDuration /
        (Real.exp 1 * benchmarkSpadReceiver.deadTime) := by rfl

/-- Verification that the benchmark peak photon count satisfies
$6000 < N_{\mathrm{a}} T_{\mathrm{s}} / (e \tau_{\mathrm{d}}) < 6050$. -/
public theorem benchmarkSpadPeakCount_bounds :
    6000 < benchmarkSpadPeakCount ∧ benchmarkSpadPeakCount < 6050 := by
  rw [benchmarkSpadPeakCount_def, benchmarkSpadReceiver_def]
  dsimp only
  have he_lo : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    norm_num
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    norm_num
    nlinarith

/-- For the benchmark DCO-OFDM transmitter and PQ-SPAD array receiver with $\mathcal{C}_{\mathrm{s}}
> 0$, the distortion-induced noise variance is strictly positive. -/
public theorem benchmarkSpadDistortNoiseVar_pos {cs cn τd : ℝ} (hcs : 0 < cs) :
    0 < spadDistortNoiseVar
      (spadCoeffPsi1 cs (txScale benchmarkTransmitter.pMin benchmarkTransmitter.pMax
        benchmarkTransmitter.κb benchmarkTransmitter.κt))
      (spadCoeffPsi2 cs (txBias benchmarkTransmitter.pMin benchmarkTransmitter.pMax
        benchmarkTransmitter.κb benchmarkTransmitter.κt) cn)
      benchmarkTransmitter.κb benchmarkTransmitter.κt
      benchmarkSpadReceiver.sampleDuration τd benchmarkSpadReceiver.arraySize := by
  rw [benchmarkTransmitter_def, benchmarkSpadReceiver_def]
  dsimp only
  have hψ₁ : spadCoeffPsi1 cs (txScale 0 0.01 (-3) 3) ≠ 0 := by
    rw [spadCoeffPsi1_def, txScale_def]
    positivity
  exact spadDistortNoiseVar_pos (by norm_num) hψ₁ (by norm_num) (by norm_num)

end BenchmarkSystem

end Papers.arxiv_2206_02062
