module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chouaib Bencheikh Lehocine, Erik G. Ström,
   Fredrik Brännström, "Antenna Combiner for Periodic Broadcast V2V Communication Under Relaxed
   Worst-Case Propagation", arXiv:2208.00851 (v1), https://arxiv.org/abs/2208.00851. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00851.ChannelPhase
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Pathloss Variation Effects (Section V)

This module formalizes Section V of Lehocine–Ström–Brännström (`arXiv:2208.00851v1`) under
standard Lean axioms:

1. **Pathloss and shadowing model (Section V-A)**: `pathDistance`, `pathGain`
   (`eq:PL:generic:w:sahdowing`), `shadowingFactor` $\mu_X$ via `ProbabilityTheory.mgf_gaussianReal`
   (`eq:Euler:PL`), `avgPathGain`, `avgPathGainSlope` (`eq:apl`), and `hasDerivAt_avgPathGain`.
2. **Pathloss sum-SNR and loss function (Section V-B,C,D)**: `plCrossTerm` (`eq:JPL`),
   `plSumSNR` (`eq:S:S0+JPL`), `plLoss` (`eq:Loss:PL`), `sumPacketSNR_two_affine_pl_omega_eq`
   (combined pathloss and channel-phase variation in `sec:combined:PL+phi`), `sInf_plSumSNR_eq`
   (`eq:S:OmLpl`), all five claims of `lemma:PL`, optimality of `designRuleSet`
   (`eq:rulePL:ruleOmega`), same-lane midpoint ratio formula, `plLoss_zero_slope_eq_omegaLoss`,
   and comparison `omegaLoss_le_plLoss`.

## Main declarations

* `Papers.arxiv_2208_00851.pathDistance`, `Papers.arxiv_2208_00851.pathGain`,
  `Papers.arxiv_2208_00851.shadowingFactor`, `Papers.arxiv_2208_00851.avgPathGain`,
  `Papers.arxiv_2208_00851.avgPathGainSlope`
* `Papers.arxiv_2208_00851.mgf_shadowing_eq`, `Papers.arxiv_2208_00851.expected_pathGain_eq`,
  `Papers.arxiv_2208_00851.hasDerivAt_avgPathGain`
* `Papers.arxiv_2208_00851.plCrossTerm`, `Papers.arxiv_2208_00851.plMeanWeight`,
  `Papers.arxiv_2208_00851.plSumSNR`, `Papers.arxiv_2208_00851.plLoss`
* `Papers.arxiv_2208_00851.sumPacketSNR_two_affine_pl_omega_eq`,
  `Papers.arxiv_2208_00851.sumPacketSNR_two_affine_pl_eq`,
  `Papers.arxiv_2208_00851.sInf_plSumSNR_eq`,
  `Papers.arxiv_2208_00851.plLoss_eq_one_of_mem_badPhaseSet`,
  `Papers.arxiv_2208_00851.plLoss_eq_sqrt_of_not_mem_badPhaseSet`,
  `Papers.arxiv_2208_00851.plLoss_periodic_pi`,
  `Papers.arxiv_2208_00851.plLoss_sym_pi_div_two`,
  `Papers.arxiv_2208_00851.plLoss_pos_of_ne_zero`,
  `Papers.arxiv_2208_00851.plLoss_le_one`,
  `Papers.arxiv_2208_00851.plLoss_eq_of_mem_optimalPhaseSet`,
  `Papers.arxiv_2208_00851.plLoss_bounds_of_not_mem_badPhaseSet`,
  `Papers.arxiv_2208_00851.plLoss_min_iff_designRuleSet`,
  `Papers.arxiv_2208_00851.abs_plSlopeHalf_div_plMeanWeight_eq`,
  `Papers.arxiv_2208_00851.plLoss_zero_slope_eq_omegaLoss`,
  `Papers.arxiv_2208_00851.omegaLoss_le_plLoss`

## Source correspondence

* `eq:PL:generic:w:sahdowing`, `eq:Euler:PL`, `eq:apl`: `pathDistance`, `pathGain`,
  `shadowingFactor`, `mgf_shadowing_eq`, `expected_pathGain_eq`, `avgPathGain`,
  `avgPathGainSlope`, `hasDerivAt_avgPathGain`
* `eq:S:S0+JPL`, `eq:JPL`, `eq:Loss:PL`, `eq:S:OmLpl`, `lemma:PL`: `plCrossTerm`, `plSumSNR`,
  `plLoss`, `sumPacketSNR_two_affine_pl_eq`, `sInf_plSumSNR_eq`, `plLoss_*`
* `eq:rulePL:ruleOmega`, Section V-C same-lane midpoint ratio, Section V-D
  (`sec:combined:PL+phi`, $L_{\mathrm{PL}}|_{a_{\mathrm{PL}}=0} = L_\Omega \le L_{\mathrm{PL}}$):
  `sumPacketSNR_two_affine_pl_omega_eq`, `plLoss_min_iff_designRuleSet`,
  `abs_plSlopeHalf_div_plMeanWeight_eq`, `plLoss_zero_slope_eq_omegaLoss`, `omegaLoss_le_plLoss`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_00851

open Real Finset Set MeasureTheory ProbabilityTheory

section PathlossModel

/-- Transmitter–receiver separation $d(t) = \sqrt{(d_x + \Delta_v t)^2 + d_y^2}$. -/
noncomputable def pathDistance (dx dy dv t : ℝ) : ℝ :=
  Real.sqrt ((dx + dv * t) ^ 2 + dy ^ 2)

lemma pathDistance_def (dx dy dv t : ℝ) :
    pathDistance dx dy dv t = Real.sqrt ((dx + dv * t) ^ 2 + dy ^ 2) := rfl

lemma pathDistance_nonneg (dx dy dv t : ℝ) : 0 ≤ pathDistance dx dy dv t :=
  Real.sqrt_nonneg _

/-- Generic power-law path gain with log-normal shadowing
$A = A_0 (d_{\mathrm{ref}} / d)^{n_e} 10^{-X / 10}$ (`eq:PL:generic:w:sahdowing`). -/
noncomputable def pathGain (A0 dRef ne d x : ℝ) : ℝ :=
  A0 * (dRef / d) ^ ne * (10 : ℝ) ^ (-x / 10)

lemma pathGain_def (A0 dRef ne d x : ℝ) :
    pathGain A0 dRef ne d x = A0 * (dRef / d) ^ ne * (10 : ℝ) ^ (-x / 10) := rfl

/-- Shadowing mean factor $\mu_X = \exp((\ln(10)\sigma_{\mathrm{SH}})^2 / 200)$
(`eq:Euler:PL`). -/
noncomputable def shadowingFactor (σSH : ℝ) : ℝ :=
  Real.exp ((Real.log 10 * σSH) ^ 2 / 200)

lemma shadowingFactor_def (σSH : ℝ) :
    shadowingFactor σSH = Real.exp ((Real.log 10 * σSH) ^ 2 / 200) := rfl

lemma shadowingFactor_pos (σSH : ℝ) : 0 < shadowingFactor σSH :=
  Real.exp_pos _

/-- Exact Gaussian MGF computation $\mathbb{E}[10^{-X_\sigma / 10}] =
\exp((\ln(10)\sigma_{\mathrm{SH}})^2 / 200)$ for
$X_\sigma \sim \mathcal{N}(0, \sigma_{\mathrm{SH}}^2)$ (`eq:Euler:PL`). -/
theorem mgf_shadowing_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℝ} {σSH : ℝ}
    (hX : HasLaw X (gaussianReal 0 (Real.toNNReal (σSH ^ 2))) P) :
    ∫ ω, (10 : ℝ) ^ (-X ω / 10) ∂P = shadowingFactor σSH := by
  have hexp : (fun ω ↦ (10 : ℝ) ^ (-X ω / 10)) =
      fun ω ↦ Real.exp ((-Real.log 10 / 10) * X ω) := by
    ext ω
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10)]
    congr 1
    ring
  rw [hexp]
  change mgf X P (-Real.log 10 / 10) = shadowingFactor σSH
  rw [mgf_gaussianReal hX (-Real.log 10 / 10), shadowingFactor, Real.coe_toNNReal _ (sq_nonneg _)]
  congr 1
  ring

/-- Expected path gain $\mathbb{E}[A(t)] = \mu_X A_0 (d_{\mathrm{ref}} / d)^{n_e}$
(`eq:Euler:PL`). -/
theorem expected_pathGain_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℝ} {σSH : ℝ} (A0 dRef ne d : ℝ)
    (hX : HasLaw X (gaussianReal 0 (Real.toNNReal (σSH ^ 2))) P) :
    ∫ ω, pathGain A0 dRef ne d (X ω) ∂P = shadowingFactor σSH * A0 * (dRef / d) ^ ne := by
  have hfn : (fun ω ↦ pathGain A0 dRef ne d (X ω)) =
      fun ω ↦ (A0 * (dRef / d) ^ ne) * (10 : ℝ) ^ (-X ω / 10) := by
    ext ω
    rw [pathGain_def]
  rw [hfn, integral_const_mul, mgf_shadowing_eq hX]
  ring

/-- Average path gain $\overline{A}(t) = \mu_X A_0 (d_{\mathrm{ref}} / d(t))^{n_e}$
(`eq:Euler:PL`). -/
noncomputable def avgPathGain (μX A0 dRef ne dx dy dv t : ℝ) : ℝ :=
  μX * A0 * (dRef / pathDistance dx dy dv t) ^ ne

lemma avgPathGain_def (μX A0 dRef ne dx dy dv t : ℝ) :
    avgPathGain μX A0 dRef ne dx dy dv t =
      μX * A0 * (dRef / pathDistance dx dy dv t) ^ ne := rfl

/-- First-order Taylor slope $a_{\mathrm{PL}}$ of $\overline{A}(t)$ around $t = t_0$
(`eq:apl`). -/
noncomputable def avgPathGainSlope (μX A0 dRef ne dx dy dv t0 : ℝ) : ℝ :=
  -μX * A0 * dRef ^ ne *
    (ne * dv * (dx + dv * t0) / pathDistance dx dy dv t0 ^ (ne + 2))

lemma avgPathGainSlope_def (μX A0 dRef ne dx dy dv t0 : ℝ) :
    avgPathGainSlope μX A0 dRef ne dx dy dv t0 =
      -μX * A0 * dRef ^ ne *
        (ne * dv * (dx + dv * t0) / pathDistance dx dy dv t0 ^ (ne + 2)) := rfl

/-- Derivative of $\overline{A}(t)$ at $t_0$ equals `avgPathGainSlope` (`eq:apl`). -/
theorem hasDerivAt_avgPathGain (μX A0 dRef ne dx dy dv t0 : ℝ)
    (hdRef : 0 < dRef) (hd : (dx + dv * t0) ^ 2 + dy ^ 2 ≠ 0) :
    HasDerivAt (avgPathGain μX A0 dRef ne dx dy dv)
      (avgPathGainSlope μX A0 dRef ne dx dy dv t0) t0 := by
  let d0 : ℝ := pathDistance dx dy dv t0
  have hd_pos : 0 < d0 := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hd.symm)
  have hlin : HasDerivAt (fun t ↦ dx + dv * t) dv t0 := by
    have hmul : HasDerivAt (fun t ↦ dv * t) dv t0 := by
      simpa using (hasDerivAt_id t0).const_mul dv
    simpa using hmul.const_add dx
  have hsq : HasDerivAt (fun t ↦ (dx + dv * t) ^ 2 + dy ^ 2)
      (2 * (dx + dv * t0) * dv) t0 := by
    convert (hlin.pow 2).add_const (dy ^ 2) using 1
    ring
  have hd_deriv : HasDerivAt (pathDistance dx dy dv)
      (2 * (dx + dv * t0) * dv / (2 * d0)) t0 :=
    hsq.sqrt hd
  have hdiv : HasDerivAt (fun t ↦ dRef / pathDistance dx dy dv t)
      ((-dRef * (2 * (dx + dv * t0) * dv / (2 * d0))) / d0 ^ 2) t0 := by
    convert (hasDerivAt_const t0 dRef).div hd_deriv hd_pos.ne' using 1
    ring
  have hdiv_ne : dRef / d0 ≠ 0 := div_ne_zero hdRef.ne' hd_pos.ne'
  have hrpow := (hdiv.rpow_const (p := ne) (Or.inl hdiv_ne)).const_mul (μX * A0)
  have hfun : avgPathGain μX A0 dRef ne dx dy dv =
      fun t ↦ μX * A0 * (dRef / pathDistance dx dy dv t) ^ ne := rfl
  have hpow_div : (dRef / d0) ^ (ne - 1) = dRef ^ (ne - 1) / d0 ^ (ne - 1) :=
    Real.div_rpow hdRef.le hd_pos.le (ne - 1)
  have hdRef_rpow : dRef * dRef ^ (ne - 1) = dRef ^ ne := by
    have h := Real.rpow_add hdRef 1 (ne - 1)
    rw [Real.rpow_one] at h
    convert h.symm using 2
    ring
  have hd0_rpow : d0 ^ 2 * d0 * d0 ^ (ne - 1) = d0 ^ (ne + 2) := by
    have h1 : d0 ^ 2 * d0 = d0 ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      ring
    rw [h1, ← Real.rpow_add hd_pos]
    congr 1
    ring
  have hslope : avgPathGainSlope μX A0 dRef ne dx dy dv t0 =
      μX * A0 * ((-dRef * (2 * (dx + dv * t0) * dv / (2 * d0))) / d0 ^ 2 * ne *
        (dRef / d0) ^ (ne - 1)) := by
    rw [avgPathGainSlope_def, hpow_div]
    change -μX * A0 * dRef ^ ne * (ne * dv * (dx + dv * t0) / d0 ^ (ne + 2)) = _
    rw [← hdRef_rpow, ← hd0_rpow]
    have hd_rpow_ne : d0 ^ (ne - 1) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
    field_simp [hd_pos.ne', hd_rpow_ne]
  rw [hfun, hslope]
  exact hrpow

/-- When vehicles have zero relative speed ($\Delta_v = 0$), $a_{\mathrm{PL}} = 0$ and
$\overline{A}(t)$ is time-invariant. -/
theorem avgPathGainSlope_zero_dv (μX A0 dRef ne dx dy t0 : ℝ) :
    avgPathGainSlope μX A0 dRef ne dx dy 0 t0 = 0 := by
  simp [avgPathGainSlope]

end PathlossModel

section PathlossLoss

/-- Pathloss cross-correlation sum $J_{\mathrm{PL}}(x, y) =
\sum_{k=0}^{K-1} (b_{\mathrm{PL}} + a_{\mathrm{PL}} k T) \cos(y - 2 x k)$ (`eq:JPL`). -/
noncomputable def plCrossTerm (K : ℕ) (T bPL aPL x y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, (bPL + aPL * (k : ℝ) * T) * Real.cos (y - 2 * x * (k : ℝ))

lemma plCrossTerm_def (K : ℕ) (T bPL aPL x y : ℝ) :
    plCrossTerm K T bPL aPL x y =
      ∑ k ∈ Finset.range K, (bPL + aPL * (k : ℝ) * T) * Real.cos (y - 2 * x * (k : ℝ)) := rfl

/-- Mean path gain coefficient $c_1 = b_{\mathrm{PL}} + a_{\mathrm{PL}} T (K - 1) / 2$
(`eq:S:S0+JPL`). -/
noncomputable def plMeanWeight (K : ℕ) (T bPL aPL : ℝ) : ℝ :=
  affineMeanWeight K T bPL aPL

lemma plMeanWeight_def (K : ℕ) (T bPL aPL : ℝ) :
    plMeanWeight K T bPL aPL = affineMeanWeight K T bPL aPL := rfl

/-- Normalized sum-SNR under affine pathloss variation
$S_{\mathrm{PL}}(x, y) = c_1 K + J_{\mathrm{PL}}(x, y)$ (`eq:S:S0+JPL`). -/
noncomputable def plSumSNR (K : ℕ) (T bPL aPL x y : ℝ) : ℝ :=
  plMeanWeight K T bPL aPL * (K : ℝ) + plCrossTerm K T bPL aPL x y

lemma plSumSNR_def (K : ℕ) (T bPL aPL x y : ℝ) :
    plSumSNR K T bPL aPL x y =
      plMeanWeight K T bPL aPL * (K : ℝ) + plCrossTerm K T bPL aPL x y := rfl

/-- Pathloss sum-SNR loss function
$L_{\mathrm{PL}}(x) = -\inf_{y \in [0, 2\pi)} \frac{J_{\mathrm{PL}}(x, y)}{c_1 K}$
(`eq:Loss:PL`). -/
noncomputable def plLoss (K : ℕ) (T bPL aPL x : ℝ) : ℝ :=
  -sInf ((fun y ↦ plCrossTerm K T bPL aPL x y / (plMeanWeight K T bPL aPL * (K : ℝ))) ''
    Set.Ico 0 (2 * π))

lemma plLoss_def (K : ℕ) (T bPL aPL x : ℝ) :
    plLoss K T bPL aPL x =
      -sInf ((fun y ↦ plCrossTerm K T bPL aPL x y / (plMeanWeight K T bPL aPL * (K : ℝ))) ''
        Set.Ico 0 (2 * π)) := rfl

theorem plCrossTerm_eq_affineCrossTerm (K : ℕ) (T bPL aPL x y : ℝ) :
    plCrossTerm K T bPL aPL x y = affineCrossTerm K T bPL aPL x y := by
  rw [plCrossTerm, affineCrossTerm_def]

theorem plLoss_eq_affineLoss (K : ℕ) (T bPL aPL x : ℝ) :
    plLoss K T bPL aPL x = affineLoss K T bPL aPL x := by
  simp_rw [plLoss, affineLoss_def, plCrossTerm_eq_affineCrossTerm, plMeanWeight]

/-- Two-antenna ($L = 2$) isotropic normalized sum-SNR under combined affine pathloss
$\overline{A}(k T) = b_{\mathrm{PL}} + a_{\mathrm{PL}} k T$ and affine channel-phase variation
$\psi_1(k) = \hat{\psi}_1 + a_\Omega k T$ equals `plSumSNR` at $x = (\varphi - a_\Omega) T / 2$
and $y = \hat{\psi}_1 - \psi_0$ (`sec:combined:PL+phi`). -/
theorem sumPacketSNR_two_affine_pl_omega_eq {K : ℕ} (hK : 0 < K) {Pt σn T : ℝ}
    (hPt : 0 < Pt) (hσ : 0 < σn) {g : Fin 2 → ℂ} (hg0 : ‖g 0‖ = 1) (hg1 : ‖g 1‖ = 1)
    (bPL aPL φ ψ₀ hatPsi1 aOmega : ℝ) :
    (σn ^ 2 / Pt) * ∑ k ∈ Finset.range K,
        packetSNR 2 ((bPL + aPL * (k : ℝ) * T) * Pt) σn T g ![0, φ]
          ![ψ₀, hatPsi1 + aOmega * (k : ℝ) * T] k =
      plSumSNR K T bPL aPL ((φ - aOmega) * T / 2) (hatPsi1 - ψ₀) := by
  have hnorm : ∀ k : ℕ,
      ‖∑ l : Fin 2, (‖g l‖ : ℂ) * Complex.exp (-Complex.I *
        ((![ψ₀, hatPsi1 + aOmega * (k : ℝ) * T] l - ![0, φ] l * (k : ℝ) * T : ℝ) : ℂ))‖ ^ 2 =
      2 + 2 * Real.cos (hatPsi1 - ψ₀ - 2 * ((φ - aOmega) * T / 2) * (k : ℝ)) := by
    intro k
    let θ₀ : ℝ := ψ₀
    let θ₁ : ℝ := hatPsi1 + aOmega * (k : ℝ) * T - φ * (k : ℝ) * T
    let z : ℂ := Complex.exp (-Complex.I * (θ₀ : ℂ)) + Complex.exp (-Complex.I * (θ₁ : ℂ))
    have hz_eq : (∑ l : Fin 2, (‖g l‖ : ℂ) * Complex.exp (-Complex.I *
        ((![ψ₀, hatPsi1 + aOmega * (k : ℝ) * T] l - ![0, φ] l * (k : ℝ) * T : ℝ) : ℂ))) = z := by
      rw [Fin.sum_univ_two]
      simp [z, θ₀, θ₁, hg0, hg1]
    rw [hz_eq]
    have hz_conj : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj']; norm_cast
    have hre : ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by rw [hz_conj, Complex.ofReal_re]
    rw [hre]
    have hc : starRingEnd ℂ z =
        Complex.exp (Complex.I * (θ₀ : ℂ)) + Complex.exp (Complex.I * (θ₁ : ℂ)) := by
      dsimp [z]
      rw [map_add, ← Complex.exp_conj, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
        Complex.conj_ofReal, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      simp [neg_neg]
    rw [hc]
    change ((Complex.exp (-Complex.I * (θ₀ : ℂ)) + Complex.exp (-Complex.I * (θ₁ : ℂ))) *
      (Complex.exp (Complex.I * (θ₀ : ℂ)) + Complex.exp (Complex.I * (θ₁ : ℂ)))).re = _
    have hmul : (Complex.exp (-Complex.I * (θ₀ : ℂ)) + Complex.exp (-Complex.I * (θ₁ : ℂ))) *
        (Complex.exp (Complex.I * (θ₀ : ℂ)) + Complex.exp (Complex.I * (θ₁ : ℂ))) =
        2 + Complex.exp (Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ)) +
          Complex.exp (-Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ)) := by
      have e0 : Complex.exp (-Complex.I * (θ₀ : ℂ)) * Complex.exp (Complex.I * (θ₀ : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      have e1 : Complex.exp (-Complex.I * (θ₁ : ℂ)) * Complex.exp (Complex.I * (θ₁ : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      have e01 : Complex.exp (-Complex.I * (θ₀ : ℂ)) * Complex.exp (Complex.I * (θ₁ : ℂ)) =
          Complex.exp (Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have e10 : Complex.exp (-Complex.I * (θ₁ : ℂ)) * Complex.exp (Complex.I * (θ₀ : ℂ)) =
          Complex.exp (-Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc (Complex.exp (-Complex.I * (θ₀ : ℂ)) + Complex.exp (-Complex.I * (θ₁ : ℂ))) *
            (Complex.exp (Complex.I * (θ₀ : ℂ)) + Complex.exp (Complex.I * (θ₁ : ℂ)))
          = Complex.exp (-Complex.I * (θ₀ : ℂ)) * Complex.exp (Complex.I * (θ₀ : ℂ)) +
            Complex.exp (-Complex.I * (θ₀ : ℂ)) * Complex.exp (Complex.I * (θ₁ : ℂ)) +
            Complex.exp (-Complex.I * (θ₁ : ℂ)) * Complex.exp (Complex.I * (θ₀ : ℂ)) +
            Complex.exp (-Complex.I * (θ₁ : ℂ)) * Complex.exp (Complex.I * (θ₁ : ℂ)) := by ring
        _ = 2 + Complex.exp (Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ)) +
              Complex.exp (-Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ)) := by
            rw [e0, e1, e01, e10]; ring
    rw [hmul]
    have hre1 : (Complex.exp (Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ))).re = Real.cos (θ₁ - θ₀) := by
      rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re]
    have hre2 : (Complex.exp (-Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ))).re = Real.cos (θ₁ - θ₀) := by
      have : -Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ) = ((-(θ₁ - θ₀) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    rw [Complex.add_re, Complex.add_re, Complex.re_ofNat, hre1, hre2]
    have harg : θ₁ - θ₀ = hatPsi1 - ψ₀ - 2 * ((φ - aOmega) * T / 2) * (k : ℝ) := by
      dsimp [θ₀, θ₁]; ring
    rw [harg]
    ring
  simp_rw [packetSNR_def, hnorm]
  rw [Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range K,
      (σn ^ 2 / Pt) * (((bPL + aPL * (k : ℝ) * T) * Pt) / (((2 : ℕ) : ℝ) * σn ^ 2) *
        (2 + 2 * Real.cos (hatPsi1 - ψ₀ - 2 * ((φ - aOmega) * T / 2) * (k : ℝ)))) =
      (bPL + aPL * (k : ℝ) * T) +
        (bPL + aPL * (k : ℝ) * T) *
          Real.cos (hatPsi1 - ψ₀ - 2 * ((φ - aOmega) * T / 2) * (k : ℝ)) := by
    intro k _
    norm_num
    field_simp [hPt.ne', hσ.ne']
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, sum_affineWeights_eq hK,
    plSumSNR_def, plMeanWeight_def, plCrossTerm_def]

/-- Two-antenna ($L = 2$) isotropic normalized sum-SNR under affine path gain
$\overline{A}(k T) = b_{\mathrm{PL}} + a_{\mathrm{PL}} k T$ equals `plSumSNR` (`eq:S:S0+JPL`). -/
theorem sumPacketSNR_two_affine_pl_eq {K : ℕ} (hK : 0 < K) {Pt σn T : ℝ}
    (hPt : 0 < Pt) (hσ : 0 < σn) {g : Fin 2 → ℂ} (hg0 : ‖g 0‖ = 1) (hg1 : ‖g 1‖ = 1)
    (bPL aPL φ ψ₀ ψ₁ : ℝ) :
    (σn ^ 2 / Pt) * ∑ k ∈ Finset.range K,
        packetSNR 2 ((bPL + aPL * (k : ℝ) * T) * Pt) σn T g ![0, φ] ![ψ₀, ψ₁] k =
      plSumSNR K T bPL aPL (φ * T / 2) (ψ₁ - ψ₀) := by
  have h := sumPacketSNR_two_affine_pl_omega_eq (T := T) hK hPt hσ hg0 hg1 bPL aPL φ ψ₀ ψ₁ 0
  simp only [zero_mul, add_zero, sub_zero] at h
  exact h

private lemma sInf_add_mul_image_pl {S : Set ℝ} (hSne : S.Nonempty) (hSbdd : BddBelow S)
    (d : ℝ) {c : ℝ} (hc : 0 < c) :
    sInf ((fun z ↦ d + c * z) '' S) = d + c * sInf S := by
  have hbdd' : BddBelow ((fun z ↦ d + c * z) '' S) := by
    obtain ⟨lb, hlb⟩ := hSbdd
    refine ⟨d + c * lb, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    linarith [mul_le_mul_of_nonneg_left (hlb hz) hc.le]
  refine le_antisymm ?_ ?_
  · have hle : ∀ z ∈ S, (sInf ((fun z ↦ d + c * z) '' S) - d) / c ≤ z := by
      intro z hz
      rw [div_le_iff₀ hc]
      linarith [csInf_le hbdd' ⟨z, hz, rfl⟩]
    have hinf := le_csInf hSne hle
    rw [div_le_iff₀ hc] at hinf
    linarith
  · refine le_csInf (hSne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    linarith [mul_le_mul_of_nonneg_left (csInf_le hSbdd hz) hc.le]

/-- Worst-case pathloss sum-SNR satisfies
$\inf_y S_{\mathrm{PL}}(x, y) = c_1 K (1 - L_{\mathrm{PL}}(x))$ (`eq:S:OmLpl`). -/
theorem sInf_plSumSNR_eq {K : ℕ} (hK : 0 < K) {T bPL aPL : ℝ}
    (hpos : ∀ k < K, 0 < bPL + aPL * (k : ℝ) * T) (x : ℝ) :
    sInf ((fun y ↦ plSumSNR K T bPL aPL x y) '' Set.Ico 0 (2 * π)) =
      plMeanWeight K T bPL aPL * (K : ℝ) * (1 - plLoss K T bPL aPL x) := by
  have hc1_pos : 0 < plMeanWeight K T bPL aPL := affineMeanWeight_pos hK hpos
  have hcK_pos : 0 < plMeanWeight K T bPL aPL * (K : ℝ) :=
    mul_pos hc1_pos (Nat.cast_pos.mpr hK)
  let cK : ℝ := plMeanWeight K T bPL aPL * (K : ℝ)
  let S : Set ℝ := (fun y ↦ plCrossTerm K T bPL aPL x y / cK) '' Set.Ico 0 (2 * π)
  have hSne : S.Nonempty := ⟨_, ⟨0, ⟨le_rfl, Real.two_pi_pos⟩, rfl⟩⟩
  have hSbdd : BddBelow S := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    rw [le_div_iff₀ hcK_pos, neg_one_mul, plCrossTerm]
    have hsum : plMeanWeight K T bPL aPL * (K : ℝ) =
        ∑ k ∈ Finset.range K, (bPL + aPL * (k : ℝ) * T) :=
      (sum_affineWeights_eq hK T bPL aPL).symm
    rw [hsum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_pos : 0 < bPL + aPL * (k : ℝ) * T := hpos k (Finset.mem_range.mp hk)
    have hcos := Real.neg_one_le_cos (y - 2 * x * (k : ℝ))
    nlinarith
  have himg : (fun y ↦ plSumSNR K T bPL aPL x y) '' Set.Ico 0 (2 * π) =
      (fun z ↦ cK + cK * z) '' S := by
    ext w
    simp only [Set.mem_image, S, plSumSNR]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨plCrossTerm K T bPL aPL x y / cK, ⟨y, hy, rfl⟩,
        by rw [mul_div_cancel₀ _ hcK_pos.ne']⟩
    · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, by rw [mul_div_cancel₀ _ hcK_pos.ne']⟩
  rw [himg, sInf_add_mul_image_pl hSne hSbdd cK hcK_pos, plLoss]
  change cK + cK * sInf S = cK * (1 - (-sInf S))
  ring

/-- On the critical set $\mathcal{X}$, the pathloss loss satisfies $L_{\mathrm{PL}}(x) = 1$. -/
theorem plLoss_eq_one_of_mem_badPhaseSet {K : ℕ} (hK : 0 < K) {T bPL aPL x : ℝ}
    (hpos : ∀ k < K, 0 < bPL + aPL * (k : ℝ) * T) (hx : x ∈ badPhaseSet) :
    plLoss K T bPL aPL x = 1 := by
  rw [plLoss_eq_affineLoss]
  exact affineLoss_eq_one_of_mem_badPhaseSet hK hpos hx

/-- Off the critical set $\mathcal{X}$, the pathloss loss satisfies
$L_{\mathrm{PL}}(x) = \frac{\sqrt{c_1^2 f_1(x)^2 + c_2^2 f_2(x)^2}}{c_1 K}$. -/
theorem plLoss_eq_sqrt_of_not_mem_badPhaseSet {K : ℕ} (hK : 0 < K) {T bPL aPL x : ℝ}
    (hpos : ∀ k < K, 0 < bPL + aPL * (k : ℝ) * T) (hx : x ∉ badPhaseSet) :
    plLoss K T bPL aPL x =
      Real.sqrt (plMeanWeight K T bPL aPL ^ 2 * dirichletQuotient K x ^ 2 +
          affineSlopeHalf T aPL ^ 2 * dirichletQuotientDeriv K x ^ 2) /
        (plMeanWeight K T bPL aPL * (K : ℝ)) := by
  rw [plLoss_eq_affineLoss, plMeanWeight_def]
  exact affineLoss_eq_sqrt_of_not_mem_badPhaseSet hK hpos hx

/-- Periodicity of $L_{\mathrm{PL}}$ with period $\pi$:
$L_{\mathrm{PL}}(x + \pi) = L_{\mathrm{PL}}(x)$. -/
theorem plLoss_periodic_pi {K : ℕ} (hK : 0 < K) {T bPL aPL : ℝ}
    (hpos : ∀ k < K, 0 < bPL + aPL * (k : ℝ) * T) (x : ℝ) :
    plLoss K T bPL aPL (x + π) = plLoss K T bPL aPL x := by
  simp_rw [plLoss_eq_affineLoss]
  exact affineLoss_periodic_pi hK hpos x

/-- Reflection symmetry of $L_{\mathrm{PL}}$ around $\pi / 2$:
$L_{\mathrm{PL}}(\pi / 2 + x) = L_{\mathrm{PL}}(\pi / 2 - x)$. -/
theorem plLoss_sym_pi_div_two {K : ℕ} (hK : 0 < K) {T bPL aPL : ℝ}
    (hpos : ∀ k < K, 0 < bPL + aPL * (k : ℝ) * T) (x : ℝ) :
    plLoss K T bPL aPL (π / 2 + x) = plLoss K T bPL aPL (π / 2 - x) := by
  simp_rw [plLoss_eq_affineLoss]
  exact affineLoss_sym_pi_div_two hK hpos x

/-- Nonnegativity of $L_{\mathrm{PL}}$: $0 \le L_{\mathrm{PL}}(x)$ for all $x \in \mathbb{R}$. -/
theorem plLoss_nonneg {K : ℕ} (hK : 0 < K) {T bPL aPL : ℝ}
    (hpos : ∀ k < K, 0 < bPL + aPL * (k : ℝ) * T) (x : ℝ) :
    0 ≤ plLoss K T bPL aPL x := by
  rw [plLoss_eq_affineLoss]
  exact affineLoss_nonneg hK hpos x

/-- Strict positivity of $L_{\mathrm{PL}}$: $0 < L_{\mathrm{PL}}(x)$ whenever
$a_{\mathrm{PL}} \neq 0$ (`eq:lem:PL:upper:lower`). -/
theorem plLoss_pos_of_ne_zero {K : ℕ} (hK : 0 < K) {T bPL aPL : ℝ} (hT : 0 < T) (ha : aPL ≠ 0)
    (hpos : ∀ k < K, 0 < bPL + aPL * (k : ℝ) * T) (x : ℝ) :
    0 < plLoss K T bPL aPL x := by
  rw [plLoss_eq_affineLoss]
  exact affineLoss_pos_of_ne_zero hK hT ha hpos x

/-- Upper bound on $L_{\mathrm{PL}}$: $L_{\mathrm{PL}}(x) \le 1$ (`eq:lem:PL:upper:lower`). -/
theorem plLoss_le_one {K : ℕ} (hK : 0 < K) {T bPL aPL : ℝ}
    (hpos : ∀ k < K, 0 < bPL + aPL * (k : ℝ) * T) (x : ℝ) :
    plLoss K T bPL aPL x ≤ 1 := by
  rw [plLoss_eq_affineLoss]
  exact affineLoss_le_one hK hpos x

/-- Explicit formula on $\mathcal{X}^\star$: for $x \in \mathcal{X}^\star$,
$L_{\mathrm{PL}}(x) = \left|\frac{c_2}{c_1 \sin x}\right|$ (`eq:lem:PL:xstar`). -/
theorem plLoss_eq_of_mem_optimalPhaseSet {K : ℕ} (hK : 0 < K) {T bPL aPL x : ℝ}
    (hpos : ∀ k < K, 0 < bPL + aPL * (k : ℝ) * T) (hx : x ∈ optimalPhaseSet K) :
    plLoss K T bPL aPL x =
      |affineSlopeHalf T aPL / (plMeanWeight K T bPL aPL * Real.sin x)| := by
  rw [plLoss_eq_affineLoss, plMeanWeight_def]
  exact affineLoss_eq_of_mem_optimalPhaseSet hK hpos hx

/-- Upper and lower bounds off $\mathcal{X}$: for $x \notin \mathcal{X}$,
$\frac{|f_1(x)|}{K} \le L_{\mathrm{PL}}(x) \le
\frac{\sqrt{(K - 1)^2 f_1(x)^2 + f_2(x)^2}}{K (K - 1)}$ (`eq:lem:PL:Bounds`). -/
theorem plLoss_bounds_of_not_mem_badPhaseSet {K : ℕ} (hK : 1 < K) {T bPL aPL x : ℝ}
    (hT : 0 < T) (hpos : ∀ k < K, 0 < bPL + aPL * (k : ℝ) * T) (hx : x ∉ badPhaseSet) :
    |dirichletQuotient K x| / (K : ℝ) ≤ plLoss K T bPL aPL x ∧
      plLoss K T bPL aPL x ≤
        Real.sqrt (((K : ℝ) - 1) ^ 2 * dirichletQuotient K x ^ 2 +
            dirichletQuotientDeriv K x ^ 2) /
          (((K : ℝ) - 1) * (K : ℝ)) := by
  rw [plLoss_eq_affineLoss]
  exact affineLoss_bounds_of_not_mem_badPhaseSet hK hT hpos hx

/-- Robustness under pathloss variation (`eq:rulePL:ruleOmega`): when $a_{\mathrm{PL}} \neq 0$,
a slope $\alpha \in \mathcal{A}^\star$ minimizes $L_{\mathrm{PL}}(\alpha T / 2)$ over
$\mathcal{A}^\star$ if and only if $\alpha$ satisfies the design rule `designRuleSet K T`. -/
theorem plLoss_min_iff_designRuleSet {K : ℕ} (hK : 1 < K) {T bPL aPL : ℝ}
    (hT : 0 < T) (ha : aPL ≠ 0) (hpos : ∀ k < K, 0 < bPL + aPL * (k : ℝ) * T)
    {α : ℝ} (hα : α ∈ phaseSlopeSet K T) :
    (∀ α' ∈ phaseSlopeSet K T,
        plLoss K T bPL aPL (α * T / 2) ≤ plLoss K T bPL aPL (α' * T / 2)) ↔
      α ∈ designRuleSet K T := by
  have hKpos : 0 < K := lt_trans Nat.zero_lt_one hK
  have hc1_pos : 0 < plMeanWeight K T bPL aPL := affineMeanWeight_pos hKpos hpos
  have hc2_pos : 0 < |affineSlopeHalf T aPL| / plMeanWeight K T bPL aPL := by
    have hc2_ne : affineSlopeHalf T aPL ≠ 0 := by
      rw [affineSlopeHalf_def]
      exact div_ne_zero (mul_ne_zero ha hT.ne') two_ne_zero
    exact div_pos (abs_pos.mpr hc2_ne) hc1_pos
  have hloss_val : ∀ γ ∈ phaseSlopeSet K T,
      plLoss K T bPL aPL (γ * T / 2) =
        (|affineSlopeHalf T aPL| / plMeanWeight K T bPL aPL) / Real.sin (γ * T / 2) := by
    intro γ hγ
    obtain ⟨hopt, hx0, hxpi⟩ := mem_phaseSlopeSet_mul_div_two_mem_optimal hK hT hγ
    have hsin_pos : 0 < Real.sin (γ * T / 2) := Real.sin_pos_of_pos_of_lt_pi hx0 hxpi
    rw [plLoss_eq_of_mem_optimalPhaseSet hKpos hpos hopt, abs_div, abs_mul,
      abs_of_pos hc1_pos, abs_of_pos hsin_pos]
    ring
  have hsin_iff : ∀ γ ∈ phaseSlopeSet K T,
      Real.sin (γ * T / 2) = Real.sin (π / 2 - |γ * T / 2 - π / 2|) := by
    intro γ _
    rcases le_or_gt (γ * T / 2) (π / 2) with h | h
    · rw [abs_of_nonpos (by linarith)]
      ring_nf
    · rw [abs_of_pos (by linarith), ← Real.sin_pi_sub (γ * T / 2)]
      ring_nf
  have hrad_mem : ∀ γ ∈ phaseSlopeSet K T,
      π / 2 - |γ * T / 2 - π / 2| ∈ Set.Icc (-(π / 2)) (π / 2) := by
    intro γ hγ
    obtain ⟨_, hx0, hxpi⟩ := mem_phaseSlopeSet_mul_div_two_mem_optimal hK hT hγ
    rcases le_or_gt (γ * T / 2) (π / 2) with h | h
    · rw [abs_of_nonpos (by linarith)]
      constructor <;> linarith
    · rw [abs_of_pos (by linarith)]
      constructor <;> linarith
  have hmono_iff : ∀ α' ∈ phaseSlopeSet K T,
      (plLoss K T bPL aPL (α * T / 2) ≤ plLoss K T bPL aPL (α' * T / 2)) ↔
        |α * T / 2 - π / 2| ≤ |α' * T / 2 - π / 2| := by
    intro α' hα'
    obtain ⟨_, hα0, hαpi⟩ := mem_phaseSlopeSet_mul_div_two_mem_optimal hK hT hα
    obtain ⟨_, hα0', hαpi'⟩ := mem_phaseSlopeSet_mul_div_two_mem_optimal hK hT hα'
    have hsinα : 0 < Real.sin (α * T / 2) := Real.sin_pos_of_pos_of_lt_pi hα0 hαpi
    have hsinα' : 0 < Real.sin (α' * T / 2) := Real.sin_pos_of_pos_of_lt_pi hα0' hαpi'
    rw [hloss_val α hα, hloss_val α' hα']
    constructor
    · intro hle
      have hsin_le : Real.sin (α' * T / 2) ≤ Real.sin (α * T / 2) :=
        (div_le_div_iff_of_pos_left hc2_pos hsinα hsinα').mp hle
      rw [hsin_iff α hα, hsin_iff α' hα'] at hsin_le
      have hsub :=
        (Real.strictMonoOn_sin.le_iff_le (hrad_mem α' hα') (hrad_mem α hα)).mp hsin_le
      linarith
    · intro hle
      have hsub : π / 2 - |α' * T / 2 - π / 2| ≤ π / 2 - |α * T / 2 - π / 2| := by linarith
      have hsin_le : Real.sin (α' * T / 2) ≤ Real.sin (α * T / 2) := by
        rw [hsin_iff α hα, hsin_iff α' hα']
        exact Real.strictMonoOn_sin.monotoneOn (hrad_mem α' hα') (hrad_mem α hα) hsub
      exact div_le_div_of_nonneg_left hc2_pos.le hsinα' hsin_le
  rw [mem_designRuleSet_iff]
  constructor
  · intro hmin
    exact ⟨hα, fun α' hα' ↦ (hmono_iff α' hα').mp (hmin α' hα')⟩
  · intro ⟨_, hmin⟩ α' hα'
    exact (hmono_iff α' hα').mpr (hmin α' hα')

/-- Same-lane midpoint ratio formula: when $d_y = 0$, $t_0 = (K - 1) T / 2$,
$a_{\mathrm{PL}} = \overline{A}'(t_0)$, and
$b_{\mathrm{PL}} = \overline{A}(t_0) - a_{\mathrm{PL}} t_0$,
$\left|\frac{c_2}{c_1}\right| = \frac{n_e |\Delta_v|}{|d_x + \Delta_v t_0|} \frac{T}{2}$. -/
theorem abs_plSlopeHalf_div_plMeanWeight_eq {K : ℕ} {T μX A0 dRef ne dx dv : ℝ}
    (hT : 0 ≤ T) (hμ : μX ≠ 0) (hA : A0 ≠ 0) (hdRef : 0 < dRef) (hne : 0 ≤ ne)
    (hx : dx + dv * (((K : ℝ) - 1) * T / 2) ≠ 0) :
    let t0 : ℝ := ((K : ℝ) - 1) * T / 2
    let aPL : ℝ := avgPathGainSlope μX A0 dRef ne dx 0 dv t0
    let bPL : ℝ := avgPathGain μX A0 dRef ne dx 0 dv t0 - aPL * t0
    |affineSlopeHalf T aPL / plMeanWeight K T bPL aPL| =
      ne * |dv| / |dx + dv * t0| * (T / 2) := by
  intro t0 aPL bPL
  let s : ℝ := dx + dv * t0
  have hs_ne : s ≠ 0 := hx
  have hd_eq : pathDistance dx 0 dv t0 = |s| := by
    rw [pathDistance_def, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  have hc1_eq : plMeanWeight K T bPL aPL = avgPathGain μX A0 dRef ne dx 0 dv t0 := by
    rw [plMeanWeight_def, affineMeanWeight_def]
    dsimp [bPL, t0]
    ring
  have hdrpow : (dRef / |s|) ^ ne = dRef ^ ne / |s| ^ ne :=
    Real.div_rpow hdRef.le (abs_nonneg s) ne
  have hadd2 : |s| ^ (ne + 2) = |s| ^ ne * s ^ 2 := by
    rw [Real.rpow_add (abs_pos.mpr hs_ne),
      show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]
  have hratio : affineSlopeHalf T aPL / plMeanWeight K T bPL aPL =
      -(ne * dv / s) * (T / 2) := by
    rw [hc1_eq, affineSlopeHalf_def]
    dsimp [aPL]
    rw [avgPathGainSlope_def, avgPathGain_def, hd_eq, hdrpow, hadd2]
    change (-μX * A0 * dRef ^ ne * (ne * dv * s / (|s| ^ ne * s ^ 2)) * T / 2) /
        (μX * A0 * (dRef ^ ne / |s| ^ ne)) = _
    have hs_rpow : |s| ^ ne ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hs_ne) _).ne'
    have hdRef_rpow : dRef ^ ne ≠ 0 := (Real.rpow_pos_of_pos hdRef _).ne'
    field_simp [hμ, hA, hs_ne, hs_rpow, hdRef_rpow]
  rw [hratio, abs_mul, abs_neg, abs_div, abs_mul, abs_of_nonneg hne,
    abs_of_nonneg (div_nonneg hT two_pos.le)]

/-- Zero-slope pathloss loss coincides with the constant-pathloss channel-phase loss:
$L_{\mathrm{PL}}(x)|_{a_{\mathrm{PL}} = 0} = L_\Omega(x)$ whenever $b_{\mathrm{PL}} > 0$
(`sec:combined:PL+phi`). -/
theorem plLoss_zero_slope_eq_omegaLoss {K : ℕ} (hK : 0 < K) {T bPL : ℝ} (hb : 0 < bPL) (x : ℝ) :
    plLoss K T bPL 0 x = omegaLoss K x := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hc : plMeanWeight K T bPL 0 = bPL := by
    rw [plMeanWeight_def, affineMeanWeight_def]
    ring
  have hfun : (fun y ↦ plCrossTerm K T bPL 0 x y / (plMeanWeight K T bPL 0 * (K : ℝ))) =
      fun y ↦ omegaCrossTerm K x y / (K : ℝ) := by
    ext y
    have hcross : plCrossTerm K T bPL 0 x y = bPL * omegaCrossTerm K x y := by
      rw [plCrossTerm_def, omegaCrossTerm_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hc, hcross, div_eq_div_iff (mul_ne_zero hb.ne' hK_ne) hK_ne]
    ring
  rw [plLoss_def, omegaLoss_def, hfun]

/-- Combined $\Omega$ and PL variation: time-varying pathloss increases the loss function
compared to constant pathloss ($\Delta_v = 0$, $L_\Omega$):
$L_\Omega(x) \le L_{\mathrm{PL}}(x)$ for all $x \in \mathbb{R}$. -/
theorem omegaLoss_le_plLoss {K : ℕ} (hK : 1 < K) {T bPL aPL : ℝ} (hT : 0 < T)
    (hpos : ∀ k < K, 0 < bPL + aPL * (k : ℝ) * T) (x : ℝ) :
    omegaLoss K x ≤ plLoss K T bPL aPL x := by
  have hKpos : 0 < K := lt_trans Nat.zero_lt_one hK
  by_cases hx : x ∈ badPhaseSet
  · rw [omegaLoss_eq_one_of_mem_badPhaseSet hKpos hx,
      plLoss_eq_one_of_mem_badPhaseSet hKpos hpos hx]
  · rw [omegaLoss_eq_abs_dirichletQuotient_div hKpos hx]
    exact (plLoss_bounds_of_not_mem_badPhaseSet hK hT hpos hx).1

end PathlossLoss

end Papers.arxiv_2208_00851
