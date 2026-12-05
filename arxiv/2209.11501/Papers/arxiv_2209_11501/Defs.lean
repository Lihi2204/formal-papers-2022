module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Cao, Huan Zhang, Zheng Shi, Hong Wang,
   Yaru Fu, Guanghua Yang, Shaodan Ma, "Outage Performance Analysis of HARQ-Aided Multi-RIS
   Systems", arXiv:2209.11501 (v1), https://arxiv.org/abs/2209.11501. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

/-!
# Core Definitions for HARQ-Aided Multi-RIS Systems

This module defines the multi-RIS wireless communication network carrier, phase-shift and
reflection-amplitude configurations, LoS and Rician fading link channels, Type-I HARQ and
HARQ with chase combining (HARQ-CC) mutual information metrics, and closed-form channel-gain CDF
and outage probability series from Qi Cao, Huan Zhang, Zheng Shi, Hong Wang, Yaru Fu, Guanghua Yang,
and Shaodan Ma, *Outage Performance Analysis of HARQ-Aided Multi-RIS Systems*
(`arXiv:2209.11501v1`).

## Main declarations

* `Papers.arxiv_2209_11501.MultiRISNetwork`: Multi-RIS network carrier storing element counts
  $N_k$, positive path losses $\beta^{(s,d)}, \beta_k^{(s,r)}, \beta_k^{(r,d)} > 0$, Rician
  factors $\kappa^{(s,d)}, \kappa_k^{(r,d)} \ge 0$, and unit-norm deterministic LoS components.
* `Papers.arxiv_2209_11501.MultiRISNetwork.PhaseShift`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.FeasiblePhaseShift`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.AmplitudeCoeff`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.FeasibleAmplitude`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.unitAmplitude`: Phase-shift vectors
  $\theta_{k,n} \in [0, 2\pi]$ and reflection amplitudes $\alpha_{k,n} \in (0, 1]$ with ideal
  unit reflection $\alpha_{k,n} = 1$.
* `Papers.arxiv_2209_11501.MultiRISNetwork.channelSR`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.channelSD`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.channelRD`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.equivChannelWithAmp`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.equivChannel`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.receivedSignalWithAmp`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.receivedSignal`: Link channels, composite channel
  $h_l$, and destination received signal $y_l = \sqrt{P} h_l x_l + z$.
* `Papers.arxiv_2209_11501.MultiRISNetwork.losMean`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.nlosComponent`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.psiGLoS`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.psiGNLoS`: Deterministic LoS mean, zero-mean NLoS
  component, LoS power $\Psi_{gLoS}(\boldsymbol{\theta})$, and NLoS variance $\Psi_{gNLoS}$.
* `Papers.arxiv_2209_11501.avgSNR`, `Papers.arxiv_2209_11501.outageThreshold`,
  `Papers.arxiv_2209_11501.mutualInfoTypeI`, `Papers.arxiv_2209_11501.mutualInfoCC`,
  `Papers.arxiv_2209_11501.distPathLoss`: Average SNR $\rho = P / \sigma^2$, outage gain
  threshold $\psi = (2^R - 1) / \rho$, HARQ accumulated mutual information metrics, and
  distance-based path-loss model $\beta = (d / d_0)^{-\alpha}$.
* `Papers.arxiv_2209_11501.MultiRISNetwork.channelGainCDFTerm`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.channelGainCDF`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.outageProbTypeI`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.xiParam`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.totalGainCDFTerm`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.totalGainCDF`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.outageProbCC`: Exact single-round and combined
  channel-gain CDF and outage probability series.

## Source correspondence

* `HARQ_RIS.tex`, Section II,
  lines 108–153:
  * Eq. (1) (`\label{eqn:hsr}`, line 120): `MultiRISNetwork.channelSR`.
  * Eq. (2) (`\label{eqn:hsd}`, line 126): `MultiRISNetwork.channelSD`.
  * Eq. (3) (`\label{eqn:hrd}`, line 130): `MultiRISNetwork.channelRD`.
  * Eq. (4) (`\label{eqn:received signal}`, line 137):
    `MultiRISNetwork.equivChannelWithAmp`, `MultiRISNetwork.equivChannel`,
    `MultiRISNetwork.receivedSignalWithAmp`, and `MultiRISNetwork.receivedSignal`.
  * Eq. (5) (`\label{Type_I}`, line 145): `mutualInfoTypeI`.
  * Eq. (6) (`\label{Type_CC}`, line 150): `mutualInfoCC`.
  * Line 152 ($\rho = P/\sigma^2$): `avgSNR`.
* `HARQ_RIS.tex`, Section III, lines 163–264:
  * Eq. (8) (`\label{eqn:PDF_h_l}`, line 168), Eq. (9) (`\label{eqn:glos}`, line 173),
    Eq. (10) (`\label{eqn:gnlos}`, line 178), and Eq. (7)/(11) (`\label{eqn:Pout_I}`, line 190):
    `MultiRISNetwork.psiGLoS`, `MultiRISNetwork.psiGNLoS`,
    `MultiRISNetwork.channelGainCDFTerm`, `MultiRISNetwork.channelGainCDF`, and
    `MultiRISNetwork.outageProbTypeI`.
  * Eq. (12) (`\label{eqn:CDF_CC}`, line 253) and Eq. (13) (`\label{Pout_CC}`, line 263):
    `MultiRISNetwork.xiParam`, `MultiRISNetwork.totalGainCDFTerm`,
    `MultiRISNetwork.totalGainCDF`, and `MultiRISNetwork.outageProbCC`.
* `HARQ_RIS.tex`, Section V, line 379:
  `distPathLoss`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Finset Real Set

namespace Papers.arxiv_2209_11501

/-- Multi-RIS wireless communication network with a single-antenna source, a single-antenna
destination, and `K` passive reconfigurable intelligent surfaces (RISs), where the `k`-th RIS
has `N k` reflecting elements. -/
@[ext]
structure MultiRISNetwork (K : ℕ) where
  /-- Number of passive reflecting elements on the `k`-th RIS (`k : Fin K`). -/
  N : Fin K → ℕ
  /-- Direct S–D distance-dependent path loss $\beta^{(s,d)}$. -/
  betaSD : ℝ
  /-- S–RIS distance-dependent path losses $\beta_k^{(s,r)}$ for each RIS `k : Fin K`. -/
  betaSR : Fin K → ℝ
  /-- RIS–D distance-dependent path losses $\beta_k^{(r,d)}$ for each RIS `k : Fin K`. -/
  betaRD : Fin K → ℝ
  /-- Direct S–D Rician factor $\kappa^{(s,d)} \ge 0$. -/
  kappaSD : ℝ
  /-- RIS–D Rician factors $\kappa_k^{(r,d)} \ge 0$ for each RIS `k : Fin K`. -/
  kappaRD : Fin K → ℝ
  /-- Normalized deterministic LoS component $\bar{h}^{s,d} \in \mathbb{C}$ of the S–D link. -/
  losSD : ℂ
  /-- Normalized deterministic LoS components $\bar{h}_{k,n}^{(s,r)} \in \mathbb{C}$ of the
  S–RIS links. -/
  losSR : ∀ k : Fin K, Fin (N k) → ℂ
  /-- Normalized deterministic LoS components $\bar{h}_{k,n}^{(r,d)} \in \mathbb{C}$ of the
  RIS–D links. -/
  losRD : ∀ k : Fin K, Fin (N k) → ℂ
  /-- Strict positivity $\beta^{(s,d)} > 0$ of the direct S–D path loss. -/
  betaSD_pos : 0 < betaSD
  /-- Strict positivity $\beta_k^{(s,r)} > 0$ of each S–RIS path loss. -/
  betaSR_pos : ∀ k : Fin K, 0 < betaSR k
  /-- Strict positivity $\beta_k^{(r,d)} > 0$ of each RIS–D path loss. -/
  betaRD_pos : ∀ k : Fin K, 0 < betaRD k
  /-- Nonnegativity $\kappa^{(s,d)} \ge 0$ of the direct S–D Rician factor. -/
  kappaSD_nonneg : 0 ≤ kappaSD
  /-- Nonnegativity $\kappa_k^{(r,d)} \ge 0$ of each RIS–D Rician factor. -/
  kappaRD_nonneg : ∀ k : Fin K, 0 ≤ kappaRD k
  /-- Unit-modulus normalization $|\bar{h}^{s,d}| = 1$ of the direct S–D LoS component. -/
  norm_losSD : ‖losSD‖ = 1
  /-- Unit-modulus normalization $|\bar{h}_{k,n}^{(s,r)}| = 1$ of each S–RIS LoS component. -/
  norm_losSR : ∀ (k : Fin K) (n : Fin (N k)), ‖losSR k n‖ = 1
  /-- Unit-modulus normalization $|\bar{h}_{k,n}^{(r,d)}| = 1$ of each RIS–D LoS component. -/
  norm_losRD : ∀ (k : Fin K) (n : Fin (N k)), ‖losRD k n‖ = 1

namespace MultiRISNetwork

variable {K : ℕ}

/-- Positivity of $\kappa^{(s,d)} + 1$ for any `MultiRISNetwork`. -/
theorem kappaSD_add_one_pos (net : MultiRISNetwork K) : 0 < net.kappaSD + 1 := by
  linarith [net.kappaSD_nonneg]

/-- Positivity of $\kappa_k^{(r,d)} + 1$ for each RIS `k` in a `MultiRISNetwork`. -/
theorem kappaRD_add_one_pos (net : MultiRISNetwork K) (k : Fin K) : 0 < net.kappaRD k + 1 := by
  linarith [net.kappaRD_nonneg k]

/-! ### Phase Shifts and Reflection Amplitudes -/

/-- Phase-shift configuration $\boldsymbol{\theta} = (\theta_{k,n})_{k,n}$ across all passive
reflecting elements of a `MultiRISNetwork`. -/
abbrev PhaseShift (net : MultiRISNetwork K) : Type :=
  ∀ k : Fin K, Fin (net.N k) → ℝ

/-- Feasibility predicate requiring every phase shift $\theta_{k,n}$ to lie in $[0, 2\pi]$. -/
def FeasiblePhaseShift (net : MultiRISNetwork K) (θ : net.PhaseShift) : Prop :=
  ∀ k n, θ k n ∈ Set.Icc 0 (2 * Real.pi)

/-- Unfolding characterization of `FeasiblePhaseShift` via explicit inequalities
$0 \le \theta_{k,n} \le 2\pi$. -/
@[simp, grind =]
theorem feasiblePhaseShift_iff (net : MultiRISNetwork K) (θ : net.PhaseShift) :
    net.FeasiblePhaseShift θ ↔ ∀ k n, 0 ≤ θ k n ∧ θ k n ≤ 2 * Real.pi :=
  Iff.rfl

/-- Reflection amplitude configuration $\boldsymbol{\alpha} = (\alpha_{k,n})_{k,n}$ across all
passive reflecting elements of a `MultiRISNetwork`. -/
abbrev AmplitudeCoeff (net : MultiRISNetwork K) : Type :=
  ∀ k : Fin K, Fin (net.N k) → ℝ

/-- Feasibility predicate requiring every reflection amplitude $\alpha_{k,n}$ to lie in
$(0, 1]$. -/
def FeasibleAmplitude (net : MultiRISNetwork K) (α : net.AmplitudeCoeff) : Prop :=
  ∀ k n, α k n ∈ Set.Ioc 0 1

/-- Unfolding characterization of `FeasibleAmplitude` via explicit inequalities
$0 < \alpha_{k,n} \le 1$. -/
@[simp, grind =]
theorem feasibleAmplitude_iff (net : MultiRISNetwork K) (α : net.AmplitudeCoeff) :
    net.FeasibleAmplitude α ↔ ∀ k n, 0 < α k n ∧ α k n ≤ 1 :=
  Iff.rfl

/-- Ideal lossless reflection amplitude configuration $\alpha_{k,n} = 1$ at every RIS
reflecting element. -/
def unitAmplitude (net : MultiRISNetwork K) : net.AmplitudeCoeff :=
  fun _ _ ↦ 1

/-- Evaluation of `unitAmplitude` at any reflecting element `(k, n)` equals `1`. -/
@[simp, grind =]
theorem unitAmplitude_apply (net : MultiRISNetwork K) (k : Fin K) (n : Fin (net.N k)) :
    net.unitAmplitude k n = 1 :=
  (rfl)

/-- The ideal unit reflection amplitude $\alpha_{k,n} = 1$ is feasible in $(0, 1]$. -/
theorem feasibleAmplitude_unitAmplitude (net : MultiRISNetwork K) :
    net.FeasibleAmplitude net.unitAmplitude := by
  intro k n
  exact ⟨zero_lt_one, le_rfl⟩

/-! ### Link Channels, Composite Channel, Received Signal, and LoS/NLoS Parameters -/

/-- Pure LoS S–RIS channel coefficient
$h_{k,n}^{(s,r)} = \sqrt{\beta_k^{(s,r)}} \bar{h}_{k,n}^{(s,r)}$. -/
def channelSR (net : MultiRISNetwork K) (k : Fin K) (n : Fin (net.N k)) : ℂ :=
  (Real.sqrt (net.betaSR k) : ℂ) * net.losSR k n

/-- Defining formula for `channelSR`. -/
theorem channelSR_def (net : MultiRISNetwork K) (k : Fin K) (n : Fin (net.N k)) :
    net.channelSR k n = (Real.sqrt (net.betaSR k) : ℂ) * net.losSR k n :=
  (rfl)

/-- Rician fading direct S–D channel
$h^{(s,d)} = \sqrt{\beta^{(s,d)}}(\sqrt{\frac{\kappa^{(s,d)}}{\kappa^{(s,d)} + 1}}\bar{h}^{s,d}
+ \sqrt{\frac{1}{\kappa^{(s,d)} + 1}}\widetilde{h}^{s,d})$ given the normalized NLoS
realization `hTildeSD`. -/
def channelSD (net : MultiRISNetwork K) (hTildeSD : ℂ) : ℂ :=
  (Real.sqrt net.betaSD : ℂ) *
    ((Real.sqrt (net.kappaSD / (net.kappaSD + 1)) : ℂ) * net.losSD +
      (Real.sqrt (1 / (net.kappaSD + 1)) : ℂ) * hTildeSD)

/-- Defining formula for `channelSD`. -/
@[simp, grind =]
theorem channelSD_def (net : MultiRISNetwork K) (hTildeSD : ℂ) :
    net.channelSD hTildeSD =
      (Real.sqrt net.betaSD : ℂ) *
        ((Real.sqrt (net.kappaSD / (net.kappaSD + 1)) : ℂ) * net.losSD +
          (Real.sqrt (1 / (net.kappaSD + 1)) : ℂ) * hTildeSD) :=
  (rfl)

/-- Rician fading RIS–D channel
$h_{k,n}^{(r,d)} = \sqrt{\beta_k^{(r,d)}}(\sqrt{\frac{\kappa_k^{(r,d)}}{\kappa_k^{(r,d)} + 1}}
\bar{h}_{k,n}^{(r,d)} + \sqrt{\frac{1}{\kappa_k^{(r,d)} + 1}}\widetilde{h}_{k,n}^{(r,d)})$ given
the normalized NLoS realization `hTildeRD`. -/
def channelRD (net : MultiRISNetwork K) (k : Fin K) (n : Fin (net.N k)) (hTildeRD : ℂ) : ℂ :=
  (Real.sqrt (net.betaRD k) : ℂ) *
    ((Real.sqrt (net.kappaRD k / (net.kappaRD k + 1)) : ℂ) * net.losRD k n +
      (Real.sqrt (1 / (net.kappaRD k + 1)) : ℂ) * hTildeRD)

/-- Defining formula for `channelRD`. -/
@[simp, grind =]
theorem channelRD_def (net : MultiRISNetwork K) (k : Fin K) (n : Fin (net.N k)) (hTildeRD : ℂ) :
    net.channelRD k n hTildeRD =
      (Real.sqrt (net.betaRD k) : ℂ) *
        ((Real.sqrt (net.kappaRD k / (net.kappaRD k + 1)) : ℂ) * net.losRD k n +
          (Real.sqrt (1 / (net.kappaRD k + 1)) : ℂ) * hTildeRD) :=
  (rfl)

/-- Equivalent composite S–D channel
$h_l = h^{(s,d)} + \sum_{k=1}^K \sum_{n=1}^{N_k} h_{k,n}^{(r,d)} \alpha_{k,n} e^{j\theta_{k,n}}
h_{k,n}^{(s,r)}$ with general reflection amplitudes $\alpha_{k,n}$. -/
def equivChannelWithAmp (net : MultiRISNetwork K) (α : net.AmplitudeCoeff) (θ : net.PhaseShift)
    (hTildeSD : ℂ) (hTildeRD : ∀ k : Fin K, Fin (net.N k) → ℂ) : ℂ :=
  net.channelSD hTildeSD +
    ∑ k : Fin K, ∑ n : Fin (net.N k),
      net.channelRD k n (hTildeRD k n) *
        ((α k n : ℂ) * Complex.exp (Complex.I * (θ k n : ℂ))) * net.channelSR k n

/-- Defining formula for `equivChannelWithAmp`. -/
theorem equivChannelWithAmp_def (net : MultiRISNetwork K) (α : net.AmplitudeCoeff)
    (θ : net.PhaseShift) (hTildeSD : ℂ) (hTildeRD : ∀ k : Fin K, Fin (net.N k) → ℂ) :
    net.equivChannelWithAmp α θ hTildeSD hTildeRD =
      net.channelSD hTildeSD +
        ∑ k : Fin K, ∑ n : Fin (net.N k),
          net.channelRD k n (hTildeRD k n) *
            ((α k n : ℂ) * Complex.exp (Complex.I * (θ k n : ℂ))) * net.channelSR k n :=
  (rfl)

/-- Equivalent composite S–D channel
$h_l = h^{(s,d)} + \sum_{k=1}^K \sum_{n=1}^{N_k} h_{k,n}^{(r,d)} e^{j\theta_{k,n}}
h_{k,n}^{(s,r)}$ under ideal unit reflection amplitudes $\alpha_{k,n} = 1$. -/
def equivChannel (net : MultiRISNetwork K) (θ : net.PhaseShift)
    (hTildeSD : ℂ) (hTildeRD : ∀ k : Fin K, Fin (net.N k) → ℂ) : ℂ :=
  net.channelSD hTildeSD +
    ∑ k : Fin K, ∑ n : Fin (net.N k),
      net.channelRD k n (hTildeRD k n) *
        Complex.exp (Complex.I * (θ k n : ℂ)) * net.channelSR k n

/-- Defining formula for `equivChannel`. -/
theorem equivChannel_def (net : MultiRISNetwork K) (θ : net.PhaseShift)
    (hTildeSD : ℂ) (hTildeRD : ∀ k : Fin K, Fin (net.N k) → ℂ) :
    net.equivChannel θ hTildeSD hTildeRD =
      net.channelSD hTildeSD +
        ∑ k : Fin K, ∑ n : Fin (net.N k),
          net.channelRD k n (hTildeRD k n) *
            Complex.exp (Complex.I * (θ k n : ℂ)) * net.channelSR k n :=
  (rfl)

/-- Specializing `equivChannelWithAmp` to `unitAmplitude` recovers `equivChannel`. -/
@[simp]
theorem equivChannelWithAmp_unitAmplitude (net : MultiRISNetwork K) (θ : net.PhaseShift)
    (hTildeSD : ℂ) (hTildeRD : ∀ k : Fin K, Fin (net.N k) → ℂ) :
    net.equivChannelWithAmp net.unitAmplitude θ hTildeSD hTildeRD =
      net.equivChannel θ hTildeSD hTildeRD := by
  simp [equivChannelWithAmp_def, equivChannel_def]

/-- Destination received signal $y_l = \sqrt{P} h_l x_l + z$ in the $l$-th HARQ round with
general RIS reflection amplitudes $\alpha_{k,n}$. -/
def receivedSignalWithAmp (net : MultiRISNetwork K) (P : ℝ) (α : net.AmplitudeCoeff)
    (θ : net.PhaseShift) (hTildeSD : ℂ) (hTildeRD : ∀ k : Fin K, Fin (net.N k) → ℂ)
    (x z : ℂ) : ℂ :=
  (Real.sqrt P : ℂ) * net.equivChannelWithAmp α θ hTildeSD hTildeRD * x + z

/-- Defining formula for `receivedSignalWithAmp`. -/
theorem receivedSignalWithAmp_def (net : MultiRISNetwork K) (P : ℝ) (α : net.AmplitudeCoeff)
    (θ : net.PhaseShift) (hTildeSD : ℂ) (hTildeRD : ∀ k : Fin K, Fin (net.N k) → ℂ)
    (x z : ℂ) :
    net.receivedSignalWithAmp P α θ hTildeSD hTildeRD x z =
      (Real.sqrt P : ℂ) * net.equivChannelWithAmp α θ hTildeSD hTildeRD * x + z :=
  (rfl)

/-- Destination received signal $y_l = \sqrt{P} h_l x_l + z$ under ideal unit reflection
amplitudes $\alpha_{k,n} = 1$. -/
def receivedSignal (net : MultiRISNetwork K) (P : ℝ) (θ : net.PhaseShift)
    (hTildeSD : ℂ) (hTildeRD : ∀ k : Fin K, Fin (net.N k) → ℂ) (x z : ℂ) : ℂ :=
  (Real.sqrt P : ℂ) * net.equivChannel θ hTildeSD hTildeRD * x + z

/-- Defining formula for `receivedSignal`. -/
theorem receivedSignal_def (net : MultiRISNetwork K) (P : ℝ) (θ : net.PhaseShift)
    (hTildeSD : ℂ) (hTildeRD : ∀ k : Fin K, Fin (net.N k) → ℂ) (x z : ℂ) :
    net.receivedSignal P θ hTildeSD hTildeRD x z =
      (Real.sqrt P : ℂ) * net.equivChannel θ hTildeSD hTildeRD * x + z :=
  (rfl)

/-- Specializing `receivedSignalWithAmp` to `unitAmplitude` yields `receivedSignal`. -/
@[simp]
theorem receivedSignalWithAmp_unitAmplitude (net : MultiRISNetwork K) (P : ℝ)
    (θ : net.PhaseShift) (hTildeSD : ℂ) (hTildeRD : ∀ k : Fin K, Fin (net.N k) → ℂ)
    (x z : ℂ) :
    net.receivedSignalWithAmp P net.unitAmplitude θ hTildeSD hTildeRD x z =
      net.receivedSignal P θ hTildeSD hTildeRD x z := by
  simp [receivedSignalWithAmp_def, receivedSignal_def]

/-- Deterministic LoS mean component of the composite channel $h_l$ under phase shift
$\boldsymbol{\theta}$. -/
def losMean (net : MultiRISNetwork K) (θ : net.PhaseShift) : ℂ :=
  (Real.sqrt (net.betaSD * net.kappaSD / (net.kappaSD + 1)) : ℂ) * net.losSD +
    ∑ k : Fin K, ∑ n : Fin (net.N k),
      (Real.sqrt (net.betaRD k * net.betaSR k * net.kappaRD k / (net.kappaRD k + 1)) : ℂ) *
        net.losRD k n * Complex.exp (Complex.I * (θ k n : ℂ)) * net.losSR k n

/-- Defining formula for `losMean`. -/
theorem losMean_def (net : MultiRISNetwork K) (θ : net.PhaseShift) :
    net.losMean θ =
      (Real.sqrt (net.betaSD * net.kappaSD / (net.kappaSD + 1)) : ℂ) * net.losSD +
        ∑ k : Fin K, ∑ n : Fin (net.N k),
          (Real.sqrt (net.betaRD k * net.betaSR k * net.kappaRD k / (net.kappaRD k + 1)) : ℂ) *
            net.losRD k n * Complex.exp (Complex.I * (θ k n : ℂ)) * net.losSR k n :=
  (rfl)

/-- Zero-mean random NLoS component of the composite channel $h_l$. -/
def nlosComponent (net : MultiRISNetwork K) (θ : net.PhaseShift)
    (hTildeSD : ℂ) (hTildeRD : ∀ k : Fin K, Fin (net.N k) → ℂ) : ℂ :=
  (Real.sqrt (net.betaSD / (net.kappaSD + 1)) : ℂ) * hTildeSD +
    ∑ k : Fin K, ∑ n : Fin (net.N k),
      (Real.sqrt (net.betaRD k * net.betaSR k / (net.kappaRD k + 1)) : ℂ) *
        hTildeRD k n * Complex.exp (Complex.I * (θ k n : ℂ)) * net.losSR k n

/-- Defining formula for `nlosComponent`. -/
theorem nlosComponent_def (net : MultiRISNetwork K) (θ : net.PhaseShift)
    (hTildeSD : ℂ) (hTildeRD : ∀ k : Fin K, Fin (net.N k) → ℂ) :
    net.nlosComponent θ hTildeSD hTildeRD =
      (Real.sqrt (net.betaSD / (net.kappaSD + 1)) : ℂ) * hTildeSD +
        ∑ k : Fin K, ∑ n : Fin (net.N k),
          (Real.sqrt (net.betaRD k * net.betaSR k / (net.kappaRD k + 1)) : ℂ) *
            hTildeRD k n * Complex.exp (Complex.I * (θ k n : ℂ)) * net.losSR k n :=
  (rfl)

/-- Power $\Psi_{gLoS}(\boldsymbol{\theta}) = \|\mathrm{losMean}(\boldsymbol{\theta})\|^2$
of the deterministic LoS component of the composite channel. -/
def psiGLoS (net : MultiRISNetwork K) (θ : net.PhaseShift) : ℝ :=
  ‖net.losMean θ‖ ^ 2

/-- Defining formula for `psiGLoS`. -/
@[simp, grind =]
theorem psiGLoS_def (net : MultiRISNetwork K) (θ : net.PhaseShift) :
    net.psiGLoS θ = ‖net.losMean θ‖ ^ 2 :=
  (rfl)

/-- Total NLoS variance $\Psi_{gNLoS} = \frac{\beta^{(s,d)}}{\kappa^{(s,d)} + 1} +
\sum_{k=1}^K \frac{N_k \beta_k^{(r,d)} \beta_k^{(s,r)}}{\kappa_k^{(r,d)} + 1}$ of the composite
channel. -/
def psiGNLoS (net : MultiRISNetwork K) : ℝ :=
  net.betaSD / (net.kappaSD + 1) +
    ∑ k : Fin K, (net.N k : ℝ) * net.betaRD k * net.betaSR k / (net.kappaRD k + 1)

/-- Defining formula for `psiGNLoS`. -/
theorem psiGNLoS_def (net : MultiRISNetwork K) :
    net.psiGNLoS =
      net.betaSD / (net.kappaSD + 1) +
        ∑ k : Fin K, (net.N k : ℝ) * net.betaRD k * net.betaSR k / (net.kappaRD k + 1) :=
  (rfl)

/-! ### Exact CDF and Outage Series Definitions -/

/-- The `i`-th series term
$\frac{(\Psi_{gLoS}(\boldsymbol{\theta}) / \Psi_{gNLoS})^i}{i!}
\frac{\gamma(1 + i, x / \Psi_{gNLoS})}{\Gamma(1 + i)}$ of the single-round channel-gain CDF. -/
def channelGainCDFTerm (net : MultiRISNetwork K) (θ : net.PhaseShift) (x : ℝ) (i : ℕ) : ℝ :=
  ((net.psiGLoS θ / net.psiGNLoS) ^ i / (i.factorial : ℝ)) *
    (TauCeti.lowerIncompleteGamma (1 + (i : ℝ)) (x / net.psiGNLoS) / Real.Gamma (1 + (i : ℝ)))

/-- Defining formula for `channelGainCDFTerm`. -/
theorem channelGainCDFTerm_def (net : MultiRISNetwork K) (θ : net.PhaseShift) (x : ℝ) (i : ℕ) :
    net.channelGainCDFTerm θ x i =
      ((net.psiGLoS θ / net.psiGNLoS) ^ i / (i.factorial : ℝ)) *
        (TauCeti.lowerIncompleteGamma (1 + (i : ℝ)) (x / net.psiGNLoS) /
          Real.Gamma (1 + (i : ℝ))) :=
  (rfl)

/-- Closed-form CDF series $F_{|h_l|^2}(x)$ for the single-round channel gain $|h_l|^2$. -/
def channelGainCDF (net : MultiRISNetwork K) (θ : net.PhaseShift) (x : ℝ) : ℝ :=
  Real.exp (-(net.psiGLoS θ / net.psiGNLoS)) * ∑' i : ℕ, net.channelGainCDFTerm θ x i

/-- Defining formula for `channelGainCDF`. -/
theorem channelGainCDF_def (net : MultiRISNetwork K) (θ : net.PhaseShift) (x : ℝ) :
    net.channelGainCDF θ x =
      Real.exp (-(net.psiGLoS θ / net.psiGNLoS)) * ∑' i : ℕ, net.channelGainCDFTerm θ x i :=
  (rfl)

/-- Noncentrality parameter $\xi = L \Psi_{gLoS}(\boldsymbol{\theta}) / \Psi_{gNLoS}$ for $L$
HARQ-CC rounds. -/
def xiParam (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ) : ℝ :=
  (L : ℝ) * net.psiGLoS θ / net.psiGNLoS

/-- Defining formula for `xiParam`. -/
@[simp, grind =]
theorem xiParam_def (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ) :
    net.xiParam θ L = (L : ℝ) * net.psiGLoS θ / net.psiGNLoS :=
  (rfl)

/-- The `i`-th series term $\frac{\xi^i}{i!} \frac{\gamma(L + i, x / \Psi_{gNLoS})}{\Gamma(L + i)}$
of the accumulated HARQ-CC channel-gain CDF. -/
def totalGainCDFTerm (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ) (x : ℝ) (i : ℕ) : ℝ :=
  ((net.xiParam θ L) ^ i / (i.factorial : ℝ)) *
    (TauCeti.lowerIncompleteGamma ((L : ℝ) + (i : ℝ)) (x / net.psiGNLoS) /
      Real.Gamma ((L : ℝ) + (i : ℝ)))

/-- Defining formula for `totalGainCDFTerm`. -/
theorem totalGainCDFTerm_def (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ) (x : ℝ)
    (i : ℕ) :
    net.totalGainCDFTerm θ L x i =
      ((net.xiParam θ L) ^ i / (i.factorial : ℝ)) *
        (TauCeti.lowerIncompleteGamma ((L : ℝ) + (i : ℝ)) (x / net.psiGNLoS) /
          Real.Gamma ((L : ℝ) + (i : ℝ))) :=
  (rfl)

/-- Closed-form CDF series $F_G(x)$ for the accumulated channel gain $G = \sum_{l=1}^L |h_l|^2$
across $L$ HARQ-CC rounds. -/
def totalGainCDF (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-net.xiParam θ L) * ∑' i : ℕ, net.totalGainCDFTerm θ L x i

/-- Defining formula for `totalGainCDF`. -/
theorem totalGainCDF_def (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ) (x : ℝ) :
    net.totalGainCDF θ L x =
      Real.exp (-net.xiParam θ L) * ∑' i : ℕ, net.totalGainCDFTerm θ L x i :=
  (rfl)

end MultiRISNetwork

/-! ### Standalone SNR, Outage Threshold, Mutual Information, and Path-Loss Definitions -/

/-- Average signal-to-noise ratio (SNR) $\rho = P / \sigma^2$. -/
def avgSNR (P sigmaSq : ℝ) : ℝ :=
  P / sigmaSq

/-- Defining formula for `avgSNR`. -/
@[simp, grind =]
theorem avgSNR_def (P sigmaSq : ℝ) : avgSNR P sigmaSq = P / sigmaSq :=
  (rfl)

/-- Channel-gain outage threshold $\psi = (2^R - 1) / \rho$ for target transmission rate `R` and
average SNR `rho`. -/
def outageThreshold (R rho : ℝ) : ℝ :=
  ((2 : ℝ) ^ R - 1) / rho

/-- Defining formula for `outageThreshold`. -/
@[simp, grind =]
theorem outageThreshold_def (R rho : ℝ) :
    outageThreshold R rho = ((2 : ℝ) ^ R - 1) / rho :=
  (rfl)

/-- Accumulated mutual information
$\mathcal{I}^{\mathrm{Type\text{-}I}} = \max_{l=1,\dots,L} \log_2(1 + \rho |h_l|^2)$ of Type-I
HARQ after $L \ge 1$ rounds. -/
def mutualInfoTypeI {L : ℕ} [NeZero L] (rho : ℝ) (h : Fin L → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun l : Fin L ↦ Real.logb 2 (1 + rho * ‖h l‖ ^ 2))

/-- Defining formula for `mutualInfoTypeI`. -/
@[simp, grind =]
theorem mutualInfoTypeI_def {L : ℕ} [NeZero L] (rho : ℝ) (h : Fin L → ℂ) :
    mutualInfoTypeI rho h =
      Finset.univ.sup' Finset.univ_nonempty
        (fun l : Fin L ↦ Real.logb 2 (1 + rho * ‖h l‖ ^ 2)) :=
  (rfl)

/-- Accumulated mutual information
$\mathcal{I}^{\mathrm{CC}} = \log_2(1 + \sum_{l=1}^L \rho |h_l|^2)$ of HARQ-CC after $L$ rounds. -/
def mutualInfoCC {L : ℕ} (rho : ℝ) (h : Fin L → ℂ) : ℝ :=
  Real.logb 2 (1 + ∑ l : Fin L, rho * ‖h l‖ ^ 2)

/-- Defining formula for `mutualInfoCC`. -/
@[simp, grind =]
theorem mutualInfoCC_def {L : ℕ} (rho : ℝ) (h : Fin L → ℂ) :
    mutualInfoCC rho h = Real.logb 2 (1 + ∑ l : Fin L, rho * ‖h l‖ ^ 2) :=
  (rfl)

/-- Distance-dependent path-loss model $\beta = (d / d_0)^{-\alpha}$. -/
def distPathLoss (d d0 alpha : ℝ) : ℝ :=
  (d / d0) ^ (-alpha)

/-- Defining formula for `distPathLoss`. -/
@[simp, grind =]
theorem distPathLoss_def (d d0 alpha : ℝ) :
    distPathLoss d d0 alpha = (d / d0) ^ (-alpha) :=
  (rfl)

namespace MultiRISNetwork

variable {K : ℕ}

/-- Closed-form Type-I HARQ outage probability
$P_{\mathrm{out}}^{\mathrm{Type\text{-}I}} = [F_{|h_l|^2}(\psi)]^L$. -/
def outageProbTypeI (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ) (R rho : ℝ) : ℝ :=
  (net.channelGainCDF θ (outageThreshold R rho)) ^ L

/-- Defining formula for `outageProbTypeI`. -/
@[simp, grind =]
theorem outageProbTypeI_def (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ) (R rho : ℝ) :
    net.outageProbTypeI θ L R rho = (net.channelGainCDF θ (outageThreshold R rho)) ^ L :=
  (rfl)

/-- Closed-form HARQ-CC outage probability
$P_{\mathrm{out}}^{\mathrm{CC}} = F_G(\psi)$. -/
def outageProbCC (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ) (R rho : ℝ) : ℝ :=
  net.totalGainCDF θ L (outageThreshold R rho)

/-- Defining formula for `outageProbCC`. -/
@[simp, grind =]
theorem outageProbCC_def (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ) (R rho : ℝ) :
    net.outageProbCC θ L R rho = net.totalGainCDF θ L (outageThreshold R rho) :=
  (rfl)

end MultiRISNetwork

end Papers.arxiv_2209_11501
