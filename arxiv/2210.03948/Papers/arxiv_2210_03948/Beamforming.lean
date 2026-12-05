module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavan Reddy M., SaiDhiraj Amuru, Kiran
   Kuchi, "Optimizing the Placement and Beamforming of RIS in Cellular Networks: A System-Level
   Modeling Perspective", arXiv:2210.03948 (v1), https://arxiv.org/abs/2210.03948. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2210_03948.SystemModel

import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-!
# RIS Beamforming Design, Achievable Data Rates, and Multi-Cell SINR Analysis

This module formalizes Section III-B (`\label{sec:Proposed}`) and Section IV (`\label{sec:Results}`)
of `arXiv:2210.03948v1`, covering predefined codebook beam selection, Remark 1 (`\label{eqn:l1}`),
Lemma 2 (`\label{lemma:lem2}`), Lemma 3 (`\label{lemma:lem3}`), and the multi-cell coupling-loss
and SINR analysis:

1. **Predefined Digital Beam Codebook Selection (Section III-B)**:
   - Given $B \ge 1$ predefined RIS phase-shift beams $\theta^{(0)}, \dots, \theta^{(B-1)}$, user
     $k$ selects a beam index maximizing the effective received channel gain
     (`bestBeamChannelGain`, `exists_bestBeam_achieving_max`,
     `bestBeamChannelGain_le_idealChannelGain`).

2. **Maximum Achievable Data Rate with Ideal Phase Shifters (Remark 1, `\label{eqn:l1}`)**:
   - The single-stream equivalent channel
     $h_k(\theta) = H_k + \sum_{n=1}^N F_k(n)\, e^{j\theta_n}\, G(n)$ (`scalarEquivChannel`) and
     its exact correspondence with the $(0, 0)$ entry of `equivChannel` when $U = M = 1$
     (`equivChannel_one_one_eq_scalarEquivChannel`).
   - The co-phasing optimal phase vector
     $\theta_{n,\mathrm{opt}} = \arg(H_k) - \arg(F_k(n)\, G(n))$ (`optimalPhaseShift`) and
     co-phased reflected path terms
     $r_n = F_k(n)\, e^{j\theta_{n,\mathrm{opt}}}\, G(n) = \|F_k(n)\| \|G(n)\| e^{j\arg(H_k)}$
     (`optimalReflectedTerm`).
   - Complete proof of Remark 1 (`\label{eqn:l1}`): for all phase vectors $\theta$,
     $\|h_k(\theta)\| \le \|H_k\| + \sum_{n=1}^N \|F_k(n)\| \|G(n)\|
     = \|h_k(\theta_{\mathrm{opt}})\|$
     (`norm_scalarEquivChannel_le_idealChannelAmplitude`,
     `norm_scalarEquivChannel_optimalPhaseShift`), and $\theta_{\mathrm{opt}}$ maximizes the
     achievable SNR (`achievableSNR`) and achievable data rate
     $\log_2\big(1 + P_t \frac{(\|H_k\| + \sum_n \|F_k(n)\| \|G(n)\|)^2}{\Xi_k}\big)$
     (`achievableDataRate_optimalPhaseShift`, `achievableDataRate_le_idealAchievableDataRate`).
   - Compiling counterexample `cophasing_angle_of_sum_suboptimal_counterexample` verifying that
     using the phase of the sum $\arg(F_k(n) + G(n))$ printed in `\label{eqn:ThetaOpt}` instead of
     the sum of the phases $\arg(F_k(n) G(n))$ is strictly suboptimal
     (`README.md#formalization-notes` Item 1).

3. **Asymptotic Achievable Data Rate with $D$-Level Discrete Phase Shifters
   (Lemma 2, `\label{lemma:lem2}`)**:
   - Hadamard factorization $\mathbf{\Theta}_{\mathrm{opt}}^D = \mathbf{\Theta}_{\mathrm{opt}}
     \odot \mathbf{\Theta}_e$ (`\label{eqn:thetaD}`) and reflected sum identity
     $\sum_{n=1}^N F_k(n) e^{j(\theta_{n,\mathrm{opt}} + \theta_n^e)} G(n) =
     \sum_{n=1}^N e^{j\theta_n^e} r_n$
     (`discreteReflectedSum_eq_sum_phaseError_mul_optimalReflectedTerm`).
   - Odd-symmetry sine integral $\int_{-\pi/D}^{\pi/D} \sin\theta\, d\theta = 0$
     (`integral_sin_quantizationInterval_eq_zero`) and uniform phase-quantization-error expectation
     $\frac{D}{2\pi} \int_{-\pi/D}^{\pi/D} \cos\theta\, d\theta = \mathrm{sinc}(\frac{\pi}{D})$
     (`uniformPhaseError_expectation_cos_eq_sinc`,
     `uniformPhaseError_expectation_phaseShiftFactor_eq_sinc`).
   - Strong Law of Large Numbers convergence (`ae_tendsto_discreteReflectedAvg_sinc_mul_mean`)
     showing that for pairwise independent identically distributed reflected paths with independent
     uniform phase quantization errors on $[-\frac{\pi}{D}, \frac{\pi}{D}]$,
     $\frac{1}{N} \sum_{n=0}^{N-1} e^{j\theta_n^e} r_n \to \mathrm{sinc}(\frac{\pi}{D})
     \mathbb{E}[r_0]$ almost surely as $N \to \infty$.
   - Proof of Equation (12) (`\label{eqn:l2proof}`): when $\mathbb{E}[r_i] = \bar{r} e^{j\arg(H_k)}$
     with $\bar{r} \ge 0$ and $D \ge 1$,
     $\|H_k + N \mathrm{sinc}(\frac{\pi}{D}) \mathbb{E}[r_i]\|^2 =
     (\|H_k\| + N \mathrm{sinc}(\frac{\pi}{D}) \|\mathbb{E}[r_i]\|)^2$
     (`norm_sq_direct_add_discreteExpectedReflected`), together with the resulting achievable data
     rate (`discreteAchievableDataRate`) and the compiling counterexample
     `discretePhase_unscaled_ne_sum_counterexample` for the omitted factor $N$ in Equation (10)
     (`README.md#formalization-notes` Item 2).

4. **Asymptotic Achievable Data Rate with Random Phase Shifters (Lemma 3, `\label{lemma:lem3}`)**:
   - Uniform random phase shifts on $[-\pi, \pi]$ correspond to $D = 1$, where
     $\mathrm{sinc}(\frac{\pi}{1}) = \mathrm{sinc}(\pi) = 0$ (`sinc_pi_div_one`) and
     $\frac{1}{2\pi} \int_{-\pi}^{\pi} e^{j\theta}\, d\theta = 0$
     (`randomPhase_expectation_phaseShiftFactor_eq_zero`).
   - Substituting $D = 1$ into `\label{eqn:l2proof}` yields
     $\|H_k + N \mathrm{sinc}(\frac{\pi}{1}) \mathbb{E}[r_i]\|^2 = \|H_k\|^2$
     (`randomPhase_channelGain_eq_noRis`) and shows that the asymptotic achievable data rate with
     random phase shifters equals the no-RIS data rate for every $N \in \mathbb{N}$
     (`discreteAchievableDataRate_one_eq_noRisDataRate`).

5. **Multi-Cell SINR, Coupling Loss, and Asymptotic Convergence in $D$ and $N$ (Section IV)**:
   - Linear and decibel coupling loss (`couplingLossLinear`, `couplingLossDb`), multi-cell SINR
     with inter-cell interference $\mathrm{IN}_k$ (`multicellSINR`), and spectral efficiency
     (`multicellSpectralEfficiency`).
   - Convergence of $\mathrm{sinc}(\frac{\pi}{D}) \to 1$ and of the discrete-phase achievable data
     rate to the ideal-phase achievable data rate as $D \to \infty$
     (`tendsto_sinc_pi_div_atTop`, `tendsto_discreteAchievableDataRate_atTop_ideal`) and strict
     monotonicity in $N$ for $D \ge 2$ (`strictMono_discreteAchievableDataRate_elements`).

## Main declarations

- `Papers.arxiv_2210_03948.scalarEquivChannel`
- `Papers.arxiv_2210_03948.equivChannel_one_one_eq_scalarEquivChannel`
- `Papers.arxiv_2210_03948.idealChannelAmplitude`
- `Papers.arxiv_2210_03948.optimalPhaseShift`
- `Papers.arxiv_2210_03948.optimalReflectedTerm`
- `Papers.arxiv_2210_03948.norm_scalarEquivChannel_le_idealChannelAmplitude`
- `Papers.arxiv_2210_03948.norm_scalarEquivChannel_optimalPhaseShift`
- `Papers.arxiv_2210_03948.achievableSNR`
- `Papers.arxiv_2210_03948.achievableDataRate`
- `Papers.arxiv_2210_03948.idealAchievableDataRate`
- `Papers.arxiv_2210_03948.achievableDataRate_optimalPhaseShift`
- `Papers.arxiv_2210_03948.achievableDataRate_le_idealAchievableDataRate`
- `Papers.arxiv_2210_03948.cophasing_angle_of_sum_suboptimal_counterexample`
- `Papers.arxiv_2210_03948.discreteReflectedSum_eq_sum_phaseError_mul_optimalReflectedTerm`
- `Papers.arxiv_2210_03948.integral_sin_quantizationInterval_eq_zero`
- `Papers.arxiv_2210_03948.uniformPhaseError_expectation_cos_eq_sinc`
- `Papers.arxiv_2210_03948.uniformPhaseError_expectation_phaseShiftFactor_eq_sinc`
- `Papers.arxiv_2210_03948.ae_tendsto_discreteReflectedAvg_sinc_mul_mean`
- `Papers.arxiv_2210_03948.norm_sq_direct_add_discreteExpectedReflected`
- `Papers.arxiv_2210_03948.discreteAchievableDataRate`
- `Papers.arxiv_2210_03948.discretePhase_unscaled_ne_sum_counterexample`
- `Papers.arxiv_2210_03948.sinc_pi_div_one`
- `Papers.arxiv_2210_03948.randomPhase_channelGain_eq_noRis`
- `Papers.arxiv_2210_03948.discreteAchievableDataRate_one_eq_noRisDataRate`
- `Papers.arxiv_2210_03948.couplingLossLinear`
- `Papers.arxiv_2210_03948.multicellSINR`
- `Papers.arxiv_2210_03948.tendsto_discreteAchievableDataRate_atTop_ideal`
- `Papers.arxiv_2210_03948.strictMono_discreteAchievableDataRate_elements`

## Source correspondence

- `main_let.tex`:
  - Section III-B (`\label{sec:Proposed}`, lines 312–322): `bestBeamChannelGain`,
    `exists_bestBeam_achieving_max`, `bestBeamChannelGain_le_idealChannelGain`.
  - Remark 1 (`\label{eqn:l1}`, `\label{eqn:ThetaOpt}`, lines 323–347): `scalarEquivChannel`,
    `optimalPhaseShift`, `optimalReflectedTerm`, `idealAchievableDataRate`,
    `achievableDataRate_optimalPhaseShift`, `achievableDataRate_le_idealAchievableDataRate`,
    `cophasing_angle_of_sum_suboptimal_counterexample`.
  - Lemma 2 (`\label{lemma:lem2}`, `\label{eqn:thetaD}`, `\label{eqn:l2proof}`, lines 348–378):
    `discreteReflectedSum_eq_sum_phaseError_mul_optimalReflectedTerm`,
    `integral_sin_quantizationInterval_eq_zero`, `uniformPhaseError_expectation_cos_eq_sinc`,
    `uniformPhaseError_expectation_phaseShiftFactor_eq_sinc`,
    `ae_tendsto_discreteReflectedAvg_sinc_mul_mean`,
    `norm_sq_direct_add_discreteExpectedReflected`, `discreteAchievableDataRate`,
    `discretePhase_unscaled_ne_sum_counterexample`.
  - Lemma 3 (`\label{lemma:lem3}`, lines 383–393): `sinc_pi_div_one`,
    `randomPhase_expectation_phaseShiftFactor_eq_zero`, `randomPhase_channelGain_eq_noRis`,
    `discreteAchievableDataRate_one_eq_noRisDataRate`.
  - Section IV (`\label{sec:Results}`, lines 455–479): `couplingLossLinear`, `couplingLossDb`,
    `multicellSINR`, `multicellSpectralEfficiency`,
    `tendsto_discreteAchievableDataRate_atTop_ideal`,
    `strictMono_discreteAchievableDataRate_elements`.
-/

@[expose] public section

namespace Papers.arxiv_2210_03948

open Complex Filter MeasureTheory ProbabilityTheory
open scoped Real Topology Matrix Function

/-! ### Section III-B: Single-Stream Cascaded Channel and Predefined Beam Codebook -/

/-- The single-stream equivalent channel
$h_k(\theta) = H_k + \sum_{n=1}^N F_k(n)\, e^{j\theta_n}\, G(n) \in \mathbb{C}$ between the base
station and user $k$ via an $N$-element RIS with phase-shift vector $\theta : \mathrm{Fin}\, N \to
\mathbb{R}$ (`\label{eqn:heq}`). -/
noncomputable def scalarEquivChannel {N : ℕ}
    (H_k : ℂ) (F_k G : Fin N → ℂ) (θ : Fin N → ℝ) : ℂ :=
  H_k + ∑ n : Fin N, F_k n * phaseShiftFactor (θ n) * G n

lemma scalarEquivChannel_def {N : ℕ}
    (H_k : ℂ) (F_k G : Fin N → ℂ) (θ : Fin N → ℝ) :
    scalarEquivChannel H_k F_k G θ =
      H_k + ∑ n : Fin N, F_k n * phaseShiftFactor (θ n) * G n := rfl

/-- When $U = M = 1$, the $(0, 0)$ entry of the matrix equivalent channel `equivChannel`
(`\label{eqn:heq}`) coincides with `scalarEquivChannel`. -/
theorem equivChannel_one_one_eq_scalarEquivChannel {N : ℕ}
    (H_herm : Matrix (Fin 1) (Fin 1) ℂ)
    (F_herm : Matrix (Fin 1) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin 1) ℂ)
    (θ : Fin N → ℝ) :
    equivChannel H_herm F_herm (phaseShiftMatrix θ) G 0 0 =
      scalarEquivChannel (H_herm 0 0) (fun n ↦ F_herm 0 n) (fun n ↦ G n 0) θ := by
  rw [equivChannel_phaseShiftMatrix_apply, scalarEquivChannel]

/-- The ideal coherent channel amplitude
$|H_k| + \sum_{n=1}^N |F_k(n)|\, |G(n)|$ achieved when every RIS element aligns its reflected
path in phase with the direct link $H_k$ (`\label{eqn:l1}`). -/
noncomputable def idealChannelAmplitude {N : ℕ}
    (H_k : ℂ) (F_k G : Fin N → ℂ) : ℝ :=
  ‖H_k‖ + ∑ n : Fin N, ‖F_k n‖ * ‖G n‖

lemma idealChannelAmplitude_def {N : ℕ}
    (H_k : ℂ) (F_k G : Fin N → ℂ) :
    idealChannelAmplitude H_k F_k G = ‖H_k‖ + ∑ n : Fin N, ‖F_k n‖ * ‖G n‖ := rfl

theorem idealChannelAmplitude_nonneg {N : ℕ}
    (H_k : ℂ) (F_k G : Fin N → ℂ) :
    0 ≤ idealChannelAmplitude H_k F_k G := by
  rw [idealChannelAmplitude]
  positivity

/-- For any RIS phase-shift configuration $\theta : \mathrm{Fin}\, N \to \mathbb{R}$, the magnitude
of the equivalent channel $\|h_k(\theta)\|$ is bounded above by the ideal coherent amplitude
$\|H_k\| + \sum_{n=1}^N \|F_k(n)\| \|G(n)\|$. -/
theorem norm_scalarEquivChannel_le_idealChannelAmplitude {N : ℕ}
    (H_k : ℂ) (F_k G : Fin N → ℂ) (θ : Fin N → ℝ) :
    ‖scalarEquivChannel H_k F_k G θ‖ ≤ idealChannelAmplitude H_k F_k G := by
  rw [scalarEquivChannel, idealChannelAmplitude]
  refine (norm_add_le H_k _).trans (add_le_add_right ?_ ‖H_k‖)
  refine (norm_sum_le Finset.univ _).trans ?_
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [norm_mul, norm_mul, norm_phaseShiftFactor, mul_one]

/-- Given a finite codebook of $B$ predefined RIS phase-shift beams
$\mathcal{C} : \mathrm{Fin}\, B \to (\mathrm{Fin}\, N \to \mathbb{R})$ (Section III-B, Fig. 2),
the maximum effective channel power $\max_{b \in \mathrm{Fin}\, B} \|h_k(\mathcal{C}_b)\|^2$
selected by user $k$. -/
noncomputable def bestBeamChannelGain {B N : ℕ} [NeZero B]
    (H_k : ℂ) (F_k G : Fin N → ℂ) (codebook : Fin B → (Fin N → ℝ)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun b ↦ ‖scalarEquivChannel H_k F_k G (codebook b)‖ ^ 2)

lemma bestBeamChannelGain_def {B N : ℕ} [NeZero B]
    (H_k : ℂ) (F_k G : Fin N → ℂ) (codebook : Fin B → (Fin N → ℝ)) :
    bestBeamChannelGain H_k F_k G codebook =
      Finset.univ.sup' Finset.univ_nonempty
        (fun b ↦ ‖scalarEquivChannel H_k F_k G (codebook b)‖ ^ 2) := rfl

/-- There exists a beam index $b^* \in \mathrm{Fin}\, B$ in the predefined RIS codebook that
attains `bestBeamChannelGain` and dominates every other beam in the codebook (Section III-B). -/
theorem exists_bestBeam_achieving_max {B N : ℕ} [NeZero B]
    (H_k : ℂ) (F_k G : Fin N → ℂ) (codebook : Fin B → (Fin N → ℝ)) :
    ∃ b_star : Fin B,
      ‖scalarEquivChannel H_k F_k G (codebook b_star)‖ ^ 2 =
        bestBeamChannelGain H_k F_k G codebook ∧
      ∀ b : Fin B,
        ‖scalarEquivChannel H_k F_k G (codebook b)‖ ^ 2 ≤
          ‖scalarEquivChannel H_k F_k G (codebook b_star)‖ ^ 2 := by
  obtain ⟨b_star, _, hb_eq⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun b : Fin B ↦ ‖scalarEquivChannel H_k F_k G (codebook b)‖ ^ 2)
  refine ⟨b_star, hb_eq.symm, fun b ↦ ?_⟩
  rw [← hb_eq]
  exact Finset.le_sup' (fun i : Fin B ↦ ‖scalarEquivChannel H_k F_k G (codebook i)‖ ^ 2)
    (Finset.mem_univ b)

/-- The effective channel power of the best beam in any predefined RIS codebook is bounded above
by the ideal coherent channel power $(\|H_k\| + \sum_{n=1}^N \|F_k(n)\| \|G(n)\|)^2$. -/
theorem bestBeamChannelGain_le_idealChannelGain {B N : ℕ} [NeZero B]
    (H_k : ℂ) (F_k G : Fin N → ℂ) (codebook : Fin B → (Fin N → ℝ)) :
    bestBeamChannelGain H_k F_k G codebook ≤ idealChannelAmplitude H_k F_k G ^ 2 := by
  rw [bestBeamChannelGain, Finset.sup'_le_iff]
  intro b _
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_scalarEquivChannel_le_idealChannelAmplitude H_k F_k G (codebook b)) 2

/-! ### Remark 1 (`\label{eqn:l1}`): Optimal Co-Phasing and Ideal Achievable Data Rate -/

/-- The optimal co-phasing angle
$\theta_{n,\mathrm{opt}} = \arg(H_k) - \arg(F_k(n)\, G(n))$ at RIS element $n$, which aligns the
phase of the $n$-th reflected path $F_k(n) e^{j\theta_n} G(n)$ with the phase $\arg(H_k)$ of the
direct BS-to-user link (`\label{eqn:ThetaOpt}`). -/
noncomputable def optimalPhaseShift {N : ℕ}
    (H_k : ℂ) (F_k G : Fin N → ℂ) (n : Fin N) : ℝ :=
  Complex.arg H_k - Complex.arg (F_k n * G n)

lemma optimalPhaseShift_def {N : ℕ}
    (H_k : ℂ) (F_k G : Fin N → ℂ) (n : Fin N) :
    optimalPhaseShift H_k F_k G n = Complex.arg H_k - Complex.arg (F_k n * G n) := rfl

/-- The optimal diagonal RIS phase-shift matrix
$\mathbf{\Theta}_{\mathrm{opt}} = \mathrm{diag}(e^{j\theta_{1,\mathrm{opt}}}, \dots,
e^{j\theta_{N,\mathrm{opt}}})$. -/
noncomputable def optimalPhaseShiftMatrix {N : ℕ}
    (H_k : ℂ) (F_k G : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  phaseShiftMatrix (optimalPhaseShift H_k F_k G)

lemma optimalPhaseShiftMatrix_def {N : ℕ}
    (H_k : ℂ) (F_k G : Fin N → ℂ) :
    optimalPhaseShiftMatrix H_k F_k G =
      phaseShiftMatrix (optimalPhaseShift H_k F_k G) := rfl

/-- The $n$-th co-phased reflected path term
$r_n = F_k(n)\, e^{j\theta_{n,\mathrm{opt}}}\, G(n)$ (`\label{lemma:lem2}`). -/
noncomputable def optimalReflectedTerm {N : ℕ}
    (H_k : ℂ) (F_k G : Fin N → ℂ) (n : Fin N) : ℂ :=
  F_k n * phaseShiftFactor (optimalPhaseShift H_k F_k G n) * G n

lemma optimalReflectedTerm_def {N : ℕ}
    (H_k : ℂ) (F_k G : Fin N → ℂ) (n : Fin N) :
    optimalReflectedTerm H_k F_k G n =
      F_k n * phaseShiftFactor (optimalPhaseShift H_k F_k G n) * G n := rfl

private lemma complex_eq_norm_mul_phaseShiftFactor_arg (z : ℂ) :
    z = (‖z‖ : ℂ) * phaseShiftFactor (Complex.arg z) := by
  rw [phaseShiftFactor_def, mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]

/-- Under optimal co-phasing $\theta_{n,\mathrm{opt}} = \arg(H_k) - \arg(F_k(n) G(n))$, each
reflected path term $r_n$ equals $\|F_k(n)\| \|G(n)\| e^{j\arg(H_k)}$, aligned in the direction
of $\angle H_k$ (Remark 1, line 342; Lemma 2, line 373). -/
theorem optimalReflectedTerm_eq_norm_mul_phaseShiftFactor {N : ℕ}
    (H_k : ℂ) (F_k G : Fin N → ℂ) (n : Fin N) :
    optimalReflectedTerm H_k F_k G n =
      ((‖F_k n‖ * ‖G n‖ : ℝ) : ℂ) * phaseShiftFactor (Complex.arg H_k) := by
  rw [optimalReflectedTerm, optimalPhaseShift]
  have h1 :
      F_k n * G n =
        (‖F_k n * G n‖ : ℂ) * phaseShiftFactor (Complex.arg (F_k n * G n)) :=
    complex_eq_norm_mul_phaseShiftFactor_arg (F_k n * G n)
  calc
    F_k n * phaseShiftFactor (Complex.arg H_k - Complex.arg (F_k n * G n)) * G n
      = (F_k n * G n) *
          phaseShiftFactor (Complex.arg H_k - Complex.arg (F_k n * G n)) := by ring
    _ = ((‖F_k n * G n‖ : ℂ) * phaseShiftFactor (Complex.arg (F_k n * G n))) *
          phaseShiftFactor (Complex.arg H_k - Complex.arg (F_k n * G n)) := by
        rw [← h1]
    _ = (‖F_k n * G n‖ : ℂ) *
          (phaseShiftFactor (Complex.arg (F_k n * G n)) *
            phaseShiftFactor (Complex.arg H_k - Complex.arg (F_k n * G n))) := by ring
    _ = ((‖F_k n‖ * ‖G n‖ : ℝ) : ℂ) * phaseShiftFactor (Complex.arg H_k) := by
        rw [← phaseShiftFactor_add, add_sub_cancel, norm_mul, Complex.ofReal_mul]

@[simp]
theorem norm_optimalReflectedTerm {N : ℕ}
    (H_k : ℂ) (F_k G : Fin N → ℂ) (n : Fin N) :
    ‖optimalReflectedTerm H_k F_k G n‖ = ‖F_k n‖ * ‖G n‖ := by
  rw [optimalReflectedTerm]
  simp

/-- Under optimal co-phasing, the equivalent channel equals
$(\|H_k\| + \sum_{n=1}^N \|F_k(n)\| \|G(n)\|) e^{j\arg(H_k)}$ (Remark 1, line 342). -/
theorem scalarEquivChannel_optimalPhaseShift {N : ℕ}
    (H_k : ℂ) (F_k G : Fin N → ℂ) :
    scalarEquivChannel H_k F_k G (optimalPhaseShift H_k F_k G) =
      (idealChannelAmplitude H_k F_k G : ℂ) * phaseShiftFactor (Complex.arg H_k) := by
  rw [scalarEquivChannel, idealChannelAmplitude]
  have hH : H_k = (‖H_k‖ : ℂ) * phaseShiftFactor (Complex.arg H_k) :=
    complex_eq_norm_mul_phaseShiftFactor_arg H_k
  have h_sum :
      ∑ n : Fin N, F_k n * phaseShiftFactor (optimalPhaseShift H_k F_k G n) * G n =
        (∑ n : Fin N, ((‖F_k n‖ * ‖G n‖ : ℝ) : ℂ)) * phaseShiftFactor (Complex.arg H_k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact optimalReflectedTerm_eq_norm_mul_phaseShiftFactor H_k F_k G n
  rw [h_sum, Complex.ofReal_add, Complex.ofReal_sum, add_mul, ← hH]

/-- Under optimal co-phasing, the equivalent channel magnitude achieves the ideal coherent upper
bound $\|H_k\| + \sum_{n=1}^N \|F_k(n)\| \|G(n)\|$. -/
@[simp]
theorem norm_scalarEquivChannel_optimalPhaseShift {N : ℕ}
    (H_k : ℂ) (F_k G : Fin N → ℂ) :
    ‖scalarEquivChannel H_k F_k G (optimalPhaseShift H_k F_k G)‖ =
      idealChannelAmplitude H_k F_k G := by
  rw [scalarEquivChannel_optimalPhaseShift, norm_mul, norm_phaseShiftFactor, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (idealChannelAmplitude_nonneg H_k F_k G)]

/-- Under optimal co-phasing, the equivalent channel power $\|h_k(\theta_{\mathrm{opt}})\|^2$
equals $(\|H_k\| + \sum_{n=1}^N \|F_k(n)\| \|G(n)\|)^2$ (Remark 1, line 343). -/
theorem norm_sq_scalarEquivChannel_optimalPhaseShift {N : ℕ}
    (H_k : ℂ) (F_k G : Fin N → ℂ) :
    ‖scalarEquivChannel H_k F_k G (optimalPhaseShift H_k F_k G)‖ ^ 2 =
      idealChannelAmplitude H_k F_k G ^ 2 := by
  rw [norm_scalarEquivChannel_optimalPhaseShift]

/-- The achievable signal-to-noise ratio
$\Gamma_k(\theta) = P_t \frac{\|h_k(\theta)\|^2}{\Xi_k}$ at user $k$ for transmit power $P_t$,
noise variance $\Xi_k$, and RIS phase-shift vector $\theta$. -/
noncomputable def achievableSNR {N : ℕ}
    (P_t Ξ_k : ℝ) (H_k : ℂ) (F_k G : Fin N → ℂ) (θ : Fin N → ℝ) : ℝ :=
  P_t * ‖scalarEquivChannel H_k F_k G θ‖ ^ 2 / Ξ_k

lemma achievableSNR_def {N : ℕ}
    (P_t Ξ_k : ℝ) (H_k : ℂ) (F_k G : Fin N → ℂ) (θ : Fin N → ℝ) :
    achievableSNR P_t Ξ_k H_k F_k G θ =
      P_t * ‖scalarEquivChannel H_k F_k G θ‖ ^ 2 / Ξ_k := rfl

/-- The maximum achievable SNR
$\Gamma_k^{\mathrm{Opt}} = P_t \frac{(\|H_k\| + \sum_{n=1}^N \|F_k(n)\| \|G(n)\|)^2}{\Xi_k}$ with
ideal phase shifters at the RIS (Remark 1, line 343). -/
noncomputable def idealAchievableSNR {N : ℕ}
    (P_t Ξ_k : ℝ) (H_k : ℂ) (F_k G : Fin N → ℂ) : ℝ :=
  P_t * idealChannelAmplitude H_k F_k G ^ 2 / Ξ_k

lemma idealAchievableSNR_def {N : ℕ}
    (P_t Ξ_k : ℝ) (H_k : ℂ) (F_k G : Fin N → ℂ) :
    idealAchievableSNR P_t Ξ_k H_k F_k G =
      P_t * idealChannelAmplitude H_k F_k G ^ 2 / Ξ_k := rfl

/-- The achievable downlink data rate (spectral efficiency in bits/s/Hz)
$R_k(\theta) = \log_2(1 + \Gamma_k(\theta))$ at user $k$. -/
noncomputable def achievableDataRate {N : ℕ}
    (P_t Ξ_k : ℝ) (H_k : ℂ) (F_k G : Fin N → ℂ) (θ : Fin N → ℝ) : ℝ :=
  Real.logb 2 (1 + achievableSNR P_t Ξ_k H_k F_k G θ)

lemma achievableDataRate_def {N : ℕ}
    (P_t Ξ_k : ℝ) (H_k : ℂ) (F_k G : Fin N → ℂ) (θ : Fin N → ℝ) :
    achievableDataRate P_t Ξ_k H_k F_k G θ =
      Real.logb 2 (1 + achievableSNR P_t Ξ_k H_k F_k G θ) := rfl

/-- The maximum achievable downlink data rate
$\log_2\big(1 + P_t \frac{(\|H_k\| + \sum_{n=1}^N \|F_k(n)\| \|G(n)\|)^2}{\Xi_k}\big)$ in the
presence of ideal phase shifters at the RIS (Remark 1, `\label{eqn:l1}`). -/
noncomputable def idealAchievableDataRate {N : ℕ}
    (P_t Ξ_k : ℝ) (H_k : ℂ) (F_k G : Fin N → ℂ) : ℝ :=
  Real.logb 2 (1 + idealAchievableSNR P_t Ξ_k H_k F_k G)

lemma idealAchievableDataRate_def {N : ℕ}
    (P_t Ξ_k : ℝ) (H_k : ℂ) (F_k G : Fin N → ℂ) :
    idealAchievableDataRate P_t Ξ_k H_k F_k G =
      Real.logb 2 (1 + idealAchievableSNR P_t Ξ_k H_k F_k G) := rfl

/-- **Remark 1 (`\label{eqn:l1}`) — Attainment of Maximum Data Rate**:
Evaluating the achievable data rate at the optimal co-phasing vector `optimalPhaseShift` yields
the ideal maximum data rate `\label{eqn:l1}`. -/
@[simp]
theorem achievableDataRate_optimalPhaseShift {N : ℕ}
    (P_t Ξ_k : ℝ) (H_k : ℂ) (F_k G : Fin N → ℂ) :
    achievableDataRate P_t Ξ_k H_k F_k G (optimalPhaseShift H_k F_k G) =
      idealAchievableDataRate P_t Ξ_k H_k F_k G := by
  simp [achievableDataRate, idealAchievableDataRate, achievableSNR, idealAchievableSNR]

/-- **Remark 1 (`\label{eqn:l1}`) — Global Optimality over All Phase-Shift Vectors**:
For any transmit power $P_t \ge 0$, noise power $\Xi_k > 0$, and phase-shift vector
$\theta : \mathrm{Fin}\, N \to \mathbb{R}$, the achievable data rate $R_k(\theta)$ is bounded
above by `idealAchievableDataRate`, and this maximum is attained at `optimalPhaseShift`. -/
theorem achievableDataRate_le_idealAchievableDataRate {N : ℕ}
    {P_t Ξ_k : ℝ} (hP : 0 ≤ P_t) (hΞ : 0 < Ξ_k)
    (H_k : ℂ) (F_k G : Fin N → ℂ) (θ : Fin N → ℝ) :
    achievableDataRate P_t Ξ_k H_k F_k G θ ≤
      idealAchievableDataRate P_t Ξ_k H_k F_k G := by
  rw [achievableDataRate, idealAchievableDataRate]
  have h_norm_sq :
      ‖scalarEquivChannel H_k F_k G θ‖ ^ 2 ≤ idealChannelAmplitude H_k F_k G ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (norm_scalarEquivChannel_le_idealChannelAmplitude H_k F_k G θ) 2
  have h_snr_le : achievableSNR P_t Ξ_k H_k F_k G θ ≤ idealAchievableSNR P_t Ξ_k H_k F_k G := by
    rw [achievableSNR, idealAchievableSNR]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h_norm_sq hP) hΞ.le
  have h_snr_nonneg : 0 ≤ achievableSNR P_t Ξ_k H_k F_k G θ := by
    rw [achievableSNR]
    positivity
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

/-- Counterexample for `README.md#formalization-notes` Item 1 (`\label{eqn:ThetaOpt}`,
`main_let.tex:336`):
For $N = 1$, $H_k = 1$, $F_k(0) = i$, and $G(0) = i$, the literal formula
$\theta^{\mathrm{sum}}_0 = \arg(H_k) - \arg(F_k(0) + G(0))$ printed in Equation (9) yields
effective channel power $\|h_k(\theta^{\mathrm{sum}})\|^2 = 2$, which is strictly smaller than the
maximum channel power $\|h_k(\theta_{\mathrm{opt}})\|^2 = 4$ achieved by the product co-phasing
formula $\theta_{\mathrm{opt},0} = \arg(H_k) - \arg(F_k(0) G(0))$. -/
theorem cophasing_angle_of_sum_suboptimal_counterexample :
    let H_k : ℂ := 1
    let F_k : Fin 1 → ℂ := fun _ ↦ Complex.I
    let G : Fin 1 → ℂ := fun _ ↦ Complex.I
    let θ_sum : Fin 1 → ℝ := fun n ↦ Complex.arg H_k - Complex.arg (F_k n + G n)
    ‖scalarEquivChannel H_k F_k G θ_sum‖ ^ 2 = 2 ∧
      ‖scalarEquivChannel H_k F_k G (optimalPhaseShift H_k F_k G)‖ ^ 2 = 4 ∧
      ‖scalarEquivChannel H_k F_k G θ_sum‖ ^ 2 <
        ‖scalarEquivChannel H_k F_k G (optimalPhaseShift H_k F_k G)‖ ^ 2 := by
  dsimp
  have h_arg_two_I : Complex.arg (Complex.I + Complex.I) = Real.pi / 2 := by
    have h2 : Complex.I + Complex.I = ((2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h2, Complex.arg_real_mul Complex.I (by norm_num : (0 : ℝ) < 2), Complex.arg_I]
  have h_factor :
      phaseShiftFactor (Complex.arg (1 : ℂ) - Complex.arg (Complex.I + Complex.I)) =
        -Complex.I := by
    rw [Complex.arg_one, h_arg_two_I, zero_sub, phaseShiftFactor_eq_cos_add_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    push_cast
    ring
  have h_sum_chan :
      scalarEquivChannel (1 : ℂ) (fun _ : Fin 1 ↦ Complex.I) (fun _ : Fin 1 ↦ Complex.I)
        (fun _ ↦ Complex.arg (1 : ℂ) - Complex.arg (Complex.I + Complex.I)) =
        1 + Complex.I := by
    rw [scalarEquivChannel, Fin.sum_univ_one, h_factor]
    calc
      (1 : ℂ) + Complex.I * (-Complex.I) * Complex.I
        = 1 + -(Complex.I * Complex.I) * Complex.I := by ring
      _ = 1 + Complex.I := by rw [Complex.I_mul_I]; ring
  have h_norm_sq_one_add_I : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num
  have h_opt :
      ‖scalarEquivChannel (1 : ℂ) (fun _ : Fin 1 ↦ Complex.I) (fun _ : Fin 1 ↦ Complex.I)
        (optimalPhaseShift (1 : ℂ) (fun _ : Fin 1 ↦ Complex.I)
          (fun _ : Fin 1 ↦ Complex.I))‖ ^ 2 = 4 := by
    rw [norm_sq_scalarEquivChannel_optimalPhaseShift, idealChannelAmplitude, Fin.sum_univ_one]
    simp
    norm_num
  rw [h_sum_chan, h_norm_sq_one_add_I, h_opt]
  exact ⟨rfl, rfl, by norm_num⟩

/-! ### Lemma 2 (`\label{lemma:lem2}`): Discrete Phase Shifters and Asymptotic Data Rate -/

/-- Hadamard factorization of the discrete phase-shift matrix (`\label{eqn:thetaD}`):
when the discrete phase vector is $\theta^D = \theta_{\mathrm{opt}} + \theta^e$, the RIS phase
matrix factors as $\mathbf{\Theta}(\theta^D) = \mathbf{\Theta}_{\mathrm{opt}} \odot
\mathbf{\Theta}(\theta^e)$. -/
theorem discretePhaseShiftMatrix_eq_hadamard {N : ℕ}
    (H_k : ℂ) (F_k G : Fin N → ℂ) (θ_e : Fin N → ℝ) :
    phaseShiftMatrix (optimalPhaseShift H_k F_k G + θ_e) =
      hadamardProd (optimalPhaseShiftMatrix H_k F_k G) (phaseShiftMatrix θ_e) := by
  rw [optimalPhaseShiftMatrix, phaseShiftMatrix_hadamardProd]

/-- Intermediate step (a) in the proof of Lemma 2 (`\label{lemma:lem2}`, lines 361–365):
under discrete phase quantization $\theta^D = \theta_{\mathrm{opt}} + \theta^e$, the RIS-reflected
channel sum equals $\sum_{n=1}^N e^{j\theta_n^e} r_n$, where $r_n = F_k(n)
e^{j\theta_{n,\mathrm{opt}}} G(n)$ is the $n$-th co-phased reflected path term. -/
theorem discreteReflectedSum_eq_sum_phaseError_mul_optimalReflectedTerm {N : ℕ}
    (H_k : ℂ) (F_k G : Fin N → ℂ) (θ_e : Fin N → ℝ) :
    (∑ n : Fin N,
        F_k n * phaseShiftFactor (optimalPhaseShift H_k F_k G n + θ_e n) * G n) =
      ∑ n : Fin N, phaseShiftFactor (θ_e n) * optimalReflectedTerm H_k F_k G n := by
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [phaseShiftFactor_add, optimalReflectedTerm]
  ring

/-- Consequently, the equivalent channel with discrete phase quantization error $\theta^e$
satisfies $h_k(\theta_{\mathrm{opt}} + \theta^e) = H_k + \sum_{n=1}^N e^{j\theta_n^e} r_n$. -/
theorem scalarEquivChannel_discrete_eq_add_sum_optimalReflectedTerm {N : ℕ}
    (H_k : ℂ) (F_k G : Fin N → ℂ) (θ_e : Fin N → ℝ) :
    scalarEquivChannel H_k F_k G (optimalPhaseShift H_k F_k G + θ_e) =
      H_k + ∑ n : Fin N, phaseShiftFactor (θ_e n) * optimalReflectedTerm H_k F_k G n := by
  rw [scalarEquivChannel]
  congr 1
  exact discreteReflectedSum_eq_sum_phaseError_mul_optimalReflectedTerm H_k F_k G θ_e

/-- Step (d) in the proof of Lemma 2 (`\label{lemma:lem2}`, lines 366, 370):
by odd symmetry of $\sin$ on the symmetric quantization interval $[-\frac{\pi}{D}, \frac{\pi}{D}]$,
$\int_{-\pi/D}^{\pi/D} \sin(\theta)\, d\theta = 0$. -/
theorem integral_sin_quantizationInterval_eq_zero (D : ℝ) :
    (∫ θ in -(Real.pi / D)..(Real.pi / D), Real.sin θ) = 0 := by
  rw [integral_sin, Real.cos_neg, sub_self]

/-- Step (e) in the proof of Lemma 2 (`\label{lemma:lem2}`, lines 366–372):
for a phase quantization error $\theta^e$ uniformly distributed on
$[-\frac{\pi}{D}, \frac{\pi}{D}]$ with density $\frac{D}{2\pi}$ ($D \ne 0$),
$\mathbb{E}[\cos(\theta^e)] = \frac{D}{2\pi} \int_{-\pi/D}^{\pi/D} \cos(\theta)\, d\theta =
\mathrm{sinc}(\frac{\pi}{D})$. -/
theorem uniformPhaseError_expectation_cos_eq_sinc {D : ℝ} (hD : D ≠ 0) :
    (D / (2 * Real.pi)) * (∫ θ in -(Real.pi / D)..(Real.pi / D), Real.cos θ) =
      Real.sinc (Real.pi / D) := by
  have h_arg_ne : Real.pi / D ≠ 0 := div_ne_zero Real.pi_pos.ne' hD
  rw [integral_cos, Real.sin_neg, sub_neg_eq_add, Real.sinc_of_ne_zero h_arg_ne]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hD, hpi_ne]
  ring

/-- Complex expectation of the unit-modulus quantization error factor $e^{j\theta^e}$ under the
uniform distribution on $[-\frac{\pi}{D}, \frac{\pi}{D}]$ (steps (d)–(e) of Lemma 2,
lines 366–372):
$\frac{D}{2\pi} \int_{-\pi/D}^{\pi/D} e^{j\theta}\, d\theta = \mathrm{sinc}(\frac{\pi}{D})$. -/
theorem uniformPhaseError_expectation_phaseShiftFactor_eq_sinc {D : ℝ} (hD : D ≠ 0) :
    ((D / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ θ in -(Real.pi / D)..(Real.pi / D), phaseShiftFactor θ) =
      (Real.sinc (Real.pi / D) : ℂ) := by
  have h_eq : (fun θ : ℝ ↦ phaseShiftFactor θ) =
      fun θ : ℝ ↦ ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by
    ext θ
    exact phaseShiftFactor_eq_cos_add_sin θ
  rw [h_eq]
  have h_cos_int : IntervalIntegrable (fun θ : ℝ ↦ (Real.cos θ : ℂ)) volume
      (-(Real.pi / D)) (Real.pi / D) :=
    (Complex.continuous_ofReal.comp Real.continuous_cos).intervalIntegrable _ _
  have h_sin_int : IntervalIntegrable (fun θ : ℝ ↦ (Real.sin θ : ℂ) * Complex.I) volume
      (-(Real.pi / D)) (Real.pi / D) :=
    ((Complex.continuous_ofReal.comp Real.continuous_sin).mul
      continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h_cos_int h_sin_int,
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    integral_sin_quantizationInterval_eq_zero, Complex.ofReal_zero, zero_mul, add_zero,
    ← Complex.ofReal_mul, uniformPhaseError_expectation_cos_eq_sinc hD]

/-- Steps (b) and (c) in the proof of Lemma 2 (`\label{lemma:lem2}`, lines 365–370):
by the Strong Law of Large Numbers (`ProbabilityTheory.strong_law_ae`), for any pairwise
independent identically distributed sequence of RIS element reflected terms
$Z_n(\omega) = e^{j\theta_n^e(\omega)} r_n(\omega)$ where $\theta_0^e$ and $r_0$ are independent
with $\mathbb{E}[e^{j\theta_0^e}] = \mathrm{sinc}(\frac{\pi}{D})$ and $\mathbb{E}[r_0] = \mu_r$,
the empirical average $\frac{1}{N} \sum_{n=0}^{N-1} e^{j\theta_n^e(\omega)} r_n(\omega)$
converges almost surely as $N \to \infty$ to $\mathrm{sinc}(\frac{\pi}{D})\, \mu_r$. -/
theorem ae_tendsto_discreteReflectedAvg_sinc_mul_mean
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (θ_e : ℕ → Ω → ℝ) (r : ℕ → Ω → ℂ) (D : ℝ)
    (hint : Integrable (fun ω ↦ phaseShiftFactor (θ_e 0 ω) * r 0 ω) μ)
    (hindep_seq : Pairwise ((· ⟂ᵢ[μ] ·) on (fun n ω ↦ phaseShiftFactor (θ_e n ω) * r n ω)))
    (hident : ∀ n, IdentDistrib (fun ω ↦ phaseShiftFactor (θ_e n ω) * r n ω)
      (fun ω ↦ phaseShiftFactor (θ_e 0 ω) * r 0 ω) μ μ)
    (hindep_factor : IndepFun (fun ω ↦ phaseShiftFactor (θ_e 0 ω)) (r 0) μ)
    (h_meas_phase : AEStronglyMeasurable (fun ω ↦ phaseShiftFactor (θ_e 0 ω)) μ)
    (h_meas_r : AEStronglyMeasurable (r 0) μ)
    (h_exp_phase : (∫ ω, phaseShiftFactor (θ_e 0 ω) ∂μ) = (Real.sinc (Real.pi / D) : ℂ)) :
    ∀ᵐ ω ∂μ,
      Tendsto
        (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, phaseShiftFactor (θ_e n ω) * r n ω)
        atTop (𝓝 ((Real.sinc (Real.pi / D) : ℂ) * ∫ ω, r 0 ω ∂μ)) := by
  have h_mean :
      (∫ ω, phaseShiftFactor (θ_e 0 ω) * r 0 ω ∂μ) =
        (Real.sinc (Real.pi / D) : ℂ) * ∫ ω, r 0 ω ∂μ := by
    rw [IndepFun.integral_fun_mul_eq_mul_integral hindep_factor h_meas_phase h_meas_r,
      h_exp_phase]
  rw [← h_mean]
  exact ProbabilityTheory.strong_law_ae
    (fun n ω ↦ phaseShiftFactor (θ_e n ω) * r n ω) hint hindep_seq hident

/-- For every discrete level count $D \ge 1$, $\frac{\pi}{D} \in (0, \pi]$ and hence
$\mathrm{sinc}(\frac{\pi}{D}) \ge 0$. -/
theorem sinc_pi_div_nonneg {D : ℕ} (hD : 1 ≤ D) :
    0 ≤ Real.sinc (Real.pi / (D : ℝ)) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.one_pos.trans_le hD)
  have hD_ge_one : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
  have h_arg_pos : 0 < Real.pi / (D : ℝ) := div_pos Real.pi_pos hD_pos
  have h_arg_le : Real.pi / (D : ℝ) ≤ Real.pi := div_le_self Real.pi_pos.le hD_ge_one
  rw [Real.sinc_of_ne_zero h_arg_pos.ne']
  exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h_arg_pos.le h_arg_le) h_arg_pos.le

/-- For every discrete level count $D \ge 2$, $\frac{\pi}{D} \in (0, \pi)$ and hence
$\mathrm{sinc}(\frac{\pi}{D}) > 0$. -/
theorem sinc_pi_div_pos {D : ℕ} (hD : 2 ≤ D) :
    0 < Real.sinc (Real.pi / (D : ℝ)) := by
  have hD_gt_one : (1 : ℝ) < (D : ℝ) := by exact_mod_cast ( by omega : 1 < D )
  have hD_pos : (0 : ℝ) < (D : ℝ) := zero_lt_one.trans hD_gt_one
  have h_arg_pos : 0 < Real.pi / (D : ℝ) := div_pos Real.pi_pos hD_pos
  have h_arg_lt : Real.pi / (D : ℝ) < Real.pi := div_lt_self Real.pi_pos hD_gt_one
  refine Real.sinc_pos ?_
  rw [abs_of_pos h_arg_pos]
  exact h_arg_lt

/-- Equation (12) in the proof of Lemma 2 (`\label{eqn:l2proof}`, lines 373–376):
because $\mathbb{E}[r_i] = \bar{r}\, e^{j\arg(H_k)}$ (with $\bar{r} = \|\mathbb{E}[r_i]\| \ge 0$)
has phase in the direction of $\angle H_k$ and $\mathrm{sinc}(\frac{\pi}{D}) \ge 0$ for $D \ge 1$,
the squared norm of $H_k + N \mathrm{sinc}(\frac{\pi}{D}) \mathbb{E}[r_i]$ simplifies to
$(\|H_k\| + N \mathrm{sinc}(\frac{\pi}{D}) \|\mathbb{E}[r_i]\|)^2$. -/
theorem norm_sq_direct_add_discreteExpectedReflected
    (H_k : ℂ) {N D : ℕ} (hD : 1 ≤ D) {r_mean_amp : ℝ} (hr : 0 ≤ r_mean_amp) :
    let E_r : ℂ := (r_mean_amp : ℂ) * phaseShiftFactor (Complex.arg H_k)
    ‖H_k + (N : ℂ) * (Real.sinc (Real.pi / (D : ℝ)) : ℂ) * E_r‖ ^ 2 =
      (‖H_k‖ + (N : ℝ) * Real.sinc (Real.pi / (D : ℝ)) * r_mean_amp) ^ 2 := by
  dsimp
  have hH : H_k = (‖H_k‖ : ℂ) * phaseShiftFactor (Complex.arg H_k) :=
    complex_eq_norm_mul_phaseShiftFactor_arg H_k
  have h_factor :
      H_k + (N : ℂ) * (Real.sinc (Real.pi / (D : ℝ)) : ℂ) *
          ((r_mean_amp : ℂ) * phaseShiftFactor (Complex.arg H_k)) =
        (((‖H_k‖ + (N : ℝ) * Real.sinc (Real.pi / (D : ℝ)) * r_mean_amp : ℝ) : ℂ)) *
          phaseShiftFactor (Complex.arg H_k) := by
    calc
      H_k + (N : ℂ) * (Real.sinc (Real.pi / (D : ℝ)) : ℂ) *
          ((r_mean_amp : ℂ) * phaseShiftFactor (Complex.arg H_k))
        = (‖H_k‖ : ℂ) * phaseShiftFactor (Complex.arg H_k) +
            (N : ℂ) * (Real.sinc (Real.pi / (D : ℝ)) : ℂ) *
              ((r_mean_amp : ℂ) * phaseShiftFactor (Complex.arg H_k)) := by
          congr 1
      _ = (((‖H_k‖ + (N : ℝ) * Real.sinc (Real.pi / (D : ℝ)) * r_mean_amp : ℝ) : ℂ)) *
            phaseShiftFactor (Complex.arg H_k) := by
          push_cast
          ring
  rw [h_factor, norm_mul, norm_phaseShiftFactor, mul_one, Complex.norm_real]
  have h_sinc : 0 ≤ Real.sinc (Real.pi / (D : ℝ)) := sinc_pi_div_nonneg hD
  have h_nonneg : 0 ≤ ‖H_k‖ + (N : ℝ) * Real.sinc (Real.pi / (D : ℝ)) * r_mean_amp := by
    positivity
  rw [Real.norm_of_nonneg h_nonneg]

/-- The asymptotic achievable data rate at user $k$ with $N$ RIS elements and $D$-level discrete
phase shifters derived from Equation (12) (`\label{eqn:l2proof}`, `\label{lemma:lem2}`):
$\log_2\big(1 + P_t \frac{(\|H_k\| + N\, \mathbb{E}[|r_i|]\, \mathrm{sinc}(\frac{\pi}{D}))^2}
{\Xi_k}\big)$. -/
noncomputable def discreteAchievableDataRate
    (P_t Ξ_k : ℝ) (H_k : ℂ) (N D : ℕ) (r_mean_amp : ℝ) : ℝ :=
  Real.logb 2
    (1 + P_t * (‖H_k‖ + (N : ℝ) * r_mean_amp * Real.sinc (Real.pi / (D : ℝ))) ^ 2 / Ξ_k)

lemma discreteAchievableDataRate_def
    (P_t Ξ_k : ℝ) (H_k : ℂ) (N D : ℕ) (r_mean_amp : ℝ) :
    discreteAchievableDataRate P_t Ξ_k H_k N D r_mean_amp =
      Real.logb 2
        (1 + P_t * (‖H_k‖ + (N : ℝ) * r_mean_amp * Real.sinc (Real.pi / (D : ℝ))) ^ 2 / Ξ_k) := rfl

/-- The unscaled ($N = 1$) rate expression printed in display (10) of Lemma 2
(`main_let.tex:350`). -/
noncomputable def discreteAchievableDataRateUnscaled
    (P_t Ξ_k : ℝ) (H_k : ℂ) (D : ℕ) (r_mean_amp : ℝ) : ℝ :=
  discreteAchievableDataRate P_t Ξ_k H_k 1 D r_mean_amp

lemma discreteAchievableDataRateUnscaled_def
    (P_t Ξ_k : ℝ) (H_k : ℂ) (D : ℕ) (r_mean_amp : ℝ) :
    discreteAchievableDataRateUnscaled P_t Ξ_k H_k D r_mean_amp =
      discreteAchievableDataRate P_t Ξ_k H_k 1 D r_mean_amp := rfl

/-- **Lemma 2 (`\label{lemma:lem2}`, `\label{eqn:l2proof}`)**:
For $D \ge 1$ and $\mathbb{E}[r_i] = \bar{r}\, e^{j\arg(H_k)}$ with $\bar{r} \ge 0$, the data
rate computed from the expected discrete-phase equivalent channel
$H_k + N \mathrm{sinc}(\frac{\pi}{D}) \mathbb{E}[r_i]$ in `\label{eqn:l2proof}` equals
`discreteAchievableDataRate`. -/
theorem discreteAchievableDataRate_eq_from_expectedChannel
    (P_t Ξ_k : ℝ) (H_k : ℂ) {N D : ℕ} (hD : 1 ≤ D) {r_mean_amp : ℝ} (hr : 0 ≤ r_mean_amp) :
    let E_r : ℂ := (r_mean_amp : ℂ) * phaseShiftFactor (Complex.arg H_k)
    Real.logb 2
        (1 + P_t * ‖H_k + (N : ℂ) * (Real.sinc (Real.pi / (D : ℝ)) : ℂ) * E_r‖ ^ 2 / Ξ_k) =
      discreteAchievableDataRate P_t Ξ_k H_k N D r_mean_amp := by
  dsimp
  rw [norm_sq_direct_add_discreteExpectedReflected H_k hD hr, discreteAchievableDataRate]
  ring_nf

/-- Counterexample for `README.md#formalization-notes` Item 2 (`\label{lemma:lem2}`,
`main_let.tex:350` vs
`\label{eqn:l2proof}`, `main_let.tex:375`):
For $N = 2$ RIS elements, $D = 2$ discrete phase levels, $P_t = 1$, $\Xi_k = 1$, $H_k = 1$, and
unit reflected path amplitude $\bar{r} = 1$, the $N$-element expected channel power derived in
Equation (12) (`\label{eqn:l2proof}`) is $(1 + \frac{4}{\pi})^2$, whereas the unscaled formula in
Equation (10) (which omits the factor $N$) gives $(1 + \frac{2}{\pi})^2 \ne (1 + \frac{4}{\pi})^2$,
so the two rate formulas are strictly unequal. -/
theorem discretePhase_unscaled_ne_sum_counterexample :
    discreteAchievableDataRate 1 1 (1 : ℂ) 2 2 1 ≠
      discreteAchievableDataRateUnscaled 1 1 (1 : ℂ) 2 1 := by
  rw [discreteAchievableDataRateUnscaled, discreteAchievableDataRate, discreteAchievableDataRate]
  have h_sinc2 : Real.sinc (Real.pi / (2 : ℝ)) > 0 := by
    exact sinc_pi_div_pos (by decide : 2 ≤ 2)
  intro h_eq
  have h_pos1 : 0 < 1 + 1 * (‖(1 : ℂ)‖ + (2 : ℝ) * 1 * Real.sinc (Real.pi / (2 : ℝ))) ^ 2 / 1 := by
    positivity
  have h_pos2 :
      0 < 1 + 1 * (‖(1 : ℂ)‖ + ((1 : ℕ) : ℝ) * 1 * Real.sinc (Real.pi / (2 : ℝ))) ^ 2 / 1 := by
    positivity
  have h_arg_eq :
      1 + 1 * (‖(1 : ℂ)‖ + (2 : ℝ) * 1 * Real.sinc (Real.pi / (2 : ℝ))) ^ 2 / 1 =
        1 + 1 * (‖(1 : ℂ)‖ + ((1 : ℕ) : ℝ) * 1 * Real.sinc (Real.pi / (2 : ℝ))) ^ 2 / 1 :=
    (Real.logb_injOn_pos (by norm_num : (1 : ℝ) < 2)) h_pos1 h_pos2 h_eq
  simp only [norm_one, Nat.cast_one, one_mul, mul_one, div_one, add_right_inj] at h_arg_eq
  have h_lt :
      (1 + Real.sinc (Real.pi / 2)) ^ 2 < (1 + 2 * Real.sinc (Real.pi / 2)) ^ 2 := by
    nlinarith
  exact (ne_of_gt h_lt) h_arg_eq

/-! ### Lemma 3 (`\label{lemma:lem3}`): Random Phase Shifters and No-RIS Equivalence -/

/-- The achievable data rate without any RIS:
$R_k^{\mathrm{No\,RIS}} = \log_2\big(1 + P_t \frac{\|H_k\|^2}{\Xi_k}\big)$. -/
noncomputable def noRisAchievableDataRate (P_t Ξ_k : ℝ) (H_k : ℂ) : ℝ :=
  Real.logb 2 (1 + P_t * ‖H_k‖ ^ 2 / Ξ_k)

lemma noRisAchievableDataRate_def (P_t Ξ_k : ℝ) (H_k : ℂ) :
    noRisAchievableDataRate P_t Ξ_k H_k = Real.logb 2 (1 + P_t * ‖H_k‖ ^ 2 / Ξ_k) := rfl

/-- At $D = 1$ (corresponding to a uniform random phase distribution on $[-\pi, \pi]$, Lemma 3,
line 388), $\mathrm{sinc}(\frac{\pi}{1}) = \mathrm{sinc}(\pi) = 0$. -/
theorem sinc_pi_div_one : Real.sinc (Real.pi / (1 : ℝ)) = 0 := by
  rw [div_one, Real.sinc_of_ne_zero Real.pi_pos.ne', Real.sin_pi, zero_div]

@[simp]
theorem sinc_pi : Real.sinc Real.pi = 0 := by
  simpa using sinc_pi_div_one

/-- For a uniform random phase shift $\theta \in [-\pi, \pi]$ ($D = 1$), the expected complex
phase factor vanishes:
$\frac{1}{2\pi} \int_{-\pi}^{\pi} e^{j\theta}\, d\theta = 0$ (Lemma 3, line 388). -/
theorem randomPhase_expectation_phaseShiftFactor_eq_zero :
    (((1 : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * (∫ θ in -Real.pi..Real.pi, phaseShiftFactor θ) = 0 := by
  have h := uniformPhaseError_expectation_phaseShiftFactor_eq_sinc one_ne_zero
  simpa [sinc_pi] using h

/-- **Lemma 3 (`\label{lemma:lem3}`, Equation (13), line 390)**:
Substituting $D = 1$ (uniform random phase shifters on $[-\pi, \pi]$) into Equation (12)
(`\label{eqn:l2proof}`) yields
$\|H_k + N \mathrm{sinc}(\frac{\pi}{1}) \mathbb{E}[r_i]\|^2 = \|H_k\|^2$ for every number of RIS
elements $N$. -/
theorem randomPhase_channelGain_eq_noRis (H_k E_r : ℂ) (N : ℕ) :
    ‖H_k + (N : ℂ) * (Real.sinc (Real.pi / ((1 : ℕ) : ℝ)) : ℂ) * E_r‖ ^ 2 = ‖H_k‖ ^ 2 := by
  simp

/-- **Lemma 3 (`\label{lemma:lem3}`)**:
With random phase shifters at the RIS ($D = 1$), the asymptotic achievable data rate equals the
no-RIS achievable data rate for every number of RIS antenna elements $N \in \mathbb{N}$
(lines 384–392 and 477). -/
@[simp]
theorem discreteAchievableDataRate_one_eq_noRisDataRate
    (P_t Ξ_k : ℝ) (H_k : ℂ) (N : ℕ) (r_mean_amp : ℝ) :
    discreteAchievableDataRate P_t Ξ_k H_k N 1 r_mean_amp =
      noRisAchievableDataRate P_t Ξ_k H_k := by
  simp [discreteAchievableDataRate, noRisAchievableDataRate]

/-- Consequently, with random phase shifters ($D = 1$), increasing the number of RIS elements from
$N_1$ to $N_2$ leaves the asymptotic achievable data rate unchanged (Section IV, line 477; Fig. 5b
`LL2.eps.png`). -/
theorem discreteAchievableDataRate_one_independent_of_N
    (P_t Ξ_k : ℝ) (H_k : ℂ) (N₁ N₂ : ℕ) (r_mean_amp : ℝ) :
    discreteAchievableDataRate P_t Ξ_k H_k N₁ 1 r_mean_amp =
      discreteAchievableDataRate P_t Ξ_k H_k N₂ 1 r_mean_amp := by
  simp

/-! ### Section IV: Coupling Loss, Multi-Cell SINR, and Asymptotic Convergence in $D$ and $N$ -/

/-- Coupling loss in decibels (`main_let.tex:455`): the difference
$P_{t,\mathrm{dBm}} - P_{\mathrm{rx},\mathrm{dBm}}$ between transmitted power and received power
at user $k$. -/
def couplingLossDb (txPowerDbm rxPowerDbm : ℝ) : ℝ :=
  txPowerDbm - rxPowerDbm

lemma couplingLossDb_def (txPowerDbm rxPowerDbm : ℝ) :
    couplingLossDb txPowerDbm rxPowerDbm = txPowerDbm - rxPowerDbm := rfl

/-- Linear coupling loss $\frac{P_t}{P_{\mathrm{rx}}} = \frac{1}{\|h_k(\theta)\|^2}$ at user $k$. -/
noncomputable def couplingLossLinear {N : ℕ}
    (H_k : ℂ) (F_k G : Fin N → ℂ) (θ : Fin N → ℝ) : ℝ :=
  (‖scalarEquivChannel H_k F_k G θ‖ ^ 2)⁻¹

lemma couplingLossLinear_def {N : ℕ}
    (H_k : ℂ) (F_k G : Fin N → ℂ) (θ : Fin N → ℝ) :
    couplingLossLinear H_k F_k G θ = (‖scalarEquivChannel H_k F_k G θ‖ ^ 2)⁻¹ := rfl

/-- Optimal RIS co-phasing minimizes the linear coupling loss over all RIS phase-shift
configurations $\theta : \mathrm{Fin}\, N \to \mathbb{R}$ whenever the channel is nonzero. -/
theorem couplingLossLinear_optimalPhaseShift_le {N : ℕ}
    (H_k : ℂ) (F_k G : Fin N → ℂ) (θ : Fin N → ℝ)
    (h_ne : scalarEquivChannel H_k F_k G θ ≠ 0) :
    couplingLossLinear H_k F_k G (optimalPhaseShift H_k F_k G) ≤
      couplingLossLinear H_k F_k G θ := by
  rw [couplingLossLinear, couplingLossLinear, norm_sq_scalarEquivChannel_optimalPhaseShift]
  have h_pos : 0 < ‖scalarEquivChannel H_k F_k G θ‖ ^ 2 := by
    positivity [norm_pos_iff.mpr h_ne]
  exact inv_anti₀ h_pos (pow_le_pow_left₀ (norm_nonneg _)
    (norm_scalarEquivChannel_le_idealChannelAmplitude H_k F_k G θ) 2)

/-- Multi-cell signal-to-interference-plus-noise ratio (Equation (14), `main_let.tex:470`):
$\mathrm{SINR}_k = P_t \frac{\|\mathbf{h}_k\|^2}{\mathrm{IN}_k + \Xi_k}$, where $\mathrm{IN}_k$
is the inter-cell interference power from neighboring base stations and RIS units. -/
noncomputable def multicellSINR {N : ℕ}
    (P_t IN_k Ξ_k : ℝ) (H_k : ℂ) (F_k G : Fin N → ℂ) (θ : Fin N → ℝ) : ℝ :=
  P_t * ‖scalarEquivChannel H_k F_k G θ‖ ^ 2 / (IN_k + Ξ_k)

lemma multicellSINR_def {N : ℕ}
    (P_t IN_k Ξ_k : ℝ) (H_k : ℂ) (F_k G : Fin N → ℂ) (θ : Fin N → ℝ) :
    multicellSINR P_t IN_k Ξ_k H_k F_k G θ =
      P_t * ‖scalarEquivChannel H_k F_k G θ‖ ^ 2 / (IN_k + Ξ_k) := rfl

/-- Multi-cell achievable spectral efficiency $\log_2(1 + \mathrm{SINR}_k)$ (Section IV,
line 473). -/
noncomputable def multicellSpectralEfficiency {N : ℕ}
    (P_t IN_k Ξ_k : ℝ) (H_k : ℂ) (F_k G : Fin N → ℂ) (θ : Fin N → ℝ) : ℝ :=
  Real.logb 2 (1 + multicellSINR P_t IN_k Ξ_k H_k F_k G θ)

lemma multicellSpectralEfficiency_def {N : ℕ}
    (P_t IN_k Ξ_k : ℝ) (H_k : ℂ) (F_k G : Fin N → ℂ) (θ : Fin N → ℝ) :
    multicellSpectralEfficiency P_t IN_k Ξ_k H_k F_k G θ =
      Real.logb 2 (1 + multicellSINR P_t IN_k Ξ_k H_k F_k G θ) := rfl

/-- In the absence of inter-cell interference ($\mathrm{IN}_k = 0$), the multi-cell SINR reduces
to the single-cell SNR $\Gamma_k(\theta)$. -/
@[simp]
theorem multicellSINR_zero_interference {N : ℕ}
    (P_t Ξ_k : ℝ) (H_k : ℂ) (F_k G : Fin N → ℂ) (θ : Fin N → ℝ) :
    multicellSINR P_t 0 Ξ_k H_k F_k G θ = achievableSNR P_t Ξ_k H_k F_k G θ := by
  simp [multicellSINR, achievableSNR]

/-- In the presence of positive inter-cell interference $\mathrm{IN}_k > 0$ from neighboring BS and
RIS transmissions, the multi-cell SINR is strictly smaller than the single-cell SNR whenever the
received signal power is positive (Section IV, lines 472–473). -/
theorem multicellSINR_lt_achievableSNR_of_pos_interference {N : ℕ}
    {P_t IN_k Ξ_k : ℝ} (hP : 0 < P_t) (hIN : 0 < IN_k) (hΞ : 0 < Ξ_k)
    (H_k : ℂ) (F_k G : Fin N → ℂ) (θ : Fin N → ℝ)
    (h_chan : scalarEquivChannel H_k F_k G θ ≠ 0) :
    multicellSINR P_t IN_k Ξ_k H_k F_k G θ < achievableSNR P_t Ξ_k H_k F_k G θ := by
  rw [multicellSINR, achievableSNR]
  have h_num_pos : 0 < P_t * ‖scalarEquivChannel H_k F_k G θ‖ ^ 2 := by
    positivity [norm_pos_iff.mpr h_chan]
  exact div_lt_div_of_pos_left h_num_pos hΞ (by linarith)

/-- As the number of discrete phase levels $D \to \infty$, $\frac{\pi}{D} \to 0$ and
$\mathrm{sinc}(\frac{\pi}{D}) \to 1$ (`main_let.tex:478`). -/
theorem tendsto_sinc_pi_div_atTop :
    Tendsto (fun D : ℕ ↦ Real.sinc (Real.pi / (D : ℝ))) atTop (𝓝 1) := by
  rw [← Real.sinc_zero]
  refine (Real.continuous_sinc.tendsto 0).comp ?_
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- As the number of discrete phase levels $D \to \infty$, the discrete-phase achievable data rate
converges to the ideal-phase achievable data rate (Section IV, line 478; Fig. 5a
`LL1.eps.png`). -/
theorem tendsto_discreteAchievableDataRate_atTop_ideal
    {P_t Ξ_k : ℝ} (hP : 0 ≤ P_t) (hΞ : 0 < Ξ_k)
    (H_k : ℂ) (N : ℕ) (r_mean_amp : ℝ) :
    Tendsto (fun D : ℕ ↦ discreteAchievableDataRate P_t Ξ_k H_k N D r_mean_amp) atTop
      (𝓝 (Real.logb 2 (1 + P_t * (‖H_k‖ + (N : ℝ) * r_mean_amp) ^ 2 / Ξ_k))) := by
  have h_arg :
      Tendsto
        (fun D : ℕ ↦
          1 + P_t * (‖H_k‖ + (N : ℝ) * r_mean_amp * Real.sinc (Real.pi / (D : ℝ))) ^ 2 / Ξ_k)
        atTop
        (𝓝 (1 + P_t * (‖H_k‖ + (N : ℝ) * r_mean_amp * 1) ^ 2 / Ξ_k)) := by
    refine tendsto_const_nhds.add ?_
    refine (Tendsto.mul tendsto_const_nhds ?_).div_const Ξ_k
    refine (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_sinc_pi_div_atTop)).pow 2
  have h_pos : 1 + P_t * (‖H_k‖ + (N : ℝ) * r_mean_amp * 1) ^ 2 / Ξ_k ≠ 0 := by
    have : 0 ≤ P_t * (‖H_k‖ + (N : ℝ) * r_mean_amp * 1) ^ 2 / Ξ_k := by positivity
    linarith
  have h_log := ((Real.continuousAt_logb (b := 2) h_pos).tendsto).comp h_arg
  simpa [discreteAchievableDataRate, Function.comp_def, mul_one] using h_log

/-- For fixed discrete phase resolution $D \ge 2$, positive transmit power $P_t > 0$, noise power
$\Xi_k > 0$, and positive mean reflected path amplitude $\bar{r} > 0$, the discrete-phase
achievable data rate is strictly increasing in the number of RIS elements $N$ (Section IV,
Fig. 5b `LL2.eps.png`). -/
theorem strictMono_discreteAchievableDataRate_elements
    {P_t Ξ_k : ℝ} (hP : 0 < P_t) (hΞ : 0 < Ξ_k)
    (H_k : ℂ) {D : ℕ} (hD : 2 ≤ D) {r_mean_amp : ℝ} (hr : 0 < r_mean_amp) :
    StrictMono (fun N : ℕ ↦ discreteAchievableDataRate P_t Ξ_k H_k N D r_mean_amp) := by
  intro N₁ N₂ hN
  dsimp only [discreteAchievableDataRate]
  have h_sinc_pos : 0 < Real.sinc (Real.pi / (D : ℝ)) := sinc_pi_div_pos hD
  have hN_lt : (N₁ : ℝ) < (N₂ : ℝ) := Nat.cast_lt.mpr hN
  have h_amp_lt :
      ‖H_k‖ + (N₁ : ℝ) * r_mean_amp * Real.sinc (Real.pi / (D : ℝ)) <
        ‖H_k‖ + (N₂ : ℝ) * r_mean_amp * Real.sinc (Real.pi / (D : ℝ)) := by
    have h_prod_pos : 0 < r_mean_amp * Real.sinc (Real.pi / (D : ℝ)) :=
      mul_pos hr h_sinc_pos
    have h_mul :
        (N₁ : ℝ) * (r_mean_amp * Real.sinc (Real.pi / (D : ℝ))) <
          (N₂ : ℝ) * (r_mean_amp * Real.sinc (Real.pi / (D : ℝ))) :=
      mul_lt_mul_of_pos_right hN_lt h_prod_pos
    linarith
  have h_amp_nonneg :
      0 ≤ ‖H_k‖ + (N₁ : ℝ) * r_mean_amp * Real.sinc (Real.pi / (D : ℝ)) := by
    positivity
  have h_sq_lt :
      (‖H_k‖ + (N₁ : ℝ) * r_mean_amp * Real.sinc (Real.pi / (D : ℝ))) ^ 2 <
        (‖H_k‖ + (N₂ : ℝ) * r_mean_amp * Real.sinc (Real.pi / (D : ℝ))) ^ 2 :=
    pow_lt_pow_left₀ h_amp_lt h_amp_nonneg two_ne_zero
  have h_snr_lt :
      P_t * (‖H_k‖ + (N₁ : ℝ) * r_mean_amp * Real.sinc (Real.pi / (D : ℝ))) ^ 2 / Ξ_k <
        P_t * (‖H_k‖ + (N₂ : ℝ) * r_mean_amp * Real.sinc (Real.pi / (D : ℝ))) ^ 2 / Ξ_k :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h_sq_lt hP) hΞ
  have h_snr_nonneg :
      0 ≤ P_t * (‖H_k‖ + (N₁ : ℝ) * r_mean_amp * Real.sinc (Real.pi / (D : ℝ))) ^ 2 / Ξ_k := by
    positivity
  exact Real.logb_lt_logb (by norm_num) (by linarith) (by linarith)

end Papers.arxiv_2210_03948
