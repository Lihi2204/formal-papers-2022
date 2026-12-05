module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohammadali Mohammadi, Hien Quoc Ngo, and
Michail Matthaiou, "When Cell-Free Massive MIMO Meets OTFS Modulation: The Downlink Case",
arXiv:2203.07588 (v1), https://arxiv.org/abs/2203.07588. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07588.ChannelEstimation
public import Papers.arxiv_2203_07588.PowerAndSignalMoments
public import Papers.arxiv_2203_07588.EffectiveNoise

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Downlink SINR, Achievable Rate, Corollary 1, Remark 1, and Equal Power Control

This module completes the downlink spectral-efficiency analysis for cell-free massive MIMO OTFS
systems from Section III and Section IV of Mohammadali
Mohammadi, Hien Quoc Ngo, and Michail Matthaiou, *When Cell-Free Massive MIMO Meets OTFS
Modulation: The Downlink Case* (`arXiv:2203.07588v1`), under standard Lean axioms.

Combining the genuine Bochner-integral moment derivations from `PowerAndSignalMoments`,
`InterferenceMoments`, and `EffectiveNoise`, we define the probabilistic use-and-then-forget (UatF)
subchannel SINR and achievable rate directly from Bochner integrals, prove the exact (repaired)
Theorem 1 using the unitary off-diagonal row-$\ell^2$ energy $\tilde{\kappa}_{pq,ij}(r)$, show
that the true UatF rate unconditionally collapses to the delay/Doppler-independent closed form of
eq. (35), formalize the paper's literal eq. (23) formulas with $\kappa_{pq,ij}(r)$ together with
Corollary 1 (pairwise distinct delays modulo $M$) and Remark 1 (delay/Doppler invariance), and
connect Section IV's equal power control to the per-symbol transmit power identity and simplified
downlink rate.

## Main declarations

* UatF SINR and achievable rate definitions:
  `downlinkSinrFromMoments`, `downlinkAchievableRateFromSinr`,
  `probDownlinkSubchannelSinr`, `probDownlinkSubchannelSinr_eq_downlinkSinrFromMoments`,
  `probDownlinkAchievableRate`.
* Exact (repaired) Theorem 1 with row-$\ell^2$ energy $\tilde{\kappa}_{pq,ij}(r)$:
  `downlinkSubchannelSinrRowL2`, `downlinkSubchannelSinrRowL2Factored`,
  `downlinkAchievableRateRowL2`, `downlinkAchievableRateRowL2Factored`,
  `beamformingUncertaintyVar_add_interSymbolInterferenceVarRowL2`,
  `beamformingUncertaintyVar_add_interSymbolInterferenceVarRowL2_eq_collapsed`,
  `downlinkSinrFromMoments_eq_downlinkSubchannelSinrRowL2`,
  `downlinkSubchannelSinrRowL2_eq_factored`, `downlinkAchievableRateRowL2_eq_factored`,
  `probDownlinkSubchannelSinr_eq_downlinkSubchannelSinrRowL2`,
  `probDownlinkAchievableRate_eq_downlinkAchievableRateRowL2`.
* Literal eq. (23) formulas with $\kappa_{pq,ij}(r)$ for Corollary 1 and comparison:
  `downlinkSubchannelSinrLiteral`, `downlinkSubchannelSinrLiteralFactored`,
  `downlinkAchievableRateLiteral`, `downlinkAchievableRateLiteralFactored`,
  `beamformingUncertaintyVar_add_interSymbolInterferenceVarLiteral`,
  `downlinkSinrFromMoments_eq_downlinkSubchannelSinrLiteral`,
  `downlinkAchievableRateFromSinr_eq_downlinkAchievableRateLiteral`,
  `downlinkSubchannelSinrLiteral_eq_factored`, `downlinkAchievableRateLiteral_eq_factored`.
* Eq. (35), unconditional collapse, Corollary 1, and Remark 1:
  `downlinkSinrDistinctDelays`, `downlinkSinrDistinctDelaysFactored`,
  `downlinkAchievableRateDistinctDelays`, `downlinkAchievableRateDistinctDelaysFactored`,
  `downlinkSubchannelSinrRowL2_eq_distinctDelays`,
  `downlinkAchievableRateRowL2_eq_distinctDelays`,
  `probDownlinkAchievableRate_eq_downlinkAchievableRateDistinctDelays`,
  `probDownlinkAchievableRate_eq_downlinkAchievableRateDistinctDelaysFactored`,
  `downlinkSubchannelSinrLiteral_eq_distinctDelays`,
  `downlinkSubchannelSinrLiteralFactored_eq_distinctDelaysFactored`,
  `downlinkAchievableRateLiteral_eq_distinctDelays`,
  `downlinkAchievableRateLiteralFactored_eq_distinctDelaysFactored`,
  `downlinkAchievableRateLiteral_eq_distinctDelays_of_lt`,
  `probDownlinkAchievableRate_eq_downlinkAchievableRateLiteral_of_distinctDelays`,
  `downlinkAchievableRateRowL2_invariant`,
  `downlinkAchievableRateLiteral_invariant_of_distinctDelays`.
* Section IV equal power control:
  `apDownlinkNormalizedPower_equalPowerControl`, `satisfiesApPowerConstraint_equalPowerControl`,
  `perSymbolApPowerConstraint_equalPowerControl`,
  `downlinkSinrDistinctDelaysFactored_equalPowerControl`,
  `downlinkAchievableRate_equalPowerControl_of_distinctDelays`.

## Source correspondence

* `ICC-2022_CameraReady.tex` (`arXiv:2203.07588v1`):
  - Section III, eqs. (22), (25)–(26):
    `downlinkSinrFromMoments`, `downlinkAchievableRateFromSinr`,
    `probDownlinkSubchannelSinr`, `probDownlinkAchievableRate`.
  - Section III, Theorem 1 (, eq. (23) ):
    `downlinkSubchannelSinrRowL2`, `downlinkAchievableRateRowL2`,
    `probDownlinkSubchannelSinr_eq_downlinkSubchannelSinrRowL2`,
    `probDownlinkAchievableRate_eq_downlinkAchievableRateRowL2`,
    `downlinkSubchannelSinrLiteral`, `downlinkAchievableRateLiteral`.
  - Section III, Corollary 1 (, eq. (35) ) and
    Remark 1: `downlinkSinrDistinctDelays`, `downlinkAchievableRateDistinctDelays`,
    `downlinkAchievableRateLiteral_eq_distinctDelays`,
    `probDownlinkAchievableRate_eq_downlinkAchievableRateLiteral_of_distinctDelays`,
    `downlinkAchievableRateRowL2_invariant`,
    `downlinkAchievableRateLiteral_invariant_of_distinctDelays`.
  - Section IV (, equal power control):
    `apDownlinkNormalizedPower_equalPowerControl`, `satisfiesApPowerConstraint_equalPowerControl`,
    `perSymbolApPowerConstraint_equalPowerControl`,
    `downlinkSinrDistinctDelaysFactored_equalPowerControl`,
    `downlinkAchievableRate_equalPowerControl_of_distinctDelays`.

## Formalization notes

* In Theorem 1 (, eq. (23)) and its ISI proof step eq. (33), dropping the independent symbols
  $s_{qr'}$ before taking the squared modulus
  yields the squared row-sum coefficient $\kappa_{pq,ij}(r)$ (`otfsKappa`) instead of the exact
  off-diagonal row-$\ell^2$ energy $\tilde{\kappa}_{pq,ij}(r)$ (`otfsKappaRowL2`). Because
  $\chi_{pq,ij}(r) + \tilde{\kappa}_{pq,ij}(r) = 1$ holds unconditionally by unitarity of
  $\mathbf{T}_{pq}^{(i)} (\mathbf{T}_{pq}^{(j)})^\dagger$, the true probabilistic UatF achievable
  rate unconditionally equals the delay/Doppler-independent closed form of eq. (35)
  (`probDownlinkAchievableRate_eq_downlinkAchievableRateDistinctDelays`). Under Corollary 1's
  pairwise distinct-delay hypothesis, $\chi_{pq,ij}(r) + \kappa_{pq,ij}(r) = 1$ also holds, so the
  literal eq. (23) formula agrees verbatim with the exact probabilistic UatF rate
  (`probDownlinkAchievableRate_eq_downlinkAchievableRateLiteral_of_distinctDelays`). See
  `Papers/arxiv_2203_07588/README.md` (`## Formalization Notes`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2203_07588

/-! ### 1. UatF SINR and Achievable Rate Definitions -/

/-- Downlink signal-to-interference-plus-noise ratio (SINR) expressed in terms of the coherent
desired-signal gain `ds_q` and the normalized beamforming uncertainty, ISI, and IUI variances:
$\mathrm{SINR} = |\mathbb{DS}_q|^2 / (\mathrm{Var}_{\mathrm{BU}} + \mathrm{Var}_{\mathrm{ISI}} +
\mathrm{Var}_{\mathrm{IUI}} + 1 / \rho_d)$. -/
noncomputable def downlinkSinrFromMoments (ρ_d ds_q varBU varI1 varI2 : ℝ) : ℝ :=
  ds_q ^ 2 / (varBU + varI1 + varI2 + 1 / ρ_d)

/-- Definitional formula for `downlinkSinrFromMoments`. -/
theorem downlinkSinrFromMoments_def (ρ_d ds_q varBU varI1 varI2 : ℝ) :
    downlinkSinrFromMoments ρ_d ds_q varBU varI1 varI2 =
      ds_q ^ 2 / (varBU + varI1 + varI2 + 1 / ρ_d) := by rfl

/-- Per-channel-input achievable downlink rate obtained by averaging the subchannel capacities
$\log_2(1 + \mathrm{SINR}_{d,r})$ over all $NM$ delay-Doppler grid indices $r$:
$R_{d,q} = \frac{1}{NM} \sum_{r=1}^{NM} \log_2(1 + \mathrm{SINR}_{d,r})$. -/
noncomputable def downlinkAchievableRateFromSinr (N M : ℕ) (sinr : Fin (N * M) → ℝ) : ℝ :=
  (1 / ((N * M : ℕ) : ℝ)) * ∑ r : Fin (N * M), Real.logb 2 (1 + sinr r)

/-- Definitional formula for `downlinkAchievableRateFromSinr`. -/
theorem downlinkAchievableRateFromSinr_def (N M : ℕ) (sinr : Fin (N * M) → ℝ) :
    downlinkAchievableRateFromSinr N M sinr =
      (1 / ((N * M : ℕ) : ℝ)) * ∑ r : Fin (N * M), Real.logb 2 (1 + sinr r) := by rfl

/-- Probabilistic use-and-then-forget (UatF) subchannel SINR defined directly from Bochner integrals
on a probability space $(\Omega, P)$:
$\mathrm{SINR}_{d,r} = \rho_d \bigl\|\mathbb{E}[G_{q,r}]\bigr\|^2 /
\mathbb{E}\bigl[\|\tilde{w}_{d,qr}\|^2\bigr]$,
where $G_{q,r}$ is `effectiveBeamformingGain` and $\tilde{w}_{d,qr}$ is `effectiveNoiseTerm`. -/
noncomputable def probDownlinkSubchannelSinr {N M M_a K_u : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ_d : ℝ) (η : Fin M_a → Fin K_u → ℝ)
    (H H_hat : Ω → Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (s : Ω → Fin K_u → Fin (N * M) → ℂ) (w : Ω → Fin (N * M) → ℂ)
    (q : Fin K_u) (r : Fin (N * M)) : ℝ :=
  let ds_q : ℂ := ∫ ω, effectiveBeamformingGain η (H ω) (H_hat ω) q r ∂P
  (ρ_d * ‖ds_q‖ ^ 2) /
    (∫ ω, ‖effectiveNoiseTerm ρ_d η (H ω) (H_hat ω) ds_q (s ω) (w ω) q r‖ ^ 2 ∂P)

/-- Definitional formula for `probDownlinkSubchannelSinr`. -/
theorem probDownlinkSubchannelSinr_def {N M M_a K_u : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ_d : ℝ) (η : Fin M_a → Fin K_u → ℝ)
    (H H_hat : Ω → Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (s : Ω → Fin K_u → Fin (N * M) → ℂ) (w : Ω → Fin (N * M) → ℂ)
    (q : Fin K_u) (r : Fin (N * M)) :
    probDownlinkSubchannelSinr P ρ_d η H H_hat s w q r =
      (ρ_d * ‖∫ ω, effectiveBeamformingGain η (H ω) (H_hat ω) q r ∂P‖ ^ 2) /
        (∫ ω, ‖effectiveNoiseTerm ρ_d η (H ω) (H_hat ω)
          (∫ ω', effectiveBeamformingGain η (H ω') (H_hat ω') q r ∂P)
          (s ω) (w ω) q r‖ ^ 2 ∂P) := by rfl

/-- Probabilistic UatF achievable downlink rate for user $q$, averaging
$\log_2(1 + \mathrm{SINR}_{d,r})$ over all $NM$ delay-Doppler subchannels. -/
noncomputable def probDownlinkAchievableRate {N M M_a K_u : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ_d : ℝ) (η : Fin M_a → Fin K_u → ℝ)
    (H H_hat : Ω → Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (s : Ω → Fin K_u → Fin (N * M) → ℂ) (w : Ω → Fin (N * M) → ℂ)
    (q : Fin K_u) : ℝ :=
  downlinkAchievableRateFromSinr N M (fun r ↦ probDownlinkSubchannelSinr P ρ_d η H H_hat s w q r)

/-- Definitional formula for `probDownlinkAchievableRate`. -/
theorem probDownlinkAchievableRate_def {N M M_a K_u : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ_d : ℝ) (η : Fin M_a → Fin K_u → ℝ)
    (H H_hat : Ω → Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (s : Ω → Fin K_u → Fin (N * M) → ℂ) (w : Ω → Fin (N * M) → ℂ)
    (q : Fin K_u) :
    probDownlinkAchievableRate P ρ_d η H H_hat s w q =
      downlinkAchievableRateFromSinr N M
        (fun r ↦ probDownlinkSubchannelSinr P ρ_d η H H_hat s w q r) := by rfl

/-- Reduction of the Bochner-integral UatF subchannel SINR to `downlinkSinrFromMoments` via
variance additivity of the four pairwise $L^2$-orthogonal effective-noise components when
$\rho_d > 0$. -/
theorem probDownlinkSubchannelSinr_eq_downlinkSinrFromMoments {N M M_a K_u : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ_d : ℝ} {L : Fin M_a → Fin K_u → ℕ} {η : Fin M_a → Fin K_u → ℝ}
    {β γ : ∀ p q, Fin (L p q) → ℝ} {ℓ : ∀ p q, Fin (L p q) → ℕ}
    {ν : ∀ p q, Fin (L p q) → ℝ}
    {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ}
    {s_real : Fin K_u → Fin (N * M) → Ω → ℝ} {w : Fin (N * M) → Ω → ℂ}
    {q : Fin K_u} {r : Fin (N * M)}
    (hρ_d : 0 < ρ_d)
    (hh_hat : ∀ p q' i, HasLaw (h_hat p q' i) (complexNormalMeasure (γ p q' i)) P)
    (hε : ∀ p q' i, HasLaw (ε p q' i) (complexNormalMeasure (β p q' i - γ p q' i)) P)
    (hs : ∀ q' r', HasLaw (s_real q' r') (gaussianReal 0 1) P)
    (hw : HasLaw (w r) (complexNormalMeasure 1) P)
    (hindep : iIndepFun (dlRvFamily h_hat ε s_real w) P) :
    let H : Ω → Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ := fun ω p q' ↦
      otfsChannelMatrix N M (L p q') (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q')
    let H_hat : Ω → Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ := fun ω p q' ↦
      otfsChannelMatrix N M (L p q') (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q')
    let s : Ω → Fin K_u → Fin (N * M) → ℂ := fun ω q' r' ↦ (s_real q' r' ω : ℂ)
    let ds_q : ℂ := ∫ ω, effectiveBeamformingGain η (H ω) (H_hat ω) q r ∂P
    probDownlinkSubchannelSinr P ρ_d η H H_hat s (fun ω r' ↦ w r' ω) q r =
      downlinkSinrFromMoments ρ_d ‖ds_q‖
        (∫ ω, ‖buGain η (H ω) (H_hat ω) ds_q q r‖ ^ 2 ∂P)
        (∫ ω, ‖isiNormalized η (H ω) (H_hat ω) (s ω) q r‖ ^ 2 ∂P)
        (∫ ω, ‖iuiNormalized η (H ω) (H_hat ω) (s ω) q r‖ ^ 2 ∂P) := by
  intro H H_hat s ds_q
  rw [probDownlinkSubchannelSinr_def, downlinkSinrFromMoments_def]
  have hden := integral_norm_sq_effectiveNoiseTerm_eq_sum (η := η) (ℓ := ℓ) (ν := ν) (q := q)
    (ds_q := ds_q) hρ_d.le hh_hat hε hs hw hindep
  change (ρ_d * ‖ds_q‖ ^ 2) /
      (∫ ω, ‖effectiveNoiseTerm ρ_d η (H ω) (H_hat ω) ds_q (s ω) (fun r' ↦ w r' ω) q r‖ ^ 2 ∂P) =
    ‖ds_q‖ ^ 2 /
      ((∫ ω, ‖buGain η (H ω) (H_hat ω) ds_q q r‖ ^ 2 ∂P) +
        (∫ ω, ‖isiNormalized η (H ω) (H_hat ω) (s ω) q r‖ ^ 2 ∂P) +
        (∫ ω, ‖iuiNormalized η (H ω) (H_hat ω) (s ω) q r‖ ^ 2 ∂P) + 1 / ρ_d)
  rw [hden]
  have hfac :
      ρ_d * (∫ ω, ‖buGain η (H ω) (H_hat ω) ds_q q r‖ ^ 2 ∂P) +
        ρ_d * (∫ ω, ‖isiNormalized η (H ω) (H_hat ω) (s ω) q r‖ ^ 2 ∂P) +
        ρ_d * (∫ ω, ‖iuiNormalized η (H ω) (H_hat ω) (s ω) q r‖ ^ 2 ∂P) + 1 =
      ρ_d * ((∫ ω, ‖buGain η (H ω) (H_hat ω) ds_q q r‖ ^ 2 ∂P) +
        (∫ ω, ‖isiNormalized η (H ω) (H_hat ω) (s ω) q r‖ ^ 2 ∂P) +
        (∫ ω, ‖iuiNormalized η (H ω) (H_hat ω) (s ω) q r‖ ^ 2 ∂P) + 1 / ρ_d) := by
    rw [mul_add, mul_add, mul_add, mul_one_div_cancel hρ_d.ne']
  rw [hfac, mul_div_mul_left _ _ hρ_d.ne']

/-! ### 2. Exact (Repaired) Theorem 1 Using Row-$\ell^2$ Energy $\tilde{\kappa}_{pq,ij}(r)$ -/

private lemma sum_erase_iui_eq_factored {K_u : ℕ} (L_p : Fin K_u → ℕ) (η_p : Fin K_u → ℝ)
    {q : Fin K_u} (β_pq : Fin (L_p q) → ℝ) (γ_p : ∀ q', Fin (L_p q') → ℝ) (hη : η_p q ≠ 0) :
    (∑ q' ∈ Finset.univ.erase q, ∑ i : Fin (L_p q), ∑ j : Fin (L_p q'),
        η_p q' * β_pq i * γ_p q' j) =
      η_p q * ∑ i : Fin (L_p q), β_pq i * ∑ q' ∈ Finset.univ.erase q, ∑ j : Fin (L_p q'),
        (η_p q' / η_p q) * γ_p q' j := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    η_p q' * β_pq i * γ_p q' j = (η_p q * (η_p q' / η_p q)) * β_pq i * γ_p q' j := by
      rw [mul_div_cancel₀ _ hη]
    _ = η_p q * β_pq i * (η_p q' / η_p q * γ_p q' j) := by ring

/-- Exact (repaired) closed-form delay-Doppler subchannel SINR for user $q$ at subchannel $r$ using
the unitary off-diagonal row-$\ell^2$ energy $\tilde{\kappa}_{pq,ij}(r)$ (unfactored form). -/
noncomputable def downlinkSubchannelSinrRowL2 (N M : ℕ) {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (r : Fin (N * M)) : ℝ :=
  (ρ_d * (∑ p : Fin M_a, ∑ i : Fin (L p q), Real.sqrt (η p q) * γ p q i) ^ 2) /
    (ρ_d * (∑ p : Fin M_a,
      (η p q * ∑ i : Fin (L p q), β p q i * ∑ j : Fin (L p q),
          γ p q j * (otfsChi N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r +
            otfsKappaRowL2 N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r) +
        ∑ q' ∈ Finset.univ.erase q, ∑ i : Fin (L p q), ∑ j : Fin (L p q'),
          η p q' * β p q i * γ p q' j)) + 1)

/-- Definitional formula for `downlinkSubchannelSinrRowL2`. -/
theorem downlinkSubchannelSinrRowL2_def (N M : ℕ) {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (r : Fin (N * M)) :
    downlinkSubchannelSinrRowL2 N M ρ_d L η β γ ℓ ν q r =
      (ρ_d * (∑ p : Fin M_a, ∑ i : Fin (L p q), Real.sqrt (η p q) * γ p q i) ^ 2) /
        (ρ_d * (∑ p : Fin M_a,
          (η p q * ∑ i : Fin (L p q), β p q i * ∑ j : Fin (L p q),
              γ p q j * (otfsChi N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r +
                otfsKappaRowL2 N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r) +
            ∑ q' ∈ Finset.univ.erase q, ∑ i : Fin (L p q), ∑ j : Fin (L p q'),
              η p q' * β p q i * γ p q' j)) + 1) := by rfl

/-- Factored closed-form delay-Doppler subchannel SINR for user $q$ at subchannel $r$ using
$\tilde{\kappa}_{pq,ij}(r)$, dividing the inter-user interference terms by $\eta_{pq}$. -/
noncomputable def downlinkSubchannelSinrRowL2Factored (N M : ℕ) {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (r : Fin (N * M)) : ℝ :=
  (ρ_d * (∑ p : Fin M_a, ∑ i : Fin (L p q), Real.sqrt (η p q) * γ p q i) ^ 2) /
    (ρ_d * (∑ p : Fin M_a, η p q * ∑ i : Fin (L p q), β p q i *
      ((∑ j : Fin (L p q), γ p q j *
          (otfsChi N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r +
            otfsKappaRowL2 N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r)) +
        ∑ q' ∈ Finset.univ.erase q, ∑ j : Fin (L p q'),
          (η p q' / η p q) * γ p q' j)) + 1)

/-- Definitional formula for `downlinkSubchannelSinrRowL2Factored`. -/
theorem downlinkSubchannelSinrRowL2Factored_def (N M : ℕ) {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (r : Fin (N * M)) :
    downlinkSubchannelSinrRowL2Factored N M ρ_d L η β γ ℓ ν q r =
      (ρ_d * (∑ p : Fin M_a, ∑ i : Fin (L p q), Real.sqrt (η p q) * γ p q i) ^ 2) /
        (ρ_d * (∑ p : Fin M_a, η p q * ∑ i : Fin (L p q), β p q i *
          ((∑ j : Fin (L p q), γ p q j *
              (otfsChi N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r +
                otfsKappaRowL2 N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r)) +
            ∑ q' ∈ Finset.univ.erase q, ∑ j : Fin (L p q'),
              (η p q' / η p q) * γ p q' j)) + 1) := by rfl

/-- Exact (repaired) achievable downlink rate $R_{d,q}$ of user $q$ using the unitary row-$\ell^2$
off-diagonal energy $\tilde{\kappa}_{pq,ij}(r)$ (unfactored form). -/
noncomputable def downlinkAchievableRateRowL2 (N M : ℕ) {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) : ℝ :=
  (1 / ((N * M : ℕ) : ℝ)) *
    ∑ r : Fin (N * M), Real.logb 2 (1 + downlinkSubchannelSinrRowL2 N M ρ_d L η β γ ℓ ν q r)

/-- Definitional formula for `downlinkAchievableRateRowL2`. -/
theorem downlinkAchievableRateRowL2_def (N M : ℕ) {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) :
    downlinkAchievableRateRowL2 N M ρ_d L η β γ ℓ ν q =
      (1 / ((N * M : ℕ) : ℝ)) *
        ∑ r : Fin (N * M),
          Real.logb 2 (1 + downlinkSubchannelSinrRowL2 N M ρ_d L η β γ ℓ ν q r) := by rfl

/-- Exact (repaired) achievable downlink rate $R_{d,q}$ of user $q$ in factored form using
$\tilde{\kappa}_{pq,ij}(r)$. -/
noncomputable def downlinkAchievableRateRowL2Factored (N M : ℕ) {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) : ℝ :=
  (1 / ((N * M : ℕ) : ℝ)) *
    ∑ r : Fin (N * M),
      Real.logb 2 (1 + downlinkSubchannelSinrRowL2Factored N M ρ_d L η β γ ℓ ν q r)

/-- Definitional formula for `downlinkAchievableRateRowL2Factored`. -/
theorem downlinkAchievableRateRowL2Factored_def (N M : ℕ) {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) :
    downlinkAchievableRateRowL2Factored N M ρ_d L η β γ ℓ ν q =
      (1 / ((N * M : ℕ) : ℝ)) *
        ∑ r : Fin (N * M),
          Real.logb 2 (1 + downlinkSubchannelSinrRowL2Factored N M ρ_d L η β γ ℓ ν q r) := by rfl

/-- Exact algebraic combination of the beamforming uncertainty variance and the row-$\ell^2$
inter-symbol interference variance into the $\chi_{pq,ij}(r) + \tilde{\kappa}_{pq,ij}(r)$ sum. -/
theorem beamformingUncertaintyVar_add_interSymbolInterferenceVarRowL2 (N M : ℕ) [NeZero N]
    {M_a K_u : ℕ} (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (r : Fin (N * M)) :
    beamformingUncertaintyVar N M L η β γ ℓ ν q r +
        interSymbolInterferenceVarRowL2 N M L η β γ ℓ ν q r =
      ∑ p : Fin M_a, η p q * ∑ i : Fin (L p q), β p q i * ∑ j : Fin (L p q),
        γ p q j * (otfsChi N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r +
          otfsKappaRowL2 N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r) := by
  rw [beamformingUncertaintyVar_eq_sum_otfsChi,
    interSymbolInterferenceVarRowL2_eq_sum_otfsKappaRowL2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Unconditional unitary collapse of the combined beamforming uncertainty and exact row-$\ell^2$
ISI variances: since $\chi_{pq,ij}(r) + \tilde{\kappa}_{pq,ij}(r) = 1$, their sum simplifies to
$\sum_p \eta_{pq} \sum_i \beta_{pq,i} \sum_j \gamma_{pq,j}$ without any distinct-delay
assumption. -/
theorem beamformingUncertaintyVar_add_interSymbolInterferenceVarRowL2_eq_collapsed (N M : ℕ)
    [NeZero N] {M_a K_u : ℕ} (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (r : Fin (N * M)) :
    beamformingUncertaintyVar N M L η β γ ℓ ν q r +
        interSymbolInterferenceVarRowL2 N M L η β γ ℓ ν q r =
      ∑ p : Fin M_a, η p q * ∑ i : Fin (L p q), β p q i * ∑ j : Fin (L p q), γ p q j := by
  rw [beamformingUncertaintyVar_add_interSymbolInterferenceVarRowL2]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [otfsChi_add_otfsKappaRowL2_eq_one, mul_one]

/-- Algebraic SINR substitution for the exact (repaired) row-$\ell^2$ moments when $\rho_d > 0$. -/
theorem downlinkSinrFromMoments_eq_downlinkSubchannelSinrRowL2 (N M : ℕ) [NeZero N] {M_a K_u : ℕ}
    {ρ_d : ℝ} (hρ : 0 < ρ_d) (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (r : Fin (N * M)) :
    downlinkSinrFromMoments ρ_d (desiredSignalGain L η γ q)
        (beamformingUncertaintyVar N M L η β γ ℓ ν q r)
        (interSymbolInterferenceVarRowL2 N M L η β γ ℓ ν q r)
        (interUserInterferenceVar L η β γ q) =
      downlinkSubchannelSinrRowL2 N M ρ_d L η β γ ℓ ν q r := by
  rw [downlinkSinrFromMoments_def, beamformingUncertaintyVar_add_interSymbolInterferenceVarRowL2,
    desiredSignalGain_def, interUserInterferenceVar_def, downlinkSubchannelSinrRowL2_def,
    ← Finset.sum_add_distrib]
  have hmul := mul_div_mul_left
    ((∑ p : Fin M_a, ∑ i : Fin (L p q), Real.sqrt (η p q) * γ p q i) ^ 2)
    ((∑ p : Fin M_a,
      (η p q * ∑ i : Fin (L p q), β p q i * ∑ j : Fin (L p q),
          γ p q j * (otfsChi N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r +
            otfsKappaRowL2 N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r) +
        ∑ q' ∈ Finset.univ.erase q, ∑ i : Fin (L p q), ∑ j : Fin (L p q'),
          η p q' * β p q i * γ p q' j)) + 1 / ρ_d) hρ.ne'
  rw [← hmul]
  congr 1
  rw [mul_add, mul_one_div_cancel hρ.ne']

/-- When $\eta_{pq} \neq 0$ for all access points $p$, `downlinkSubchannelSinrRowL2` equals
`downlinkSubchannelSinrRowL2Factored`. -/
theorem downlinkSubchannelSinrRowL2_eq_factored (N M : ℕ) {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (hη : ∀ p : Fin M_a, η p q ≠ 0)
    (r : Fin (N * M)) :
    downlinkSubchannelSinrRowL2 N M ρ_d L η β γ ℓ ν q r =
      downlinkSubchannelSinrRowL2Factored N M ρ_d L η β γ ℓ ν q r := by
  rw [downlinkSubchannelSinrRowL2_def, downlinkSubchannelSinrRowL2Factored_def]
  congr 3
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sum_erase_iui_eq_factored (L p) (η p) (β p q) (γ p) (hη p), ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- When $\eta_{pq} \neq 0$ for all access points $p$, `downlinkAchievableRateRowL2` equals
`downlinkAchievableRateRowL2Factored`. -/
theorem downlinkAchievableRateRowL2_eq_factored (N M : ℕ) {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (hη : ∀ p : Fin M_a, η p q ≠ 0) :
    downlinkAchievableRateRowL2 N M ρ_d L η β γ ℓ ν q =
      downlinkAchievableRateRowL2Factored N M ρ_d L η β γ ℓ ν q := by
  rw [downlinkAchievableRateRowL2_def, downlinkAchievableRateRowL2Factored_def]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [downlinkSubchannelSinrRowL2_eq_factored N M ρ_d L η β γ ℓ ν q hη r]

/-- Under nonnegative physical parameters ($\rho_d, \eta, \beta, \gamma \ge 0$), every row-$\ell^2$
subchannel SINR is nonnegative. -/
theorem downlinkSubchannelSinrRowL2_nonneg (N M : ℕ) {M_a K_u : ℕ} {ρ_d : ℝ} (hρ : 0 ≤ ρ_d)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (r : Fin (N * M))
    (hη : ∀ p q', 0 ≤ η p q') (hβ : ∀ p i, 0 ≤ β p q i) (hγ : ∀ p q' j, 0 ≤ γ p q' j) :
    0 ≤ downlinkSubchannelSinrRowL2 N M ρ_d L η β γ ℓ ν q r := by
  rw [downlinkSubchannelSinrRowL2_def]
  refine div_nonneg (mul_nonneg hρ (sq_nonneg _)) ?_
  have hsum : 0 ≤ ∑ p : Fin M_a,
      (η p q * ∑ i : Fin (L p q), β p q i * ∑ j : Fin (L p q),
          γ p q j * (otfsChi N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r +
            otfsKappaRowL2 N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r) +
        ∑ q' ∈ Finset.univ.erase q, ∑ i : Fin (L p q), ∑ j : Fin (L p q'),
          η p q' * β p q i * γ p q' j) := by
    refine Finset.sum_nonneg fun p _ ↦ add_nonneg ?_ ?_
    · refine mul_nonneg (hη p q) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hβ p i) ?_)
      refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hγ p q j) ?_
      exact add_nonneg (otfsChi_nonneg _ _ _ _ _ _ _) (otfsKappaRowL2_nonneg _ _ _ _ _ _ _)
    · refine Finset.sum_nonneg fun q' _ ↦ Finset.sum_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hη p q') (hβ p i)) (hγ p q' j)
  linarith [mul_nonneg hρ hsum]

/-- Under nonnegative physical parameters ($\rho_d, \eta, \beta, \gamma \ge 0$), the exact
row-$\ell^2$ achievable downlink rate is nonnegative. -/
theorem downlinkAchievableRateRowL2_nonneg (N M : ℕ) {M_a K_u : ℕ} {ρ_d : ℝ} (hρ : 0 ≤ ρ_d)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u)
    (hη : ∀ p q', 0 ≤ η p q') (hβ : ∀ p i, 0 ≤ β p q i) (hγ : ∀ p q' j, 0 ≤ γ p q' j) :
    0 ≤ downlinkAchievableRateRowL2 N M ρ_d L η β γ ℓ ν q := by
  rw [downlinkAchievableRateRowL2_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ ↦ ?_)
  exact Real.logb_nonneg (by norm_num)
    (le_add_of_nonneg_right (downlinkSubchannelSinrRowL2_nonneg N M hρ L η β γ ℓ ν q r hη hβ hγ))

/-- **Exact (repaired) probabilistic Theorem 1 — Subchannel SINR**: on a genuine probability space
with mutually independent circularly symmetric complex Gaussian channel estimates, estimation
errors, standard real Gaussian data symbols, and unit-variance complex AWGN, the Bochner-integral
UatF subchannel SINR equals `downlinkSubchannelSinrRowL2`. -/
theorem probDownlinkSubchannelSinr_eq_downlinkSubchannelSinrRowL2 {N M M_a K_u : ℕ} [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ_d : ℝ} {L : Fin M_a → Fin K_u → ℕ} {η : Fin M_a → Fin K_u → ℝ}
    {β γ : ∀ p q, Fin (L p q) → ℝ} {ℓ : ∀ p q, Fin (L p q) → ℕ}
    {ν : ∀ p q, Fin (L p q) → ℝ}
    {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ}
    {s_real : Fin K_u → Fin (N * M) → Ω → ℝ} {w : Fin (N * M) → Ω → ℂ}
    {q : Fin K_u} {r : Fin (N * M)}
    (hρ_d : 0 < ρ_d)
    (hη : ∀ p q', 0 ≤ η p q')
    (hγ_nonneg : ∀ p q' i, 0 ≤ γ p q' i)
    (hγ_le_β : ∀ p q' i, γ p q' i ≤ β p q' i)
    (hh_hat : ∀ p q' i, HasLaw (h_hat p q' i) (complexNormalMeasure (γ p q' i)) P)
    (hε : ∀ p q' i, HasLaw (ε p q' i) (complexNormalMeasure (β p q' i - γ p q' i)) P)
    (hs : ∀ q' r', HasLaw (s_real q' r') (gaussianReal 0 1) P)
    (hw : HasLaw (w r) (complexNormalMeasure 1) P)
    (hindep : iIndepFun (dlRvFamily h_hat ε s_real w) P) :
    probDownlinkSubchannelSinr P ρ_d η
        (fun ω p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
        (fun ω p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q'))
        (fun ω q' r' ↦ (s_real q' r' ω : ℂ)) (fun ω r' ↦ w r' ω) q r =
      downlinkSubchannelSinrRowL2 N M ρ_d L η β γ ℓ ν q r := by
  have hstep := probDownlinkSubchannelSinr_eq_downlinkSinrFromMoments (η := η) (ℓ := ℓ) (ν := ν)
    (q := q) hρ_d hh_hat hε hs hw hindep
  dsimp only at hstep
  rw [hstep]
  have hds := integral_effectiveBeamformingGain_eq_desiredSignalGain η β γ ℓ ν h_hat ε s_real w
    q r (hγ_nonneg · q) (hh_hat · q) (hε · q) hindep
  have hbu := integral_norm_sq_buGain_eq_beamformingUncertaintyVar η β γ ℓ ν h_hat ε s_real w
    q r (hη · q) (hγ_nonneg · q) (hγ_le_β · q) (hh_hat · q) (hε · q) hindep
  have hisi := integral_norm_sq_isiNormalized_eq_rowL2 (ℓ := ℓ) (ν := ν) (r := r) (hη · q)
    (hγ_nonneg · q) (hγ_le_β · q) (hh_hat · q) (hε · q) (hs q) hindep
  have hiui := integral_norm_sq_iuiNormalized_eq_interUserInterferenceVar (ℓ := ℓ) (ν := ν)
    (q := q) (r := r) hη hγ_nonneg hγ_le_β hh_hat hε hs hindep
  rw [hds, hbu, hisi, hiui, ← downlinkSinrFromMoments_eq_downlinkSubchannelSinrRowL2 N M hρ_d]
  rw [downlinkSinrFromMoments_def, downlinkSinrFromMoments_def, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- **Exact (repaired) probabilistic Theorem 1 — Achievable Rate**: on a genuine probability space,
the Bochner-integral UatF achievable downlink rate equals `downlinkAchievableRateRowL2`. -/
theorem probDownlinkAchievableRate_eq_downlinkAchievableRateRowL2 {N M M_a K_u : ℕ} [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ_d : ℝ} {L : Fin M_a → Fin K_u → ℕ} {η : Fin M_a → Fin K_u → ℝ}
    {β γ : ∀ p q, Fin (L p q) → ℝ} {ℓ : ∀ p q, Fin (L p q) → ℕ}
    {ν : ∀ p q, Fin (L p q) → ℝ}
    {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ}
    {s_real : Fin K_u → Fin (N * M) → Ω → ℝ} {w : Fin (N * M) → Ω → ℂ}
    {q : Fin K_u}
    (hρ_d : 0 < ρ_d)
    (hη : ∀ p q', 0 ≤ η p q')
    (hγ_nonneg : ∀ p q' i, 0 ≤ γ p q' i)
    (hγ_le_β : ∀ p q' i, γ p q' i ≤ β p q' i)
    (hh_hat : ∀ p q' i, HasLaw (h_hat p q' i) (complexNormalMeasure (γ p q' i)) P)
    (hε : ∀ p q' i, HasLaw (ε p q' i) (complexNormalMeasure (β p q' i - γ p q' i)) P)
    (hs : ∀ q' r', HasLaw (s_real q' r') (gaussianReal 0 1) P)
    (hw : ∀ r, HasLaw (w r) (complexNormalMeasure 1) P)
    (hindep : iIndepFun (dlRvFamily h_hat ε s_real w) P) :
    probDownlinkAchievableRate P ρ_d η
        (fun ω p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
        (fun ω p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q'))
        (fun ω q' r' ↦ (s_real q' r' ω : ℂ)) (fun ω r' ↦ w r' ω) q =
      downlinkAchievableRateRowL2 N M ρ_d L η β γ ℓ ν q := by
  rw [probDownlinkAchievableRate_def, downlinkAchievableRateFromSinr_def,
    downlinkAchievableRateRowL2_def]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [probDownlinkSubchannelSinr_eq_downlinkSubchannelSinrRowL2 hρ_d hη hγ_nonneg hγ_le_β
    hh_hat hε hs (hw r) hindep]

/-! ### 3. Literal Eq. (23) Formulas Using $\kappa_{pq,ij}(r)$ -/

/-- Literal closed-form delay-Doppler subchannel SINR using the squared row-sum coefficient
$\kappa_{pq,ij}(r)$ (unfactored form), retained for Corollary 1 and comparison. -/
noncomputable def downlinkSubchannelSinrLiteral (N M : ℕ) {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (r : Fin (N * M)) : ℝ :=
  (ρ_d * (∑ p : Fin M_a, ∑ i : Fin (L p q), Real.sqrt (η p q) * γ p q i) ^ 2) /
    (ρ_d * (∑ p : Fin M_a,
      (η p q * ∑ i : Fin (L p q), β p q i * ∑ j : Fin (L p q),
          γ p q j * (otfsChi N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r +
            otfsKappa N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r) +
        ∑ q' ∈ Finset.univ.erase q, ∑ i : Fin (L p q), ∑ j : Fin (L p q'),
          η p q' * β p q i * γ p q' j)) + 1)

/-- Definitional formula for `downlinkSubchannelSinrLiteral`. -/
theorem downlinkSubchannelSinrLiteral_def (N M : ℕ) {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (r : Fin (N * M)) :
    downlinkSubchannelSinrLiteral N M ρ_d L η β γ ℓ ν q r =
      (ρ_d * (∑ p : Fin M_a, ∑ i : Fin (L p q), Real.sqrt (η p q) * γ p q i) ^ 2) /
        (ρ_d * (∑ p : Fin M_a,
          (η p q * ∑ i : Fin (L p q), β p q i * ∑ j : Fin (L p q),
              γ p q j * (otfsChi N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r +
                otfsKappa N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r) +
            ∑ q' ∈ Finset.univ.erase q, ∑ i : Fin (L p q), ∑ j : Fin (L p q'),
              η p q' * β p q i * γ p q' j)) + 1) := by rfl

/-- Literal factored closed-form delay-Doppler subchannel SINR using $\kappa_{pq,ij}(r)$. -/
noncomputable def downlinkSubchannelSinrLiteralFactored (N M : ℕ) {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (r : Fin (N * M)) : ℝ :=
  (ρ_d * (∑ p : Fin M_a, ∑ i : Fin (L p q), Real.sqrt (η p q) * γ p q i) ^ 2) /
    (ρ_d * (∑ p : Fin M_a, η p q * ∑ i : Fin (L p q), β p q i *
      ((∑ j : Fin (L p q), γ p q j *
          (otfsChi N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r +
            otfsKappa N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r)) +
        ∑ q' ∈ Finset.univ.erase q, ∑ j : Fin (L p q'),
          (η p q' / η p q) * γ p q' j)) + 1)

/-- Definitional formula for `downlinkSubchannelSinrLiteralFactored`. -/
theorem downlinkSubchannelSinrLiteralFactored_def (N M : ℕ) {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (r : Fin (N * M)) :
    downlinkSubchannelSinrLiteralFactored N M ρ_d L η β γ ℓ ν q r =
      (ρ_d * (∑ p : Fin M_a, ∑ i : Fin (L p q), Real.sqrt (η p q) * γ p q i) ^ 2) /
        (ρ_d * (∑ p : Fin M_a, η p q * ∑ i : Fin (L p q), β p q i *
          ((∑ j : Fin (L p q), γ p q j *
              (otfsChi N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r +
                otfsKappa N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r)) +
            ∑ q' ∈ Finset.univ.erase q, ∑ j : Fin (L p q'),
              (η p q' / η p q) * γ p q' j)) + 1) := by rfl

/-- Literal achievable downlink rate $R_{d,q}$ using $\kappa_{pq,ij}(r)$ (unfactored form). -/
noncomputable def downlinkAchievableRateLiteral (N M : ℕ) {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) : ℝ :=
  (1 / ((N * M : ℕ) : ℝ)) *
    ∑ r : Fin (N * M), Real.logb 2 (1 + downlinkSubchannelSinrLiteral N M ρ_d L η β γ ℓ ν q r)

/-- Definitional formula for `downlinkAchievableRateLiteral`. -/
theorem downlinkAchievableRateLiteral_def (N M : ℕ) {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) :
    downlinkAchievableRateLiteral N M ρ_d L η β γ ℓ ν q =
      (1 / ((N * M : ℕ) : ℝ)) *
        ∑ r : Fin (N * M),
          Real.logb 2 (1 + downlinkSubchannelSinrLiteral N M ρ_d L η β γ ℓ ν q r) := by rfl

/-- Literal achievable downlink rate $R_{d,q}$ using $\kappa_{pq,ij}(r)$ in factored form. -/
noncomputable def downlinkAchievableRateLiteralFactored (N M : ℕ) {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) : ℝ :=
  (1 / ((N * M : ℕ) : ℝ)) *
    ∑ r : Fin (N * M),
      Real.logb 2 (1 + downlinkSubchannelSinrLiteralFactored N M ρ_d L η β γ ℓ ν q r)

/-- Definitional formula for `downlinkAchievableRateLiteralFactored`. -/
theorem downlinkAchievableRateLiteralFactored_def (N M : ℕ) {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) :
    downlinkAchievableRateLiteralFactored N M ρ_d L η β γ ℓ ν q =
      (1 / ((N * M : ℕ) : ℝ)) *
        ∑ r : Fin (N * M),
          Real.logb 2 (1 + downlinkSubchannelSinrLiteralFactored N M ρ_d L η β γ ℓ ν q r) := by
  rfl

/-- Algebraic combination of `beamformingUncertaintyVar` and `interSymbolInterferenceVarLiteral`
into the $\chi_{pq,ij}(r) + \kappa_{pq,ij}(r)$ sum. -/
theorem beamformingUncertaintyVar_add_interSymbolInterferenceVarLiteral (N M : ℕ) [NeZero N]
    {M_a K_u : ℕ} (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (r : Fin (N * M)) :
    beamformingUncertaintyVar N M L η β γ ℓ ν q r +
        interSymbolInterferenceVarLiteral N M L η β γ ℓ ν q r =
      ∑ p : Fin M_a, η p q * ∑ i : Fin (L p q), β p q i * ∑ j : Fin (L p q),
        γ p q j * (otfsChi N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r +
          otfsKappa N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r) := by
  rw [beamformingUncertaintyVar_eq_sum_otfsChi, interSymbolInterferenceVarLiteral_eq_sum_otfsKappa,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Algebraic SINR substitution using `interSymbolInterferenceVarLiteral` when $\rho_d \neq 0$. -/
theorem downlinkSinrFromMoments_eq_downlinkSubchannelSinrLiteral (N M : ℕ) [NeZero N]
    {M_a K_u : ℕ} {ρ_d : ℝ} (hρ : ρ_d ≠ 0) (L : Fin M_a → Fin K_u → ℕ)
    (η : Fin M_a → Fin K_u → ℝ) (β γ : ∀ p q, Fin (L p q) → ℝ)
    (ℓ : ∀ p q, Fin (L p q) → ℕ) (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u)
    (r : Fin (N * M)) :
    downlinkSinrFromMoments ρ_d (desiredSignalGain L η γ q)
        (beamformingUncertaintyVar N M L η β γ ℓ ν q r)
        (interSymbolInterferenceVarLiteral N M L η β γ ℓ ν q r)
        (interUserInterferenceVar L η β γ q) =
      downlinkSubchannelSinrLiteral N M ρ_d L η β γ ℓ ν q r := by
  rw [downlinkSinrFromMoments_def, beamformingUncertaintyVar_add_interSymbolInterferenceVarLiteral,
    desiredSignalGain_def, interUserInterferenceVar_def, downlinkSubchannelSinrLiteral_def,
    ← Finset.sum_add_distrib]
  have hmul := mul_div_mul_left
    ((∑ p : Fin M_a, ∑ i : Fin (L p q), Real.sqrt (η p q) * γ p q i) ^ 2)
    ((∑ p : Fin M_a,
      (η p q * ∑ i : Fin (L p q), β p q i * ∑ j : Fin (L p q),
          γ p q j * (otfsChi N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r +
            otfsKappa N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r) +
        ∑ q' ∈ Finset.univ.erase q, ∑ i : Fin (L p q), ∑ j : Fin (L p q'),
          η p q' * β p q i * γ p q' j)) + 1 / ρ_d) hρ
  rw [← hmul]
  congr 1
  rw [mul_add, mul_one_div_cancel hρ]

/-- Substituting the literal ISI variance into `downlinkAchievableRateFromSinr` yields
`downlinkAchievableRateLiteral` for $\rho_d \neq 0$. -/
theorem downlinkAchievableRateFromSinr_eq_downlinkAchievableRateLiteral (N M : ℕ) [NeZero N]
    {M_a K_u : ℕ} {ρ_d : ℝ} (hρ : ρ_d ≠ 0) (L : Fin M_a → Fin K_u → ℕ)
    (η : Fin M_a → Fin K_u → ℝ) (β γ : ∀ p q, Fin (L p q) → ℝ)
    (ℓ : ∀ p q, Fin (L p q) → ℕ) (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) :
    downlinkAchievableRateFromSinr N M (fun r ↦
        downlinkSinrFromMoments ρ_d (desiredSignalGain L η γ q)
          (beamformingUncertaintyVar N M L η β γ ℓ ν q r)
          (interSymbolInterferenceVarLiteral N M L η β γ ℓ ν q r)
          (interUserInterferenceVar L η β γ q)) =
      downlinkAchievableRateLiteral N M ρ_d L η β γ ℓ ν q := by
  rw [downlinkAchievableRateFromSinr_def, downlinkAchievableRateLiteral_def]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [downlinkSinrFromMoments_eq_downlinkSubchannelSinrLiteral N M hρ]

/-- When $\eta_{pq} \neq 0$ for all access points $p$, `downlinkSubchannelSinrLiteral` equals
`downlinkSubchannelSinrLiteralFactored`. -/
theorem downlinkSubchannelSinrLiteral_eq_factored (N M : ℕ) {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (hη : ∀ p : Fin M_a, η p q ≠ 0)
    (r : Fin (N * M)) :
    downlinkSubchannelSinrLiteral N M ρ_d L η β γ ℓ ν q r =
      downlinkSubchannelSinrLiteralFactored N M ρ_d L η β γ ℓ ν q r := by
  rw [downlinkSubchannelSinrLiteral_def, downlinkSubchannelSinrLiteralFactored_def]
  congr 3
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sum_erase_iui_eq_factored (L p) (η p) (β p q) (γ p) (hη p), ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- When $\eta_{pq} \neq 0$ for all access points $p$, `downlinkAchievableRateLiteral` equals
`downlinkAchievableRateLiteralFactored`. -/
theorem downlinkAchievableRateLiteral_eq_factored (N M : ℕ) {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (hη : ∀ p : Fin M_a, η p q ≠ 0) :
    downlinkAchievableRateLiteral N M ρ_d L η β γ ℓ ν q =
      downlinkAchievableRateLiteralFactored N M ρ_d L η β γ ℓ ν q := by
  rw [downlinkAchievableRateLiteral_def, downlinkAchievableRateLiteralFactored_def]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [downlinkSubchannelSinrLiteral_eq_factored N M ρ_d L η β γ ℓ ν q hη r]

/-- Under nonnegative physical parameters ($\rho_d, \eta, \beta, \gamma \ge 0$), every literal
subchannel SINR is nonnegative. -/
theorem downlinkSubchannelSinrLiteral_nonneg (N M : ℕ) {M_a K_u : ℕ} {ρ_d : ℝ} (hρ : 0 ≤ ρ_d)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (r : Fin (N * M))
    (hη : ∀ p q', 0 ≤ η p q') (hβ : ∀ p i, 0 ≤ β p q i) (hγ : ∀ p q' j, 0 ≤ γ p q' j) :
    0 ≤ downlinkSubchannelSinrLiteral N M ρ_d L η β γ ℓ ν q r := by
  rw [downlinkSubchannelSinrLiteral_def]
  refine div_nonneg (mul_nonneg hρ (sq_nonneg _)) ?_
  have hsum : 0 ≤ ∑ p : Fin M_a,
      (η p q * ∑ i : Fin (L p q), β p q i * ∑ j : Fin (L p q),
          γ p q j * (otfsChi N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r +
            otfsKappa N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r) +
        ∑ q' ∈ Finset.univ.erase q, ∑ i : Fin (L p q), ∑ j : Fin (L p q'),
          η p q' * β p q i * γ p q' j) := by
    refine Finset.sum_nonneg fun p _ ↦ add_nonneg ?_ ?_
    · refine mul_nonneg (hη p q) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hβ p i) ?_)
      refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hγ p q j) ?_
      exact add_nonneg (otfsChi_nonneg _ _ _ _ _ _ _) (otfsKappa_nonneg _ _ _ _ _ _ _)
    · refine Finset.sum_nonneg fun q' _ ↦ Finset.sum_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hη p q') (hβ p i)) (hγ p q' j)
  linarith [mul_nonneg hρ hsum]

/-- Under nonnegative physical parameters ($\rho_d, \eta, \beta, \gamma \ge 0$), the literal
achievable downlink rate is nonnegative. -/
theorem downlinkAchievableRateLiteral_nonneg (N M : ℕ) {M_a K_u : ℕ} {ρ_d : ℝ} (hρ : 0 ≤ ρ_d)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u)
    (hη : ∀ p q', 0 ≤ η p q') (hβ : ∀ p i, 0 ≤ β p q i) (hγ : ∀ p q' j, 0 ≤ γ p q' j) :
    0 ≤ downlinkAchievableRateLiteral N M ρ_d L η β γ ℓ ν q := by
  rw [downlinkAchievableRateLiteral_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ ↦ ?_)
  exact Real.logb_nonneg (by norm_num)
    (le_add_of_nonneg_right (downlinkSubchannelSinrLiteral_nonneg N M hρ L η β γ ℓ ν q r hη hβ hγ))

/-! ### 4. Delay/Doppler-Independent Closed Form, Corollary 1, and Remark 1 -/

/-- Subchannel-independent closed-form downlink SINR for user $q$ (unfactored form). -/
noncomputable def downlinkSinrDistinctDelays {M_a K_u : ℕ} (ρ_d : ℝ) (L : Fin M_a → Fin K_u → ℕ)
    (η : Fin M_a → Fin K_u → ℝ) (β γ : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) : ℝ :=
  (ρ_d * (∑ p : Fin M_a, ∑ i : Fin (L p q), Real.sqrt (η p q) * γ p q i) ^ 2) /
    (ρ_d * (∑ p : Fin M_a,
      (η p q * ∑ i : Fin (L p q), β p q i * (∑ j : Fin (L p q), γ p q j) +
        ∑ q' ∈ Finset.univ.erase q, ∑ i : Fin (L p q), ∑ j : Fin (L p q'),
          η p q' * β p q i * γ p q' j)) + 1)

/-- Definitional formula for `downlinkSinrDistinctDelays`. -/
theorem downlinkSinrDistinctDelays_def {M_a K_u : ℕ} (ρ_d : ℝ) (L : Fin M_a → Fin K_u → ℕ)
    (η : Fin M_a → Fin K_u → ℝ) (β γ : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) :
    downlinkSinrDistinctDelays ρ_d L η β γ q =
      (ρ_d * (∑ p : Fin M_a, ∑ i : Fin (L p q), Real.sqrt (η p q) * γ p q i) ^ 2) /
        (ρ_d * (∑ p : Fin M_a,
          (η p q * ∑ i : Fin (L p q), β p q i * (∑ j : Fin (L p q), γ p q j) +
            ∑ q' ∈ Finset.univ.erase q, ∑ i : Fin (L p q), ∑ j : Fin (L p q'),
              η p q' * β p q i * γ p q' j)) + 1) := by rfl

/-- Subchannel-independent closed-form downlink SINR for user $q$ in factored form, dividing the
inter-user interference terms by $\eta_{pq}$. -/
noncomputable def downlinkSinrDistinctDelaysFactored {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) : ℝ :=
  (ρ_d * (∑ p : Fin M_a, ∑ i : Fin (L p q), Real.sqrt (η p q) * γ p q i) ^ 2) /
    (ρ_d * (∑ p : Fin M_a, η p q * ∑ i : Fin (L p q), β p q i *
      ((∑ j : Fin (L p q), γ p q j) +
        ∑ q' ∈ Finset.univ.erase q, ∑ j : Fin (L p q'), (η p q' / η p q) * γ p q' j)) + 1)

/-- Definitional formula for `downlinkSinrDistinctDelaysFactored`. -/
theorem downlinkSinrDistinctDelaysFactored_def {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) :
    downlinkSinrDistinctDelaysFactored ρ_d L η β γ q =
      (ρ_d * (∑ p : Fin M_a, ∑ i : Fin (L p q), Real.sqrt (η p q) * γ p q i) ^ 2) /
        (ρ_d * (∑ p : Fin M_a, η p q * ∑ i : Fin (L p q), β p q i *
          ((∑ j : Fin (L p q), γ p q j) +
            ∑ q' ∈ Finset.univ.erase q, ∑ j : Fin (L p q'),
              (η p q' / η p q) * γ p q' j)) + 1) := by rfl

/-- Delay/Doppler-independent closed-form achievable downlink rate $R_{d,q}$ (unfactored form). -/
noncomputable def downlinkAchievableRateDistinctDelays {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) : ℝ :=
  Real.logb 2 (1 + downlinkSinrDistinctDelays ρ_d L η β γ q)

/-- Definitional formula for `downlinkAchievableRateDistinctDelays`. -/
theorem downlinkAchievableRateDistinctDelays_def {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) :
    downlinkAchievableRateDistinctDelays ρ_d L η β γ q =
      Real.logb 2 (1 + downlinkSinrDistinctDelays ρ_d L η β γ q) := by rfl

/-- Delay/Doppler-independent closed-form achievable downlink rate $R_{d,q}$ in factored form. -/
noncomputable def downlinkAchievableRateDistinctDelaysFactored {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) : ℝ :=
  Real.logb 2 (1 + downlinkSinrDistinctDelaysFactored ρ_d L η β γ q)

/-- Definitional formula for `downlinkAchievableRateDistinctDelaysFactored`. -/
theorem downlinkAchievableRateDistinctDelaysFactored_def {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) :
    downlinkAchievableRateDistinctDelaysFactored ρ_d L η β γ q =
      Real.logb 2 (1 + downlinkSinrDistinctDelaysFactored ρ_d L η β γ q) := by rfl

/-- When $\eta_{pq} \neq 0$ for all access points $p$, `downlinkSinrDistinctDelays` equals
`downlinkSinrDistinctDelaysFactored`. -/
theorem downlinkSinrDistinctDelays_eq_factored {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (hη : ∀ p : Fin M_a, η p q ≠ 0) :
    downlinkSinrDistinctDelays ρ_d L η β γ q =
      downlinkSinrDistinctDelaysFactored ρ_d L η β γ q := by
  rw [downlinkSinrDistinctDelays_def, downlinkSinrDistinctDelaysFactored_def]
  congr 3
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sum_erase_iui_eq_factored (L p) (η p) (β p q) (γ p) (hη p), ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- When $\eta_{pq} \neq 0$ for all access points $p$, `downlinkAchievableRateDistinctDelays` equals
`downlinkAchievableRateDistinctDelaysFactored`. -/
theorem downlinkAchievableRateDistinctDelays_eq_factored {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (hη : ∀ p : Fin M_a, η p q ≠ 0) :
    downlinkAchievableRateDistinctDelays ρ_d L η β γ q =
      downlinkAchievableRateDistinctDelaysFactored ρ_d L η β γ q := by
  rw [downlinkAchievableRateDistinctDelays_def, downlinkAchievableRateDistinctDelaysFactored_def,
    downlinkSinrDistinctDelays_eq_factored ρ_d L η β γ q hη]

/-- Under nonnegative physical parameters ($\rho_d, \eta, \beta, \gamma \ge 0$), the closed-form
subchannel-independent SINR `downlinkSinrDistinctDelays` is nonnegative. -/
theorem downlinkSinrDistinctDelays_nonneg {M_a K_u : ℕ} {ρ_d : ℝ} (hρ : 0 ≤ ρ_d)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u)
    (hη : ∀ p q', 0 ≤ η p q') (hβ : ∀ p i, 0 ≤ β p q i) (hγ : ∀ p q' j, 0 ≤ γ p q' j) :
    0 ≤ downlinkSinrDistinctDelays ρ_d L η β γ q := by
  rw [downlinkSinrDistinctDelays_def]
  refine div_nonneg (mul_nonneg hρ (sq_nonneg _)) ?_
  have hsum : 0 ≤ ∑ p : Fin M_a,
      (η p q * ∑ i : Fin (L p q), β p q i * (∑ j : Fin (L p q), γ p q j) +
        ∑ q' ∈ Finset.univ.erase q, ∑ i : Fin (L p q), ∑ j : Fin (L p q'),
          η p q' * β p q i * γ p q' j) := by
    refine Finset.sum_nonneg fun p _ ↦ add_nonneg ?_ ?_
    · exact mul_nonneg (hη p q) (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hβ p i) (Finset.sum_nonneg fun j _ ↦ hγ p q j))
    · exact Finset.sum_nonneg fun q' _ ↦ Finset.sum_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hη p q') (hβ p i)) (hγ p q' j)
  linarith [mul_nonneg hρ hsum]

/-- Under nonnegative physical parameters ($\rho_d, \eta, \beta, \gamma \ge 0$), the closed-form
achievable rate `downlinkAchievableRateDistinctDelays` is nonnegative. -/
theorem downlinkAchievableRateDistinctDelays_nonneg {M_a K_u : ℕ} {ρ_d : ℝ} (hρ : 0 ≤ ρ_d)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u)
    (hη : ∀ p q', 0 ≤ η p q') (hβ : ∀ p i, 0 ≤ β p q i) (hγ : ∀ p q' j, 0 ≤ γ p q' j) :
    0 ≤ downlinkAchievableRateDistinctDelays ρ_d L η β γ q := by
  rw [downlinkAchievableRateDistinctDelays_def]
  exact Real.logb_nonneg (by norm_num)
    (le_add_of_nonneg_right (downlinkSinrDistinctDelays_nonneg hρ L η β γ q hη hβ hγ))

/-- Unconditional subchannel collapse of the exact row-$\ell^2$ SINR: because
$\chi_{pq,ij}(r) + \tilde{\kappa}_{pq,ij}(r) = 1$ for every pair of paths $(i, j)$,
`downlinkSubchannelSinrRowL2` equals `downlinkSinrDistinctDelays` without any distinct-delay
assumption. -/
theorem downlinkSubchannelSinrRowL2_eq_distinctDelays (N M : ℕ) [NeZero N] {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (r : Fin (N * M)) :
    downlinkSubchannelSinrRowL2 N M ρ_d L η β γ ℓ ν q r =
      downlinkSinrDistinctDelays ρ_d L η β γ q := by
  rw [downlinkSubchannelSinrRowL2_def, downlinkSinrDistinctDelays_def]
  congr 3
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [otfsChi_add_otfsKappaRowL2_eq_one, mul_one]

/-- Unconditional rate collapse of the exact row-$\ell^2$ achievable downlink rate: for $N, M > 0$,
`downlinkAchievableRateRowL2` equals `downlinkAchievableRateDistinctDelays` for arbitrary delay
and Doppler parameters. -/
theorem downlinkAchievableRateRowL2_eq_distinctDelays (N M : ℕ) [NeZero N] [NeZero M]
    {M_a K_u : ℕ} (ρ_d : ℝ) (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) :
    downlinkAchievableRateRowL2 N M ρ_d L η β γ ℓ ν q =
      downlinkAchievableRateDistinctDelays ρ_d L η β γ q := by
  have : NeZero (N * M) := NeZero.mul
  have hNM : ((N * M : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N * M))
  rw [downlinkAchievableRateRowL2_def, downlinkAchievableRateDistinctDelays_def]
  have hsum :
      (∑ r : Fin (N * M),
          Real.logb 2 (1 + downlinkSubchannelSinrRowL2 N M ρ_d L η β γ ℓ ν q r)) =
        ∑ _r : Fin (N * M), Real.logb 2 (1 + downlinkSinrDistinctDelays ρ_d L η β γ q) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [downlinkSubchannelSinrRowL2_eq_distinctDelays]
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    one_div_mul_cancel hNM, one_mul]

/-- **Unconditional probabilistic collapse of the UatF achievable rate**: even without distinct path
delays, the genuine Bochner-integral UatF achievable downlink rate equals the delay/Doppler-
independent closed form `downlinkAchievableRateDistinctDelays`. -/
theorem probDownlinkAchievableRate_eq_downlinkAchievableRateDistinctDelays {N M M_a K_u : ℕ}
    [NeZero N] [NeZero M] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ_d : ℝ} {L : Fin M_a → Fin K_u → ℕ} {η : Fin M_a → Fin K_u → ℝ}
    {β γ : ∀ p q, Fin (L p q) → ℝ} {ℓ : ∀ p q, Fin (L p q) → ℕ}
    {ν : ∀ p q, Fin (L p q) → ℝ}
    {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ}
    {s_real : Fin K_u → Fin (N * M) → Ω → ℝ} {w : Fin (N * M) → Ω → ℂ}
    {q : Fin K_u}
    (hρ_d : 0 < ρ_d)
    (hη : ∀ p q', 0 ≤ η p q')
    (hγ_nonneg : ∀ p q' i, 0 ≤ γ p q' i)
    (hγ_le_β : ∀ p q' i, γ p q' i ≤ β p q' i)
    (hh_hat : ∀ p q' i, HasLaw (h_hat p q' i) (complexNormalMeasure (γ p q' i)) P)
    (hε : ∀ p q' i, HasLaw (ε p q' i) (complexNormalMeasure (β p q' i - γ p q' i)) P)
    (hs : ∀ q' r', HasLaw (s_real q' r') (gaussianReal 0 1) P)
    (hw : ∀ r, HasLaw (w r) (complexNormalMeasure 1) P)
    (hindep : iIndepFun (dlRvFamily h_hat ε s_real w) P) :
    probDownlinkAchievableRate P ρ_d η
        (fun ω p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
        (fun ω p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q'))
        (fun ω q' r' ↦ (s_real q' r' ω : ℂ)) (fun ω r' ↦ w r' ω) q =
      downlinkAchievableRateDistinctDelays ρ_d L η β γ q := by
  rw [probDownlinkAchievableRate_eq_downlinkAchievableRateRowL2 hρ_d hη hγ_nonneg hγ_le_β
    hh_hat hε hs hw hindep, downlinkAchievableRateRowL2_eq_distinctDelays]

/-- Factored version of the unconditional probabilistic collapse when $\eta_{pq} \neq 0$ for all
access points $p$. -/
theorem probDownlinkAchievableRate_eq_downlinkAchievableRateDistinctDelaysFactored
    {N M M_a K_u : ℕ} [NeZero N] [NeZero M] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {ρ_d : ℝ} {L : Fin M_a → Fin K_u → ℕ} {η : Fin M_a → Fin K_u → ℝ}
    {β γ : ∀ p q, Fin (L p q) → ℝ} {ℓ : ∀ p q, Fin (L p q) → ℕ}
    {ν : ∀ p q, Fin (L p q) → ℝ}
    {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ}
    {s_real : Fin K_u → Fin (N * M) → Ω → ℝ} {w : Fin (N * M) → Ω → ℂ}
    {q : Fin K_u}
    (hρ_d : 0 < ρ_d)
    (hη : ∀ p q', 0 ≤ η p q') (hη_ne : ∀ p : Fin M_a, η p q ≠ 0)
    (hγ_nonneg : ∀ p q' i, 0 ≤ γ p q' i)
    (hγ_le_β : ∀ p q' i, γ p q' i ≤ β p q' i)
    (hh_hat : ∀ p q' i, HasLaw (h_hat p q' i) (complexNormalMeasure (γ p q' i)) P)
    (hε : ∀ p q' i, HasLaw (ε p q' i) (complexNormalMeasure (β p q' i - γ p q' i)) P)
    (hs : ∀ q' r', HasLaw (s_real q' r') (gaussianReal 0 1) P)
    (hw : ∀ r, HasLaw (w r) (complexNormalMeasure 1) P)
    (hindep : iIndepFun (dlRvFamily h_hat ε s_real w) P) :
    probDownlinkAchievableRate P ρ_d η
        (fun ω p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
        (fun ω p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q'))
        (fun ω q' r' ↦ (s_real q' r' ω : ℂ)) (fun ω r' ↦ w r' ω) q =
      downlinkAchievableRateDistinctDelaysFactored ρ_d L η β γ q := by
  rw [probDownlinkAchievableRate_eq_downlinkAchievableRateDistinctDelays hρ_d hη hγ_nonneg
    hγ_le_β hh_hat hε hs hw hindep, downlinkAchievableRateDistinctDelays_eq_factored ρ_d L η β γ q
    hη_ne]

/-- Subchannel SINR reduction for the literal formula under pairwise distinct path delays modulo
$M$: every subchannel SINR becomes independent of $r$ and equals `downlinkSinrDistinctDelays`. -/
theorem downlinkSubchannelSinrLiteral_eq_distinctDelays (N M : ℕ) [NeZero N] [NeZero M]
    {M_a K_u : ℕ} (ρ_d : ℝ) (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u)
    (hℓ : ∀ p : Fin M_a, ∀ i j : Fin (L p q), i ≠ j → (ℓ p q i : ZMod M) ≠ (ℓ p q j : ZMod M))
    (r : Fin (N * M)) :
    downlinkSubchannelSinrLiteral N M ρ_d L η β γ ℓ ν q r =
      downlinkSinrDistinctDelays ρ_d L η β γ q := by
  rw [downlinkSubchannelSinrLiteral_def, downlinkSinrDistinctDelays_def]
  congr 3
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [otfsChi_add_otfsKappa_eq_one_of_pairwise_ne_delay (ℓ p q) (ν p q) (hℓ p) i j r, mul_one]

/-- Factored subchannel SINR reduction for the literal formula under pairwise distinct path delays
modulo $M$. -/
theorem downlinkSubchannelSinrLiteralFactored_eq_distinctDelaysFactored (N M : ℕ) [NeZero N]
    [NeZero M] {M_a K_u : ℕ} (ρ_d : ℝ) (L : Fin M_a → Fin K_u → ℕ)
    (η : Fin M_a → Fin K_u → ℝ) (β γ : ∀ p q, Fin (L p q) → ℝ)
    (ℓ : ∀ p q, Fin (L p q) → ℕ) (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u)
    (hℓ : ∀ p : Fin M_a, ∀ i j : Fin (L p q), i ≠ j → (ℓ p q i : ZMod M) ≠ (ℓ p q j : ZMod M))
    (r : Fin (N * M)) :
    downlinkSubchannelSinrLiteralFactored N M ρ_d L η β γ ℓ ν q r =
      downlinkSinrDistinctDelaysFactored ρ_d L η β γ q := by
  rw [downlinkSubchannelSinrLiteralFactored_def, downlinkSinrDistinctDelaysFactored_def]
  congr 3
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [otfsChi_add_otfsKappa_eq_one_of_pairwise_ne_delay (ℓ p q) (ν p q) (hℓ p) i j r, mul_one]

/-- **Corollary 1 (unfactored form)**: under pairwise distinct path delays modulo $M$, the literal
achievable downlink rate `downlinkAchievableRateLiteral` reduces to
`downlinkAchievableRateDistinctDelays`. -/
theorem downlinkAchievableRateLiteral_eq_distinctDelays (N M : ℕ) [NeZero N] [NeZero M]
    {M_a K_u : ℕ} (ρ_d : ℝ) (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u)
    (hℓ : ∀ p : Fin M_a, ∀ i j : Fin (L p q), i ≠ j → (ℓ p q i : ZMod M) ≠ (ℓ p q j : ZMod M)) :
    downlinkAchievableRateLiteral N M ρ_d L η β γ ℓ ν q =
      downlinkAchievableRateDistinctDelays ρ_d L η β γ q := by
  have : NeZero (N * M) := NeZero.mul
  have hNM : ((N * M : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N * M))
  rw [downlinkAchievableRateLiteral_def, downlinkAchievableRateDistinctDelays_def]
  have hsum :
      (∑ r : Fin (N * M),
          Real.logb 2 (1 + downlinkSubchannelSinrLiteral N M ρ_d L η β γ ℓ ν q r)) =
        ∑ _r : Fin (N * M), Real.logb 2 (1 + downlinkSinrDistinctDelays ρ_d L η β γ q) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [downlinkSubchannelSinrLiteral_eq_distinctDelays N M ρ_d L η β γ ℓ ν q hℓ r]
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    one_div_mul_cancel hNM, one_mul]

/-- **Corollary 1 (factored form)**: under pairwise distinct path delays modulo $M$, the literal
factored achievable downlink rate `downlinkAchievableRateLiteralFactored` reduces to
`downlinkAchievableRateDistinctDelaysFactored`. -/
theorem downlinkAchievableRateLiteralFactored_eq_distinctDelaysFactored (N M : ℕ) [NeZero N]
    [NeZero M] {M_a K_u : ℕ} (ρ_d : ℝ) (L : Fin M_a → Fin K_u → ℕ)
    (η : Fin M_a → Fin K_u → ℝ) (β γ : ∀ p q, Fin (L p q) → ℝ)
    (ℓ : ∀ p q, Fin (L p q) → ℕ) (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u)
    (hℓ : ∀ p : Fin M_a, ∀ i j : Fin (L p q), i ≠ j → (ℓ p q i : ZMod M) ≠ (ℓ p q j : ZMod M)) :
    downlinkAchievableRateLiteralFactored N M ρ_d L η β γ ℓ ν q =
      downlinkAchievableRateDistinctDelaysFactored ρ_d L η β γ q := by
  have : NeZero (N * M) := NeZero.mul
  have hNM : ((N * M : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N * M))
  rw [downlinkAchievableRateLiteralFactored_def, downlinkAchievableRateDistinctDelaysFactored_def]
  have hsum :
      (∑ r : Fin (N * M),
          Real.logb 2 (1 + downlinkSubchannelSinrLiteralFactored N M ρ_d L η β γ ℓ ν q r)) =
        ∑ _r : Fin (N * M),
          Real.logb 2 (1 + downlinkSinrDistinctDelaysFactored ρ_d L η β γ q) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [downlinkSubchannelSinrLiteralFactored_eq_distinctDelaysFactored N M ρ_d L η β γ ℓ ν q hℓ r]
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    one_div_mul_cancel hNM, one_mul]

/-- Corollary 1 specialized to injective delay taps strictly below $M$ ($\ell_{pq,i} < M$). -/
theorem downlinkAchievableRateLiteral_eq_distinctDelays_of_lt (N M : ℕ) [NeZero N] [NeZero M]
    {M_a K_u : ℕ} (ρ_d : ℝ) (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u)
    (h_lt : ∀ p : Fin M_a, ∀ i : Fin (L p q), ℓ p q i < M)
    (h_inj : ∀ p : Fin M_a, Function.Injective (ℓ p q)) :
    downlinkAchievableRateLiteral N M ρ_d L η β γ ℓ ν q =
      downlinkAchievableRateDistinctDelays ρ_d L η β γ q := by
  refine downlinkAchievableRateLiteral_eq_distinctDelays N M ρ_d L η β γ ℓ ν q
    fun p i j hij hcast ↦ ?_
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (h_lt p i), ZMod.val_natCast_of_lt (h_lt p j)] at hval
  exact hij (h_inj p hval)

/-- Under Corollary 1's pairwise distinct-delay hypothesis modulo $M$, the literal formula
`downlinkAchievableRateLiteral` agrees verbatim with the true probabilistic Bochner-integral UatF
achievable rate `probDownlinkAchievableRate`. -/
theorem probDownlinkAchievableRate_eq_downlinkAchievableRateLiteral_of_distinctDelays
    {N M M_a K_u : ℕ} [NeZero N] [NeZero M] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {ρ_d : ℝ} {L : Fin M_a → Fin K_u → ℕ} {η : Fin M_a → Fin K_u → ℝ}
    {β γ : ∀ p q, Fin (L p q) → ℝ} {ℓ : ∀ p q, Fin (L p q) → ℕ}
    {ν : ∀ p q, Fin (L p q) → ℝ}
    {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ}
    {s_real : Fin K_u → Fin (N * M) → Ω → ℝ} {w : Fin (N * M) → Ω → ℂ}
    {q : Fin K_u}
    (hρ_d : 0 < ρ_d)
    (hη : ∀ p q', 0 ≤ η p q')
    (hγ_nonneg : ∀ p q' i, 0 ≤ γ p q' i)
    (hγ_le_β : ∀ p q' i, γ p q' i ≤ β p q' i)
    (hh_hat : ∀ p q' i, HasLaw (h_hat p q' i) (complexNormalMeasure (γ p q' i)) P)
    (hε : ∀ p q' i, HasLaw (ε p q' i) (complexNormalMeasure (β p q' i - γ p q' i)) P)
    (hs : ∀ q' r', HasLaw (s_real q' r') (gaussianReal 0 1) P)
    (hw : ∀ r, HasLaw (w r) (complexNormalMeasure 1) P)
    (hindep : iIndepFun (dlRvFamily h_hat ε s_real w) P)
    (hℓ : ∀ p : Fin M_a, ∀ i j : Fin (L p q), i ≠ j → (ℓ p q i : ZMod M) ≠ (ℓ p q j : ZMod M)) :
    probDownlinkAchievableRate P ρ_d η
        (fun ω p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
        (fun ω p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q'))
        (fun ω q' r' ↦ (s_real q' r' ω : ℂ)) (fun ω r' ↦ w r' ω) q =
      downlinkAchievableRateLiteral N M ρ_d L η β γ ℓ ν q := by
  rw [probDownlinkAchievableRate_eq_downlinkAchievableRateDistinctDelays hρ_d hη hγ_nonneg
    hγ_le_β hh_hat hε hs hw hindep,
    downlinkAchievableRateLiteral_eq_distinctDelays N M ρ_d L η β γ ℓ ν q hℓ]

/-- **Remark 1 (unconditional delay and Doppler invariance for exact UatF rate)**: for $N, M > 0$,
the exact row-$\ell^2$ achievable downlink rate is completely invariant under changing the path
delay taps $\ell$ and total Doppler shifts $\nu$ to any $(\ell', \nu')$. -/
theorem downlinkAchievableRateRowL2_invariant (N M : ℕ) [NeZero N] [NeZero M] {M_a K_u : ℕ}
    (ρ_d : ℝ) (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ)
    (ℓ ℓ' : ∀ p q, Fin (L p q) → ℕ) (ν ν' : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) :
    downlinkAchievableRateRowL2 N M ρ_d L η β γ ℓ ν q =
      downlinkAchievableRateRowL2 N M ρ_d L η β γ ℓ' ν' q := by
  rw [downlinkAchievableRateRowL2_eq_distinctDelays, downlinkAchievableRateRowL2_eq_distinctDelays]

/-- **Remark 1 (delay and Doppler invariance for the literal formula)**: under pairwise distinct
path delays modulo $M$, `downlinkAchievableRateLiteral` is invariant under changing $(\ell, \nu)$
to any other distinct-delay profile $(\ell', \nu')$. -/
theorem downlinkAchievableRateLiteral_invariant_of_distinctDelays (N M : ℕ) [NeZero N] [NeZero M]
    {M_a K_u : ℕ} (ρ_d : ℝ) (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ)
    (ℓ ℓ' : ∀ p q, Fin (L p q) → ℕ) (ν ν' : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u)
    (hℓ : ∀ p : Fin M_a, ∀ i j : Fin (L p q), i ≠ j → (ℓ p q i : ZMod M) ≠ (ℓ p q j : ZMod M))
    (hℓ' : ∀ p : Fin M_a, ∀ i j : Fin (L p q), i ≠ j → (ℓ' p q i : ZMod M) ≠ (ℓ' p q j : ZMod M)) :
    downlinkAchievableRateLiteral N M ρ_d L η β γ ℓ ν q =
      downlinkAchievableRateLiteral N M ρ_d L η β γ ℓ' ν' q := by
  rw [downlinkAchievableRateLiteral_eq_distinctDelays N M ρ_d L η β γ ℓ ν q hℓ,
    downlinkAchievableRateLiteral_eq_distinctDelays N M ρ_d L η β γ ℓ' ν' q hℓ']

/-! ### 5. Equal Power Control Connections -/

/-- Under equal power control $\eta_{pq} = (\sum_{q',i} \gamma_{pq',i})^{-1}$, the normalized AP
downlink transmit power equals $1$ whenever the total channel estimate variance is positive. -/
theorem apDownlinkNormalizedPower_equalPowerControl {K_u : ℕ} (L_p : Fin K_u → ℕ)
    (γ_p : ∀ q : Fin K_u, Fin (L_p q) → ℝ)
    (hγ : 0 < ∑ q : Fin K_u, ∑ i : Fin (L_p q), γ_p q i) :
    apDownlinkNormalizedPower L_p (fun _ ↦ equalPowerControl L_p γ_p) γ_p = 1 := by
  rw [apDownlinkNormalizedPower_def]
  exact sum_equalPowerControl_mul_eq_one L_p γ_p hγ

/-- Equal power control satisfies the AP downlink power constraint
$\sum_{q,i} \eta_{pq} \gamma_{pq,i} \le 1$. -/
theorem satisfiesApPowerConstraint_equalPowerControl {K_u : ℕ} (L_p : Fin K_u → ℕ)
    (γ_p : ∀ q : Fin K_u, Fin (L_p q) → ℝ)
    (hγ : 0 < ∑ q : Fin K_u, ∑ i : Fin (L_p q), γ_p q i) :
    SatisfiesApPowerConstraint L_p (fun _ ↦ equalPowerControl L_p γ_p) γ_p := by
  rw [satisfiesApPowerConstraint_iff, sum_equalPowerControl_mul_eq_one L_p γ_p hγ]

/-- Genuine Bochner-integral per-symbol transmit power equality under equal power control:
$\frac{1}{NM} \mathbb{E}\bigl[\|\mathbf{x}_{d,p}\|^2\bigr] = \rho_d$ when all access points
transmit at full power with $\eta_{pq} = (\sum_{q',i} \gamma_{pq',i})^{-1}$. -/
theorem perSymbolApPowerConstraint_equalPowerControl {N M M_a K_u : ℕ} [NeZero N] [NeZero M]
    {L : Fin M_a → Fin K_u → ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ρ_d : ℝ) (hρ : 0 ≤ ρ_d) (p : Fin M_a)
    (γ : ∀ p' q, Fin (L p' q) → ℝ)
    (hγ_nonneg : ∀ q i, 0 ≤ γ p q i)
    (hγ_sum : 0 < ∑ q : Fin K_u, ∑ i : Fin (L p q), γ p q i)
    (ℓ : ∀ p' q, Fin (L p' q) → ℕ) (ν : ∀ p' q, Fin (L p' q) → ℝ)
    (h_hat ε : ∀ p' q, Fin (L p' q) → Ω → ℂ)
    (s_real : Fin K_u → Fin (N * M) → Ω → ℝ) (w : Fin (N * M) → Ω → ℂ)
    (hh_hat : ∀ q i, HasLaw (h_hat p q i) (complexNormalMeasure (γ p q i)) P)
    (hs : ∀ q r, HasLaw (s_real q r) (gaussianReal 0 1) P)
    (hindep : iIndepFun (dlRvFamily h_hat ε s_real w) P) :
    (1 / ((N * M : ℕ) : ℝ)) *
        (∫ ω, (∑ r : Fin (N * M),
          ‖downlinkTransmitVec ρ_d (fun _ ↦ equalPowerControl (L p) (γ p))
            (fun q ↦ otfsChannelMatrix N M (L p q) (fun i ↦ h_hat p q i ω) (ℓ p q) (ν p q))
            (fun q r ↦ (s_real q r ω : ℂ)) r‖ ^ 2) ∂P) = ρ_d := by
  have : NeZero (N * M) := NeZero.mul
  have hNM : ((N * M : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N * M))
  have hη_nonneg : ∀ _q : Fin K_u, 0 ≤ equalPowerControl (L p) (γ p) := fun _ ↦ by
    rw [equalPowerControl_def]; exact inv_nonneg.mpr hγ_sum.le
  rw [integral_sum_norm_sq_downlinkTransmitVec ρ_d hρ
      (fun p' _ ↦ equalPowerControl (L p') (γ p')) p hη_nonneg γ hγ_nonneg ℓ ν h_hat ε s_real w
      hh_hat hs hindep,
    sum_equalPowerControl_mul_eq_one (L p) (γ p) hγ_sum, mul_one, ← mul_assoc,
    one_div_mul_cancel hNM, one_mul]

/-- Under equal power control, the power ratio $\eta_{pq'} / \eta_{pq}$ in the factored
subchannel-independent SINR equals $1$. -/
theorem downlinkSinrDistinctDelaysFactored_equalPowerControl {M_a K_u : ℕ} (ρ_d : ℝ)
    (L : Fin M_a → Fin K_u → ℕ) (β γ : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u)
    (hγ : ∀ p : Fin M_a, 0 < ∑ q' : Fin K_u, ∑ i : Fin (L p q'), γ p q' i) :
    downlinkSinrDistinctDelaysFactored ρ_d L (fun p _ ↦ equalPowerControl (L p) (γ p)) β γ q =
      (ρ_d * (∑ p : Fin M_a, ∑ i : Fin (L p q),
          Real.sqrt (equalPowerControl (L p) (γ p)) * γ p q i) ^ 2) /
        (ρ_d * (∑ p : Fin M_a, equalPowerControl (L p) (γ p) * ∑ i : Fin (L p q), β p q i *
          ((∑ j : Fin (L p q), γ p q j) +
            ∑ q' ∈ Finset.univ.erase q, ∑ j : Fin (L p q'), γ p q' j)) + 1) := by
  rw [downlinkSinrDistinctDelaysFactored_def]
  congr 3
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hη : equalPowerControl (L p) (γ p) ≠ 0 := by
    rw [equalPowerControl_def]; exact inv_ne_zero (ne_of_gt (hγ p))
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun q' _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [div_self hη, one_mul]

/-- Under equal power control and pairwise distinct path delays modulo $M$, the total channel
estimate variance cancels against $\eta_{pq} = (\sum_{q',j} \gamma_{pq',j})^{-1}$, reducing the
achievable rate denominator to $\rho_d \sum_{p,i} \beta_{pq,i} + 1$. -/
theorem downlinkAchievableRate_equalPowerControl_of_distinctDelays (N M : ℕ) [NeZero N] [NeZero M]
    {M_a K_u : ℕ} (ρ_d : ℝ) (L : Fin M_a → Fin K_u → ℕ) (β γ : ∀ p q, Fin (L p q) → ℝ)
    (ℓ : ∀ p q, Fin (L p q) → ℕ) (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u)
    (hγ : ∀ p : Fin M_a, 0 < ∑ q' : Fin K_u, ∑ i : Fin (L p q'), γ p q' i)
    (hℓ : ∀ p : Fin M_a, ∀ i j : Fin (L p q), i ≠ j → (ℓ p q i : ZMod M) ≠ (ℓ p q j : ZMod M)) :
    downlinkAchievableRateLiteral N M ρ_d L (fun p _ ↦ equalPowerControl (L p) (γ p)) β γ ℓ ν q =
      Real.logb 2 (1 +
        (ρ_d * (∑ p : Fin M_a, ∑ i : Fin (L p q),
            Real.sqrt (equalPowerControl (L p) (γ p)) * γ p q i) ^ 2) /
          (ρ_d * (∑ p : Fin M_a, ∑ i : Fin (L p q), β p q i) + 1)) := by
  have hη : ∀ p : Fin M_a, equalPowerControl (L p) (γ p) ≠ 0 := fun p ↦ by
    rw [equalPowerControl_def]; exact inv_ne_zero (ne_of_gt (hγ p))
  rw [downlinkAchievableRateLiteral_eq_factored N M ρ_d L
      (fun p _ ↦ equalPowerControl (L p) (γ p)) β γ ℓ ν q hη,
    downlinkAchievableRateLiteralFactored_eq_distinctDelaysFactored N M ρ_d L
      (fun p _ ↦ equalPowerControl (L p) (γ p)) β γ ℓ ν q hℓ,
    downlinkAchievableRateDistinctDelaysFactored_def,
    downlinkSinrDistinctDelaysFactored_equalPowerControl ρ_d L β γ q hγ]
  congr 2; congr 1; congr 1; congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hfull :
      (∑ j : Fin (L p q), γ p q j) + (∑ q' ∈ Finset.univ.erase q, ∑ j : Fin (L p q'), γ p q' j) =
        ∑ q' : Fin K_u, ∑ j : Fin (L p q'), γ p q' j :=
    Finset.add_sum_erase Finset.univ (fun q' ↦ ∑ j : Fin (L p q'), γ p q' j) (Finset.mem_univ q)
  simp_rw [hfull, ← Finset.sum_mul, ← mul_assoc, mul_comm (equalPowerControl (L p) (γ p)),
    mul_assoc]
  rw [equalPowerControl_def, inv_mul_cancel₀ (ne_of_gt (hγ p)), mul_one]

end Papers.arxiv_2203_07588
