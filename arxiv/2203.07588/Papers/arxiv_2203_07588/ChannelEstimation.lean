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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Integration

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# OTFS Embedded-Pilot Channel Estimation and Numerical Fading Model (`arXiv:2203.07588`)

Formalization of the delay-Doppler (DD) embedded-pilot channel estimation scheme, genuine
probability-space linear minimum mean-squared error (MMSE) channel estimation optimality and
self-interference variance derivations, closed-form MMSE coefficients and variances, and the
three-slope path-loss, shadow-fading, thermal-noise, and equal power-control models from
Section II-A, Section III (channel estimate variance in power control), and Section IV of
Mohammadali Mohammadi, Hien Quoc Ngo, and Michail Matthaiou, *When Cell-Free Massive MIMO Meets
OTFS Modulation: The Downlink Case* (`arXiv:2203.07588v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Pilot overhead and guard sets:
  * `Papers.arxiv_2203_07588.dedicatedImpulsePilotOverhead`: dedicated impulse pilot overhead
    $2 K_u k_{\max} \ell_{\max}$ for integer Doppler.
  * `Papers.arxiv_2203_07588.fullGuardFractionalPilotOverhead`: full-guard pilot overhead
    $2 K_u N \ell_{\max}$ for fractional Doppler.
  * `Papers.arxiv_2203_07588.dedicatedImpulsePilotOverhead_le_fullGuardFractionalPilotOverhead`:
    monotonicity $2 K_u k_{\max} \ell_{\max} \le 2 K_u N \ell_{\max}$ when $k_{\max} \le N$.
  * `Papers.arxiv_2203_07588.dopplerGuardSet`: Doppler guard index set
    $\mathcal{K} = [k_q - 2 k_{\max} - 2 \hat{k},\, k_q + 2 k_{\max} + 2 \hat{k}] \cap \mathbb{Z}$.
  * `Papers.arxiv_2203_07588.delayGuardSet`: delay guard index set
    $\mathcal{L} = [\ell_q - \ell_{\max},\, \ell_q + \ell_{\max}] \cap \mathbb{Z}$.
  * `Papers.arxiv_2203_07588.guardOverhead`: per-user embedded-pilot guard overhead
    $N_{\mathrm{guard}} = (2 \ell_{\max} + 1)(4 k_{\max} + 4 \hat{k} + 1)$.
  * `Papers.arxiv_2203_07588.card_dopplerGuardSet`,
    `Papers.arxiv_2203_07588.card_delayGuardSet`,
    `Papers.arxiv_2203_07588.card_product_guardSets_eq_guardOverhead`: cardinality identities
    for $\mathcal{K}$, $\mathcal{L}$, and $\mathcal{L} \times \mathcal{K}$.
* Embedded-pilot DD arrangement and received observation:
  * `Papers.arxiv_2203_07588.embeddedPilotSymbol`: DD grid symbol pattern $x_q[k, \ell]$
    placing pilot $\varphi_q$ at $(k_q, \ell_q)$, zeros in the surrounding guard region
    $(\mathcal{K} \times \mathcal{L}) \setminus \{(k_q, \ell_q)\}$, and data $x_{dq}[k, \ell]$
    outside.
  * `Papers.arxiv_2203_07588.embeddedPilotSymbol_at_pilot`,
    `Papers.arxiv_2203_07588.embeddedPilotSymbol_eq_zero_of_mem_guard`,
    `Papers.arxiv_2203_07588.embeddedPilotSymbol_eq_data_of_not_mem`: evaluation of
    $x_q[k, \ell]$ on each region.
  * `Papers.arxiv_2203_07588.effectivePathIndicator`: path indicator $\tilde{b}[\ell - \ell_q]$.
  * `Papers.arxiv_2203_07588.pilotReceivedObservation`: received DD symbol $y_p[k, \ell]$ in
    the estimation window.
* Probabilistic linear MMSE estimation and self-interference variance on $(\Omega, P)$:
  * `Papers.arxiv_2203_07588.mmseCoeffExact`: exact MMSE scaling coefficient $c_{pq,i}$ in terms
    of interference variances $\mathbb{E}\{|\mathcal{I}_1|^2\}$ and
    $\mathbb{E}\{|\mathcal{I}_2|^2\}$.
  * `Papers.arxiv_2203_07588.integral_norm_sq_pilotObs`,
    `Papers.arxiv_2203_07588.integral_channel_mul_conj_pilotObs`: observation second moment and
    channel-observation cross-covariance on $(\Omega, P)$.
  * `Papers.arxiv_2203_07588.mmseCoeffExact_orthogonality_obs`,
    `Papers.arxiv_2203_07588.mmseCoeffExact_orthogonality`,
    `Papers.arxiv_2203_07588.mmseCoeffExact_minimizes_mse`: orthogonality principle and
    mean-squared error optimality of `mmseCoeffExact` over all $c \in \mathbb{C}$.
  * `Papers.arxiv_2203_07588.integral_norm_sq_mmseEstimate`,
    `Papers.arxiv_2203_07588.integral_norm_sq_mmseError`: probabilistic variance identities
    $\mathbb{E}\{|\hat{h}|^2\} = \sqrt{P_p}\beta c^*$ and
    $\mathbb{E}\{|\varepsilon|^2\} = \beta - \sqrt{P_p}\beta c^*$.
  * `Papers.arxiv_2203_07588.integral_norm_sq_selfInterference`,
    `Papers.arxiv_2203_07588.integral_norm_sq_selfInterference_eq_selfInterferenceVarExact`:
    exact self-interference variance on $(\Omega, P)$ from independent channel gains and data
    symbols.
* Closed-form MMSE variance identities:
  * `Papers.arxiv_2203_07588.selfInterferenceVarExact`,
    `Papers.arxiv_2203_07588.selfInterferenceVarApprox`,
    `Papers.arxiv_2203_07588.selfInterferenceVarExact_eq_approx`: exact and rectangular-window
    approximate self-interference variance $\mathbb{E}\{|\mathcal{I}_1(k, \ell)|^2\}$.
  * `Papers.arxiv_2203_07588.otherUserInterferenceVarApprox`: rectangular-window approximate
    inter-user interference variance $\mathbb{E}\{|\mathcal{I}_2(k, \ell)|^2\}$.
  * `Papers.arxiv_2203_07588.mmseInterferenceXi`: total normalized interference factor $\varXi$.
  * `selfInterferenceVarApprox_add_otherUserInterferenceVarApprox_eq_mul_xi`: exact algebraic
    identity uniting the self-interference and inter-user interference approximations into
    $\rho_u \varXi$.
  * `Papers.arxiv_2203_07588.mmseCoeff`,
    `Papers.arxiv_2203_07588.mmseCoeffExact_eq_mmseCoeff`: normalized closed-form MMSE
    coefficient $c_{pq,i}$ and its derivation from `mmseCoeffExact`.
  * `Papers.arxiv_2203_07588.mmseEstimateVar`,
    `Papers.arxiv_2203_07588.mmseEstimateVar_eq_div`,
    `Papers.arxiv_2203_07588.mmseEstimateVar_nonneg`,
    `Papers.arxiv_2203_07588.mmseEstimateVar_le_beta`: MMSE channel estimate variance
    $\gamma_{pq,i} = \sqrt{\rho_p}\,\beta_{pq,i} c_{pq,i}$ and its bounds
    $0 \le \gamma_{pq,i} \le \beta_{pq,i}$.
  * `Papers.arxiv_2203_07588.mmseErrorVar`,
    `Papers.arxiv_2203_07588.mmseErrorVar_nonneg`: MMSE estimation error variance
    $\mathbb{E}\{|\varepsilon_{pq,i}|^2\} = \beta_{pq,i} - \gamma_{pq,i} \ge 0$.
* Section IV numerical path-loss, shadow-fading, thermal-noise, and equal power-control models:
  * `Papers.arxiv_2203_07588.threeSlopePathLossDb`,
    `Papers.arxiv_2203_07588.threeSlopePathLossDb_of_gt_d1`,
    `Papers.arxiv_2203_07588.threeSlopePathLossDb_of_gt_d0_le_d1`,
    `Papers.arxiv_2203_07588.threeSlopePathLossDb_of_le_d0`,
    `Papers.arxiv_2203_07588.threeSlopePathLossDb_at_d0`,
    `Papers.arxiv_2203_07588.threeSlopePathLossDb_at_d1`: three-slope path-loss model in dB.
  * `Papers.arxiv_2203_07588.largeScaleFadingBeta`,
    `Papers.arxiv_2203_07588.largeScaleFadingBeta_pos`: large-scale fading coefficient
    $\beta_{pq,i} = \mathrm{PL}_{pq,i}\,10^{\sigma_{\mathrm{sh}} z_{pq,i} / 10}$.
  * `Papers.arxiv_2203_07588.thermalNoisePower`: receiver thermal noise variance
    $\sigma_n^2 = k_B T_0 (M \Delta f) F$.
  * `Papers.arxiv_2203_07588.equalPowerControl`,
    `Papers.arxiv_2203_07588.sum_equalPowerControl_mul_eq_one`: equal power-control coefficient
    $\eta_{pq} = (\sum_{q'=1}^{K_u} \sum_{i=1}^{L_{pq'}} \gamma_{pq',i})^{-1}$ and full-power
    normalization $\sum_{q=1}^{K_u} \sum_{i=1}^{L_{pq}} \eta_{pq} \gamma_{pq,i} = 1$.

## Source correspondence

* Section II-A (, lines 340–353): `dedicatedImpulsePilotOverhead`,
  `fullGuardFractionalPilotOverhead`, `dopplerGuardSet`, `delayGuardSet`, `guardOverhead`,
  `card_dopplerGuardSet`, `card_delayGuardSet`, `card_product_guardSets_eq_guardOverhead`.
* Equation (10): `embeddedPilotSymbol`, `embeddedPilotSymbol_at_pilot`,
  `embeddedPilotSymbol_eq_zero_of_mem_guard`, `embeddedPilotSymbol_eq_data_of_not_mem`.
* Equations (11)–(13):
  `effectivePathIndicator`, `pilotReceivedObservation`.
* Equation (14): `mmseCoeffExact`, `integral_norm_sq_pilotObs`,
  `integral_channel_mul_conj_pilotObs`, `mmseCoeffExact_orthogonality_obs`,
  `mmseCoeffExact_orthogonality`, `mmseCoeffExact_minimizes_mse`.
* Equation (15): `integral_norm_sq_selfInterference`,
  `integral_norm_sq_selfInterference_eq_selfInterferenceVarExact`, `selfInterferenceVarExact`.
* Equation (16): `selfInterferenceVarApprox`,
  `selfInterferenceVarExact_eq_approx`.
* Equation (17): `otherUserInterferenceVarApprox`.
* Equation (18) (, lines 484–490): `mmseInterferenceXi`,
  `selfInterferenceVarApprox_add_otherUserInterferenceVarApprox_eq_mul_xi`, `mmseCoeff`,
  `mmseCoeffExact_eq_mmseCoeff`.
* Lemma 4 (, line 575 & line 930): `integral_norm_sq_mmseEstimate`,
  `integral_norm_sq_mmseError`, `mmseEstimateVar`, `mmseEstimateVar_eq_div`,
  `mmseEstimateVar_nonneg`, `mmseEstimateVar_le_beta`, `mmseErrorVar`, `mmseErrorVar_nonneg`.
* Section IV (, lines 1106–1121): `threeSlopePathLossDb`,
  `largeScaleFadingBeta`, `thermalNoisePower`, `equalPowerControl`,
  `sum_equalPowerControl_mul_eq_one`.

## Formalization notes

None in this module (see `Papers/arxiv_2203_07588/README.md` under `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2203_07588

/-! ### 1. Pilot Overhead and Embedded-Pilot Arrangement -/

/-- Dedicated-grid impulse pilot overhead $2 K_u k_{\max} \ell_{\max}$ for $K_u$ users when the
delay-Doppler channel support is $[-k_{\max}, k_{\max}] \times [0, \ell_{\max}]$ with integer
Doppler shifts. -/
def dedicatedImpulsePilotOverhead (K_u k_max ℓ_max : ℕ) : ℕ :=
  2 * K_u * k_max * ℓ_max

theorem dedicatedImpulsePilotOverhead_def (K_u k_max ℓ_max : ℕ) :
    dedicatedImpulsePilotOverhead K_u k_max ℓ_max = 2 * K_u * k_max * ℓ_max := by
  rfl

/-- Full-guard impulse pilot overhead $2 K_u N \ell_{\max}$ for $K_u$ users under fractional
Doppler across $N$ Doppler bins and maximum delay index $\ell_{\max}$. -/
def fullGuardFractionalPilotOverhead (K_u N ℓ_max : ℕ) : ℕ :=
  2 * K_u * N * ℓ_max

theorem fullGuardFractionalPilotOverhead_def (K_u N ℓ_max : ℕ) :
    fullGuardFractionalPilotOverhead K_u N ℓ_max = 2 * K_u * N * ℓ_max := by
  rfl

/-- When the maximum Doppler spread index satisfies $k_{\max} \le N$, the dedicated impulse pilot
overhead $2 K_u k_{\max} \ell_{\max}$ does not exceed the full-guard fractional-Doppler pilot
overhead $2 K_u N \ell_{\max}$. -/
theorem dedicatedImpulsePilotOverhead_le_fullGuardFractionalPilotOverhead
    (K_u : ℕ) {k_max N : ℕ} (hk : k_max ≤ N) (ℓ_max : ℕ) :
    dedicatedImpulsePilotOverhead K_u k_max ℓ_max ≤
      fullGuardFractionalPilotOverhead K_u N ℓ_max := by
  dsimp [dedicatedImpulsePilotOverhead, fullGuardFractionalPilotOverhead]
  exact Nat.mul_le_mul_right ℓ_max (Nat.mul_le_mul_left (2 * K_u) hk)

/-- Doppler guard interval
$\mathcal{K} = [k_q - 2 k_{\max} - 2 \hat{k},\, k_q + 2 k_{\max} + 2 \hat{k}] \cap \mathbb{Z}$
around user $q$'s pilot Doppler index $k_q$, with maximum Doppler index $k_{\max}$ and fractional
Doppler guard margin $\hat{k}$. -/
def dopplerGuardSet (k_q : ℤ) (k_max k_hat : ℕ) : Finset ℤ :=
  Finset.Icc (k_q - 2 * (k_max : ℤ) - 2 * (k_hat : ℤ))
    (k_q + 2 * (k_max : ℤ) + 2 * (k_hat : ℤ))

theorem dopplerGuardSet_def (k_q : ℤ) (k_max k_hat : ℕ) :
    dopplerGuardSet k_q k_max k_hat =
      Finset.Icc (k_q - 2 * (k_max : ℤ) - 2 * (k_hat : ℤ))
        (k_q + 2 * (k_max : ℤ) + 2 * (k_hat : ℤ)) := by
  rfl

@[simp, grind =]
theorem mem_dopplerGuardSet_iff (k_q : ℤ) (k_max k_hat : ℕ) (k : ℤ) :
    k ∈ dopplerGuardSet k_q k_max k_hat ↔
      k_q - 2 * (k_max : ℤ) - 2 * (k_hat : ℤ) ≤ k ∧
        k ≤ k_q + 2 * (k_max : ℤ) + 2 * (k_hat : ℤ) :=
  Finset.mem_Icc

/-- The pilot Doppler index $k_q$ belongs to `dopplerGuardSet k_q k_max k_hat`. -/
theorem self_mem_dopplerGuardSet (k_q : ℤ) (k_max k_hat : ℕ) :
    k_q ∈ dopplerGuardSet k_q k_max k_hat := by
  rw [mem_dopplerGuardSet_iff]
  omega

/-- Delay guard interval
$\mathcal{L} = [\ell_q - \ell_{\max},\, \ell_q + \ell_{\max}] \cap \mathbb{Z}$ around user $q$'s
pilot delay index $\ell_q$, with maximum delay spread index $\ell_{\max}$. -/
def delayGuardSet (ℓ_q : ℤ) (ℓ_max : ℕ) : Finset ℤ :=
  Finset.Icc (ℓ_q - (ℓ_max : ℤ)) (ℓ_q + (ℓ_max : ℤ))

theorem delayGuardSet_def (ℓ_q : ℤ) (ℓ_max : ℕ) :
    delayGuardSet ℓ_q ℓ_max = Finset.Icc (ℓ_q - (ℓ_max : ℤ)) (ℓ_q + (ℓ_max : ℤ)) := by
  rfl

@[simp, grind =]
theorem mem_delayGuardSet_iff (ℓ_q : ℤ) (ℓ_max : ℕ) (ℓ : ℤ) :
    ℓ ∈ delayGuardSet ℓ_q ℓ_max ↔
      ℓ_q - (ℓ_max : ℤ) ≤ ℓ ∧ ℓ ≤ ℓ_q + (ℓ_max : ℤ) :=
  Finset.mem_Icc

/-- The pilot delay index $\ell_q$ belongs to `delayGuardSet ℓ_q ℓ_max`. -/
theorem self_mem_delayGuardSet (ℓ_q : ℤ) (ℓ_max : ℕ) :
    ℓ_q ∈ delayGuardSet ℓ_q ℓ_max := by
  rw [mem_delayGuardSet_iff]
  omega

/-- Per-user embedded-pilot guard overhead
$N_{\mathrm{guard}} = (2 \ell_{\max} + 1)(4 k_{\max} + 4 \hat{k} + 1)$. -/
def guardOverhead (ℓ_max k_max k_hat : ℕ) : ℕ :=
  (2 * ℓ_max + 1) * (4 * k_max + 4 * k_hat + 1)

theorem guardOverhead_def (ℓ_max k_max k_hat : ℕ) :
    guardOverhead ℓ_max k_max k_hat = (2 * ℓ_max + 1) * (4 * k_max + 4 * k_hat + 1) := by
  rfl

/-- The Doppler guard set $\mathcal{K}$ contains $4 k_{\max} + 4 \hat{k} + 1$ integer indices. -/
@[simp]
theorem card_dopplerGuardSet (k_q : ℤ) (k_max k_hat : ℕ) :
    (dopplerGuardSet k_q k_max k_hat).card = 4 * k_max + 4 * k_hat + 1 := by
  rw [dopplerGuardSet, Int.card_Icc]
  omega

/-- The delay guard set $\mathcal{L}$ contains $2 \ell_{\max} + 1$ integer indices. -/
@[simp]
theorem card_delayGuardSet (ℓ_q : ℤ) (ℓ_max : ℕ) :
    (delayGuardSet ℓ_q ℓ_max).card = 2 * ℓ_max + 1 := by
  rw [delayGuardSet, Int.card_Icc]
  omega

/-- The Cartesian product $\mathcal{L} \times \mathcal{K}$ of the delay and Doppler guard sets has
cardinality equal to `guardOverhead ℓ_max k_max k_hat`. -/
theorem card_product_guardSets_eq_guardOverhead (k_q ℓ_q : ℤ) (ℓ_max k_max k_hat : ℕ) :
    (delayGuardSet ℓ_q ℓ_max ×ˢ dopplerGuardSet k_q k_max k_hat).card =
      guardOverhead ℓ_max k_max k_hat := by
  rw [Finset.card_product, card_delayGuardSet, card_dopplerGuardSet, guardOverhead]

/-- Delay-Doppler symbol arrangement $x_q[k, \ell]$ for user $q$ with embedded pilot $\varphi_q$ at
$(k_q, \ell_q)$, zero guard symbols on
$(\mathcal{K} \times \mathcal{L}) \setminus \{(k_q, \ell_q)\}$, and payload data symbols
$x_{dq}[k, \ell]$ elsewhere. -/
def embeddedPilotSymbol (k_q ℓ_q : ℤ) (ℓ_max k_max k_hat : ℕ) (φ_q : ℂ)
    (x_dq : ℤ → ℤ → ℂ) (k ℓ : ℤ) : ℂ :=
  if k = k_q ∧ ℓ = ℓ_q then φ_q
  else if k ∈ dopplerGuardSet k_q k_max k_hat ∧ ℓ ∈ delayGuardSet ℓ_q ℓ_max then 0
  else x_dq k ℓ

theorem embeddedPilotSymbol_def (k_q ℓ_q : ℤ) (ℓ_max k_max k_hat : ℕ) (φ_q : ℂ)
    (x_dq : ℤ → ℤ → ℂ) (k ℓ : ℤ) :
    embeddedPilotSymbol k_q ℓ_q ℓ_max k_max k_hat φ_q x_dq k ℓ =
      if k = k_q ∧ ℓ = ℓ_q then φ_q
      else if k ∈ dopplerGuardSet k_q k_max k_hat ∧ ℓ ∈ delayGuardSet ℓ_q ℓ_max then 0
      else x_dq k ℓ := by
  rfl

/-- At the pilot coordinates $(k_q, \ell_q)$, the embedded-pilot DD grid symbol equals the pilot
symbol $\varphi_q$. -/
@[simp]
theorem embeddedPilotSymbol_at_pilot (k_q ℓ_q : ℤ) (ℓ_max k_max k_hat : ℕ) (φ_q : ℂ)
    (x_dq : ℤ → ℤ → ℂ) :
    embeddedPilotSymbol k_q ℓ_q ℓ_max k_max k_hat φ_q x_dq k_q ℓ_q = φ_q := by
  simp [embeddedPilotSymbol]

/-- At any guard grid point $(k, \ell) \in \mathcal{K} \times \mathcal{L}$ distinct from
$(k_q, \ell_q)$, the embedded-pilot DD grid symbol is zero. -/
theorem embeddedPilotSymbol_eq_zero_of_mem_guard {k_q ℓ_q k ℓ : ℤ} {ℓ_max k_max k_hat : ℕ}
    (φ_q : ℂ) (x_dq : ℤ → ℤ → ℂ) (hk : k ∈ dopplerGuardSet k_q k_max k_hat)
    (hℓ : ℓ ∈ delayGuardSet ℓ_q ℓ_max) (hne : ¬(k = k_q ∧ ℓ = ℓ_q)) :
    embeddedPilotSymbol k_q ℓ_q ℓ_max k_max k_hat φ_q x_dq k ℓ = 0 := by
  rw [embeddedPilotSymbol, ite_eq_right hne, ite_eq_left ⟨hk, hℓ⟩]

/-- Outside the guard rectangle $\mathcal{K} \times \mathcal{L}$, the embedded-pilot DD grid symbol
coincides with the data symbol $x_{dq}[k, \ell]$. -/
theorem embeddedPilotSymbol_eq_data_of_not_mem {k_q ℓ_q k ℓ : ℤ} {ℓ_max k_max k_hat : ℕ}
    (φ_q : ℂ) (x_dq : ℤ → ℤ → ℂ)
    (hnot : ¬(k ∈ dopplerGuardSet k_q k_max k_hat ∧ ℓ ∈ delayGuardSet ℓ_q ℓ_max)) :
    embeddedPilotSymbol k_q ℓ_q ℓ_max k_max k_hat φ_q x_dq k ℓ = x_dq k ℓ := by
  have hne : ¬(k = k_q ∧ ℓ = ℓ_q) := by
    rintro ⟨rfl, rfl⟩
    exact hnot ⟨self_mem_dopplerGuardSet k k_max k_hat, self_mem_delayGuardSet ℓ ℓ_max⟩
  rw [embeddedPilotSymbol, ite_eq_right hne, ite_eq_right hnot]

/-- Effective delay-path indicator $\tilde{b}[\ell - \ell_q]$, equal to $1$ when
$\sum_{k'=0}^{k_{pq}} b[k', \ell - \ell_q] \ge 1$ and $0$ otherwise. -/
def effectivePathIndicator (k_pq : ℕ) (b : ℕ → ℤ → ℕ) (ℓ_diff : ℤ) : ℂ :=
  if 1 ≤ ∑ k' ∈ Finset.range (k_pq + 1), b k' ℓ_diff then 1 else 0

theorem effectivePathIndicator_def (k_pq : ℕ) (b : ℕ → ℤ → ℕ) (ℓ_diff : ℤ) :
    effectivePathIndicator k_pq b ℓ_diff =
      if 1 ≤ ∑ k' ∈ Finset.range (k_pq + 1), b k' ℓ_diff then 1 else 0 := by
  rfl

theorem effectivePathIndicator_eq_one_of_le {k_pq : ℕ} {b : ℕ → ℤ → ℕ} {ℓ_diff : ℤ}
    (h : 1 ≤ ∑ k' ∈ Finset.range (k_pq + 1), b k' ℓ_diff) :
    effectivePathIndicator k_pq b ℓ_diff = 1 := by
  simp [effectivePathIndicator, h]

theorem effectivePathIndicator_eq_zero_of_lt {k_pq : ℕ} {b : ℕ → ℤ → ℕ} {ℓ_diff : ℤ}
    (h : ∑ k' ∈ Finset.range (k_pq + 1), b k' ℓ_diff < 1) :
    effectivePathIndicator k_pq b ℓ_diff = 0 := by
  have hnot : ¬(1 ≤ ∑ k' ∈ Finset.range (k_pq + 1), b k' ℓ_diff) := not_le.mpr h
  simp [effectivePathIndicator, hnot]

/-- Received delay-Doppler observation
$y_p[k, \ell] = \sqrt{P_p}\,\tilde{b}[\ell - \ell_q]\,\tilde{h}_{pq}[(k - k_q)_N, (\ell - \ell_q)_M]
\varphi_q + \mathcal{I}_1(k, \ell) + \mathcal{I}_2(k, \ell) + w[k, \ell]$ at AP $p$ inside the
channel-estimation observation window. -/
noncomputable def pilotReceivedObservation (P_p : ℝ) (b_tilde h_tilde φ_q I₁ I₂ w : ℂ) : ℂ :=
  (Real.sqrt P_p : ℂ) * b_tilde * h_tilde * φ_q + I₁ + I₂ + w

theorem pilotReceivedObservation_def (P_p : ℝ) (b_tilde h_tilde φ_q I₁ I₂ w : ℂ) :
    pilotReceivedObservation P_p b_tilde h_tilde φ_q I₁ I₂ w =
      (Real.sqrt P_p : ℂ) * b_tilde * h_tilde * φ_q + I₁ + I₂ + w := by
  rfl

/-! ### 2. Probabilistic Linear MMSE Estimation and Self-Interference Variance -/

/-- Exact linear MMSE channel estimation scaling coefficient
$c_{pq,i} = \frac{\sqrt{P_p}\,\beta_{pq,i}}{P_p \beta_{pq,i} + \mathbb{E}\{|\mathcal{I}_1|^2\} +
\mathbb{E}\{|\mathcal{I}_2|^2\} + \sigma_n^2}$ such that $\hat{h}_{pq,i} = c_{pq,i} y_p$. -/
noncomputable def mmseCoeffExact (P_p β_pqi varI1 varI2 σ_n_sq : ℝ) : ℝ :=
  (Real.sqrt P_p * β_pqi) / (P_p * β_pqi + varI1 + varI2 + σ_n_sq)

theorem mmseCoeffExact_def (P_p β_pqi varI1 varI2 σ_n_sq : ℝ) :
    mmseCoeffExact P_p β_pqi varI1 varI2 σ_n_sq =
      (Real.sqrt P_p * β_pqi) / (P_p * β_pqi + varI1 + varI2 + σ_n_sq) := by
  rfl

private lemma mul_star_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma norm_sq_add_complex (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (z * star w).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

private lemma memLp_star {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {f : Ω → ℂ} (hf : MeasureTheory.MemLp f 2 P) :
    MeasureTheory.MemLp (fun ω ↦ star (f ω)) 2 P :=
  hf.norm.mono' (continuous_star.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ by simp)

private lemma integrable_mul_star {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {f g : Ω → ℂ} (hf : MeasureTheory.MemLp f 2 P) (hg : MeasureTheory.MemLp g 2 P) :
    MeasureTheory.Integrable (fun ω ↦ f ω * star (g ω)) P :=
  hf.integrable_mul (memLp_star hg)

private lemma integrable_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {f : Ω → ℂ} (hf : MeasureTheory.MemLp f 2 P) :
    MeasureTheory.Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := by
  have hre : MeasureTheory.Integrable (fun ω ↦ (f ω * star (f ω)).re) P :=
    (integrable_mul_star hf hf).re
  simpa only [mul_star_eq_ofReal_norm_sq, Complex.ofReal_re] using hre

private lemma integral_mul_star_self {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} (f : Ω → ℂ) :
    ∫ ω, f ω * star (f ω) ∂P = ((∫ ω, ‖f ω‖ ^ 2 ∂P : ℝ) : ℂ) := by
  simp_rw [mul_star_eq_ofReal_norm_sq]
  exact integral_ofReal

private lemma integral_norm_sq_add {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {f g : Ω → ℂ} (hf : MeasureTheory.MemLp f 2 P) (hg : MeasureTheory.MemLp g 2 P) :
    ∫ ω, ‖f ω + g ω‖ ^ 2 ∂P =
      (∫ ω, ‖f ω‖ ^ 2 ∂P) + (∫ ω, ‖g ω‖ ^ 2 ∂P) + 2 * (∫ ω, f ω * star (g ω) ∂P).re := by
  simp_rw [norm_sq_add_complex]
  have hfg : MeasureTheory.Integrable (fun ω ↦ f ω * star (g ω)) P := integrable_mul_star hf hg
  have hre : MeasureTheory.Integrable (fun ω ↦ 2 * (f ω * star (g ω)).re) P := hfg.re.const_mul 2
  have hsum : MeasureTheory.Integrable (fun ω ↦ ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) P :=
    (integrable_norm_sq hf).add (integrable_norm_sq hg)
  rw [MeasureTheory.integral_add hsum hre,
      MeasureTheory.integral_add (integrable_norm_sq hf) (integrable_norm_sq hg),
      MeasureTheory.integral_const_mul,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hfg]
  rfl

private lemma integral_norm_sq_const_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} (c : ℂ) (f : Ω → ℂ) :
    ∫ ω, ‖c * f ω‖ ^ 2 ∂P = ‖c‖ ^ 2 * ∫ ω, ‖f ω‖ ^ 2 ∂P := by
  simp_rw [norm_mul, mul_pow]
  exact MeasureTheory.integral_const_mul (‖c‖ ^ 2) (fun ω ↦ ‖f ω‖ ^ 2)

/-- Second moment of the noisy pilot observation $y = \sqrt{P_p}\, h + \mathcal{I}_1 +
\mathcal{I}_2 + w$ when the channel gain, self-interference, inter-user interference, and additive
noise are pairwise uncorrelated $L^2$ complex random variables. -/
theorem integral_norm_sq_pilotObs {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {P_p : ℝ} (hP : 0 ≤ P_p) {h I₁ I₂ w : Ω → ℂ}
    (hh : MeasureTheory.MemLp h 2 P) (hI₁ : MeasureTheory.MemLp I₁ 2 P)
    (hI₂ : MeasureTheory.MemLp I₂ 2 P) (hw : MeasureTheory.MemLp w 2 P)
    (hhI₁ : ∫ ω, h ω * star (I₁ ω) ∂P = 0) (hhI₂ : ∫ ω, h ω * star (I₂ ω) ∂P = 0)
    (hhw : ∫ ω, h ω * star (w ω) ∂P = 0) (hI₁I₂ : ∫ ω, I₁ ω * star (I₂ ω) ∂P = 0)
    (hI₁w : ∫ ω, I₁ ω * star (w ω) ∂P = 0) (hI₂w : ∫ ω, I₂ ω * star (w ω) ∂P = 0) :
    ∫ ω, ‖(Real.sqrt P_p : ℂ) * h ω + I₁ ω + I₂ ω + w ω‖ ^ 2 ∂P =
      P_p * (∫ ω, ‖h ω‖ ^ 2 ∂P) + (∫ ω, ‖I₁ ω‖ ^ 2 ∂P) +
        (∫ ω, ‖I₂ ω‖ ^ 2 ∂P) + (∫ ω, ‖w ω‖ ^ 2 ∂P) := by
  let sh : Ω → ℂ := fun ω ↦ (Real.sqrt P_p : ℂ) * h ω
  have hsh : MeasureTheory.MemLp sh 2 P := hh.const_mul (Real.sqrt P_p : ℂ)
  have h1 : MeasureTheory.MemLp (fun ω ↦ sh ω + I₁ ω) 2 P := hsh.add hI₁
  have h2 : MeasureTheory.MemLp (fun ω ↦ sh ω + I₁ ω + I₂ ω) 2 P := h1.add hI₂
  have hshI₁ : ∫ ω, sh ω * star (I₁ ω) ∂P = 0 := by
    simp_rw [sh, mul_assoc]
    rw [MeasureTheory.integral_const_mul, hhI₁, mul_zero]
  have hshI₂ : ∫ ω, sh ω * star (I₂ ω) ∂P = 0 := by
    simp_rw [sh, mul_assoc]
    rw [MeasureTheory.integral_const_mul, hhI₂, mul_zero]
  have hshw : ∫ ω, sh ω * star (w ω) ∂P = 0 := by
    simp_rw [sh, mul_assoc]
    rw [MeasureTheory.integral_const_mul, hhw, mul_zero]
  have hcross1 : ∫ ω, (sh ω + I₁ ω) * star (I₂ ω) ∂P = 0 := by
    simp_rw [add_mul]
    rw [MeasureTheory.integral_add (integrable_mul_star hsh hI₂) (integrable_mul_star hI₁ hI₂),
      hshI₂, hI₁I₂, add_zero]
  have hcross2 : ∫ ω, (sh ω + I₁ ω + I₂ ω) * star (w ω) ∂P = 0 := by
    simp_rw [add_mul]
    have hsum1 : MeasureTheory.Integrable (fun ω ↦ sh ω * star (w ω) + I₁ ω * star (w ω)) P :=
      (integrable_mul_star hsh hw).add (integrable_mul_star hI₁ hw)
    rw [MeasureTheory.integral_add hsum1 (integrable_mul_star hI₂ hw),
        MeasureTheory.integral_add (integrable_mul_star hsh hw) (integrable_mul_star hI₁ hw),
        hshw, hI₁w, hI₂w, add_zero, add_zero]
  have hnorm_sh : ∫ ω, ‖sh ω‖ ^ 2 ∂P = P_p * ∫ ω, ‖h ω‖ ^ 2 ∂P := by
    rw [integral_norm_sq_const_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg P_p),
      Real.sq_sqrt hP]
  calc
    ∫ ω, ‖sh ω + I₁ ω + I₂ ω + w ω‖ ^ 2 ∂P
      = (∫ ω, ‖sh ω + I₁ ω + I₂ ω‖ ^ 2 ∂P) + (∫ ω, ‖w ω‖ ^ 2 ∂P) +
          2 * (∫ ω, (sh ω + I₁ ω + I₂ ω) * star (w ω) ∂P).re :=
        integral_norm_sq_add h2 hw
    _ = (∫ ω, ‖sh ω + I₁ ω‖ ^ 2 ∂P) + (∫ ω, ‖I₂ ω‖ ^ 2 ∂P) +
          2 * (∫ ω, (sh ω + I₁ ω) * star (I₂ ω) ∂P).re + (∫ ω, ‖w ω‖ ^ 2 ∂P) := by
        rw [hcross2, Complex.zero_re, mul_zero, add_zero, integral_norm_sq_add h1 hI₂]
    _ = (∫ ω, ‖sh ω‖ ^ 2 ∂P) + (∫ ω, ‖I₁ ω‖ ^ 2 ∂P) +
          2 * (∫ ω, sh ω * star (I₁ ω) ∂P).re + (∫ ω, ‖I₂ ω‖ ^ 2 ∂P) +
          (∫ ω, ‖w ω‖ ^ 2 ∂P) := by
        rw [hcross1, Complex.zero_re, mul_zero, add_zero, integral_norm_sq_add hsh hI₁]
    _ = P_p * (∫ ω, ‖h ω‖ ^ 2 ∂P) + (∫ ω, ‖I₁ ω‖ ^ 2 ∂P) +
          (∫ ω, ‖I₂ ω‖ ^ 2 ∂P) + (∫ ω, ‖w ω‖ ^ 2 ∂P) := by
        rw [hshI₁, Complex.zero_re, mul_zero, add_zero, hnorm_sh]

/-- Cross-covariance $\mathbb{E}\{h y^*\} = \sqrt{P_p}\,\mathbb{E}\{|h|^2\}$ between the channel
gain $h$ and the noisy pilot observation $y = \sqrt{P_p}\, h + \mathcal{I}_1 + \mathcal{I}_2 + w$
when $h$ is uncorrelated with $\mathcal{I}_1$, $\mathcal{I}_2$, and $w$. -/
theorem integral_channel_mul_conj_pilotObs {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} (P_p : ℝ) {h I₁ I₂ w : Ω → ℂ}
    (hh : MeasureTheory.MemLp h 2 P) (hI₁ : MeasureTheory.MemLp I₁ 2 P)
    (hI₂ : MeasureTheory.MemLp I₂ 2 P) (hw : MeasureTheory.MemLp w 2 P)
    (hhI₁ : ∫ ω, h ω * star (I₁ ω) ∂P = 0) (hhI₂ : ∫ ω, h ω * star (I₂ ω) ∂P = 0)
    (hhw : ∫ ω, h ω * star (w ω) ∂P = 0) :
    ∫ ω, h ω * star ((Real.sqrt P_p : ℂ) * h ω + I₁ ω + I₂ ω + w ω) ∂P =
      ((Real.sqrt P_p * (∫ ω, ‖h ω‖ ^ 2 ∂P) : ℝ) : ℂ) := by
  have hpoint : ∀ ω, h ω * star ((Real.sqrt P_p : ℂ) * h ω + I₁ ω + I₂ ω + w ω) =
      (Real.sqrt P_p : ℂ) * (h ω * star (h ω)) + h ω * star (I₁ ω) +
        h ω * star (I₂ ω) + h ω * star (w ω) := by
    intro ω
    simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  simp_rw [hpoint]
  have h0 : MeasureTheory.Integrable (fun ω ↦ (Real.sqrt P_p : ℂ) * (h ω * star (h ω))) P :=
    (integrable_mul_star hh hh).const_mul _
  have h1 : MeasureTheory.Integrable (fun ω ↦ h ω * star (I₁ ω)) P := integrable_mul_star hh hI₁
  have h2 : MeasureTheory.Integrable (fun ω ↦ h ω * star (I₂ ω)) P := integrable_mul_star hh hI₂
  have h3 : MeasureTheory.Integrable (fun ω ↦ h ω * star (w ω)) P := integrable_mul_star hh hw
  have h01 : MeasureTheory.Integrable
      (fun ω ↦ (Real.sqrt P_p : ℂ) * (h ω * star (h ω)) + h ω * star (I₁ ω)) P :=
    h0.add h1
  have h012 : MeasureTheory.Integrable
      (fun ω ↦ (Real.sqrt P_p : ℂ) * (h ω * star (h ω)) + h ω * star (I₁ ω) +
        h ω * star (I₂ ω)) P :=
    h01.add h2
  rw [MeasureTheory.integral_add h012 h3,
      MeasureTheory.integral_add h01 h2,
      MeasureTheory.integral_add h0 h1,
      MeasureTheory.integral_const_mul, integral_mul_star_self,
      hhI₁, hhI₂, hhw, add_zero, add_zero, add_zero, Complex.ofReal_mul]

/-- Orthogonality of the linear MMSE estimation error $\varepsilon = h - c^* y$ to the received
pilot observation $y = \sqrt{P_p}\, h + \mathcal{I}_1 + \mathcal{I}_2 + w$. -/
theorem mmseCoeffExact_orthogonality_obs {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {P_p : ℝ} (hP : 0 ≤ P_p) {h I₁ I₂ w : Ω → ℂ}
    (hh : MeasureTheory.MemLp h 2 P) (hI₁ : MeasureTheory.MemLp I₁ 2 P)
    (hI₂ : MeasureTheory.MemLp I₂ 2 P) (hw : MeasureTheory.MemLp w 2 P)
    (hhI₁ : ∫ ω, h ω * star (I₁ ω) ∂P = 0) (hhI₂ : ∫ ω, h ω * star (I₂ ω) ∂P = 0)
    (hhw : ∫ ω, h ω * star (w ω) ∂P = 0) (hI₁I₂ : ∫ ω, I₁ ω * star (I₂ ω) ∂P = 0)
    (hI₁w : ∫ ω, I₁ ω * star (w ω) ∂P = 0) (hI₂w : ∫ ω, I₂ ω * star (w ω) ∂P = 0)
    (hden : 0 < P_p * (∫ ω, ‖h ω‖ ^ 2 ∂P) + (∫ ω, ‖I₁ ω‖ ^ 2 ∂P) +
      (∫ ω, ‖I₂ ω‖ ^ 2 ∂P) + (∫ ω, ‖w ω‖ ^ 2 ∂P)) :
    let y : Ω → ℂ := fun ω ↦ (Real.sqrt P_p : ℂ) * h ω + I₁ ω + I₂ ω + w ω
    let cstar : ℝ := mmseCoeffExact P_p (∫ ω, ‖h ω‖ ^ 2 ∂P) (∫ ω, ‖I₁ ω‖ ^ 2 ∂P)
      (∫ ω, ‖I₂ ω‖ ^ 2 ∂P) (∫ ω, ‖w ω‖ ^ 2 ∂P)
    ∫ ω, (h ω - (cstar : ℂ) * y ω) * star (y ω) ∂P = 0 := by
  intro y cstar
  have hy : MeasureTheory.MemLp y 2 P :=
    (((hh.const_mul (Real.sqrt P_p : ℂ)).add hI₁).add hI₂).add hw
  have hpoint : ∀ ω, (h ω - (cstar : ℂ) * y ω) * star (y ω) =
      h ω * star (y ω) - (cstar : ℂ) * (y ω * star (y ω)) := by
    intro ω
    ring
  simp_rw [hpoint]
  rw [MeasureTheory.integral_sub (integrable_mul_star hh hy)
        ((integrable_mul_star hy hy).const_mul _),
      MeasureTheory.integral_const_mul, integral_mul_star_self,
      integral_channel_mul_conj_pilotObs P_p hh hI₁ hI₂ hw hhI₁ hhI₂ hhw,
      integral_norm_sq_pilotObs hP hh hI₁ hI₂ hw hhI₁ hhI₂ hhw hI₁I₂ hI₁w hI₂w]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sub]
  have hne : P_p * (∫ ω, ‖h ω‖ ^ 2 ∂P) + (∫ ω, ‖I₁ ω‖ ^ 2 ∂P) +
      (∫ ω, ‖I₂ ω‖ ^ 2 ∂P) + (∫ ω, ‖w ω‖ ^ 2 ∂P) ≠ 0 := ne_of_gt hden
  have hreal : Real.sqrt P_p * (∫ ω, ‖h ω‖ ^ 2 ∂P) -
      cstar * (P_p * (∫ ω, ‖h ω‖ ^ 2 ∂P) + (∫ ω, ‖I₁ ω‖ ^ 2 ∂P) +
        (∫ ω, ‖I₂ ω‖ ^ 2 ∂P) + (∫ ω, ‖w ω‖ ^ 2 ∂P)) = 0 := by
    dsimp [cstar, mmseCoeffExact]
    rw [div_mul_cancel₀ _ hne, sub_self]
  rw [hreal, Complex.ofReal_zero]

/-- Orthogonality principle $\mathbb{E}\{\varepsilon \hat{h}^*\} = 0$ between the linear MMSE
estimation error $\varepsilon = h - \hat{h}$ and the MMSE estimate $\hat{h} = c^* y$. -/
theorem mmseCoeffExact_orthogonality {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {P_p : ℝ} (hP : 0 ≤ P_p) {h I₁ I₂ w : Ω → ℂ}
    (hh : MeasureTheory.MemLp h 2 P) (hI₁ : MeasureTheory.MemLp I₁ 2 P)
    (hI₂ : MeasureTheory.MemLp I₂ 2 P) (hw : MeasureTheory.MemLp w 2 P)
    (hhI₁ : ∫ ω, h ω * star (I₁ ω) ∂P = 0) (hhI₂ : ∫ ω, h ω * star (I₂ ω) ∂P = 0)
    (hhw : ∫ ω, h ω * star (w ω) ∂P = 0) (hI₁I₂ : ∫ ω, I₁ ω * star (I₂ ω) ∂P = 0)
    (hI₁w : ∫ ω, I₁ ω * star (w ω) ∂P = 0) (hI₂w : ∫ ω, I₂ ω * star (w ω) ∂P = 0)
    (hden : 0 < P_p * (∫ ω, ‖h ω‖ ^ 2 ∂P) + (∫ ω, ‖I₁ ω‖ ^ 2 ∂P) +
      (∫ ω, ‖I₂ ω‖ ^ 2 ∂P) + (∫ ω, ‖w ω‖ ^ 2 ∂P)) :
    let y : Ω → ℂ := fun ω ↦ (Real.sqrt P_p : ℂ) * h ω + I₁ ω + I₂ ω + w ω
    let cstar : ℝ := mmseCoeffExact P_p (∫ ω, ‖h ω‖ ^ 2 ∂P) (∫ ω, ‖I₁ ω‖ ^ 2 ∂P)
      (∫ ω, ‖I₂ ω‖ ^ 2 ∂P) (∫ ω, ‖w ω‖ ^ 2 ∂P)
    ∫ ω, (h ω - (cstar : ℂ) * y ω) * star ((cstar : ℂ) * y ω) ∂P = 0 := by
  intro y cstar
  have hpoint : ∀ ω, (h ω - (cstar : ℂ) * y ω) * star ((cstar : ℂ) * y ω) =
      (cstar : ℂ) * ((h ω - (cstar : ℂ) * y ω) * star (y ω)) := by
    intro ω
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  simp_rw [hpoint]
  rw [MeasureTheory.integral_const_mul,
    mmseCoeffExact_orthogonality_obs hP hh hI₁ hI₂ hw hhI₁ hhI₂ hhw hI₁I₂ hI₁w hI₂w hden,
    mul_zero]

/-- Linear MMSE optimality: for every complex scaling coefficient $c \in \mathbb{C}$, the exact
coefficient $c^* = \mathrm{mmseCoeffExact}(P_p, \beta, v_1, v_2, v_n)$ minimizes the mean-squared
channel estimation error $\mathbb{E}\{|h - c y|^2\}$. -/
theorem mmseCoeffExact_minimizes_mse {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {P_p : ℝ} (hP : 0 ≤ P_p) {h I₁ I₂ w : Ω → ℂ}
    (hh : MeasureTheory.MemLp h 2 P) (hI₁ : MeasureTheory.MemLp I₁ 2 P)
    (hI₂ : MeasureTheory.MemLp I₂ 2 P) (hw : MeasureTheory.MemLp w 2 P)
    (hhI₁ : ∫ ω, h ω * star (I₁ ω) ∂P = 0) (hhI₂ : ∫ ω, h ω * star (I₂ ω) ∂P = 0)
    (hhw : ∫ ω, h ω * star (w ω) ∂P = 0) (hI₁I₂ : ∫ ω, I₁ ω * star (I₂ ω) ∂P = 0)
    (hI₁w : ∫ ω, I₁ ω * star (w ω) ∂P = 0) (hI₂w : ∫ ω, I₂ ω * star (w ω) ∂P = 0)
    (hden : 0 < P_p * (∫ ω, ‖h ω‖ ^ 2 ∂P) + (∫ ω, ‖I₁ ω‖ ^ 2 ∂P) +
      (∫ ω, ‖I₂ ω‖ ^ 2 ∂P) + (∫ ω, ‖w ω‖ ^ 2 ∂P))
    (c : ℂ) :
    let y : Ω → ℂ := fun ω ↦ (Real.sqrt P_p : ℂ) * h ω + I₁ ω + I₂ ω + w ω
    let cstar : ℝ := mmseCoeffExact P_p (∫ ω, ‖h ω‖ ^ 2 ∂P) (∫ ω, ‖I₁ ω‖ ^ 2 ∂P)
      (∫ ω, ‖I₂ ω‖ ^ 2 ∂P) (∫ ω, ‖w ω‖ ^ 2 ∂P)
    ∫ ω, ‖h ω - (cstar : ℂ) * y ω‖ ^ 2 ∂P ≤ ∫ ω, ‖h ω - c * y ω‖ ^ 2 ∂P := by
  intro y cstar
  let ε : Ω → ℂ := fun ω ↦ h ω - (cstar : ℂ) * y ω
  let δ : Ω → ℂ := fun ω ↦ ((cstar : ℂ) - c) * y ω
  have hy : MeasureTheory.MemLp y 2 P :=
    (((hh.const_mul (Real.sqrt P_p : ℂ)).add hI₁).add hI₂).add hw
  have hε : MeasureTheory.MemLp ε 2 P := hh.sub (hy.const_mul (cstar : ℂ))
  have hδ : MeasureTheory.MemLp δ 2 P := hy.const_mul ((cstar : ℂ) - c)
  have hsplit : ∀ ω, h ω - c * y ω = ε ω + δ ω := by
    intro ω
    dsimp [ε, δ]
    ring
  have hcross : ∫ ω, ε ω * star (δ ω) ∂P = 0 := by
    have hpt : ∀ ω, ε ω * star (δ ω) = star ((cstar : ℂ) - c) * (ε ω * star (y ω)) := by
      intro ω
      dsimp [δ]
      rw [map_mul]
      ring
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul,
      mmseCoeffExact_orthogonality_obs hP hh hI₁ hI₂ hw hhI₁ hhI₂ hhw hI₁I₂ hI₁w hI₂w hden,
      mul_zero]
  have hnonneg : 0 ≤ ∫ ω, ‖δ ω‖ ^ 2 ∂P :=
    MeasureTheory.integral_nonneg fun ω ↦ sq_nonneg ‖δ ω‖
  simp_rw [hsplit]
  rw [integral_norm_sq_add hε hδ, hcross, Complex.zero_re, mul_zero, add_zero]
  linarith

/-- Second moment of the linear MMSE channel estimate $\hat{h} = c^* y$:
$\mathbb{E}\{|\hat{h}|^2\} = \sqrt{P_p}\,\beta c^*$. -/
theorem integral_norm_sq_mmseEstimate {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {P_p : ℝ} (hP : 0 ≤ P_p) {h I₁ I₂ w : Ω → ℂ}
    (hh : MeasureTheory.MemLp h 2 P) (hI₁ : MeasureTheory.MemLp I₁ 2 P)
    (hI₂ : MeasureTheory.MemLp I₂ 2 P) (hw : MeasureTheory.MemLp w 2 P)
    (hhI₁ : ∫ ω, h ω * star (I₁ ω) ∂P = 0) (hhI₂ : ∫ ω, h ω * star (I₂ ω) ∂P = 0)
    (hhw : ∫ ω, h ω * star (w ω) ∂P = 0) (hI₁I₂ : ∫ ω, I₁ ω * star (I₂ ω) ∂P = 0)
    (hI₁w : ∫ ω, I₁ ω * star (w ω) ∂P = 0) (hI₂w : ∫ ω, I₂ ω * star (w ω) ∂P = 0)
    (hden : 0 < P_p * (∫ ω, ‖h ω‖ ^ 2 ∂P) + (∫ ω, ‖I₁ ω‖ ^ 2 ∂P) +
      (∫ ω, ‖I₂ ω‖ ^ 2 ∂P) + (∫ ω, ‖w ω‖ ^ 2 ∂P)) :
    let y : Ω → ℂ := fun ω ↦ (Real.sqrt P_p : ℂ) * h ω + I₁ ω + I₂ ω + w ω
    let cstar : ℝ := mmseCoeffExact P_p (∫ ω, ‖h ω‖ ^ 2 ∂P) (∫ ω, ‖I₁ ω‖ ^ 2 ∂P)
      (∫ ω, ‖I₂ ω‖ ^ 2 ∂P) (∫ ω, ‖w ω‖ ^ 2 ∂P)
    ∫ ω, ‖(cstar : ℂ) * y ω‖ ^ 2 ∂P = Real.sqrt P_p * (∫ ω, ‖h ω‖ ^ 2 ∂P) * cstar := by
  intro y cstar
  rw [integral_norm_sq_const_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    integral_norm_sq_pilotObs hP hh hI₁ hI₂ hw hhI₁ hhI₂ hhw hI₁I₂ hI₁w hI₂w]
  have hne : P_p * (∫ ω, ‖h ω‖ ^ 2 ∂P) + (∫ ω, ‖I₁ ω‖ ^ 2 ∂P) +
      (∫ ω, ‖I₂ ω‖ ^ 2 ∂P) + (∫ ω, ‖w ω‖ ^ 2 ∂P) ≠ 0 := ne_of_gt hden
  calc
    cstar ^ 2 * (P_p * (∫ ω, ‖h ω‖ ^ 2 ∂P) + (∫ ω, ‖I₁ ω‖ ^ 2 ∂P) +
        (∫ ω, ‖I₂ ω‖ ^ 2 ∂P) + (∫ ω, ‖w ω‖ ^ 2 ∂P))
      = (cstar * (P_p * (∫ ω, ‖h ω‖ ^ 2 ∂P) + (∫ ω, ‖I₁ ω‖ ^ 2 ∂P) +
          (∫ ω, ‖I₂ ω‖ ^ 2 ∂P) + (∫ ω, ‖w ω‖ ^ 2 ∂P))) * cstar := by ring
    _ = Real.sqrt P_p * (∫ ω, ‖h ω‖ ^ 2 ∂P) * cstar := by
        dsimp [cstar, mmseCoeffExact]
        rw [div_mul_cancel₀ _ hne]

/-- Mean-squared estimation error variance $\mathbb{E}\{|\varepsilon|^2\} = \beta - \sqrt{P_p}\beta
c^*$ for $\varepsilon = h - c^* y$, obtained from the Pythagorean decomposition
$\mathbb{E}\{|h|^2\} = \mathbb{E}\{|\varepsilon|^2\} + \mathbb{E}\{|\hat{h}|^2\}$. -/
theorem integral_norm_sq_mmseError {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {P_p : ℝ} (hP : 0 ≤ P_p) {h I₁ I₂ w : Ω → ℂ}
    (hh : MeasureTheory.MemLp h 2 P) (hI₁ : MeasureTheory.MemLp I₁ 2 P)
    (hI₂ : MeasureTheory.MemLp I₂ 2 P) (hw : MeasureTheory.MemLp w 2 P)
    (hhI₁ : ∫ ω, h ω * star (I₁ ω) ∂P = 0) (hhI₂ : ∫ ω, h ω * star (I₂ ω) ∂P = 0)
    (hhw : ∫ ω, h ω * star (w ω) ∂P = 0) (hI₁I₂ : ∫ ω, I₁ ω * star (I₂ ω) ∂P = 0)
    (hI₁w : ∫ ω, I₁ ω * star (w ω) ∂P = 0) (hI₂w : ∫ ω, I₂ ω * star (w ω) ∂P = 0)
    (hden : 0 < P_p * (∫ ω, ‖h ω‖ ^ 2 ∂P) + (∫ ω, ‖I₁ ω‖ ^ 2 ∂P) +
      (∫ ω, ‖I₂ ω‖ ^ 2 ∂P) + (∫ ω, ‖w ω‖ ^ 2 ∂P)) :
    let y : Ω → ℂ := fun ω ↦ (Real.sqrt P_p : ℂ) * h ω + I₁ ω + I₂ ω + w ω
    let cstar : ℝ := mmseCoeffExact P_p (∫ ω, ‖h ω‖ ^ 2 ∂P) (∫ ω, ‖I₁ ω‖ ^ 2 ∂P)
      (∫ ω, ‖I₂ ω‖ ^ 2 ∂P) (∫ ω, ‖w ω‖ ^ 2 ∂P)
    ∫ ω, ‖h ω - (cstar : ℂ) * y ω‖ ^ 2 ∂P =
      (∫ ω, ‖h ω‖ ^ 2 ∂P) - Real.sqrt P_p * (∫ ω, ‖h ω‖ ^ 2 ∂P) * cstar := by
  intro y cstar
  let h_hat : Ω → ℂ := fun ω ↦ (cstar : ℂ) * y ω
  let ε : Ω → ℂ := fun ω ↦ h ω - h_hat ω
  have hy : MeasureTheory.MemLp y 2 P :=
    (((hh.const_mul (Real.sqrt P_p : ℂ)).add hI₁).add hI₂).add hw
  have hhat : MeasureTheory.MemLp h_hat 2 P := hy.const_mul (cstar : ℂ)
  have hε : MeasureTheory.MemLp ε 2 P := hh.sub hhat
  have hdecomp : ∀ ω, h ω = ε ω + h_hat ω := fun ω ↦ by
    dsimp [ε]
    ring
  have hpyth : ∫ ω, ‖h ω‖ ^ 2 ∂P = (∫ ω, ‖ε ω‖ ^ 2 ∂P) + (∫ ω, ‖h_hat ω‖ ^ 2 ∂P) := by
    calc
      ∫ ω, ‖h ω‖ ^ 2 ∂P = ∫ ω, ‖ε ω + h_hat ω‖ ^ 2 ∂P := by simp_rw [hdecomp]
      _ = (∫ ω, ‖ε ω‖ ^ 2 ∂P) + (∫ ω, ‖h_hat ω‖ ^ 2 ∂P) +
            2 * (∫ ω, ε ω * star (h_hat ω) ∂P).re :=
          integral_norm_sq_add hε hhat
      _ = (∫ ω, ‖ε ω‖ ^ 2 ∂P) + (∫ ω, ‖h_hat ω‖ ^ 2 ∂P) := by
          rw [mmseCoeffExact_orthogonality hP hh hI₁ hI₂ hw hhI₁ hhI₂ hhw hI₁I₂ hI₁w hI₂w hden,
            Complex.zero_re, mul_zero, add_zero]
  have hest : ∫ ω, ‖h_hat ω‖ ^ 2 ∂P = Real.sqrt P_p * (∫ ω, ‖h ω‖ ^ 2 ∂P) * cstar :=
    integral_norm_sq_mmseEstimate hP hh hI₁ hI₂ hw hhI₁ hhI₂ hhw hI₁I₂ hI₁w hI₂w hden
  linarith

/-- Exact variance of the fractional-Doppler data self-interference sum
$\mathcal{I}_1 = \sqrt{\rho_u} \sum_{i=1}^{L_{pq}} \sum_{c \in C} h_i \alpha_{i,c} x_{i,c}$ on
$(\Omega, P)$ when the path channel gains $\{h_i\}$ are pairwise independent zero-mean $L^2$, the
data symbols $\{x_{i,c}\}_{c \in C}$ are pairwise independent zero-mean unit-variance for each path
$i$, and the channel-gain family $h$ is independent of the data-symbol family $x$. -/
theorem integral_norm_sq_selfInterference {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {L_pq : ℕ} (C : Finset ℤ) {ρ_u : ℝ} (hρ : 0 ≤ ρ_u)
    (α : Fin L_pq → ℤ → ℂ) {h : Fin L_pq → Ω → ℂ} {x : Fin L_pq → ℤ → Ω → ℂ}
    (hh : ∀ i, MeasureTheory.MemLp (h i) 2 P)
    (hx : ∀ i, ∀ c ∈ C, MeasureTheory.MemLp (x i c) 2 P)
    (hh_mean : ∀ i, ∫ ω, h i ω ∂P = 0)
    (hx_mean : ∀ i, ∀ c ∈ C, ∫ ω, x i c ω ∂P = 0)
    (hx_var : ∀ i, ∀ c ∈ C, ∫ ω, ‖x i c ω‖ ^ 2 ∂P = 1)
    (hh_indep : ∀ i i', i ≠ i' → ProbabilityTheory.IndepFun (h i) (h i') P)
    (hx_indep : ∀ i, ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ProbabilityTheory.IndepFun (x i c) (x i c') P)
    (hhx : ProbabilityTheory.IndepFun (fun ω i ↦ h i ω) (fun ω i c ↦ x i c ω) P) :
    ∫ ω, ‖(Real.sqrt ρ_u : ℂ) *
        ∑ i : Fin L_pq, ∑ c ∈ C, h i ω * α i c * x i c ω‖ ^ 2 ∂P =
      ρ_u * ∑ i : Fin L_pq, (∫ ω, ‖h i ω‖ ^ 2 ∂P) * ∑ c ∈ C, ‖α i c‖ ^ 2 := by
  let S : Ω → ℂ := fun ω ↦ ∑ i : Fin L_pq, ∑ c ∈ C, h i ω * α i c * x i c ω
  have hscale : ∫ ω, ‖(Real.sqrt ρ_u : ℂ) * S ω‖ ^ 2 ∂P = ρ_u * ∫ ω, ‖S ω‖ ^ 2 ∂P := by
    rw [integral_norm_sq_const_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg ρ_u),
      Real.sq_sqrt hρ]
  rw [hscale]
  congr 1
  have hterm_indep : ∀ i i' c c',
      ProbabilityTheory.IndepFun
        (fun ω ↦ h i ω * star (h i' ω)) (fun ω ↦ x i c ω * star (x i' c' ω)) P := by
    intro i i' c c'
    have hf : Measurable (fun v : Fin L_pq → ℂ ↦ v i * star (v i')) :=
      (measurable_pi_apply i).mul (continuous_star.measurable.comp (measurable_pi_apply i'))
    have hg1 : Measurable (fun u : Fin L_pq → ℤ → ℂ ↦ u i c) :=
      (measurable_pi_apply c).comp (measurable_pi_apply i)
    have hg2 : Measurable (fun u : Fin L_pq → ℤ → ℂ ↦ star (u i' c')) :=
      continuous_star.measurable.comp ((measurable_pi_apply c').comp (measurable_pi_apply i'))
    have hg : Measurable (fun u : Fin L_pq → ℤ → ℂ ↦ u i c * star (u i' c')) := hg1.mul hg2
    exact hhx.comp hf hg
  have hterm_int : ∀ i i', ∀ c ∈ C, ∀ c' ∈ C,
      MeasureTheory.Integrable
        (fun ω ↦ (α i c * star (α i' c')) *
          ((h i ω * star (h i' ω)) * (x i c ω * star (x i' c' ω)))) P := by
    intro i i' c hc c' hc'
    exact ((hterm_indep i i' c c').integrable_mul
      (integrable_mul_star (hh i) (hh i'))
      (integrable_mul_star (hx i c hc) (hx i' c' hc'))).const_mul _
  have hexpand : ∀ ω, S ω * star (S ω) =
      ∑ i : Fin L_pq, ∑ c ∈ C, ∑ i' : Fin L_pq, ∑ c' ∈ C,
        (α i c * star (α i' c')) *
          ((h i ω * star (h i' ω)) * (x i c ω * star (x i' c' ω))) := by
    intro ω
    dsimp [S]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    simp only [map_mul]
    ring
  have hS_complex : ((∫ ω, ‖S ω‖ ^ 2 ∂P : ℝ) : ℂ) =
      ((∑ i : Fin L_pq, (∫ ω, ‖h i ω‖ ^ 2 ∂P) * ∑ c ∈ C, ‖α i c‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_mul_star_self]
    simp_rw [hexpand]
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun c hc ↦
        MeasureTheory.integrable_finsetSum _ fun i' _ ↦
          MeasureTheory.integrable_finsetSum _ fun c' hc' ↦ hterm_int i i' c hc c' hc']
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun c hc ↦
      MeasureTheory.integrable_finsetSum _ fun i' _ ↦
        MeasureTheory.integrable_finsetSum _ fun c' hc' ↦ hterm_int i i' c hc c' hc',
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun i' _ ↦
      MeasureTheory.integrable_finsetSum _ fun c' hc' ↦ hterm_int i i' c hc c' hc']
    rw [Finset.sum_eq_single i]
    · rw [MeasureTheory.integral_finsetSum _ fun c' hc' ↦ hterm_int i i c hc c' hc']
      rw [Finset.sum_eq_single c]
      · rw [MeasureTheory.integral_const_mul,
          (hterm_indep i i c c).integral_fun_mul_eq_mul_integral
            (integrable_mul_star (hh i) (hh i)).aestronglyMeasurable
            (integrable_mul_star (hx i c hc) (hx i c hc)).aestronglyMeasurable,
          integral_mul_star_self, integral_mul_star_self, hx_var i c hc,
          mul_star_eq_ofReal_norm_sq]
        simp only [Complex.ofReal_one, mul_one]
        push_cast
        ring
      · intro c' hc' hne
        rw [MeasureTheory.integral_const_mul,
          (hterm_indep i i c c').integral_fun_mul_eq_mul_integral
            (integrable_mul_star (hh i) (hh i)).aestronglyMeasurable
            (integrable_mul_star (hx i c hc) (hx i c' hc')).aestronglyMeasurable]
        have hx0 : ∫ ω, x i c ω * star (x i c' ω) ∂P = 0 := by
          have hind : ProbabilityTheory.IndepFun (x i c) (fun ω ↦ star (x i c' ω)) P :=
            (hx_indep i c hc c' hc' hne.symm).comp measurable_id continuous_star.measurable
          rw [hind.integral_fun_mul_eq_mul_integral
            (hx i c hc).aestronglyMeasurable (memLp_star (hx i c' hc')).aestronglyMeasurable,
            hx_mean i c hc, zero_mul]
        rw [hx0, mul_zero, mul_zero]
      · intro hnot
        exact absurd hc hnot
    · intro i' _ hne
      rw [MeasureTheory.integral_finsetSum _ fun c' hc' ↦ hterm_int i i' c hc c' hc']
      refine Finset.sum_eq_zero fun c' hc' ↦ ?_
      rw [MeasureTheory.integral_const_mul,
        (hterm_indep i i' c c').integral_fun_mul_eq_mul_integral
          (integrable_mul_star (hh i) (hh i')).aestronglyMeasurable
          (integrable_mul_star (hx i c hc) (hx i' c' hc')).aestronglyMeasurable]
      have hh0 : ∫ ω, h i ω * star (h i' ω) ∂P = 0 := by
        have hind : ProbabilityTheory.IndepFun (h i) (fun ω ↦ star (h i' ω)) P :=
          (hh_indep i i' hne.symm).comp measurable_id continuous_star.measurable
        rw [hind.integral_fun_mul_eq_mul_integral
          (hh i).aestronglyMeasurable (memLp_star (hh i')).aestronglyMeasurable,
          hh_mean i, zero_mul]
      rw [hh0, zero_mul, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  exact Complex.ofReal_injective hS_complex

/-! ### 3. Closed-Form MMSE Variance Identities -/

/-- Exact variance $\mathbb{E}\{|\mathcal{I}_1(k, \ell)|^2\} =
\rho_u \left(\sum_{i=1}^{L_{pq}} \beta_{pq,i}\right) \sum_{c \notin \mathcal{K}}
|\alpha[k, \ell, c]|^2$ of the $q$-th user's fractional-Doppler data self-interference. -/
noncomputable def selfInterferenceVarExact {L_pq : ℕ} (ρ_u : ℝ) (β_pq : Fin L_pq → ℝ)
    (sumAlphaSqOutside : ℝ) : ℝ :=
  ρ_u * (∑ i : Fin L_pq, β_pq i) * sumAlphaSqOutside

theorem selfInterferenceVarExact_def {L_pq : ℕ} (ρ_u : ℝ) (β_pq : Fin L_pq → ℝ)
    (sumAlphaSqOutside : ℝ) :
    selfInterferenceVarExact ρ_u β_pq sumAlphaSqOutside =
      ρ_u * (∑ i : Fin L_pq, β_pq i) * sumAlphaSqOutside := by
  rfl

/-- When the Doppler cross-talk weights $\alpha(c)$ are independent of the path index $i$, the
probabilistic self-interference variance `integral_norm_sq_selfInterference` coincides with
`selfInterferenceVarExact`. -/
theorem integral_norm_sq_selfInterference_eq_selfInterferenceVarExact
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {L_pq : ℕ} (C : Finset ℤ) {ρ_u : ℝ} (hρ : 0 ≤ ρ_u) (α : ℤ → ℂ)
    {h : Fin L_pq → Ω → ℂ} {x : Fin L_pq → ℤ → Ω → ℂ}
    (hh : ∀ i, MeasureTheory.MemLp (h i) 2 P)
    (hx : ∀ i, ∀ c ∈ C, MeasureTheory.MemLp (x i c) 2 P)
    (hh_mean : ∀ i, ∫ ω, h i ω ∂P = 0)
    (hx_mean : ∀ i, ∀ c ∈ C, ∫ ω, x i c ω ∂P = 0)
    (hx_var : ∀ i, ∀ c ∈ C, ∫ ω, ‖x i c ω‖ ^ 2 ∂P = 1)
    (hh_indep : ∀ i i', i ≠ i' → ProbabilityTheory.IndepFun (h i) (h i') P)
    (hx_indep : ∀ i, ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ProbabilityTheory.IndepFun (x i c) (x i c') P)
    (hhx : ProbabilityTheory.IndepFun (fun ω i ↦ h i ω) (fun ω i c ↦ x i c ω) P) :
    ∫ ω, ‖(Real.sqrt ρ_u : ℂ) *
        ∑ i : Fin L_pq, ∑ c ∈ C, h i ω * α c * x i c ω‖ ^ 2 ∂P =
      selfInterferenceVarExact ρ_u (fun i ↦ ∫ ω, ‖h i ω‖ ^ 2 ∂P) (∑ c ∈ C, ‖α c‖ ^ 2) := by
  rw [integral_norm_sq_selfInterference C hρ (fun _ c ↦ α c) hh hx hh_mean hx_mean hx_var
    hh_indep hx_indep hhx, selfInterferenceVarExact, ← Finset.sum_mul, mul_assoc]

/-- Rectangular-window approximation
$\frac{\rho_u (N - 4 k_{\max} - 4 \hat{k} - 1)}{N^2} \sum_{i=1}^{L_{pq}} \beta_{pq,i}$ for the
self-interference variance $\mathbb{E}\{|\mathcal{I}_1(k, \ell)|^2\}$, obtained from
$|\alpha[k, \ell, c]|^2 \approx 1 / N^2$ over the $N - (4 k_{\max} + 4 \hat{k} + 1)$ Doppler
indices outside $\mathcal{K}$. -/
noncomputable def selfInterferenceVarApprox {L_pq : ℕ} (N k_max k_hat : ℕ) (ρ_u : ℝ)
    (β_pq : Fin L_pq → ℝ) : ℝ :=
  (ρ_u * ((N : ℝ) - 4 * (k_max : ℝ) - 4 * (k_hat : ℝ) - 1) / ((N : ℝ) ^ 2)) *
    ∑ i : Fin L_pq, β_pq i

theorem selfInterferenceVarApprox_def {L_pq : ℕ} (N k_max k_hat : ℕ) (ρ_u : ℝ)
    (β_pq : Fin L_pq → ℝ) :
    selfInterferenceVarApprox N k_max k_hat ρ_u β_pq =
      (ρ_u * ((N : ℝ) - 4 * (k_max : ℝ) - 4 * (k_hat : ℝ) - 1) / ((N : ℝ) ^ 2)) *
        ∑ i : Fin L_pq, β_pq i := by
  rfl

/-- Under the rectangular-window tail sum
$\sum_{c \notin \mathcal{K}} |\alpha[k, \ell, c]|^2 = (N - 4 k_{\max} - 4 \hat{k} - 1) / N^2$, the
exact self-interference variance `selfInterferenceVarExact` equals
`selfInterferenceVarApprox`. -/
theorem selfInterferenceVarExact_eq_approx {L_pq : ℕ} (N k_max k_hat : ℕ) (ρ_u : ℝ)
    (β_pq : Fin L_pq → ℝ) {sumAlphaSqOutside : ℝ}
    (hα : sumAlphaSqOutside =
      ((N : ℝ) - 4 * (k_max : ℝ) - 4 * (k_hat : ℝ) - 1) / ((N : ℝ) ^ 2)) :
    selfInterferenceVarExact ρ_u β_pq sumAlphaSqOutside =
      selfInterferenceVarApprox N k_max k_hat ρ_u β_pq := by
  rw [selfInterferenceVarExact, selfInterferenceVarApprox, hα]
  ring

/-- Rectangular-window approximation
$\frac{\rho_u}{N} \sum_{q' \neq q} \sum_{i=1}^{L_{pq'}} \beta_{pq',i}$ for the inter-user data
interference variance $\mathbb{E}\{|\mathcal{I}_2(k, \ell)|^2\}$. -/
noncomputable def otherUserInterferenceVarApprox {K_u : ℕ} (N : ℕ) (L_p : Fin K_u → ℕ)
    (ρ_u : ℝ) (β_p : ∀ q' : Fin K_u, Fin (L_p q') → ℝ) (q : Fin K_u) : ℝ :=
  (ρ_u / (N : ℝ)) * ∑ q' ∈ Finset.univ.erase q, ∑ i : Fin (L_p q'), β_p q' i

theorem otherUserInterferenceVarApprox_def {K_u : ℕ} (N : ℕ) (L_p : Fin K_u → ℕ)
    (ρ_u : ℝ) (β_p : ∀ q' : Fin K_u, Fin (L_p q') → ℝ) (q : Fin K_u) :
    otherUserInterferenceVarApprox N L_p ρ_u β_p q =
      (ρ_u / (N : ℝ)) * ∑ q' ∈ Finset.univ.erase q, ∑ i : Fin (L_p q'), β_p q' i := by
  rfl

/-- Normalized total data-interference factor
$\varXi = \frac{1}{N} \sum_{q'=1}^{K_u} \sum_{i=1}^{L_{pq'}} \beta_{pq',i} -
\frac{4 k_{\max} + 4 \hat{k} + 1}{N^2} \sum_{i=1}^{L_{pq}} \beta_{pq,i}$ in the MMSE estimator at
AP $p$ for user $q$. -/
noncomputable def mmseInterferenceXi {K_u : ℕ} (N k_max k_hat : ℕ) (L_p : Fin K_u → ℕ)
    (β_p : ∀ q' : Fin K_u, Fin (L_p q') → ℝ) (q : Fin K_u) : ℝ :=
  (1 / (N : ℝ)) * (∑ q' : Fin K_u, ∑ i : Fin (L_p q'), β_p q' i) -
    ((4 * (k_max : ℝ) + 4 * (k_hat : ℝ) + 1) / ((N : ℝ) ^ 2)) * (∑ i : Fin (L_p q), β_p q i)

theorem mmseInterferenceXi_def {K_u : ℕ} (N k_max k_hat : ℕ) (L_p : Fin K_u → ℕ)
    (β_p : ∀ q' : Fin K_u, Fin (L_p q') → ℝ) (q : Fin K_u) :
    mmseInterferenceXi N k_max k_hat L_p β_p q =
      (1 / (N : ℝ)) * (∑ q' : Fin K_u, ∑ i : Fin (L_p q'), β_p q' i) -
        ((4 * (k_max : ℝ) + 4 * (k_hat : ℝ) + 1) / ((N : ℝ) ^ 2)) *
          (∑ i : Fin (L_p q), β_p q i) := by
  rfl

/-- The sum of the self-interference variance approximation `selfInterferenceVarApprox` and the
inter-user interference variance approximation `otherUserInterferenceVarApprox` equals
$\rho_u \varXi$, where $\varXi$ is `mmseInterferenceXi`. -/
theorem selfInterferenceVarApprox_add_otherUserInterferenceVarApprox_eq_mul_xi
    {K_u : ℕ} (N k_max k_hat : ℕ) [NeZero N] (L_p : Fin K_u → ℕ) (ρ_u : ℝ)
    (β_p : ∀ q' : Fin K_u, Fin (L_p q') → ℝ) (q : Fin K_u) :
    selfInterferenceVarApprox N k_max k_hat ρ_u (β_p q) +
        otherUserInterferenceVarApprox N L_p ρ_u β_p q =
      ρ_u * mmseInterferenceXi N k_max k_hat L_p β_p q := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum :
      (∑ q' ∈ Finset.univ.erase q, ∑ i : Fin (L_p q'), β_p q' i) +
          (∑ i : Fin (L_p q), β_p q i) =
        ∑ q' : Fin K_u, ∑ i : Fin (L_p q'), β_p q' i :=
    Finset.sum_erase_add Finset.univ (fun q' ↦ ∑ i : Fin (L_p q'), β_p q' i) (Finset.mem_univ q)
  have herase :
      (∑ q' ∈ Finset.univ.erase q, ∑ i : Fin (L_p q'), β_p q' i) =
        (∑ q' : Fin K_u, ∑ i : Fin (L_p q'), β_p q' i) - (∑ i : Fin (L_p q), β_p q i) :=
    eq_sub_of_add_eq hsum
  rw [selfInterferenceVarApprox, otherUserInterferenceVarApprox, mmseInterferenceXi, herase]
  field_simp [hN]
  ring

/-- Normalized MMSE channel estimation scaling coefficient
$c_{pq,i} = \frac{\sqrt{\rho_p}\,\beta_{pq,i}}{\rho_p \beta_{pq,i} + \rho_u \varXi + 1}$, where
$\rho_p = P_p / \sigma_n^2$ is the normalized pilot SNR. -/
noncomputable def mmseCoeff (ρ_p ρ_u β_pqi Ξ : ℝ) : ℝ :=
  (Real.sqrt ρ_p * β_pqi) / (ρ_p * β_pqi + ρ_u * Ξ + 1)

theorem mmseCoeff_def (ρ_p ρ_u β_pqi Ξ : ℝ) :
    mmseCoeff ρ_p ρ_u β_pqi Ξ = (Real.sqrt ρ_p * β_pqi) / (ρ_p * β_pqi + ρ_u * Ξ + 1) := by
  rfl

/-- Under normalized noise variance ($\sigma_n^2 = 1$, $P_p = \rho_p$) and the rectangular-window
interference variance approximations, the exact MMSE coefficient `mmseCoeffExact` reduces to
`mmseCoeff`. -/
theorem mmseCoeffExact_eq_mmseCoeff {K_u : ℕ} (N k_max k_hat : ℕ) [NeZero N]
    (L_p : Fin K_u → ℕ) (ρ_p ρ_u : ℝ) (β_p : ∀ q' : Fin K_u, Fin (L_p q') → ℝ)
    (q : Fin K_u) (i : Fin (L_p q)) :
    mmseCoeffExact ρ_p (β_p q i)
        (selfInterferenceVarApprox N k_max k_hat ρ_u (β_p q))
        (otherUserInterferenceVarApprox N L_p ρ_u β_p q) 1 =
      mmseCoeff ρ_p ρ_u (β_p q i) (mmseInterferenceXi N k_max k_hat L_p β_p q) := by
  rw [mmseCoeffExact, mmseCoeff, add_assoc (ρ_p * β_p q i),
    selfInterferenceVarApprox_add_otherUserInterferenceVarApprox_eq_mul_xi]

/-- MMSE channel estimate variance
$\gamma_{pq,i} = \mathbb{E}\{|\hat{h}_{pq,i}|^2\} = \sqrt{\rho_p}\,\beta_{pq,i} c_{pq,i}$. -/
noncomputable def mmseEstimateVar (ρ_p ρ_u β_pqi Ξ : ℝ) : ℝ :=
  Real.sqrt ρ_p * β_pqi * mmseCoeff ρ_p ρ_u β_pqi Ξ

theorem mmseEstimateVar_def (ρ_p ρ_u β_pqi Ξ : ℝ) :
    mmseEstimateVar ρ_p ρ_u β_pqi Ξ = Real.sqrt ρ_p * β_pqi * mmseCoeff ρ_p ρ_u β_pqi Ξ := by
  rfl

/-- Closed-form expression
$\gamma_{pq,i} = \frac{\rho_p \beta_{pq,i}^2}{\rho_p \beta_{pq,i} + \rho_u \varXi + 1}$ for the
MMSE channel estimate variance when $\rho_p \ge 0$. -/
theorem mmseEstimateVar_eq_div {ρ_p : ℝ} (hρ : 0 ≤ ρ_p) (ρ_u β_pqi Ξ : ℝ) :
    mmseEstimateVar ρ_p ρ_u β_pqi Ξ =
      (ρ_p * β_pqi ^ 2) / (ρ_p * β_pqi + ρ_u * Ξ + 1) := by
  rw [mmseEstimateVar, mmseCoeff]
  have hsq : Real.sqrt ρ_p * Real.sqrt ρ_p = ρ_p := Real.mul_self_sqrt hρ
  calc
    Real.sqrt ρ_p * β_pqi * (Real.sqrt ρ_p * β_pqi / (ρ_p * β_pqi + ρ_u * Ξ + 1))
      = ((Real.sqrt ρ_p * Real.sqrt ρ_p) * β_pqi ^ 2) / (ρ_p * β_pqi + ρ_u * Ξ + 1) := by ring
    _ = (ρ_p * β_pqi ^ 2) / (ρ_p * β_pqi + ρ_u * Ξ + 1) := by rw [hsq]

/-- The MMSE channel estimate variance $\gamma_{pq,i}$ is nonnegative whenever
$\rho_p, \rho_u, \beta_{pq,i}, \varXi \ge 0$. -/
theorem mmseEstimateVar_nonneg {ρ_p ρ_u β_pqi Ξ : ℝ}
    (hρp : 0 ≤ ρ_p) (hρu : 0 ≤ ρ_u) (hβ : 0 ≤ β_pqi) (hΞ : 0 ≤ Ξ) :
    0 ≤ mmseEstimateVar ρ_p ρ_u β_pqi Ξ := by
  rw [mmseEstimateVar_eq_div hρp]
  positivity

/-- The MMSE channel estimate variance satisfies $\gamma_{pq,i} \le \beta_{pq,i}$ whenever
$\rho_p, \rho_u, \beta_{pq,i}, \varXi \ge 0$. -/
theorem mmseEstimateVar_le_beta {ρ_p ρ_u β_pqi Ξ : ℝ}
    (hρp : 0 ≤ ρ_p) (hρu : 0 ≤ ρ_u) (hβ : 0 ≤ β_pqi) (hΞ : 0 ≤ Ξ) :
    mmseEstimateVar ρ_p ρ_u β_pqi Ξ ≤ β_pqi := by
  rw [mmseEstimateVar_eq_div hρp]
  have hden : 0 < ρ_p * β_pqi + ρ_u * Ξ + 1 := by positivity
  rw [div_le_iff₀ hden]
  nlinarith [mul_nonneg hρu hΞ]

/-- MMSE channel estimation error variance
$\mathbb{E}\{|\varepsilon_{pq,i}|^2\} = \beta_{pq,i} - \gamma_{pq,i}$, where
$\varepsilon_{pq,i} = h_{pq,i} - \hat{h}_{pq,i}$. -/
noncomputable def mmseErrorVar (ρ_p ρ_u β_pqi Ξ : ℝ) : ℝ :=
  β_pqi - mmseEstimateVar ρ_p ρ_u β_pqi Ξ

theorem mmseErrorVar_def (ρ_p ρ_u β_pqi Ξ : ℝ) :
    mmseErrorVar ρ_p ρ_u β_pqi Ξ = β_pqi - mmseEstimateVar ρ_p ρ_u β_pqi Ξ := by
  rfl

/-- The MMSE channel estimation error variance $\beta_{pq,i} - \gamma_{pq,i}$ is nonnegative
whenever $\rho_p, \rho_u, \beta_{pq,i}, \varXi \ge 0$. -/
theorem mmseErrorVar_nonneg {ρ_p ρ_u β_pqi Ξ : ℝ}
    (hρp : 0 ≤ ρ_p) (hρu : 0 ≤ ρ_u) (hβ : 0 ≤ β_pqi) (hΞ : 0 ≤ Ξ) :
    0 ≤ mmseErrorVar ρ_p ρ_u β_pqi Ξ :=
  sub_nonneg.mpr (mmseEstimateVar_le_beta hρp hρu hβ hΞ)

/-! ### 4. Numerical System Model -/

/-- Three-slope path-loss model $\mathrm{PL}_{pq,i}$ (in dB) at distance $d_{pq}$ with reference
breakpoints $d_0$ and $d_1$ and carrier/height constant $L$:
* $-L - 35 \log_{10}(d_{pq})$ for $d_{pq} > d_1$,
* $-L - 15 \log_{10}(d_1) - 20 \log_{10}(d_{pq})$ for $d_0 < d_{pq} \le d_1$,
* $-L - 15 \log_{10}(d_1) - 20 \log_{10}(d_0)$ for $d_{pq} \le d_0$. -/
noncomputable def threeSlopePathLossDb (L d_0 d_1 d_pq : ℝ) : ℝ :=
  if d_1 < d_pq then -L - 35 * Real.logb 10 d_pq
  else if d_0 < d_pq then -L - 15 * Real.logb 10 d_1 - 20 * Real.logb 10 d_pq
  else -L - 15 * Real.logb 10 d_1 - 20 * Real.logb 10 d_0

theorem threeSlopePathLossDb_def (L d_0 d_1 d_pq : ℝ) :
    threeSlopePathLossDb L d_0 d_1 d_pq =
      if d_1 < d_pq then -L - 35 * Real.logb 10 d_pq
      else if d_0 < d_pq then -L - 15 * Real.logb 10 d_1 - 20 * Real.logb 10 d_pq
      else -L - 15 * Real.logb 10 d_1 - 20 * Real.logb 10 d_0 := by
  rfl

/-- Far-field regime ($d_{pq} > d_1$) of the three-slope path-loss model. -/
theorem threeSlopePathLossDb_of_gt_d1 (L d_0 d_1 d_pq : ℝ) (hd : d_1 < d_pq) :
    threeSlopePathLossDb L d_0 d_1 d_pq = -L - 35 * Real.logb 10 d_pq := by
  simp [threeSlopePathLossDb, hd]

/-- Intermediate-distance regime ($d_0 < d_{pq} \le d_1$) of the three-slope path-loss model. -/
theorem threeSlopePathLossDb_of_gt_d0_le_d1 (L d_0 d_1 d_pq : ℝ)
    (hd0 : d_0 < d_pq) (hd1 : d_pq ≤ d_1) :
    threeSlopePathLossDb L d_0 d_1 d_pq =
      -L - 15 * Real.logb 10 d_1 - 20 * Real.logb 10 d_pq := by
  have hnot1 : ¬(d_1 < d_pq) := not_lt.mpr hd1
  simp [threeSlopePathLossDb, hnot1, hd0]

/-- Near-field regime ($d_{pq} \le d_0 \le d_1$) of the three-slope path-loss model. -/
theorem threeSlopePathLossDb_of_le_d0 (L d_0 d_1 d_pq : ℝ)
    (hd0 : d_pq ≤ d_0) (hd01 : d_0 ≤ d_1) :
    threeSlopePathLossDb L d_0 d_1 d_pq =
      -L - 15 * Real.logb 10 d_1 - 20 * Real.logb 10 d_0 := by
  have hnot1 : ¬(d_1 < d_pq) := not_lt.mpr (hd0.trans hd01)
  have hnot0 : ¬(d_0 < d_pq) := not_lt.mpr hd0
  simp [threeSlopePathLossDb, hnot1, hnot0]

/-- Evaluation of the three-slope path-loss model at the inner breakpoint $d_{pq} = d_0$ when
$d_0 \le d_1$. -/
theorem threeSlopePathLossDb_at_d0 (L d_0 d_1 : ℝ) (hd01 : d_0 ≤ d_1) :
    threeSlopePathLossDb L d_0 d_1 d_0 =
      -L - 15 * Real.logb 10 d_1 - 20 * Real.logb 10 d_0 :=
  threeSlopePathLossDb_of_le_d0 L d_0 d_1 d_0 le_rfl hd01

/-- Evaluation of the three-slope path-loss model at the outer breakpoint $d_{pq} = d_1$ when
$d_0 < d_1$, matching the far-field formula $-L - 35 \log_{10}(d_1)$. -/
theorem threeSlopePathLossDb_at_d1 (L d_0 d_1 : ℝ) (hd01 : d_0 < d_1) :
    threeSlopePathLossDb L d_0 d_1 d_1 = -L - 35 * Real.logb 10 d_1 := by
  rw [threeSlopePathLossDb_of_gt_d0_le_d1 L d_0 d_1 d_1 hd01 le_rfl]
  ring

/-- Large-scale fading coefficient
$\beta_{pq,i} = \mathrm{PL}_{pq,i}\,10^{\sigma_{\mathrm{sh}} z_{pq,i} / 10}$ combining linear path
loss $\mathrm{PL}_{pq,i}$ and log-normal shadow fading with standard deviation
$\sigma_{\mathrm{sh}}$ (in dB) and normalized shadowing realization $z_{pq,i}$. -/
noncomputable def largeScaleFadingBeta (PL_pqi σ_sh z_pqi : ℝ) : ℝ :=
  PL_pqi * (10 : ℝ) ^ (σ_sh * z_pqi / 10)

theorem largeScaleFadingBeta_def (PL_pqi σ_sh z_pqi : ℝ) :
    largeScaleFadingBeta PL_pqi σ_sh z_pqi = PL_pqi * (10 : ℝ) ^ (σ_sh * z_pqi / 10) := by
  rfl

/-- For strictly positive linear path loss $\mathrm{PL}_{pq,i} > 0$, the large-scale fading
coefficient $\beta_{pq,i}$ is strictly positive. -/
theorem largeScaleFadingBeta_pos {PL_pqi : ℝ} (hPL : 0 < PL_pqi) (σ_sh z_pqi : ℝ) :
    0 < largeScaleFadingBeta PL_pqi σ_sh z_pqi := by
  rw [largeScaleFadingBeta]
  positivity

/-- Receiver thermal noise power $\sigma_n^2 = k_B T_0 (M \Delta f) F$, where $k_B$ is the
Boltzmann constant, $T_0$ is the noise temperature, $M$ is the number of subcarriers, $\Delta f$ is
the subcarrier spacing, and $F$ is the linear receiver noise figure. -/
noncomputable def thermalNoisePower (k_B T_0 : ℝ) (M : ℕ) (Δf F : ℝ) : ℝ :=
  k_B * T_0 * ((M : ℝ) * Δf) * F

theorem thermalNoisePower_def (k_B T_0 : ℝ) (M : ℕ) (Δf F : ℝ) :
    thermalNoisePower k_B T_0 M Δf F = k_B * T_0 * ((M : ℝ) * Δf) * F := by
  rfl

/-- Equal power-control coefficient
$\eta_{pq} = \left(\sum_{q'=1}^{K_u} \sum_{i=1}^{L_{pq'}} \gamma_{pq',i}\right)^{-1}$ assigned by
AP $p$ uniformly across all users $q \in \{1, \ldots, K_u\}$ under full transmit power. -/
noncomputable def equalPowerControl {K_u : ℕ} (L_p : Fin K_u → ℕ)
    (γ_p : ∀ q' : Fin K_u, Fin (L_p q') → ℝ) : ℝ :=
  (∑ q' : Fin K_u, ∑ i : Fin (L_p q'), γ_p q' i)⁻¹

theorem equalPowerControl_def {K_u : ℕ} (L_p : Fin K_u → ℕ)
    (γ_p : ∀ q' : Fin K_u, Fin (L_p q') → ℝ) :
    equalPowerControl L_p γ_p = (∑ q' : Fin K_u, ∑ i : Fin (L_p q'), γ_p q' i)⁻¹ := by
  rfl

/-- When the total channel estimate variance at AP $p$ is strictly positive
($\sum_{q'=1}^{K_u} \sum_{i=1}^{L_{pq'}} \gamma_{pq',i} > 0$), setting
$\eta_{pq} = \mathrm{equalPowerControl}\,L_p\,\gamma_p$ for all users $q$ satisfies the full-power
equality $\sum_{q=1}^{K_u} \sum_{i=1}^{L_{pq}} \eta_{pq} \gamma_{pq,i} = 1$. -/
theorem sum_equalPowerControl_mul_eq_one {K_u : ℕ} (L_p : Fin K_u → ℕ)
    (γ_p : ∀ q' : Fin K_u, Fin (L_p q') → ℝ)
    (hγ : 0 < ∑ q' : Fin K_u, ∑ i : Fin (L_p q'), γ_p q' i) :
    (∑ q : Fin K_u, ∑ i : Fin (L_p q), equalPowerControl L_p γ_p * γ_p q i) = 1 := by
  simp_rw [← Finset.mul_sum, equalPowerControl]
  exact inv_mul_cancel₀ (ne_of_gt hγ)

end Papers.arxiv_2203_07588

end
