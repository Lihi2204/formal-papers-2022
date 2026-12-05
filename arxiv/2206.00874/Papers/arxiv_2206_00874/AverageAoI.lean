module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Wang and He Chen,
   "Age of Information in Reservation Multi-Access Networks with Stochastic Arrivals",
   arXiv:2206.00874 (v1, 2022), https://arxiv.org/abs/2206.00874.
   Original paper copyright (c) 2022 Qian Wang and He Chen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2206_00874.AoI
public import Papers.arxiv_2206_00874.FrameModel
public import Papers.arxiv_2206_00874.Moments
public import Papers.arxiv_2206_00874.ServiceTime
public import Papers.arxiv_2206_00874.SystemModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evaluation of $\mathbb{E}[Y]$, $\mathbb{E}[Y^2]$, and Closed-Form Average AoI in FSA-RD

This module formalizes Section III.B (*Evaluation of $\mathbb{E}[Y]$ and $\mathbb{E}[Y^2]$*,
Equations (11)–(18)) of
Qian Wang and He Chen, *Age of Information in Reservation Multi-Access Networks with Stochastic
Arrivals* (`arXiv:2206.00874v1`), proved under standard Lean axioms on top of `FrameModel`,
`ServiceTime`, `Moments`, and `SystemModel`:

1. **Moments of $Y = W + K$ (Equations (11)–(12))**: `integral_waiting_add_trans_eq`,
   `integral_waiting_add_trans_sq_eq`, and `integral_waiting_add_trans_sq_eq_of_indepFun`.
2. **Evaluation of $\mathbb{E}[K]$ and $\mathbb{E}[Y]$ (Equations (13)–(15))**: recurrence
   `transIntervalRecurrenceRHS`, closed form `expectedTransInterval`, renewal proof
   `integral_transInterval_renewal_eq`, geometric-series proofs (`hasSum_transInterval_cycles`,
   `tsum_transInterval_cycles_eq_expectedTransInterval`), and `expectedFrameInterDeparture`.
3. **Evaluation of $\mathbb{E}[K^2]$ and $\mathbb{E}[Y^2]$ (Equations (16)–(17))**: recurrence
   `transIntervalSqRecurrenceRHS`, closed form `expectedTransIntervalSq`, renewal and series proofs
   (`integral_transIntervalSq_renewal_eq`, `hasSum_transIntervalSq_cycles`),
   `expectedFrameInterDepartureSq`, and the ratio identity
   `expectedFrameInterDepartureSq_div_two_mul_expectedFrameInterDeparture`.
4. **Closed-Form Average AoI (Equation (18), )**: `expectedServiceTimeFormula`,
   `averageAoI`, `aaoiFromFrameMoments_eq_averageAoI`, `aaoiFromFrameMoments_eq_averageAoI_of_pos`,
   the direct `networkMeasure` / `frameMeasure` bridge `aaoiFromNetworkMoments_eq_averageAoI`, and
   `integral_polygonArea_decomposed_div_eq_averageAoI`.
5. **Ergodic-limit bridge**: `tendsto_slotAoI_cesaro_ae_averageAoI` identifies the almost-sure
   Cesaro limit of `slotAoI` from `AoI.lean` with `averageAoI N M V ρ γ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_00874

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

/-! ### Moments of $Y = W + K$ -/

/-- For integrable waiting time $W$ and transmission interval $K$ on $(\Omega, \mu)$, the expected
frame-aligned inter-departure time $Y = W + K$ satisfies
$\mathbb{E}[Y] = \mathbb{E}[W] + \mathbb{E}[K]$. -/
theorem integral_waiting_add_trans_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W K : Ω → ℝ) (hW : Integrable W μ) (hK : Integrable K μ) :
    (∫ ω, (W ω + K ω) ∂μ) = (∫ ω, W ω ∂μ) + (∫ ω, K ω ∂μ) :=
  integral_add hW hK

/-- For uncorrelated waiting time $W$ and transmission interval $K$ on $(\Omega, \mu)$ with
$W^2$, $K^2$, and $W K$ integrable, the second moment of $Y = W + K$ satisfies
$\mathbb{E}[(W + K)^2] = \mathbb{E}[W^2] + \mathbb{E}[K^2] + 2 \mathbb{E}[W] \mathbb{E}[K]$. -/
theorem integral_waiting_add_trans_sq_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W K : Ω → ℝ) (hW2 : Integrable (fun ω ↦ (W ω) ^ 2) μ)
    (hK2 : Integrable (fun ω ↦ (K ω) ^ 2) μ)
    (hWK : Integrable (fun ω ↦ W ω * K ω) μ)
    (h_uncorr : (∫ ω, W ω * K ω ∂μ) = (∫ ω, W ω ∂μ) * (∫ ω, K ω ∂μ)) :
    (∫ ω, (W ω + K ω) ^ 2 ∂μ) =
      (∫ ω, (W ω) ^ 2 ∂μ) + (∫ ω, (K ω) ^ 2 ∂μ) +
        2 * (∫ ω, W ω ∂μ) * (∫ ω, K ω ∂μ) := by
  have h_expand :
      (fun ω ↦ (W ω + K ω) ^ 2) =
        fun ω ↦ ((W ω) ^ 2 + (K ω) ^ 2) + 2 * (W ω * K ω) := by
    ext ω
    ring
  have h12 : Integrable (fun ω ↦ (W ω) ^ 2 + (K ω) ^ 2) μ := hW2.add hK2
  have h3 : Integrable (fun ω ↦ 2 * (W ω * K ω)) μ := hWK.const_mul 2
  rw [h_expand, integral_add h12 h3, integral_add hW2 hK2, integral_const_mul, h_uncorr]
  ring

/-- Under `ProbabilityTheory.IndepFun W K μ`, when the waiting time $W$ and transmission interval
$K$ are independent,
$\mathbb{E}[(W + K)^2] = \mathbb{E}[W^2] + \mathbb{E}[K^2] + 2 \mathbb{E}[W] \mathbb{E}[K]$. -/
theorem integral_waiting_add_trans_sq_eq_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W K : Ω → ℝ) (h_ind : ProbabilityTheory.IndepFun W K μ)
    (hW : Integrable W μ) (hK : Integrable K μ)
    (hW2 : Integrable (fun ω ↦ (W ω) ^ 2) μ)
    (hK2 : Integrable (fun ω ↦ (K ω) ^ 2) μ)
    (hWK : Integrable (fun ω ↦ W ω * K ω) μ) :
    (∫ ω, (W ω + K ω) ^ 2 ∂μ) =
      (∫ ω, (W ω) ^ 2 ∂μ) + (∫ ω, (K ω) ^ 2 ∂μ) +
        2 * (∫ ω, W ω ∂μ) * (∫ ω, K ω ∂μ) :=
  integral_waiting_add_trans_sq_eq μ W K hW2 hK2 hWK (integral_mul_of_indepFun μ h_ind hW hK)

/-! ### Evaluation of $\mathbb{E}[K]$ and $\mathbb{E}[Y]$ -/

/-- Recursive right-hand side $\gamma p_s M + (1 - \gamma p_s)(M + \mathbb{E}[W] + \mathbb{E}[K])$
for the expected transmission interval $\mathbb{E}[K]$. -/
def transIntervalRecurrenceRHS (M γ p_s EW EK : ℝ) : ℝ :=
  γ * p_s * M + (1 - γ * p_s) * (M + EW + EK)

/-- Definitional unfolding of `transIntervalRecurrenceRHS`. -/
theorem transIntervalRecurrenceRHS_def (M γ p_s EW EK : ℝ) :
    transIntervalRecurrenceRHS M γ p_s EW EK =
      γ * p_s * M + (1 - γ * p_s) * (M + EW + EK) := by
  rfl

/-- Closed-form expected transmission interval
$\mathbb{E}[K] = \frac{M + (1 - \gamma p_s) \mathbb{E}[W]}{\gamma p_s}$. -/
noncomputable def expectedTransInterval (M γ p_s EW : ℝ) : ℝ :=
  (M + (1 - γ * p_s) * EW) / (γ * p_s)

/-- Definitional unfolding of `expectedTransInterval`. -/
theorem expectedTransInterval_def (M γ p_s EW : ℝ) :
    expectedTransInterval M γ p_s EW = (M + (1 - γ * p_s) * EW) / (γ * p_s) := by
  rfl

/-- Equivalence of the linear renewal recurrence for $\mathbb{E}[K]$ and its closed-form
solution `expectedTransInterval`: for $\gamma \ne 0$ and $p_s \ne 0$,
$\mathrm{EK} = \gamma p_s M + (1 - \gamma p_s)(M + \mathrm{EW} + \mathrm{EK})$ if and only if
$\mathrm{EK} = (M + (1 - \gamma p_s)\mathrm{EW}) / (\gamma p_s)$. -/
theorem transInterval_recurrence_iff_eq_expectedTransInterval {M γ p_s EW EK : ℝ}
    (hγ : γ ≠ 0) (hps : p_s ≠ 0) :
    EK = transIntervalRecurrenceRHS M γ p_s EW EK ↔
      EK = expectedTransInterval M γ p_s EW := by
  have hq : γ * p_s ≠ 0 := mul_ne_zero hγ hps
  rw [transIntervalRecurrenceRHS_def, expectedTransInterval_def, eq_div_iff hq]
  constructor <;> intro h <;> linarith

/-- The closed-form expression `expectedTransInterval M γ p_s EW` is the unique fixed point of
`transIntervalRecurrenceRHS M γ p_s EW` when $\gamma \ne 0$ and $p_s \ne 0$. -/
@[simp]
theorem transIntervalRecurrenceRHS_expectedTransInterval {M γ p_s EW : ℝ}
    (hγ : γ ≠ 0) (hps : p_s ≠ 0) :
    transIntervalRecurrenceRHS M γ p_s EW (expectedTransInterval M γ p_s EW) =
      expectedTransInterval M γ p_s EW :=
  ((transInterval_recurrence_iff_eq_expectedTransInterval hγ hps).mpr rfl).symm

/-- First-principles geometric-renewal derivation of $\mathbb{E}[K]$ (`HasSum` form):
summing the conditional mean duration $((m + 1) M + m\,\mathbb{E}[W])$ of $m \in \mathbb{N}$ failed
transmission frames followed by a successful transmission frame against the geometric probability
$(1 - \gamma p_s)^m (\gamma p_s)$ converges to `expectedTransInterval M γ p_s EW`. -/
theorem hasSum_transInterval_cycles (M γ p_s EW : ℝ)
    (hq0 : 0 < γ * p_s) (hq1 : γ * p_s ≤ 1) :
    HasSum
      (fun m : ℕ ↦ (((m : ℝ) + 1) * M + (m : ℝ) * EW) * ((1 - γ * p_s) ^ m * (γ * p_s)))
      (expectedTransInterval M γ p_s EW) := by
  have h0 := (hasSum_waitingTimePMF hq0 hq1).mul_left M
  have h1 := (hasSum_waitingTime 1 hq0 hq1).mul_left (M + EW)
  have h_add := h1.add h0
  have h_val :
      (M + EW) * expectedWaitingTime 1 (γ * p_s) + M * 1 =
        expectedTransInterval M γ p_s EW := by
    rw [expectedWaitingTime_def, expectedTransInterval_def]
    have hγ : γ ≠ 0 := left_ne_zero_of_mul hq0.ne'
    have hps : p_s ≠ 0 := right_ne_zero_of_mul hq0.ne'
    field_simp [hγ, hps]
    ring
  rw [h_val] at h_add
  refine h_add.congr_fun fun m ↦ ?_
  rw [waitingTimePMF_def]
  ring

/-- First-principles geometric-renewal derivation of $\mathbb{E}[K]$ (`tsum` form):
$\sum_{m=0}^\infty (((m + 1) M + m\,\mathbb{E}[W]) (1 - \gamma p_s)^m (\gamma p_s)) =
(M + (1 - \gamma p_s) \mathbb{E}[W]) / (\gamma p_s)$. -/
theorem tsum_transInterval_cycles_eq_expectedTransInterval (M γ p_s EW : ℝ)
    (hq0 : 0 < γ * p_s) (hq1 : γ * p_s ≤ 1) :
    (∑' m : ℕ, (((m : ℝ) + 1) * M + (m : ℝ) * EW) * ((1 - γ * p_s) ^ m * (γ * p_s))) =
      expectedTransInterval M γ p_s EW :=
  (hasSum_transInterval_cycles M γ p_s EW hq0 hq1).tsum_eq

/-- Measure-theoretic renewal derivation of $\mathbb{E}[K]$: on a probability space $(\Omega, \mu)$,
if $K(\omega) = B(\omega) M + (1 - B(\omega))(M + W'(\omega) + K'(\omega))$ where
$\mathbb{E}[B] = \gamma p_s$, $1 - B$ is uncorrelated with $W' + K'$,
$\mathbb{E}[W'] = \mathrm{EW}$, and $\mathbb{E}[K'] = \mathbb{E}[K]$, then
$\mathbb{E}[K] = \mathrm{expectedTransInterval}\ M\ \gamma\ p_s\ \mathrm{EW}$. -/
theorem integral_transInterval_renewal_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M γ p_s EW : ℝ) (K W' K' B : Ω → ℝ)
    (hW' : Integrable W' μ) (hK' : Integrable K' μ) (hB : Integrable B μ)
    (hBWK : Integrable (fun ω ↦ (1 - B ω) * (W' ω + K' ω)) μ)
    (h_renewal : ∀ ω, K ω = B ω * M + (1 - B ω) * (M + W' ω + K' ω))
    (hB_mean : (∫ ω, B ω ∂μ) = γ * p_s)
    (hW'_mean : (∫ ω, W' ω ∂μ) = EW)
    (hK'_mean : (∫ ω, K' ω ∂μ) = ∫ ω, K ω ∂μ)
    (h_uncorr :
      (∫ ω, (1 - B ω) * (W' ω + K' ω) ∂μ) =
        (∫ ω, (1 - B ω) ∂μ) * (∫ ω, (W' ω + K' ω) ∂μ))
    (hγ : γ ≠ 0) (hps : p_s ≠ 0) :
    (∫ ω, K ω ∂μ) = expectedTransInterval M γ p_s EW := by
  rw [(transInterval_recurrence_iff_eq_expectedTransInterval hγ hps).symm]
  have h_int_M : (∫ _ : Ω, M ∂μ) = M := by
    rw [integral_const, probReal_univ, one_smul]
  have h_int_1B : (∫ ω, (1 - B ω) ∂μ) = 1 - γ * p_s := by
    rw [integral_sub (integrable_const (1 : ℝ)) hB, integral_const, probReal_univ, one_smul,
      hB_mean]
  have h_int_WK : (∫ ω, (W' ω + K' ω) ∂μ) = EW + ∫ ω, K ω ∂μ := by
    rw [integral_add hW' hK', hW'_mean, hK'_mean]
  calc
    (∫ ω, K ω ∂μ) = (∫ ω, (M + (1 - B ω) * (W' ω + K' ω)) ∂μ) := by
      congr 1
      ext ω
      rw [h_renewal ω]
      ring
    _ = (∫ _ : Ω, M ∂μ) + (∫ ω, (1 - B ω) * (W' ω + K' ω) ∂μ) :=
      integral_add (integrable_const M) hBWK
    _ = transIntervalRecurrenceRHS M γ p_s EW (∫ ω, K ω ∂μ) := by
      rw [h_int_M, h_uncorr, h_int_1B, h_int_WK, transIntervalRecurrenceRHS_def]
      ring

/-- Expected frame-aligned inter-departure time
$\mathbb{E}[Y] = \frac{M}{\gamma p_s} + \frac{M (1 - \rho)^M}{\gamma p_s (1 - (1 - \rho)^M)}$
between two successive successfully received status updates. -/
noncomputable def expectedFrameInterDeparture (M : ℕ) (ρ γ p_s : ℝ) : ℝ :=
  (M : ℝ) / (γ * p_s) + (M : ℝ) * (1 - ρ) ^ M / (γ * p_s * (1 - (1 - ρ) ^ M))

/-- Definitional unfolding of `expectedFrameInterDeparture`. -/
theorem expectedFrameInterDeparture_def (M : ℕ) (ρ γ p_s : ℝ) :
    expectedFrameInterDeparture M ρ γ p_s =
      (M : ℝ) / (γ * p_s) + (M : ℝ) * (1 - ρ) ^ M / (γ * p_s * (1 - (1 - ρ) ^ M)) := by
  rfl

/-- Derivation of $\mathbb{E}[Y] = \mathbb{E}[W] + \mathbb{E}[K]$ in closed form:
for $p = 1 - (1 - \rho)^M \ne 0$, $\gamma \ne 0$, and $p_s \ne 0$,
$\mathbb{E}[W] + \mathbb{E}[K] = \frac{M}{\gamma p_s} +
\frac{M (1 - \rho)^M}{\gamma p_s (1 - (1 - \rho)^M)}$. -/
theorem expectedWaitingTime_add_expectedTransInterval_eq_expectedFrameInterDeparture
    (M : ℕ) (ρ γ p_s : ℝ) (hp : frameArrivalProb M ρ ≠ 0) (hγ : γ ≠ 0) (hps : p_s ≠ 0) :
    expectedWaitingTime (M : ℝ) (frameArrivalProb M ρ) +
      expectedTransInterval (M : ℝ) γ p_s
        (expectedWaitingTime (M : ℝ) (frameArrivalProb M ρ)) =
      expectedFrameInterDeparture M ρ γ p_s := by
  rw [expectedTransInterval_def, expectedWaitingTime_def, expectedFrameInterDeparture_def,
    frameArrivalProb_def]
  rw [frameArrivalProb_def] at hp
  field_simp [hp, hγ, hps]
  ring

/-- Simplified single-fraction form of $\mathbb{E}[Y]$:
for $1 - (1 - \rho)^M \ne 0$,
$\mathbb{E}[Y] = \frac{M}{\gamma p_s (1 - (1 - \rho)^M)}$. -/
theorem expectedFrameInterDeparture_eq_div (M : ℕ) (ρ γ p_s : ℝ)
    (hp : 1 - (1 - ρ) ^ M ≠ 0) :
    expectedFrameInterDeparture M ρ γ p_s =
      (M : ℝ) / (γ * p_s * (1 - (1 - ρ) ^ M)) := by
  rw [expectedFrameInterDeparture_def]
  rcases eq_or_ne (γ * p_s) 0 with hq0 | hq
  · simp [hq0]
  · field_simp [hp, hq]
    ring

/-! ### Evaluation of $\mathbb{E}[K^2]$ and $\mathbb{E}[Y^2]$ -/

/-- Recursive right-hand side for the second moment $\mathbb{E}[K^2]$ of the transmission interval:
$\gamma p_s M^2 + (1 - \gamma p_s)(M^2 + \mathbb{E}[K^2] + \mathbb{E}[W^2]) +
(1 - \gamma p_s)(2 \mathbb{E}[K] \mathbb{E}[W] + 2 M (\mathbb{E}[K] + \mathbb{E}[W]))$. -/
def transIntervalSqRecurrenceRHS (M γ p_s EW EW2 EK EK2 : ℝ) : ℝ :=
  γ * p_s * M ^ 2 + (1 - γ * p_s) * (M ^ 2 + EK2 + EW2) +
    (1 - γ * p_s) * (2 * EK * EW + 2 * M * (EK + EW))

/-- Definitional unfolding of `transIntervalSqRecurrenceRHS`. -/
theorem transIntervalSqRecurrenceRHS_def (M γ p_s EW EW2 EK EK2 : ℝ) :
    transIntervalSqRecurrenceRHS M γ p_s EW EW2 EK EK2 =
      γ * p_s * M ^ 2 + (1 - γ * p_s) * (M ^ 2 + EK2 + EW2) +
        (1 - γ * p_s) * (2 * EK * EW + 2 * M * (EK + EW)) := by
  rfl

/-- Closed-form solution for the second moment $\mathbb{E}[K^2]$ of the transmission interval:
$\mathbb{E}[K^2] = \frac{M^2 + (1 - \gamma p_s)(\mathbb{E}[W^2] + 2 \mathbb{E}[K] \mathbb{E}[W] +
2 M (\mathbb{E}[K] + \mathbb{E}[W]))}{\gamma p_s}$. -/
noncomputable def expectedTransIntervalSq (M γ p_s EW EW2 EK : ℝ) : ℝ :=
  (M ^ 2 + (1 - γ * p_s) * (EW2 + 2 * EK * EW + 2 * M * (EK + EW))) / (γ * p_s)

/-- Definitional unfolding of `expectedTransIntervalSq`. -/
theorem expectedTransIntervalSq_def (M γ p_s EW EW2 EK : ℝ) :
    expectedTransIntervalSq M γ p_s EW EW2 EK =
      (M ^ 2 + (1 - γ * p_s) * (EW2 + 2 * EK * EW + 2 * M * (EK + EW))) / (γ * p_s) := by
  rfl

/-- Equivalence of the linear renewal recurrence for $\mathbb{E}[K^2]$ and its closed-form
solution `expectedTransIntervalSq`: for $\gamma \ne 0$ and $p_s \ne 0$,
$\mathrm{EK2} = \mathrm{transIntervalSqRecurrenceRHS}\ M\ \gamma\ p_s\ \mathrm{EW}\ \mathrm{EW2}\
\mathrm{EK}\ \mathrm{EK2}$ if and only if
$\mathrm{EK2} = \mathrm{expectedTransIntervalSq}\ M\ \gamma\ p_s\ \mathrm{EW}\ \mathrm{EW2}\
\mathrm{EK}$. -/
theorem transIntervalSq_recurrence_iff_eq_expectedTransIntervalSq
    {M γ p_s EW EW2 EK EK2 : ℝ} (hγ : γ ≠ 0) (hps : p_s ≠ 0) :
    EK2 = transIntervalSqRecurrenceRHS M γ p_s EW EW2 EK EK2 ↔
      EK2 = expectedTransIntervalSq M γ p_s EW EW2 EK := by
  have hq : γ * p_s ≠ 0 := mul_ne_zero hγ hps
  rw [transIntervalSqRecurrenceRHS_def, expectedTransIntervalSq_def, eq_div_iff hq]
  constructor <;> intro h <;> linarith

/-- The closed-form expression `expectedTransIntervalSq M γ p_s EW EW2 EK` is the unique fixed
point of `transIntervalSqRecurrenceRHS M γ p_s EW EW2 EK` when $\gamma \ne 0$ and $p_s \ne 0$. -/
@[simp]
theorem transIntervalSqRecurrenceRHS_expectedTransIntervalSq
    {M γ p_s EW EW2 EK : ℝ} (hγ : γ ≠ 0) (hps : p_s ≠ 0) :
    transIntervalSqRecurrenceRHS M γ p_s EW EW2 EK
        (expectedTransIntervalSq M γ p_s EW EW2 EK) =
      expectedTransIntervalSq M γ p_s EW EW2 EK :=
  ((transIntervalSq_recurrence_iff_eq_expectedTransIntervalSq hγ hps).mpr rfl).symm

/-- Measure-theoretic renewal derivation of $\mathbb{E}[K^2]$: on a probability space
$(\Omega, \mu)$, if $K(\omega) = B(\omega) M + (1 - B(\omega))(M + W'(\omega) + K'(\omega))$
with $B(\omega)(1 - B(\omega)) = 0$, $\mathbb{E}[B] = \gamma p_s$, $1 - B$ uncorrelated with the
squared renewal term $(M + W' + K')^2$, and $W'$ uncorrelated with $K'$, then
$\mathbb{E}[K^2] = \mathrm{expectedTransIntervalSq}\ M\ \gamma\ p_s\ \mathrm{EW}\ \mathrm{EW2}\
\mathrm{EK}$. -/
theorem integral_transIntervalSq_renewal_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M γ p_s EW EW2 EK : ℝ) (K W' K' B : Ω → ℝ)
    (hB : Integrable B μ) (hW' : Integrable W' μ) (hK' : Integrable K' μ)
    (hW'2 : Integrable (fun ω ↦ (W' ω) ^ 2) μ) (hK'2 : Integrable (fun ω ↦ (K' ω) ^ 2) μ)
    (hW'K' : Integrable (fun ω ↦ W' ω * K' ω) μ)
    (hBRen : Integrable (fun ω ↦ (1 - B ω) * (M + W' ω + K' ω) ^ 2) μ)
    (h_idem : ∀ ω, B ω * (1 - B ω) = 0)
    (h_renewal : ∀ ω, K ω = B ω * M + (1 - B ω) * (M + W' ω + K' ω))
    (hB_mean : (∫ ω, B ω ∂μ) = γ * p_s)
    (hW'_mean : (∫ ω, W' ω ∂μ) = EW)
    (hW'2_mean : (∫ ω, (W' ω) ^ 2 ∂μ) = EW2)
    (hK'_mean : (∫ ω, K' ω ∂μ) = EK)
    (hK'2_mean : (∫ ω, (K' ω) ^ 2 ∂μ) = ∫ ω, (K ω) ^ 2 ∂μ)
    (h_uncorr_WK : (∫ ω, W' ω * K' ω ∂μ) = (∫ ω, W' ω ∂μ) * (∫ ω, K' ω ∂μ))
    (h_uncorr_B :
      (∫ ω, (1 - B ω) * (M + W' ω + K' ω) ^ 2 ∂μ) =
        (∫ ω, (1 - B ω) ∂μ) * (∫ ω, (M + W' ω + K' ω) ^ 2 ∂μ))
    (hγ : γ ≠ 0) (hps : p_s ≠ 0) :
    (∫ ω, (K ω) ^ 2 ∂μ) = expectedTransIntervalSq M γ p_s EW EW2 EK := by
  rw [(transIntervalSq_recurrence_iff_eq_expectedTransIntervalSq hγ hps).symm]
  have h_int_B : (∫ ω, B ω * M ^ 2 ∂μ) = γ * p_s * M ^ 2 := by
    rw [integral_mul_const, hB_mean]
  have h_int_1B : (∫ ω, (1 - B ω) ∂μ) = 1 - γ * p_s := by
    rw [integral_sub (integrable_const (1 : ℝ)) hB, integral_const, probReal_univ, one_smul,
      hB_mean]
  have h_expand_ren :
      (fun ω ↦ (M + W' ω + K' ω) ^ 2) =
        fun ω ↦ ((M ^ 2 + (K' ω) ^ 2 + (W' ω) ^ 2) + 2 * (K' ω * W' ω)) +
          2 * M * (K' ω + W' ω) := by
    ext ω
    ring
  have h12 : Integrable (fun ω ↦ M ^ 2 + (K' ω) ^ 2) μ := (integrable_const (M ^ 2)).add hK'2
  have h123 : Integrable (fun ω ↦ M ^ 2 + (K' ω) ^ 2 + (W' ω) ^ 2) μ := h12.add hW'2
  have h2KW : Integrable (fun ω ↦ 2 * (K' ω * W' ω)) μ := by
    have hcomm : (fun ω ↦ 2 * (K' ω * W' ω)) = fun ω ↦ 2 * (W' ω * K' ω) := by
      ext ω
      ring
    rw [hcomm]
    exact hW'K'.const_mul 2
  have h1234 :
      Integrable (fun ω ↦ (M ^ 2 + (K' ω) ^ 2 + (W' ω) ^ 2) + 2 * (K' ω * W' ω)) μ :=
    h123.add h2KW
  have h5 : Integrable (fun ω ↦ 2 * M * (K' ω + W' ω)) μ :=
    (hK'.add hW').const_mul (2 * M)
  have h_int_ren :
      (∫ ω, (M + W' ω + K' ω) ^ 2 ∂μ) =
        M ^ 2 + (∫ ω, (K ω) ^ 2 ∂μ) + EW2 + 2 * EK * EW + 2 * M * (EK + EW) := by
    rw [h_expand_ren, integral_add h1234 h5, integral_add h123 h2KW,
      integral_add h12 hW'2, integral_add (integrable_const (M ^ 2)) hK'2,
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_add hK' hW']
    have hKW_int : (∫ ω, K' ω * W' ω ∂μ) = EK * EW := by
      have hcomm : (fun ω ↦ K' ω * W' ω) = fun ω ↦ W' ω * K' ω := by
        ext ω
        ring
      rw [hcomm, h_uncorr_WK, hW'_mean, hK'_mean]
      ring
    rw [hKW_int, hK'2_mean, hW'2_mean, hK'_mean, hW'_mean]
    ring
  have h_sq_eq :
      (fun ω ↦ (K ω) ^ 2) =
        fun ω ↦ B ω * M ^ 2 + (1 - B ω) * (M + W' ω + K' ω) ^ 2 := by
    ext ω
    rw [h_renewal ω]
    have hi := h_idem ω
    have hB2 : B ω ^ 2 = B ω := by linear_combination -hi
    have h1B2 : (1 - B ω) ^ 2 = 1 - B ω := by linear_combination -hi
    linear_combination
      M ^ 2 * hB2 + (M + W' ω + K' ω) ^ 2 * h1B2 + 2 * M * (M + W' ω + K' ω) * hi
  conv_lhs =>
    rw [h_sq_eq, integral_add (hB.mul_const (M ^ 2)) hBRen, h_int_B, h_uncorr_B, h_int_1B,
      h_int_ren]
  rw [transIntervalSqRecurrenceRHS_def]
  ring

/-- First-principles geometric-renewal derivation of $\mathbb{E}[K^2]$ (`HasSum` form):
conditioned on $m \in \mathbb{N}$ failed attempts with i.i.d. waiting times
$W^{(1)}, \dots, W^{(m)}$ each having mean $\mathrm{EW}$ and second moment $\mathrm{EW2}$,
summing the conditional second moment of $K = (m + 1) M + \sum_{j=1}^m W^{(j)}$ against the
geometric probability $(1 - \gamma p_s)^m (\gamma p_s)$ over $m \in \mathbb{N}$ converges to
`expectedTransIntervalSq M γ p_s EW EW2 (expectedTransInterval M γ p_s EW)`. -/
theorem hasSum_transIntervalSq_cycles (M γ p_s EW EW2 : ℝ)
    (hq0 : 0 < γ * p_s) (hq1 : γ * p_s ≤ 1) :
    HasSum
      (fun m : ℕ ↦
        ((((m : ℝ) + 1) * M + (m : ℝ) * EW) ^ 2 + (m : ℝ) * (EW2 - EW ^ 2)) *
          ((1 - γ * p_s) ^ m * (γ * p_s)))
      (expectedTransIntervalSq M γ p_s EW EW2 (expectedTransInterval M γ p_s EW)) := by
  have h0 := (hasSum_waitingTimePMF hq0 hq1).mul_left (M ^ 2)
  have h1 :=
    (hasSum_waitingTime 1 hq0 hq1).mul_left (2 * M * (M + EW) + (EW2 - EW ^ 2))
  have h2 := (hasSum_waitingTimeSq 1 hq0 hq1).mul_left ((M + EW) ^ 2)
  have h_add := (h2.add h1).add h0
  have h_val :
      (M + EW) ^ 2 * expectedWaitingTimeSq 1 (γ * p_s) +
          (2 * M * (M + EW) + (EW2 - EW ^ 2)) * expectedWaitingTime 1 (γ * p_s) +
          M ^ 2 * 1 =
        expectedTransIntervalSq M γ p_s EW EW2 (expectedTransInterval M γ p_s EW) := by
    rw [expectedWaitingTimeSq_def, expectedWaitingTime_def, expectedTransIntervalSq_def,
      expectedTransInterval_def]
    have hγ : γ ≠ 0 := left_ne_zero_of_mul hq0.ne'
    have hps : p_s ≠ 0 := right_ne_zero_of_mul hq0.ne'
    field_simp [hγ, hps]
    ring
  rw [h_val] at h_add
  refine h_add.congr_fun fun m ↦ ?_
  rw [waitingTimePMF_def]
  ring

/-- First-principles geometric-renewal derivation of $\mathbb{E}[K^2]$ (`tsum` form). -/
theorem tsum_transIntervalSq_cycles_eq_expectedTransIntervalSq (M γ p_s EW EW2 : ℝ)
    (hq0 : 0 < γ * p_s) (hq1 : γ * p_s ≤ 1) :
    (∑' m : ℕ,
      ((((m : ℝ) + 1) * M + (m : ℝ) * EW) ^ 2 + (m : ℝ) * (EW2 - EW ^ 2)) *
        ((1 - γ * p_s) ^ m * (γ * p_s))) =
      expectedTransIntervalSq M γ p_s EW EW2 (expectedTransInterval M γ p_s EW) :=
  (hasSum_transIntervalSq_cycles M γ p_s EW EW2 hq0 hq1).tsum_eq

/-- Closed-form second moment $\mathbb{E}[Y^2]$ of the frame-aligned inter-departure time:
$\mathbb{E}[Y^2] = \frac{M^2}{\gamma p_s} +
\frac{2 M^2 (1 / (\gamma p_s) - (1 - (1 - \rho)^M))}{\gamma p_s (1 - (1 - \rho)^M)^2} +
\frac{M^2 (1 - \rho)^M}{\gamma p_s (1 - (1 - \rho)^M)}$. -/
noncomputable def expectedFrameInterDepartureSq (M : ℕ) (ρ γ p_s : ℝ) : ℝ :=
  (M : ℝ) ^ 2 / (γ * p_s) +
    2 * (M : ℝ) ^ 2 * (1 / (γ * p_s) - (1 - (1 - ρ) ^ M)) /
      (γ * p_s * (1 - (1 - ρ) ^ M) ^ 2) +
    (M : ℝ) ^ 2 * (1 - ρ) ^ M / (γ * p_s * (1 - (1 - ρ) ^ M))

/-- Definitional unfolding of `expectedFrameInterDepartureSq`. -/
theorem expectedFrameInterDepartureSq_def (M : ℕ) (ρ γ p_s : ℝ) :
    expectedFrameInterDepartureSq M ρ γ p_s =
      (M : ℝ) ^ 2 / (γ * p_s) +
        2 * (M : ℝ) ^ 2 * (1 / (γ * p_s) - (1 - (1 - ρ) ^ M)) /
          (γ * p_s * (1 - (1 - ρ) ^ M) ^ 2) +
        (M : ℝ) ^ 2 * (1 - ρ) ^ M / (γ * p_s * (1 - (1 - ρ) ^ M)) := by
  rfl

/-- Derivation of $\mathbb{E}[Y^2]$ from the moments of $W$ and $K$:
for $p = 1 - (1 - \rho)^M \ne 0$, $\gamma \ne 0$, and $p_s \ne 0$, substituting
$\mathbb{E}[W]$, $\mathbb{E}[W^2]$, $\mathbb{E}[K]$, and $\mathbb{E}[K^2]$ into
$\mathbb{E}[W^2] + \mathbb{E}[K^2] + 2 \mathbb{E}[W] \mathbb{E}[K]$ yields
`expectedFrameInterDepartureSq M ρ γ p_s`. -/
theorem expectedFrameInterDepartureSq_eq_from_moments (M : ℕ) (ρ γ p_s : ℝ)
    (hp : frameArrivalProb M ρ ≠ 0) (hγ : γ ≠ 0) (hps : p_s ≠ 0) :
    let p := frameArrivalProb M ρ
    let EW := expectedWaitingTime (M : ℝ) p
    let EW2 := expectedWaitingTimeSq (M : ℝ) p
    let EK := expectedTransInterval (M : ℝ) γ p_s EW
    let EK2 := expectedTransIntervalSq (M : ℝ) γ p_s EW EW2 EK
    EW2 + EK2 + 2 * EW * EK = expectedFrameInterDepartureSq M ρ γ p_s := by
  dsimp only
  rw [expectedTransIntervalSq_def, expectedTransInterval_def, expectedWaitingTimeSq_def,
    expectedWaitingTime_def, expectedFrameInterDepartureSq_def, frameArrivalProb_def]
  rw [frameArrivalProb_def] at hp
  field_simp [hp, hγ, hps]
  ring

/-- Simplified single-fraction form of $\mathbb{E}[Y^2]$:
for $1 - (1 - \rho)^M \ne 0$, $\gamma \ne 0$, and $p_s \ne 0$,
$\mathbb{E}[Y^2] = \frac{M^2 (2 - \gamma p_s (1 - (1 - \rho)^M))}{(\gamma p_s)^2
(1 - (1 - \rho)^M)^2}$. -/
theorem expectedFrameInterDepartureSq_eq_div (M : ℕ) (ρ γ p_s : ℝ)
    (hp : 1 - (1 - ρ) ^ M ≠ 0) (hγ : γ ≠ 0) (hps : p_s ≠ 0) :
    expectedFrameInterDepartureSq M ρ γ p_s =
      (M : ℝ) ^ 2 * (2 - γ * p_s * (1 - (1 - ρ) ^ M)) /
        ((γ * p_s) ^ 2 * (1 - (1 - ρ) ^ M) ^ 2) := by
  rw [expectedFrameInterDepartureSq_def]
  field_simp [hp, hγ, hps]
  ring

/-- Key ratio identity connecting $\mathbb{E}[Y^2]$ and $\mathbb{E}[Y]$:
for $M \ne 0$, $1 - (1 - \rho)^M \ne 0$, $\gamma \ne 0$, and $p_s \ne 0$,
$\frac{\mathbb{E}[Y^2]}{2 \mathbb{E}[Y]} = \frac{M}{\gamma p_s (1 - (1 - \rho)^M)} -
\frac{M}{2}$. -/
theorem expectedFrameInterDepartureSq_div_two_mul_expectedFrameInterDeparture
    (M : ℕ) (ρ γ p_s : ℝ) (hM : M ≠ 0) (hp : 1 - (1 - ρ) ^ M ≠ 0)
    (hγ : γ ≠ 0) (hps : p_s ≠ 0) :
    expectedFrameInterDepartureSq M ρ γ p_s /
        (2 * expectedFrameInterDeparture M ρ γ p_s) =
      (M : ℝ) / (γ * p_s * (1 - (1 - ρ) ^ M)) - (M : ℝ) / 2 := by
  have hM_real : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  rw [expectedFrameInterDepartureSq_eq_div M ρ γ p_s hp hγ hps,
    expectedFrameInterDeparture_eq_div M ρ γ p_s hp]
  field_simp [hM_real, hp, hγ, hps]

/-- Positivity of the expected frame-aligned inter-departure time $\mathbb{E}[Y]$ when $0 < M$,
$0 < \rho < 1$, $0 < \gamma$, and $0 < p_s$. -/
theorem expectedFrameInterDeparture_pos {M : ℕ} {ρ γ p_s : ℝ}
    (hM : 0 < M) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 < γ) (hps : 0 < p_s) :
    0 < expectedFrameInterDeparture M ρ γ p_s := by
  have hp_pos : 0 < 1 - (1 - ρ) ^ M := by
    rw [← frameArrivalProb_def]
    exact frameArrivalProb_pos hM hρ0 hρ1.le
  rw [expectedFrameInterDeparture_eq_div M ρ γ p_s hp_pos.ne']
  positivity

/-- Positivity of the second moment $\mathbb{E}[Y^2]$ of the frame-aligned inter-departure time
when $0 < M$, $0 < \rho < 1$, $0 < \gamma \le 1$, and $0 < p_s \le 1$. -/
theorem expectedFrameInterDepartureSq_pos {M : ℕ} {ρ γ p_s : ℝ}
    (hM : 0 < M) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hps0 : 0 < p_s) (hps1 : p_s ≤ 1) :
    0 < expectedFrameInterDepartureSq M ρ γ p_s := by
  have hp_pos : 0 < 1 - (1 - ρ) ^ M := by
    rw [← frameArrivalProb_def]
    exact frameArrivalProb_pos hM hρ0 hρ1.le
  have hp_lt : 1 - (1 - ρ) ^ M < 1 := by
    rw [← frameArrivalProb_def]
    exact frameArrivalProb_lt_one hρ0.le hρ1
  have hq_le : γ * p_s ≤ 1 := by
    calc
      γ * p_s ≤ 1 * 1 := mul_le_mul hγ1 hps1 hps0.le zero_le_one
      _ = 1 := one_mul 1
  have hqp_lt : γ * p_s * (1 - (1 - ρ) ^ M) < 1 := by
    calc
      γ * p_s * (1 - (1 - ρ) ^ M) ≤ 1 * (1 - (1 - ρ) ^ M) :=
        mul_le_mul_of_nonneg_right hq_le hp_pos.le
      _ < 1 := by linarith
  have hnum_pos : 0 < 2 - γ * p_s * (1 - (1 - ρ) ^ M) := by linarith
  rw [expectedFrameInterDepartureSq_eq_div M ρ γ p_s hp_pos.ne' hγ0.ne' hps0.ne']
  positivity

/-! ### Closed-Form Average AoI Theorem -/

/-- Closed-form expected service time $\mathbb{E}[S] = \mathbb{E}[l] + \mathbb{E}[\alpha]$ of a
successfully received status update:
$$\mathbb{E}[S] = \frac{1}{\rho} - \frac{M (1 - \rho)^M}{1 - (1 - \rho)^M} +
\frac{\sum_{\alpha=2}^M \varphi_\alpha \alpha}{p_s}.$$ -/
noncomputable def expectedServiceTimeFormula (N M V : ℕ) (ρ γ : ℝ) : ℝ :=
  1 / ρ - (M : ℝ) * (1 - ρ) ^ M / (1 - (1 - ρ) ^ M) +
    (∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * (α : ℝ)) /
      successProbFormula N M V ρ γ

/-- Definitional unfolding of `expectedServiceTimeFormula`. -/
theorem expectedServiceTimeFormula_def (N M V : ℕ) (ρ γ : ℝ) :
    expectedServiceTimeFormula N M V ρ γ =
      1 / ρ - (M : ℝ) * (1 - ρ) ^ M / (1 - (1 - ρ) ^ M) +
        (∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * (α : ℝ)) /
          successProbFormula N M V ρ γ := by
  rfl

/-- Closed-form network-wide Average Age of Information (AAoI) $\bar{\Delta}$ of Frame Slotted
ALOHA with Reservation and Data slots (FSA-RD):
$$\bar{\Delta} = \frac{M}{\gamma p_s (1 - (1 - \rho)^M)} - \frac{M (1 - \rho)^M}{1 - (1 - \rho)^M}
+ \frac{1}{\rho} - \frac{M + 1}{2} + \frac{\sum_{\alpha=2}^M \varphi_\alpha \alpha}{p_s},$$
where $p_s = \mathrm{successProbFormula}\ N\ M\ V\ \rho\ \gamma$ and
$\varphi_\alpha = \mathrm{dataSlotProbFormula}\ N\ M\ V\ \rho\ \gamma\ \alpha$. -/
noncomputable def averageAoI (N M V : ℕ) (ρ γ : ℝ) : ℝ :=
  let p_s := successProbFormula N M V ρ γ
  (M : ℝ) / (γ * p_s * (1 - (1 - ρ) ^ M)) -
    (M : ℝ) * (1 - ρ) ^ M / (1 - (1 - ρ) ^ M) +
    1 / ρ - ((M : ℝ) + 1) / 2 +
    (∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * (α : ℝ)) / p_s

/-- Definitional unfolding of `averageAoI`. -/
theorem averageAoI_def (N M V : ℕ) (ρ γ : ℝ) :
    averageAoI N M V ρ γ =
      (M : ℝ) / (γ * successProbFormula N M V ρ γ * (1 - (1 - ρ) ^ M)) -
        (M : ℝ) * (1 - ρ) ^ M / (1 - (1 - ρ) ^ M) +
        1 / ρ - ((M : ℝ) + 1) / 2 +
        (∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * (α : ℝ)) /
          successProbFormula N M V ρ γ := by
  rfl

/-- Main closed-form AAoI algebraic bridge: substituting $\mathbb{E}[Y]$
(`expectedFrameInterDeparture`), $\mathbb{E}[Y^2]$ (`expectedFrameInterDepartureSq`), and
$\mathbb{E}[S]$ (`expectedServiceTimeFormula`) into
$\bar{\Delta} = \mathbb{E}[Y^2] / (2 \mathbb{E}[Y]) + \mathbb{E}[S] - 1 / 2$
(`aaoiFromFrameMoments`) yields `averageAoI N M V ρ γ`. -/
theorem aaoiFromFrameMoments_eq_averageAoI (N M V : ℕ) (ρ γ : ℝ)
    (hM : 1 ≤ M) (hρ1 : 1 - (1 - ρ) ^ M ≠ 0) (hγ : γ ≠ 0)
    (hps : successProbFormula N M V ρ γ ≠ 0) :
    aaoiFromFrameMoments
      (expectedFrameInterDeparture M ρ γ (successProbFormula N M V ρ γ))
      (expectedFrameInterDepartureSq M ρ γ (successProbFormula N M V ρ γ))
      (expectedServiceTimeFormula N M V ρ γ) =
      averageAoI N M V ρ γ := by
  have hM_ne : M ≠ 0 := Nat.ne_of_gt hM
  rw [aaoiFromFrameMoments_def, averageAoI_def, expectedServiceTimeFormula_def,
    expectedFrameInterDepartureSq_div_two_mul_expectedFrameInterDeparture M ρ γ
      (successProbFormula N M V ρ γ) hM_ne hρ1 hγ hps]
  ring

/-- Physical-domain closed-form AAoI theorem: for any multi-access system with $0 < N$ users,
frame length $2 \le M$, $0 < V$ reservation mini-slots, per-slot packet arrival rate
$0 < \rho < 1$, and reservation probability $0 < \gamma \le 1$, all denominators in
$\mathbb{E}[Y]$, $\mathbb{E}[Y^2]$, $\mathbb{E}[S]$, and $\bar{\Delta}$ are strictly positive,
and `aaoiFromFrameMoments` evaluates to `averageAoI N M V ρ γ`. -/
theorem aaoiFromFrameMoments_eq_averageAoI_of_pos (N M V : ℕ) (ρ γ : ℝ)
    (hN : 0 < N) (hM : 2 ≤ M) (hV : 0 < V)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    aaoiFromFrameMoments
      (expectedFrameInterDeparture M ρ γ (successProbFormula N M V ρ γ))
      (expectedFrameInterDepartureSq M ρ γ (successProbFormula N M V ρ γ))
      (expectedServiceTimeFormula N M V ρ γ) =
      averageAoI N M V ρ γ := by
  have hM1 : 1 ≤ M := by omega
  have hp_ne : 1 - (1 - ρ) ^ M ≠ 0 := by
    rw [← packetAvailProb_def]
    exact (packetAvailProb_pos hM1 hρ0 hρ1.le).ne'
  have hps_pos : 0 < successProbFormula N M V ρ γ :=
    successProbFormula_pos N M V hN hM hV ρ hρ0 hρ1.le γ hγ0 hγ1
      (Or.inr (Or.inr (Or.inl hρ1)))
  exact aaoiFromFrameMoments_eq_averageAoI N M V ρ γ hM1 hp_ne hγ0.ne' hps_pos.ne'

/-- Direct stochastic-network bridge for the closed-form AAoI: substituting the exact
`networkMeasure` first and second moments of `interFrameTime` and the exact conditional
`frameMeasure` expectation of `serviceTime` given `succeeds` into `aaoiFromFrameMoments` yields
`averageAoI N M V ρ γ`. -/
theorem aaoiFromNetworkMoments_eq_averageAoI (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i : ℕ) :
    let P := networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1
    let μ := frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1
    aaoiFromFrameMoments
      (∫ ω, (interFrameTime u ω i : ℝ) ∂P)
      (∫ ω, (interFrameTime u ω i : ℝ) ^ 2 ∂P)
      (∫ ω, (serviceTime ω u : ℝ) ∂(μ[| {ω | succeeds ω u = true}])) =
      averageAoI N M V ρ γ := by
  dsimp only
  rw [expected_interFrameTime N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i,
    expected_interFrameTime_sq N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i,
    expected_serviceTime_cond_succeeds N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u,
    ← expectedFrameInterDeparture_def, ← expectedFrameInterDepartureSq_def,
    ← expectedServiceTimeFormula_def]
  have hp_ne : 1 - (1 - ρ) ^ M ≠ 0 := by
    rw [← packetAvailProb_def]
    exact (packetAvailProb_pos (by omega) hρ0 hρ1).ne'
  exact aaoiFromFrameMoments_eq_averageAoI N M V ρ γ (by omega) hp_ne hγ0.ne' hps.ne'

/-- End-to-end measure-theoretic derivation of the closed-form AAoI: on a measure space
$(\Omega, \mu)$, if the service time $S_{i-1} = l_{i-1} + \alpha_{i-1}$ and inter-departure time
$X_i = M - \alpha_{i-1} + Y_i - M + \alpha_i$ satisfy the uncorrelation conditions and moment
values $\mathbb{E}[Y_i]$, $\mathbb{E}[Y_i^2]$, $\mathbb{E}[l_{i-1}]$, and
$\mathbb{E}[\alpha_{i-1}]$, then the expected polygon-area ratio
$\mathbb{E}[Q_i] / \mathbb{E}[X_i]$ equals `averageAoI N M V ρ γ`. -/
theorem integral_polygonArea_decomposed_div_eq_averageAoI {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (N M V : ℕ) (ρ γ : ℝ) (l Y αPrev αCurr : Ω → ℝ)
    (hN : 0 < N) (hM : 2 ≤ M) (hV : 0 < V)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hl : Integrable l μ) (hY : Integrable Y μ)
    (hαPrev : Integrable αPrev μ) (hαCurr : Integrable αCurr μ)
    (hY2 : Integrable (fun ω ↦ (Y ω) ^ 2) μ)
    (hαPrev2 : Integrable (fun ω ↦ (αPrev ω) ^ 2) μ)
    (hαCurr2 : Integrable (fun ω ↦ (αCurr ω) ^ 2) μ)
    (hYαPrev : Integrable (fun ω ↦ Y ω * αPrev ω) μ)
    (hYαCurr : Integrable (fun ω ↦ Y ω * αCurr ω) μ)
    (hαPrevCurr : Integrable (fun ω ↦ αPrev ω * αCurr ω) μ)
    (hlY : Integrable (fun ω ↦ l ω * Y ω) μ)
    (hαPrevY : Integrable (fun ω ↦ αPrev ω * Y ω) μ)
    (hlαPrev : Integrable (fun ω ↦ l ω * αPrev ω) μ)
    (hlαCurr : Integrable (fun ω ↦ l ω * αCurr ω) μ)
    (hα_mean : (∫ ω, αCurr ω ∂μ) = ∫ ω, αPrev ω ∂μ)
    (hα_sq : (∫ ω, (αCurr ω) ^ 2 ∂μ) = ∫ ω, (αPrev ω) ^ 2 ∂μ)
    (h_ind_YαPrev : (∫ ω, Y ω * αPrev ω ∂μ) = (∫ ω, Y ω ∂μ) * (∫ ω, αPrev ω ∂μ))
    (h_ind_YαCurr : (∫ ω, Y ω * αCurr ω ∂μ) = (∫ ω, Y ω ∂μ) * (∫ ω, αCurr ω ∂μ))
    (h_ind_αPrevCurr : (∫ ω, αPrev ω * αCurr ω ∂μ) = (∫ ω, αPrev ω ∂μ) * (∫ ω, αCurr ω ∂μ))
    (h_ind_lY : (∫ ω, l ω * Y ω ∂μ) = (∫ ω, l ω ∂μ) * (∫ ω, Y ω ∂μ))
    (h_ind_αPrevY : (∫ ω, αPrev ω * Y ω ∂μ) = (∫ ω, αPrev ω ∂μ) * (∫ ω, Y ω ∂μ))
    (h_ind_lαPrev : (∫ ω, l ω * αPrev ω ∂μ) = (∫ ω, l ω ∂μ) * (∫ ω, αPrev ω ∂μ))
    (h_ind_lαCurr : (∫ ω, l ω * αCurr ω ∂μ) = (∫ ω, l ω ∂μ) * (∫ ω, αCurr ω ∂μ))
    (hY_mean :
      (∫ ω, Y ω ∂μ) =
        expectedFrameInterDeparture M ρ γ (successProbFormula N M V ρ γ))
    (hY_sq :
      (∫ ω, (Y ω) ^ 2 ∂μ) =
        expectedFrameInterDepartureSq M ρ γ (successProbFormula N M V ρ γ))
    (hl_mean :
      (∫ ω, l ω ∂μ) = 1 / ρ - (M : ℝ) * (1 - ρ) ^ M / (1 - (1 - ρ) ^ M))
    (hαPrev_mean :
      (∫ ω, αPrev ω ∂μ) =
        (∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * (α : ℝ)) /
          successProbFormula N M V ρ γ) :
    (∫ ω, polygonArea (decomposedServiceTime (l ω) (αPrev ω))
        (decomposedInterDeparture (M : ℝ) (αPrev ω) (Y ω) (αCurr ω)) ∂μ) /
      (∫ ω, decomposedInterDeparture (M : ℝ) (αPrev ω) (Y ω) (αCurr ω) ∂μ) =
      averageAoI N M V ρ γ := by
  have hM0 : 0 < M := by omega
  have hps_pos : 0 < successProbFormula N M V ρ γ :=
    successProbFormula_pos N M V hN hM hV ρ hρ0 hρ1.le γ hγ0 hγ1
      (Or.inr (Or.inr (Or.inl hρ1)))
  have hEY_pos :
      0 < expectedFrameInterDeparture M ρ γ (successProbFormula N M V ρ γ) :=
    expectedFrameInterDeparture_pos hM0 hρ0 hρ1 hγ0 hps_pos
  have hEY_ne : (∫ ω, Y ω ∂μ) ≠ 0 := by
    rw [hY_mean]
    exact hEY_pos.ne'
  have hS_mean :
      (∫ ω, decomposedServiceTime (l ω) (αPrev ω) ∂μ) =
        expectedServiceTimeFormula N M V ρ γ := by
    simp_rw [decomposedServiceTime_def, expectedServiceTimeFormula_def]
    rw [integral_add hl hαPrev, hl_mean, hαPrev_mean]
  rw [integral_polygonArea_decomposed_div_eq μ (M : ℝ) l Y αPrev αCurr hl hY hαPrev hαCurr hY2
      hαPrev2 hαCurr2 hYαPrev hYαCurr hαPrevCurr hlY hαPrevY hlαPrev hlαCurr hα_mean hα_sq
      h_ind_YαPrev h_ind_YαCurr h_ind_αPrevCurr h_ind_lY h_ind_αPrevY h_ind_lαPrev h_ind_lαCurr
      hEY_ne,
    hY_mean, hY_sq, hS_mean,
    aaoiFromFrameMoments_eq_averageAoI_of_pos N M V ρ γ hN hM hV hρ0 hρ1 hγ0 hγ1]

/-- Direct ergodic-limit bridge to `averageAoI`: under `networkMeasure`, the almost-sure Cesàro
time average of the slot-level AoI trajectory `slotAoI` converges to `averageAoI N M V ρ γ`. -/
theorem tendsto_slotAoI_cesaro_ae_averageAoI (N M V : ℕ)
    (hN : 1 ≤ N) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hnd : 2 ≤ V ∨ N = 1 ∨ ρ < 1 ∨ γ < 1) (u : Fin N) (δ₀ : ℕ) :
    ∀ᵐ ω ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1),
      Filter.Tendsto
        (fun T : ℕ ↦ (∑ t ∈ Finset.range T, (slotAoI u ω δ₀ t : ℝ)) / (T : ℝ))
        Filter.atTop (nhds (averageAoI N M V ρ γ)) := by
  simpa only [averageAoI_def] using
    tendsto_slotAoI_cesaro_ae N M V hN hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hnd u δ₀

end Papers.arxiv_2206_00874
