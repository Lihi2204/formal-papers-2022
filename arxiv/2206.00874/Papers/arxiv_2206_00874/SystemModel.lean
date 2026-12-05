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

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# System Model and Average AoI Decomposition in Frame Slotted ALOHA with Reservation

This module formalizes the system model (Section II) and the opening average Age of Information
(AAoI) analytical framework (Section III, equations (1)–(8)) of `arXiv:2206.00874v1`:

1. **Frame-synchronized Bernoulli arrival and reservation model (Section II.A)**:
   Each frame consists of $M$ time slots. In each time slot, a user generates a status update
   independently with probability $\rho$. Only the most recently generated update during frame
   $k - 1$ is buffered for transmission in frame $k$, so the probability that a user has a status
   update available at the start of a frame is $p = 1 - (1 - \rho)^M$ (`frameArrivalProb`), derived
   both from the slot-level configuration product distribution `slotConfigProb` on `Fin M → Bool`
   (`sum_slotConfigProb_hasArrival`) and on Mathlib's product Bernoulli measure
   `slotArrivalMeasure` (`slotArrivalMeasure_hasArrival`). A user with an available update makes a
   reservation in the reservation slot with probability $\gamma$, giving unconditional reservation
   probability $\gamma (1 - (1 - \rho)^M)$ (`frameReserveProb`). Among $n_s$ successfully
   reserving users, at most $M - 1$ data slots (`dataSlotCount`) are assigned (`assignedUsers`),
   leaving `wastedDataSlots` unused data slots.

2. **Instantaneous AoI evolution and polygon area $Q_i$ (Section II.B and Equation (4))**:
   The instantaneous AoI $\delta_n(t) = t - u_n(t)$ (`instantaneousAoI`) increases by $1$ per time
   slot without reception and resets to $g_n(t) + 1$ upon packet reception (`nextAoI`), tracing the
   linear trajectory `aoiTrajectory` over an inter-departure interval of length $X_i$ starting from
   service time $S_{i-1}$ (`packetServiceTime`). Summing this trajectory yields the polygon area
   $Q_i = (X_i^2 - X_i) / 2 + S_{i-1} X_i$ (`polygonArea`, `sum_aoiTrajectory_eq_polygonArea`).

3. **Waiting time $W_i$ and frame interval decomposition (Section III, Equations (1)–(2))**:
   The frame-aligned inter-departure interval $Y_i = t_i^* - t_{i-1}^*$ (`frameInterDeparture`)
   decomposes into the waiting interval $W_i = G_i - t_{i-1}^*$ (`waitingInterval`) and the
   transmission interval $K_i = t_i^* - G_i$ (`transInterval`). Because
   $W_i \in \{0, M, 2M, \dots\}$ with geometric PMF $\mathrm{Pr}\{W_i = x M\} = (1 - p)^x p$
   (`waitingTimePMF`, identified with `ProbabilityTheory.geometricMeasure` via
   `waitingTimePMF_eq_geometricMeasure`), summing the first and second moments over $\mathbb{N}$
   (and equivalently via `TauCeti.Probability` `HasLaw` moments) yields
   $\mathbb{E}[W_i] = (1 - p) M / p$ (`expectedWaitingTime`,
   `tsum_waitingTime_eq_expectedWaitingTime`, `integral_waitingTime_hasLaw_geometricMeasure`) and
   $\mathbb{E}[W_i^2] = (p^2 - 3p + 2) M^2 / p^2$ (`expectedWaitingTimeSq`,
   `tsum_waitingTimeSq_eq_expectedWaitingTimeSq`, `integral_waitingTimeSq_hasLaw_geometricMeasure`).

4. **Ergodic AAoI limit and variance-cancellation decomposition (Section III, Equations (3)–(8))**:
   Factoring the time-average AoI via `sampleAvgAoI_factorization` and passing to the limit via
   `tendsto_sampleAvgAoI_eq_div` yields $\bar{\Delta} = \mathbb{E}[Q_i] / \mathbb{E}[X_i]$, which
   evaluates to `aaoiFromDepartureMoments` (`polygonArea_expectation_div_eq`,
   `integral_polygonArea_div_eq`). Decomposing $S_{i-1} = l_{i-1} + \alpha_{i-1}$
   (`decomposedServiceTime`) and $X_i = M - \alpha_{i-1} + Y_i - M + \alpha_i$
   (`decomposedInterDeparture`) proves that the $\mathrm{Var}(\alpha)$ terms in
   $\mathbb{E}[X_i^2] = \mathbb{E}[Y_i^2] + 2\,\mathrm{Var}(\alpha)$
   (`integral_decomposedInterDeparture_sq_eq`,
   `integral_decomposedInterDeparture_sq_eq_variance`) and
   $\mathbb{E}[S_{i-1} X_i] = \mathbb{E}[S_{i-1}] \mathbb{E}[Y_i] - \mathrm{Var}(\alpha)$
   (`integral_decomposedServiceTime_mul_interDeparture_eq`,
   `integral_decomposedServiceTime_mul_interDeparture_eq_variance`) cancel in the AAoI formula,
   reducing it to $\bar{\Delta} = \mathbb{E}[Y_i^2] / (2 \mathbb{E}[Y_i]) + \mathbb{E}[S_{i-1}] -
   1/2$ (`aaoiFromFrameMoments`, `aaoiFromDepartureMoments_eq_aaoiFromFrameMoments`,
   `integral_polygonArea_decomposed_div_eq`, `integral_polygonArea_decomposed_div_eq_of_indepFun`).

## Main declarations

* `Papers.arxiv_2206_00874.slotConfigProb`, `Papers.arxiv_2206_00874.slotArrivalMeasure`,
  `Papers.arxiv_2206_00874.frameArrivalProb`,
  `Papers.arxiv_2206_00874.sum_slotConfigProb_hasArrival`,
  `Papers.arxiv_2206_00874.slotArrivalMeasure_hasArrival`
* `Papers.arxiv_2206_00874.frameReserveProb`, `Papers.arxiv_2206_00874.dataSlotCount`,
  `Papers.arxiv_2206_00874.assignedUsers`, `Papers.arxiv_2206_00874.wastedDataSlots`
* `Papers.arxiv_2206_00874.instantaneousAoI`, `Papers.arxiv_2206_00874.packetServiceTime`,
  `Papers.arxiv_2206_00874.nextAoI`, `Papers.arxiv_2206_00874.aoiTrajectory`
* `Papers.arxiv_2206_00874.polygonArea`,
  `Papers.arxiv_2206_00874.sum_aoiTrajectory_eq_polygonArea`
* `Papers.arxiv_2206_00874.waitingInterval`, `Papers.arxiv_2206_00874.transInterval`,
  `Papers.arxiv_2206_00874.frameInterDeparture`,
  `Papers.arxiv_2206_00874.waitingInterval_add_transInterval`
* `Papers.arxiv_2206_00874.waitingTimePMF`,
  `Papers.arxiv_2206_00874.waitingTimePMF_eq_geometricMeasure`,
  `Papers.arxiv_2206_00874.hasSum_waitingTimePMF`,
  `Papers.arxiv_2206_00874.tsum_waitingTimePMF`
* `Papers.arxiv_2206_00874.expectedWaitingTime`, `Papers.arxiv_2206_00874.hasSum_waitingTime`,
  `Papers.arxiv_2206_00874.tsum_waitingTime_eq_expectedWaitingTime`,
  `Papers.arxiv_2206_00874.integral_waitingTime_hasLaw_geometricMeasure`
* `Papers.arxiv_2206_00874.expectedWaitingTimeSq`,
  `Papers.arxiv_2206_00874.hasSum_waitingTimeSq`,
  `Papers.arxiv_2206_00874.tsum_waitingTimeSq_eq_expectedWaitingTimeSq`,
  `Papers.arxiv_2206_00874.integral_waitingTimeSq_hasLaw_geometricMeasure`
* `Papers.arxiv_2206_00874.sampleAvgAoI_factorization`,
  `Papers.arxiv_2206_00874.tendsto_sampleAvgAoI_eq_div`
* `Papers.arxiv_2206_00874.aaoiFromDepartureMoments`,
  `Papers.arxiv_2206_00874.polygonArea_expectation_div_eq`,
  `Papers.arxiv_2206_00874.integral_polygonArea_div_eq`
* `Papers.arxiv_2206_00874.decomposedServiceTime`,
  `Papers.arxiv_2206_00874.decomposedInterDeparture`,
  `Papers.arxiv_2206_00874.aaoiFromFrameMoments`,
  `Papers.arxiv_2206_00874.aaoiFromDepartureMoments_eq_aaoiFromFrameMoments`
* `Papers.arxiv_2206_00874.integral_decomposedInterDeparture_eq`,
  `Papers.arxiv_2206_00874.integral_decomposedInterDeparture_sq_eq`,
  `Papers.arxiv_2206_00874.integral_decomposedInterDeparture_sq_eq_variance`,
  `Papers.arxiv_2206_00874.integral_decomposedServiceTime_mul_interDeparture_eq`,
  `Papers.arxiv_2206_00874.integral_decomposedServiceTime_mul_interDeparture_eq_variance`,
  `Papers.arxiv_2206_00874.integral_polygonArea_decomposed_div_eq`,
  `Papers.arxiv_2206_00874.integral_polygonArea_decomposed_div_eq_of_indepFun`

## Source correspondence

* Section II, Figure 1, Figure 2 —
  `slotConfigProb`, `slotArrivalMeasure`, `frameArrivalProb`, `sum_slotConfigProb_hasArrival`,
  `slotArrivalMeasure_hasArrival`, `frameReserveProb`, `dataSlotCount`, `assignedUsers`,
  `wastedDataSlots`, `instantaneousAoI`, `packetServiceTime`, `nextAoI`, `aoiTrajectory`.
* Equation (1) — `expectedWaitingTime`, `hasSum_waitingTime`,
  `tsum_waitingTime_eq_expectedWaitingTime`, `integral_waitingTime_hasLaw_geometricMeasure`.
* Equation (2) — `expectedWaitingTimeSq`, `hasSum_waitingTimeSq`,
  `tsum_waitingTimeSq_eq_expectedWaitingTimeSq`, `integral_waitingTimeSq_hasLaw_geometricMeasure`.
* Equation (3) — `sampleAvgAoI_factorization`, `tendsto_sampleAvgAoI_eq_div`.
* Equation (4) — `polygonArea`, `sum_aoiTrajectory_eq_polygonArea`.
* Equation (5) — `aaoiFromDepartureMoments`, `polygonArea_expectation_div_eq`,
  `integral_polygonArea_div_eq`.
* Equation (6) — `integral_decomposedInterDeparture_sq_eq`,
  `integral_decomposedInterDeparture_sq_eq_variance`.
* Equation (7) — `integral_decomposedServiceTime_mul_interDeparture_eq`,
  `integral_decomposedServiceTime_mul_interDeparture_eq_variance`.
* Equation (8) — `aaoiFromFrameMoments`,
  `aaoiFromDepartureMoments_eq_aaoiFromFrameMoments`, `integral_polygonArea_decomposed_div_eq`,
  `integral_polygonArea_decomposed_div_eq_of_indepFun`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_00874

open MeasureTheory

/-! ### Section II.A: Frame Arrival and Reservation Model -/

/-- Probability of a slot-level status arrival configuration `s : Fin M → Bool` across an `M`-slot
frame under independent Bernoulli(`ρ`) status generation in each time slot. -/
noncomputable def slotConfigProb (M : ℕ) (ρ : ℝ) (s : Fin M → Bool) : ℝ :=
  ∏ t : Fin M, if s t then ρ else 1 - ρ

theorem slotConfigProb_def (M : ℕ) (ρ : ℝ) (s : Fin M → Bool) :
    slotConfigProb M ρ s = ∏ t : Fin M, if s t then ρ else 1 - ρ := by
  rfl

/-- Probability $p = \mathrm{Pr}(I_n(k) = 1) = 1 - (1 - \rho)^M$ that a user generates at least one
status update during an $M$-slot frame under per-slot Bernoulli generation probability $\rho$. -/
noncomputable def frameArrivalProb (M : ℕ) (ρ : ℝ) : ℝ :=
  1 - (1 - ρ) ^ M

theorem frameArrivalProb_def (M : ℕ) (ρ : ℝ) :
    frameArrivalProb M ρ = 1 - (1 - ρ) ^ M := by
  rfl

@[simp]
theorem frameArrivalProb_zero_left (ρ : ℝ) :
    frameArrivalProb 0 ρ = 0 := by
  simp [frameArrivalProb]

@[simp]
theorem frameArrivalProb_zero_right (M : ℕ) :
    frameArrivalProb M 0 = 0 := by
  simp [frameArrivalProb]

@[simp]
theorem frameArrivalProb_one_left (ρ : ℝ) :
    frameArrivalProb 1 ρ = ρ := by
  simp [frameArrivalProb]

/-- Complement identity $1 - p = (1 - \rho)^M$ for the frame arrival probability. -/
theorem one_sub_frameArrivalProb (M : ℕ) (ρ : ℝ) :
    1 - frameArrivalProb M ρ = (1 - ρ) ^ M := by
  unfold frameArrivalProb
  ring

/-- For $0 \le \rho \le 1$, the frame arrival probability $1 - (1 - \rho)^M$ is nonnegative. -/
theorem frameArrivalProb_nonneg {M : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    0 ≤ frameArrivalProb M ρ := by
  unfold frameArrivalProb
  have hpow : (1 - ρ) ^ M ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  linarith

/-- For $M > 0$ and $0 < \rho \le 1$, the frame arrival probability $1 - (1 - \rho)^M$ is strictly
positive. -/
theorem frameArrivalProb_pos {M : ℕ} {ρ : ℝ} (hM : 0 < M) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    0 < frameArrivalProb M ρ := by
  unfold frameArrivalProb
  have hpow : (1 - ρ) ^ M < 1 := pow_lt_one₀ (by linarith) (by linarith) hM.ne'
  linarith

/-- For $0 \le \rho < 1$, the frame arrival probability $1 - (1 - \rho)^M$ is strictly less than
$1$. -/
theorem frameArrivalProb_lt_one {M : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    frameArrivalProb M ρ < 1 :=
  (⟨frameArrivalProb_nonneg hρ0 hρ1.le,
    sub_lt_self 1 (pow_pos (sub_pos.mpr hρ1) M)⟩ :
    0 ≤ frameArrivalProb M ρ ∧ frameArrivalProb M ρ < 1).2

/-- For $0 \le \rho \le 1$, the frame arrival probability $1 - (1 - \rho)^M$ is at most $1$. -/
theorem frameArrivalProb_le_one {M : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    frameArrivalProb M ρ ≤ 1 :=
  (⟨frameArrivalProb_nonneg hρ0 hρ1,
    sub_le_self 1 (pow_nonneg (sub_nonneg.mpr hρ1) M)⟩ :
    0 ≤ frameArrivalProb M ρ ∧ frameArrivalProb M ρ ≤ 1).2

/-- Total probability identity: summing `slotConfigProb M ρ s` over all $2^M$ slot-level arrival
configurations `s : Fin M → Bool` equals $1$. -/
theorem sum_slotConfigProb_univ (M : ℕ) (ρ : ℝ) :
    (∑ s : Fin M → Bool, slotConfigProb M ρ s) = 1 := by
  unfold slotConfigProb
  rw [← Fintype.prod_sum (fun (_ : Fin M) (b : Bool) ↦ if b then ρ else 1 - ρ)]
  simp

/-- The probability of the all-`false` configuration (zero arrivals across all $M$ time slots in the
frame) is $(1 - \rho)^M$. -/
theorem slotConfigProb_all_false (M : ℕ) (ρ : ℝ) :
    slotConfigProb M ρ (fun _ ↦ false) = (1 - ρ) ^ M := by
  simp [slotConfigProb]

/-- First-principles derivation of $\mathrm{Pr}(I_n(k) = 1) = 1 - (1 - \rho)^M$: the total
probability of all slot-level configurations `s : Fin M → Bool` having at least one arrival in an
$M$-slot frame equals `frameArrivalProb M ρ`. -/
theorem sum_slotConfigProb_hasArrival (M : ℕ) (ρ : ℝ) :
    (∑ s ∈ Finset.univ.filter (fun s : Fin M → Bool ↦ ∃ t : Fin M, s t = true),
      slotConfigProb M ρ s) = frameArrivalProb M ρ := by
  have h_part := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun s : Fin M → Bool ↦ ∃ t : Fin M, s t = true) (f := slotConfigProb M ρ)
  have h_compl :
      Finset.univ.filter (fun s : Fin M → Bool ↦ ¬ ∃ t : Fin M, s t = true) =
        {fun _ ↦ false} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, Bool.not_eq_true,
      Finset.mem_singleton]
    exact ⟨fun h ↦ funext h, fun h t ↦ by rw [h]⟩
  rw [h_compl, Finset.sum_singleton, slotConfigProb_all_false, sum_slotConfigProb_univ] at h_part
  unfold frameArrivalProb
  linarith

/-- Product Bernoulli probability measure on `Fin M → Bool` representing $M$ independent slots
in a frame, each generating a status update with probability $\rho \in [0, 1]$. -/
noncomputable def slotArrivalMeasure (M : ℕ) (ρ : unitInterval) : Measure (Fin M → Bool) :=
  Measure.pi (fun _ : Fin M ↦ ProbabilityTheory.bernoulliMeasure true false ρ)

theorem slotArrivalMeasure_def (M : ℕ) (ρ : unitInterval) :
    slotArrivalMeasure M ρ =
      Measure.pi (fun _ : Fin M ↦ ProbabilityTheory.bernoulliMeasure true false ρ) := by
  rfl

/-- Under `slotArrivalMeasure M ρ`, each slot-level arrival configuration `s : Fin M → Bool` has
probability `slotConfigProb M (ρ : ℝ) s`. -/
theorem slotArrivalMeasure_real_singleton (M : ℕ) (ρ : unitInterval) (s : Fin M → Bool) :
    (slotArrivalMeasure M ρ).real {s} = slotConfigProb M (ρ : ℝ) s := by
  have hpi : ({s} : Set (Fin M → Bool)) = Set.pi Set.univ (fun t ↦ {s t}) := by
    ext f
    simp [funext_iff]
  rw [slotArrivalMeasure_def, measureReal_def, hpi, Measure.pi_pi, ENNReal.toReal_prod,
    slotConfigProb_def]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [← measureReal_def]
  cases h : s t
  · simp [ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem]
  · simp [ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem]

/-- Under the product Bernoulli measure `slotArrivalMeasure M ρ` across an $M$-slot frame, the
probability that at least one slot has a status arrival equals `frameArrivalProb M (ρ : ℝ)`. -/
theorem slotArrivalMeasure_hasArrival (M : ℕ) (ρ : unitInterval) :
    (slotArrivalMeasure M ρ).real {s : Fin M → Bool | ∃ t : Fin M, s t = true} =
      frameArrivalProb M (ρ : ℝ) := by
  have hset :
      ({s : Fin M → Bool | ∃ t : Fin M, s t = true} : Set (Fin M → Bool)) =
        {s : Fin M → Bool | ¬ ∀ t : Fin M, s t = false} := by
    ext s
    simp
  have hcompl :
      ({s : Fin M → Bool | ¬ ∀ t : Fin M, s t = false} : Set (Fin M → Bool)) =
        ({(fun _ : Fin M ↦ false)} : Set (Fin M → Bool))ᶜ := by
    ext s
    simp [funext_iff]
  have : IsProbabilityMeasure (slotArrivalMeasure M ρ) := by
    rw [slotArrivalMeasure_def]
    infer_instance
  rw [hset, hcompl, probReal_compl_eq_one_sub (MeasurableSet.singleton _),
    slotArrivalMeasure_real_singleton, slotConfigProb_all_false, frameArrivalProb_def]

/-- Unconditional probability $\mathrm{Pr}(J_n(k) = 1) = \gamma (1 - (1 - \rho)^M)$ that a user
has a status update and makes a reservation attempt in a frame, given per-slot arrival probability
$\rho$ and conditional reservation probability
$\gamma = \mathrm{Pr}(J_n(k) = 1 \mid I_n(k) = 1)$. -/
noncomputable def frameReserveProb (M : ℕ) (ρ γ : ℝ) : ℝ :=
  γ * frameArrivalProb M ρ

theorem frameReserveProb_def (M : ℕ) (ρ γ : ℝ) :
    frameReserveProb M ρ γ = γ * frameArrivalProb M ρ := by
  rfl

/-- Explicit expansion of `frameReserveProb` in terms of $M$, $\rho$, and $\gamma$. -/
theorem frameReserveProb_eq (M : ℕ) (ρ γ : ℝ) :
    frameReserveProb M ρ γ = γ * (1 - (1 - ρ) ^ M) := by
  rfl

@[simp]
theorem frameReserveProb_zero_left (ρ γ : ℝ) :
    frameReserveProb 0 ρ γ = 0 := by
  simp [frameReserveProb]

@[simp]
theorem frameReserveProb_zero_mid (M : ℕ) (γ : ℝ) :
    frameReserveProb M 0 γ = 0 := by
  simp [frameReserveProb]

@[simp]
theorem frameReserveProb_zero_right (M : ℕ) (ρ : ℝ) :
    frameReserveProb M ρ 0 = 0 := by
  simp [frameReserveProb]

@[simp]
theorem frameReserveProb_one_right (M : ℕ) (ρ : ℝ) :
    frameReserveProb M ρ 1 = frameArrivalProb M ρ := by
  simp [frameReserveProb]

/-- Number of data slots $M - 1$ in an $M$-slot FSA-RD frame (with $1$ reservation slot and $M - 1$
data slots). -/
def dataSlotCount (M : ℕ) : ℕ :=
  M - 1

theorem dataSlotCount_def (M : ℕ) :
    dataSlotCount M = M - 1 := by
  rfl

/-- Number of users $\min(n_s, M - 1)$ assigned a data slot in an $M$-slot frame when $n_s$ users
make a successful reservation. -/
def assignedUsers (M n_s : ℕ) : ℕ :=
  min n_s (M - 1)

theorem assignedUsers_def (M n_s : ℕ) :
    assignedUsers M n_s = min n_s (M - 1) := by
  rfl

/-- Number of unreserved (wasted) data slots $(M - 1) - \min(n_s, M - 1)$ in an $M$-slot frame when
$n_s$ users make a successful reservation. -/
def wastedDataSlots (M n_s : ℕ) : ℕ :=
  (M - 1) - min n_s (M - 1)

theorem wastedDataSlots_def (M n_s : ℕ) :
    wastedDataSlots M n_s = (M - 1) - min n_s (M - 1) := by
  rfl

/-- At most $M - 1$ (`dataSlotCount M`) users can be assigned data slots in an $M$-slot frame. -/
theorem assignedUsers_le_dataSlotCount (M n_s : ℕ) :
    assignedUsers M n_s ≤ dataSlotCount M :=
  Nat.min_le_right n_s (M - 1)

/-- The assigned data slots and wasted data slots partition the $M - 1$ data slots of the frame. -/
theorem assignedUsers_add_wastedDataSlots (M n_s : ℕ) :
    assignedUsers M n_s + wastedDataSlots M n_s = dataSlotCount M :=
  Nat.add_sub_of_le (Nat.min_le_right n_s (M - 1))

/-! ### Section II.B: Instantaneous AoI Evolution and Polygon Area $Q_i$ -/

/-- Instantaneous Age of Information $\delta_n(t) = t - u_n(t)$ at time slot $t$, where $u_n(t)$ is
the generation time of the most recently received status update at the access point. -/
def instantaneousAoI (t u : ℕ) : ℕ :=
  t - u

theorem instantaneousAoI_def (t u : ℕ) :
    instantaneousAoI t u = t - u := by
  rfl

/-- Service time $S_i = t_i' - u(t_i')$ of the $i$-th received status update, equal to the
difference between its reception time $t_i'$ at the access point and its generation time
$u(t_i')$. -/
def packetServiceTime (tRec uGen : ℕ) : ℕ :=
  tRec - uGen

theorem packetServiceTime_def (tRec uGen : ℕ) :
    packetServiceTime tRec uGen = tRec - uGen := by
  rfl

/-- One-step AoI transition $\delta_n(t + 1)$: if the access point receives a status update of local
age $g_n(t)$ in time slot $t$, then $\delta_n(t + 1) = g_n(t) + 1$; otherwise
$\delta_n(t + 1) = \delta_n(t) + 1$. -/
def nextAoI (received : Bool) (δ g : ℕ) : ℕ :=
  if received then g + 1 else δ + 1

theorem nextAoI_def (received : Bool) (δ g : ℕ) :
    nextAoI received δ g = if received then g + 1 else δ + 1 := by
  rfl

@[simp]
theorem nextAoI_true (δ g : ℕ) :
    nextAoI true δ g = g + 1 := by
  rfl

@[simp]
theorem nextAoI_false (δ g : ℕ) :
    nextAoI false δ g = δ + 1 := by
  rfl

/-- Linear AoI trajectory during an inter-departure period without new receptions, starting from
initial service time $S$ and evolving via `nextAoI false`. -/
def aoiTrajectory (S : ℕ) : ℕ → ℕ
  | 0 => S
  | k + 1 => nextAoI false (aoiTrajectory S k) 0

theorem aoiTrajectory_zero (S : ℕ) :
    aoiTrajectory S 0 = S := by
  rfl

theorem aoiTrajectory_succ (S k : ℕ) :
    aoiTrajectory S (k + 1) = nextAoI false (aoiTrajectory S k) 0 := by
  rfl

/-- After $k$ slots without reception from initial service time $S$, the AoI equals $S + k$. -/
@[simp]
theorem aoiTrajectory_eq (S k : ℕ) :
    aoiTrajectory S k = S + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [aoiTrajectory_succ, nextAoI_false, ih, Nat.add_assoc]

/-- Polygon area $Q_i = (X_i^2 - X_i) / 2 + S_{i-1} X_i$ under the AoI trajectory over an
inter-departure interval of length $X_i$ starting from service time $S_{i-1}$. -/
noncomputable def polygonArea (S X : ℝ) : ℝ :=
  (X ^ 2 - X) / 2 + S * X

theorem polygonArea_def (S X : ℝ) :
    polygonArea S X = (X ^ 2 - X) / 2 + S * X := by
  rfl

/-- Summing the linear AoI values $S + (S + 1) + \dots + (S + X - 1)$ over an inter-departure
interval of $X$ slots yields `polygonArea S X` $= (X^2 - X) / 2 + S X$. -/
theorem sum_aoiTrajectory_eq_polygonArea (S : ℝ) (X : ℕ) :
    (∑ k ∈ Finset.range X, (S + (k : ℝ))) = polygonArea S (X : ℝ) := by
  induction X with
  | zero =>
    simp [polygonArea]
  | succ X ih =>
    rw [Finset.sum_range_succ, ih]
    unfold polygonArea
    push_cast
    ring

/-! ### Section III Opening: Waiting Time $W_i$ and Equations (1)–(2) -/

/-- Waiting time interval $W_i = G_i - t_{i-1}^*$ elapsed from the end $t_{i-1}^*$ of the
$(i-1)$-th reception frame to the start $G_i$ of the first subsequent frame in which the user has a
status update to transmit. -/
def waitingInterval (G tStarPrev : ℝ) : ℝ :=
  G - tStarPrev

theorem waitingInterval_def (G tStarPrev : ℝ) :
    waitingInterval G tStarPrev = G - tStarPrev := by
  rfl

/-- Transmission interval $K_i = t_i^* - G_i$ from the frame $G_i$ in which a status update first
becomes available after $t_{i-1}^*$ until the end $t_i^*$ of the frame in which the $i$-th status
update is received at the access point. -/
def transInterval (tStar G : ℝ) : ℝ :=
  tStar - G

theorem transInterval_def (tStar G : ℝ) :
    transInterval tStar G = tStar - G := by
  rfl

/-- Frame-aligned inter-departure interval $Y_i = t_i^* - t_{i-1}^*$ between the ends of the frames
in which the $(i-1)$-th and $i$-th status updates are received at the access point. -/
def frameInterDeparture (tStar tStarPrev : ℝ) : ℝ :=
  tStar - tStarPrev

theorem frameInterDeparture_def (tStar tStarPrev : ℝ) :
    frameInterDeparture tStar tStarPrev = tStar - tStarPrev := by
  rfl

/-- Decomposition $Y_i = W_i + K_i$ of the frame-aligned inter-departure interval into the waiting
interval $W_i$ and transmission interval $K_i$. -/
@[simp]
theorem waitingInterval_add_transInterval (tStar G tStarPrev : ℝ) :
    waitingInterval G tStarPrev + transInterval tStar G = frameInterDeparture tStar tStarPrev := by
  unfold waitingInterval transInterval frameInterDeparture
  ring

/-- Probability mass function $\mathrm{Pr}\{W_i = x M\} = (1 - p)^x p$ of the number
$x \in \mathbb{N}$ of empty frames in the waiting time $W_i = x M$. -/
noncomputable def waitingTimePMF (p : ℝ) (x : ℕ) : ℝ :=
  (1 - p) ^ x * p

theorem waitingTimePMF_def (p : ℝ) (x : ℕ) :
    waitingTimePMF p x = (1 - p) ^ x * p := by
  rfl

/-- Identification of `waitingTimePMF` with Mathlib's `ProbabilityTheory.geometricMeasure` for any
nonzero `p : unitInterval`. -/
theorem waitingTimePMF_eq_geometricMeasure (p : unitInterval) (hp : p ≠ 0) (x : ℕ) :
    waitingTimePMF (p : ℝ) x = (ProbabilityTheory.geometricMeasure p).real {x} := by
  rw [waitingTimePMF_def, ProbabilityTheory.geometricMeasure_real_singleton hp]

/-- For $0 \le p \le 1$, the waiting-time PMF $(1 - p)^x p$ is nonnegative for all
$x \in \mathbb{N}$. -/
theorem waitingTimePMF_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ℕ) :
    0 ≤ waitingTimePMF p x := by
  unfold waitingTimePMF
  exact mul_nonneg (pow_nonneg (by linarith) x) hp0

/-- For $0 < p \le 1$, the waiting-time PMF $(1 - p)^x p$ sums to $1$ over $x \in \mathbb{N}$. -/
theorem hasSum_waitingTimePMF {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (waitingTimePMF p) 1 := by
  unfold waitingTimePMF
  have hgeom : HasSum (fun x : ℕ ↦ (1 - p) ^ x) (1 - (1 - p))⁻¹ :=
    hasSum_geometric_of_lt_one (by linarith) (by linarith)
  have hmul := hgeom.mul_right p
  have hp_eq : (1 - (1 - p))⁻¹ * p = 1 := by
    rw [sub_sub_cancel, inv_mul_cancel₀ hp0.ne']
  rwa [hp_eq] at hmul

/-- For $0 < p \le 1$, the total probability $\sum_{x=0}^\infty \mathrm{Pr}\{W_i = x M\}$ equals
$1$. -/
theorem tsum_waitingTimePMF {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑' x : ℕ, waitingTimePMF p x) = 1 :=
  (hasSum_waitingTimePMF hp0 hp1).tsum_eq

/-- First-order geometric series $\sum_{x=0}^\infty x r^x = r / (1 - r)^2$ for $0 \le r < 1$. -/
private lemma hasSum_nat_mul_geometric {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun x : ℕ ↦ (x : ℝ) * r ^ x) (r / (1 - r) ^ 2) := by
  have hr_norm : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr0]
    exact hr1
  have h_sum1 : Summable (fun x : ℕ ↦ (x : ℝ) ^ 1 * r ^ x) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hr_norm
  have h_sum : Summable (fun x : ℕ ↦ (x : ℝ) * r ^ x) := by
    simpa using h_sum1
  set S := ∑' x : ℕ, (x : ℝ) * r ^ x
  have hS : HasSum (fun x : ℕ ↦ (x : ℝ) * r ^ x) S := h_sum.hasSum
  have h_shift : HasSum (fun x : ℕ ↦ ((x + 1 : ℕ) : ℝ) * r ^ (x + 1)) S := by
    have h_shift0 :=
      (hasSum_nat_add_iff' (f := fun x : ℕ ↦ (x : ℝ) * r ^ x) 1).mpr hS
    simpa using h_shift0
  have h_geom : HasSum (fun x : ℕ ↦ r ^ x) (1 - r)⁻¹ :=
    hasSum_geometric_of_lt_one hr0 hr1
  have h_decomp : HasSum (fun x : ℕ ↦ ((x + 1 : ℕ) : ℝ) * r ^ (x + 1))
      (r * S + r * (1 - r)⁻¹) := by
    have h_add := (hS.mul_left r).add (h_geom.mul_left r)
    refine h_add.congr_fun fun x ↦ ?_
    push_cast
    ring
  have h_eq : S = r * S + r * (1 - r)⁻¹ := h_shift.unique h_decomp
  have h1r : 1 - r ≠ 0 := by linarith
  have hS_val : S = r / (1 - r) ^ 2 := by
    have h_sub : (1 - r) * S = r * (1 - r)⁻¹ := by linarith
    calc
      S = (1 - r) * S / (1 - r) := by
        rw [mul_div_cancel_left₀ S h1r]
      _ = r * (1 - r)⁻¹ / (1 - r) := by rw [h_sub]
      _ = r / (1 - r) ^ 2 := by
        field_simp [h1r]
  rwa [hS_val] at hS

/-- Second-order geometric series $\sum_{x=0}^\infty x^2 r^x = r (1 + r) / (1 - r)^3$ for
$0 \le r < 1$. -/
private lemma hasSum_nat_sq_mul_geometric {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun x : ℕ ↦ (x : ℝ) ^ 2 * r ^ x) (r * (1 + r) / (1 - r) ^ 3) := by
  have hr_norm : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr0]
    exact hr1
  have h_sum : Summable (fun x : ℕ ↦ (x : ℝ) ^ 2 * r ^ x) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hr_norm
  set S := ∑' x : ℕ, (x : ℝ) ^ 2 * r ^ x
  have hS : HasSum (fun x : ℕ ↦ (x : ℝ) ^ 2 * r ^ x) S := h_sum.hasSum
  have h_shift : HasSum (fun x : ℕ ↦ ((x + 1 : ℕ) : ℝ) ^ 2 * r ^ (x + 1)) S := by
    have h_shift0 :=
      (hasSum_nat_add_iff' (f := fun x : ℕ ↦ (x : ℝ) ^ 2 * r ^ x) 1).mpr hS
    simpa using h_shift0
  have h_first : HasSum (fun x : ℕ ↦ (x : ℝ) * r ^ x) (r / (1 - r) ^ 2) :=
    hasSum_nat_mul_geometric hr0 hr1
  have h_geom : HasSum (fun x : ℕ ↦ r ^ x) (1 - r)⁻¹ :=
    hasSum_geometric_of_lt_one hr0 hr1
  have h_decomp : HasSum (fun x : ℕ ↦ ((x + 1 : ℕ) : ℝ) ^ 2 * r ^ (x + 1))
      (r * S + 2 * r * (r / (1 - r) ^ 2) + r * (1 - r)⁻¹) := by
    have h_add := ((hS.mul_left r).add (h_first.mul_left (2 * r))).add (h_geom.mul_left r)
    refine h_add.congr_fun fun x ↦ ?_
    push_cast
    ring
  have h_eq : S = r * S + 2 * r * (r / (1 - r) ^ 2) + r * (1 - r)⁻¹ := h_shift.unique h_decomp
  have h1r : 1 - r ≠ 0 := by linarith
  have hS_val : S = r * (1 + r) / (1 - r) ^ 3 := by
    have h_sub : (1 - r) * S = 2 * r * (r / (1 - r) ^ 2) + r * (1 - r)⁻¹ := by linarith
    calc
      S = (1 - r) * S / (1 - r) := by
        rw [mul_div_cancel_left₀ S h1r]
      _ = (2 * r * (r / (1 - r) ^ 2) + r * (1 - r)⁻¹) / (1 - r) := by rw [h_sub]
      _ = r * (1 + r) / (1 - r) ^ 3 := by
        field_simp [h1r]
        ring
  rwa [hS_val] at hS

/-- Expected waiting time $\mathbb{E}[W_i] = (1 - p) M / p$. -/
noncomputable def expectedWaitingTime (M p : ℝ) : ℝ :=
  (1 - p) * M / p

theorem expectedWaitingTime_def (M p : ℝ) :
    expectedWaitingTime M p = (1 - p) * M / p := by
  rfl

/-- `HasSum` form of the expected waiting time: the series
$\sum_{x=0}^\infty (x M) (1 - p)^x p$ converges to $(1 - p) M / p$. -/
theorem hasSum_waitingTime (M : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun x : ℕ ↦ ((x : ℝ) * M) * waitingTimePMF p x) (expectedWaitingTime M p) := by
  have h1 := (hasSum_nat_mul_geometric (r := 1 - p) (by linarith) (by linarith)).mul_right (M * p)
  have h_val : (1 - p) / (1 - (1 - p)) ^ 2 * (M * p) = expectedWaitingTime M p := by
    unfold expectedWaitingTime
    have hp_ne : p ≠ 0 := hp0.ne'
    rw [sub_sub_cancel]
    field_simp [hp_ne]
  rw [h_val] at h1
  refine h1.congr_fun fun x ↦ ?_
  unfold waitingTimePMF
  ring

/-- Series evaluation of the expected waiting time:
$\mathbb{E}[W_i] = \sum_{x=0}^\infty (x M) \mathrm{Pr}\{W_i = x M\} = (1 - p) M / p$. -/
theorem tsum_waitingTime_eq_expectedWaitingTime (M : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑' x : ℕ, ((x : ℝ) * M) * waitingTimePMF p x) = expectedWaitingTime M p :=
  (hasSum_waitingTime M hp0 hp1).tsum_eq

/-- Measure-theoretic evaluation of the expected waiting time via `HasLaw` and
`ProbabilityTheory.geometricMeasure`: if the empty-frame count `G : Ω → ℕ` has law
`geometricMeasure p`, then the waiting time `(G ω : ℝ) * M` has expectation
`expectedWaitingTime M (p : ℝ)`. -/
theorem integral_waitingTime_hasLaw_geometricMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : Ω → ℕ} {p : unitInterval} (M : ℝ)
    (hG : ProbabilityTheory.HasLaw G (ProbabilityTheory.geometricMeasure p) P) :
    (∫ ω, (G ω : ℝ) * M ∂P) = expectedWaitingTime M (p : ℝ) := by
  have hnat : ProbabilityTheory.HasLaw (Nat.cast : ℕ → ℝ)
      ((ProbabilityTheory.geometricMeasure p).map (Nat.cast : ℕ → ℝ))
      (ProbabilityTheory.geometricMeasure p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hcast : ProbabilityTheory.HasLaw (fun ω ↦ (G ω : ℝ))
      ((ProbabilityTheory.geometricMeasure p).map (Nat.cast : ℕ → ℝ)) P :=
    hnat.comp hG
  have hint := TauCeti.Probability.integral_of_hasLaw_map_cast_geometricMeasure hcast
  rw [integral_mul_const, hint, expectedWaitingTime_def]
  ring

/-- Second moment of the waiting time $\mathbb{E}[W_i^2] = (p^2 - 3p + 2) M^2 / p^2$. -/
noncomputable def expectedWaitingTimeSq (M p : ℝ) : ℝ :=
  (p ^ 2 - 3 * p + 2) * M ^ 2 / p ^ 2

theorem expectedWaitingTimeSq_def (M p : ℝ) :
    expectedWaitingTimeSq M p = (p ^ 2 - 3 * p + 2) * M ^ 2 / p ^ 2 := by
  rfl

/-- `HasSum` form of the waiting-time second moment: the series
$\sum_{x=0}^\infty (x M)^2 (1 - p)^x p$ converges to $(p^2 - 3p + 2) M^2 / p^2$. -/
theorem hasSum_waitingTimeSq (M : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun x : ℕ ↦ ((x : ℝ) * M) ^ 2 * waitingTimePMF p x) (expectedWaitingTimeSq M p) := by
  have h2 := (hasSum_nat_sq_mul_geometric (r := 1 - p) (by linarith) (by linarith)).mul_right
    (M ^ 2 * p)
  have h_val :
      (1 - p) * (1 + (1 - p)) / (1 - (1 - p)) ^ 3 * (M ^ 2 * p) = expectedWaitingTimeSq M p := by
    unfold expectedWaitingTimeSq
    have hp_ne : p ≠ 0 := hp0.ne'
    rw [sub_sub_cancel]
    field_simp [hp_ne]
    ring
  rw [h_val] at h2
  refine h2.congr_fun fun x ↦ ?_
  unfold waitingTimePMF
  ring

/-- Series evaluation of the waiting-time second moment:
$\mathbb{E}[W_i^2] = \sum_{x=0}^\infty (x M)^2 \mathrm{Pr}\{W_i = x M\} =
(p^2 - 3p + 2) M^2 / p^2$. -/
theorem tsum_waitingTimeSq_eq_expectedWaitingTimeSq (M : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑' x : ℕ, ((x : ℝ) * M) ^ 2 * waitingTimePMF p x) = expectedWaitingTimeSq M p :=
  (hasSum_waitingTimeSq M hp0 hp1).tsum_eq

/-- Measure-theoretic evaluation of the second moment of the waiting time via `HasLaw` and
`ProbabilityTheory.geometricMeasure`: for `p ≠ 0`, if `G : Ω → ℕ` has law `geometricMeasure p`,
then `((G ω : ℝ) * M) ^ 2` has expectation `expectedWaitingTimeSq M (p : ℝ)`. -/
theorem integral_waitingTimeSq_hasLaw_geometricMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : Ω → ℕ} {p : unitInterval} (hp : p ≠ 0) (M : ℝ)
    (hG : ProbabilityTheory.HasLaw G (ProbabilityTheory.geometricMeasure p) P) :
    (∫ ω, ((G ω : ℝ) * M) ^ 2 ∂P) = expectedWaitingTimeSq M (p : ℝ) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  have hcomp :
      (∫ ω, ((G ω : ℝ) * M) ^ 2 ∂P) =
        ∫ n : ℕ, ((n : ℝ) * M) ^ 2 ∂(ProbabilityTheory.geometricMeasure p) :=
    hG.integral_comp (f := fun n : ℕ ↦ ((n : ℝ) * M) ^ 2)
      Measurable.of_discrete.aestronglyMeasurable
  rw [hcomp, ProbabilityTheory.integral_geometricMeasure hp]
  simpa [smul_eq_mul, waitingTimePMF_def, mul_comm] using
    tsum_waitingTimeSq_eq_expectedWaitingTimeSq M hp0 p.2.2

/-! ### Section III Opening: Equations (3), (5), (6), (7), and (8) -/

/-- Algebraic factorization of the time-average polygon area: for $N_t \ne 0$, the time-average
sum of polygon areas factors as $(N_t / t) \cdot ((1 / N_t) \sum_{i=1}^{N_t} Q_i)$. -/
theorem sampleAvgAoI_factorization {t N_t sumQ : ℝ} (hN : N_t ≠ 0) :
    sumQ / t = (N_t / t) * ((1 / N_t) * sumQ) := by
  field_simp [hN]

/-- Renewal-reward limit for the average AoI: if the departure rate $N_t / t$ converges to
$1 / \mathbb{E}[X_i]$ and the empirical mean of polygon areas
$(1 / N_t) \sum_{i=1}^{\lfloor N_t \rfloor} Q_i$ converges to $\mathbb{E}[Q_i]$, then the
time-average AoI converges to $\bar{\Delta} = \mathbb{E}[Q_i] / \mathbb{E}[X_i]$. -/
theorem tendsto_sampleAvgAoI_eq_div {ι : Type*} {F : Filter ι} (t N_t : ι → ℝ) (Q : ℕ → ℝ)
    {EX EQ : ℝ} (hEX : EX ≠ 0) (hN_ne : ∀ᶠ k in F, N_t k ≠ 0)
    (h_rate : Filter.Tendsto (fun k ↦ N_t k / t k) F (nhds (1 / EX)))
    (h_avgQ : Filter.Tendsto
      (fun k ↦ (1 / N_t k) * (∑ i ∈ Finset.Icc 1 (Nat.floor (N_t k)), Q i)) F (nhds EQ)) :
    Filter.Tendsto
      (fun k ↦ (∑ i ∈ Finset.Icc 1 (Nat.floor (N_t k)), Q i) / t k) F (nhds (EQ / EX)) := by
  have h_mul := h_rate.mul h_avgQ
  have h_lim : (1 / EX) * EQ = EQ / EX := by
    field_simp [hEX]
  rw [h_lim] at h_mul
  refine h_mul.congr' ?_
  filter_upwards [hN_ne] with k hk
  exact (sampleAvgAoI_factorization hk).symm

/-- Average AoI expression $\bar{\Delta} = \mathbb{E}[X_i^2] / (2 \mathbb{E}[X_i]) +
\mathbb{E}[S_{i-1} X_i] / \mathbb{E}[X_i] - 1 / 2$ in terms of the inter-departure moments
$\mathbb{E}[X_i]$, $\mathbb{E}[X_i^2]$, and $\mathbb{E}[S_{i-1} X_i]$. -/
noncomputable def aaoiFromDepartureMoments (EX EX2 ESX : ℝ) : ℝ :=
  EX2 / (2 * EX) + ESX / EX - 1 / 2

theorem aaoiFromDepartureMoments_def (EX EX2 ESX : ℝ) :
    aaoiFromDepartureMoments EX EX2 ESX = EX2 / (2 * EX) + ESX / EX - 1 / 2 := by
  rfl

/-- Algebraic step dividing $\mathbb{E}[Q_i] = (\mathbb{E}[X_i^2] - \mathbb{E}[X_i]) / 2 +
\mathbb{E}[S_{i-1} X_i]$ by $\mathbb{E}[X_i] \ne 0$ to yield `aaoiFromDepartureMoments`. -/
theorem polygonArea_expectation_div_eq {EX EX2 ESX : ℝ} (hEX : EX ≠ 0) :
    ((EX2 - EX) / 2 + ESX) / EX = aaoiFromDepartureMoments EX EX2 ESX := by
  unfold aaoiFromDepartureMoments
  field_simp [hEX]
  ring

/-- Measure-theoretic expectation ratio for the polygon area: for random variables $S$
and $X$ on a measure space $(\Omega, \mu)$ with $X$, $X^2$, and $S X$ integrable and
$\mathbb{E}[X] \ne 0$, the ratio $\mathbb{E}[Q(S, X)] / \mathbb{E}[X]$ equals
`aaoiFromDepartureMoments` evaluated at $\mathbb{E}[X]$, $\mathbb{E}[X^2]$, and
$\mathbb{E}[S X]$. -/
theorem integral_polygonArea_div_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S X : Ω → ℝ) (hX : Integrable X μ)
    (hX2 : Integrable (fun ω ↦ (X ω) ^ 2) μ) (hSX : Integrable (fun ω ↦ S ω * X ω) μ)
    (hEX : (∫ ω, X ω ∂μ) ≠ 0) :
    (∫ ω, polygonArea (S ω) (X ω) ∂μ) / (∫ ω, X ω ∂μ) =
      aaoiFromDepartureMoments (∫ ω, X ω ∂μ) (∫ ω, (X ω) ^ 2 ∂μ) (∫ ω, S ω * X ω ∂μ) := by
  have h_sub_div : Integrable (fun ω ↦ ((X ω) ^ 2 - X ω) / 2) μ := (hX2.sub hX).div_const 2
  have h_int_Q :
      (∫ ω, polygonArea (S ω) (X ω) ∂μ) =
        (((∫ ω, (X ω) ^ 2 ∂μ) - (∫ ω, X ω ∂μ)) / 2) + (∫ ω, S ω * X ω ∂μ) := by
    unfold polygonArea
    rw [integral_add h_sub_div hSX, integral_div, integral_sub hX2 hX]
  rw [h_int_Q, polygonArea_expectation_div_eq hEX]

/-- Decomposition $S_{i-1} = l_{i-1} + \alpha_{i-1}$ of the service time into the time $l_{i-1}$
spent in the generation frame and the time $\alpha_{i-1}$ spent in the transmission frame until
reception. -/
def decomposedServiceTime (l αPrev : ℝ) : ℝ :=
  l + αPrev

theorem decomposedServiceTime_def (l αPrev : ℝ) :
    decomposedServiceTime l αPrev = l + αPrev := by
  rfl

/-- Decomposition $X_i = M - \alpha_{i-1} + Y_i - M + \alpha_i$ of the inter-departure time between
the $(i-1)$-th and $i$-th receptions into the remaining slots $M - \alpha_{i-1}$ of the $(i-1)$-th
reception frame, the intervening frames $Y_i - M$ without reception, and the slots $\alpha_i$ in the
$i$-th reception frame until reception. -/
def decomposedInterDeparture (M αPrev Y αCurr : ℝ) : ℝ :=
  M - αPrev + Y - M + αCurr

theorem decomposedInterDeparture_def (M αPrev Y αCurr : ℝ) :
    decomposedInterDeparture M αPrev Y αCurr = M - αPrev + Y - M + αCurr := by
  rfl

/-- Cancellation of the frame length $M$ in `decomposedInterDeparture`:
$M - \alpha_{i-1} + Y_i - M + \alpha_i = Y_i - \alpha_{i-1} + \alpha_i$. -/
@[simp]
theorem decomposedInterDeparture_eq (M αPrev Y αCurr : ℝ) :
    decomposedInterDeparture M αPrev Y αCurr = Y - αPrev + αCurr := by
  unfold decomposedInterDeparture
  ring

/-- Reduced average AoI expression
$\bar{\Delta} = \mathbb{E}[Y_i^2] / (2 \mathbb{E}[Y_i]) + \mathbb{E}[S_{i-1}] - 1 / 2$ in terms of
the frame-aligned inter-departure moments $\mathbb{E}[Y_i]$, $\mathbb{E}[Y_i^2]$ and expected
service time $\mathbb{E}[S_{i-1}]$. -/
noncomputable def aaoiFromFrameMoments (EY EY2 ES : ℝ) : ℝ :=
  EY2 / (2 * EY) + ES - 1 / 2

theorem aaoiFromFrameMoments_def (EY EY2 ES : ℝ) :
    aaoiFromFrameMoments EY EY2 ES = EY2 / (2 * EY) + ES - 1 / 2 := by
  rfl

/-- Variance cancellation identity: substituting $\mathbb{E}[X_i] = \mathbb{E}[Y_i]$,
$\mathbb{E}[X_i^2] = \mathbb{E}[Y_i^2] + 2\,\mathrm{Var}(\alpha)$, and
$\mathbb{E}[S_{i-1} X_i] = \mathbb{E}[S_{i-1}] \mathbb{E}[Y_i] - \mathrm{Var}(\alpha)$ into
`aaoiFromDepartureMoments` cancels $\mathrm{Var}(\alpha)$ and yields `aaoiFromFrameMoments`. -/
theorem aaoiFromDepartureMoments_eq_aaoiFromFrameMoments {EY EY2 ES varAlpha : ℝ} (hEY : EY ≠ 0) :
    aaoiFromDepartureMoments EY (EY2 + 2 * varAlpha) (ES * EY - varAlpha) =
      aaoiFromFrameMoments EY EY2 ES := by
  unfold aaoiFromDepartureMoments aaoiFromFrameMoments
  field_simp [hEY]
  ring

/-- For independent real-valued random variables $X$ and $Y$ on a measure space $(\Omega, \mu)$
that are integrable (hence AE strongly measurable), the expectation of their product factors as
$\mathbb{E}[X Y] = \mathbb{E}[X] \mathbb{E}[Y]$. -/
theorem integral_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X Y : Ω → ℝ} (h_ind : ProbabilityTheory.IndepFun X Y μ)
    (hX : Integrable X μ) (hY : Integrable Y μ) :
    (∫ ω, X ω * Y ω ∂μ) = (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ) :=
  h_ind.integral_fun_mul_eq_mul_integral hX.aestronglyMeasurable hY.aestronglyMeasurable

/-- Expectation equality $\mathbb{E}[X_i] = \mathbb{E}[Y_i]$ under identically distributed
transmission-frame reception offsets $\alpha_{i-1}$ and $\alpha_i$ with
$\mathbb{E}[\alpha_i] = \mathbb{E}[\alpha_{i-1}]$. -/
theorem integral_decomposedInterDeparture_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M : ℝ) (Y αPrev αCurr : Ω → ℝ) (hY : Integrable Y μ) (hαPrev : Integrable αPrev μ)
    (hαCurr : Integrable αCurr μ) (hα_mean : (∫ ω, αCurr ω ∂μ) = ∫ ω, αPrev ω ∂μ) :
    (∫ ω, decomposedInterDeparture M (αPrev ω) (Y ω) (αCurr ω) ∂μ) = ∫ ω, Y ω ∂μ := by
  simp only [decomposedInterDeparture_eq]
  have hYα : Integrable (fun ω ↦ Y ω - αPrev ω) μ := hY.sub hαPrev
  rw [integral_add hYα hαCurr, integral_sub hY hαPrev, hα_mean]
  ring

/-- Second moment of the decomposed inter-departure time $X_i = M - \alpha_{i-1} + Y_i - M +
\alpha_i$: under identically distributed reception offsets $\alpha_{i-1}, \alpha_i$ uncorrelated
with $Y_i$ and with each other,
$\mathbb{E}[X_i^2] = \mathbb{E}[Y_i^2] +
2 (\mathbb{E}[\alpha_{i-1}^2] - \mathbb{E}[\alpha_{i-1}]^2)$. -/
theorem integral_decomposedInterDeparture_sq_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M : ℝ) (Y αPrev αCurr : Ω → ℝ)
    (hY2 : Integrable (fun ω ↦ (Y ω) ^ 2) μ)
    (hαPrev2 : Integrable (fun ω ↦ (αPrev ω) ^ 2) μ)
    (hαCurr2 : Integrable (fun ω ↦ (αCurr ω) ^ 2) μ)
    (hYαPrev : Integrable (fun ω ↦ Y ω * αPrev ω) μ)
    (hYαCurr : Integrable (fun ω ↦ Y ω * αCurr ω) μ)
    (hαPrevCurr : Integrable (fun ω ↦ αPrev ω * αCurr ω) μ)
    (hα_mean : (∫ ω, αCurr ω ∂μ) = ∫ ω, αPrev ω ∂μ)
    (hα_sq : (∫ ω, (αCurr ω) ^ 2 ∂μ) = ∫ ω, (αPrev ω) ^ 2 ∂μ)
    (h_ind_YαPrev : (∫ ω, Y ω * αPrev ω ∂μ) = (∫ ω, Y ω ∂μ) * (∫ ω, αPrev ω ∂μ))
    (h_ind_YαCurr : (∫ ω, Y ω * αCurr ω ∂μ) = (∫ ω, Y ω ∂μ) * (∫ ω, αCurr ω ∂μ))
    (h_ind_αPrevCurr : (∫ ω, αPrev ω * αCurr ω ∂μ) = (∫ ω, αPrev ω ∂μ) * (∫ ω, αCurr ω ∂μ)) :
    (∫ ω, (decomposedInterDeparture M (αPrev ω) (Y ω) (αCurr ω)) ^ 2 ∂μ) =
      (∫ ω, (Y ω) ^ 2 ∂μ) + 2 * ((∫ ω, (αPrev ω) ^ 2 ∂μ) - (∫ ω, αPrev ω ∂μ) ^ 2) := by
  have h_expand :
      (fun ω ↦ (decomposedInterDeparture M (αPrev ω) (Y ω) (αCurr ω)) ^ 2) =
        fun ω ↦ ((((Y ω) ^ 2 + (αPrev ω) ^ 2 + (αCurr ω) ^ 2) - 2 * (Y ω * αPrev ω)) +
          2 * (Y ω * αCurr ω)) - 2 * (αPrev ω * αCurr ω) := by
    ext ω
    simp only [decomposedInterDeparture_eq]
    ring
  rw [h_expand]
  have h12 : Integrable (fun ω ↦ (Y ω) ^ 2 + (αPrev ω) ^ 2) μ := hY2.add hαPrev2
  have h123 : Integrable (fun ω ↦ (Y ω) ^ 2 + (αPrev ω) ^ 2 + (αCurr ω) ^ 2) μ :=
    h12.add hαCurr2
  have h1234 :
      Integrable (fun ω ↦ (Y ω) ^ 2 + (αPrev ω) ^ 2 + (αCurr ω) ^ 2 - 2 * (Y ω * αPrev ω)) μ :=
    h123.sub (hYαPrev.const_mul 2)
  have h12345 :
      Integrable (fun ω ↦ ((Y ω) ^ 2 + (αPrev ω) ^ 2 + (αCurr ω) ^ 2 - 2 * (Y ω * αPrev ω)) +
        2 * (Y ω * αCurr ω)) μ :=
    h1234.add (hYαCurr.const_mul 2)
  rw [integral_sub h12345 (hαPrevCurr.const_mul 2),
    integral_add h1234 (hYαCurr.const_mul 2),
    integral_sub h123 (hYαPrev.const_mul 2),
    integral_add h12 hαCurr2,
    integral_add hY2 hαPrev2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    h_ind_YαPrev, h_ind_YαCurr, h_ind_αPrevCurr, hα_mean, hα_sq]
  ring

/-- Canonical `ProbabilityTheory.variance` form of the decomposed inter-departure second moment:
for square-integrable pairwise independent `Y`, `αPrev`, `αCurr` on a probability space
`(Ω, μ)` with equal first and second moments for `αPrev` and `αCurr`,
$\mathbb{E}[X_i^2] = \mathbb{E}[Y_i^2] + 2\,\mathrm{Var}(\alpha_{i-1})$. -/
theorem integral_decomposedInterDeparture_sq_eq_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : ℝ) (Y αPrev αCurr : Ω → ℝ)
    (hY_lp : MemLp Y 2 μ) (hαPrev_lp : MemLp αPrev 2 μ) (hαCurr_lp : MemLp αCurr 2 μ)
    (h_ind_YαPrev : ProbabilityTheory.IndepFun Y αPrev μ)
    (h_ind_YαCurr : ProbabilityTheory.IndepFun Y αCurr μ)
    (h_ind_αPrevCurr : ProbabilityTheory.IndepFun αPrev αCurr μ)
    (hα_mean : (∫ ω, αCurr ω ∂μ) = ∫ ω, αPrev ω ∂μ)
    (hα_sq : (∫ ω, (αCurr ω) ^ 2 ∂μ) = ∫ ω, (αPrev ω) ^ 2 ∂μ) :
    (∫ ω, (decomposedInterDeparture M (αPrev ω) (Y ω) (αCurr ω)) ^ 2 ∂μ) =
      (∫ ω, (Y ω) ^ 2 ∂μ) + 2 * ProbabilityTheory.variance αPrev μ := by
  have hY : Integrable Y μ := hY_lp.integrable one_le_two
  have hαPrev : Integrable αPrev μ := hαPrev_lp.integrable one_le_two
  have hαCurr : Integrable αCurr μ := hαCurr_lp.integrable one_le_two
  have hY2 : Integrable (fun ω ↦ (Y ω) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hY_lp.aestronglyMeasurable).mp hY_lp
  have hαPrev2 : Integrable (fun ω ↦ (αPrev ω) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hαPrev_lp.aestronglyMeasurable).mp hαPrev_lp
  have hαCurr2 : Integrable (fun ω ↦ (αCurr ω) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hαCurr_lp.aestronglyMeasurable).mp hαCurr_lp
  have hYαPrev : Integrable (fun ω ↦ Y ω * αPrev ω) μ := h_ind_YαPrev.integrable_mul hY hαPrev
  have hYαCurr : Integrable (fun ω ↦ Y ω * αCurr ω) μ := h_ind_YαCurr.integrable_mul hY hαCurr
  have hαPrevCurr : Integrable (fun ω ↦ αPrev ω * αCurr ω) μ :=
    h_ind_αPrevCurr.integrable_mul hαPrev hαCurr
  rw [ProbabilityTheory.variance_eq_sub hαPrev_lp]
  exact integral_decomposedInterDeparture_sq_eq μ M Y αPrev αCurr hY2 hαPrev2 hαCurr2
    hYαPrev hYαCurr hαPrevCurr hα_mean hα_sq
    (integral_mul_of_indepFun μ h_ind_YαPrev hY hαPrev)
    (integral_mul_of_indepFun μ h_ind_YαCurr hY hαCurr)
    (integral_mul_of_indepFun μ h_ind_αPrevCurr hαPrev hαCurr)

/-- Cross-moment of the service time $S_{i-1} = l_{i-1} + \alpha_{i-1}$ and inter-departure time
$X_i = M - \alpha_{i-1} + Y_i - M + \alpha_i$: under pairwise uncorrelation of $Y_i$ with
$(l_{i-1}, \alpha_{i-1})$, of $l_{i-1}$ with $(\alpha_{i-1}, \alpha_i)$, and of $\alpha_{i-1}$ with
$\alpha_i$, together with $\mathbb{E}[\alpha_i] = \mathbb{E}[\alpha_{i-1}]$,
$\mathbb{E}[S_{i-1} X_i] = \mathbb{E}[S_{i-1}] \mathbb{E}[Y_i] -
(\mathbb{E}[\alpha_{i-1}^2] - \mathbb{E}[\alpha_{i-1}]^2)$. -/
theorem integral_decomposedServiceTime_mul_interDeparture_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M : ℝ) (l Y αPrev αCurr : Ω → ℝ)
    (hl : Integrable l μ) (hαPrev : Integrable αPrev μ)
    (hαPrev2 : Integrable (fun ω ↦ (αPrev ω) ^ 2) μ)
    (hlY : Integrable (fun ω ↦ l ω * Y ω) μ)
    (hαPrevY : Integrable (fun ω ↦ αPrev ω * Y ω) μ)
    (hlαPrev : Integrable (fun ω ↦ l ω * αPrev ω) μ)
    (hlαCurr : Integrable (fun ω ↦ l ω * αCurr ω) μ)
    (hαPrevCurr : Integrable (fun ω ↦ αPrev ω * αCurr ω) μ)
    (hα_mean : (∫ ω, αCurr ω ∂μ) = ∫ ω, αPrev ω ∂μ)
    (h_ind_lY : (∫ ω, l ω * Y ω ∂μ) = (∫ ω, l ω ∂μ) * (∫ ω, Y ω ∂μ))
    (h_ind_αPrevY : (∫ ω, αPrev ω * Y ω ∂μ) = (∫ ω, αPrev ω ∂μ) * (∫ ω, Y ω ∂μ))
    (h_ind_lαPrev : (∫ ω, l ω * αPrev ω ∂μ) = (∫ ω, l ω ∂μ) * (∫ ω, αPrev ω ∂μ))
    (h_ind_lαCurr : (∫ ω, l ω * αCurr ω ∂μ) = (∫ ω, l ω ∂μ) * (∫ ω, αCurr ω ∂μ))
    (h_ind_αPrevCurr : (∫ ω, αPrev ω * αCurr ω ∂μ) = (∫ ω, αPrev ω ∂μ) * (∫ ω, αCurr ω ∂μ)) :
    (∫ ω, decomposedServiceTime (l ω) (αPrev ω) *
        decomposedInterDeparture M (αPrev ω) (Y ω) (αCurr ω) ∂μ) =
      (∫ ω, decomposedServiceTime (l ω) (αPrev ω) ∂μ) * (∫ ω, Y ω ∂μ) -
        ((∫ ω, (αPrev ω) ^ 2 ∂μ) - (∫ ω, αPrev ω ∂μ) ^ 2) := by
  have h_expand :
      (fun ω ↦ decomposedServiceTime (l ω) (αPrev ω) *
        decomposedInterDeparture M (αPrev ω) (Y ω) (αCurr ω)) =
        fun ω ↦ ((((l ω * Y ω + αPrev ω * Y ω) - l ω * αPrev ω) + l ω * αCurr ω) -
          (αPrev ω) ^ 2) + αPrev ω * αCurr ω := by
    ext ω
    simp only [decomposedServiceTime, decomposedInterDeparture_eq]
    ring
  rw [h_expand]
  have h12 : Integrable (fun ω ↦ l ω * Y ω + αPrev ω * Y ω) μ := hlY.add hαPrevY
  have h123 : Integrable (fun ω ↦ (l ω * Y ω + αPrev ω * Y ω) - l ω * αPrev ω) μ :=
    h12.sub hlαPrev
  have h1234 :
      Integrable (fun ω ↦ ((l ω * Y ω + αPrev ω * Y ω) - l ω * αPrev ω) + l ω * αCurr ω) μ :=
    h123.add hlαCurr
  have h12345 :
      Integrable (fun ω ↦ (((l ω * Y ω + αPrev ω * Y ω) - l ω * αPrev ω) + l ω * αCurr ω) -
        (αPrev ω) ^ 2) μ :=
    h1234.sub hαPrev2
  rw [integral_add h12345 hαPrevCurr,
    integral_sub h1234 hαPrev2,
    integral_add h123 hlαCurr,
    integral_sub h12 hlαPrev,
    integral_add hlY hαPrevY]
  have hS : (∫ ω, decomposedServiceTime (l ω) (αPrev ω) ∂μ) =
      (∫ ω, l ω ∂μ) + (∫ ω, αPrev ω ∂μ) :=
    integral_add hl hαPrev
  rw [hS, h_ind_lY, h_ind_αPrevY, h_ind_lαPrev, h_ind_lαCurr, h_ind_αPrevCurr, hα_mean]
  ring

/-- Canonical `ProbabilityTheory.variance` form of the service-time/inter-departure cross-moment:
under `IndepFun` on a probability space `(Ω, μ)` with square-integrable `αPrev`,
$\mathbb{E}[S_{i-1} X_i] = \mathbb{E}[S_{i-1}] \mathbb{E}[Y_i] - \mathrm{Var}(\alpha_{i-1})$. -/
theorem integral_decomposedServiceTime_mul_interDeparture_eq_variance {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (M : ℝ)
    (l Y αPrev αCurr : Ω → ℝ)
    (hl : Integrable l μ) (hY : Integrable Y μ) (hαPrev_lp : MemLp αPrev 2 μ)
    (hαCurr : Integrable αCurr μ)
    (h_ind_lY : ProbabilityTheory.IndepFun l Y μ)
    (h_ind_αPrevY : ProbabilityTheory.IndepFun αPrev Y μ)
    (h_ind_lαPrev : ProbabilityTheory.IndepFun l αPrev μ)
    (h_ind_lαCurr : ProbabilityTheory.IndepFun l αCurr μ)
    (h_ind_αPrevCurr : ProbabilityTheory.IndepFun αPrev αCurr μ)
    (hα_mean : (∫ ω, αCurr ω ∂μ) = ∫ ω, αPrev ω ∂μ) :
    (∫ ω, decomposedServiceTime (l ω) (αPrev ω) *
        decomposedInterDeparture M (αPrev ω) (Y ω) (αCurr ω) ∂μ) =
      (∫ ω, decomposedServiceTime (l ω) (αPrev ω) ∂μ) * (∫ ω, Y ω ∂μ) -
        ProbabilityTheory.variance αPrev μ := by
  have hαPrev : Integrable αPrev μ := hαPrev_lp.integrable one_le_two
  have hαPrev2 : Integrable (fun ω ↦ (αPrev ω) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hαPrev_lp.aestronglyMeasurable).mp hαPrev_lp
  have hlY : Integrable (fun ω ↦ l ω * Y ω) μ := h_ind_lY.integrable_mul hl hY
  have hαPrevY : Integrable (fun ω ↦ αPrev ω * Y ω) μ := h_ind_αPrevY.integrable_mul hαPrev hY
  have hlαPrev : Integrable (fun ω ↦ l ω * αPrev ω) μ := h_ind_lαPrev.integrable_mul hl hαPrev
  have hlαCurr : Integrable (fun ω ↦ l ω * αCurr ω) μ := h_ind_lαCurr.integrable_mul hl hαCurr
  have hαPrevCurr : Integrable (fun ω ↦ αPrev ω * αCurr ω) μ :=
    h_ind_αPrevCurr.integrable_mul hαPrev hαCurr
  rw [ProbabilityTheory.variance_eq_sub hαPrev_lp]
  exact integral_decomposedServiceTime_mul_interDeparture_eq μ M l Y αPrev αCurr hl hαPrev hαPrev2
    hlY hαPrevY hlαPrev hlαCurr hαPrevCurr hα_mean
    (integral_mul_of_indepFun μ h_ind_lY hl hY)
    (integral_mul_of_indepFun μ h_ind_αPrevY hαPrev hY)
    (integral_mul_of_indepFun μ h_ind_lαPrev hl hαPrev)
    (integral_mul_of_indepFun μ h_ind_lαCurr hl hαCurr)
    (integral_mul_of_indepFun μ h_ind_αPrevCurr hαPrev hαCurr)

/-- Full measure-theoretic variance-cancellation derivation: combining the polygon-area,
second-moment, and cross-moment formulas on a measure space $(\Omega, \mu)$ proves that the
expected polygon-area ratio for $S_{i-1} = l_{i-1} + \alpha_{i-1}$ and
$X_i = M - \alpha_{i-1} + Y_i - M + \alpha_i$ reduces to
$\bar{\Delta} = \mathbb{E}[Y_i^2] / (2 \mathbb{E}[Y_i]) + \mathbb{E}[S_{i-1}] - 1 / 2$. -/
theorem integral_polygonArea_decomposed_div_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M : ℝ) (l Y αPrev αCurr : Ω → ℝ)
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
    (hEY : (∫ ω, Y ω ∂μ) ≠ 0) :
    (∫ ω, polygonArea (decomposedServiceTime (l ω) (αPrev ω))
        (decomposedInterDeparture M (αPrev ω) (Y ω) (αCurr ω)) ∂μ) /
      (∫ ω, decomposedInterDeparture M (αPrev ω) (Y ω) (αCurr ω) ∂μ) =
      aaoiFromFrameMoments (∫ ω, Y ω ∂μ) (∫ ω, (Y ω) ^ 2 ∂μ)
        (∫ ω, decomposedServiceTime (l ω) (αPrev ω) ∂μ) := by
  have hX : Integrable (fun ω ↦ decomposedInterDeparture M (αPrev ω) (Y ω) (αCurr ω)) μ := by
    simp only [decomposedInterDeparture_eq]
    exact (hY.sub hαPrev).add hαCurr
  have hX2 : Integrable (fun ω ↦ (decomposedInterDeparture M (αPrev ω) (Y ω) (αCurr ω)) ^ 2) μ := by
    have h_eq :
        (fun ω ↦ (decomposedInterDeparture M (αPrev ω) (Y ω) (αCurr ω)) ^ 2) =
          fun ω ↦ ((((Y ω) ^ 2 + (αPrev ω) ^ 2 + (αCurr ω) ^ 2) - 2 * (Y ω * αPrev ω)) +
            2 * (Y ω * αCurr ω)) - 2 * (αPrev ω * αCurr ω) := by
      ext ω
      simp only [decomposedInterDeparture_eq]
      ring
    rw [h_eq]
    exact (((((hY2.add hαPrev2).add hαCurr2).sub (hYαPrev.const_mul 2)).add
      (hYαCurr.const_mul 2)).sub (hαPrevCurr.const_mul 2))
  have hSX : Integrable (fun ω ↦ decomposedServiceTime (l ω) (αPrev ω) *
      decomposedInterDeparture M (αPrev ω) (Y ω) (αCurr ω)) μ := by
    have h_eq :
        (fun ω ↦ decomposedServiceTime (l ω) (αPrev ω) *
          decomposedInterDeparture M (αPrev ω) (Y ω) (αCurr ω)) =
          fun ω ↦ ((((l ω * Y ω + αPrev ω * Y ω) - l ω * αPrev ω) + l ω * αCurr ω) -
            (αPrev ω) ^ 2) + αPrev ω * αCurr ω := by
      ext ω
      simp only [decomposedServiceTime, decomposedInterDeparture_eq]
      ring
    rw [h_eq]
    exact (((((hlY.add hαPrevY).sub hlαPrev).add hlαCurr).sub hαPrev2).add hαPrevCurr)
  have hEX_eq := integral_decomposedInterDeparture_eq μ M Y αPrev αCurr hY hαPrev hαCurr hα_mean
  have hEX_ne : (∫ ω, decomposedInterDeparture M (αPrev ω) (Y ω) (αCurr ω) ∂μ) ≠ 0 := by
    rwa [hEX_eq]
  rw [integral_polygonArea_div_eq μ
    (fun ω ↦ decomposedServiceTime (l ω) (αPrev ω))
    (fun ω ↦ decomposedInterDeparture M (αPrev ω) (Y ω) (αCurr ω))
    hX hX2 hSX hEX_ne,
    hEX_eq,
    integral_decomposedInterDeparture_sq_eq μ M Y αPrev αCurr hY2 hαPrev2 hαCurr2
      hYαPrev hYαCurr hαPrevCurr hα_mean hα_sq h_ind_YαPrev h_ind_YαCurr h_ind_αPrevCurr,
    integral_decomposedServiceTime_mul_interDeparture_eq μ M l Y αPrev αCurr hl hαPrev hαPrev2
      hlY hαPrevY hlαPrev hlαCurr hαPrevCurr hα_mean h_ind_lY h_ind_αPrevY h_ind_lαPrev
      h_ind_lαCurr h_ind_αPrevCurr,
    aaoiFromDepartureMoments_eq_aaoiFromFrameMoments hEY]

/-- Variance-cancellation reduction to `aaoiFromFrameMoments` stated directly under
`ProbabilityTheory.IndepFun` and `MemLp 2` hypotheses on a measure space `(Ω, μ)`. -/
theorem integral_polygonArea_decomposed_div_eq_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : ℝ) (l Y αPrev αCurr : Ω → ℝ)
    (hl : Integrable l μ) (hY_lp : MemLp Y 2 μ) (hαPrev_lp : MemLp αPrev 2 μ)
    (hαCurr_lp : MemLp αCurr 2 μ)
    (h_ind_YαPrev : ProbabilityTheory.IndepFun Y αPrev μ)
    (h_ind_YαCurr : ProbabilityTheory.IndepFun Y αCurr μ)
    (h_ind_αPrevCurr : ProbabilityTheory.IndepFun αPrev αCurr μ)
    (h_ind_lY : ProbabilityTheory.IndepFun l Y μ)
    (h_ind_lαPrev : ProbabilityTheory.IndepFun l αPrev μ)
    (h_ind_lαCurr : ProbabilityTheory.IndepFun l αCurr μ)
    (hα_mean : (∫ ω, αCurr ω ∂μ) = ∫ ω, αPrev ω ∂μ)
    (hα_sq : (∫ ω, (αCurr ω) ^ 2 ∂μ) = ∫ ω, (αPrev ω) ^ 2 ∂μ)
    (hEY : (∫ ω, Y ω ∂μ) ≠ 0) :
    (∫ ω, polygonArea (decomposedServiceTime (l ω) (αPrev ω))
        (decomposedInterDeparture M (αPrev ω) (Y ω) (αCurr ω)) ∂μ) /
      (∫ ω, decomposedInterDeparture M (αPrev ω) (Y ω) (αCurr ω) ∂μ) =
      aaoiFromFrameMoments (∫ ω, Y ω ∂μ) (∫ ω, (Y ω) ^ 2 ∂μ)
        (∫ ω, decomposedServiceTime (l ω) (αPrev ω) ∂μ) := by
  have hY : Integrable Y μ := hY_lp.integrable one_le_two
  have hαPrev : Integrable αPrev μ := hαPrev_lp.integrable one_le_two
  have hαCurr : Integrable αCurr μ := hαCurr_lp.integrable one_le_two
  have hY2 : Integrable (fun ω ↦ (Y ω) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hY_lp.aestronglyMeasurable).mp hY_lp
  have hαPrev2 : Integrable (fun ω ↦ (αPrev ω) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hαPrev_lp.aestronglyMeasurable).mp hαPrev_lp
  have hαCurr2 : Integrable (fun ω ↦ (αCurr ω) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hαCurr_lp.aestronglyMeasurable).mp hαCurr_lp
  have h_ind_αPrevY : ProbabilityTheory.IndepFun αPrev Y μ := h_ind_YαPrev.symm
  have hYαPrev : Integrable (fun ω ↦ Y ω * αPrev ω) μ := h_ind_YαPrev.integrable_mul hY hαPrev
  have hYαCurr : Integrable (fun ω ↦ Y ω * αCurr ω) μ := h_ind_YαCurr.integrable_mul hY hαCurr
  have hαPrevCurr : Integrable (fun ω ↦ αPrev ω * αCurr ω) μ :=
    h_ind_αPrevCurr.integrable_mul hαPrev hαCurr
  have hlY : Integrable (fun ω ↦ l ω * Y ω) μ := h_ind_lY.integrable_mul hl hY
  have hαPrevY : Integrable (fun ω ↦ αPrev ω * Y ω) μ := h_ind_αPrevY.integrable_mul hαPrev hY
  have hlαPrev : Integrable (fun ω ↦ l ω * αPrev ω) μ := h_ind_lαPrev.integrable_mul hl hαPrev
  have hlαCurr : Integrable (fun ω ↦ l ω * αCurr ω) μ := h_ind_lαCurr.integrable_mul hl hαCurr
  exact integral_polygonArea_decomposed_div_eq μ M l Y αPrev αCurr hl hY hαPrev hαCurr hY2
    hαPrev2 hαCurr2 hYαPrev hYαCurr hαPrevCurr hlY hαPrevY hlαPrev hlαCurr hα_mean hα_sq
    (integral_mul_of_indepFun μ h_ind_YαPrev hY hαPrev)
    (integral_mul_of_indepFun μ h_ind_YαCurr hY hαCurr)
    (integral_mul_of_indepFun μ h_ind_αPrevCurr hαPrev hαCurr)
    (integral_mul_of_indepFun μ h_ind_lY hl hY)
    (integral_mul_of_indepFun μ h_ind_αPrevY hαPrev hY)
    (integral_mul_of_indepFun μ h_ind_lαPrev hl hαPrev)
    (integral_mul_of_indepFun μ h_ind_lαCurr hl hαCurr) hEY

end Papers.arxiv_2206_00874
