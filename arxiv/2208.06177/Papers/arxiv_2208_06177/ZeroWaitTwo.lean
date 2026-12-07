module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Moltafet, Markus Leinonen, Marian
   Codreanu, Roy D. Yates, "Status Update Control and Analysis under Two-Way Delay",
   arXiv:2208.06177 (v2), https://arxiv.org/abs/2208.06177. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2208_06177.ZeroWaitOne

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Zero-Wait-2 (`\ZWtwo`) Age of Information Analysis and Policy Comparison

This module formalizes the pipelined 2-Packet zero-wait policy (`\ZWtwo`), its two-step busy-event
partition, geometric residual/conditional moment identities, closed-form stationary average AoI,
and exact dominance comparison against `\ZWone` in `arXiv:2208.06177v2`:

1. Sample-path Lindley recursion (`zwTwoStart`, `tSampZW2`, `tSinkZW2`), busy events
   `zwTwoBusyEvent`, residual service times `zwTwoResidual`, schedule validity, all four branches
   of the two-step partition, and independence of consecutive busy events.
2. Busy-server probability `zwTwoBusyProb`, conditional request expectation given `zwTwoBusyEvent`,
   and the memoryless geometric residual moments on `zwTwoBusyEvent`.
3. Closed-form moments `E[I_i]`, `E[I_i^2]`, and `E[I_i * T_i]`, closed-form stationary average AoI
   `zwTwoAvgAoI`, sample-path ergodic convergence, and rate-region dominance over `zwOneAvgAoI`.

## Main declarations

* `Papers.«arxiv-2208.06177».zwTwoStart`, `tSampZW2`, `tSinkZW2`, `zwTwoBusyEvent`,
  `zwTwoResidual`: pipelined `\ZWtwo` sample-path schedule, busy event, and residual service time.
* `Papers.«arxiv-2208.06177».zwTwo_partition_idle_idle`, `zwTwo_partition_idle_busy`,
  `zwTwo_partition_busy_idle`, `zwTwo_partition_busy_busy`, `indepSet_zwTwoBusyEvent`:
  four-branch `(I_i, T_i)` partition and independence of `B_{i-1}` and `B_i`.
* `Papers.«arxiv-2208.06177».zwTwoBusyProb`, `measureReal_zwTwoBusyEvent`,
  `setIntegral_reqServ_zwTwoBusyEvent`, `condExp_reqServ_zwTwoBusyEvent`: busy-event probability
  `P_B` and conditional expectation `E[X_i | B_i]`.
* `Papers.«arxiv-2208.06177».integral_interArrival_zwTwo`, `integral_sq_interArrival_zwTwo`,
  `integral_interArrival_mul_sysTime_zwTwo`, `zwTwoAvgAoI`, `ergodicAvgAoI_zwTwo`: moments and
  closed-form `\ZWtwo` average AoI.
* `Papers.«arxiv-2208.06177».zwTwoAvgAoI_le_zwOneAvgAoI_iff`,
  `zwTwoAvgAoI_le_zwOneAvgAoI_of_or`, `zwTwoAvgAoI_le_zwOneAvgAoI_of_sqrt_two_div_two_le`:
  exact algebraic comparison between `\ZWtwo` and `\ZWone` and universal dominance for
  `μ ≥ √2 / 2`.

## Source correspondence

* Section V-B, Theorem 3, `\label{thm:ZW2}` (`main.tex:771-776`): `zwTwoAvgAoI`,
  `ergodicAvgAoI_zwTwo`, `tendsto_timeAvgAoI_zwTwo`.
* Section V-B, Corollary 1, `\label{Z_W_2&Z_W_1}`, `\label{Compa_W1_W2}` (`main.tex:782-795`):
  `zwTwoAvgAoI_le_zwOneAvgAoI_iff`, `zwTwoAvgAoI_le_zwOneAvgAoI_of_or`,
  `zwTwoAvgAoI_le_zwOneAvgAoI_of_sqrt_two_div_two_le`.
* Appendix A, `\label{BBpartition}` (`main.tex:1258-1265`): `zwTwo_partition_idle_idle`,
  `zwTwo_partition_idle_busy`, `zwTwo_partition_busy_idle`, `zwTwo_partition_busy_busy`.
* Appendix A, `main.tex:1266-1273`: `setIntegral_zwTwoResidual_zwTwoBusyEvent`,
  `setIntegral_sq_zwTwoResidual_zwTwoBusyEvent`, `indepSet_zwTwoBusyEvent`.
* Appendix A & B, Lemma 7, `\label{ZW2-XB-props}`, `\label{new-pro_X_Y}`
  (`main.tex:1278-1293, 1399-1430`): `zwTwoBusyProb`, `measureReal_zwTwoBusyEvent`,
  `setIntegral_reqServ_zwTwoBusyEvent`, `condExp_reqServ_zwTwoBusyEvent`.
* Appendix A, `\label{eqn:ZW2-EI}`, `\label{eqn:ZW2-EI2a}`, `\label{eqn:EI2}`,
  `\label{eqn:EITv3}`, `\label{eqn:EIT-v4}`, `\label{eqn:EIT}` (`main.tex:1297-1398`):
  `integral_interArrival_zwTwo`, `integral_sq_interArrival_zwTwo`,
  `integral_interArrival_mul_sysTime_zwTwo`, `ergodicAvgAoI_zwTwo_eq_busyProb`.
-/

public section

namespace Papers.arxiv_2208_06177

open Filter Finset MeasureTheory ProbabilityTheory Set Topology

/-! ### Section 1: Sample-Path `\ZWtwo` Schedule and Two-Step Partition -/

/-- Sampler-server service-start slot for status update packet `i` under the pipelined 2-Packet
zero-wait policy. -/
def zwTwoStart (ω : ServiceOmega) : ℕ → ℕ
  | 0 => 0
  | 1 => reqServ 1 ω
  | k + 2 =>
      max (zwTwoStart ω (k + 1) + reqServ (k + 2) ω)
        (zwTwoStart ω (k + 1) + updServ (k + 1) ω)

/-- Sampler generation timestamp `t'_i` of status update packet `i` under `\ZWtwo`. -/
def tSampZW2 (ω : ServiceOmega) : ℕ → ℕ
  | 0 => 0
  | j + 1 => zwTwoStart ω j + reqServ (j + 1) ω

/-- Sink reception timestamp `\bar{t}_i` of status update packet `i` under `\ZWtwo`. -/
def tSinkZW2 (ω : ServiceOmega) : ℕ → ℕ
  | 0 => 0
  | j + 1 => zwTwoStart ω (j + 1) + updServ (j + 1) ω

@[simp]
theorem zwTwoStart_zero (ω : ServiceOmega) : zwTwoStart ω 0 = 0 := by rfl

@[simp]
theorem zwTwoStart_one (ω : ServiceOmega) : zwTwoStart ω 1 = reqServ 1 ω := by rfl

@[simp]
theorem tSampZW2_zero (ω : ServiceOmega) : tSampZW2 ω 0 = 0 := by rfl

@[simp]
theorem tSinkZW2_zero (ω : ServiceOmega) : tSinkZW2 ω 0 = 0 := by rfl

@[simp]
theorem tSampZW2_succ (ω : ServiceOmega) (j : ℕ) :
    tSampZW2 ω (j + 1) = zwTwoStart ω j + reqServ (j + 1) ω := by rfl

@[simp]
theorem tSinkZW2_succ (ω : ServiceOmega) (j : ℕ) :
    tSinkZW2 ω (j + 1) = zwTwoStart ω (j + 1) + updServ (j + 1) ω := by rfl

theorem tSampZW2_one (ω : ServiceOmega) : tSampZW2 ω 1 = reqServ 1 ω := by simp

theorem tSinkZW2_one (ω : ServiceOmega) : tSinkZW2 ω 1 = reqServ 1 ω + updServ 1 ω := by rfl

/-- Lindley start-of-service recursion `zwTwoStart ω (j + 1) = max (tSampZW2 ω (j + 1))
(tSinkZW2 ω j)` for every `j : ℕ`. -/
theorem zwTwoStart_succ (ω : ServiceOmega) (j : ℕ) :
    zwTwoStart ω (j + 1) = max (tSampZW2 ω (j + 1)) (tSinkZW2 ω j) := by
  cases j with
  | zero => simp
  | succ k => rfl

theorem zwTwoStart_def (ω : ServiceOmega) (i : ℕ) :
    zwTwoStart ω i = match i with
      | 0 => 0
      | j + 1 => max (tSampZW2 ω (j + 1)) (tSinkZW2 ω j) := by
  cases i with
  | zero => rfl
  | succ j => exact zwTwoStart_succ ω j

theorem tSampZW2_def (ω : ServiceOmega) (i : ℕ) :
    tSampZW2 ω i = match i with
      | 0 => 0
      | j + 1 => zwTwoStart ω j + reqServ (j + 1) ω := by
  cases i <;> rfl

theorem tSinkZW2_def (ω : ServiceOmega) (i : ℕ) :
    tSinkZW2 ω i = match i with
      | 0 => 0
      | j + 1 => zwTwoStart ω (j + 1) + updServ (j + 1) ω := by
  cases i <;> rfl

/-- Event `B_i = {X_i < Y_{i-1}}` that update packet `i` arrives at a busy sampler server. -/
def zwTwoBusyEvent (i : ℕ) : Set ServiceOmega :=
  {ω | reqServ i ω < updServ (i - 1) ω}

theorem zwTwoBusyEvent_def (i : ℕ) :
    zwTwoBusyEvent i = {ω | reqServ i ω < updServ (i - 1) ω} := by rfl

@[simp]
theorem mem_zwTwoBusyEvent {i : ℕ} {ω : ServiceOmega} :
    ω ∈ zwTwoBusyEvent i ↔ reqServ i ω < updServ (i - 1) ω := Iff.rfl

theorem measurableSet_zwTwoBusyEvent (i : ℕ) : MeasurableSet (zwTwoBusyEvent i) := by
  have hpre : zwTwoBusyEvent i =
      (fun ω : ServiceOmega ↦ (reqServ i ω, updServ (i - 1) ω)) ⁻¹' {p : ℕ × ℕ | p.1 < p.2} := by
    rfl
  rw [hpre]
  exact ((measurable_reqServ i).prodMk (measurable_updServ (i - 1))) MeasurableSet.of_discrete

/-- Residual sampler service time `R_j = Y_j - X_{j+1}` when request `j + 1` arrives before update
`j` completes service. -/
def zwTwoResidual (j : ℕ) (ω : ServiceOmega) : ℕ :=
  updServ j ω - reqServ (j + 1) ω

theorem zwTwoResidual_def (j : ℕ) (ω : ServiceOmega) :
    zwTwoResidual j ω = updServ j ω - reqServ (j + 1) ω := by rfl

/-- Packet `i` never begins sampler service before its generation timestamp `tSampZW2 ω i`. -/
theorem tSampZW2_le_zwTwoStart (ω : ServiceOmega) (i : ℕ) :
    tSampZW2 ω i ≤ zwTwoStart ω i := by
  cases i with
  | zero => simp
  | succ j =>
    rw [zwTwoStart_succ]
    exact le_max_left _ _

/-- Causal ordering `tSampZW2 ω i ≤ tSinkZW2 ω i` holds on every sample path `ω`. -/
theorem tSampZW2_le_tSinkZW2 (ω : ServiceOmega) (i : ℕ) :
    tSampZW2 ω i ≤ tSinkZW2 ω i := by
  cases i with
  | zero => simp
  | succ j =>
    rw [tSinkZW2_succ]
    exact (tSampZW2_le_zwTwoStart ω (j + 1)).trans (Nat.le_add_right _ _)

/-- Sampler timestamps `tSampZW2 ω` are nondecreasing on every sample path `ω`. -/
theorem monotone_tSampZW2 (ω : ServiceOmega) : Monotone (tSampZW2 ω) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  rw [tSampZW2_succ]
  exact (tSampZW2_le_zwTwoStart ω j).trans (Nat.le_add_right _ _)

/-- Positive request service times make `tSampZW2 ω` strictly increasing. -/
theorem strictMono_tSampZW2 {ω : ServiceOmega} (hX : ∀ k, 1 ≤ reqServ k ω) :
    StrictMono (tSampZW2 ω) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have hle := tSampZW2_le_zwTwoStart ω j
  have hXj := hX (j + 1)
  rw [tSampZW2_succ]
  omega

/-- Positive status-update service times make `tSinkZW2 ω` strictly increasing. -/
theorem strictMono_tSinkZW2 {ω : ServiceOmega} (hY : ∀ k, 1 ≤ updServ k ω) :
    StrictMono (tSinkZW2 ω) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have hYj := hY (j + 1)
  have hle : tSinkZW2 ω j ≤ zwTwoStart ω (j + 1) := by
    rw [zwTwoStart_succ]
    exact le_max_right _ _
  rw [tSinkZW2_succ]
  omega

/-- Positive service times guarantee that `(tSampZW2 ω, tSinkZW2 ω)` is a valid update schedule. -/
theorem isValidUpdateSchedule_zwTwo {ω : ServiceOmega}
    (hX : ∀ k, 1 ≤ reqServ k ω) (hY : ∀ k, 1 ≤ updServ k ω) :
    IsValidUpdateSchedule (tSampZW2 ω) (tSinkZW2 ω) := by
  rw [isValidUpdateSchedule_iff]
  exact ⟨tSampZW2_zero ω, tSinkZW2_zero ω, strictMono_tSinkZW2 hY, tSampZW2_le_tSinkZW2 ω,
    (strictMono_tSampZW2 hX).monotone⟩

/-- Almost surely under `serviceProb μ γ`, `(tSampZW2 ω, tSinkZW2 ω)` forms a valid schedule. -/
theorem ae_isValidUpdateSchedule_zwTwo (μ γ : ℝ) :
    ∀ᵐ ω ∂(serviceProb μ γ), IsValidUpdateSchedule (tSampZW2 ω) (tSinkZW2 ω) := by
  filter_upwards [ae_one_le_reqServ μ γ, ae_one_le_updServ μ γ] with ω hX hY
  exact isValidUpdateSchedule_zwTwo hX hY

/-- For `j ≥ 2`, update `j` arrives before update `j - 1` departs (`t'_j < \bar{t}_{j-1}`) if and
only if `ω ∈ zwTwoBusyEvent j`. -/
theorem tSampZW2_lt_tSinkZW2_iff_mem_zwTwoBusyEvent (ω : ServiceOmega) {j : ℕ} (hj : 2 ≤ j) :
    tSampZW2 ω j < tSinkZW2 ω (j - 1) ↔ ω ∈ zwTwoBusyEvent j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := Nat.exists_eq_add_of_le' hj
  have hsub : k + 2 - 1 = k + 1 := by omega
  rw [hsub, mem_zwTwoBusyEvent, hsub, show k + 2 = (k + 1) + 1 by omega,
    tSampZW2_succ, tSinkZW2_succ]
  omega

theorem zwTwoStart_of_mem_zwTwoBusyEvent {ω : ServiceOmega} {j : ℕ} (hj : 2 ≤ j)
    (hB : ω ∈ zwTwoBusyEvent j) :
    zwTwoStart ω j = tSampZW2 ω j + zwTwoResidual (j - 1) ω := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := Nat.exists_eq_add_of_le' hj
  have hsub : k + 2 - 1 = k + 1 := by omega
  rw [mem_zwTwoBusyEvent, hsub] at hB
  rw [hsub, show k + 2 = (k + 1) + 1 by omega, zwTwoStart_succ, tSampZW2_succ, tSinkZW2_succ,
    zwTwoResidual_def]
  omega

theorem zwTwoStart_of_notMem_zwTwoBusyEvent {ω : ServiceOmega} {j : ℕ} (hj : 2 ≤ j)
    (hB : ω ∉ zwTwoBusyEvent j) :
    zwTwoStart ω j = tSampZW2 ω j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := Nat.exists_eq_add_of_le' hj
  have hsub : k + 2 - 1 = k + 1 := by omega
  rw [mem_zwTwoBusyEvent, hsub] at hB
  have hle : updServ (k + 1) ω ≤ reqServ (k + 2) ω := Nat.le_of_not_lt hB
  change zwTwoStart ω ((k + 1) + 1) = tSampZW2 ω ((k + 1) + 1)
  rw [zwTwoStart_succ, tSampZW2_succ, tSinkZW2_succ]
  rw [show k + 1 + 1 = k + 2 from rfl] at *
  omega

/-- For `i ≥ 3` and `ω ∉ B_{i-1}`, the interarrival time satisfies `I_i = X_i`. -/
theorem interArrival_zwTwo_of_notMem {ω : ServiceOmega} {i : ℕ} (hi : 3 ≤ i)
    (hB1 : ω ∉ zwTwoBusyEvent (i - 1)) :
    interArrival (tSampZW2 ω) i = reqServ i ω := by
  have hstart := zwTwoStart_of_notMem_zwTwoBusyEvent (by omega : 2 ≤ i - 1) hB1
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 3 := Nat.exists_eq_add_of_le' hi
  have hsub1 : k + 3 - 1 = k + 2 := by omega
  rw [hsub1] at hstart
  rw [interArrival_def, hsub1]
  change tSampZW2 ω ((k + 2) + 1) - tSampZW2 ω (k + 2) = reqServ (k + 3) ω
  rw [tSampZW2_succ, hstart]
  rw [show k + 2 + 1 = k + 3 from rfl]
  omega

/-- For `i ≥ 3` and `ω ∈ B_{i-1}`, the interarrival time satisfies `I_i = R_{i-2} + X_i`. -/
theorem interArrival_zwTwo_of_mem {ω : ServiceOmega} {i : ℕ} (hi : 3 ≤ i)
    (hB1 : ω ∈ zwTwoBusyEvent (i - 1)) :
    interArrival (tSampZW2 ω) i = zwTwoResidual (i - 2) ω + reqServ i ω := by
  have hstart := zwTwoStart_of_mem_zwTwoBusyEvent (by omega : 2 ≤ i - 1) hB1
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 3 := Nat.exists_eq_add_of_le' hi
  have hsub1 : k + 3 - 1 = k + 2 := by omega
  have hsub2 : k + 3 - 2 = k + 1 := by omega
  rw [hsub1, show k + 2 - 1 = k + 1 by omega] at hstart
  rw [interArrival_def, hsub1, hsub2]
  change tSampZW2 ω ((k + 2) + 1) - tSampZW2 ω (k + 2) =
    zwTwoResidual (k + 1) ω + reqServ (k + 3) ω
  rw [tSampZW2_succ, hstart]
  rw [show k + 2 + 1 = k + 3 from rfl]
  omega

/-- For `i ≥ 2` and `ω ∉ B_i`, the system time satisfies `T_i = Y_i`. -/
theorem sysTime_zwTwo_of_notMem {ω : ServiceOmega} {i : ℕ} (hi : 2 ≤ i)
    (hB2 : ω ∉ zwTwoBusyEvent i) :
    sysTime (tSampZW2 ω) (tSinkZW2 ω) i = updServ i ω := by
  have hstart := zwTwoStart_of_notMem_zwTwoBusyEvent hi hB2
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := Nat.exists_eq_add_of_le' hi
  rw [sysTime_def]
  change tSinkZW2 ω ((k + 1) + 1) - tSampZW2 ω (k + 2) = updServ (k + 2) ω
  rw [tSinkZW2_succ, show k + 1 + 1 = k + 2 from rfl, hstart]
  omega

/-- For `i ≥ 2` and `ω ∈ B_i`, the system time satisfies `T_i = R_{i-1} + Y_i`. -/
theorem sysTime_zwTwo_of_mem {ω : ServiceOmega} {i : ℕ} (hi : 2 ≤ i)
    (hB2 : ω ∈ zwTwoBusyEvent i) :
    sysTime (tSampZW2 ω) (tSinkZW2 ω) i = zwTwoResidual (i - 1) ω + updServ i ω := by
  have hstart := zwTwoStart_of_mem_zwTwoBusyEvent hi hB2
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := Nat.exists_eq_add_of_le' hi
  have hsub : k + 2 - 1 = k + 1 := by omega
  rw [hsub] at hstart
  rw [sysTime_def, hsub]
  change tSinkZW2 ω ((k + 1) + 1) - tSampZW2 ω (k + 2) =
    zwTwoResidual (k + 1) ω + updServ (k + 2) ω
  rw [tSinkZW2_succ, show k + 1 + 1 = k + 2 from rfl, hstart]
  omega

/-- Two-step partition branch `\bar{B}_{i-1} \cap \bar{B}_i` (`i ≥ 3`): `I_i = X_i` and
`T_i = Y_i`. -/
theorem zwTwo_partition_idle_idle {ω : ServiceOmega} {i : ℕ} (hi : 3 ≤ i)
    (hB1 : ω ∉ zwTwoBusyEvent (i - 1)) (hB2 : ω ∉ zwTwoBusyEvent i) :
    interArrival (tSampZW2 ω) i = reqServ i ω ∧
      sysTime (tSampZW2 ω) (tSinkZW2 ω) i = updServ i ω :=
  ⟨interArrival_zwTwo_of_notMem hi hB1, sysTime_zwTwo_of_notMem (by omega) hB2⟩

/-- Two-step partition branch `\bar{B}_{i-1} \cap B_i` (`i ≥ 3`): `I_i = X_i` and
`T_i = R_{i-1} + Y_i`. -/
theorem zwTwo_partition_idle_busy {ω : ServiceOmega} {i : ℕ} (hi : 3 ≤ i)
    (hB1 : ω ∉ zwTwoBusyEvent (i - 1)) (hB2 : ω ∈ zwTwoBusyEvent i) :
    interArrival (tSampZW2 ω) i = reqServ i ω ∧
      sysTime (tSampZW2 ω) (tSinkZW2 ω) i = zwTwoResidual (i - 1) ω + updServ i ω :=
  ⟨interArrival_zwTwo_of_notMem hi hB1, sysTime_zwTwo_of_mem (by omega) hB2⟩

/-- Two-step partition branch `B_{i-1} \cap \bar{B}_i` (`i ≥ 3`): `I_i = R_{i-2} + X_i` and
`T_i = Y_i`. -/
theorem zwTwo_partition_busy_idle {ω : ServiceOmega} {i : ℕ} (hi : 3 ≤ i)
    (hB1 : ω ∈ zwTwoBusyEvent (i - 1)) (hB2 : ω ∉ zwTwoBusyEvent i) :
    interArrival (tSampZW2 ω) i = zwTwoResidual (i - 2) ω + reqServ i ω ∧
      sysTime (tSampZW2 ω) (tSinkZW2 ω) i = updServ i ω :=
  ⟨interArrival_zwTwo_of_mem hi hB1, sysTime_zwTwo_of_notMem (by omega) hB2⟩

/-- Two-step partition branch `B_{i-1} \cap B_i` (`i ≥ 3`): `I_i = R_{i-2} + X_i` and
`T_i = R_{i-1} + Y_i`. -/
theorem zwTwo_partition_busy_busy {ω : ServiceOmega} {i : ℕ} (hi : 3 ≤ i)
    (hB1 : ω ∈ zwTwoBusyEvent (i - 1)) (hB2 : ω ∈ zwTwoBusyEvent i) :
    interArrival (tSampZW2 ω) i = zwTwoResidual (i - 2) ω + reqServ i ω ∧
      sysTime (tSampZW2 ω) (tSinkZW2 ω) i = zwTwoResidual (i - 1) ω + updServ i ω :=
  ⟨interArrival_zwTwo_of_mem hi hB1, sysTime_zwTwo_of_mem (by omega) hB2⟩

/-- Indicator decomposition of `(interArrival (tSampZW2 ω) i : ℝ)` for `i ≥ 3`. -/
theorem interArrival_zwTwo_cast_eq (ω : ServiceOmega) {i : ℕ} (hi : 3 ≤ i) :
    (interArrival (tSampZW2 ω) i : ℝ) =
      (reqServ i ω : ℝ) +
        (zwTwoBusyEvent (i - 1)).indicator (fun ω' ↦ (zwTwoResidual (i - 2) ω' : ℝ)) ω := by
  by_cases hB : ω ∈ zwTwoBusyEvent (i - 1)
  · simp [Set.indicator_of_mem hB, interArrival_zwTwo_of_mem hi hB, add_comm]
  · simp [Set.indicator_of_notMem hB, interArrival_zwTwo_of_notMem hi hB]

/-- Indicator decomposition of `(sysTime (tSampZW2 ω) (tSinkZW2 ω) i : ℝ)` for `i ≥ 2`. -/
theorem sysTime_zwTwo_cast_eq (ω : ServiceOmega) {i : ℕ} (hi : 2 ≤ i) :
    (sysTime (tSampZW2 ω) (tSinkZW2 ω) i : ℝ) =
      (updServ i ω : ℝ) +
        (zwTwoBusyEvent i).indicator (fun ω' ↦ (zwTwoResidual (i - 1) ω' : ℝ)) ω := by
  by_cases hB : ω ∈ zwTwoBusyEvent i
  · simp [Set.indicator_of_mem hB, sysTime_zwTwo_of_mem hi hB, add_comm]
  · simp [Set.indicator_of_notMem hB, sysTime_zwTwo_of_notMem hi hB]

/-! ### Section 2: Joint Cycle Pushforward & Independence of Busy Events -/

private def twoCyclesMap (i : ℕ) (ω : ServiceOmega) : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) :=
  ((reqServ (i - 1) ω, updServ (i - 2) ω),
    ((reqServ i ω, updServ (i - 1) ω), updServ i ω))

private lemma measurable_twoCyclesMap (i : ℕ) : Measurable (twoCyclesMap i) :=
  ((measurable_reqServ (i - 1)).prodMk (measurable_updServ (i - 2))).prodMk
    (((measurable_reqServ i).prodMk (measurable_updServ (i - 1))).prodMk
      (measurable_updServ i))

private lemma map_twoCycles_updServ_serviceProb (μ γ : ℝ) {i : ℕ} (hi : 3 ≤ i) :
    (serviceProb μ γ).map (twoCyclesMap i) =
      ((geomServiceMeasure γ).prod (geomServiceMeasure μ)).prod
        (((geomServiceMeasure γ).prod (geomServiceMeasure μ)).prod (geomServiceMeasure μ)) := by
  let rearr : ℕ × ℕ × ℕ × ℕ × ℕ → (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) :=
    fun ⟨x1, x2, y1, y2, y3⟩ ↦ ((x1, y1), ((x2, y2), y3))
  let tup : ServiceOmega → ℕ × ℕ × ℕ × ℕ × ℕ :=
    fun ω ↦ (reqServ (i - 1) ω, reqServ i ω, updServ (i - 2) ω, updServ (i - 1) ω, updServ i ω)
  have htup : Measurable tup :=
    (measurable_reqServ (i - 1)).prodMk ((measurable_reqServ i).prodMk
      ((measurable_updServ (i - 2)).prodMk
        ((measurable_updServ (i - 1)).prodMk (measurable_updServ i))))
  have hcomp : twoCyclesMap i = rearr ∘ tup := by rfl
  rw [hcomp, ← Measure.map_map Measurable.of_discrete htup,
    map_reqServ_pair_updServ_triple_serviceProb μ γ (by omega) (by omega) (by omega) (by omega)]
  apply Measure.ext_of_singleton
  rintro ⟨⟨x1, y1⟩, ⟨⟨x2, y2⟩, y3⟩⟩
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton _)]
  have hpre : rearr ⁻¹' {((x1, y1), ((x2, y2), y3))} = {(x1, x2, y1, y2, y3)} := by
    ext ⟨a, b, c, d, e⟩
    simp [rearr]
    tauto
  rw [hpre]
  simp only [← Set.singleton_prod_singleton, Measure.prod_prod]
  ring

/-- Consecutive busy events `zwTwoBusyEvent (i - 1)` and `zwTwoBusyEvent i` (`i ≥ 3`) are
independent under `serviceProb μ γ`. -/
theorem indepSet_zwTwoBusyEvent (μ γ : ℝ) {i : ℕ} (hi : 3 ≤ i) :
    IndepSet (zwTwoBusyEvent (i - 1)) (zwTwoBusyEvent i) (serviceProb μ γ) := by
  rw [indepSet_iff_measure_inter_eq_mul (measurableSet_zwTwoBusyEvent (i - 1))
    (measurableSet_zwTwoBusyEvent i) (serviceProb μ γ)]
  let S : Set (ℕ × ℕ) := {p | p.1 < p.2}
  have h1 : zwTwoBusyEvent (i - 1) = twoCyclesMap i ⁻¹' (S ×ˢ Set.univ) := by
    ext ω; simp [twoCyclesMap, S, show i - 1 - 1 = i - 2 by omega]
  have h2 : zwTwoBusyEvent i = twoCyclesMap i ⁻¹' (Set.univ ×ˢ (S ×ˢ Set.univ)) := by
    ext ω; simp [twoCyclesMap, S]
  have h12 : zwTwoBusyEvent (i - 1) ∩ zwTwoBusyEvent i =
      twoCyclesMap i ⁻¹' (S ×ˢ (S ×ˢ Set.univ)) := by
    ext ω; simp [twoCyclesMap, S, show i - 1 - 1 = i - 2 by omega]
  rw [h12, h1, h2,
    ← Measure.map_apply (measurable_twoCyclesMap i) MeasurableSet.of_discrete,
    ← Measure.map_apply (measurable_twoCyclesMap i) MeasurableSet.of_discrete,
    ← Measure.map_apply (measurable_twoCyclesMap i) MeasurableSet.of_discrete,
    map_twoCycles_updServ_serviceProb μ γ hi]
  simp only [Measure.prod_prod, measure_univ, mul_one, one_mul]

/-- Real-probability factorization `P(B_{i-1} ∩ B_i) = P(B_{i-1}) * P(B_i)` for `i ≥ 3`. -/
theorem measureReal_zwTwoBusyEvent_inter (μ γ : ℝ) {i : ℕ} (hi : 3 ≤ i) :
    (serviceProb μ γ).real (zwTwoBusyEvent (i - 1) ∩ zwTwoBusyEvent i) =
      (serviceProb μ γ).real (zwTwoBusyEvent (i - 1)) *
        (serviceProb μ γ).real (zwTwoBusyEvent i) := by
  have hind := (indepSet_zwTwoBusyEvent μ γ hi).measure_inter_eq_mul
  simp [Measure.real, hind, ENNReal.toReal_mul]

/-! ### Section 3: Busy Probability, Conditional Request Mean & Memoryless Residual Law -/

/-- Probability `P_B = γ * (1 - μ) / (μ + γ * (1 - μ))` that a status update arrives at a busy
sampler server under `\ZWtwo`. -/
noncomputable def zwTwoBusyProb (μ γ : ℝ) : ℝ :=
  γ * (1 - μ) / (μ + γ * (1 - μ))

theorem zwTwoBusyProb_def (μ γ : ℝ) :
    zwTwoBusyProb μ γ = γ * (1 - μ) / (μ + γ * (1 - μ)) := by rfl

theorem zwTwoBusyProb_nonneg {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) :
    0 ≤ zwTwoBusyProb μ γ := by
  rw [zwTwoBusyProb_def]
  have h1 : 0 < μ := hμ.pos
  have h2 : 0 ≤ 1 - μ := hμ.sub_nonneg
  have h3 : 0 < γ := hγ.pos
  have hden : 0 < μ + γ * (1 - μ) := by nlinarith
  exact div_nonneg (mul_nonneg h3.le h2) hden.le

theorem zwTwoBusyProb_pos {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) (hμ1 : μ < 1) :
    0 < zwTwoBusyProb μ γ := by
  rw [zwTwoBusyProb_def]
  have h1 : 0 < μ := hμ.pos
  have h2 : 0 < 1 - μ := by linarith
  have h3 : 0 < γ := hγ.pos
  positivity

private lemma integral_gt_sub_geomServiceMeasure {μ : ℝ} (hμ : IsServiceRate μ)
    {h : ℕ → ℝ} (hh : Integrable h (geomServiceMeasure μ)) (x : ℕ) :
    ∫ y, (if x < y then h (y - x) else 0) ∂(geomServiceMeasure μ) =
      (1 - μ) ^ x * ∫ r, h r ∂(geomServiceMeasure μ) := by
  have hsum_norm : Summable (fun k : ℕ ↦ (1 - μ) ^ k * μ * ‖h (k + 1)‖) :=
    (integrable_geomServiceMeasure_iff hμ).mp hh
  let g : ℕ → ℝ := fun m ↦ ((1 - μ) ^ m * μ) * (if x < m + 1 then h (m + 1 - x) else 0)
  have hg_sum : Summable g := by
    let f : ℕ → ℝ := fun m ↦ (1 - μ) ^ m * μ * ‖h (m + 1 - x)‖
    have hf_shift : Summable (fun k : ℕ ↦ f (k + x)) := by
      refine (hsum_norm.mul_left ((1 - μ) ^ x)).congr fun k ↦ ?_
      dsimp only [f]
      rw [show k + x + 1 - x = k + 1 by omega, pow_add]
      ring
    have hf_sum : Summable f := (summable_nat_add_iff x).mp hf_shift
    refine Summable.of_norm_bounded hf_sum fun m ↦ ?_
    dsimp only [g, f]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg hμ.sub_nonneg m),
      Real.norm_of_nonneg hμ.pos.le]
    split_ifs
    · exact le_rfl
    · simp only [norm_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (pow_nonneg hμ.sub_nonneg m) hμ.pos.le) (norm_nonneg _)
  rw [integral_geomServiceMeasure hμ]
  change ∑' m : ℕ, g m = _
  rw [← hg_sum.sum_add_tsum_nat_add x]
  have hfin : ∑ m ∈ Finset.range x, g m = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hnot : ¬ x < m + 1 := by omega
    simp only [g, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]
  have htail : (fun k : ℕ ↦ g (k + x)) =
      fun k ↦ (1 - μ) ^ x * (((1 - μ) ^ k * μ) * h (k + 1)) := by
    ext k
    have hlt : x < k + x + 1 := by omega
    have hsub : k + x + 1 - x = k + 1 := by omega
    simp only [g, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), hsub, pow_add]
    ring
  rw [hfin, zero_add, htail, tsum_mul_left, ← integral_geomServiceMeasure hμ]

private lemma integrable_lt_prod_geomServiceMeasure {μ γ : ℝ}
    (hμ : IsServiceRate μ) (_hγ : IsServiceRate γ)
    {φ : ℕ → ℝ} {h : ℕ → ℝ}
    (hφ : Integrable φ (geomServiceMeasure γ)) (hh : Integrable h (geomServiceMeasure μ)) :
    Integrable (fun p : ℕ × ℕ ↦ if p.1 < p.2 then φ p.1 * h (p.2 - p.1) else 0)
      ((geomServiceMeasure γ).prod (geomServiceMeasure μ)) := by
  rw [integrable_prod_iff (Measurable.of_discrete.aestronglyMeasurable)]
  have hnorm_h : Integrable (fun r ↦ ‖h r‖) (geomServiceMeasure μ) := hh.norm
  refine ⟨Filter.Eventually.of_forall fun x ↦ ?_, ?_⟩
  · rw [integrable_geomServiceMeasure_iff hμ]
    have hsum_h := (integrable_geomServiceMeasure_iff hμ).mp hh
    rw [← summable_nat_add_iff x]
    refine (hsum_h.mul_left (‖φ x‖ * (1 - μ) ^ x)).congr fun k ↦ ?_
    have hlt : x < k + x + 1 := by omega
    have hsub : k + x + 1 - x = k + 1 := by omega
    simp only [hlt, ↓reduceIte, hsub, norm_mul, pow_add]
    ring
  · have hbound : ∀ x : ℕ,
        ‖∫ y, ‖if x < y then φ x * h (y - x) else 0‖ ∂(geomServiceMeasure μ)‖ ≤
          (∫ r, ‖h r‖ ∂(geomServiceMeasure μ)) * ‖φ x‖ := by
      intro x
      have hrew : (fun y : ℕ ↦ ‖if x < y then φ x * h (y - x) else 0‖) =
          fun y ↦ if x < y then ‖φ x‖ * ‖h (y - x)‖ else 0 := by
        ext y; split_ifs <;> simp [norm_mul]
      rw [hrew, integral_gt_sub_geomServiceMeasure hμ (hnorm_h.const_mul ‖φ x‖) x,
        integral_const_mul]
      have hpow_le : (1 - μ) ^ x ≤ 1 := pow_le_one₀ hμ.sub_nonneg hμ.sub_lt_one.le
      have hint_nonneg : 0 ≤ ∫ r, ‖h r‖ ∂(geomServiceMeasure μ) :=
        integral_nonneg fun r ↦ norm_nonneg _
      have hval_nonneg : 0 ≤ (1 - μ) ^ x * (‖φ x‖ * ∫ r, ‖h r‖ ∂(geomServiceMeasure μ)) :=
        mul_nonneg (pow_nonneg hμ.sub_nonneg x) (mul_nonneg (norm_nonneg _) hint_nonneg)
      rw [Real.norm_of_nonneg hval_nonneg]
      have h1 : (1 - μ) ^ x * (‖φ x‖ * ∫ r, ‖h r‖ ∂(geomServiceMeasure μ)) ≤
          1 * (‖φ x‖ * ∫ r, ‖h r‖ ∂(geomServiceMeasure μ)) :=
        mul_le_mul_of_nonneg_right hpow_le (mul_nonneg (norm_nonneg _) hint_nonneg)
      linarith
    exact (hφ.norm.const_mul (∫ r, ‖h r‖ ∂(geomServiceMeasure μ))).mono'
      Measurable.of_discrete.aestronglyMeasurable (Filter.Eventually.of_forall hbound)

private lemma integral_lt_prod_geomServiceMeasure {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    {φ : ℕ → ℝ} {h : ℕ → ℝ}
    (hφ : Integrable φ (geomServiceMeasure γ)) (hh : Integrable h (geomServiceMeasure μ)) :
    ∫ p : ℕ × ℕ, (if p.1 < p.2 then φ p.1 * h (p.2 - p.1) else 0)
        ∂((geomServiceMeasure γ).prod (geomServiceMeasure μ)) =
      (∫ x, φ x * (1 - μ) ^ x ∂(geomServiceMeasure γ)) *
        (∫ r, h r ∂(geomServiceMeasure μ)) := by
  rw [integral_prod _ (integrable_lt_prod_geomServiceMeasure hμ hγ hφ hh)]
  have hinner : (fun x : ℕ ↦
      ∫ y, (if x < y then φ x * h (y - x) else 0) ∂(geomServiceMeasure μ)) =
      fun x ↦ (φ x * (1 - μ) ^ x) * (∫ r, h r ∂(geomServiceMeasure μ)) := by
    ext x
    have hfun : (fun y : ℕ ↦ if x < y then φ x * h (y - x) else 0) =
        fun y ↦ (if x < y then (fun r ↦ φ x * h r) (y - x) else 0) := by rfl
    rw [hfun, integral_gt_sub_geomServiceMeasure hμ (hh.const_mul (φ x)) x, integral_const_mul]
    ring
  rw [hinner, integral_mul_const]

private lemma integral_pow_sub_geomServiceMeasure {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) :
    ∫ x, (1 - μ) ^ x ∂(geomServiceMeasure γ) = zwTwoBusyProb μ γ := by
  have hq0 : 0 ≤ (1 - γ) * (1 - μ) := mul_nonneg hγ.sub_nonneg hμ.sub_nonneg
  have hq1 : (1 - γ) * (1 - μ) < 1 := by
    nlinarith [hγ.sub_nonneg, hγ.sub_lt_one, hμ.sub_nonneg, hμ.sub_lt_one]
  rw [integral_geomServiceMeasure hγ]
  have hterm : (fun n : ℕ ↦ ((1 - γ) ^ n * γ) * (1 - μ) ^ (n + 1)) =
      fun n ↦ (γ * (1 - μ)) * ((1 - γ) * (1 - μ)) ^ n := by
    ext n; rw [pow_succ, mul_pow]; ring
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, zwTwoBusyProb_def]
  have hden : 1 - (1 - γ) * (1 - μ) = μ + γ * (1 - μ) := by ring
  rw [hden, div_eq_mul_inv]

private lemma integral_mul_pow_sub_geomServiceMeasure {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) :
    ∫ x, (x : ℝ) * (1 - μ) ^ x ∂(geomServiceMeasure γ) =
      zwTwoBusyProb μ γ / (μ + γ * (1 - μ)) := by
  let p' : ℝ := μ + γ * (1 - μ)
  have hp'_pos : 0 < p' := by
    have := hμ.pos; have := hγ.pos; have := hμ.sub_nonneg; dsimp [p']; nlinarith
  have hp'_le : p' ≤ 1 := by
    have : p' = 1 - (1 - γ) * (1 - μ) := by dsimp [p']; ring
    linarith [mul_nonneg hγ.sub_nonneg hμ.sub_nonneg]
  have hp' : IsServiceRate p' := isServiceRate_iff.mpr ⟨hp'_pos, hp'_le⟩
  have h1mp' : 1 - p' = (1 - γ) * (1 - μ) := by dsimp [p']; ring
  have hmean := integral_natCast_geomServiceMeasure hp'
  rw [integral_geomServiceMeasure hp'] at hmean
  have hmean' : p' * ∑' n : ℕ, (1 - p') ^ n * ((n + 1 : ℕ) : ℝ) = 1 / p' := by
    rw [← tsum_mul_left]
    refine (tsum_congr fun n ↦ ?_).trans hmean
    ring
  have htsum : ∑' n : ℕ, ((1 - γ) * (1 - μ)) ^ n * ((n + 1 : ℕ) : ℝ) = 1 / p' ^ 2 := by
    have hp'0 : p' ≠ 0 := hp'_pos.ne'
    rw [← h1mp']
    field_simp at hmean' ⊢
    linarith
  rw [integral_geomServiceMeasure hγ]
  have hterm : (fun n : ℕ ↦ ((1 - γ) ^ n * γ) * (((n + 1 : ℕ) : ℝ) * (1 - μ) ^ (n + 1))) =
      fun n ↦ (γ * (1 - μ)) * (((1 - γ) * (1 - μ)) ^ n * ((n + 1 : ℕ) : ℝ)) := by
    ext n; rw [pow_succ, mul_pow]; ring
  rw [hterm, tsum_mul_left, htsum, zwTwoBusyProb_def]
  dsimp [p']
  have hp'0 : μ + γ * (1 - μ) ≠ 0 := hp'_pos.ne'
  field_simp

/-- Busy-server arrival probability `P(B_i) = zwTwoBusyProb μ γ = γ * (1 - μ) / (μ + γ * (1 - μ))`
for every packet index `i`. -/
theorem measureReal_zwTwoBusyEvent {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    (i : ℕ) :
    (serviceProb μ γ).real (zwTwoBusyEvent i) = zwTwoBusyProb μ γ := by
  have hconst : (serviceProb μ γ).real (zwTwoBusyEvent i) =
      ∫ ω in zwTwoBusyEvent i, (1 : ℝ) ∂(serviceProb μ γ) := by
    simp
  rw [hconst, ← integral_indicator (measurableSet_zwTwoBusyEvent i)]
  have hind : (zwTwoBusyEvent i).indicator (fun _ : ServiceOmega ↦ (1 : ℝ)) =
      fun ω ↦ (fun p : ℕ × ℕ ↦ if p.1 < p.2 then (1 : ℝ) * (1 : ℝ) else 0)
        (reqServ i ω, updServ (i - 1) ω) := by
    ext ω
    by_cases h : reqServ i ω < updServ (i - 1) ω <;> simp [h]
  rw [hind, integral_reqServ_updServ_serviceProb μ γ i (i - 1),
    integral_lt_prod_geomServiceMeasure hμ hγ (integrable_const 1) (integrable_const 1)]
  simp [integral_pow_sub_geomServiceMeasure hμ hγ]

/-- Restricted expectation `∫_{B_i} X_i = P_B / (μ + γ * (1 - μ))`, valid for all
`(μ, γ) ∈ (0, 1]^2`. -/
theorem setIntegral_reqServ_zwTwoBusyEvent {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) (i : ℕ) :
    ∫ ω in zwTwoBusyEvent i, (reqServ i ω : ℝ) ∂(serviceProb μ γ) =
      zwTwoBusyProb μ γ / (μ + γ * (1 - μ)) := by
  rw [← integral_indicator (measurableSet_zwTwoBusyEvent i)]
  have hind : (zwTwoBusyEvent i).indicator (fun ω : ServiceOmega ↦ (reqServ i ω : ℝ)) =
      fun ω ↦ (fun p : ℕ × ℕ ↦ if p.1 < p.2 then (p.1 : ℝ) * (1 : ℝ) else 0)
        (reqServ i ω, updServ (i - 1) ω) := by
    ext ω
    by_cases h : reqServ i ω < updServ (i - 1) ω <;> simp [h]
  rw [hind, integral_reqServ_updServ_serviceProb μ γ i (i - 1),
    integral_lt_prod_geomServiceMeasure hμ hγ (integrable_natCast_geomServiceMeasure hγ)
      (integrable_const 1)]
  simp [integral_mul_pow_sub_geomServiceMeasure hμ hγ]

/-- Conditional expectation `E[X_i | B_i] = 1 / (μ + γ * (1 - μ))` for `μ < 1`. -/
theorem condExp_reqServ_zwTwoBusyEvent {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) (hμ1 : μ < 1) (i : ℕ) :
    (∫ ω in zwTwoBusyEvent i, (reqServ i ω : ℝ) ∂(serviceProb μ γ)) /
        (serviceProb μ γ).real (zwTwoBusyEvent i) =
      1 / (μ + γ * (1 - μ)) := by
  have hpB : zwTwoBusyProb μ γ ≠ 0 := (zwTwoBusyProb_pos hμ hγ hμ1).ne'
  rw [setIntegral_reqServ_zwTwoBusyEvent hμ hγ i, measureReal_zwTwoBusyEvent hμ hγ i]
  field_simp

/-- Equivalent conditional expectation form `E[X_i | B_i] = P_B / (γ * (1 - μ))` for `μ < 1`. -/
theorem condExp_reqServ_zwTwoBusyEvent_eq_div {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) (hμ1 : μ < 1) (i : ℕ) :
    (∫ ω in zwTwoBusyEvent i, (reqServ i ω : ℝ) ∂(serviceProb μ γ)) /
        (serviceProb μ γ).real (zwTwoBusyEvent i) =
      zwTwoBusyProb μ γ / (γ * (1 - μ)) := by
  have h1m : 1 - μ ≠ 0 := by linarith
  have hγ0 : γ ≠ 0 := hγ.ne_zero
  rw [condExp_reqServ_zwTwoBusyEvent hμ hγ hμ1 i, zwTwoBusyProb_def]
  field_simp

/-- Memoryless residual first moment `∫_{B_j} R_{j-1} = P_B / μ` for `j ≥ 1`. -/
theorem setIntegral_zwTwoResidual_zwTwoBusyEvent {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) {j : ℕ} (hj : 1 ≤ j) :
    ∫ ω in zwTwoBusyEvent j, (zwTwoResidual (j - 1) ω : ℝ) ∂(serviceProb μ γ) =
      zwTwoBusyProb μ γ / μ := by
  have hj1 : j - 1 + 1 = j := by omega
  rw [← integral_indicator (measurableSet_zwTwoBusyEvent j)]
  have hind : (zwTwoBusyEvent j).indicator
        (fun ω : ServiceOmega ↦ (zwTwoResidual (j - 1) ω : ℝ)) =
      fun ω ↦ (fun p : ℕ × ℕ ↦ if p.1 < p.2 then (1 : ℝ) * ((p.2 - p.1 : ℕ) : ℝ) else 0)
        (reqServ j ω, updServ (j - 1) ω) := by
    ext ω
    by_cases h : reqServ j ω < updServ (j - 1) ω <;>
      simp [h, zwTwoResidual_def, hj1]
  rw [hind, integral_reqServ_updServ_serviceProb μ γ j (j - 1),
    integral_lt_prod_geomServiceMeasure hμ hγ (integrable_const 1)
      (integrable_natCast_geomServiceMeasure hμ)]
  simp [integral_pow_sub_geomServiceMeasure hμ hγ, integral_natCast_geomServiceMeasure hμ,
    div_eq_mul_inv]

/-- Memoryless residual second moment `∫_{B_j} R_{j-1}^2 = P_B * (2 - μ) / μ^2` for `j ≥ 1`. -/
theorem setIntegral_sq_zwTwoResidual_zwTwoBusyEvent {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) {j : ℕ} (hj : 1 ≤ j) :
    ∫ ω in zwTwoBusyEvent j, (zwTwoResidual (j - 1) ω : ℝ) ^ 2 ∂(serviceProb μ γ) =
      zwTwoBusyProb μ γ * (2 - μ) / μ ^ 2 := by
  have hj1 : j - 1 + 1 = j := by omega
  rw [← integral_indicator (measurableSet_zwTwoBusyEvent j)]
  have hind : (zwTwoBusyEvent j).indicator
        (fun ω : ServiceOmega ↦ (zwTwoResidual (j - 1) ω : ℝ) ^ 2) =
      fun ω ↦ (fun p : ℕ × ℕ ↦ if p.1 < p.2 then (1 : ℝ) * ((p.2 - p.1 : ℕ) : ℝ) ^ 2 else 0)
        (reqServ j ω, updServ (j - 1) ω) := by
    ext ω
    by_cases h : reqServ j ω < updServ (j - 1) ω <;>
      simp [h, zwTwoResidual_def, hj1]
  rw [hind, integral_reqServ_updServ_serviceProb μ γ j (j - 1),
    integral_lt_prod_geomServiceMeasure hμ hγ (integrable_const 1)
      (integrable_sq_geomServiceMeasure hμ)]
  simp only [one_mul, integral_pow_sub_geomServiceMeasure hμ hγ,
    integral_sq_geomServiceMeasure hμ]
  ring

private lemma setIntegral_reqServ_mul_zwTwoResidual_zwTwoBusyEvent {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) {j : ℕ} (hj : 1 ≤ j) :
    ∫ ω in zwTwoBusyEvent j,
        (reqServ j ω : ℝ) * (zwTwoResidual (j - 1) ω : ℝ) ∂(serviceProb μ γ) =
      (∫ ω in zwTwoBusyEvent j, (reqServ j ω : ℝ) ∂(serviceProb μ γ)) / μ := by
  have hj1 : j - 1 + 1 = j := by omega
  rw [← integral_indicator (measurableSet_zwTwoBusyEvent j)]
  have hind : (zwTwoBusyEvent j).indicator
        (fun ω : ServiceOmega ↦ (reqServ j ω : ℝ) * (zwTwoResidual (j - 1) ω : ℝ)) =
      fun ω ↦ (fun p : ℕ × ℕ ↦ if p.1 < p.2 then (p.1 : ℝ) * ((p.2 - p.1 : ℕ) : ℝ) else 0)
        (reqServ j ω, updServ (j - 1) ω) := by
    ext ω
    by_cases h : reqServ j ω < updServ (j - 1) ω <;>
      simp [h, zwTwoResidual_def, hj1]
  rw [hind, integral_reqServ_updServ_serviceProb μ γ j (j - 1),
    integral_lt_prod_geomServiceMeasure hμ hγ (integrable_natCast_geomServiceMeasure hγ)
      (integrable_natCast_geomServiceMeasure hμ),
    integral_mul_pow_sub_geomServiceMeasure hμ hγ,
    integral_natCast_geomServiceMeasure hμ,
    setIntegral_reqServ_zwTwoBusyEvent hμ hγ j]
  ring

/-! ### Section 4: Moments `E[I_i]`, `E[I_i^2]`, `E[I_i * T_i]` and Closed-Form `\ZWtwo` AoI -/

private lemma integrable_ind_zwTwoResidual {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) {j : ℕ} (hj : 1 ≤ j) :
    Integrable ((zwTwoBusyEvent j).indicator
      (fun ω ↦ (zwTwoResidual (j - 1) ω : ℝ))) (serviceProb μ γ) := by
  have hj1 : j - 1 + 1 = j := by omega
  have hprod := integrable_lt_prod_geomServiceMeasure hμ hγ (integrable_const (1 : ℝ))
    (integrable_natCast_geomServiceMeasure hμ)
  rw [← map_reqServ_updServ_serviceProb μ γ j (j - 1)] at hprod
  have hm := (measurable_reqServ j).prodMk (measurable_updServ (j - 1))
  have hint := (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
    hm.aemeasurable).mp hprod
  refine hint.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases h : reqServ j ω < updServ (j - 1) ω <;>
    simp [h, zwTwoResidual_def, hj1]

private lemma integrable_ind_sq_zwTwoResidual {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) {j : ℕ} (hj : 1 ≤ j) :
    Integrable ((zwTwoBusyEvent j).indicator
      (fun ω ↦ (zwTwoResidual (j - 1) ω : ℝ) ^ 2)) (serviceProb μ γ) := by
  have hj1 : j - 1 + 1 = j := by omega
  have hprod := integrable_lt_prod_geomServiceMeasure hμ hγ (integrable_const (1 : ℝ))
    (integrable_sq_geomServiceMeasure hμ)
  rw [← map_reqServ_updServ_serviceProb μ γ j (j - 1)] at hprod
  have hm := (measurable_reqServ j).prodMk (measurable_updServ (j - 1))
  have hint := (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
    hm.aemeasurable).mp hprod
  refine hint.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases h : reqServ j ω < updServ (j - 1) ω <;>
    simp [h, zwTwoResidual_def, hj1]

private lemma integral_twoCycles_updServ {μ γ : ℝ} {i : ℕ} (hi : 3 ≤ i)
    (f₁ f₂ : ℕ × ℕ → ℝ) (f₃ : ℕ → ℝ) :
    ∫ ω, f₁ (reqServ (i - 1) ω, updServ (i - 2) ω) *
        (f₂ (reqServ i ω, updServ (i - 1) ω) * f₃ (updServ i ω)) ∂(serviceProb μ γ) =
      (∫ p, f₁ p ∂((geomServiceMeasure γ).prod (geomServiceMeasure μ))) *
        ((∫ p, f₂ p ∂((geomServiceMeasure γ).prod (geomServiceMeasure μ))) *
          (∫ y, f₃ y ∂(geomServiceMeasure μ))) := by
  let g : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) → ℝ := fun z ↦ f₁ z.1 * (f₂ z.2.1 * f₃ z.2.2)
  have hfun : (fun ω : ServiceOmega ↦ f₁ (reqServ (i - 1) ω, updServ (i - 2) ω) *
        (f₂ (reqServ i ω, updServ (i - 1) ω) * f₃ (updServ i ω))) =
      fun ω ↦ g (twoCyclesMap i ω) := by rfl
  have hint_eq : ∫ ω, g (twoCyclesMap i ω) ∂(serviceProb μ γ) =
      ∫ z, g z ∂((serviceProb μ γ).map (twoCyclesMap i)) :=
    (integral_map (measurable_twoCyclesMap i).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable).symm
  calc ∫ ω, f₁ (reqServ (i - 1) ω, updServ (i - 2) ω) *
          (f₂ (reqServ i ω, updServ (i - 1) ω) * f₃ (updServ i ω)) ∂(serviceProb μ γ)
      = ∫ ω, g (twoCyclesMap i ω) ∂(serviceProb μ γ) := by rw [hfun]
    _ = ∫ z, g z ∂((serviceProb μ γ).map (twoCyclesMap i)) := hint_eq
    _ = ∫ z, g z ∂(((geomServiceMeasure γ).prod (geomServiceMeasure μ)).prod
          (((geomServiceMeasure γ).prod (geomServiceMeasure μ)).prod (geomServiceMeasure μ))) := by
        rw [map_twoCycles_updServ_serviceProb μ γ hi]
    _ = (∫ p, f₁ p ∂((geomServiceMeasure γ).prod (geomServiceMeasure μ))) *
          ((∫ p, f₂ p ∂((geomServiceMeasure γ).prod (geomServiceMeasure μ))) *
            (∫ y, f₃ y ∂(geomServiceMeasure μ))) := by
        dsimp only [g]
        rw [integral_prod_mul f₁ (fun q : (ℕ × ℕ) × ℕ ↦ f₂ q.1 * f₃ q.2),
          integral_prod_mul f₂ f₃]

private lemma integrable_twoCycles_updServ {μ γ : ℝ} {i : ℕ} (hi : 3 ≤ i)
    {f₁ f₂ : ℕ × ℕ → ℝ} {f₃ : ℕ → ℝ}
    (hf₁ : Integrable f₁ ((geomServiceMeasure γ).prod (geomServiceMeasure μ)))
    (hf₂ : Integrable f₂ ((geomServiceMeasure γ).prod (geomServiceMeasure μ)))
    (hf₃ : Integrable f₃ (geomServiceMeasure μ)) :
    Integrable (fun ω : ServiceOmega ↦ f₁ (reqServ (i - 1) ω, updServ (i - 2) ω) *
      (f₂ (reqServ i ω, updServ (i - 1) ω) * f₃ (updServ i ω))) (serviceProb μ γ) := by
  have hprod := hf₁.mul_prod (hf₂.mul_prod hf₃)
  rw [← map_twoCycles_updServ_serviceProb μ γ hi] at hprod
  exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
    (measurable_twoCyclesMap i).aemeasurable).mp hprod

/-- Integrability of `interArrival (tSampZW2 ω) i` under `serviceProb μ γ` for `i ≥ 3`. -/
theorem integrable_interArrival_zwTwo {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    {i : ℕ} (hi : 3 ≤ i) :
    Integrable (fun ω ↦ (interArrival (tSampZW2 ω) i : ℝ)) (serviceProb μ γ) := by
  have hX := integrable_reqServ_serviceProb hγ μ i
  have hR : Integrable ((zwTwoBusyEvent (i - 1)).indicator
      (fun ω ↦ (zwTwoResidual (i - 2) ω : ℝ))) (serviceProb μ γ) := by
    have : i - 1 - 1 = i - 2 := by omega
    simpa [this] using integrable_ind_zwTwoResidual hμ hγ (j := i - 1) (by omega)
  have hsum : Integrable (fun ω ↦ (reqServ i ω : ℝ) +
      (zwTwoBusyEvent (i - 1)).indicator (fun ω' ↦ (zwTwoResidual (i - 2) ω' : ℝ)) ω)
      (serviceProb μ γ) := hX.add hR
  exact hsum.congr (Filter.Eventually.of_forall fun ω ↦ (interArrival_zwTwo_cast_eq ω hi).symm)

/-- Mean interarrival time `E[I_i] = 1 / γ + P_B / μ` under `\ZWtwo` for `i ≥ 3`. -/
theorem integral_interArrival_zwTwo {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    {i : ℕ} (hi : 3 ≤ i) :
    ∫ ω, (interArrival (tSampZW2 ω) i : ℝ) ∂(serviceProb μ γ) =
      1 / γ + zwTwoBusyProb μ γ / μ := by
  have hX := integrable_reqServ_serviceProb hγ μ i
  have hR : Integrable ((zwTwoBusyEvent (i - 1)).indicator
      (fun ω ↦ (zwTwoResidual (i - 2) ω : ℝ))) (serviceProb μ γ) := by
    have : i - 1 - 1 = i - 2 := by omega
    simpa [this] using integrable_ind_zwTwoResidual hμ hγ (j := i - 1) (by omega)
  have hfun : (fun ω : ServiceOmega ↦ (interArrival (tSampZW2 ω) i : ℝ)) =
      fun ω ↦ (reqServ i ω : ℝ) +
        (zwTwoBusyEvent (i - 1)).indicator (fun ω' ↦ (zwTwoResidual (i - 2) ω' : ℝ)) ω := by
    ext ω; exact interArrival_zwTwo_cast_eq ω hi
  have hsub : i - 1 - 1 = i - 2 := by omega
  rw [hfun, integral_add hX hR, integral_natCast_reqServ_serviceProb hγ μ i,
    integral_indicator (measurableSet_zwTwoBusyEvent (i - 1)), ← hsub,
    setIntegral_zwTwoResidual_zwTwoBusyEvent hμ hγ (j := i - 1) (by omega)]

/-- Integrability of `(interArrival (tSampZW2 ω) i : ℝ)^2` under `serviceProb μ γ` for `i ≥ 3`. -/
theorem integrable_sq_interArrival_zwTwo {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    {i : ℕ} (hi : 3 ≤ i) :
    Integrable (fun ω ↦ (interArrival (tSampZW2 ω) i : ℝ) ^ 2) (serviceProb μ γ) := by
  have hsub : i - 1 - 1 = i - 2 := by omega
  have hsub1 : i - 2 + 1 = i - 1 := by omega
  have hX2 := integrable_sq_reqServ_serviceProb hγ μ i
  have hR2 : Integrable ((zwTwoBusyEvent (i - 1)).indicator
      (fun ω ↦ (zwTwoResidual (i - 2) ω : ℝ) ^ 2)) (serviceProb μ γ) := by
    simpa [hsub] using integrable_ind_sq_zwTwoResidual hμ hγ (j := i - 1) (by omega)
  have hf1 : Integrable (fun p : ℕ × ℕ ↦ if p.1 < p.2 then ((p.2 - p.1 : ℕ) : ℝ) else 0)
      ((geomServiceMeasure γ).prod (geomServiceMeasure μ)) := by
    simpa [one_mul] using integrable_lt_prod_geomServiceMeasure hμ hγ
      (integrable_const (1 : ℝ)) (integrable_natCast_geomServiceMeasure hμ)
  have hf2 : Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ))
      ((geomServiceMeasure γ).prod (geomServiceMeasure μ)) := by
    simpa [mul_one] using (integrable_natCast_geomServiceMeasure hγ).mul_prod
      (integrable_const (1 : ℝ))
  have hcross : Integrable (fun ω : ServiceOmega ↦
      ((zwTwoBusyEvent (i - 1)).indicator (fun ω' ↦ (zwTwoResidual (i - 2) ω' : ℝ)) ω) *
        (reqServ i ω : ℝ)) (serviceProb μ γ) := by
    refine (integrable_twoCycles_updServ hi hf1 hf2 (integrable_const (1 : ℝ))).congr
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases h : reqServ (i - 1) ω < updServ (i - 2) ω
    · have hm : ω ∈ zwTwoBusyEvent (i - 1) := by rwa [mem_zwTwoBusyEvent, hsub]
      simp [h, Set.indicator_of_mem hm, zwTwoResidual_def, hsub1]
    · have hm : ω ∉ zwTwoBusyEvent (i - 1) := by rwa [mem_zwTwoBusyEvent, hsub]
      simp [h, Set.indicator_of_notMem hm]
  have hsum : Integrable (fun ω : ServiceOmega ↦
      ((reqServ i ω : ℝ) ^ 2 +
        (zwTwoBusyEvent (i - 1)).indicator (fun ω' ↦ (zwTwoResidual (i - 2) ω' : ℝ) ^ 2) ω) +
      2 * (((zwTwoBusyEvent (i - 1)).indicator (fun ω' ↦ (zwTwoResidual (i - 2) ω' : ℝ)) ω) *
        (reqServ i ω : ℝ))) (serviceProb μ γ) :=
    (hX2.add hR2).add (hcross.const_mul 2)
  refine hsum.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [interArrival_zwTwo_cast_eq ω hi]
  by_cases h : ω ∈ zwTwoBusyEvent (i - 1)
  · simp [Set.indicator_of_mem h]; ring
  · simp [Set.indicator_of_notMem h]

/-- Second moment `E[I_i^2] = (2 / γ - 1) * (1 / γ + P_B / μ) + 2 * P_B / μ^2` under `\ZWtwo`
for `i ≥ 3`. -/
theorem integral_sq_interArrival_zwTwo {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    {i : ℕ} (hi : 3 ≤ i) :
    ∫ ω, (interArrival (tSampZW2 ω) i : ℝ) ^ 2 ∂(serviceProb μ γ) =
      (2 / γ - 1) * (1 / γ + zwTwoBusyProb μ γ / μ) + 2 * zwTwoBusyProb μ γ / μ ^ 2 := by
  have hsub : i - 1 - 1 = i - 2 := by omega
  have hsub1 : i - 2 + 1 = i - 1 := by omega
  have hX2 := integrable_sq_reqServ_serviceProb hγ μ i
  have hR2 : Integrable ((zwTwoBusyEvent (i - 1)).indicator
      (fun ω ↦ (zwTwoResidual (i - 2) ω : ℝ) ^ 2)) (serviceProb μ γ) := by
    simpa [hsub] using integrable_ind_sq_zwTwoResidual hμ hγ (j := i - 1) (by omega)
  have hf1 : Integrable (fun p : ℕ × ℕ ↦ if p.1 < p.2 then ((p.2 - p.1 : ℕ) : ℝ) else 0)
      ((geomServiceMeasure γ).prod (geomServiceMeasure μ)) := by
    simpa [one_mul] using integrable_lt_prod_geomServiceMeasure hμ hγ
      (integrable_const (1 : ℝ)) (integrable_natCast_geomServiceMeasure hμ)
  have hf2 : Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ))
      ((geomServiceMeasure γ).prod (geomServiceMeasure μ)) := by
    simpa [mul_one] using (integrable_natCast_geomServiceMeasure hγ).mul_prod
      (integrable_const (1 : ℝ))
  have hcross_int : Integrable (fun ω : ServiceOmega ↦
      ((zwTwoBusyEvent (i - 1)).indicator (fun ω' ↦ (zwTwoResidual (i - 2) ω' : ℝ)) ω) *
        (reqServ i ω : ℝ)) (serviceProb μ γ) := by
    refine (integrable_twoCycles_updServ hi hf1 hf2 (integrable_const (1 : ℝ))).congr
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases h : reqServ (i - 1) ω < updServ (i - 2) ω
    · have hm : ω ∈ zwTwoBusyEvent (i - 1) := by rwa [mem_zwTwoBusyEvent, hsub]
      simp [h, Set.indicator_of_mem hm, zwTwoResidual_def, hsub1]
    · have hm : ω ∉ zwTwoBusyEvent (i - 1) := by rwa [mem_zwTwoBusyEvent, hsub]
      simp [h, Set.indicator_of_notMem hm]
  have hXR2 : Integrable (fun ω : ServiceOmega ↦ (reqServ i ω : ℝ) ^ 2 +
      (zwTwoBusyEvent (i - 1)).indicator (fun ω' ↦ (zwTwoResidual (i - 2) ω' : ℝ) ^ 2) ω)
      (serviceProb μ γ) := hX2.add hR2
  have h2cross : Integrable (fun ω : ServiceOmega ↦
      2 * (((zwTwoBusyEvent (i - 1)).indicator (fun ω' ↦ (zwTwoResidual (i - 2) ω' : ℝ)) ω) *
        (reqServ i ω : ℝ))) (serviceProb μ γ) := hcross_int.const_mul 2
  have hfun : (fun ω : ServiceOmega ↦ (interArrival (tSampZW2 ω) i : ℝ) ^ 2) =
      fun ω ↦ ((reqServ i ω : ℝ) ^ 2 +
        (zwTwoBusyEvent (i - 1)).indicator (fun ω' ↦ (zwTwoResidual (i - 2) ω' : ℝ) ^ 2) ω) +
      2 * (((zwTwoBusyEvent (i - 1)).indicator (fun ω' ↦ (zwTwoResidual (i - 2) ω' : ℝ)) ω) *
        (reqServ i ω : ℝ)) := by
    ext ω
    rw [interArrival_zwTwo_cast_eq ω hi]
    by_cases h : ω ∈ zwTwoBusyEvent (i - 1)
    · simp [Set.indicator_of_mem h]; ring
    · simp [Set.indicator_of_notMem h]
  have hcross_val : ∫ ω,
      ((zwTwoBusyEvent (i - 1)).indicator (fun ω' ↦ (zwTwoResidual (i - 2) ω' : ℝ)) ω) *
        (reqServ i ω : ℝ) ∂(serviceProb μ γ) = (zwTwoBusyProb μ γ / μ) * (1 / γ) := by
    let g1 : ℕ × ℕ → ℝ := fun p ↦ if p.1 < p.2 then ((p.2 - p.1 : ℕ) : ℝ) else 0
    let g2 : ℕ × ℕ → ℝ := fun p ↦ (p.1 : ℝ)
    let g3 : ℕ → ℝ := fun _ ↦ (1 : ℝ)
    have hrew : (fun ω : ServiceOmega ↦
        ((zwTwoBusyEvent (i - 1)).indicator (fun ω' ↦ (zwTwoResidual (i - 2) ω' : ℝ)) ω) *
          (reqServ i ω : ℝ)) =
        fun ω ↦ g1 (reqServ (i - 1) ω, updServ (i - 2) ω) *
          (g2 (reqServ i ω, updServ (i - 1) ω) * g3 (updServ i ω)) := by
      ext ω
      by_cases h : reqServ (i - 1) ω < updServ (i - 2) ω
      · have hm : ω ∈ zwTwoBusyEvent (i - 1) := by rwa [mem_zwTwoBusyEvent, hsub]
        simp [g1, g2, g3, h, Set.indicator_of_mem hm, zwTwoResidual_def, hsub1]
      · have hm : ω ∉ zwTwoBusyEvent (i - 1) := by rwa [mem_zwTwoBusyEvent, hsub]
        simp [g1, g2, g3, h, Set.indicator_of_notMem hm]
    rw [hrew, integral_twoCycles_updServ hi g1 g2 g3]
    have hg1 : ∫ p : ℕ × ℕ, g1 p ∂((geomServiceMeasure γ).prod (geomServiceMeasure μ)) =
        zwTwoBusyProb μ γ / μ := by
      rw [← integral_reqServ_updServ_serviceProb μ γ (i - 1) (i - 2) g1]
      have hindR : (fun ω : ServiceOmega ↦ g1 (reqServ (i - 1) ω, updServ (i - 2) ω)) =
          (zwTwoBusyEvent (i - 1)).indicator (fun ω ↦ (zwTwoResidual (i - 1 - 1) ω : ℝ)) := by
        ext ω
        by_cases h : reqServ (i - 1) ω < updServ (i - 2) ω
        · have hm : ω ∈ zwTwoBusyEvent (i - 1) := by rwa [mem_zwTwoBusyEvent, hsub]
          simp [g1, h, zwTwoResidual_def, hsub, hsub1]
        · have hm : ω ∉ zwTwoBusyEvent (i - 1) := by rwa [mem_zwTwoBusyEvent, hsub]
          simp [g1, h, Set.indicator_of_notMem hm]
      rw [hindR, integral_indicator (measurableSet_zwTwoBusyEvent (i - 1)),
        setIntegral_zwTwoResidual_zwTwoBusyEvent hμ hγ (j := i - 1) (by omega)]
    have hg2 : ∫ p : ℕ × ℕ, g2 p ∂((geomServiceMeasure γ).prod (geomServiceMeasure μ)) =
        1 / γ := by
      rw [← integral_reqServ_updServ_serviceProb μ γ i (i - 1) g2]
      exact integral_natCast_reqServ_serviceProb hγ μ i
    have hg3 : ∫ y : ℕ, g3 y ∂(geomServiceMeasure μ) = 1 := by simp [g3]
    rw [hg1, hg2, hg3, mul_one]
  rw [hfun, integral_add hXR2 h2cross, integral_add hX2 hR2, integral_const_mul,
    integral_sq_reqServ_serviceProb hγ μ i,
    integral_indicator (measurableSet_zwTwoBusyEvent (i - 1))]
  have hR2_val : ∫ ω in zwTwoBusyEvent (i - 1), (zwTwoResidual (i - 2) ω : ℝ) ^ 2
      ∂(serviceProb μ γ) = zwTwoBusyProb μ γ * (2 - μ) / μ ^ 2 := by
    have := setIntegral_sq_zwTwoResidual_zwTwoBusyEvent hμ hγ (j := i - 1) (by omega)
    simpa [hsub] using this
  rw [hR2_val, hcross_val]
  have hμ0 : μ ≠ 0 := hμ.ne_zero
  have hγ0 : γ ≠ 0 := hγ.ne_zero
  field_simp
  ring

/-- Integrability of `I_i * T_i` under `serviceProb μ γ` for `\ZWtwo` and `i ≥ 3`. -/
theorem integrable_interArrival_mul_sysTime_zwTwo {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) {i : ℕ} (hi : 3 ≤ i) :
    Integrable (fun ω ↦ (interArrival (tSampZW2 ω) i : ℝ) *
      (sysTime (tSampZW2 ω) (tSinkZW2 ω) i : ℝ)) (serviceProb μ γ) := by
  have hsub : i - 1 - 1 = i - 2 := by omega
  have hsub1 : i - 2 + 1 = i - 1 := by omega
  have hsub2 : i - 1 + 1 = i := by omega
  have hfR : Integrable (fun p : ℕ × ℕ ↦ if p.1 < p.2 then ((p.2 - p.1 : ℕ) : ℝ) else 0)
      ((geomServiceMeasure γ).prod (geomServiceMeasure μ)) := by
    simpa [one_mul] using integrable_lt_prod_geomServiceMeasure hμ hγ
      (integrable_const (1 : ℝ)) (integrable_natCast_geomServiceMeasure hμ)
  have hfXR : Integrable (fun p : ℕ × ℕ ↦
      if p.1 < p.2 then (p.1 : ℝ) * ((p.2 - p.1 : ℕ) : ℝ) else 0)
      ((geomServiceMeasure γ).prod (geomServiceMeasure μ)) :=
    integrable_lt_prod_geomServiceMeasure hμ hγ
      (integrable_natCast_geomServiceMeasure hγ) (integrable_natCast_geomServiceMeasure hμ)
  have t1 := integrable_mul_reqServ_updServ_serviceProb hμ hγ i i
  have t2 : Integrable (fun ω : ServiceOmega ↦
      (reqServ i ω : ℝ) *
        (zwTwoBusyEvent i).indicator (fun ω' ↦ (zwTwoResidual (i - 1) ω' : ℝ)) ω)
      (serviceProb μ γ) := by
    refine (integrable_twoCycles_updServ hi (integrable_const (1 : ℝ)) hfXR
      (integrable_const (1 : ℝ))).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases h : reqServ i ω < updServ (i - 1) ω <;>
      simp [h, zwTwoResidual_def, hsub2]
  have t3 : Integrable (fun ω : ServiceOmega ↦
      ((zwTwoBusyEvent (i - 1)).indicator (fun ω' ↦ (zwTwoResidual (i - 2) ω' : ℝ)) ω) *
        (updServ i ω : ℝ)) (serviceProb μ γ) := by
    refine (integrable_twoCycles_updServ hi hfR (integrable_const (1 : ℝ))
      (integrable_natCast_geomServiceMeasure hμ)).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases h : reqServ (i - 1) ω < updServ (i - 2) ω
    · have hm : ω ∈ zwTwoBusyEvent (i - 1) := by rwa [mem_zwTwoBusyEvent, hsub]
      simp [h, Set.indicator_of_mem hm, zwTwoResidual_def, hsub1]
    · have hm : ω ∉ zwTwoBusyEvent (i - 1) := by rwa [mem_zwTwoBusyEvent, hsub]
      simp [h, Set.indicator_of_notMem hm]
  have t4 : Integrable (fun ω : ServiceOmega ↦
      ((zwTwoBusyEvent (i - 1)).indicator (fun ω' ↦ (zwTwoResidual (i - 2) ω' : ℝ)) ω) *
        ((zwTwoBusyEvent i).indicator (fun ω' ↦ (zwTwoResidual (i - 1) ω' : ℝ)) ω))
      (serviceProb μ γ) := by
    refine (integrable_twoCycles_updServ hi hfR hfR (integrable_const (1 : ℝ))).congr
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases h1 : reqServ (i - 1) ω < updServ (i - 2) ω <;>
      by_cases h2 : reqServ i ω < updServ (i - 1) ω
    · have hm1 : ω ∈ zwTwoBusyEvent (i - 1) := by rwa [mem_zwTwoBusyEvent, hsub]
      simp [h1, h2, Set.indicator_of_mem hm1, zwTwoResidual_def, hsub1, hsub2]
    · have hm1 : ω ∈ zwTwoBusyEvent (i - 1) := by rwa [mem_zwTwoBusyEvent, hsub]
      simp [h1, h2, Set.indicator_of_mem hm1, zwTwoResidual_def, hsub1, hsub2]
    · have hm1 : ω ∉ zwTwoBusyEvent (i - 1) := by rwa [mem_zwTwoBusyEvent, hsub]
      simp [h1, h2, Set.indicator_of_notMem hm1]
    · have hm1 : ω ∉ zwTwoBusyEvent (i - 1) := by rwa [mem_zwTwoBusyEvent, hsub]
      simp [h1, h2, Set.indicator_of_notMem hm1]
  refine (((t1.add t2).add t3).add t4).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [interArrival_zwTwo_cast_eq ω hi, sysTime_zwTwo_cast_eq ω (by omega)]
  ring

/-- Intermediate cross-moment decomposition
`E[I_i * T_i] = 1 / (γ * μ) + P_B * (1 + P_B) / μ^2 + (∫_{B_i} X_i) / μ` for `i ≥ 3`. -/
theorem integral_interArrival_mul_sysTime_zwTwo_eq_busy {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) {i : ℕ} (hi : 3 ≤ i) :
    ∫ ω, (interArrival (tSampZW2 ω) i : ℝ) *
        (sysTime (tSampZW2 ω) (tSinkZW2 ω) i : ℝ) ∂(serviceProb μ γ) =
      1 / (γ * μ) + zwTwoBusyProb μ γ * (1 + zwTwoBusyProb μ γ) / μ ^ 2 +
        (∫ ω in zwTwoBusyEvent i, (reqServ i ω : ℝ) ∂(serviceProb μ γ)) / μ := by
  have hsub : i - 1 - 1 = i - 2 := by omega
  have hsub1 : i - 2 + 1 = i - 1 := by omega
  have hsub2 : i - 1 + 1 = i := by omega
  let gR : ℕ × ℕ → ℝ := fun p ↦ if p.1 < p.2 then ((p.2 - p.1 : ℕ) : ℝ) else 0
  let gXR : ℕ × ℕ → ℝ := fun p ↦ if p.1 < p.2 then (p.1 : ℝ) * ((p.2 - p.1 : ℕ) : ℝ) else 0
  have hfR : Integrable gR ((geomServiceMeasure γ).prod (geomServiceMeasure μ)) := by
    simpa [gR, one_mul] using integrable_lt_prod_geomServiceMeasure hμ hγ
      (integrable_const (1 : ℝ)) (integrable_natCast_geomServiceMeasure hμ)
  have hfXR : Integrable gXR ((geomServiceMeasure γ).prod (geomServiceMeasure μ)) :=
    integrable_lt_prod_geomServiceMeasure hμ hγ
      (integrable_natCast_geomServiceMeasure hγ) (integrable_natCast_geomServiceMeasure hμ)
  have t1 := integrable_mul_reqServ_updServ_serviceProb hμ hγ i i
  have t2 : Integrable (fun ω : ServiceOmega ↦
      (reqServ i ω : ℝ) *
        (zwTwoBusyEvent i).indicator (fun ω' ↦ (zwTwoResidual (i - 1) ω' : ℝ)) ω)
      (serviceProb μ γ) := by
    refine (integrable_twoCycles_updServ hi (integrable_const (1 : ℝ)) hfXR
      (integrable_const (1 : ℝ))).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases h : reqServ i ω < updServ (i - 1) ω <;>
      simp [gXR, h, zwTwoResidual_def, hsub2]
  have t3 : Integrable (fun ω : ServiceOmega ↦
      ((zwTwoBusyEvent (i - 1)).indicator (fun ω' ↦ (zwTwoResidual (i - 2) ω' : ℝ)) ω) *
        (updServ i ω : ℝ)) (serviceProb μ γ) := by
    refine (integrable_twoCycles_updServ hi hfR (integrable_const (1 : ℝ))
      (integrable_natCast_geomServiceMeasure hμ)).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases h : reqServ (i - 1) ω < updServ (i - 2) ω
    · have hm : ω ∈ zwTwoBusyEvent (i - 1) := by rwa [mem_zwTwoBusyEvent, hsub]
      simp [gR, h, Set.indicator_of_mem hm, zwTwoResidual_def, hsub1]
    · have hm : ω ∉ zwTwoBusyEvent (i - 1) := by rwa [mem_zwTwoBusyEvent, hsub]
      simp [gR, h, Set.indicator_of_notMem hm]
  have t4 : Integrable (fun ω : ServiceOmega ↦
      ((zwTwoBusyEvent (i - 1)).indicator (fun ω' ↦ (zwTwoResidual (i - 2) ω' : ℝ)) ω) *
        ((zwTwoBusyEvent i).indicator (fun ω' ↦ (zwTwoResidual (i - 1) ω' : ℝ)) ω))
      (serviceProb μ γ) := by
    refine (integrable_twoCycles_updServ hi hfR hfR (integrable_const (1 : ℝ))).congr
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases h1 : reqServ (i - 1) ω < updServ (i - 2) ω <;>
      by_cases h2 : reqServ i ω < updServ (i - 1) ω
    · have hm1 : ω ∈ zwTwoBusyEvent (i - 1) := by rwa [mem_zwTwoBusyEvent, hsub]
      simp [gR, h1, h2, Set.indicator_of_mem hm1, zwTwoResidual_def, hsub1, hsub2]
    · have hm1 : ω ∈ zwTwoBusyEvent (i - 1) := by rwa [mem_zwTwoBusyEvent, hsub]
      simp [gR, h1, h2, Set.indicator_of_mem hm1, zwTwoResidual_def, hsub1, hsub2]
    · have hm1 : ω ∉ zwTwoBusyEvent (i - 1) := by rwa [mem_zwTwoBusyEvent, hsub]
      simp [gR, h1, h2, Set.indicator_of_notMem hm1]
    · have hm1 : ω ∉ zwTwoBusyEvent (i - 1) := by rwa [mem_zwTwoBusyEvent, hsub]
      simp [gR, h1, h2, Set.indicator_of_notMem hm1]
  have t12 : Integrable (fun ω : ServiceOmega ↦
      (reqServ i ω : ℝ) * (updServ i ω : ℝ) +
        (reqServ i ω : ℝ) *
          (zwTwoBusyEvent i).indicator (fun ω' ↦ (zwTwoResidual (i - 1) ω' : ℝ)) ω)
      (serviceProb μ γ) := t1.add t2
  have t123 : Integrable (fun ω : ServiceOmega ↦
      ((reqServ i ω : ℝ) * (updServ i ω : ℝ) +
        (reqServ i ω : ℝ) *
          (zwTwoBusyEvent i).indicator (fun ω' ↦ (zwTwoResidual (i - 1) ω' : ℝ)) ω) +
        ((zwTwoBusyEvent (i - 1)).indicator (fun ω' ↦ (zwTwoResidual (i - 2) ω' : ℝ)) ω) *
          (updServ i ω : ℝ)) (serviceProb μ γ) := t12.add t3
  have hfun : (fun ω : ServiceOmega ↦ (interArrival (tSampZW2 ω) i : ℝ) *
      (sysTime (tSampZW2 ω) (tSinkZW2 ω) i : ℝ)) =
      fun ω ↦ (((reqServ i ω : ℝ) * (updServ i ω : ℝ) +
        (reqServ i ω : ℝ) *
          (zwTwoBusyEvent i).indicator (fun ω' ↦ (zwTwoResidual (i - 1) ω' : ℝ)) ω) +
        ((zwTwoBusyEvent (i - 1)).indicator (fun ω' ↦ (zwTwoResidual (i - 2) ω' : ℝ)) ω) *
          (updServ i ω : ℝ)) +
        ((zwTwoBusyEvent (i - 1)).indicator (fun ω' ↦ (zwTwoResidual (i - 2) ω' : ℝ)) ω) *
          ((zwTwoBusyEvent i).indicator (fun ω' ↦ (zwTwoResidual (i - 1) ω' : ℝ)) ω) := by
    ext ω
    rw [interArrival_zwTwo_cast_eq ω hi, sysTime_zwTwo_cast_eq ω (by omega)]
    ring
  have hintR : ∫ p : ℕ × ℕ, gR p ∂((geomServiceMeasure γ).prod (geomServiceMeasure μ)) =
      zwTwoBusyProb μ γ / μ := by
    have := integral_lt_prod_geomServiceMeasure hμ hγ (integrable_const (1 : ℝ))
      (integrable_natCast_geomServiceMeasure hμ)
    simpa [gR, one_mul, integral_pow_sub_geomServiceMeasure hμ hγ,
      integral_natCast_geomServiceMeasure hμ, div_eq_mul_inv] using this
  have v2 : ∫ ω, (reqServ i ω : ℝ) *
      (zwTwoBusyEvent i).indicator (fun ω' ↦ (zwTwoResidual (i - 1) ω' : ℝ)) ω
      ∂(serviceProb μ γ) =
      (∫ ω in zwTwoBusyEvent i, (reqServ i ω : ℝ) ∂(serviceProb μ γ)) / μ := by
    have hind : (fun ω : ServiceOmega ↦ (reqServ i ω : ℝ) *
        (zwTwoBusyEvent i).indicator (fun ω' ↦ (zwTwoResidual (i - 1) ω' : ℝ)) ω) =
        (zwTwoBusyEvent i).indicator
          (fun ω ↦ (reqServ i ω : ℝ) * (zwTwoResidual (i - 1) ω : ℝ)) := by
      ext ω; by_cases h : ω ∈ zwTwoBusyEvent i <;> simp [h]
    rw [hind, integral_indicator (measurableSet_zwTwoBusyEvent i),
      setIntegral_reqServ_mul_zwTwoResidual_zwTwoBusyEvent hμ hγ (by omega)]
  have v3 : ∫ ω, ((zwTwoBusyEvent (i - 1)).indicator
      (fun ω' ↦ (zwTwoResidual (i - 2) ω' : ℝ)) ω) * (updServ i ω : ℝ) ∂(serviceProb μ γ) =
      (zwTwoBusyProb μ γ / μ) * (1 / μ) := by
    let c1 : ℕ × ℕ → ℝ := fun _ ↦ (1 : ℝ)
    let cy : ℕ → ℝ := fun y ↦ (y : ℝ)
    have hrew : (fun ω : ServiceOmega ↦
        ((zwTwoBusyEvent (i - 1)).indicator (fun ω' ↦ (zwTwoResidual (i - 2) ω' : ℝ)) ω) *
          (updServ i ω : ℝ)) =
        fun ω ↦ gR (reqServ (i - 1) ω, updServ (i - 2) ω) *
          (c1 (reqServ i ω, updServ (i - 1) ω) * cy (updServ i ω)) := by
      ext ω
      by_cases h : reqServ (i - 1) ω < updServ (i - 2) ω
      · have hm : ω ∈ zwTwoBusyEvent (i - 1) := by rwa [mem_zwTwoBusyEvent, hsub]
        simp [gR, c1, cy, h, Set.indicator_of_mem hm, zwTwoResidual_def, hsub1]
      · have hm : ω ∉ zwTwoBusyEvent (i - 1) := by rwa [mem_zwTwoBusyEvent, hsub]
        simp [gR, c1, cy, h, Set.indicator_of_notMem hm]
    rw [hrew, integral_twoCycles_updServ hi gR c1 cy, hintR]
    have hc1 : ∫ p : ℕ × ℕ, c1 p ∂((geomServiceMeasure γ).prod (geomServiceMeasure μ)) = 1 := by
      simp [c1]
    have hcy : ∫ y : ℕ, cy y ∂(geomServiceMeasure μ) = 1 / μ :=
      integral_natCast_geomServiceMeasure hμ
    rw [hc1, hcy, one_mul]
  have v4 : ∫ ω, ((zwTwoBusyEvent (i - 1)).indicator
      (fun ω' ↦ (zwTwoResidual (i - 2) ω' : ℝ)) ω) *
      ((zwTwoBusyEvent i).indicator (fun ω' ↦ (zwTwoResidual (i - 1) ω' : ℝ)) ω)
      ∂(serviceProb μ γ) = (zwTwoBusyProb μ γ / μ) * (zwTwoBusyProb μ γ / μ) := by
    let c1 : ℕ → ℝ := fun _ ↦ (1 : ℝ)
    have hrew : (fun ω : ServiceOmega ↦
        ((zwTwoBusyEvent (i - 1)).indicator (fun ω' ↦ (zwTwoResidual (i - 2) ω' : ℝ)) ω) *
          ((zwTwoBusyEvent i).indicator (fun ω' ↦ (zwTwoResidual (i - 1) ω' : ℝ)) ω)) =
        fun ω ↦ gR (reqServ (i - 1) ω, updServ (i - 2) ω) *
          (gR (reqServ i ω, updServ (i - 1) ω) * c1 (updServ i ω)) := by
      ext ω
      by_cases h1 : reqServ (i - 1) ω < updServ (i - 2) ω <;>
        by_cases h2 : reqServ i ω < updServ (i - 1) ω
      · have hm1 : ω ∈ zwTwoBusyEvent (i - 1) := by rwa [mem_zwTwoBusyEvent, hsub]
        simp [gR, c1, h1, h2, Set.indicator_of_mem hm1, zwTwoResidual_def, hsub1, hsub2]
      · have hm1 : ω ∈ zwTwoBusyEvent (i - 1) := by rwa [mem_zwTwoBusyEvent, hsub]
        simp [gR, c1, h1, h2, Set.indicator_of_mem hm1, zwTwoResidual_def, hsub1, hsub2]
      · have hm1 : ω ∉ zwTwoBusyEvent (i - 1) := by rwa [mem_zwTwoBusyEvent, hsub]
        simp [gR, c1, h1, h2, Set.indicator_of_notMem hm1]
      · have hm1 : ω ∉ zwTwoBusyEvent (i - 1) := by rwa [mem_zwTwoBusyEvent, hsub]
        simp [gR, c1, h1, h2, Set.indicator_of_notMem hm1]
    rw [hrew, integral_twoCycles_updServ hi gR gR c1, hintR]
    simp [c1]
  rw [hfun, integral_add t123 t4, integral_add t12 t3, integral_add t1 t2,
    integral_mul_reqServ_updServ_serviceProb hμ hγ i i, v2, v3, v4]
  ring

/-- Closed-form cross-moment `E[I_i * T_i] = (1 / γ + P_B / μ) / μ + P_B / μ^2` under `\ZWtwo`
for `i ≥ 3`. -/
theorem integral_interArrival_mul_sysTime_zwTwo {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) {i : ℕ} (hi : 3 ≤ i) :
    ∫ ω, (interArrival (tSampZW2 ω) i : ℝ) *
        (sysTime (tSampZW2 ω) (tSinkZW2 ω) i : ℝ) ∂(serviceProb μ γ) =
      (1 / γ + zwTwoBusyProb μ γ / μ) / μ + zwTwoBusyProb μ γ / μ ^ 2 := by
  have hden : μ + γ * (1 - μ) ≠ 0 := by
    have := hμ.pos; have := hγ.pos; have := hμ.sub_nonneg; nlinarith
  have hμ0 : μ ≠ 0 := hμ.ne_zero
  have hγ0 : γ ≠ 0 := hγ.ne_zero
  rw [integral_interArrival_mul_sysTime_zwTwo_eq_busy hμ hγ hi,
    setIntegral_reqServ_zwTwoBusyEvent hμ hγ i, zwTwoBusyProb_def]
  field_simp
  ring

/-- Stationary average Age of Information under the 2-Packet zero-wait policy `\ZWtwo`:
`\Delta^{\ZWtwo} = 1 / γ + 1 / μ - 1 + 2 * γ^2 * (1 - μ) / (μ * (γ * (1 - μ) * (γ + μ) + μ^2))`. -/
noncomputable def zwTwoAvgAoI (μ γ : ℝ) : ℝ :=
  1 / γ + 1 / μ - 1 +
    2 * γ ^ 2 * (1 - μ) / (μ * (γ * (1 - μ) * (γ + μ) + μ ^ 2))

theorem zwTwoAvgAoI_def (μ γ : ℝ) :
    zwTwoAvgAoI μ γ =
      1 / γ + 1 / μ - 1 +
        2 * γ ^ 2 * (1 - μ) / (μ * (γ * (1 - μ) * (γ + μ) + μ ^ 2)) := by
  rfl

/-- Intermediate ergodic AoI expression `1 / γ + 1 / μ - 1 + 2 * P_B / (μ^2 * E[I_i])` under
`\ZWtwo` for `i ≥ 3`. -/
theorem ergodicAvgAoI_zwTwo_eq_busyProb {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) {i : ℕ} (hi : 3 ≤ i) :
    ergodicAvgAoI
      (∫ ω, (interArrival (tSampZW2 ω) i : ℝ) ∂(serviceProb μ γ))
      (∫ ω, (interArrival (tSampZW2 ω) i : ℝ) ^ 2 ∂(serviceProb μ γ))
      (∫ ω, (interArrival (tSampZW2 ω) i : ℝ) *
        (sysTime (tSampZW2 ω) (tSinkZW2 ω) i : ℝ) ∂(serviceProb μ γ)) =
      1 / γ + 1 / μ - 1 +
        2 * zwTwoBusyProb μ γ /
          (μ ^ 2 * ∫ ω, (interArrival (tSampZW2 ω) i : ℝ) ∂(serviceProb μ γ)) := by
  have hμ0 : μ ≠ 0 := hμ.ne_zero
  have hγ0 : γ ≠ 0 := hγ.ne_zero
  have hmI_pos : 0 < 1 / γ + zwTwoBusyProb μ γ / μ := by
    have := div_pos zero_lt_one hγ.pos
    have := div_nonneg (zwTwoBusyProb_nonneg hμ hγ) hμ.pos.le
    linarith
  have hmI0 : 1 / γ + zwTwoBusyProb μ γ / μ ≠ 0 := hmI_pos.ne'
  rw [integral_interArrival_zwTwo hμ hγ hi, integral_sq_interArrival_zwTwo hμ hγ hi,
    integral_interArrival_mul_sysTime_zwTwo hμ hγ hi, ergodicAvgAoI_def]
  set mI : ℝ := 1 / γ + zwTwoBusyProb μ γ / μ
  field_simp [hmI0]
  ring

/-- Stationary ergodic average AoI under the 2-Packet zero-wait policy `\ZWtwo` (`i ≥ 3`). -/
theorem ergodicAvgAoI_zwTwo {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    {i : ℕ} (hi : 3 ≤ i) :
    ergodicAvgAoI
      (∫ ω, (interArrival (tSampZW2 ω) i : ℝ) ∂(serviceProb μ γ))
      (∫ ω, (interArrival (tSampZW2 ω) i : ℝ) ^ 2 ∂(serviceProb μ γ))
      (∫ ω, (interArrival (tSampZW2 ω) i : ℝ) *
        (sysTime (tSampZW2 ω) (tSinkZW2 ω) i : ℝ) ∂(serviceProb μ γ)) =
      zwTwoAvgAoI μ γ := by
  have hμ0 : μ ≠ 0 := hμ.ne_zero
  have hγ0 : γ ≠ 0 := hγ.ne_zero
  have hden1 : μ + γ * (1 - μ) ≠ 0 := by
    have := hμ.pos; have := hγ.pos; have := hμ.sub_nonneg; nlinarith
  have hden2 : γ * (1 - μ) * (γ + μ) + μ ^ 2 ≠ 0 := by
    have h1 : 0 ≤ γ * (1 - μ) * (γ + μ) :=
      mul_nonneg (mul_nonneg hγ.pos.le hμ.sub_nonneg) (by linarith [hγ.pos, hμ.pos])
    have h2 : 0 < μ ^ 2 := sq_pos_of_pos hμ.pos
    linarith
  have hmI_pos : 0 < 1 / γ + zwTwoBusyProb μ γ / μ := by
    have := div_pos zero_lt_one hγ.pos
    have := div_nonneg (zwTwoBusyProb_nonneg hμ hγ) hμ.pos.le
    linarith
  have hmI0 : 1 / γ + zwTwoBusyProb μ γ / μ ≠ 0 := hmI_pos.ne'
  rw [ergodicAvgAoI_zwTwo_eq_busyProb hμ hγ hi, integral_interArrival_zwTwo hμ hγ hi,
    zwTwoAvgAoI_def]
  have hmI_eq : 1 / γ + zwTwoBusyProb μ γ / μ =
      (γ * (1 - μ) * (γ + μ) + μ ^ 2) / (γ * μ * (μ + γ * (1 - μ))) := by
    rw [zwTwoBusyProb_def]
    field_simp
    ring
  rw [hmI_eq, zwTwoBusyProb_def]
  field_simp

/-- Expected inscribed trapezoid area `E[Q^+_i] = (1 / 2) * E[I_i^2] + E[I_i * T_i]` under
`\ZWtwo` for `i ≥ 3`. -/
theorem integral_trapQ_zwTwo {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    {i : ℕ} (hi : 3 ≤ i) :
    ∫ ω, trapQ (tSampZW2 ω) (tSinkZW2 ω) i ∂(serviceProb μ γ) =
      (1 / 2 : ℝ) * (∫ ω, (interArrival (tSampZW2 ω) i : ℝ) ^ 2 ∂(serviceProb μ γ)) +
        (∫ ω, (interArrival (tSampZW2 ω) i : ℝ) *
          (sysTime (tSampZW2 ω) (tSinkZW2 ω) i : ℝ) ∂(serviceProb μ γ)) := by
  have hfun : (fun ω : ServiceOmega ↦ trapQ (tSampZW2 ω) (tSinkZW2 ω) i) =
      fun ω ↦ (1 / 2 : ℝ) * (interArrival (tSampZW2 ω) i : ℝ) ^ 2 +
        (interArrival (tSampZW2 ω) i : ℝ) * (sysTime (tSampZW2 ω) (tSinkZW2 ω) i : ℝ) := by
    ext ω; exact trapQ_eq (tSampZW2 ω) (tSinkZW2 ω) i
  rw [hfun, integral_add ((integrable_sq_interArrival_zwTwo hμ hγ hi).const_mul (1 / 2))
    (integrable_interArrival_mul_sysTime_zwTwo hμ hγ hi), integral_const_mul]

/-- Sample-path ergodic AoI convergence for `\ZWtwo` (`i ≥ 3`). -/
theorem tendsto_timeAvgAoI_zwTwo {ω : ServiceOmega} {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) {i : ℕ} (hi : 3 ≤ i)
    (hX : ∀ k, 1 ≤ reqServ k ω) (hY : ∀ k, 1 ≤ updServ k ω)
    (hrate : Tendsto (fun τ : ℕ ↦ ((latestPacket (tSinkZW2 ω) τ : ℝ) - 1) / (τ : ℝ))
      atTop (nhds (1 / ∫ ω', (interArrival (tSampZW2 ω') i : ℝ) ∂(serviceProb μ γ))))
    (htrap : Tendsto (fun τ : ℕ ↦ (1 / ((latestPacket (tSinkZW2 ω) τ : ℝ) - 1)) *
        ∑ k ∈ Finset.Icc 2 (latestPacket (tSinkZW2 ω) τ), trapQ (tSampZW2 ω) (tSinkZW2 ω) k)
      atTop (nhds (∫ ω', trapQ (tSampZW2 ω') (tSinkZW2 ω') i ∂(serviceProb μ γ))))
    (hbdry : Tendsto (fun τ : ℕ ↦
        (trapUnder (tSampZW2 ω) (tSinkZW2 ω) + trapOver (tSampZW2 ω) (tSinkZW2 ω) τ) / (τ : ℝ))
      atTop (nhds 0)) :
    Tendsto (timeAvgAoI (tSampZW2 ω) (tSinkZW2 ω)) atTop (nhds (zwTwoAvgAoI μ γ)) := by
  have hmean_pos : 0 < ∫ ω', (interArrival (tSampZW2 ω') i : ℝ) ∂(serviceProb μ γ) := by
    rw [integral_interArrival_zwTwo hμ hγ hi]
    have := div_pos zero_lt_one hγ.pos
    have := div_nonneg (zwTwoBusyProb_nonneg hμ hγ) hμ.pos.le
    linarith
  rw [integral_trapQ_zwTwo hμ hγ hi] at htrap
  rw [← ergodicAvgAoI_zwTwo hμ hγ hi]
  exact tendsto_timeAvgAoI_of_ergodic (isValidUpdateSchedule_zwTwo hX hY) hmean_pos
    hrate htrap hbdry

/-! ### Section 5: Rate-Region Comparison Between `\ZWtwo` and `\ZWone` -/

/-- Exact factored difference between `\Delta^{\ZWtwo}` and `\Delta^{\ZWone}`. -/
theorem zwTwoAvgAoI_sub_zwOneAvgAoI {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) :
    zwTwoAvgAoI μ γ - zwOneAvgAoI μ γ =
      γ * (γ * (1 - μ) * (γ + μ) - μ ^ 2) /
        (μ * (μ + γ) * (γ * (1 - μ) * (γ + μ) + μ ^ 2)) := by
  have hμ0 : μ ≠ 0 := hμ.ne_zero
  have hγ0 : γ ≠ 0 := hγ.ne_zero
  have hsum : μ + γ ≠ 0 := by linarith [hμ.pos, hγ.pos]
  have hden : γ * (1 - μ) * (γ + μ) + μ ^ 2 ≠ 0 := by
    have h1 : 0 ≤ γ * (1 - μ) * (γ + μ) :=
      mul_nonneg (mul_nonneg hγ.pos.le hμ.sub_nonneg) (by linarith [hγ.pos, hμ.pos])
    linarith [sq_pos_of_pos hμ.pos]
  rw [zwTwoAvgAoI_def, zwOneAvgAoI_def]
  field_simp
  ring

private lemma zwTwoAvgAoI_le_zwOneAvgAoI_iff_poly {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) :
    zwTwoAvgAoI μ γ ≤ zwOneAvgAoI μ γ ↔ γ * (1 - μ) * (γ + μ) ≤ μ ^ 2 := by
  have hden_pos : 0 < μ * (μ + γ) * (γ * (1 - μ) * (γ + μ) + μ ^ 2) := by
    have h1 : 0 ≤ γ * (1 - μ) * (γ + μ) :=
      mul_nonneg (mul_nonneg hγ.pos.le hμ.sub_nonneg) (by linarith [hγ.pos, hμ.pos])
    have h2 : 0 < γ * (1 - μ) * (γ + μ) + μ ^ 2 := by linarith [sq_pos_of_pos hμ.pos]
    have h3 : 0 < μ * (μ + γ) := mul_pos hμ.pos (by linarith [hμ.pos, hγ.pos])
    exact mul_pos h3 h2
  rw [← sub_nonpos, zwTwoAvgAoI_sub_zwOneAvgAoI hμ hγ, div_nonpos_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · linarith
    · have h1 : γ * (γ * (1 - μ) * (γ + μ) - μ ^ 2) ≤ 0 := h
      have h2 : γ * (1 - μ) * (γ + μ) - μ ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right h1 hγ.pos
      linarith
  · intro h
    refine Or.inr ⟨mul_nonpos_of_nonneg_of_nonpos hγ.pos.le (sub_nonpos.mpr h), hden_pos.le⟩

/-- Exact service-rate characterization of `\Delta^{\ZWtwo} ≤ \Delta^{\ZWone}`: `\ZWtwo`
outperforms `\ZWone` if and only if
`μ ≥ γ * ((1 - γ) + √((γ + 1)^2 + 4)) / (2 * (γ + 1))`. -/
theorem zwTwoAvgAoI_le_zwOneAvgAoI_iff {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) :
    zwTwoAvgAoI μ γ ≤ zwOneAvgAoI μ γ ↔
      μ ≥ γ * ((1 - γ) + Real.sqrt ((γ + 1) ^ 2 + 4)) / (2 * (γ + 1)) := by
  rw [zwTwoAvgAoI_le_zwOneAvgAoI_iff_poly hμ hγ, ge_iff_le]
  have hγ1 : 0 < 2 * (γ + 1) := by linarith [hγ.pos]
  rw [div_le_iff₀ hγ1]
  set R : ℝ := Real.sqrt ((γ + 1) ^ 2 + 4)
  have hR_sq : R ^ 2 = (γ + 1) ^ 2 + 4 :=
    Real.sq_sqrt (by positivity)
  have hR_gt : 1 - γ < R := by
    have hlt : (1 - γ) ^ 2 < R ^ 2 := by rw [hR_sq]; nlinarith [hγ.pos]
    have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
    nlinarith [hγ.sub_nonneg]
  have hpos_fac : 0 < 2 * (γ + 1) * μ - γ * (1 - γ) + γ * R := by
    have : 0 < γ * (R - (1 - γ)) := mul_pos hγ.pos (by linarith)
    nlinarith [hμ.pos, hγ.pos]
  have hident : (2 * (γ + 1) * μ - γ * ((1 - γ) + R)) *
        (2 * (γ + 1) * μ - γ * (1 - γ) + γ * R) =
      4 * (γ + 1) * (μ ^ 2 - γ * (1 - μ) * (γ + μ)) := by
    calc (2 * (γ + 1) * μ - γ * ((1 - γ) + R)) * (2 * (γ + 1) * μ - γ * (1 - γ) + γ * R)
        = (2 * (γ + 1) * μ - γ * (1 - γ)) ^ 2 - γ ^ 2 * R ^ 2 := by ring
      _ = (2 * (γ + 1) * μ - γ * (1 - γ)) ^ 2 - γ ^ 2 * ((γ + 1) ^ 2 + 4) := by rw [hR_sq]
      _ = 4 * (γ + 1) * (μ ^ 2 - γ * (1 - μ) * (γ + μ)) := by ring
  constructor
  · intro hle
    have hprod_nonneg : 0 ≤ (2 * (γ + 1) * μ - γ * ((1 - γ) + R)) *
        (2 * (γ + 1) * μ - γ * (1 - γ) + γ * R) := by
      rw [hident]
      exact mul_nonneg (by linarith [hγ.pos]) (sub_nonneg.mpr hle)
    nlinarith
  · intro hge
    have hge' : γ * (1 - γ + R) ≤ 2 * (γ + 1) * μ := by linarith
    have hprod_nonneg : 0 ≤ 4 * (γ + 1) * (μ ^ 2 - γ * (1 - μ) * (γ + μ)) := by
      rw [← hident]
      exact mul_nonneg (sub_nonneg.mpr hge') hpos_fac.le
    nlinarith [hγ.pos]

/-- Sufficient rate-region conditions under which `\ZWtwo` outperforms `\ZWone`:
`\Delta^{\ZWtwo} ≤ \Delta^{\ZWone}` holds whenever
`μ ≥ γ * ((1 - γ) + √((γ + 1)^2 + 4)) / (2 * (γ + 1))` or
`γ ≤ μ * (-(1 - μ) + √((1 - μ) * (5 - μ))) / (2 + (1 - μ))`. -/
theorem zwTwoAvgAoI_le_zwOneAvgAoI_of_or {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    (hcond : μ ≥ γ * ((1 - γ) + Real.sqrt ((γ + 1) ^ 2 + 4)) / (2 * (γ + 1)) ∨
      γ ≤ μ * (-(1 - μ) + Real.sqrt ((1 - μ) * (5 - μ))) / (2 + (1 - μ))) :
    zwTwoAvgAoI μ γ ≤ zwOneAvgAoI μ γ := by
  rcases hcond with h1 | h2
  · exact (zwTwoAvgAoI_le_zwOneAvgAoI_iff hμ hγ).mpr h1
  · rw [zwTwoAvgAoI_le_zwOneAvgAoI_iff_poly hμ hγ]
    rcases eq_or_lt_of_le hμ.le_one with rfl | hμ_lt
    · norm_num
    · set b : ℝ := 1 - μ
      have hb_pos : 0 < b := by dsimp [b]; linarith
      have hb_lt1 : b < 1 := by dsimp [b]; linarith [hμ.pos]
      set S : ℝ := Real.sqrt (b * (5 - μ))
      have hS_sq : S ^ 2 = b * (4 + b) := by
        have h5 : 5 - μ = 4 + b := by dsimp [b]; ring
        dsimp [S]
        rw [h5, Real.sq_sqrt (by positivity)]
      have hnum_nonneg : 0 ≤ μ * (-b + S) := by
        have hlt : b ^ 2 < S ^ 2 := by rw [hS_sq]; nlinarith
        have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
        have : 0 ≤ -b + S := by nlinarith
        exact mul_nonneg hμ.pos.le this
      have h2b_le : 2 * b ≤ 2 + b := by linarith
      have hγ_le : γ ≤ μ * (-b + S) / (2 * b) :=
        h2.trans (div_le_div_of_nonneg_left hnum_nonneg (by positivity) h2b_le)
      have hmul : 2 * b * γ + μ * b ≤ μ * S := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * b)).mp hγ_le
        linarith
      have hsq : (2 * b * γ + μ * b) ^ 2 ≤ (μ * S) ^ 2 := by
        have hpos_lhs : 0 ≤ 2 * b * γ + μ * b := by
          have := hμ.pos; have := hγ.pos; positivity
        nlinarith [Real.sqrt_nonneg (b * (5 - μ)), hμ.pos]
      have hsq' : (2 * b * γ + μ * b) ^ 2 ≤ μ ^ 2 * (b * (4 + b)) := by
        calc (2 * b * γ + μ * b) ^ 2 ≤ (μ * S) ^ 2 := hsq
          _ = μ ^ 2 * S ^ 2 := by ring
          _ = μ ^ 2 * (b * (4 + b)) := by rw [hS_sq]
      have hquad : 4 * b * (b * γ ^ 2 + μ * b * γ - μ ^ 2) ≤ 0 := by linarith
      have hquad2 : b * γ ^ 2 + μ * b * γ - μ ^ 2 ≤ 0 := by nlinarith
      have hexp : γ * (1 - μ) * (γ + μ) - μ ^ 2 = b * γ ^ 2 + μ * b * γ - μ ^ 2 := by
        dsimp [b]; ring
      linarith

/-- Universal dominance threshold: when `μ ≥ √2 / 2`, `\ZWtwo` achieves average AoI at most that
of `\ZWone` (`\Delta^{\ZWtwo} ≤ \Delta^{\ZWone}`) for every request service rate `γ ∈ (0, 1]`. -/
theorem zwTwoAvgAoI_le_zwOneAvgAoI_of_sqrt_two_div_two_le {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) (hμ_ge : Real.sqrt 2 / 2 ≤ μ) :
    zwTwoAvgAoI μ γ ≤ zwOneAvgAoI μ γ := by
  rw [zwTwoAvgAoI_le_zwOneAvgAoI_iff_poly hμ hγ]
  have hsq_half : (1 : ℝ) / 2 ≤ μ ^ 2 := by
    have hpos : 0 ≤ Real.sqrt 2 / 2 := by positivity
    have h1 : (Real.sqrt 2 / 2) ^ 2 ≤ μ ^ 2 := by nlinarith
    have h2 : (Real.sqrt 2 / 2) ^ 2 = (1 : ℝ) / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  have h1 : γ * (1 - μ) ≤ 1 * (1 - μ) :=
    mul_le_mul_of_nonneg_right hγ.le_one hμ.sub_nonneg
  have h2 : γ + μ ≤ 1 + μ := by linarith [hγ.le_one]
  have h3 : γ * (1 - μ) * (γ + μ) ≤ (1 - μ) * (1 + μ) := by
    have hnonneg : 0 ≤ γ * (1 - μ) := mul_nonneg hγ.pos.le hμ.sub_nonneg
    have hpos2 : 0 ≤ 1 + μ := by linarith [hμ.pos]
    nlinarith
  nlinarith

end Papers.arxiv_2208_06177
