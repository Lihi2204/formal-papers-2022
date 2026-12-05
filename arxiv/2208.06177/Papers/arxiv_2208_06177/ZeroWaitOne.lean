module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Moltafet, Markus Leinonen, Marian
   Codreanu, Roy D. Yates, "Status Update Control and Analysis under Two-Way Delay",
   arXiv:2208.06177 (v1), https://arxiv.org/abs/2208.06177. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06177.Defs

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Zero-Wait-1 (`\ZWone`) Age of Information Analysis

This module formalizes the sample-path schedule, moment derivations, and stationary ergodic
average Age of Information (AoI) under the 1-Packet zero-wait policy (`\ZWone`) in
`arXiv:2208.06177v1`:

1. Sample-path recursive generation and sink-arrival timestamps `tSampZW1` and `tSinkZW1` on
   `ServiceOmega`, causal schedule validity under positive service times and almost everywhere
   under `serviceProb μ γ`, and exact interarrival and system-time formulas `I_i = Y_{i-1} + X_i`
   and `T_i = Y_i`.
2. Reusable marginal and independent-product integrability and moment identities for `reqServ` and
   `updServ` on `(ServiceOmega, serviceProb μ γ)`, followed by the exact `\ZWone` moments `E[I_i]`,
   `E[I_i^2]`, and `E[I_i * T_i]`.
3. Closed-form average AoI formula `zwOneAvgAoI μ γ = 2 / μ + μ / (γ * (μ + γ)) - 1` and its
   ergodic sample-path limit bridge.

## Main declarations

* `Papers.«arxiv-2208.06177».tSinkZW1`, `tSampZW1`: sink-arrival and sampler-generation timestamps
  under the `\ZWone` policy.
* `Papers.«arxiv-2208.06177».isValidUpdateSchedule_zwOne`, `ae_isValidUpdateSchedule_zwOne`:
  schedule validity for positive service times and almost surely under `serviceProb μ γ`.
* `Papers.«arxiv-2208.06177».interArrival_zwOne`, `sysTime_zwOne`: exact sample-path recurrences
  `I_i = Y_{i-1} + X_i` (`i ≥ 2`) and `T_i = Y_i` (`i ≥ 1`).
* `Papers.«arxiv-2208.06177».integral_interArrival_zwOne`, `integral_sq_interArrival_zwOne`,
  `integral_interArrival_mul_sysTime_zwOne`: closed-form `\ZWone` expectations under
  `serviceProb μ γ`.
* `Papers.«arxiv-2208.06177».zwOneAvgAoI`, `ergodicAvgAoI_zwOne`, `tendsto_timeAvgAoI_zwOne`:
  closed-form `\ZWone` average AoI and ergodic sample-path convergence.

## Source correspondence

* Section V-A, Eq. (16) (`main.tex:719`): `interArrival_zwOne`.
* Section V-A, `\label{I_Z_1}` (`main.tex:723`): `integral_interArrival_zwOne_eq_add`,
  `integral_interArrival_zwOne`.
* Section V-A, `\label{I-2_Z_1a}`, `\label{I-2_Z_1}` (`main.tex:725-727`):
  `integral_sq_interArrival_zwOne_eq_moments`, `integral_sq_interArrival_zwOne`.
* Section V-A, `main.tex:736` & `\label{C_Z_1}` (`main.tex:741`): `sysTime_zwOne`,
  `integral_interArrival_mul_sysTime_zwOne_eq_mul`, `integral_interArrival_mul_sysTime_zwOne`.
* Section V-A, Theorem 2, `\label{Age_Zero-W-1}`, `\label{ZW1exp}` (`main.tex:757-764`):
  `zwOneAvgAoI`, `ergodicAvgAoI_zwOne`, `tendsto_timeAvgAoI_zwOne`.
-/

public section

namespace Papers.arxiv_2208_06177

open Filter Finset MeasureTheory ProbabilityTheory Set Topology

/-! ### Section 1: Sample-Path Zero-Wait-1 Schedule -/

/-- Sink reception timestamp `\bar{t}_i` of status update packet `i` under the 1-Packet zero-wait
policy on sample path `ω`: anchored at `0`, with request `i + 1` generated immediately at
`\bar{t}_i` and delivered to the sink after `X_{i+1} + Y_{i+1}` slots. -/
def tSinkZW1 (ω : ServiceOmega) : ℕ → ℕ
  | 0 => 0
  | i + 1 => tSinkZW1 ω i + reqServ (i + 1) ω + updServ (i + 1) ω

/-- Sampler generation timestamp `t'_i` of status update packet `i` under the 1-Packet zero-wait
policy on sample path `ω`: anchored at `0`, with packet `i + 1` generated upon request arrival at
`\bar{t}_i + X_{i+1}`. -/
def tSampZW1 (ω : ServiceOmega) : ℕ → ℕ
  | 0 => 0
  | i + 1 => tSinkZW1 ω i + reqServ (i + 1) ω

@[simp]
theorem tSinkZW1_zero (ω : ServiceOmega) : tSinkZW1 ω 0 = 0 := by
  rfl

@[simp]
theorem tSampZW1_zero (ω : ServiceOmega) : tSampZW1 ω 0 = 0 := by
  rfl

@[simp]
theorem tSampZW1_succ (ω : ServiceOmega) (i : ℕ) :
    tSampZW1 ω (i + 1) = tSinkZW1 ω i + reqServ (i + 1) ω := by
  rfl

@[simp]
theorem tSinkZW1_succ_eq (ω : ServiceOmega) (i : ℕ) :
    tSinkZW1 ω (i + 1) = tSinkZW1 ω i + reqServ (i + 1) ω + updServ (i + 1) ω := by
  rfl

/-- Sink arrival of packet `i + 1` occurs `Y_{i+1}` slots after its sampler generation timestamp
`tSampZW1 ω (i + 1)`. -/
theorem tSinkZW1_succ (ω : ServiceOmega) (i : ℕ) :
    tSinkZW1 ω (i + 1) = tSampZW1 ω (i + 1) + updServ (i + 1) ω := by
  rfl

theorem tSampZW1_def (ω : ServiceOmega) (i : ℕ) :
    tSampZW1 ω i = match i with
      | 0 => 0
      | k + 1 => tSinkZW1 ω k + reqServ (k + 1) ω := by
  cases i <;> rfl

theorem tSinkZW1_def (ω : ServiceOmega) (i : ℕ) :
    tSinkZW1 ω i = match i with
      | 0 => 0
      | k + 1 => tSampZW1 ω (k + 1) + updServ (k + 1) ω := by
  cases i <;> rfl

/-- Causal ordering `tSampZW1 ω i ≤ tSinkZW1 ω i` holds for every packet index `i` and sample
path `ω`. -/
theorem tSampZW1_le_tSinkZW1 (ω : ServiceOmega) (i : ℕ) :
    tSampZW1 ω i ≤ tSinkZW1 ω i := by
  cases i with
  | zero => simp
  | succ k =>
    rw [tSinkZW1_succ]
    exact Nat.le_add_right _ _

/-- Sampler timestamps `tSampZW1 ω` are nondecreasing on every sample path `ω`. -/
theorem monotone_tSampZW1 (ω : ServiceOmega) : Monotone (tSampZW1 ω) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  rw [tSampZW1_succ]
  exact (tSampZW1_le_tSinkZW1 ω i).trans (Nat.le_add_right _ _)

/-- Sink timestamps `tSinkZW1 ω` are nondecreasing on every sample path `ω`. -/
theorem monotone_tSinkZW1 (ω : ServiceOmega) : Monotone (tSinkZW1 ω) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  rw [tSinkZW1_succ_eq]
  omega

/-- Under positive request service times, sampler generation timestamps `tSampZW1 ω` are strictly
increasing. -/
theorem strictMono_tSampZW1 {ω : ServiceOmega} (hX : ∀ k, 1 ≤ reqServ k ω) :
    StrictMono (tSampZW1 ω) := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  have hXi : 1 ≤ reqServ (i + 1) ω := hX (i + 1)
  have hle : tSampZW1 ω i ≤ tSinkZW1 ω i := tSampZW1_le_tSinkZW1 ω i
  rw [tSampZW1_succ]
  omega

/-- Under positive status-update service times, sink reception timestamps `tSinkZW1 ω` are
strictly increasing. -/
theorem strictMono_tSinkZW1 {ω : ServiceOmega} (hY : ∀ k, 1 ≤ updServ k ω) :
    StrictMono (tSinkZW1 ω) := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  have hYi : 1 ≤ updServ (i + 1) ω := hY (i + 1)
  rw [tSinkZW1_succ_eq]
  omega

/-- Positive request and status-update service times ensure that `(tSampZW1 ω, tSinkZW1 ω)` forms
a valid update schedule. -/
theorem isValidUpdateSchedule_zwOne {ω : ServiceOmega}
    (hX : ∀ k, 1 ≤ reqServ k ω) (hY : ∀ k, 1 ≤ updServ k ω) :
    IsValidUpdateSchedule (tSampZW1 ω) (tSinkZW1 ω) := by
  rw [isValidUpdateSchedule_iff]
  exact ⟨tSampZW1_zero ω, tSinkZW1_zero ω, strictMono_tSinkZW1 hY, tSampZW1_le_tSinkZW1 ω,
    (strictMono_tSampZW1 hX).monotone⟩

/-- Almost surely under `serviceProb μ γ` for valid service rates `(μ, γ)`, the 1-Packet zero-wait
timestamps `(tSampZW1 ω, tSinkZW1 ω)` satisfy `IsValidUpdateSchedule`. -/
theorem ae_isValidUpdateSchedule_zwOne (μ γ : ℝ) :
    ∀ᵐ ω ∂(serviceProb μ γ), IsValidUpdateSchedule (tSampZW1 ω) (tSinkZW1 ω) := by
  filter_upwards [ae_one_le_reqServ μ γ, ae_one_le_updServ μ γ] with ω hX hY
  exact isValidUpdateSchedule_zwOne hX hY

/-- Measurability of `ω ↦ tSinkZW1 ω i` for every packet index `i`. -/
theorem measurable_tSinkZW1 (i : ℕ) : Measurable (fun ω : ServiceOmega ↦ tSinkZW1 ω i) := by
  induction i with
  | zero => exact measurable_const
  | succ k ih =>
    have hfun : (fun ω : ServiceOmega ↦ tSinkZW1 ω (k + 1)) =
        fun ω ↦ (tSinkZW1 ω k + reqServ (k + 1) ω) + updServ (k + 1) ω := by
      ext ω
      exact tSinkZW1_succ_eq ω k
    rw [hfun]
    exact (ih.add (measurable_reqServ (k + 1))).add (measurable_updServ (k + 1))

/-- Measurability of `ω ↦ tSampZW1 ω i` for every packet index `i`. -/
theorem measurable_tSampZW1 (i : ℕ) : Measurable (fun ω : ServiceOmega ↦ tSampZW1 ω i) := by
  cases i with
  | zero => exact measurable_const
  | succ k =>
    have hfun : (fun ω : ServiceOmega ↦ tSampZW1 ω (k + 1)) =
        fun ω ↦ tSinkZW1 ω k + reqServ (k + 1) ω := by
      ext ω
      exact tSampZW1_succ ω k
    rw [hfun]
    exact (measurable_tSinkZW1 k).add (measurable_reqServ (k + 1))

/-- Sample-path interarrival identity `I_i = Y_{i-1} + X_i` under the 1-Packet zero-wait policy
for every packet `i ≥ 2`. -/
theorem interArrival_zwOne (ω : ServiceOmega) {i : ℕ} (hi : 2 ≤ i) :
    interArrival (tSampZW1 ω) i = updServ (i - 1) ω + reqServ i ω := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := Nat.exists_eq_add_of_le' hi
  rw [interArrival_def]
  change tSampZW1 ω ((k + 1) + 1) - tSampZW1 ω (k + 1) =
    updServ (k + 1) ω + reqServ ((k + 1) + 1) ω
  rw [tSampZW1_succ ω (k + 1), tSinkZW1_succ ω k]
  omega

/-- Sample-path system-time identity `T_i = Y_i` under the 1-Packet zero-wait policy for every
packet `i ≥ 1`. -/
theorem sysTime_zwOne (ω : ServiceOmega) {i : ℕ} (hi : 1 ≤ i) :
    sysTime (tSampZW1 ω) (tSinkZW1 ω) i = updServ i ω := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := Nat.exists_eq_add_of_le' hi
  rw [sysTime_def, tSinkZW1_succ]
  omega

/-! ### Section 2: Marginal & Product Moments on `ServiceOmega` -/

/-- First-moment integrability of `reqServ i` on `(ServiceOmega, serviceProb μ γ)`. -/
theorem integrable_reqServ_serviceProb {γ : ℝ} (hγ : IsServiceRate γ) (μ : ℝ) (i : ℕ) :
    Integrable (fun ω ↦ (reqServ i ω : ℝ)) (serviceProb μ γ) := by
  have hint := integrable_natCast_geomServiceMeasure hγ
  rw [← map_reqServ_serviceProb μ γ i] at hint
  exact (integrable_map_measure
    (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).aestronglyMeasurable
    (measurable_reqServ i).aemeasurable).mp hint

/-- First-moment integrability of `updServ i` on `(ServiceOmega, serviceProb μ γ)`. -/
theorem integrable_updServ_serviceProb {μ : ℝ} (hμ : IsServiceRate μ) (γ : ℝ) (i : ℕ) :
    Integrable (fun ω ↦ (updServ i ω : ℝ)) (serviceProb μ γ) := by
  have hint := integrable_natCast_geomServiceMeasure hμ
  rw [← map_updServ_serviceProb μ γ i] at hint
  exact (integrable_map_measure
    (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).aestronglyMeasurable
    (measurable_updServ i).aemeasurable).mp hint

/-- Second-moment integrability of `reqServ i` on `(ServiceOmega, serviceProb μ γ)`. -/
theorem integrable_sq_reqServ_serviceProb {γ : ℝ} (hγ : IsServiceRate γ) (μ : ℝ) (i : ℕ) :
    Integrable (fun ω ↦ (reqServ i ω : ℝ) ^ 2) (serviceProb μ γ) := by
  have hint := integrable_sq_geomServiceMeasure hγ
  rw [← map_reqServ_serviceProb μ γ i] at hint
  exact (integrable_map_measure
    (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ) ^ 2)).aestronglyMeasurable
    (measurable_reqServ i).aemeasurable).mp hint

/-- Second-moment integrability of `updServ i` on `(ServiceOmega, serviceProb μ γ)`. -/
theorem integrable_sq_updServ_serviceProb {μ : ℝ} (hμ : IsServiceRate μ) (γ : ℝ) (i : ℕ) :
    Integrable (fun ω ↦ (updServ i ω : ℝ) ^ 2) (serviceProb μ γ) := by
  have hint := integrable_sq_geomServiceMeasure hμ
  rw [← map_updServ_serviceProb μ γ i] at hint
  exact (integrable_map_measure
    (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ) ^ 2)).aestronglyMeasurable
    (measurable_updServ i).aemeasurable).mp hint

/-- Mean `E[X_i] = 1 / γ` of request service time `reqServ i` under `serviceProb μ γ`. -/
theorem integral_natCast_reqServ_serviceProb {γ : ℝ} (hγ : IsServiceRate γ) (μ : ℝ) (i : ℕ) :
    ∫ ω, (reqServ i ω : ℝ) ∂(serviceProb μ γ) = 1 / γ := by
  rw [integral_reqServ_serviceProb μ γ i (fun n : ℕ ↦ (n : ℝ)),
    integral_natCast_geomServiceMeasure hγ]

/-- Mean `E[Y_i] = 1 / μ` of status-update service time `updServ i` under `serviceProb μ γ`. -/
theorem integral_natCast_updServ_serviceProb {μ : ℝ} (hμ : IsServiceRate μ) (γ : ℝ) (i : ℕ) :
    ∫ ω, (updServ i ω : ℝ) ∂(serviceProb μ γ) = 1 / μ := by
  rw [integral_updServ_serviceProb μ γ i (fun n : ℕ ↦ (n : ℝ)),
    integral_natCast_geomServiceMeasure hμ]

/-- Second moment `E[X_i^2] = (2 - γ) / γ^2` of `reqServ i` under `serviceProb μ γ`. -/
theorem integral_sq_reqServ_serviceProb {γ : ℝ} (hγ : IsServiceRate γ) (μ : ℝ) (i : ℕ) :
    ∫ ω, (reqServ i ω : ℝ) ^ 2 ∂(serviceProb μ γ) = (2 - γ) / γ ^ 2 := by
  rw [integral_reqServ_serviceProb μ γ i (fun n : ℕ ↦ (n : ℝ) ^ 2),
    integral_sq_geomServiceMeasure hγ]

/-- Second moment `E[Y_i^2] = (2 - μ) / μ^2` of `updServ i` under `serviceProb μ γ`. -/
theorem integral_sq_updServ_serviceProb {μ : ℝ} (hμ : IsServiceRate μ) (γ : ℝ) (i : ℕ) :
    ∫ ω, (updServ i ω : ℝ) ^ 2 ∂(serviceProb μ γ) = (2 - μ) / μ ^ 2 := by
  rw [integral_updServ_serviceProb μ γ i (fun n : ℕ ↦ (n : ℝ) ^ 2),
    integral_sq_geomServiceMeasure hμ]

/-- Integrability of the cross-channel product `X_i * Y_j` under `serviceProb μ γ`. -/
theorem integrable_mul_reqServ_updServ_serviceProb {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) (i j : ℕ) :
    Integrable (fun ω ↦ (reqServ i ω : ℝ) * (updServ j ω : ℝ)) (serviceProb μ γ) := by
  have hprod : Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ))
      ((geomServiceMeasure γ).prod (geomServiceMeasure μ)) :=
    (integrable_natCast_geomServiceMeasure hγ).mul_prod
      (integrable_natCast_geomServiceMeasure hμ)
  rw [← map_reqServ_updServ_serviceProb μ γ i j] at hprod
  exact (integrable_map_measure
    (Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ))).aestronglyMeasurable
    ((measurable_reqServ i).prodMk (measurable_updServ j)).aemeasurable).mp hprod

/-- Factored expectation `E[X_i * Y_j] = E[X_i] * E[Y_j]` under `serviceProb μ γ`. -/
theorem integral_mul_reqServ_updServ_eq_mul (μ γ : ℝ) (i j : ℕ) :
    ∫ ω, (reqServ i ω : ℝ) * (updServ j ω : ℝ) ∂(serviceProb μ γ) =
      (∫ ω, (reqServ i ω : ℝ) ∂(serviceProb μ γ)) *
        (∫ ω, (updServ j ω : ℝ) ∂(serviceProb μ γ)) := by
  rw [integral_reqServ_updServ_serviceProb μ γ i j (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ)),
    integral_prod_mul (fun x : ℕ ↦ (x : ℝ)) (fun y : ℕ ↦ (y : ℝ)),
    ← integral_reqServ_serviceProb μ γ i (fun x : ℕ ↦ (x : ℝ)),
    ← integral_updServ_serviceProb μ γ j (fun y : ℕ ↦ (y : ℝ))]

/-- Closed-form cross-channel expectation `E[X_i * Y_j] = (1 / γ) * (1 / μ)` under
`serviceProb μ γ`. -/
theorem integral_mul_reqServ_updServ_serviceProb {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) (i j : ℕ) :
    ∫ ω, (reqServ i ω : ℝ) * (updServ j ω : ℝ) ∂(serviceProb μ γ) =
      (1 / γ) * (1 / μ) := by
  rw [integral_mul_reqServ_updServ_eq_mul, integral_natCast_reqServ_serviceProb hγ,
    integral_natCast_updServ_serviceProb hμ]

/-! ### Section 3: Zero-Wait-1 Expectations (`E[I_i]`, `E[I_i^2]`, `E[I_i * T_i]`) -/

/-- Integrability of the interarrival time `I_i` under `serviceProb μ γ` for `i ≥ 2`. -/
theorem integrable_interArrival_zwOne {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    {i : ℕ} (hi : 2 ≤ i) :
    Integrable (fun ω ↦ (interArrival (tSampZW1 ω) i : ℝ)) (serviceProb μ γ) := by
  have hfun : (fun ω : ServiceOmega ↦ (interArrival (tSampZW1 ω) i : ℝ)) =
      fun ω ↦ (updServ (i - 1) ω : ℝ) + (reqServ i ω : ℝ) := by
    ext ω
    simp [interArrival_zwOne ω hi]
  rw [hfun]
  exact (integrable_updServ_serviceProb hμ γ (i - 1)).add
    (integrable_reqServ_serviceProb hγ μ i)

/-- Decomposition `E[I_i] = E[Y_{i-1}] + E[X_i]` under the 1-Packet zero-wait policy for
`i ≥ 2`. -/
theorem integral_interArrival_zwOne_eq_add {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) {i : ℕ} (hi : 2 ≤ i) :
    ∫ ω, (interArrival (tSampZW1 ω) i : ℝ) ∂(serviceProb μ γ) =
      (∫ ω, (updServ (i - 1) ω : ℝ) ∂(serviceProb μ γ)) +
        (∫ ω, (reqServ i ω : ℝ) ∂(serviceProb μ γ)) := by
  have hfun : (fun ω : ServiceOmega ↦ (interArrival (tSampZW1 ω) i : ℝ)) =
      fun ω ↦ (updServ (i - 1) ω : ℝ) + (reqServ i ω : ℝ) := by
    ext ω
    simp [interArrival_zwOne ω hi]
  rw [hfun, integral_add (integrable_updServ_serviceProb hμ γ (i - 1))
    (integrable_reqServ_serviceProb hγ μ i)]

/-- Mean interarrival time `E[I_i] = 1 / μ + 1 / γ` under the 1-Packet zero-wait policy for
`i ≥ 2`. -/
theorem integral_interArrival_zwOne {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    {i : ℕ} (hi : 2 ≤ i) :
    ∫ ω, (interArrival (tSampZW1 ω) i : ℝ) ∂(serviceProb μ γ) = 1 / μ + 1 / γ := by
  rw [integral_interArrival_zwOne_eq_add hμ hγ hi,
    integral_natCast_updServ_serviceProb hμ, integral_natCast_reqServ_serviceProb hγ]

/-- Integrability of the squared interarrival time `I_i^2` under `serviceProb μ γ` for `i ≥ 2`. -/
theorem integrable_sq_interArrival_zwOne {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    {i : ℕ} (hi : 2 ≤ i) :
    Integrable (fun ω ↦ (interArrival (tSampZW1 ω) i : ℝ) ^ 2) (serviceProb μ γ) := by
  have hfun : (fun ω : ServiceOmega ↦ (interArrival (tSampZW1 ω) i : ℝ) ^ 2) =
      fun ω ↦ ((updServ (i - 1) ω : ℝ) ^ 2 + (reqServ i ω : ℝ) ^ 2) +
        2 * ((reqServ i ω : ℝ) * (updServ (i - 1) ω : ℝ)) := by
    ext ω
    rw [interArrival_zwOne ω hi]
    push_cast
    ring
  rw [hfun]
  exact ((integrable_sq_updServ_serviceProb hμ γ (i - 1)).add
    (integrable_sq_reqServ_serviceProb hγ μ i)).add
    ((integrable_mul_reqServ_updServ_serviceProb hμ hγ i (i - 1)).const_mul 2)

/-- Moment expansion `E[I_i^2] = E[Y_{i-1}^2] + E[X_i^2] + 2 * E[Y_{i-1}] * E[X_i]` following
from independence of `X_i` and `Y_{i-1}` for `i ≥ 2`. -/
theorem integral_sq_interArrival_zwOne_eq_moments {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) {i : ℕ} (hi : 2 ≤ i) :
    ∫ ω, (interArrival (tSampZW1 ω) i : ℝ) ^ 2 ∂(serviceProb μ γ) =
      (∫ ω, (updServ (i - 1) ω : ℝ) ^ 2 ∂(serviceProb μ γ)) +
        (∫ ω, (reqServ i ω : ℝ) ^ 2 ∂(serviceProb μ γ)) +
        2 * (∫ ω, (updServ (i - 1) ω : ℝ) ∂(serviceProb μ γ)) *
          (∫ ω, (reqServ i ω : ℝ) ∂(serviceProb μ γ)) := by
  have hY2 := integrable_sq_updServ_serviceProb hμ γ (i - 1)
  have hX2 := integrable_sq_reqServ_serviceProb hγ μ i
  have hYX2 : Integrable (fun ω ↦ (updServ (i - 1) ω : ℝ) ^ 2 + (reqServ i ω : ℝ) ^ 2)
      (serviceProb μ γ) := hY2.add hX2
  have hXY := integrable_mul_reqServ_updServ_serviceProb hμ hγ i (i - 1)
  have h2XY : Integrable (fun ω ↦ 2 * ((reqServ i ω : ℝ) * (updServ (i - 1) ω : ℝ)))
      (serviceProb μ γ) := hXY.const_mul 2
  have hfun : (fun ω : ServiceOmega ↦ (interArrival (tSampZW1 ω) i : ℝ) ^ 2) =
      fun ω ↦ ((updServ (i - 1) ω : ℝ) ^ 2 + (reqServ i ω : ℝ) ^ 2) +
        2 * ((reqServ i ω : ℝ) * (updServ (i - 1) ω : ℝ)) := by
    ext ω
    rw [interArrival_zwOne ω hi]
    push_cast
    ring
  rw [hfun, integral_add hYX2 h2XY, integral_add hY2 hX2,
    integral_const_mul, integral_mul_reqServ_updServ_eq_mul]
  ring

/-- Second moment `E[I_i^2] = (2 - μ) / μ^2 + (2 - γ) / γ^2 + 2 / (μ * γ)` under the 1-Packet
zero-wait policy for `i ≥ 2`. -/
theorem integral_sq_interArrival_zwOne {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    {i : ℕ} (hi : 2 ≤ i) :
    ∫ ω, (interArrival (tSampZW1 ω) i : ℝ) ^ 2 ∂(serviceProb μ γ) =
      (2 - μ) / μ ^ 2 + (2 - γ) / γ ^ 2 + 2 / (μ * γ) := by
  rw [integral_sq_interArrival_zwOne_eq_moments hμ hγ hi,
    integral_sq_updServ_serviceProb hμ, integral_sq_reqServ_serviceProb hγ,
    integral_natCast_updServ_serviceProb hμ, integral_natCast_reqServ_serviceProb hγ]
  ring

/-- Integrability of `I_i * T_i` under `serviceProb μ γ` for the 1-Packet zero-wait policy and
`i ≥ 2`. -/
theorem integrable_interArrival_mul_sysTime_zwOne {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) {i : ℕ} (hi : 2 ≤ i) :
    Integrable (fun ω ↦ (interArrival (tSampZW1 ω) i : ℝ) *
      (sysTime (tSampZW1 ω) (tSinkZW1 ω) i : ℝ)) (serviceProb μ γ) := by
  have hij : i ≠ i - 1 := by omega
  have h1 : Integrable (fun q : ℕ × ℕ ↦ (q.1 : ℝ) + (q.2 : ℝ))
      ((geomServiceMeasure γ).prod (geomServiceMeasure μ)) := by
    have hX : Integrable (fun q : ℕ × ℕ ↦ (q.1 : ℝ))
        ((geomServiceMeasure γ).prod (geomServiceMeasure μ)) := by
      simpa [mul_one] using
        (integrable_natCast_geomServiceMeasure hγ).mul_prod (integrable_const (1 : ℝ))
    have hY : Integrable (fun q : ℕ × ℕ ↦ (q.2 : ℝ))
        ((geomServiceMeasure γ).prod (geomServiceMeasure μ)) := by
      simpa [one_mul] using
        (integrable_const (1 : ℝ)).mul_prod (integrable_natCast_geomServiceMeasure hμ)
    exact hX.add hY
  have hprod : Integrable (fun p : (ℕ × ℕ) × ℕ ↦ ((p.1.1 : ℝ) + (p.1.2 : ℝ)) * (p.2 : ℝ))
      (((geomServiceMeasure γ).prod (geomServiceMeasure μ)).prod (geomServiceMeasure μ)) :=
    h1.mul_prod (integrable_natCast_geomServiceMeasure hμ)
  have hassoc : (((geomServiceMeasure γ).prod (geomServiceMeasure μ)).prod
      (geomServiceMeasure μ)).map (MeasurableEquiv.prodAssoc : (ℕ × ℕ) × ℕ ≃ᵐ ℕ × ℕ × ℕ) =
      (geomServiceMeasure γ).prod ((geomServiceMeasure μ).prod (geomServiceMeasure μ)) :=
    Measure.prodAssoc_prod
  have hprod3 : Integrable (fun p : ℕ × ℕ × ℕ ↦ ((p.2.1 : ℝ) + (p.1 : ℝ)) * (p.2.2 : ℝ))
      ((geomServiceMeasure γ).prod ((geomServiceMeasure μ).prod (geomServiceMeasure μ))) := by
    rw [← hassoc, integrable_map_measure
      (Measurable.of_discrete (f := fun p : ℕ × ℕ × ℕ ↦
        ((p.2.1 : ℝ) + (p.1 : ℝ)) * (p.2.2 : ℝ))).aestronglyMeasurable
      MeasurableEquiv.prodAssoc.measurable.aemeasurable]
    convert hprod using 1
    ext ⟨⟨x, y1⟩, y2⟩
    simp [MeasurableEquiv.prodAssoc, add_comm]
  rw [← map_reqServ_updServ_pair_serviceProb μ γ hij] at hprod3
  have hm : Measurable (fun ω : ServiceOmega ↦
      (reqServ i ω, updServ (i - 1) ω, updServ i ω)) :=
    (measurable_reqServ i).prodMk
      ((measurable_updServ (i - 1)).prodMk (measurable_updServ i))
  have hint := (integrable_map_measure
    (Measurable.of_discrete (f := fun p : ℕ × ℕ × ℕ ↦
      ((p.2.1 : ℝ) + (p.1 : ℝ)) * (p.2.2 : ℝ))).aestronglyMeasurable
    hm.aemeasurable).mp hprod3
  refine hint.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hi1 : 1 ≤ i := by omega
  simp [interArrival_zwOne ω hi, sysTime_zwOne ω hi1]

/-- Independence factorization `E[I_i * T_i] = E[Y_i] * E[Y_{i-1} + X_i]` under the 1-Packet
zero-wait policy for `i ≥ 2`. -/
theorem integral_interArrival_mul_sysTime_zwOne_eq_mul (μ γ : ℝ) {i : ℕ} (hi : 2 ≤ i) :
    ∫ ω, (interArrival (tSampZW1 ω) i : ℝ) *
        (sysTime (tSampZW1 ω) (tSinkZW1 ω) i : ℝ) ∂(serviceProb μ γ) =
      (∫ ω, (updServ i ω : ℝ) ∂(serviceProb μ γ)) *
        (∫ ω, ((updServ (i - 1) ω : ℝ) + (reqServ i ω : ℝ)) ∂(serviceProb μ γ)) := by
  have hij : i ≠ i - 1 := by omega
  have hi1 : 1 ≤ i := by omega
  have hfun : (fun ω : ServiceOmega ↦
      (interArrival (tSampZW1 ω) i : ℝ) * (sysTime (tSampZW1 ω) (tSinkZW1 ω) i : ℝ)) =
      fun ω ↦ ((updServ (i - 1) ω : ℝ) + (reqServ i ω : ℝ)) * (updServ i ω : ℝ) := by
    ext ω
    simp [interArrival_zwOne ω hi, sysTime_zwOne ω hi1]
  rw [hfun,
    integral_reqServ_updServ_pair_serviceProb μ γ hij
      (fun p : ℕ × ℕ × ℕ ↦ ((p.2.1 : ℝ) + (p.1 : ℝ)) * (p.2.2 : ℝ))]
  rw [← Measure.prodAssoc_prod,
    integral_map MeasurableEquiv.prodAssoc.measurable.aemeasurable
      (Measurable.of_discrete (f := fun p : ℕ × ℕ × ℕ ↦
        ((p.2.1 : ℝ) + (p.1 : ℝ)) * (p.2.2 : ℝ))).aestronglyMeasurable]
  have hassoc_fun : (fun p : (ℕ × ℕ) × ℕ ↦
      (((MeasurableEquiv.prodAssoc p).2.1 : ℝ) + ((MeasurableEquiv.prodAssoc p).1 : ℝ)) *
        ((MeasurableEquiv.prodAssoc p).2.2 : ℝ)) =
      fun p : (ℕ × ℕ) × ℕ ↦ ((p.1.2 : ℝ) + (p.1.1 : ℝ)) * (p.2 : ℝ) := by
    ext ⟨⟨x, y1⟩, y2⟩
    rfl
  rw [hassoc_fun,
    integral_prod_mul (fun q : ℕ × ℕ ↦ (q.2 : ℝ) + (q.1 : ℝ)) (fun y : ℕ ↦ (y : ℝ)),
    ← integral_reqServ_updServ_serviceProb μ γ i (i - 1)
      (fun q : ℕ × ℕ ↦ (q.2 : ℝ) + (q.1 : ℝ)),
    ← integral_updServ_serviceProb μ γ i (fun y : ℕ ↦ (y : ℝ)), mul_comm]

/-- Closed-form cross-moment `E[I_i * T_i] = (1 / μ) * (1 / μ + 1 / γ)` under the 1-Packet
zero-wait policy for `i ≥ 2`. -/
theorem integral_interArrival_mul_sysTime_zwOne {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) {i : ℕ} (hi : 2 ≤ i) :
    ∫ ω, (interArrival (tSampZW1 ω) i : ℝ) *
        (sysTime (tSampZW1 ω) (tSinkZW1 ω) i : ℝ) ∂(serviceProb μ γ) =
      (1 / μ) * (1 / μ + 1 / γ) := by
  rw [integral_interArrival_mul_sysTime_zwOne_eq_mul μ γ hi,
    integral_add (integrable_updServ_serviceProb hμ γ (i - 1))
      (integrable_reqServ_serviceProb hγ μ i),
    integral_natCast_updServ_serviceProb hμ,
    integral_natCast_updServ_serviceProb hμ,
    integral_natCast_reqServ_serviceProb hγ]

/-! ### Section 4: Closed-Form Zero-Wait-1 Average AoI -/

/-- Stationary average Age of Information `\Delta^{\ZWone} = 2 / μ + μ / (γ * (μ + γ)) - 1` under
the 1-Packet zero-wait policy. -/
noncomputable def zwOneAvgAoI (μ γ : ℝ) : ℝ :=
  2 / μ + μ / (γ * (μ + γ)) - 1

theorem zwOneAvgAoI_def (μ γ : ℝ) :
    zwOneAvgAoI μ γ = 2 / μ + μ / (γ * (μ + γ)) - 1 := by
  rfl

/-- Combined rational expression for `zwOneAvgAoI μ γ` over common denominator
`μ * γ * (μ + γ)`. -/
theorem zwOneAvgAoI_eq_div {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) :
    zwOneAvgAoI μ γ = ((2 - μ) * γ * (γ + μ) + μ ^ 2) / (μ * γ * (μ + γ)) := by
  have hμ0 : μ ≠ 0 := hμ.ne_zero
  have hγ0 : γ ≠ 0 := hγ.ne_zero
  have hsum : μ + γ ≠ 0 := by linarith [hμ.pos, hγ.pos]
  rw [zwOneAvgAoI_def]
  field_simp
  ring

/-- For valid service rates `(μ, γ) ∈ (0, 1]^2`, `zwOneAvgAoI μ γ > 1`. -/
theorem one_lt_zwOneAvgAoI {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) :
    1 < zwOneAvgAoI μ γ := by
  have hμ_pos : 0 < μ := hμ.pos
  have hγ_pos : 0 < γ := hγ.pos
  have h2μ : 2 ≤ 2 / μ := by
    rw [le_div_iff₀ hμ_pos]
    linarith [hμ.le_one]
  have hfrac : 0 < μ / (γ * (μ + γ)) := by positivity
  rw [zwOneAvgAoI_def]
  linarith

/-- Stationary ergodic average AoI under the 1-Packet zero-wait policy: substituting the genuine
`serviceProb μ γ` moments `E[I_i]`, `E[I_i^2]`, and `E[I_i * T_i]` (`i ≥ 2`) into `ergodicAvgAoI`
yields `zwOneAvgAoI μ γ = 2 / μ + μ / (γ * (μ + γ)) - 1`. -/
theorem ergodicAvgAoI_zwOne {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    {i : ℕ} (hi : 2 ≤ i) :
    ergodicAvgAoI
      (∫ ω, (interArrival (tSampZW1 ω) i : ℝ) ∂(serviceProb μ γ))
      (∫ ω, (interArrival (tSampZW1 ω) i : ℝ) ^ 2 ∂(serviceProb μ γ))
      (∫ ω, (interArrival (tSampZW1 ω) i : ℝ) *
        (sysTime (tSampZW1 ω) (tSinkZW1 ω) i : ℝ) ∂(serviceProb μ γ)) =
      zwOneAvgAoI μ γ := by
  have hμ0 : μ ≠ 0 := hμ.ne_zero
  have hγ0 : γ ≠ 0 := hγ.ne_zero
  have hsum : μ + γ ≠ 0 := by linarith [hμ.pos, hγ.pos]
  have hsum' : γ + μ ≠ 0 := by linarith [hμ.pos, hγ.pos]
  rw [integral_interArrival_zwOne hμ hγ hi,
    integral_sq_interArrival_zwOne hμ hγ hi,
    integral_interArrival_mul_sysTime_zwOne hμ hγ hi,
    ergodicAvgAoI_def, zwOneAvgAoI_def]
  field_simp
  ring

/-- Expected inscribed trapezoid area `E[Q^+_i] = (1 / 2) * E[I_i^2] + E[I_i * T_i]` under the
1-Packet zero-wait policy for `i ≥ 2`. -/
theorem integral_trapQ_zwOne {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    {i : ℕ} (hi : 2 ≤ i) :
    ∫ ω, trapQ (tSampZW1 ω) (tSinkZW1 ω) i ∂(serviceProb μ γ) =
      (1 / 2 : ℝ) * (∫ ω, (interArrival (tSampZW1 ω) i : ℝ) ^ 2 ∂(serviceProb μ γ)) +
        (∫ ω, (interArrival (tSampZW1 ω) i : ℝ) *
          (sysTime (tSampZW1 ω) (tSinkZW1 ω) i : ℝ) ∂(serviceProb μ γ)) := by
  have hfun : (fun ω : ServiceOmega ↦ trapQ (tSampZW1 ω) (tSinkZW1 ω) i) =
      fun ω ↦ (1 / 2 : ℝ) * (interArrival (tSampZW1 ω) i : ℝ) ^ 2 +
        (interArrival (tSampZW1 ω) i : ℝ) * (sysTime (tSampZW1 ω) (tSinkZW1 ω) i : ℝ) := by
    ext ω
    exact trapQ_eq (tSampZW1 ω) (tSinkZW1 ω) i
  rw [hfun, integral_add ((integrable_sq_interArrival_zwOne hμ hγ hi).const_mul (1 / 2))
    (integrable_interArrival_mul_sysTime_zwOne hμ hγ hi), integral_const_mul]

/-- Sample-path ergodic AoI convergence for the 1-Packet zero-wait policy: on any positive-service
sample path `ω` whose empirical packet arrival rate, empirical inscribed-trapezoid average, and
boundary terms satisfy the ergodic limits matching `serviceProb μ γ`, the finite-horizon average
AoI `timeAvgAoI (tSampZW1 ω) (tSinkZW1 ω) τ` converges to `zwOneAvgAoI μ γ` as `τ → ∞`. -/
theorem tendsto_timeAvgAoI_zwOne {ω : ServiceOmega} {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) {i : ℕ} (hi : 2 ≤ i)
    (hX : ∀ k, 1 ≤ reqServ k ω) (hY : ∀ k, 1 ≤ updServ k ω)
    (hrate : Tendsto (fun τ : ℕ ↦ ((latestPacket (tSinkZW1 ω) τ : ℝ) - 1) / (τ : ℝ))
      atTop (nhds (1 / ∫ ω', (interArrival (tSampZW1 ω') i : ℝ) ∂(serviceProb μ γ))))
    (htrap : Tendsto (fun τ : ℕ ↦ (1 / ((latestPacket (tSinkZW1 ω) τ : ℝ) - 1)) *
        ∑ k ∈ Finset.Icc 2 (latestPacket (tSinkZW1 ω) τ), trapQ (tSampZW1 ω) (tSinkZW1 ω) k)
      atTop (nhds (∫ ω', trapQ (tSampZW1 ω') (tSinkZW1 ω') i ∂(serviceProb μ γ))))
    (hbdry : Tendsto (fun τ : ℕ ↦
        (trapUnder (tSampZW1 ω) (tSinkZW1 ω) + trapOver (tSampZW1 ω) (tSinkZW1 ω) τ) / (τ : ℝ))
      atTop (nhds 0)) :
    Tendsto (timeAvgAoI (tSampZW1 ω) (tSinkZW1 ω)) atTop (nhds (zwOneAvgAoI μ γ)) := by
  have hmean_pos : 0 < ∫ ω', (interArrival (tSampZW1 ω') i : ℝ) ∂(serviceProb μ γ) := by
    rw [integral_interArrival_zwOne hμ hγ hi]
    have := hμ.pos
    have := hγ.pos
    positivity
  rw [integral_trapQ_zwOne hμ hγ hi] at htrap
  rw [← ergodicAvgAoI_zwOne hμ hγ hi]
  exact tendsto_timeAvgAoI_of_ergodic (isValidUpdateSchedule_zwOne hX hY) hmean_pos
    hrate htrap hbdry

end Papers.arxiv_2208_06177
