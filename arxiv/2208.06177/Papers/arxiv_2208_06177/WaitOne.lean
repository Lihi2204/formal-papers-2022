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
# Single-Packet Waiting Policy (`Wait-1`): Moments and Average AoI

This module formalizes Section V-C and Appendices C–E of `arXiv:2208.06177v1` under standard Lean
axioms: sample-path timestamps (`tSampWait1`, `tSinkWait1`) for general deterministic waiting
functions `Z_i = f(Y_{i-1})` and the threshold rule `Z_i = (β - Y_{i-1})^+` (`waitOneThreshold`,
`waitOneWait`), finite arithmetico-geometric series identities, exact waiting-time moments
`E[Z_i]`, `E[Z_i Y_{i-1}]`, `E[Z_i^2]` on `(ServiceOmega, serviceProb μ γ)`, interarrival and
system-time moments, and the closed-form stationary average AoI `waitOneAvgAoI μ γ β`.

## Main declarations

* `Papers.«arxiv-2208.06177».tSampWait1`, `tSinkWait1`, `waitOneThreshold`, `waitOneWait`:
  waiting-policy sample-path timestamps and threshold waiting rule.
* `Papers.«arxiv-2208.06177».isValidUpdateSchedule_waitOne`, `ae_isValidUpdateSchedule_waitOne`,
  `interArrival_waitOneThreshold`, `sysTime_waitOneThreshold`: schedule validity and interval laws.
* `Papers.«arxiv-2208.06177».sum_Icc_pow_eq`, `sum_Icc_mul_pow_eq`, `sum_Icc_sq_mul_pow_eq`:
  finite arithmetico-geometric series identities.
* `Papers.«arxiv-2208.06177».integral_waitOneWait`, `integral_waitOneWait_mul_updServ`,
  `integral_waitOneWait_sq`: threshold waiting-time moments `E[Z_i]`, `E[Z_i Y_{i-1}]`, `E[Z_i^2]`.
* `Papers.«arxiv-2208.06177».integral_interArrival_waitOne`, `integral_interArrival_waitOne_sq`,
  `integral_interArrival_mul_sysTime_waitOne`: interarrival and cross-moment expectations.
* `Papers.«arxiv-2208.06177».waitOneAvgAoI`, `ergodicAvgAoI_waitOne`, `tendsto_timeAvgAoI_waitOne`:
  closed-form stationary average AoI and ergodic limit bridge.

## Source correspondence

* Section V-C, `main.tex:828, 853, 904`: `tSampWait1`, `tSinkWait1`,
  `isValidUpdateSchedule_waitOne`, `ae_isValidUpdateSchedule_waitOne`,
  `interArrival_waitOneThreshold`, `sysTime_waitOneThreshold`.
* Section V-C, `\label{threshold-f}` & `\label{remark_beta_policy}`: `waitOneThreshold`,
  `cast_waitOneThreshold`, `waitOneThreshold_pos_iff`, `waitOneThreshold_one_of_one_le`,
  `monotone_waitOneThreshold_left`, `antitone_waitOneThreshold_right`, `tSampWait1_threshold_one`,
  `tSinkWait1_threshold_one`, `waitOneWait`.
* Appendix C–E, `\label{series_alpha_j_low}`, `\label{series_j_alpha_j_low}`,
  `\label{series_j2_alpha_j_low}`: `sum_Icc_pow_eq`, `sum_Icc_mul_pow_eq`, `sum_Icc_sq_mul_pow_eq`.
* Section V-C & Appendix C–E, `\label{lemma_EZ}`, `\label{lemma_EZY}`, `\label{lemma_EZ2}`:
  `integral_waitOneWait`, `integral_waitOneWait_mul_updServ`, `integral_waitOneWait_sq`.
* Section V-C, `\label{I_Z_1_Wait1}`, `\label{I-2_Z_1_Wait1}`, `\label{C_Z_1_Wait1}`:
  `integral_interArrival_waitOne`, `integral_interArrival_waitOne_sq`,
  `integral_interArrival_mul_sysTime_waitOne`.
* Section V-C, `\label{Age_Wait-1}`, `\label{eq_Wait1_beta}`: `waitOneAvgAoI`, `waitOneDenom_pos`,
  `ergodicAvgAoI_waitOne`, `tendsto_timeAvgAoI_waitOne`, `waitOneAvgAoI_one`.
-/

public section

namespace Papers.arxiv_2208_06177

open Filter Finset MeasureTheory ProbabilityTheory Set Topology

/-! ### Section 1: Sample-Path Schedule & Threshold Waiting Function -/

/-- Sampler generation timestamp `t'_i` under the single-packet waiting policy with waiting
function `f : ℕ → ℕ`, assigning wait `f(Y_j)` after reception of packet `j ≥ 1`. -/
def tSampWait1 (f : ℕ → ℕ) (ω : ServiceOmega) : ℕ → ℕ
  | 0 => 0
  | 1 => reqServ 1 ω
  | j + 2 =>
    tSampWait1 f ω (j + 1) + updServ (j + 1) ω + f (updServ (j + 1) ω) + reqServ (j + 2) ω

/-- Sink reception timestamp `t_i` under the single-packet waiting policy with waiting function
`f : ℕ → ℕ`. -/
def tSinkWait1 (f : ℕ → ℕ) (ω : ServiceOmega) : ℕ → ℕ
  | 0 => 0
  | i + 1 => tSampWait1 f ω (i + 1) + updServ (i + 1) ω

@[simp]
theorem tSampWait1_zero (f : ℕ → ℕ) (ω : ServiceOmega) : tSampWait1 f ω 0 = 0 := by rfl

@[simp]
theorem tSinkWait1_zero (f : ℕ → ℕ) (ω : ServiceOmega) : tSinkWait1 f ω 0 = 0 := by rfl

@[simp]
theorem tSampWait1_one (f : ℕ → ℕ) (ω : ServiceOmega) : tSampWait1 f ω 1 = reqServ 1 ω := by rfl

@[simp]
theorem tSinkWait1_succ (f : ℕ → ℕ) (ω : ServiceOmega) (j : ℕ) :
    tSinkWait1 f ω (j + 1) = tSampWait1 f ω (j + 1) + updServ (j + 1) ω := by rfl

theorem tSinkWait1_one (f : ℕ → ℕ) (ω : ServiceOmega) :
    tSinkWait1 f ω 1 = reqServ 1 ω + updServ 1 ω := by rfl

theorem tSampWait1_add_two (f : ℕ → ℕ) (ω : ServiceOmega) (j : ℕ) :
    tSampWait1 f ω (j + 2) =
      tSinkWait1 f ω (j + 1) + f (updServ (j + 1) ω) + reqServ (j + 2) ω := by rfl

/-- Recursive generation timestamp formula `t'_{j+1} = t_j + f(Y_j) + X_{j+1}` for `j ≥ 1`. -/
theorem tSampWait1_succ (f : ℕ → ℕ) (ω : ServiceOmega) {j : ℕ} (hj : 1 ≤ j) :
    tSampWait1 f ω (j + 1) = tSinkWait1 f ω j + f (updServ j ω) + reqServ (j + 1) ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj; rfl

/-- Sink reception timestamp formula `t_i = t'_i + Y_i` for `i ≥ 1`. -/
theorem tSinkWait1_of_one_le (f : ℕ → ℕ) (ω : ServiceOmega) {i : ℕ} (hi : 1 ≤ i) :
    tSinkWait1 f ω i = tSampWait1 f ω i + updServ i ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; rfl

/-- Threshold waiting function `f_β(y) = (β - y)^+` for threshold `β` and service time `y`. -/
def waitOneThreshold (β y : ℕ) : ℕ := β - y

theorem waitOneThreshold_def (β y : ℕ) : waitOneThreshold β y = β - y := by rfl

@[simp]
theorem waitOneThreshold_zero_left (y : ℕ) : waitOneThreshold 0 y = 0 := by
  simp [waitOneThreshold_def]

@[simp]
theorem waitOneThreshold_zero_right (β : ℕ) : waitOneThreshold β 0 = β := by
  simp [waitOneThreshold_def]

@[simp]
theorem waitOneThreshold_self (β : ℕ) : waitOneThreshold β β = 0 := by
  simp [waitOneThreshold_def]

/-- Real positive-part bridge `((waitOneThreshold β y : ℕ) : ℝ) = max ((β : ℝ) - y) 0`. -/
theorem cast_waitOneThreshold (β y : ℕ) :
    ((waitOneThreshold β y : ℕ) : ℝ) = max ((β : ℝ) - (y : ℝ)) 0 := by
  rw [waitOneThreshold_def]
  rcases le_or_gt y β with hle | hgt
  · rw [Nat.cast_sub hle, max_eq_left]
    have : (y : ℝ) ≤ (β : ℝ) := by exact_mod_cast hle
    linarith
  · rw [Nat.sub_eq_zero_of_le hgt.le, Nat.cast_zero, eq_comm, max_eq_right]
    have : (β : ℝ) < (y : ℝ) := by exact_mod_cast hgt
    linarith

@[simp]
theorem waitOneThreshold_pos_iff {β y : ℕ} : 0 < waitOneThreshold β y ↔ y < β := by
  rw [waitOneThreshold_def]; omega

@[simp]
theorem waitOneThreshold_eq_zero_iff {β y : ℕ} : waitOneThreshold β y = 0 ↔ β ≤ y := by
  rw [waitOneThreshold_def]; omega

theorem waitOneThreshold_of_lt {β y : ℕ} (h : y < β) : waitOneThreshold β y = β - y :=
  let _ := h; rfl

theorem waitOneThreshold_of_le {β y : ℕ} (h : β ≤ y) : waitOneThreshold β y = 0 :=
  waitOneThreshold_eq_zero_iff.mpr h

/-- At threshold `β = 1`, waiting vanishes for every positive service time `y ≥ 1`. -/
theorem waitOneThreshold_one_of_one_le {y : ℕ} (hy : 1 ≤ y) : waitOneThreshold 1 y = 0 :=
  waitOneThreshold_of_le hy

theorem waitOneThreshold_le (β y : ℕ) : waitOneThreshold β y ≤ β := by
  rw [waitOneThreshold_def]; exact Nat.sub_le β y

theorem monotone_waitOneThreshold_left (y : ℕ) : Monotone (fun β ↦ waitOneThreshold β y) := by
  intro β₁ β₂ hβ; simp only [waitOneThreshold_def]; omega

theorem antitone_waitOneThreshold_right (β : ℕ) : Antitone (waitOneThreshold β) := by
  intro y₁ y₂ hy; simp only [waitOneThreshold_def]; omega

/-- Waiting time `Z_i = (β - Y_{i-1})^+` assigned before request message `i`. -/
def waitOneWait (β i : ℕ) (ω : ServiceOmega) : ℕ :=
  waitOneThreshold β (updServ (i - 1) ω)

theorem waitOneWait_def (β i : ℕ) (ω : ServiceOmega) :
    waitOneWait β i ω = waitOneThreshold β (updServ (i - 1) ω) := by rfl

@[simp]
theorem waitOneWait_zero_left (i : ℕ) (ω : ServiceOmega) : waitOneWait 0 i ω = 0 := by
  simp [waitOneWait_def]

theorem waitOneWait_le (β i : ℕ) (ω : ServiceOmega) : waitOneWait β i ω ≤ β :=
  waitOneThreshold_le β (updServ (i - 1) ω)

/-- Real positive-part representation `(Z_i : ℝ) = max (β - Y_{i-1}) 0`. -/
theorem cast_waitOneWait (β i : ℕ) (ω : ServiceOmega) :
    (waitOneWait β i ω : ℝ) = max ((β : ℝ) - (updServ (i - 1) ω : ℝ)) 0 :=
  cast_waitOneThreshold β (updServ (i - 1) ω)

theorem waitOneWait_one_of_one_le {i : ℕ} {ω : ServiceOmega} (hy : 1 ≤ updServ (i - 1) ω) :
    waitOneWait 1 i ω = 0 :=
  waitOneThreshold_one_of_one_le hy

theorem measurable_waitOneWait (β i : ℕ) : Measurable (waitOneWait β i) :=
  (Measurable.of_discrete (f := waitOneThreshold β)).comp (measurable_updServ (i - 1))

/-- At `β = 1`, threshold waiting coincides sample-path-wise with zero waiting on `{Y_k ≥ 1}`. -/
theorem tSampWait1_threshold_one {ω : ServiceOmega} (hupd : ∀ k, 1 ≤ updServ k ω) (i : ℕ) :
    tSampWait1 (waitOneThreshold 1) ω i = tSampWait1 (fun _ ↦ 0) ω i := by
  induction i with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ k =>
      simp only [tSampWait1_add_two, tSinkWait1_succ, ih,
        waitOneThreshold_one_of_one_le (hupd (k + 1))]

/-- Sink reception timestamps at `β = 1` coincide with zero waiting on `{Y_k ≥ 1}`. -/
theorem tSinkWait1_threshold_one {ω : ServiceOmega} (hupd : ∀ k, 1 ≤ updServ k ω) (i : ℕ) :
    tSinkWait1 (waitOneThreshold 1) ω i = tSinkWait1 (fun _ ↦ 0) ω i := by
  cases i with
  | zero => rfl
  | succ k => simp [tSampWait1_threshold_one hupd (k + 1)]

theorem strictMono_tSampWait1 (f : ℕ → ℕ) {ω : ServiceOmega}
    (hreq : ∀ k, 1 ≤ reqServ k ω) (hupd : ∀ k, 1 ≤ updServ k ω) :
    StrictMono (tSampWait1 f ω) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  cases n with
  | zero => change 0 < reqServ 1 ω; exact hreq 1
  | succ j =>
    have h1 := hupd (j + 1); have h2 := hreq (j + 2)
    change tSampWait1 f ω (j + 1) < tSampWait1 f ω (j + 2)
    rw [tSampWait1_add_two, tSinkWait1_succ]; omega

/-- Every waiting function `f : ℕ → ℕ` yields a valid update schedule for service times `≥ 1`. -/
theorem isValidUpdateSchedule_waitOne (f : ℕ → ℕ) {ω : ServiceOmega}
    (hreq : ∀ k, 1 ≤ reqServ k ω) (hupd : ∀ k, 1 ≤ updServ k ω) :
    IsValidUpdateSchedule (tSampWait1 f ω) (tSinkWait1 f ω) := by
  rw [isValidUpdateSchedule_iff]
  refine ⟨rfl, rfl, strictMono_nat_of_lt_succ fun n ↦ ?_, fun i ↦ ?_,
    (strictMono_tSampWait1 f hreq hupd).monotone⟩
  · cases n with
    | zero => have h1 := hreq 1; have h2 := hupd 1; change 0 < reqServ 1 ω + updServ 1 ω; omega
    | succ j =>
      have h2 := hupd (j + 2)
      change tSinkWait1 f ω (j + 1) < tSampWait1 f ω (j + 2) + updServ (j + 2) ω
      rw [tSampWait1_add_two]; omega
  · cases i with
    | zero => simp
    | succ j => rw [tSinkWait1_succ]; exact Nat.le_add_right _ _

/-- Almost-sure schedule validity of `(tSampWait1 f ω, tSinkWait1 f ω)` on `serviceProb μ γ`. -/
theorem ae_isValidUpdateSchedule_waitOne (μ γ : ℝ) (f : ℕ → ℕ) :
    ∀ᵐ ω ∂(serviceProb μ γ), IsValidUpdateSchedule (tSampWait1 f ω) (tSinkWait1 f ω) := by
  filter_upwards [ae_one_le_reqServ μ γ, ae_one_le_updServ μ γ] with ω hreq hupd
  exact isValidUpdateSchedule_waitOne f hreq hupd

/-- Sample-path interarrival identity `I_i = Y_{i-1} + f(Y_{i-1}) + X_i` for `i ≥ 2`. -/
theorem interArrival_waitOne (f : ℕ → ℕ) (ω : ServiceOmega) {i : ℕ} (hi : 2 ≤ i) :
    interArrival (tSampWait1 f ω) i =
      updServ (i - 1) ω + f (updServ (i - 1) ω) + reqServ i ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [interArrival_def, tSampWait1_add_two, tSinkWait1_succ]
  change (tSampWait1 f ω (k + 1) + updServ (k + 1) ω + f (updServ (k + 1) ω) +
      reqServ (k + 2) ω) - tSampWait1 f ω (k + 1) =
    updServ (k + 1) ω + f (updServ (k + 1) ω) + reqServ (k + 2) ω
  omega

/-- Sample-path interarrival identity `I_i = Y_{i-1} + Z_i + X_i` for `i ≥ 2`. -/
theorem interArrival_waitOneThreshold (β : ℕ) (ω : ServiceOmega) {i : ℕ} (hi : 2 ≤ i) :
    interArrival (tSampWait1 (waitOneThreshold β) ω) i =
      updServ (i - 1) ω + waitOneWait β i ω + reqServ i ω := by
  rw [interArrival_waitOne (waitOneThreshold β) ω hi, waitOneWait_def]

/-- Sample-path system-time identity `T_i = Y_i` for `i ≥ 1`. -/
theorem sysTime_waitOne (f : ℕ → ℕ) (ω : ServiceOmega) {i : ℕ} (hi : 1 ≤ i) :
    sysTime (tSampWait1 f ω) (tSinkWait1 f ω) i = updServ i ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [sysTime_def, tSinkWait1_succ]; omega

/-- Sample-path system-time identity `T_i = Y_i` for `i ≥ 2` under threshold waiting. -/
theorem sysTime_waitOneThreshold (β : ℕ) (ω : ServiceOmega) {i : ℕ} (hi : 2 ≤ i) :
    sysTime (tSampWait1 (waitOneThreshold β) ω) (tSinkWait1 (waitOneThreshold β) ω) i =
      updServ i ω :=
  sysTime_waitOne (waitOneThreshold β) ω (by omega)

/-! ### Section 2: Finite Arithmetico-Geometric Series Identities -/

private lemma Icc_one_succ (m : ℕ) : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-- Finite geometric series `∑_{j=1}^m α^j = α (1 - α^m) / (1 - α)` for `α ≠ 1`. -/
theorem sum_Icc_pow_eq {α : ℝ} (hα : α ≠ 1) (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, α ^ j) = α * (1 - α ^ m) / (1 - α) := by
  have hsub : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  induction m with
  | zero => simp
  | succ k ih => rw [Icc_one_succ, Finset.sum_insert (by simp), ih]; field_simp [hsub]; ring

/-- First-order arithmetico-geometric series
`∑_{j=1}^m j α^j = α (1 - α^m (1 + m (1 - α))) / (1 - α)^2` for `α ≠ 1`. -/
theorem sum_Icc_mul_pow_eq {α : ℝ} (hα : α ≠ 1) (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, (j : ℝ) * α ^ j) =
      α * (1 - α ^ m * (1 + (m : ℝ) * (1 - α))) / (1 - α) ^ 2 := by
  have hsub : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp), ih]; push_cast; field_simp [hsub]; ring

/-- Second-order arithmetico-geometric finite series over `{1, ..., m}` for `α ≠ 1`. -/
theorem sum_Icc_sq_mul_pow_eq {α : ℝ} (hα : α ≠ 1) (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ 2 * α ^ j) =
      (α ^ 2 + α + α ^ (m + 2) * (2 * (m : ℝ) ^ 2 + 2 * (m : ℝ) - 1)) / (1 - α) ^ 3 -
        α ^ (m + 1) * (((m : ℝ) + 1) ^ 2 + (m : ℝ) ^ 2 * α ^ 2) / (1 - α) ^ 3 := by
  have hsub : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  induction m with
  | zero =>
    have hemp : Finset.Icc 1 0 = ∅ := by simp
    rw [hemp, Finset.sum_empty]; push_cast; field_simp [hsub]; ring
  | succ k ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp), ih]; push_cast; field_simp [hsub]; ring

private lemma sum_Icc_pow_pred {α : ℝ} (hα : α ≠ 1) (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, α ^ (j - 1)) = (1 - α ^ m) / (1 - α) := by
  have hsub : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  induction m with
  | zero => simp
  | succ k ih => rw [Icc_one_succ, Finset.sum_insert (by simp), ih]; simp; field_simp [hsub]; ring

private lemma sum_Icc_mul_pow_pred {α : ℝ} (hα : α ≠ 1) (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, (j : ℝ) * α ^ (j - 1)) =
      (1 - α ^ m * (1 + (m : ℝ) * (1 - α))) / (1 - α) ^ 2 := by
  have hsub : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp), ih]
    simp only [Nat.add_sub_cancel]; push_cast; field_simp [hsub]; ring

private lemma sum_Icc_sq_mul_pow_pred {α : ℝ} (hα : α ≠ 1) (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ 2 * α ^ (j - 1)) =
      (α + 1 + α ^ (m + 1) * (2 * (m : ℝ) ^ 2 + 2 * (m : ℝ) - 1) -
        α ^ m * (((m : ℝ) + 1) ^ 2 + (m : ℝ) ^ 2 * α ^ 2)) / (1 - α) ^ 3 := by
  have hsub : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  induction m with
  | zero =>
    have hemp : Finset.Icc 1 0 = ∅ := by simp
    rw [hemp, Finset.sum_empty]; push_cast; field_simp [hsub]; ring
  | succ k ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp), ih]
    simp only [Nat.add_sub_cancel]; push_cast; field_simp [hsub]; ring

/-! ### Section 3: Waiting-Time Moments on `(ServiceOmega, serviceProb μ γ)` -/

private lemma integral_updServ_eq_sum_Icc {μ : ℝ} (hμ : IsServiceRate μ) (γ : ℝ) (k m : ℕ)
    {g : ℕ → ℝ} (hg : ∀ j, m + 1 ≤ j → g j = 0) :
    ∫ ω, g (updServ k ω) ∂(serviceProb μ γ) =
      ∑ j ∈ Finset.Icc 1 m, (1 - μ) ^ (j - 1) * μ * g j := by
  rw [integral_updServ_serviceProb μ γ k g, integral_geomServiceMeasure hμ g,
    tsum_eq_sum (s := Finset.range m)]
  · refine Finset.sum_bij (fun n _ ↦ n + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_ (fun _ _ ↦ by simp)
    · intro n hn; simp only [Finset.mem_range, Finset.mem_Icc] at hn ⊢; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro n hn; simp only [Finset.mem_range, not_lt] at hn
    rw [hg (n + 1) (Nat.add_le_add_right hn 1), mul_zero]

/-- Mean waiting time `E[Z_i] = (β μ + (1 - μ)^β - 1) / μ` for `β ≥ 1` and `μ ∈ (0, 1]`. -/
theorem integral_waitOneWait {μ : ℝ} (hμ : IsServiceRate μ) (γ : ℝ) {β : ℕ} (hβ : 1 ≤ β)
    (i : ℕ) :
    ∫ ω, (waitOneWait β i ω : ℝ) ∂(serviceProb μ γ) =
      ((β : ℝ) * μ + (1 - μ) ^ β - 1) / μ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hβ
  have hfun : (fun ω : ServiceOmega ↦ (waitOneWait (m + 1) i ω : ℝ)) =
      fun ω ↦ (waitOneThreshold (m + 1) (updServ (i - 1) ω) : ℝ) := by
    ext ω; rw [waitOneWait_def]
  rw [hfun, integral_updServ_eq_sum_Icc hμ γ (i - 1) m
    (g := fun j : ℕ ↦ (waitOneThreshold (m + 1) j : ℝ))
    (fun j hj ↦ by rw [waitOneThreshold_of_le hj, Nat.cast_zero])]
  have hcongr : (∑ j ∈ Finset.Icc 1 m,
        (1 - μ) ^ (j - 1) * μ * (waitOneThreshold (m + 1) j : ℝ)) =
      (((m : ℝ) + 1) * μ) * (∑ j ∈ Finset.Icc 1 m, (1 - μ) ^ (j - 1)) -
        μ * (∑ j ∈ Finset.Icc 1 m, (j : ℝ) * (1 - μ) ^ (j - 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    rw [waitOneThreshold_def, Nat.cast_sub (by omega : j ≤ m + 1)]; push_cast; ring
  rw [hcongr, sum_Icc_pow_pred hμ.sub_lt_one.ne m, sum_Icc_mul_pow_pred hμ.sub_lt_one.ne m]
  have h1 : 1 - (1 - μ) = μ := by ring
  have hμ0 : μ ≠ 0 := hμ.ne_zero
  rw [h1]; push_cast; field_simp [hμ0]; ring

/-- Cross-moment `E[Z_i Y_{i-1}] = (μ + β μ + (1 - μ)^β (2 - μ + β μ) - 2) / μ^2` for `β ≥ 1`. -/
theorem integral_waitOneWait_mul_updServ {μ : ℝ} (hμ : IsServiceRate μ) (γ : ℝ) {β : ℕ}
    (hβ : 1 ≤ β) (i : ℕ) :
    ∫ ω, (waitOneWait β i ω : ℝ) * (updServ (i - 1) ω : ℝ) ∂(serviceProb μ γ) =
      (μ + (β : ℝ) * μ + (1 - μ) ^ β * (2 - μ + (β : ℝ) * μ) - 2) / μ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hβ
  have hfun : (fun ω : ServiceOmega ↦
        (waitOneWait (m + 1) i ω : ℝ) * (updServ (i - 1) ω : ℝ)) =
      fun ω ↦ (waitOneThreshold (m + 1) (updServ (i - 1) ω) : ℝ) * (updServ (i - 1) ω : ℝ) := by
    ext ω; rw [waitOneWait_def]
  rw [hfun, integral_updServ_eq_sum_Icc hμ γ (i - 1) m
    (g := fun j : ℕ ↦ (waitOneThreshold (m + 1) j : ℝ) * (j : ℝ))
    (fun j hj ↦ by rw [waitOneThreshold_of_le hj, Nat.cast_zero, zero_mul])]
  have hcongr : (∑ j ∈ Finset.Icc 1 m,
        (1 - μ) ^ (j - 1) * μ * ((waitOneThreshold (m + 1) j : ℝ) * (j : ℝ))) =
      (((m : ℝ) + 1) * μ) * (∑ j ∈ Finset.Icc 1 m, (j : ℝ) * (1 - μ) ^ (j - 1)) -
        μ * (∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ 2 * (1 - μ) ^ (j - 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    rw [waitOneThreshold_def, Nat.cast_sub (by omega : j ≤ m + 1)]; push_cast; ring
  rw [hcongr, sum_Icc_mul_pow_pred hμ.sub_lt_one.ne m,
    sum_Icc_sq_mul_pow_pred hμ.sub_lt_one.ne m]
  have h1 : 1 - (1 - μ) = μ := by ring
  have hμ0 : μ ≠ 0 := hμ.ne_zero
  rw [h1]; push_cast; field_simp [hμ0]; ring

/-- Second moment `E[Z_i^2] = -(μ + 2 β μ + (1 - μ)^β (2 - μ) - β^2 μ^2 - 2) / μ^2` for `β ≥ 1`. -/
theorem integral_waitOneWait_sq {μ : ℝ} (hμ : IsServiceRate μ) (γ : ℝ) {β : ℕ} (hβ : 1 ≤ β)
    (i : ℕ) :
    ∫ ω, (waitOneWait β i ω : ℝ) ^ 2 ∂(serviceProb μ γ) =
      -(μ + 2 * (β : ℝ) * μ + (1 - μ) ^ β * (2 - μ) - (β : ℝ) ^ 2 * μ ^ 2 - 2) / μ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hβ
  have hfun : (fun ω : ServiceOmega ↦ (waitOneWait (m + 1) i ω : ℝ) ^ 2) =
      fun ω ↦ (waitOneThreshold (m + 1) (updServ (i - 1) ω) : ℝ) ^ 2 := by
    ext ω; rw [waitOneWait_def]
  rw [hfun, integral_updServ_eq_sum_Icc hμ γ (i - 1) m
    (g := fun j : ℕ ↦ (waitOneThreshold (m + 1) j : ℝ) ^ 2)
    (fun j hj ↦ by rw [waitOneThreshold_of_le hj, Nat.cast_zero, sq, zero_mul])]
  have hcongr : (∑ j ∈ Finset.Icc 1 m,
        (1 - μ) ^ (j - 1) * μ * (waitOneThreshold (m + 1) j : ℝ) ^ 2) =
      (((m : ℝ) + 1) ^ 2 * μ) * (∑ j ∈ Finset.Icc 1 m, (1 - μ) ^ (j - 1)) -
        (2 * ((m : ℝ) + 1) * μ) * (∑ j ∈ Finset.Icc 1 m, (j : ℝ) * (1 - μ) ^ (j - 1)) +
        μ * (∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ 2 * (1 - μ) ^ (j - 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    rw [waitOneThreshold_def, Nat.cast_sub (by omega : j ≤ m + 1)]; push_cast; ring
  rw [hcongr, sum_Icc_pow_pred hμ.sub_lt_one.ne m, sum_Icc_mul_pow_pred hμ.sub_lt_one.ne m,
    sum_Icc_sq_mul_pow_pred hμ.sub_lt_one.ne m]
  have h1 : 1 - (1 - μ) = μ := by ring
  have hμ0 : μ ≠ 0 := hμ.ne_zero
  rw [h1]; push_cast; field_simp [hμ0]; ring

/-! ### Section 4: Interarrival/System-Time Moments & Stationary Average AoI -/

private lemma measurable_natCast_real : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete

private lemma aesm_reqServ (μ γ : ℝ) (k : ℕ) :
    AEStronglyMeasurable (fun ω : ServiceOmega ↦ (reqServ k ω : ℝ)) (serviceProb μ γ) :=
  (measurable_natCast_real.comp (measurable_reqServ k)).aestronglyMeasurable

private lemma aesm_updServ (μ γ : ℝ) (k : ℕ) :
    AEStronglyMeasurable (fun ω : ServiceOmega ↦ (updServ k ω : ℝ)) (serviceProb μ γ) :=
  (measurable_natCast_real.comp (measurable_updServ k)).aestronglyMeasurable

private lemma aesm_waitOneWait (μ γ : ℝ) (β i : ℕ) :
    AEStronglyMeasurable (fun ω : ServiceOmega ↦ (waitOneWait β i ω : ℝ)) (serviceProb μ γ) :=
  (measurable_natCast_real.comp (measurable_waitOneWait β i)).aestronglyMeasurable

private lemma integrable_reqServ_serviceProb (μ : ℝ) {γ : ℝ} (hγ : IsServiceRate γ) (k : ℕ) :
    Integrable (fun ω ↦ (reqServ k ω : ℝ)) (serviceProb μ γ) :=
  (integrable_map_measure measurable_natCast_real.aestronglyMeasurable
    (measurable_reqServ k).aemeasurable).mp
    (by rw [map_reqServ_serviceProb]; exact integrable_natCast_geomServiceMeasure hγ)

private lemma integrable_reqServ_sq_serviceProb (μ : ℝ) {γ : ℝ} (hγ : IsServiceRate γ) (k : ℕ) :
    Integrable (fun ω ↦ (reqServ k ω : ℝ) ^ 2) (serviceProb μ γ) :=
  (integrable_map_measure (measurable_natCast_real.pow_const 2).aestronglyMeasurable
    (measurable_reqServ k).aemeasurable).mp
    (by rw [map_reqServ_serviceProb]; exact integrable_sq_geomServiceMeasure hγ)

private lemma integrable_updServ_serviceProb {μ : ℝ} (hμ : IsServiceRate μ) (γ : ℝ) (k : ℕ) :
    Integrable (fun ω ↦ (updServ k ω : ℝ)) (serviceProb μ γ) :=
  (integrable_map_measure measurable_natCast_real.aestronglyMeasurable
    (measurable_updServ k).aemeasurable).mp
    (by rw [map_updServ_serviceProb]; exact integrable_natCast_geomServiceMeasure hμ)

private lemma integrable_updServ_sq_serviceProb {μ : ℝ} (hμ : IsServiceRate μ) (γ : ℝ) (k : ℕ) :
    Integrable (fun ω ↦ (updServ k ω : ℝ) ^ 2) (serviceProb μ γ) :=
  (integrable_map_measure (measurable_natCast_real.pow_const 2).aestronglyMeasurable
    (measurable_updServ k).aemeasurable).mp
    (by rw [map_updServ_serviceProb]; exact integrable_sq_geomServiceMeasure hμ)

private lemma integrable_waitOneWait (μ γ : ℝ) (β i : ℕ) :
    Integrable (fun ω ↦ (waitOneWait β i ω : ℝ)) (serviceProb μ γ) :=
  Integrable.of_bound (aesm_waitOneWait μ γ β i) (β : ℝ)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast waitOneWait_le β i ω)

private lemma integrable_waitOneWait_sq (μ γ : ℝ) (β i : ℕ) :
    Integrable (fun ω ↦ (waitOneWait β i ω : ℝ) ^ 2) (serviceProb μ γ) :=
  Integrable.of_bound
    (((measurable_natCast_real.comp (measurable_waitOneWait β i)).pow_const 2).aestronglyMeasurable)
    ((β : ℝ) ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle : (waitOneWait β i ω : ℝ) ≤ (β : ℝ) := by exact_mod_cast waitOneWait_le β i ω
      have hnn : (0 : ℝ) ≤ (waitOneWait β i ω : ℝ) := Nat.cast_nonneg _
      nlinarith)

private lemma integrable_mul_of_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u v : Ω → ℝ} (hu : AEStronglyMeasurable u P) (hv : AEStronglyMeasurable v P)
    (hu2 : Integrable (fun ω ↦ u ω ^ 2) P) (hv2 : Integrable (fun ω ↦ v ω ^ 2) P) :
    Integrable (fun ω ↦ u ω * v ω) P := by
  have hsum : Integrable (fun ω ↦ u ω ^ 2 + v ω ^ 2) P := hu2.add hv2
  refine hsum.mono' (hu.mul hv) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : 0 ≤ (|u ω| - |v ω|) ^ 2 := sq_nonneg _
  have h2 : |u ω| ^ 2 = u ω ^ 2 := sq_abs (u ω)
  have h3 : |v ω| ^ 2 = v ω ^ 2 := sq_abs (v ω)
  nlinarith [abs_nonneg (u ω), abs_nonneg (v ω)]

private lemma integrable_interArrival_waitOne_sq {μ γ : ℝ} (hμ : IsServiceRate μ)
    (hγ : IsServiceRate γ) (β : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    Integrable (fun ω ↦ (interArrival (tSampWait1 (waitOneThreshold β) ω) i : ℝ) ^ 2)
      (serviceProb μ γ) := by
  have hm : AEStronglyMeasurable
      (fun ω : ServiceOmega ↦ (interArrival (tSampWait1 (waitOneThreshold β) ω) i : ℝ) ^ 2)
      (serviceProb μ γ) := by
    have hfun : (fun ω : ServiceOmega ↦
          (interArrival (tSampWait1 (waitOneThreshold β) ω) i : ℝ) ^ 2) =
        fun ω ↦ ((updServ (i - 1) ω : ℝ) + (waitOneWait β i ω : ℝ) + (reqServ i ω : ℝ)) ^ 2 := by
      ext ω; rw [interArrival_waitOneThreshold β ω hi]; push_cast; ring
    rw [hfun]
    exact (((aesm_updServ μ γ (i - 1)).add (aesm_waitOneWait μ γ β i)).add
      (aesm_reqServ μ γ i)).pow 2
  have hmaj : Integrable (fun ω : ServiceOmega ↦ 3 *
      ((updServ (i - 1) ω : ℝ) ^ 2 + (waitOneWait β i ω : ℝ) ^ 2 + (reqServ i ω : ℝ) ^ 2))
      (serviceProb μ γ) :=
    (((integrable_updServ_sq_serviceProb hμ γ (i - 1)).add
      (integrable_waitOneWait_sq μ γ β i)).add
      (integrable_reqServ_sq_serviceProb μ hγ i)).const_mul 3
  refine hmaj.mono' hm (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), interArrival_waitOneThreshold β ω hi]; push_cast
  have h1 := sq_nonneg ((updServ (i - 1) ω : ℝ) - (waitOneWait β i ω : ℝ))
  have h2 := sq_nonneg ((waitOneWait β i ω : ℝ) - (reqServ i ω : ℝ))
  have h3 := sq_nonneg ((reqServ i ω : ℝ) - (updServ (i - 1) ω : ℝ))
  linarith

private lemma integral_reqServ_cast {μ γ : ℝ} (hγ : IsServiceRate γ) (i : ℕ) :
    ∫ ω, (reqServ i ω : ℝ) ∂(serviceProb μ γ) = 1 / γ := by
  rw [integral_reqServ_serviceProb μ γ i (fun x : ℕ ↦ (x : ℝ)),
    integral_natCast_geomServiceMeasure hγ]

private lemma integral_updServ_cast {μ γ : ℝ} (hμ : IsServiceRate μ) (i : ℕ) :
    ∫ ω, (updServ i ω : ℝ) ∂(serviceProb μ γ) = 1 / μ := by
  rw [integral_updServ_serviceProb μ γ i (fun y : ℕ ↦ (y : ℝ)),
    integral_natCast_geomServiceMeasure hμ]

private lemma integral_reqServ_sq {μ γ : ℝ} (hγ : IsServiceRate γ) (i : ℕ) :
    ∫ ω, (reqServ i ω : ℝ) ^ 2 ∂(serviceProb μ γ) = (2 - γ) / γ ^ 2 := by
  rw [integral_reqServ_serviceProb μ γ i (fun x : ℕ ↦ (x : ℝ) ^ 2),
    integral_sq_geomServiceMeasure hγ]

private lemma integral_updServ_sq {μ γ : ℝ} (hμ : IsServiceRate μ) (i : ℕ) :
    ∫ ω, (updServ i ω : ℝ) ^ 2 ∂(serviceProb μ γ) = (2 - μ) / μ ^ 2 := by
  rw [integral_updServ_serviceProb μ γ i (fun y : ℕ ↦ (y : ℝ) ^ 2),
    integral_sq_geomServiceMeasure hμ]

/-- Mean interarrival time `E[I_i] = 1 / μ + E[Z_i] + 1 / γ` for `i ≥ 2`. -/
theorem integral_interArrival_waitOne {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    (β : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    ∫ ω, (interArrival (tSampWait1 (waitOneThreshold β) ω) i : ℝ) ∂(serviceProb μ γ) =
      1 / μ + (∫ ω, (waitOneWait β i ω : ℝ) ∂(serviceProb μ γ)) + 1 / γ := by
  have hfun : (fun ω : ServiceOmega ↦
        (interArrival (tSampWait1 (waitOneThreshold β) ω) i : ℝ)) =
      fun ω ↦ ((updServ (i - 1) ω : ℝ) + (waitOneWait β i ω : ℝ)) + (reqServ i ω : ℝ) := by
    ext ω; rw [interArrival_waitOneThreshold β ω hi]; push_cast; ring
  have hy := integrable_updServ_serviceProb hμ γ (i - 1)
  have hz := integrable_waitOneWait μ γ β i
  have hyz : Integrable (fun ω ↦ (updServ (i - 1) ω : ℝ) + (waitOneWait β i ω : ℝ))
      (serviceProb μ γ) := hy.add hz
  rw [hfun, integral_add hyz (integrable_reqServ_serviceProb μ hγ i), integral_add hy hz,
    integral_updServ_cast hμ, integral_reqServ_cast hγ]

/-- Closed-form mean interarrival time `E[I_i] = (γ ((1 - μ)^β + β μ) + μ) / (μ γ)` for `β ≥ 1`
and `i ≥ 2`. -/
theorem integral_interArrival_waitOne_eq {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    {β : ℕ} (hβ : 1 ≤ β) {i : ℕ} (hi : 2 ≤ i) :
    ∫ ω, (interArrival (tSampWait1 (waitOneThreshold β) ω) i : ℝ) ∂(serviceProb μ γ) =
      (γ * ((1 - μ) ^ β + (β : ℝ) * μ) + μ) / (μ * γ) := by
  rw [integral_interArrival_waitOne hμ hγ β hi, integral_waitOneWait hμ γ hβ i]
  have hμ0 : μ ≠ 0 := hμ.ne_zero; have hγ0 : γ ≠ 0 := hγ.ne_zero
  field_simp [hμ0, hγ0]; ring

/-- Second moment decomposition of `I_i = Y_{i-1} + Z_i + X_i` for `i ≥ 2`. -/
theorem integral_interArrival_waitOne_sq {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    (β : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    ∫ ω, (interArrival (tSampWait1 (waitOneThreshold β) ω) i : ℝ) ^ 2 ∂(serviceProb μ γ) =
      (∫ ω, (updServ (i - 1) ω : ℝ) ^ 2 ∂(serviceProb μ γ)) +
        (∫ ω, (reqServ i ω : ℝ) ^ 2 ∂(serviceProb μ γ)) +
        2 * (∫ ω, (reqServ i ω : ℝ) ∂(serviceProb μ γ)) *
          (∫ ω, (updServ (i - 1) ω : ℝ) ∂(serviceProb μ γ)) +
        2 * (∫ ω, (waitOneWait β i ω : ℝ) * (updServ (i - 1) ω : ℝ) ∂(serviceProb μ γ)) +
        2 * (∫ ω, (waitOneWait β i ω : ℝ) ∂(serviceProb μ γ)) *
          (∫ ω, (reqServ i ω : ℝ) ∂(serviceProb μ γ)) +
        (∫ ω, (waitOneWait β i ω : ℝ) ^ 2 ∂(serviceProb μ γ)) := by
  have hY2 := integrable_updServ_sq_serviceProb hμ γ (i - 1)
  have hX2 := integrable_reqServ_sq_serviceProb μ hγ i
  have hZ2 := integrable_waitOneWait_sq μ γ β i
  have hXY : Integrable (fun ω ↦ 2 * ((reqServ i ω : ℝ) * (updServ (i - 1) ω : ℝ)))
      (serviceProb μ γ) :=
    (integrable_mul_of_sq (aesm_reqServ μ γ i) (aesm_updServ μ γ (i - 1)) hX2 hY2).const_mul 2
  have hZY : Integrable (fun ω ↦ 2 * ((waitOneWait β i ω : ℝ) * (updServ (i - 1) ω : ℝ)))
      (serviceProb μ γ) :=
    (integrable_mul_of_sq (aesm_waitOneWait μ γ β i) (aesm_updServ μ γ (i - 1)) hZ2 hY2).const_mul 2
  have hZX : Integrable (fun ω ↦ 2 * ((waitOneWait β i ω : ℝ) * (reqServ i ω : ℝ)))
      (serviceProb μ γ) :=
    (integrable_mul_of_sq (aesm_waitOneWait μ γ β i) (aesm_reqServ μ γ i) hZ2 hX2).const_mul 2
  have hs1 : Integrable (fun ω ↦ (updServ (i - 1) ω : ℝ) ^ 2 + (reqServ i ω : ℝ) ^ 2)
      (serviceProb μ γ) := hY2.add hX2
  have hs2 : Integrable (fun ω ↦ ((updServ (i - 1) ω : ℝ) ^ 2 + (reqServ i ω : ℝ) ^ 2) +
      2 * ((reqServ i ω : ℝ) * (updServ (i - 1) ω : ℝ))) (serviceProb μ γ) := hs1.add hXY
  have hs3 : Integrable (fun ω ↦ (((updServ (i - 1) ω : ℝ) ^ 2 + (reqServ i ω : ℝ) ^ 2) +
      2 * ((reqServ i ω : ℝ) * (updServ (i - 1) ω : ℝ))) +
      2 * ((waitOneWait β i ω : ℝ) * (updServ (i - 1) ω : ℝ))) (serviceProb μ γ) := hs2.add hZY
  have hs4 : Integrable (fun ω ↦ ((((updServ (i - 1) ω : ℝ) ^ 2 + (reqServ i ω : ℝ) ^ 2) +
      2 * ((reqServ i ω : ℝ) * (updServ (i - 1) ω : ℝ))) +
      2 * ((waitOneWait β i ω : ℝ) * (updServ (i - 1) ω : ℝ))) +
      2 * ((waitOneWait β i ω : ℝ) * (reqServ i ω : ℝ))) (serviceProb μ γ) := hs3.add hZX
  have hfun : (fun ω : ServiceOmega ↦
        (interArrival (tSampWait1 (waitOneThreshold β) ω) i : ℝ) ^ 2) =
      fun ω ↦ (((((updServ (i - 1) ω : ℝ) ^ 2 + (reqServ i ω : ℝ) ^ 2) +
          2 * ((reqServ i ω : ℝ) * (updServ (i - 1) ω : ℝ))) +
          2 * ((waitOneWait β i ω : ℝ) * (updServ (i - 1) ω : ℝ))) +
          2 * ((waitOneWait β i ω : ℝ) * (reqServ i ω : ℝ))) +
          (waitOneWait β i ω : ℝ) ^ 2 := by
    ext ω; rw [interArrival_waitOneThreshold β ω hi]; push_cast; ring
  have hindXY : (∫ ω, (reqServ i ω : ℝ) * (updServ (i - 1) ω : ℝ) ∂(serviceProb μ γ)) =
      (∫ ω, (reqServ i ω : ℝ) ∂(serviceProb μ γ)) *
        (∫ ω, (updServ (i - 1) ω : ℝ) ∂(serviceProb μ γ)) := by
    rw [integral_reqServ_updServ_serviceProb μ γ i (i - 1)
        (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ)),
      MeasureTheory.integral_prod_mul (fun x : ℕ ↦ (x : ℝ)) (fun y : ℕ ↦ (y : ℝ)),
      ← integral_reqServ_serviceProb μ γ i, ← integral_updServ_serviceProb μ γ (i - 1)]
  have hindZX : (∫ ω, (waitOneWait β i ω : ℝ) * (reqServ i ω : ℝ) ∂(serviceProb μ γ)) =
      (∫ ω, (waitOneWait β i ω : ℝ) ∂(serviceProb μ γ)) *
        (∫ ω, (reqServ i ω : ℝ) ∂(serviceProb μ γ)) := by
    have hcomm : (fun ω : ServiceOmega ↦ (waitOneWait β i ω : ℝ) * (reqServ i ω : ℝ)) =
        fun ω ↦ (reqServ i ω : ℝ) * (waitOneThreshold β (updServ (i - 1) ω) : ℝ) := by
      ext ω; rw [waitOneWait_def, mul_comm]
    have hw : (∫ ω, (waitOneWait β i ω : ℝ) ∂(serviceProb μ γ)) =
        ∫ y, (waitOneThreshold β y : ℝ) ∂(geomServiceMeasure μ) := by
      have hw' : (fun ω : ServiceOmega ↦ (waitOneWait β i ω : ℝ)) =
          fun ω ↦ (waitOneThreshold β (updServ (i - 1) ω) : ℝ) := by ext ω; rw [waitOneWait_def]
      rw [hw', integral_updServ_serviceProb μ γ (i - 1) (fun y : ℕ ↦ (waitOneThreshold β y : ℝ))]
    rw [hcomm, integral_reqServ_updServ_serviceProb μ γ i (i - 1)
        (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (waitOneThreshold β p.2 : ℝ)),
      MeasureTheory.integral_prod_mul (fun x : ℕ ↦ (x : ℝ))
        (fun y : ℕ ↦ (waitOneThreshold β y : ℝ)),
      ← integral_reqServ_serviceProb μ γ i, ← hw, mul_comm]
  rw [hfun, integral_add hs4 hZ2, integral_add hs3 hZX, integral_add hs2 hZY,
    integral_add hs1 hXY, integral_add hY2 hX2,
    integral_const_mul, integral_const_mul, integral_const_mul, hindXY, hindZX]
  ring

/-- Closed-form second moment `E[I_i^2]` of the interarrival time for `β ≥ 1` and `i ≥ 2`. -/
theorem integral_interArrival_waitOne_sq_eq {μ γ : ℝ} (hμ : IsServiceRate μ)
    (hγ : IsServiceRate γ) {β : ℕ} (hβ : 1 ≤ β) {i : ℕ} (hi : 2 ≤ i) :
    ∫ ω, (interArrival (tSampWait1 (waitOneThreshold β) ω) i : ℝ) ^ 2 ∂(serviceProb μ γ) =
      (2 - μ) / μ ^ 2 + (2 - γ) / γ ^ 2 + 2 * (1 / γ) * (1 / μ) +
        2 * ((μ + (β : ℝ) * μ + (1 - μ) ^ β * (2 - μ + (β : ℝ) * μ) - 2) / μ ^ 2) +
        2 * (((β : ℝ) * μ + (1 - μ) ^ β - 1) / μ) * (1 / γ) +
        (-(μ + 2 * (β : ℝ) * μ + (1 - μ) ^ β * (2 - μ) - (β : ℝ) ^ 2 * μ ^ 2 - 2) / μ ^ 2) := by
  rw [integral_interArrival_waitOne_sq hμ hγ β hi, integral_updServ_sq hμ, integral_reqServ_sq hγ,
    integral_reqServ_cast hγ, integral_updServ_cast hμ,
    integral_waitOneWait_mul_updServ hμ γ hβ i, integral_waitOneWait hμ γ hβ i,
    integral_waitOneWait_sq hμ γ hβ i]

/-- Independence factorization `E[I_i T_i] = E[Y_i] E[I_i]` for `i ≥ 2`. -/
theorem integral_interArrival_mul_sysTime_waitOne_eq_mul {μ γ : ℝ} (hμ : IsServiceRate μ)
    (hγ : IsServiceRate γ) (β : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    (∫ ω, (interArrival (tSampWait1 (waitOneThreshold β) ω) i : ℝ) *
        (sysTime (tSampWait1 (waitOneThreshold β) ω) (tSinkWait1 (waitOneThreshold β) ω) i : ℝ)
        ∂(serviceProb μ γ)) =
      (∫ ω, (updServ i ω : ℝ) ∂(serviceProb μ γ)) *
        (∫ ω, (interArrival (tSampWait1 (waitOneThreshold β) ω) i : ℝ) ∂(serviceProb μ γ)) := by
  have hij : i ≠ i - 1 := by omega
  let h : ℕ × ℕ → ℝ := fun q ↦ (q.2 : ℝ) + (waitOneThreshold β q.2 : ℝ) + (q.1 : ℝ)
  let f : ℕ × ℕ × ℕ → ℝ := fun p ↦ h (p.1, p.2.1) * (p.2.2 : ℝ)
  have hfun_I : (fun ω : ServiceOmega ↦
        (interArrival (tSampWait1 (waitOneThreshold β) ω) i : ℝ)) =
      fun ω ↦ h (reqServ i ω, updServ (i - 1) ω) := by
    ext ω; rw [interArrival_waitOneThreshold β ω hi, waitOneWait_def]; push_cast; rfl
  have hfun_prod : (fun ω : ServiceOmega ↦
        (interArrival (tSampWait1 (waitOneThreshold β) ω) i : ℝ) *
          (sysTime (tSampWait1 (waitOneThreshold β) ω)
            (tSinkWait1 (waitOneThreshold β) ω) i : ℝ)) =
      fun ω ↦ f (reqServ i ω, updServ (i - 1) ω, updServ i ω) := by
    ext ω
    rw [interArrival_waitOneThreshold β ω hi, sysTime_waitOneThreshold β ω hi, waitOneWait_def]
    push_cast; rfl
  have hmI : AEStronglyMeasurable
      (fun ω : ServiceOmega ↦ (interArrival (tSampWait1 (waitOneThreshold β) ω) i : ℝ))
      (serviceProb μ γ) := by
    rw [hfun_I]
    exact ((Measurable.of_discrete (f := h)).comp
      ((measurable_reqServ i).prodMk (measurable_updServ (i - 1)))).aestronglyMeasurable
  have hint_omega : Integrable
      (fun ω : ServiceOmega ↦ f (reqServ i ω, updServ (i - 1) ω, updServ i ω))
      (serviceProb μ γ) := by
    have hmul := integrable_mul_of_sq hmI (aesm_updServ μ γ i)
      (integrable_interArrival_waitOne_sq hμ hγ β hi) (integrable_updServ_sq_serviceProb hμ γ i)
    have hprod_eq : (fun ω : ServiceOmega ↦ f (reqServ i ω, updServ (i - 1) ω, updServ i ω)) =
        fun ω ↦ (interArrival (tSampWait1 (waitOneThreshold β) ω) i : ℝ) * (updServ i ω : ℝ) := by
      ext ω; rw [← congr_fun hfun_prod ω, sysTime_waitOneThreshold β ω hi]
    simpa [hprod_eq] using hmul
  have hm3 : Measurable (fun ω : ServiceOmega ↦ (reqServ i ω, updServ (i - 1) ω, updServ i ω)) :=
    (measurable_reqServ i).prodMk ((measurable_updServ (i - 1)).prodMk (measurable_updServ i))
  have hint_f : Integrable f
      ((geomServiceMeasure γ).prod ((geomServiceMeasure μ).prod (geomServiceMeasure μ))) := by
    rw [← map_reqServ_updServ_pair_serviceProb μ γ hij]
    exact (integrable_map_measure
      (Measurable.of_discrete (f := f)).aestronglyMeasurable hm3.aemeasurable).mpr hint_omega
  have hint_h : Integrable h ((geomServiceMeasure γ).prod (geomServiceMeasure μ)) := by
    have hω : Integrable (fun ω : ServiceOmega ↦ h (reqServ i ω, updServ (i - 1) ω))
        (serviceProb μ γ) := by
      have hexp : (fun ω : ServiceOmega ↦ h (reqServ i ω, updServ (i - 1) ω)) =
          fun ω ↦ ((updServ (i - 1) ω : ℝ) + (waitOneWait β i ω : ℝ)) + (reqServ i ω : ℝ) := by
        ext ω; rfl
      rw [hexp]
      exact ((integrable_updServ_serviceProb hμ γ (i - 1)).add
        (integrable_waitOneWait μ γ β i)).add (integrable_reqServ_serviceProb μ hγ i)
    rw [← map_reqServ_updServ_serviceProb μ γ i (i - 1)]
    exact (integrable_map_measure (Measurable.of_discrete (f := h)).aestronglyMeasurable
      ((measurable_reqServ i).prodMk (measurable_updServ (i - 1))).aemeasurable).mpr hω
  rw [hfun_prod, integral_reqServ_updServ_pair_serviceProb μ γ hij f, integral_prod f hint_f]
  have hinner : ∀ x : ℕ,
      (∫ yz, f (x, yz) ∂((geomServiceMeasure μ).prod (geomServiceMeasure μ))) =
        (∫ y, h (x, y) ∂(geomServiceMeasure μ)) * (∫ z, (z : ℝ) ∂(geomServiceMeasure μ)) :=
    fun x ↦ MeasureTheory.integral_prod_mul (fun y : ℕ ↦ h (x, y)) (fun z : ℕ ↦ (z : ℝ))
  simp_rw [hinner]
  rw [integral_mul_const, ← integral_prod h hint_h,
    ← integral_reqServ_updServ_serviceProb μ γ i (i - 1) h, ← hfun_I,
    ← integral_updServ_serviceProb μ γ i (fun z : ℕ ↦ (z : ℝ)), mul_comm]

/-- Cross-moment formula `E[I_i T_i] = (1 / μ) * (1 / μ + E[Z_i] + 1 / γ)` for `i ≥ 2`. -/
theorem integral_interArrival_mul_sysTime_waitOne {μ γ : ℝ} (hμ : IsServiceRate μ)
    (hγ : IsServiceRate γ) (β : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    (∫ ω, (interArrival (tSampWait1 (waitOneThreshold β) ω) i : ℝ) *
        (sysTime (tSampWait1 (waitOneThreshold β) ω) (tSinkWait1 (waitOneThreshold β) ω) i : ℝ)
        ∂(serviceProb μ γ)) =
      (1 / μ) * (1 / μ + (∫ ω, (waitOneWait β i ω : ℝ) ∂(serviceProb μ γ)) + 1 / γ) := by
  rw [integral_interArrival_mul_sysTime_waitOne_eq_mul hμ hγ β hi, integral_updServ_cast hμ,
    integral_interArrival_waitOne hμ hγ β hi]

/-- Closed-form stationary average AoI `Δ^{Wait-1}` under threshold waiting `β`. -/
noncomputable def waitOneAvgAoI (μ γ : ℝ) (β : ℕ) : ℝ :=
  ((β : ℝ) * μ * (-(β : ℝ) * γ + γ - 2) - 2 * ((β : ℝ) * γ + 1)) /
      (2 * (γ * ((1 - μ) ^ β + (β : ℝ) * μ) + μ)) +
    (β : ℝ) + 1 / γ + 2 / μ - 1

theorem waitOneAvgAoI_def (μ γ : ℝ) (β : ℕ) :
    waitOneAvgAoI μ γ β =
      ((β : ℝ) * μ * (-(β : ℝ) * γ + γ - 2) - 2 * ((β : ℝ) * γ + 1)) /
          (2 * (γ * ((1 - μ) ^ β + (β : ℝ) * μ) + μ)) +
        (β : ℝ) + 1 / γ + 2 / μ - 1 := by rfl

/-- Positivity of the denominator factor `γ ((1 - μ)^β + β μ) + μ` in `waitOneAvgAoI`. -/
theorem waitOneDenom_pos {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) (β : ℕ) :
    0 < γ * ((1 - μ) ^ β + (β : ℝ) * μ) + μ := by
  have h1 : 0 ≤ (1 - μ) ^ β := pow_nonneg hμ.sub_nonneg β
  have h2 : 0 ≤ (β : ℝ) * μ := mul_nonneg (Nat.cast_nonneg β) hμ.pos.le
  have h3 : 0 ≤ γ * ((1 - μ) ^ β + (β : ℝ) * μ) := mul_nonneg hγ.pos.le (add_nonneg h1 h2)
  linarith [hμ.pos]

/-- Positivity of the mean interarrival time `E[I_i]` for `β ≥ 1` and `i ≥ 2`. -/
theorem integral_interArrival_waitOne_pos {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    {β : ℕ} (hβ : 1 ≤ β) {i : ℕ} (hi : 2 ≤ i) :
    0 < ∫ ω, (interArrival (tSampWait1 (waitOneThreshold β) ω) i : ℝ) ∂(serviceProb μ γ) := by
  rw [integral_interArrival_waitOne_eq hμ hγ hβ hi]
  exact div_pos (waitOneDenom_pos hμ hγ β) (mul_pos hμ.pos hγ.pos)

/-- Stationary average AoI under the threshold waiting policy: `ergodicAvgAoI` evaluated at the
genuine `serviceProb μ γ` expectations equals `waitOneAvgAoI μ γ β` for `β ≥ 1`, `i ≥ 2`. -/
theorem ergodicAvgAoI_waitOne {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    {β : ℕ} (hβ : 1 ≤ β) {i : ℕ} (hi : 2 ≤ i) :
    ergodicAvgAoI
        (∫ ω, (interArrival (tSampWait1 (waitOneThreshold β) ω) i : ℝ) ∂(serviceProb μ γ))
        (∫ ω, (interArrival (tSampWait1 (waitOneThreshold β) ω) i : ℝ) ^ 2 ∂(serviceProb μ γ))
        (∫ ω, (interArrival (tSampWait1 (waitOneThreshold β) ω) i : ℝ) *
            (sysTime (tSampWait1 (waitOneThreshold β) ω) (tSinkWait1 (waitOneThreshold β) ω) i : ℝ)
            ∂(serviceProb μ γ)) =
      waitOneAvgAoI μ γ β := by
  rw [ergodicAvgAoI_def, waitOneAvgAoI_def,
    integral_interArrival_mul_sysTime_waitOne hμ hγ β hi,
    integral_interArrival_waitOne_eq hμ hγ hβ hi,
    integral_interArrival_waitOne_sq_eq hμ hγ hβ hi,
    integral_waitOneWait hμ γ hβ i]
  have hμ0 : μ ≠ 0 := hμ.ne_zero; have hγ0 : γ ≠ 0 := hγ.ne_zero
  set D : ℝ := γ * ((1 - μ) ^ β + (β : ℝ) * μ) + μ
  have hD : D ≠ 0 := (waitOneDenom_pos hμ hγ β).ne'
  change (1 / (D / (μ * γ))) * _ - 1 / 2 =
    ((β : ℝ) * μ * (-(β : ℝ) * γ + γ - 2) - 2 * ((β : ℝ) * γ + 1)) / (2 * D) +
      (β : ℝ) + 1 / γ + 2 / μ - 1
  rw [one_div_div]; field_simp [hμ0, hγ0, hD]; ring

/-- Ergodic sample-path limit bridge for the threshold waiting policy: on any positive-service path
satisfying the ergodic packet rate, trapezoid mean, and vanishing boundary limits, `timeAvgAoI`
converges to `waitOneAvgAoI μ γ β`. -/
theorem tendsto_timeAvgAoI_waitOne {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    {β : ℕ} (hβ : 1 ≤ β) {i : ℕ} (hi : 2 ≤ i) {ω : ServiceOmega}
    (hreq : ∀ k, 1 ≤ reqServ k ω) (hupd : ∀ k, 1 ≤ updServ k ω)
    (hrate : Tendsto (fun τ : ℕ ↦
        ((latestPacket (tSinkWait1 (waitOneThreshold β) ω) τ : ℝ) - 1) / (τ : ℝ)) atTop
      (nhds (1 / ∫ ω', (interArrival (tSampWait1 (waitOneThreshold β) ω') i : ℝ)
        ∂(serviceProb μ γ))))
    (htrap : Tendsto (fun τ : ℕ ↦
        (1 / ((latestPacket (tSinkWait1 (waitOneThreshold β) ω) τ : ℝ) - 1)) *
          ∑ k ∈ Finset.Icc 2 (latestPacket (tSinkWait1 (waitOneThreshold β) ω) τ),
            trapQ (tSampWait1 (waitOneThreshold β) ω) (tSinkWait1 (waitOneThreshold β) ω) k) atTop
      (nhds ((1 / 2 : ℝ) *
          (∫ ω', (interArrival (tSampWait1 (waitOneThreshold β) ω') i : ℝ) ^ 2
            ∂(serviceProb μ γ)) +
        ∫ ω', (interArrival (tSampWait1 (waitOneThreshold β) ω') i : ℝ) *
          (sysTime (tSampWait1 (waitOneThreshold β) ω')
            (tSinkWait1 (waitOneThreshold β) ω') i : ℝ) ∂(serviceProb μ γ))))
    (hbdry : Tendsto (fun τ : ℕ ↦
        (trapUnder (tSampWait1 (waitOneThreshold β) ω) (tSinkWait1 (waitOneThreshold β) ω) +
          trapOver (tSampWait1 (waitOneThreshold β) ω) (tSinkWait1 (waitOneThreshold β) ω) τ) /
          (τ : ℝ)) atTop (nhds 0)) :
    Tendsto (timeAvgAoI (tSampWait1 (waitOneThreshold β) ω) (tSinkWait1 (waitOneThreshold β) ω))
      atTop (nhds (waitOneAvgAoI μ γ β)) := by
  rw [← ergodicAvgAoI_waitOne hμ hγ hβ hi]
  exact tendsto_timeAvgAoI_of_ergodic
    (isValidUpdateSchedule_waitOne (waitOneThreshold β) hreq hupd)
    (integral_interArrival_waitOne_pos hμ hγ hβ hi) hrate htrap hbdry

/-- Reduction at threshold `β = 1` to `2 / μ + μ / (γ * (μ + γ)) - 1`. -/
theorem waitOneAvgAoI_one {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) :
    waitOneAvgAoI μ γ 1 = 2 / μ + μ / (γ * (μ + γ)) - 1 := by
  rw [waitOneAvgAoI_def]; push_cast
  have hμ0 : μ ≠ 0 := hμ.ne_zero; have hγ0 : γ ≠ 0 := hγ.ne_zero
  have hsum : μ + γ ≠ 0 := (add_pos hμ.pos hγ.pos).ne'
  have hden : γ * ((1 - μ) ^ 1 + 1 * μ) + μ = γ + μ := by ring
  rw [hden]
  have hsum' : γ + μ ≠ 0 := (add_pos hγ.pos hμ.pos).ne'
  field_simp [hμ0, hγ0, hsum, hsum']; ring

end Papers.arxiv_2208_06177
