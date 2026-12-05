module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianhang Zhu, Jie Gong, "Online Scheduling
   of Transmission and Processing for AoI Minimization with Edge Computing", arXiv:2202.06193
   (v1), https://arxiv.org/abs/2202.06193. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.AgeOfInformation.RenewalThreshold
public import Papers.arxiv_2202_06193.QueueDynamics

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Long Wait Policy, Stationary Deterministic Taxonomy, and Optimality (`arXiv:2202.06193v1`)

This module formalizes the motivating suboptimality example from Section 1 and the stationary
deterministic policy taxonomy and optimal long-wait threshold policy from Section 3.1 of Jianhang
Zhu and Jie Gong, *Online Scheduling of Transmission and Processing for AoI Minimization with Edge
Computing* (`arXiv:2202.06193v1`).

## Main declarations

* `Papers.arxiv_2202_06193.introExampleLongWaitSchedule`,
  `Papers.arxiv_2202_06193.introExampleContinuousSchedule`,
  `Papers.arxiv_2202_06193.tendsto_timeAvgAoI_introExampleLongWait`,
  `Papers.arxiv_2202_06193.tendsto_timeAvgAoI_introExampleContinuous`,
  `Papers.arxiv_2202_06193.introExample_continuous_lt_longWait`: deterministic two-hop periodic
  schedules with `T_k = 2`, `C_k = 1`, and initial AoI `3`, proving asymptotic time-average AoI
  `9 / 2` under the zero-wait long-wait policy versus `4` under continuous transmission.
* `Papers.arxiv_2202_06193.StationaryDetPolicy`,
  `Papers.arxiv_2202_06193.StationaryDetPolicy.evalWait`: three-regime stationary deterministic
  policy `(f, g, h)` selected by server/buffer feedback availability at generation time `t_k`.
* `Papers.arxiv_2202_06193.IsLongWaitSchedule`,
  `Papers.arxiv_2202_06193.longWait_bufferWait_eq_zero`,
  `Papers.arxiv_2202_06193.longWait_stationary_aoiRatio_eq`: long-wait delivery constraint
  `t_k ≥ c_{k-1} + C_{k-1}`, vanishing buffer wait `D_k = 0`, and reduction of the stationary
  AoI objective to the single-hop renewal AoI quotient plus `E[T_k + C_k]`.
* `Papers.arxiv_2202_06193.optimalLongWaitWait`,
  `Papers.arxiv_2202_06193.optimalLongWait_cycle_eq`,
  `Papers.arxiv_2202_06193.optimal_longWait_fixedPoint`,
  `Papers.arxiv_2202_06193.optimal_longWait_singleCycle_le`,
  `Papers.arxiv_2202_06193.optimal_longWait_cesaro_le`: threshold-structured optimal long-wait
  policy `h*(T_{k-1}, C_{k-1}) = max {C_{k-1}, β* - T_{k-1}}`, fixed-point equation, and global
  optimality over single-cycle and multi-step causal long-wait schedules.

## Source correspondence

- `conference.tex`: Section 1 example (`conference.tex:66`),
  , , , ,
  .

## Formalization notes

- In Eq. (13) (`conference.tex:160`), the fixed-point equation for `β` writes
  `E[T + C + h(T, C)] = E[(T + C + h(T, C))^2] / (2β)` with an extraneous `+ C` term; since
  `h(T, C) = max {C, β - T}` already includes `C`, the cycle length is
  `T + h(T, C) = max {T + C, β}` and the true fixed-point identity is
  `E[T + h(T, C)] = E[(T + h(T, C))^2] / (2β)`.
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Filter Finset
open scoped Topology

namespace Papers.arxiv_2202_06193

section IntroExample

/-- Deterministic periodic schedule with constant transmission duration `2`, processing duration
`1`, initial AoI `3`, and zero-wait long-wait inter-packet waiting `W_k = 1` (`t_k = d_{k-1}`). -/
def introExampleLongWaitSchedule : TandemSchedule where
  T := fun _ ↦ 2
  C := fun _ ↦ 1
  W := fun _ ↦ 1
  T_nonneg := fun _ ↦ by norm_num
  C_nonneg := fun _ ↦ by norm_num
  W_nonneg := fun _ ↦ by norm_num

/-- Deterministic periodic schedule with constant transmission duration `2`, processing duration
`1`, initial AoI `3`, and continuous transmission (`W_1 = 1` so `t_1 = 0`, and `W_k = 0` for
`k ≥ 2`). -/
def introExampleContinuousSchedule : TandemSchedule where
  T := fun _ ↦ 2
  C := fun _ ↦ 1
  W := fun k ↦ if k = 1 then 1 else 0
  T_nonneg := fun _ ↦ by norm_num
  C_nonneg := fun _ ↦ by norm_num
  W_nonneg := fun k ↦ by
    split_ifs <;> norm_num

/-- Closed-form generation epoch `t_k = 3 * k - 3` under `introExampleLongWaitSchedule`. -/
theorem introExampleLongWait_genTime (k : ℕ) :
    genTime introExampleLongWaitSchedule k = 3 * (k : ℝ) - 3 := by
  induction k with
  | zero =>
    rw [genTime_zero]
    simp only [introExampleLongWaitSchedule, Nat.cast_zero]
    ring
  | succ m ih =>
    rw [genTime_succ, ih]
    simp only [introExampleLongWaitSchedule, Nat.cast_add, Nat.cast_one]
    ring

/-- Closed-form delivery epoch `d_k = 3 * k` under `introExampleLongWaitSchedule`. -/
theorem introExampleLongWait_deliveryTime (k : ℕ) :
    deliveryTime introExampleLongWaitSchedule k = 3 * (k : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [deliveryTime_def, serverStart_succ, arrivalTime_def, introExampleLongWait_genTime, ih]
    simp only [introExampleLongWaitSchedule, Nat.cast_add, Nat.cast_one]
    have hle : 3 * (m : ℝ) ≤ 3 * ((m : ℝ) + 1) - 3 + 2 := by linarith
    rw [max_eq_left hle]
    ring

/-- Buffer waiting time vanishes identically under `introExampleLongWaitSchedule`. -/
@[simp]
theorem introExampleLongWait_bufferWait (k : ℕ) :
    bufferWait introExampleLongWaitSchedule k = 0 := by
  rw [bufferWait_def, ← sub_add_eq_sub_sub]
  have h1 : serverStart introExampleLongWaitSchedule k =
      deliveryTime introExampleLongWaitSchedule k - 1 := by
    rw [deliveryTime_def]
    simp [introExampleLongWaitSchedule]
  rw [h1, introExampleLongWait_deliveryTime, introExampleLongWait_genTime]
  simp only [introExampleLongWaitSchedule]
  ring

/-- Constant trapezoid area `Q_k = 27 / 2` for `k ≥ 1` under `introExampleLongWaitSchedule`. -/
theorem introExampleLongWait_trapezoidArea {k : ℕ} (hk : 1 ≤ k) :
    trapezoidArea introExampleLongWaitSchedule k = 27 / 2 := by
  rw [trapezoidArea_eq_wait_decomp introExampleLongWaitSchedule hk,
    introExampleLongWait_bufferWait]
  simp only [introExampleLongWaitSchedule]
  ring

/-- Asymptotic continuous-time average AoI under `introExampleLongWaitSchedule` equals `9 / 2`. -/
theorem tendsto_timeAvgAoI_introExampleLongWait :
    Tendsto (fun n : ℕ ↦
      (∫ τ in (0 : ℝ)..deliveryTime introExampleLongWaitSchedule n,
        continuousAoI introExampleLongWaitSchedule τ) /
      deliveryTime introExampleLongWaitSchedule n) atTop (𝓝 (9 / 2)) := by
  have hU : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
      (introExampleLongWaitSchedule.T (k - 1) + introExampleLongWaitSchedule.W k))
      atTop (𝓝 3) := by
    have heq : ∀ᶠ n : ℕ in atTop,
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
          (introExampleLongWaitSchedule.T (k - 1) + introExampleLongWaitSchedule.W k) = 3 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [introExampleLongWaitSchedule, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul]
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn0]
      ring
    exact tendsto_const_nhds.congr' (heq.mono fun _ h ↦ h.symm)
  have hQ : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
      trapezoidArea introExampleLongWaitSchedule k) atTop (𝓝 (27 / 2)) := by
    have heq : ∀ᶠ n : ℕ in atTop,
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
          trapezoidArea introExampleLongWaitSchedule k = 27 / 2 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hsum : ∑ k ∈ Finset.Icc 1 n,
          trapezoidArea introExampleLongWaitSchedule k =
          ∑ _k ∈ Finset.Icc 1 n, (27 / 2 : ℝ) :=
        Finset.sum_congr rfl fun k hk ↦
          introExampleLongWait_trapezoidArea (Finset.mem_Icc.mp hk).1
      rw [hsum, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn0]
    exact tendsto_const_nhds.congr' (heq.mono fun _ h ↦ h.symm)
  have h_rem : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      (introExampleLongWaitSchedule.T n + bufferWait introExampleLongWaitSchedule n +
        introExampleLongWaitSchedule.C n) ^ 2) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        (introExampleLongWaitSchedule.T n + bufferWait introExampleLongWaitSchedule n +
          introExampleLongWaitSchedule.C n) ^ 2) = fun n : ℕ ↦ 9 * (n : ℝ)⁻¹ := by
      ext n
      rw [introExampleLongWait_bufferWait]
      simp only [introExampleLongWaitSchedule]
      ring
    rw [heq]
    have h0 : Tendsto (fun n : ℕ ↦ 9 * (n : ℝ)⁻¹) atTop (𝓝 (9 * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa using h0
  have hmain := tendsto_timeAvgAoI_eq introExampleLongWaitSchedule (by norm_num : (0 : ℝ) < 3)
    hU hQ h_rem
  have hdiv : (27 / 2 : ℝ) / 3 = 9 / 2 := by norm_num
  rwa [hdiv] at hmain

/-- Closed-form generation epoch `t_{k+1} = 2 * k` under `introExampleContinuousSchedule`. -/
theorem introExampleContinuous_genTime_succ (k : ℕ) :
    genTime introExampleContinuousSchedule (k + 1) = 2 * (k : ℝ) := by
  induction k with
  | zero =>
    rw [genTime_succ, genTime_zero]
    simp only [introExampleContinuousSchedule, ↓reduceIte, Nat.cast_zero]
    ring
  | succ m ih =>
    rw [genTime_succ, ih]
    have hne : m + 2 ≠ 1 := by omega
    simp only [introExampleContinuousSchedule, hne, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    ring

/-- Closed-form delivery epoch `d_{k+1} = 2 * k + 3` under `introExampleContinuousSchedule`. -/
theorem introExampleContinuous_deliveryTime_succ (k : ℕ) :
    deliveryTime introExampleContinuousSchedule (k + 1) = 2 * (k : ℝ) + 3 := by
  induction k with
  | zero =>
    rw [deliveryTime_def, serverStart_succ, arrivalTime_def, introExampleContinuous_genTime_succ,
      deliveryTime_zero]
    simp only [introExampleContinuousSchedule, Nat.cast_zero]
    have hle : (0 : ℝ) ≤ 2 * (0 : ℝ) + 2 := by norm_num
    rw [max_eq_left hle]
    ring
  | succ m ih =>
    rw [deliveryTime_def, serverStart_succ, arrivalTime_def,
      introExampleContinuous_genTime_succ, ih]
    simp only [introExampleContinuousSchedule, Nat.cast_add, Nat.cast_one]
    have hle : 2 * (m : ℝ) + 3 ≤ 2 * ((m : ℝ) + 1) + 2 := by linarith
    rw [max_eq_left hle]
    ring

/-- Buffer waiting time vanishes identically under `introExampleContinuousSchedule`. -/
@[simp]
theorem introExampleContinuous_bufferWait (k : ℕ) :
    bufferWait introExampleContinuousSchedule k = 0 := by
  cases k with
  | zero => simp
  | succ m =>
    rw [bufferWait_def, ← sub_add_eq_sub_sub]
    have h1 : serverStart introExampleContinuousSchedule (m + 1) =
        deliveryTime introExampleContinuousSchedule (m + 1) - 1 := by
      rw [deliveryTime_def]
      simp [introExampleContinuousSchedule]
    rw [h1, introExampleContinuous_deliveryTime_succ, introExampleContinuous_genTime_succ]
    simp only [introExampleContinuousSchedule]
    ring

/-- Constant trapezoid area `Q_k = 8` for `k ≥ 2` under `introExampleContinuousSchedule`. -/
theorem introExampleContinuous_trapezoidArea {k : ℕ} (hk : 2 ≤ k) :
    trapezoidArea introExampleContinuousSchedule k = 8 := by
  rw [trapezoidArea_eq_wait_decomp introExampleContinuousSchedule (by omega),
    introExampleContinuous_bufferWait]
  have hne : k ≠ 1 := by omega
  simp only [introExampleContinuousSchedule, hne, ↓reduceIte]
  ring

/-- Asymptotic continuous-time average AoI under `introExampleContinuousSchedule` equals `4`. -/
theorem tendsto_timeAvgAoI_introExampleContinuous :
    Tendsto (fun n : ℕ ↦
      (∫ τ in (0 : ℝ)..deliveryTime introExampleContinuousSchedule n,
        continuousAoI introExampleContinuousSchedule τ) /
      deliveryTime introExampleContinuousSchedule n) atTop (𝓝 4) := by
  have hU : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
      (introExampleContinuousSchedule.T (k - 1) + introExampleContinuousSchedule.W k))
      atTop (𝓝 2) := by
    have heq : ∀ᶠ n : ℕ in atTop,
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
          (introExampleContinuousSchedule.T (k - 1) + introExampleContinuousSchedule.W k) =
        2 + (n : ℝ)⁻¹ := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have h_icc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [h_icc, Finset.sum_insert (by simp)]
      have hsum2 : ∑ k ∈ Finset.Icc 2 n,
          (introExampleContinuousSchedule.T (k - 1) + introExampleContinuousSchedule.W k) =
          ∑ _k ∈ Finset.Icc 2 n, (2 : ℝ) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk2 : k ≠ 1 := by
          have := (Finset.mem_Icc.mp hk).1
          omega
        simp [introExampleContinuousSchedule, hk2]
      rw [hsum2, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      simp only [introExampleContinuousSchedule, ↓reduceIte]
      have hcast : ((n + 1 - 2 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        have h1 : 1 ≤ n := by omega
        have h2 : n + 1 - 2 = n - 1 := by omega
        rw [h2, Nat.cast_sub h1, Nat.cast_one]
      rw [hcast]
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn0]
      ring
    have h0 : Tendsto (fun n : ℕ ↦ 2 + (n : ℝ)⁻¹) atTop (𝓝 (2 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h0
    exact h0.congr' (heq.mono fun _ h ↦ h.symm)
  have hQ : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
      trapezoidArea introExampleContinuousSchedule k) atTop (𝓝 8) := by
    have hQ1 : trapezoidArea introExampleContinuousSchedule 1 = 27 / 2 := by
      rw [trapezoidArea_eq_wait_decomp introExampleContinuousSchedule (le_refl 1),
        introExampleContinuous_bufferWait]
      simp only [introExampleContinuousSchedule, ↓reduceIte]
      ring
    have heq : ∀ᶠ n : ℕ in atTop,
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
          trapezoidArea introExampleContinuousSchedule k =
        8 + (11 / 2 : ℝ) * (n : ℝ)⁻¹ := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have h_icc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [h_icc, Finset.sum_insert (by simp), hQ1]
      have hsum2 : ∑ k ∈ Finset.Icc 2 n,
          trapezoidArea introExampleContinuousSchedule k =
          ∑ _k ∈ Finset.Icc 2 n, (8 : ℝ) :=
        Finset.sum_congr rfl fun k hk ↦
          introExampleContinuous_trapezoidArea (Finset.mem_Icc.mp hk).1
      rw [hsum2, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcast : ((n + 1 - 2 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        have h1 : 1 ≤ n := by omega
        have h2 : n + 1 - 2 = n - 1 := by omega
        rw [h2, Nat.cast_sub h1, Nat.cast_one]
      rw [hcast]
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn0]
      ring
    have h0 : Tendsto (fun n : ℕ ↦ 8 + (11 / 2 : ℝ) * (n : ℝ)⁻¹) atTop
        (𝓝 (8 + (11 / 2 : ℝ) * 0)) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
    simpa using h0.congr' (heq.mono fun _ h ↦ h.symm)
  have h_rem : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      (introExampleContinuousSchedule.T n + bufferWait introExampleContinuousSchedule n +
        introExampleContinuousSchedule.C n) ^ 2) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        (introExampleContinuousSchedule.T n + bufferWait introExampleContinuousSchedule n +
          introExampleContinuousSchedule.C n) ^ 2) = fun n : ℕ ↦ 9 * (n : ℝ)⁻¹ := by
      ext n
      rw [introExampleContinuous_bufferWait]
      simp only [introExampleContinuousSchedule]
      ring
    rw [heq]
    have h0 : Tendsto (fun n : ℕ ↦ 9 * (n : ℝ)⁻¹) atTop (𝓝 (9 * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa using h0
  have hmain := tendsto_timeAvgAoI_eq introExampleContinuousSchedule (by norm_num : (0 : ℝ) < 2)
    hU hQ h_rem
  have hdiv : (8 : ℝ) / 2 = 4 := by norm_num
  rwa [hdiv] at hmain

/-- Strict suboptimality of the long-wait policy in the Section 1 example: `4 < 9 / 2`. -/
theorem introExample_continuous_lt_longWait : (4 : ℝ) < 9 / 2 := by
  norm_num

end IntroExample

section StationaryDeterministicPolicy

/-- A stationary deterministic scheduling policy `(f, g, h)` mapping available feedback at
generation time `t_k` to the waiting duration `W_k`:
* `f T_{k-1}` when `t_k < c_{k-1}` (`W_k < D_{k-1}`),
* `g T_{k-1} D_{k-1}` when `c_{k-1} ≤ t_k < c_{k-1} + C_{k-1}`
  (`D_{k-1} ≤ W_k < D_{k-1} + C_{k-1}`),
* `h T_{k-1} D_{k-1} C_{k-1}` when `t_k ≥ c_{k-1} + C_{k-1}` (`W_k ≥ D_{k-1} + C_{k-1}`). -/
@[ext]
structure StationaryDetPolicy where
  /-- Decision rule when packet `k` is generated before packet `k - 1` starts processing. -/
  f : ℝ → ℝ
  /-- Decision rule when packet `k` is generated while packet `k - 1` is being processed. -/
  g : ℝ → ℝ → ℝ
  /-- Decision rule when packet `k` is generated after packet `k - 1` is delivered. -/
  h : ℝ → ℝ → ℝ → ℝ

/-- Consistency relation for waiting time `W` under stationary deterministic policy `π` given
`(T, D, C)`. -/
def StationaryDetPolicy.evalWait (π : StationaryDetPolicy) (T D C W : ℝ) : Prop :=
  (W < D ∧ W = π.f T) ∨
  (D ≤ W ∧ W < D + C ∧ W = π.g T D) ∨
  (D + C ≤ W ∧ W = π.h T D C)

end StationaryDeterministicPolicy

section LongWait

/-- A sample-path schedule `s` satisfies the long-wait constraint if every packet `k ≥ 1` is
generated only after packet `k - 1` is delivered (`t_k ≥ c_{k-1} + C_{k-1}`). -/
def IsLongWaitSchedule (s : TandemSchedule) : Prop :=
  ∀ k ≥ 1, deliveryTime s (k - 1) ≤ genTime s k

/-- Characterization of the long-wait constraint in terms of waiting durations:
`t_k ≥ c_{k-1} + C_{k-1}` holds iff `W_k ≥ D_{k-1} + C_{k-1}` for every `k ≥ 1`. -/
theorem isLongWaitSchedule_iff_wait_ge (s : TandemSchedule) :
    IsLongWaitSchedule s ↔ ∀ k ≥ 1, bufferWait s (k - 1) + s.C (k - 1) ≤ s.W k := by
  constructor
  · intro h k hk
    have h1 := h k hk
    rw [deliveryTime_def, genTime_eq_pred hk] at h1
    rw [bufferWait_def]
    linarith
  · intro h k hk
    have h1 := h k hk
    rw [bufferWait_def] at h1
    rw [deliveryTime_def, genTime_eq_pred hk]
    linarith

/-- Under a long-wait schedule, every packet enters an idle server immediately (`D_k = 0`) and
`W_k ≥ C_{k-1}` for all `k ≥ 1`. -/
theorem longWait_bufferWait_eq_zero {s : TandemSchedule} (hlw : IsLongWaitSchedule s) :
    (∀ k : ℕ, bufferWait s k = 0) ∧ (∀ k ≥ 1, s.C (k - 1) ≤ s.W k) := by
  have hD : ∀ k : ℕ, bufferWait s k = 0 := by
    intro k
    induction k with
    | zero => exact bufferWait_zero s
    | succ m ih =>
      have hw : bufferWait s m + s.C m ≤ s.W (m + 1) :=
        (isLongWaitSchedule_iff_wait_ge s).mp hlw (m + 1) (by omega)
      rw [ih, zero_add] at hw
      rw [bufferWait_succ, ih, zero_add]
      have hnonpos : s.C m - s.W (m + 1) - s.T (m + 1) ≤ 0 := by
        linarith [s.T_nonneg (m + 1)]
      exact max_eq_left hnonpos
  refine ⟨hD, fun k hk ↦ ?_⟩
  have hw := (isLongWaitSchedule_iff_wait_ge s).mp hlw k hk
  rwa [hD (k - 1), zero_add] at hw

/-- Reduction of the stationary AoI objective under a long-wait schedule: since `D_1 = 0`, the
objective equals `renewalAoIRatio μ (fun ω ↦ (S ω).T 0 + (S ω).W 1) + E[T_1 + C_1]`. -/
theorem longWait_stationary_aoiRatio_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : Ω → TandemSchedule) (hlw : ∀ ω, IsLongWaitSchedule (S ω))
    (hQ_stat : ∀ k ≥ 1, ∫ ω, trapezoidArea (S ω) k ∂μ = ∫ ω, trapezoidArea (S ω) 1 ∂μ)
    (hU_stat : ∀ k ≥ 1, ∫ ω, ((S ω).T (k - 1) + (S ω).W k) ∂μ =
      ∫ ω, ((S ω).T 0 + (S ω).W 1) ∂μ)
    (hU_pos : 0 < ∫ ω, ((S ω).T 0 + (S ω).W 1) ∂μ)
    (hind : IndepFun (fun ω ↦ (S ω).T 0 + (S ω).W 1) (fun ω ↦ (S ω).T 1 + (S ω).C 1) μ)
    (hInt_sq : Integrable (fun ω ↦ ((S ω).T 0 + (S ω).W 1) ^ 2) μ)
    (hInt2 : Integrable (fun ω ↦ (S ω).T 0 + (S ω).W 1) μ)
    (hInt3 : Integrable (fun ω ↦ (S ω).T 1 + (S ω).C 1) μ)
    {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, ∫ ω, trapezoidArea (S ω) k ∂μ) /
        (∑ k ∈ Finset.Icc 1 n, ∫ ω, ((S ω).T (k - 1) + (S ω).W k) ∂μ) =
      renewalAoIRatio μ (fun ω ↦ (S ω).T 0 + (S ω).W 1) +
        (∫ ω, ((S ω).T 1 + (S ω).C 1) ∂μ) := by
  have hD1 : ∀ ω, bufferWait (S ω) 1 = 0 := fun ω ↦ (longWait_bufferWait_eq_zero (hlw ω)).1 1
  have hInt1 : Integrable (fun ω ↦
      (1 / 2 : ℝ) * ((S ω).T 0 + (S ω).W 1) *
        ((S ω).T 0 + (S ω).W 1 + 2 * bufferWait (S ω) 1)) μ := by
    have heq : (fun ω ↦ (1 / 2 : ℝ) * ((S ω).T 0 + (S ω).W 1) *
        ((S ω).T 0 + (S ω).W 1 + 2 * bufferWait (S ω) 1)) =
        fun ω ↦ (1 / 2 : ℝ) * ((S ω).T 0 + (S ω).W 1) ^ 2 := by
      ext ω
      rw [hD1 ω]
      ring
    rw [heq]
    exact hInt_sq.const_mul (1 / 2 : ℝ)
  rw [stationary_aoiRatio_eq S hQ_stat hU_stat hU_pos hind hInt1 hInt2 hInt3 hn,
    renewalAoIRatio_def]
  simp_rw [hD1, mul_zero, add_zero, ← sq]

/-- The optimal long-wait policy decision function
`h*(t, c) = max c (β* - t)` where `β* = renewalAoIThreshold μ (fun ω ↦ T ω + C ω)`. -/
@[expose]
noncomputable def optimalLongWaitWait {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T C : Ω → ℝ) (t c : ℝ) : ℝ :=
  max c (renewalAoIThreshold μ (fun ω ↦ T ω + C ω) - t)

/-- Definitional unfolding of `optimalLongWaitWait`. -/
theorem optimalLongWaitWait_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T C : Ω → ℝ) (t c : ℝ) :
    optimalLongWaitWait μ T C t c =
      max c (renewalAoIThreshold μ (fun ω ↦ T ω + C ω) - t) :=
  rfl

/-- Threshold structure of the inter-generation interval under `optimalLongWaitWait`:
`t + h*(t, c) = max β* (t + c)`. -/
theorem optimalLongWait_cycle_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T C : Ω → ℝ) (t c : ℝ) :
    t + optimalLongWaitWait μ T C t c =
      max (renewalAoIThreshold μ (fun ω ↦ T ω + C ω)) (t + c) := by
  rw [optimalLongWaitWait, add_max, add_sub_cancel, max_comm]

/-- Fixed-point equation and positivity for the optimal long-wait threshold `β*`:
`0 < β*` and `E[T + h*(T, C)] = E[(T + h*(T, C))^2] / (2 * β*)`. -/
theorem optimal_longWait_fixedPoint {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T C : Ω → ℝ}
    (hT0 : 0 ≤ᵐ[μ] T) (hC0 : 0 ≤ᵐ[μ] C)
    (hTC_pos : 0 < ∫ ω, (T ω + C ω) ∂μ)
    (hTC_int : Integrable (fun ω ↦ T ω + C ω) μ)
    (hTC_sq : Integrable (fun ω ↦ (T ω + C ω) ^ 2) μ) :
    let β := renewalAoIThreshold μ (fun ω ↦ T ω + C ω)
    0 < β ∧
    ∫ ω, (T ω + optimalLongWaitWait μ T C (T ω) (C ω)) ∂μ =
      (∫ ω, (T ω + optimalLongWaitWait μ T C (T ω) (C ω)) ^ 2 ∂μ) / (2 * β) := by
  have hY0 : 0 ≤ᵐ[μ] fun ω ↦ T ω + C ω := by
    filter_upwards [hT0, hC0] with ω h1 h2
    exact add_nonneg h1 h2
  have hpos := renewalAoIThreshold_pos hY0 hTC_pos hTC_int hTC_sq
  have hfp := integral_max_renewalAoIThreshold_eq hY0 hTC_pos hTC_int hTC_sq
  have heq : (fun ω ↦ T ω + optimalLongWaitWait μ T C (T ω) (C ω)) =
      fun ω ↦ max (T ω + C ω) (renewalAoIThreshold μ (fun ω ↦ T ω + C ω)) := by
    ext ω
    rw [optimalLongWait_cycle_eq, max_comm]
  have heq2 : (fun ω ↦ (T ω + optimalLongWaitWait μ T C (T ω) (C ω)) ^ 2) =
      fun ω ↦ (max (T ω + C ω) (renewalAoIThreshold μ (fun ω ↦ T ω + C ω))) ^ 2 := by
    ext ω
    rw [optimalLongWait_cycle_eq, max_comm]
  refine ⟨hpos, ?_⟩
  rw [heq, heq2]
  exact hfp

/-- Single-cycle global optimality of the threshold long-wait policy: for any long-wait cycle
duration `U ≥ T + C` a.s. with positive mean and finite second moment, the long-wait AoI
under `optimalLongWaitWait` is at most `renewalAoIRatio μ U + E[T_next + C_next]`. -/
theorem optimal_longWait_singleCycle_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T C U : Ω → ℝ}
    (hT0 : 0 ≤ᵐ[μ] T) (hC0 : 0 ≤ᵐ[μ] C)
    (hTC_pos : 0 < ∫ ω, (T ω + C ω) ∂μ)
    (hTC_int : Integrable (fun ω ↦ T ω + C ω) μ)
    (hTC_sq : Integrable (fun ω ↦ (T ω + C ω) ^ 2) μ)
    (hTCU : (fun ω ↦ T ω + C ω) ≤ᵐ[μ] U)
    (hU_pos : 0 < ∫ ω, U ω ∂μ)
    (hU_int : Integrable U μ)
    (hU_sq : Integrable (fun ω ↦ (U ω) ^ 2) μ) (meanNext : ℝ) :
    renewalAoIRatio μ (fun ω ↦ T ω + optimalLongWaitWait μ T C (T ω) (C ω)) + meanNext ≤
      renewalAoIRatio μ U + meanNext := by
  have hY0 : 0 ≤ᵐ[μ] fun ω ↦ T ω + C ω := by
    filter_upwards [hT0, hC0] with ω h1 h2
    exact add_nonneg h1 h2
  have heq : (fun ω ↦ T ω + optimalLongWaitWait μ T C (T ω) (C ω)) =
      fun ω ↦ max (T ω + C ω) (renewalAoIThreshold μ (fun ω ↦ T ω + C ω)) := by
    ext ω
    rw [optimalLongWait_cycle_eq, max_comm]
  rw [heq, renewalAoIRatio_max_threshold_eq hY0 hTC_pos hTC_int hTC_sq]
  exact add_le_add_left
    (renewalAoIThreshold_le_renewalAoIRatio hY0 hTC_pos hTC_int hTC_sq hTCU hU_pos hU_int hU_sq)
    meanNext

/-- Multi-step Cesàro global optimality of the threshold long-wait policy over all causal
long-wait schedules `S`: when `T_k + C_k` are identically distributed for `k ≥ 1`, the stationary
AoI achieved by `optimalLongWaitWait` is at most the `liminf` of the Cesàro renewal AoI quotients
plus `E[T_1 + C_1]`. -/
theorem optimal_longWait_cesaro_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (S : Ω → TandemSchedule)
    (hlw : ∀ ω, IsLongWaitSchedule (S ω))
    (hY0_int : Integrable (fun ω ↦ (S ω).T 0 + (S ω).C 0) μ)
    (hY0_sq : Integrable (fun ω ↦ ((S ω).T 0 + (S ω).C 0) ^ 2) μ)
    (hY1_pos : 0 < ∫ ω, ((S ω).T 1 + (S ω).C 1) ∂μ)
    (h_ident : ∀ k ≥ 1,
      IdentDistrib (fun ω ↦ (S ω).T k + (S ω).C k) (fun ω ↦ (S ω).T 1 + (S ω).C 1) μ μ)
    (hU_int : ∀ k ≥ 1, Integrable (fun ω ↦ (S ω).T (k - 1) + (S ω).W k) μ)
    (hU_sq : ∀ k ≥ 1, Integrable (fun ω ↦ ((S ω).T (k - 1) + (S ω).W k) ^ 2) μ)
    (h_cobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, ∫ ω, ((S ω).T (k - 1) + (S ω).W k) ^ 2 ∂μ) /
        (2 * ∑ k ∈ Finset.Icc 1 n, ∫ ω, ((S ω).T (k - 1) + (S ω).W k) ∂μ)) :=
        by isBoundedDefault) :
    renewalAoIThreshold μ (fun ω ↦ (S ω).T 1 + (S ω).C 1) +
        (∫ ω, ((S ω).T 1 + (S ω).C 1) ∂μ) ≤
      Filter.liminf (fun n : ℕ ↦
        (∑ k ∈ Finset.Icc 1 n, ∫ ω, ((S ω).T (k - 1) + (S ω).W k) ^ 2 ∂μ) /
          (2 * ∑ k ∈ Finset.Icc 1 n, ∫ ω, ((S ω).T (k - 1) + (S ω).W k) ∂μ)) Filter.atTop +
        (∫ ω, ((S ω).T 1 + (S ω).C 1) ∂μ) := by
  have hY0 : ∀ k, 0 ≤ᵐ[μ] fun ω ↦ (S ω).T k + (S ω).C k := fun k ↦
    Eventually.of_forall fun ω ↦ add_nonneg ((S ω).T_nonneg k) ((S ω).C_nonneg k)
  have hYU : ∀ k ≥ 1,
      (fun ω ↦ (S ω).T (k - 1) + (S ω).C (k - 1)) ≤ᵐ[μ]
        fun ω ↦ (S ω).T (k - 1) + (S ω).W k := by
    intro k hk
    refine Eventually.of_forall fun ω ↦ ?_
    have hw := (longWait_bufferWait_eq_zero (hlw ω)).2 k hk
    dsimp only
    linarith
  exact add_le_add_left
    (renewalAoIThreshold_le_liminf_cesaro
      (fun k ω ↦ (S ω).T k + (S ω).C k) (fun k ω ↦ (S ω).T (k - 1) + (S ω).W k)
      hY0 hY0_int hY0_sq hY1_pos h_ident hYU hU_int hU_sq h_cobdd)
    _

end LongWait

end Papers.arxiv_2202_06193
