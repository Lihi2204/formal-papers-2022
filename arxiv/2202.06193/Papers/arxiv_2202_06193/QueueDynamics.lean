module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianhang Zhu and Jie Gong, "Online Scheduling
   of Transmission and Processing for AoI Minimization with Edge Computing", arXiv:2202.06193 (v1),
   https://arxiv.org/abs/2202.06193. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.AgeOfInformation.ContinuousAoI
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tandem Edge-Computing Queue Dynamics and AoI Formulation (`arXiv:2202.06193v1`)

This module formalizes Section 2 (*System Model and Problem Formulation*) of Jianhang Zhu and Jie
Gong, *Online Scheduling of Transmission and Processing for AoI Minimization with Edge Computing*
(`arXiv:2202.06193v1`), modeling the two-hop generate-at-will transmission channel and
work-conserving edge server with infinite FIFO buffer.

## Main declarations

* `Papers.arxiv_2202_06193.TandemSchedule`: sample-path realization `(T, C, W)` of nonnegative
  packet transmission times `T k`, edge-server processing times `C k`, and inter-packet waiting
  times `W k`.
* `Papers.arxiv_2202_06193.genTime`, `Papers.arxiv_2202_06193.arrivalTime`,
  `Papers.arxiv_2202_06193.serverStart`, `Papers.arxiv_2202_06193.deliveryTime`,
  `Papers.arxiv_2202_06193.bufferWait`: packet generation epochs `t_k`, server arrival
  epochs `a_k`, service start epochs `c_k`, destination delivery epochs `d_k`, and buffer waiting
  times `D_k`.
* `Papers.arxiv_2202_06193.trapezoidArea`, `Papers.arxiv_2202_06193.continuousAoI`: `k`-th AoI
  trapezoid area `Q_k` and instantaneous continuous-time AoI `Δ(τ)`.
* `Papers.arxiv_2202_06193.bufferOccupancy_eq_sub`: one-bit server feedback invariant showing
  that when packets `0, ..., k` have arrived at the server and packets `0, ..., l` (`l < k`) have
  been delivered, packet `l + 1` is in service and `Finset.Icc (l + 2) k` (of cardinality
  `k - l - 1`) is the exact set of packets waiting in the buffer.
* `Papers.arxiv_2202_06193.integral_continuousAoI_eq`,
  `Papers.arxiv_2202_06193.trapezoidArea_eq_wait_decomp`,
  `Papers.arxiv_2202_06193.expectation_trapezoidArea_eq`,
  `Papers.arxiv_2202_06193.stationary_aoiRatio_eq`,
  `Papers.arxiv_2202_06193.tendsto_timeAvgAoI_eq`,
  `Papers.arxiv_2202_06193.tendsto_expected_timeAvgAoI_eq`: continuous-time AoI integral
  decomposition, single-period trapezoid expectation factorization, stationary AoI reformulation,
  and asymptotic equivalence between continuous-time average AoI and the trapezoid-area ratio.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory PaperLib Filter Finset
open scoped Topology

namespace Papers.arxiv_2202_06193

/-- A sample-path realization of transmission durations `T k ≥ 0`, edge-server processing
durations `C k ≥ 0`, and post-arrival waiting times `W k ≥ 0` (`k ≥ 1`) in the two-hop status
update system. -/
@[ext]
structure TandemSchedule where
  /-- Transmission duration `T k` of packet `k`. -/
  T : ℕ → ℝ
  /-- Edge-server processing duration `C k` of packet `k`. -/
  C : ℕ → ℝ
  /-- Source waiting duration `W k` after packet `k - 1` arrives at the server (`k ≥ 1`). -/
  W : ℕ → ℝ
  /-- Transmission durations are nonnegative. -/
  T_nonneg : ∀ k, 0 ≤ T k
  /-- Processing durations are nonnegative. -/
  C_nonneg : ∀ k, 0 ≤ C k
  /-- Waiting durations are nonnegative. -/
  W_nonneg : ∀ k, 0 ≤ W k

section SamplePathState

/-- Packet generation epoch `t_k` defined recursively by `t_0 = -T_0 - C_0` and
`t_{k+1} = t_k + T_k + W_{k+1}`. -/
noncomputable def genTime (s : TandemSchedule) : ℕ → ℝ
  | 0 => -s.T 0 - s.C 0
  | k + 1 => genTime s k + s.T k + s.W (k + 1)

/-- Server arrival epoch `a_k = t_k + T_k` of packet `k`. -/
noncomputable def arrivalTime (s : TandemSchedule) (k : ℕ) : ℝ :=
  genTime s k + s.T k

/-- Edge-server service start epoch `c_k` defined recursively by `c_0 = -C_0` and
`c_{k+1} = max (t_{k+1} + T_{k+1}) (c_k + C_k)`. -/
noncomputable def serverStart (s : TandemSchedule) : ℕ → ℝ
  | 0 => -s.C 0
  | k + 1 => max (arrivalTime s (k + 1)) (serverStart s k + s.C k)

/-- Destination delivery epoch `d_k = c_k + C_k` of packet `k`. -/
noncomputable def deliveryTime (s : TandemSchedule) (k : ℕ) : ℝ :=
  serverStart s k + s.C k

/-- Buffer waiting duration `D_k = c_k - t_k - T_k` of packet `k`. -/
noncomputable def bufferWait (s : TandemSchedule) (k : ℕ) : ℝ :=
  serverStart s k - genTime s k - s.T k

/-- The `k`-th AoI trapezoid area
`Q_k = (1 / 2) * (d_k - t_{k-1})^2 - (1 / 2) * (d_k - t_k)^2`. -/
noncomputable def trapezoidArea (s : TandemSchedule) (k : ℕ) : ℝ :=
  ProbabilityTheory.aoiTrapezoidArea (genTime s) (deliveryTime s) k

/-- Instantaneous continuous-time Age of Information `Δ(τ) = τ - U(τ)` at time `τ`. -/
noncomputable def continuousAoI (s : TandemSchedule) (τ : ℝ) : ℝ :=
  ProbabilityTheory.ageOfInformation (genTime s) (deliveryTime s) τ

@[simp]
theorem genTime_zero (s : TandemSchedule) :
    genTime s 0 = -s.T 0 - s.C 0 := rfl

@[simp]
theorem genTime_succ (s : TandemSchedule) (k : ℕ) :
    genTime s (k + 1) = genTime s k + s.T k + s.W (k + 1) := rfl

theorem genTime_eq_pred {s : TandemSchedule} {k : ℕ} (hk : 1 ≤ k) :
    genTime s k = genTime s (k - 1) + s.T (k - 1) + s.W k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  rfl

theorem arrivalTime_def (s : TandemSchedule) (k : ℕ) :
    arrivalTime s k = genTime s k + s.T k := rfl

@[simp]
theorem arrivalTime_zero (s : TandemSchedule) :
    arrivalTime s 0 = -s.C 0 := by
  rw [arrivalTime_def, genTime_zero]
  ring

@[simp]
theorem arrivalTime_succ (s : TandemSchedule) (k : ℕ) :
    arrivalTime s (k + 1) = arrivalTime s k + s.W (k + 1) + s.T (k + 1) := by
  rw [arrivalTime_def, genTime_succ, arrivalTime_def]

@[simp]
theorem serverStart_zero (s : TandemSchedule) :
    serverStart s 0 = -s.C 0 := rfl

@[simp]
theorem serverStart_succ (s : TandemSchedule) (k : ℕ) :
    serverStart s (k + 1) = max (arrivalTime s (k + 1)) (deliveryTime s k) := rfl

theorem serverStart_eq_pred {s : TandemSchedule} {k : ℕ} (hk : 1 ≤ k) :
    serverStart s k = max (genTime s k + s.T k) (serverStart s (k - 1) + s.C (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  rfl

theorem deliveryTime_def (s : TandemSchedule) (k : ℕ) :
    deliveryTime s k = serverStart s k + s.C k := rfl

@[simp]
theorem deliveryTime_zero (s : TandemSchedule) :
    deliveryTime s 0 = 0 := by
  rw [deliveryTime_def, serverStart_zero, neg_add_cancel]

theorem bufferWait_def (s : TandemSchedule) (k : ℕ) :
    bufferWait s k = serverStart s k - genTime s k - s.T k := rfl

theorem bufferWait_eq_sub_arrival (s : TandemSchedule) (k : ℕ) :
    bufferWait s k = serverStart s k - arrivalTime s k := by
  rw [bufferWait_def, arrivalTime_def]
  ring

@[simp]
theorem bufferWait_zero (s : TandemSchedule) :
    bufferWait s 0 = 0 := by
  rw [bufferWait_def, serverStart_zero, genTime_zero]
  ring

/-- Recursive update law `D_{k+1} = max 0 (D_k + C_k - W_{k+1} - T_{k+1})` for buffer waiting
times. -/
theorem bufferWait_succ (s : TandemSchedule) (k : ℕ) :
    bufferWait s (k + 1) =
      max 0 (bufferWait s k + s.C k - s.W (k + 1) - s.T (k + 1)) := by
  rw [bufferWait_eq_sub_arrival, serverStart_succ, deliveryTime_def, arrivalTime_succ]
  have h1 : serverStart s k = arrivalTime s k + bufferWait s k := by
    rw [bufferWait_eq_sub_arrival]
    ring
  rw [h1]
  rcases le_total (arrivalTime s k + s.W (k + 1) + s.T (k + 1))
      (arrivalTime s k + bufferWait s k + s.C k) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_left (by linarith)]
    ring

theorem bufferWait_nonneg (s : TandemSchedule) (k : ℕ) :
    0 ≤ bufferWait s k := by
  rw [bufferWait_eq_sub_arrival, sub_nonneg]
  cases k with
  | zero => rw [arrivalTime_zero, serverStart_zero]
  | succ m => exact le_max_left _ _

theorem trapezoidArea_def (s : TandemSchedule) (k : ℕ) :
    trapezoidArea s k = ProbabilityTheory.aoiTrapezoidArea (genTime s) (deliveryTime s) k := rfl

theorem trapezoidArea_eq (s : TandemSchedule) (k : ℕ) :
    trapezoidArea s k =
      (1 / 2 : ℝ) * (deliveryTime s k - genTime s (k - 1)) ^ 2 -
        (1 / 2 : ℝ) * (deliveryTime s k - genTime s k) ^ 2 := by
  rw [trapezoidArea_def, ProbabilityTheory.aoiTrapezoidArea_def]

theorem continuousAoI_def (s : TandemSchedule) (τ : ℝ) :
    continuousAoI s τ =
      ProbabilityTheory.ageOfInformation (genTime s) (deliveryTime s) τ := rfl

theorem genTime_le_arrivalTime (s : TandemSchedule) (k : ℕ) :
    genTime s k ≤ arrivalTime s k := by
  rw [arrivalTime_def]
  exact le_add_of_nonneg_right (s.T_nonneg k)

theorem arrivalTime_le_serverStart (s : TandemSchedule) (k : ℕ) :
    arrivalTime s k ≤ serverStart s k := by
  rw [← sub_nonneg, ← bufferWait_eq_sub_arrival]
  exact bufferWait_nonneg s k

theorem serverStart_le_deliveryTime (s : TandemSchedule) (k : ℕ) :
    serverStart s k ≤ deliveryTime s k := by
  rw [deliveryTime_def]
  exact le_add_of_nonneg_right (s.C_nonneg k)

theorem arrivalTime_le_deliveryTime (s : TandemSchedule) (k : ℕ) :
    arrivalTime s k ≤ deliveryTime s k :=
  (arrivalTime_le_serverStart s k).trans (serverStart_le_deliveryTime s k)

theorem genTime_mono (s : TandemSchedule) : Monotone (genTime s) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [genTime_succ]
  linarith [s.T_nonneg k, s.W_nonneg (k + 1)]

theorem arrivalTime_mono (s : TandemSchedule) : Monotone (arrivalTime s) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [arrivalTime_succ]
  linarith [s.W_nonneg (k + 1), s.T_nonneg (k + 1)]

theorem serverStart_mono (s : TandemSchedule) : Monotone (serverStart s) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [serverStart_succ, deliveryTime_def]
  exact (serverStart_le_deliveryTime s k).trans (le_max_right _ _)

theorem deliveryTime_mono (s : TandemSchedule) : Monotone (deliveryTime s) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [deliveryTime_def (k := k + 1), serverStart_succ]
  exact (le_max_right _ _).trans (le_add_of_nonneg_right (s.C_nonneg (k + 1)))

theorem deliveryTime_sub_genTime (s : TandemSchedule) (k : ℕ) :
    deliveryTime s k - genTime s k = s.T k + bufferWait s k + s.C k := by
  rw [deliveryTime_def, bufferWait_def]
  ring

end SamplePathState

section FeedbackAndBuffer

/-- Section 2.1 one-bit feedback and buffer occupancy invariant: if packets `0, ..., k` have
arrived at the edge server by time `τ` (`a_k ≤ τ < a_{k+1}`) and packets `0, ..., l` (`l < k`)
have been delivered to the destination (`d_l ≤ τ < d_{l+1}`), then:
1. Packet `l + 1` is actively being processed by the edge server (`c_{l+1} ≤ τ < d_{l+1}`), and
2. The exact set of packets waiting in the buffer at time `τ` is `Finset.Icc (l + 2) k`, which has
   cardinality `k - l - 1`. -/
theorem bufferOccupancy_eq_sub (s : TandemSchedule) {k l : ℕ} {τ : ℝ}
    (hlk : l < k)
    (harr₁ : arrivalTime s k ≤ τ) (harr₂ : τ < arrivalTime s (k + 1))
    (hdel₁ : deliveryTime s l ≤ τ) (hdel₂ : τ < deliveryTime s (l + 1)) :
    (serverStart s (l + 1) ≤ τ ∧ τ < deliveryTime s (l + 1)) ∧
    (∀ m : ℕ, (arrivalTime s m ≤ τ ∧ τ < serverStart s m) ↔ m ∈ Finset.Icc (l + 2) k) ∧
    (Finset.Icc (l + 2) k).card = k - l - 1 := by
  have hsrv_l1 : serverStart s (l + 1) ≤ τ := by
    rw [serverStart_succ]
    exact max_le (harr₁.trans' (arrivalTime_mono s hlk)) hdel₁
  refine ⟨⟨hsrv_l1, hdel₂⟩, fun m ↦ ?_, ?_⟩
  · rw [Finset.mem_Icc]
    constructor
    · rintro ⟨hm_arr, hm_srv⟩
      have hmk : m ≤ k := by
        by_contra! hgt
        exact absurd hm_arr (not_le_of_gt (harr₂.trans_le (arrivalTime_mono s hgt)))
      have hm_ge : l + 2 ≤ m := by
        by_contra! hlt
        rcases le_or_gt m l with hml | hml
        · have hm_del : deliveryTime s m ≤ τ := (deliveryTime_mono s hml).trans hdel₁
          exact absurd hm_srv (not_lt_of_ge ((serverStart_le_deliveryTime s m).trans hm_del))
        · have h_eq : m = l + 1 := by omega
          subst h_eq
          exact absurd hm_srv (not_lt_of_ge hsrv_l1)
      exact ⟨hm_ge, hmk⟩
    · rintro ⟨hm_ge, hmk⟩
      refine ⟨(arrivalTime_mono s hmk).trans harr₁, ?_⟩
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hrl : l + 1 ≤ r := by omega
      have hdel_le : deliveryTime s (l + 1) ≤ serverStart s (r + 1) := by
        rw [serverStart_succ]
        exact (deliveryTime_mono s hrl).trans (le_max_right _ _)
      rw [hr]
      exact hdel₂.trans_le hdel_le
  · rw [Nat.card_Icc]
    omega

end FeedbackAndBuffer

section AoIFormulation

/-- On the half-open inter-delivery interval `[d_{k-1}, d_k)` for `k ≥ 1`, the continuous-time
Age of Information equals `τ - t_{k-1}`. -/
theorem continuousAoI_eq_on_Ico (s : TandemSchedule) {k : ℕ} {τ : ℝ}
    (hk : 1 ≤ k) (h₁ : deliveryTime s (k - 1) ≤ τ) (h₂ : τ < deliveryTime s k) :
    continuousAoI s τ = τ - genTime s (k - 1) :=
  ProbabilityTheory.ageOfInformation_eq_on_Ico hk (deliveryTime_mono s) h₁ h₂

/-- Cumulative continuous-time AoI integral over `[0, d_n]` expressed in terms of the trapezoid
areas `Q_1, ..., Q_n`, the terminal system time `T_n + D_n + C_n`, and the initial AoI
`T_0 + C_0`. -/
theorem integral_continuousAoI_eq (s : TandemSchedule) (n : ℕ)
    (hd_top : Tendsto (deliveryTime s) atTop atTop) :
    ∫ τ in (0 : ℝ)..deliveryTime s n, continuousAoI s τ =
      (∑ k ∈ Finset.Icc 1 n, trapezoidArea s k) +
        (1 / 2 : ℝ) * (s.T n + bufferWait s n + s.C n) ^ 2 -
        (1 / 2 : ℝ) * (s.T 0 + s.C 0) ^ 2 := by
  have hint := ProbabilityTheory.sum_aoiTrapezoidArea_eq_integral
    (genTime s) (deliveryTime s) n (deliveryTime_zero s) (deliveryTime_mono s) hd_top
  simp only [continuousAoI_def, trapezoidArea_def]
  rw [hint, deliveryTime_sub_genTime, genTime_zero]
  ring

/-- Sample-path trapezoid area factorization (Section 2.2, lines 127–131): for `k ≥ 1`,
`Q_k = (1 / 2) * (T_{k-1} + W_k) * (T_{k-1} + W_k + 2 * D_k) + (T_{k-1} + W_k) * (T_k + C_k)`. -/
theorem trapezoidArea_eq_wait_decomp (s : TandemSchedule) {k : ℕ} (hk : 1 ≤ k) :
    trapezoidArea s k =
      (1 / 2 : ℝ) * (s.T (k - 1) + s.W k) * (s.T (k - 1) + s.W k + 2 * bufferWait s k) +
        (s.T (k - 1) + s.W k) * (s.T k + s.C k) := by
  have h1 := ProbabilityTheory.aoiTrapezoidArea_decomp (genTime s) (deliveryTime s) k hk
  have hgen : genTime s k - genTime s (k - 1) = s.T (k - 1) + s.W k := by
    rw [genTime_eq_pred hk]
    ring
  have hdel : deliveryTime s k - genTime s k = s.T k + bufferWait s k + s.C k :=
    deliveryTime_sub_genTime s k
  rw [trapezoidArea_def, h1, hgen, hdel]
  ring

/-- Expectation factorization of the `k`-th AoI trapezoid area (Eqs. (8)–(9)): when the cycle
interval `T_{k-1} + W_k` is independent of the next packet's transmission-plus-processing time
`T_k + C_k`, `E[Q_k]` splits into `(1/2) E[(T_{k-1} + W_k)(T_{k-1} + W_k + 2 D_k)]` plus
`E[T_{k-1} + W_k] * E[T_k + C_k]`. -/
theorem expectation_trapezoidArea_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : Ω → TandemSchedule) {k : ℕ} (hk : 1 ≤ k)
    (hind : IndepFun (fun ω ↦ (S ω).T (k - 1) + (S ω).W k)
      (fun ω ↦ (S ω).T k + (S ω).C k) μ)
    (hInt1 : Integrable (fun ω ↦
      (1 / 2 : ℝ) * ((S ω).T (k - 1) + (S ω).W k) *
        ((S ω).T (k - 1) + (S ω).W k + 2 * bufferWait (S ω) k)) μ)
    (hInt2 : Integrable (fun ω ↦ (S ω).T (k - 1) + (S ω).W k) μ)
    (hInt3 : Integrable (fun ω ↦ (S ω).T k + (S ω).C k) μ) :
    ∫ ω, trapezoidArea (S ω) k ∂μ =
      (1 / 2 : ℝ) * ∫ ω, ((S ω).T (k - 1) + (S ω).W k) *
          ((S ω).T (k - 1) + (S ω).W k + 2 * bufferWait (S ω) k) ∂μ +
        (∫ ω, ((S ω).T (k - 1) + (S ω).W k) ∂μ) * (∫ ω, ((S ω).T k + (S ω).C k) ∂μ) := by
  have h_eq : (fun ω ↦ trapezoidArea (S ω) k) =
      fun ω ↦ (1 / 2 : ℝ) * ((S ω).T (k - 1) + (S ω).W k) *
          ((S ω).T (k - 1) + (S ω).W k + 2 * bufferWait (S ω) k) +
        ((S ω).T (k - 1) + (S ω).W k) * ((S ω).T k + (S ω).C k) := by
    funext ω
    exact trapezoidArea_eq_wait_decomp (S ω) hk
  have hprod : Integrable (fun ω ↦
      ((S ω).T (k - 1) + (S ω).W k) * ((S ω).T k + (S ω).C k)) μ :=
    ProbabilityTheory.IndepFun.integrable_mul hind hInt2 hInt3
  rw [h_eq, integral_add hInt1 hprod,
    ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral
      hind hInt2.aestronglyMeasurable hInt3.aestronglyMeasurable]
  congr 1
  simpa only [mul_assoc] using
    (integral_const_mul (1 / 2 : ℝ) (fun ω ↦ ((S ω).T (k - 1) + (S ω).W k) *
      ((S ω).T (k - 1) + (S ω).W k + 2 * bufferWait (S ω) k)))

/-- Stationary AoI reformulation (Eqs. (7) and (10)): under stationary cycle expectations and
positive mean cycle length `E[T_0 + W_1] > 0`, the `n`-step expected AoI ratio equals
`E[(T_0 + W_1)(T_0 + W_1 + 2 D_1)] / (2 E[T_0 + W_1]) + E[T_1 + C_1]` for every `n ≥ 1`. -/
theorem stationary_aoiRatio_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : Ω → TandemSchedule)
    (hQ_stat : ∀ k ≥ 1, ∫ ω, trapezoidArea (S ω) k ∂μ = ∫ ω, trapezoidArea (S ω) 1 ∂μ)
    (hU_stat : ∀ k ≥ 1, ∫ ω, ((S ω).T (k - 1) + (S ω).W k) ∂μ =
      ∫ ω, ((S ω).T 0 + (S ω).W 1) ∂μ)
    (hU_pos : 0 < ∫ ω, ((S ω).T 0 + (S ω).W 1) ∂μ)
    (hind : IndepFun (fun ω ↦ (S ω).T 0 + (S ω).W 1) (fun ω ↦ (S ω).T 1 + (S ω).C 1) μ)
    (hInt1 : Integrable (fun ω ↦
      (1 / 2 : ℝ) * ((S ω).T 0 + (S ω).W 1) *
        ((S ω).T 0 + (S ω).W 1 + 2 * bufferWait (S ω) 1)) μ)
    (hInt2 : Integrable (fun ω ↦ (S ω).T 0 + (S ω).W 1) μ)
    (hInt3 : Integrable (fun ω ↦ (S ω).T 1 + (S ω).C 1) μ)
    {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, ∫ ω, trapezoidArea (S ω) k ∂μ) /
        (∑ k ∈ Finset.Icc 1 n, ∫ ω, ((S ω).T (k - 1) + (S ω).W k) ∂μ) =
      (∫ ω, ((S ω).T 0 + (S ω).W 1) *
          ((S ω).T 0 + (S ω).W 1 + 2 * bufferWait (S ω) 1) ∂μ) /
          (2 * ∫ ω, ((S ω).T 0 + (S ω).W 1) ∂μ) +
        (∫ ω, ((S ω).T 1 + (S ω).C 1) ∂μ) := by
  have hsumQ : ∑ k ∈ Finset.Icc 1 n, ∫ ω, trapezoidArea (S ω) k ∂μ =
      (n : ℝ) * ∫ ω, trapezoidArea (S ω) 1 ∂μ := by
    rw [Finset.sum_congr rfl fun k hk ↦ hQ_stat k (Finset.mem_Icc.mp hk).1,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hsumU : ∑ k ∈ Finset.Icc 1 n, ∫ ω, ((S ω).T (k - 1) + (S ω).W k) ∂μ =
      (n : ℝ) * ∫ ω, ((S ω).T 0 + (S ω).W 1) ∂μ := by
    rw [Finset.sum_congr rfl fun k hk ↦ hU_stat k (Finset.mem_Icc.mp hk).1,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hE1 : ∫ ω, trapezoidArea (S ω) 1 ∂μ =
      (1 / 2 : ℝ) * ∫ ω, ((S ω).T 0 + (S ω).W 1) *
          ((S ω).T 0 + (S ω).W 1 + 2 * bufferWait (S ω) 1) ∂μ +
        (∫ ω, ((S ω).T 0 + (S ω).W 1) ∂μ) * (∫ ω, ((S ω).T 1 + (S ω).C 1) ∂μ) := by
    simpa only [Nat.sub_self] using
      expectation_trapezoidArea_eq S (le_refl 1) hind hInt1 hInt2 hInt3
  rw [hsumQ, hsumU, hE1]
  field_simp [hn_pos.ne', hU_pos.ne']

private lemma tendsto_inv_mul_of_tendsto_atTop {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * f n) atTop (𝓝 c)) :
    Tendsto f atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  have hc2 : 0 < c / 2 := half_pos hc
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hf (c / 2) hc2
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (M / (c / 2))
  refine ⟨max N₁ (max N₂ 1), fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < n :=
    Nat.cast_pos.mpr ((le_trans (le_max_right _ _) (le_max_right _ _)).trans hn)
  have hdist : |(n : ℝ)⁻¹ * f n - c| < c / 2 := hN₁ n hn1
  have hlow : c / 2 ≤ (n : ℝ)⁻¹ * f n := by linarith [(abs_sub_lt_iff.mp hdist).2]
  have hn_ge : M / (c / 2) ≤ n := hN₂.trans (Nat.cast_le.mpr hn2)
  have hmul : M ≤ (n : ℝ) * (c / 2) := (div_le_iff₀ hc2).mp hn_ge
  have hmul2 : (n : ℝ) * (c / 2) ≤ (n : ℝ) * ((n : ℝ)⁻¹ * f n) :=
    mul_le_mul_of_nonneg_left hlow hn_pos.le
  have heq : (n : ℝ) * ((n : ℝ)⁻¹ * f n) = f n := by
    field_simp [hn_pos.ne']
  linarith

private lemma tendsto_inv_mul_eq_zero_of_sq_tendsto_zero {g : ℕ → ℝ}
    (hg : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (g n) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * g n) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * (g n) ^ 2))
      atTop (𝓝 (0 * 0)) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hg
  rw [mul_zero] at h0
  have hsq : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ * g n) ^ 2) atTop (𝓝 0) :=
    h0.congr fun n ↦ by ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsq.sqrt

private lemma genTime_sub_zero (s : TandemSchedule) (n : ℕ) :
    genTime s n - genTime s 0 = ∑ k ∈ Finset.Icc 1 n, (s.T (k - 1) + s.W k) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel, genTime_succ]
    linarith

private lemma deliveryTime_eq_sum (s : TandemSchedule) (n : ℕ) :
    deliveryTime s n =
      (∑ k ∈ Finset.Icc 1 n, (s.T (k - 1) + s.W k)) +
        (s.T n + bufferWait s n + s.C n) - (s.T 0 + s.C 0) := by
  have hgen := genTime_sub_zero s n
  have hsub := deliveryTime_sub_genTime s n
  rw [genTime_zero] at hgen
  linarith

private lemma tendsto_natCast_inv_mul_const (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * c) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * c) atTop (𝓝 (0 * c)) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const c
  rwa [zero_mul] at h0

private lemma tendsto_natCast_inv_mul_half {f : ℕ → ℝ}
    (hf : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * f n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ((1 / 2 : ℝ) * f n)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ((n : ℝ)⁻¹ * f n))
      atTop (𝓝 ((1 / 2 : ℝ) * 0)) :=
    tendsto_const_nhds.mul hf
  rw [mul_zero] at h0
  exact h0.congr fun n ↦ by ring

private lemma integrable_sum_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : ℕ → Ω → ℝ) (hf : ∀ k, Integrable (f k) μ) (n : ℕ) :
    Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 n, f k ω) μ := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h_eq : (fun ω ↦ ∑ k ∈ Finset.Icc 1 (m + 1), f k ω) =
        fun ω ↦ (∑ k ∈ Finset.Icc 1 m, f k ω) + f (m + 1) ω := by
      funext ω
      exact Finset.sum_Icc_succ_top (by omega) _
    rw [h_eq]
    exact ih.add (hf (m + 1))

private lemma integral_sum_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : ℕ → Ω → ℝ) (hf : ∀ k, Integrable (f k) μ) (n : ℕ) :
    ∫ ω, (∑ k ∈ Finset.Icc 1 n, f k ω) ∂μ = ∑ k ∈ Finset.Icc 1 n, ∫ ω, f k ω ∂μ := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h_eq : (fun ω ↦ ∑ k ∈ Finset.Icc 1 (m + 1), f k ω) =
        fun ω ↦ (∑ k ∈ Finset.Icc 1 m, f k ω) + f (m + 1) ω := by
      funext ω
      exact Finset.sum_Icc_succ_top (by omega) _
    rw [h_eq, integral_add (integrable_sum_Icc f hf m) (hf (m + 1)), ih,
      Finset.sum_Icc_succ_top (by omega)]

/-- Sample-path asymptotic equivalence between the continuous-time average AoI
`(∫ τ in 0..d_n, Δ(τ)) / d_n` and the trapezoid ratio
`(∑_{k=1}^n Q_k) / ∑_{k=1}^n (T_{k-1} + W_k)` whenever the empirical averages converge to
`(μ_U, μ_Q)` with `μ_U > 0` and the terminal squared system time is `o(n)`. -/
theorem tendsto_timeAvgAoI_eq (s : TandemSchedule) {μ_U μ_Q : ℝ} (hμU : 0 < μ_U)
    (hU : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, (s.T (k - 1) + s.W k))
      atTop (𝓝 μ_U))
    (hQ : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, trapezoidArea s k)
      atTop (𝓝 μ_Q))
    (h_rem : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (s.T n + bufferWait s n + s.C n) ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      (∫ τ in (0 : ℝ)..deliveryTime s n, continuousAoI s τ) / deliveryTime s n)
      atTop (𝓝 (μ_Q / μ_U)) := by
  have h_sys_lin : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (s.T n + bufferWait s n + s.C n))
      atTop (𝓝 0) :=
    tendsto_inv_mul_eq_zero_of_sq_tendsto_zero h_rem
  have hd_avg : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * deliveryTime s n) atTop (𝓝 μ_U) := by
    have hsum := (hU.add h_sys_lin).sub (tendsto_natCast_inv_mul_const (s.T 0 + s.C 0))
    rw [add_zero, sub_zero] at hsum
    exact hsum.congr fun n ↦ by
      rw [deliveryTime_eq_sum s n]
      ring
  have hd_top : Tendsto (deliveryTime s) atTop atTop :=
    tendsto_inv_mul_of_tendsto_atTop hμU hd_avg
  have hint_avg : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∫ τ in (0 : ℝ)..deliveryTime s n, continuousAoI s τ) atTop (𝓝 μ_Q) := by
    have hsum := (hQ.add (tendsto_natCast_inv_mul_half h_rem)).sub
      (tendsto_natCast_inv_mul_const ((1 / 2 : ℝ) * (s.T 0 + s.C 0) ^ 2))
    rw [add_zero, sub_zero] at hsum
    exact hsum.congr fun n ↦ by
      rw [integral_continuousAoI_eq s n hd_top]
      ring
  have hdiv := hint_avg.div hd_avg hμU.ne'
  refine hdiv.congr' ?_
  filter_upwards [eventually_ne_atTop 0, hd_top.eventually_gt_atTop 0] with n hn hd_pos
  have hn' : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn)
  dsimp only [Pi.div_apply]
  rw [div_eq_div_iff (mul_ne_zero hn' hd_pos.ne') hd_pos.ne']
  ring

/-- Expected-value asymptotic equivalence between the continuous-time expected AoI ratio
`E[∫ τ in 0..d_n, Δ(τ)] / E[d_n]` and the trapezoid expectation ratio
`(∑_{k=1}^n E[Q_k]) / ∑_{k=1}^n E[T_{k-1} + W_k]` when the expected terminal squared system
time is `o(n)`. -/
theorem tendsto_expected_timeAvgAoI_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : Ω → TandemSchedule) {μ_U μ_Q : ℝ} (hμU : 0 < μ_U)
    (hd_top : ∀ ω, Tendsto (deliveryTime (S ω)) atTop atTop)
    (hQ_int : ∀ k, Integrable (fun ω ↦ trapezoidArea (S ω) k) μ)
    (hU_int : ∀ k, Integrable (fun ω ↦ (S ω).T (k - 1) + (S ω).W k) μ)
    (h_sys_sq_int : ∀ n, Integrable (fun ω ↦
      ((S ω).T n + bufferWait (S ω) n + (S ω).C n) ^ 2) μ)
    (h_sys_int : ∀ n, Integrable (fun ω ↦
      (S ω).T n + bufferWait (S ω) n + (S ω).C n) μ)
    (h_init_sq_int : Integrable (fun ω ↦ ((S ω).T 0 + (S ω).C 0) ^ 2) μ)
    (h_init_int : Integrable (fun ω ↦ (S ω).T 0 + (S ω).C 0) μ)
    (hU : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
      ∫ ω, ((S ω).T (k - 1) + (S ω).W k) ∂μ) atTop (𝓝 μ_U))
    (hQ : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
      ∫ ω, trapezoidArea (S ω) k ∂μ) atTop (𝓝 μ_Q))
    (h_rem : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ∫ ω, ((S ω).T n + bufferWait (S ω) n + (S ω).C n) ^ 2 ∂μ) atTop (𝓝 0))
    (h_rem_lin : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ∫ ω, ((S ω).T n + bufferWait (S ω) n + (S ω).C n) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      (∫ ω, (∫ τ in (0 : ℝ)..deliveryTime (S ω) n, continuousAoI (S ω) τ) ∂μ) /
        (∫ ω, deliveryTime (S ω) n ∂μ))
      atTop (𝓝 (μ_Q / μ_U)) := by
  have hd_int_eq : ∀ n, ∫ ω, deliveryTime (S ω) n ∂μ =
      (∑ k ∈ Finset.Icc 1 n, ∫ ω, ((S ω).T (k - 1) + (S ω).W k) ∂μ) +
        (∫ ω, ((S ω).T n + bufferWait (S ω) n + (S ω).C n) ∂μ) -
        (∫ ω, ((S ω).T 0 + (S ω).C 0) ∂μ) := by
    intro n
    have hsum_int := integrable_sum_Icc (fun k ω ↦ (S ω).T (k - 1) + (S ω).W k) hU_int n
    have h_fn : (fun ω ↦ deliveryTime (S ω) n) =
        fun ω ↦ ((∑ k ∈ Finset.Icc 1 n, ((S ω).T (k - 1) + (S ω).W k)) +
          ((S ω).T n + bufferWait (S ω) n + (S ω).C n)) - ((S ω).T 0 + (S ω).C 0) := by
      funext ω
      exact deliveryTime_eq_sum (S ω) n
    rw [h_fn,
      integral_sub (f := fun ω ↦ (∑ k ∈ Finset.Icc 1 n, ((S ω).T (k - 1) + (S ω).W k)) +
        ((S ω).T n + bufferWait (S ω) n + (S ω).C n))
        (g := fun ω ↦ (S ω).T 0 + (S ω).C 0) (hsum_int.add (h_sys_int n)) h_init_int,
      integral_add (f := fun ω ↦ ∑ k ∈ Finset.Icc 1 n, ((S ω).T (k - 1) + (S ω).W k))
        (g := fun ω ↦ (S ω).T n + bufferWait (S ω) n + (S ω).C n) hsum_int (h_sys_int n),
      integral_sum_Icc (fun k ω ↦ (S ω).T (k - 1) + (S ω).W k) hU_int n]
  have hint_eq : ∀ n, ∫ ω, (∫ τ in (0 : ℝ)..deliveryTime (S ω) n, continuousAoI (S ω) τ) ∂μ =
      (∑ k ∈ Finset.Icc 1 n, ∫ ω, trapezoidArea (S ω) k ∂μ) +
        (1 / 2 : ℝ) * (∫ ω, ((S ω).T n + bufferWait (S ω) n + (S ω).C n) ^ 2 ∂μ) -
        (1 / 2 : ℝ) * (∫ ω, ((S ω).T 0 + (S ω).C 0) ^ 2 ∂μ) := by
    intro n
    have hsum_int := integrable_sum_Icc (fun k ω ↦ trapezoidArea (S ω) k) hQ_int n
    have h1 : Integrable (fun ω ↦
        (1 / 2 : ℝ) * ((S ω).T n + bufferWait (S ω) n + (S ω).C n) ^ 2) μ :=
      (h_sys_sq_int n).const_mul _
    have h2 : Integrable (fun ω ↦ (1 / 2 : ℝ) * ((S ω).T 0 + (S ω).C 0) ^ 2) μ :=
      h_init_sq_int.const_mul _
    have h_fn : (fun ω ↦ ∫ τ in (0 : ℝ)..deliveryTime (S ω) n, continuousAoI (S ω) τ) =
        fun ω ↦ ((∑ k ∈ Finset.Icc 1 n, trapezoidArea (S ω) k) +
          (1 / 2 : ℝ) * ((S ω).T n + bufferWait (S ω) n + (S ω).C n) ^ 2) -
          (1 / 2 : ℝ) * ((S ω).T 0 + (S ω).C 0) ^ 2 := by
      funext ω
      exact integral_continuousAoI_eq (S ω) n (hd_top ω)
    rw [h_fn,
      integral_sub (f := fun ω ↦ (∑ k ∈ Finset.Icc 1 n, trapezoidArea (S ω) k) +
        (1 / 2 : ℝ) * ((S ω).T n + bufferWait (S ω) n + (S ω).C n) ^ 2)
        (g := fun ω ↦ (1 / 2 : ℝ) * ((S ω).T 0 + (S ω).C 0) ^ 2)
        (hsum_int.add h1) h2,
      integral_add (f := fun ω ↦ ∑ k ∈ Finset.Icc 1 n, trapezoidArea (S ω) k)
        (g := fun ω ↦ (1 / 2 : ℝ) * ((S ω).T n + bufferWait (S ω) n + (S ω).C n) ^ 2)
        hsum_int h1,
      integral_sum_Icc (fun k ω ↦ trapezoidArea (S ω) k) hQ_int n,
      integral_const_mul, integral_const_mul]
  have hd_avg : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ ω, deliveryTime (S ω) n ∂μ)
      atTop (𝓝 μ_U) := by
    have hsum := (hU.add h_rem_lin).sub
      (tendsto_natCast_inv_mul_const (∫ ω, ((S ω).T 0 + (S ω).C 0) ∂μ))
    rw [add_zero, sub_zero] at hsum
    exact hsum.congr fun n ↦ by
      rw [hd_int_eq n]
      ring
  have hd_top_int : Tendsto (fun n : ℕ ↦ ∫ ω, deliveryTime (S ω) n ∂μ) atTop atTop :=
    tendsto_inv_mul_of_tendsto_atTop hμU hd_avg
  have hint_avg : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∫ ω, (∫ τ in (0 : ℝ)..deliveryTime (S ω) n, continuousAoI (S ω) τ) ∂μ)
      atTop (𝓝 μ_Q) := by
    have hsum := (hQ.add (tendsto_natCast_inv_mul_half h_rem)).sub
      (tendsto_natCast_inv_mul_const
        ((1 / 2 : ℝ) * ∫ ω, ((S ω).T 0 + (S ω).C 0) ^ 2 ∂μ))
    rw [add_zero, sub_zero] at hsum
    exact hsum.congr fun n ↦ by
      rw [hint_eq n]
      ring
  have hdiv := hint_avg.div hd_avg hμU.ne'
  refine hdiv.congr' ?_
  filter_upwards [eventually_ne_atTop 0, hd_top_int.eventually_gt_atTop 0] with n hn hd_pos
  have hn' : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn)
  dsimp only [Pi.div_apply]
  rw [div_eq_div_iff (mul_ne_zero hn' hd_pos.ne') hd_pos.ne']
  ring

end AoIFormulation

end Papers.arxiv_2202_06193
