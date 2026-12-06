module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Fu, Yong Zhou, Yuanming Shi, Chunxiao
   Jiang, Wei Zhang, "UAV-Assisted Multi-Cluster Over-the-Air Computation", arXiv:2210.10963
   (v1), https://arxiv.org/abs/2210.10963. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Positivity

/-!
# Network Architecture, Channel Model, and MSE Formulation

Core domain structures, channel coefficients, feasibility predicates, and instantaneous mean-square
error (MSE) formulas for UAV-assisted multi-cluster over-the-air computation (AirComp).

## Main declarations

- `Papers.arxiv_2210_10963.AirCompNetwork`: Network, channel, and physical constraint parameters
  (UAVs, clusters, time slots, device coordinates in `EuclideanSpace ℝ (Fin 2)`, altitude,
  path-loss exponent, noise variance, power budgets, speed, and inter-UAV separation).
- `Papers.arxiv_2210_10963.channelDist`, `Papers.arxiv_2210_10963.channelGain`,
  `Papers.arxiv_2210_10963.channelCoeff`: Line-of-sight UAV-to-device channel model.
- `Papers.arxiv_2210_10963.IsBinarySchedule`, `Papers.arxiv_2210_10963.IsRelaxedSchedule`,
  `Papers.arxiv_2210_10963.MeetsMinTasks`, `Papers.arxiv_2210_10963.IsFeasibleTrajectory`,
  `Papers.arxiv_2210_10963.WithinPowerBudget`, `Papers.arxiv_2210_10963.IsNonnegNormFactor`:
  Feasibility constraints for the joint design.
- `Papers.arxiv_2210_10963.complexSlotMse`, `Papers.arxiv_2210_10963.alignedSlotMse`,
  `Papers.arxiv_2210_10963.clusterSlotMse`: Instantaneous MSE and its error-component split.
- `Papers.arxiv_2210_10963.concreteAirCompNetwork`: Non-degenerate concrete network instance.

## Source correspondence

`multiUAV_draft.tex` (`arXiv:2210.10963v1`, Section II.A–B):
- `\eqref{Eq:channel}`, `\eqref{Eq:distance}`: `channelDist`, `channelGain`, `channelCoeff`.
- `\eqref{Cons:A UAV}`, `\eqref{Cons:A cluster}`, `\eqref{Cons:A binary}`: `IsBinarySchedule`.
- `\eqref{sum p}`, `\eqref{Cons:power}`: `WithinPowerBudget`.
- `\eqref{Cons:Q position}`, `\eqref{Cons:Q speed}`, `\eqref{Cons:Q collision}`:
  `IsFeasibleTrajectory`.
- `\eqref{Cons:normalizing factor}`: `IsNonnegNormFactor`.
- `\eqref{Eq:instant MSE-m}`, `\eqref{Neq:instantaneous MSE}`, `\eqref{Eq:instant MSE}`, Remark 1:
  `complexSlotMse`, `alignedSlotMse`, `clusterSlotMse`, `clusterSlotMse_eq_components`.

## Formalization Notes

- In `\eqref{Eq:instant MSE-m}` (`multiUAV_draft.tex:289`), the complex factors
  `\eta_{l,m}[n] b_k[n] h_{k,m}[n] - 1` and `\eta_{l,m}[n]` are written squared without modulus
  bars. We use the modulus-squared norms `‖·‖ ^ 2` throughout `complexSlotMse`.
- In `\eqref{Cons:normalizing factor}` (`multiUAV_draft.tex:344`), `\eta_m[n]` is a subscript typo
  for `\eta_{l,m}[n]`.
-/

public section

namespace Papers.arxiv_2210_10963

open Finset

/-- Network, channel, and physical constraint parameters for UAV-assisted multi-cluster AirComp. -/
structure AirCompNetwork where
  /-- Number of UAVs `M`. -/
  numUAVs : ℕ
  /-- Number of ground device clusters `L`. -/
  numClusters : ℕ
  /-- Number of discrete time slots `N`. -/
  numSlots : ℕ
  /-- Number of ground devices `K_l` in cluster `l`. -/
  clusterSize : Fin numClusters → ℕ
  /-- Positivity of `M`. -/
  numUAVs_pos : 0 < numUAVs
  /-- Positivity of `L`. -/
  numClusters_pos : 0 < numClusters
  /-- Positivity of `N`. -/
  numSlots_pos : 0 < numSlots
  /-- Positivity of each `K_l`. -/
  clusterSize_pos : ∀ l, 0 < clusterSize l
  /-- Common flight altitude `H > 0`. -/
  altitude : ℝ
  /-- Positivity of `H`. -/
  altitude_pos : 0 < altitude
  /-- Path-loss exponent `γ ≥ 2`. -/
  pathLossExp : ℝ
  /-- Standing assumption `2 ≤ γ`. -/
  pathLossExp_ge_two : 2 ≤ pathLossExp
  /-- Reference channel power gain `β₀ > 0` at `d₀ = 1` m. -/
  refChannelGain : ℝ
  /-- Positivity of `β₀`. -/
  refChannelGain_pos : 0 < refChannelGain
  /-- Additive white Gaussian noise variance `σ² > 0`. -/
  noiseVar : ℝ
  /-- Positivity of `σ²`. -/
  noiseVar_pos : 0 < noiseVar
  /-- Mission duration `T > 0`. -/
  missionDuration : ℝ
  /-- Positivity of `T`. -/
  missionDuration_pos : 0 < missionDuration
  /-- Instantaneous MSE tolerance `ε_l > 0` for each cluster `l`. -/
  mseThreshold : Fin numClusters → ℝ
  /-- Positivity of `ε_l`. -/
  mseThreshold_pos : ∀ l, 0 < mseThreshold l
  /-- Total transmit power budget `P_k ≥ 0` for each device `(l, k)`. -/
  powerBudget : (l : Fin numClusters) → Fin (clusterSize l) → ℝ
  /-- Nonnegativity of `P_k`. -/
  powerBudget_nonneg : ∀ l k, 0 ≤ powerBudget l k
  /-- Maximum UAV speed `V_max ≥ 0`. -/
  maxSpeed : ℝ
  /-- Nonnegativity of `V_max`. -/
  maxSpeed_nonneg : 0 ≤ maxSpeed
  /-- Minimum safe inter-UAV distance `d_min ≥ 0`. -/
  minSep : ℝ
  /-- Nonnegativity of `d_min`. -/
  minSep_nonneg : 0 ≤ minSep
  /-- Fixed horizontal coordinates `w_k ∈ ℝ²` of each device `(l, k)`. -/
  devicePos : (l : Fin numClusters) → Fin (clusterSize l) → EuclideanSpace ℝ (Fin 2)
  /-- Phase-shift component `θ_{k,m}[n]` of the LoS link. -/
  phaseShift :
    (l : Fin numClusters) → Fin (clusterSize l) → Fin numUAVs → Fin numSlots → ℝ

section NetworkHelpers

variable (P : AirCompNetwork)

/-- Time slot duration `δ = T / N`. -/
noncomputable def AirCompNetwork.slotDuration : ℝ :=
  P.missionDuration / P.numSlots

lemma AirCompNetwork.slotDuration_def :
    P.slotDuration = P.missionDuration / P.numSlots := by rfl

lemma AirCompNetwork.slotDuration_pos : 0 < P.slotDuration :=
  div_pos P.missionDuration_pos (Nat.cast_pos.mpr P.numSlots_pos)

lemma AirCompNetwork.pathLossExp_pos : 0 < P.pathLossExp :=
  lt_of_lt_of_le (by norm_num) P.pathLossExp_ge_two

/-- Trajectory index corresponding to time slot `n` (`n + 1` in `{0, ..., N}`). -/
def slotIdx (n : Fin P.numSlots) : Fin (P.numSlots + 1) := n.succ

@[simp]
lemma slotIdx_apply (n : Fin P.numSlots) : slotIdx P n = n.succ := by rfl

/-- Previous trajectory index corresponding to `n - 1` (`n` in `{0, ..., N}`). -/
def trajPrevIdx (n : Fin P.numSlots) : Fin (P.numSlots + 1) := n.castSucc

@[simp]
lemma trajPrevIdx_apply (n : Fin P.numSlots) : trajPrevIdx P n = n.castSucc := by rfl

/-- Squared horizontal distance `‖q_m[n] - w_k‖²` between UAV `m` and device `(l, k)` at slot `n`.
-/
noncomputable def uavDistSq
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (k : Fin (P.clusterSize l))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  ‖q m (slotIdx P n) - P.devicePos l k‖ ^ 2

lemma uavDistSq_def
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (k : Fin (P.clusterSize l))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    uavDistSq P q l k m n = ‖q m (slotIdx P n) - P.devicePos l k‖ ^ 2 := by rfl

lemma uavDistSq_nonneg
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (k : Fin (P.clusterSize l))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    0 ≤ uavDistSq P q l k m n :=
  sq_nonneg _

/-- 3D distance `d_{k,m}[n] = √(H² + ‖q_m[n] - w_k‖²)` from UAV `m` to device `(l, k)`. -/
noncomputable def channelDist
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (k : Fin (P.clusterSize l))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  Real.sqrt (P.altitude ^ 2 + uavDistSq P q l k m n)

lemma channelDist_def
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (k : Fin (P.clusterSize l))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    channelDist P q l k m n = Real.sqrt (P.altitude ^ 2 + uavDistSq P q l k m n) := by rfl

lemma channelDist_pos
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (k : Fin (P.clusterSize l))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    0 < channelDist P q l k m n := by
  rw [channelDist_def]
  have hH := P.altitude_pos
  have hd := uavDistSq_nonneg P q l k m n
  exact Real.sqrt_pos.mpr (by positivity)

lemma channelDist_sq
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (k : Fin (P.clusterSize l))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    channelDist P q l k m n ^ 2 = P.altitude ^ 2 + uavDistSq P q l k m n := by
  rw [channelDist_def]
  exact Real.sq_sqrt (by have := P.altitude_pos; have := uavDistSq_nonneg P q l k m n; positivity)

/-- Channel power gain `|h_{k,m}[n]|² = β₀ (d_{k,m}[n])^{-γ}`. -/
noncomputable def channelGain
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (k : Fin (P.clusterSize l))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  P.refChannelGain * (channelDist P q l k m n) ^ (-P.pathLossExp)

lemma channelGain_def
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (k : Fin (P.clusterSize l))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    channelGain P q l k m n =
      P.refChannelGain * (channelDist P q l k m n) ^ (-P.pathLossExp) := by rfl

lemma channelGain_pos
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (k : Fin (P.clusterSize l))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    0 < channelGain P q l k m n := by
  rw [channelGain_def]
  exact mul_pos P.refChannelGain_pos (Real.rpow_pos_of_pos (channelDist_pos P q l k m n) _)

lemma channelGain_eq_rpow_sq
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (k : Fin (P.clusterSize l))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    channelGain P q l k m n =
      P.refChannelGain * (P.altitude ^ 2 + uavDistSq P q l k m n) ^ (-P.pathLossExp / 2) := by
  rw [channelGain_def, channelDist_def, Real.sqrt_eq_rpow]
  have hnonneg : 0 ≤ P.altitude ^ 2 + uavDistSq P q l k m n := by
    have := P.altitude_pos; have := uavDistSq_nonneg P q l k m n; positivity
  rw [← Real.rpow_mul hnonneg]
  ring_nf

/-- Complex LoS channel coefficient `h_{k,m}[n] = √(β₀ d_{k,m}^{-γ}) exp(-i θ_{k,m}[n])`. -/
noncomputable def channelCoeff
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (k : Fin (P.clusterSize l))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℂ :=
  ((Real.sqrt (channelGain P q l k m n) : ℝ) : ℂ) *
    Complex.exp (-(P.phaseShift l k m n : ℂ) * Complex.I)

lemma channelCoeff_def
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (k : Fin (P.clusterSize l))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    channelCoeff P q l k m n =
      ((Real.sqrt (channelGain P q l k m n) : ℝ) : ℂ) *
        Complex.exp (-(P.phaseShift l k m n : ℂ) * Complex.I) := by rfl

lemma norm_channelCoeff
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (k : Fin (P.clusterSize l))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    ‖channelCoeff P q l k m n‖ = Real.sqrt (channelGain P q l k m n) := by
  rw [channelCoeff_def, norm_mul, Complex.norm_real]
  have hsqrt : 0 ≤ Real.sqrt (channelGain P q l k m n) := Real.sqrt_nonneg _
  have hexp : ‖Complex.exp (-(P.phaseShift l k m n : ℂ) * Complex.I)‖ = 1 := by
    simpa [Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-P.phaseShift l k m n)
  rw [Real.norm_of_nonneg hsqrt, hexp, mul_one]

lemma norm_channelCoeff_sq
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (k : Fin (P.clusterSize l))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    ‖channelCoeff P q l k m n‖ ^ 2 = channelGain P q l k m n := by
  rw [norm_channelCoeff, Real.sq_sqrt (channelGain_pos P q l k m n).le]

lemma channelCoeff_ne_zero
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (k : Fin (P.clusterSize l))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    channelCoeff P q l k m n ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_channelCoeff]
  exact (Real.sqrt_pos.mpr (channelGain_pos P q l k m n)).ne'

/-- Relaxed association constraints: `0 ≤ a_{l,m}[n] ≤ 1` and per-cluster/per-UAV bounds `≤ 1`. -/
def IsRelaxedSchedule
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) : Prop :=
  (∀ l n, (∑ m : Fin P.numUAVs, a l m n) ≤ 1) ∧
  (∀ m n, (∑ l : Fin P.numClusters, a l m n) ≤ 1) ∧
  (∀ l m n, 0 ≤ a l m n ∧ a l m n ≤ 1)

lemma isRelaxedSchedule_def
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) :
    IsRelaxedSchedule P a =
      ((∀ l n, (∑ m : Fin P.numUAVs, a l m n) ≤ 1) ∧
       (∀ m n, (∑ l : Fin P.numClusters, a l m n) ≤ 1) ∧
       (∀ l m n, 0 ≤ a l m n ∧ a l m n ≤ 1)) := by rfl

@[simp]
lemma isRelaxedSchedule_iff
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ} :
    IsRelaxedSchedule P a ↔
      (∀ l n, (∑ m : Fin P.numUAVs, a l m n) ≤ 1) ∧
      (∀ m n, (∑ l : Fin P.numClusters, a l m n) ≤ 1) ∧
      (∀ l m n, 0 ≤ a l m n ∧ a l m n ≤ 1) := by
  rw [isRelaxedSchedule_def]

/-- Binary cluster scheduling and UAV association constraints
(`\eqref{Cons:A UAV}`–`\eqref{Cons:A binary}`). -/
def IsBinarySchedule
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) : Prop :=
  (∀ l n, (∑ m : Fin P.numUAVs, a l m n) ≤ 1) ∧
  (∀ m n, (∑ l : Fin P.numClusters, a l m n) ≤ 1) ∧
  (∀ l m n, a l m n = 0 ∨ a l m n = 1)

lemma isBinarySchedule_def
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) :
    IsBinarySchedule P a =
      ((∀ l n, (∑ m : Fin P.numUAVs, a l m n) ≤ 1) ∧
       (∀ m n, (∑ l : Fin P.numClusters, a l m n) ≤ 1) ∧
       (∀ l m n, a l m n = 0 ∨ a l m n = 1)) := by rfl

@[simp]
lemma isBinarySchedule_iff
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ} :
    IsBinarySchedule P a ↔
      (∀ l n, (∑ m : Fin P.numUAVs, a l m n) ≤ 1) ∧
      (∀ m n, (∑ l : Fin P.numClusters, a l m n) ≤ 1) ∧
      (∀ l m n, a l m n = 0 ∨ a l m n = 1) := by
  rw [isBinarySchedule_def]

lemma IsBinarySchedule.toRelaxed
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (ha : IsBinarySchedule P a) : IsRelaxedSchedule P a := by
  rw [isBinarySchedule_iff] at ha
  rw [isRelaxedSchedule_iff]
  refine ⟨ha.1, ha.2.1, fun l m n ↦ ?_⟩
  rcases ha.2.2 l m n with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Minimum task amount constraint `D ≤ ∑_{n,m} a_{l,m}[n]` (`\eqref{Cons:target amount}`). -/
def MeetsMinTasks
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) (D : ℝ) : Prop :=
  ∀ l : Fin P.numClusters, D ≤ ∑ n : Fin P.numSlots, ∑ m : Fin P.numUAVs, a l m n

lemma meetsMinTasks_def
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) (D : ℝ) :
    MeetsMinTasks P a D =
      ∀ l : Fin P.numClusters, D ≤ ∑ n : Fin P.numSlots, ∑ m : Fin P.numUAVs, a l m n := by rfl

@[simp]
lemma meetsMinTasks_iff
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ} {D : ℝ} :
    MeetsMinTasks P a D ↔
      ∀ l : Fin P.numClusters, D ≤ ∑ n : Fin P.numSlots, ∑ m : Fin P.numUAVs, a l m n := by
  rw [meetsMinTasks_def]

/-- Total power budget and nonnegativity constraints (`\eqref{Cons:power}`). -/
def WithinPowerBudget
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ) : Prop :=
  (∀ l k n, 0 ≤ p l k n) ∧
  (∀ l k, (∑ n : Fin P.numSlots, p l k n) ≤ P.powerBudget l k)

lemma withinPowerBudget_def
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ) :
    WithinPowerBudget P p =
      ((∀ l k n, 0 ≤ p l k n) ∧
       (∀ l k, (∑ n : Fin P.numSlots, p l k n) ≤ P.powerBudget l k)) := by rfl

@[simp]
lemma withinPowerBudget_iff
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ} :
    WithinPowerBudget P p ↔
      (∀ l k n, 0 ≤ p l k n) ∧
      (∀ l k, (∑ n : Fin P.numSlots, p l k n) ≤ P.powerBudget l k) := by
  rw [withinPowerBudget_def]

/-- UAV trajectory constraints: periodic endpoints (`\eqref{Cons:Q position}`), maximum speed
(`\eqref{Cons:Q speed}`), and collision avoidance (`\eqref{Cons:Q collision}`). -/
def IsFeasibleTrajectory
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ m, q m 0 = q m (Fin.last P.numSlots)) ∧
  (∀ m n, ‖q m (slotIdx P n) - q m (trajPrevIdx P n)‖ ≤ P.maxSpeed * P.slotDuration) ∧
  (∀ m i, m ≠ i → ∀ n, P.minSep ≤ ‖q m (slotIdx P n) - q i (slotIdx P n)‖)

lemma isFeasibleTrajectory_def
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) :
    IsFeasibleTrajectory P q =
      ((∀ m, q m 0 = q m (Fin.last P.numSlots)) ∧
       (∀ m n, ‖q m (slotIdx P n) - q m (trajPrevIdx P n)‖ ≤ P.maxSpeed * P.slotDuration) ∧
       (∀ m i, m ≠ i → ∀ n, P.minSep ≤ ‖q m (slotIdx P n) - q i (slotIdx P n)‖)) := by rfl

@[simp]
lemma isFeasibleTrajectory_iff
    {q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)} :
    IsFeasibleTrajectory P q ↔
      (∀ m, q m 0 = q m (Fin.last P.numSlots)) ∧
      (∀ m n, ‖q m (slotIdx P n) - q m (trajPrevIdx P n)‖ ≤ P.maxSpeed * P.slotDuration) ∧
      (∀ m i, m ≠ i → ∀ n, P.minSep ≤ ‖q m (slotIdx P n) - q i (slotIdx P n)‖) := by
  rw [isFeasibleTrajectory_def]

/-- Nonnegativity constraint on normalizing factors (`\eqref{Cons:normalizing factor}`). -/
def IsNonnegNormFactor
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) : Prop :=
  ∀ l m n, 0 ≤ eta l m n

lemma isNonnegNormFactor_def
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) :
    IsNonnegNormFactor P eta = ∀ l m n, 0 ≤ eta l m n := by rfl

@[simp]
lemma isNonnegNormFactor_iff
    {eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ} :
    IsNonnegNormFactor P eta ↔ ∀ l m n, 0 ≤ eta l m n := by
  rw [isNonnegNormFactor_def]

/-- Active inter-cluster interference `Î_{l,m}[n]` over scheduled clusters `j ∈ J(n) \ {l}`. -/
noncomputable def activeInterference
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (b : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℂ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  ∑ j ∈ univ.filter (fun j ↦ (∑ m' : Fin P.numUAVs, a j m' n) = 1 ∧ j ≠ l),
    ∑ i : Fin (P.clusterSize j), ‖b j i n‖ ^ 2 * ‖channelCoeff P q j i m n‖ ^ 2

lemma activeInterference_def
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (b : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℂ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    activeInterference P a b q l m n =
      ∑ j ∈ univ.filter (fun j ↦ (∑ m' : Fin P.numUAVs, a j m' n) = 1 ∧ j ≠ l),
        ∑ i : Fin (P.clusterSize j),
          ‖b j i n‖ ^ 2 * ‖channelCoeff P q j i m n‖ ^ 2 := by rfl

/-- Real-power inter-cluster interference `I_{l,m}[n]` over all `j ≠ l`. -/
noncomputable def interferencePower
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  ∑ j ∈ univ.erase l, ∑ i : Fin (P.clusterSize j), p j i n * channelGain P q j i m n

lemma interferencePower_def
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    interferencePower P p q l m n =
      ∑ j ∈ univ.erase l, ∑ i : Fin (P.clusterSize j), p j i n * channelGain P q j i m n := by
  rfl

lemma interferencePower_nonneg
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
    (hp : ∀ l k n, 0 ≤ p l k n)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    0 ≤ interferencePower P p q l m n := by
  rw [interferencePower_def]
  refine sum_nonneg fun j _ ↦ sum_nonneg fun i _ ↦ ?_
  exact mul_nonneg (hp j i n) (channelGain_pos P q j i m n).le

/-- Instantaneous MSE `mse_{l,m,n}` for general complex precoding `b` and normalizing factor `η`
(with the modulus-squared correction to `\eqref{Eq:instant MSE-m}`). -/
noncomputable def complexSlotMse
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (b : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℂ)
    (etaC : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℂ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  ((∑ k : Fin (P.clusterSize l),
      ‖etaC l m n * b l k n * channelCoeff P q l k m n - 1‖ ^ 2) +
    ‖etaC l m n‖ ^ 2 * (activeInterference P a b q l m n + P.noiseVar)) /
      (P.clusterSize l : ℝ) ^ 2

lemma complexSlotMse_def
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (b : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℂ)
    (etaC : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℂ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    complexSlotMse P a b etaC q l m n =
      ((∑ k : Fin (P.clusterSize l),
          ‖etaC l m n * b l k n * channelCoeff P q l k m n - 1‖ ^ 2) +
        ‖etaC l m n‖ ^ 2 * (activeInterference P a b q l m n + P.noiseVar)) /
          (P.clusterSize l : ℝ) ^ 2 := by rfl

/-- Phase-aligned instantaneous MSE `mse_{l,m,n}` in real transmit powers `p` and nonnegative
normalizing factors `η` (`\eqref{Neq:instantaneous MSE}`). -/
noncomputable def alignedSlotMse
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  ((∑ k : Fin (P.clusterSize l),
      (eta l m n * Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖ - 1) ^ 2) +
    eta l m n ^ 2 * (interferencePower P p q l m n + P.noiseVar)) /
      (P.clusterSize l : ℝ) ^ 2

lemma alignedSlotMse_def
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    alignedSlotMse P p eta q l m n =
      ((∑ k : Fin (P.clusterSize l),
          (eta l m n * Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖ - 1) ^ 2) +
        eta l m n ^ 2 * (interferencePower P p q l m n + P.noiseVar)) /
          (P.clusterSize l : ℝ) ^ 2 := by rfl

lemma alignedSlotMse_nonneg
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
    (hp : ∀ l k n, 0 ≤ p l k n)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    0 ≤ alignedSlotMse P p eta q l m n := by
  rw [alignedSlotMse_def]
  have h1 : 0 ≤ ∑ k : Fin (P.clusterSize l),
      (eta l m n * Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖ - 1) ^ 2 :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ interferencePower P p q l m n + P.noiseVar :=
    add_nonneg (interferencePower_nonneg P hp q l m n) P.noiseVar_pos.le
  positivity

/-- Achievable instantaneous MSE `MSE_{l,n}` of cluster `l` at slot `n` (`\eqref{Eq:instant MSE}`).
-/
noncomputable def clusterSlotMse
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (n : Fin P.numSlots) : ℝ :=
  ∑ m : Fin P.numUAVs, a l m n * alignedSlotMse P p eta q l m n

lemma clusterSlotMse_def
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (n : Fin P.numSlots) :
    clusterSlotMse P a p eta q l n =
      ∑ m : Fin P.numUAVs, a l m n * alignedSlotMse P p eta q l m n := by rfl

lemma clusterSlotMse_nonneg
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (ha : ∀ l m n, 0 ≤ a l m n)
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
    (hp : ∀ l k n, 0 ≤ p l k n)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (n : Fin P.numSlots) :
    0 ≤ clusterSlotMse P a p eta q l n := by
  rw [clusterSlotMse_def]
  exact sum_nonneg fun m _ ↦ mul_nonneg (ha l m n) (alignedSlotMse_nonneg P hp eta q l m n)

/-- Signal misalignment error component of `MSE_{l,n}` (Remark 1). -/
noncomputable def misalignmentError
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (n : Fin P.numSlots) : ℝ :=
  ∑ m : Fin P.numUAVs, (a l m n / (P.clusterSize l : ℝ) ^ 2) *
    ∑ k : Fin (P.clusterSize l),
      (eta l m n * Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖ - 1) ^ 2

lemma misalignmentError_def
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (n : Fin P.numSlots) :
    misalignmentError P a p eta q l n =
      ∑ m : Fin P.numUAVs, (a l m n / (P.clusterSize l : ℝ) ^ 2) *
        ∑ k : Fin (P.clusterSize l),
          (eta l m n * Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖ - 1) ^ 2 := by rfl

/-- Inter-cluster interference-induced error component of `MSE_{l,n}` (Remark 1). -/
noncomputable def interferenceError
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (n : Fin P.numSlots) : ℝ :=
  ∑ m : Fin P.numUAVs, (a l m n / (P.clusterSize l : ℝ) ^ 2) *
    (eta l m n ^ 2 * interferencePower P p q l m n)

lemma interferenceError_def
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (n : Fin P.numSlots) :
    interferenceError P a p eta q l n =
      ∑ m : Fin P.numUAVs, (a l m n / (P.clusterSize l : ℝ) ^ 2) *
        (eta l m n ^ 2 * interferencePower P p q l m n) := by rfl

/-- Noise-induced error component of `MSE_{l,n}` (Remark 1). -/
noncomputable def noiseError
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (l : Fin P.numClusters) (n : Fin P.numSlots) : ℝ :=
  ∑ m : Fin P.numUAVs, (a l m n / (P.clusterSize l : ℝ) ^ 2) *
    (eta l m n ^ 2 * P.noiseVar)

lemma noiseError_def
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (l : Fin P.numClusters) (n : Fin P.numSlots) :
    noiseError P a eta l n =
      ∑ m : Fin P.numUAVs, (a l m n / (P.clusterSize l : ℝ) ^ 2) *
        (eta l m n ^ 2 * P.noiseVar) := by rfl

/-- Decomposition of `MSE_{l,n}` into signal misalignment, inter-cluster interference, and noise
error components (Remark 1). -/
theorem clusterSlotMse_eq_components
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (n : Fin P.numSlots) :
    clusterSlotMse P a p eta q l n =
      misalignmentError P a p eta q l n +
        interferenceError P a p eta q l n +
        noiseError P a eta l n := by
  rw [clusterSlotMse_def, misalignmentError_def, interferenceError_def, noiseError_def]
  simp_rw [← sum_add_distrib, alignedSlotMse_def]
  refine sum_congr rfl fun m _ ↦ ?_
  ring

end NetworkHelpers

/-- Non-degenerate concrete 2-UAV, 2-cluster, 2-slot network instance verifying non-vacuity of
`AirCompNetwork`. -/
noncomputable def concreteAirCompNetwork : AirCompNetwork where
  numUAVs := 2
  numClusters := 2
  numSlots := 2
  clusterSize := fun _ ↦ 2
  numUAVs_pos := by norm_num
  numClusters_pos := by norm_num
  numSlots_pos := by norm_num
  clusterSize_pos := fun _ ↦ by norm_num
  altitude := 100
  altitude_pos := by norm_num
  pathLossExp := 2
  pathLossExp_ge_two := le_rfl
  refChannelGain := 1
  refChannelGain_pos := by norm_num
  noiseVar := 1
  noiseVar_pos := by norm_num
  missionDuration := 10
  missionDuration_pos := by norm_num
  mseThreshold := fun _ ↦ (1 : ℝ) / 4
  mseThreshold_pos := fun _ ↦ by norm_num
  powerBudget := fun _ _ ↦ 1
  powerBudget_nonneg := fun _ _ ↦ zero_le_one
  maxSpeed := 30
  maxSpeed_nonneg := by norm_num
  minSep := 100
  minSep_nonneg := by norm_num
  devicePos := fun l k ↦
    !₂[((l : ℝ) * 200 + (k : ℝ) * 10), 0]
  phaseShift := fun _ _ _ _ ↦ 0

lemma concreteAirCompNetwork_uav_le_clusters :
    concreteAirCompNetwork.numUAVs ≤ concreteAirCompNetwork.numClusters := le_rfl

lemma concreteAirCompNetwork_threshold_lt_inv_size
    (l : Fin concreteAirCompNetwork.numClusters) :
    concreteAirCompNetwork.mseThreshold l < 1 / (concreteAirCompNetwork.clusterSize l : ℝ) := by
  dsimp [concreteAirCompNetwork]
  norm_num

end Papers.arxiv_2210_10963
