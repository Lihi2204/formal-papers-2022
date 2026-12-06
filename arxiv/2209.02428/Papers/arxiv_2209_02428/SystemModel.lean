module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benshun Yin, Zhiyong Chen, Meixia Tao,
   "Predictive GAN-powered Multi-Objective Optimization for Hybrid Federated Split Learning",
   arXiv:2209.02428 (v1), https://arxiv.org/abs/2209.02428. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hybrid Federated Split Learning System Model and Optimization Formulation

Formalizes Section 2 of *Predictive GAN-powered Multi-Objective Optimization
for Hybrid Federated Split Learning* (`arXiv:2209.02428v1`):

- **DNN layer workloads and worker/edge resources**: `LayerCost`, `WorkerCapabilities`,
  `NetworkChannel`, and `SplitPolicy`.
- **Parallel model splitting latencies and adaptive local CPU frequencies**: Shannon link rates,
  stage durations $T_{k,t}^1, \dots, T_{k,t}^4$, and adaptive stage frequencies
  $f_{k,t}^1, \dots, f_{k,t}^4$.
- **Time and energy consumption**: parameter download/upload latencies ($T_{k,t}^{ParD},
  T_{k,t}^{ParU}$), split and non-split round times and energies ($T_{k,t}^{sp}, E_{k,t}^{sp},
  T_t^{\max}, f_{k,t}^{nsp}, E_{k,t}^{nsp}, E_t^{sum}$), and the bi-objective problem
  `hfslObjectives` $\bm{V}(\bm{\varphi}) = (V_1(\bm{\varphi}), V_2(\bm{\varphi}))$.
- **Physical feasibility guarantees**: nonnegativity of all latencies and objectives, stage
  frequency admissibility `stageFreq_le_maxFreq` (with saturation characterization when local
  computing dominates), and non-split frequency admissibility `nonSplitFreq_pos_and_le_maxFreq`.

## Main declarations

- `Papers.arxiv_2209_02428.LayerCost`, `Papers.arxiv_2209_02428.WorkerCapabilities`,
  `Papers.arxiv_2209_02428.NetworkChannel`, `Papers.arxiv_2209_02428.SplitPolicy`.
- `Papers.arxiv_2209_02428.splitIndicator`, `Papers.arxiv_2209_02428.shannonRate`,
  `Papers.arxiv_2209_02428.stageDuration`, `Papers.arxiv_2209_02428.stageFreq`,
  `Papers.arxiv_2209_02428.splitRoundTime`, `Papers.arxiv_2209_02428.splitRoundEnergy`,
  `Papers.arxiv_2209_02428.roundMaxTime`, `Papers.arxiv_2209_02428.nonSplitFreq`,
  `Papers.arxiv_2209_02428.nonSplitRoundEnergy`, `Papers.arxiv_2209_02428.roundTotalEnergy`,
  `Papers.arxiv_2209_02428.hfslObjectives`, `Papers.arxiv_2209_02428.IsFeasiblePolicy`.
- `Papers.arxiv_2209_02428.stageFreq_le_maxFreq`,
  `Papers.arxiv_2209_02428.nonSplitFreq_pos_and_le_maxFreq`,
  `Papers.arxiv_2209_02428.hfslObjectives_nonneg`.

## Source correspondence

Formalized from `fed_split.tex` (`arXiv:2209.02428v1`),
Section 2 (`fed_split.tex:152–302`, equations `(4)`–`(7)` and `(9)`–`(19)`).

## Formalization Notes

None in Section 2; bandwidth positivity ($B_k > 0$) and split-worker edge frequency positivity
($I_k = 0 \implies f_k^E > 0$) are included in `IsFeasiblePolicy` to guard divisions in the
Shannon capacity and server latency formulas.
-/

public section

namespace Papers.arxiv_2209_02428

open Real Finset

/-! ### Layer workloads, worker capabilities, channel, and split policy -/

/-- Layer-wise computational and communication costs of an `L`-layer neural network:
per-sample forward/backward FLOPs (`forwardFlops`, `backwardFlops`), intermediate forward/backward
feature sizes in bits (`forwardOutBits`, `backwardGradBits`), and parameter size in bits
(`paramBits`). Layers are indexed `1, ..., numLayers`. -/
@[ext]
structure LayerCost where
  /-- Total number of layers `L` of the neural network. -/
  numLayers : ℕ
  /-- Forward FLOPs `C_l^F` per data sample at layer `l`. -/
  forwardFlops : ℕ → ℝ
  /-- Backward FLOPs `C_l^B` per data sample at layer `l`. -/
  backwardFlops : ℕ → ℝ
  /-- Forward output activation size `O_l^F` (in bits) at layer `l`. -/
  forwardOutBits : ℕ → ℝ
  /-- Backward intermediate gradient size `O_l^B` (in bits) at layer `l`. -/
  backwardGradBits : ℕ → ℝ
  /-- Layer parameter size `G_l` (in bits) at layer `l`. -/
  paramBits : ℕ → ℝ
  /-- Nonnegativity of forward FLOPs. -/
  forwardFlops_nonneg : ∀ l, 0 ≤ forwardFlops l
  /-- Nonnegativity of backward FLOPs. -/
  backwardFlops_nonneg : ∀ l, 0 ≤ backwardFlops l
  /-- Nonnegativity of forward intermediate output sizes. -/
  forwardOutBits_nonneg : ∀ l, 0 ≤ forwardOutBits l
  /-- Nonnegativity of backward intermediate gradient sizes. -/
  backwardGradBits_nonneg : ∀ l, 0 ≤ backwardGradBits l
  /-- Nonnegativity of parameter sizes. -/
  paramBits_nonneg : ∀ l, 0 ≤ paramBits l

attribute [nolint defsWithUnderscore] LayerCost.numLayers LayerCost.forwardFlops
  LayerCost.backwardFlops LayerCost.forwardOutBits LayerCost.backwardGradBits LayerCost.paramBits

/-- Hardware and dataset attributes of a single worker `k`. -/
@[ext]
structure WorkerCapabilities where
  /-- Local dataset size `D_k`. -/
  datasetSize : ℕ
  /-- Number of local training epochs `e_k` per global round. -/
  localEpochs : ℕ
  /-- Minibatch size `b_k`. -/
  batchSize : ℕ
  /-- FLOPs executed per CPU cycle `n_k`. -/
  flopsPerCycle : ℝ
  /-- Maximum local CPU frequency `f_k^{max}` (cycles/s). -/
  maxFreq : ℝ
  /-- Effective chip capacitance coefficient `ε_k`. -/
  capacitance : ℝ
  /-- Worker transmit power `p_k`. -/
  transmitPower : ℝ
  /-- Positive dataset size. -/
  datasetSize_pos : 0 < datasetSize
  /-- Positive local epochs. -/
  localEpochs_pos : 0 < localEpochs
  /-- Positive batch size. -/
  batchSize_pos : 0 < batchSize
  /-- Positive FLOPs per cycle. -/
  flopsPerCycle_pos : 0 < flopsPerCycle
  /-- Positive maximum local frequency. -/
  maxFreq_pos : 0 < maxFreq
  /-- Nonnegative capacitance coefficient. -/
  capacitance_nonneg : 0 ≤ capacitance
  /-- Positive worker transmit power. -/
  transmitPower_pos : 0 < transmitPower

attribute [nolint defsWithUnderscore] WorkerCapabilities.datasetSize WorkerCapabilities.localEpochs
  WorkerCapabilities.batchSize WorkerCapabilities.flopsPerCycle WorkerCapabilities.maxFreq
  WorkerCapabilities.capacitance WorkerCapabilities.transmitPower

/-- Number of local iterations `N_k = ⌈e_k D_k / b_k⌉` for a worker. -/
@[expose, nolint defsWithUnderscore]
noncomputable def localIterCount (w : WorkerCapabilities) : ℕ :=
  Nat.ceil (((w.localEpochs * w.datasetSize : ℕ) : ℝ) / (w.batchSize : ℝ))

/-- Definitional equality for `localIterCount`. -/
theorem localIterCount_def (w : WorkerCapabilities) :
    localIterCount w =
      Nat.ceil (((w.localEpochs * w.datasetSize : ℕ) : ℝ) / (w.batchSize : ℝ)) := rfl

/-- `localIterCount w` is strictly positive whenever dataset size, epochs, and batch size are
positive. -/
theorem localIterCount_pos (w : WorkerCapabilities) : 0 < localIterCount w := by
  rw [localIterCount_def, Nat.ceil_pos]
  exact div_pos (Nat.cast_pos.mpr (Nat.mul_pos w.localEpochs_pos w.datasetSize_pos))
    (Nat.cast_pos.mpr w.batchSize_pos)

/-- Edge server and wireless network channel quantities over rounds `t` and workers `ι`. -/
@[ext]
structure NetworkChannel (ι : Type*) where
  /-- Maximum available server CPU frequency `f^{E,max}`. -/
  maxEdgeFreq : ℝ
  /-- Server FLOPs per cycle `n^E`. -/
  edgeFlopsPerCycle : ℝ
  /-- Maximum available system bandwidth `B^{max}`. -/
  maxBandwidth : ℝ
  /-- Edge server / base station transmit power `p_0`. -/
  serverPower : ℝ
  /-- AWGN noise spectral density `N_0`. -/
  noiseDensity : ℝ
  /-- Channel gain `g_{k,t}` for round `t` and worker `k`. -/
  channelGain : ℕ → ι → ℝ
  /-- Positive maximum edge CPU frequency. -/
  maxEdgeFreq_pos : 0 < maxEdgeFreq
  /-- Positive server FLOPs per cycle. -/
  edgeFlopsPerCycle_pos : 0 < edgeFlopsPerCycle
  /-- Positive total bandwidth. -/
  maxBandwidth_pos : 0 < maxBandwidth
  /-- Positive server transmit power. -/
  serverPower_pos : 0 < serverPower
  /-- Positive AWGN spectral density. -/
  noiseDensity_pos : 0 < noiseDensity
  /-- Strictly positive channel gain in each round. -/
  channelGain_pos : ∀ t k, 0 < channelGain t k

attribute [nolint defsWithUnderscore] NetworkChannel.maxEdgeFreq NetworkChannel.edgeFlopsPerCycle
  NetworkChannel.maxBandwidth NetworkChannel.serverPower NetworkChannel.noiseDensity
  NetworkChannel.channelGain

/-- Decision vector `φ = (S_k, H_k, f_k^E, B_k)_{k ∈ K}` for model splitting and
communication/computing resource allocation. -/
@[ext]
structure SplitPolicy (ι : Type*) where
  /-- First split cut layer `S_k` (layers `1..S_k` form part a on the worker). -/
  splitStart : ι → ℕ
  /-- Second split cut layer `H_k` (layers `S_k+1..H_k` form part b on the server;
  layers `H_k+1..L` form part c on the worker). -/
  splitEnd : ι → ℕ
  /-- Edge server CPU frequency `f_k^E` allocated to worker `k`. -/
  edgeFreq : ι → ℝ
  /-- Wireless bandwidth `B_k` allocated to worker `k`. -/
  bandwidth : ι → ℝ

attribute [nolint defsWithUnderscore] SplitPolicy.splitStart SplitPolicy.splitEnd
  SplitPolicy.edgeFreq SplitPolicy.bandwidth

/-! ### Split indicator, Shannon link rates, and stage durations -/

section StageAndResourceFormulas

variable {ι : Type*}

/-- Model-splitting indicator `I_k`: `1` if `S_k = H_k` (no splitting) and `0` if `S_k ≠ H_k`. -/
@[expose, nolint defsWithUnderscore]
def splitIndicator (φ : SplitPolicy ι) (k : ι) : ℝ :=
  if φ.splitStart k = φ.splitEnd k then 1 else 0

/-- Definitional equality for `splitIndicator`. -/
theorem splitIndicator_def (φ : SplitPolicy ι) (k : ι) :
    splitIndicator φ k = if φ.splitStart k = φ.splitEnd k then 1 else 0 := rfl

/-- `splitIndicator φ k = 1` iff worker `k` executes no split layers (`S_k = H_k`). -/
@[simp]
theorem splitIndicator_eq_one_iff (φ : SplitPolicy ι) (k : ι) :
    splitIndicator φ k = 1 ↔ φ.splitStart k = φ.splitEnd k := by
  rw [splitIndicator_def]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- `splitIndicator φ k = 0` iff worker `k` offloads at least one layer (`S_k ≠ H_k`). -/
@[simp]
theorem splitIndicator_eq_zero_iff (φ : SplitPolicy ι) (k : ι) :
    splitIndicator φ k = 0 ↔ φ.splitStart k ≠ φ.splitEnd k := by
  rw [splitIndicator_def]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Nonnegativity of `splitIndicator`. -/
theorem splitIndicator_nonneg (φ : SplitPolicy ι) (k : ι) : 0 ≤ splitIndicator φ k := by
  rw [splitIndicator_def]; split_ifs <;> norm_num

/-- Upper bound `splitIndicator φ k ≤ 1`. -/
theorem splitIndicator_le_one (φ : SplitPolicy ι) (k : ι) : splitIndicator φ k ≤ 1 := by
  rw [splitIndicator_def]; split_ifs <;> norm_num

/-- Shannon transmission rate `B * log (1 + p * g^2 / (B * N_0))`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def shannonRate (p g B N₀ : ℝ) : ℝ :=
  B * Real.log (1 + p * g ^ 2 / (B * N₀))

/-- Definitional equality for `shannonRate`. -/
theorem shannonRate_def (p g B N₀ : ℝ) :
    shannonRate p g B N₀ = B * Real.log (1 + p * g ^ 2 / (B * N₀)) := rfl

/-- Positivity of `shannonRate` under positive power, channel gain, bandwidth, and noise. -/
theorem shannonRate_pos {p g B N₀ : ℝ} (hp : 0 < p) (hg : 0 < g) (hB : 0 < B) (hN : 0 < N₀) :
    0 < shannonRate p g B N₀ := by
  rw [shannonRate_def]
  refine mul_pos hB (Real.log_pos ?_)
  have hterm : 0 < p * g ^ 2 / (B * N₀) := div_pos (mul_pos hp (sq_pos_of_pos hg)) (mul_pos hB hN)
  linarith

/-- Sum of `f l` over layer indices `l ∈ Finset.Icc a b`. -/
@[expose, nolint defsWithUnderscore]
def layerSum (f : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc a b, f l

/-- Definitional equality for `layerSum`. -/
theorem layerSum_def (f : ℕ → ℝ) (a b : ℕ) : layerSum f a b = ∑ l ∈ Finset.Icc a b, f l := rfl

/-- Nonnegativity of `layerSum` when each summand is nonnegative. -/
theorem layerSum_nonneg {f : ℕ → ℝ} (hf : ∀ l, 0 ≤ f l) (a b : ℕ) : 0 ≤ layerSum f a b :=
  Finset.sum_nonneg fun l _ ↦ hf l

/-- Uplink transmission time `T_{k,t}^{UF}` for intermediate forward activations of part a. -/
@[expose, nolint defsWithUnderscore]
noncomputable def uploadForwardTime (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) (k : ι) : ℝ :=
  (w.batchSize : ℝ) * layers.forwardOutBits (φ.splitStart k) /
    shannonRate w.transmitPower (ch.channelGain t k) (φ.bandwidth k) ch.noiseDensity

/-- Downlink transmission time `T_{k,t}^{DF}` for intermediate forward activations of part b. -/
@[expose, nolint defsWithUnderscore]
noncomputable def downloadForwardTime (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) (k : ι) : ℝ :=
  (w.batchSize : ℝ) * layers.forwardOutBits (φ.splitEnd k) /
    shannonRate ch.serverPower (ch.channelGain t k) (φ.bandwidth k) ch.noiseDensity

/-- Edge server forward computation time `T_{k,t}^{EF}` for part b (`S_k+1..H_k`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def edgeForwardTime (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (k : ι) : ℝ :=
  (w.batchSize : ℝ) * layerSum layers.forwardFlops (φ.splitStart k + 1) (φ.splitEnd k) /
    (φ.edgeFreq k * ch.edgeFlopsPerCycle)

/-- Uplink transmission time `T_{k,t}^{UB}` for backward gradients of part c. -/
@[expose, nolint defsWithUnderscore]
noncomputable def uploadBackwardTime (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) (k : ι) : ℝ :=
  (w.batchSize : ℝ) * layers.backwardGradBits (φ.splitEnd k + 1) /
    shannonRate w.transmitPower (ch.channelGain t k) (φ.bandwidth k) ch.noiseDensity

/-- Downlink transmission time `T_{k,t}^{DB}` for backward gradients of part b. -/
@[expose, nolint defsWithUnderscore]
noncomputable def downloadBackwardTime (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) (k : ι) : ℝ :=
  (w.batchSize : ℝ) * layers.backwardGradBits (φ.splitStart k + 1) /
    shannonRate ch.serverPower (ch.channelGain t k) (φ.bandwidth k) ch.noiseDensity

/-- Edge server backward computation time `T_{k,t}^{EB}` for part b (`S_k+1..H_k`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def edgeBackwardTime (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (k : ι) : ℝ :=
  (w.batchSize : ℝ) * layerSum layers.backwardFlops (φ.splitStart k + 1) (φ.splitEnd k) /
    (φ.edgeFreq k * ch.edgeFlopsPerCycle)

/-- Four pipeline stages (`Fin 4`: stages 1..4 indexed `0, 1, 2, 3`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def stageLocalFlops (layers : LayerCost) (w : WorkerCapabilities)
    (φ : SplitPolicy ι) (k : ι) (s : Fin 4) : ℝ :=
  let partC := (w.batchSize : ℝ) *
    layerSum (fun l ↦ layers.forwardFlops l + layers.backwardFlops l)
      (φ.splitEnd k + 1) layers.numLayers
  let partA := (w.batchSize : ℝ) *
    layerSum (fun l ↦ layers.forwardFlops l + layers.backwardFlops l) 1 (φ.splitStart k)
  match s with
  | 0 => partC
  | 1 => partC
  | 2 => partA
  | 3 => partA

/-- Server+communication branch latency paired with each local pipeline stage `s : Fin 4`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stageEdgeCommTime (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) (k : ι) (s : Fin 4) : ℝ :=
  let fwdEdge := uploadForwardTime layers w ch φ t k + edgeForwardTime layers w ch φ k +
    downloadForwardTime layers w ch φ t k
  let bwdEdge := uploadBackwardTime layers w ch φ t k + edgeBackwardTime layers w ch φ k +
    downloadBackwardTime layers w ch φ t k
  match s with
  | 0 => fwdEdge
  | 1 => bwdEdge
  | 2 => bwdEdge
  | 3 => fwdEdge

/-- Duration `T_{k,t}^s` of pipeline stage `s ∈ {1,2,3,4}` (indexed `Fin 4`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def stageDuration (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) (k : ι) (s : Fin 4) : ℝ :=
  max (stageEdgeCommTime layers w ch φ t k s)
    (stageLocalFlops layers w φ k s / (w.maxFreq * w.flopsPerCycle))

/-- Adaptive local CPU frequency `f_{k,t}^s` in pipeline stage `s ∈ {1,2,3,4}`
(eq. `(4)` and subsequent inline formulas). -/
@[expose, nolint defsWithUnderscore]
noncomputable def stageFreq (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) (k : ι) (s : Fin 4) : ℝ :=
  stageLocalFlops layers w φ k s / (stageDuration layers w ch φ t k s * w.flopsPerCycle)

/-- Definitional equality for `uploadForwardTime`. -/
theorem uploadForwardTime_def (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) (k : ι) :
    uploadForwardTime layers w ch φ t k =
      (w.batchSize : ℝ) * layers.forwardOutBits (φ.splitStart k) /
        shannonRate w.transmitPower (ch.channelGain t k) (φ.bandwidth k) ch.noiseDensity := rfl

/-- Definitional equality for `downloadForwardTime`. -/
theorem downloadForwardTime_def (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) (k : ι) :
    downloadForwardTime layers w ch φ t k =
      (w.batchSize : ℝ) * layers.forwardOutBits (φ.splitEnd k) /
        shannonRate ch.serverPower (ch.channelGain t k) (φ.bandwidth k) ch.noiseDensity := rfl

/-- Definitional equality for `edgeForwardTime`. -/
theorem edgeForwardTime_def (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (k : ι) :
    edgeForwardTime layers w ch φ k =
      (w.batchSize : ℝ) * layerSum layers.forwardFlops (φ.splitStart k + 1) (φ.splitEnd k) /
        (φ.edgeFreq k * ch.edgeFlopsPerCycle) := rfl

/-- Definitional equality for `uploadBackwardTime`. -/
theorem uploadBackwardTime_def (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) (k : ι) :
    uploadBackwardTime layers w ch φ t k =
      (w.batchSize : ℝ) * layers.backwardGradBits (φ.splitEnd k + 1) /
        shannonRate w.transmitPower (ch.channelGain t k) (φ.bandwidth k) ch.noiseDensity := rfl

/-- Definitional equality for `downloadBackwardTime`. -/
theorem downloadBackwardTime_def (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) (k : ι) :
    downloadBackwardTime layers w ch φ t k =
      (w.batchSize : ℝ) * layers.backwardGradBits (φ.splitStart k + 1) /
        shannonRate ch.serverPower (ch.channelGain t k) (φ.bandwidth k) ch.noiseDensity := rfl

/-- Definitional equality for `edgeBackwardTime`. -/
theorem edgeBackwardTime_def (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (k : ι) :
    edgeBackwardTime layers w ch φ k =
      (w.batchSize : ℝ) * layerSum layers.backwardFlops (φ.splitStart k + 1) (φ.splitEnd k) /
        (φ.edgeFreq k * ch.edgeFlopsPerCycle) := rfl

/-- Definitional equality for `stageLocalFlops`. -/
theorem stageLocalFlops_def (layers : LayerCost) (w : WorkerCapabilities)
    (φ : SplitPolicy ι) (k : ι) (s : Fin 4) :
    stageLocalFlops layers w φ k s =
      let partC := (w.batchSize : ℝ) *
        layerSum (fun l ↦ layers.forwardFlops l + layers.backwardFlops l)
          (φ.splitEnd k + 1) layers.numLayers
      let partA := (w.batchSize : ℝ) *
        layerSum (fun l ↦ layers.forwardFlops l + layers.backwardFlops l) 1 (φ.splitStart k)
      match s with
      | 0 => partC
      | 1 => partC
      | 2 => partA
      | 3 => partA := rfl

/-- Definitional equality for `stageEdgeCommTime`. -/
theorem stageEdgeCommTime_def (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) (k : ι) (s : Fin 4) :
    stageEdgeCommTime layers w ch φ t k s =
      let fwdEdge := uploadForwardTime layers w ch φ t k + edgeForwardTime layers w ch φ k +
        downloadForwardTime layers w ch φ t k
      let bwdEdge := uploadBackwardTime layers w ch φ t k + edgeBackwardTime layers w ch φ k +
        downloadBackwardTime layers w ch φ t k
      match s with
      | 0 => fwdEdge
      | 1 => bwdEdge
      | 2 => bwdEdge
      | 3 => fwdEdge := rfl

/-- Definitional equality for `stageDuration`. -/
theorem stageDuration_def (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) (k : ι) (s : Fin 4) :
    stageDuration layers w ch φ t k s =
      max (stageEdgeCommTime layers w ch φ t k s)
        (stageLocalFlops layers w φ k s / (w.maxFreq * w.flopsPerCycle)) := rfl

/-- Definitional equality for `stageFreq`. -/
theorem stageFreq_def (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) (k : ι) (s : Fin 4) :
    stageFreq layers w ch φ t k s =
      stageLocalFlops layers w φ k s / (stageDuration layers w ch φ t k s * w.flopsPerCycle) := rfl

/-- Nonnegativity of local pipeline stage FLOP workload. -/
theorem stageLocalFlops_nonneg (layers : LayerCost) (w : WorkerCapabilities)
    (φ : SplitPolicy ι) (k : ι) (s : Fin 4) : 0 ≤ stageLocalFlops layers w φ k s := by
  rw [stageLocalFlops_def layers w φ k s]
  have hsum := fun a b ↦ layerSum_nonneg
    (fun l ↦ add_nonneg (layers.forwardFlops_nonneg l) (layers.backwardFlops_nonneg l)) a b
  fin_cases s <;> exact mul_nonneg (Nat.cast_nonneg _) (hsum _ _)

/-- Nonnegativity of server+communication pipeline stage latency under positive bandwidth and
edge CPU frequency. -/
theorem stageEdgeCommTime_nonneg (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) (k : ι) (s : Fin 4)
    (hB : 0 < φ.bandwidth k) (hfE : 0 < φ.edgeFreq k) :
    0 ≤ stageEdgeCommTime layers w ch φ t k s := by
  have huf : 0 ≤ uploadForwardTime layers w ch φ t k := div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (layers.forwardOutBits_nonneg _))
    (shannonRate_pos w.transmitPower_pos (ch.channelGain_pos t k) hB ch.noiseDensity_pos).le
  have hdf : 0 ≤ downloadForwardTime layers w ch φ t k := div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (layers.forwardOutBits_nonneg _))
    (shannonRate_pos ch.serverPower_pos (ch.channelGain_pos t k) hB ch.noiseDensity_pos).le
  have hef : 0 ≤ edgeForwardTime layers w ch φ k := div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (layerSum_nonneg layers.forwardFlops_nonneg _ _))
    (mul_pos hfE ch.edgeFlopsPerCycle_pos).le
  have hub : 0 ≤ uploadBackwardTime layers w ch φ t k := div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (layers.backwardGradBits_nonneg _))
    (shannonRate_pos w.transmitPower_pos (ch.channelGain_pos t k) hB ch.noiseDensity_pos).le
  have hdb : 0 ≤ downloadBackwardTime layers w ch φ t k := div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (layers.backwardGradBits_nonneg _))
    (shannonRate_pos ch.serverPower_pos (ch.channelGain_pos t k) hB ch.noiseDensity_pos).le
  have heb : 0 ≤ edgeBackwardTime layers w ch φ k := div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (layerSum_nonneg layers.backwardFlops_nonneg _ _))
    (mul_pos hfE ch.edgeFlopsPerCycle_pos).le
  dsimp only [stageEdgeCommTime]
  fin_cases s <;> linarith

/-- Nonnegativity of pipeline stage duration `stageDuration`. -/
theorem stageDuration_nonneg (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) (k : ι) (s : Fin 4) :
    0 ≤ stageDuration layers w ch φ t k s := by
  rw [stageDuration_def layers w ch φ t k s]
  exact le_max_of_le_right <| div_nonneg (stageLocalFlops_nonneg layers w φ k s)
    (mul_pos w.maxFreq_pos w.flopsPerCycle_pos).le

/-- Adaptive local stage CPU frequency is always nonnegative and never exceeds `w.maxFreq`,
attaining `w.maxFreq` precisely when local computation dominates the stage duration. -/
theorem stageFreq_le_maxFreq (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) (k : ι) (s : Fin 4) :
    0 ≤ stageFreq layers w ch φ t k s ∧ stageFreq layers w ch φ t k s ≤ w.maxFreq := by
  dsimp only [stageFreq]
  have hfl := stageLocalFlops_nonneg layers w φ k s
  have hdur := stageDuration_nonneg layers w ch φ t k s
  refine ⟨div_nonneg hfl (mul_nonneg hdur w.flopsPerCycle_pos.le), ?_⟩
  rcases hfl.eq_or_lt with h0 | hfl_pos
  · rw [← h0, zero_div]; exact w.maxFreq_pos.le
  · have hloc_pos : 0 < stageLocalFlops layers w φ k s / (w.maxFreq * w.flopsPerCycle) :=
      div_pos hfl_pos (mul_pos w.maxFreq_pos w.flopsPerCycle_pos)
    have hdur_ge : stageLocalFlops layers w φ k s / (w.maxFreq * w.flopsPerCycle) ≤
        stageDuration layers w ch φ t k s := le_max_right _ _
    have hdur_pos : 0 < stageDuration layers w ch φ t k s := hloc_pos.trans_le hdur_ge
    rw [div_le_iff₀ (mul_pos hdur_pos w.flopsPerCycle_pos)]
    have hmul := mul_le_mul_of_nonneg_right hdur_ge
      (mul_pos w.maxFreq_pos w.flopsPerCycle_pos).le
    rw [div_mul_cancel₀ _ (mul_pos w.maxFreq_pos w.flopsPerCycle_pos).ne'] at hmul
    linarith [mul_assoc w.maxFreq (stageDuration layers w ch φ t k s) w.flopsPerCycle]

/-- When local compute time dominates communication + edge time in stage `s` and local FLOPs are
positive, the adaptive frequency equals `w.maxFreq`. -/
theorem stageFreq_eq_maxFreq_of_compute_dominates (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) (k : ι) (s : Fin 4)
    (hfl : 0 < stageLocalFlops layers w φ k s)
    (hdom : stageEdgeCommTime layers w ch φ t k s ≤
      stageLocalFlops layers w φ k s / (w.maxFreq * w.flopsPerCycle)) :
    stageFreq layers w ch φ t k s = w.maxFreq := by
  have hdur : stageDuration layers w ch φ t k s =
      stageLocalFlops layers w φ k s / (w.maxFreq * w.flopsPerCycle) :=
    max_eq_right hdom
  rw [stageFreq, hdur]
  have hmf : w.maxFreq ≠ 0 := w.maxFreq_pos.ne'
  have hfc : w.flopsPerCycle ≠ 0 := w.flopsPerCycle_pos.ne'
  have hfl0 : stageLocalFlops layers w φ k s ≠ 0 := hfl.ne'
  field_simp

/-! ### Round latency, energy consumption, and multi-objective formulation -/

/-- Total bits of locally executed layers (`part a` + `part c`). -/
@[expose, nolint defsWithUnderscore]
def localParamBits (layers : LayerCost) (φ : SplitPolicy ι) (k : ι) : ℝ :=
  layerSum layers.paramBits 1 (φ.splitStart k) +
    layerSum layers.paramBits (φ.splitEnd k + 1) layers.numLayers

/-- Nonnegativity of local parameter bit count. -/
theorem localParamBits_nonneg (layers : LayerCost) (φ : SplitPolicy ι) (k : ι) :
    0 ≤ localParamBits layers φ k :=
  add_nonneg (layerSum_nonneg layers.paramBits_nonneg _ _)
    (layerSum_nonneg layers.paramBits_nonneg _ _)

/-- Parameter download latency `T_{k,t}^{ParD}` (eq. `(9)`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def paramDownloadTime (layers : LayerCost) (ch : NetworkChannel ι)
    (φ : SplitPolicy ι) (t : ℕ) (k : ι) : ℝ :=
  localParamBits layers φ k /
    shannonRate ch.serverPower (ch.channelGain t k) (φ.bandwidth k) ch.noiseDensity

/-- Parameter upload latency `T_{k,t}^{ParU}` (eq. `(9)`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def paramUploadTime (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) (k : ι) : ℝ :=
  localParamBits layers φ k /
    shannonRate w.transmitPower (ch.channelGain t k) (φ.bandwidth k) ch.noiseDensity

/-- Nonnegativity of parameter download latency under positive allocated bandwidth. -/
theorem paramDownloadTime_nonneg (layers : LayerCost) (ch : NetworkChannel ι)
    (φ : SplitPolicy ι) (t : ℕ) (k : ι) (hB : 0 < φ.bandwidth k) :
    0 ≤ paramDownloadTime layers ch φ t k :=
  div_nonneg (localParamBits_nonneg layers φ k)
    (shannonRate_pos ch.serverPower_pos (ch.channelGain_pos t k) hB ch.noiseDensity_pos).le

/-- Nonnegativity of parameter upload latency under positive allocated bandwidth. -/
theorem paramUploadTime_nonneg (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) (k : ι) (hB : 0 < φ.bandwidth k) :
    0 ≤ paramUploadTime layers w ch φ t k :=
  div_nonneg (localParamBits_nonneg layers φ k)
    (shannonRate_pos w.transmitPower_pos (ch.channelGain_pos t k) hB ch.noiseDensity_pos).le

/-- Round execution time `T_{k,t}^{sp}` of worker `k` when splitting (eq. `(10)`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def splitRoundTime (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) (k : ι) : ℝ :=
  ((localIterCount w : ℝ) / 2) * (∑ s : Fin 4, stageDuration layers w ch φ t k s) +
    paramDownloadTime layers ch φ t k + paramUploadTime layers w ch φ t k

/-- Round energy consumption `E_{k,t}^{sp}` of worker `k` when splitting (eq. `(11)`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def splitRoundEnergy (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) (k : ι) : ℝ :=
  ((localIterCount w : ℝ) / 2) *
      (∑ s : Fin 4, w.capacitance * (stageFreq layers w ch φ t k s) ^ 3 *
        stageDuration layers w ch φ t k s +
       2 * w.transmitPower *
        (uploadForwardTime layers w ch φ t k + uploadBackwardTime layers w ch φ t k)) +
    w.transmitPower * paramUploadTime layers w ch φ t k

/-- Full-model local computation time at maximum frequency for a non-splitting worker. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nonSplitMaxComputeTime (layers : LayerCost) (w : WorkerCapabilities) : ℝ :=
  ((w.localEpochs * w.datasetSize : ℕ) : ℝ) *
    layerSum (fun l ↦ layers.forwardFlops l + layers.backwardFlops l) 1 layers.numLayers /
    (w.maxFreq * w.flopsPerCycle)

/-- Nonnegativity of full-model local computation time at maximum frequency. -/
theorem nonSplitMaxComputeTime_nonneg (layers : LayerCost) (w : WorkerCapabilities) :
    0 ≤ nonSplitMaxComputeTime layers w :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (layerSum_nonneg
    (fun l ↦ add_nonneg (layers.forwardFlops_nonneg l) (layers.backwardFlops_nonneg l))
    1 layers.numLayers)) (mul_pos w.maxFreq_pos w.flopsPerCycle_pos).le

/-- Global round duration `T_t^{max}` across all workers `k ∈ K` (eq. `(13)`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def roundMaxTime [Fintype ι] [Nonempty ι] (layers : LayerCost)
    (w : ι → WorkerCapabilities) (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦
    (1 - splitIndicator φ k) * splitRoundTime layers (w k) ch φ t k +
      splitIndicator φ k * (nonSplitMaxComputeTime layers (w k) +
        paramDownloadTime layers ch φ t k + paramUploadTime layers (w k) ch φ t k)

/-- Adaptive local CPU frequency `f_{k,t}^{nsp}` of a non-splitting worker (eq. `(12)`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def nonSplitFreq [Fintype ι] [Nonempty ι] (layers : LayerCost)
    (w : ι → WorkerCapabilities) (ch : NetworkChannel ι) (φ : SplitPolicy ι)
    (t : ℕ) (k : ι) : ℝ :=
  ((w k).localEpochs * (w k).datasetSize : ℕ) *
    layerSum (fun l ↦ layers.forwardFlops l + layers.backwardFlops l) 1 layers.numLayers /
    ((roundMaxTime layers w ch φ t - paramDownloadTime layers ch φ t k -
      paramUploadTime layers (w k) ch φ t k) * (w k).flopsPerCycle)

/-- Energy consumption `E_{k,t}^{nsp}` of a non-splitting worker in round `t` (eq. `(15)`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def nonSplitRoundEnergy [Fintype ι] [Nonempty ι] (layers : LayerCost)
    (w : ι → WorkerCapabilities) (ch : NetworkChannel ι) (φ : SplitPolicy ι)
    (t : ℕ) (k : ι) : ℝ :=
  (w k).capacitance * (nonSplitFreq layers w ch φ t k) ^ 3 *
    (roundMaxTime layers w ch φ t - paramDownloadTime layers ch φ t k -
      paramUploadTime layers (w k) ch φ t k) +
    (w k).transmitPower * paramUploadTime layers (w k) ch φ t k

/-- Total energy consumption `E_t^{sum}` of all workers in round `t` (eq. `(16)`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def roundTotalEnergy [Fintype ι] [Nonempty ι] (layers : LayerCost)
    (w : ι → WorkerCapabilities) (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) : ℝ :=
  ∑ k : ι, ((1 - splitIndicator φ k) * splitRoundEnergy layers (w k) ch φ t k +
    splitIndicator φ k * nonSplitRoundEnergy layers w ch φ t k)

/-- Definitional equality for `localParamBits`. -/
theorem localParamBits_def (layers : LayerCost) (φ : SplitPolicy ι) (k : ι) :
    localParamBits layers φ k =
      layerSum layers.paramBits 1 (φ.splitStart k) +
        layerSum layers.paramBits (φ.splitEnd k + 1) layers.numLayers := rfl

/-- Definitional equality for `paramDownloadTime`. -/
theorem paramDownloadTime_def (layers : LayerCost) (ch : NetworkChannel ι)
    (φ : SplitPolicy ι) (t : ℕ) (k : ι) :
    paramDownloadTime layers ch φ t k =
      localParamBits layers φ k /
        shannonRate ch.serverPower (ch.channelGain t k) (φ.bandwidth k) ch.noiseDensity := rfl

/-- Definitional equality for `paramUploadTime`. -/
theorem paramUploadTime_def (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) (k : ι) :
    paramUploadTime layers w ch φ t k =
      localParamBits layers φ k /
        shannonRate w.transmitPower (ch.channelGain t k) (φ.bandwidth k) ch.noiseDensity := rfl

/-- Definitional equality for `splitRoundTime`. -/
theorem splitRoundTime_def (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) (k : ι) :
    splitRoundTime layers w ch φ t k =
      ((localIterCount w : ℝ) / 2) * (∑ s : Fin 4, stageDuration layers w ch φ t k s) +
        paramDownloadTime layers ch φ t k + paramUploadTime layers w ch φ t k := rfl

/-- Definitional equality for `splitRoundEnergy`. -/
theorem splitRoundEnergy_def (layers : LayerCost) (w : WorkerCapabilities)
    (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) (k : ι) :
    splitRoundEnergy layers w ch φ t k =
      ((localIterCount w : ℝ) / 2) *
          (∑ s : Fin 4, w.capacitance * (stageFreq layers w ch φ t k s) ^ 3 *
            stageDuration layers w ch φ t k s +
           2 * w.transmitPower *
            (uploadForwardTime layers w ch φ t k + uploadBackwardTime layers w ch φ t k)) +
        w.transmitPower * paramUploadTime layers w ch φ t k := rfl

/-- Definitional equality for `nonSplitMaxComputeTime`. -/
theorem nonSplitMaxComputeTime_def (layers : LayerCost) (w : WorkerCapabilities) :
    nonSplitMaxComputeTime layers w =
      ((w.localEpochs * w.datasetSize : ℕ) : ℝ) *
        layerSum (fun l ↦ layers.forwardFlops l + layers.backwardFlops l) 1 layers.numLayers /
        (w.maxFreq * w.flopsPerCycle) := rfl

/-- Definitional equality for `roundMaxTime`. -/
theorem roundMaxTime_def [Fintype ι] [Nonempty ι] (layers : LayerCost)
    (w : ι → WorkerCapabilities) (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) :
    roundMaxTime layers w ch φ t =
      Finset.univ.sup' Finset.univ_nonempty fun k ↦
        (1 - splitIndicator φ k) * splitRoundTime layers (w k) ch φ t k +
          splitIndicator φ k * (nonSplitMaxComputeTime layers (w k) +
            paramDownloadTime layers ch φ t k + paramUploadTime layers (w k) ch φ t k) := rfl

/-- Definitional equality for `nonSplitFreq`. -/
theorem nonSplitFreq_def [Fintype ι] [Nonempty ι] (layers : LayerCost)
    (w : ι → WorkerCapabilities) (ch : NetworkChannel ι) (φ : SplitPolicy ι)
    (t : ℕ) (k : ι) :
    nonSplitFreq layers w ch φ t k =
      ((w k).localEpochs * (w k).datasetSize : ℕ) *
        layerSum (fun l ↦ layers.forwardFlops l + layers.backwardFlops l) 1 layers.numLayers /
        ((roundMaxTime layers w ch φ t - paramDownloadTime layers ch φ t k -
          paramUploadTime layers (w k) ch φ t k) * (w k).flopsPerCycle) := rfl

/-- Definitional equality for `nonSplitRoundEnergy`. -/
theorem nonSplitRoundEnergy_def [Fintype ι] [Nonempty ι] (layers : LayerCost)
    (w : ι → WorkerCapabilities) (ch : NetworkChannel ι) (φ : SplitPolicy ι)
    (t : ℕ) (k : ι) :
    nonSplitRoundEnergy layers w ch φ t k =
      (w k).capacitance * (nonSplitFreq layers w ch φ t k) ^ 3 *
        (roundMaxTime layers w ch φ t - paramDownloadTime layers ch φ t k -
          paramUploadTime layers (w k) ch φ t k) +
        (w k).transmitPower * paramUploadTime layers (w k) ch φ t k := rfl

/-- Definitional equality for `roundTotalEnergy`. -/
theorem roundTotalEnergy_def [Fintype ι] [Nonempty ι] (layers : LayerCost)
    (w : ι → WorkerCapabilities) (ch : NetworkChannel ι) (φ : SplitPolicy ι) (t : ℕ) :
    roundTotalEnergy layers w ch φ t =
      ∑ k : ι, ((1 - splitIndicator φ k) * splitRoundEnergy layers (w k) ch φ t k +
        splitIndicator φ k * nonSplitRoundEnergy layers w ch φ t k) := rfl

/-- Bi-objective function `V(φ) = (V_1(φ), V_2(φ))` (total training time and energy over `τ`
global rounds) on `Fin 2 → ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hfslObjectives [Fintype ι] [Nonempty ι] (layers : LayerCost)
    (w : ι → WorkerCapabilities) (ch : NetworkChannel ι) (τ : ℕ)
    (φ : SplitPolicy ι) : Fin 2 → ℝ :=
  ![∑ t ∈ Finset.range τ, roundMaxTime layers w ch φ t,
    ∑ t ∈ Finset.range τ, roundTotalEnergy layers w ch φ t]

/-- Definitional equality for `hfslObjectives`. -/
theorem hfslObjectives_def [Fintype ι] [Nonempty ι] (layers : LayerCost)
    (w : ι → WorkerCapabilities) (ch : NetworkChannel ι) (τ : ℕ) (φ : SplitPolicy ι) :
    hfslObjectives layers w ch τ φ =
      ![∑ t ∈ Finset.range τ, roundMaxTime layers w ch φ t,
        ∑ t ∈ Finset.range τ, roundTotalEnergy layers w ch φ t] := rfl

/-- Time objective coordinate `hfslObjectives layers w ch τ φ 0 = ∑ t ∈ range τ, roundMaxTime`. -/
@[simp]
theorem hfslObjectives_zero [Fintype ι] [Nonempty ι] (layers : LayerCost)
    (w : ι → WorkerCapabilities) (ch : NetworkChannel ι) (τ : ℕ) (φ : SplitPolicy ι) :
    hfslObjectives layers w ch τ φ 0 = ∑ t ∈ Finset.range τ, roundMaxTime layers w ch φ t := rfl

/-- Energy objective coordinate `hfslObjectives layers w ch τ φ 1` as total round energy. -/
@[simp]
theorem hfslObjectives_one [Fintype ι] [Nonempty ι] (layers : LayerCost)
    (w : ι → WorkerCapabilities) (ch : NetworkChannel ι) (τ : ℕ) (φ : SplitPolicy ι) :
    hfslObjectives layers w ch τ φ 1 =
      ∑ t ∈ Finset.range τ, roundTotalEnergy layers w ch φ t := rfl

/-- Feasibility predicate for a policy `φ`: server frequency cap (eq. `(17)`), bandwidth cap
(eq. `(18)`), privacy-preserving integer cut bounds `1 ≤ S_k ≤ H_k < L` (eq. `(19)`), and positive
resource allocations required by the latency formulas. -/
@[expose, nolint defsWithUnderscore]
def IsFeasiblePolicy [Fintype ι] (layers : LayerCost) (ch : NetworkChannel ι)
    (φ : SplitPolicy ι) : Prop :=
  (∑ k : ι, (1 - splitIndicator φ k) * φ.edgeFreq k) ≤ ch.maxEdgeFreq ∧
    (∑ k : ι, φ.bandwidth k) ≤ ch.maxBandwidth ∧
    (∀ k, 1 ≤ φ.splitStart k ∧ φ.splitStart k ≤ φ.splitEnd k ∧
      φ.splitEnd k < layers.numLayers) ∧
    (∀ k, 0 < φ.bandwidth k) ∧
    (∀ k, splitIndicator φ k = 0 → 0 < φ.edgeFreq k) ∧
    (∀ k, 0 ≤ φ.edgeFreq k)

/-- Definitional equality for `IsFeasiblePolicy`. -/
theorem isFeasiblePolicy_def [Fintype ι] (layers : LayerCost) (ch : NetworkChannel ι)
    (φ : SplitPolicy ι) :
    IsFeasiblePolicy layers ch φ =
      ((∑ k : ι, (1 - splitIndicator φ k) * φ.edgeFreq k) ≤ ch.maxEdgeFreq ∧
        (∑ k : ι, φ.bandwidth k) ≤ ch.maxBandwidth ∧
        (∀ k, 1 ≤ φ.splitStart k ∧ φ.splitStart k ≤ φ.splitEnd k ∧
          φ.splitEnd k < layers.numLayers) ∧
        (∀ k, 0 < φ.bandwidth k) ∧
        (∀ k, splitIndicator φ k = 0 → 0 < φ.edgeFreq k) ∧
        (∀ k, 0 ≤ φ.edgeFreq k)) := rfl

/-- When worker `k` does not split (`splitIndicator φ k = 1`) and has positive full-model
computation workload, the synchronous round window `T_t^{max} - T_{k,t}^{ParD} - T_{k,t}^{ParU}`
is strictly positive and the adaptive frequency `f_{k,t}^{nsp}` lies in `(0, f_k^{max}]`. -/
theorem nonSplitFreq_pos_and_le_maxFreq [Fintype ι] [Nonempty ι] (layers : LayerCost)
    (w : ι → WorkerCapabilities) (ch : NetworkChannel ι) (φ : SplitPolicy ι)
    (t : ℕ) (k : ι) (hnsp : splitIndicator φ k = 1)
    (hflops : 0 < layerSum (fun l ↦ layers.forwardFlops l + layers.backwardFlops l)
      1 layers.numLayers) :
    0 < nonSplitFreq layers w ch φ t k ∧ nonSplitFreq layers w ch φ t k ≤ (w k).maxFreq := by
  have hsup := Finset.le_sup' (f := fun j ↦
    (1 - splitIndicator φ j) * splitRoundTime layers (w j) ch φ t j +
      splitIndicator φ j * (nonSplitMaxComputeTime layers (w j) +
        paramDownloadTime layers ch φ t j + paramUploadTime layers (w j) ch φ t j))
    (Finset.mem_univ k)
  change _ ≤ roundMaxTime layers w ch φ t at hsup
  rw [hnsp, sub_self, zero_mul, zero_add, one_mul] at hsup
  have hnum_pos : 0 < (((w k).localEpochs * (w k).datasetSize : ℕ) : ℝ) *
      layerSum (fun l ↦ layers.forwardFlops l + layers.backwardFlops l) 1 layers.numLayers :=
    mul_pos (Nat.cast_pos.mpr (Nat.mul_pos (w k).localEpochs_pos (w k).datasetSize_pos)) hflops
  have hcomp_pos : 0 < nonSplitMaxComputeTime layers (w k) :=
    div_pos hnum_pos (mul_pos (w k).maxFreq_pos (w k).flopsPerCycle_pos)
  have hwin_ge : nonSplitMaxComputeTime layers (w k) ≤
      roundMaxTime layers w ch φ t - paramDownloadTime layers ch φ t k -
        paramUploadTime layers (w k) ch φ t k := by linarith
  have hwin_pos : 0 < roundMaxTime layers w ch φ t - paramDownloadTime layers ch φ t k -
      paramUploadTime layers (w k) ch φ t k := hcomp_pos.trans_le hwin_ge
  have hden_pos : 0 < (roundMaxTime layers w ch φ t - paramDownloadTime layers ch φ t k -
      paramUploadTime layers (w k) ch φ t k) * (w k).flopsPerCycle :=
    mul_pos hwin_pos (w k).flopsPerCycle_pos
  refine ⟨div_pos hnum_pos hden_pos, ?_⟩
  rw [nonSplitFreq, div_le_iff₀ hden_pos]
  have hmul := mul_le_mul_of_nonneg_right hwin_ge
    (mul_pos (w k).maxFreq_pos (w k).flopsPerCycle_pos).le
  rw [nonSplitMaxComputeTime, div_mul_cancel₀ _
    (mul_pos (w k).maxFreq_pos (w k).flopsPerCycle_pos).ne'] at hmul
  linarith [mul_assoc (w k).maxFreq (roundMaxTime layers w ch φ t -
    paramDownloadTime layers ch φ t k - paramUploadTime layers (w k) ch φ t k)
    (w k).flopsPerCycle]

/-- Nonnegativity of `splitRoundTime`, `splitRoundEnergy`, `roundMaxTime`, `nonSplitRoundEnergy`,
`roundTotalEnergy`, and both objectives `hfslObjectives` for any feasible policy `φ`. -/
theorem hfslObjectives_nonneg [Fintype ι] [Nonempty ι] (layers : LayerCost)
    (w : ι → WorkerCapabilities) (ch : NetworkChannel ι) (τ : ℕ)
    {φ : SplitPolicy ι} (hfeas : IsFeasiblePolicy layers ch φ) :
    ∀ i : Fin 2, 0 ≤ hfslObjectives layers w ch τ φ i := by
  obtain ⟨_, _, _, hB, _, hfE0⟩ := hfeas
  have huf : ∀ t k, 0 ≤ uploadForwardTime layers (w k) ch φ t k := fun t k ↦ div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (layers.forwardOutBits_nonneg _))
    (shannonRate_pos (w k).transmitPower_pos (ch.channelGain_pos t k)
      (hB k) ch.noiseDensity_pos).le
  have hub : ∀ t k, 0 ≤ uploadBackwardTime layers (w k) ch φ t k := fun t k ↦ div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (layers.backwardGradBits_nonneg _))
    (shannonRate_pos (w k).transmitPower_pos (ch.channelGain_pos t k)
      (hB k) ch.noiseDensity_pos).le
  have hspT : ∀ t k, 0 ≤ splitRoundTime layers (w k) ch φ t k := fun t k ↦ by
    refine add_nonneg (add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦
      stageDuration_nonneg layers (w k) ch φ t k s))
      (paramDownloadTime_nonneg layers ch φ t k (hB k)))
      (paramUploadTime_nonneg layers (w k) ch φ t k (hB k))
  have hspE : ∀ t k, 0 ≤ splitRoundEnergy layers (w k) ch φ t k := fun t k ↦ by
    refine add_nonneg (mul_nonneg (by positivity) (add_nonneg (Finset.sum_nonneg fun s _ ↦ ?_)
      (mul_nonneg (mul_nonneg (by norm_num) (w k).transmitPower_pos.le)
        (add_nonneg (huf t k) (hub t k)))))
      (mul_nonneg (w k).transmitPower_pos.le (paramUploadTime_nonneg layers (w k) ch φ t k (hB k)))
    exact mul_nonneg (mul_nonneg (w k).capacitance_nonneg
      (pow_nonneg (stageFreq_le_maxFreq layers (w k) ch φ t k s).1 3))
      (stageDuration_nonneg layers (w k) ch φ t k s)
  have hroundMax : ∀ t, 0 ≤ roundMaxTime layers w ch φ t := fun t ↦ by
    obtain ⟨k₀⟩ := ‹Nonempty ι›
    have hsup := Finset.le_sup' (f := fun k ↦
      (1 - splitIndicator φ k) * splitRoundTime layers (w k) ch φ t k +
        splitIndicator φ k * (nonSplitMaxComputeTime layers (w k) +
          paramDownloadTime layers ch φ t k + paramUploadTime layers (w k) ch φ t k))
      (Finset.mem_univ k₀)
    refine le_trans (add_nonneg (mul_nonneg (sub_nonneg.mpr (splitIndicator_le_one φ k₀))
      (hspT t k₀)) (mul_nonneg (splitIndicator_nonneg φ k₀) (add_nonneg (add_nonneg
      (nonSplitMaxComputeTime_nonneg layers (w k₀))
      (paramDownloadTime_nonneg layers ch φ t k₀ (hB k₀)))
      (paramUploadTime_nonneg layers (w k₀) ch φ t k₀ (hB k₀))))) hsup
  have hnspE : ∀ t k, splitIndicator φ k = 1 → 0 ≤ nonSplitRoundEnergy layers w ch φ t k := by
    intro t k hnsp
    have hsup := Finset.le_sup' (f := fun j ↦
      (1 - splitIndicator φ j) * splitRoundTime layers (w j) ch φ t j +
        splitIndicator φ j * (nonSplitMaxComputeTime layers (w j) +
          paramDownloadTime layers ch φ t j + paramUploadTime layers (w j) ch φ t j))
      (Finset.mem_univ k)
    change _ ≤ roundMaxTime layers w ch φ t at hsup
    rw [hnsp, sub_self, zero_mul, zero_add, one_mul] at hsup
    have hwin : 0 ≤ roundMaxTime layers w ch φ t - paramDownloadTime layers ch φ t k -
        paramUploadTime layers (w k) ch φ t k := by
      linarith [nonSplitMaxComputeTime_nonneg layers (w k)]
    have hfc_nonneg : 0 ≤ nonSplitFreq layers w ch φ t k :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (layerSum_nonneg (fun l ↦
        add_nonneg (layers.forwardFlops_nonneg l) (layers.backwardFlops_nonneg l))
        1 layers.numLayers)) (mul_nonneg hwin (w k).flopsPerCycle_pos.le)
    exact add_nonneg (mul_nonneg (mul_nonneg (w k).capacitance_nonneg (pow_nonneg hfc_nonneg 3))
      hwin) (mul_nonneg (w k).transmitPower_pos.le
        (paramUploadTime_nonneg layers (w k) ch φ t k (hB k)))
  intro i
  fin_cases i
  · rw [Fin.zero_eta, hfslObjectives_zero]
    exact Finset.sum_nonneg fun t _ ↦ hroundMax t
  · rw [Fin.mk_one, hfslObjectives_one]
    refine Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
    rw [splitIndicator_def]
    split_ifs with h
    · have hk1 : splitIndicator φ k = 1 := (splitIndicator_eq_one_iff φ k).mpr h
      simpa [hk1] using hnspE t k hk1
    · have hk0 : splitIndicator φ k = 0 := (splitIndicator_eq_zero_iff φ k).mpr h
      simpa [hk0] using hspE t k

/-- A feasible policy `φStar` is Pareto optimal for the HFSL problem over the feasible set
`{φ | IsFeasiblePolicy layers ch φ}` iff it satisfies `Multiobjective.IsEfficient`. -/
@[expose, nolint defsWithUnderscore]
def IsParetoOptimalHfslPolicy [Fintype ι] [Nonempty ι] (layers : LayerCost)
    (w : ι → WorkerCapabilities) (ch : NetworkChannel ι) (τ : ℕ)
    (φStar : SplitPolicy ι) : Prop :=
  Multiobjective.IsEfficient {φ | IsFeasiblePolicy layers ch φ}
    (hfslObjectives layers w ch τ) φStar

/-- Definitional equality for `IsParetoOptimalHfslPolicy`. -/
theorem isParetoOptimalHfslPolicy_def [Fintype ι] [Nonempty ι] (layers : LayerCost)
    (w : ι → WorkerCapabilities) (ch : NetworkChannel ι) (τ : ℕ)
    (φStar : SplitPolicy ι) :
    IsParetoOptimalHfslPolicy layers w ch τ φStar =
      Multiobjective.IsEfficient {φ | IsFeasiblePolicy layers ch φ}
        (hfslObjectives layers w ch τ) φStar := rfl

/-- Equivalence characterization of `IsParetoOptimalHfslPolicy`. -/
@[simp]
theorem isParetoOptimalHfslPolicy_iff [Fintype ι] [Nonempty ι] (layers : LayerCost)
    (w : ι → WorkerCapabilities) (ch : NetworkChannel ι) (τ : ℕ)
    (φStar : SplitPolicy ι) :
    IsParetoOptimalHfslPolicy layers w ch τ φStar ↔
      Multiobjective.IsEfficient {φ | IsFeasiblePolicy layers ch φ}
        (hfslObjectives layers w ch τ) φStar := by
  rw [isParetoOptimalHfslPolicy_def layers w ch τ φStar]

end StageAndResourceFormulas

end Papers.arxiv_2209_02428
