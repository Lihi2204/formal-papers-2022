module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyong Zhang, Boyu Chen, Jianfeng Feng,
   Wenlian Lu, "On a framework of data assimilation for neuronal networks", arXiv:2206.02986,
   https://arxiv.org/abs/2206.02986. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Biophysical LIF Neuronal Network and Balloon–Windkessel Hemodynamic BOLD Models

This module formalizes the biophysical Leaky Integrate-and-Fire (LIF) neuronal network model and
the Balloon–Windkessel hemodynamic blood-oxygen-level-dependent (BOLD) observation model from
Wenyong Zhang, Boyu Chen, Jianfeng Feng, and Wenlian Lu, *"On a framework of data assimilation for
neuronal networks"* (`arXiv:2206.02986v1`, June 2022), under standard Lean axioms.

## Main declarations

- **Synapse types and biophysical LIF parameters**: `SynapseType`, `LifParameters`, and
  `IsPhysiologicalLif`.
- **Continuous-time synaptic convolution and subthreshold membrane dynamics**:
  `lifSynapticCurrent`, `lifSubthresholdDeriv`, `lifSynapticGate`, `lifSynapticGate_nonneg`,
  `hasDerivAt_lifSynapticGate_of_not_mem`, `tendsto_lifSynapticGate_nhdsLT`,
  `lifSynapticGate_jump_eq`, `lifSubthresholdDeriv_nonneg_at_min`, and
  `lifSubthresholdDeriv_nonpos_at_max`.
- **Discrete-time Euler LIF network map and population spike rate**: `LifEulerState`,
  `lifEulerStep`, `lifEulerStep_v_lt_vTh`, `lifEulerStep_gate_nonneg`,
  `lifEulerStep_refractory_nonneg`, `populationSpikeRate`, `populationSpikeRate_nonneg`, and
  `populationSpikeRate_le_one`.
- **Balloon–Windkessel hemodynamic ODE, BOLD readout, down-sampling, and error metrics**:
  `HemodynamicParameters`, `IsPhysiologicalHemodynamic`, `HemodynamicState`, `restingState`,
  `balloonWindkesselField`, `boldReadout`, `balloonWindkesselField_equilibrium`,
  `periodicSampleTimes`, `boldDownsample`, `boldRelativeError`, `boldRelativeError_nonneg`,
  `boldRelativeError_eq_zero_iff`, `hasDerivAt_vasodilatory_lyapunov`, and
  `exists_balloonWindkessel_local_solution`.
- **Concrete Table 1 parameter instantiations**: `table1HemodynamicParams`,
  `instIsPhysiologicalHemodynamicTable1`, `table1LifParams`, `isPhysiologicalLif_table1`,
  `benchmarkFiveNeuronWeights`, and `instIsPhysiologicalLifBenchmarkFive`.

## Source correspondence

- `On_a_framework_of_data_assimilation_for_neuronal_networks.tex`:
  - `Eq. (6)`: `LifParameters`, `IsPhysiologicalLif`, `lifSubthresholdDeriv`,
    `lifSubthresholdDeriv_nonneg_at_min`, `lifSubthresholdDeriv_nonpos_at_max`.
  - `Eq. (8)`: `SynapseType`, `lifSynapticCurrent`, `lifSynapticGate`,
    `lifSynapticGate_nonneg`, `hasDerivAt_lifSynapticGate_of_not_mem`,
    `tendsto_lifSynapticGate_nhdsLT`, `lifSynapticGate_jump_eq`.
  - `Eq. (9)` and `Eq. (3)`: `LifEulerState`, `lifEulerStep`,
    `lifEulerStep_v_lt_vTh`, `lifEulerStep_gate_nonneg`, `lifEulerStep_refractory_nonneg`.
  - `Eq. (10)`: `populationSpikeRate`, `populationSpikeRate_nonneg`,
    `populationSpikeRate_le_one`.
  - `Eq. (16)`: `HemodynamicParameters`, `IsPhysiologicalHemodynamic`,
    `HemodynamicState`, `restingState`, `balloonWindkesselField`, `boldReadout`,
    `balloonWindkesselField_equilibrium`, `hasDerivAt_vasodilatory_lyapunov`, and
    `exists_balloonWindkessel_local_solution`.
  - Down-sampling (`TS(l) = y(t_l) + \eta(l)`): `periodicSampleTimes`, `boldDownsample`.
  - Relative error metrics ($\varepsilon_{\mathrm{BOLD}}$, $\varepsilon_h$):
    `boldRelativeError`, `boldRelativeError_nonneg`, `boldRelativeError_eq_zero_iff`.
  - `Table 1`: `table1HemodynamicParams`, `instIsPhysiologicalHemodynamicTable1`,
    `table1LifParams`, `isPhysiologicalLif_table1`, `benchmarkFiveNeuronWeights`,
    `instIsPhysiologicalLifBenchmarkFive`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2206_02986

/-! ### Four Synapse Types and Biophysical LIF Network Parameters -/

/-- The four receptor-mediated synaptic channels modeled in the LIF neuronal network:
excitatory AMPA and NMDA channels, and inhibitory $\mathrm{GABA}_A$ and $\mathrm{GABA}_B$
channels. -/
inductive SynapseType
  | ampa
  | nmda
  | gabaA
  | gabaB
  deriving DecidableEq, Repr

instance : Fintype SynapseType where
  elems := {.ampa, .nmda, .gabaA, .gabaB}
  complete u := by cases u <;> simp

/-- Biophysical parameters of a network of `N` Leaky Integrate-and-Fire (LIF) neurons coupled
through the four synaptic channels in `SynapseType`. -/
@[ext]
structure LifParameters (N : ℕ) where
  /-- Membrane capacitance $C_i$ of each neuron. -/
  C : Fin N → ℝ
  /-- Membrane leak conductance $g_{L,i}$ of each neuron. -/
  gL : Fin N → ℝ
  /-- Membrane leak reversal potential $V_L$. -/
  vL : ℝ
  /-- Spike firing threshold potential $V_{\mathrm{th},i}$ of each neuron. -/
  vTh : Fin N → ℝ
  /-- Post-spike reset and refractory membrane potential $V_{\mathrm{rest}}$. -/
  vRest : ℝ
  /-- Absolute refractory period duration $T_{\mathrm{ref}}$. -/
  tRef : ℝ
  /-- Maximal synaptic conductance $g_{u,i}$ by channel $u$ and postsynaptic neuron $i$. -/
  gSyn : SynapseType → Fin N → ℝ
  /-- Synaptic reversal potential $V_{u,i}$ by channel $u$ and postsynaptic neuron $i$. -/
  vSyn : SynapseType → Fin N → ℝ
  /-- Exponential synaptic decay time constant $\tau_{u,i}$ by channel $u$ and neuron $i$. -/
  tauSyn : SynapseType → Fin N → ℝ
  /-- Directed synaptic connectivity weight matrices $W_u = [w_{ij}^u]$ from neuron $j$ to
  neuron $i$. -/
  weights : SynapseType → Matrix (Fin N) (Fin N) ℝ

/-- Biophysical positivity and ordering constraints on `LifParameters N`: positive capacitances,
leak conductances, and synaptic decay time constants; nonnegative refractory period, synaptic
conductances, and coupling weights; and reset potential strictly below firing threshold. -/
class IsPhysiologicalLif {N : ℕ} (p : LifParameters N) : Prop where
  /-- Membrane capacitances are strictly positive. -/
  C_pos : ∀ i, 0 < p.C i
  /-- Leak conductances are strictly positive. -/
  gL_pos : ∀ i, 0 < p.gL i
  /-- Refractory period is nonnegative. -/
  tRef_nonneg : 0 ≤ p.tRef
  /-- Synaptic conductances are nonnegative. -/
  gSyn_nonneg : ∀ u i, 0 ≤ p.gSyn u i
  /-- Synaptic decay time constants are strictly positive. -/
  tauSyn_pos : ∀ u i, 0 < p.tauSyn u i
  /-- Synaptic coupling weights are nonnegative. -/
  weights_nonneg : ∀ u i j, 0 ≤ p.weights u i j
  /-- Post-spike reset potential lies strictly below firing threshold. -/
  vRest_lt_vTh : ∀ i, p.vRest < p.vTh i

/-! ### Continuous-Time Synaptic Convolution and LIF Subthreshold Dynamics -/

/-- Ohmic synaptic current $I_{u,i} = g_{u,i}(V_{u,i} - V_i) J_{u,i}$ into neuron $i$ through
synaptic channel $u$. -/
def lifSynapticCurrent {N : ℕ} (p : LifParameters N) (v : Fin N → ℝ)
    (J : SynapseType → Fin N → ℝ) (u : SynapseType) (i : Fin N) : ℝ :=
  p.gSyn u i * (p.vSyn u i - v i) * J u i

/-- Definitional unfolding lemma for `lifSynapticCurrent`. -/
theorem lifSynapticCurrent_def {N : ℕ} (p : LifParameters N) (v : Fin N → ℝ)
    (J : SynapseType → Fin N → ℝ) (u : SynapseType) (i : Fin N) :
    lifSynapticCurrent p v J u i = p.gSyn u i * (p.vSyn u i - v i) * J u i :=
  by rfl

@[simp]
theorem lifSynapticCurrent_zero_gate {N : ℕ} (p : LifParameters N) (v : Fin N → ℝ)
    (u : SynapseType) (i : Fin N) :
    lifSynapticCurrent p v (fun _ _ ↦ 0) u i = 0 := by
  simp [lifSynapticCurrent]

/-- Subthreshold membrane-potential time derivative $\dot{V}_i$ in the capacitance-voltage LIF
equation, divided by membrane capacitance $C_i$. -/
noncomputable def lifSubthresholdDeriv {N : ℕ} (p : LifParameters N) (iExt : Fin N → ℝ)
    (v : Fin N → ℝ) (J : SynapseType → Fin N → ℝ) (i : Fin N) : ℝ :=
  (-p.gL i * (v i - p.vL) + (∑ u : SynapseType, lifSynapticCurrent p v J u i) + iExt i) /
    p.C i

/-- Definitional unfolding lemma for `lifSubthresholdDeriv`. -/
theorem lifSubthresholdDeriv_def {N : ℕ} (p : LifParameters N) (iExt : Fin N → ℝ)
    (v : Fin N → ℝ) (J : SynapseType → Fin N → ℝ) (i : Fin N) :
    lifSubthresholdDeriv p iExt v J i =
      (-p.gL i * (v i - p.vL) + (∑ u : SynapseType, lifSynapticCurrent p v J u i) + iExt i) /
        p.C i :=
  by rfl

/-- Exact exponential temporal convolution solution $J_{u,i}(t)$ for the synaptic gating
variable driven by finite presynaptic spike trains `spikes : Fin N → Finset ℝ`. -/
noncomputable def lifSynapticGate {N : ℕ} (p : LifParameters N)
    (J₀ : SynapseType → Fin N → ℝ) (spikes : Fin N → Finset ℝ)
    (u : SynapseType) (i : Fin N) (t : ℝ) : ℝ :=
  J₀ u i * Real.exp (-t / p.tauSyn u i) +
    ∑ j : Fin N, p.weights u i j *
      ∑ s ∈ (spikes j).filter (· ≤ t), Real.exp (-(t - s) / p.tauSyn u i)

/-- Definitional unfolding lemma for `lifSynapticGate`. -/
theorem lifSynapticGate_def {N : ℕ} (p : LifParameters N)
    (J₀ : SynapseType → Fin N → ℝ) (spikes : Fin N → Finset ℝ)
    (u : SynapseType) (i : Fin N) (t : ℝ) :
    lifSynapticGate p J₀ spikes u i t =
      J₀ u i * Real.exp (-t / p.tauSyn u i) +
        ∑ j : Fin N, p.weights u i j *
          ∑ s ∈ (spikes j).filter (· ≤ t), Real.exp (-(t - s) / p.tauSyn u i) :=
  by rfl

@[simp]
theorem lifSynapticGate_empty_spikes {N : ℕ} (p : LifParameters N)
    (J₀ : SynapseType → Fin N → ℝ) (u : SynapseType) (i : Fin N) (t : ℝ) :
    lifSynapticGate p J₀ (fun _ ↦ ∅) u i t = J₀ u i * Real.exp (-t / p.tauSyn u i) := by
  rw [lifSynapticGate_def p J₀ (fun _ ↦ ∅) u i t]
  simp

/-- Nonnegativity of the exponential synaptic convolution `lifSynapticGate` whenever initial
gating values and incoming synaptic weights are nonnegative. -/
theorem lifSynapticGate_nonneg {N : ℕ} (p : LifParameters N)
    (J₀ : SynapseType → Fin N → ℝ) (spikes : Fin N → Finset ℝ)
    (u : SynapseType) (i : Fin N) (t : ℝ)
    (hJ₀ : 0 ≤ J₀ u i) (hw : ∀ j, 0 ≤ p.weights u i j) :
    0 ≤ lifSynapticGate p J₀ spikes u i t := by
  rw [lifSynapticGate_def p J₀ spikes u i t]
  refine add_nonneg (mul_nonneg hJ₀ (Real.exp_pos _).le) ?_
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) ?_
  exact Finset.sum_nonneg fun s _ ↦ (Real.exp_pos _).le

private lemma eventually_filter_le_eq (S : Finset ℝ) {t : ℝ} (ht : t ∉ S) :
    ∀ᶠ τ in 𝓝 t, S.filter (· ≤ τ) = S.filter (· ≤ t) := by
  have hmem : ∀ s ∈ S, ∀ᶠ τ in 𝓝 t, (s ≤ τ ↔ s ≤ t) := by
    intro s hs
    rcases lt_or_gt_of_ne (fun hst : s = t ↦ ht (hst ▸ hs)) with hlt | hgt
    · filter_upwards [Ioi_mem_nhds hlt] with τ hτ
      exact iff_of_true (le_of_lt hτ) (le_of_lt hlt)
    · filter_upwards [Iio_mem_nhds hgt] with τ hτ
      exact iff_of_false (not_le_of_gt hτ) (not_le_of_gt hgt)
  filter_upwards [(Finset.eventually_all S).2 hmem] with τ hτ
  exact Finset.filter_congr hτ

/-- Between presynaptic spike times, the exponential convolution `lifSynapticGate` satisfies the
homogeneous first-order decay ODE $\dot{J}_{u,i}(t) = -J_{u,i}(t) / \tau_{u,i}$. -/
theorem hasDerivAt_lifSynapticGate_of_not_mem {N : ℕ} (p : LifParameters N)
    (J₀ : SynapseType → Fin N → ℝ) (spikes : Fin N → Finset ℝ)
    (u : SynapseType) (i : Fin N) {t : ℝ}
    (_htau : p.tauSyn u i ≠ 0)
    (hnot : t ∉ (⋃ j : Fin N, (spikes j : Set ℝ))) :
    HasDerivAt (fun τ ↦ lifSynapticGate p J₀ spikes u i τ)
      (-(lifSynapticGate p J₀ spikes u i t) / p.tauSyn u i) t := by
  have hnot_j : ∀ j : Fin N, t ∉ spikes j := fun j hj ↦
    hnot (Set.mem_iUnion.mpr ⟨j, hj⟩)
  have hev : (fun τ ↦ lifSynapticGate p J₀ spikes u i τ) =ᶠ[𝓝 t]
      fun τ ↦ J₀ u i * Real.exp (-τ / p.tauSyn u i) +
        ∑ j : Fin N, p.weights u i j *
          ∑ s ∈ (spikes j).filter (· ≤ t), Real.exp (-(τ - s) / p.tauSyn u i) := by
    have hall : ∀ᶠ τ in 𝓝 t, ∀ j ∈ (Finset.univ : Finset (Fin N)),
        (spikes j).filter (· ≤ τ) = (spikes j).filter (· ≤ t) :=
      (Finset.eventually_all Finset.univ).2 fun j _ ↦
        eventually_filter_le_eq (spikes j) (hnot_j j)
    filter_upwards [hall] with τ hτ
    simp only [lifSynapticGate]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hτ j hj]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  set c : ℝ := p.tauSyn u i
  have hid : HasDerivAt (fun τ : ℝ ↦ τ) 1 t := hasDerivAt_id t
  have hlin0 : HasDerivAt (fun τ : ℝ ↦ -τ / c) (-1 / c) t :=
    hid.neg.div_const c
  have hexp0 : HasDerivAt (fun τ ↦ J₀ u i * Real.exp (-τ / c))
      (J₀ u i * (Real.exp (-t / c) * (-1 / c))) t :=
    (hlin0.exp).const_mul (J₀ u i)
  have hsum : HasDerivAt
      (fun τ ↦ ∑ j : Fin N, p.weights u i j *
        ∑ s ∈ (spikes j).filter (· ≤ t), Real.exp (-(τ - s) / c))
      (∑ j : Fin N, p.weights u i j *
        ∑ s ∈ (spikes j).filter (· ≤ t), Real.exp (-(t - s) / c) * (-1 / c)) t := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    refine (HasDerivAt.fun_sum fun s _ ↦ ?_).const_mul (p.weights u i j)
    exact (((hid.sub_const s).neg).div_const c).exp
  have hsum_eq :
      (∑ j : Fin N, p.weights u i j *
        ∑ s ∈ (spikes j).filter (· ≤ t), Real.exp (-(t - s) / c) * (-1 / c)) =
      (-1 / c) * ∑ j : Fin N, p.weights u i j *
        ∑ s ∈ (spikes j).filter (· ≤ t), Real.exp (-(t - s) / c) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul]
    ring
  convert hexp0.add hsum using 1
  rw [hsum_eq]
  simp only [lifSynapticGate, c]
  ring

private lemma eventually_nhdsLT_filter_le_eq (S : Finset ℝ) (t : ℝ) :
    ∀ᶠ τ in 𝓝[<] t, S.filter (· ≤ τ) = S.filter (· < t) := by
  have hmem : ∀ s ∈ S, ∀ᶠ τ in 𝓝[<] t, (s ≤ τ ↔ s < t) := by
    intro s _
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · filter_upwards [Ioo_mem_nhdsLT hlt] with τ hτ
      exact iff_of_true hτ.1.le hlt
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact iff_of_false (not_le_of_gt hτ) (lt_irrefl s)
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact iff_of_false (not_le_of_gt (lt_trans hτ hgt)) (not_lt_of_ge hgt.le)
  filter_upwards [(Finset.eventually_all S).2 hmem] with τ hτ
  exact Finset.filter_congr hτ

/-- Left-hand limit of `lifSynapticGate` as $\tau \to t^-$: strictly prior spikes (`s < t`)
contribute with exponential decay, while any spike occurring at time $t$ has not yet arrived. -/
theorem tendsto_lifSynapticGate_nhdsLT {N : ℕ} (p : LifParameters N)
    (J₀ : SynapseType → Fin N → ℝ) (spikes : Fin N → Finset ℝ)
    (u : SynapseType) (i : Fin N) (t : ℝ) (_htau : p.tauSyn u i ≠ 0) :
    Tendsto (fun τ ↦ lifSynapticGate p J₀ spikes u i τ) (𝓝[<] t)
      (𝓝 (J₀ u i * Real.exp (-t / p.tauSyn u i) +
        ∑ j : Fin N, p.weights u i j *
          ∑ s ∈ (spikes j).filter (· < t), Real.exp (-(t - s) / p.tauSyn u i))) := by
  have hall : ∀ᶠ τ in 𝓝[<] t, ∀ j ∈ (Finset.univ : Finset (Fin N)),
      (spikes j).filter (· ≤ τ) = (spikes j).filter (· < t) :=
    (Finset.eventually_all Finset.univ).2 fun j _ ↦
      eventually_nhdsLT_filter_le_eq (spikes j) t
  have hev : (fun τ ↦ lifSynapticGate p J₀ spikes u i τ) =ᶠ[𝓝[<] t]
      fun τ ↦ J₀ u i * Real.exp (-τ / p.tauSyn u i) +
        ∑ j : Fin N, p.weights u i j *
          ∑ s ∈ (spikes j).filter (· < t), Real.exp (-(τ - s) / p.tauSyn u i) := by
    filter_upwards [hall] with τ hτ
    simp only [lifSynapticGate]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hτ j hj]
  have hcont : Continuous
      (fun τ : ℝ ↦ J₀ u i * Real.exp (-τ / p.tauSyn u i) +
        ∑ j : Fin N, p.weights u i j *
          ∑ s ∈ (spikes j).filter (· < t), Real.exp (-(τ - s) / p.tauSyn u i)) := by
    fun_prop
  exact (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-- Instantaneous synaptic jump of `lifSynapticGate` across time $t$:
$\lim_{\tau \to t^-} \bigl(J_{u,i}(t) - J_{u,i}(\tau)\bigr) =
\sum_{j : t \in \mathrm{spikes}_j} w_{ij}^u$, encoding the Dirac-delta impulse drive in
`Eq. (8)`. -/
theorem lifSynapticGate_jump_eq {N : ℕ} (p : LifParameters N)
    (J₀ : SynapseType → Fin N → ℝ) (spikes : Fin N → Finset ℝ)
    (u : SynapseType) (i : Fin N) (t : ℝ) (htau : p.tauSyn u i ≠ 0) :
    Tendsto (fun τ ↦ lifSynapticGate p J₀ spikes u i t - lifSynapticGate p J₀ spikes u i τ)
      (𝓝[<] t)
      (𝓝 (∑ j : Fin N, if t ∈ spikes j then p.weights u i j else 0)) := by
  have hlim := (tendsto_const_nhds (x := lifSynapticGate p J₀ spikes u i t)).sub
    (tendsto_lifSynapticGate_nhdsLT p J₀ spikes u i t htau)
  convert hlim using 2
  rw [lifSynapticGate_def]
  have hdiff : ∀ j : Fin N,
      p.weights u i j * (∑ s ∈ (spikes j).filter (· ≤ t), Real.exp (-(t - s) / p.tauSyn u i)) -
        p.weights u i j * (∑ s ∈ (spikes j).filter (· < t), Real.exp (-(t - s) / p.tauSyn u i)) =
        if t ∈ spikes j then p.weights u i j else 0 := fun j ↦ by
    by_cases htj : t ∈ spikes j
    · have hfilt : (spikes j).filter (· ≤ t) = insert t ((spikes j).filter (· < t)) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hs, hst⟩
          rcases lt_or_eq_of_le hst with hlt | rfl
          · exact Or.inr ⟨hs, hlt⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨hs, hlt⟩)
          · exact ⟨htj, le_rfl⟩
          · exact ⟨hs, hlt.le⟩
      have hnot_mem : t ∉ (spikes j).filter (· < t) := by simp
      rw [ite_eq_left htj, hfilt, Finset.sum_insert hnot_mem, sub_self, neg_zero, zero_div,
        Real.exp_zero]
      ring
    · have hfilt : (spikes j).filter (· ≤ t) = (spikes j).filter (· < t) := by
        ext s
        simp only [Finset.mem_filter]
        refine ⟨fun ⟨hs, hst⟩ ↦ ⟨hs, lt_of_le_of_ne hst ?_⟩, fun ⟨hs, hlt⟩ ↦ ⟨hs, hlt.le⟩⟩
        rintro rfl
        exact htj hs
      rw [ite_eq_right htj, hfilt, sub_self]
  rw [← Finset.sum_congr rfl fun j _ ↦ hdiff j, Finset.sum_sub_distrib]
  ring

/-- Pointwise lower-barrier restoring drift: when external current is zero, synaptic gates are
nonnegative, and $v_i$ lies at or below $V_L$ and every synaptic reversal potential $V_{u,i}$,
the subthreshold derivative $\dot{V}_i$ is nonnegative. -/
theorem lifSubthresholdDeriv_nonneg_of_le {N : ℕ} (p : LifParameters N) [IsPhysiologicalLif p]
    (v : Fin N → ℝ) (J : SynapseType → Fin N → ℝ) (i : Fin N)
    (hJ : ∀ u, 0 ≤ J u i) (hvL : v i ≤ p.vL) (hvSyn : ∀ u, v i ≤ p.vSyn u i) :
    0 ≤ lifSubthresholdDeriv p (fun _ ↦ 0) v J i := by
  rw [lifSubthresholdDeriv_def]
  refine div_nonneg ?_ (IsPhysiologicalLif.C_pos (p := p) i).le
  have hleak : 0 ≤ -p.gL i * (v i - p.vL) := by
    have h1 : 0 ≤ p.vL - v i := sub_nonneg.mpr hvL
    nlinarith [IsPhysiologicalLif.gL_pos (p := p) i]
  have hsyn : 0 ≤ ∑ u : SynapseType, lifSynapticCurrent p v J u i := by
    refine Finset.sum_nonneg fun u _ ↦ ?_
    rw [lifSynapticCurrent_def]
    exact mul_nonneg
      (mul_nonneg (IsPhysiologicalLif.gSyn_nonneg (p := p) u i) (sub_nonneg.mpr (hvSyn u)))
      (hJ u)
  linarith

/-- Restoring drift at the lower reversal bound: when $v_i \le \min(V_L, \inf_u V_{u,i})$ with
zero external drive and nonnegative synaptic gates, $\dot{V}_i \ge 0$. -/
theorem lifSubthresholdDeriv_nonneg_at_min {N : ℕ} (p : LifParameters N) [IsPhysiologicalLif p]
    (v : Fin N → ℝ) (J : SynapseType → Fin N → ℝ) (i : Fin N)
    (hJ : ∀ u, 0 ≤ J u i)
    (hv : v i ≤ min p.vL (⨅ u : SynapseType, p.vSyn u i)) :
    0 ≤ lifSubthresholdDeriv p (fun _ ↦ 0) v J i := by
  refine lifSubthresholdDeriv_nonneg_of_le p v J i hJ (hv.trans (min_le_left _ _)) fun u ↦ ?_
  exact hv.trans ((min_le_right _ _).trans (ciInf_le (Set.finite_range _).bddBelow u))

/-- Pointwise upper-barrier restoring drift: when external current is zero, synaptic gates are
nonnegative, and $v_i$ lies at or above $V_L$ and every synaptic reversal potential $V_{u,i}$,
the subthreshold derivative $\dot{V}_i$ is nonpositive. -/
theorem lifSubthresholdDeriv_nonpos_of_ge {N : ℕ} (p : LifParameters N) [IsPhysiologicalLif p]
    (v : Fin N → ℝ) (J : SynapseType → Fin N → ℝ) (i : Fin N)
    (hJ : ∀ u, 0 ≤ J u i) (hvL : p.vL ≤ v i) (hvSyn : ∀ u, p.vSyn u i ≤ v i) :
    lifSubthresholdDeriv p (fun _ ↦ 0) v J i ≤ 0 := by
  rw [lifSubthresholdDeriv_def]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (IsPhysiologicalLif.C_pos (p := p) i).le
  have hleak : -p.gL i * (v i - p.vL) ≤ 0 := by
    have h1 : 0 ≤ v i - p.vL := sub_nonneg.mpr hvL
    nlinarith [IsPhysiologicalLif.gL_pos (p := p) i]
  have hsyn : ∑ u : SynapseType, lifSynapticCurrent p v J u i ≤ 0 := by
    refine Finset.sum_nonpos fun u _ ↦ ?_
    rw [lifSynapticCurrent_def]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (IsPhysiologicalLif.gSyn_nonneg (p := p) u i)
        (sub_nonpos.mpr (hvSyn u)))
      (hJ u)
  linarith

/-- Restoring drift at the upper reversal bound: when $v_i \ge \max(V_L, \sup_u V_{u,i})$ with
zero external drive and nonnegative synaptic gates, $\dot{V}_i \le 0$. -/
theorem lifSubthresholdDeriv_nonpos_at_max {N : ℕ} (p : LifParameters N) [IsPhysiologicalLif p]
    (v : Fin N → ℝ) (J : SynapseType → Fin N → ℝ) (i : Fin N)
    (hJ : ∀ u, 0 ≤ J u i)
    (hv : max p.vL (⨆ u : SynapseType, p.vSyn u i) ≤ v i) :
    lifSubthresholdDeriv p (fun _ ↦ 0) v J i ≤ 0 := by
  refine lifSubthresholdDeriv_nonpos_of_ge p v J i hJ ((le_max_left _ _).trans hv) fun u ↦ ?_
  exact ((le_ciSup (Set.finite_range _).bddAbove u).trans (le_max_right _ _)).trans hv

/-! ### Discrete-Time Euler LIF Network Map and Population Spike Rate -/

/-- State of an `N`-neuron LIF network in discrete-time Euler simulation, recording membrane
potentials, synaptic gating variables, remaining refractory durations, and spike indicators. -/
@[ext]
structure LifEulerState (N : ℕ) where
  /-- Membrane potential $V_i$ of each neuron. -/
  v : Fin N → ℝ
  /-- Synaptic gating variable $J_{u,i}$ for each channel $u$ and neuron $i$. -/
  gate : SynapseType → Fin N → ℝ
  /-- Remaining refractory countdown timer for each neuron. -/
  refractory : Fin N → ℝ
  /-- Boolean spike indicator recording whether neuron $i$ fired on the current step. -/
  spiked : Fin N → Bool

/-- One discrete-time Euler integration step of step size `dt` for the LIF neuronal network:
refractory neurons remain clamped at `p.vRest` while decrementing their refractory timer;
non-refractory neurons advance via explicit Euler integration of `lifSubthresholdDeriv` and, upon
crossing `p.vTh i`, emit a spike and reset to `p.vRest` for duration `p.tRef`; synaptic gates
undergo exponential decay combined with spike-triggered presynaptic jumps. -/
noncomputable def lifEulerStep {N : ℕ} (dt : ℝ) (p : LifParameters N)
    (iExt : Fin N → ℝ) (s : LifEulerState N) : LifEulerState N where
  v i :=
    if 0 < s.refractory i then p.vRest
    else
      let vNext := s.v i + dt * lifSubthresholdDeriv p iExt s.v s.gate i
      if p.vTh i ≤ vNext then p.vRest else vNext
  gate u i :=
    s.gate u i * Real.exp (-dt / p.tauSyn u i) +
      ∑ j : Fin N, p.weights u i j * (if s.spiked j then (1 : ℝ) else 0)
  refractory i :=
    if 0 < s.refractory i then max (s.refractory i - dt) 0
    else
      let vNext := s.v i + dt * lifSubthresholdDeriv p iExt s.v s.gate i
      if p.vTh i ≤ vNext then p.tRef else 0
  spiked i :=
    if 0 < s.refractory i then false
    else if p.vTh i ≤ s.v i + dt * lifSubthresholdDeriv p iExt s.v s.gate i then true else false

/-- Definitional unfolding lemma for `lifEulerStep`. -/
theorem lifEulerStep_def {N : ℕ} (dt : ℝ) (p : LifParameters N)
    (iExt : Fin N → ℝ) (s : LifEulerState N) :
    lifEulerStep dt p iExt s =
      { v := fun i ↦
          if 0 < s.refractory i then p.vRest
          else
            let vNext := s.v i + dt * lifSubthresholdDeriv p iExt s.v s.gate i
            if p.vTh i ≤ vNext then p.vRest else vNext
        gate := fun u i ↦
          s.gate u i * Real.exp (-dt / p.tauSyn u i) +
            ∑ j : Fin N, p.weights u i j * (if s.spiked j then (1 : ℝ) else 0)
        refractory := fun i ↦
          if 0 < s.refractory i then max (s.refractory i - dt) 0
          else
            let vNext := s.v i + dt * lifSubthresholdDeriv p iExt s.v s.gate i
            if p.vTh i ≤ vNext then p.tRef else 0
        spiked := fun i ↦
          if 0 < s.refractory i then false
          else if p.vTh i ≤ s.v i + dt * lifSubthresholdDeriv p iExt s.v s.gate i
            then true else false } :=
  by rfl

@[simp]
theorem lifEulerStep_v {N : ℕ} (dt : ℝ) (p : LifParameters N)
    (iExt : Fin N → ℝ) (s : LifEulerState N) (i : Fin N) :
    (lifEulerStep dt p iExt s).v i =
      if 0 < s.refractory i then p.vRest
      else
        let vNext := s.v i + dt * lifSubthresholdDeriv p iExt s.v s.gate i
        if p.vTh i ≤ vNext then p.vRest else vNext :=
  by rfl

@[simp]
theorem lifEulerStep_gate {N : ℕ} (dt : ℝ) (p : LifParameters N)
    (iExt : Fin N → ℝ) (s : LifEulerState N) (u : SynapseType) (i : Fin N) :
    (lifEulerStep dt p iExt s).gate u i =
      s.gate u i * Real.exp (-dt / p.tauSyn u i) +
        ∑ j : Fin N, p.weights u i j * (if s.spiked j then (1 : ℝ) else 0) :=
  by rfl

@[simp]
theorem lifEulerStep_refractory {N : ℕ} (dt : ℝ) (p : LifParameters N)
    (iExt : Fin N → ℝ) (s : LifEulerState N) (i : Fin N) :
    (lifEulerStep dt p iExt s).refractory i =
      if 0 < s.refractory i then max (s.refractory i - dt) 0
      else
        let vNext := s.v i + dt * lifSubthresholdDeriv p iExt s.v s.gate i
        if p.vTh i ≤ vNext then p.tRef else 0 :=
  by rfl

@[simp]
theorem lifEulerStep_spiked {N : ℕ} (dt : ℝ) (p : LifParameters N)
    (iExt : Fin N → ℝ) (s : LifEulerState N) (i : Fin N) :
    (lifEulerStep dt p iExt s).spiked i =
      if 0 < s.refractory i then false
      else if p.vTh i ≤ s.v i + dt * lifSubthresholdDeriv p iExt s.v s.gate i
        then true else false :=
  by rfl

/-- After any Euler step under physiological parameters, every neuron's membrane potential lies
strictly below its firing threshold. -/
theorem lifEulerStep_v_lt_vTh {N : ℕ} (dt : ℝ) (p : LifParameters N) [IsPhysiologicalLif p]
    (iExt : Fin N → ℝ) (s : LifEulerState N) (i : Fin N) :
    (lifEulerStep dt p iExt s).v i < p.vTh i := by
  rw [lifEulerStep_v]
  split_ifs with href
  · exact IsPhysiologicalLif.vRest_lt_vTh (p := p) i
  · dsimp only
    split_ifs with hcross
    · exact IsPhysiologicalLif.vRest_lt_vTh (p := p) i
    · exact lt_of_not_ge hcross

/-- Nonnegativity of refractory timers is preserved by `lifEulerStep` under physiological
parameters. -/
theorem lifEulerStep_refractory_nonneg {N : ℕ} (dt : ℝ) (p : LifParameters N)
    [IsPhysiologicalLif p] (iExt : Fin N → ℝ) (s : LifEulerState N) (i : Fin N) :
    0 ≤ (lifEulerStep dt p iExt s).refractory i := by
  rw [lifEulerStep_refractory]
  split_ifs
  · exact le_max_right _ 0
  · dsimp only
    split_ifs
    · exact IsPhysiologicalLif.tRef_nonneg (p := p)
    · exact le_rfl

/-- Nonnegativity of synaptic gates is preserved by `lifEulerStep` under physiological
parameters. -/
theorem lifEulerStep_gate_nonneg {N : ℕ} (dt : ℝ) (p : LifParameters N)
    [IsPhysiologicalLif p] (iExt : Fin N → ℝ) (s : LifEulerState N)
    (hs : ∀ u i, 0 ≤ s.gate u i) (u : SynapseType) (i : Fin N) :
    0 ≤ (lifEulerStep dt p iExt s).gate u i := by
  rw [lifEulerStep_gate]
  refine add_nonneg (mul_nonneg (hs u i) (Real.exp_pos _).le) ?_
  refine Finset.sum_nonneg fun j _ ↦
    mul_nonneg (IsPhysiologicalLif.weights_nonneg (p := p) u i j) ?_
  split_ifs <;> norm_num

/-- Mean population firing activity
$z(t) = \frac{1}{N} \sum_{i=1}^{N} \mathbf{1}_{\mathrm{spike}(i)}$
of a discrete-time LIF network state. -/
noncomputable def populationSpikeRate {N : ℕ} (s : LifEulerState N) : ℝ :=
  (∑ i : Fin N, if s.spiked i then (1 : ℝ) else 0) / N

/-- Definitional unfolding lemma for `populationSpikeRate`. -/
theorem populationSpikeRate_def {N : ℕ} (s : LifEulerState N) :
    populationSpikeRate s = (∑ i : Fin N, if s.spiked i then (1 : ℝ) else 0) / N :=
  by rfl

/-- Population spike rate vanishes when no neuron spikes in a nonempty network (`0 < N`). -/
@[simp]
theorem populationSpikeRate_zero {N : ℕ} (_hN : 0 < N) (s : LifEulerState N)
    (hs : ∀ i, s.spiked i = false) :
    populationSpikeRate s = 0 := by
  rw [populationSpikeRate_def]
  have hsum : (∑ i : Fin N, if s.spiked i then (1 : ℝ) else 0) = 0 := by
    simp [hs]
  rw [hsum, zero_div]

/-- Population spike rate is always nonnegative for a nonempty network (`0 < N`). -/
theorem populationSpikeRate_nonneg {N : ℕ} (_hN : 0 < N) (s : LifEulerState N) :
    0 ≤ populationSpikeRate s := by
  rw [populationSpikeRate_def]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Nat.cast_nonneg N)
  split_ifs <;> norm_num

/-- Population spike rate is bounded above by $1$ for a nonempty network (`0 < N`). -/
theorem populationSpikeRate_le_one {N : ℕ} (hN : 0 < N) (s : LifEulerState N) :
    populationSpikeRate s ≤ 1 := by
  rw [populationSpikeRate_def]
  refine (div_le_one (Nat.cast_pos.mpr hN)).mpr ?_
  calc
    (∑ i : Fin N, if s.spiked i then (1 : ℝ) else 0)
      ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
    _ = N := by simp

/-! ### Balloon–Windkessel Hemodynamic Model, Down-Sampling, and BOLD Readout -/

/-- Biophysical parameters $(\varepsilon, \kappa, \gamma, \alpha, \rho, V_0, \tau, k_1, k_2, k_3)$
of the Balloon–Windkessel hemodynamic model. -/
@[ext]
structure HemodynamicParameters where
  /-- Neural efficacy $\varepsilon$ coupling population firing rate to vasodilatory signal. -/
  ε : ℝ
  /-- Rate constant $\kappa$ of vasodilatory signal decay. -/
  κ : ℝ
  /-- Rate constant $\gamma$ of autoregulatory feedback from blood inflow. -/
  γ : ℝ
  /-- Grubb's vessel stiffness exponent $\alpha$. -/
  α : ℝ
  /-- Resting oxygen extraction fraction $\rho \in (0, 1)$. -/
  ρ : ℝ
  /-- Resting blood volume fraction $V_0$. -/
  V₀ : ℝ
  /-- Hemodynamic transit time $\tau$. -/
  τ : ℝ
  /-- BOLD signal weight $k_1$ for deoxyhemoglobin content. -/
  k₁ : ℝ
  /-- BOLD signal weight $k_2$ for deoxyhemoglobin-to-volume ratio. -/
  k₂ : ℝ
  /-- BOLD signal weight $k_3$ for blood volume change. -/
  k₃ : ℝ

/-- Physiological parameter constraints for the Balloon–Windkessel hemodynamic model: strictly
positive transit time $\tau$, Grubb exponent $\alpha$, decay rate $\kappa$, feedback rate $\gamma$,
and resting oxygen extraction fraction $\rho \in (0, 1)$. -/
class IsPhysiologicalHemodynamic (h : HemodynamicParameters) : Prop where
  /-- Hemodynamic transit time $\tau$ is strictly positive. -/
  τ_pos : 0 < h.τ
  /-- Grubb's exponent $\alpha$ is strictly positive. -/
  α_pos : 0 < h.α
  /-- Resting oxygen extraction fraction $\rho$ is strictly positive. -/
  ρ_pos : 0 < h.ρ
  /-- Resting oxygen extraction fraction $\rho$ is strictly less than $1$. -/
  ρ_lt_one : h.ρ < 1
  /-- Vasodilatory decay rate $\kappa$ is strictly positive. -/
  κ_pos : 0 < h.κ
  /-- Autoregulatory feedback rate $\gamma$ is strictly positive. -/
  γ_pos : 0 < h.γ

/-- State vector $(s, f, v, q)$ of a single region of interest in the Balloon–Windkessel
hemodynamic model: vasodilatory signal $s$, normalized blood inflow $f$, normalized blood volume
$v$, and normalized deoxyhemoglobin content $q$. -/
@[ext]
structure HemodynamicState where
  /-- Vasodilatory signal $s$. -/
  s : ℝ
  /-- Normalized cerebral blood inflow $f$. -/
  f : ℝ
  /-- Normalized cerebral blood volume $v$. -/
  v : ℝ
  /-- Normalized deoxyhemoglobin content $q$. -/
  q : ℝ

/-- Physiological baseline equilibrium state $(s, f, v, q) = (0, 1, 1, 1)$ of the
Balloon–Windkessel hemodynamic model. -/
def restingState : HemodynamicState :=
  ⟨0, 1, 1, 1⟩

/-- Definitional unfolding lemma for `restingState`. -/
theorem restingState_def : restingState = ⟨0, 1, 1, 1⟩ :=
  by rfl

@[simp]
theorem restingState_s : restingState.s = 0 :=
  by rfl

@[simp]
theorem restingState_f : restingState.f = 1 :=
  by rfl

@[simp]
theorem restingState_v : restingState.v = 1 :=
  by rfl

@[simp]
theorem restingState_q : restingState.q = 1 :=
  by rfl

/-- Right-hand side vector field $(\dot{s}, \dot{f}, \dot{v}, \dot{q})$ of the four-equation
Balloon–Windkessel hemodynamic ODE system driven by neural activity $z$. -/
noncomputable def balloonWindkesselField (h : HemodynamicParameters) (z : ℝ)
    (x : HemodynamicState) : HemodynamicState where
  s := h.ε * z - h.κ * x.s - h.γ * (x.f - 1)
  f := x.s
  v := (x.f - x.v ^ (1 / h.α)) / h.τ
  q := (x.f * (1 - (1 - h.ρ) ^ (1 / x.f)) / h.ρ - x.v ^ (1 / h.α) * x.q / x.v) / h.τ

/-- Definitional unfolding lemma for `balloonWindkesselField`. -/
theorem balloonWindkesselField_def (h : HemodynamicParameters) (z : ℝ)
    (x : HemodynamicState) :
    balloonWindkesselField h z x =
      { s := h.ε * z - h.κ * x.s - h.γ * (x.f - 1)
        f := x.s
        v := (x.f - x.v ^ (1 / h.α)) / h.τ
        q := (x.f * (1 - (1 - h.ρ) ^ (1 / x.f)) / h.ρ - x.v ^ (1 / h.α) * x.q / x.v) / h.τ } :=
  by rfl

@[simp]
theorem balloonWindkesselField_s (h : HemodynamicParameters) (z : ℝ) (x : HemodynamicState) :
    (balloonWindkesselField h z x).s = h.ε * z - h.κ * x.s - h.γ * (x.f - 1) :=
  by rfl

@[simp]
theorem balloonWindkesselField_f (h : HemodynamicParameters) (z : ℝ) (x : HemodynamicState) :
    (balloonWindkesselField h z x).f = x.s :=
  by rfl

@[simp]
theorem balloonWindkesselField_v (h : HemodynamicParameters) (z : ℝ) (x : HemodynamicState) :
    (balloonWindkesselField h z x).v = (x.f - x.v ^ (1 / h.α)) / h.τ :=
  by rfl

@[simp]
theorem balloonWindkesselField_q (h : HemodynamicParameters) (z : ℝ) (x : HemodynamicState) :
    (balloonWindkesselField h z x).q =
      (x.f * (1 - (1 - h.ρ) ^ (1 / x.f)) / h.ρ - x.v ^ (1 / h.α) * x.q / x.v) / h.τ :=
  by rfl

/-- Nonlinear BOLD observation map
$y = V_0 \bigl[ k_1 (1 - q) + k_2 (1 - q / v) + k_3 (1 - v) \bigr]$
from the hemodynamic state $(s, f, v, q)$. -/
noncomputable def boldReadout (h : HemodynamicParameters) (x : HemodynamicState) : ℝ :=
  h.V₀ * (h.k₁ * (1 - x.q) + h.k₂ * (1 - x.q / x.v) + h.k₃ * (1 - x.v))

/-- Definitional unfolding lemma for `boldReadout`. -/
theorem boldReadout_def (h : HemodynamicParameters) (x : HemodynamicState) :
    boldReadout h x = h.V₀ * (h.k₁ * (1 - x.q) + h.k₂ * (1 - x.q / x.v) + h.k₃ * (1 - x.v)) :=
  by rfl

@[simp]
theorem boldReadout_restingState (h : HemodynamicParameters) :
    boldReadout h restingState = 0 := by
  simp [boldReadout]

@[simp]
theorem balloonWindkesselField_zero_restingState (h : HemodynamicParameters)
    [IsPhysiologicalHemodynamic h] :
    balloonWindkesselField h 0 restingState = ⟨0, 0, 0, 0⟩ := by
  have hρ : h.ρ ≠ 0 := (IsPhysiologicalHemodynamic.ρ_pos (h := h)).ne'
  ext
  · simp
  · simp
  · simp
  · simp [hρ]

/-- Equilibrium property of the Balloon–Windkessel system at rest ($z = 0$): the baseline
state `(0, 1, 1, 1)` is a stationary point of `balloonWindkesselField h 0` and produces zero
BOLD signal `boldReadout h restingState = 0`. -/
theorem balloonWindkesselField_equilibrium (h : HemodynamicParameters)
    [IsPhysiologicalHemodynamic h] :
    balloonWindkesselField h 0 restingState = ⟨0, 0, 0, 0⟩ ∧
      boldReadout h restingState = 0 :=
  ⟨balloonWindkesselField_zero_restingState h, boldReadout_restingState h⟩

/-- Periodic fMRI sampling timestamps $t_l = (l + 1) / f_{\mathrm{samp}}$ for
$l \in \mathrm{Fin}\ L$ and sampling frequency `freq` (such as $1.25\,\mathrm{Hz}$). -/
noncomputable def periodicSampleTimes (L : ℕ) (freq : ℝ) (l : Fin L) : ℝ :=
  ((l : ℕ) + 1 : ℝ) / freq

/-- Definitional unfolding lemma for `periodicSampleTimes`. -/
theorem periodicSampleTimes_def (L : ℕ) (freq : ℝ) (l : Fin L) :
    periodicSampleTimes L freq l = ((l : ℕ) + 1 : ℝ) / freq :=
  by rfl

/-- Down-sampled noisy BOLD observation time series $TS(l) = y(t_l) + \eta(l)$. -/
def boldDownsample {L : ℕ} (y : ℝ → ℝ) (sampleTimes : Fin L → ℝ)
    (η : Fin L → ℝ) (l : Fin L) : ℝ :=
  y (sampleTimes l) + η l

/-- Definitional unfolding lemma for `boldDownsample`. -/
theorem boldDownsample_def {L : ℕ} (y : ℝ → ℝ) (sampleTimes : Fin L → ℝ)
    (η : Fin L → ℝ) (l : Fin L) :
    boldDownsample y sampleTimes η l = y (sampleTimes l) + η l :=
  by rfl

/-- Mean squared relative error metric
$\frac{1}{T} \sum_{t=1}^{T} |y_{\mathrm{sim}}(t) - y_{\mathrm{real}}(t)|^2 /
|y_{\mathrm{real}}(t)|^2$ used for both BOLD trajectory error $\varepsilon_{\mathrm{BOLD}}$ and
hyperparameter error $\varepsilon_h$. -/
noncomputable def boldRelativeError {T : ℕ} (ySim yReal : Fin T → ℝ) : ℝ :=
  (∑ t : Fin T, (ySim t - yReal t) ^ 2 / (yReal t) ^ 2) / T

/-- Definitional unfolding lemma for `boldRelativeError`. -/
theorem boldRelativeError_def {T : ℕ} (ySim yReal : Fin T → ℝ) :
    boldRelativeError ySim yReal =
      (∑ t : Fin T, (ySim t - yReal t) ^ 2 / (yReal t) ^ 2) / T :=
  by rfl

@[simp]
theorem boldRelativeError_self {T : ℕ} (_hT : 0 < T) {y : Fin T → ℝ} (_hy : ∀ t, y t ≠ 0) :
    boldRelativeError y y = 0 := by
  simp [boldRelativeError]

/-- Nonnegativity of `boldRelativeError` for nonempty time series (`0 < T`) with nonvanishing
reference values. -/
theorem boldRelativeError_nonneg {T : ℕ} (_hT : 0 < T) (ySim : Fin T → ℝ)
    {yReal : Fin T → ℝ} (_hy : ∀ t, yReal t ≠ 0) :
    0 ≤ boldRelativeError ySim yReal := by
  rw [boldRelativeError_def]
  exact div_nonneg (Finset.sum_nonneg fun t _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
    (Nat.cast_nonneg T)

/-- Zero-error characterization: for nonempty time series (`0 < T`) with nonvanishing reference
values, `boldRelativeError ySim yReal = 0` holds if and only if `ySim = yReal`. -/
theorem boldRelativeError_eq_zero_iff {T : ℕ} (hT : 0 < T) {ySim yReal : Fin T → ℝ}
    (hy : ∀ t, yReal t ≠ 0) :
    boldRelativeError ySim yReal = 0 ↔ ySim = yReal := by
  rw [boldRelativeError_def, div_eq_zero_iff]
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  simp only [hTne, or_false]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)]
  constructor
  · intro hzero
    ext t
    have ht := hzero t (Finset.mem_univ t)
    rw [div_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff] at ht
    rcases ht with hsub | hy0
    · exact sub_eq_zero.mp hsub
    · exact False.elim (hy t hy0)
  · rintro rfl t _
    simp

/-- Mechanical Lyapunov energy dissipation for the zero-drive vasodilatory-flow oscillator
$\dot{s} = -\kappa s - \gamma (f - 1)$, $\dot{f} = s$: the energy
$E(t) = \frac{1}{2}\bigl(s(t)^2 + \gamma (f(t) - 1)^2\bigr)$ has derivative $-\kappa s(t)^2$. -/
theorem hasDerivAt_vasodilatory_lyapunov (h : HemodynamicParameters)
    (s f : ℝ → ℝ) (t : ℝ)
    (hs : HasDerivAt s (-h.κ * s t - h.γ * (f t - 1)) t)
    (hf : HasDerivAt f (s t) t) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * (s τ ^ 2 + h.γ * (f τ - 1) ^ 2))
      (-h.κ * s t ^ 2) t := by
  have hs2 := hs.pow 2
  have hf1 := ((hf.sub_const 1).pow 2).const_mul h.γ
  convert (hs2.add hf1).const_mul (1 / 2 : ℝ) using 1
  simp only [Nat.cast_ofNat]
  ring

/-- Embed a `HemodynamicState` `(s, f, v, q)` into `EuclideanSpace ℝ (Fin 4)`. -/
def HemodynamicState.toLp (x : HemodynamicState) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x.s, x.f, x.v, x.q]

/-- Project a vector in `EuclideanSpace ℝ (Fin 4)` back to a `HemodynamicState`. -/
def HemodynamicState.ofLp (x : EuclideanSpace ℝ (Fin 4)) : HemodynamicState where
  s := x 0
  f := x 1
  v := x 2
  q := x 3

@[simp]
theorem HemodynamicState.ofLp_toLp (x : HemodynamicState) :
    HemodynamicState.ofLp (HemodynamicState.toLp x) = x := by
  ext <;> rfl

@[simp]
theorem HemodynamicState.toLp_ofLp (x : EuclideanSpace ℝ (Fin 4)) :
    HemodynamicState.toLp (HemodynamicState.ofLp x) = x := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem HemodynamicState.toLp_apply_zero (x : HemodynamicState) :
    x.toLp 0 = x.s :=
  by rfl

@[simp]
theorem HemodynamicState.toLp_apply_one (x : HemodynamicState) :
    x.toLp 1 = x.f :=
  by rfl

@[simp]
theorem HemodynamicState.toLp_apply_two (x : HemodynamicState) :
    x.toLp 2 = x.v :=
  by rfl

@[simp]
theorem HemodynamicState.toLp_apply_three (x : HemodynamicState) :
    x.toLp 3 = x.q :=
  by rfl

@[simp]
theorem HemodynamicState.ofLp_s (x : EuclideanSpace ℝ (Fin 4)) :
    (HemodynamicState.ofLp x).s = x 0 :=
  by rfl

@[simp]
theorem HemodynamicState.ofLp_f (x : EuclideanSpace ℝ (Fin 4)) :
    (HemodynamicState.ofLp x).f = x 1 :=
  by rfl

@[simp]
theorem HemodynamicState.ofLp_v (x : EuclideanSpace ℝ (Fin 4)) :
    (HemodynamicState.ofLp x).v = x 2 :=
  by rfl

@[simp]
theorem HemodynamicState.ofLp_q (x : EuclideanSpace ℝ (Fin 4)) :
    (HemodynamicState.ofLp x).q = x 3 :=
  by rfl

private noncomputable def bwUnitDriveVec : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![1, 0, 0, 0]

private lemma norm_bwUnitDriveVec : ‖bwUnitDriveVec‖ = 1 := by
  rw [PiLp.norm_eq_of_L2]
  simp [bwUnitDriveVec, Fin.sum_univ_four]

private noncomputable def bwAutonomousField (h : HemodynamicParameters)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (balloonWindkesselField h 0 (HemodynamicState.ofLp x)).toLp

private noncomputable def bwVectorField (h : HemodynamicParameters) (z : ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (balloonWindkesselField h (z t) (HemodynamicState.ofLp x)).toLp

private lemma bwField_eq_add (h : HemodynamicParameters) (z : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    (balloonWindkesselField h z (HemodynamicState.ofLp x)).toLp =
      bwAutonomousField h x + (h.ε * z) • bwUnitDriveVec := by
  ext i
  fin_cases i
  · simp [bwAutonomousField, balloonWindkesselField, bwUnitDriveVec]
    ring
  · simp [bwAutonomousField, balloonWindkesselField, bwUnitDriveVec]
  · simp [bwAutonomousField, balloonWindkesselField, bwUnitDriveVec]
  · simp [bwAutonomousField, balloonWindkesselField, bwUnitDriveVec]

private lemma contDiffAt_bwAutonomousField (h : HemodynamicParameters)
    [IsPhysiologicalHemodynamic h] :
    ContDiffAt ℝ 1 (bwAutonomousField h) restingState.toLp := by
  set x₀ : EuclideanSpace ℝ (Fin 4) := restingState.toLp
  have hx1 : x₀ 1 ≠ 0 := by simp [x₀]
  have hx2 : x₀ 2 ≠ 0 := by simp [x₀]
  have hρ : 1 - h.ρ ≠ 0 := sub_ne_zero.mpr (IsPhysiologicalHemodynamic.ρ_lt_one (h := h)).ne'
  refine contDiffAt_piLp' 2 fun i ↦ ?_
  have hc0 : ContDiffAt ℝ 1 (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) x₀ :=
    contDiffAt_piLp_apply (p := 2) (i := 0)
  have hc1 : ContDiffAt ℝ 1 (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1) x₀ :=
    contDiffAt_piLp_apply (p := 2) (i := 1)
  have hc2 : ContDiffAt ℝ 1 (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 2) x₀ :=
    contDiffAt_piLp_apply (p := 2) (i := 2)
  have hc3 : ContDiffAt ℝ 1 (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 3) x₀ :=
    contDiffAt_piLp_apply (p := 2) (i := 3)
  simp only [bwAutonomousField]
  fin_cases i
  · exact ((contDiffAt_const.sub (contDiffAt_const.mul hc0)).sub
      (contDiffAt_const.mul (hc1.sub contDiffAt_const)))
  · exact hc0
  · exact (hc1.sub (hc2.rpow_const_of_ne hx2)).div_const h.τ
  · have hpow1 : ContDiffAt ℝ 1 (fun x : EuclideanSpace ℝ (Fin 4) ↦ (1 - h.ρ) ^ (1 / x 1)) x₀ :=
      contDiffAt_const.rpow (contDiffAt_const.div hc1 hx1) hρ
    have hterm1 : ContDiffAt ℝ 1
        (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1 * (1 - (1 - h.ρ) ^ (1 / x 1)) / h.ρ) x₀ :=
      (hc1.mul (contDiffAt_const.sub hpow1)).div_const h.ρ
    have hterm2 : ContDiffAt ℝ 1
        (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 2 ^ (1 / h.α) * x 3 / x 2) x₀ :=
      ((hc2.rpow_const_of_ne hx2).mul hc3).div hc2 hx2
    exact (hterm1.sub hterm2).div_const h.τ

private lemma continuousAt_bwAutonomousField_of_ne (h : HemodynamicParameters)
    [IsPhysiologicalHemodynamic h] {y : EuclideanSpace ℝ (Fin 4)}
    (hy1 : y 1 ≠ 0) (hy2 : y 2 ≠ 0) :
    ContinuousAt (bwAutonomousField h) y := by
  have hρ : 1 - h.ρ ≠ 0 := sub_ne_zero.mpr (IsPhysiologicalHemodynamic.ρ_lt_one (h := h)).ne'
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).continuousAt.comp ?_
  refine continuousAt_pi.2 fun i ↦ ?_
  have hc0 : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) y :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 0).continuousAt
  have hc1 : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1) y :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 1).continuousAt
  have hc2 : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 2) y :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 2).continuousAt
  have hc3 : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 3) y :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 3).continuousAt
  fin_cases i
  · exact (continuousAt_const.sub (continuousAt_const.mul hc0)).sub
      (continuousAt_const.mul (hc1.sub continuousAt_const))
  · exact hc0
  · exact (hc1.sub (hc2.rpow continuousAt_const (Or.inl hy2))).div_const h.τ
  · have hpow1 : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ (1 - h.ρ) ^ (1 / x 1)) y :=
      continuousAt_const.rpow (continuousAt_const.div hc1 hy1) (Or.inl hρ)
    have hterm1 : ContinuousAt
        (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1 * (1 - (1 - h.ρ) ^ (1 / x 1)) / h.ρ) y :=
      (hc1.mul (continuousAt_const.sub hpow1)).div_const h.ρ
    have hterm2 : ContinuousAt
        (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 2 ^ (1 / h.α) * x 3 / x 2) y :=
      ((hc2.rpow continuousAt_const (Or.inl hy2)).mul hc3).div hc2 hy2
    exact (hterm1.sub hterm2).div_const h.τ

/-- Local Cauchy–Lipschitz (Picard–Lindelöf) existence of a $C^1$ solution trajectory to the
four-equation Balloon–Windkessel hemodynamic ODE system starting from the baseline resting
equilibrium `(0, 1, 1, 1)` for any physiological parameter configuration and bounded continuous
neural drive `z`. -/
theorem exists_balloonWindkessel_local_solution (h : HemodynamicParameters)
    [IsPhysiologicalHemodynamic h] (z : ℝ → ℝ) (hz : Continuous z)
    (hzBound : ∃ M : ℝ, ∀ t, |z t| ≤ M) (t₀ : ℝ) :
    ∃ η > (0 : ℝ), ∃ x : ℝ → EuclideanSpace ℝ (Fin 4),
      x t₀ = restingState.toLp ∧
      ContDiffOn ℝ 1 x (Set.Icc t₀ (t₀ + η)) ∧
      ∀ t ∈ Set.Icc t₀ (t₀ + η),
        HasDerivWithinAt x
          (balloonWindkesselField h (z t) (HemodynamicState.ofLp (x t))).toLp
          (Set.Icc t₀ (t₀ + η)) t := by
  set x₀ : EuclideanSpace ℝ (Fin 4) := restingState.toLp
  obtain ⟨K, s, hs, hLip⟩ := (contDiffAt_bwAutonomousField h).exists_lipschitzOnWith
  obtain ⟨aReal, haReal, has⟩ := Metric.mem_nhds_iff.mp hs
  set a : ℝ≥0 := ⟨aReal / 2, by linarith⟩
  have haPos : 0 < (a : ℝ) := half_pos haReal
  have haSub : closedBall x₀ a ⊆ s :=
    (closedBall_subset_ball (half_lt_self haReal)).trans has
  have hLipBall : LipschitzOnWith K (bwAutonomousField h) (closedBall x₀ a) :=
    hLip.mono haSub
  obtain ⟨M, hM⟩ := hzBound
  set M₀ : ℝ := max M 0
  have hM₀ : ∀ t, |z t| ≤ M₀ := fun t ↦ (hM t).trans (le_max_left M 0)
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right M 0
  set L : ℝ≥0 := ⟨K * a + ‖bwAutonomousField h x₀‖ + |h.ε| * M₀ + 1, by positivity⟩
  have hLPos : 0 < (L : ℝ) := by
    change 0 < (K : ℝ) * a + ‖bwAutonomousField h x₀‖ + |h.ε| * M₀ + 1
    positivity
  set η₀ : ℝ := (a : ℝ) / (L : ℝ)
  have hη₀ : 0 < η₀ := div_pos haPos hLPos
  have hPL : IsPicardLindelof (bwVectorField h z) (tmin := t₀) (tmax := t₀ + η₀)
      ⟨t₀, le_rfl, by linarith⟩ x₀ a 0 L K := by
    refine
      { lipschitzOnWith := fun t _ x hx y hy ↦ ?_
        continuousOn := fun x _ ↦ ?_
        norm_le := fun t _ x hx ↦ ?_
        mul_max_le := ?_ }
    · simp only [bwVectorField, bwField_eq_add, edist_add_right]
      exact hLipBall hx hy
    · simp only [bwVectorField, bwField_eq_add]
      refine ContinuousOn.add continuousOn_const ?_
      exact (continuousOn_const.mul hz.continuousOn).smul continuousOn_const
    · simp only [bwVectorField, bwField_eq_add]
      have hG : ‖bwAutonomousField h x‖ ≤ K * a + ‖bwAutonomousField h x₀‖ := by
        calc
          ‖bwAutonomousField h x‖
            ≤ ‖bwAutonomousField h x - bwAutonomousField h x₀‖ + ‖bwAutonomousField h x₀‖ :=
              norm_le_norm_sub_add _ _
          _ ≤ K * ‖x - x₀‖ + ‖bwAutonomousField h x₀‖ := by
              gcongr
              exact hLipBall.norm_sub_le hx (mem_closedBall_self a.2)
          _ ≤ K * a + ‖bwAutonomousField h x₀‖ := by
              gcongr
              exact mem_closedBall_iff_norm.mp hx
      have hu : ‖(h.ε * z t) • bwUnitDriveVec‖ ≤ |h.ε| * M₀ := by
        rw [norm_smul, norm_bwUnitDriveVec, mul_one, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hM₀ t) (abs_nonneg h.ε)
      calc
        ‖bwAutonomousField h x + (h.ε * z t) • bwUnitDriveVec‖
          ≤ ‖bwAutonomousField h x‖ + ‖(h.ε * z t) • bwUnitDriveVec‖ :=
            norm_add_le _ _
        _ ≤ (K * a + ‖bwAutonomousField h x₀‖) + |h.ε| * M₀ := add_le_add hG hu
        _ ≤ L := by
            change (K : ℝ) * a + ‖bwAutonomousField h x₀‖ + |h.ε| * M₀ ≤
              (K : ℝ) * a + ‖bwAutonomousField h x₀‖ + |h.ε| * M₀ + 1
            linarith
    · simp only [add_sub_cancel_left, sub_self, max_eq_left hη₀.le, NNReal.coe_zero, sub_zero]
      rw [mul_div_cancel₀ _ hLPos.ne']
  obtain ⟨x, hx0, hxDeriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hxCont : ContinuousWithinAt x (Icc t₀ (t₀ + η₀)) t₀ :=
    (HasDerivWithinAt.continuousOn hxDeriv) t₀ ⟨le_rfl, by linarith⟩
  have hBallNhds : ∀ᶠ t in 𝓝[Icc t₀ (t₀ + η₀)] t₀, dist (x t) x₀ < 1 / 2 := by
    have hmem : ball x₀ (1 / 2) ∈ 𝓝 (x t₀) := by
      rw [hx0]
      exact ball_mem_nhds x₀ (by norm_num)
    exact hxCont hmem
  rw [nhdsWithin_Icc_eq_nhdsGE (by linarith : t₀ < t₀ + η₀)] at hBallNhds
  obtain ⟨δ, hδPos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hBallNhds
  set η : ℝ := min η₀ (δ / 2)
  have hηPos : 0 < η := lt_min hη₀ (half_pos hδPos)
  have hIccSub : Icc t₀ (t₀ + η) ⊆ Icc t₀ (t₀ + η₀) :=
    Icc_subset_Icc_right (by linarith [min_le_left η₀ (δ / 2)])
  have hxDeriv' : ∀ t ∈ Icc t₀ (t₀ + η),
      HasDerivWithinAt x (bwVectorField h z t (x t)) (Icc t₀ (t₀ + η)) t :=
    fun t ht ↦ (hxDeriv t (hIccSub ht)).mono hIccSub
  refine ⟨η, hηPos, x, hx0, ?_, hxDeriv'⟩
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc (by linarith : t₀ < t₀ + η))]
  refine ⟨fun t ht ↦ (hxDeriv' t ht).differentiableWithinAt, ?_⟩
  have hDerivEq : EqOn (derivWithin x (Icc t₀ (t₀ + η)))
      (fun t ↦ bwVectorField h z t (x t)) (Icc t₀ (t₀ + η)) :=
    fun t ht ↦ (hxDeriv' t ht).derivWithin (uniqueDiffOn_Icc (by linarith) t ht)
  refine ContinuousOn.congr ?_ hDerivEq
  have hContG : ContinuousOn (fun t ↦ bwAutonomousField h (x t)) (Icc t₀ (t₀ + η)) := by
    intro t ht
    have hdist : dist (x t) x₀ < 1 / 2 := by
      refine hδ ⟨?_, ht.1⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2, min_le_right η₀ (δ / 2)]
    have hy1 : x t 1 ≠ 0 := by
      have h1 : |x t 1 - x₀ 1| < 1 / 2 := (PiLp.dist_apply_le (x t) x₀ 1).trans_lt hdist
      have hx01 : x₀ 1 = 1 := by simp [x₀]
      linarith [abs_lt.mp h1]
    have hy2 : x t 2 ≠ 0 := by
      have h2 : |x t 2 - x₀ 2| < 1 / 2 := (PiLp.dist_apply_le (x t) x₀ 2).trans_lt hdist
      have hx02 : x₀ 2 = 1 := by simp [x₀]
      linarith [abs_lt.mp h2]
    exact (continuousAt_bwAutonomousField_of_ne h hy1 hy2).comp_continuousWithinAt
      ((HasDerivWithinAt.continuousOn hxDeriv') t ht)
  have hContU : ContinuousOn (fun t ↦ (h.ε * z t) • bwUnitDriveVec) (Icc t₀ (t₀ + η)) :=
    (continuousOn_const.mul hz.continuousOn).smul continuousOn_const
  simp_rw [bwVectorField, bwField_eq_add]
  exact hContG.add hContU

/-- Open-interval `HasDerivAt` version of local Balloon–Windkessel ODE existence on
`Ioo t₀ (t₀ + η)`. -/
theorem exists_balloonWindkessel_local_solution_Ioo (h : HemodynamicParameters)
    [IsPhysiologicalHemodynamic h] (z : ℝ → ℝ) (hz : Continuous z)
    (hzBound : ∃ M : ℝ, ∀ t, |z t| ≤ M) (t₀ : ℝ) :
    ∃ η > (0 : ℝ), ∃ x : ℝ → EuclideanSpace ℝ (Fin 4),
      x t₀ = restingState.toLp ∧
      ContDiffOn ℝ 1 x (Set.Icc t₀ (t₀ + η)) ∧
      ∀ t ∈ Set.Ioo t₀ (t₀ + η),
        HasDerivAt x
          (balloonWindkesselField h (z t) (HemodynamicState.ofLp (x t))).toLp t := by
  obtain ⟨η, hη, x, hx0, hxC1, hxDeriv⟩ :=
    exists_balloonWindkessel_local_solution h z hz hzBound t₀
  refine ⟨η, hη, x, hx0, hxC1, fun t ht ↦ ?_⟩
  exact (hxDeriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-! ### Concrete Benchmark Parameter Instantiations -/

/-- Standard benchmark hemodynamic parameter configuration for the Balloon–Windkessel BOLD
model. -/
def table1HemodynamicParams : HemodynamicParameters where
  ε := 200
  κ := 1.25
  γ := 2.5
  α := 0.2
  ρ := 0.8
  V₀ := 0.02
  τ := 1
  k₁ := 5.6
  k₂ := 2
  k₃ := 1.4

/-- Definitional unfolding lemma for `table1HemodynamicParams`. -/
theorem table1HemodynamicParams_def :
    table1HemodynamicParams =
      { ε := 200, κ := 1.25, γ := 2.5, α := 0.2, ρ := 0.8,
        V₀ := 0.02, τ := 1, k₁ := 5.6, k₂ := 2, k₃ := 1.4 } :=
  by rfl

@[simp]
theorem table1HemodynamicParams_eps : table1HemodynamicParams.ε = 200  := by rfl

@[simp]
theorem table1HemodynamicParams_kappa : table1HemodynamicParams.κ = 1.25  := by rfl

@[simp]
theorem table1HemodynamicParams_gamma : table1HemodynamicParams.γ = 2.5  := by rfl

@[simp]
theorem table1HemodynamicParams_alpha : table1HemodynamicParams.α = 0.2  := by rfl

@[simp]
theorem table1HemodynamicParams_rho : table1HemodynamicParams.ρ = 0.8  := by rfl

@[simp]
theorem table1HemodynamicParams_V0 : table1HemodynamicParams.V₀ = 0.02  := by rfl

@[simp]
theorem table1HemodynamicParams_tau : table1HemodynamicParams.τ = 1  := by rfl

@[simp]
theorem table1HemodynamicParams_k1 : table1HemodynamicParams.k₁ = 5.6  := by rfl

@[simp]
theorem table1HemodynamicParams_k2 : table1HemodynamicParams.k₂ = 2  := by rfl

@[simp]
theorem table1HemodynamicParams_k3 : table1HemodynamicParams.k₃ = 1.4  := by rfl

/-- The benchmark hemodynamic parameters satisfy all physiological constraints. -/
instance instIsPhysiologicalHemodynamicTable1 :
    IsPhysiologicalHemodynamic table1HemodynamicParams where
  τ_pos := by norm_num
  α_pos := by norm_num
  ρ_pos := by norm_num
  ρ_lt_one := by norm_num
  κ_pos := by norm_num
  γ_pos := by norm_num

/-- Standard benchmark LIF neuronal network parameter configuration for `N` neurons and
synaptic connectivity matrices `W`, with membrane capacitance $1\,\mu\mathrm{F}$, leak
conductance $0.03\,\mathrm{mS}$, leak potential $-75\,\mathrm{mV}$, firing threshold
$-50\,\mathrm{mV}$, reset potential $-65\,\mathrm{mV}$, refractory period $5\,\mathrm{ms}$,
synaptic reversal potentials $[0, 0, -70, -100]\,\mathrm{mV}$, and synaptic decay constants
$[2, 40, 10, 50]\,\mathrm{ms}$. -/
def table1LifParams (N : ℕ) (W : SynapseType → Matrix (Fin N) (Fin N) ℝ)
    (gSyn : SynapseType → Fin N → ℝ := fun _ _ ↦ 1) : LifParameters N where
  C := fun _ ↦ 1
  gL := fun _ ↦ 0.03
  vL := -75
  vTh := fun _ ↦ -50
  vRest := -65
  tRef := 5
  gSyn := gSyn
  vSyn := fun u _ ↦ match u with
    | .ampa => 0
    | .nmda => 0
    | .gabaA => -70
    | .gabaB => -100
  tauSyn := fun u _ ↦ match u with
    | .ampa => 2
    | .nmda => 40
    | .gabaA => 10
    | .gabaB => 50
  weights := W

/-- Definitional unfolding lemma for `table1LifParams`. -/
theorem table1LifParams_def (N : ℕ) (W : SynapseType → Matrix (Fin N) (Fin N) ℝ)
    (gSyn : SynapseType → Fin N → ℝ) :
    table1LifParams N W gSyn =
      { C := fun _ ↦ 1
        gL := fun _ ↦ 0.03
        vL := -75
        vTh := fun _ ↦ -50
        vRest := -65
        tRef := 5
        gSyn := gSyn
        vSyn := fun u _ ↦ match u with
          | .ampa => 0
          | .nmda => 0
          | .gabaA => -70
          | .gabaB => -100
        tauSyn := fun u _ ↦ match u with
          | .ampa => 2
          | .nmda => 40
          | .gabaA => 10
          | .gabaB => 50
        weights := W } :=
  by rfl

@[simp]
theorem table1LifParams_C (N : ℕ) (W : SynapseType → Matrix (Fin N) (Fin N) ℝ)
    (gSyn : SynapseType → Fin N → ℝ) (i : Fin N) :
    (table1LifParams N W gSyn).C i = 1 :=
  by rfl

@[simp]
theorem table1LifParams_gL (N : ℕ) (W : SynapseType → Matrix (Fin N) (Fin N) ℝ)
    (gSyn : SynapseType → Fin N → ℝ) (i : Fin N) :
    (table1LifParams N W gSyn).gL i = 0.03 :=
  by rfl

@[simp]
theorem table1LifParams_vL (N : ℕ) (W : SynapseType → Matrix (Fin N) (Fin N) ℝ)
    (gSyn : SynapseType → Fin N → ℝ) :
    (table1LifParams N W gSyn).vL = -75 :=
  by rfl

@[simp]
theorem table1LifParams_vTh (N : ℕ) (W : SynapseType → Matrix (Fin N) (Fin N) ℝ)
    (gSyn : SynapseType → Fin N → ℝ) (i : Fin N) :
    (table1LifParams N W gSyn).vTh i = -50 :=
  by rfl

@[simp]
theorem table1LifParams_vRest (N : ℕ) (W : SynapseType → Matrix (Fin N) (Fin N) ℝ)
    (gSyn : SynapseType → Fin N → ℝ) :
    (table1LifParams N W gSyn).vRest = -65 :=
  by rfl

@[simp]
theorem table1LifParams_tRef (N : ℕ) (W : SynapseType → Matrix (Fin N) (Fin N) ℝ)
    (gSyn : SynapseType → Fin N → ℝ) :
    (table1LifParams N W gSyn).tRef = 5 :=
  by rfl

@[simp]
theorem table1LifParams_gSyn (N : ℕ) (W : SynapseType → Matrix (Fin N) (Fin N) ℝ)
    (gSyn : SynapseType → Fin N → ℝ) (u : SynapseType) (i : Fin N) :
    (table1LifParams N W gSyn).gSyn u i = gSyn u i :=
  by rfl

@[simp]
theorem table1LifParams_vSyn_ampa (N : ℕ) (W : SynapseType → Matrix (Fin N) (Fin N) ℝ)
    (gSyn : SynapseType → Fin N → ℝ) (i : Fin N) :
    (table1LifParams N W gSyn).vSyn .ampa i = 0 :=
  by rfl

@[simp]
theorem table1LifParams_vSyn_nmda (N : ℕ) (W : SynapseType → Matrix (Fin N) (Fin N) ℝ)
    (gSyn : SynapseType → Fin N → ℝ) (i : Fin N) :
    (table1LifParams N W gSyn).vSyn .nmda i = 0 :=
  by rfl

@[simp]
theorem table1LifParams_vSyn_gabaA (N : ℕ) (W : SynapseType → Matrix (Fin N) (Fin N) ℝ)
    (gSyn : SynapseType → Fin N → ℝ) (i : Fin N) :
    (table1LifParams N W gSyn).vSyn .gabaA i = -70 :=
  by rfl

@[simp]
theorem table1LifParams_vSyn_gabaB (N : ℕ) (W : SynapseType → Matrix (Fin N) (Fin N) ℝ)
    (gSyn : SynapseType → Fin N → ℝ) (i : Fin N) :
    (table1LifParams N W gSyn).vSyn .gabaB i = -100 :=
  by rfl

@[simp]
theorem table1LifParams_tauSyn_ampa (N : ℕ) (W : SynapseType → Matrix (Fin N) (Fin N) ℝ)
    (gSyn : SynapseType → Fin N → ℝ) (i : Fin N) :
    (table1LifParams N W gSyn).tauSyn .ampa i = 2 :=
  by rfl

@[simp]
theorem table1LifParams_tauSyn_nmda (N : ℕ) (W : SynapseType → Matrix (Fin N) (Fin N) ℝ)
    (gSyn : SynapseType → Fin N → ℝ) (i : Fin N) :
    (table1LifParams N W gSyn).tauSyn .nmda i = 40 :=
  by rfl

@[simp]
theorem table1LifParams_tauSyn_gabaA (N : ℕ) (W : SynapseType → Matrix (Fin N) (Fin N) ℝ)
    (gSyn : SynapseType → Fin N → ℝ) (i : Fin N) :
    (table1LifParams N W gSyn).tauSyn .gabaA i = 10 :=
  by rfl

@[simp]
theorem table1LifParams_tauSyn_gabaB (N : ℕ) (W : SynapseType → Matrix (Fin N) (Fin N) ℝ)
    (gSyn : SynapseType → Fin N → ℝ) (i : Fin N) :
    (table1LifParams N W gSyn).tauSyn .gabaB i = 50 :=
  by rfl

/-- Any LIF network with the benchmark parameter values and entrywise nonnegative synaptic weight
matrices is physiological. -/
theorem isPhysiologicalLif_table1 (N : ℕ) (W : SynapseType → Matrix (Fin N) (Fin N) ℝ)
    (hW : ∀ u i j, 0 ≤ W u i j) :
    IsPhysiologicalLif (table1LifParams N W) where
  C_pos _ := by norm_num
  gL_pos _ := by norm_num
  tRef_nonneg := by norm_num
  gSyn_nonneg _ _ := by dsimp [table1LifParams]; norm_num
  tauSyn_pos u _ := by cases u <;> norm_num
  weights_nonneg := hW
  vRest_lt_vTh _ := by norm_num

/-- Concrete 5-neuron network connectivity with $4$ excitatory neurons ($0, 1, 2, 3$) projecting
via AMPA and NMDA channels and $1$ inhibitory neuron ($4$) projecting via $\mathrm{GABA}_A$ and
$\mathrm{GABA}_B$ channels, giving $D = 5$ presynaptic neighbors per neuron in the $4:1$
excitatory-to-inhibitory ratio. -/
noncomputable def benchmarkFiveNeuronWeights : SynapseType → Matrix (Fin 5) (Fin 5) ℝ
  | .ampa => Matrix.of fun _ j ↦ if j.1 < 4 then (1 : ℝ) / 2 else 0
  | .nmda => Matrix.of fun _ j ↦ if j.1 < 4 then (1 : ℝ) / 4 else 0
  | .gabaA => Matrix.of fun _ j ↦ if j.1 = 4 then (1 : ℝ) / 2 else 0
  | .gabaB => Matrix.of fun _ j ↦ if j.1 = 4 then (1 : ℝ) / 4 else 0

/-- Definitional unfolding lemma for `benchmarkFiveNeuronWeights`. -/
theorem benchmarkFiveNeuronWeights_def :
    benchmarkFiveNeuronWeights = fun u ↦ match u with
      | .ampa => Matrix.of fun _ j ↦ if j.1 < 4 then (1 : ℝ) / 2 else 0
      | .nmda => Matrix.of fun _ j ↦ if j.1 < 4 then (1 : ℝ) / 4 else 0
      | .gabaA => Matrix.of fun _ j ↦ if j.1 = 4 then (1 : ℝ) / 2 else 0
      | .gabaB => Matrix.of fun _ j ↦ if j.1 = 4 then (1 : ℝ) / 4 else 0 :=
  by rfl

/-- All synaptic coupling weights in `benchmarkFiveNeuronWeights` are nonnegative. -/
theorem benchmarkFiveNeuronWeights_nonneg :
    ∀ u i j, 0 ≤ benchmarkFiveNeuronWeights u i j := by
  intro u i j
  cases u <;> simp only [benchmarkFiveNeuronWeights, Matrix.of_apply] <;> split_ifs <;> norm_num

/-- Every neuron in the 5-neuron benchmark network receives nonzero synaptic input from all
$D = 5$ presynaptic neighbors ($4$ excitatory and $1$ inhibitory). -/
theorem benchmarkFiveNeuronWeights_neighbor_count (i : Fin 5) :
    (Finset.univ.filter fun j : Fin 5 ↦
      benchmarkFiveNeuronWeights .ampa i j ≠ 0 ∨
        benchmarkFiveNeuronWeights .gabaA i j ≠ 0).card = 5 := by
  have huniv :
      (Finset.univ.filter fun j : Fin 5 ↦
        benchmarkFiveNeuronWeights .ampa i j ≠ 0 ∨
          benchmarkFiveNeuronWeights .gabaA i j ≠ 0) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    fin_cases j <;> simp [benchmarkFiveNeuronWeights]
  rw [huniv, Finset.card_univ, Fintype.card_fin]

/-- One $1\,\mathrm{ms}$ Euler step from the unstimulated reset state in the 5-neuron benchmark
network relaxes membrane potentials from $-65\,\mathrm{mV}$ to $-65.3\,\mathrm{mV}$ without
triggering spikes. -/
theorem benchmarkFiveNeuron_resting_step :
    let p := table1LifParams 5 benchmarkFiveNeuronWeights
    let s₀ : LifEulerState 5 :=
      ⟨fun _ ↦ -65, fun _ _ ↦ 0, fun _ ↦ 0, fun _ ↦ false⟩
    let s₁ := lifEulerStep 1 p (fun _ ↦ 0) s₀
    populationSpikeRate s₀ = 0 ∧ (∀ i, s₁.v i = -65.3) ∧ (∀ i, s₁.spiked i = false) := by
  intro p s₀ s₁
  have hderiv : ∀ i, lifSubthresholdDeriv p (fun _ ↦ 0) s₀.v s₀.gate i = -0.3 := by
    intro i
    simp only [p, s₀, lifSubthresholdDeriv, lifSynapticCurrent_zero_gate, Finset.sum_const_zero,
      table1LifParams_gL, table1LifParams_vL, table1LifParams_C]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp [s₀, populationSpikeRate]
  · intro i
    simp [s₁, p, s₀, hderiv i]
    norm_num
  · intro i
    simp [s₁, p, s₀, hderiv i]
    norm_num

/-- The concrete 5-neuron benchmark network satisfies `IsPhysiologicalLif`. -/
instance instIsPhysiologicalLifBenchmarkFive :
    IsPhysiologicalLif (table1LifParams 5 benchmarkFiveNeuronWeights) :=
  isPhysiologicalLif_table1 5 benchmarkFiveNeuronWeights benchmarkFiveNeuronWeights_nonneg

attribute [nolint defsWithUnderscore]
  instDecidableEqSynapseType instReprSynapseType instReprSynapseType.repr
  instFintypeSynapseType
  LifParameters.C LifParameters.gL LifParameters.vL LifParameters.vTh LifParameters.vRest
  LifParameters.tRef LifParameters.gSyn LifParameters.vSyn LifParameters.tauSyn
  LifParameters.weights lifSynapticCurrent lifSubthresholdDeriv lifSynapticGate
  LifEulerState.v LifEulerState.gate LifEulerState.refractory LifEulerState.spiked
  lifEulerStep populationSpikeRate
  HemodynamicParameters.ε HemodynamicParameters.κ HemodynamicParameters.γ
  HemodynamicParameters.α HemodynamicParameters.ρ HemodynamicParameters.V₀
  HemodynamicParameters.τ HemodynamicParameters.k₁ HemodynamicParameters.k₂
  HemodynamicParameters.k₃
  HemodynamicState.s HemodynamicState.f HemodynamicState.v HemodynamicState.q
  restingState balloonWindkesselField boldReadout periodicSampleTimes boldDownsample
  boldRelativeError HemodynamicState.toLp HemodynamicState.ofLp
  table1HemodynamicParams table1LifParams benchmarkFiveNeuronWeights

end Papers.arxiv_2206_02986
