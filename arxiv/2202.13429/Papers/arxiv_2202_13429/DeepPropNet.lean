module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lizuo Liu, Wei Cai, "DeepPropNet -- A
   Recursive Deep Propagator Neural Network for Learning Evolution PDE Operators",
   arXiv:2202.13429, https://arxiv.org/abs/2202.13429v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13429.CausalityDeepONet
public import Papers.arxiv_2202_13429.WavePropagator

import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Recursive DeepPropNet Architecture, Algorithms, and Multi-Block Stability

This module formalizes Section 3 of Liu and Cai (*DeepPropNet -- A Recursive
Deep Propagator Neural Network for Learning Evolution PDE Operators*, `arXiv:2202.13429`),
connecting the single-block additive DeepPropNet operator to recursive multi-block time rollout,
abstract metric-space error accumulation bounds, and the exact wave propagator from
`Papers.arxiv_2202_13429.WavePropagator`.

## Main declarations

1. **Vanilla DeepONet for initial conditions**:
   - `VanillaDeepONet`, `VanillaDeepONet.reluNet`, `VanillaDeepONet.branchNetGrid`,
     `VanillaDeepONet.branchNet`, `VanillaDeepONet.trunkNet`;
   - `VanillaDeepONet.continuous_trunkNet`, `VanillaDeepONet.branchNet_congr_nodes`,
     `VanillaDeepONet.branchNet_nonneg_of_relu`, `VanillaDeepONet.branchNet_nonneg_relu`.
2. **Single-block `DeepPropNet` and Algorithm 3**:
   - `DeepPropNet`, `DeepPropNet.reluNet`, `DeepPropNet.initPart`, `DeepPropNet.gridEval`,
     `DeepPropNet.eval`, `DeepPropNet.einsumEval`;
   - `DeepPropNet.einsumEval_eq_eval`, `DeepPropNet.eval_eq_initPart_add_forcePart`,
     `DeepPropNet.eval_eq_of_eq_prefix`, `DeepPropNet.eval_periodic_x`,
     `DeepPropNet.contDiff_eval_x`, `DeepPropNet.continuousOn_eval_t_Ioc`,
     `DeepPropNet.continuousOn_eval_t_Ioc_relu`.
3. **Generic state rollout and multi-block error accumulation**:
   - `rolloutState`, `rolloutState_dist_le`, `rolloutState_dist_le_uniform`,
     `rolloutState_dist_le_of_approx_lipschitz`, `rolloutState_dist_le_mul_of_le_one`,
     `rolloutState_eq_of_zero_error`;
   - Specializations to `EuclideanSpace ℝ (Fin S)` (`rolloutState_euclid_norm_le`,
     `rolloutState_euclid_norm_le_mul_of_le_one`) and `Fin S → ℝ` (`rolloutState_grid_dist_le`,
     `rolloutState_grid_coord_le`).
4. **Recursive `DeepPropNet` rollout and PDE grid error bridge**:
   - `pairInitData`, `scalarInitData`, `DeepPropNet.blockInitData`, `DeepPropNet.blockEval`,
     `DeepPropNet.pairStep`, `DeepPropNet.recursiveRollout`, `DeepPropNet.recursiveBlockEval`,
     `DeepPropNet.scalarStep`, `DeepPropNet.scalarRecursiveRollout`,
     `DeepPropNet.scalarRecursiveBlockEval`;
   - `DeepPropNet.dist_scalarGridStep_le`, `waveBlockStep`, `abs_stepWavePropagator_sub_le`,
     `wave_recursive_vs_deepPropNet_grid_error_bound`,
     `wave_recursive_vs_deepPropNet_scalar_grid_error_bound`;
   - Nontrivial ReLU witnesses `exists_deepPropNet_nontrivial` and
     `exists_wave_recursive_vs_deepPropNet_grid_error_witness`.

## Source correspondence

From `DeepPropNet6.tex`, Section 3:

- `\eqref{branch_c}` and `\eqref{trunk_c}`: `VanillaDeepONet`, `VanillaDeepONet.branchNet`,
  `VanillaDeepONet.trunkNet`.
- `\eqref{DP_CPOD}` and `\ref{alg:DeepPropaNet}`: `DeepPropNet`, `DeepPropNet.eval`,
  `DeepPropNet.einsumEval`, `DeepPropNet.einsumEval_eq_eval`,
  `DeepPropNet.eval_eq_initPart_add_forcePart`.
- `\eqref{DP_1}`, `\eqref{DP_2}`, and `\ref{alg:DP}`: `rolloutState`, `pairInitData`,
  `scalarInitData`, `DeepPropNet.blockInitData`, `DeepPropNet.recursiveRollout`,
  `DeepPropNet.scalarRecursiveRollout`, `rolloutState_dist_le`,
  `wave_recursive_vs_deepPropNet_grid_error_bound`.

## Formalization Notes

None for the Section 3 architecture and recursive rollout definitions formalized in this module.
(Display indices in `\eqref{branch_c}` reuse `N` for both the initial-data channel count and the
sensor count; `VanillaDeepONet P K S` distinguishes basis dimension `P`, channel count `K`, and
sensor count `S`. In multi-block error propagation `rolloutState_dist_le`, when `L` is a Lipschitz
constant of the exact block map `Φ`, the single-block approximation hypothesis applies along the
predicted trajectory `rolloutState Ψ x₀ k`, while evaluating the single-block bound along the exact
trajectory `rolloutState Φ x₀ k` corresponds to Lipschitz stability of the learned step `Ψ`, proved
in `rolloutState_dist_le_of_approx_lipschitz`.)
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_13429

open scoped Topology

/-! ### Part 1: Vanilla DeepONet for Initial Conditions -/

section VanillaDeepONetSection

/-- Vanilla DeepONet architecture mapping `K` initial-condition profile functions sampled at `S`
spatial sensor nodes `nodes` and evaluation time `t` to a `P`-dimensional mode vector. -/
@[ext]
structure VanillaDeepONet (P K S : ℕ) where
  /-- Spatial sensor nodes `s_j` for `j : Fin S`. -/
  nodes : Fin S → ℝ
  /-- Branch weights `\xi_{i,j}^n` for output mode `i`, channel `n`, and sensor `j`. -/
  xi : Fin P → Fin K → Fin S → ℝ
  /-- Branch bias parameters `b_i` for `i : Fin P`. -/
  bias : Fin P → ℝ
  /-- Trunk frequency weights `\omega_i` for `i : Fin P`. -/
  omega : Fin P → ℝ
  /-- Trunk bias weights `\zeta_i` for `i : Fin P`. -/
  zeta : Fin P → ℝ
  /-- Branch activation function `\sigma_b`. -/
  sigmaB : ℝ → ℝ
  /-- Trunk activation function `\sigma_{trk}`. -/
  sigmaTrk : ℝ → ℝ

namespace VanillaDeepONet

/-- Constructor for a ReLU-activated `VanillaDeepONet` (`sigmaB = NeuralNetwork.relu` and
`sigmaTrk = NeuralNetwork.relu`). -/
def reluNet {P K S : ℕ} (nodes : Fin S → ℝ) (xi : Fin P → Fin K → Fin S → ℝ)
    (bias omega zeta : Fin P → ℝ) : VanillaDeepONet P K S where
  nodes := nodes
  xi := xi
  bias := bias
  omega := omega
  zeta := zeta
  sigmaB := NeuralNetwork.relu
  sigmaTrk := NeuralNetwork.relu

@[simp, grind =] lemma reluNet_nodes {P K S : ℕ} (nodes : Fin S → ℝ)
    (xi : Fin P → Fin K → Fin S → ℝ) (bias omega zeta : Fin P → ℝ) :
    (reluNet nodes xi bias omega zeta).nodes = nodes := rfl
@[simp, grind =] lemma reluNet_xi {P K S : ℕ} (nodes : Fin S → ℝ)
    (xi : Fin P → Fin K → Fin S → ℝ) (bias omega zeta : Fin P → ℝ) :
    (reluNet nodes xi bias omega zeta).xi = xi := rfl
@[simp, grind =] lemma reluNet_bias {P K S : ℕ} (nodes : Fin S → ℝ)
    (xi : Fin P → Fin K → Fin S → ℝ) (bias omega zeta : Fin P → ℝ) :
    (reluNet nodes xi bias omega zeta).bias = bias := rfl
@[simp, grind =] lemma reluNet_omega {P K S : ℕ} (nodes : Fin S → ℝ)
    (xi : Fin P → Fin K → Fin S → ℝ) (bias omega zeta : Fin P → ℝ) :
    (reluNet nodes xi bias omega zeta).omega = omega := rfl
@[simp, grind =] lemma reluNet_zeta {P K S : ℕ} (nodes : Fin S → ℝ)
    (xi : Fin P → Fin K → Fin S → ℝ) (bias omega zeta : Fin P → ℝ) :
    (reluNet nodes xi bias omega zeta).zeta = zeta := rfl
@[simp, grind =] lemma reluNet_sigmaB {P K S : ℕ} (nodes : Fin S → ℝ)
    (xi : Fin P → Fin K → Fin S → ℝ) (bias omega zeta : Fin P → ℝ) :
    (reluNet nodes xi bias omega zeta).sigmaB = NeuralNetwork.relu := rfl
@[simp, grind =] lemma reluNet_sigmaTrk {P K S : ℕ} (nodes : Fin S → ℝ)
    (xi : Fin P → Fin K → Fin S → ℝ) (bias omega zeta : Fin P → ℝ) :
    (reluNet nodes xi bias omega zeta).sigmaTrk = NeuralNetwork.relu := rfl

/-- Vanilla DeepONet branch network evaluated directly on sampled grid matrix
`uGrid : Fin K → Fin S → ℝ`. -/
def branchNetGrid {P K S : ℕ} (net : VanillaDeepONet P K S)
    (uGrid : Fin K → Fin S → ℝ) : Fin P → ℝ :=
  fun i ↦ net.sigmaB ((∑ n : Fin K, ∑ j : Fin S, net.xi i n j * uGrid n j) + net.bias i)

@[simp, grind =] lemma branchNetGrid_apply {P K S : ℕ} (net : VanillaDeepONet P K S)
    (uGrid : Fin K → Fin S → ℝ) (i : Fin P) :
    net.branchNetGrid uGrid i =
      net.sigmaB ((∑ n : Fin K, ∑ j : Fin S, net.xi i n j * uGrid n j) + net.bias i) := rfl

/-- Vanilla DeepONet branch network output on `K` initial-condition functions `uData` sampled at
`net.nodes`. -/
def branchNet {P K S : ℕ} (net : VanillaDeepONet P K S)
    (uData : Fin K → ℝ → ℝ) : Fin P → ℝ :=
  fun i ↦
    net.sigmaB ((∑ n : Fin K, ∑ j : Fin S, net.xi i n j * uData n (net.nodes j)) + net.bias i)

lemma branchNet_def {P K S : ℕ} (net : VanillaDeepONet P K S) (uData : Fin K → ℝ → ℝ) :
    net.branchNet uData = fun i ↦ net.sigmaB
      ((∑ n : Fin K, ∑ j : Fin S, net.xi i n j * uData n (net.nodes j)) + net.bias i) := rfl

@[simp, grind =] lemma branchNet_apply {P K S : ℕ} (net : VanillaDeepONet P K S)
    (uData : Fin K → ℝ → ℝ) (i : Fin P) :
    net.branchNet uData i = net.sigmaB
      ((∑ n : Fin K, ∑ j : Fin S, net.xi i n j * uData n (net.nodes j)) + net.bias i) := rfl

/-- Vanilla DeepONet trunk network output at evaluation time `t`. -/
def trunkNet {P K S : ℕ} (net : VanillaDeepONet P K S) (t : ℝ) : Fin P → ℝ :=
  fun i ↦ net.sigmaTrk (net.omega i * t + net.zeta i)

lemma trunkNet_def {P K S : ℕ} (net : VanillaDeepONet P K S) (t : ℝ) :
    net.trunkNet t = fun i ↦ net.sigmaTrk (net.omega i * t + net.zeta i) := rfl

@[simp, grind =] lemma trunkNet_apply {P K S : ℕ} (net : VanillaDeepONet P K S)
    (t : ℝ) (i : Fin P) :
    net.trunkNet t i = net.sigmaTrk (net.omega i * t + net.zeta i) := rfl

/-- Continuity of `net.trunkNet : ℝ → Fin P → ℝ` whenever `net.sigmaTrk` is continuous. -/
theorem continuous_trunkNet {P K S : ℕ} (net : VanillaDeepONet P K S)
    (hTrk : Continuous net.sigmaTrk) : Continuous net.trunkNet :=
  continuous_pi fun i ↦ hTrk.comp (by fun_prop)

/-- Continuity of each coordinate `t ↦ net.trunkNet t i` whenever `net.sigmaTrk` is continuous. -/
theorem continuous_trunkNet_apply {P K S : ℕ} (net : VanillaDeepONet P K S)
    (hTrk : Continuous net.sigmaTrk) (i : Fin P) :
    Continuous (fun t ↦ net.trunkNet t i) :=
  hTrk.comp (by fun_prop)

/-- Sensor congruence: `net.branchNet uData` depends on `uData` only through its values at the
spatial sensor nodes `net.nodes`. -/
theorem branchNet_congr_nodes {P K S : ℕ} (net : VanillaDeepONet P K S)
    {uData₁ uData₂ : Fin K → ℝ → ℝ}
    (hu : ∀ (n : Fin K) (j : Fin S), uData₁ n (net.nodes j) = uData₂ n (net.nodes j)) :
    net.branchNet uData₁ = net.branchNet uData₂ := by
  ext i
  rw [branchNet_apply, branchNet_apply]
  congr 2
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hu n j]

/-- Nonnegativity of `net.branchNet` when `net.sigmaB = NeuralNetwork.relu`. -/
theorem branchNet_nonneg_of_relu {P K S : ℕ} (net : VanillaDeepONet P K S)
    (hB : net.sigmaB = NeuralNetwork.relu) (uData : Fin K → ℝ → ℝ) (i : Fin P) :
    0 ≤ net.branchNet uData i := by
  rw [branchNet_apply, hB]
  exact NeuralNetwork.relu_nonneg _

/-- Nonnegativity of `(VanillaDeepONet.reluNet ...).branchNet`. -/
theorem branchNet_nonneg_relu {P K S : ℕ} (nodes : Fin S → ℝ)
    (xi : Fin P → Fin K → Fin S → ℝ) (bias omega zeta : Fin P → ℝ)
    (uData : Fin K → ℝ → ℝ) (i : Fin P) :
    0 ≤ (reluNet nodes xi bias omega zeta).branchNet uData i :=
  branchNet_nonneg_of_relu _ rfl uData i

end VanillaDeepONet

end VanillaDeepONetSection

/-! ### Part 2: DeepPropNet Single-Block Architecture and Algorithm 3 -/

section DeepPropNetSection

/-- Single-block DeepPropNet architecture combining a `VanillaDeepONet` branch/trunk pair for `K`
initial-condition channels (sampled at `S` spatial points) with a `CPODDeepONet` for `2 * N + 1`
forcing Fourier coefficient histories (sampled at `m` retarded time steps) over `2 * M + 1`
spatial Fourier modes. -/
@[ext]
structure DeepPropNet (N M m K S : ℕ) where
  /-- Vanilla DeepONet handling the initial-condition response. -/
  initNet : VanillaDeepONet (2 * M + 1) K S
  /-- Causality POD-DeepONet handling the inhomogeneous forcing response. -/
  forceNet : CPODDeepONet N M m

namespace DeepPropNet

/-- Constructor for a ReLU-activated `DeepPropNet` using `VanillaDeepONet.reluNet` and
`CPODDeepONet.reluNet`. -/
def reluNet {N M m K S : ℕ}
    (initNodes : Fin S → ℝ) (initXi : Fin (2 * M + 1) → Fin K → Fin S → ℝ)
    (initBias initOmega initZeta : Fin (2 * M + 1) → ℝ)
    (h : ℝ) (h_pos : 0 < h) (forceNodes : Fin m → ℝ)
    (xi0 : Fin (2 * M + 1) → Fin m → ℝ)
    (xiCos xiSin : Fin (2 * M + 1) → Fin N → Fin m → ℝ)
    (forceOmega forceZeta : Fin (2 * M + 1) → ℝ) : DeepPropNet N M m K S where
  initNet := VanillaDeepONet.reluNet initNodes initXi initBias initOmega initZeta
  forceNet := CPODDeepONet.reluNet h h_pos forceNodes xi0 xiCos xiSin forceOmega forceZeta

@[simp, grind =] lemma reluNet_initNet {N M m K S : ℕ}
    (initNodes : Fin S → ℝ) (initXi : Fin (2 * M + 1) → Fin K → Fin S → ℝ)
    (initBias initOmega initZeta : Fin (2 * M + 1) → ℝ)
    (h : ℝ) (h_pos : 0 < h) (forceNodes : Fin m → ℝ)
    (xi0 : Fin (2 * M + 1) → Fin m → ℝ) (xiCos xiSin : Fin (2 * M + 1) → Fin N → Fin m → ℝ)
    (forceOmega forceZeta : Fin (2 * M + 1) → ℝ) :
    (reluNet initNodes initXi initBias initOmega initZeta
      h h_pos forceNodes xi0 xiCos xiSin forceOmega forceZeta).initNet =
      VanillaDeepONet.reluNet initNodes initXi initBias initOmega initZeta := rfl

@[simp, grind =] lemma reluNet_forceNet {N M m K S : ℕ}
    (initNodes : Fin S → ℝ) (initXi : Fin (2 * M + 1) → Fin K → Fin S → ℝ)
    (initBias initOmega initZeta : Fin (2 * M + 1) → ℝ)
    (h : ℝ) (h_pos : 0 < h) (forceNodes : Fin m → ℝ)
    (xi0 : Fin (2 * M + 1) → Fin m → ℝ) (xiCos xiSin : Fin (2 * M + 1) → Fin N → Fin m → ℝ)
    (forceOmega forceZeta : Fin (2 * M + 1) → ℝ) :
    (reluNet initNodes initXi initBias initOmega initZeta
      h h_pos forceNodes xi0 xiCos xiSin forceOmega forceZeta).forceNet =
      CPODDeepONet.reluNet h h_pos forceNodes xi0 xiCos xiSin forceOmega forceZeta := rfl

/-- Initial-condition response component of a `DeepPropNet` evaluated directly from grid values
`uGrid : Fin K → Fin S → ℝ`. -/
def initGridPart {N M m K S : ℕ} (net : DeepPropNet N M m K S)
    (uGrid : Fin K → Fin S → ℝ) (x t : ℝ) : ℝ :=
  ∑ i : Fin (2 * M + 1),
    (net.initNet.branchNetGrid uGrid i * net.initNet.trunkNet t i) * fourierBasisVec M x i

/-- Initial-condition response component of a `DeepPropNet` evaluated at `(x, t)`. -/
def initPart {N M m K S : ℕ} (net : DeepPropNet N M m K S)
    (uData : Fin K → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∑ i : Fin (2 * M + 1),
    (net.initNet.branchNet uData i * net.initNet.trunkNet t i) * fourierBasisVec M x i

lemma initPart_def {N M m K S : ℕ} (net : DeepPropNet N M m K S)
    (uData : Fin K → ℝ → ℝ) (x t : ℝ) :
    net.initPart uData x t = ∑ i : Fin (2 * M + 1),
      (net.initNet.branchNet uData i * net.initNet.trunkNet t i) * fourierBasisVec M x i := rfl

/-- Pointwise single-block evaluation of a `DeepPropNet` from grid initial values `uGrid` and
forcing Fourier coefficients `(a₀, a, b)`. -/
def gridEval {N M m K S : ℕ} (net : DeepPropNet N M m K S)
    (uGrid : Fin K → Fin S → ℝ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∑ i : Fin (2 * M + 1),
    (net.initNet.branchNetGrid uGrid i * net.initNet.trunkNet t i +
      net.forceNet.branchNet a₀ a b t i * net.forceNet.trunkNet t i) * fourierBasisVec M x i

lemma gridEval_eq_initGridPart_add_forcePart {N M m K S : ℕ} (net : DeepPropNet N M m K S)
    (uGrid : Fin K → Fin S → ℝ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (x t : ℝ) :
    net.gridEval uGrid a₀ a b x t = net.initGridPart uGrid x t + net.forceNet.eval a₀ a b x t := by
  rw [gridEval, initGridPart, CPODDeepONet.eval_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Pointwise single-block evaluation of a `DeepPropNet` on initial data `uData` and forcing
Fourier coefficients `(a₀, a, b)` at space-time point `(x, t)`. -/
def eval {N M m K S : ℕ} (net : DeepPropNet N M m K S)
    (uData : Fin K → ℝ → ℝ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∑ i : Fin (2 * M + 1),
    (net.initNet.branchNet uData i * net.initNet.trunkNet t i +
      net.forceNet.branchNet a₀ a b t i * net.forceNet.trunkNet t i) * fourierBasisVec M x i

lemma eval_def {N M m K S : ℕ} (net : DeepPropNet N M m K S)
    (uData : Fin K → ℝ → ℝ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (x t : ℝ) :
    net.eval uData a₀ a b x t = ∑ i : Fin (2 * M + 1),
      (net.initNet.branchNet uData i * net.initNet.trunkNet t i +
        net.forceNet.branchNet a₀ a b t i * net.forceNet.trunkNet t i) *
        fourierBasisVec M x i := rfl

lemma eval_eq_gridEval {N M m K S : ℕ} (net : DeepPropNet N M m K S)
    (uData : Fin K → ℝ → ℝ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (x t : ℝ) :
    net.eval uData a₀ a b x t =
      net.gridEval (fun n j ↦ uData n (net.initNet.nodes j)) a₀ a b x t := rfl

/-- Batched `DeepPropNet` evaluation via `Einsum('bxn,btn->bxt', y_x, y_t + y_i)` over batch
index `batch : Fin B`, spatial grid index `ix : Fin Nx`, and time index `it : Fin Nt`. -/
def einsumEval {N M m K S B Nx Nt : ℕ} (net : DeepPropNet N M m K S)
    (uData : Fin B → Fin K → ℝ → ℝ)
    (a₀ : Fin B → ℝ → ℝ) (a b : Fin B → Fin N → ℝ → ℝ)
    (xGrid : Fin B → Fin Nx → ℝ) (tGrid : Fin B → Fin Nt → ℝ)
    (batch : Fin B) (ix : Fin Nx) (it : Fin Nt) : ℝ :=
  let yX : Fin B → Fin Nx → Fin (2 * M + 1) → ℝ :=
    fun batch' ix' ↦ fourierBasisVec M (xGrid batch' ix')
  let yT : Fin B → Fin Nt → Fin (2 * M + 1) → ℝ :=
    fun batch' it' i ↦
      net.forceNet.branchNet (a₀ batch') (a batch') (b batch') (tGrid batch' it') i *
        net.forceNet.trunkNet (tGrid batch' it') i
  let yI : Fin B → Fin Nt → Fin (2 * M + 1) → ℝ :=
    fun batch' it' i ↦
      net.initNet.branchNet (uData batch') i * net.initNet.trunkNet (tGrid batch' it') i
  CPODDeepONet.einsumBxnBtn yX (fun b' it' i ↦ yT b' it' i + yI b' it' i) batch ix it

/-- Equivalence between batched Einstein-summation evaluation and pointwise `DeepPropNet`
evaluation. -/
theorem einsumEval_eq_eval {N M m K S B Nx Nt : ℕ} (net : DeepPropNet N M m K S)
    (uData : Fin B → Fin K → ℝ → ℝ)
    (a₀ : Fin B → ℝ → ℝ) (a b : Fin B → Fin N → ℝ → ℝ)
    (xGrid : Fin B → Fin Nx → ℝ) (tGrid : Fin B → Fin Nt → ℝ)
    (batch : Fin B) (ix : Fin Nx) (it : Fin Nt) :
    net.einsumEval uData a₀ a b xGrid tGrid batch ix it =
      net.eval (uData batch) (a₀ batch) (a batch) (b batch)
        (xGrid batch ix) (tGrid batch it) := by
  rw [einsumEval, CPODDeepONet.einsumBxnBtn_def, eval_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Additive superposition theorem: `DeepPropNet.eval` splits into the sum of the initial-data
Vanilla DeepONet response `net.initPart` and the forcing CPOD-DeepONet response
`net.forceNet.eval`. -/
theorem eval_eq_initPart_add_forcePart {N M m K S : ℕ} (net : DeepPropNet N M m K S)
    (uData : Fin K → ℝ → ℝ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (x t : ℝ) :
    net.eval uData a₀ a b x t =
      net.initPart uData x t + net.forceNet.eval a₀ a b x t := by
  rw [eval_def, initPart_def, CPODDeepONet.eval_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Initial-sensor congruence for `DeepPropNet.eval`: changing `uData` off `net.initNet.nodes`
does not change `net.eval`. -/
theorem eval_congr_initNodes {N M m K S : ℕ} (net : DeepPropNet N M m K S)
    {uData₁ uData₂ : Fin K → ℝ → ℝ} (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (x t : ℝ)
    (hu : ∀ (n : Fin K) (j : Fin S),
      uData₁ n (net.initNet.nodes j) = uData₂ n (net.initNet.nodes j)) :
    net.eval uData₁ a₀ a b x t = net.eval uData₂ a₀ a b x t := by
  rw [eval_def, eval_def, net.initNet.branchNet_congr_nodes hu]

/-- **Forcing causality theorem for `DeepPropNet`**: if two forcing histories `(a₀₁, a₁, b₁)` and
`(a₀₂, a₂, b₂)` agree at all active prefix nodes `j.1 < min (causalStepCount net.forceNet.h t) m`,
then their `DeepPropNet` evaluations at `(x, t)` are equal. -/
theorem eval_eq_of_eq_prefix {N M m K S : ℕ} (net : DeepPropNet N M m K S)
    (uData : Fin K → ℝ → ℝ) {a₀₁ a₀₂ : ℝ → ℝ} {a₁ a₂ b₁ b₂ : Fin N → ℝ → ℝ}
    (x t : ℝ)
    (ha₀ : ∀ j : Fin m, j.1 < min (causalStepCount net.forceNet.h t) m →
      a₀₁ (net.forceNet.nodes j) = a₀₂ (net.forceNet.nodes j))
    (hab : ∀ (n : Fin N) (j : Fin m), j.1 < min (causalStepCount net.forceNet.h t) m →
      a₁ n (net.forceNet.nodes j) = a₂ n (net.forceNet.nodes j) ∧
      b₁ n (net.forceNet.nodes j) = b₂ n (net.forceNet.nodes j)) :
    net.eval uData a₀₁ a₁ b₁ x t = net.eval uData a₀₂ a₂ b₂ x t := by
  rw [eval_eq_initPart_add_forcePart, eval_eq_initPart_add_forcePart,
    net.forceNet.eval_eq_of_eq_prefix x t ha₀ hab]

/-- Spatial 1-periodicity of `DeepPropNet.eval` in `x`. -/
theorem eval_periodic_x {N M m K S : ℕ} (net : DeepPropNet N M m K S)
    (uData : Fin K → ℝ → ℝ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (x t : ℝ) :
    net.eval uData a₀ a b (x + 1) t = net.eval uData a₀ a b x t := by
  rw [eval_def, eval_def, fourierBasisVec_periodic]

/-- Spatial smoothness (`ContDiff ℝ ⊤`) of `x ↦ net.eval uData a₀ a b x t` for every fixed time
`t`. -/
theorem contDiff_eval_x {N M m K S : ℕ} (net : DeepPropNet N M m K S)
    (uData : Fin K → ℝ → ℝ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (t : ℝ) :
    ContDiff ℝ ⊤ (fun x ↦ net.eval uData a₀ a b x t) := by
  simp_rw [eval_def]
  refine ContDiff.sum fun i _ ↦ ?_
  exact contDiff_const.mul (contDiff_pi.mp (contDiff_fourierBasisVec M) i)

/-- Continuity of `t ↦ net.initPart uData x t` whenever `net.initNet.sigmaTrk` is continuous. -/
theorem continuous_initPart_t {N M m K S : ℕ} (net : DeepPropNet N M m K S)
    (uData : Fin K → ℝ → ℝ) (x : ℝ) (hInitTrk : Continuous net.initNet.sigmaTrk) :
    Continuous (fun t ↦ net.initPart uData x t) := by
  simp_rw [initPart_def]
  refine continuous_finsetSum Finset.univ fun i _ ↦ Continuous.mul ?_ continuous_const
  exact continuous_const.mul (net.initNet.continuous_trunkNet_apply hInitTrk i)

/-- Piecewise-step continuity in `t` of `DeepPropNet.eval` on
`(r * net.forceNet.h, (r + 1) * net.forceNet.h]` whenever both trunk activations are continuous. -/
theorem continuousOn_eval_t_Ioc {N M m K S : ℕ} (net : DeepPropNet N M m K S)
    (uData : Fin K → ℝ → ℝ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (x : ℝ) (r : ℕ)
    (hInitTrk : Continuous net.initNet.sigmaTrk)
    (hForceTrk : Continuous net.forceNet.sigmaTrk) :
    ContinuousOn (fun t ↦ net.eval uData a₀ a b x t)
      (Set.Ioc ((r : ℝ) * net.forceNet.h) (((r : ℝ) + 1) * net.forceNet.h)) := by
  have hfun : (fun t ↦ net.eval uData a₀ a b x t) =
      fun t ↦ net.initPart uData x t + net.forceNet.eval a₀ a b x t :=
    funext fun t ↦ net.eval_eq_initPart_add_forcePart uData a₀ a b x t
  rw [hfun]
  exact (net.continuous_initPart_t uData x hInitTrk).continuousOn.add
    (net.forceNet.continuousOn_eval_t_Ioc a₀ a b x r hForceTrk)

/-- Piecewise-step continuity in `t` of `DeepPropNet.eval` on
`(r * net.forceNet.h, (r + 1) * net.forceNet.h]` for ReLU trunk activations. -/
theorem continuousOn_eval_t_Ioc_relu {N M m K S : ℕ} (net : DeepPropNet N M m K S)
    (uData : Fin K → ℝ → ℝ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (x : ℝ) (r : ℕ)
    (hInitTrk : net.initNet.sigmaTrk = NeuralNetwork.relu)
    (hForceTrk : net.forceNet.sigmaTrk = NeuralNetwork.relu) :
    ContinuousOn (fun t ↦ net.eval uData a₀ a b x t)
      (Set.Ioc ((r : ℝ) * net.forceNet.h) (((r : ℝ) + 1) * net.forceNet.h)) :=
  net.continuousOn_eval_t_Ioc uData a₀ a b x r
    (hInitTrk ▸ NeuralNetwork.continuous_relu)
    (hForceTrk ▸ NeuralNetwork.continuous_relu)

/-- Piecewise-step continuity in `t` of `(DeepPropNet.reluNet ...).eval` on
`(r * h, (r + 1) * h]`. -/
theorem continuousOn_eval_t_Ioc_reluNet {N M m K S : ℕ}
    (initNodes : Fin S → ℝ) (initXi : Fin (2 * M + 1) → Fin K → Fin S → ℝ)
    (initBias initOmega initZeta : Fin (2 * M + 1) → ℝ)
    (h : ℝ) (h_pos : 0 < h) (forceNodes : Fin m → ℝ)
    (xi0 : Fin (2 * M + 1) → Fin m → ℝ)
    (xiCos xiSin : Fin (2 * M + 1) → Fin N → Fin m → ℝ)
    (forceOmega forceZeta : Fin (2 * M + 1) → ℝ)
    (uData : Fin K → ℝ → ℝ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (x : ℝ) (r : ℕ) :
    ContinuousOn (fun t ↦ (reluNet initNodes initXi initBias initOmega initZeta
        h h_pos forceNodes xi0 xiCos xiSin forceOmega forceZeta).eval uData a₀ a b x t)
      (Set.Ioc ((r : ℝ) * h) (((r : ℝ) + 1) * h)) :=
  (reluNet initNodes initXi initBias initOmega initZeta
      h h_pos forceNodes xi0 xiCos xiSin forceOmega forceZeta).continuousOn_eval_t_Ioc_relu
    uData a₀ a b x r rfl rfl

/-- Continuity of `t ↦ net.eval uData a₀ a b x t` on the nonpositive half-line `(-∞, 0]` when
both trunk activations are continuous. -/
theorem continuousOn_eval_t_Iic_zero {N M m K S : ℕ} (net : DeepPropNet N M m K S)
    (uData : Fin K → ℝ → ℝ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (x : ℝ)
    (hInitTrk : Continuous net.initNet.sigmaTrk)
    (hForceTrk : Continuous net.forceNet.sigmaTrk) :
    ContinuousOn (fun t ↦ net.eval uData a₀ a b x t) (Set.Iic (0 : ℝ)) := by
  have hfun : (fun t ↦ net.eval uData a₀ a b x t) =
      fun t ↦ net.initPart uData x t + net.forceNet.eval a₀ a b x t :=
    funext fun t ↦ net.eval_eq_initPart_add_forcePart uData a₀ a b x t
  rw [hfun]
  refine (net.continuous_initPart_t uData x hInitTrk).continuousOn.add ?_
  let g : ℝ → ℝ := fun t ↦
    ∑ i : Fin (2 * M + 1),
      (net.forceNet.sigmaB 0 * net.forceNet.trunkNet t i) * fourierBasisVec M x i
  have hg_cont : Continuous g := by
    refine continuous_finsetSum Finset.univ fun i _ ↦ Continuous.mul ?_ continuous_const
    exact continuous_const.mul (hForceTrk.comp (by fun_prop))
  refine hg_cont.continuousOn.congr fun t ht ↦ ?_
  rw [CPODDeepONet.eval_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  rw [CPODDeepONet.branchNet_def]
  simp [causalInputSum_nonpos net.forceNet.h_pos ht]

end DeepPropNet

end DeepPropNetSection

/-! ### Part 3: Generic Rollout State Iteration and Multi-Block Error Accumulation -/

section RolloutStability

/-- Generic discrete-time state-transition rollout iterating `step k` from initial state `x₀`. -/
def rolloutState {α : Type*} (step : ℕ → α → α) (x₀ : α) : ℕ → α
  | 0 => x₀
  | k + 1 => step k (rolloutState step x₀ k)

lemma rolloutState_def {α : Type*} (step : ℕ → α → α) (x₀ : α) :
    rolloutState step x₀ 0 = x₀ ∧
      ∀ k : ℕ, rolloutState step x₀ (k + 1) = step k (rolloutState step x₀ k) := ⟨rfl, fun _ ↦ rfl⟩
@[simp, grind =] lemma rolloutState_zero {α : Type*} (step : ℕ → α → α) (x₀ : α) :
    rolloutState step x₀ 0 = x₀ := rfl
@[simp, grind =] lemma rolloutState_succ {α : Type*} (step : ℕ → α → α) (x₀ : α) (k : ℕ) :
    rolloutState step x₀ (k + 1) = step k (rolloutState step x₀ k) := rfl

/-- Bridge expressing `recursiveWaveState` as an instance of `rolloutState`. -/
theorem recursiveWaveState_eq_rolloutState (c : ℝ) (u₀ v₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (dt : ℝ) :
    recursiveWaveState c u₀ v₀ f dt =
      rolloutState
        (fun k prev ↦
          (fun y ↦ stepWavePropagator c f ((k : ℝ) * dt) prev.1 prev.2 y dt,
            fun y ↦
              deriv (fun s ↦ stepWavePropagator c f ((k : ℝ) * dt) prev.1 prev.2 y s) dt))
        (u₀, v₀) := by
  ext1 k; induction k with
  | zero => rfl
  | succ k ih => rw [recursiveWaveState_succ, rolloutState_succ, ih]

private lemma error_sum_step (ε L : ℝ) (n : ℕ) :
    ε + L * (ε * ∑ j ∈ Finset.range n, L ^ j) = ε * ∑ j ∈ Finset.range (n + 1), L ^ j := by
  have hsum : ∑ j ∈ Finset.range (n + 1), L ^ j = 1 + ∑ j ∈ Finset.range n, L ^ (j + 1) := by
    rw [Finset.sum_range_succ', pow_zero, add_comm]
  rw [hsum, mul_add, mul_one]; congr 1
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_succ']; ring

/-- **Multi-block recursive error accumulation theorem**: if the exact block maps `Φ` are
`L`-Lipschitz (`L ≥ 0`) and each approximate block step `Ψ k` differs from `Φ k` by at most `ε`
at the predicted state `rolloutState Ψ x₀ k`, then the `n`-step rollout error is bounded by
`ε * ∑ j ∈ Finset.range n, L ^ j`. -/
theorem rolloutState_dist_le {E : Type*} [MetricSpace E]
    (Φ Ψ : ℕ → E → E) (x₀ : E) {L ε : ℝ} (hL : 0 ≤ L) (n : ℕ)
    (hLip : ∀ k < n, ∀ x y : E, dist (Φ k x) (Φ k y) ≤ L * dist x y)
    (hErr : ∀ k < n, dist (Ψ k (rolloutState Ψ x₀ k)) (Φ k (rolloutState Ψ x₀ k)) ≤ ε) :
    dist (rolloutState Ψ x₀ n) (rolloutState Φ x₀ n) ≤ ε * ∑ j ∈ Finset.range n, L ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ihn := ih (fun k hk ↦ hLip k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hErr k (Nat.lt_succ_of_lt hk))
    calc dist (rolloutState Ψ x₀ (n + 1)) (rolloutState Φ x₀ (n + 1))
        = dist (Ψ n (rolloutState Ψ x₀ n)) (Φ n (rolloutState Φ x₀ n)) := rfl
      _ ≤ dist (Ψ n (rolloutState Ψ x₀ n)) (Φ n (rolloutState Ψ x₀ n)) +
            dist (Φ n (rolloutState Ψ x₀ n)) (Φ n (rolloutState Φ x₀ n)) := dist_triangle _ _ _
      _ ≤ ε + L * dist (rolloutState Ψ x₀ n) (rolloutState Φ x₀ n) :=
          add_le_add (hErr n (Nat.lt_succ_self n))
            (hLip n (Nat.lt_succ_self n) (rolloutState Ψ x₀ n) (rolloutState Φ x₀ n))
      _ ≤ ε + L * (ε * ∑ j ∈ Finset.range n, L ^ j) :=
          add_le_add_right (mul_le_mul_of_nonneg_left ihn hL) ε
      _ = ε * ∑ j ∈ Finset.range (n + 1), L ^ j := error_sum_step ε L n

/-- Uniform single-block approximation corollary of `rolloutState_dist_le`. -/
theorem rolloutState_dist_le_uniform {E : Type*} [MetricSpace E]
    (Φ Ψ : ℕ → E → E) (x₀ : E) {L ε : ℝ} (hL : 0 ≤ L) (n : ℕ)
    (hLip : ∀ k < n, ∀ x y : E, dist (Φ k x) (Φ k y) ≤ L * dist x y)
    (hErr : ∀ k < n, ∀ x : E, dist (Ψ k x) (Φ k x) ≤ ε) :
    dist (rolloutState Ψ x₀ n) (rolloutState Φ x₀ n) ≤ ε * ∑ j ∈ Finset.range n, L ^ j :=
  rolloutState_dist_le Φ Ψ x₀ hL n hLip fun k hk ↦ hErr k hk (rolloutState Ψ x₀ k)

/-- Dual multi-block recursive error accumulation theorem when the approximate step `Ψ` is
`L`-Lipschitz and the single-block error bound holds along the exact trajectory
`rolloutState Φ x₀ k`. -/
theorem rolloutState_dist_le_of_approx_lipschitz {E : Type*} [MetricSpace E]
    (Φ Ψ : ℕ → E → E) (x₀ : E) {L ε : ℝ} (hL : 0 ≤ L) (n : ℕ)
    (hLip : ∀ k < n, ∀ x y : E, dist (Ψ k x) (Ψ k y) ≤ L * dist x y)
    (hErr : ∀ k < n, dist (Ψ k (rolloutState Φ x₀ k)) (Φ k (rolloutState Φ x₀ k)) ≤ ε) :
    dist (rolloutState Ψ x₀ n) (rolloutState Φ x₀ n) ≤ ε * ∑ j ∈ Finset.range n, L ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ihn := ih (fun k hk ↦ hLip k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hErr k (Nat.lt_succ_of_lt hk))
    calc dist (rolloutState Ψ x₀ (n + 1)) (rolloutState Φ x₀ (n + 1))
        = dist (Ψ n (rolloutState Ψ x₀ n)) (Φ n (rolloutState Φ x₀ n)) := rfl
      _ ≤ dist (Ψ n (rolloutState Ψ x₀ n)) (Ψ n (rolloutState Φ x₀ n)) +
            dist (Ψ n (rolloutState Φ x₀ n)) (Φ n (rolloutState Φ x₀ n)) := dist_triangle _ _ _
      _ ≤ L * dist (rolloutState Ψ x₀ n) (rolloutState Φ x₀ n) + ε :=
          add_le_add (hLip n (Nat.lt_succ_self n) (rolloutState Ψ x₀ n) (rolloutState Φ x₀ n))
            (hErr n (Nat.lt_succ_self n))
      _ ≤ L * (ε * ∑ j ∈ Finset.range n, L ^ j) + ε :=
          add_le_add_left (mul_le_mul_of_nonneg_left ihn hL) ε
      _ = ε * ∑ j ∈ Finset.range (n + 1), L ^ j := by rw [add_comm, error_sum_step]

private lemma sum_range_pow_le_nat {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, L ^ j ≤ (n : ℝ) :=
  (Finset.sum_le_sum fun _ _ ↦ pow_le_one₀ hL0 hL1).trans_eq (by simp)

/-- Linear-in-step error accumulation bound when the block Lipschitz constant satisfies `0 ≤ L ≤ 1`
and `0 ≤ ε`. -/
theorem rolloutState_dist_le_mul_of_le_one {E : Type*} [MetricSpace E]
    (Φ Ψ : ℕ → E → E) (x₀ : E) {L ε : ℝ} (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (hε : 0 ≤ ε) (n : ℕ)
    (hLip : ∀ k < n, ∀ x y : E, dist (Φ k x) (Φ k y) ≤ L * dist x y)
    (hErr : ∀ k < n, dist (Ψ k (rolloutState Ψ x₀ k)) (Φ k (rolloutState Ψ x₀ k)) ≤ ε) :
    dist (rolloutState Ψ x₀ n) (rolloutState Φ x₀ n) ≤ (n : ℝ) * ε :=
  ((rolloutState_dist_le Φ Ψ x₀ hL0 n hLip hErr).trans
    (mul_le_mul_of_nonneg_left (sum_range_pow_le_nat hL0 hL1 n) hε)).trans_eq (mul_comm ε _)

/-- Dual linear-in-step error accumulation bound when `Ψ` is `L`-Lipschitz (`0 ≤ L ≤ 1`) and the
single-block error holds along `rolloutState Φ x₀ k`. -/
theorem rolloutState_dist_le_mul_of_le_one_of_approx_lipschitz {E : Type*} [MetricSpace E]
    (Φ Ψ : ℕ → E → E) (x₀ : E) {L ε : ℝ} (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (hε : 0 ≤ ε) (n : ℕ)
    (hLip : ∀ k < n, ∀ x y : E, dist (Ψ k x) (Ψ k y) ≤ L * dist x y)
    (hErr : ∀ k < n, dist (Ψ k (rolloutState Φ x₀ k)) (Φ k (rolloutState Φ x₀ k)) ≤ ε) :
    dist (rolloutState Ψ x₀ n) (rolloutState Φ x₀ n) ≤ (n : ℝ) * ε :=
  ((rolloutState_dist_le_of_approx_lipschitz Φ Ψ x₀ hL0 n hLip hErr).trans
    (mul_le_mul_of_nonneg_left (sum_range_pow_le_nat hL0 hL1 n) hε)).trans_eq (mul_comm ε _)

/-- Zero-error exact rollout recovery (`ε = 0` specialization of `rolloutState_dist_le`). -/
theorem rolloutState_eq_of_zero_error {E : Type*} [MetricSpace E]
    (Φ Ψ : ℕ → E → E) (x₀ : E) {L : ℝ} (hL : 0 ≤ L) (n : ℕ)
    (hLip : ∀ k < n, ∀ x y : E, dist (Φ k x) (Φ k y) ≤ L * dist x y)
    (hErr : ∀ k < n, dist (Ψ k (rolloutState Ψ x₀ k)) (Φ k (rolloutState Ψ x₀ k)) ≤ 0) :
    rolloutState Ψ x₀ n = rolloutState Φ x₀ n :=
  dist_le_zero.mp ((rolloutState_dist_le Φ Ψ x₀ hL n hLip hErr).trans_eq (zero_mul _))

/-- Euclidean spatial grid specialization (`EuclideanSpace ℝ (Fin S)`) of `rolloutState_dist_le`
expressed in terms of the `L²` norm `‖·‖`. -/
theorem rolloutState_euclid_norm_le {S : ℕ}
    (Φ Ψ : ℕ → EuclideanSpace ℝ (Fin S) → EuclideanSpace ℝ (Fin S))
    (x₀ : EuclideanSpace ℝ (Fin S)) {L ε : ℝ} (hL : 0 ≤ L) (n : ℕ)
    (hLip : ∀ k < n, ∀ x y : EuclideanSpace ℝ (Fin S), ‖Φ k x - Φ k y‖ ≤ L * ‖x - y‖)
    (hErr : ∀ k < n, ‖Ψ k (rolloutState Ψ x₀ k) - Φ k (rolloutState Ψ x₀ k)‖ ≤ ε) :
    ‖rolloutState Ψ x₀ n - rolloutState Φ x₀ n‖ ≤ ε * ∑ j ∈ Finset.range n, L ^ j := by
  simpa only [dist_eq_norm] using rolloutState_dist_le Φ Ψ x₀ hL n
    (fun k hk x y ↦ by simpa only [dist_eq_norm] using hLip k hk x y)
    (fun k hk ↦ by simpa only [dist_eq_norm] using hErr k hk)

/-- Linear-in-step Euclidean spatial grid error bound when `0 ≤ L ≤ 1` and `0 ≤ ε`. -/
theorem rolloutState_euclid_norm_le_mul_of_le_one {S : ℕ}
    (Φ Ψ : ℕ → EuclideanSpace ℝ (Fin S) → EuclideanSpace ℝ (Fin S))
    (x₀ : EuclideanSpace ℝ (Fin S)) {L ε : ℝ} (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (hε : 0 ≤ ε) (n : ℕ)
    (hLip : ∀ k < n, ∀ x y : EuclideanSpace ℝ (Fin S), ‖Φ k x - Φ k y‖ ≤ L * ‖x - y‖)
    (hErr : ∀ k < n, ‖Ψ k (rolloutState Ψ x₀ k) - Φ k (rolloutState Ψ x₀ k)‖ ≤ ε) :
    ‖rolloutState Ψ x₀ n - rolloutState Φ x₀ n‖ ≤ (n : ℝ) * ε := by
  simpa only [dist_eq_norm] using rolloutState_dist_le_mul_of_le_one Φ Ψ x₀ hL0 hL1 hε n
    (fun k hk x y ↦ by simpa only [dist_eq_norm] using hLip k hk x y)
    (fun k hk ↦ by simpa only [dist_eq_norm] using hErr k hk)

/-- Pointwise spatial grid specialization (`Fin S → ℝ` with sup metric) of
`rolloutState_dist_le`. -/
theorem rolloutState_grid_dist_le {S : ℕ}
    (Φ Ψ : ℕ → (Fin S → ℝ) → (Fin S → ℝ)) (x₀ : Fin S → ℝ) {L ε : ℝ} (hL : 0 ≤ L) (n : ℕ)
    (hLip : ∀ k < n, ∀ x y : Fin S → ℝ, dist (Φ k x) (Φ k y) ≤ L * dist x y)
    (hErr : ∀ k < n, dist (Ψ k (rolloutState Ψ x₀ k)) (Φ k (rolloutState Ψ x₀ k)) ≤ ε) :
    dist (rolloutState Ψ x₀ n) (rolloutState Φ x₀ n) ≤ ε * ∑ j ∈ Finset.range n, L ^ j :=
  rolloutState_dist_le Φ Ψ x₀ hL n hLip hErr

/-- Coordinatewise `L^∞` grid bound deduced from `rolloutState_grid_dist_le`. -/
theorem rolloutState_grid_coord_le {S : ℕ}
    (Φ Ψ : ℕ → (Fin S → ℝ) → (Fin S → ℝ)) (x₀ : Fin S → ℝ) {L ε : ℝ} (hL : 0 ≤ L) (n : ℕ)
    (hLip : ∀ k < n, ∀ x y : Fin S → ℝ, dist (Φ k x) (Φ k y) ≤ L * dist x y)
    (hErr : ∀ k < n, dist (Ψ k (rolloutState Ψ x₀ k)) (Φ k (rolloutState Ψ x₀ k)) ≤ ε)
    (j : Fin S) :
    |rolloutState Ψ x₀ n j - rolloutState Φ x₀ n j| ≤ ε * ∑ m ∈ Finset.range n, L ^ m := by
  have hpi := dist_le_pi_dist (rolloutState Ψ x₀ n) (rolloutState Φ x₀ n) j
  rw [Real.dist_eq] at hpi
  exact hpi.trans (rolloutState_grid_dist_le Φ Ψ x₀ hL n hLip hErr)

end RolloutStability

/-! ### Part 4: Recursive DeepPropNet Rollout, PDE Error Bound, and Witnesses -/

section RecursiveDeepPropNet

/-- Pair initial-data channel builder `![u, v] : Fin 2 → ℝ → ℝ` bundling displacement `u` and
velocity `v`. -/
def pairInitData (u v : ℝ → ℝ) : Fin 2 → ℝ → ℝ := ![u, v]

@[simp, grind =] lemma pairInitData_zero (u v : ℝ → ℝ) : pairInitData u v 0 = u := rfl
@[simp, grind =] lemma pairInitData_one (u v : ℝ → ℝ) : pairInitData u v 1 = v := rfl

/-- Scalar initial-data channel builder `![u] : Fin 1 → ℝ → ℝ` for single-field recursive
rollout. -/
def scalarInitData (u : ℝ → ℝ) : Fin 1 → ℝ → ℝ := ![u]

@[simp, grind =] lemma scalarInitData_zero (u : ℝ → ℝ) : scalarInitData u 0 = u := rfl

namespace DeepPropNet

/-- Initial-condition channel builder `DeepPropNet.blockInitData u v := pairInitData u v`. -/
def blockInitData (u v : ℝ → ℝ) : Fin 2 → ℝ → ℝ := pairInitData u v

lemma blockInitData_def (u v : ℝ → ℝ) : blockInitData u v = pairInitData u v := rfl
@[simp, grind =] lemma blockInitData_zero (u v : ℝ → ℝ) : blockInitData u v 0 = u := rfl
@[simp, grind =] lemma blockInitData_one (u v : ℝ → ℝ) : blockInitData u v 1 = v := rfl

/-- Local time-shifted `DeepPropNet` evaluation on block `k` covering
`[timeNode T Nb k, timeNode T Nb (k + 1)]`, shifting the forcing coefficients `(a₀, a, b)` to
`s ↦ timeNode T Nb k + s`. -/
def blockEval {N M m K S : ℕ} (net : DeepPropNet N M m K S)
    (T : ℝ) (Nb k : ℕ) (uData : Fin K → ℝ → ℝ)
    (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (x s : ℝ) : ℝ :=
  net.eval uData (fun τ ↦ a₀ (timeNode T Nb k + τ))
    (fun n τ ↦ a n (timeNode T Nb k + τ)) (fun n τ ↦ b n (timeNode T Nb k + τ)) x s

lemma blockEval_def {N M m K S : ℕ} (net : DeepPropNet N M m K S)
    (T : ℝ) (Nb k : ℕ) (uData : Fin K → ℝ → ℝ)
    (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (x s : ℝ) :
    net.blockEval T Nb k uData a₀ a b x s =
      net.eval uData (fun τ ↦ a₀ (timeNode T Nb k + τ))
        (fun n τ ↦ a n (timeNode T Nb k + τ)) (fun n τ ↦ b n (timeNode T Nb k + τ)) x s :=
  rfl

/-- Congruence of `DeepPropNet.blockEval` with respect to initial-condition values at
`net.initNet.nodes`. -/
theorem blockEval_congr_initNodes {N M m K S : ℕ} (net : DeepPropNet N M m K S)
    (T : ℝ) (Nb k : ℕ) {uData₁ uData₂ : Fin K → ℝ → ℝ}
    (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (x s : ℝ)
    (hu : ∀ (n : Fin K) (j : Fin S),
      uData₁ n (net.initNet.nodes j) = uData₂ n (net.initNet.nodes j)) :
    net.blockEval T Nb k uData₁ a₀ a b x s = net.blockEval T Nb k uData₂ a₀ a b x s :=
  net.eval_congr_initNodes _ _ _ x s hu

/-- Single-block state-pair propagator step advancing `(u_k, v_k)` across
`[timeNode T Nb k, timeNode T Nb (k + 1)]` via `u_{k+1} y = blockEval ... (T / Nb)` and
`v_{k+1} y = deriv (s ↦ blockEval ... s) (T / Nb)`. -/
def pairStep {N M m S : ℕ} (net : DeepPropNet N M m 2 S)
    (T : ℝ) (Nb : ℕ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ)
    (k : ℕ) (state : (ℝ → ℝ) × (ℝ → ℝ)) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun y ↦ net.blockEval T Nb k (blockInitData state.1 state.2) a₀ a b y (T / Nb),
    fun y ↦
      deriv (fun s ↦ net.blockEval T Nb k (blockInitData state.1 state.2) a₀ a b y s) (T / Nb))

/-- Recursive state-pair rollout of `DeepPropNet` across uniform time blocks
`[timeNode T Nb k, timeNode T Nb (k + 1)]`. -/
def recursiveRollout {N M m S : ℕ} (net : DeepPropNet N M m 2 S)
    (T : ℝ) (Nb : ℕ) (u₀ v₀ : ℝ → ℝ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) :
    ℕ → (ℝ → ℝ) × (ℝ → ℝ) :=
  rolloutState (net.pairStep T Nb a₀ a b) (u₀, v₀)

@[simp, grind =] lemma recursiveRollout_zero {N M m S : ℕ} (net : DeepPropNet N M m 2 S)
    (T : ℝ) (Nb : ℕ) (u₀ v₀ : ℝ → ℝ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) :
    net.recursiveRollout T Nb u₀ v₀ a₀ a b 0 = (u₀, v₀) := rfl

@[simp, grind =] lemma recursiveRollout_succ {N M m S : ℕ} (net : DeepPropNet N M m 2 S)
    (T : ℝ) (Nb : ℕ) (u₀ v₀ : ℝ → ℝ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (k : ℕ) :
    net.recursiveRollout T Nb u₀ v₀ a₀ a b (k + 1) =
      net.pairStep T Nb a₀ a b k (net.recursiveRollout T Nb u₀ v₀ a₀ a b k) := rfl

/-- Continuous-time evaluation of the recursive state-pair `DeepPropNet` rollout on block `k` at
space-time point `(x, t)`. -/
def recursiveBlockEval {N M m S : ℕ} (net : DeepPropNet N M m 2 S)
    (T : ℝ) (Nb : ℕ) (u₀ v₀ : ℝ → ℝ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ)
    (k : ℕ) (x t : ℝ) : ℝ :=
  let state := net.recursiveRollout T Nb u₀ v₀ a₀ a b k
  net.blockEval T Nb k (blockInitData state.1 state.2) a₀ a b x (t - timeNode T Nb k)

/-- At the right endpoint `t = timeNode T Nb (k + 1)`, `recursiveBlockEval` equals the first
component of `recursiveRollout` at step `k + 1`. -/
theorem recursiveBlockEval_end_eq_fst {N M m S : ℕ} (net : DeepPropNet N M m 2 S)
    (T : ℝ) (Nb : ℕ) (u₀ v₀ : ℝ → ℝ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ)
    (k : ℕ) (x : ℝ) :
    net.recursiveBlockEval T Nb u₀ v₀ a₀ a b k x (timeNode T Nb (k + 1)) =
      (net.recursiveRollout T Nb u₀ v₀ a₀ a b (k + 1)).1 x := by
  have hdt : timeNode T Nb (k + 1) - timeNode T Nb k = T / Nb := by
    rw [timeNode_succ, add_sub_cancel_left]
  rw [recursiveBlockEval, hdt, recursiveRollout_succ, pairStep]

/-- Single-block scalar-state propagator step (`K = 1`) advancing `u_k` across
`[timeNode T Nb k, timeNode T Nb (k + 1)]`. -/
def scalarStep {N M m S : ℕ} (net : DeepPropNet N M m 1 S)
    (T : ℝ) (Nb : ℕ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ)
    (k : ℕ) (u : ℝ → ℝ) : ℝ → ℝ :=
  fun y ↦ net.blockEval T Nb k (scalarInitData u) a₀ a b y (T / Nb)

/-- Scalar-state (`K = 1`) recursive rollout of `DeepPropNet` across uniform time blocks. -/
def scalarRecursiveRollout {N M m S : ℕ} (net : DeepPropNet N M m 1 S)
    (T : ℝ) (Nb : ℕ) (u₀ : ℝ → ℝ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) : ℕ → (ℝ → ℝ) :=
  rolloutState (net.scalarStep T Nb a₀ a b) u₀

@[simp, grind =] lemma scalarRecursiveRollout_zero {N M m S : ℕ} (net : DeepPropNet N M m 1 S)
    (T : ℝ) (Nb : ℕ) (u₀ : ℝ → ℝ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) :
    net.scalarRecursiveRollout T Nb u₀ a₀ a b 0 = u₀ := rfl

@[simp, grind =] lemma scalarRecursiveRollout_succ {N M m S : ℕ} (net : DeepPropNet N M m 1 S)
    (T : ℝ) (Nb : ℕ) (u₀ : ℝ → ℝ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (k : ℕ) :
    net.scalarRecursiveRollout T Nb u₀ a₀ a b (k + 1) =
      net.scalarStep T Nb a₀ a b k (net.scalarRecursiveRollout T Nb u₀ a₀ a b k) := rfl

/-- Continuous-time evaluation of the scalar-state `DeepPropNet` rollout on block `k` at `(x, t)`.
-/
def scalarRecursiveBlockEval {N M m S : ℕ} (net : DeepPropNet N M m 1 S)
    (T : ℝ) (Nb : ℕ) (u₀ : ℝ → ℝ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ)
    (k : ℕ) (x t : ℝ) : ℝ :=
  net.blockEval T Nb k (scalarInitData (net.scalarRecursiveRollout T Nb u₀ a₀ a b k))
    a₀ a b x (t - timeNode T Nb k)

/-- At `t = timeNode T Nb (k + 1)`, `scalarRecursiveBlockEval` equals
`scalarRecursiveRollout ... (k + 1) x`. -/
theorem scalarRecursiveBlockEval_end_eq {N M m S : ℕ} (net : DeepPropNet N M m 1 S)
    (T : ℝ) (Nb : ℕ) (u₀ : ℝ → ℝ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ)
    (k : ℕ) (x : ℝ) :
    net.scalarRecursiveBlockEval T Nb u₀ a₀ a b k x (timeNode T Nb (k + 1)) =
      net.scalarRecursiveRollout T Nb u₀ a₀ a b (k + 1) x := by
  have hdt : timeNode T Nb (k + 1) - timeNode T Nb k = T / Nb := by
    rw [timeNode_succ, add_sub_cancel_left]
  rw [scalarRecursiveBlockEval, hdt, scalarRecursiveRollout_succ, scalarStep]

/-- Sample a scalar spatial function `u : ℝ → ℝ` onto `EuclideanSpace ℝ (Fin S)` at `nodes`. -/
def sampleGridVec {S : ℕ} (nodes : Fin S → ℝ) (u : ℝ → ℝ) : EuclideanSpace ℝ (Fin S) :=
  WithLp.toLp 2 (fun j ↦ u (nodes j))

@[simp, grind =] lemma sampleGridVec_apply {S : ℕ} (nodes : Fin S → ℝ) (u : ℝ → ℝ) (j : Fin S) :
    sampleGridVec nodes u j = u (nodes j) := rfl

/-- Sample a Cauchy pair `(u, v)` onto `EuclideanSpace ℝ (Fin S) × EuclideanSpace ℝ (Fin S)` at
`nodes`. -/
def sampleGridPair {S : ℕ} (nodes : Fin S → ℝ) (st : (ℝ → ℝ) × (ℝ → ℝ)) :
    EuclideanSpace ℝ (Fin S) × EuclideanSpace ℝ (Fin S) :=
  (sampleGridVec nodes st.1, sampleGridVec nodes st.2)

@[simp, grind =] lemma sampleGridPair_fst {S : ℕ} (nodes : Fin S → ℝ) (st : (ℝ → ℝ) × (ℝ → ℝ)) :
    (sampleGridPair nodes st).1 = sampleGridVec nodes st.1 := rfl
@[simp, grind =] lemma sampleGridPair_snd {S : ℕ} (nodes : Fin S → ℝ) (st : (ℝ → ℝ) × (ℝ → ℝ)) :
    (sampleGridPair nodes st).2 = sampleGridVec nodes st.2 := rfl

/-- Induced finite-dimensional grid step on `EuclideanSpace ℝ (Fin S)` for a scalar-state
`DeepPropNet` (`K = 1`). -/
def scalarGridStep {N M m S : ℕ} (net : DeepPropNet N M m 1 S)
    (T : ℝ) (Nb : ℕ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ)
    (k : ℕ) (z : EuclideanSpace ℝ (Fin S)) : EuclideanSpace ℝ (Fin S) :=
  sampleGridVec net.initNet.nodes fun y ↦
    net.gridEval (fun _ ↦ z.ofLp) (fun τ ↦ a₀ (timeNode T Nb k + τ))
      (fun n τ ↦ a n (timeNode T Nb k + τ)) (fun n τ ↦ b n (timeNode T Nb k + τ)) y (T / Nb)

/-- For any `u : ℝ → ℝ`, `sampleGridVec net.initNet.nodes (net.scalarStep T Nb a₀ a b k u)` equals
`net.scalarGridStep T Nb a₀ a b k (sampleGridVec net.initNet.nodes u)`. -/
theorem sampleGridVec_scalarStep_eq {N M m S : ℕ} (net : DeepPropNet N M m 1 S)
    (T : ℝ) (Nb : ℕ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (k : ℕ) (u : ℝ → ℝ) :
    sampleGridVec net.initNet.nodes (net.scalarStep T Nb a₀ a b k u) =
      net.scalarGridStep T Nb a₀ a b k (sampleGridVec net.initNet.nodes u) := by
  ext q
  simp only [sampleGridVec_apply, scalarGridStep, scalarStep, blockEval_def, eval_eq_gridEval]
  congr 1; ext n j; fin_cases n; rfl

/-- The scalar `DeepPropNet` rollout sampled at `net.initNet.nodes` satisfies the exact
finite-dimensional recurrence generated by `scalarGridStep`. -/
theorem sampleGridVec_scalarRecursiveRollout_eq {N M m S : ℕ} (net : DeepPropNet N M m 1 S)
    (T : ℝ) (Nb : ℕ) (u₀ : ℝ → ℝ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (n : ℕ) :
    sampleGridVec net.initNet.nodes (net.scalarRecursiveRollout T Nb u₀ a₀ a b n) =
      rolloutState (net.scalarGridStep T Nb a₀ a b) (sampleGridVec net.initNet.nodes u₀) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scalarRecursiveRollout_succ, rolloutState_succ, ← ih]
    exact net.sampleGridVec_scalarStep_eq T Nb a₀ a b n
      (net.scalarRecursiveRollout T Nb u₀ a₀ a b n)

/-- Explicit Euclidean Lipschitz constant for `scalarGridStep` when `net.initNet.sigmaB` is
`Kσ`-Lipschitz. -/
def scalarGridLipConst {N M m S : ℕ} (net : DeepPropNet N M m 1 S)
    (T : ℝ) (Nb : ℕ) (Kσ : ℝ) : ℝ :=
  Kσ * ∑ q : Fin S, ∑ i : Fin (2 * M + 1),
    |net.initNet.trunkNet (T / Nb) i * fourierBasisVec M (net.initNet.nodes q) i| *
      ‖WithLp.toLp 2 (fun j : Fin S ↦ net.initNet.xi i 0 j)‖

lemma scalarGridLipConst_nonneg {N M m S : ℕ} (net : DeepPropNet N M m 1 S)
    (T : ℝ) (Nb : ℕ) {Kσ : ℝ} (hK : 0 ≤ Kσ) : 0 ≤ net.scalarGridLipConst T Nb Kσ :=
  mul_nonneg hK (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (abs_nonneg _) (norm_nonneg _))

private lemma euclid_norm_le_sum_abs {S : ℕ} (v : EuclideanSpace ℝ (Fin S)) :
    ‖v‖ ≤ ∑ q : Fin S, |v q| := by
  have hsq : ‖v‖ ^ 2 ≤ (∑ q : Fin S, |v q|) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun q ↦ |v q|)
        fun q _ ↦ abs_nonneg _
  exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

private lemma abs_sum_mul_le_euclid_norm {S : ℕ} (w : Fin S → ℝ)
    (z : EuclideanSpace ℝ (Fin S)) : |∑ j : Fin S, w j * z j| ≤ ‖WithLp.toLp 2 w‖ * ‖z‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin S)) w (fun j ↦ z j)
  have h1 : ∑ j : Fin S, w j ^ 2 = ‖WithLp.toLp 2 w‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  have h2 : ∑ j : Fin S, (z j) ^ 2 = ‖z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  rw [h1, h2, ← mul_pow] at hcs
  exact abs_le.mpr (abs_le_of_sq_le_sq' hcs (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- **Explicit Lipschitz bound on `DeepPropNet.scalarGridStep`**: whenever `net.initNet.sigmaB`
is `Kσ`-Lipschitz (`Kσ : NNReal`), `net.scalarGridStep T Nb a₀ a b k` is Lipschitz on
`EuclideanSpace ℝ (Fin S)` with constant `net.scalarGridLipConst T Nb Kσ`. -/
theorem dist_scalarGridStep_le {N M m S : ℕ} (net : DeepPropNet N M m 1 S)
    (T : ℝ) (Nb : ℕ) (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (k : ℕ)
    {Kσ : NNReal} (hB : LipschitzWith Kσ net.initNet.sigmaB)
    (z₁ z₂ : EuclideanSpace ℝ (Fin S)) :
    dist (net.scalarGridStep T Nb a₀ a b k z₁) (net.scalarGridStep T Nb a₀ a b k z₂) ≤
      net.scalarGridLipConst T Nb Kσ * dist z₁ z₂ := by
  rw [dist_eq_norm, dist_eq_norm]
  let diff := net.scalarGridStep T Nb a₀ a b k z₁ - net.scalarGridStep T Nb a₀ a b k z₂
  let bn₁ := net.initNet.branchNetGrid (fun _ ↦ z₁.ofLp)
  let bn₂ := net.initNet.branchNetGrid (fun _ ↦ z₂.ofLp)
  let trk := net.initNet.trunkNet (T / Nb)
  let wv : Fin (2 * M + 1) → EuclideanSpace ℝ (Fin S) :=
    fun i ↦ WithLp.toLp 2 (fun j : Fin S ↦ net.initNet.xi i 0 j)
  have hbranch : ∀ i : Fin (2 * M + 1),
      |bn₁ i - bn₂ i| ≤ (Kσ : ℝ) * ‖wv i‖ * ‖z₁ - z₂‖ := by
    intro i
    have hlip := hB.dist_le_mul
      ((∑ n : Fin 1, ∑ j : Fin S, net.initNet.xi i n j * z₁.ofLp j) + net.initNet.bias i)
      ((∑ n : Fin 1, ∑ j : Fin S, net.initNet.xi i n j * z₂.ofLp j) + net.initNet.bias i)
    rw [Real.dist_eq, Real.dist_eq] at hlip
    have hsub :
        ((∑ n : Fin 1, ∑ j : Fin S, net.initNet.xi i n j * z₁.ofLp j) + net.initNet.bias i) -
        ((∑ n : Fin 1, ∑ j : Fin S, net.initNet.xi i n j * z₂.ofLp j) + net.initNet.bias i) =
        ∑ j : Fin S, net.initNet.xi i 0 j * (z₁ - z₂) j := by
      simp [Finset.sum_sub_distrib, mul_sub]
    refine hlip.trans ?_
    rw [hsub, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (abs_sum_mul_le_euclid_norm (fun j ↦ net.initNet.xi i 0 j) (z₁ - z₂)) Kσ.coe_nonneg
  have hcoord : ∀ q : Fin S, |diff q| ≤
      (Kσ : ℝ) * (∑ i : Fin (2 * M + 1),
        |trk i * fourierBasisVec M (net.initNet.nodes q) i| * ‖wv i‖) * ‖z₁ - z₂‖ := by
    intro q
    have hdiff_eq : diff q =
        net.initGridPart (fun _ ↦ z₁.ofLp) (net.initNet.nodes q) (T / Nb) -
          net.initGridPart (fun _ ↦ z₂.ofLp) (net.initNet.nodes q) (T / Nb) := by
      change net.gridEval (fun _ ↦ z₁.ofLp) (fun τ ↦ a₀ (timeNode T Nb k + τ))
            (fun n τ ↦ a n (timeNode T Nb k + τ)) (fun n τ ↦ b n (timeNode T Nb k + τ))
            (net.initNet.nodes q) (T / Nb) -
          net.gridEval (fun _ ↦ z₂.ofLp) (fun τ ↦ a₀ (timeNode T Nb k + τ))
            (fun n τ ↦ a n (timeNode T Nb k + τ)) (fun n τ ↦ b n (timeNode T Nb k + τ))
            (net.initNet.nodes q) (T / Nb) = _
      rw [gridEval_eq_initGridPart_add_forcePart, gridEval_eq_initGridPart_add_forcePart]; ring
    rw [hdiff_eq, initGridPart, initGridPart, ← Finset.sum_sub_distrib]
    calc |∑ i : Fin (2 * M + 1), ((bn₁ i * trk i) * fourierBasisVec M (net.initNet.nodes q) i -
            (bn₂ i * trk i) * fourierBasisVec M (net.initNet.nodes q) i)|
        ≤ ∑ i : Fin (2 * M + 1),
            |(bn₁ i - bn₂ i) * (trk i * fourierBasisVec M (net.initNet.nodes q) i)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; ring
      _ = ∑ i : Fin (2 * M + 1),
            |bn₁ i - bn₂ i| * |trk i * fourierBasisVec M (net.initNet.nodes q) i| :=
          Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ i : Fin (2 * M + 1), ((Kσ : ℝ) * ‖wv i‖ * ‖z₁ - z₂‖) *
            |trk i * fourierBasisVec M (net.initNet.nodes q) i| :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hbranch i) (abs_nonneg _)
      _ = (Kσ : ℝ) * (∑ i : Fin (2 * M + 1),
            |trk i * fourierBasisVec M (net.initNet.nodes q) i| * ‖wv i‖) * ‖z₁ - z₂‖ := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  calc ‖diff‖ ≤ ∑ q : Fin S, |diff q| := euclid_norm_le_sum_abs diff
    _ ≤ ∑ q : Fin S, ((Kσ : ℝ) * (∑ i : Fin (2 * M + 1),
            |trk i * fourierBasisVec M (net.initNet.nodes q) i| * ‖wv i‖) * ‖z₁ - z₂‖) :=
        Finset.sum_le_sum fun q _ ↦ hcoord q
    _ = net.scalarGridLipConst T Nb Kσ * ‖z₁ - z₂‖ := by
        rw [scalarGridLipConst, Finset.mul_sum, Finset.sum_mul]

end DeepPropNet

/-- Exact single-block wave PDE propagator step advancing Cauchy pair `(u, v)` across
`[timeNode T Nb k, timeNode T Nb (k + 1)]`. -/
def waveBlockStep (c : ℝ) (f : ℝ → ℝ → ℝ) (T : ℝ) (Nb k : ℕ)
    (state : (ℝ → ℝ) × (ℝ → ℝ)) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun y ↦ stepWavePropagator c f (timeNode T Nb k) state.1 state.2 y (T / Nb),
    fun y ↦
      deriv (fun s ↦ stepWavePropagator c f (timeNode T Nb k) state.1 state.2 y s) (T / Nb))

theorem recursiveWaveState_succ_eq_waveBlockStep (c : ℝ) (u₀ v₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (T : ℝ) (Nb k : ℕ) :
    recursiveWaveState c u₀ v₀ f (T / Nb) (k + 1) =
      waveBlockStep c f T Nb k (recursiveWaveState c u₀ v₀ f (T / Nb) k) := by
  rw [recursiveWaveState_succ, waveBlockStep, timeNode_def]

/-- **Unconditional single-block PDE displacement stability**: for `0 < c`, `0 ≤ s`, and
continuous initial velocities `v₁, v₂`, the difference of two `stepWavePropagator` solutions with
common forcing `f` is bounded pointwise by `δu + s * δv`. -/
theorem abs_stepWavePropagator_sub_le {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ → ℝ) (tStart : ℝ)
    {u₁ u₂ v₁ v₂ : ℝ → ℝ} (hv₁ : Continuous v₁) (hv₂ : Continuous v₂)
    {δu δv x s : ℝ} (hs : 0 ≤ s)
    (hu : ∀ y : ℝ, |u₁ y - u₂ y| ≤ δu)
    (hv : ∀ y : ℝ, |v₁ y - v₂ y| ≤ δv) :
    |stepWavePropagator c f tStart u₁ v₁ x s - stepWavePropagator c f tStart u₂ v₂ x s| ≤
      δu + s * δv := by
  rw [stepWavePropagator_def, stepWavePropagator_def, wavePropagator_def, wavePropagator_def]
  have hint :
      (∫ ξ in x - c * s..x + c * s, v₁ ξ) - (∫ ξ in x - c * s..x + c * s, v₂ ξ) =
        ∫ ξ in x - c * s..x + c * s, (v₁ ξ - v₂ ξ) :=
    (intervalIntegral.integral_sub (hv₁.intervalIntegrable _ _)
      (hv₂.intervalIntegrable _ _)).symm
  let F : ℝ := (2 * c)⁻¹ * (∫ τ in (0 : ℝ)..s,
    ∫ ξ in x - c * (s - τ)..x + c * (s - τ), f ξ (tStart + τ))
  have hsub :
      ((2 : ℝ)⁻¹ * (u₁ (x - c * s) + u₁ (x + c * s)) +
        (2 * c)⁻¹ * (∫ ξ in x - c * s..x + c * s, v₁ ξ) + F) -
      ((2 : ℝ)⁻¹ * (u₂ (x - c * s) + u₂ (x + c * s)) +
        (2 * c)⁻¹ * (∫ ξ in x - c * s..x + c * s, v₂ ξ) + F) =
      (2 : ℝ)⁻¹ * ((u₁ (x - c * s) - u₂ (x - c * s)) + (u₁ (x + c * s) - u₂ (x + c * s))) +
        (2 * c)⁻¹ * ∫ ξ in x - c * s..x + c * s, (v₁ ξ - v₂ ξ) := by
    rw [← hint]; ring
  change |(2 : ℝ)⁻¹ * (u₁ (x - c * s) + u₁ (x + c * s)) +
      (2 * c)⁻¹ * (∫ ξ in x - c * s..x + c * s, v₁ ξ) + F -
    ((2 : ℝ)⁻¹ * (u₂ (x - c * s) + u₂ (x + c * s)) +
      (2 * c)⁻¹ * (∫ ξ in x - c * s..x + c * s, v₂ ξ) + F)| ≤ _
  rw [hsub]
  have h1 : |(2 : ℝ)⁻¹ * ((u₁ (x - c * s) - u₂ (x - c * s)) +
      (u₁ (x + c * s) - u₂ (x + c * s)))| ≤ δu := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    calc (2 : ℝ)⁻¹ * |(u₁ (x - c * s) - u₂ (x - c * s)) + (u₁ (x + c * s) - u₂ (x + c * s))|
        ≤ (2 : ℝ)⁻¹ * (|u₁ (x - c * s) - u₂ (x - c * s)| +
            |u₁ (x + c * s) - u₂ (x + c * s)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
      _ ≤ (2 : ℝ)⁻¹ * (δu + δu) :=
          mul_le_mul_of_nonneg_left (add_le_add (hu _) (hu _)) (by norm_num)
      _ = δu := by ring
  have h2 : |(2 * c)⁻¹ * ∫ ξ in x - c * s..x + c * s, (v₁ ξ - v₂ ξ)| ≤ s * δv := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := x - c * s) (b := x + c * s) (f := fun ξ ↦ v₁ ξ - v₂ ξ) (C := δv)
      fun ξ _ ↦ by simpa [Real.norm_eq_abs] using hv ξ
    have hlen : |x + c * s - (x - c * s)| = 2 * c * s := by
      rw [show x + c * s - (x - c * s) = 2 * c * s by ring]
      exact abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc.le) hs)
    rw [hlen, Real.norm_eq_abs] at hb
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (mul_nonneg (by norm_num) hc.le))]
    calc (2 * c)⁻¹ * |∫ ξ in x - c * s..x + c * s, (v₁ ξ - v₂ ξ)|
        ≤ (2 * c)⁻¹ * (δv * (2 * c * s)) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (mul_nonneg (by norm_num) hc.le))
      _ = s * δv := by
          have hc2 : (2 * c) ≠ 0 := by positivity
          calc (2 * c)⁻¹ * (δv * (2 * c * s)) = ((2 * c)⁻¹ * (2 * c)) * (s * δv) := by ring
            _ = s * δv := by rw [inv_mul_cancel₀ hc2, one_mul]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **Wave PDE vs DeepPropNet multi-block grid error bound**: bounds the Euclidean grid error
between the state-pair `DeepPropNet` recursive rollout and the exact PDE `recursiveWaveState`
sampled at `net.initNet.nodes` in terms of the single-block operator error `ε` and the wave-step
grid Lipschitz constant `L`. -/
theorem wave_recursive_vs_deepPropNet_grid_error_bound
    {N M m S : ℕ} (net : DeepPropNet N M m 2 S)
    (c T : ℝ) (Nb : ℕ) (u₀ v₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) {L ε : ℝ} (hL : 0 ≤ L) (n : ℕ)
    (hLip : ∀ k < n,
      dist (DeepPropNet.sampleGridPair net.initNet.nodes
          (waveBlockStep c f T Nb k (net.recursiveRollout T Nb u₀ v₀ a₀ a b k)))
        (DeepPropNet.sampleGridPair net.initNet.nodes
          (waveBlockStep c f T Nb k (recursiveWaveState c u₀ v₀ f (T / Nb) k))) ≤
      L * dist
        (DeepPropNet.sampleGridPair net.initNet.nodes
          (net.recursiveRollout T Nb u₀ v₀ a₀ a b k))
        (DeepPropNet.sampleGridPair net.initNet.nodes
          (recursiveWaveState c u₀ v₀ f (T / Nb) k)))
    (hErr : ∀ k < n,
      dist (DeepPropNet.sampleGridPair net.initNet.nodes
          (net.recursiveRollout T Nb u₀ v₀ a₀ a b (k + 1)))
        (DeepPropNet.sampleGridPair net.initNet.nodes
          (waveBlockStep c f T Nb k (net.recursiveRollout T Nb u₀ v₀ a₀ a b k))) ≤ ε) :
    dist (DeepPropNet.sampleGridPair net.initNet.nodes
        (net.recursiveRollout T Nb u₀ v₀ a₀ a b n))
      (DeepPropNet.sampleGridPair net.initNet.nodes
        (recursiveWaveState c u₀ v₀ f (T / Nb) n)) ≤
      ε * ∑ j ∈ Finset.range n, L ^ j := by
  let g := DeepPropNet.sampleGridPair net.initNet.nodes
  let netR := net.recursiveRollout T Nb u₀ v₀ a₀ a b
  let waveR := recursiveWaveState c u₀ v₀ f (T / Nb)
  change dist (g (netR n)) (g (waveR n)) ≤ _
  induction n with
  | zero => simp [netR, waveR]
  | succ n ih =>
    have ihn := ih (fun k hk ↦ hLip k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hErr k (Nat.lt_succ_of_lt hk))
    have hstep : dist (g (netR (n + 1))) (g (waveBlockStep c f T Nb n (netR n))) ≤ ε :=
      hErr n (Nat.lt_succ_self n)
    have hlip : dist (g (waveBlockStep c f T Nb n (netR n)))
        (g (waveBlockStep c f T Nb n (waveR n))) ≤ L * dist (g (netR n)) (g (waveR n)) :=
      hLip n (Nat.lt_succ_self n)
    change dist (g (netR (n + 1))) (g (waveR (n + 1))) ≤ _
    rw [show waveR (n + 1) = waveBlockStep c f T Nb n (waveR n) from
      recursiveWaveState_succ_eq_waveBlockStep c u₀ v₀ f T Nb n]
    calc dist (g (netR (n + 1))) (g (waveBlockStep c f T Nb n (waveR n)))
        ≤ dist (g (netR (n + 1))) (g (waveBlockStep c f T Nb n (netR n))) +
            dist (g (waveBlockStep c f T Nb n (netR n)))
              (g (waveBlockStep c f T Nb n (waveR n))) := dist_triangle _ _ _
      _ ≤ ε + L * dist (g (netR n)) (g (waveR n)) := add_le_add hstep hlip
      _ ≤ ε + L * (ε * ∑ j ∈ Finset.range n, L ^ j) :=
          add_le_add_right (mul_le_mul_of_nonneg_left ihn hL) ε
      _ = ε * ∑ j ∈ Finset.range (n + 1), L ^ j := error_sum_step ε L n

/-- **Wave PDE vs scalar DeepPropNet multi-block grid error bound**: using the explicitly proved
Euclidean Lipschitz constant `net.scalarGridLipConst T Nb Kσ` (for `Kσ`-Lipschitz `sigmaB`, e.g.
`Kσ = 1` for ReLU), bounds the grid error between `net.scalarRecursiveRollout` and the exact PDE
displacement `(recursiveWaveState c u₀ v₀ f (T / Nb) n).1` sampled at `net.initNet.nodes` in
terms of the single-block error along the exact wave trajectory. -/
theorem wave_recursive_vs_deepPropNet_scalar_grid_error_bound
    {N M m S : ℕ} (net : DeepPropNet N M m 1 S)
    (c T : ℝ) (Nb : ℕ) (u₀ v₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) {Kσ : NNReal}
    (hB : LipschitzWith Kσ net.initNet.sigmaB) {ε : ℝ} (n : ℕ)
    (hErr : ∀ k < n,
      dist (DeepPropNet.sampleGridVec net.initNet.nodes
          (net.scalarStep T Nb a₀ a b k (recursiveWaveState c u₀ v₀ f (T / Nb) k).1))
        (DeepPropNet.sampleGridVec net.initNet.nodes
          (recursiveWaveState c u₀ v₀ f (T / Nb) (k + 1)).1) ≤ ε) :
    dist (DeepPropNet.sampleGridVec net.initNet.nodes
        (net.scalarRecursiveRollout T Nb u₀ a₀ a b n))
      (DeepPropNet.sampleGridVec net.initNet.nodes
        (recursiveWaveState c u₀ v₀ f (T / Nb) n).1) ≤
      ε * ∑ j ∈ Finset.range n, (net.scalarGridLipConst T Nb Kσ) ^ j := by
  let exactGrid : ℕ → EuclideanSpace ℝ (Fin S) := fun k ↦
    DeepPropNet.sampleGridVec net.initNet.nodes (recursiveWaveState c u₀ v₀ f (T / Nb) k).1
  let Φ : ℕ → EuclideanSpace ℝ (Fin S) → EuclideanSpace ℝ (Fin S) :=
    fun k _ ↦ exactGrid (k + 1)
  have hPhi : ∀ k : ℕ,
      rolloutState Φ (DeepPropNet.sampleGridVec net.initNet.nodes u₀) k = exactGrid k := by
    intro k; cases k <;> rfl
  change dist (DeepPropNet.sampleGridVec net.initNet.nodes
      (net.scalarRecursiveRollout T Nb u₀ a₀ a b n)) (exactGrid n) ≤ _
  rw [net.sampleGridVec_scalarRecursiveRollout_eq, ← hPhi n]
  refine rolloutState_dist_le_of_approx_lipschitz Φ (net.scalarGridStep T Nb a₀ a b)
    (DeepPropNet.sampleGridVec net.initNet.nodes u₀)
    (net.scalarGridLipConst_nonneg T Nb Kσ.coe_nonneg) n
    (fun k _ x y ↦ net.dist_scalarGridStep_le T Nb a₀ a b k hB x y)
    fun k hk ↦ ?_
  rw [hPhi k]
  change dist (net.scalarGridStep T Nb a₀ a b k (exactGrid k)) (exactGrid (k + 1)) ≤ ε
  dsimp only [exactGrid]
  rw [← net.sampleGridVec_scalarStep_eq]
  exact hErr k hk

private lemma fourierBasisVec_one_zero_val :
    fourierBasisVec 1 0 0 = 1 ∧ fourierBasisVec 1 0 1 = 1 ∧ fourierBasisVec 1 0 2 = 0 :=
  ⟨fourierBasisVec_zero 1 0, by simpa using fourierBasisVec_odd (M := 1) 0 0,
    by simpa using fourierBasisVec_even_succ (M := 1) 0 0⟩

private lemma fourierBasisVec_one_half_val :
    fourierBasisVec 1 (1 / 2) 0 = 1 ∧
      fourierBasisVec 1 (1 / 2) 1 = -1 ∧ fourierBasisVec 1 (1 / 2) 2 = 0 := by
  refine ⟨fourierBasisVec_zero 1 (1 / 2), ?_, ?_⟩
  · have h := fourierBasisVec_odd (M := 1) (1 / 2) 0
    change fourierBasisVec 1 (1 / 2) ⟨2 * (0 : Fin 1).1 + 1, by decide⟩ = -1
    rw [h, show 2 * (((0 : Fin 1).1 : ℝ) + 1) * Real.pi * (1 / 2) = Real.pi by norm_num; ring,
      Real.cos_pi]
  · have h := fourierBasisVec_even_succ (M := 1) (1 / 2) 0
    change fourierBasisVec 1 (1 / 2) ⟨2 * (0 : Fin 1).1 + 2, by decide⟩ = 0
    rw [h, show 2 * (((0 : Fin 1).1 : ℝ) + 1) * Real.pi * (1 / 2) = Real.pi by norm_num; ring,
      Real.sin_pi]

private lemma causalInputSum_one_const_nat {K : ℕ} (hK : K ≤ 3) {t : ℝ}
    (hc : causalStepCount 1 t = K) :
    causalInputSum 1 t (fun _ ↦ 1) (fun j : Fin 3 ↦ (j.1 : ℝ)) (fun _ ↦ 1) = (K : ℝ) := by
  have hmin : min (causalStepCount 1 t) 3 = K := by rw [hc, min_eq_left hK]
  rw [causalInputSum_def]
  simpa using Fintype.sum_equiv (finCongr hmin)
    (fun j : Fin (min (causalStepCount 1 t) 3) ↦ (1 : ℝ) * (1 : ℝ))
    (fun _ : Fin K ↦ (1 : ℝ)) fun _ ↦ by simp

private lemma cp_reluNet_branch_eq {M m : ℕ} (h : ℝ) (h_pos : 0 < h) (nodes : Fin m → ℝ)
    (xi0 : Fin (2 * M + 1) → Fin m → ℝ) (xiCos xiSin : Fin (2 * M + 1) → Fin 1 → Fin m → ℝ)
    (omega zeta : Fin (2 * M + 1) → ℝ) (a₀ : ℝ → ℝ) (a b : Fin 1 → ℝ → ℝ) (t : ℝ)
    (i : Fin (2 * M + 1)) :
    (CPODDeepONet.reluNet h h_pos nodes xi0 xiCos xiSin omega zeta).branchNet a₀ a b t i =
      NeuralNetwork.relu (causalInputSum h t (xi0 i) nodes a₀ +
        (causalInputSum h t (xiCos i 0) nodes (a 0) +
          causalInputSum h t (xiSin i 0) nodes (b 0))) := by
  rw [CPODDeepONet.branchNet_def]; dsimp only; rw [Fin.sum_univ_one]; rfl

private lemma cp_reluNet_trunk_eq {N M m : ℕ} (h : ℝ) (h_pos : 0 < h) (nodes : Fin m → ℝ)
    (xi0 : Fin (2 * M + 1) → Fin m → ℝ) (xiCos xiSin : Fin (2 * M + 1) → Fin N → Fin m → ℝ)
    (omega zeta : Fin (2 * M + 1) → ℝ) (t : ℝ) (i : Fin (2 * M + 1)) :
    (CPODDeepONet.reluNet h h_pos nodes xi0 xiCos xiSin omega zeta).trunkNet t i =
      NeuralNetwork.relu (omega i * t + zeta i) := by
  rw [CPODDeepONet.trunkNet_def]; rfl

/-- **Nontrivial ReLU DeepPropNet witness**: constructs a concrete `DeepPropNet 1 1 3 2 2` with
nonzero ReLU parameters and verifies nonzero output, Algorithm 3 Einstein-summation equivalence,
additive superposition, spatial 1-periodicity, forcing causality before a future node, sensitivity
after the future node, and nontrivial two-block recursive state-pair rollout (`recursiveRollout`).
-/
theorem exists_deepPropNet_nontrivial :
    ∃ (net : DeepPropNet 1 1 3 2 2) (u₀ v₀ : ℝ → ℝ)
      (a₀₁ a₀₂ : ℝ → ℝ) (a₁ b₁ : Fin 1 → ℝ → ℝ),
      net.initNet.sigmaB = NeuralNetwork.relu ∧
      net.initNet.sigmaTrk = NeuralNetwork.relu ∧
      net.forceNet.sigmaB = NeuralNetwork.relu ∧
      net.forceNet.sigmaTrk = NeuralNetwork.relu ∧
      (∀ j : Fin 3, j.1 < min (causalStepCount net.forceNet.h 2) 3 →
        a₀₁ (net.forceNet.nodes j) = a₀₂ (net.forceNet.nodes j)) ∧
      a₀₁ (net.forceNet.nodes 2) ≠ a₀₂ (net.forceNet.nodes 2) ∧
      net.eval (pairInitData u₀ v₀) a₀₁ a₁ b₁ 0 2 = 24 ∧
      net.einsumEval (fun _ : Fin 1 ↦ pairInitData u₀ v₀) (fun _ ↦ a₀₁)
          (fun _ ↦ a₁) (fun _ ↦ b₁) (fun _ (_ : Fin 1) ↦ 0) (fun _ (_ : Fin 1) ↦ 2) 0 0 0 =
        net.eval (pairInitData u₀ v₀) a₀₁ a₁ b₁ 0 2 ∧
      net.eval (pairInitData u₀ v₀) a₀₁ a₁ b₁ 0 2 =
        net.initPart (pairInitData u₀ v₀) 0 2 + net.forceNet.eval a₀₁ a₁ b₁ 0 2 ∧
      net.eval (pairInitData u₀ v₀) a₀₁ a₁ b₁ (0 + 1) 2 =
        net.eval (pairInitData u₀ v₀) a₀₁ a₁ b₁ 0 2 ∧
      net.eval (pairInitData u₀ v₀) a₀₁ a₁ b₁ 0 2 =
        net.eval (pairInitData u₀ v₀) a₀₂ a₁ b₁ 0 2 ∧
      net.eval (pairInitData u₀ v₀) a₀₁ a₁ b₁ 0 3 ≠
        net.eval (pairInitData u₀ v₀) a₀₂ a₁ b₁ 0 3 ∧
      (net.recursiveRollout 1 2 u₀ v₀ a₀₁ a₁ b₁ 1).1 0 = 5 ∧
      (net.recursiveRollout 1 2 u₀ v₀ a₀₁ a₁ b₁ 1).2 0 = 10 ∧
      (net.recursiveRollout 1 2 u₀ v₀ a₀₁ a₁ b₁ 2).1 0 = 16 := by
  classical
  let initNodes : Fin 2 → ℝ := ![0, 1 / 2]
  let forceNodes : Fin 3 → ℝ := fun j ↦ (j.1 : ℝ)
  let net : DeepPropNet 1 1 3 2 2 :=
    DeepPropNet.reluNet initNodes (fun _ _ _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
      1 zero_lt_one forceNodes (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 0)
      (fun _ ↦ 1) (fun _ ↦ 0)
  let u₀ : ℝ → ℝ := fun _ ↦ 1
  let v₀ : ℝ → ℝ := fun _ ↦ 1
  let a₀₁ : ℝ → ℝ := fun _ ↦ 1
  let a₀₂ : ℝ → ℝ := fun s ↦ if s ≤ (3 : ℝ) / 2 then 1 else 5
  let a₁ : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
  let b₁ : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
  have hcnt2 : causalStepCount 1 (2 : ℝ) = 2 := by simp [causalStepCount_def]
  have hcnt3 : causalStepCount 1 (3 : ℝ) = 3 := by simp [causalStepCount_def]
  have hagree : ∀ j : Fin 3, j.1 < min (causalStepCount net.forceNet.h 2) 3 →
      a₀₁ (net.forceNet.nodes j) = a₀₂ (net.forceNet.nodes j) := by
    intro j hj
    have hj_lt : j.1 < 2 := by simpa [net, hcnt2] using hj
    have hj_le : (j.1 : ℝ) ≤ (3 : ℝ) / 2 := by
      have : (j.1 : ℝ) ≤ 1 := by exact_mod_cast (by omega : j.1 ≤ 1)
      linarith
    simp [net, forceNodes, a₀₁, a₀₂, hj_le]
  rcases fourierBasisVec_one_zero_val with ⟨h00, hcos0, hsin0⟩
  rcases fourierBasisVec_one_half_val with ⟨hh0, hcosHalf, hsinHalf⟩
  have hzero_sum : ∀ (t : ℝ) (w : Fin 3 → ℝ),
      causalInputSum 1 t w forceNodes (fun _ ↦ 0) = 0 := fun _ _ ↦ by simp [causalInputSum_def]
  have hinit_u0 : ∀ i : Fin 3, net.initNet.branchNet (pairInitData u₀ v₀) i = 4 := fun i ↦ by
    simp [net, VanillaDeepONet.branchNet_apply, u₀, v₀, Fin.sum_univ_two]
    norm_num [NeuralNetwork.relu_eq_self_of_nonneg]
  have heval_formula : ∀ (uD : Fin 2 → ℝ → ℝ) (B₀ : ℝ) (t : ℝ) (K : ℕ) (ht : 0 ≤ t)
      (hB : ∀ i : Fin 3, net.initNet.branchNet uD i = B₀)
      (hfa : causalInputSum 1 t (fun _ ↦ 1) forceNodes a₀₁ = (K : ℝ)) (y : ℝ),
      net.eval uD a₀₁ a₁ b₁ y t = (B₀ + (K : ℝ)) * t *
          (fourierBasisVec 1 y 0 + fourierBasisVec 1 y 1 + fourierBasisVec 1 y 2) := by
    intro uD B₀ t K ht hB hfa y
    have htr : ∀ i : Fin 3, net.initNet.trunkNet t i = t := fun i ↦ by
      simp [net, VanillaDeepONet.trunkNet_apply, NeuralNetwork.relu_eq_self_of_nonneg ht]
    rw [DeepPropNet.eval_def]
    simp only [hB, htr, net, DeepPropNet.reluNet_forceNet, cp_reluNet_branch_eq,
      cp_reluNet_trunk_eq, a₁, b₁, one_mul, hzero_sum, hfa, add_zero,
      NeuralNetwork.relu_eq_self_of_nonneg (Nat.cast_nonneg K),
      NeuralNetwork.relu_eq_self_of_nonneg ht]
    rw [Fin.sum_univ_three]; ring
  have heval2 : net.eval (pairInitData u₀ v₀) a₀₁ a₁ b₁ 0 2 = 24 := by
    rw [heval_formula _ 4 2 2 (by norm_num) hinit_u0
      (causalInputSum_one_const_nat (by decide) hcnt2), h00, hcos0, hsin0]; norm_num
  have heval3_1 : net.eval (pairInitData u₀ v₀) a₀₁ a₁ b₁ 0 3 = 42 := by
    rw [heval_formula _ 4 3 3 (by norm_num) hinit_u0
      (causalInputSum_one_const_nat (le_refl 3) hcnt3), h00, hcos0, hsin0]; norm_num
  have heval3_2 : net.eval (pairInitData u₀ v₀) a₀₂ a₁ b₁ 0 3 = 66 := by
    have hfa : causalInputSum 1 3 (fun _ ↦ 1) forceNodes a₀₂ = 7 := by
      have hmin : min (causalStepCount 1 (3 : ℝ)) 3 = 3 := by rw [hcnt3, min_self]
      rw [causalInputSum_def]
      have heq := Fintype.sum_equiv (finCongr hmin)
        (fun j : Fin (min (causalStepCount 1 (3 : ℝ)) 3) ↦
          (1 : ℝ) * a₀₂ (forceNodes ⟨j.1, by omega⟩))
        (fun j : Fin 3 ↦ a₀₂ (forceNodes j)) fun _ ↦ by simp only [one_mul]; rfl
      rw [heq, Fin.sum_univ_three]; simp [forceNodes, a₀₂]; norm_num
    have hit3 : ∀ i : Fin 3, net.initNet.trunkNet 3 i = 3 := fun i ↦ by
      simp [net, VanillaDeepONet.trunkNet_apply]; norm_num [NeuralNetwork.relu_eq_self_of_nonneg]
    rw [DeepPropNet.eval_def]
    simp only [hinit_u0, hit3, net, DeepPropNet.reluNet_forceNet, cp_reluNet_branch_eq,
      cp_reluNet_trunk_eq, a₁, b₁, one_mul, hzero_sum, hfa, add_zero,
      NeuralNetwork.relu_eq_self_of_nonneg (by norm_num : (0 : ℝ) ≤ 7),
      NeuralNetwork.relu_eq_self_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    rw [Fin.sum_univ_three]; simp only [Fin.isValue, h00, hcos0, hsin0]; norm_num
  have hcnt_Ioo : ∀ s ∈ Set.Ioo (0 : ℝ) 1, causalStepCount 1 s = 1 := fun s hs ↦
    causalStepCount_eq_of_mem_Ioc zero_lt_one 0 (by simpa using Set.Ioo_subset_Ioc_self hs)
  have hblock0 : ∀ y s : ℝ, s ∈ Set.Ioo (0 : ℝ) 1 →
      net.blockEval 1 2 0 (DeepPropNet.blockInitData u₀ v₀) a₀₁ a₁ b₁ y s =
        5 * s * (fourierBasisVec 1 y 0 + fourierBasisVec 1 y 1 + fourierBasisVec 1 y 2) := by
    intro y s hs
    change net.eval (DeepPropNet.blockInitData u₀ v₀) a₀₁ a₁ b₁ y s = _
    rw [DeepPropNet.blockInitData_def, heval_formula _ 4 s 1 hs.1.le hinit_u0
      (causalInputSum_one_const_nat (by decide) (hcnt_Ioo s hs)) y]
    norm_num
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hst1_u : ∀ y : ℝ, (net.recursiveRollout 1 2 u₀ v₀ a₀₁ a₁ b₁ 1).1 y =
      (5 / 2) * (fourierBasisVec 1 y 0 + fourierBasisVec 1 y 1 + fourierBasisVec 1 y 2) := by
    intro y
    rw [DeepPropNet.recursiveRollout_succ, DeepPropNet.pairStep, DeepPropNet.recursiveRollout_zero]
    dsimp only
    rw [show (1 : ℝ) / (2 : ℕ) = 1 / 2 by norm_num, hblock0 y (1 / 2) hhalf_mem]; ring
  have hst1_u0 : (net.recursiveRollout 1 2 u₀ v₀ a₀₁ a₁ b₁ 1).1 0 = 5 := by
    rw [hst1_u 0, h00, hcos0, hsin0]; norm_num
  have hst1_uHalf : (net.recursiveRollout 1 2 u₀ v₀ a₀₁ a₁ b₁ 1).1 (1 / 2) = 0 := by
    rw [hst1_u (1 / 2), hh0, hcosHalf, hsinHalf]; norm_num
  have hst1_deriv : ∀ y : ℝ,
      (net.recursiveRollout 1 2 u₀ v₀ a₀₁ a₁ b₁ 1).2 y =
        5 * (fourierBasisVec 1 y 0 + fourierBasisVec 1 y 1 + fourierBasisVec 1 y 2) := by
    intro y
    rw [DeepPropNet.recursiveRollout_succ, DeepPropNet.pairStep, DeepPropNet.recursiveRollout_zero]
    dsimp only; rw [show (1 : ℝ) / (2 : ℕ) = 1 / 2 by norm_num]
    have h_ev : (fun s ↦ net.blockEval 1 2 0 (DeepPropNet.blockInitData u₀ v₀) a₀₁ a₁ b₁ y s) =ᶠ[
        𝓝 (1 / 2 : ℝ)] fun s ↦
          5 * s * (fourierBasisVec 1 y 0 + fourierBasisVec 1 y 1 + fourierBasisVec 1 y 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hhalf_mem] with s hs; exact hblock0 y s hs
    rw [h_ev.deriv_eq]
    exact (((hasDerivAt_id (1 / 2 : ℝ)).const_mul (5 : ℝ)).mul_const
      (fourierBasisVec 1 y 0 + fourierBasisVec 1 y 1 + fourierBasisVec 1 y 2)).deriv.trans
      (by ring)
  have hst1_v0 : (net.recursiveRollout 1 2 u₀ v₀ a₀₁ a₁ b₁ 1).2 0 = 10 := by
    rw [hst1_deriv 0, h00, hcos0, hsin0]; norm_num
  have hst1_vHalf : (net.recursiveRollout 1 2 u₀ v₀ a₀₁ a₁ b₁ 1).2 (1 / 2) = 0 := by
    rw [hst1_deriv (1 / 2), hh0, hcosHalf, hsinHalf]; norm_num
  have hst2_u0 : (net.recursiveRollout 1 2 u₀ v₀ a₀₁ a₁ b₁ 2).1 0 = 16 := by
    rw [DeepPropNet.recursiveRollout_succ, DeepPropNet.pairStep]
    dsimp only; rw [show (1 : ℝ) / (2 : ℕ) = 1 / 2 by norm_num]
    have hinit1 : ∀ i : Fin 3, net.initNet.branchNet
        (DeepPropNet.blockInitData (net.recursiveRollout 1 2 u₀ v₀ a₀₁ a₁ b₁ 1).1
          (net.recursiveRollout 1 2 u₀ v₀ a₀₁ a₁ b₁ 1).2) i = 15 := fun i ↦ by
      rw [VanillaDeepONet.branchNet_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [net, DeepPropNet.reluNet_initNet, VanillaDeepONet.reluNet,
        DeepPropNet.blockInitData_zero, DeepPropNet.blockInitData_one, initNodes, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hst1_u0, hst1_uHalf, hst1_v0, hst1_vHalf, one_mul, add_zero]
      norm_num [NeuralNetwork.relu_eq_self_of_nonneg]
    change net.eval (DeepPropNet.blockInitData
        (net.recursiveRollout 1 2 u₀ v₀ a₀₁ a₁ b₁ 1).1
        (net.recursiveRollout 1 2 u₀ v₀ a₀₁ a₁ b₁ 1).2) a₀₁ a₁ b₁ 0 (1 / 2) = 16
    rw [heval_formula _ 15 (1 / 2) 1 (by norm_num) hinit1
        (causalInputSum_one_const_nat (by decide) (hcnt_Ioo (1 / 2) hhalf_mem)) 0,
      h00, hcos0, hsin0]
    norm_num
  refine ⟨net, u₀, v₀, a₀₁, a₀₂, a₁, b₁, rfl, rfl, rfl, rfl, hagree, ?_, heval2, ?_, ?_, ?_, ?_,
    ?_, hst1_u0, hst1_v0, hst2_u0⟩
  · simp [net, forceNodes, a₀₁, a₀₂]; norm_num
  · exact net.einsumEval_eq_eval _ _ _ _ _ _ 0 0 0
  · exact net.eval_eq_initPart_add_forcePart (pairInitData u₀ v₀) a₀₁ a₁ b₁ 0 2
  · exact net.eval_periodic_x (pairInitData u₀ v₀) a₀₁ a₁ b₁ 0 2
  · exact net.eval_eq_of_eq_prefix (pairInitData u₀ v₀) 0 2 hagree fun _ _ _ ↦ ⟨rfl, rfl⟩
  · rw [heval3_1, heval3_2]; norm_num

/-- Concrete nontrivial witness for scalar-state (`K = 1`) recursive `DeepPropNet` rollout and its
Euclidean grid Lipschitz constant `net.scalarGridLipConst`. -/
theorem exists_deepPropNet_scalar_nontrivial :
    ∃ (net : DeepPropNet 1 1 3 1 1) (u₀ : ℝ → ℝ) (a₀ : ℝ → ℝ) (a b : Fin 1 → ℝ → ℝ),
      net.scalarRecursiveRollout 1 2 u₀ a₀ a b 1 0 = 3 ∧
      net.scalarRecursiveRollout 1 2 u₀ a₀ a b 2 0 = 4 ∧
      0 < net.scalarGridLipConst 1 2 1 := by
  let net : DeepPropNet 1 1 3 1 1 :=
    DeepPropNet.reluNet (fun _ ↦ 0) (fun _ _ _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
      1 zero_lt_one (fun j ↦ (j.1 : ℝ)) (fun _ _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
      (fun _ ↦ 1) (fun _ ↦ 0)
  let u₀ : ℝ → ℝ := fun _ ↦ 2
  let a₀ : ℝ → ℝ := fun _ ↦ 1
  let a : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
  let b : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
  have hcnt : causalStepCount 1 (1 / 2 : ℝ) = 1 :=
    causalStepCount_eq_of_mem_Ioc zero_lt_one 0 ⟨by norm_num, by norm_num⟩
  have hsum := causalInputSum_one_const_nat (by decide) hcnt
  rcases fourierBasisVec_one_zero_val with ⟨h00, hcos0, hsin0⟩
  have hit : ∀ i : Fin 3, net.initNet.trunkNet (1 / 2) i = 1 / 2 := fun i ↦ by
    simp [net, VanillaDeepONet.trunkNet_apply]; norm_num [NeuralNetwork.relu_eq_self_of_nonneg]
  have hstep : ∀ (k : ℕ) (u : ℝ → ℝ), 0 ≤ u 0 → net.scalarStep 1 2 a₀ a b k u 0 = u 0 + 1 := by
    intro k u hu
    have hinit : ∀ i : Fin 3, net.initNet.branchNet (scalarInitData u) i = u 0 := fun i ↦ by
      simp [net, VanillaDeepONet.branchNet_apply, NeuralNetwork.relu_eq_self_of_nonneg hu]
    rw [DeepPropNet.scalarStep, DeepPropNet.blockEval_def, DeepPropNet.eval_def,
      show (1 : ℝ) / (2 : ℕ) = 1 / 2 by norm_num]
    simp_rw [hinit, hit]
    simp only [net, DeepPropNet.reluNet_forceNet, cp_reluNet_branch_eq, cp_reluNet_trunk_eq, a, b]
    rw [show causalInputSum 1 (1 / 2) (fun _ ↦ 0) (fun j : Fin 3 ↦ (j.1 : ℝ)) (fun _ ↦ 0) = 0 by
        simp [causalInputSum_def],
      show causalInputSum 1 (1 / 2) (fun _ ↦ 1) (fun j : Fin 3 ↦ (j.1 : ℝ))
          (fun τ ↦ a₀ (timeNode 1 2 k + τ)) = 1 by simpa [a₀] using hsum]
    norm_num [NeuralNetwork.relu_eq_self_of_nonneg]
    rw [Fin.sum_univ_three]; simp only [Fin.isValue, h00, hcos0, hsin0]; ring
  have h1 : net.scalarRecursiveRollout 1 2 u₀ a₀ a b 1 0 = 3 := by
    rw [DeepPropNet.scalarRecursiveRollout_succ, DeepPropNet.scalarRecursiveRollout_zero,
      hstep 0 u₀ (by norm_num)]; norm_num [u₀]
  have h2 : net.scalarRecursiveRollout 1 2 u₀ a₀ a b 2 0 = 4 := by
    rw [DeepPropNet.scalarRecursiveRollout_succ, hstep 1 _ (by rw [h1]; norm_num), h1]; norm_num
  have hlip : 0 < net.scalarGridLipConst 1 2 1 := by
    rw [DeepPropNet.scalarGridLipConst, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, show (1 : ℝ) / (2 : ℕ) = 1 / 2 by norm_num]
    simp_rw [hit]
    simp only [net, DeepPropNet.reluNet_initNet, VanillaDeepONet.reluNet_nodes,
      VanillaDeepONet.reluNet_xi]
    rw [Fin.sum_univ_three]; simp only [Fin.isValue, h00, hcos0, hsin0]
    have hnorm : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ = 1 := by
      rw [PiLp.norm_eq_of_L2]; simp
    norm_num [hnorm]
  exact ⟨net, u₀, a₀, a, b, h1, h2, hlip⟩

/-- Concrete non-vacuity witness for `wave_recursive_vs_deepPropNet_grid_error_bound` on the
inhomogeneous wave equation `\partial_{tt} u - \partial_{xx} u = 1` (`c = 1`, `T = 1`, `Nb = 2`,
`n = 2`) with zero initial data `(0, 0)` and exact solution `u(x, t) = (1 / 2) * t ^ 2`. -/
theorem exists_wave_recursive_vs_deepPropNet_grid_error_witness :
    ∃ (net : DeepPropNet 1 1 3 2 1) (L ε : ℝ),
      0 ≤ L ∧ 0 < ε ∧
      (∀ k < 2,
        dist (DeepPropNet.sampleGridPair net.initNet.nodes
            (waveBlockStep 1 (fun _ _ ↦ 1) 1 2 k
              (net.recursiveRollout 1 2 0 0 (fun _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) k)))
          (DeepPropNet.sampleGridPair net.initNet.nodes
            (waveBlockStep 1 (fun _ _ ↦ 1) 1 2 k
              (recursiveWaveState 1 0 0 (fun _ _ ↦ 1) (1 / 2) k))) ≤
        L * dist
          (DeepPropNet.sampleGridPair net.initNet.nodes
            (net.recursiveRollout 1 2 0 0 (fun _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) k))
          (DeepPropNet.sampleGridPair net.initNet.nodes
            (recursiveWaveState 1 0 0 (fun _ _ ↦ 1) (1 / 2) k))) ∧
      (∀ k < 2,
        dist (DeepPropNet.sampleGridPair net.initNet.nodes
            (net.recursiveRollout 1 2 0 0 (fun _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (k + 1)))
          (DeepPropNet.sampleGridPair net.initNet.nodes
            (waveBlockStep 1 (fun _ _ ↦ 1) 1 2 k
              (net.recursiveRollout 1 2 0 0 (fun _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) k))) ≤ ε) ∧
      dist (DeepPropNet.sampleGridPair net.initNet.nodes
          (net.recursiveRollout 1 2 0 0 (fun _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 2))
        (DeepPropNet.sampleGridPair net.initNet.nodes
          (recursiveWaveState 1 0 0 (fun _ _ ↦ 1) (1 / 2) 2)) ≤
        ε * ∑ j ∈ Finset.range 2, L ^ j := by
  let net : DeepPropNet 1 1 3 2 1 :=
    DeepPropNet.reluNet (fun _ ↦ 0) (fun _ _ _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
      1 zero_lt_one (fun j ↦ (j.1 : ℝ)) (fun _ _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
      (fun _ ↦ 1) (fun _ ↦ 0)
  let a₀ : ℝ → ℝ := fun _ ↦ 1
  let a : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
  let b : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
  let f : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let netR := net.recursiveRollout 1 2 0 0 a₀ a b
  let waveR := recursiveWaveState 1 0 0 f (1 / 2)
  let g := DeepPropNet.sampleGridPair net.initNet.nodes
  let e0 := dist (g (netR 1)) (g (waveBlockStep 1 f 1 2 0 (netR 0)))
  let e1 := dist (g (netR 2)) (g (waveBlockStep 1 f 1 2 1 (netR 1)))
  let d1 := dist (g (netR 1)) (g (waveR 1))
  let w1 := dist (g (waveBlockStep 1 f 1 2 1 (netR 1))) (g (waveBlockStep 1 f 1 2 1 (waveR 1)))
  have hnet0 : netR 0 = waveR 0 := rfl
  have hnet1_u : (netR 1).1 0 = 1 := by
    have hcnt : causalStepCount 1 (1 / 2 : ℝ) = 1 :=
      causalStepCount_eq_of_mem_Ioc zero_lt_one 0 ⟨by norm_num, by norm_num⟩
    have hsum := causalInputSum_one_const_nat (by decide) hcnt
    have hinit0 : ∀ i : Fin 3, net.initNet.branchNet (DeepPropNet.blockInitData 0 0) i = 0 :=
      fun i ↦ by simp [net, VanillaDeepONet.branchNet_apply]
    rcases fourierBasisVec_one_zero_val with ⟨h00, hcos0, hsin0⟩
    rw [show netR 1 = net.pairStep 1 2 a₀ a b 0 (0, 0) from rfl, DeepPropNet.pairStep]; dsimp only
    rw [show (1 : ℝ) / (2 : ℕ) = 1 / 2 by norm_num, DeepPropNet.blockEval_def,
      DeepPropNet.eval_def]
    simp_rw [hinit0]
    simp only [zero_mul, zero_add, net, DeepPropNet.reluNet_forceNet, cp_reluNet_branch_eq,
      cp_reluNet_trunk_eq, a, b]
    rw [show causalInputSum 1 (1 / 2) (fun _ ↦ 0) (fun j : Fin 3 ↦ (j.1 : ℝ)) (fun _ ↦ 0) = 0 by
        simp [causalInputSum_def],
      show causalInputSum 1 (1 / 2) (fun _ ↦ 1) (fun j : Fin 3 ↦ (j.1 : ℝ))
          (fun τ ↦ a₀ (timeNode 1 2 0 + τ)) = 1 by simpa [timeNode_zero] using hsum]
    norm_num [NeuralNetwork.relu_eq_self_of_nonneg]
    rw [Fin.sum_univ_three]; simp only [Fin.isValue, h00, hcos0, hsin0]; norm_num
  have hwave1_u : (waveR 1).1 0 = 1 / 8 := by
    have h := (wavePropagator_poly_witness zero_lt_one (1 / 2) 1 0 0).2
    change (recursiveWaveState 1 0 0 (fun _ _ ↦ 1) (1 / 2) 1).1 0 = 1 / 8
    rw [h]; norm_num
  have hd1_pos : 0 < d1 := by
    have hne : (g (netR 1)).1 0 ≠ (g (waveR 1)).1 0 := by
      simp only [g, DeepPropNet.sampleGridPair_fst, DeepPropNet.sampleGridVec_apply, net,
        DeepPropNet.reluNet_initNet, VanillaDeepONet.reluNet_nodes]
      rw [hnet1_u, hwave1_u]; norm_num
    exact dist_pos.mpr fun heq ↦ hne (congrArg (fun p ↦ p.1 0) heq)
  let L : ℝ := w1 / d1
  let ε : ℝ := max e0 e1 + 1
  have hL : 0 ≤ L := div_nonneg dist_nonneg hd1_pos.le
  have hε : 0 < ε := by have hm : 0 ≤ max e0 e1 := le_max_of_le_left dist_nonneg; linarith
  have hLip : ∀ k < 2, dist (g (waveBlockStep 1 f 1 2 k (netR k)))
      (g (waveBlockStep 1 f 1 2 k (waveR k))) ≤ L * dist (g (netR k)) (g (waveR k)) := by
    intro k hk; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp [hnet0]
    · simp only [L, w1, d1]; rw [div_mul_cancel₀ _ hd1_pos.ne']
  have hErr : ∀ k < 2,
      dist (g (netR (k + 1))) (g (waveBlockStep 1 f 1 2 k (netR k))) ≤ ε := by
    intro k hk; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact (le_max_left e0 e1).trans (by linarith)
    · exact (le_max_right e0 e1).trans (by linarith)
  refine ⟨net, L, ε, hL, hε, hLip, hErr, ?_⟩
  simpa [netR, waveR, f, a₀, a, b, show (1 : ℝ) / (2 : ℕ) = 1 / 2 by norm_num] using
    wave_recursive_vs_deepPropNet_grid_error_bound net 1 1 2 0 0 f a₀ a b hL 2 hLip hErr

end RecursiveDeepPropNet

end Papers.arxiv_2202_13429

