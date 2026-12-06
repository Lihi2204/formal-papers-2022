module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengyuan Lee, Guanding Yu, Huaiyu Dai,
   "Privacy-Preserving Decentralized Inference with Graph Neural Networks in Wireless Networks",
   arXiv:2208.06963 (v1), https://arxiv.org/abs/2208.06963. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions for Privacy-Preserving Decentralized GNN Inference

This module defines the mathematical objects of Lee, Yu, and Dai, *Privacy-Preserving
Decentralized Inference with Graph Neural Networks in Wireless Networks* (`arXiv:2208.06963v1`):

1. **Graph Neural Networks (`Section 2.1`, `Section 3.2`)**: `GNNLayer` and `WirelessGNN` on a
   finite graph `G : Digraph V` (directed or undirected, embedding `SimpleGraph V` via
   `simpleGraphToDigraph`), with sum-aggregated neighborhood message passing (`aggMessage`,
   `hiddenState`) and unit-norm first-layer message map `fM1Norm`.
2. **Client-Level Graph Adjacency (`Section 2.2`)**: `ClientAdjacent`, where two node-feature
   assignments differ on at most one vertex.
3. **Wireless Communication Model (`Section 3.3`, `Section 4.1`)**: `WirelessNetwork` with
   slow-fading complex channel gains `g u v`, power budgets `P u`, noise variances `σSq v`,
   target privacy budgets `εStar v`, and LDP failure probability `δ ∈ (0, 1]`, together with
   received link powers, AirComp phase-aligned signals (`aircompSubsequentSignal`,
   `aircompOptimalGamma`, `aircompFirstSignal`), signal-to-noise ratio `aircompSNR`, privacy
   guarantee `aircompPrivacyBudget`, and the signal-design feasibility predicates
   `AircompFeasible` and `AircompReformulatedFeasible`.

## Main declarations

- `Papers.arxiv_2208_06963.inNeighborFinset`, `Papers.arxiv_2208_06963.simpleGraphToDigraph`:
  incoming neighbor set $N(v) = \{u \in V \mid (u, v) \in \mathcal{E}\}$ on a `Digraph V` and
  canonical embedding of `SimpleGraph V` into `Digraph V`.
- `Papers.arxiv_2208_06963.GNNLayer`, `Papers.arxiv_2208_06963.WirelessGNN`,
  `Papers.arxiv_2208_06963.aggMessage`, `Papers.arxiv_2208_06963.hiddenState`:
  decentralized $K$-layer GNN inference operations.
- `Papers.arxiv_2208_06963.ClientAdjacent`: single-node feature adjacency for client-level LDP.
- `Papers.arxiv_2208_06963.WirelessNetwork`, `Papers.arxiv_2208_06963.receivedPower`,
  `Papers.arxiv_2208_06963.minNeighborPower`, `Papers.arxiv_2208_06963.sumNeighborPower`:
  wireless multiple-access network parameters and neighbor link powers.
- `Papers.arxiv_2208_06963.realVecToComplex`,
  `Papers.arxiv_2208_06963.complexToRealVec`,
  `Papers.arxiv_2208_06963.unprotectedSignal`,
  `Papers.arxiv_2208_06963.aircompSubsequentSignal`,
  `Papers.arxiv_2208_06963.aircompOptimalGamma`,
  `Papers.arxiv_2208_06963.aircompFirstSignal`,
  `Papers.arxiv_2208_06963.aircompReceivedFirstMean`,
  `Papers.arxiv_2208_06963.aircompNoiseVariance`,
  `Papers.arxiv_2208_06963.aircompSNR`,
  `Papers.arxiv_2208_06963.aircompPrivacyBudget`:
  complex baseband embeddings, AirComp/unprotected signaling waveforms, SNR, and privacy budget.
- `Papers.arxiv_2208_06963.AircompFeasible`,
  `Papers.arxiv_2208_06963.AircompReformulatedFeasible`:
  constraints of the original and reformulated AirComp signal-design optimization problems.

## Source correspondence

From `main.tex` (`arXiv:2208.06963v1`):

- `Section 2.1`, `Section 3.2` (`(1)`, `(2)`, `(3)`):
  `GNNLayer`, `WirelessGNN`, `aggMessage`, `hiddenState`.
- `Section 2.2` (`main.tex:190`): `ClientAdjacent`.
- `Section 3.2` (`main.tex:240`), `Section 4.1.1` (`(4)`, `(5)`, `(6)`):
  `unprotectedSignal`, `phaseFactor`, `aircompSubsequentSignal`, `aircompOptimalGamma`.
- `Section 4.1.2` (`(7)`, `(8)`, `(9)`, `(10)`):
  `aircompFirstSignal`, `aircompReceivedFirstMean`, `aircompNoiseVariance`, `aircompSNR`.
- `Section 4.1.2` (`(11)`), `Section 4.2` (`(12)`, `(13)`):
  `aircompPrivacyBudget`, `AircompFeasible`, `AircompReformulatedFeasible`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2208_06963

/-! ### 0. Directed Graph Neighborhoods and Undirected Embedding -/

/-- Finite set of incoming neighbors $N(v) = \{u \in V \mid (u, v) \in \mathcal{E}\}$ of node $v$
in a directed graph `G : Digraph V`. -/
@[expose] def inNeighborFinset {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u ↦ G.Adj u v)

@[simp] lemma mem_inNeighborFinset {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (v u : V) :
    u ∈ inNeighborFinset G v ↔ G.Adj u v := by
  simp [inNeighborFinset]

/-- Embed an undirected `SimpleGraph V` as a symmetric loopless `Digraph V`. -/
@[expose] def simpleGraphToDigraph {V : Type*} (G : SimpleGraph V) : Digraph V where
  Adj := G.Adj

instance instDecidableRelSimpleGraphToDigraph {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (simpleGraphToDigraph G).Adj :=
  inferInstanceAs (DecidableRel G.Adj)

@[simp] lemma simpleGraphToDigraph_adj {V : Type*} (G : SimpleGraph V) (u v : V) :
    (simpleGraphToDigraph G).Adj u v ↔ G.Adj u v := Iff.rfl

lemma inNeighborFinset_simpleGraphToDigraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    inNeighborFinset (simpleGraphToDigraph G) v = G.neighborFinset v := by
  ext u
  simp [SimpleGraph.adj_comm]

/-! ### 1. Graph Neural Network Decentralized Inference -/

/-- One message-passing layer of a Graph Neural Network with edge-feature dimension `dEdge`
and hidden-state dimension `dHidden`. -/
structure GNNLayer (dEdge dHidden : ℕ) where
  /-- Local message function $f_M^{(k)}(h_u^{(k-1)}, e_{vu})$. -/
  fM : EuclideanSpace ℝ (Fin dHidden) → EuclideanSpace ℝ (Fin dEdge) →
    EuclideanSpace ℝ (Fin dHidden)
  /-- Local update function $f_U^{(k)}(h_v^{(k-1)}, \hat{h}_v^{(k)})$. -/
  fU : EuclideanSpace ℝ (Fin dHidden) → EuclideanSpace ℝ (Fin dHidden) →
    EuclideanSpace ℝ (Fin dHidden)

/-- A $K$-layer Graph Neural Network on a finite graph `G : Digraph V` with edge features
`edgeFeat v u` and a normalized first-layer message map `fM1Norm` satisfying
$\|\check{f}_M^{(1)}(x_u, e_{vu})\|_2 = 1$. -/
structure WirelessGNN {V : Type*} (G : Digraph V) (K dNode dEdge dHidden : ℕ) where
  /-- Layer-wise message and update maps for layers $1, \dots, K$. -/
  layers : Fin K → GNNLayer dEdge dHidden
  /-- Edge features $e_{vu}$ for pairs $(v, u)$. -/
  edgeFeat : V → V → EuclideanSpace ℝ (Fin dEdge)
  /-- Normalized first-layer message $\check{f}_M^{(1)}(h_u^{(0)}, e_{vu})$. -/
  fM1Norm : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dEdge) →
    EuclideanSpace ℝ (Fin dHidden)
  /-- Unit-norm condition $\|\check{f}_M^{(1)}(x, e)\|_2 = 1$. -/
  hNorm : ∀ (x : EuclideanSpace ℝ (Fin dNode)) (ef : EuclideanSpace ℝ (Fin dEdge)),
    ‖fM1Norm x ef‖ = 1

section GNNRecursion

variable {V : Type*} [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
  {K dNode dEdge dHidden : ℕ}

/-- Hidden state $h_v^{(k)}$ of node $v$ at layer $k \le K$ under sum aggregation, initialized at
$h_v^{(0)} = \mathrm{embed}(x_v)$ (allowing `embed = id` when `dNode = dHidden`, or zero-padding
when `dNode ≤ dHidden`, to embed initial node features into the shared layer dimension). -/
@[expose] def hiddenState (gnn : WirelessGNN G K dNode dEdge dHidden)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (x : V → EuclideanSpace ℝ (Fin dNode)) : ℕ → V → EuclideanSpace ℝ (Fin dHidden)
  | 0, v => embed (x v)
  | k + 1, v =>
      if hk : k < K then
        let L := gnn.layers ⟨k, hk⟩
        let hPrev := hiddenState gnn embed x k
        L.fU (hPrev v) (∑ u ∈ inNeighborFinset G v, L.fM (hPrev u) (gnn.edgeFeat v u))
      else
        hiddenState gnn embed x k v

/-- Aggregated neighborhood message $\hat{h}_v^{(k+1)} = \sum_{u \in N(v)}
f_M^{(k+1)}(h_u^{(k)}, e_{vu})$ for $k < K$. -/
@[expose] def aggMessage (gnn : WirelessGNN G K dNode dEdge dHidden)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (x : V → EuclideanSpace ℝ (Fin dNode)) (k : Fin K) (v : V) :
    EuclideanSpace ℝ (Fin dHidden) :=
  ∑ u ∈ inNeighborFinset G v,
    (gnn.layers k).fM (hiddenState gnn embed x k.1 u) (gnn.edgeFeat v u)

@[simp] lemma hiddenState_zero (gnn : WirelessGNN G K dNode dEdge dHidden)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (x : V → EuclideanSpace ℝ (Fin dNode)) (v : V) :
    hiddenState gnn embed x 0 v = embed (x v) := rfl

lemma aggMessage_def (gnn : WirelessGNN G K dNode dEdge dHidden)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (x : V → EuclideanSpace ℝ (Fin dNode)) (k : Fin K) (v : V) :
    aggMessage gnn embed x k v =
      ∑ u ∈ inNeighborFinset G v,
        (gnn.layers k).fM (hiddenState gnn embed x k.1 u) (gnn.edgeFeat v u) := rfl

lemma hiddenState_succ_of_lt (gnn : WirelessGNN G K dNode dEdge dHidden)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (x : V → EuclideanSpace ℝ (Fin dNode)) {k : ℕ} (hk : k < K) (v : V) :
    hiddenState gnn embed x (k + 1) v =
      (gnn.layers ⟨k, hk⟩).fU (hiddenState gnn embed x k v)
        (aggMessage gnn embed x ⟨k, hk⟩ v) := by
  rw [hiddenState]
  simp only [hk, ↓reduceDIte, aggMessage_def gnn]

end GNNRecursion

/-! ### 2. Client-Level Graph Feature Adjacency -/

/-- Client-level adjacency of node-feature assignments on `V`: two assignments `x, x' : V → α`
are neighboring if they differ on at most one vertex $u_0 \in V$. -/
@[expose] def ClientAdjacent {V α : Type*} (x x' : V → α) : Prop :=
  ∃ u₀ : V, ∀ u : V, u ≠ u₀ → x u = x' u

lemma clientAdjacent_def {V α : Type*} (x x' : V → α) :
    ClientAdjacent x x' = (∃ u₀ : V, ∀ u : V, u ≠ u₀ → x u = x' u) := rfl

@[simp] lemma clientAdjacent_iff {V α : Type*} (x x' : V → α) :
    ClientAdjacent x x' ↔ ∃ u₀ : V, ∀ u : V, u ≠ u₀ → x u = x' u := Iff.rfl

lemma ClientAdjacent.symm {V α : Type*} {x x' : V → α} (h : ClientAdjacent x x') :
    ClientAdjacent x' x := by
  rcases h with ⟨u₀, hu⟩
  exact ⟨u₀, fun u hne ↦ (hu u hne).symm⟩

lemma clientAdjacent_refl {V α : Type*} [Nonempty V] (x : V → α) : ClientAdjacent x x := by
  rcases ‹Nonempty V› with ⟨_⟩
  exact ⟨‹Nonempty V›.some, fun _ _ ↦ rfl⟩

lemma clientAdjacent_update {V α : Type*} [DecidableEq V] (x : V → α) (u₀ : V) (val : α) :
    ClientAdjacent x (Function.update x u₀ val) :=
  ⟨u₀, fun _ hne ↦ (Function.update_of_ne hne val x).symm⟩

/-! ### 3. Wireless Multiple-Access Network and AirComp Signaling -/

/-- Single-antenna slow-fading wireless network parameters over graph `G : Digraph V`,
including complex channel coefficients $g_{uv}$, maximum transmit powers $P_u$, receiver noise
variances $\sigma_v^2$, target privacy budgets $\varepsilon_v^*$, and failure probability
$\delta \in (0, 1]$. -/
structure WirelessNetwork {V : Type*} (G : Digraph V) where
  /-- Complex channel coefficient $g_{uv}$ from node $u$ to node $v$. -/
  g : V → V → ℂ
  /-- Maximum transmit power $P_u > 0$ of node $u$. -/
  P : V → ℝ
  /-- Receiver noise variance $\sigma_v^2 > 0$ at node $v$. -/
  σSq : V → ℝ
  /-- Target privacy budget $\varepsilon_v^* > 0$ at node $v$. -/
  εStar : V → ℝ
  /-- Differential privacy failure probability $\delta \in (0, 1]$. -/
  δ : ℝ
  /-- Positivity of maximum transmit powers. -/
  hP : ∀ u, 0 < P u
  /-- Non-vanishing channel coefficients along graph edges. -/
  hg : ∀ u v, G.Adj u v → g u v ≠ 0
  /-- Positivity of receiver noise variances. -/
  hσ : ∀ v, 0 < σSq v
  /-- Positivity of target privacy budgets. -/
  hε : ∀ v, 0 < εStar v
  /-- Positivity of $\delta$. -/
  hδ_pos : 0 < δ
  /-- Upper bound $\delta \le 1$. -/
  hδ_le : δ ≤ 1

section NetworkBasic

variable {V : Type*} {G : Digraph V}

/-- Maximum received link power $|g_{uv}|^2 P_u$ from neighbor $u$ to receiver $v$. -/
@[expose] def receivedPower (net : WirelessNetwork G) (u v : V) : ℝ :=
  ‖net.g u v‖ ^ 2 * net.P u

lemma receivedPower_def (net : WirelessNetwork G) (u v : V) :
    receivedPower net u v = ‖net.g u v‖ ^ 2 * net.P u := rfl

lemma receivedPower_pos (net : WirelessNetwork G) {u v : V} (huv : G.Adj u v) :
    0 < receivedPower net u v :=
  mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (net.hg u v huv))) (net.hP u)

lemma receivedPower_nonneg (net : WirelessNetwork G) (u v : V) :
    0 ≤ receivedPower net u v :=
  mul_nonneg (sq_nonneg _) (net.hP u).le

/-- Complex phase-cancellation factor $e^{-j \varphi_{uv}}$ where $\varphi_{uv} = \arg(g_{uv})$. -/
@[expose] def phaseFactor (z : ℂ) : ℂ :=
  Complex.exp (-(Complex.arg z : ℂ) * Complex.I)

lemma phaseFactor_def (z : ℂ) :
    phaseFactor z = Complex.exp (-(Complex.arg z : ℂ) * Complex.I) := rfl

/-- Canonical real-to-complex coordinate embedding from `EuclideanSpace ℝ (Fin d)` into
`EuclideanSpace ℂ (Fin d)`. -/
@[expose] def realVecToComplex {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (x i : ℂ)

lemma realVecToComplex_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    realVecToComplex x = WithLp.toLp 2 fun i ↦ (x i : ℂ) := rfl

/-- Coordinatewise real-part projection from `EuclideanSpace ℂ (Fin d)` to
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] def complexToRealVec {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (z i).re

lemma complexToRealVec_def {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) :
    complexToRealVec z = WithLp.toLp 2 fun i ↦ (z i).re := rfl

@[simp] lemma complexToRealVec_realVecToComplex {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) :
    complexToRealVec (realVecToComplex x) = x := by
  ext i
  simp [complexToRealVec_def, realVecToComplex_def]

@[simp] lemma realVecToComplex_add {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) :
    realVecToComplex (x + y) = realVecToComplex x + realVecToComplex y := by
  ext i
  simp [realVecToComplex_def]

@[simp] lemma complexToRealVec_add {d : ℕ}
    (z w : EuclideanSpace ℂ (Fin d)) :
    complexToRealVec (z + w) = complexToRealVec z + complexToRealVec w := by
  ext i
  simp [complexToRealVec_def]

lemma realVecToComplex_smul {d : ℕ} (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    realVecToComplex (r • x) = (r : ℂ) • realVecToComplex x := by
  ext i
  simp [realVecToComplex_def]

lemma realVecToComplex_sum {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) :
    realVecToComplex (∑ i ∈ s, f i) = ∑ i ∈ s, realVecToComplex (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      ext j
      simp [realVecToComplex_def]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, realVecToComplex_add, ih]

lemma complexToRealVec_smul_real {d : ℕ} (r : ℝ)
    (z : EuclideanSpace ℂ (Fin d)) :
    complexToRealVec ((r : ℂ) • z) = r • complexToRealVec z := by
  ext i
  simp [complexToRealVec_def]

lemma complexToRealVec_sum {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℂ (Fin d)) :
    complexToRealVec (∑ i ∈ s, f i) = ∑ i ∈ s, complexToRealVec (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      ext j
      simp [complexToRealVec_def]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, complexToRealVec_add, ih]

/-- Unprotected transmitting signal $\bm{w}_{uv}^{(k)} = \sqrt{P_u}
f_M^{(k)}(h_u^{(k-1)}, e_{vu}) \in \mathbb{C}^{d_{\text{hidden}}}$ from neighbor $u$
(`main.tex:240`). -/
@[expose] def unprotectedSignal {dHidden : ℕ} (net : WirelessNetwork G) (u : V)
    (msg : EuclideanSpace ℝ (Fin dHidden)) : EuclideanSpace ℂ (Fin dHidden) :=
  realVecToComplex (Real.sqrt (net.P u) • msg)

lemma unprotectedSignal_def {dHidden : ℕ} (net : WirelessNetwork G) (u : V)
    (msg : EuclideanSpace ℝ (Fin dHidden)) :
    unprotectedSignal net u msg = realVecToComplex (Real.sqrt (net.P u) • msg) := rfl

/-- Privacy-preserving AirComp transmitting signal for the last $K - 1$ iterations ($k \ge 2$):
$\tilde{\bm{w}}_{uv}^{(k)} = e^{-j \varphi_{uv}} \sqrt{\gamma_{uv} P_u}
f_M^{(k)}(h_u^{(k-1)}, e_{vu}) \in \mathbb{C}^{d_{\text{hidden}}}$ (`(4)`). -/
@[expose] def aircompSubsequentSignal {dHidden : ℕ} (net : WirelessNetwork G) (γ : V → ℝ)
    (u v : V) (msg : EuclideanSpace ℝ (Fin dHidden)) : EuclideanSpace ℂ (Fin dHidden) :=
  phaseFactor (net.g u v) • realVecToComplex (Real.sqrt (γ u * net.P u) • msg)

lemma aircompSubsequentSignal_def {dHidden : ℕ} (net : WirelessNetwork G) (γ : V → ℝ)
    (u v : V) (msg : EuclideanSpace ℝ (Fin dHidden)) :
    aircompSubsequentSignal net γ u v msg =
      phaseFactor (net.g u v) • realVecToComplex (Real.sqrt (γ u * net.P u) • msg) := rfl

lemma aircompSubsequentSignal_eq_phaseFactor_smul_unprotected {dHidden : ℕ}
    (net : WirelessNetwork G) {γ : V → ℝ} {u : V} (v : V) (hγ : 0 ≤ γ u)
    (msg : EuclideanSpace ℝ (Fin dHidden)) :
    aircompSubsequentSignal net γ u v msg =
      (phaseFactor (net.g u v) * (Real.sqrt (γ u) : ℂ)) •
        unprotectedSignal net u msg := by
  rw [aircompSubsequentSignal_def, unprotectedSignal_def, Real.sqrt_mul hγ,
    mul_smul, realVecToComplex_smul, realVecToComplex_smul, smul_smul]

/-- First-iteration privacy-preserving AirComp transmitting signal from neighbor $u$ to $v$:
$\tilde{\bm{w}}_{uv}^{(1)} = e^{-j \varphi_{uv}} [\sqrt{\alpha_{uv} P_u}
\check{f}_M^{(1)}(h_u^{(0)}, e_{vu}) + \sqrt{\beta_{uv} P_u} \bm{m}_{uv}] \in
\mathbb{C}^{d_{\text{hidden}}}$ (`(7)`). -/
@[expose] def aircompFirstSignal {dHidden : ℕ} (net : WirelessNetwork G) (α β : V → ℝ)
    (u v : V) (normMsg noise : EuclideanSpace ℝ (Fin dHidden)) :
    EuclideanSpace ℂ (Fin dHidden) :=
  phaseFactor (net.g u v) • realVecToComplex
    (Real.sqrt (α u * net.P u) • normMsg + Real.sqrt (β u * net.P u) • noise)

lemma aircompFirstSignal_def {dHidden : ℕ} (net : WirelessNetwork G) (α β : V → ℝ)
    (u v : V) (normMsg noise : EuclideanSpace ℝ (Fin dHidden)) :
    aircompFirstSignal net α β u v normMsg noise =
      phaseFactor (net.g u v) • realVecToComplex
        (Real.sqrt (α u * net.P u) • normMsg + Real.sqrt (β u * net.P u) • noise) := rfl

/-- Dwork--Roth Gaussian mechanism calibration factor $\sqrt{2 \ln(1.25 / \delta)}$. -/
@[expose] def privacyLogFactor (δ : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log (1.25 / δ))

lemma privacyLogFactor_def (δ : ℝ) :
    privacyLogFactor δ = Real.sqrt (2 * Real.log (1.25 / δ)) := rfl

lemma privacyLogFactor_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < privacyLogFactor δ := by
  rw [privacyLogFactor_def, Real.sqrt_pos]
  have hratio : 1 < 1.25 / δ := (one_lt_div hδ0).mpr (by linarith)
  exact mul_pos zero_lt_two (Real.log_pos hratio)

lemma privacyLogFactor_sq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    privacyLogFactor δ ^ 2 = 2 * Real.log (1.25 / δ) := by
  rw [privacyLogFactor_def, Real.sq_sqrt]
  exact mul_nonneg zero_le_two (Real.log_nonneg ((one_lt_div hδ0).mpr (by linarith)).le)

end NetworkBasic

section NetworkNeighbors

variable {V : Type*} [Fintype V] {G : Digraph V} [DecidableRel G.Adj]

/-- Worst-case neighbor received power $\min_{u \in N(v)} |g_{uv}|^2 P_u$ at receiver $v$
when $N(v)$ is nonempty. -/
@[expose] def minNeighborPower (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) : ℝ :=
  (inNeighborFinset G v).inf' hv (fun u ↦ receivedPower net u v)

lemma minNeighborPower_def (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    minNeighborPower net v hv =
      (inNeighborFinset G v).inf' hv (fun u ↦ receivedPower net u v) := rfl

lemma minNeighborPower_le (net : WirelessNetwork G) {v u : V}
    (hv : (inNeighborFinset G v).Nonempty) (hu : u ∈ inNeighborFinset G v) :
    minNeighborPower net v hv ≤ receivedPower net u v :=
  Finset.inf'_le (fun u ↦ receivedPower net u v) hu

lemma minNeighborPower_pos (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    0 < minNeighborPower net v hv := by
  rw [minNeighborPower_def, Finset.lt_inf'_iff]
  intro u hu
  rw [mem_inNeighborFinset] at hu
  exact receivedPower_pos net hu

/-- Total neighbor received power $\sum_{u \in N(v)} |g_{uv}|^2 P_u$ at receiver $v$. -/
@[expose] def sumNeighborPower (net : WirelessNetwork G) (v : V) : ℝ :=
  ∑ u ∈ inNeighborFinset G v, receivedPower net u v

lemma sumNeighborPower_def (net : WirelessNetwork G) (v : V) :
    sumNeighborPower net v = ∑ u ∈ inNeighborFinset G v, receivedPower net u v := rfl

/-- Optimal amplitude-aligning power factor
$\gamma_{uv} = \frac{\min_{w \in N(v)} |g_{wv}|^2 P_w}{|g_{uv}|^2 P_u}$ for $k \ge 2$. -/
@[expose] def aircompOptimalGamma (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (u : V) : ℝ :=
  minNeighborPower net v hv / receivedPower net u v

lemma aircompOptimalGamma_def (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (u : V) :
    aircompOptimalGamma net v hv u =
      minNeighborPower net v hv / receivedPower net u v := rfl

/-- Deterministic signal component of the AirComp first-iteration received vector
$\tilde{\bm{R}}_v^{(1)}$:
$\sum_{u \in N(v)} |g_{uv}| \sqrt{\alpha_{uv} P_u} \check{f}_M^{(1)}(x_u, e_{vu})$. -/
@[expose] def aircompReceivedFirstMean {K dNode dEdge dHidden : ℕ}
    (gnn : WirelessGNN G K dNode dEdge dHidden) (net : WirelessNetwork G)
    (α : V → ℝ) (v : V) (x : V → EuclideanSpace ℝ (Fin dNode)) :
    EuclideanSpace ℝ (Fin dHidden) :=
  ∑ u ∈ inNeighborFinset G v,
    (‖net.g u v‖ * Real.sqrt (α u * net.P u)) • gnn.fM1Norm (x u) (gnn.edgeFeat v u)

lemma aircompReceivedFirstMean_def {K dNode dEdge dHidden : ℕ}
    (gnn : WirelessGNN G K dNode dEdge dHidden) (net : WirelessNetwork G)
    (α : V → ℝ) (v : V) (x : V → EuclideanSpace ℝ (Fin dNode)) :
    aircompReceivedFirstMean gnn net α v x =
      ∑ u ∈ inNeighborFinset G v,
        (‖net.g u v‖ * Real.sqrt (α u * net.P u)) • gnn.fM1Norm (x u) (gnn.edgeFeat v u) := rfl

/-- Effective noise variance $\sigma_{vm}^2 = \sum_{u \in N(v)} |g_{uv}|^2 \beta_{uv} P_u +
\sigma_v^2$ of $\tilde{\bm{R}}_v^{(1)}$ under AirComp. -/
@[expose] def aircompNoiseVariance (net : WirelessNetwork G) (β : V → ℝ) (v : V) : ℝ :=
  (∑ u ∈ inNeighborFinset G v, receivedPower net u v * β u) + net.σSq v

lemma aircompNoiseVariance_def (net : WirelessNetwork G) (β : V → ℝ) (v : V) :
    aircompNoiseVariance net β v =
      (∑ u ∈ inNeighborFinset G v, receivedPower net u v * β u) + net.σSq v := rfl

lemma aircompNoiseVariance_pos (net : WirelessNetwork G) {β : V → ℝ} {v : V}
    (hβ : ∀ u ∈ inNeighborFinset G v, 0 ≤ β u) :
    0 < aircompNoiseVariance net β v := by
  rw [aircompNoiseVariance_def]
  have hsum : 0 ≤ ∑ u ∈ inNeighborFinset G v, receivedPower net u v * β u :=
    Finset.sum_nonneg fun u hu ↦ mul_nonneg (receivedPower_nonneg net u v) (hβ u hu)
  linarith [net.hσ v]

/-- Signal-to-noise ratio $\rho_v = \frac{C_v^2}{\sum_{u \in N(v)} |g_{uv}|^2 \beta_{uv} P_u +
\sigma_v^2}$ of $\tilde{\bm{R}}_v^{(1)}$ under AirComp. -/
@[expose] def aircompSNR (net : WirelessNetwork G) (C : ℝ) (β : V → ℝ) (v : V) : ℝ :=
  C ^ 2 / aircompNoiseVariance net β v

lemma aircompSNR_def (net : WirelessNetwork G) (C : ℝ) (β : V → ℝ) (v : V) :
    aircompSNR net C β v = C ^ 2 / aircompNoiseVariance net β v := rfl

/-- Achieved privacy parameter $\varepsilon_v = \frac{2 C_v}{\sqrt{\sum_{u \in N(v)}
|g_{uv}|^2 \beta_{uv} P_u + \sigma_v^2}} \sqrt{2 \ln(1.25 / \delta)}$ of $\tilde{\bm{R}}_v^{(1)}$
under AirComp. -/
@[expose] def aircompPrivacyBudget (net : WirelessNetwork G) (C : ℝ) (β : V → ℝ) (v : V) : ℝ :=
  2 * C / Real.sqrt (aircompNoiseVariance net β v) * privacyLogFactor net.δ

lemma aircompPrivacyBudget_def (net : WirelessNetwork G) (C : ℝ) (β : V → ℝ) (v : V) :
    aircompPrivacyBudget net C β v =
      2 * C / Real.sqrt (aircompNoiseVariance net β v) * privacyLogFactor net.δ := rfl

/-- Feasibility of AirComp power-allocation parameters $(\alpha, \beta)$ at receiver $v$ with
aligned amplitude $C > 0$: amplitude alignment $|g_{uv}| \sqrt{\alpha_u P_u} = C$, power bounds
$0 < \alpha_u \le 1$, $0 \le \beta_u \le 1 - \alpha_u$, and privacy constraint
$\varepsilon_v \le \varepsilon_v^*$. -/
@[expose] def AircompFeasible (net : WirelessNetwork G) (v : V)
    (C : ℝ) (α β : V → ℝ) : Prop :=
  0 < C ∧
  (∀ u ∈ inNeighborFinset G v, ‖net.g u v‖ * Real.sqrt (α u * net.P u) = C) ∧
  (∀ u ∈ inNeighborFinset G v, 0 < α u ∧ α u ≤ 1 ∧ 0 ≤ β u ∧ β u ≤ 1 - α u) ∧
  aircompPrivacyBudget net C β v ≤ net.εStar v

lemma aircompFeasible_iff (net : WirelessNetwork G) (v : V)
    (C : ℝ) (α β : V → ℝ) :
    AircompFeasible net v C α β ↔
      0 < C ∧
      (∀ u ∈ inNeighborFinset G v, ‖net.g u v‖ * Real.sqrt (α u * net.P u) = C) ∧
      (∀ u ∈ inNeighborFinset G v, 0 < α u ∧ α u ≤ 1 ∧ 0 ≤ β u ∧ β u ≤ 1 - α u) ∧
      aircompPrivacyBudget net C β v ≤ net.εStar v := by rfl

/-- Reformulated feasibility in terms of $(C, \beta)$ at receiver $v$ with $N(v)$ nonempty:
$0 < C \le \min_{u \in N(v)} \sqrt{|g_{uv}|^2 P_u}$,
$0 \le \beta_u \le 1 - C^2 / (|g_{uv}|^2 P_u)$, and $\varepsilon_v \le \varepsilon_v^*$. -/
@[expose] def AircompReformulatedFeasible (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (C : ℝ) (β : V → ℝ) : Prop :=
  0 < C ∧
  C ≤ Real.sqrt (minNeighborPower net v hv) ∧
  (∀ u ∈ inNeighborFinset G v, 0 ≤ β u ∧ β u ≤ 1 - C ^ 2 / receivedPower net u v) ∧
  aircompPrivacyBudget net C β v ≤ net.εStar v

lemma aircompReformulatedFeasible_iff (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (C : ℝ) (β : V → ℝ) :
    AircompReformulatedFeasible net v hv C β ↔
      0 < C ∧
      C ≤ Real.sqrt (minNeighborPower net v hv) ∧
      (∀ u ∈ inNeighborFinset G v, 0 ≤ β u ∧ β u ≤ 1 - C ^ 2 / receivedPower net u v) ∧
      aircompPrivacyBudget net C β v ≤ net.εStar v := by rfl

end NetworkNeighbors

end Papers.arxiv_2208_06963
