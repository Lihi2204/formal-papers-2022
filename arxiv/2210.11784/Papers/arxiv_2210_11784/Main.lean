module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Václav Rozhoň, Bernhard Haeupler, Christoph
   Grunau, "A Simple Deterministic Distributed Low-Diameter Clustering", arXiv:2210.11784,
   https://arxiv.org/abs/2210.11784. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11784.CongestSim
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems: Deterministic Distributed Low-Diameter Clustering and Network Decomposition

Top-level CONGEST theorems for Václav Rozhoň, Bernhard Haeupler, and Christoph Grunau,
*"A Simple Deterministic Distributed Low-Diameter Clustering"* (`arXiv:2210.11784`).

## Main results

* `Papers.arxiv_2210_11784.clustering_theorem_explicit`: explicit finite-`b` CONGEST theorem for
  `clusteringProtoOfId b` (`BitVec (5 b + 10)` messages, `≤ 50 b⁶` rounds, strong diameter
  `≤ 8 b³`, covering at least `|V| / 2` vertices, and agreeing with `toPortProtocol`).
* `Papers.arxiv_2210_11784.clustering_theorem`: uniform asymptotic `O(log^k n)` form of the
  Clustering Theorem (`thm:clustering_theorem`, `main.tex:529-532`) for `clusteringProtoOfId`.
* `Papers.arxiv_2210_11784.main_clustering_theorem`: existential form of Theorem 1.1
  (`thm:main`, `main.tex:473-477`) with uniform deterministic Broadcast-CONGEST / Port-CONGEST
  protocol family and graph-independent constants.
* `Papers.arxiv_2210_11784.network_decomposition_explicit`,
  `Papers.arxiv_2210_11784.network_decomposition_theorem`,
  `Papers.arxiv_2210_11784.main_network_decomposition`: explicit and uniform asymptotic forms of
  Corollary 1.2 (`cor:main`, `main.tex:481-484`) producing a `(b + 1) = O(log n)`-color network
  decomposition of strong diameter `8 b³ = O(log³ n)` in `O(log⁷ n)` CONGEST rounds.
* `Papers.arxiv_2210_11784.cycle4_clustering_witness`,
  `Papers.arxiv_2210_11784.cycle4_network_decomposition_witness`: concrete non-degenerate joint
  non-vacuity witnesses on the 4-cycle `C₄`.
-/

public section

namespace Papers.arxiv_2210_11784

open Cslib.Distributed.LocalGraph

universe u

/-! ### Auxiliary asymptotic inequalities (`2 ≤ n` and `b ≤ c · log n`) -/

private lemma log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

private lemma log_two_le_log_card {n : ℕ} (hn : 2 ≤ n) : Real.log 2 ≤ Real.log (n : ℝ) :=
  Real.log_le_log (by norm_num) (by exact_mod_cast hn)

private lemma log_card_pos {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < Real.log (n : ℝ) :=
  log_two_pos.trans_le (log_two_le_log_card hn)

private lemma one_le_b_of_id {V : Type u} [Fintype V] {b : ℕ} {id : V → ℕ}
    (hid : Function.Injective id) (hbits : ∀ v, id v < 2 ^ b) (hn : 2 ≤ Fintype.card V) :
    1 ≤ b := by
  have hcard : Fintype.card V ≤ 2 ^ b := card_le_two_pow_of_id hid hbits
  by_contra hb
  have hb0 : b = 0 := by omega
  subst hb0
  simp at hcard
  omega

private lemma msgBits_le_const_log {b n : ℕ} {c : ℝ} (hn : 2 ≤ n)
    (hb : (b : ℝ) ≤ c * Real.log (n : ℝ)) :
    (msgBits b : ℝ) ≤ (5 * c + 10 / Real.log 2) * Real.log (n : ℝ) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := log_two_pos
  have hlog_le : Real.log 2 ≤ Real.log (n : ℝ) := log_two_le_log_card hn
  have h1 : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2_pos).2 hlog_le
  have hmsg : (msgBits b : ℝ) = 5 * (b : ℝ) + 10 := by
    simp only [msgBits]
    push_cast
    ring
  rw [hmsg]
  calc
    5 * (b : ℝ) + 10 ≤ 5 * (c * Real.log (n : ℝ)) + 10 * (Real.log (n : ℝ) / Real.log 2) := by
      linarith
    _ = (5 * c + 10 / Real.log 2) * Real.log (n : ℝ) := by ring

private lemma colors_le_const_log {b n : ℕ} {c : ℝ} (hn : 2 ≤ n)
    (hb : (b : ℝ) ≤ c * Real.log (n : ℝ)) :
    ((b + 1 : ℕ) : ℝ) ≤ (c + 1 / Real.log 2) * Real.log (n : ℝ) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := log_two_pos
  have hlog_le : Real.log 2 ≤ Real.log (n : ℝ) := log_two_le_log_card hn
  have h1 : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2_pos).2 hlog_le
  push_cast
  calc
    (b : ℝ) + 1 ≤ c * Real.log (n : ℝ) + Real.log (n : ℝ) / Real.log 2 := by linarith
    _ = (c + 1 / Real.log 2) * Real.log (n : ℝ) := by ring

private lemma diam_le_const_log_cube {b n : ℕ} {c : ℝ}
    (hb : (b : ℝ) ≤ c * Real.log (n : ℝ)) :
    ((8 * b ^ 3 : ℕ) : ℝ) ≤ (8 * c ^ 3) * (Real.log (n : ℝ)) ^ 3 := by
  have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hpow : (b : ℝ) ^ 3 ≤ (c * Real.log (n : ℝ)) ^ 3 := pow_le_pow_left₀ hb_nn hb 3
  push_cast
  calc
    8 * (b : ℝ) ^ 3 ≤ 8 * (c * Real.log (n : ℝ)) ^ 3 := by linarith
    _ = (8 * c ^ 3) * (Real.log (n : ℝ)) ^ 3 := by ring

private lemma clusteringRounds_le_const_log_six {b n : ℕ} {c : ℝ}
    (hb : (b : ℝ) ≤ c * Real.log (n : ℝ)) :
    (clusteringRounds b : ℝ) ≤ (50 * c ^ 6) * (Real.log (n : ℝ)) ^ 6 := by
  have hnat : (clusteringRounds b : ℝ) ≤ ((50 * b ^ 6 : ℕ) : ℝ) :=
    Nat.cast_le.2 (clusteringRounds_le b)
  have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hpow : (b : ℝ) ^ 6 ≤ (c * Real.log (n : ℝ)) ^ 6 := pow_le_pow_left₀ hb_nn hb 6
  push_cast at hnat
  calc
    (clusteringRounds b : ℝ) ≤ 50 * (b : ℝ) ^ 6 := hnat
    _ ≤ 50 * (c * Real.log (n : ℝ)) ^ 6 := by linarith
    _ = (50 * c ^ 6) * (Real.log (n : ℝ)) ^ 6 := by ring

private lemma ndRounds_le_const_log_seven {b n : ℕ} {c : ℝ} (hb1 : 1 ≤ b)
    (hb : (b : ℝ) ≤ c * Real.log (n : ℝ)) :
    (ndRounds b : ℝ) ≤ (102 * c ^ 7) * (Real.log (n : ℝ)) ^ 7 := by
  have hnat : (ndRounds b : ℝ) ≤ ((102 * b ^ 7 : ℕ) : ℝ) :=
    Nat.cast_le.2 (ndRounds_le hb1)
  have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hpow : (b : ℝ) ^ 7 ≤ (c * Real.log (n : ℝ)) ^ 7 := pow_le_pow_left₀ hb_nn hb 7
  push_cast at hnat
  calc
    (ndRounds b : ℝ) ≤ 102 * (b : ℝ) ^ 7 := hnat
    _ ≤ 102 * (c * Real.log (n : ℝ)) ^ 7 := by linarith
    _ = (102 * c ^ 7) * (Real.log (n : ℝ)) ^ 7 := by ring

/-! ### Explicit and Asymptotic Clustering Theorems (`thm:clustering_theorem`, `thm:main`) -/

/-- **Explicit finite-`b` CONGEST Clustering Theorem** (`thm:clustering_theorem`,
`main.tex:529-532`):
For any finite simple graph `G` on `V` and injective `b`-bit node identifiers `id : V → ℕ`, the
deterministic Broadcast-CONGEST protocol `clusteringProtoOfId b` (exchanging `BitVec (5 b + 10)`
messages per round) runs in `clusteringRounds b ≤ 50 b⁶` rounds and produces a partial cluster
assignment `out : V → Option ℕ` whose clustered set `V' = {v | (out v).isSome}` satisfies
`|V| ≤ 2 |V'|`, with both `clustersOfOutput out` and `inducedComponents G V'` forming strong
low-diameter clusterings of diameter at most `8 b³`. Moreover, `clusteringProtoOfId b` lifts
identically to a `PortProtocol` on every port numbering of `G`. -/
theorem clustering_theorem_explicit {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : ℕ) {id : V → ℕ} (hid : Function.Injective id)
    (hbits : ∀ v, id v < 2 ^ b) :
    let out := (clusteringProtoOfId b).run G id (clusteringRounds b)
    let V' : Set V := {v : V | (out v).isSome = true}
    clusteringRounds b ≤ 50 * b ^ 6 ∧
    Fintype.card V ≤ 2 * (Finset.univ.filter fun v => (out v).isSome = true).card ∧
    ⋃₀ clustersOfOutput out = V' ∧
    IsLowDiameterClustering G (8 * b ^ 3) (clustersOfOutput out) ∧
    IsLowDiameterClustering G (8 * b ^ 3) (inducedComponents G V') ∧
    ∀ N : PortNumbering G,
      (clusteringProtoOfId b).toPortProtocol.run N id (clusteringRounds b) = out := by
  classical
  dsimp only
  set out := (clusteringProtoOfId b).run G id (clusteringRounds b)
  set Fb := runPhases G b id (fun _ => true) b
  have hout_eq : out = forestOutput id Fb := funext fun u =>
    clusteringProtoOfId_run G b hid hbits u
  obtain ⟨_, hhalf, hldc⟩ := runPhases_isLowDiameterClustering G b hid hbits (fun _ => true)
  have hfilter_eq : (Finset.univ.filter fun v => (out v).isSome = true) = Fb.aliveFinset := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ForestState.mem_aliveFinset, hout_eq,
      forestOutput_isSome]
  have huniv_eq : (Finset.univ.filter fun _ : V => true = true).card = Fintype.card V := by
    simp
  have hcard_half : Fintype.card V ≤ 2 * (Finset.univ.filter fun v => (out v).isSome = true).card :=
    by
      rw [hfilter_eq, ← huniv_eq]
      exact hhalf
  have hldc_out : IsLowDiameterClustering G (8 * b ^ 3) (clustersOfOutput out) := by
    rw [hout_eq]
    exact hldc
  have hunion : ⋃₀ clustersOfOutput out = {v : V | (out v).isSome = true} :=
    sUnion_clustersOfOutput out
  refine ⟨clusteringRounds_le b, hcard_half, hunion, hldc_out,
    isLowDiameterClustering_inducedComponents_of_clustering hldc_out hunion, ?_⟩
  intro N
  exact funext fun u =>
    BroadcastProtocol.toPortProtocol_run (clusteringProtoOfId b) N id (clusteringRounds b) u

/-- **Theorem 2.1 (Clustering Theorem, asymptotic CONGEST form)** (`thm:clustering_theorem`,
`main.tex:529-532`):
For any identifier-length constant `c > 0`, there exist uniform graph-independent constants
`C_msg, C_diam, C_rounds > 0` such that on every `n`-node graph `G = (V, E)` (`n ≥ 2`) with unique
`b`-bit identifiers satisfying `b ≤ c · log n`, the deterministic CONGEST protocol
`clusteringProtoOfId b` uses at most `C_msg · log n`-bit messages per edge per round, runs in at
most `C_rounds · (log n)⁶` rounds, covers at least `n / 2` nodes, and partitions `G[V']` into
non-adjacent disjoint clusters of strong diameter at most `C_diam · (log n)³`. -/
theorem clustering_theorem {c : ℝ} (hc : 0 < c) :
    ∃ C_msg C_diam C_rounds : ℝ,
      0 < C_msg ∧ 0 < C_diam ∧ 0 < C_rounds ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (b : ℕ) (id : V → ℕ),
        Function.Injective id →
        (∀ v, id v < 2 ^ b) →
        2 ≤ Fintype.card V →
        (b : ℝ) ≤ c * Real.log (Fintype.card V) →
        let out := (clusteringProtoOfId b).run G id (clusteringRounds b)
        let V' : Set V := {v : V | (out v).isSome = true}
        (msgBits b : ℝ) ≤ C_msg * Real.log (Fintype.card V) ∧
        (clusteringRounds b : ℝ) ≤ C_rounds * (Real.log (Fintype.card V)) ^ 6 ∧
        ((8 * b ^ 3 : ℕ) : ℝ) ≤ C_diam * (Real.log (Fintype.card V)) ^ 3 ∧
        (Fintype.card V : ℝ) / 2 ≤
          ((Finset.univ.filter fun v => (out v).isSome = true).card : ℝ) ∧
        ⋃₀ clustersOfOutput out = V' ∧
        IsLowDiameterClustering G (8 * b ^ 3) (clustersOfOutput out) ∧
        IsLowDiameterClustering G (8 * b ^ 3) (inducedComponents G V') ∧
        ∀ N : PortNumbering G,
          (clusteringProtoOfId b).toPortProtocol.run N id (clusteringRounds b) = out := by
  have hlog2 : (0 : ℝ) < Real.log 2 := log_two_pos
  refine ⟨5 * c + 10 / Real.log 2, 8 * c ^ 3, 50 * c ^ 6,
    by positivity, by positivity, by positivity, ?_⟩
  intro V _ G _ b id hid hbits hn hb
  dsimp only
  obtain ⟨_, hhalf, hunion, hldc, hcomp, hport⟩ :=
    clustering_theorem_explicit G b hid hbits
  have hhalf_real :
      (Fintype.card V : ℝ) / 2 ≤
        ((Finset.univ.filter fun v =>
          ((clusteringProtoOfId b).run G id (clusteringRounds b) v).isSome = true).card : ℝ) := by
    have hcast :
        (Fintype.card V : ℝ) ≤
          2 * ((Finset.univ.filter fun v =>
            ((clusteringProtoOfId b).run G id (clusteringRounds b) v).isSome = true).card : ℝ) := by
      exact_mod_cast hhalf
    linarith
  exact ⟨msgBits_le_const_log hn hb, clusteringRounds_le_const_log_six hb,
    diam_le_const_log_cube hb, hhalf_real, hunion, hldc, hcomp, hport⟩

/-- **Theorem 1.1 (Main Clustering Theorem)** (`thm:main`, `main.tex:473-477`):
There exists a uniform deterministic distributed CONGEST algorithm (both `BroadcastProtocol` and
`PortProtocol`, with `O(log n)`-bit messages) that on every `n`-node graph `G` with unique
`b = O(log n)`-bit identifiers outputs a strong low-diameter clustering of diameter `O(log³ n)`
covering at least `n / 2` nodes in `O(log⁶ n)` CONGEST rounds. -/
theorem main_clustering_theorem {c : ℝ} (hc : 0 < c) :
    ∃ (S : Type) (B T D : ℕ → ℕ)
      (P : (b : ℕ) → BroadcastProtocol ℕ S (BitVec (B b)) (Option ℕ))
      (C_msg C_diam C_rounds : ℝ),
      0 < C_msg ∧ 0 < C_diam ∧ 0 < C_rounds ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (b : ℕ) (id : V → ℕ),
        Function.Injective id →
        (∀ v, id v < 2 ^ b) →
        2 ≤ Fintype.card V →
        (b : ℝ) ≤ c * Real.log (Fintype.card V) →
        let out := (P b).run G id (T b)
        let V' : Set V := {v : V | (out v).isSome = true}
        (B b : ℝ) ≤ C_msg * Real.log (Fintype.card V) ∧
        (T b : ℝ) ≤ C_rounds * (Real.log (Fintype.card V)) ^ 6 ∧
        (D b : ℝ) ≤ C_diam * (Real.log (Fintype.card V)) ^ 3 ∧
        (Fintype.card V : ℝ) / 2 ≤
          ((Finset.univ.filter fun v => (out v).isSome = true).card : ℝ) ∧
        ⋃₀ clustersOfOutput out = V' ∧
        IsLowDiameterClustering G (D b) (clustersOfOutput out) ∧
        IsLowDiameterClustering G (D b) (inducedComponents G V') ∧
        ∀ N : PortNumbering G, (P b).toPortProtocol.run N id (T b) = out := by
  obtain ⟨C_msg, C_diam, C_rounds, hmsg, hdiam, hrounds, hmain⟩ := clustering_theorem.{u} hc
  exact ⟨ClusterNodeState, msgBits, clusteringRounds, fun b => 8 * b ^ 3, clusteringProtoOfId,
    C_msg, C_diam, C_rounds, hmsg, hdiam, hrounds, hmain⟩

/-! ### Explicit and Asymptotic Network Decomposition Theorems (`cor:main`) -/

/-- **Explicit finite-`b` CONGEST Network Decomposition Theorem** (`cor:main`, `main.tex:481-484`):
For any finite simple graph `G` on `V` and injective `b`-bit node identifiers `id : V → ℕ`, the
deterministic Broadcast-CONGEST protocol `ndProto b` (with `BitVec (5 b + 10)` messages) runs in
`ndRounds b` rounds (`≤ 102 b⁷` for `b ≥ 1`), outputs a `(b + 1)`-color network decomposition of
strong diameter at most `8 b³`, and agrees identically with its `PortProtocol` lift on every port
numbering of `G`. -/
theorem network_decomposition_explicit {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : ℕ) {id : V → ℕ} (hid : Function.Injective id)
    (hbits : ∀ v, id v < 2 ^ b) :
    (1 ≤ b → ndRounds b ≤ 102 * b ^ 7) ∧
    IsNetworkDecomposition G (b + 1) (8 * b ^ 3) ((ndProto b).run G id (ndRounds b)) ∧
    ∀ N : PortNumbering G,
      (ndProto b).toPortProtocol.run N id (ndRounds b) = (ndProto b).run G id (ndRounds b) :=
  ⟨fun hb => ndRounds_le hb, ndProto_isNetworkDecomposition G b hid hbits,
    fun N => funext fun u =>
      BroadcastProtocol.toPortProtocol_run (ndProto b) N id (ndRounds b) u⟩

/-- **Corollary 1.2 (Network Decomposition, explicit-protocol asymptotic form)** (`cor:main`,
`main.tex:481-484`):
For any identifier-length constant `c > 0`, there exist uniform graph-independent constants
`C_msg, C_col, C_diam, C_rounds > 0` such that on every `n`-node graph `G` (`n ≥ 2`) with unique
`b`-bit identifiers (`b ≤ c · log n`), `ndProto b` computes a `(b + 1)`-color network decomposition
with `b + 1 ≤ C_col · log n` colors and strong diameter `8 b³ ≤ C_diam · (log n)³` in at most
`C_rounds · (log n)⁷` CONGEST rounds using at most `C_msg · log n`-bit messages. -/
theorem network_decomposition_theorem {c : ℝ} (hc : 0 < c) :
    ∃ C_msg C_col C_diam C_rounds : ℝ,
      0 < C_msg ∧ 0 < C_col ∧ 0 < C_diam ∧ 0 < C_rounds ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (b : ℕ) (id : V → ℕ),
        Function.Injective id →
        (∀ v, id v < 2 ^ b) →
        2 ≤ Fintype.card V →
        (b : ℝ) ≤ c * Real.log (Fintype.card V) →
        (msgBits b : ℝ) ≤ C_msg * Real.log (Fintype.card V) ∧
        (ndRounds b : ℝ) ≤ C_rounds * (Real.log (Fintype.card V)) ^ 7 ∧
        ((b + 1 : ℕ) : ℝ) ≤ C_col * Real.log (Fintype.card V) ∧
        ((8 * b ^ 3 : ℕ) : ℝ) ≤ C_diam * (Real.log (Fintype.card V)) ^ 3 ∧
        IsNetworkDecomposition G (b + 1) (8 * b ^ 3) ((ndProto b).run G id (ndRounds b)) ∧
        ∀ N : PortNumbering G,
          (ndProto b).toPortProtocol.run N id (ndRounds b) = (ndProto b).run G id (ndRounds b) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := log_two_pos
  refine ⟨5 * c + 10 / Real.log 2, c + 1 / Real.log 2, 8 * c ^ 3, 102 * c ^ 7,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  intro V _ G _ b id hid hbits hn hb
  have hb1 : 1 ≤ b := one_le_b_of_id hid hbits hn
  obtain ⟨_, hnd, hport⟩ := network_decomposition_explicit G b hid hbits
  exact ⟨msgBits_le_const_log hn hb, ndRounds_le_const_log_seven hb1 hb,
    colors_le_const_log hn hb, diam_le_const_log_cube hb, hnd, hport⟩

/-- **Corollary 1.2 (Main Network Decomposition Theorem, existential form)** (`cor:main`,
`main.tex:481-484`):
There exists a uniform deterministic distributed CONGEST algorithm (both `BroadcastProtocol` and
`PortProtocol`, with `O(log n)`-bit messages) that outputs a network decomposition with
`C = O(log n)` colors and strong diameter `D = O(log³ n)` in `O(log⁷ n)` CONGEST rounds. -/
theorem main_network_decomposition {c : ℝ} (hc : 0 < c) :
    ∃ (S : Type) (B T C D : ℕ → ℕ)
      (P : (b : ℕ) → BroadcastProtocol ℕ S (BitVec (B b)) (Fin (C b)))
      (C_msg C_col C_diam C_rounds : ℝ),
      0 < C_msg ∧ 0 < C_col ∧ 0 < C_diam ∧ 0 < C_rounds ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (b : ℕ) (id : V → ℕ),
        Function.Injective id →
        (∀ v, id v < 2 ^ b) →
        2 ≤ Fintype.card V →
        (b : ℝ) ≤ c * Real.log (Fintype.card V) →
        (B b : ℝ) ≤ C_msg * Real.log (Fintype.card V) ∧
        (T b : ℝ) ≤ C_rounds * (Real.log (Fintype.card V)) ^ 7 ∧
        (C b : ℝ) ≤ C_col * Real.log (Fintype.card V) ∧
        (D b : ℝ) ≤ C_diam * (Real.log (Fintype.card V)) ^ 3 ∧
        IsNetworkDecomposition G (C b) (D b) ((P b).run G id (T b)) ∧
        ∀ N : PortNumbering G, (P b).toPortProtocol.run N id (T b) = (P b).run G id (T b) := by
  obtain ⟨C_msg, C_col, C_diam, C_rounds, hmsg, hcol, hdiam, hrounds, hmain⟩ :=
    network_decomposition_theorem.{u} hc
  exact ⟨ClusterNodeState, msgBits, ndRounds, fun b => b + 1, fun b => 8 * b ^ 3, ndProto,
    C_msg, C_col, C_diam, C_rounds, hmsg, hcol, hdiam, hrounds, hmain⟩

/-! ### Concrete Non-Degenerate Joint Non-Vacuity Witnesses (`C₄`) -/

/-- The 4-cycle graph `C₄` on `Fin 4`: a non-complete, non-empty connected simple graph. -/
@[expose] def cycle4 : SimpleGraph (Fin 4) where
  Adj i j := (i.1 + 1) % 4 = j.1 ∨ (j.1 + 1) % 4 = i.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by omega⟩

/-- Decidable adjacency for the concrete 4-cycle `cycle4`. -/
instance instDecidableRelCycle4Adj : DecidableRel cycle4.Adj := fun i j =>
  inferInstanceAs (Decidable ((i.1 + 1) % 4 = j.1 ∨ (j.1 + 1) % 4 = i.1))

/-- `cycle4` is non-complete (vertices `0` and `2` are non-adjacent), has an edge (`0 ~ 1`), and is
connected. -/
theorem cycle4_nontrivial :
    cycle4.Adj 0 1 ∧ ¬ cycle4.Adj 0 2 ∧ cycle4.Connected := by
  refine ⟨by decide, by decide, ⟨fun u v => ?_⟩⟩
  have h01 : cycle4.Adj 0 1 := by decide
  have h12 : cycle4.Adj 1 2 := by decide
  have h23 : cycle4.Adj 2 3 := by decide
  have hreach0 : ∀ w : Fin 4, cycle4.Reachable 0 w := by
    intro w
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  exact (hreach0 u).symm.trans (hreach0 v)

private lemma one_lt_log_four : (1 : ℝ) < Real.log (4 : ℝ) := by
  have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h := Real.log_lt_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at h

/-- Joint non-vacuity witness for `clustering_theorem_explicit` and `clustering_theorem`:
on the non-complete connected 4-cycle `cycle4` with 2-bit identifiers `Fin.val` and constant
`c = 2`, all hypotheses hold simultaneously, and `clusteringProtoOfId 2` outputs a strong
low-diameter clustering covering at least `2` of the `4` vertices. -/
theorem cycle4_clustering_witness :
    let out := (clusteringProtoOfId 2).run cycle4 Fin.val (clusteringRounds 2)
    Function.Injective (Fin.val : Fin 4 → ℕ) ∧
    (∀ v : Fin 4, v.val < 2 ^ 2) ∧
    2 ≤ Fintype.card (Fin 4) ∧
    (2 : ℝ) ≤ (2 : ℝ) * Real.log (Fintype.card (Fin 4)) ∧
    2 ≤ (Finset.univ.filter fun v => (out v).isSome = true).card ∧
    IsLowDiameterClustering cycle4 (8 * 2 ^ 3) (clustersOfOutput out) ∧
    IsLowDiameterClustering cycle4 (8 * 2 ^ 3)
      (inducedComponents cycle4 {v : Fin 4 | (out v).isSome = true}) := by
  have hid : Function.Injective (Fin.val : Fin 4 → ℕ) := Fin.val_injective
  have hbits : ∀ v : Fin 4, v.val < 2 ^ 2 := fun v => v.2
  have hn : 2 ≤ Fintype.card (Fin 4) := by simp
  have hlog : (2 : ℝ) ≤ (2 : ℝ) * Real.log (Fintype.card (Fin 4)) := by
    have h4 : (Fintype.card (Fin 4) : ℝ) = 4 := by simp
    rw [h4]
    linarith [one_lt_log_four]
  obtain ⟨_, hhalf, _, hldc, hcomp, _⟩ := clustering_theorem_explicit cycle4 2 hid hbits
  have hcard4 : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have hge2 :
      2 ≤ (Finset.univ.filter fun v : Fin 4 =>
        ((clusteringProtoOfId 2).run cycle4 Fin.val (clusteringRounds 2) v).isSome =
          true).card := by
    omega
  exact ⟨hid, hbits, hn, hlog, hge2, hldc, hcomp⟩

/-- Joint non-vacuity witness for `network_decomposition_explicit` and
`network_decomposition_theorem`: on `cycle4` with 2-bit identifiers `Fin.val`, `ndProto 2` produces
a 3-color strong-diameter network decomposition of diameter at most `8 · 2³ = 64`. -/
theorem cycle4_network_decomposition_witness :
    IsNetworkDecomposition cycle4 3 (8 * 2 ^ 3)
      ((ndProto 2).run cycle4 Fin.val (ndRounds 2)) :=
  (network_decomposition_explicit cycle4 2 Fin.val_injective fun v => v.2).2.1

end Papers.arxiv_2210_11784
