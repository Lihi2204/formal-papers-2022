module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Chang Yeh, "Development of a Parallel
   BAT and Its Applications in Binary-state Network Reliability Problems", arXiv:2209.09711,
   https://arxiv.org/abs/2209.09711. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Cslib.Foundations.Relation.RelatesInSteps
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Binary-State Networks and Exact Network Reliability (`arXiv:2209.09711`, §2, §3.1, §4.1)

This module defines the binary-state network model $G(V, E, \mathbf{D}_b)$ from Sections 2.2, 2.4,
3.1 (Eq. (1)), and 4.1 of Wei-Chang Yeh, *Development of a Parallel BAT and Its Applications in
Binary-state Network Reliability Problems* (`arXiv:2209.09711`), on canonical `Mathlib`, `Cslib`,
and `CslibFrontier` carriers (`Digraph`, `SimpleGraph`, `Cslib.BitString`, `PMF`).

## Main definitions

* `Papers.arxiv_2209_09711.BinaryStateNetwork`: directed simple binary-state network
  $G(V, E, \mathbf{D}_b)$ with loopless, non-parallel indexed arcs, designated source and sink
  nodes, and independent arc reliabilities in $[0, 1]$ (Assumptions 1–3).
* `Papers.arxiv_2209_09711.BinaryStateNetwork.subgraph`: active subgraph $G(X) = G(V, E(X))$ for
  a binary state vector $X \in \mathrm{BitString}\, m$.
* `Papers.arxiv_2209_09711.BinaryStateNetwork.IsConnected`: directed source-to-sink reachability
  in $G(X)$.
* `Papers.arxiv_2209_09711.BinaryStateNetwork.stateProb`,
  `Papers.arxiv_2209_09711.BinaryStateNetwork.statePMF`: product probability $\Pr(X)$ of a state
  vector under independent Bernoulli arc states, and the corresponding `PMF (BitString m)`.
* `Papers.arxiv_2209_09711.BinaryStateNetwork.reliability`: exact two-terminal network
  reliability $R(G)$ (Eq. (1)).
* `Papers.arxiv_2209_09711.UndirectedBinaryStateNetwork`: undirected counterpart on
  `SimpleGraph V` (modeling the undirected benchmark networks of Section 5.3).

## Main results

* `binarySolutionSpace_card`, `multistateSolutionSpace_card`: solution-space cardinalities $2^m$
  and $\prod_{i=1}^m \sigma_i$ (Section 4.1).
* `BinaryStateNetwork.isConnected_iff_exists_isDipath`: directed reachability in $G(X)$ is
  equivalent to the existence of a simple directed source-to-sink path `Digraph.IsDipath`.
* `BinaryStateNetwork.sum_stateProb_eq_one`, `BinaryStateNetwork.reliability_nonneg`,
  `BinaryStateNetwork.reliability_le_one`, `BinaryStateNetwork.reliability_eq_pmf_toOuterMeasure`:
  probability normalization, bounds, and exact `PMF` semantics of $R(G)$.
* `BinaryStateNetwork.reliability_mono_arcProb`: $R(G)$ is monotone in the arc reliability
  distribution $\mathbf{D}_b$.
-/

public section

namespace Papers.arxiv_2209_09711

open Cslib

/-! ### Solution Space Cardinality (§4.1) -/

/-- Section 4.1: the binary-state solution space $B^{(m)}$ has cardinality $2^m$. -/
theorem binarySolutionSpace_card (m : ℕ) : Fintype.card (BitString m) = 2 ^ m :=
  Cslib.BitString.card

/-- Section 4.1: if the $i$-th arc has $\sigma_i$ states, the solution space has cardinality
$\prod_{i=1}^m \sigma_i$. -/
theorem multistateSolutionSpace_card {m : ℕ} (σ : Fin m → ℕ) :
    Fintype.card (∀ i : Fin m, Fin (σ i)) = ∏ i : Fin m, σ i := by
  simp only [Fintype.card_pi, Fintype.card_fin]

/-! ### Directed Binary-State Networks (§2.2, §2.4, §3.1 Eq. (1)) -/

/-- A directed binary-state network $G(V, E, \mathbf{D}_b)$ satisfying Assumptions 1–3 of §2.4:
perfectly reliable nodes `V`, `m` indexed arcs `arc : Fin m → V × V` with no self-loops and no
parallel arcs, designated `source` and `sink` nodes, and independent arc functioning probabilities
`arcProb : Fin m → ℝ` in $[0, 1]$. -/
@[ext]
structure BinaryStateNetwork (V : Type*) (m : ℕ) where
  /-- Ordered arc endpoints $a_k = (u_k, v_k)$ for $k \in \mathrm{Fin}\, m$. -/
  arc : Fin m → V × V
  /-- Source node (node $1$ in the paper). -/
  source : V
  /-- Sink node (node $n$ in the paper). -/
  sink : V
  /-- Arc state distribution $\mathbf{D}_b$: functioning probability $\Pr(a_k)$ of each arc. -/
  arcProb : Fin m → ℝ
  /-- Each arc probability lies in $[0, 1]$. -/
  arcProb_mem_Icc : ∀ k, arcProb k ∈ Set.Icc (0 : ℝ) 1
  /-- Assumption 3: no self-loops in the graph. -/
  loopless : ∀ k, (arc k).1 ≠ (arc k).2
  /-- Assumption 3: no parallel arcs in the graph. -/
  arc_injective : Function.Injective arc

namespace BinaryStateNetwork

variable {V : Type*} {m : ℕ}

/-- The underlying directed graph $G(V, E)$ of a binary-state network. -/
def toDigraph (N : BinaryStateNetwork V m) : Digraph V where
  Adj u v := ∃ k : Fin m, N.arc k = (u, v)

/-- Adjacency characterization for `toDigraph`. -/
theorem toDigraph_adj_iff (N : BinaryStateNetwork V m) (u v : V) :
    N.toDigraph.Adj u v ↔ ∃ k : Fin m, N.arc k = (u, v) :=
  Iff.rfl

/-- By Assumption 3, the underlying digraph has no self-loops. -/
theorem toDigraph_loopless (N : BinaryStateNetwork V m) (v : V) : ¬ N.toDigraph.Adj v v := by
  rintro ⟨k, hk⟩
  exact N.loopless k (by rw [hk])

/-- The active arc index set $E(X) = \{a_k \mid X(a_k) = 1\}$ (§2.2). -/
def activeArcs (X : BitString m) : Finset (Fin m) :=
  Finset.univ.filter fun k ↦ X k = true

/-- Membership characterization for `activeArcs`. -/
@[simp]
theorem mem_activeArcs {X : BitString m} {k : Fin m} : k ∈ activeArcs X ↔ X k = true := by
  simp only [activeArcs, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The active subgraph $G(X) = G(V, E(X))$ induced by a binary-state vector $X$ (§2.2). -/
def subgraph (N : BinaryStateNetwork V m) (X : BitString m) : Digraph V where
  Adj u v := ∃ k : Fin m, X k = true ∧ N.arc k = (u, v)

/-- Adjacency characterization for `subgraph`. -/
theorem subgraph_adj_iff (N : BinaryStateNetwork V m) (X : BitString m) (u v : V) :
    (N.subgraph X).Adj u v ↔ ∃ k : Fin m, X k = true ∧ N.arc k = (u, v) :=
  Iff.rfl

/-- Every active subgraph $G(X)$ is a spanning subgraph of $G(V, E)$. -/
theorem subgraph_le_toDigraph (N : BinaryStateNetwork V m) (X : BitString m) :
    N.subgraph X ≤ N.toDigraph :=
  fun _ _ ⟨k, _, hk⟩ ↦ ⟨k, hk⟩

/-- The all-functioning vector induces the full digraph $G(V, E)$. -/
@[simp]
theorem subgraph_allTrue (N : BinaryStateNetwork V m) :
    N.subgraph (fun _ ↦ true) = N.toDigraph := by
  ext u v
  simp only [subgraph_adj_iff, toDigraph_adj_iff, true_and]

/-- The all-failed vector induces the empty digraph $\bot$. -/
@[simp]
theorem subgraph_allFalse (N : BinaryStateNetwork V m) :
    N.subgraph (fun _ ↦ false) = ⊥ := by
  ext u v
  simp only [subgraph_adj_iff, Digraph.bot_adj, Bool.false_eq_true, false_and, exists_false]

/-- Monotonicity of $G(X)$ in the binary state vector $X$. -/
theorem subgraph_mono (N : BinaryStateNetwork V m) {X Y : BitString m}
    (hXY : ∀ k, X k = true → Y k = true) :
    N.subgraph X ≤ N.subgraph Y :=
  fun _ _ ⟨k, hXk, hk⟩ ↦ ⟨k, hXY k hXk, hk⟩

/-- Decidable adjacency on `N.subgraph X` whenever `V` has decidable equality. -/
instance instDecidableRelSubgraphAdj [DecidableEq V] (N : BinaryStateNetwork V m)
    (X : BitString m) : DecidableRel (N.subgraph X).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (∃ k : Fin m, X k = true ∧ N.arc k = (u, v)))

/-- Two-terminal connectivity of a binary-state vector $X$: there is a directed path from
`N.source` to `N.sink` in $G(X)$ (§3, §3.2). -/
def IsConnected (N : BinaryStateNetwork V m) (X : BitString m) : Prop :=
  Relation.ReflTransGen (N.subgraph X).Adj N.source N.sink

/-- Characterization of `N.IsConnected X` in terms of `Relation.ReflTransGen`. -/
theorem isConnected_iff_reflTransGen (N : BinaryStateNetwork V m) (X : BitString m) :
    N.IsConnected X ↔ Relation.ReflTransGen (N.subgraph X).Adj N.source N.sink :=
  Iff.rfl

/-- Connectivity is preserved by turning additional arcs on. -/
theorem isConnected_mono (N : BinaryStateNetwork V m) {X Y : BitString m}
    (hXY : ∀ k, X k = true → Y k = true) (hX : N.IsConnected X) :
    N.IsConnected Y :=
  Relation.ReflTransGen.mono (fun _ _ h ↦ N.subgraph_mono hXY h) _ _ hX

/-- Directed connectivity in $G(X)$ is equivalent to the existence of a simple directed path
(`Digraph.IsDipath`) from `N.source` to `N.sink` (§3.2). -/
theorem isConnected_iff_exists_isDipath (N : BinaryStateNetwork V m) (X : BitString m) :
    N.IsConnected X ↔ ∃ p : List V, (N.subgraph X).IsDipath N.source N.sink p := by
  constructor
  · intro hconn
    obtain ⟨steps, hsteps⟩ := Relation.ReflTransGen.relatesInSteps hconn
    obtain ⟨chain, hchain, -⟩ := hsteps.exists_isChainFromTo
    obtain ⟨p, hp, hnodup⟩ := hchain.exists_nodup
    refine ⟨p, hnodup, ?_, ?_, hp.isChain⟩
    · rw [List.head?_eq_some_head hp.ne_nil, hp.head_eq]
    · rw [List.getLast?_eq_some_getLast hp.ne_nil, hp.getLast_eq]
  · rintro ⟨p, -, hhead, hlast, hchain⟩
    have hne : p ≠ [] := by
      intro hnil
      simp only [hnil, List.head?_nil, reduceCtorEq] at hhead
    have hcf : p.IsChainFromTo (N.subgraph X).Adj N.source N.sink :=
      { isChain := hchain
        ne_nil := hne
        head_eq := by
          have := List.head?_eq_some_head hne
          rw [hhead] at this
          exact Option.some.inj this.symm
        getLast_eq := by
          have := List.getLast?_eq_some_getLast hne
          rw [hlast] at this
          exact Option.some.inj this.symm }
    exact hcf.reflTransGen

/-- Probability of arc $a_k$ being in binary state `b` under $\mathbf{D}_b$ (Assumption 2,
Eq. (1)): $\Pr(a_k)$ if `b = true`, and $1 - \Pr(a_k)$ if `b = false`. -/
def arcStateProb (N : BinaryStateNetwork V m) (k : Fin m) (b : Bool) : ℝ :=
  if b then N.arcProb k else 1 - N.arcProb k

/-- `arcStateProb` at `true` is `N.arcProb k`. -/
@[simp]
theorem arcStateProb_true (N : BinaryStateNetwork V m) (k : Fin m) :
    N.arcStateProb k true = N.arcProb k := by
  simp only [arcStateProb, ↓reduceIte]

/-- `arcStateProb` at `false` is `1 - N.arcProb k`. -/
@[simp]
theorem arcStateProb_false (N : BinaryStateNetwork V m) (k : Fin m) :
    N.arcStateProb k false = 1 - N.arcProb k := by
  simp only [arcStateProb, Bool.false_eq_true, ↓reduceIte]

/-- Each arc-state probability is nonnegative. -/
theorem arcStateProb_nonneg (N : BinaryStateNetwork V m) (k : Fin m) (b : Bool) :
    0 ≤ N.arcStateProb k b := by
  have hk := N.arcProb_mem_Icc k
  cases b
  · simp only [arcStateProb_false, sub_nonneg]
    exact hk.2
  · exact hk.1

/-- Each arc-state probability is at most `1`. -/
theorem arcStateProb_le_one (N : BinaryStateNetwork V m) (k : Fin m) (b : Bool) :
    N.arcStateProb k b ≤ 1 := by
  have hk := N.arcProb_mem_Icc k
  cases b
  · simp only [arcStateProb_false, sub_le_self_iff]
    exact hk.1
  · exact hk.2

/-- The two state probabilities of each arc sum to `1`. -/
theorem sum_arcStateProb (N : BinaryStateNetwork V m) (k : Fin m) :
    ∑ b : Bool, N.arcStateProb k b = 1 := by
  simp only [Fintype.sum_bool, arcStateProb_true, arcStateProb_false, add_sub_cancel]

/-- Exact probability $\Pr(X) = \prod_{k=1}^m \Pr(X(a_k))$ of a binary-state vector $X$ under
independent arc states (Assumption 2, Eq. (1)). -/
def stateProb (N : BinaryStateNetwork V m) (X : BitString m) : ℝ :=
  ∏ k : Fin m, N.arcStateProb k (X k)

/-- Expanded product formula for `N.stateProb X`. -/
theorem stateProb_eq_prod (N : BinaryStateNetwork V m) (X : BitString m) :
    N.stateProb X = ∏ k : Fin m, if X k then N.arcProb k else 1 - N.arcProb k := by
  simp only [stateProb, arcStateProb]

/-- Every binary-state vector has nonnegative probability. -/
theorem stateProb_nonneg (N : BinaryStateNetwork V m) (X : BitString m) :
    0 ≤ N.stateProb X :=
  Finset.prod_nonneg fun k _ ↦ N.arcStateProb_nonneg k (X k)

/-- Every binary-state vector has probability at most `1`. -/
theorem stateProb_le_one (N : BinaryStateNetwork V m) (X : BitString m) :
    N.stateProb X ≤ 1 :=
  Finset.prod_le_one₀ (fun k _ ↦ N.arcStateProb_nonneg k (X k))
    (fun k _ ↦ N.arcStateProb_le_one k (X k))

/-- The state probabilities sum to `1` over the entire binary-state solution space $B^{(m)}$. -/
theorem sum_stateProb_eq_one (N : BinaryStateNetwork V m) :
    ∑ X : BitString m, N.stateProb X = 1 := by
  unfold stateProb
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun k _ ↦ N.sum_arcStateProb k

/-- The independent Bernoulli product distribution over $B^{(m)}$ as a `PMF` (Assumption 2). -/
noncomputable def statePMF (N : BinaryStateNetwork V m) : PMF (BitString m) :=
  PMF.ofFintype (fun X ↦ ENNReal.ofReal (N.stateProb X)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun X _ ↦ N.stateProb_nonneg X),
      N.sum_stateProb_eq_one, ENNReal.ofReal_one]

/-- Point mass of `N.statePMF` at a state vector `X`. -/
@[simp]
theorem statePMF_apply (N : BinaryStateNetwork V m) (X : BitString m) :
    N.statePMF X = ENNReal.ofReal (N.stateProb X) := by
  simp only [statePMF, PMF.ofFintype_apply]

/-- Exact two-terminal network reliability $R(G) = \sum_{X\text{ connected}} \Pr(X)$
(Section 3.1, Eq. (1)). -/
noncomputable def reliability (N : BinaryStateNetwork V m) : ℝ :=
  ∑ X : BitString m, ({X | N.IsConnected X}).indicator N.stateProb X

/-- Exact reliability written as a filtered finite sum given any decidability instance on
`N.IsConnected`. -/
theorem reliability_eq_sum_filter (N : BinaryStateNetwork V m) [DecidablePred N.IsConnected] :
    N.reliability = ∑ X ∈ Finset.univ.filter N.IsConnected, N.stateProb X := by
  rw [reliability, Finset.sum_filter]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  by_cases hX : N.IsConnected X <;> simp [Set.indicator, hX]

/-- Exact reliability written with an `if`-branch given any decidability instance. -/
theorem reliability_eq_sum_ite (N : BinaryStateNetwork V m) [DecidablePred N.IsConnected] :
    N.reliability = ∑ X : BitString m, if N.IsConnected X then N.stateProb X else 0 := by
  rw [reliability_eq_sum_filter, Finset.sum_filter]

/-- Network reliability is nonnegative. -/
theorem reliability_nonneg (N : BinaryStateNetwork V m) : 0 ≤ N.reliability :=
  Finset.sum_nonneg fun X _ ↦ Set.indicator_nonneg (fun _ _ ↦ N.stateProb_nonneg X) X

/-- Network reliability is at most `1`. -/
theorem reliability_le_one (N : BinaryStateNetwork V m) : N.reliability ≤ 1 := by
  calc
    N.reliability ≤ ∑ X : BitString m, N.stateProb X := by
      refine Finset.sum_le_sum fun X _ ↦ ?_
      exact Set.indicator_le_self' (fun _ _ ↦ N.stateProb_nonneg X) X
    _ = 1 := N.sum_stateProb_eq_one

/-- Exact probabilistic semantics: `N.reliability` equals the probability of the connectivity event
under the product distribution `N.statePMF`. -/
theorem reliability_eq_pmf_toOuterMeasure (N : BinaryStateNetwork V m) :
    (N.statePMF.toOuterMeasure {X | N.IsConnected X}).toReal = N.reliability := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_fintype, reliability]
  have hsum : ∑ X : BitString m, ({X | N.IsConnected X}).indicator (fun Y ↦ N.statePMF Y) X =
      ENNReal.ofReal (∑ X : BitString m, ({X | N.IsConnected X}).indicator N.stateProb X) := by
    rw [ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
      (f := fun X ↦ ({X | N.IsConnected X}).indicator N.stateProb X)
      (fun X _ ↦ Set.indicator_nonneg (fun _ _ ↦ N.stateProb_nonneg X) X)]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    by_cases hX : N.IsConnected X
    · simp only [Set.indicator_of_mem (Set.mem_ofPred_eq.mpr hX), statePMF_apply]
    · simp only [Set.indicator_of_notMem (show X ∉ {X | N.IsConnected X} from hX),
        ENNReal.ofReal_zero]
  rw [hsum, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun X _ ↦ Set.indicator_nonneg (fun _ _ ↦ N.stateProb_nonneg X) X

/-- If source and sink coincide, every state vector is connected and $R(G) = 1$. -/
theorem reliability_of_source_eq_sink (N : BinaryStateNetwork V m) (h : N.source = N.sink) :
    N.reliability = 1 := by
  have hconn : ∀ X : BitString m, N.IsConnected X := fun _ ↦ by
    rw [IsConnected, h]
  rw [reliability]
  calc
    ∑ X : BitString m, ({X | N.IsConnected X}).indicator N.stateProb X
        = ∑ X : BitString m, N.stateProb X :=
      Finset.sum_congr rfl fun X _ ↦ Set.indicator_of_mem (hconn X) _
    _ = 1 := N.sum_stateProb_eq_one

/-- Monotonicity of a monotone Boolean function's expectation under independent Bernoulli coordinate
probabilities: increasing one coordinate probability increases the expected indicator. -/
private theorem sum_monotone_indicator_single_coord_le {n : ℕ}
    (P : BitString n → Prop)
    (hP : ∀ X Y : BitString n, (∀ k, X k = true → Y k = true) → P X → P Y)
    (p q : Fin n → ℝ) (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1)
    (j : Fin n) (hpq_j : p j ≤ q j) (hpq_ne : ∀ k ≠ j, p k = q k) :
    (∑ X : BitString n, ({X | P X}).indicator (fun X ↦ ∏ k, if X k then p k else 1 - p k) X) ≤
      ∑ X : BitString n, ({X | P X}).indicator (fun X ↦ ∏ k, if X k then q k else 1 - q k) X := by
  classical
  let w (r : Fin n → ℝ) (X : BitString n) : ℝ := ∏ k, if X k then r k else 1 - r k
  let wOff (X : BitString n) : ℝ :=
    ∏ k ∈ Finset.univ.erase j, if X k then p k else 1 - p k
  have hwOff_nonneg : ∀ X, 0 ≤ wOff X := fun X ↦ Finset.prod_nonneg fun k _ ↦ by
    cases X k
    · simpa using (hp k).2
    · simpa using (hp k).1
  have hw_split : ∀ (r : Fin n → ℝ) (X : BitString n), (∀ k ≠ j, p k = r k) →
      w r X = (if X j then r j else 1 - r j) * wOff X := by
    intro r X hr
    simp only [w, wOff]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hne : k ≠ j := Finset.ne_of_mem_erase hk
    rw [hr k hne]
  let S0 : Finset (BitString n) := Finset.univ.filter fun X ↦ X j = false
  let S1 : Finset (BitString n) := Finset.univ.filter fun X ↦ X j = true
  have hpart : ∀ f : BitString n → ℝ,
      ∑ X : BitString n, f X =
        ∑ X ∈ S0, (f X + f (Function.update X j true)) := by
    intro f
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_filter]
      intro X _ h0 h1
      rw [h0] at h1
      exact Bool.false_ne_true h1
    have hunion : S0 ∪ S1 = Finset.univ := by
      ext X
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases X j <;> simp
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_bij (fun X _ ↦ Function.update X j false) ?_ ?_ ?_ ?_
    · intro X _
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
    · intro X hX Y hY hXY
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hX hY
      funext k
      by_cases hk : k = j
      · subst hk
        rw [hX, hY]
      · have := congrFun hXY k
        simpa [Function.update_of_ne hk] using this
    · intro X hX
      refine ⟨Function.update X j true, ?_, ?_⟩
      · simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
      · simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hX
        funext k
        by_cases hk : k = j
        · subst hk
          simp [hX]
        · simp [Function.update_of_ne hk]
    · intro X hX
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hX
      congr 1
      funext k
      by_cases hk : k = j
      · subst hk
        simp [hX]
      · simp [Function.update_of_ne hk]
  change (∑ X : BitString n, ({X | P X}).indicator (w p) X) ≤
    ∑ X : BitString n, ({X | P X}).indicator (w q) X
  rw [hpart, hpart]
  refine Finset.sum_le_sum fun X hX ↦ ?_
  simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hX
  let X' := Function.update X j true
  have hX'_j : X' j = true := Function.update_self j true X
  have hwOff_eq : wOff X' = wOff X := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hne : k ≠ j := Finset.ne_of_mem_erase hk
    simp [X', Function.update_of_ne hne]
  have hwp0 : w p X = (1 - p j) * wOff X := by
    simpa [hX] using hw_split p X (fun _ _ ↦ rfl)
  have hwp1 : w p X' = p j * wOff X := by
    simpa [hX'_j, hwOff_eq] using hw_split p X' (fun _ _ ↦ rfl)
  have hwq0 : w q X = (1 - q j) * wOff X := by
    simpa [hX] using hw_split q X hpq_ne
  have hwq1 : w q X' = q j * wOff X := by
    simpa [hX'_j, hwOff_eq] using hw_split q X' hpq_ne
  have hmono : P X → P X' := fun hPX ↦ hP X X' (fun k hk ↦ by
    by_cases hkj : k = j
    · subst hkj
      exact hX'_j
    · simpa [X', Function.update_of_ne hkj] using hk) hPX
  change ({X | P X}).indicator (w p) X + ({X | P X}).indicator (w p) X' ≤
    ({X | P X}).indicator (w q) X + ({X | P X}).indicator (w q) X'
  by_cases hPX : P X
  · have hPX' : P X' := hmono hPX
    rw [Set.indicator_of_mem (Set.mem_ofPred_eq.mpr hPX),
      Set.indicator_of_mem (Set.mem_ofPred_eq.mpr hPX'),
      Set.indicator_of_mem (Set.mem_ofPred_eq.mpr hPX),
      Set.indicator_of_mem (Set.mem_ofPred_eq.mpr hPX'),
      hwp0, hwp1, hwq0, hwq1]
    have h1 : (1 - p j) * wOff X + p j * wOff X = wOff X := by ring
    have h2 : (1 - q j) * wOff X + q j * wOff X = wOff X := by ring
    rw [h1, h2]
  · by_cases hPX' : P X'
    · rw [Set.indicator_of_notMem (show X ∉ {X | P X} from hPX),
        Set.indicator_of_mem (Set.mem_ofPred_eq.mpr hPX'),
        Set.indicator_of_notMem (show X ∉ {X | P X} from hPX),
        Set.indicator_of_mem (Set.mem_ofPred_eq.mpr hPX'),
        zero_add, zero_add, hwp1, hwq1]
      exact mul_le_mul_of_nonneg_right hpq_j (hwOff_nonneg X)
    · rw [Set.indicator_of_notMem (show X ∉ {X | P X} from hPX),
        Set.indicator_of_notMem (show X' ∉ {X | P X} from hPX'),
        Set.indicator_of_notMem (show X ∉ {X | P X} from hPX),
        Set.indicator_of_notMem (show X' ∉ {X | P X} from hPX')]

/-- Network reliability is monotone in the arc reliability distribution $\mathbf{D}_b$: if two
networks share the same directed graph and terminals with `N₁.arcProb k ≤ N₂.arcProb k` for all
arcs `k`, then `N₁.reliability ≤ N₂.reliability`. -/
theorem reliability_mono_arcProb (N₁ N₂ : BinaryStateNetwork V m)
    (harc : N₁.arc = N₂.arc) (hsrc : N₁.source = N₂.source) (hsink : N₁.sink = N₂.sink)
    (hprob : ∀ k, N₁.arcProb k ≤ N₂.arcProb k) :
    N₁.reliability ≤ N₂.reliability := by
  have hconn_eq : ∀ X, N₁.IsConnected X ↔ N₂.IsConnected X := fun X ↦ by
    have hsub : N₁.subgraph X = N₂.subgraph X := by
      ext u v
      simp only [subgraph_adj_iff, harc]
    simp only [IsConnected, hsub, hsrc, hsink]
  have hrel2 : N₂.reliability =
      ∑ X : BitString m, ({X | N₁.IsConnected X}).indicator
        (fun X ↦ ∏ k, if X k then N₂.arcProb k else 1 - N₂.arcProb k) X := by
    rw [reliability]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    have hset : ({X | N₂.IsConnected X} : Set (BitString m)) = {X | N₁.IsConnected X} := by
      ext Y
      exact (hconn_eq Y).symm
    rw [hset]
    rfl
  rw [reliability, hrel2]
  -- Interpolate coordinate-by-coordinate from `N₁.arcProb` to `N₂.arcProb`.
  let mix (r : ℕ) (k : Fin m) : ℝ := if k.val < r then N₂.arcProb k else N₁.arcProb k
  have hmix_Icc : ∀ r k, mix r k ∈ Set.Icc (0 : ℝ) 1 := fun r k ↦ by
    simp only [mix]
    split_ifs
    · exact N₂.arcProb_mem_Icc k
    · exact N₁.arcProb_mem_Icc k
  have hstep : ∀ r ≤ m,
      (∑ X : BitString m, ({X | N₁.IsConnected X}).indicator
        (fun X ↦ ∏ k, if X k then mix 0 k else 1 - mix 0 k) X) ≤
      ∑ X : BitString m, ({X | N₁.IsConnected X}).indicator
        (fun X ↦ ∏ k, if X k then mix r k else 1 - mix r k) X := by
    intro r hr
    induction r with
    | zero => exact le_rfl
    | succ r ih =>
      refine (ih (Nat.le_of_succ_le hr)).trans ?_
      let j : Fin m := ⟨r, hr⟩
      refine sum_monotone_indicator_single_coord_le N₁.IsConnected
        (fun X Y hXY hX ↦ N₁.isConnected_mono hXY hX) (mix r) (mix (r + 1)) (hmix_Icc r) j ?_ ?_
      · simp only [mix, j, lt_self_iff_false, ↓reduceIte, Nat.lt_succ_self]
        exact hprob ⟨r, hr⟩
      · intro k hkj
        have hval : k.val ≠ r := fun h ↦ hkj (Fin.ext h)
        simp only [mix]
        by_cases hkr : k.val < r
        · have hkr' : k.val < r + 1 := Nat.lt_succ_of_lt hkr
          simp only [hkr, hkr', ↓reduceIte]
        · have hkr' : ¬ k.val < r + 1 := by omega
          simp only [hkr, hkr', ↓reduceIte]
  have hfinal := hstep m le_rfl
  have hmix0 : (fun X : BitString m ↦ ∏ k, if X k = true then mix 0 k else 1 - mix 0 k) =
      N₁.stateProb := by
    funext X
    simp only [stateProb, arcStateProb, mix, Nat.not_lt_zero, ↓reduceIte]
  have hmixm : (fun X : BitString m ↦ ∏ k, if X k = true then mix m k else 1 - mix m k) =
      fun X ↦ ∏ k, if X k = true then N₂.arcProb k else 1 - N₂.arcProb k := by
    funext X
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [mix, k.isLt, ↓reduceIte]
  rw [hmix0, hmixm] at hfinal
  exact hfinal

end BinaryStateNetwork

/-! ### Undirected Binary-State Networks (§5.3 Benchmarks) -/

/-- An undirected simple binary-state network $G(V, E, \mathbf{D}_b)$ on Mathlib's `SimpleGraph V`
and `Sym2 V`, modeling undirected benchmark networks such as the 20 networks in Section 5.3
(Table 6). -/
@[ext]
structure UndirectedBinaryStateNetwork (V : Type*) (m : ℕ) where
  /-- Ordered undirected edges $e_k = \{u_k, v_k\}$ for $k \in \mathrm{Fin}\, m$. -/
  edge : Fin m → Sym2 V
  /-- Source node. -/
  source : V
  /-- Sink node. -/
  sink : V
  /-- Edge functioning probabilities $\mathbf{D}_b$ in $[0, 1]$. -/
  edgeProb : Fin m → ℝ
  /-- Each edge probability lies in $[0, 1]$. -/
  edgeProb_mem_Icc : ∀ k, edgeProb k ∈ Set.Icc (0 : ℝ) 1
  /-- Assumption 3: no self-loops. -/
  loopless : ∀ k, ¬ (edge k).IsDiag
  /-- Assumption 3: no parallel edges. -/
  edge_injective : Function.Injective edge

namespace UndirectedBinaryStateNetwork

variable {V : Type*} {m : ℕ}

/-- The underlying `SimpleGraph V` of an undirected binary-state network. -/
def toSimpleGraph (U : UndirectedBinaryStateNetwork V m) : SimpleGraph V where
  Adj u v := ∃ k : Fin m, U.edge k = s(u, v)
  symm := ⟨fun _ _ ⟨k, hk⟩ ↦ ⟨k, by rw [Sym2.eq_swap]; exact hk⟩⟩
  loopless := ⟨fun _ ⟨k, hk⟩ ↦ U.loopless k (by rw [hk]; exact Sym2.mk_isDiag_iff.mpr rfl)⟩

/-- The active undirected subgraph $G(X)$ induced by a binary-state vector $X$. -/
def subgraph (U : UndirectedBinaryStateNetwork V m) (X : BitString m) : SimpleGraph V where
  Adj u v := ∃ k : Fin m, X k = true ∧ U.edge k = s(u, v)
  symm := ⟨fun _ _ ⟨k, hX, hk⟩ ↦ ⟨k, hX, by rw [Sym2.eq_swap]; exact hk⟩⟩
  loopless := ⟨fun _ ⟨k, _, hk⟩ ↦ U.loopless k (by rw [hk]; exact Sym2.mk_isDiag_iff.mpr rfl)⟩

/-- Symmetric `Digraph V` view of `U.subgraph X`, allowing directed reachability algorithms (such as
PLSA) to decide undirected connectivity directly. -/
def subgraphDigraph (U : UndirectedBinaryStateNetwork V m) (X : BitString m) : Digraph V where
  Adj := (U.subgraph X).Adj

/-- Adjacency characterization for `U.subgraphDigraph X`. -/
theorem subgraphDigraph_adj_iff (U : UndirectedBinaryStateNetwork V m) (X : BitString m)
    (u v : V) :
    (U.subgraphDigraph X).Adj u v ↔ ∃ k : Fin m, X k = true ∧ U.edge k = s(u, v) :=
  Iff.rfl

/-- Decidable adjacency for `U.subgraphDigraph X` when `V` has decidable equality. -/
instance instDecidableRelSubgraphDigraphAdj [DecidableEq V]
    (U : UndirectedBinaryStateNetwork V m) (X : BitString m) :
    DecidableRel (U.subgraphDigraph X).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (∃ k : Fin m, X k = true ∧ U.edge k = s(u, v)))

/-- Two-terminal undirected connectivity of a binary-state vector $X$ in `U.subgraph X`. -/
def IsConnected (U : UndirectedBinaryStateNetwork V m) (X : BitString m) : Prop :=
  (U.subgraph X).Reachable U.source U.sink

private theorem simpleGraph_reachable_iff_reflTransGen {G : SimpleGraph V} {u v : V} :
    G.Reachable u v ↔ Relation.ReflTransGen G.Adj u v := by
  constructor
  · intro ⟨w⟩
    induction w with
    | nil => exact Relation.ReflTransGen.refl
    | cons h _ ih => exact Relation.ReflTransGen.head h ih
  · intro h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hstep ih => exact ih.trans (SimpleGraph.Adj.reachable hstep)

/-- Undirected `SimpleGraph.Reachable` in `U.subgraph X` coincides with `Relation.ReflTransGen` on
`U.subgraphDigraph X`. -/
theorem isConnected_iff_digraphReachable (U : UndirectedBinaryStateNetwork V m) (X : BitString m) :
    U.IsConnected X ↔ Relation.ReflTransGen (U.subgraphDigraph X).Adj U.source U.sink :=
  simpleGraph_reachable_iff_reflTransGen

/-- Probability of edge $e_k$ being in binary state `b`. -/
def edgeStateProb (U : UndirectedBinaryStateNetwork V m) (k : Fin m) (b : Bool) : ℝ :=
  if b then U.edgeProb k else 1 - U.edgeProb k

/-- Product probability $\Pr(X) = \prod_{k=1}^m \Pr(X(e_k))$ of a binary-state vector $X$. -/
def stateProb (U : UndirectedBinaryStateNetwork V m) (X : BitString m) : ℝ :=
  ∏ k : Fin m, U.edgeStateProb k (X k)

/-- Expanded product formula for `U.stateProb X`. -/
theorem stateProb_eq_prod (U : UndirectedBinaryStateNetwork V m) (X : BitString m) :
    U.stateProb X = ∏ k : Fin m, if X k then U.edgeProb k else 1 - U.edgeProb k := by
  simp only [stateProb, edgeStateProb]

/-- Exact two-terminal undirected network reliability $R(G)$. -/
noncomputable def reliability (U : UndirectedBinaryStateNetwork V m) : ℝ :=
  ∑ X : BitString m, ({X | U.IsConnected X}).indicator U.stateProb X

/-- Exact undirected reliability written with an `if`-branch given any decidability instance. -/
theorem reliability_eq_sum_ite (U : UndirectedBinaryStateNetwork V m)
    [DecidablePred U.IsConnected] :
    U.reliability = ∑ X : BitString m, if U.IsConnected X then U.stateProb X else 0 := by
  rw [reliability]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  by_cases hX : U.IsConnected X <;> simp [Set.indicator, hX]

end UndirectedBinaryStateNetwork

end Papers.arxiv_2209_09711
