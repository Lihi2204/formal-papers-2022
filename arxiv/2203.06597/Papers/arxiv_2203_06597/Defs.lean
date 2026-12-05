module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keren Censor-Hillel, "Distributed Subgraph
   Finding: Progress and Challenges", arXiv:2203.06597, https://arxiv.org/abs/2203.06597.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Distributed.LocalGraph.Basic
public import CslibFrontier.Computability.RandomizedCost
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Tactic.FinCases

/-!
# Distributed Subgraph Finding: Models and Problem Specifications

This module formalizes the synchronous distributed computation models (`LOCAL`, `CONGEST`,
`BROADCAST CONGEST`, `CONGESTED CLIQUE`, and `BROADCAST CONGESTED CLIQUE`) and the subgraph
finding problem variants (detection, membership detection, listing, membership listing,
`p`-clique listing, induced subgraph detection, and distributed `H`-freeness testing) from
Section 1 (`main.tex:51-74`) and Section 5 (`main.tex:236, 249-251`) of Keren Censor-Hillel,
*Distributed Subgraph Finding: Progress and Challenges* (`arXiv:2203.06597`).

## Main definitions

- `NetworkProtocol`: deterministic synchronous point-to-point distributed protocol on graphs over
  vertex type `V`, unifying `LOCAL`, `CONGEST`, and `CONGESTED CLIQUE` (`CLIQUE`).
- `BroadcastNetworkProtocol`: broadcast restriction (`BROADCAST CONGEST` / `BROADCAST CONGESTED
  CLIQUE`), linked directly to `Cslib.Distributed.LocalGraph.BroadcastProtocol`.
- `RoundBoundedProtocol`, `congestRandomizedCost`, `cliqueRandomizedCost`: round-bounded
  distributed protocols and their `Cslib.RandomizedCost` interfaces.
- `SolvesDetection`, `SolvesMembershipDetection`, `SolvesListing`, `SolvesMembershipListing`,
  `SolvesCliqueListing`, `SolvesCliqueMembershipListing`, `SolvesInducedDetection`,
  `IsEpsFarFromFree`, `SolvesFreenessTesting`: formal specifications of distributed subgraph
  finding problems on Mathlib's `SimpleGraph.Copy`, `SimpleGraph.IsContained`, `SimpleGraph.Free`,
  and `SimpleGraph.IsIndContained`.

## Main results

- `NetworkProtocol.simulateInClique_runClique`: every `CONGEST` protocol runs in `CLIQUE` with
  identical round complexity and message alphabet (`main.tex:154`).
- Problem hierarchy implications (`SolvesMembershipListing.toSolvesListing`,
  `SolvesListing.toSolvesDetection`, `SolvesMembershipListing.toSolvesMembershipDetection`,
  `SolvesMembershipDetection.toSolvesDetection`, `SolvesDetection.toSolvesFreenessTesting`,
  `SolvesListing.toSolvesCliqueListing`) and separation between induced and non-induced `4`-cycles
  on the diamond graph (`main.tex:236`).
-/

public section

namespace Papers.arxiv_2203_06597

open SimpleGraph

/-! ### Synchronous Distributed Network Protocols (`main.tex:56-65, 111`) -/

/-- A deterministic synchronous point-to-point distributed protocol on simple graphs over vertex
type `V`, with local state `S`, message alphabet `M`, and output type `O`.

Each node `u : V` initializes its local state from its identifier `u` and its incident neighbor
set `G.neighborFinset u` in the input graph `G`. In round `r`, node `u` in state `s` sends
`send r u s v` to each neighbor `v` in the communication graph `C`, receives `incoming : V →
Option M` (giving `some msg` from communication neighbors and `none` from non-neighbors), and
updates its state via `recv`.

- Taking `C = G` with unbounded `M` models `LOCAL` (`main.tex:56-60`).
- Taking `C = G` with `M = Cslib.BitString B` (`B = O(log n)`) models `CONGEST` (`main.tex:63`).
- Taking `C = ⊤` (complete graph) with `M = Cslib.BitString B` models `CONGESTED CLIQUE`
  (`CLIQUE`, `main.tex:65`). -/
@[ext]
structure NetworkProtocol (V S M O : Type*) where
  /-- Initial local state of node `u` given its identifier and incident neighbors in `G`. -/
  init : V → Finset V → S
  /-- Message sent in round `r` by node `u` in state `s` to recipient `v`. -/
  send : ℕ → V → S → V → M
  /-- State transition of node `u` after round `r` from own state and incoming messages. -/
  recv : ℕ → V → S → (V → Option M) → S
  /-- Final output computed by node `u` from its local state. -/
  output : V → S → O

namespace NetworkProtocol

section Execution

variable {V S M O : Type*} (P : NetworkProtocol V S M O)

/-- Local state of node `u` after `r` synchronous rounds of `P` on communication network `C`
with input graph `G`. -/
@[expose]
def stateOn [Fintype V] (C G : SimpleGraph V) [DecidableRel C.Adj] [DecidableRel G.Adj] :
    ℕ → V → S
  | 0, u => P.init u (G.neighborFinset u)
  | r + 1, u =>
    P.recv r u (stateOn C G r u) fun w ↦
      if C.Adj u w then some (P.send r w (stateOn C G r w) u) else none

/-- Local output of node `u` after `r` synchronous rounds of `P` on communication network `C`
with input graph `G`. -/
@[expose]
def runOn [Fintype V] (C G : SimpleGraph V) [DecidableRel C.Adj] [DecidableRel G.Adj]
    (r : ℕ) (u : V) : O :=
  P.output u (P.stateOn C G r u)

/-- State after `0` rounds equals `P.init u (G.neighborFinset u)`. -/
@[simp]
theorem stateOn_zero [Fintype V] (C G : SimpleGraph V) [DecidableRel C.Adj]
    [DecidableRel G.Adj] (u : V) :
    P.stateOn C G 0 u = P.init u (G.neighborFinset u) := rfl

/-- One-round state transition equation for `stateOn`. -/
theorem stateOn_succ [Fintype V] (C G : SimpleGraph V) [DecidableRel C.Adj]
    [DecidableRel G.Adj] (r : ℕ) (u : V) :
    P.stateOn C G (r + 1) u =
      P.recv r u (P.stateOn C G r u) fun w ↦
        if C.Adj u w then some (P.send r w (P.stateOn C G r w) u) else none := rfl

/-- `runOn` applies `P.output` to `P.stateOn`. -/
@[simp]
theorem runOn_eq [Fintype V] (C G : SimpleGraph V) [DecidableRel C.Adj]
    [DecidableRel G.Adj] (r : ℕ) (u : V) :
    P.runOn C G r u = P.output u (P.stateOn C G r u) := rfl

/-- `stateOn` is independent of the choice of `DecidableRel` instances. -/
theorem stateOn_congr_decidable [Fintype V] (C G : SimpleGraph V)
    (dC₁ dC₂ : DecidableRel C.Adj) (dG₁ dG₂ : DecidableRel G.Adj) (r : ℕ) (u : V) :
    @stateOn _ _ _ _ P _ C G dC₁ dG₁ r u = @stateOn _ _ _ _ P _ C G dC₂ dG₂ r u := by
  have hC : dC₁ = dC₂ := Subsingleton.elim _ _
  have hG : dG₁ = dG₂ := Subsingleton.elim _ _
  subst hC; subst hG; rfl

/-- Local state of node `u` after `r` rounds in the `CONGEST` / `LOCAL` model (`C = G`). -/
abbrev stateCongest [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → V → S :=
  P.stateOn G G

/-- Round-`0` state equation for `stateCongest`. -/
theorem stateCongest_zero [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    P.stateCongest G 0 u = P.init u (G.neighborFinset u) := rfl

/-- One-round transition equation for `stateCongest`. -/
theorem stateCongest_succ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (u : V) :
    P.stateCongest G (r + 1) u =
      P.recv r u (P.stateCongest G r u) fun w ↦
        if G.Adj u w then some (P.send r w (P.stateCongest G r w) u) else none := rfl

/-- Output of node `u` after `r` rounds in the `CONGEST` / `LOCAL` model (`C = G`). -/
abbrev runCongest [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (u : V) : O :=
  P.runOn G G r u

/-- `runCongest` applies `P.output` to `P.stateCongest`. -/
theorem runCongest_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (u : V) :
    P.runCongest G r u = P.output u (P.stateCongest G r u) := rfl

/-- Local state of node `u` after `r` rounds in the `CONGESTED CLIQUE` model (`C = ⊤`). -/
abbrev stateClique [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → V → S :=
  P.stateOn ⊤ G

/-- Round-`0` state equation for `stateClique`. -/
theorem stateClique_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) :
    P.stateClique G 0 u = P.init u (G.neighborFinset u) := rfl

/-- One-round transition equation for `stateClique`. -/
theorem stateClique_succ [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (u : V) :
    P.stateClique G (r + 1) u =
      P.recv r u (P.stateClique G r u) fun w ↦
        if (⊤ : SimpleGraph V).Adj u w then some (P.send r w (P.stateClique G r w) u) else none :=
  rfl

/-- Output of node `u` after `r` rounds in the `CONGESTED CLIQUE` model (`C = ⊤`). -/
abbrev runClique [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (u : V) : O :=
  P.runOn ⊤ G r u

/-- `runClique` applies `P.output` to `P.stateClique`. -/
theorem runClique_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (u : V) :
    P.runClique G r u = P.output u (P.stateClique G r u) := rfl

/-- Post-process the output of a `NetworkProtocol` by `g`. -/
@[expose, simps]
def mapOutput {O' : Type*} (g : O → O') : NetworkProtocol V S M O' where
  init := P.init
  send := P.send
  recv := P.recv
  output u s := g (P.output u s)

/-- `mapOutput` preserves all intermediate local states. -/
@[simp]
theorem mapOutput_stateOn {O' : Type*} (g : O → O') [Fintype V] (C G : SimpleGraph V)
    [DecidableRel C.Adj] [DecidableRel G.Adj] (r : ℕ) (u : V) :
    (P.mapOutput g).stateOn C G r u = P.stateOn C G r u := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    simp only [stateOn_succ, mapOutput_recv, mapOutput_send, ih]

/-- `mapOutput` applies `g` to every node's final output. -/
theorem mapOutput_runOn {O' : Type*} (g : O → O') [Fintype V] (C G : SimpleGraph V)
    [DecidableRel C.Adj] [DecidableRel G.Adj] (r : ℕ) (u : V) :
    (P.mapOutput g).runOn C G r u = g (P.runOn C G r u) := by
  simp only [runOn_eq, mapOutput_output, mapOutput_stateOn]

/-- Simulate any `CONGEST` protocol `P` directly in `CONGESTED CLIQUE` without increasing rounds
or message size (`main.tex:154`): each node caches its input neighbor set `G.neighborFinset u`
and filters incoming clique messages to input-graph neighbors. -/
@[expose, simps]
def simulateInClique [DecidableEq V] : NetworkProtocol V (Finset V × S) M O where
  init u nbrs := (nbrs, P.init u nbrs)
  send r u st v := P.send r u st.2 v
  recv r u st incoming :=
    (st.1, P.recv r u st.2 fun w ↦ if w ∈ st.1 then incoming w else none)
  output u st := P.output u st.2

/-- State invariant for `simulateInClique`: the cached neighbor set is invariant and the inner
state matches the `CONGEST` execution on `G`. -/
theorem simulateInClique_stateClique [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) (u : V) :
    P.simulateInClique.stateClique G r u = (G.neighborFinset u, P.stateCongest G r u) := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    simp only [stateOn_succ, simulateInClique_recv, simulateInClique_send, ih]
    congr 1
    congr 1
    funext w
    by_cases hadj : G.Adj u w
    · have htop : (⊤ : SimpleGraph V).Adj u w := G.ne_of_adj hadj
      have hmem : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr hadj
      simp only [hmem, htop, hadj, ↓reduceIte]
    · have hmem : w ∉ G.neighborFinset u := by
        simpa [G.mem_neighborFinset] using hadj
      simp only [hmem, hadj, ↓reduceIte]

/-- Every `CONGEST` protocol executes identically in `CONGESTED CLIQUE` in the same number of
rounds and with the same message alphabet (`main.tex:154`). -/
theorem simulateInClique_runClique [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) (u : V) :
    P.simulateInClique.runClique G r u = P.runCongest G r u := by
  simp only [runOn_eq, simulateInClique_output, simulateInClique_stateClique]

end Execution

end NetworkProtocol

/-- A deterministic synchronous broadcast distributed protocol on graphs over `V`, modeling
`BROADCAST CONGEST` (`main.tex:244`) and `BROADCAST CONGESTED CLIQUE` (`main.tex:111`): in each
round, every node sends the same message `send r u s` to all of its communication neighbors. -/
@[ext]
structure BroadcastNetworkProtocol (V S M O : Type*) where
  /-- Initial local state of node `u` given its identifier and incident neighbors in `G`. -/
  init : V → Finset V → S
  /-- Single message broadcast in round `r` by node `u` in state `s` to all neighbors. -/
  send : ℕ → V → S → M
  /-- State transition of node `u` after round `r` from own state and incoming messages. -/
  recv : ℕ → V → S → (V → Option M) → S
  /-- Final output computed by node `u` from its local state. -/
  output : V → S → O

namespace BroadcastNetworkProtocol

variable {V S M O : Type*}

/-- Embed a broadcast protocol into `NetworkProtocol` by ignoring the recipient identifier. -/
@[expose, simps]
def toNetworkProtocol (P : BroadcastNetworkProtocol V S M O) : NetworkProtocol V S M O where
  init := P.init
  send r u s _ := P.send r u s
  recv := P.recv
  output := P.output

/-- Embed an anonymous `Cslib.Distributed.LocalGraph.BroadcastProtocol` (taking local input
`V × Finset V`) into `BroadcastNetworkProtocol`. -/
@[expose, simps]
def ofCslibBroadcast [Fintype V]
    (P : Cslib.Distributed.LocalGraph.BroadcastProtocol (V × Finset V) S M O) :
    BroadcastNetworkProtocol V S M O where
  init u nbrs := P.init (u, nbrs)
  send r _ s := P.send r s
  recv r _ s incoming :=
    P.recv r s ((Finset.univ.val.filterMap incoming))
  output _ s := P.output s

/-- Execution of `ofCslibBroadcast` on `G` agrees in every round with
`Cslib.Distributed.LocalGraph.BroadcastProtocol.state` on `G`. -/
theorem ofCslibBroadcast_stateCongest [Fintype V]
    (P : Cslib.Distributed.LocalGraph.BroadcastProtocol (V × Finset V) S M O)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (u : V) :
    (ofCslibBroadcast P).toNetworkProtocol.stateCongest G r u =
      P.state G (fun v ↦ (v, G.neighborFinset v)) r u := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    simp only [NetworkProtocol.stateCongest, NetworkProtocol.stateOn_succ,
      Cslib.Distributed.LocalGraph.BroadcastProtocol.state_succ,
      toNetworkProtocol_recv, toNetworkProtocol_send, ofCslibBroadcast_recv,
      ofCslibBroadcast_send]
    dsimp only [NetworkProtocol.stateCongest] at ih
    rw [ih u]
    congr 1
    have hfilt :
        (Finset.univ.val.filterMap fun w ↦
          if G.Adj u w then
            some (P.send r ((ofCslibBroadcast P).toNetworkProtocol.stateOn G G r w))
          else none) =
        (G.neighborFinset u).val.map fun w ↦
          P.send r (P.state G (fun v ↦ (v, G.neighborFinset v)) r w) := by
      have hnb : (G.neighborFinset u).val = Finset.univ.val.filter (fun w ↦ G.Adj u w) := by
        have hfs : G.neighborFinset u = Finset.univ.filter (fun w ↦ G.Adj u w) := by
          ext w
          simp [G.mem_neighborFinset]
        exact congrArg Finset.val hfs
      rw [hnb]
      have hfun : (fun w ↦
          if G.Adj u w then
            some (P.send r ((ofCslibBroadcast P).toNetworkProtocol.stateOn G G r w))
          else none) =
          (fun w ↦
          if G.Adj u w then
            some (P.send r (P.state G (fun v ↦ (v, G.neighborFinset v)) r w))
          else none) := by
        funext w
        rw [ih w]
      rw [hfun]
      induction (Finset.univ : Finset V).val using Multiset.induction with
      | empty => simp
      | cons a s ihs =>
        by_cases ha : G.Adj u a
        · simp [ha, ihs]
        · simp [ha, ihs]
    exact hfilt

/-- Output of `ofCslibBroadcast` on `G` agrees with
`Cslib.Distributed.LocalGraph.BroadcastProtocol.run` on `G`. -/
theorem ofCslibBroadcast_runCongest [Fintype V]
    (P : Cslib.Distributed.LocalGraph.BroadcastProtocol (V × Finset V) S M O)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (u : V) :
    (ofCslibBroadcast P).toNetworkProtocol.runCongest G r u =
      P.run G (fun v ↦ (v, G.neighborFinset v)) r u := by
  simp only [NetworkProtocol.runCongest, NetworkProtocol.runOn_eq, toNetworkProtocol_output,
    ofCslibBroadcast_output, ofCslibBroadcast_stateCongest,
    Cslib.Distributed.LocalGraph.BroadcastProtocol.run]

end BroadcastNetworkProtocol

/-! ### Round-Bounded Protocols & Randomized Complexity Interface -/

/-- A deterministic network protocol paired with an explicit round bound `rounds`. -/
@[ext]
structure RoundBoundedProtocol (V S M O : Type*) where
  /-- Underlying synchronous network protocol. -/
  protocol : NetworkProtocol V S M O
  /-- Number of synchronous communication rounds executed before outputting. -/
  rounds : ℕ

/-- The `CONGEST` / `LOCAL` round-complexity model as a `Cslib.RandomizedCost` instance,
supporting both deterministic (`detComplexity`) and public-coin randomized (`ecomplexity`)
round complexity over arbitrary graph relations. -/
@[expose]
noncomputable def congestRandomizedCost (V S M O : Type*) [Fintype V] :
    Cslib.RandomizedCost (RoundBoundedProtocol V S M O) (SimpleGraph V) (V → O) where
  eval P G := by
    classical
    exact P.protocol.runCongest G P.rounds
  cost P := P.rounds

/-- Evaluation of `congestRandomizedCost` agrees with `NetworkProtocol.runCongest` under any
`DecidableRel G.Adj` instance. -/
theorem congestRandomizedCost_eval {V S M O : Type*} [Fintype V]
    (P : RoundBoundedProtocol V S M O) (G : SimpleGraph V) [DecidableRel G.Adj] :
    (congestRandomizedCost V S M O).eval P G = P.protocol.runCongest G P.rounds := by
  funext u
  simp only [congestRandomizedCost, NetworkProtocol.runCongest, NetworkProtocol.runOn_eq]
  congr 1
  exact P.protocol.stateOn_congr_decidable _ _ _ _ _ _ _ _

/-- The `CONGESTED CLIQUE` (`CLIQUE`) round-complexity model as a `Cslib.RandomizedCost`
instance. -/
@[expose]
noncomputable def cliqueRandomizedCost (V S M O : Type*) [Fintype V] [DecidableEq V] :
    Cslib.RandomizedCost (RoundBoundedProtocol V S M O) (SimpleGraph V) (V → O) where
  eval P G := by
    classical
    exact P.protocol.runClique G P.rounds
  cost P := P.rounds

/-- A public-coin randomized `CONGEST` protocol with `B`-bit messages and worst-case round bound
`R` is a `PMF` over `RoundBoundedProtocol V S (Cslib.BitString B) O` whose support has rounds
at most `R`. -/
abbrev PublicCoinCongest (V S O : Type*) (B : ℕ) : Type _ :=
  PMF (RoundBoundedProtocol V S (Cslib.BitString B) O)

/-! ### Subgraph Finding Problem Specifications (`main.tex:67-71, 236, 249-251`) -/

section Specifications

variable {W V : Type*}

/-- Distributed **detection** of a subgraph `H` in `G` (`main.tex:69`): if `G` is `H`-free then
every node outputs `false`; if `G` contains a copy of `H` then at least one node outputs
`true`. -/
@[expose]
def SolvesDetection (H : SimpleGraph W) (G : SimpleGraph V) (out : V → Bool) : Prop :=
  (H.Free G → ∀ u, out u = false) ∧ (H ⊑ G → ∃ u, out u = true)

/-- Equivalent characterization of `SolvesDetection`: some node outputs `true` iff `H ⊑ G`. -/
theorem solvesDetection_iff_exists_eq_true (H : SimpleGraph W) (G : SimpleGraph V)
    (out : V → Bool) :
    SolvesDetection H G out ↔ ((∃ u, out u = true) ↔ H ⊑ G) := by
  constructor
  · rintro ⟨hfree, hcont⟩
    refine ⟨?_, hcont⟩
    rintro ⟨u, hu⟩
    by_contra hnot
    have hfalse := hfree hnot u
    rw [hu] at hfalse
    exact Bool.noConfusion hfalse
  · intro h
    refine ⟨?_, h.mpr⟩
    intro hfree u
    cases hval : out u
    · rfl
    · exact absurd (h.mp ⟨u, hval⟩) hfree

/-- Distributed **membership detection** of `H` in `G` (`main.tex:71`): every node `u` outputs
`true` iff `u` belongs to at least one copy of `H` in `G`. -/
@[expose]
def SolvesMembershipDetection (H : SimpleGraph W) (G : SimpleGraph V) (out : V → Bool) : Prop :=
  ∀ u, out u = true ↔ ∃ c : H.Copy G, u ∈ Set.range c

/-- Distributed **listing** (enumeration) of copies of `H` in `G` (`main.tex:67`): every output
embedding is a genuine copy of `H` in `G`, and every copy `c : H.Copy G` is output by at least
one node. -/
@[expose]
def SolvesListing (H : SimpleGraph W) (G : SimpleGraph V)
    (out : V → Finset (W ↪ V)) : Prop :=
  (∀ u, ∀ f ∈ out u, ∀ a b, H.Adj a b → G.Adj (f a) (f b)) ∧
    (∀ c : H.Copy G, ∃ u, c.toEmbedding ∈ out u)

/-- Distributed **membership listing** (local listing / local enumeration) of `H` in `G`
(`main.tex:67`): each node `u` outputs precisely the copies of `H` in `G` that contain `u`. -/
@[expose]
def SolvesMembershipListing (H : SimpleGraph W) (G : SimpleGraph V)
    (out : V → Finset (W ↪ V)) : Prop :=
  (∀ u, ∀ f ∈ out u, (∀ a b, H.Adj a b → G.Adj (f a) (f b)) ∧ u ∈ Set.range f) ∧
    (∀ u, ∀ c : H.Copy G, u ∈ Set.range c → c.toEmbedding ∈ out u)

/-- Distributed **`p`-clique listing** (`main.tex:85, 177`): every listed `s : Finset V` is a
`p`-clique of `G`, and every `p`-clique of `G` is listed by at least one node. -/
@[expose]
def SolvesCliqueListing (p : ℕ) (G : SimpleGraph V) (out : V → Finset (Finset V)) : Prop :=
  (∀ u, ∀ s ∈ out u, G.IsNClique p s) ∧ (∀ s, G.IsNClique p s → ∃ u, s ∈ out u)

/-- Distributed **`p`-clique membership listing** (`main.tex:67, 78`): each node `u` outputs
precisely the `p`-cliques of `G` to which `u` belongs. -/
@[expose]
def SolvesCliqueMembershipListing (p : ℕ) (G : SimpleGraph V)
    (out : V → Finset (Finset V)) : Prop :=
  ∀ u s, s ∈ out u ↔ G.IsNClique p s ∧ u ∈ s

/-- Distributed **induced subgraph detection** (`main.tex:236`): if `G` contains no induced copy
of `H` (`¬ H ⊴ G`) then every node outputs `false`; if `H ⊴ G` then at least one node outputs
`true`. -/
@[expose]
def SolvesInducedDetection (H : SimpleGraph W) (G : SimpleGraph V) (out : V → Bool) : Prop :=
  (¬ H ⊴ G → ∀ u, out u = false) ∧ (H ⊴ G → ∃ u, out u = true)

/-- A graph `G` is **`ε`-far from being `H`-free** (`main.tex:251`, edge-removal distance):
removing at most an `ε`-fraction of `G`'s edges always leaves a subgraph containing a copy of
`H`. -/
@[expose]
def IsEpsFarFromFree (H : SimpleGraph W) (ε : ℝ) (G : SimpleGraph V) : Prop :=
  ∀ G' : SimpleGraph V, G' ≤ G →
    ((G.edgeSet \ G'.edgeSet).ncard : ℝ) ≤ ε * (G.edgeSet.ncard : ℝ) → H ⊑ G'

/-- Distributed **`H`-freeness testing** (`main.tex:249-251`): if `G` is `H`-free then all nodes
output `true`; if `G` is `ε`-far from `H`-free then at least one node outputs `false`. -/
@[expose]
def SolvesFreenessTesting (H : SimpleGraph W) (ε : ℝ) (G : SimpleGraph V)
    (out : V → Bool) : Prop :=
  (H.Free G → ∀ u, out u = true) ∧ (IsEpsFarFromFree H ε G → ∃ u, out u = false)

/-! ### Hierarchy Among Subgraph Finding Problems (`main.tex:67-71, 251`) -/

/-- Membership listing is stronger than listing whenever `H` has at least one vertex. -/
theorem SolvesMembershipListing.toSolvesListing [Nonempty W] {H : SimpleGraph W}
    {G : SimpleGraph V} {out : V → Finset (W ↪ V)}
    (h : SolvesMembershipListing H G out) :
    SolvesListing H G out := by
  refine ⟨fun u f hf ↦ (h.1 u f hf).1, fun c ↦ ?_⟩
  obtain ⟨w₀⟩ := ‹Nonempty W›
  exact ⟨c w₀, h.2 (c w₀) c ⟨w₀, rfl⟩⟩

/-- Membership listing implies membership detection by checking nonemptiness of each node's
output list. -/
theorem SolvesMembershipListing.toSolvesMembershipDetection {H : SimpleGraph W}
    {G : SimpleGraph V} {out : V → Finset (W ↪ V)}
    (h : SolvesMembershipListing H G out) :
    SolvesMembershipDetection H G (fun u ↦ decide (out u).Nonempty) := by
  intro u
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨hadj, hmem⟩ := h.1 u f hf
    let c : H.Copy G := ⟨⟨f, @hadj⟩, f.injective⟩
    exact ⟨c, hmem⟩
  · rintro ⟨c, hmem⟩
    exact ⟨c.toEmbedding, h.2 u c hmem⟩

/-- Listing implies detection by having each node output `true` iff it listed at least one copy
(`main.tex:69, 165`). -/
theorem SolvesListing.toSolvesDetection {H : SimpleGraph W} {G : SimpleGraph V}
    {out : V → Finset (W ↪ V)} (h : SolvesListing H G out) :
    SolvesDetection H G (fun u ↦ decide (out u).Nonempty) := by
  rw [solvesDetection_iff_exists_eq_true]
  constructor
  · rintro ⟨u, hu⟩
    rw [decide_eq_true_iff] at hu
    obtain ⟨f, hf⟩ := hu
    exact ⟨⟨⟨f, @(h.1 u f hf)⟩, f.injective⟩⟩
  · rintro ⟨c⟩
    obtain ⟨u, hu⟩ := h.2 c
    exact ⟨u, decide_eq_true_iff.mpr ⟨c.toEmbedding, hu⟩⟩

/-- Membership detection implies detection whenever `H` has at least one vertex. -/
theorem SolvesMembershipDetection.toSolvesDetection [Nonempty W] {H : SimpleGraph W}
    {G : SimpleGraph V} {out : V → Bool} (h : SolvesMembershipDetection H G out) :
    SolvesDetection H G out := by
  rw [solvesDetection_iff_exists_eq_true]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨c, _⟩ := (h u).mp hu
    exact ⟨c⟩
  · rintro ⟨c⟩
    obtain ⟨w₀⟩ := ‹Nonempty W›
    exact ⟨c w₀, (h (c w₀)).mpr ⟨c, ⟨w₀, rfl⟩⟩⟩

/-- `p`-clique membership listing implies `p`-clique listing for `0 < p`. -/
theorem SolvesCliqueMembershipListing.toSolvesCliqueListing {p : ℕ} (hp : 0 < p)
    {G : SimpleGraph V} {out : V → Finset (Finset V)}
    (h : SolvesCliqueMembershipListing p G out) :
    SolvesCliqueListing p G out := by
  refine ⟨fun u s hs ↦ ((h u s).mp hs).1, fun s hs ↦ ?_⟩
  have hne : s.Nonempty := Finset.card_pos.mp (by rw [hs.card_eq]; exact hp)
  obtain ⟨u, hu⟩ := hne
  exact ⟨u, (h u s).mpr ⟨hs, hu⟩⟩

/-- General `H`-listing specialized to `H = ⊤ : SimpleGraph (Fin p)` yields `p`-clique listing
by taking the vertex image of each listed embedding (`main.tex:177-178`). -/
theorem SolvesListing.toSolvesCliqueListing [DecidableEq V] {p : ℕ} {G : SimpleGraph V}
    {out : V → Finset (Fin p ↪ V)}
    (h : SolvesListing (⊤ : SimpleGraph (Fin p)) G out) :
    SolvesCliqueListing p G (fun u ↦ (out u).image (fun f ↦ Finset.univ.map f)) := by
  constructor
  · intro u s hs
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hy
      have hab : a ≠ b := fun heq ↦ hxy (congrArg f heq)
      exact h.1 u f hf a b hab
    · simp
  · intro s hs
    have hcard : Fintype.card s = p := by
      simpa using hs.card_eq
    let e : Fin p ≃ s := (Fintype.equivFinOfCardEq hcard).symm
    let emb : Fin p ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
    have hadj : ∀ a b : Fin p, (⊤ : SimpleGraph (Fin p)).Adj a b → G.Adj (emb a) (emb b) := by
      intro a b hab
      exact hs.1 (e a).2 (e b).2 (fun heq ↦ hab (e.injective (Subtype.ext heq)))
    let c : (⊤ : SimpleGraph (Fin p)).Copy G := ⟨⟨emb, @hadj⟩, emb.injective⟩
    obtain ⟨u, hu⟩ := h.2 c
    refine ⟨u, Finset.mem_image.mpr ⟨c.toEmbedding, hu, ?_⟩⟩
    ext v
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      exact (e a).2
    · intro hv
      refine ⟨e.symm ⟨v, hv⟩, ?_⟩
      change (e (e.symm ⟨v, hv⟩) : V) = v
      simp

/-- Any graph that is `ε`-far from `H`-free for `0 ≤ ε` contains a copy of `H` (taking
`G' = G`). -/
theorem IsEpsFarFromFree.isContained {H : SimpleGraph W} {ε : ℝ} {G : SimpleGraph V}
    (hε : 0 ≤ ε) (hfar : IsEpsFarFromFree H ε G) :
    H ⊑ G := by
  apply hfar G le_rfl
  rw [Set.sdiff_self, Set.ncard_empty, Nat.cast_zero]
  exact mul_nonneg hε (Nat.cast_nonneg _)

/-- Any `H`-detection output solves distributed `H`-freeness testing for every `ε ≥ 0` by
negating every node's output bit (`main.tex:251`). -/
theorem SolvesDetection.toSolvesFreenessTesting {H : SimpleGraph W} {ε : ℝ} {G : SimpleGraph V}
    {out : V → Bool} (hε : 0 ≤ ε) (h : SolvesDetection H G out) :
    SolvesFreenessTesting H ε G (fun u ↦ !out u) := by
  refine ⟨fun hfree u ↦ ?_, fun hfar ↦ ?_⟩
  · dsimp only
    rw [h.1 hfree u]
    rfl
  · obtain ⟨u, hu⟩ := h.2 (hfar.isContained hε)
    exact ⟨u, by dsimp only; rw [hu]; rfl⟩

end Specifications

/-! ### Induced vs. Non-Induced Subgraphs: The Diamond Graph (`main.tex:236`) -/

/-- The diamond graph (`main.tex:236`): a `4`-cycle on `Fin 4` together with one chord
between vertices `0` and `2`. -/
@[expose]
def diamondGraph : SimpleGraph (Fin 4) where
  Adj u v := (cycleGraph 4).Adj u v ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact h.ne rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)⟩

/-- The diamond graph contains a non-induced `4`-cycle (`cycleGraph 4 ⊑ diamondGraph`). -/
theorem cycleGraph_four_isContained_diamondGraph : cycleGraph 4 ⊑ diamondGraph :=
  ⟨Copy.ofLE (cycleGraph 4) diamondGraph (fun _ _ h ↦ Or.inl h)⟩

/-- The diamond graph contains no induced `4`-cycle (`¬ cycleGraph 4 ⊴ diamondGraph`),
witnessing that induced cycle detection is strictly different from non-induced cycle detection
(`main.tex:236`). -/
theorem not_cycleGraph_four_isIndContained_diamondGraph : ¬ cycleGraph 4 ⊴ diamondGraph := by
  rintro ⟨f⟩
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp f.injective
  obtain ⟨a, ha⟩ := hbij.2 0
  obtain ⟨b, hb⟩ := hbij.2 2
  obtain ⟨c, hc⟩ := hbij.2 1
  obtain ⟨d, hd⟩ := hbij.2 3
  have hadj_ab : (cycleGraph 4).Adj a b :=
    f.map_rel_iff.mp (by rw [ha, hb]; exact Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hadj_ac : (cycleGraph 4).Adj a c :=
    f.map_rel_iff.mp (by rw [ha, hc]; exact Or.inl (by decide))
  have hadj_ad : (cycleGraph 4).Adj a d :=
    f.map_rel_iff.mp (by rw [ha, hd]; exact Or.inl (by decide))
  have hne_bc : b ≠ c := fun h ↦ by
    have : (2 : Fin 4) = 1 := by rw [← hb, ← hc, h]
    exact absurd this (by decide)
  have hne_bd : b ≠ d := fun h ↦ by
    have : (2 : Fin 4) = 3 := by rw [← hb, ← hd, h]
    exact absurd this (by decide)
  have hne_cd : c ≠ d := fun h ↦ by
    have : (1 : Fin 4) = 3 := by rw [← hc, ← hd, h]
    exact absurd this (by decide)
  have hsub : ({b, c, d} : Finset (Fin 4)) ⊆ (cycleGraph 4).neighborFinset a := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({b, c, d} : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_cd]
    · simp [hne_bc, hne_bd]
  have hdeg : ((cycleGraph 4).neighborFinset a).card = 2 := by
    fin_cases a <;> decide
  have hle := Finset.card_le_card hsub
  omega

end Papers.arxiv_2203_06597
