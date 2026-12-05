module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Tanmay Gupta, Sandeep S Kulkarni,
   "Fully Lattice Linear Algorithms", arXiv:2209.14703v1, https://arxiv.org/abs/2209.14703v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Execution
public import Cslib.Foundations.Semantics.LTS.Termination
public import CslibFrontier.Computability.Distributed.SelfStabilization.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet
public import Papers.arxiv_2209_14703.ConvergenceTime
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Order.Defs.Unbundled

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.Minimal

/-!
# Self-Stabilizing Minimal Dominating Set Algorithm (Algorithm 1)

This module formalizes Section 4 (`definition:mds`, `algorithm:ds-ll`, `lemma:ds-no-step-back`,
and the self-stabilization part of `theorem:ds-ll`) and Section 5 Corollary 2 (`main.tex:418-420`)
of Arya Tanmay Gupta and Sandeep S Kulkarni, *Fully Lattice Linear Algorithms*
(`arXiv:2209.14703`).

We reuse the canonical upstream dominating-set predicate `SimpleGraph.IsDominatingSet` from
`CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet`, `Minimal` from Mathlib,
`Cslib.LTS` from `Cslib`, and `Cslib.Distributed.SelfStabilization.SelfStabilizing` from
`CslibFrontier.Computability.Distributed.SelfStabilization.Basic`.

## Main definitions

- `Papers.«arxiv-2209.14703».MDSState`, `Papers.«arxiv-2209.14703».domSetOfState`: local node
  state `{OUT, IN}` and the represented vertex set `D = {i | st.i = IN}` (Definition 4).
- `Papers.«arxiv-2209.14703».IsMinimalDominatingSet`: minimal dominating set
  `Minimal G.IsDominatingSet D` (Definition 4, `definition:mds`).
- `Papers.«arxiv-2209.14703».twoHopNeighbors`: the two-hop neighborhood `Adj²_i` (`main.tex:70`).
- `Papers.«arxiv-2209.14703».removableDS`, `Papers.«arxiv-2209.14703».addableDS`,
  `Papers.«arxiv-2209.14703».unsatisfiedDS`, `Papers.«arxiv-2209.14703».forbiddenDS`:
  the exact guard predicates of Algorithm 1 (`algorithm:ds-ll`, `main.tex:280-285`).
- `Papers.«arxiv-2209.14703».mdsLTS`, `Papers.«arxiv-2209.14703».mdsConcurrentLTS`,
  `Papers.«arxiv-2209.14703».mdsStutteringLTS`: single-move, concurrent-move, and
  stuttering-completion labelled transition systems for Algorithm 1.
- `Papers.«arxiv-2209.14703».stateValueDS`, `Papers.«arxiv-2209.14703».rankDS`:
  `State-Value-DS` and `Rank-DS` (`main.tex:297-305`).

## Main results

- `Papers.«arxiv-2209.14703».not_unsatisfiedDS_iff_isMinimalDominatingSet`: no node is
  unsatisfied iff `domSetOfState s` is a minimal dominating set.
- `Papers.«arxiv-2209.14703».lemma_ds_no_step_back`,
  `Papers.«arxiv-2209.14703».mdsConcurrentLTS_no_revisit`: **Lemma 1**
  (`lemma:ds-no-step-back`) — no node ever revisits its older state under Algorithm 1
  (both for single-node moves and concurrent sets of forbidden moves).
- `Papers.«arxiv-2209.14703».theorem_ds_ll_selfStabilizing`: **Theorem 1** (self-stabilization
  part of `theorem:ds-ll`) — Algorithm 1 is self-stabilizing with respect to minimal dominating
  sets in the sense of `Cslib.Distributed.SelfStabilization.SelfStabilizing`.
- `Papers.«arxiv-2209.14703».corollary_ds_ll_converges_in_n_moves`: **Corollary 2**
  (`main.tex:418-420`) — Algorithm 1 converges to a minimal dominating set in at most `n` moves
  (proved unconditionally via Lemma 1 and the pigeonhole convergence bound; note that the
  `(fully) lattice linear` conjunct of Theorem 1 is refuted in `ExamplesAndRefutation.lean`).
-/

public section

namespace Papers.arxiv_2209_14703

open Cslib Cslib.Distributed.SelfStabilization

universe u v

section MDSDefs

/-- Local state of a node in the minimal dominating set algorithm (Definition 4,
`definition:mds`): either `out` (`OUT`) or `in_` (`IN`). -/
inductive MDSState : Type
  | out
  | in_
  deriving DecidableEq, Repr

namespace MDSState

/-- Flip a node's local state (`st.i = ¬ st.i` in Algorithm 1, `main.tex:287`). -/
@[expose] def flip : MDSState → MDSState
  | .out => .in_
  | .in_ => .out

@[simp]
theorem flip_out : MDSState.out.flip = .in_ := rfl

@[simp]
theorem flip_in : MDSState.in_.flip = .out := rfl

@[simp]
theorem flip_flip (x : MDSState) : x.flip.flip = x := by
  cases x <;> rfl

theorem flip_ne (x : MDSState) : x.flip ≠ x := by
  cases x <;> decide

/-- Canonical equivalence `MDSState ≃ Bool` (`out ↔ false`, `in_ ↔ true`). -/
@[expose] def toBoolEquiv : MDSState ≃ Bool where
  toFun
    | .out => false
    | .in_ => true
  invFun
    | false => .out
    | true => .in_
  left_inv x := by cases x <;> rfl
  right_inv b := by cases b <;> rfl

@[simp]
theorem toBoolEquiv_out : toBoolEquiv .out = false := rfl

@[simp]
theorem toBoolEquiv_in : toBoolEquiv .in_ = true := rfl

instance : Fintype MDSState :=
  Fintype.ofEquiv Bool toBoolEquiv.symm

@[simp]
theorem card_eq_two : Fintype.card MDSState = 2 := by
  rw [Fintype.card_congr toBoolEquiv, Fintype.card_bool]

end MDSState

variable {V : Type u}

/-- The vertex subset `D = {i ∈ V | st.i = IN}` represented by global state `s`
(Definition 4, `definition:mds`). -/
def domSetOfState (s : V → MDSState) : Set V :=
  {i : V | s i = .in_}

@[simp]
theorem mem_domSetOfState_iff (s : V → MDSState) (i : V) :
    i ∈ domSetOfState s ↔ s i = .in_ := Iff.rfl

/-- A minimal dominating set of a simple graph `G` (Definition 4, `definition:mds`):
a set `D : Set V` that is inclusion-minimal among dominating sets `G.IsDominatingSet`. -/
def IsMinimalDominatingSet (G : SimpleGraph V) (D : Set V) : Prop :=
  Minimal G.IsDominatingSet D

/-- The set `Adj²_i` of nodes within two hops of `i`, excluding `i` (Section 2, `main.tex:70`). -/
def twoHopNeighbors (G : SimpleGraph V) (i : V) : Set V :=
  {j : V | j ≠ i ∧ (G.Adj i j ∨ ∃ k : V, G.Adj i k ∧ G.Adj k j)}

theorem mem_twoHopNeighbors_iff (G : SimpleGraph V) (i j : V) :
    j ∈ twoHopNeighbors G i ↔ j ≠ i ∧ (G.Adj i j ∨ ∃ k : V, G.Adj i k ∧ G.Adj k j) := by
  rfl

/-- Two-hop neighborhood is symmetric: `j ∈ Adj²_i ↔ i ∈ Adj²_j`. -/
theorem mem_twoHopNeighbors_comm (G : SimpleGraph V) {i j : V} :
    j ∈ twoHopNeighbors G i ↔ i ∈ twoHopNeighbors G j := by
  constructor
  · rintro ⟨hne, hadj | ⟨k, hik, hkj⟩⟩
    · exact ⟨hne.symm, Or.inl hadj.symm⟩
    · exact ⟨hne.symm, Or.inr ⟨k, hkj.symm, hik.symm⟩⟩
  · rintro ⟨hne, hadj | ⟨k, hjk, hki⟩⟩
    · exact ⟨hne.symm, Or.inl hadj.symm⟩
    · exact ⟨hne.symm, Or.inr ⟨k, hki.symm, hjk.symm⟩⟩

/-- Every 1-hop neighbor lies in the 2-hop neighborhood. -/
theorem adj_mem_twoHopNeighbors {G : SimpleGraph V} {i j : V} (h : G.Adj i j) :
    j ∈ twoHopNeighbors G i :=
  ⟨h.ne.symm, Or.inl h⟩

/-- Distinct common neighbors of a vertex lie in each other's 2-hop neighborhood. -/
theorem mem_twoHopNeighbors_of_common_neighbor {G : SimpleGraph V} {i k₁ k₂ : V}
    (h₁ : G.Adj i k₁) (h₂ : G.Adj i k₂) (hne : k₂ ≠ k₁) :
    k₂ ∈ twoHopNeighbors G k₁ :=
  ⟨hne, Or.inr ⟨i, h₁.symm, h₂⟩⟩

/-- Equivalence between `twoHopNeighbors G i` and extended graph distance `edist i j ≤ 2`
with `j ≠ i`. -/
theorem mem_twoHopNeighbors_iff_edist (G : SimpleGraph V) (i j : V) :
    j ∈ twoHopNeighbors G i ↔ j ≠ i ∧ G.edist i j ≤ 2 := by
  constructor
  · rintro ⟨hne, hadj | ⟨k, hik, hkj⟩⟩
    · refine ⟨hne, ?_⟩
      have h1 : G.edist i j ≤ (1 : ℕ∞) := by
        simpa only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, Nat.zero_add,
          Nat.cast_one] using G.edist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
      exact h1.trans (by decide)
    · refine ⟨hne, ?_⟩
      let w : G.Walk i j :=
        SimpleGraph.Walk.cons hik (SimpleGraph.Walk.cons hkj SimpleGraph.Walk.nil)
      have h2 := G.edist_le w
      have hlen2 : w.length = 2 := rfl
      rw [hlen2] at h2
      simpa only [Nat.cast_ofNat] using h2
  · rintro ⟨hne, hed⟩
    have hnetop : G.edist i j ≠ ⊤ := ne_top_of_le_ne_top (by decide) hed
    obtain ⟨w, hw⟩ := G.exists_walk_of_edist_ne_top hnetop
    have hlen : w.length ≤ 2 := by
      have hle : (w.length : ℕ∞) ≤ 2 := by rw [hw]; exact hed
      exact_mod_cast hle
    refine ⟨hne, ?_⟩
    cases w with
    | nil => exact absurd rfl hne
    | cons h₁ w₁ =>
      cases w₁ with
      | nil => exact Or.inl h₁
      | cons h₂ w₂ =>
        cases w₂ with
        | nil => exact Or.inr ⟨_, h₁, h₂⟩
        | cons h₃ w₃ =>
          simp only [SimpleGraph.Walk.length_cons] at hlen
          omega

end MDSDefs

section Algorithm1

variable {V : Type u} {ι : Type v} [LinearOrder ι]

/-- `Removable-DS(i)` in Algorithm 1 (`algorithm:ds-ll`, `main.tex:280`):
node `i` is `IN` and every node `j ∈ Adj_i ∪ {i}` is either distinct from `i` and `IN`, or has
a neighbor `k ≠ i` that is `IN`. -/
def removableDS (G : SimpleGraph V) (s : V → MDSState) (i : V) : Prop :=
  s i = .in_ ∧
    ∀ j : V, (G.Adj i j ∨ j = i) →
      (j ≠ i ∧ s j = .in_) ∨ ∃ k : V, G.Adj j k ∧ k ≠ i ∧ s k = .in_

theorem removableDS_iff (G : SimpleGraph V) (s : V → MDSState) (i : V) :
    removableDS G s i ↔
      s i = .in_ ∧
        ∀ j : V, (G.Adj i j ∨ j = i) →
          (j ≠ i ∧ s j = .in_) ∨ ∃ k : V, G.Adj j k ∧ k ≠ i ∧ s k = .in_ := by
  rfl

/-- `Addable-DS(i)` in Algorithm 1 (`algorithm:ds-ll`, `main.tex:281`):
node `i` is `OUT` and every neighbor `j ∈ Adj_i` is `OUT`. -/
def addableDS (G : SimpleGraph V) (s : V → MDSState) (i : V) : Prop :=
  s i = .out ∧ ∀ j : V, G.Adj i j → s j = .out

theorem addableDS_iff (G : SimpleGraph V) (s : V → MDSState) (i : V) :
    addableDS G s i ↔ s i = .out ∧ ∀ j : V, G.Adj i j → s j = .out := by
  rfl

/-- `Unsatisfied-DS(i)` in Algorithm 1 (`algorithm:ds-ll`, `main.tex:282-284`). -/
def unsatisfiedDS (G : SimpleGraph V) (s : V → MDSState) (i : V) : Prop :=
  removableDS G s i ∨ addableDS G s i

theorem unsatisfiedDS_iff (G : SimpleGraph V) (s : V → MDSState) (i : V) :
    unsatisfiedDS G s i ↔ removableDS G s i ∨ addableDS G s i := by
  rfl

/-- `Forbidden-DS(i)` in Algorithm 1 (`algorithm:ds-ll`, `main.tex:285`):
`i` is unsatisfied and every unsatisfied node `j ∈ Adj²_i` has strictly smaller identifier
`id j < id i`. -/
def forbiddenDS (G : SimpleGraph V) (id : V → ι) (s : V → MDSState) (i : V) : Prop :=
  unsatisfiedDS G s i ∧
    ∀ j ∈ twoHopNeighbors G i, ¬ unsatisfiedDS G s j ∨ id j < id i

theorem forbiddenDS_iff (G : SimpleGraph V) (id : V → ι) (s : V → MDSState) (i : V) :
    forbiddenDS G id s i ↔
      unsatisfiedDS G s i ∧
        ∀ j ∈ twoHopNeighbors G i, ¬ unsatisfiedDS G s j ∨ id j < id i := by
  rfl

instance instDecidableMemTwoHopNeighbors [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    Decidable (j ∈ twoHopNeighbors G i) :=
  decidable_of_iff (j ≠ i ∧ (G.Adj i j ∨ ∃ k : V, G.Adj i k ∧ G.Adj k j))
    (mem_twoHopNeighbors_iff G i j).symm

instance instDecidableRemovableDS [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → MDSState) (i : V) :
    Decidable (removableDS G s i) :=
  decidable_of_iff
    (s i = .in_ ∧
      ∀ j : V, (G.Adj i j ∨ j = i) →
        (j ≠ i ∧ s j = .in_) ∨ ∃ k : V, G.Adj j k ∧ k ≠ i ∧ s k = .in_)
    (removableDS_iff G s i).symm

instance instDecidableAddableDS [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → MDSState) (i : V) :
    Decidable (addableDS G s i) :=
  decidable_of_iff (s i = .out ∧ ∀ j : V, G.Adj i j → s j = .out)
    (addableDS_iff G s i).symm

instance instDecidableUnsatisfiedDS [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → MDSState) (i : V) :
    Decidable (unsatisfiedDS G s i) :=
  decidable_of_iff (removableDS G s i ∨ addableDS G s i)
    (unsatisfiedDS_iff G s i).symm

instance instDecidableForbiddenDS [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ι) (s : V → MDSState) (i : V) :
    Decidable (forbiddenDS G id s i) :=
  decidable_of_iff
    (unsatisfiedDS G s i ∧
      ∀ j : V, j ∈ twoHopNeighbors G i → ¬ unsatisfiedDS G s j ∨ id j < id i)
    (forbiddenDS_iff G id s i).symm

/-- Single-node transition relation (central daemon) for Algorithm 1 (`main.tex:286-287`):
a forbidden node `i` flips its state `st.i := ¬ st.i`, leaving all other nodes unchanged. -/
def mdsLTS (G : SimpleGraph V) (id : V → ι) : LTS (V → MDSState) V where
  Tr s i s' := forbiddenDS G id s i ∧ s' i = (s i).flip ∧ ∀ k : V, k ≠ i → s' k = s k

theorem mdsLTS_tr_iff (G : SimpleGraph V) (id : V → ι)
    (s s' : V → MDSState) (i : V) :
    (mdsLTS G id).Tr s i s' ↔
      forbiddenDS G id s i ∧ s' i = (s i).flip ∧ ∀ k : V, k ≠ i → s' k = s k := by
  rfl

/-- Concurrent-move transition relation (distributed daemon) for Algorithm 1:
any nonempty subset `S` of simultaneously forbidden nodes flips their states in parallel. -/
def mdsConcurrentLTS (G : SimpleGraph V) (id : V → ι) : LTS (V → MDSState) (Set V) where
  Tr s S s' :=
    S.Nonempty ∧
    (∀ i ∈ S, forbiddenDS G id s i) ∧
    (∀ i ∈ S, s' i = (s i).flip) ∧
    (∀ k : V, k ∉ S → s' k = s k)

/-- Stuttering completion of `mdsLTS` for compatibility with
`Cslib.Distributed.SelfStabilization.SelfStabilizing`: when no node is forbidden, an idle
self-loop `none` is enabled. -/
def mdsStutteringLTS (G : SimpleGraph V) (id : V → ι) : LTS (V → MDSState) (Option V) where
  Tr s a s' :=
    match a with
    | some i => (mdsLTS G id).Tr s i s'
    | none => (∀ i : V, ¬ forbiddenDS G id s i) ∧ s' = s

/-- `State-Value-DS(i, s)` (`main.tex:297-302`): `1` if `i` is unsatisfied in `s`, else `0`. -/
noncomputable def stateValueDS (G : SimpleGraph V) (s : V → MDSState) (i : V) : ℕ := by
  classical
  exact if unsatisfiedDS G s i then 1 else 0

theorem stateValueDS_eq_one_of_unsatisfied {G : SimpleGraph V} {s : V → MDSState} {i : V}
    (h : unsatisfiedDS G s i) : stateValueDS G s i = 1 := by
  classical
  simp only [stateValueDS, h, ↓reduceIte]

theorem stateValueDS_eq_zero_of_not_unsatisfied {G : SimpleGraph V} {s : V → MDSState} {i : V}
    (h : ¬ unsatisfiedDS G s i) : stateValueDS G s i = 0 := by
  classical
  simp only [stateValueDS, h, ↓reduceIte]

/-- `Rank-DS(s)` (`main.tex:305`): sum of `State-Value-DS(i, s)` over all vertices `i ∈ V`. -/
noncomputable def rankDS [Fintype V] (G : SimpleGraph V) (s : V → MDSState) : ℕ :=
  ∑ i : V, stateValueDS G s i

/-- Summation formula for `rankDS`. -/
theorem rankDS_eq_sum [Fintype V] (G : SimpleGraph V) (s : V → MDSState) :
    rankDS G s = ∑ i : V, stateValueDS G s i := by
  rfl

/-- No two forbidden nodes in the same state can lie within two hops of each other
(`main.tex:318`: "if a node `i` is forbidden, then no node in `Adj²_i` moves"). -/
theorem not_twoHopNeighbors_of_forbiddenDS {G : SimpleGraph V} {id : V → ι}
    {s : V → MDSState} {i j : V}
    (hi : forbiddenDS G id s i) (hj : forbiddenDS G id s j) :
    j ∉ twoHopNeighbors G i := by
  intro hij
  have hji : i ∈ twoHopNeighbors G j := (mem_twoHopNeighbors_comm G).mp hij
  have hlt1 : id j < id i := (hi.2 j hij).resolve_left (not_not.mpr hj.1)
  have hlt2 : id i < id j := (hj.2 i hji).resolve_left (not_not.mpr hi.1)
  exact lt_asymm hlt1 hlt2

/-- `domSetOfState s` is a dominating set iff no vertex is addable. -/
theorem isDominatingSet_iff_forall_not_addableDS (G : SimpleGraph V) (s : V → MDSState) :
    G.IsDominatingSet (domSetOfState s) ↔ ∀ i : V, ¬ addableDS G s i := by
  rw [SimpleGraph.isDominatingSet_iff]
  constructor
  · intro hdom i hadd
    rcases hdom i with hin | ⟨j, hj, hij⟩
    · rw [mem_domSetOfState_iff, hadd.1] at hin
      exact MDSState.noConfusion hin
    · rw [mem_domSetOfState_iff, hadd.2 j hij] at hj
      exact MDSState.noConfusion hj
  · intro hno i
    cases hsi : s i with
    | in_ => exact Or.inl hsi
    | out =>
      right
      by_contra hnone
      push Not at hnone
      apply hno i
      refine ⟨hsi, fun j hij ↦ ?_⟩
      cases hsj : s j with
      | out => rfl
      | in_ => exact absurd hij (hnone j hsj)

/-- When `domSetOfState s` is a dominating set and `s i = .in_`, `removableDS G s i` holds iff
removing `i` still leaves a dominating set. -/
theorem removableDS_iff_isDominatingSet_sdiff {G : SimpleGraph V} {s : V → MDSState}
    (hdom : G.IsDominatingSet (domSetOfState s)) {i : V} (hi : s i = .in_) :
    removableDS G s i ↔ G.IsDominatingSet (domSetOfState s \ {i}) := by
  rw [SimpleGraph.isDominatingSet_iff]
  constructor
  · intro hrem v
    by_cases hv : G.Adj i v ∨ v = i
    · rcases hrem.2 v hv with ⟨hne, hvin⟩ | ⟨k, hvk, hki, hkin⟩
      · exact Or.inl ⟨hvin, hne⟩
      · exact Or.inr ⟨k, ⟨hkin, hki⟩, hvk⟩
    · push Not at hv
      rcases (SimpleGraph.isDominatingSet_iff.mp hdom) v with hvin | ⟨k, hkin, hvk⟩
      · exact Or.inl ⟨hvin, hv.2⟩
      · refine Or.inr ⟨k, ⟨hkin, ?_⟩, hvk⟩
        rintro rfl
        exact hv.1 hvk.symm
  · intro hdom'
    refine ⟨hi, fun j _ ↦ ?_⟩
    rcases hdom' j with ⟨hjin, hjne⟩ | ⟨k, ⟨hkin, hkne⟩, hjk⟩
    · exact Or.inl ⟨hjne, hjin⟩
    · exact Or.inr ⟨k, hjk, hkne, hkin⟩

/-- No vertex is unsatisfied in `s` iff `domSetOfState s` is a minimal dominating set. -/
theorem not_unsatisfiedDS_iff_isMinimalDominatingSet (G : SimpleGraph V) (s : V → MDSState) :
    (∀ i : V, ¬ unsatisfiedDS G s i) ↔ IsMinimalDominatingSet G (domSetOfState s) := by
  constructor
  · intro hno
    have hdom : G.IsDominatingSet (domSetOfState s) :=
      (isDominatingSet_iff_forall_not_addableDS G s).mpr fun i hadd ↦ hno i (Or.inr hadd)
    refine ⟨hdom, fun D' hD' hsub ↦ ?_⟩
    intro i hi
    by_contra hi'
    have hsub_sdiff : D' ⊆ domSetOfState s \ {i} := fun x hx ↦
      ⟨hsub hx, fun hxi ↦ hi' (hxi ▸ hx)⟩
    have hdom_sdiff : G.IsDominatingSet (domSetOfState s \ {i}) := hD'.mono hsub_sdiff
    have hrem : removableDS G s i :=
      (removableDS_iff_isDominatingSet_sdiff hdom hi).mpr hdom_sdiff
    exact hno i (Or.inl hrem)
  · rintro ⟨hdom, hmin⟩ i (hrem | hadd)
    · have hdom_sdiff : G.IsDominatingSet (domSetOfState s \ {i}) :=
        (removableDS_iff_isDominatingSet_sdiff hdom hrem.1).mp hrem
      have hsub : domSetOfState s ⊆ domSetOfState s \ {i} :=
        hmin hdom_sdiff Set.sdiff_subset
      exact (hsub hrem.1).2 rfl
    · exact (isDominatingSet_iff_forall_not_addableDS G s).mp hdom i hadd

/-- On a finite graph with injective identifiers, any state that is not a minimal dominating
set has at least one forbidden node (specifically, an unsatisfied node of maximum ID). -/
theorem exists_forbiddenDS_of_not_isMinimalDominatingSet [Finite V]
    {G : SimpleGraph V} {id : V → ι} (hid : Function.Injective id)
    {s : V → MDSState} (hnot : ¬ IsMinimalDominatingSet G (domSetOfState s)) :
    ∃ i : V, forbiddenDS G id s i := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hex : ∃ i : V, unsatisfiedDS G s i := by
    by_contra hno
    push Not at hno
    exact hnot ((not_unsatisfiedDS_iff_isMinimalDominatingSet G s).mp hno)
  set U : Finset V := Finset.univ.filter fun i ↦ unsatisfiedDS G s i
  have hUne : U.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i, hiU, himax⟩ := Finset.exists_max_image U id hUne
  have hi_unsat : unsatisfiedDS G s i := (Finset.mem_filter.mp hiU).2
  refine ⟨i, hi_unsat, fun j hij ↦ ?_⟩
  by_cases hj : unsatisfiedDS G s j
  · right
    have hjU : j ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    have hle : id j ≤ id i := himax j hjU
    have hne : id j ≠ id i := fun h ↦ hij.1 (hid h)
    exact lt_of_le_of_ne hle hne
  · exact Or.inl hj

/-- On a finite graph with injective identifiers, `s` is terminal in `mdsLTS G id` iff
`domSetOfState s` is a minimal dominating set. -/
theorem isTerminal_mdsLTS_iff_isMinimalDominatingSet [Finite V]
    {G : SimpleGraph V} {id : V → ι} (hid : Function.Injective id) (s : V → MDSState) :
    (mdsLTS G id).IsTerminal s ↔ IsMinimalDominatingSet G (domSetOfState s) := by
  constructor
  · intro hterm
    by_contra hnot
    obtain ⟨i, hi⟩ := exists_forbiddenDS_of_not_isMinimalDominatingSet hid hnot
    classical
    refine hterm i (Function.update s i (s i).flip) ⟨hi, ?_, ?_⟩
    · simp only [Function.update_self]
    · intro k hk
      simp only [Function.update_of_ne hk]
  · intro hmds i s' htr
    exact (not_unsatisfiedDS_iff_isMinimalDominatingSet G s).mpr hmds i htr.1.1

end Algorithm1

section LemmaNoStepBack

variable {V : Type u} {ι : Type v} [LinearOrder ι]

/-- Post-move invariant for a node `i` that has moved `OUT → IN`:
`i` is `IN` and every neighbor of `i` is `OUT`. -/
def LockedIn (G : SimpleGraph V) (i : V) (s : V → MDSState) : Prop :=
  s i = .in_ ∧ ∀ k : V, G.Adj i k → s k = .out

/-- Post-move invariant for a node `i` that has moved `IN → OUT`:
`i` is `OUT` and at least one neighbor of `i` is `IN`. -/
def LockedOut (G : SimpleGraph V) (i : V) (s : V → MDSState) : Prop :=
  s i = .out ∧ ∃ k : V, G.Adj i k ∧ s k = .in_

/-- A locked node (`LockedIn` or `LockedOut`) is permanently satisfied under Algorithm 1. -/
def Locked (G : SimpleGraph V) (i : V) (s : V → MDSState) : Prop :=
  LockedIn G i s ∨ LockedOut G i s

private theorem not_unsatisfiedDS_of_lockedIn {G : SimpleGraph V} {i : V} {s : V → MDSState}
    (h : LockedIn G i s) : ¬ unsatisfiedDS G s i := by
  rintro (hrem | hadd)
  · rcases hrem.2 i (Or.inr rfl) with ⟨hne, _⟩ | ⟨k, hik, _, hkin⟩
    · exact hne rfl
    · rw [h.2 k hik] at hkin
      exact MDSState.noConfusion hkin
  · have hsi : s i = .out := hadd.1
    rw [h.1] at hsi
    exact MDSState.noConfusion hsi

private theorem not_unsatisfiedDS_neighbor_of_lockedIn {G : SimpleGraph V} {i k : V}
    {s : V → MDSState} (h : LockedIn G i s) (hik : G.Adj i k) :
    ¬ unsatisfiedDS G s k := by
  rintro (hrem | hadd)
  · have hsk : s k = .in_ := hrem.1
    rw [h.2 k hik] at hsk
    exact MDSState.noConfusion hsk
  · have hsi := hadd.2 i hik.symm
    rw [h.1] at hsi
    exact MDSState.noConfusion hsi

private theorem not_unsatisfiedDS_of_lockedOut {G : SimpleGraph V} {i : V} {s : V → MDSState}
    (h : LockedOut G i s) : ¬ unsatisfiedDS G s i := by
  rintro (hrem | hadd)
  · have hsi : s i = .in_ := hrem.1
    rw [h.1] at hsi
    exact MDSState.noConfusion hsi
  · obtain ⟨k, hik, hkin⟩ := h.2
    rw [hadd.2 k hik] at hkin
    exact MDSState.noConfusion hkin

/-- `LockedIn G i` is preserved by every concurrent Algorithm 1 transition, and `i` does not
move. -/
theorem lockedIn_preserved_concurrent {G : SimpleGraph V} {id : V → ι}
    {i : V} {s s' : V → MDSState} {S : Set V}
    (hlock : LockedIn G i s) (htr : (mdsConcurrentLTS G id).Tr s S s') :
    i ∉ S ∧ LockedIn G i s' := by
  obtain ⟨_, hforb, _, hstay⟩ := htr
  have hi_not : i ∉ S := fun hiS ↦ not_unsatisfiedDS_of_lockedIn hlock (hforb i hiS).1
  refine ⟨hi_not, ?_, ?_⟩
  · rw [hstay i hi_not]
    exact hlock.1
  · intro k hik
    have hk_not : k ∉ S :=
      fun hkS ↦ not_unsatisfiedDS_neighbor_of_lockedIn hlock hik (hforb k hkS).1
    rw [hstay k hk_not]
    exact hlock.2 k hik

/-- `LockedOut G i` is preserved by every concurrent Algorithm 1 transition, and `i` does not
move. -/
theorem lockedOut_preserved_concurrent {G : SimpleGraph V} {id : V → ι}
    {i : V} {s s' : V → MDSState} {S : Set V}
    (hlock : LockedOut G i s) (htr : (mdsConcurrentLTS G id).Tr s S s') :
    i ∉ S ∧ LockedOut G i s' := by
  obtain ⟨_, hforb, _, hstay⟩ := htr
  have hi_not : i ∉ S := fun hiS ↦ not_unsatisfiedDS_of_lockedOut hlock (hforb i hiS).1
  refine ⟨hi_not, ?_, ?_⟩
  · rw [hstay i hi_not]
    exact hlock.1
  · obtain ⟨k, hik, hkin⟩ := hlock.2
    by_cases hkS : k ∈ S
    · have hk_forb : forbiddenDS G id s k := hforb k hkS
      have hk_rem : removableDS G s k := by
        rcases hk_forb.1 with hrem | hadd
        · exact hrem
        · have hsk : s k = .out := hadd.1
          rw [hkin] at hsk
          exact MDSState.noConfusion hsk
      rcases hk_rem.2 i (Or.inl hik.symm) with ⟨_, hi_in⟩ | ⟨k', hik', hk'ne, hk'in⟩
      · rw [hlock.1] at hi_in
        exact MDSState.noConfusion hi_in
      · have hk'_twoHop : k' ∈ twoHopNeighbors G k :=
          mem_twoHopNeighbors_of_common_neighbor hik hik' hk'ne
        have hk'_not : k' ∉ S := fun hk'S ↦
          not_twoHopNeighbors_of_forbiddenDS hk_forb (hforb k' hk'S) hk'_twoHop
        refine ⟨k', hik', ?_⟩
        rw [hstay k' hk'_not]
        exact hk'in
    · refine ⟨k, hik, ?_⟩
      rw [hstay k hkS]
      exact hkin

/-- Any node `i` that moves in a concurrent Algorithm 1 transition enters `Locked G i` right
after the transition. -/
theorem locked_of_mem_concurrent_step {G : SimpleGraph V} {id : V → ι}
    {i : V} {s s' : V → MDSState} {S : Set V}
    (htr : (mdsConcurrentLTS G id).Tr s S s') (hiS : i ∈ S) :
    Locked G i s' := by
  obtain ⟨_, hforb, hflip, hstay⟩ := htr
  have hi_forb : forbiddenDS G id s i := hforb i hiS
  rcases hi_forb.1 with hrem | hadd
  · right
    refine ⟨?_, ?_⟩
    · rw [hflip i hiS, hrem.1, MDSState.flip_in]
    · rcases hrem.2 i (Or.inr rfl) with ⟨hne, _⟩ | ⟨k, hik, _, hkin⟩
      · exact absurd rfl hne
      · have hk_not : k ∉ S := fun hkS ↦
          not_twoHopNeighbors_of_forbiddenDS hi_forb (hforb k hkS) (adj_mem_twoHopNeighbors hik)
        refine ⟨k, hik, ?_⟩
        rw [hstay k hk_not]
        exact hkin
  · left
    refine ⟨?_, ?_⟩
    · rw [hflip i hiS, hadd.1, MDSState.flip_out]
    · intro k hik
      have hk_not : k ∉ S := fun hkS ↦
        not_twoHopNeighbors_of_forbiddenDS hi_forb (hforb k hkS) (adj_mem_twoHopNeighbors hik)
      rw [hstay k hk_not]
      exact hadd.2 k hik

/-- `Locked G i` is preserved across multi-step concurrent executions, and node `i`'s local
state remains constant forever once locked. -/
theorem locked_mTr_concurrent {G : SimpleGraph V} {id : V → ι}
    {i : V} {s t : V → MDSState} {Ss : List (Set V)}
    (hlock : Locked G i s) (hmtr : (mdsConcurrentLTS G id).MTr s Ss t) :
    Locked G i t ∧ t i = s i := by
  induction hmtr with
  | refl => exact ⟨hlock, rfl⟩
  | stepL htr _ ih =>
    rcases hlock with hin | hout
    · obtain ⟨hi_not, hin'⟩ := lockedIn_preserved_concurrent hin htr
      obtain ⟨hlock_t, ht_eq⟩ := ih (Or.inl hin')
      exact ⟨hlock_t, ht_eq.trans (htr.2.2.2 i hi_not)⟩
    · obtain ⟨hi_not, hout'⟩ := lockedOut_preserved_concurrent hout htr
      obtain ⟨hlock_t, ht_eq⟩ := ih (Or.inr hout')
      exact ⟨hlock_t, ht_eq.trans (htr.2.2.2 i hi_not)⟩

/-- Every single-node transition of `mdsLTS G id` is a singleton concurrent transition of
`mdsConcurrentLTS G id`. -/
theorem mdsLTS_tr_to_concurrent {G : SimpleGraph V} {id : V → ι}
    {s s' : V → MDSState} {i : V} (htr : (mdsLTS G id).Tr s i s') :
    (mdsConcurrentLTS G id).Tr s {i} s' := by
  refine ⟨Set.singleton_nonempty i, ?_, ?_, ?_⟩
  · intro j hj
    rw [Set.mem_singleton_iff.mp hj]
    exact htr.1
  · intro j hj
    rw [Set.mem_singleton_iff.mp hj]
    exact htr.2.1
  · intro k hk
    exact htr.2.2 k (Set.mem_singleton_iff.not.mp hk)

/-- Every execution of `mdsLTS G id` lifts to an execution of `mdsConcurrentLTS G id` with
the same state sequence. -/
theorem mdsLTS_execution_to_concurrent {G : SimpleGraph V} {id : V → ι}
    {s t : V → MDSState} {μs : List V} {ss : List (V → MDSState)}
    (hex : (mdsLTS G id).Execution s μs t ss) :
    (mdsConcurrentLTS G id).Execution s (μs.map fun i ↦ ({i} : Set V)) t ss := by
  induction hex with
  | refl s => exact LTS.Execution.refl s
  | stepL htr _ ih => exact LTS.Execution.stepL (mdsLTS_tr_to_concurrent htr) ih

/-- **Lemma 1 (concurrent form)** (`lemma:ds-no-step-back`, `main.tex:313-325`):
During any concurrent execution of Algorithm 1, once a node `i` changes state between two
indices `a < b`, its state never changes again (and in particular never revisits its older
state `ss[a] i`). -/
theorem mdsConcurrentLTS_no_revisit {G : SimpleGraph V} {id : V → ι}
    {s t : V → MDSState} {Ss : List (Set V)} {ss : List (V → MDSState)}
    (hex : (mdsConcurrentLTS G id).Execution s Ss t ss) :
    ∀ (i : V) (a b c : ℕ) (_ : a < b) (_ : b < c) (hc : c < ss.length),
      ss[a] i ≠ ss[b] i → ss[c] i = ss[b] i := by
  intro i a b c hab hbc hc hne
  have hexist : ∃ (k : ℕ) (_ : a ≤ k) (_ : k < b),
      (ss[k]'(by omega)) i ≠ (ss[k + 1]'(by omega)) i := by
    by_contra hno
    push Not at hno
    have hconst : ∀ (m : ℕ) (_ : a ≤ m) (_ : m ≤ b), (ss[m]'(by omega)) i = ss[a] i := by
      intro m ham hmb
      induction m with
      | zero =>
        have ha0 : a = 0 := Nat.eq_zero_of_le_zero ham
        subst ha0
        rfl
      | succ m ih =>
        rcases Nat.eq_or_lt_of_le ham with rfl | hlt
        · rfl
        · have hm_lt : m < b := Nat.lt_of_succ_le hmb
          have hm_ge : a ≤ m := Nat.le_of_lt_succ hlt
          rw [← hno m hm_ge hm_lt]
          exact ih hm_ge (le_of_lt hm_lt)
    exact hne (hconst b (le_of_lt hab) le_rfl).symm
  obtain ⟨k, _, hkb, hk_ne⟩ := hexist
  have hk_mu : k < Ss.length := by have := hex.length; omega
  have htr_k := hex.trans k hk_mu
  have hi_mem : i ∈ Ss[k] := by
    by_contra hni
    exact hk_ne (htr_k.2.2.2 i hni).symm
  have hlock : Locked G i ss[k + 1] := locked_of_mem_concurrent_step htr_k hi_mem
  have hdrop_b := (hex.take b (lt_trans hbc hc)).drop (k + 1) (by
    rw [List.length_take]; omega)
  have hmtr_b : (mdsConcurrentLTS G id).MTr ss[k + 1] ((Ss.take b).drop (k + 1)) ss[b] := by
    have h := hdrop_b.to_mTr
    simpa only [List.getElem_take] using h
  have hdrop_c := (hex.take c hc).drop (k + 1) (by
    rw [List.length_take]; omega)
  have hmtr_c : (mdsConcurrentLTS G id).MTr ss[k + 1] ((Ss.take c).drop (k + 1)) ss[c] := by
    have h := hdrop_c.to_mTr
    simpa only [List.getElem_take] using h
  have hbeq : ss[b] i = ss[k + 1] i := (locked_mTr_concurrent hlock hmtr_b).2
  have hceq : ss[c] i = ss[k + 1] i := (locked_mTr_concurrent hlock hmtr_c).2
  exact hceq.trans hbeq.symm

/-- **Lemma 1** (`lemma:ds-no-step-back`, `main.tex:313-325`):
Any node in an input graph does not revisit its older state while executing under Algorithm 1
(`mdsLTS G id`). -/
theorem lemma_ds_no_step_back {G : SimpleGraph V} {id : V → ι}
    {s t : V → MDSState} {μs : List V} {ss : List (V → MDSState)}
    (hex : (mdsLTS G id).Execution s μs t ss) :
    ExecutionNoRevisit ss := by
  rw [executionNoRevisit_iff]
  intro i a b c hab hbc hc hne heq
  have hstay := mdsConcurrentLTS_no_revisit (mdsLTS_execution_to_concurrent hex)
    i a b c hab hbc hc hne
  exact hne (heq.symm.trans hstay)

/-- Every node changes state at most once in any single-node execution of Algorithm 1. -/
theorem mdsLTS_node_moves_at_most_once {G : SimpleGraph V} {id : V → ι}
    {s t : V → MDSState} {μs : List V} {ss : List (V → MDSState)}
    (hex : (mdsLTS G id).Execution s μs t ss) (i : V) :
    ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < μs.length) (hk₂ : k₂ < μs.length),
      μs[k₁] = i → μs[k₂] = i → k₁ = k₂ := by
  intro k₁ k₂ hk₁ hk₂ heq₁ heq₂
  by_contra hne
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this k₂ k₁ hk₂ hk₁ heq₂ heq₁ (Ne.symm hne)
      (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne))
  have hlen : ss.length = μs.length + 1 := hex.length
  have htr₁ := hex.trans k₁ hk₁
  have htr₂ := hex.trans k₂ hk₂
  rw [heq₁] at htr₁
  rw [heq₂] at htr₂
  have hne₁ : ss[k₁] i ≠ ss[k₁ + 1] i := by
    rw [htr₁.2.1]
    exact (MDSState.flip_ne _).symm
  have hstay : ss[k₂ + 1] i = ss[k₁ + 1] i :=
    mdsConcurrentLTS_no_revisit (mdsLTS_execution_to_concurrent hex)
      i k₁ (k₁ + 1) (k₂ + 1) (Nat.lt_succ_self _) (by omega) (by omega) hne₁
  have hstay₂ : ss[k₂] i = ss[k₁ + 1] i := by
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hsucc | hlt'
    · subst hsucc
      rfl
    · exact mdsConcurrentLTS_no_revisit (mdsLTS_execution_to_concurrent hex)
        i k₁ (k₁ + 1) k₂ (Nat.lt_succ_self _) hlt' (by omega) hne₁
  have hne₂ : ss[k₂] i ≠ ss[k₂ + 1] i := by
    rw [htr₂.2.1]
    exact (MDSState.flip_ne _).symm
  exact hne₂ (hstay₂.trans hstay.symm)

end LemmaNoStepBack

section SelfStabilizationAndConvergence

variable {V : Type u} {ι : Type v} [LinearOrder ι]

/-- **Corollary 2 (concurrent form)** (`main.tex:418-420`):
every concurrent execution of Algorithm 1 on a finite graph of `n = Fintype.card V` vertices
takes at most `n` moves. -/
theorem mdsConcurrentLTS_mTr_length_le_card [Fintype V] {G : SimpleGraph V} {id : V → ι}
    {s₀ t : V → MDSState} {Ss : List (Set V)}
    (hmtr : (mdsConcurrentLTS G id).MTr s₀ Ss t) :
    Ss.length ≤ Fintype.card V := by
  obtain ⟨ss, hex⟩ := LTS.Execution.of_mTr hmtr
  have hnorev : ExecutionNoRevisit ss := by
    rw [executionNoRevisit_iff]
    intro i a b c hab hbc hc hne heq
    exact hne (heq.symm.trans (mdsConcurrentLTS_no_revisit hex i a b c hab hbc hc hne))
  have hstep : ∀ k (hk : k < ss.length - 1), ∃ i : V, ss[k] i ≠ ss[k + 1] i := by
    intro k hk
    have hk_mu : k < Ss.length := by have := hex.length; omega
    have htr := hex.trans k hk_mu
    obtain ⟨i, hiS⟩ := htr.1
    refine ⟨i, ?_⟩
    rw [htr.2.2.1 i hiS]
    exact (MDSState.flip_ne _).symm
  have hbd := length_le_sum_card_sub_one_of_no_revisit hex.length_ss_pos hstep hnorev
  simp only [MDSState.card_eq_two, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hbd
  have hlen := hex.length
  omega

/-- **Corollary 2 (single-move length bound)** (`main.tex:418-420`):
every single-node execution of Algorithm 1 on `n = Fintype.card V` vertices takes at most `n`
moves. -/
theorem mdsLTS_mTr_length_le_card [Fintype V] {G : SimpleGraph V} {id : V → ι}
    {s₀ t : V → MDSState} {μs : List V}
    (hmtr : (mdsLTS G id).MTr s₀ μs t) :
    μs.length ≤ Fintype.card V := by
  obtain ⟨ss, hex⟩ := LTS.Execution.of_mTr hmtr
  have hconc := (mdsLTS_execution_to_concurrent hex).to_mTr
  have hbd := mdsConcurrentLTS_mTr_length_le_card hconc
  simpa only [List.length_map] using hbd

/-- **Corollary 2 (`Cslib.LTS.BoundedUpTo` form)**: Algorithm 1 (`mdsLTS G id`) has every
execution of length strictly less than `n + 1` (i.e., at most `n = Fintype.card V` moves). -/
theorem mdsLTS_boundedUpTo_card [Fintype V] (G : SimpleGraph V) (id : V → ι) :
    (mdsLTS G id).BoundedUpTo (Fintype.card V + 1) := by
  intro s₀ μs t hmtr
  have hbd := mdsLTS_mTr_length_le_card hmtr
  omega

/-- Concurrent Algorithm 1 (`mdsConcurrentLTS G id`) has every execution of length strictly
less than `n + 1` (i.e., at most `n = Fintype.card V` moves). -/
theorem mdsConcurrentLTS_boundedUpTo_card [Fintype V] (G : SimpleGraph V) (id : V → ι) :
    (mdsConcurrentLTS G id).BoundedUpTo (Fintype.card V + 1) := by
  intro s₀ Ss t hmtr
  have hbd := mdsConcurrentLTS_mTr_length_le_card hmtr
  omega

/-- **Corollary 2** (`main.tex:418-420`): starting from any initial global state `s₀`,
Algorithm 1 converges in at most `n = Fintype.card V` moves to a terminal minimal dominating
set (and no execution from `s₀` can exceed `n` moves). -/
theorem corollary_ds_ll_converges_in_n_moves [Fintype V]
    {G : SimpleGraph V} {id : V → ι} (hid : Function.Injective id)
    (s₀ : V → MDSState) :
    (∀ μs t, (mdsLTS G id).MTr s₀ μs t → μs.length ≤ Fintype.card V) ∧
    ∃ (μs : List V) (t : V → MDSState),
      (mdsLTS G id).MTr s₀ μs t ∧
      μs.length ≤ Fintype.card V ∧
      (mdsLTS G id).IsTerminal t ∧
      IsMinimalDominatingSet G (domSetOfState t) := by
  refine ⟨fun μs t hmtr ↦ mdsLTS_mTr_length_le_card hmtr, ?_⟩
  have hmax : ∀ (k : ℕ) (s : V → MDSState) (μs : List V),
      (mdsLTS G id).MTr s₀ μs s → k + μs.length = Fintype.card V →
      ∃ (μs' : List V) (t : V → MDSState),
        (mdsLTS G id).MTr s₀ μs' t ∧ (mdsLTS G id).IsTerminal t := by
    intro k
    induction k with
    | zero =>
      intro s μs hmtr hlen
      refine ⟨μs, s, hmtr, fun a s' htr ↦ ?_⟩
      have hbd := mdsLTS_mTr_length_le_card (LTS.MTr.stepR (mdsLTS G id) hmtr htr)
      simp only [List.length_append, List.length_singleton] at hbd
      omega
    | succ k ih =>
      intro s μs hmtr hlen
      by_cases hterm : (mdsLTS G id).IsTerminal s
      · exact ⟨μs, s, hmtr, hterm⟩
      · have hex : ∃ a s', (mdsLTS G id).Tr s a s' := by
          by_contra hno
          exact hterm fun a s' htr ↦ hno ⟨a, s', htr⟩
        obtain ⟨a, s', htr⟩ := hex
        exact ih s' (μs ++ [a]) (LTS.MTr.stepR (mdsLTS G id) hmtr htr) (by
          simp only [List.length_append, List.length_singleton]; omega)
  obtain ⟨μs, t, hmtr, hterm⟩ := hmax (Fintype.card V) s₀ [] LTS.MTr.refl (by simp)
  exact ⟨μs, t, hmtr, mdsLTS_mTr_length_le_card hmtr, hterm,
    (isTerminal_mdsLTS_iff_isMinimalDominatingSet hid t).mp hterm⟩

/-- **Theorem 1 (self-stabilization part)** (`theorem:ds-ll`, `main.tex:327-339`):
For every finite simple graph `G` and injective identifier assignment `id : V → ι`,
Algorithm 1 (modeled via its stuttering completion `mdsStutteringLTS G id`) is
self-stabilizing with respect to the set of minimal dominating sets
`{s | IsMinimalDominatingSet G (domSetOfState s)}`, in the sense of
`Cslib.Distributed.SelfStabilization.SelfStabilizing`. -/
theorem theorem_ds_ll_selfStabilizing [Finite V]
    {G : SimpleGraph V} {id : V → ι} (hid : Function.Injective id) :
    SelfStabilizing (mdsStutteringLTS G id)
      {s : V → MDSState | IsMinimalDominatingSet G (domSetOfState s)} := by
  let _ : Fintype V := Fintype.ofFinite V
  have hclosed : ∀ ⦃s⦄, IsMinimalDominatingSet G (domSetOfState s) →
      ∀ ⦃a s'⦄, (mdsStutteringLTS G id).Tr s a s' →
        IsMinimalDominatingSet G (domSetOfState s') := by
    intro s hs a s' htr
    cases a with
    | none =>
      rw [htr.2]
      exact hs
    | some i =>
      exfalso
      exact (not_unsatisfiedDS_iff_isMinimalDominatingSet G s).mpr hs i htr.1.1
  have hnoterm : ∀ s, ¬ (mdsStutteringLTS G id).IsTerminal s := by
    intro s hterm
    by_cases hmds : IsMinimalDominatingSet G (domSetOfState s)
    · refine hterm none s ⟨?_, rfl⟩
      intro i hforb
      exact (not_unsatisfiedDS_iff_isMinimalDominatingSet G s).mpr hmds i hforb.1
    · obtain ⟨i, hi⟩ := exists_forbiddenDS_of_not_isMinimalDominatingSet hid hmds
      classical
      refine hterm (some i) (Function.update s i (s i).flip) ⟨hi, ?_, ?_⟩
      · simp only [Function.update_self]
      · intro k hk
        simp only [Function.update_of_ne hk]
  have hclosed_mTr : ∀ ⦃u v : V → MDSState⦄ {l : List (Option V)},
      (mdsStutteringLTS G id).MTr u l v →
      IsMinimalDominatingSet G (domSetOfState u) →
      IsMinimalDominatingSet G (domSetOfState v) := by
    intro u v l hm hu
    induction hm with
    | refl => exact hu
    | stepL htr _ ih => exact ih (hclosed hu htr)
  have hbound : ∀ ⦃s₀ μs s'⦄, (mdsStutteringLTS G id).MTr s₀ μs s' →
      Fintype.card V ≤ μs.length → IsMinimalDominatingSet G (domSetOfState s') := by
    intro s₀ μs s' hmtr hlen
    by_cases hnone : none ∈ μs
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hnone
      obtain ⟨s₁, _, hrest⟩ := LTS.MTr.split hmtr
      rw [LTS.MTr.cons_iff] at hrest
      obtain ⟨s₂, htr_none, htail⟩ := hrest
      have hs₁_mds : IsMinimalDominatingSet G (domSetOfState s₁) := by
        by_contra hnot
        obtain ⟨i, hi⟩ := exists_forbiddenDS_of_not_isMinimalDominatingSet hid hnot
        exact htr_none.1 i hi
      exact hclosed_mTr htail (hclosed hs₁_mds htr_none)
    · have hlift : ∀ ⦃s t⦄ {l : List (Option V)},
          (mdsStutteringLTS G id).MTr s l t → none ∉ l →
          ∃ l' : List V, l'.length = l.length ∧ (mdsLTS G id).MTr s l' t := by
        intro s t l hm hn
        induction hm with
        | refl => exact ⟨[], rfl, LTS.MTr.refl⟩
        | @stepL _ a _ _ _ htr _ ih =>
          cases a with
          | none => exact absurd List.mem_cons_self hn
          | some i =>
            obtain ⟨ls, hls_len, hls_mtr⟩ := ih fun h ↦ hn (List.mem_cons_of_mem _ h)
            exact ⟨i :: ls, by simp [hls_len], LTS.MTr.stepL htr hls_mtr⟩
      obtain ⟨l', hl'_len, hl'_mtr⟩ := hlift hmtr hnone
      rw [← isTerminal_mdsLTS_iff_isMinimalDominatingSet hid s']
      intro i s'' htr
      have hbd := mdsLTS_mTr_length_le_card (LTS.MTr.stepR (mdsLTS G id) hl'_mtr htr)
      simp only [List.length_append, List.length_singleton] at hbd
      omega
  exact SelfStabilizing.of_mTr_bound (Fintype.card V) hclosed hnoterm hbound

end SelfStabilizationAndConvergence

end Papers.arxiv_2209_14703
