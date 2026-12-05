module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Kupfer, Noam Nisan, "Finding a Hidden
   Edge", arXiv:2207.02344, https://arxiv.org/abs/2207.02344. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import CslibFrontier.Computability.RandomizedCost
public import CslibFrontier.Probability.Product

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Union
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finding a Hidden Edge: Query Model, Graph Families, and Subset Sampling

Core definitions for Ron Kupfer and Noam Nisan, *"Finding a Hidden Edge"* (`arXiv:2207.02344`,
Section 3 and Section 6).

## Main definitions

* `isQuery`: Independent Set (IS) / edge-detecting query `Q : 2^V → Bool` (Section 3).
* `FindsEdge` and `SingleEdgeMsg` / `SolvesSingleEdge`: edge-finding and single-edge-recovery
  specifications.
* `DetNonAdaptiveAlg`, `RandNonAdaptiveAlg`, `isRandomizedCost`: deterministic and randomized
  non-adaptive IS query algorithms bridged to `Cslib.RandomizedCost`.
* `DetAdaptiveAlg`, `RandAdaptiveAlg`, `adaptiveRandomizedCost`: `r`-round adaptive IS query
  algorithms.
* `IsSingletonGraph`, `IsStarGraph`, `IsStarWithCenter`, `IsCliqueGraph`, `IsMatchingGraph`,
  `IsOverlappingProductGraph`: the five special graph families of Section 3.
* `partitionGraph`: the partition graph `H` of a vertex partition (Section 6).
* `coinPMF`, `subsetPMF`: Bernoulli coin and product subset distribution `𝓤_p(A)` (Section 3).

## Main results

* `isQuery_eq_true_iff_not_isIndepSet`: equivalence between IS queries and `SimpleGraph.IsIndepSet`.
* `isQuery_partitionGraph`: simulation of size-`≥ 2` IS queries on `partitionGraph` by queries
  on `G`.
* `subsetPMF_apply_of_subset`, `subsetPMF_include_exclude`,
  `subsetPMF_include_exclude_no_bad_edges`: exact mass and inclusion-exclusion bounds for `𝓤_p(A)`.
-/

public section

namespace Papers.arxiv_2207_02344

open scoped NNReal ENNReal

section QueryModel

variable {V : Type*}

/-- An Independent Set (IS) query `Q_G(S)` returns `true` iff the vertex subset `S` contains both
endpoints of at least one edge of `G` (Section 3, Definition 1). -/
noncomputable def isQuery (G : SimpleGraph V) (S : Finset V) : Bool := by
  classical exact decide (∃ u ∈ S, ∃ v ∈ S, G.Adj u v)

lemma isQuery_eq_true_iff (G : SimpleGraph V) (S : Finset V) :
    isQuery G S = true ↔ ∃ u ∈ S, ∃ v ∈ S, G.Adj u v := by
  classical
  simp [isQuery]

lemma isQuery_eq_false_iff (G : SimpleGraph V) (S : Finset V) :
    isQuery G S = false ↔ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by
  classical
  simp [isQuery]

lemma isQuery_eq_true_iff_not_isIndepSet (G : SimpleGraph V) (S : Finset V) :
    isQuery G S = true ↔ ¬ G.IsIndepSet (S : Set V) := by
  rw [isQuery_eq_true_iff]
  simp only [SimpleGraph.IsIndepSet, Set.Pairwise, Finset.mem_coe, not_forall, Classical.not_not]
  constructor
  · rintro ⟨u, hu, v, hv, hadj⟩
    exact ⟨u, hu, v, hv, hadj.ne, hadj⟩
  · rintro ⟨u, hu, v, hv, _, hadj⟩
    exact ⟨u, hu, v, hv, hadj⟩

lemma isQuery_eq_false_iff_isIndepSet (G : SimpleGraph V) (S : Finset V) :
    isQuery G S = false ↔ G.IsIndepSet (S : Set V) := by
  rw [Bool.eq_false_iff, ne_eq, isQuery_eq_true_iff_not_isIndepSet, not_not]

lemma isQuery_eq_true_iff_exists_edge (G : SimpleGraph V) (S : Finset V) :
    isQuery G S = true ↔ ∃ e ∈ G.edgeSet, ∀ v ∈ e, v ∈ S := by
  rw [isQuery_eq_true_iff]
  constructor
  · rintro ⟨u, hu, v, hv, hadj⟩
    refine ⟨s(u, v), hadj, ?_⟩
    intro w hw
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
  · rintro ⟨e, he, hsub⟩
    induction e using Sym2.ind with
    | _ u v =>
      exact ⟨u, hsub u (Sym2.mem_mk_left u v), v, hsub v (Sym2.mem_mk_right u v), he⟩

lemma isQuery_bot (S : Finset V) : isQuery (⊥ : SimpleGraph V) S = false := by
  rw [isQuery_eq_false_iff]
  intro u _ v _
  simp

lemma isQuery_of_card_le_one (G : SimpleGraph V) {S : Finset V} (hS : S.card ≤ 1) :
    isQuery G S = false := by
  rw [isQuery_eq_false_iff]
  intro u hu v hv hadj
  have huv : u = v := Finset.card_le_one.mp hS u hu v hv
  exact hadj.ne huv

lemma isQuery_pair [DecidableEq V] (G : SimpleGraph V) (u v : V) :
    isQuery G {u, v} = true ↔ G.Adj u v := by
  rw [isQuery_eq_true_iff]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab.ne rfl).elim
    · exact hab
    · exact hab.symm
    · exact (hab.ne rfl).elim
  · intro h
    exact ⟨u, by simp, v, by simp, h⟩

lemma isQuery_mono_subset (G : SimpleGraph V) {S T : Finset V} (hST : S ⊆ T)
    (hS : isQuery G S = true) : isQuery G T = true := by
  rw [isQuery_eq_true_iff] at hS ⊢
  rcases hS with ⟨u, hu, v, hv, hadj⟩
  exact ⟨u, hST hu, v, hST hv, hadj⟩

lemma isQuery_univ_eq_true_iff [Fintype V] (G : SimpleGraph V) :
    isQuery G Finset.univ = true ↔ G.edgeSet.Nonempty := by
  rw [isQuery_eq_true_iff_exists_edge]
  simp [Set.Nonempty]

/-- Correctness of an edge-finding output on `G`: never outputs a non-edge, and outputs an edge
whenever `G` is non-empty. -/
@[expose] def FindsEdge (G : SimpleGraph V) (out : Option (Sym2 V)) : Prop :=
  (∀ e : Sym2 V, out = some e → e ∈ G.edgeSet) ∧ (G.edgeSet.Nonempty → out.isSome)

lemma findsEdge_some_iff (G : SimpleGraph V) (e : Sym2 V) :
    FindsEdge G (some e) ↔ e ∈ G.edgeSet := by
  simp [FindsEdge]

lemma findsEdge_none_iff (G : SimpleGraph V) :
    FindsEdge G none ↔ G.edgeSet = ∅ := by
  simp [FindsEdge]

lemma findsEdge_iff_of_nonempty {G : SimpleGraph V} (hG : G.edgeSet.Nonempty)
    (out : Option (Sym2 V)) :
    FindsEdge G out ↔ ∃ e ∈ G.edgeSet, out = some e := by
  cases out with
  | none =>
    simp [FindsEdge, hG]
  | some e =>
    simp [FindsEdge]

/-- Output type for single-edge identification with multiplicity detection (Proposition 1 and
Appendix B.1). -/
inductive SingleEdgeMsg (V : Type*) where
  | none : SingleEdgeMsg V
  | edge (e : Sym2 V) : SingleEdgeMsg V
  | moreThanOne : SingleEdgeMsg V
  deriving DecidableEq

/-- Specification of Proposition 1: returns `none` if `|E| = 0`, `edge e` if `E = {e}`, and
`moreThanOne` if `|E| > 1`. -/
@[expose] def SolvesSingleEdge (G : SimpleGraph V) (out : SingleEdgeMsg V) : Prop :=
  (G.edgeSet = ∅ → out = .none) ∧
  (∀ e : Sym2 V, G.edgeSet = {e} → out = .edge e) ∧
  (G.edgeSet.Nontrivial → out = .moreThanOne)

lemma solvesSingleEdge_eq_edge_iff (G : SimpleGraph V) {out : SingleEdgeMsg V}
    (h : SolvesSingleEdge G out) (e : Sym2 V) :
    out = .edge e ↔ G.edgeSet = {e} := by
  constructor
  · intro hout
    rcases Set.eq_empty_or_nonempty G.edgeSet with h0 | ⟨e₀, he₀⟩
    · have := h.1 h0; rw [hout] at this; cases this
    · by_cases hnt : G.edgeSet.Nontrivial
      · have := h.2.2 hnt; rw [hout] at this; cases this
      · have hsub : G.edgeSet.Subsingleton := Set.not_nontrivial_iff.mp hnt
        have hsing : G.edgeSet = {e₀} := Set.Subsingleton.eq_singleton_of_mem hsub he₀
        have := h.2.1 e₀ hsing
        rw [hout] at this
        injection this with hee₀
        rwa [hee₀]
  · exact h.2.1 e

/-- A deterministic non-adaptive IS query algorithm with `numQueries` fixed queries (Section 3). -/
@[ext]
structure DetNonAdaptiveAlg (V α : Type*) where
  /-- Number of queries asked in parallel. -/
  numQueries : ℕ
  /-- The family of vertex subsets queried in parallel. -/
  queries : Fin numQueries → Finset V
  /-- Decoder mapping query answers to an output. -/
  decode : (Fin numQueries → Bool) → α

/-- Query answer vector produced by `alg` on graph `G`. -/
@[expose] noncomputable def DetNonAdaptiveAlg.answers {α : Type*} (alg : DetNonAdaptiveAlg V α)
    (G : SimpleGraph V) : Fin alg.numQueries → Bool :=
  fun i => isQuery G (alg.queries i)

lemma DetNonAdaptiveAlg.answers_apply {α : Type*} (alg : DetNonAdaptiveAlg V α)
    (G : SimpleGraph V) (i : Fin alg.numQueries) :
    alg.answers G i = isQuery G (alg.queries i) := rfl

lemma DetNonAdaptiveAlg.answers_mk {α : Type*} (q : ℕ) (queries : Fin q → Finset V)
    (decode : (Fin q → Bool) → α) (G : SimpleGraph V) :
    (DetNonAdaptiveAlg.mk q queries decode).answers G = fun i => isQuery G (queries i) := rfl

/-- Output of `alg` on graph `G`. -/
@[expose] noncomputable def DetNonAdaptiveAlg.eval {α : Type*} (alg : DetNonAdaptiveAlg V α)
    (G : SimpleGraph V) : α :=
  alg.decode (alg.answers G)

lemma DetNonAdaptiveAlg.eval_eq_decode {α : Type*} (alg : DetNonAdaptiveAlg V α)
    (G : SimpleGraph V) :
    alg.eval G = alg.decode (alg.answers G) := rfl

lemma DetNonAdaptiveAlg.eval_mk {α : Type*} (q : ℕ) (queries : Fin q → Finset V)
    (decode : (Fin q → Bool) → α) (G : SimpleGraph V) :
    (DetNonAdaptiveAlg.mk q queries decode).eval G = decode (fun i => isQuery G (queries i)) := rfl

lemma DetNonAdaptiveAlg.eval_eq_of_answers_eq {α : Type*} (alg : DetNonAdaptiveAlg V α)
    {G₁ G₂ : SimpleGraph V} (h : ∀ i, isQuery G₁ (alg.queries i) = isQuery G₂ (alg.queries i)) :
    alg.eval G₁ = alg.eval G₂ := by
  unfold DetNonAdaptiveAlg.eval DetNonAdaptiveAlg.answers
  congr 1
  exact funext h

/-- `alg` deterministically finds an edge for every graph in `Family`. -/
@[expose] def DetFindsEdge (alg : DetNonAdaptiveAlg V (Option (Sym2 V)))
    (Family : Set (SimpleGraph V)) : Prop :=
  ∀ G ∈ Family, FindsEdge G (alg.eval G)

/-- Bridge from non-adaptive IS algorithms to `Cslib.RandomizedCost`, enabling direct use of
Yao's minimax principle (`Cslib.RandomizedCost.Solves.exists_distributionalError_le`). -/
@[expose] noncomputable def isRandomizedCost (V α : Type*) :
    Cslib.RandomizedCost (DetNonAdaptiveAlg V α) (SimpleGraph V) α where
  eval alg G := alg.eval G
  cost alg := alg.numQueries

/-- A randomized non-adaptive IS algorithm is a probability distribution (`PMF`) over deterministic
non-adaptive IS algorithms (Section 3). -/
abbrev RandNonAdaptiveAlg (V α : Type*) := PMF (DetNonAdaptiveAlg V α)

/-- Every algorithm in the support of `μ` makes at most `q` queries. -/
@[expose] def RandQueryBound {α : Type*} (μ : RandNonAdaptiveAlg V α) (q : ℕ) : Prop :=
  ∀ alg ∈ μ.support, alg.numQueries ≤ q

/-- `μ` finds an edge on every graph in `Family` with error probability at most `ε`. -/
@[expose] def RandFindsEdge (μ : RandNonAdaptiveAlg V (Option (Sym2 V)))
    (Family : Set (SimpleGraph V)) (ε : ℝ) : Prop :=
  (isRandomizedCost V (Option (Sym2 V))).Solves μ ε FindsEdge Family

/-- One-sided error guarantee: no algorithm in the support of `μ` ever outputs a non-edge
(Section 4.2, Remark after Lemma 2). -/
@[expose] def ZeroFalsePositive (μ : RandNonAdaptiveAlg V (Option (Sym2 V))) : Prop :=
  ∀ alg ∈ μ.support, ∀ G : SimpleGraph V, ∀ e : Sym2 V, alg.eval G = some e → e ∈ G.edgeSet

lemma randFindsEdge_iff (μ : RandNonAdaptiveAlg V (Option (Sym2 V)))
    (Family : Set (SimpleGraph V)) (ε : ℝ) :
    RandFindsEdge μ Family ε ↔
      ∀ G ∈ Family, (μ.toOuterMeasure {alg | ¬ FindsEdge G (alg.eval G)}).toReal ≤ ε := by
  rfl

/-- Yao's principle for non-adaptive IS algorithms, directly from
`Cslib.RandomizedCost.Solves.exists_distributionalError_le`. -/
theorem exists_det_of_randFindsEdge {μ : RandNonAdaptiveAlg V (Option (Sym2 V))}
    {Family : Set (SimpleGraph V)} {ε : ℝ} {q : ℕ}
    (hsolve : RandFindsEdge μ Family ε) (hq : RandQueryBound μ q)
    (ν : PMF (SimpleGraph V)) (hν : ∀ G ∈ ν.support, G ∈ Family) :
    ∃ alg : DetNonAdaptiveAlg V (Option (Sym2 V)),
      alg.numQueries ≤ q ∧
      (ν.toOuterMeasure {G | ¬ FindsEdge G (alg.eval G)}).toReal ≤ ε := by
  obtain ⟨alg, halg_supp, herr⟩ := hsolve.exists_distributionalError_le ν hν
  exact ⟨alg, hq alg halg_supp, herr⟩

/-- An `r`-round adaptive deterministic IS query algorithm (Section 3 and Section 6). -/
inductive DetAdaptiveAlg (V α : Type*) : ℕ → Type _ where
  | done (out : α) : DetAdaptiveAlg V α 0
  | round {r : ℕ} (q : ℕ) (queries : Fin q → Finset V)
      (next : (Fin q → Bool) → DetAdaptiveAlg V α r) : DetAdaptiveAlg V α (r + 1)

/-- Evaluate an `r`-round deterministic adaptive IS algorithm on graph `G`. -/
@[expose] noncomputable def DetAdaptiveAlg.eval {α : Type*} :
    ∀ {r : ℕ}, DetAdaptiveAlg V α r → SimpleGraph V → α
  | _, .done out, _ => out
  | _, .round _ queries next, G => (next (fun i => isQuery G (queries i))).eval G

lemma DetAdaptiveAlg.eval_done {α : Type*} (out : α) (G : SimpleGraph V) :
    (DetAdaptiveAlg.done out : DetAdaptiveAlg V α 0).eval G = out := rfl

lemma DetAdaptiveAlg.eval_round {α : Type*} {r : ℕ} (q : ℕ) (queries : Fin q → Finset V)
    (next : (Fin q → Bool) → DetAdaptiveAlg V α r) (G : SimpleGraph V) :
    (DetAdaptiveAlg.round q queries next).eval G =
      (next (fun i => isQuery G (queries i))).eval G := rfl

/-- Actual number of queries made by an `r`-round adaptive algorithm on a specific graph `G`. -/
@[expose] noncomputable def DetAdaptiveAlg.queriesOn {α : Type*} :
    ∀ {r : ℕ}, DetAdaptiveAlg V α r → SimpleGraph V → ℕ
  | _, .done _, _ => 0
  | _, .round q queries next, G => q + (next (fun i => isQuery G (queries i))).queriesOn G

/-- Worst-case total query count of an `r`-round adaptive algorithm over all answer paths. -/
@[expose] def DetAdaptiveAlg.maxQueries {α : Type*} :
    ∀ {r : ℕ}, DetAdaptiveAlg V α r → ℕ
  | _, .done _ => 0
  | _, .round q _ next => q + Finset.univ.sup (fun ans => (next ans).maxQueries)

lemma DetAdaptiveAlg.maxQueries_done {α : Type*} (out : α) :
    (DetAdaptiveAlg.done out : DetAdaptiveAlg V α 0).maxQueries = 0 := rfl

lemma DetAdaptiveAlg.maxQueries_round {α : Type*} {r : ℕ} (q : ℕ) (queries : Fin q → Finset V)
    (next : (Fin q → Bool) → DetAdaptiveAlg V α r) :
    (DetAdaptiveAlg.round q queries next).maxQueries =
      q + Finset.univ.sup (fun ans => (next ans).maxQueries) := rfl

lemma DetAdaptiveAlg.queriesOn_le_maxQueries {α : Type*} :
    ∀ {r : ℕ} (alg : DetAdaptiveAlg V α r) (G : SimpleGraph V),
      alg.queriesOn G ≤ alg.maxQueries
  | _, .done _, _ => le_rfl
  | _, .round q queries next, G => by
    simp only [DetAdaptiveAlg.queriesOn, DetAdaptiveAlg.maxQueries]
    have hle := queriesOn_le_maxQueries (next (fun i => isQuery G (queries i))) G
    have hsup : (next (fun i => isQuery G (queries i))).maxQueries ≤
        Finset.univ.sup (fun ans => (next ans).maxQueries) :=
      Finset.le_sup (f := fun ans => (next ans).maxQueries) (Finset.mem_univ _)
    omega

/-- Lift a non-adaptive algorithm to a 1-round adaptive algorithm. -/
def DetNonAdaptiveAlg.toAdaptive {α : Type*} (alg : DetNonAdaptiveAlg V α) :
    DetAdaptiveAlg V α 1 :=
  .round alg.numQueries alg.queries (fun ans => .done (alg.decode ans))

@[simp]
lemma DetNonAdaptiveAlg.eval_toAdaptive {α : Type*} (alg : DetNonAdaptiveAlg V α)
    (G : SimpleGraph V) :
    alg.toAdaptive.eval G = alg.eval G := by
  unfold DetNonAdaptiveAlg.toAdaptive DetAdaptiveAlg.eval DetNonAdaptiveAlg.eval
    DetNonAdaptiveAlg.answers
  rfl

@[simp]
lemma DetNonAdaptiveAlg.maxQueries_toAdaptive {α : Type*} (alg : DetNonAdaptiveAlg V α) :
    alg.toAdaptive.maxQueries = alg.numQueries := by
  simp [DetNonAdaptiveAlg.toAdaptive, DetAdaptiveAlg.maxQueries]

/-- Pad an `r`-round adaptive algorithm with an empty round to obtain an `(r + 1)`-round one. -/
def DetAdaptiveAlg.padRound {α : Type*} {r : ℕ} (alg : DetAdaptiveAlg V α r) :
    DetAdaptiveAlg V α (r + 1) :=
  .round 0 Fin.elim0 (fun _ => alg)

@[simp]
lemma DetAdaptiveAlg.eval_padRound {α : Type*} {r : ℕ} (alg : DetAdaptiveAlg V α r)
    (G : SimpleGraph V) :
    alg.padRound.eval G = alg.eval G := by
  simp [DetAdaptiveAlg.padRound, DetAdaptiveAlg.eval]

lemma DetAdaptiveAlg.maxQueries_padRound {α : Type*} {r : ℕ} (alg : DetAdaptiveAlg V α r) :
    alg.padRound.maxQueries = alg.maxQueries := by
  simp only [DetAdaptiveAlg.padRound, DetAdaptiveAlg.maxQueries, zero_add]
  apply le_antisymm
  · exact Finset.sup_le (fun _ _ => le_rfl)
  · exact Finset.le_sup (f := fun _ : Fin 0 → Bool => alg.maxQueries) (Finset.mem_univ Fin.elim0)

/-- Pad an `r₁`-round adaptive algorithm to `r₂` rounds whenever `r₁ ≤ r₂`. -/
def DetAdaptiveAlg.castRoundsLe {α : Type*} :
    ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → DetAdaptiveAlg V α r₁ → DetAdaptiveAlg V α r₂
  | r₁, r₂, h, alg =>
    if heq : r₁ = r₂ then heq ▸ alg
    else
      match r₂, h, heq with
      | 0, h, heq => (heq (Nat.le_zero.mp h)).elim
      | _ + 1, h, heq =>
        (castRoundsLe (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)) alg).padRound

lemma DetAdaptiveAlg.eval_castRoundsLe {α : Type*} :
    ∀ {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (alg : DetAdaptiveAlg V α r₁) (G : SimpleGraph V),
      (alg.castRoundsLe h).eval G = alg.eval G
  | r₁, r₂, h, alg, G => by
    unfold DetAdaptiveAlg.castRoundsLe
    split_ifs with heq
    · subst heq; rfl
    · cases r₂ with
      | zero => exact (heq (Nat.le_zero.mp h)).elim
      | succ r₂' =>
        simpa using eval_castRoundsLe (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)) alg G

lemma DetAdaptiveAlg.maxQueries_castRoundsLe {α : Type*} :
    ∀ {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (alg : DetAdaptiveAlg V α r₁),
      (alg.castRoundsLe h).maxQueries = alg.maxQueries
  | r₁, r₂, h, alg => by
    unfold DetAdaptiveAlg.castRoundsLe
    split_ifs with heq
    · subst heq; rfl
    · cases r₂ with
      | zero => exact (heq (Nat.le_zero.mp h)).elim
      | succ r₂' =>
        rw [maxQueries_padRound]
        exact maxQueries_castRoundsLe (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)) alg

/-- `alg` is an `r`-round deterministic adaptive algorithm finding an edge on `Family`. -/
@[expose] def DetAdaptiveFindsEdge {r : ℕ} (alg : DetAdaptiveAlg V (Option (Sym2 V)) r)
    (Family : Set (SimpleGraph V)) : Prop :=
  ∀ G ∈ Family, FindsEdge G (alg.eval G)

/-- Randomized `r`-round adaptive IS algorithm. -/
abbrev RandAdaptiveAlg (V α : Type*) (r : ℕ) := PMF (DetAdaptiveAlg V α r)

/-- Bridge from `r`-round adaptive IS algorithms to `Cslib.RandomizedCost`. -/
@[expose] noncomputable def adaptiveRandomizedCost (V α : Type*) (r : ℕ) :
    Cslib.RandomizedCost (DetAdaptiveAlg V α r) (SimpleGraph V) α where
  eval alg G := alg.eval G
  cost alg := alg.maxQueries

/-- Worst-case query bound for an `r`-round randomized adaptive algorithm. -/
@[expose] def RandAdaptiveQueryBound {α : Type*} {r : ℕ} (μ : RandAdaptiveAlg V α r) (q : ℕ) :
    Prop :=
  ∀ alg ∈ μ.support, alg.maxQueries ≤ q

/-- `μ` is an `r`-round randomized adaptive algorithm finding an edge on `Family` with error
probability at most `ε`. -/
@[expose] def RandAdaptiveFindsEdge {r : ℕ} (μ : RandAdaptiveAlg V (Option (Sym2 V)) r)
    (Family : Set (SimpleGraph V)) (ε : ℝ) : Prop :=
  (adaptiveRandomizedCost V (Option (Sym2 V)) r).Solves μ ε FindsEdge Family

end QueryModel

section GraphFamilies

variable {V : Type*}

/-- Singleton graph: contains a single edge (Section 3). -/
@[expose] def IsSingletonGraph (G : SimpleGraph V) : Prop :=
  ∃ e : Sym2 V, G.edgeSet = {e}

/-- Star graph with specified center `v`: all edges are incident to `v` (Section 3). -/
@[expose] def IsStarWithCenter (v : V) (G : SimpleGraph V) : Prop :=
  ∃ S : Finset V, v ∉ S ∧ ∀ x y : V, G.Adj x y ↔ (x = v ∧ y ∈ S) ∨ (y = v ∧ x ∈ S)

/-- Star graph: there exists a center vertex `v` and leaf set `S ⊆ V \ {v}` (Section 3). -/
@[expose] def IsStarGraph (G : SimpleGraph V) : Prop :=
  ∃ v : V, IsStarWithCenter v G

/-- Clique graph: there exists a vertex subset `S ⊆ V` inducing a complete graph on `S` and no
other edges (Section 3). -/
@[expose] def IsCliqueGraph (G : SimpleGraph V) : Prop :=
  ∃ S : Finset V, ∀ x y : V, G.Adj x y ↔ x ∈ S ∧ y ∈ S ∧ x ≠ y

/-- Matching graph: each vertex has at most one neighbor (Section 3). -/
@[expose] def IsMatchingGraph (G : SimpleGraph V) : Prop :=
  ∀ v u w : V, G.Adj v u → G.Adj v w → u = w

/-- Overlapping-Product graph: there exist not necessarily disjoint sets `A, B ⊆ V` such that
`E = {{a, b} | a ∈ A, b ∈ B, a ≠ b}` (Section 3). -/
@[expose] def IsOverlappingProductGraph (G : SimpleGraph V) : Prop :=
  ∃ A B : Finset V, ∀ x y : V, G.Adj x y ↔ x ≠ y ∧ ((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A))

lemma isSingletonGraph_iff_card_edgeFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsSingletonGraph G ↔ G.edgeFinset.card = 1 := by
  classical
  rw [IsSingletonGraph, Finset.card_eq_one]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, ?_⟩
    ext x
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_singleton]
    rw [he, Set.mem_singleton_iff]
  · rintro ⟨e, he⟩
    refine ⟨e, ?_⟩
    ext x
    rw [← SimpleGraph.mem_edgeFinset, he, Finset.mem_singleton, Set.mem_singleton_iff]

lemma isMatchingGraph_iff_degree_le_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsMatchingGraph G ↔ ∀ v : V, G.degree v ≤ 1 := by
  constructor
  · intro h v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_le_one]
    intro u hu w hw
    exact h v u w ((G.mem_neighborFinset v u).mp hu) ((G.mem_neighborFinset v w).mp hw)
  · intro h v u w hu hw
    have hcard : (G.neighborFinset v).card ≤ 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact h v
    exact Finset.card_le_one.mp hcard u ((G.mem_neighborFinset v u).mpr hu)
      w ((G.mem_neighborFinset v w).mpr hw)

lemma isStarGraph_of_singleton {G : SimpleGraph V} (h : IsSingletonGraph G) :
    IsStarGraph G := by
  rcases h with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by
      have hm : s(a, b) ∈ G.edgeSet := by rw [he]; exact Set.mem_singleton _
      exact G.ne_of_adj hm
    refine ⟨a, {b}, by simp [hab], ?_⟩
    intro x y
    change s(x, y) ∈ G.edgeSet ↔ _
    rw [he, Set.mem_singleton_iff, Sym2.eq_iff]
    simp only [Finset.mem_singleton]
    tauto

lemma isCliqueGraph_of_singleton {G : SimpleGraph V} (h : IsSingletonGraph G) :
    IsCliqueGraph G := by
  classical
  rcases h with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by
      have hm : s(a, b) ∈ G.edgeSet := by rw [he]; exact Set.mem_singleton _
      exact G.ne_of_adj hm
    refine ⟨{a, b}, ?_⟩
    intro x y
    change s(x, y) ∈ G.edgeSet ↔ _
    rw [he, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by simp, by simp, hab⟩
      · exact ⟨by simp, by simp, hab.symm⟩
    · rintro ⟨hx, hy, hxy⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hxy rfl).elim

lemma isMatchingGraph_of_singleton {G : SimpleGraph V} (h : IsSingletonGraph G) :
    IsMatchingGraph G := by
  rcases h with ⟨e, he⟩
  intro v u w hu hw
  have h1 : s(v, u) = e := by
    have : s(v, u) ∈ G.edgeSet := hu; rwa [he, Set.mem_singleton_iff] at this
  have h2 : s(v, w) = e := by
    have : s(v, w) ∈ G.edgeSet := hw; rwa [he, Set.mem_singleton_iff] at this
  have h12 : s(v, u) = s(v, w) := h1.trans h2.symm
  rcases Sym2.eq_iff.mp h12 with ⟨_, huw⟩ | ⟨hvw, _⟩
  · exact huw
  · exact (hw.ne hvw).elim

lemma isOverlappingProductGraph_of_star {G : SimpleGraph V} (h : IsStarGraph G) :
    IsOverlappingProductGraph G := by
  rcases h with ⟨v, S, hvS, hG⟩
  refine ⟨{v}, S, ?_⟩
  intro x y
  rw [hG x y]
  constructor
  · rintro (⟨rfl, hy⟩ | ⟨rfl, hx⟩)
    · exact ⟨fun h => hvS (h ▸ hy), Or.inl ⟨Finset.mem_singleton_self _, hy⟩⟩
    · exact ⟨fun h => hvS (h ▸ hx), Or.inr ⟨hx, Finset.mem_singleton_self _⟩⟩
  · rintro ⟨_, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
    · rw [Finset.mem_singleton] at hx; exact Or.inl ⟨hx, hy⟩
    · rw [Finset.mem_singleton] at hy; exact Or.inr ⟨hy, hx⟩

lemma isOverlappingProductGraph_of_clique {G : SimpleGraph V} (h : IsCliqueGraph G) :
    IsOverlappingProductGraph G := by
  rcases h with ⟨S, hG⟩
  refine ⟨S, S, ?_⟩
  intro x y
  rw [hG x y]
  tauto

lemma isStarGraph_bot [Nonempty V] : IsStarGraph (⊥ : SimpleGraph V) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨v, ∅, by simp, by simp⟩

lemma isCliqueGraph_bot : IsCliqueGraph (⊥ : SimpleGraph V) :=
  ⟨∅, by simp⟩

lemma isMatchingGraph_bot : IsMatchingGraph (⊥ : SimpleGraph V) := by
  intro _ _ _ h; simp at h

lemma isOverlappingProductGraph_bot : IsOverlappingProductGraph (⊥ : SimpleGraph V) :=
  ⟨∅, ∅, by simp⟩

/-- The clique graph on vertex subset `S`. -/
@[expose] def cliqueGraph (S : Finset V) : SimpleGraph V where
  Adj x y := x ∈ S ∧ y ∈ S ∧ x ≠ y
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2 rfl⟩

lemma cliqueGraph_adj (S : Finset V) (x y : V) :
    (cliqueGraph S).Adj x y ↔ x ∈ S ∧ y ∈ S ∧ x ≠ y := Iff.rfl

lemma isCliqueGraph_cliqueGraph (S : Finset V) : IsCliqueGraph (cliqueGraph S) :=
  ⟨S, fun _ _ => Iff.rfl⟩

/-- The star graph centered at `v` with leaf set `S` (edges `{v, u}` for `u ∈ S \ {v}`). -/
@[expose] def starGraph (v : V) (S : Finset V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ((x = v ∧ y ∈ S) ∨ (y = v ∧ x ∈ S))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma starGraph_adj (v : V) (S : Finset V) (x y : V) :
    (starGraph v S).Adj x y ↔ x ≠ y ∧ ((x = v ∧ y ∈ S) ∨ (y = v ∧ x ∈ S)) := Iff.rfl

lemma isStarWithCenter_starGraph (v : V) (S : Finset V) :
    IsStarWithCenter v (starGraph v S) := by
  classical
  refine ⟨S.erase v, Finset.notMem_erase v S, ?_⟩
  intro x y
  simp only [starGraph, Finset.mem_erase]
  constructor
  · rintro ⟨hxy, ⟨rfl, hy⟩ | ⟨rfl, hx⟩⟩
    · exact Or.inl ⟨rfl, hxy.symm, hy⟩
    · exact Or.inr ⟨rfl, hxy, hx⟩
  · rintro (⟨rfl, hy, hyS⟩ | ⟨rfl, hx, hxS⟩)
    · exact ⟨hy.symm, Or.inl ⟨rfl, hyS⟩⟩
    · exact ⟨hx, Or.inr ⟨rfl, hxS⟩⟩

lemma isStarGraph_starGraph (v : V) (S : Finset V) :
    IsStarGraph (starGraph v S) :=
  ⟨v, isStarWithCenter_starGraph v S⟩

/-- Partition graph `H` induced by a family of vertex parts `P : Fin k → Finset V`
(Section 6, Definition). Two distinct parts `i ≠ j` are adjacent in `H` iff `P i ∪ P j`
contains an edge of `G`. -/
@[expose] def partitionGraph [DecidableEq V] {k : ℕ} (G : SimpleGraph V) (P : Fin k → Finset V) :
    SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ ∃ a ∈ P i ∪ P j, ∃ b ∈ P i ∪ P j, G.Adj a b
  symm := ⟨fun _ _ h => by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨a, ha, b, hb, hab⟩
    rw [Finset.union_comm] at ha hb
    exact ⟨a, ha, b, hb, hab⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma isQuery_partitionGraph [DecidableEq V] {k : ℕ} (G : SimpleGraph V) (P : Fin k → Finset V)
    {S : Finset (Fin k)} (hS : 2 ≤ S.card) :
    isQuery (partitionGraph G P) S = isQuery G (S.biUnion P) := by
  apply Bool.eq_iff_iff.mpr
  simp only [isQuery_eq_true_iff, partitionGraph, Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨i, hi, j, hj, _, a, ha, b, hb, hab⟩
    refine ⟨a, ?_, b, ?_, hab⟩
    · rcases ha with ha | ha
      · exact ⟨i, hi, ha⟩
      · exact ⟨j, hj, ha⟩
    · rcases hb with hb | hb
      · exact ⟨i, hi, hb⟩
      · exact ⟨j, hj, hb⟩
  · rintro ⟨a, ⟨i, hi, ha⟩, b, ⟨j, hj, hb⟩, hab⟩
    by_cases hij : i = j
    · subst hij
      obtain ⟨j', hj', hne⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) i
      exact ⟨i, hi, j', hj', hne.symm, a, Or.inl ha, b, Or.inl hb, hab⟩
    · exact ⟨i, hi, j, hj, hij, a, Or.inl ha, b, Or.inr hb, hab⟩

lemma partitionGraph_nonempty_of_cover [DecidableEq V] {k : ℕ} (hk : 2 ≤ k)
    (G : SimpleGraph V) (P : Fin k → Finset V) (hcov : ∀ v : V, ∃ i : Fin k, v ∈ P i)
    (hG : G.edgeSet.Nonempty) :
    (partitionGraph G P).edgeSet.Nonempty := by
  rcases hG with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨i, hi⟩ := hcov a
    obtain ⟨j, hj⟩ := hcov b
    by_cases hij : i = j
    · subst hij
      have hcard : 1 < (Finset.univ : Finset (Fin k)).card := by
        simpa using (show 1 < k by omega)
      obtain ⟨j', _, hne⟩ := Finset.exists_mem_ne hcard i
      exact ⟨s(i, j'), hne.symm, a, Finset.mem_union_left _ hi, b, Finset.mem_union_left _ hj, he⟩
    · exact ⟨s(i, j), hij, a, Finset.mem_union_left _ hi, b, Finset.mem_union_right _ hj, he⟩

end GraphFamilies

section SubsetSampling

variable {V : Type*}

/-- Bernoulli coin distribution on `Bool` returning `true` with probability `p ∈ [0, 1]`. -/
noncomputable def coinPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => cond b (p : ℝ≥0∞) ((1 - p : ℝ≥0) : ℝ≥0∞)) (by
    simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one])

lemma coinPMF_apply (p : ℝ≥0) (hp : p ≤ 1) (b : Bool) :
    coinPMF p hp b = cond b (p : ℝ≥0∞) ((1 - p : ℝ≥0) : ℝ≥0∞) := by
  simp [coinPMF]

/-- Map a Boolean indicator on subtype `A` to a subset of `A`. -/
def indicatorToFinset (A : Finset V) (f : A → Bool) : Finset V :=
  (Finset.univ.filter fun x : A => f x = true).map ⟨Subtype.val, Subtype.val_injective⟩

lemma mem_indicatorToFinset_iff (A : Finset V) (f : A → Bool) (v : V) :
    v ∈ indicatorToFinset A f ↔ ∃ h : v ∈ A, f ⟨v, h⟩ = true := by
  simp [indicatorToFinset]

lemma indicatorToFinset_subset (A : Finset V) (f : A → Bool) :
    indicatorToFinset A f ⊆ A := by
  intro v hv
  exact (mem_indicatorToFinset_iff A f v).mp hv |>.1

lemma indicatorToFinset_injective (A : Finset V) :
    Function.Injective (indicatorToFinset A) := by
  intro f g hfg
  funext ⟨x, hx⟩
  have hmem : x ∈ indicatorToFinset A f ↔ x ∈ indicatorToFinset A g := by rw [hfg]
  simp only [mem_indicatorToFinset_iff, hx, exists_true_left] at hmem
  exact Bool.eq_iff_iff.mpr hmem

/-- The independent subset sampling distribution `𝓤_p(A)` (Section 3): each element of `A` is
included independently with probability `p`. -/
noncomputable def subsetPMF (p : ℝ≥0) (hp : p ≤ 1) (A : Finset V) : PMF (Finset V) :=
  (Cslib.Probability.PMF.pi (fun _ : A => coinPMF p hp)).map (indicatorToFinset A)

lemma subsetPMF_apply_of_subset [DecidableEq V] (p : ℝ≥0) (hp : p ≤ 1) (A S : Finset V)
    (hSA : S ⊆ A) :
    subsetPMF p hp A S =
      (p : ℝ≥0∞) ^ S.card * ((1 - p : ℝ≥0) : ℝ≥0∞) ^ (A \ S).card := by
  let f₀ : A → Bool := fun x => decide (x.1 ∈ S)
  have hf₀ : indicatorToFinset A f₀ = S := by
    ext v
    rw [mem_indicatorToFinset_iff]
    simp only [f₀, decide_eq_true_eq]
    exact ⟨fun ⟨_, hv⟩ => hv, fun hv => ⟨hSA hv, hv⟩⟩
  rw [subsetPMF, PMF.map_apply]
  rw [tsum_eq_single f₀]
  · simp only [hf₀, ↓reduceIte, Cslib.Probability.PMF.pi_apply, coinPMF_apply, f₀]
    have hsplit : (∏ x : A, cond (decide (x.1 ∈ S)) (p : ℝ≥0∞) ((1 - p : ℝ≥0) : ℝ≥0∞)) =
        (∏ _x ∈ (Finset.univ : Finset A).filter (fun x : A => x.1 ∈ S), (p : ℝ≥0∞)) *
        (∏ _x ∈ (Finset.univ : Finset A).filter (fun x : A => x.1 ∉ S),
          ((1 - p : ℝ≥0) : ℝ≥0∞)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x : A => x.1 ∈ S)]
      congr 1
      · refine Finset.prod_congr rfl fun x hx => ?_
        simp [(Finset.mem_filter.mp hx).2]
      · refine Finset.prod_congr rfl fun x hx => ?_
        simp [(Finset.mem_filter.mp hx).2]
    rw [hsplit, Finset.prod_const, Finset.prod_const]
    have hcard1 : ((Finset.univ : Finset A).filter (fun x : A => x.1 ∈ S)).card = S.card := by
      have hmap : ((Finset.univ : Finset A).filter (fun x : A => x.1 ∈ S)).map
          ⟨Subtype.val, Subtype.val_injective⟩ = S := by
        ext v
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Subtype.exists]
        exact ⟨fun ⟨_, _, hv, hEq⟩ => hEq ▸ hv, fun hv => ⟨v, hSA hv, hv, rfl⟩⟩
      exact (Finset.card_map _).symm.trans (congrArg Finset.card hmap)
    have hcard2 : ((Finset.univ : Finset A).filter (fun x : A => x.1 ∉ S)).card = (A \ S).card := by
      have hmap : ((Finset.univ : Finset A).filter (fun x : A => x.1 ∉ S)).map
          ⟨Subtype.val, Subtype.val_injective⟩ = A \ S := by
        ext v
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_sdiff]
        exact ⟨fun ⟨_, hvA, hvS, hEq⟩ => hEq ▸ ⟨hvA, hvS⟩,
          fun ⟨hvA, hvS⟩ => ⟨v, hvA, hvS, rfl⟩⟩
      exact (Finset.card_map _).symm.trans (congrArg Finset.card hmap)
    rw [hcard1, hcard2]
  · intro f hne
    have : S ≠ indicatorToFinset A f := by
      intro hEq
      exact hne (indicatorToFinset_injective A (hEq.symm.trans hf₀.symm))
    simp [this]

lemma subsetPMF_apply_of_not_subset (p : ℝ≥0) (hp : p ≤ 1) (A S : Finset V) (hSA : ¬ S ⊆ A) :
    subsetPMF p hp A S = 0 := by
  rw [subsetPMF, PMF.map_apply, tsum_eq_zero_iff]
  intro f
  have : S ≠ indicatorToFinset A f := fun hEq => hSA (hEq ▸ indicatorToFinset_subset A f)
  simp [this]

/-- Exact probability under `𝓤_p(A)` that all elements of `I` are included and all elements of `O`
are excluded, for disjoint subsets `I, O ⊆ A`. -/
theorem subsetPMF_include_exclude (p : ℝ≥0) (hp : p ≤ 1) {A I O : Finset V}
    (hIA : I ⊆ A) (hOA : O ⊆ A) (hdisj : Disjoint I O) :
    ((subsetPMF p hp A).toOuterMeasure {U | I ⊆ U ∧ Disjoint O U}).toReal =
      (p : ℝ) ^ I.card * (1 - (p : ℝ)) ^ O.card := by
  classical
  let R : Finset V := A \ (I ∪ O)
  have hDisjIR : Disjoint I R := by
    rw [Finset.disjoint_left]; intro x hx hxR
    exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union_left _ hx)
  have hDisjOR : Disjoint O R := by
    rw [Finset.disjoint_left]; intro x hx hxR
    exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union_right _ hx)
  have hR_sub : R ⊆ A := Finset.sdiff_subset
  let Ev : Set (Finset V) := {U | I ⊆ U ∧ Disjoint O U}
  have hmeas : (subsetPMF p hp A).toOuterMeasure Ev =
      ∑ T ∈ R.powerset, subsetPMF p hp A (I ∪ T) := by
    rw [PMF.toOuterMeasure_apply]
    have hfin : ∑' U : Finset V, Ev.indicator (subsetPMF p hp A) U =
        ∑ U ∈ A.powerset.filter (fun U => I ⊆ U ∧ Disjoint O U), subsetPMF p hp A U := by
      rw [tsum_eq_sum (s := A.powerset.filter (fun U => I ⊆ U ∧ Disjoint O U))]
      · refine Finset.sum_congr rfl fun U hU => ?_
        have hmem : U ∈ Ev := (Finset.mem_filter.mp hU).2
        simp [Set.indicator_of_mem hmem]
      · intro U hU
        by_cases hcond : U ∈ Ev
        · have hnotA : ¬ U ⊆ A := fun hUA =>
            hU (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUA, hcond⟩)
          simp [Set.indicator_of_mem hcond, subsetPMF_apply_of_not_subset p hp A U hnotA]
        · simp [Set.indicator_of_notMem hcond]
    rw [hfin]
    refine (Finset.sum_nbij (fun T => I ∪ T) ?_ ?_ ?_ ?_).symm
    · intro T hT
      have hTR : T ⊆ R := Finset.mem_powerset.mp hT
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.subset_union_left, ?_⟩
      · exact Finset.union_subset hIA (hTR.trans hR_sub)
      · exact Finset.disjoint_union_right.mpr ⟨hdisj.symm, hDisjOR.mono_right hTR⟩
    · intro T₁ hT₁ T₂ hT₂ hEq
      dsimp only at hEq
      have h1 : Disjoint I T₁ := hDisjIR.mono_right (Finset.mem_powerset.mp hT₁)
      have h2 : Disjoint I T₂ := hDisjIR.mono_right (Finset.mem_powerset.mp hT₂)
      ext x
      constructor
      · intro hx
        have hx' : x ∈ I ∪ T₂ := by rw [← hEq]; exact Finset.mem_union_right I hx
        rcases Finset.mem_union.mp hx' with hxI | hxT₂
        · exact (Finset.disjoint_left.mp h1 hxI hx).elim
        · exact hxT₂
      · intro hx
        have hx' : x ∈ I ∪ T₁ := by rw [hEq]; exact Finset.mem_union_right I hx
        rcases Finset.mem_union.mp hx' with hxI | hxT₁
        · exact (Finset.disjoint_left.mp h2 hxI hx).elim
        · exact hxT₁
    · intro U hU
      rcases Finset.mem_filter.mp hU with ⟨hUA, hIU, hOU⟩
      have hUA' : U ⊆ A := Finset.mem_powerset.mp hUA
      refine ⟨U \ I, Finset.mem_powerset.mpr ?_, Finset.union_sdiff_of_subset hIU⟩
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxU, hxI⟩
      refine Finset.mem_sdiff.mpr ⟨hUA' hxU, ?_⟩
      intro hxIO
      rcases Finset.mem_union.mp hxIO with h1 | h2
      · exact hxI h1
      · exact Finset.disjoint_left.mp hOU h2 hxU
    · intro _ _; rfl
  have hsum_eq : ∑ T ∈ R.powerset, subsetPMF p hp A (I ∪ T) =
      (p : ℝ≥0∞) ^ I.card * ((1 - p : ℝ≥0) : ℝ≥0∞) ^ O.card := by
    have hterm : ∀ T ∈ R.powerset, subsetPMF p hp A (I ∪ T) =
        ((p : ℝ≥0∞) ^ I.card * ((1 - p : ℝ≥0) : ℝ≥0∞) ^ O.card) *
        ((p : ℝ≥0∞) ^ T.card * ((1 - p : ℝ≥0) : ℝ≥0∞) ^ (R \ T).card) := by
      intro T hT
      have hTR : T ⊆ R := Finset.mem_powerset.mp hT
      have hIT_sub : I ∪ T ⊆ A := Finset.union_subset hIA (hTR.trans hR_sub)
      rw [subsetPMF_apply_of_subset p hp A (I ∪ T) hIT_sub]
      have hcard_union : (I ∪ T).card = I.card + T.card :=
        Finset.card_union_of_disjoint (hDisjIR.mono_right hTR)
      have hsdiff_eq : A \ (I ∪ T) = O ∪ (R \ T) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, R]
        constructor
        · rintro ⟨hxA, hxIT⟩
          push Not at hxIT
          by_cases hxO : x ∈ O
          · exact Or.inl hxO
          · exact Or.inr ⟨⟨hxA, fun h => h.elim hxIT.1 hxO⟩, hxIT.2⟩
        · rintro (hxO | ⟨⟨hxA, hxIO⟩, hxT⟩)
          · refine ⟨hOA hxO, fun h => ?_⟩
            rcases h with hxI | hxT
            · exact Finset.disjoint_left.mp hdisj hxI hxO
            · exact Finset.disjoint_left.mp (hDisjOR.mono_right hTR) hxO hxT
          · exact ⟨hxA, fun h => h.elim (fun hxI => hxIO (Or.inl hxI)) hxT⟩
      have hdisj_ORT : Disjoint O (R \ T) := hDisjOR.mono_right Finset.sdiff_subset
      have hcard_sdiff : (A \ (I ∪ T)).card = O.card + (R \ T).card := by
        rw [hsdiff_eq, Finset.card_union_of_disjoint hdisj_ORT]
      rw [hcard_union, hcard_sdiff, pow_add, pow_add]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have htot : ∑ T ∈ R.powerset,
        (p : ℝ≥0∞) ^ T.card * ((1 - p : ℝ≥0) : ℝ≥0∞) ^ (R \ T).card = 1 := by
      have h1 : ∑ T ∈ R.powerset, subsetPMF p hp R T = 1 := by
        have hts := (subsetPMF p hp R).tsum_coe
        rw [← hts]
        symm
        rw [tsum_eq_sum (s := R.powerset)]
        intro T hT
        exact subsetPMF_apply_of_not_subset p hp R T (fun h => hT (Finset.mem_powerset.mpr h))
      rw [← h1]
      refine Finset.sum_congr rfl fun T hT => ?_
      exact (subsetPMF_apply_of_subset p hp R T (Finset.mem_powerset.mp hT)).symm
    rw [htot, mul_one]
  change ((subsetPMF p hp A).toOuterMeasure Ev).toReal = _
  rw [hmeas, hsum_eq, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_sub hp, NNReal.coe_one]

/-- Inclusion-exclusion lower bound under `𝓤_p(A)`: probability that `I ⊆ U`, `O ∩ U = ∅`, and
no pair `{x, y} ∈ badPairs` (with `x ≠ y` and `{x, y} ⊆ A \ I`) is contained in `U`. -/
theorem subsetPMF_include_exclude_no_bad_edges (p : ℝ≥0) (hp : p ≤ 1) {A I O : Finset V}
    (hIA : I ⊆ A) (hOA : O ⊆ A) (hdisj : Disjoint I O)
    (badPairs : Finset (Sym2 V))
    (hbad : ∀ e ∈ badPairs, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ A ∧ v ∉ I) :
    (p : ℝ) ^ I.card * (1 - (p : ℝ)) ^ O.card * (1 - (badPairs.card : ℝ) * (p : ℝ) ^ 2) ≤
      ((subsetPMF p hp A).toOuterMeasure
        {U | I ⊆ U ∧ Disjoint O U ∧ ∀ e ∈ badPairs, ∃ v ∈ e, v ∉ U}).toReal := by
  classical
  let μ := subsetPMF p hp A
  let Good : Set (Finset V) := {U | I ⊆ U ∧ Disjoint O U}
  let Bad : Sym2 V → Set (Finset V) := fun e => {U | I ⊆ U ∧ Disjoint O U ∧ ∀ v ∈ e, v ∈ U}
  let Target : Set (Finset V) :=
    {U | I ⊆ U ∧ Disjoint O U ∧ ∀ e ∈ badPairs, ∃ v ∈ e, v ∉ U}
  have hcov : Good ⊆ Target ∪ ⋃ e ∈ badPairs, Bad e := by
    intro U ⟨hIU, hOU⟩
    by_cases hall : ∀ e ∈ badPairs, ∃ v ∈ e, v ∉ U
    · exact Or.inl ⟨hIU, hOU, hall⟩
    · push Not at hall
      rcases hall with ⟨e, he, hsub⟩
      exact Or.inr (Set.mem_biUnion he ⟨hIU, hOU, hsub⟩)
  have hle_enn : μ.toOuterMeasure Good ≤
      μ.toOuterMeasure Target + μ.toOuterMeasure (⋃ e ∈ badPairs, Bad e) := by
    calc μ.toOuterMeasure Good
        ≤ μ.toOuterMeasure (Target ∪ ⋃ e ∈ badPairs, Bad e) := μ.toOuterMeasure.mono hcov
      _ ≤ μ.toOuterMeasure Target + μ.toOuterMeasure (⋃ e ∈ badPairs, Bad e) :=
          MeasureTheory.measure_union_le _ _
  have hle_real : (μ.toOuterMeasure Good).toReal ≤
      (μ.toOuterMeasure Target).toReal + (μ.toOuterMeasure (⋃ e ∈ badPairs, Bad e)).toReal := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top μ Target,
        Cslib.Probability.PMF.toOuterMeasure_ne_top μ _⟩) hle_enn
    rwa [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top μ Target)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)] at h1
  have hunion : (μ.toOuterMeasure (⋃ e ∈ badPairs, Bad e)).toReal ≤
      ∑ e ∈ badPairs, (μ.toOuterMeasure (Bad e)).toReal :=
    Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le μ badPairs Bad
  have hterm : ∀ e ∈ badPairs, (μ.toOuterMeasure (Bad e)).toReal ≤
      (p : ℝ) ^ I.card * (1 - (p : ℝ)) ^ O.card * (p : ℝ) ^ 2 := by
    intro e he
    rcases hbad e he with ⟨hndiag, hsub⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hndiag
      have hx := hsub x (Sym2.mem_mk_left x y)
      have hy := hsub y (Sym2.mem_mk_right x y)
      by_cases hOxy : x ∈ O ∨ y ∈ O
      · have hempty : Bad s(x, y) = ∅ := by
          ext U
          simp only [Bad, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro _ hOU hall
          rcases hOxy with hxO | hyO
          · exact Finset.disjoint_left.mp hOU hxO (hall x (Sym2.mem_mk_left x y))
          · exact Finset.disjoint_left.mp hOU hyO (hall y (Sym2.mem_mk_right x y))
        rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
        have h1p : 0 ≤ 1 - (p : ℝ) := by linarith [show (p : ℝ) ≤ 1 from hp]
        positivity
      · push Not at hOxy
        let I' : Finset V := insert x (insert y I)
        have hI'_eq : Bad s(x, y) = {U | I' ⊆ U ∧ Disjoint O U} := by
          ext U
          simp only [Bad, I', Set.mem_ofPred_eq, Finset.insert_subset_iff]
          constructor
          · rintro ⟨hIU, hOU, hall⟩
            exact ⟨⟨hall x (Sym2.mem_mk_left x y), hall y (Sym2.mem_mk_right x y), hIU⟩, hOU⟩
          · rintro ⟨⟨hxU, hyU, hIU⟩, hOU⟩
            refine ⟨hIU, hOU, fun v hv => ?_⟩
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
        have hI'A : I' ⊆ A := by
          simp only [I', Finset.insert_subset_iff]; exact ⟨hx.1, hy.1, hIA⟩
        have hI'O : Disjoint I' O := by
          simp only [I', Finset.disjoint_insert_left]
          exact ⟨hOxy.1, hOxy.2, hdisj⟩
        have hcardI' : I'.card = I.card + 2 := by
          have hxnot : x ∉ insert y I := by
            simp [Finset.mem_insert, hxy, hx.2]
          rw [Finset.card_insert_of_notMem hxnot, Finset.card_insert_of_notMem hy.2]
        rw [hI'_eq, subsetPMF_include_exclude p hp hI'A hOA hI'O, hcardI', pow_add,
          mul_right_comm]
  have hsum_le : ∑ e ∈ badPairs, (μ.toOuterMeasure (Bad e)).toReal ≤
      (badPairs.card : ℝ) * ((p : ℝ) ^ I.card * (1 - (p : ℝ)) ^ O.card * (p : ℝ) ^ 2) := by
    calc ∑ e ∈ badPairs, (μ.toOuterMeasure (Bad e)).toReal
        ≤ ∑ _e ∈ badPairs, ((p : ℝ) ^ I.card * (1 - (p : ℝ)) ^ O.card * (p : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (badPairs.card : ℝ) * ((p : ℝ) ^ I.card * (1 - (p : ℝ)) ^ O.card * (p : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hGood : (μ.toOuterMeasure Good).toReal = (p : ℝ) ^ I.card * (1 - (p : ℝ)) ^ O.card :=
    subsetPMF_include_exclude p hp hIA hOA hdisj
  nlinarith

end SubsetSampling

end Papers.arxiv_2207_02344
