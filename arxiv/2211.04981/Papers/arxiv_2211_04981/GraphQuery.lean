module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talya Eden, Shyam Narayanan, Jakub Tětek,
   "Sampling an Edge in Sublinear Time Exactly and Optimally", arXiv:2211.04981,
   https://arxiv.org/abs/2211.04981. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2211_04981.CoinAlgorithm
import CslibFrontier.Foundations.Analysis.ENNRealTsum
import CslibFrontier.Probability.Option
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Indexed Neighbor-Access Graph Query Model and Exact Loop Semantics

This module formalizes the adjacency-list (indexed neighbor access) query model of Section 2 of
Eden–Narayanan–Tětek (`arXiv:2211.04981`, `main.tex:587-594`), randomized adaptive query
algorithms with exact output-distribution and expected-query-complexity semantics, sequential
composition (`bind`), and exact repeat-until-success loops (Wald's identity).

## Main definitions

* `Papers.arxiv_2211_04981.IndexedGraph`: arbitrary labeling of vertices in `Fin n` and incident
  neighbors of each `v` in `Fin (G.degree v)`.
* `Papers.arxiv_2211_04981.GraphQuery`: vertex, degree, and neighbor queries.
* `Papers.arxiv_2211_04981.GraphQueryAlg`: randomized adaptive query algorithm with `outputProb`,
  `Generates`, `expectedQueries`, `ofPMF`, `ask`, `map`, `bind`.
* `Papers.arxiv_2211_04981.LoopBody`: single-iteration query algorithm making at least one query,
  with `LoopBody.toAlg`, `LoopBody.bind`, and `LoopBody.repeatLoop`.

## Main results

* `GraphQueryAlg.outputProb_bind`, `GraphQueryAlg.expectedQueries_bind`: exact bind laws.
* `LoopBody.outputProb_repeatLoop`, `LoopBody.expectedQueries_repeatLoop`: exact repetition
  distribution and Wald's identity.
-/

public section

open scoped ENNReal BigOperators
open Filter Topology Finset

namespace Papers.arxiv_2211_04981

/-! ### Indexed Graph Representation and Query Oracle -/

/-- An arbitrary adjacency-list indexing of a finite simple graph `G` with `n` vertices:
vertices are labeled by `Fin n`, and the incident neighbors of each vertex `v` are labeled by
`Fin (G.degree v)` (`main.tex:587`). -/
structure IndexedGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) where
  /-- Arbitrary bijection between `Fin n` and the vertex set `V`. -/
  vertexEquiv : Fin n ≃ V
  /-- Arbitrary bijection between `Fin (G.degree v)` and the neighbors of `v`. -/
  neighborEquiv : ∀ v : V, Fin (G.degree v) ≃ { w : V // w ∈ G.neighborFinset v }

/-- The number of vertices equals the indexing parameter `n`. -/
theorem IndexedGraph.card_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (ig : IndexedGraph G n) :
    Fintype.card V = n := by
  rw [← Fintype.card_fin n]
  exact Fintype.card_congr ig.vertexEquiv.symm

/-- Every finite simple graph with `Fintype.card V = n` admits an `IndexedGraph G n`. -/
theorem IndexedGraph.nonempty_of_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn : Fintype.card V = n) :
    Nonempty (IndexedGraph G n) := by
  refine ⟨⟨(Fintype.equivFinOfCardEq hn).symm, fun v ↦ ?_⟩⟩
  exact ((G.neighborFinset v).equivFin.trans (finCongr (G.card_neighborFinset_eq_degree v))).symm

/-- Standard indexed-neighbor-access graph queries (`main.tex:589-593`). -/
inductive GraphQuery (V : Type) (n : ℕ) where
  /-- Uniform vertex query: return the `i`-th vertex (`i : Fin n`). -/
  | vertex (i : Fin n)
  /-- Degree query: return `d(v)`. -/
  | degree (v : V)
  /-- Neighbor query: return the `j`-th neighbor of `v` (`none` if `j ≥ d(v)`). -/
  | neighbor (v : V) (j : ℕ)

/-- Response type of a `GraphQuery`. -/
@[expose] def GraphQuery.Response {V : Type} {n : ℕ} : GraphQuery V n → Type
  | .vertex _ => V
  | .degree _ => ℕ
  | .neighbor _ _ => Option V

/-- Answer function (oracle) induced by an `IndexedGraph G n`. -/
@[expose] def IndexedGraph.answer {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (ig : IndexedGraph G n) :
    (q : GraphQuery V n) → q.Response
  | .vertex i => ig.vertexEquiv i
  | .degree v => G.degree v
  | .neighbor v j =>
    if h : j < G.degree v then some (ig.neighborEquiv v ⟨j, h⟩).1 else none

theorem IndexedGraph.answer_vertex {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (ig : IndexedGraph G n) (i : Fin n) :
    ig.answer (.vertex i) = ig.vertexEquiv i := rfl

theorem IndexedGraph.answer_degree {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (ig : IndexedGraph G n) (v : V) :
    ig.answer (.degree v) = G.degree v := rfl

theorem IndexedGraph.answer_neighbor_of_lt {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (ig : IndexedGraph G n) (v : V) {j : ℕ}
    (hj : j < G.degree v) :
    ig.answer (.neighbor v j) = some (ig.neighborEquiv v ⟨j, hj⟩).1 := by
  simp [IndexedGraph.answer, hj]; rfl

theorem IndexedGraph.answer_neighbor_of_ge {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (ig : IndexedGraph G n) (v : V) {j : ℕ}
    (hj : ¬ j < G.degree v) :
    ig.answer (.neighbor v j) = none := by
  simp [IndexedGraph.answer, hj]; rfl

/-! ### Randomized Adaptive Query Algorithms -/

/-- A randomized adaptive algorithm interacting with a graph query oracle `(q : GraphQuery V n) →
q.Response`.

Execution begins by sampling `init`: `.inl a` halts with `a` after `0` queries, while `.inr s`
issues the query `query s`, receives `r = oracle (query s)`, and transitions via `step s r`. Thus
each `.inr` transition consumes exactly one graph query. -/
structure GraphQueryAlg (V : Type) (n : ℕ) (α : Type) where
  /-- Internal state space. -/
  State : Type
  /-- Initial randomized step: halt with `α` (0 queries) or enter a querying state. -/
  init : PMF (α ⊕ State)
  /-- Query issued from state `s`. -/
  query : State → GraphQuery V n
  /-- Randomized transition after receiving the oracle's response. -/
  step : ∀ s : State, (query s).Response → PMF (α ⊕ State)

namespace GraphQueryAlg

variable {V : Type} {n : ℕ} {α β : Type}

/-- Distribution after at most `k` graph queries starting from `x : α ⊕ A.State`. -/
noncomputable def runFrom (A : GraphQueryAlg V n α)
    (o : (q : GraphQuery V n) → q.Response) : ℕ → α ⊕ A.State → PMF (Option α)
  | 0, .inl a => PMF.pure (some a)
  | 0, .inr _ => PMF.pure none
  | _ + 1, .inl a => PMF.pure (some a)
  | k + 1, .inr s => (A.step s (o (A.query s))).bind (A.runFrom o k)

/-- Distribution after at most `k` graph queries. -/
noncomputable def run (A : GraphQueryAlg V n α)
    (o : (q : GraphQuery V n) → q.Response) (k : ℕ) : PMF (Option α) :=
  A.init.bind (A.runFrom o k)

theorem run_eq_bind (A : GraphQueryAlg V n α)
    (o : (q : GraphQuery V n) → q.Response) (k : ℕ) :
    A.run o k = A.init.bind (A.runFrom o k) := by
  rw [run]

theorem runFrom_inl (A : GraphQueryAlg V n α)
    (o : (q : GraphQuery V n) → q.Response) (k : ℕ) (a : α) :
    A.runFrom o k (.inl a) = PMF.pure (some a) := by
  cases k <;> rw [runFrom]

theorem runFrom_zero_inr (A : GraphQueryAlg V n α)
    (o : (q : GraphQuery V n) → q.Response) (s : A.State) :
    A.runFrom o 0 (.inr s) = PMF.pure none := by
  rw [runFrom]

theorem runFrom_succ_inr (A : GraphQueryAlg V n α)
    (o : (q : GraphQuery V n) → q.Response) (k : ℕ) (s : A.State) :
    A.runFrom o (k + 1) (.inr s) = (A.step s (o (A.query s))).bind (A.runFrom o k) := by
  rw [runFrom]

/-- Exact probability of halting with output `b` after precisely `k` queries from state `x`. -/
private noncomputable def haltAtFrom (A : GraphQueryAlg V n α)
    (o : (q : GraphQuery V n) → q.Response) : ℕ → α ⊕ A.State → α → ℝ≥0∞
  | 0, .inl a, b => by classical exact if a = b then 1 else 0
  | 0, .inr _, _ => 0
  | _ + 1, .inl _, _ => 0
  | k + 1, .inr s, b => ∑' x, A.step s (o (A.query s)) x * A.haltAtFrom o k x b

/-- Exact probability of halting with output `b` after precisely `k` queries. -/
private noncomputable def haltAt (A : GraphQueryAlg V n α)
    (o : (q : GraphQuery V n) → q.Response) (k : ℕ) (b : α) : ℝ≥0∞ :=
  ∑' x, A.init x * A.haltAtFrom o k x b

private theorem runFrom_some_eq_sum_haltAtFrom (A : GraphQueryAlg V n α)
    (o : (q : GraphQuery V n) → q.Response) (k : ℕ) (x : α ⊕ A.State) (b : α) :
    A.runFrom o k x (some b) = ∑ j ∈ Finset.range (k + 1), A.haltAtFrom o j x b := by
  induction k generalizing x with
  | zero =>
    cases x with
    | inl a =>
      classical
      simp [runFrom, haltAtFrom, PMF.pure_apply, eq_comm]
    | inr s => simp [runFrom, haltAtFrom, PMF.pure_apply]
  | succ k ih =>
    cases x with
    | inl a =>
      classical
      rw [Finset.sum_range_succ']
      have hzero : ∑ j ∈ Finset.range (k + 1), A.haltAtFrom o (j + 1) (.inl a) b = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ rfl
      rw [hzero, zero_add]
      simp [runFrom, haltAtFrom, PMF.pure_apply, eq_comm]
    | inr s =>
      rw [Finset.sum_range_succ']
      simp only [haltAtFrom, add_zero]
      simp only [runFrom, PMF.bind_apply, ih]
      simp_rw [Finset.mul_sum]
      rw [← CoinAlgorithm.tsum_finset_sum_ennreal]

private theorem run_some_eq_sum_haltAt (A : GraphQueryAlg V n α)
    (o : (q : GraphQuery V n) → q.Response) (k : ℕ) (b : α) :
    A.run o k (some b) = ∑ j ∈ Finset.range (k + 1), A.haltAt o j b := by
  simp only [run, PMF.bind_apply, runFrom_some_eq_sum_haltAtFrom, haltAt]
  simp_rw [Finset.mul_sum]
  rw [← CoinAlgorithm.tsum_finset_sum_ennreal]

/-- The probability of having produced `some a` is monotone in the query budget `k`. -/
theorem run_some_mono (A : GraphQueryAlg V n α)
    (o : (q : GraphQuery V n) → q.Response) (a : α) :
    Monotone (fun k ↦ A.run o k (some a)) := by
  intro j k hjk
  dsimp only
  rw [run_some_eq_sum_haltAt, run_some_eq_sum_haltAt]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hjk))

/-- Eventual probability of outputting `a : α`. -/
noncomputable def outputProb (A : GraphQueryAlg V n α)
    (o : (q : GraphQuery V n) → q.Response) (a : α) : ℝ≥0∞ :=
  ⨆ k : ℕ, A.run o k (some a)

theorem outputProb_eq_iSup (A : GraphQueryAlg V n α)
    (o : (q : GraphQuery V n) → q.Response) (a : α) :
    A.outputProb o a = ⨆ k : ℕ, A.run o k (some a) := by
  rw [outputProb]

private theorem outputProb_eq_tsum_haltAt (A : GraphQueryAlg V n α)
    (o : (q : GraphQuery V n) → q.Response) (a : α) :
    A.outputProb o a = ∑' j : ℕ, A.haltAt o j a := by
  rw [outputProb, ENNReal.tsum_eq_iSup_nat]
  apply le_antisymm
  · refine iSup_le fun k ↦ ?_
    rw [run_some_eq_sum_haltAt]
    exact le_iSup (fun m ↦ ∑ j ∈ Finset.range m, A.haltAt o j a) (k + 1)
  · refine iSup_le fun m ↦ ?_
    cases m with
    | zero => simp
    | succ k =>
      rw [← run_some_eq_sum_haltAt]
      exact le_iSup (fun n ↦ A.run o n (some a)) k

/-- `A` generates distribution `q : PMF α` on oracle `o`. -/
@[expose] def Generates (A : GraphQueryAlg V n α)
    (o : (q : GraphQuery V n) → q.Response) (q : PMF α) : Prop :=
  ∀ a : α, A.outputProb o a = q a

/-- Expected number of graph queries performed by `A`: `E[T] = ∑_{k=0}^∞ P(T > k)`. -/
noncomputable def expectedQueries (A : GraphQueryAlg V n α)
    (o : (q : GraphQuery V n) → q.Response) : ℝ≥0∞ :=
  ∑' k : ℕ, A.run o k none

theorem expectedQueries_eq_tsum (A : GraphQueryAlg V n α)
    (o : (q : GraphQuery V n) → q.Response) :
    A.expectedQueries o = ∑' k : ℕ, A.run o k none := by
  rw [expectedQueries]

/-- Zero-query algorithm sampling directly from a PMF `p`. -/
@[expose] noncomputable def ofPMF (p : PMF α) : GraphQueryAlg V n α where
  State := Empty
  init := p.map Sum.inl
  query e := e.elim
  step e _ := e.elim

theorem run_ofPMF (p : PMF α) (o : (q : GraphQuery V n) → q.Response) (k : ℕ) :
    (ofPMF p : GraphQueryAlg V n α).run o k = p.map some := by
  ext y
  cases k <;> simp [ofPMF, run, runFrom, Function.comp_def, PMF.map]

theorem outputProb_ofPMF (p : PMF α) (o : (q : GraphQuery V n) → q.Response) (a : α) :
    (ofPMF p : GraphQueryAlg V n α).outputProb o a = p a := by
  simp only [outputProb, run_ofPMF, PMF.map_apply, iSup_const]
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [hb.symm]

theorem expectedQueries_ofPMF (p : PMF α) (o : (q : GraphQuery V n) → q.Response) :
    (ofPMF p : GraphQueryAlg V n α).expectedQueries o = 0 := by
  simp [expectedQueries, run_ofPMF, PMF.map_apply]

/-- Single-query algorithm issuing `q` and returning the oracle's response. -/
@[expose] noncomputable def ask (q : GraphQuery V n) : GraphQueryAlg V n q.Response where
  State := Unit
  init := PMF.pure (.inr ())
  query _ := q
  step _ r := PMF.pure (.inl r)

theorem run_ask_zero (q : GraphQuery V n) (o : (q' : GraphQuery V n) → q'.Response) :
    (ask q).run o 0 = PMF.pure none := by
  simp [ask, run, runFrom]

theorem run_ask_succ (q : GraphQuery V n) (o : (q' : GraphQuery V n) → q'.Response) (k : ℕ) :
    (ask q).run o (k + 1) = PMF.pure (some (o q)) := by
  cases k <;> simp [ask, run, runFrom]

theorem outputProb_ask (q : GraphQuery V n) (o : (q' : GraphQuery V n) → q'.Response)
    (r : q.Response) :
    (ask q).outputProb o r = PMF.pure (o q) r := by
  rw [outputProb]
  apply le_antisymm
  · refine iSup_le fun k ↦ ?_
    cases k with
    | zero => simp [run_ask_zero, PMF.pure_apply]
    | succ k =>
      simp only [run_ask_succ, PMF.pure_apply]
      by_cases h : r = o q <;> simp [h]
  · refine le_trans ?_ (le_iSup (fun k ↦ (ask q).run o k (some r)) 1)
    simp only [run_ask_succ, PMF.pure_apply]
    by_cases h : r = o q <;> simp [h]

theorem expectedQueries_ask (q : GraphQuery V n) (o : (q' : GraphQuery V n) → q'.Response) :
    (ask q).expectedQueries o = 1 := by
  rw [expectedQueries, tsum_eq_single 0]
  · simp [run_ask_zero]
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [run_ask_succ]

/-- Post-composition of a query algorithm's output by a deterministic map `f`. -/
@[expose] noncomputable def map (A : GraphQueryAlg V n α) (f : α → β) :
    GraphQueryAlg V n β where
  State := A.State
  init := A.init.map (Sum.map f id)
  query := A.query
  step s r := (A.step s r).map (Sum.map f id)

private theorem runFrom_map (A : GraphQueryAlg V n α) (f : α → β)
    (o : (q : GraphQuery V n) → q.Response) (k : ℕ) (x : α ⊕ A.State) :
    (A.map f).runFrom o k (Sum.map f id x) = (A.runFrom o k x).map (Option.map f) := by
  induction k generalizing x with
  | zero => cases x <;> simp [map, runFrom, PMF.map]
  | succ k ih =>
    cases x with
    | inl a => simp [map, runFrom, PMF.map]
    | inr s =>
      simp only [map, runFrom, Sum.map_inr, id_eq, PMF.bind_map]
      rw [PMF.map_bind]
      congr 1; funext y; exact ih y

theorem run_map (A : GraphQueryAlg V n α) (f : α → β)
    (o : (q : GraphQuery V n) → q.Response) (k : ℕ) :
    (A.map f).run o k = (A.run o k).map (Option.map f) := by
  simp only [map, run, PMF.bind_map, PMF.map_bind]
  congr 1; funext x; exact runFrom_map A f o k x

theorem generates_map (A : GraphQueryAlg V n α) (f : α → β)
    (o : (q : GraphQuery V n) → q.Response) (p : PMF α) (h : A.Generates o p) :
    (A.map f).Generates o (p.map f) := by
  classical
  intro b
  rw [outputProb, PMF.map_apply]
  have hterm : ∀ k : ℕ, (A.map f).run o k (some b) =
      ∑' a : α, if b = f a then A.run o k (some a) else 0 := by
    intro k
    rw [run_map, PMF.map_apply, Cslib.Probability.tsum_option_eq]
    simp only [Option.map_none, reduceCtorEq, ↓reduceIte, zero_add, Option.map_some,
      Option.some.injEq]
  simp_rw [hterm]
  rw [← ENNReal.tsum_iSup_of_monotone]
  · refine tsum_congr fun a ↦ ?_
    by_cases heq : b = f a
    · simp only [heq, ↓reduceIte]; exact h a
    · simp [heq]
  · intro a j k hjk
    by_cases heq : b = f a
    · simp only [heq, ↓reduceIte]; exact A.run_some_mono o a hjk
    · simp [heq]

theorem expectedQueries_map (A : GraphQueryAlg V n α) (f : α → β)
    (o : (q : GraphQuery V n) → q.Response) :
    (A.map f).expectedQueries o = A.expectedQueries o := by
  refine tsum_congr fun k ↦ ?_
  rw [run_map, PMF.map_apply, Cslib.Probability.tsum_option_eq]
  simp

/-- Sequential composition `A.bind f`: run `A` to obtain `a : α`, then run `f a`. -/
@[expose] noncomputable def bind (A : GraphQueryAlg V n α)
    (f : α → GraphQueryAlg V n β) : GraphQueryAlg V n β where
  State := A.State ⊕ (Σ a : α, (f a).State)
  init := A.init.bind fun
    | .inl a => (f a).init.map (Sum.map id fun s' ↦ .inr ⟨a, s'⟩)
    | .inr s => PMF.pure (.inr (.inl s))
  query
    | .inl s => A.query s
    | .inr ⟨a, s'⟩ => (f a).query s'
  step
    | .inl s, r => (A.step s r).bind fun
      | .inl a => (f a).init.map (Sum.map id fun s' ↦ .inr ⟨a, s'⟩)
      | .inr s₁ => PMF.pure (.inr (.inl s₁))
    | .inr ⟨a, s'⟩, r => ((f a).step s' r).map (Sum.map id fun s'' ↦ .inr ⟨a, s''⟩)

private def bindInl (A : GraphQueryAlg V n α) (f : α → GraphQueryAlg V n β)
    (s : A.State) : (A.bind f).State :=
  Sum.inl s

private def bindInr (A : GraphQueryAlg V n α) (f : α → GraphQueryAlg V n β)
    (a : α) (s' : (f a).State) : (A.bind f).State :=
  Sum.inr ⟨a, s'⟩

private noncomputable def bindEmbed (A : GraphQueryAlg V n α)
    (f : α → GraphQueryAlg V n β) :
    α ⊕ A.State → PMF (β ⊕ (A.bind f).State)
  | .inl a => (f a).init.map (Sum.map id (bindInr A f a))
  | .inr s => PMF.pure (.inr (bindInl A f s))

private theorem runFrom_bind_inr (A : GraphQueryAlg V n α)
    (f : α → GraphQueryAlg V n β) (o : (q : GraphQuery V n) → q.Response)
    (a : α) (k : ℕ) (x : β ⊕ (f a).State) :
    (A.bind f).runFrom o k (Sum.map id (bindInr A f a) x) = (f a).runFrom o k x := by
  induction k generalizing x with
  | zero => cases x <;> rfl
  | succ k ih =>
    cases x with
    | inl b => rfl
    | inr s' =>
      change (((f a).step s' (o ((f a).query s'))).map
        (Sum.map id (bindInr A f a))).bind ((A.bind f).runFrom o k) = _
      rw [PMF.bind_map]
      change _ = ((f a).step s' (o ((f a).query s'))).bind ((f a).runFrom o k)
      congr 1; funext y; exact ih y

private theorem bindEmbed_runFrom_inl (A : GraphQueryAlg V n α)
    (f : α → GraphQueryAlg V n β) (o : (q : GraphQuery V n) → q.Response)
    (k : ℕ) (a : α) :
    (bindEmbed A f (.inl a)).bind ((A.bind f).runFrom o k) = (f a).run o k := by
  have h0 : bindEmbed A f (.inl a) = (f a).init.map (Sum.map id (bindInr A f a)) := rfl
  rw [h0, PMF.bind_map]
  change (f a).init.bind _ = (f a).init.bind ((f a).runFrom o k)
  congr 1; funext y; exact runFrom_bind_inr A f o a k y

private theorem bindEmbed_runFrom_inr_succ (A : GraphQueryAlg V n α)
    (f : α → GraphQueryAlg V n β) (o : (q : GraphQuery V n) → q.Response)
    (k : ℕ) (s : A.State) :
    (bindEmbed A f (.inr s)).bind ((A.bind f).runFrom o (k + 1)) =
      (A.step s (o (A.query s))).bind fun y ↦
        (bindEmbed A f y).bind ((A.bind f).runFrom o k) := by
  have h0 : bindEmbed A f (.inr s) = PMF.pure (.inr (bindInl A f s)) := rfl
  rw [h0, PMF.pure_bind]
  change ((A.step s (o (A.query s))).bind (bindEmbed A f)).bind ((A.bind f).runFrom o k) = _
  rw [PMF.bind_bind]

private theorem runFrom_bind_none (A : GraphQueryAlg V n α)
    (f : α → GraphQueryAlg V n β) (o : (q : GraphQuery V n) → q.Response)
    (k : ℕ) (x : α ⊕ A.State) :
    ((bindEmbed A f x).bind ((A.bind f).runFrom o k)) none =
      A.runFrom o k x none +
        ∑ j ∈ Finset.range (k + 1), ∑' a : α,
          A.haltAtFrom o j x a * (f a).run o (k - j) none := by
  induction k generalizing x with
  | zero =>
    cases x with
    | inl a =>
      classical
      rw [bindEmbed_runFrom_inl]
      simp [runFrom, haltAtFrom, PMF.pure_apply]
    | inr s =>
      simp [bindEmbed, runFrom, haltAtFrom, PMF.pure_apply]
  | succ k ih =>
    cases x with
    | inl a =>
      classical
      rw [bindEmbed_runFrom_inl, Finset.sum_range_succ']
      have hzero : ∑ j ∈ Finset.range (k + 1), ∑' a' : α,
          A.haltAtFrom o (j + 1) (.inl a) a' * (f a').run o (k + 1 - (j + 1)) none = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [haltAtFrom]
      rw [hzero, zero_add]
      simp [runFrom, haltAtFrom, PMF.pure_apply]
    | inr s =>
      rw [bindEmbed_runFrom_inr_succ, PMF.bind_apply]
      simp_rw [ih, mul_add]
      rw [tsum_add]
      have h1 : ∑' y, A.step s (o (A.query s)) y * A.runFrom o k y none =
          A.runFrom o (k + 1) (.inr s) none := by
        rw [runFrom_succ_inr, PMF.bind_apply]
      rw [h1]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [← CoinAlgorithm.tsum_finset_sum_ennreal]
      symm
      rw [Finset.sum_range_succ']
      have h0 : ∑' a : α, A.haltAtFrom o 0 (.inr s) a * (f a).run o (k + 1 - 0) none = 0 := by
        simp [haltAtFrom]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Nat.succ_sub_succ_eq_sub, haltAtFrom]
      simp_rw [← ENNReal.tsum_mul_right]
      rw [tsum_comm]
      refine tsum_congr fun y ↦ ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun a ↦ by ring

private theorem runFrom_bind_some (A : GraphQueryAlg V n α)
    (f : α → GraphQueryAlg V n β) (o : (q : GraphQuery V n) → q.Response)
    (k : ℕ) (x : α ⊕ A.State) (b : β) :
    ((bindEmbed A f x).bind ((A.bind f).runFrom o k)) (some b) =
      ∑ j ∈ Finset.range (k + 1), ∑' a : α,
        A.haltAtFrom o j x a * (f a).run o (k - j) (some b) := by
  induction k generalizing x with
  | zero =>
    cases x with
    | inl a =>
      classical
      rw [bindEmbed_runFrom_inl]
      simp [haltAtFrom]
    | inr s =>
      simp [bindEmbed, runFrom, haltAtFrom, PMF.pure_apply]
  | succ k ih =>
    cases x with
    | inl a =>
      classical
      rw [bindEmbed_runFrom_inl, Finset.sum_range_succ']
      have hzero : ∑ j ∈ Finset.range (k + 1), ∑' a' : α,
          A.haltAtFrom o (j + 1) (.inl a) a' * (f a').run o (k + 1 - (j + 1)) (some b) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [haltAtFrom]
      rw [hzero, zero_add]
      simp [haltAtFrom]
    | inr s =>
      rw [bindEmbed_runFrom_inr_succ, PMF.bind_apply]
      simp_rw [ih, Finset.mul_sum]
      rw [← CoinAlgorithm.tsum_finset_sum_ennreal]
      symm
      rw [Finset.sum_range_succ']
      have h0 : ∑' a : α, A.haltAtFrom o 0 (.inr s) a * (f a).run o (k + 1 - 0) (some b) = 0 := by
        simp [haltAtFrom]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Nat.succ_sub_succ_eq_sub, haltAtFrom]
      simp_rw [← ENNReal.tsum_mul_right]
      rw [tsum_comm]
      refine tsum_congr fun y ↦ ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun a ↦ by ring

private theorem run_bind_eq (A : GraphQueryAlg V n α)
    (f : α → GraphQueryAlg V n β) (o : (q : GraphQuery V n) → q.Response) (k : ℕ) :
    (A.bind f).run o k = A.init.bind fun x ↦
      (bindEmbed A f x).bind ((A.bind f).runFrom o k) := by
  change (A.init.bind (bindEmbed A f)).bind ((A.bind f).runFrom o k) = _
  rw [PMF.bind_bind]

private theorem run_bind_none (A : GraphQueryAlg V n α)
    (f : α → GraphQueryAlg V n β) (o : (q : GraphQuery V n) → q.Response) (k : ℕ) :
    (A.bind f).run o k none = A.run o k none +
      ∑ j ∈ Finset.range (k + 1), ∑' a : α,
        A.haltAt o j a * (f a).run o (k - j) none := by
  rw [run_bind_eq, PMF.bind_apply]
  simp_rw [runFrom_bind_none, mul_add]
  rw [tsum_add]
  have h1 : ∑' x, A.init x * A.runFrom o k x none = A.run o k none := by
    rw [run_eq_bind, PMF.bind_apply]
  rw [h1]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [← CoinAlgorithm.tsum_finset_sum_ennreal]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun a ↦ ?_
  simp only [haltAt]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun x ↦ by ring

private theorem run_bind_some (A : GraphQueryAlg V n α)
    (f : α → GraphQueryAlg V n β) (o : (q : GraphQuery V n) → q.Response) (k : ℕ) (b : β) :
    (A.bind f).run o k (some b) =
      ∑ j ∈ Finset.range (k + 1), ∑' a : α,
        A.haltAt o j a * (f a).run o (k - j) (some b) := by
  rw [run_bind_eq, PMF.bind_apply]
  simp_rw [runFrom_bind_some, Finset.mul_sum]
  rw [← CoinAlgorithm.tsum_finset_sum_ennreal]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun a ↦ ?_
  simp only [haltAt]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun x ↦ by ring

private def antiDiag (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (k + 1)).image fun j ↦ (j, k - j)

private theorem sum_biUnion_antiDiag (u v : ℕ → ℝ≥0∞) (N : ℕ) :
    ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (k + 1), u j * v (k - j) =
      ∑ p ∈ (Finset.range N).biUnion antiDiag, u p.1 * v p.2 := by
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [antiDiag, Finset.sum_image]
    intro j₁ _ j₂ _ h
    exact (Prod.mk.inj h).1
  · intro k₁ _ k₂ _ hne
    change Disjoint (antiDiag k₁) (antiDiag k₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [antiDiag, Finset.mem_image, Finset.mem_range] at hp₁ hp₂
    obtain ⟨j₁, hj₁, rfl⟩ := hp₁
    obtain ⟨j₂, hj₂, hEq⟩ := hp₂
    obtain ⟨rfl, hsub⟩ := Prod.mk.inj hEq
    omega

private theorem tsum_cauchy_ennreal (u v : ℕ → ℝ≥0∞) :
    ∑' k : ℕ, ∑ j ∈ Finset.range (k + 1), u j * v (k - j) =
      (∑' j : ℕ, u j) * (∑' m : ℕ, v m) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  apply le_antisymm
  · refine iSup_le fun N ↦ ?_
    have hle : ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (k + 1), u j * v (k - j) ≤
        (∑ j ∈ Finset.range N, u j) * (∑ m ∈ Finset.range N, v m) := by
      have hprod : (∑ j ∈ Finset.range N, u j) * (∑ m ∈ Finset.range N, v m) =
          ∑ p ∈ Finset.range N ×ˢ Finset.range N, u p.1 * v p.2 := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
      have hsub : (Finset.range N).biUnion antiDiag ⊆ Finset.range N ×ˢ Finset.range N := by
        intro p hp
        simp only [Finset.mem_biUnion, Finset.mem_range, antiDiag, Finset.mem_image] at hp
        obtain ⟨k, hk, j, hj, rfl⟩ := hp
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩
      rw [sum_biUnion_antiDiag, hprod]
      exact Finset.sum_le_sum_of_subset hsub
    exact le_trans hle (mul_le_mul (le_iSup (fun K ↦ ∑ j ∈ Finset.range K, u j) N)
      (le_iSup (fun K ↦ ∑ m ∈ Finset.range K, v m) N) bot_le bot_le)
  · rw [ENNReal.iSup_mul]
    refine iSup_le fun J ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun M ↦ ?_
    let N : ℕ := J + M
    refine le_trans ?_ (le_iSup (fun K ↦ ∑ k ∈ Finset.range K,
      ∑ j ∈ Finset.range (k + 1), u j * v (k - j)) N)
    have hprod : (∑ j ∈ Finset.range J, u j) * (∑ m ∈ Finset.range M, v m) =
        ∑ p ∈ Finset.range J ×ˢ Finset.range M, u p.1 * v p.2 := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    have hsub : Finset.range J ×ˢ Finset.range M ⊆ (Finset.range N).biUnion antiDiag := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      rw [Finset.mem_range] at hp1 hp2
      simp only [Finset.mem_biUnion, Finset.mem_range, antiDiag, Finset.mem_image]
      refine ⟨p.1 + p.2, by omega, p.1, by omega, ?_⟩
      ext
      · rfl
      · exact Nat.add_sub_cancel_left p.1 p.2
    rw [hprod, sum_biUnion_antiDiag]
    exact Finset.sum_le_sum_of_subset hsub

/-- Exact output distribution of sequential composition `A.bind f`. -/
theorem outputProb_bind (A : GraphQueryAlg V n α) (f : α → GraphQueryAlg V n β)
    (o : (q : GraphQuery V n) → q.Response) (b : β) :
    (A.bind f).outputProb o b = ∑' a : α, A.outputProb o a * (f a).outputProb o b := by
  apply le_antisymm
  · rw [outputProb]
    refine iSup_le fun k ↦ ?_
    rw [run_bind_some]
    calc
      ∑ j ∈ Finset.range (k + 1), ∑' a : α, A.haltAt o j a * (f a).run o (k - j) (some b)
          ≤ ∑ j ∈ Finset.range (k + 1), ∑' a : α,
              A.haltAt o j a * (f a).outputProb o b := by
            refine Finset.sum_le_sum fun j _ ↦ tsum_le_tsum fun a ↦ ?_
            gcongr
            exact le_iSup (fun m ↦ (f a).run o m (some b)) (k - j)
      _ = ∑' a : α, (∑ j ∈ Finset.range (k + 1), A.haltAt o j a) * (f a).outputProb o b := by
            rw [CoinAlgorithm.tsum_finset_sum_ennreal]
            refine tsum_congr fun a ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ ∑' a : α, A.outputProb o a * (f a).outputProb o b := by
            refine tsum_le_tsum fun a ↦ ?_
            gcongr
            rw [← run_some_eq_sum_haltAt]
            exact le_iSup (fun m ↦ A.run o m (some a)) k
  · have hstep : ∀ J M : ℕ, ∑' a : α, A.run o J (some a) * (f a).run o M (some b) ≤
        (A.bind f).outputProb o b := by
      intro J M
      refine le_trans ?_ (le_iSup (fun k ↦ (A.bind f).run o k (some b)) (J + M))
      rw [run_bind_some]
      calc
        ∑' a : α, A.run o J (some a) * (f a).run o M (some b)
            = ∑ j ∈ Finset.range (J + 1), ∑' a : α,
                A.haltAt o j a * (f a).run o M (some b) := by
              simp_rw [run_some_eq_sum_haltAt, Finset.sum_mul]
              rw [← CoinAlgorithm.tsum_finset_sum_ennreal]
        _ ≤ ∑ j ∈ Finset.range (J + 1), ∑' a : α,
              A.haltAt o j a * (f a).run o (J + M - j) (some b) := by
              refine Finset.sum_le_sum fun j hj ↦ tsum_le_tsum fun a ↦ ?_
              have hj' : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              gcongr
              exact (f a).run_some_mono o b (by omega)
        _ ≤ ∑ j ∈ Finset.range (J + M + 1), ∑' a : α,
              A.haltAt o j a * (f a).run o (J + M - j) (some b) :=
              Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have hM : ∀ M : ℕ, ∑' a : α, A.outputProb o a * (f a).run o M (some b) ≤
        (A.bind f).outputProb o b := by
      intro M
      have heq : ∑' a : α, A.outputProb o a * (f a).run o M (some b) =
          ⨆ J : ℕ, ∑' a : α, A.run o J (some a) * (f a).run o M (some b) := by
        rw [← ENNReal.tsum_iSup_of_monotone]
        · refine tsum_congr fun a ↦ ?_
          rw [outputProb, ENNReal.iSup_mul]
        · intro a i j hij; dsimp only; gcongr; exact A.run_some_mono o a hij
      rw [heq]
      exact iSup_le fun J ↦ hstep J M
    have heq2 : ∑' a : α, A.outputProb o a * (f a).outputProb o b =
        ⨆ M : ℕ, ∑' a : α, A.outputProb o a * (f a).run o M (some b) := by
      rw [← ENNReal.tsum_iSup_of_monotone]
      · refine tsum_congr fun a ↦ ?_
        rw [show (f a).outputProb o b = ⨆ M : ℕ, (f a).run o M (some b) from rfl, ENNReal.mul_iSup]
      · intro a i j hij; dsimp only; gcongr; exact (f a).run_some_mono o b hij
    rw [heq2]
    exact iSup_le hM

/-- Exact expected-query identity for sequential composition `A.bind f`. -/
theorem expectedQueries_bind (A : GraphQueryAlg V n α) (f : α → GraphQueryAlg V n β)
    (o : (q : GraphQuery V n) → q.Response) :
    (A.bind f).expectedQueries o =
      A.expectedQueries o + ∑' a : α, A.outputProb o a * (f a).expectedQueries o := by
  simp only [expectedQueries, run_bind_none]
  rw [tsum_add]
  congr 1
  calc
    ∑' k : ℕ, ∑ j ∈ Finset.range (k + 1), ∑' a : α, A.haltAt o j a * (f a).run o (k - j) none
        = ∑' k : ℕ, ∑' a : α, ∑ j ∈ Finset.range (k + 1),
            A.haltAt o j a * (f a).run o (k - j) none := by
          refine tsum_congr fun k ↦ CoinAlgorithm.tsum_finset_sum_ennreal _ _
    _ = ∑' a : α, ∑' k : ℕ, ∑ j ∈ Finset.range (k + 1),
          A.haltAt o j a * (f a).run o (k - j) none := tsum_comm
    _ = ∑' a : α, (∑' j : ℕ, A.haltAt o j a) * ∑' m : ℕ, (f a).run o m none := by
          refine tsum_congr fun a ↦ tsum_cauchy_ennreal (fun j ↦ A.haltAt o j a)
            (fun m ↦ (f a).run o m none)
    _ = ∑' a : α, A.outputProb o a * ∑' m : ℕ, (f a).run o m none := by
          refine tsum_congr fun a ↦ by rw [outputProb_eq_tsum_haltAt]

end GraphQueryAlg

/-! ### Guaranteed-Query Loop Bodies and Exact Repetition (Wald's Identity) -/

/-- A query algorithm that always performs at least one graph query before halting.
Used as the body of an indefinite repeat-until-success loop so every retry consumes at least one
query. -/
structure LoopBody (V : Type) (n : ℕ) (α : Type) where
  /-- Internal state space. -/
  State : Type
  /-- Initial distribution over querying states (at least one query is guaranteed). -/
  init : PMF State
  /-- Query issued from state `s`. -/
  query : State → GraphQuery V n
  /-- Randomized transition after receiving the oracle's response. -/
  step : ∀ s : State, (query s).Response → PMF (α ⊕ State)

namespace LoopBody

variable {V : Type} {n : ℕ} {α β : Type}

/-- Embed a `LoopBody` as a `GraphQueryAlg`. -/
@[expose] noncomputable def toAlg (L : LoopBody V n α) : GraphQueryAlg V n α where
  State := L.State
  init := L.init.map Sum.inr
  query := L.query
  step := L.step

/-- Sequential composition of a guaranteed-query body `L` with a continuation `f`. -/
noncomputable def bind (L : LoopBody V n α)
    (f : α → GraphQueryAlg V n β) : LoopBody V n β where
  State := (L.toAlg.bind f).State
  init := L.init.map (GraphQueryAlg.bindInl L.toAlg f)
  query := (L.toAlg.bind f).query
  step := (L.toAlg.bind f).step

theorem toAlg_bind_run (L : LoopBody V n α) (f : α → GraphQueryAlg V n β)
    (o : (q : GraphQuery V n) → q.Response) (k : ℕ) :
    (L.bind f).toAlg.run o k = (L.toAlg.bind f).run o k := by
  have hrf : ∀ (m : ℕ) (x : β ⊕ (L.toAlg.bind f).State),
      (L.bind f).toAlg.runFrom o m x = (L.toAlg.bind f).runFrom o m x := by
    intro m
    induction m with
    | zero => intro x; cases x <;> rfl
    | succ m ih =>
      intro x
      cases x with
      | inl b => rfl
      | inr s =>
        change ((L.toAlg.bind f).step s (o ((L.toAlg.bind f).query s))).bind
          ((L.bind f).toAlg.runFrom o m) =
          ((L.toAlg.bind f).step s (o ((L.toAlg.bind f).query s))).bind
          ((L.toAlg.bind f).runFrom o m)
        congr 1; funext y; exact ih y
  have hinit : (L.bind f).toAlg.init = (L.toAlg.bind f).init := by
    have h1 : (L.bind f).toAlg.init =
        L.init.map (fun s ↦ Sum.inr (GraphQueryAlg.bindInl L.toAlg f s)) :=
      PMF.map_comp _ _ _
    have h2 : (L.toAlg.bind f).init =
        L.init.map (fun s ↦ Sum.inr (GraphQueryAlg.bindInl L.toAlg f s)) := by
      change (L.init.map Sum.inr).bind (GraphQueryAlg.bindEmbed L.toAlg f) = _
      exact (PMF.bind_map L.init Sum.inr (GraphQueryAlg.bindEmbed L.toAlg f)).trans rfl
    exact h1.trans h2.symm
  rw [GraphQueryAlg.run_eq_bind, GraphQueryAlg.run_eq_bind]
  change (L.bind f).toAlg.init.bind ((L.bind f).toAlg.runFrom o k) =
    (L.toAlg.bind f).init.bind ((L.toAlg.bind f).runFrom o k)
  rw [hinit]
  congr 1; funext x; exact hrf k x

theorem toAlg_bind_outputProb (L : LoopBody V n α) (f : α → GraphQueryAlg V n β)
    (o : (q : GraphQuery V n) → q.Response) (b : β) :
    (L.bind f).toAlg.outputProb o b = ∑' a : α, L.toAlg.outputProb o a * (f a).outputProb o b := by
  have h : (L.bind f).toAlg.outputProb o b = (L.toAlg.bind f).outputProb o b := by
    simp only [GraphQueryAlg.outputProb_eq_iSup, toAlg_bind_run]
  rw [h, GraphQueryAlg.outputProb_bind]

theorem toAlg_bind_expectedQueries (L : LoopBody V n α) (f : α → GraphQueryAlg V n β)
    (o : (q : GraphQuery V n) → q.Response) :
    (L.bind f).toAlg.expectedQueries o =
      L.toAlg.expectedQueries o + ∑' a : α, L.toAlg.outputProb o a * (f a).expectedQueries o := by
  have h : (L.bind f).toAlg.expectedQueries o = (L.toAlg.bind f).expectedQueries o := by
    simp only [GraphQueryAlg.expectedQueries_eq_tsum, toAlg_bind_run]
  rw [h, GraphQueryAlg.expectedQueries_bind]

/-- Repeat a single-iteration body `L : LoopBody V n (Option α)` indefinitely until it returns
`some a`. -/
@[expose] noncomputable def repeatLoop (L : LoopBody V n (Option α)) : GraphQueryAlg V n α where
  State := L.State
  init := L.init.map Sum.inr
  query := L.query
  step s r := (L.step s r).bind fun
    | .inl (some a) => PMF.pure (.inl a)
    | .inl none => L.init.map Sum.inr
    | .inr s' => PMF.pure (.inr s')

/-- Continuation for one step of `repeatTrunc`. -/
private noncomputable def repeatCont (next : GraphQueryAlg V n (Option α)) :
    Option α → GraphQueryAlg V n (Option α)
  | some a => GraphQueryAlg.ofPMF (PMF.pure (some a))
  | none => next

/-- Finite `m`-iteration truncation of `L.repeatLoop`. -/
private noncomputable def repeatTrunc (L : LoopBody V n (Option α)) :
    ℕ → GraphQueryAlg V n (Option α)
  | 0 => GraphQueryAlg.ofPMF (PMF.pure none)
  | m + 1 => L.toAlg.bind (repeatCont (L.repeatTrunc m))

private noncomputable def rtState (L : LoopBody V n (Option α)) (m : ℕ) (s : L.State) :
    (L.repeatTrunc (m + 1)).State :=
  GraphQueryAlg.bindInl L.toAlg (repeatCont (L.repeatTrunc m)) s

private theorem repeatTrunc_outputProb_some (L : LoopBody V n (Option α))
    (o : (q : GraphQuery V n) → q.Response) (m : ℕ) (a : α) :
    (L.repeatTrunc m).outputProb o (some a) =
      L.toAlg.outputProb o (some a) *
        ∑ i ∈ Finset.range m, (L.toAlg.outputProb o none) ^ i := by
  induction m with
  | zero =>
    simp [repeatTrunc, GraphQueryAlg.outputProb_ofPMF, PMF.pure_apply]
  | succ m ih =>
    rw [repeatTrunc, GraphQueryAlg.outputProb_bind, Cslib.Probability.tsum_option_eq]
    have hsome : ∑' a' : α, L.toAlg.outputProb o (some a') *
        (repeatCont (L.repeatTrunc m) (some a')).outputProb o (some a) =
        L.toAlg.outputProb o (some a) := by
      simp_rw [repeatCont, GraphQueryAlg.outputProb_ofPMF, PMF.pure_apply]
      rw [tsum_eq_single a]
      · simp
      · intro a' ha'
        have hne : some a ≠ some a' := fun h ↦ ha' (Option.some.inj h).symm
        simp [hne]
    rw [hsome, repeatCont, ih, Finset.sum_range_succ', pow_zero, mul_add, mul_one, add_comm]
    rw [add_comm (L.toAlg.outputProb o (some a))]
    congr 1
    simp_rw [pow_succ']
    rw [← Finset.mul_sum]
    ring

private theorem repeatTrunc_expectedQueries (L : LoopBody V n (Option α))
    (o : (q : GraphQuery V n) → q.Response) (m : ℕ) :
    (L.repeatTrunc m).expectedQueries o =
      L.toAlg.expectedQueries o *
        ∑ i ∈ Finset.range m, (L.toAlg.outputProb o none) ^ i := by
  induction m with
  | zero =>
    simp [repeatTrunc, GraphQueryAlg.expectedQueries_ofPMF]
  | succ m ih =>
    rw [repeatTrunc, GraphQueryAlg.expectedQueries_bind, Cslib.Probability.tsum_option_eq]
    have hsome : ∑' a' : α, L.toAlg.outputProb o (some a') *
        (repeatCont (L.repeatTrunc m) (some a')).expectedQueries o = 0 := by
      simp [repeatCont, GraphQueryAlg.expectedQueries_ofPMF]
    rw [hsome, add_zero, repeatCont, ih, Finset.sum_range_succ', pow_zero, mul_add, mul_one,
      add_comm]
    congr 1
    simp_rw [pow_succ']
    rw [← Finset.mul_sum]
    ring

private theorem repeatTrunc_run_succ_eq (L : LoopBody V n (Option α))
    (o : (q : GraphQuery V n) → q.Response) (m k : ℕ) :
    (L.repeatTrunc (m + 1)).run o k =
      L.init.bind fun s ↦ (L.repeatTrunc (m + 1)).runFrom o k (.inr (rtState L m s)) := by
  change (L.toAlg.bind (repeatCont (L.repeatTrunc m))).run o k = _
  rw [GraphQueryAlg.run_bind_eq]
  have hbm := PMF.bind_map L.init Sum.inr fun x : Option α ⊕ L.toAlg.State ↦
    (GraphQueryAlg.bindEmbed L.toAlg (repeatCont (L.repeatTrunc m)) x).bind
      ((L.toAlg.bind (repeatCont (L.repeatTrunc m))).runFrom o k)
  refine hbm.trans ?_
  congr 1; funext s
  have h0 : GraphQueryAlg.bindEmbed L.toAlg (repeatCont (L.repeatTrunc m)) (.inr s) =
      PMF.pure (.inr (rtState L m s)) := rfl
  exact (congrArg (fun p ↦ p.bind ((L.repeatTrunc (m + 1)).runFrom o k)) h0).trans
    (PMF.pure_bind _ _)

private theorem repeatTrunc_runFrom_step (L : LoopBody V n (Option α))
    (o : (q : GraphQuery V n) → q.Response) (m k : ℕ) (s : L.State) :
    (L.repeatTrunc (m + 1)).runFrom o (k + 1) (.inr (rtState L m s)) =
      (L.step s (o (L.query s))).bind fun
        | .inl (some a) => PMF.pure (some (some a))
        | .inl none => (L.repeatTrunc m).run o k
        | .inr s' => (L.repeatTrunc (m + 1)).runFrom o k (.inr (rtState L m s')) := by
  have h1 := GraphQueryAlg.bindEmbed_runFrom_inr_succ L.toAlg (repeatCont (L.repeatTrunc m)) o k s
  have h0 : GraphQueryAlg.bindEmbed L.toAlg (repeatCont (L.repeatTrunc m)) (.inr s) =
      PMF.pure (.inr (rtState L m s)) := rfl
  have hlhs : (L.repeatTrunc (m + 1)).runFrom o (k + 1) (.inr (rtState L m s)) =
      (L.toAlg.step s (o (L.toAlg.query s))).bind fun y ↦
        (GraphQueryAlg.bindEmbed L.toAlg (repeatCont (L.repeatTrunc m)) y).bind
          ((L.toAlg.bind (repeatCont (L.repeatTrunc m))).runFrom o k) := by
    rw [← PMF.pure_bind (.inr (rtState L m s)) ((L.repeatTrunc (m + 1)).runFrom o (k + 1))]
    exact h1
  rw [hlhs]
  change (L.step s (o (L.query s))).bind _ = _
  congr 1; funext x
  cases x with
  | inl opt =>
    cases opt with
    | none =>
      exact GraphQueryAlg.bindEmbed_runFrom_inl L.toAlg (repeatCont (L.repeatTrunc m)) o k none
    | some a =>
      have h2 := GraphQueryAlg.bindEmbed_runFrom_inl L.toAlg
        (repeatCont (L.repeatTrunc m)) o k (some a)
      rw [h2, repeatCont, GraphQueryAlg.run_ofPMF]
      simp [PMF.map]
  | inr s' =>
    have h3 : GraphQueryAlg.bindEmbed L.toAlg (repeatCont (L.repeatTrunc m)) (.inr s') =
        PMF.pure (.inr (rtState L m s')) := rfl
    rw [h3, PMF.pure_bind]
    rfl

private theorem repeatLoop_run_eq (L : LoopBody V n (Option α))
    (o : (q : GraphQuery V n) → q.Response) (k : ℕ) :
    L.repeatLoop.run o k = L.init.bind fun s ↦ L.repeatLoop.runFrom o k (.inr s) := by
  rw [GraphQueryAlg.run_eq_bind]
  exact PMF.bind_map L.init Sum.inr (L.repeatLoop.runFrom o k)

private theorem repeatLoop_runFrom_step (L : LoopBody V n (Option α))
    (o : (q : GraphQuery V n) → q.Response) (k : ℕ) (s : L.State) :
    L.repeatLoop.runFrom o (k + 1) (.inr s) =
      (L.step s (o (L.query s))).bind fun
        | .inl (some a) => PMF.pure (some a)
        | .inl none => L.repeatLoop.run o k
        | .inr s' => L.repeatLoop.runFrom o k (.inr s') := by
  let f : Option α ⊕ L.State → PMF (α ⊕ L.repeatLoop.State) := fun
    | .inl (some a) => PMF.pure (.inl a)
    | .inl none => L.init.map Sum.inr
    | .inr s' => PMF.pure (.inr s')
  have h0 : L.repeatLoop.runFrom o (k + 1) (.inr s) =
      ((L.step s (o (L.query s))).bind f).bind (L.repeatLoop.runFrom o k) := rfl
  rw [h0, PMF.bind_bind]
  congr 1; funext x
  cases x with
  | inl opt =>
    cases opt with
    | none => rfl
    | some a =>
      dsimp [f]
      rw [PMF.pure_bind, GraphQueryAlg.runFrom_inl]
  | inr s' =>
    dsimp [f]
    rw [PMF.pure_bind]

private theorem repeatTrunc_runFrom_eq_repeatLoop (L : LoopBody V n (Option α))
    (o : (q : GraphQuery V n) → q.Response) :
    ∀ k m : ℕ, k ≤ m →
      (∀ s : L.State,
        (∀ a : α, (L.repeatTrunc (m + 1)).runFrom o k (.inr (rtState L m s)) (some (some a)) =
          L.repeatLoop.runFrom o k (.inr s) (some a)) ∧
        (L.repeatTrunc (m + 1)).runFrom o k (.inr (rtState L m s)) none =
          L.repeatLoop.runFrom o k (.inr s) none) := by
  intro k
  induction k with
  | zero =>
    intro m _ s
    exact ⟨fun a ↦ by simp [GraphQueryAlg.runFrom, PMF.pure_apply],
      by simp [GraphQueryAlg.runFrom, PMF.pure_apply]⟩
  | succ k ih =>
    intro m hm s
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) (by omega)
    have hrun_m' : (∀ a : α, (L.repeatTrunc (m' + 1)).run o k (some (some a)) =
          L.repeatLoop.run o k (some a)) ∧
        (L.repeatTrunc (m' + 1)).run o k none = L.repeatLoop.run o k none := by
      constructor
      · intro a
        rw [repeatTrunc_run_succ_eq, repeatLoop_run_eq, PMF.bind_apply, PMF.bind_apply]
        refine tsum_congr fun s' ↦ by rw [(ih m' (by omega) s').1 a]
      · rw [repeatTrunc_run_succ_eq, repeatLoop_run_eq, PMF.bind_apply, PMF.bind_apply]
        refine tsum_congr fun s' ↦ by rw [(ih m' (by omega) s').2]
    rw [repeatTrunc_runFrom_step, repeatLoop_runFrom_step]
    constructor
    · intro a
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun x ↦ ?_
      cases x with
      | inl opt =>
        cases opt with
        | none => rw [hrun_m'.1 a]
        | some a' =>
          simp only [PMF.pure_apply]
          by_cases h : a = a' <;> simp [h]
      | inr s' => rw [(ih (m' + 1) (by omega) s').1 a]
    · rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun x ↦ ?_
      cases x with
      | inl opt =>
        cases opt with
        | none => rw [hrun_m'.2]
        | some a' => simp [PMF.pure_apply]
      | inr s' => rw [(ih (m' + 1) (by omega) s').2]

private theorem repeatTrunc_run_le_repeatLoop (L : LoopBody V n (Option α))
    (o : (q : GraphQuery V n) → q.Response) :
    ∀ m k : ℕ,
      (∀ a : α, (L.repeatTrunc m).run o k (some (some a)) ≤ L.repeatLoop.run o k (some a)) ∧
      (L.repeatTrunc m).run o k none ≤ L.repeatLoop.run o k none := by
  intro m
  induction m with
  | zero =>
    intro k
    constructor
    · intro a; simp [repeatTrunc, GraphQueryAlg.run_ofPMF]
    · simp [repeatTrunc, GraphQueryAlg.run_ofPMF]
  | succ m ih_m =>
    have hfrom : ∀ k (s : L.State),
        (∀ a : α, (L.repeatTrunc (m + 1)).runFrom o k (.inr (rtState L m s)) (some (some a)) ≤
          L.repeatLoop.runFrom o k (.inr s) (some a)) ∧
        (L.repeatTrunc (m + 1)).runFrom o k (.inr (rtState L m s)) none ≤
          L.repeatLoop.runFrom o k (.inr s) none := by
      intro k
      induction k with
      | zero =>
        intro s
        exact ⟨fun a ↦ by simp [GraphQueryAlg.runFrom, PMF.pure_apply],
          by simp [GraphQueryAlg.runFrom, PMF.pure_apply]⟩
      | succ k ih_k =>
        intro s
        rw [repeatTrunc_runFrom_step, repeatLoop_runFrom_step]
        constructor
        · intro a
          rw [PMF.bind_apply, PMF.bind_apply]
          refine tsum_le_tsum fun x ↦ ?_
          gcongr
          cases x with
          | inl opt =>
            cases opt with
            | none => exact (ih_m k).1 a
            | some a' =>
              simp only [PMF.pure_apply]
              by_cases h : a = a' <;> simp [h]
          | inr s' => exact (ih_k s').1 a
        · rw [PMF.bind_apply, PMF.bind_apply]
          refine tsum_le_tsum fun x ↦ ?_
          gcongr
          cases x with
          | inl opt =>
            cases opt with
            | none => exact (ih_m k).2
            | some a' => simp [PMF.pure_apply]
          | inr s' => exact (ih_k s').2
    intro k
    constructor
    · intro a
      rw [repeatTrunc_run_succ_eq, repeatLoop_run_eq, PMF.bind_apply, PMF.bind_apply]
      refine tsum_le_tsum fun s' ↦ ?_
      gcongr
      exact (hfrom k s').1 a
    · rw [repeatTrunc_run_succ_eq, repeatLoop_run_eq, PMF.bind_apply, PMF.bind_apply]
      refine tsum_le_tsum fun s' ↦ ?_
      gcongr
      exact (hfrom k s').2

private theorem repeatLoop_run_eq_repeatTrunc (L : LoopBody V n (Option α))
    (o : (q : GraphQuery V n) → q.Response) {k m : ℕ} (hkm : k < m) :
    (∀ a : α, L.repeatLoop.run o k (some a) = (L.repeatTrunc m).run o k (some (some a))) ∧
    L.repeatLoop.run o k none = (L.repeatTrunc m).run o k none := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) (by omega)
  constructor
  · intro a
    rw [repeatTrunc_run_succ_eq, repeatLoop_run_eq, PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun s' ↦ by
      rw [(repeatTrunc_runFrom_eq_repeatLoop L o k m' (by omega) s').1 a]
  · rw [repeatTrunc_run_succ_eq, repeatLoop_run_eq, PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun s' ↦ by
      rw [(repeatTrunc_runFrom_eq_repeatLoop L o k m' (by omega) s').2]

/-- Exact output distribution of `L.repeatLoop`: geometric amplification by `(1 - p_fail)⁻¹`. -/
theorem outputProb_repeatLoop (L : LoopBody V n (Option α))
    (o : (q : GraphQuery V n) → q.Response) (a : α) :
    L.repeatLoop.outputProb o a =
      L.toAlg.outputProb o (some a) * (1 - L.toAlg.outputProb o none)⁻¹ := by
  have hsup : L.repeatLoop.outputProb o a = ⨆ m : ℕ, (L.repeatTrunc m).outputProb o (some a) := by
    apply le_antisymm
    · rw [GraphQueryAlg.outputProb]
      refine iSup_le fun k ↦ ?_
      rw [(repeatLoop_run_eq_repeatTrunc L o (Nat.lt_succ_self k)).1 a]
      exact le_trans (le_iSup (fun j ↦ (L.repeatTrunc (k + 1)).run o j (some (some a))) k)
        (le_iSup (fun m ↦ (L.repeatTrunc m).outputProb o (some a)) (k + 1))
    · refine iSup_le fun m ↦ iSup_le fun k ↦ ?_
      exact le_trans ((repeatTrunc_run_le_repeatLoop L o m k).1 a)
        (le_iSup (fun j ↦ L.repeatLoop.run o j (some a)) k)
  rw [hsup]
  simp_rw [repeatTrunc_outputProb_some]
  rw [← ENNReal.mul_iSup, ← ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_geometric]

/-- Exact Wald's identity for `L.repeatLoop`: expected queries equal one iteration's expected
queries times `(1 - p_fail)⁻¹`. -/
theorem expectedQueries_repeatLoop (L : LoopBody V n (Option α))
    (o : (q : GraphQuery V n) → q.Response) :
    L.repeatLoop.expectedQueries o =
      L.toAlg.expectedQueries o * (1 - L.toAlg.outputProb o none)⁻¹ := by
  have hsup : L.repeatLoop.expectedQueries o = ⨆ m : ℕ, (L.repeatTrunc m).expectedQueries o := by
    apply le_antisymm
    · rw [GraphQueryAlg.expectedQueries, ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun M ↦ ?_
      have heq : ∑ k ∈ Finset.range M, L.repeatLoop.run o k none =
          ∑ k ∈ Finset.range M, (L.repeatTrunc M).run o k none := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        exact (repeatLoop_run_eq_repeatTrunc L o (Finset.mem_range.mp hk)).2
      rw [heq]
      exact le_trans (sum_le_tsum (Finset.range M))
        (le_iSup (fun m ↦ (L.repeatTrunc m).expectedQueries o) M)
    · refine iSup_le fun m ↦ ?_
      exact tsum_le_tsum fun k ↦ (repeatTrunc_run_le_repeatLoop L o m k).2
  rw [hsup]
  simp_rw [repeatTrunc_expectedQueries]
  rw [← ENNReal.mul_iSup, ← ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_geometric]

end LoopBody

end Papers.arxiv_2211_04981
