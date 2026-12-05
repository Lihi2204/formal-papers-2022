module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You Peng, Xuemin Lin, Michael Yu, Wenjie
   Zhang, Lu Qin, "TDB: Breaking All Hop-Constrained Cycles in Billion-Scale Directed Graphs",
   arXiv:2209.05909, https://arxiv.org/abs/2209.05909. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Cycle
public import Mathlib.Logic.Relation
import CslibFrontier.Foundations.Relation.Acyclic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Hop-Constrained Cycles and Cycle Covers: Core Definitions and Structural Results

This module formalizes the foundational graph-theoretic definitions and structural results of
Peng, Lin, Yu, Zhang, and Qin, *"TDB: Breaking All Hop-Constrained Cycles in Billion-Scale
Directed Graphs"* (`arXiv:2209.05909`, Section 2 and Section 5.7):

## Main definitions

* `Papers.arxiv_2209_05909.IsDirPath`: directed walk from `u` to `v` in a `Digraph V`.
* `Papers.arxiv_2209_05909.IsCircuit`: nonempty closed directed walk (circuit).
* `Papers.arxiv_2209_05909.IsSimpleCycle`: simple directed cycle (no repeated vertices).
* `Papers.arxiv_2209_05909.IsConstrainedCycle`: Definition 1 (`main.tex:405-407`), simple cycle
  with `3 ≤ c.length ≤ k`.
* `Papers.arxiv_2209_05909.IsHopConstrainedCycleCover`: Definition 2 (`main.tex:409-410`),
  vertex set intersecting every constrained cycle.
* `Papers.arxiv_2209_05909.IsOptimalCycleCover`: Definition 3 (`main.tex:419-422`),
  minimum-cardinality hop-constrained cycle cover.
* `Papers.arxiv_2209_05909.IsMinimalCycleCover`: Definition 4 (`main.tex:424-426`),
  inclusion-minimal hop-constrained cycle cover.
* `Papers.arxiv_2209_05909.IsKCycleEdgeCover`: Definition 5 (`main.tex:479-481`), edge-cover
  variant (`K`-cycle transversal).
* `Papers.arxiv_2209_05909.lineDigraph`: line-digraph construction for `DARC-DV`
  (`main.tex:608`).
* `Papers.arxiv_2209_05909.deleteVerts`, `Papers.arxiv_2209_05909.induceVerts`,
  `Papers.arxiv_2209_05909.sdAvoiding`: vertex deletion, induced subgraphs, and shortest
  avoiding path distance `sd(u, s | T)`.

## Main results

* `Papers.arxiv_2209_05909.cover_circuits_of_cover_simpleCycles`: Theorem 1 (`the:simpleCycle`,
  `main.tex:431-438`), covering all simple cycles covers all circuits.
* `Papers.arxiv_2209_05909.cover_le_k_circuits_of_cover_le_k_simpleCycles` and
  `Papers.arxiv_2209_05909.cover_constrained_circuits_of_girth_ge_three`: hop-constrained
  variants of the Remark (`main.tex:439`).
* `Papers.arxiv_2209_05909.remark_simpleCycle_counterexample`: counterexample showing that the
  Remark (`main.tex:439`) fails for `3 ≤ |c| ≤ k` in the presence of 2-cycles.
* `Papers.arxiv_2209_05909.same_scc_of_isSimpleCycle`: strongly connected component membership
  for vertices on a simple cycle (`lemma:pre`, `main.tex:1725-1731`).
-/

public section

namespace Papers.arxiv_2209_05909

universe u

variable {V : Type u}

/-! ### Paths, circuits, and constrained cycles -/

/-- A directed walk (path in the paper's terminology, `main.tex:398`) from `u` to `v` in `G` is a
nonempty vertex sequence starting at `u`, ending at `v`, whose consecutive pairs are arcs of `G`.
Its hop count is `p.length - 1`. -/
def IsDirPath (G : Digraph V) (u v : V) (p : List V) : Prop :=
  p.head? = some u ∧ p.getLast? = some v ∧ p.IsChain G.Adj

/-- The number of hops (edges) of a nonempty vertex sequence `p`. -/
@[expose]
def pathLen (p : List V) : ℕ := p.length - 1

/-- A directed circuit (`main.tex:399`): a nonempty list of vertices whose consecutive entries,
read cyclically, form arcs of `G`. Its hop length is `w.length`. -/
def IsCircuit (G : Digraph V) (w : List V) : Prop :=
  w ≠ [] ∧ (w : Cycle V).Chain G.Adj

/-- A simple directed cycle (`main.tex:401`): a circuit without repeated vertices. -/
def IsSimpleCycle (G : Digraph V) (c : List V) : Prop :=
  c ≠ [] ∧ c.Nodup ∧ (c : Cycle V).Chain G.Adj

/-- **Definition 1 (A Constrained Cycle, `main.tex:405-407`)**: a simple directed cycle `c`
satisfying `3 ≤ |c| ≤ k` (excluding self-loops and bidirectional 2-cycles). -/
def IsConstrainedCycle (G : Digraph V) (k : ℕ) (c : List V) : Prop :=
  IsSimpleCycle G c ∧ 3 ≤ c.length ∧ c.length ≤ k

/-- **Definition 2 (Hop-Constrained Cycle Cover, `main.tex:409-410`)**: a vertex subset `C` that
intersects every constrained cycle of `G` with hop constraint `k`. -/
def IsHopConstrainedCycleCover (G : Digraph V) (k : ℕ) (C : Set V) : Prop :=
  ∀ c, IsConstrainedCycle G k c → ∃ v ∈ c, v ∈ C

/-- **Definition 3 (Optimal Hop-Constrained Cycle Cover, `main.tex:419-422`)**: a finite
hop-constrained cycle cover of minimum cardinality among all finite hop-constrained cycle covers. -/
def IsOptimalCycleCover (G : Digraph V) (k : ℕ) (C : Finset V) : Prop :=
  IsHopConstrainedCycleCover G k (C : Set V) ∧
    ∀ C' : Finset V, IsHopConstrainedCycleCover G k (C' : Set V) → C.card ≤ C'.card

/-- **Definition 4 (Minimal Hop-Constrained Cycle Cover, `main.tex:424-426`)**: an
inclusion-minimal hop-constrained cycle cover (no vertex may be removed while preserving
feasibility). -/
def IsMinimalCycleCover (G : Digraph V) (k : ℕ) (C : Set V) : Prop :=
  IsHopConstrainedCycleCover G k C ∧ ∀ v ∈ C, ¬ IsHopConstrainedCycleCover G k (C \ {v})

/-- The list of directed edges traversed by a cyclic vertex list `c`. -/
def cycleEdges : List V → List (V × V)
  | [] => []
  | a :: l => (a :: l).zip (l ++ [a])

/-- **Definition 5 (`K`-cycle problem, `main.tex:479-481`)**: an edge subset `S` intersecting every
constrained cycle of `G` with hop constraint `k`. -/
def IsKCycleEdgeCover (G : Digraph V) (k : ℕ) (S : Set (V × V)) : Prop :=
  ∀ c, IsConstrainedCycle G k c → ∃ e ∈ cycleEdges c, e ∈ S

/-- **Line-digraph transformation (`DARC-DV`, `main.tex:608`)**: each directed edge `(u, v)` of `G`
becomes a vertex, with a directed edge from `(u, v)` to `(v', w)` whenever `v = v'`. -/
@[expose]
def lineDigraph (G : Digraph V) : Digraph { e : V × V // G.Adj e.1 e.2 } where
  Adj e₁ e₂ := e₁.1.2 = e₂.1.1

/-- Removing a vertex subset `R` from `G` keeps only arcs whose endpoints both lie outside `R`. -/
def deleteVerts (G : Digraph V) (R : Set V) : Digraph V where
  Adj u v := G.Adj u v ∧ u ∉ R ∧ v ∉ R

/-- The subgraph of `G` induced on a vertex subset `U` keeps only arcs with both endpoints in
`U`. -/
def induceVerts (G : Digraph V) (U : Set V) : Digraph V where
  Adj u v := G.Adj u v ∧ u ∈ U ∧ v ∈ U

/-- Shortest directed path distance `sd(u, s | T)` (`main.tex:351-352, 1359`): the minimum hop
count of a directed walk from `u` to `s` whose vertices prior to the final `s` avoid `T`. Takes
value `⊤` when no such path exists and `0` when `u = s`. -/
noncomputable def sdAvoiding (G : Digraph V) (u s : V) (T : Set V) : ℕ∞ :=
  ⨅ p ∈ {p : List V | IsDirPath G u s p ∧ ∀ x ∈ p.dropLast, x ∉ T}, (pathLen p : ℕ∞)

/-! ### Basic API lemmas -/

theorem isDirPath_iff {G : Digraph V} {u v : V} {p : List V} :
    IsDirPath G u v p ↔ p.head? = some u ∧ p.getLast? = some v ∧ p.IsChain G.Adj :=
  Iff.rfl

theorem isDirPath_singleton (G : Digraph V) (u : V) : IsDirPath G u u [u] :=
  ⟨rfl, rfl, List.isChain_singleton u⟩

theorem isDirPath_cons {G : Digraph V} {u w v : V} {p : List V}
    (huw : G.Adj u w) (hp : IsDirPath G w v p) : IsDirPath G u v (u :: p) := by
  obtain ⟨hh, hl, hch⟩ := hp
  have hpne : p ≠ [] := by
    intro h
    simp [h] at hh
  refine ⟨rfl, ?_, ?_⟩
  · rw [List.getLast?_cons, hl]
    rfl
  · exact List.IsChain.cons hch fun y hy => by
      rw [hh] at hy
      cases hy
      exact huw

theorem isDirPath_ne_nil {G : Digraph V} {u v : V} {p : List V}
    (hp : IsDirPath G u v p) : p ≠ [] := by
  intro h
  have := hp.1
  simp [h] at this

theorem isDirPath_head_mem {G : Digraph V} {u v : V} {p : List V}
    (hp : IsDirPath G u v p) : u ∈ p :=
  List.mem_of_head? hp.1

theorem isDirPath_last_mem {G : Digraph V} {u v : V} {p : List V}
    (hp : IsDirPath G u v p) : v ∈ p :=
  List.mem_of_getLast? hp.2.1

theorem isDirPath_append {G : Digraph V} {u w v : V} {p q : List V}
    (hp : IsDirPath G u w p) (hq : IsDirPath G w v q) :
    IsDirPath G u v (p.dropLast ++ q) := by
  obtain ⟨hph, hpl, hpch⟩ := hp
  obtain ⟨hqh, hql, hqch⟩ := hq
  have hpne : p ≠ [] := fun h => by simp [h] at hph
  have hqne : q ≠ [] := fun h => by simp [h] at hqh
  cases hq_eq : q with
  | nil => exact (hqne hq_eq).elim
  | cons b q' =>
    rw [hq_eq] at hqh hql hqch
    simp only [List.head?_cons, Option.some.injEq] at hqh
    subst hqh
    have hp_split : p.dropLast ++ [b] = p := by
      have hlast : p.getLast hpne = b := by
        rw [List.getLast?_eq_some_getLast hpne] at hpl
        exact Option.some.inj hpl
      rw [← hlast]
      exact List.dropLast_append_getLast hpne
    have hch : (p.dropLast ++ b :: q').IsChain G.Adj := by
      have h1 : (p.dropLast ++ [b]).IsChain G.Adj := by rwa [hp_split]
      have h2 : ([b] ++ q').IsChain G.Adj := hqch
      have h3 := List.IsChain.append_overlap h1 h2 (List.cons_ne_nil b [])
      simpa [List.append_assoc] using h3
    refine ⟨?_, ?_, hch⟩
    · cases hdl : p.dropLast with
      | nil =>
        rw [hdl] at hp_split
        simp only [List.nil_append] at hp_split
        rw [← hp_split] at hph
        simpa using hph
      | cons a l =>
        rw [hdl] at hp_split
        rw [← hp_split] at hph
        simpa using hph
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b q')]
      exact hql

@[simp]
theorem pathLen_singleton (a : V) : pathLen [a] = 0 := rfl

@[simp]
theorem pathLen_cons_cons (a b : V) (l : List V) : pathLen (a :: b :: l) = l.length + 1 := rfl

theorem pathLen_cons_of_ne_nil {a : V} {l : List V} (hl : l ≠ []) :
    pathLen (a :: l) = pathLen l + 1 := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons b l' => rfl

theorem pathLen_append_singleton {p : List V} (hp : p ≠ []) (v : V) :
    pathLen (p ++ [v]) = pathLen p + 1 := by
  simp only [pathLen, List.length_append, List.length_singleton]
  have : 1 ≤ p.length := List.length_pos_of_ne_nil hp
  omega

theorem pathLen_append_singleton_eq_length (p : List V) (v : V) :
    pathLen (p ++ [v]) = p.length := by
  simp [pathLen]

theorem pathLen_drop (p : List V) (i : ℕ) : pathLen (p.drop i) = p.length - i - 1 := by
  simp [pathLen]

theorem pathLen_le_of_length_le {p q : List V} (h : p.length ≤ q.length) :
    pathLen p ≤ pathLen q :=
  Nat.sub_le_sub_right h 1

theorem pathLen_eq_length_tail (p : List V) : pathLen p = p.tail.length := by
  cases p <;> rfl

theorem isCircuit_iff {G : Digraph V} {w : List V} :
    IsCircuit G w ↔ w ≠ [] ∧ (w : Cycle V).Chain G.Adj :=
  Iff.rfl

theorem isSimpleCycle_iff {G : Digraph V} {c : List V} :
    IsSimpleCycle G c ↔ c ≠ [] ∧ c.Nodup ∧ (c : Cycle V).Chain G.Adj :=
  Iff.rfl

theorem IsSimpleCycle.ne_nil {G : Digraph V} {c : List V} (hc : IsSimpleCycle G c) : c ≠ [] :=
  hc.1

theorem IsSimpleCycle.nodup {G : Digraph V} {c : List V} (hc : IsSimpleCycle G c) : c.Nodup :=
  hc.2.1

theorem IsSimpleCycle.chain {G : Digraph V} {c : List V} (hc : IsSimpleCycle G c) :
    (c : Cycle V).Chain G.Adj :=
  hc.2.2

theorem IsSimpleCycle.isCircuit {G : Digraph V} {c : List V} (hc : IsSimpleCycle G c) :
    IsCircuit G c :=
  ⟨hc.1, hc.2.2⟩

theorem isConstrainedCycle_iff {G : Digraph V} {k : ℕ} {c : List V} :
    IsConstrainedCycle G k c ↔ IsSimpleCycle G c ∧ 3 ≤ c.length ∧ c.length ≤ k :=
  Iff.rfl

theorem IsConstrainedCycle.isSimpleCycle {G : Digraph V} {k : ℕ} {c : List V}
    (hc : IsConstrainedCycle G k c) : IsSimpleCycle G c :=
  hc.1

theorem IsConstrainedCycle.three_le_length {G : Digraph V} {k : ℕ} {c : List V}
    (hc : IsConstrainedCycle G k c) : 3 ≤ c.length :=
  hc.2.1

theorem IsConstrainedCycle.length_le {G : Digraph V} {k : ℕ} {c : List V}
    (hc : IsConstrainedCycle G k c) : c.length ≤ k :=
  hc.2.2

theorem isHopConstrainedCycleCover_iff {G : Digraph V} {k : ℕ} {C : Set V} :
    IsHopConstrainedCycleCover G k C ↔ ∀ c, IsConstrainedCycle G k c → ∃ v ∈ c, v ∈ C :=
  Iff.rfl

theorem isOptimalCycleCover_iff {G : Digraph V} {k : ℕ} {C : Finset V} :
    IsOptimalCycleCover G k C ↔
      IsHopConstrainedCycleCover G k (C : Set V) ∧
        ∀ C' : Finset V, IsHopConstrainedCycleCover G k (C' : Set V) → C.card ≤ C'.card :=
  Iff.rfl

theorem isMinimalCycleCover_iff {G : Digraph V} {k : ℕ} {C : Set V} :
    IsMinimalCycleCover G k C ↔
      IsHopConstrainedCycleCover G k C ∧ ∀ v ∈ C, ¬ IsHopConstrainedCycleCover G k (C \ {v}) :=
  Iff.rfl

theorem isHopConstrainedCycleCover_univ (G : Digraph V) (k : ℕ) :
    IsHopConstrainedCycleCover G k Set.univ :=
  fun c hc =>
    let ⟨v, hv⟩ := List.exists_mem_of_ne_nil c hc.1.1
    ⟨v, hv, Set.mem_univ v⟩

theorem isHopConstrainedCycleCover_mono {G : Digraph V} {k : ℕ} {C₁ C₂ : Set V}
    (hsub : C₁ ⊆ C₂) (hC₁ : IsHopConstrainedCycleCover G k C₁) :
    IsHopConstrainedCycleCover G k C₂ :=
  fun c hc =>
    let ⟨v, hvc, hvC₁⟩ := hC₁ c hc
    ⟨v, hvc, hsub hvC₁⟩

theorem deleteVerts_adj {G : Digraph V} {R : Set V} {u v : V} :
    (deleteVerts G R).Adj u v ↔ G.Adj u v ∧ u ∉ R ∧ v ∉ R :=
  Iff.rfl

theorem induceVerts_adj {G : Digraph V} {U : Set V} {u v : V} :
    (induceVerts G U).Adj u v ↔ G.Adj u v ∧ u ∈ U ∧ v ∈ U :=
  Iff.rfl

theorem induceVerts_compl_eq_deleteVerts (G : Digraph V) (R : Set V) :
    induceVerts G Rᶜ = deleteVerts G R := by
  ext u v
  simp [induceVerts, deleteVerts]

theorem isSimpleCycle_deleteVerts_iff {G : Digraph V} {R : Set V} {c : List V} :
    IsSimpleCycle (deleteVerts G R) c ↔ IsSimpleCycle G c ∧ ∀ v ∈ c, v ∉ R := by
  constructor
  · rintro ⟨hne, hnd, hch⟩
    refine ⟨⟨hne, hnd, hch.imp fun _ _ h => h.1⟩, fun v hv => ?_⟩
    obtain ⟨w, hvw, -⟩ := Relation.TransGen.head'_iff.1 (Relation.transGen_of_cycle_chain hch hv)
    exact hvw.2.1
  · rintro ⟨⟨hne, hnd, hch⟩, hR⟩
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨hne, hnd, ?_⟩
    rw [Cycle.chain_coe_cons] at hch ⊢
    rw [List.IsChain.iff_mem] at hch
    refine hch.imp fun u v ⟨hu, hv, huv⟩ => ⟨huv, hR u ?_, hR v ?_⟩
    · simp only [List.mem_cons, List.mem_append] at hu ⊢
      tauto
    · simp only [List.mem_cons, List.mem_append] at hv ⊢
      tauto

theorem isConstrainedCycle_deleteVerts_iff {G : Digraph V} {R : Set V} {k : ℕ} {c : List V} :
    IsConstrainedCycle (deleteVerts G R) k c ↔ IsConstrainedCycle G k c ∧ ∀ v ∈ c, v ∉ R := by
  simp only [IsConstrainedCycle, isSimpleCycle_deleteVerts_iff]
  tauto

/-- A vertex set `R` is a hop-constrained cycle cover of `G` if and only if `deleteVerts G R`
contains no constrained cycle. -/
theorem isHopConstrainedCycleCover_iff_no_constrainedCycle {G : Digraph V} {k : ℕ} {R : Set V} :
    IsHopConstrainedCycleCover G k R ↔ ∀ c, ¬ IsConstrainedCycle (deleteVerts G R) k c := by
  constructor
  · intro hR c hc
    obtain ⟨hcG, hdisj⟩ := isConstrainedCycle_deleteVerts_iff.1 hc
    obtain ⟨v, hvc, hvR⟩ := hR c hcG
    exact hdisj v hvc hvR
  · intro hno c hc
    by_contra h
    push Not at h
    exact hno c (isConstrainedCycle_deleteVerts_iff.2 ⟨hc, h⟩)

theorem isSimpleCycle_induceVerts_iff {G : Digraph V} {U : Set V} {c : List V} :
    IsSimpleCycle (induceVerts G U) c ↔ IsSimpleCycle G c ∧ ∀ v ∈ c, v ∈ U := by
  have heq : induceVerts G U = deleteVerts G Uᶜ := by
    ext u v
    simp [induceVerts, deleteVerts]
  rw [heq, isSimpleCycle_deleteVerts_iff]
  simp only [Set.mem_compl_iff, not_not]

theorem isConstrainedCycle_induceVerts_iff {G : Digraph V} {U : Set V} {k : ℕ} {c : List V} :
    IsConstrainedCycle (induceVerts G U) k c ↔ IsConstrainedCycle G k c ∧ ∀ v ∈ c, v ∈ U := by
  simp only [IsConstrainedCycle, isSimpleCycle_induceVerts_iff]
  tauto

theorem sdAvoiding_le_of_path {G : Digraph V} {u s : V} {T : Set V} {p : List V}
    (hp : IsDirPath G u s p) (hT : ∀ x ∈ p.dropLast, x ∉ T) :
    sdAvoiding G u s T ≤ pathLen p := by
  unfold sdAvoiding
  exact biInf_le (f := fun q : List V => (pathLen q : ℕ∞)) ⟨hp, hT⟩

theorem le_sdAvoiding_iff {G : Digraph V} {u s : V} {T : Set V} {b : ℕ} :
    (b : ℕ∞) ≤ sdAvoiding G u s T ↔
      ∀ p, IsDirPath G u s p → (∀ x ∈ p.dropLast, x ∉ T) → b ≤ pathLen p := by
  unfold sdAvoiding
  simp only [le_iInf_iff, Set.mem_ofPred_eq, Nat.cast_le, and_imp]

theorem sdAvoiding_self (G : Digraph V) (s : V) (T : Set V) :
    sdAvoiding G s s T = 0 := by
  apply le_antisymm _ (OrderBot.bot_le _)
  have h := sdAvoiding_le_of_path (isDirPath_singleton G s) (T := T) (by simp)
  simpa [pathLen] using h

theorem sdAvoiding_mono_set {G : Digraph V} {u s : V} {T₁ T₂ : Set V} (hsub : T₁ ⊆ T₂) :
    sdAvoiding G u s T₁ ≤ sdAvoiding G u s T₂ := by
  unfold sdAvoiding
  exact iInf₂_mono' fun p ⟨hp, hT₂⟩ => ⟨p, ⟨hp, fun x hx => fun hx₁ => hT₂ x hx (hsub hx₁)⟩, le_rfl⟩

/-! ### Cycle-edge correspondence and DARC-DV line digraph (`main.tex:608`) -/

private theorem mem_cycleEdges_adj {G : Digraph V} {c : List V}
    (hch : (c : Cycle V).Chain G.Adj) {e : V × V} (he : e ∈ cycleEdges c) :
    G.Adj e.1 e.2 := by
  cases c with
  | nil => simp [cycleEdges] at he
  | cons a l =>
    rw [Cycle.chain_coe_cons] at hch
    rw [cycleEdges] at he
    have hlen : (a :: l).length = (l ++ [a]).length := by simp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
    rw [List.length_zip, hlen, min_self] at hi
    rw [List.getElem_zip]
    have hi_l : i < l.length + 1 := by simpa using hi
    have hch_idx := List.isChain_iff_getElem.1 hch i (by simp; omega)
    have h1 : (a :: (l ++ [a]))[i]'(by simp; omega) = (a :: l)[i]'(by simp; omega) := by
      cases i with
      | zero => rfl
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact List.getElem_append_left (by omega)
    have h2 : (a :: (l ++ [a]))[i + 1]'(by simp; omega) = (l ++ [a])[i]'hi := rfl
    rwa [h1, h2] at hch_idx

/-- For a simple cycle `c`, mapping consecutive cyclic edges produces a simple cycle
of the same length in `lineDigraph G`. -/
theorem lineDigraph_cycle_of_isSimpleCycle {G : Digraph V} {c : List V}
    (hc : IsSimpleCycle G c) :
    ∃ ec : List { e : V × V // G.Adj e.1 e.2 },
      IsSimpleCycle (lineDigraph G) ec ∧ ec.length = c.length ∧
        ec.map Subtype.val = cycleEdges c := by
  obtain ⟨hne, hnd, hch⟩ := hc
  cases c with
  | nil => exact (hne rfl).elim
  | cons a l =>
    let raw := cycleEdges (a :: l)
    let ec : List { e : V × V // G.Adj e.1 e.2 } :=
      raw.pmap (fun e he => ⟨e, mem_cycleEdges_adj hch he⟩) (fun _ h => h)
    have hmap : ec.map Subtype.val = raw := by
      simp [ec, List.map_attach_eq_pmap]
    have hraw_len : raw.length = (a :: l).length := by
      simp [raw, cycleEdges]
    have hec_len : ec.length = (a :: l).length := by
      rw [← List.length_map Subtype.val, hmap, hraw_len]
    have hraw_nodup : raw.Nodup := by
      have hfst : raw.map Prod.fst = a :: l := by
        simp only [raw, cycleEdges]
        exact List.map_fst_zip (by simp)
      exact List.Nodup.of_map Prod.fst (hfst ▸ hnd)
    have hec_nodup : ec.Nodup :=
      List.Nodup.of_map Subtype.val (hmap ▸ hraw_nodup)
    have hec_ne : ec ≠ [] := by
      intro h
      rw [h] at hec_len
      simp at hec_len
    have hch_ec : (ec : Cycle { e : V × V // G.Adj e.1 e.2 }).Chain (lineDigraph G).Adj := by
      cases hec_eq : ec with
      | nil => exact (hec_ne hec_eq).elim
      | cons e₀ rest =>
        rw [Cycle.chain_coe_cons, List.isChain_iff_getElem]
        intro i hi
        have hlen_e : (e₀ :: rest).length = (a :: l).length := by rwa [← hec_eq]
        have hrest_len : rest.length = l.length := by
          simp only [List.length_cons] at hlen_e
          omega
        have hi' : i < (a :: l).length := by
          simp only [List.length_cons, List.length_append, List.length_nil] at hi ⊢
          omega
        have hget : ∀ j (hj : j < (a :: l).length),
            ((e₀ :: rest)[j]'(by omega)).1 = ((a :: l)[j], (l ++ [a])[j]'(by simpa using hj)) := by
          intro j hj
          have h1 : ((e₀ :: rest).map Subtype.val)[j]'(by simp [hrest_len]; simpa using hj) =
              ((e₀ :: rest)[j]'(by omega)).1 := List.getElem_map _
          rw [← h1]
          have h2 : (e₀ :: rest).map Subtype.val = raw := by rw [← hec_eq, hmap]
          simp only [h2, raw, cycleEdges, List.getElem_zip]
        have hleft : (e₀ :: (rest ++ [e₀]))[i]'(by simp [hrest_len]; simp at hi'; omega) =
            (e₀ :: rest)[i]'(by omega) := by
          cases i with
          | zero => rfl
          | succ j =>
            simp only [List.getElem_cons_succ]
            exact List.getElem_append_left (by simp only [List.length_cons] at hi'; omega)
        change ((e₀ :: (rest ++ [e₀]))[i]).1.2 = ((e₀ :: (rest ++ [e₀]))[i + 1]).1.1
        rw [hleft, hget i hi']
        by_cases hlast : i + 1 < (a :: l).length
        · have hright : (e₀ :: (rest ++ [e₀]))[i + 1]'(by simp [hrest_len]; simp at hlast; omega) =
              (e₀ :: rest)[i + 1]'(by omega) := by
            simp only [List.getElem_cons_succ]
            exact List.getElem_append_left (by simp only [List.length_cons] at hlast; omega)
          rw [hright, hget (i + 1) hlast]
          have hli : i < l.length := by simp only [List.length_cons] at hlast; omega
          simp [List.getElem_append_left hli]
        · have hi_eq : i = l.length := by
            simp only [List.length_cons] at hi' hlast
            omega
          have hright : (e₀ :: (rest ++ [e₀]))[i + 1]'hi = e₀ := by
            simp only [List.getElem_cons_succ]
            rw [List.getElem_append_right (by omega)]
            simp [hi_eq, hrest_len]
          have hzero : e₀.1 = ((e₀ :: rest)[0]'(by simp)).1 := rfl
          rw [hright, hzero, hget 0 (by simp)]
          simp [hi_eq]
    exact ⟨ec, ⟨hec_ne, hec_nodup, hch_ec⟩, hec_len, hmap⟩

/-! ### Theorem 1 (`the:simpleCycle`, `main.tex:431-439`) -/

/-- **Theorem 1 (`the:simpleCycle`, `main.tex:431-438`)**: if a vertex set `V₀` meets every simple
directed cycle of `G`, then `V₀` meets every directed circuit of `G`. -/
theorem cover_circuits_of_cover_simpleCycles {G : Digraph V} {V₀ : Set V}
    (hcover : ∀ c, IsSimpleCycle G c → ∃ v ∈ c, v ∈ V₀) :
    ∀ w, IsCircuit G w → ∃ v ∈ w, v ∈ V₀ := by
  intro w ⟨hne, hch⟩
  obtain ⟨c, hcne, hcnd, hcsub, hcch⟩ := Relation.exists_nodup_of_cycle_chain hne hch
  obtain ⟨v, hvc, hvV₀⟩ := hcover c ⟨hcne, hcnd, hcch⟩
  exact ⟨v, hcsub hvc, hvV₀⟩

/-- **Hop-constrained cycle decomposition (Remark, `main.tex:439`, length `≤ k`)**: if a vertex set
`V₀` meets every simple directed cycle of length at most `k`, then `V₀` meets every directed
circuit of length at most `k`. -/
theorem cover_le_k_circuits_of_cover_le_k_simpleCycles {G : Digraph V} {k : ℕ} {V₀ : Set V}
    (hcover : ∀ c, IsSimpleCycle G c → c.length ≤ k → ∃ v ∈ c, v ∈ V₀) :
    ∀ w, IsCircuit G w → w.length ≤ k → ∃ v ∈ w, v ∈ V₀ := by
  classical
  intro w ⟨hne, hch⟩ hlen
  obtain ⟨c, hcne, hcnd, hcsub, hcch⟩ := Relation.exists_nodup_of_cycle_chain hne hch
  have hclen : c.length ≤ w.length := by
    have hcard : c.toFinset.card ≤ w.toFinset.card :=
      Finset.card_le_card fun x hx => List.mem_toFinset.2 (hcsub (List.mem_toFinset.1 hx))
    rw [List.toFinset_card_of_nodup hcnd] at hcard
    exact hcard.trans (List.toFinset_card_le w)
  obtain ⟨v, hvc, hvV₀⟩ := hcover c ⟨hcne, hcnd, hcch⟩ (hclen.trans hlen)
  exact ⟨v, hcsub hvc, hvV₀⟩

/-- **Hop-constrained cycle decomposition for girth-`≥ 3` digraphs**: when `G` has no self-loops
and no 2-cycles, covering all constrained simple cycles (`3 ≤ |c| ≤ k`) suffices to cover every
circuit of length `3 ≤ |w| ≤ k`. -/
theorem cover_constrained_circuits_of_girth_ge_three {G : Digraph V} {k : ℕ} {V₀ : Set V}
    (hirrefl : ∀ v, ¬ G.Adj v v) (hasym : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (hcover : IsHopConstrainedCycleCover G k V₀) :
    ∀ w, IsCircuit G w → 3 ≤ w.length → w.length ≤ k → ∃ v ∈ w, v ∈ V₀ := by
  intro w hw _ hlen
  refine cover_le_k_circuits_of_cover_le_k_simpleCycles (k := k) (fun c hc hclen => ?_) w hw hlen
  have h3 : 3 ≤ c.length := by
    obtain ⟨hne, _, hch⟩ := hc
    match c with
    | [] => exact (hne rfl).elim
    | [a] =>
      rw [Cycle.chain_singleton] at hch
      exact (hirrefl a hch).elim
    | [a, b] =>
      rw [Cycle.chain_coe_cons] at hch
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
        List.isChain_singleton, and_true] at hch
      exact (hasym a b hch.1 hch.2).elim
    | _ :: _ :: _ :: _ => simp
  exact hcover c ⟨hc, h3, hclen⟩

/-- **Counterexample to the Remark (`main.tex:439`) when 2-cycles are present**: on the complete
bidirected 2-vertex digraph with `k = 4`, the empty set is a hop-constrained cycle cover (no
simple cycle has length `≥ 3`), yet `[0, 1, 0, 1]` is a non-simple circuit of length `4 ∈ [3, 4]`
not intersected by `∅`. -/
theorem remark_simpleCycle_counterexample :
    ∃ (G : Digraph (Fin 2)) (w : List (Fin 2)),
      IsHopConstrainedCycleCover G 4 ∅ ∧
        IsCircuit G w ∧ 3 ≤ w.length ∧ w.length ≤ 4 ∧ ∀ v ∈ w, v ∉ (∅ : Set (Fin 2)) := by
  let G : Digraph (Fin 2) := ⟨fun u v => u ≠ v⟩
  refine ⟨G, [0, 1, 0, 1], ?_, ?_, by decide, by decide, fun _ _ h => h⟩
  · intro c ⟨⟨_, hnd, _⟩, h3, _⟩
    have hle : c.length ≤ Fintype.card (Fin 2) := hnd.length_le_card
    simp only [Fintype.card_fin] at hle
    omega
  · refine ⟨by decide, ?_⟩
    rw [Cycle.chain_coe_cons]
    simp [G]

/-! ### Strongly Connected Components (`lemma:pre`, `main.tex:1725-1731`) -/

/-- **Graph Reduction / SCC Property (`lemma:pre`, `main.tex:1725-1731`)**: every two vertices on a
simple directed cycle (indeed on any circuit) are mutually reachable in `G`, hence lie in the same
strongly connected component. -/
theorem same_scc_of_isCircuit {G : Digraph V} {w : List V} (hw : IsCircuit G w)
    {u v : V} (hu : u ∈ w) (hv : v ∈ w) :
    Relation.ReflTransGen G.Adj u v ∧ Relation.ReflTransGen G.Adj v u := by
  have hreach : ∀ {x y : V}, x ∈ w → y ∈ w → Relation.ReflTransGen G.Adj x y := by
    intro x y hx hy
    obtain ⟨hne, hch⟩ := hw
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [Cycle.chain_coe_cons] at hch
    have hchain_reach : ∀ {p : List V} {s t : V},
        p.IsChain G.Adj →
        (∃ i j, ∃ hi : i < p.length, ∃ hj : j < p.length, i ≤ j ∧ p[i] = s ∧ p[j] = t) →
        Relation.ReflTransGen G.Adj s t := by
      intro p s t hp ⟨i, j, hi, hj, hij, hpi, hpj⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      induction d generalizing t with
      | zero =>
        simp only [Nat.add_zero] at hpj
        rw [← hpi, hpj]
      | succ d ih =>
        have hlt : i + d < p.length := by omega
        have hstep : G.Adj p[i + d] p[i + d + 1] :=
          List.isChain_iff_getElem.1 hp (i + d) (by omega)
        have hprev := ih hlt (Nat.le_add_right i d) rfl
        rw [← hpj]
        exact hprev.tail hstep
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
    let q := (a :: l) ++ (a :: l)
    have hq_len : q.length = (a :: l).length + (a :: l).length := List.length_append
    have hq_ch : q.IsChain G.Adj := by
      have h1 : (a :: l ++ [a]).IsChain G.Adj := hch
      have hdl : (a :: (l ++ [a])).dropLast = a :: l := by
        simpa [List.cons_append] using List.dropLast_concat (l₁ := a :: l) (b := a)
      have h2 : ([a] ++ l).IsChain G.Adj := by
        have h := hch.dropLast
        rwa [hdl] at h
      have h3 := List.IsChain.append_overlap h1 h2 (List.cons_ne_nil a [])
      simpa [q, List.append_assoc] using h3
    by_cases hij : i ≤ j
    · exact hchain_reach hq_ch
        ⟨i, j, by omega, by omega, hij,
          List.getElem_append_left hi, List.getElem_append_left hj⟩
    · refine hchain_reach hq_ch
        ⟨i, (a :: l).length + j, by omega, by omega, by omega,
          List.getElem_append_left hi, ?_⟩
      rw [List.getElem_append_right (by omega)]
      simp
  exact ⟨hreach hu hv, hreach hv hu⟩

/-- **Theorem (`lemma:pre`, `main.tex:1725-1731`)**: all vertices in a simple cycle lie in the
same strongly connected component of `G`. -/
theorem same_scc_of_isSimpleCycle {G : Digraph V} {c : List V} (hc : IsSimpleCycle G c)
    {u v : V} (hu : u ∈ c) (hv : v ∈ c) :
    Relation.ReflTransGen G.Adj u v ∧ Relation.ReflTransGen G.Adj v u :=
  same_scc_of_isCircuit hc.isCircuit hu hv

/-! ### Non-vacuity witnesses -/

/-- Non-degenerate witness on a directed 3-cycle (`Fin 3`) demonstrating joint satisfiability of
`IsConstrainedCycle`, `IsHopConstrainedCycleCover`, `IsOptimalCycleCover`, and
`IsMinimalCycleCover`. -/
theorem triangle_defs_nonvacuous :
    ∃ (G : Digraph (Fin 3)) (c : List (Fin 3)) (C : Finset (Fin 3)),
      IsConstrainedCycle G 3 c ∧
      IsOptimalCycleCover G 3 C ∧
      IsMinimalCycleCover G 3 (C : Set (Fin 3)) ∧
      C.card = 1 := by
  let G : Digraph (Fin 3) := ⟨fun u v => (u.val + 1) % 3 = v.val⟩
  have hcyc : IsConstrainedCycle G 3 [0, 1, 2] := by
    refine ⟨⟨by decide, by decide, ?_⟩, by decide, by decide⟩
    rw [Cycle.chain_coe_cons]
    simp [G]
  have hcov : IsHopConstrainedCycleCover G 3 ({0} : Finset (Fin 3)) := by
    intro c ⟨⟨_, hnd, _⟩, h3, _⟩
    have hcard : c.toFinset.card = 3 := by
      have h1 : c.toFinset.card ≤ 3 :=
        (Finset.card_le_univ _).trans (by simp)
      rw [List.toFinset_card_of_nodup hnd] at h1 ⊢
      omega
    have huniv : c.toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard)
    have h0 : (0 : Fin 3) ∈ c := List.mem_toFinset.1 (huniv ▸ Finset.mem_univ 0)
    exact ⟨0, h0, Finset.mem_coe.2 (Finset.mem_singleton_self 0)⟩
  refine ⟨G, [0, 1, 2], {0}, hcyc, ⟨hcov, ?_⟩, ⟨hcov, ?_⟩, rfl⟩
  · intro C' hC'
    obtain ⟨v, _, hvC'⟩ := hC' [0, 1, 2] hcyc
    exact Finset.one_le_card.2 ⟨v, hvC'⟩
  · intro v hv hrem
    have hv0 : v = 0 := by simpa using hv
    subst hv0
    obtain ⟨w, _, hw⟩ := hrem [0, 1, 2] hcyc
    simp at hw

end Papers.arxiv_2209_05909
