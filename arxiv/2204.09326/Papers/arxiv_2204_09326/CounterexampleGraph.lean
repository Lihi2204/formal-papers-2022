module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Jankó, Attila Joó, "On
   generalisations of the Aharoni–Pouzet base exchange theorem", arXiv:2204.09326,
   https://arxiv.org/abs/2204.09326, DOI: https://doi.org/10.1112/blms.12808. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Tree

/-!
# Greene Counterexample Graph, Spanning Trees, and Bipartition

This module constructs the countably infinite simple graph `G` on vertex set `ℕ` with edges
* `f_n = {n, n + 1}` (`fEdge n`),
* `e_n = {2n + 1, 2n + 3}` (`eEdge n`), and
* `h_n = {2n, 2n + 3}` (`hEdge n`),

together with its edge-disjoint spanning trees `greeneT0` (`E(T₀) = {f_n}`) and `greeneT1`
(`E(T₁) = {e_n} ∪ {h_n}`), and the even/odd bipartition `greeneX0 ∪ greeneX1 = E(T₀)` from
Jankó and Joó (`arXiv:2204.09326`).

## Main declarations

* `Papers.arxiv_2204_09326.fEdge`, `Papers.arxiv_2204_09326.eEdge`,
  `Papers.arxiv_2204_09326.hEdge`, `Papers.arxiv_2204_09326.greeneCounterexampleAdj`,
  `Papers.arxiv_2204_09326.greeneSimpleGraph`, `Papers.arxiv_2204_09326.greeneGraph`:
  the countably infinite simple graph `G` on `ℕ` and its edge-label injectivity and link API.
* `Papers.arxiv_2204_09326.greeneT0`, `Papers.arxiv_2204_09326.greeneT1`,
  `Papers.arxiv_2204_09326.isSpanningTree_greeneT0`,
  `Papers.arxiv_2204_09326.isSpanningTree_greeneT1`,
  `Papers.arxiv_2204_09326.disjoint_edgeSet_greeneT0_greeneT1`:
  the edge-disjoint spanning trees `T₀` and `T₁` of `greeneGraph`.
* `Papers.arxiv_2204_09326.greeneX0`, `Papers.arxiv_2204_09326.greeneX1`,
  `Papers.arxiv_2204_09326.disjoint_greeneX0_greeneX1`,
  `Papers.arxiv_2204_09326.greeneX0_union_greeneX1`:
  the even/odd bipartition of `E(T₀)`.

## Source correspondence

Anchored to `Base_exchange.tex`:

* Figure `\label{fig: GreeneFails}` and construction in `\label{thm: Greene fails}`:
  `greeneGraph`, `greeneT0`, `greeneT1`, `greeneX0`, `greeneX1`.

## Formalization Notes

None (see `Counterexample.lean` and `README.md#formalization-notes` for paper-level errata).
-/

@[expose] public section

namespace Papers.arxiv_2204_09326

open Graph Set
open scoped Graph Sym2

section GreeneCounterexampleGraph

/-- The `n`-th path edge `{n, n + 1}` of the Greene counterexample graph. -/
def fEdge (n : ℕ) : Sym2 ℕ := s(n, n + 1)

/-- Definitional unfolding of `fEdge`. -/
theorem fEdge_def (n : ℕ) : fEdge n = s(n, n + 1) := rfl

/-- The `n`-th odd-skip edge `{2 * n + 1, 2 * n + 3}` of the Greene counterexample graph. -/
def eEdge (n : ℕ) : Sym2 ℕ := s(2 * n + 1, 2 * n + 3)

/-- Definitional unfolding of `eEdge`. -/
theorem eEdge_def (n : ℕ) : eEdge n = s(2 * n + 1, 2 * n + 3) := rfl

/-- The `n`-th chord edge `{2 * n, 2 * n + 3}` of the Greene counterexample graph. -/
def hEdge (n : ℕ) : Sym2 ℕ := s(2 * n, 2 * n + 3)

/-- Definitional unfolding of `hEdge`. -/
theorem hEdge_def (n : ℕ) : hEdge n = s(2 * n, 2 * n + 3) := rfl

private theorem sym2_eq_mk_iff_of_lt {a b c d : ℕ} (hab : a < b) (hcd : c < d) :
    s(a, b) = s(c, d) ↔ a = c ∧ b = d := by
  rw [Sym2.eq_iff]
  omega

@[simp, grind =]
theorem fEdge_inj {m n : ℕ} : fEdge m = fEdge n ↔ m = n := by
  rw [fEdge_def, fEdge_def, sym2_eq_mk_iff_of_lt (Nat.lt_succ_self m) (Nat.lt_succ_self n)]
  omega

@[simp, grind =]
theorem eEdge_inj {m n : ℕ} : eEdge m = eEdge n ↔ m = n := by
  rw [eEdge_def, eEdge_def, sym2_eq_mk_iff_of_lt (by omega) (by omega)]
  omega

@[simp, grind =]
theorem hEdge_inj {m n : ℕ} : hEdge m = hEdge n ↔ m = n := by
  rw [hEdge_def, hEdge_def, sym2_eq_mk_iff_of_lt (by omega) (by omega)]
  omega

/-- `fEdge` is injective. -/
theorem fEdge_injective : Function.Injective fEdge := fun _ _ h ↦ fEdge_inj.mp h

/-- `eEdge` is injective. -/
theorem eEdge_injective : Function.Injective eEdge := fun _ _ h ↦ eEdge_inj.mp h

/-- `hEdge` is injective. -/
theorem hEdge_injective : Function.Injective hEdge := fun _ _ h ↦ hEdge_inj.mp h

@[simp]
theorem fEdge_ne_eEdge (m n : ℕ) : fEdge m ≠ eEdge n := by
  rw [fEdge_def, eEdge_def, ne_eq, sym2_eq_mk_iff_of_lt (Nat.lt_succ_self m) (by omega)]
  omega

@[simp]
theorem eEdge_ne_fEdge (m n : ℕ) : eEdge m ≠ fEdge n := (fEdge_ne_eEdge n m).symm

@[simp]
theorem fEdge_ne_hEdge (m n : ℕ) : fEdge m ≠ hEdge n := by
  rw [fEdge_def, hEdge_def, ne_eq, sym2_eq_mk_iff_of_lt (Nat.lt_succ_self m) (by omega)]
  omega

@[simp]
theorem hEdge_ne_fEdge (m n : ℕ) : hEdge m ≠ fEdge n := (fEdge_ne_hEdge n m).symm

@[simp]
theorem eEdge_ne_hEdge (m n : ℕ) : eEdge m ≠ hEdge n := by
  rw [eEdge_def, hEdge_def, ne_eq, sym2_eq_mk_iff_of_lt (by omega) (by omega)]
  omega

@[simp]
theorem hEdge_ne_eEdge (m n : ℕ) : hEdge m ≠ eEdge n := (eEdge_ne_hEdge n m).symm

/-- Adjacency relation on `ℕ` for the Jankó–Joó counterexample graph to Greene's base-exchange
theorem. -/
def greeneCounterexampleAdj (u v : ℕ) : Prop :=
  (∃ n, s(u, v) = fEdge n) ∨ (∃ n, s(u, v) = eEdge n) ∨ (∃ n, s(u, v) = hEdge n)

/-- Definitional unfolding of `greeneCounterexampleAdj`. -/
theorem greeneCounterexampleAdj_def (u v : ℕ) :
    greeneCounterexampleAdj u v ↔
      (∃ n, s(u, v) = fEdge n) ∨ (∃ n, s(u, v) = eEdge n) ∨ (∃ n, s(u, v) = hEdge n) :=
  Iff.rfl

/-- Symmetry of `greeneCounterexampleAdj`. -/
theorem greeneCounterexampleAdj_symm : Std.Symm greeneCounterexampleAdj where
  symm u v h := by
    rw [greeneCounterexampleAdj_def] at h ⊢
    simpa only [Sym2.eq_swap] using h

/-- Irreflexivity of `greeneCounterexampleAdj`. -/
theorem greeneCounterexampleAdj_irrefl : Std.Irrefl greeneCounterexampleAdj where
  irrefl u h := by
    rw [greeneCounterexampleAdj_def] at h
    rcases h with ⟨n, hn⟩ | ⟨n, hn⟩ | ⟨n, hn⟩
    · rw [fEdge_def, Sym2.eq_iff] at hn; omega
    · rw [eEdge_def, Sym2.eq_iff] at hn; omega
    · rw [hEdge_def, Sym2.eq_iff] at hn; omega

/-- Underlying `SimpleGraph ℕ` of the Greene counterexample graph. -/
def greeneSimpleGraph : SimpleGraph ℕ where
  Adj := greeneCounterexampleAdj
  symm := greeneCounterexampleAdj_symm
  loopless := greeneCounterexampleAdj_irrefl

/-- Definitional unfolding of `greeneSimpleGraph`. -/
theorem greeneSimpleGraph_def :
    greeneSimpleGraph =
      ⟨greeneCounterexampleAdj, greeneCounterexampleAdj_symm, greeneCounterexampleAdj_irrefl⟩ :=
  rfl

@[simp, grind =]
theorem greeneSimpleGraph_adj (u v : ℕ) :
    greeneSimpleGraph.Adj u v ↔ greeneCounterexampleAdj u v := Iff.rfl

/-- The countably infinite multigraph `G` on `ℕ` (constructed via `Graph.ofSimpleGraph`) used in
Jankó–Joó's counterexample to Greene's base-exchange theorem for infinite matroids. -/
def greeneGraph : Graph ℕ (Sym2 ℕ) := Graph.ofSimpleGraph greeneSimpleGraph

/-- Definitional unfolding of `greeneGraph`. -/
theorem greeneGraph_def : greeneGraph = Graph.ofSimpleGraph greeneSimpleGraph := rfl

@[simp, grind =]
theorem vertexSet_greeneGraph : V(greeneGraph) = Set.univ := by
  rw [greeneGraph_def, vertexSet_ofSimpleGraph]

@[simp, grind =]
theorem greeneGraph_isLink_iff (e : Sym2 ℕ) (u v : ℕ) :
    greeneGraph.IsLink e u v ↔ e = s(u, v) ∧ greeneCounterexampleAdj u v := by
  rw [greeneGraph_def, ofSimpleGraph_isLink]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, greeneSimpleGraph.mem_edgeSet.mp h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, greeneSimpleGraph.mem_edgeSet.mpr h⟩

@[simp, grind =]
theorem mem_edgeSet_greeneGraph_iff (e : Sym2 ℕ) :
    e ∈ E(greeneGraph) ↔
      (∃ n, e = fEdge n) ∨ (∃ n, e = eEdge n) ∨ (∃ n, e = hEdge n) := by
  induction e using Sym2.ind with | _ u v =>
  rw [greeneGraph_def, edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet, greeneSimpleGraph_adj,
    greeneCounterexampleAdj_def]

/-- `fEdge n` links `n` and `n + 1` in `greeneGraph`. -/
theorem greeneGraph_isLink_fEdge (n : ℕ) : greeneGraph.IsLink (fEdge n) n (n + 1) := by
  rw [greeneGraph_isLink_iff, greeneCounterexampleAdj_def, fEdge_def]
  exact ⟨rfl, Or.inl ⟨n, rfl⟩⟩

/-- `eEdge n` links `2 * n + 1` and `2 * n + 3` in `greeneGraph`. -/
theorem greeneGraph_isLink_eEdge (n : ℕ) :
    greeneGraph.IsLink (eEdge n) (2 * n + 1) (2 * n + 3) := by
  rw [greeneGraph_isLink_iff, greeneCounterexampleAdj_def, eEdge_def]
  exact ⟨rfl, Or.inr (Or.inl ⟨n, rfl⟩)⟩

/-- `hEdge n` links `2 * n` and `2 * n + 3` in `greeneGraph`. -/
theorem greeneGraph_isLink_hEdge (n : ℕ) :
    greeneGraph.IsLink (hEdge n) (2 * n) (2 * n + 3) := by
  rw [greeneGraph_isLink_iff, greeneCounterexampleAdj_def, hEdge_def]
  exact ⟨rfl, Or.inr (Or.inr ⟨n, rfl⟩)⟩

/-- `greeneGraph` has countably many vertices. -/
theorem greeneGraph_countable : V(greeneGraph).Countable := by
  rw [vertexSet_greeneGraph]
  exact Set.countable_univ

/-- `greeneGraph` has infinitely many vertices. -/
theorem greeneGraph_infinite : V(greeneGraph).Infinite := by
  rw [vertexSet_greeneGraph]
  exact Set.infinite_univ

/-- `greeneGraph` is a simple multigraph. -/
theorem greeneGraph_simple : greeneGraph.Simple := by
  rw [greeneGraph_def]
  infer_instance

/-- `greeneGraph` has countably many edges. -/
theorem greeneGraph_edgeSet_countable : E(greeneGraph).Countable := Set.to_countable _

/-- `greeneGraph` has infinitely many edges. -/
theorem greeneGraph_edgeSet_infinite : E(greeneGraph).Infinite :=
  (Set.infinite_range_of_injective fEdge_injective).mono fun _ he ↦ by
    obtain ⟨n, rfl⟩ := he
    exact (mem_edgeSet_greeneGraph_iff _).mpr (Or.inl ⟨n, rfl⟩)

end GreeneCounterexampleGraph

section SpanningTreesAndBipartition

/-- Edge set of the spanning tree `T₀` of `greeneGraph`, consisting of all `fEdge n`. -/
def greeneT0Edges : Set (Sym2 ℕ) := Set.range fEdge

/-- Definitional unfolding of `greeneT0Edges`. -/
theorem greeneT0Edges_def : greeneT0Edges = Set.range fEdge := rfl

@[simp]
theorem mem_greeneT0Edges_iff (e : Sym2 ℕ) : e ∈ greeneT0Edges ↔ ∃ n, e = fEdge n := by
  rw [greeneT0Edges_def, Set.mem_range]
  exact ⟨fun ⟨n, h⟩ ↦ ⟨n, h.symm⟩, fun ⟨n, h⟩ ↦ ⟨n, h.symm⟩⟩

/-- Edge set of the spanning tree `T₁` of `greeneGraph`, consisting of all `eEdge n` and `hEdge n`.
-/
def greeneT1Edges : Set (Sym2 ℕ) := Set.range eEdge ∪ Set.range hEdge

/-- Definitional unfolding of `greeneT1Edges`. -/
theorem greeneT1Edges_def : greeneT1Edges = Set.range eEdge ∪ Set.range hEdge := rfl

@[simp]
theorem mem_greeneT1Edges_iff (e : Sym2 ℕ) :
    e ∈ greeneT1Edges ↔ (∃ n, e = eEdge n) ∨ (∃ n, e = hEdge n) := by
  rw [greeneT1Edges_def, Set.mem_union, Set.mem_range, Set.mem_range]
  simp only [eq_comm]

/-- `greeneT1Edges` is the exact complement of `greeneT0Edges` in `E(greeneGraph)`. -/
theorem greeneT1Edges_eq_sdiff : greeneT1Edges = E(greeneGraph) \ greeneT0Edges := by
  ext e
  simp only [mem_greeneT1Edges_iff, Set.mem_sdiff, mem_edgeSet_greeneGraph_iff,
    mem_greeneT0Edges_iff]
  constructor
  · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · refine ⟨Or.inr (Or.inl ⟨n, rfl⟩), ?_⟩
      rintro ⟨m, hm⟩
      exact fEdge_ne_eEdge m n hm.symm
    · refine ⟨Or.inr (Or.inr ⟨n, rfl⟩), ?_⟩
      rintro ⟨m, hm⟩
      exact fEdge_ne_hEdge m n hm.symm
  · rintro ⟨⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩, hnot⟩
    · exact (hnot ⟨n, rfl⟩).elim
    · exact Or.inl ⟨n, rfl⟩
    · exact Or.inr ⟨n, rfl⟩

/-- `greeneT0Edges` and `greeneT1Edges` are disjoint. -/
theorem disjoint_greeneT0Edges_greeneT1Edges : Disjoint greeneT0Edges greeneT1Edges := by
  rw [greeneT1Edges_eq_sdiff]
  exact disjoint_sdiff_self_right

/-- The spanning path tree `T₀` of `greeneGraph`. -/
def greeneT0 : Graph ℕ (Sym2 ℕ) := greeneGraph.restrict greeneT0Edges

/-- Definitional unfolding of `greeneT0`. -/
theorem greeneT0_def : greeneT0 = greeneGraph.restrict greeneT0Edges := rfl

/-- The complementary spanning tree `T₁` of `greeneGraph`. -/
def greeneT1 : Graph ℕ (Sym2 ℕ) := greeneGraph.restrict greeneT1Edges

/-- Definitional unfolding of `greeneT1`. -/
theorem greeneT1_def : greeneT1 = greeneGraph.restrict greeneT1Edges := rfl

@[simp]
theorem vertexSet_greeneT0 : V(greeneT0) = Set.univ := by
  rw [greeneT0_def, vertexSet_restrict, vertexSet_greeneGraph]

@[simp]
theorem vertexSet_greeneT1 : V(greeneT1) = Set.univ := by
  rw [greeneT1_def, vertexSet_restrict, vertexSet_greeneGraph]

@[simp]
theorem edgeSet_greeneT0 : E(greeneT0) = greeneT0Edges := by
  rw [greeneT0_def, edgeSet_restrict, Set.inter_eq_right]
  intro e he
  rw [mem_greeneT0Edges_iff] at he
  obtain ⟨n, rfl⟩ := he
  exact (greeneGraph_isLink_fEdge n).edge_mem

@[simp]
theorem edgeSet_greeneT1 : E(greeneT1) = greeneT1Edges := by
  rw [greeneT1_def, edgeSet_restrict, Set.inter_eq_right]
  intro e he
  rw [mem_greeneT1Edges_iff] at he
  rcases he with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact (greeneGraph_isLink_eEdge n).edge_mem
  · exact (greeneGraph_isLink_hEdge n).edge_mem

/-- `greeneT0` and `greeneT1` are edge-disjoint. -/
theorem disjoint_edgeSet_greeneT0_greeneT1 : Disjoint E(greeneT0) E(greeneT1) := by
  rw [edgeSet_greeneT0, edgeSet_greeneT1]
  exact disjoint_greeneT0Edges_greeneT1Edges

private theorem exists_first_of_length_pos {α β : Type*} {G : Graph α β} {x y : α}
    (p : G.Walk x y) (hp : 0 < p.length) :
    ∃ (z : α) (e : β) (h : G.IsLink e x z) (q : G.Walk z y),
      p = Walk.cons e h q := by
  cases p with
  | nil => simp at hp
  | cons e h q => exact ⟨_, e, h, q, rfl⟩

private theorem exists_two_edges_of_isCycle {α β : Type*} {G : Graph α β} [G.Loopless] {u : α}
    {p : G.Walk u u} (hp : p.IsCycle) {w : α} (hw : w ∈ p.support) :
    ∃ e₁ e₂ v₁ v₂, e₁ ≠ e₂ ∧ v₁ ∈ p.support ∧ v₂ ∈ p.support ∧
      G.IsLink e₁ w v₁ ∧ G.IsLink e₂ w v₂ := by
  classical
  by_cases hwu : w = u
  · subst hwu
    cases p with
    | nil => exact (hp.ne_nil rfl).elim
    | @cons _ v₁ _ e₁ h₁ q =>
      have hv₁w : v₁ ≠ w := h₁.ne.symm
      have hqlen : 0 < q.reverse.length := by
        rw [Walk.length_reverse]
        exact Nat.pos_of_ne_zero fun h0 ↦ hv₁w (Walk.eq_of_length_eq_zero h0)
      obtain ⟨v₂, e₂, h₂, r, hqrev⟩ := exists_first_of_length_pos q.reverse hqlen
      have he₂_mem : e₂ ∈ q.edges := by
        have hed := congrArg Walk.edges hqrev
        rw [Walk.edges_reverse] at hed
        have he₂_rev : e₂ ∈ q.edges.reverse := by rw [hed]; simp
        exact List.mem_reverse.mp he₂_rev
      have hnodup : (e₁ :: q.edges).Nodup := by
        simpa [Walk.isTrail_def] using hp.isTrail
      have he₁₂ : e₁ ≠ e₂ := fun heq ↦ (List.nodup_cons.mp hnodup).1 (heq ▸ he₂_mem)
      have hv₂_mem : v₂ ∈ q.support := by
        have hsup := congrArg Walk.support hqrev
        rw [Walk.support_reverse] at hsup
        have hv₂_rev : v₂ ∈ q.support.reverse := by
          rw [hsup, Walk.support_cons]
          exact List.mem_cons_of_mem w r.start_mem_support
        exact List.mem_reverse.mp hv₂_rev
      exact ⟨e₁, e₂, v₁, v₂, he₁₂, by simp, by simp [hv₂_mem], h₁, h₂⟩
  · obtain ⟨q, r, rfl⟩ := Walk.mem_support_iff_exists_append.mp hw
    have hqlen : 0 < q.reverse.length := by
      rw [Walk.length_reverse]
      exact Nat.pos_of_ne_zero fun h0 ↦ hwu (Walk.eq_of_length_eq_zero h0).symm
    have hrlen : 0 < r.length :=
      Nat.pos_of_ne_zero fun h0 ↦ hwu (Walk.eq_of_length_eq_zero h0)
    obtain ⟨v₁, e₁, h₁, q', hqrev⟩ := exists_first_of_length_pos q.reverse hqlen
    obtain ⟨v₂, e₂, h₂, r', hr⟩ := exists_first_of_length_pos r hrlen
    have he₁_mem : e₁ ∈ q.edges := by
      have hed := congrArg Walk.edges hqrev
      rw [Walk.edges_reverse] at hed
      have he₁_rev : e₁ ∈ q.edges.reverse := by rw [hed]; simp
      exact List.mem_reverse.mp he₁_rev
    have he₂_mem : e₂ ∈ r.edges := by rw [hr]; simp
    have hnodup : (q.edges ++ r.edges).Nodup := by
      simpa [Walk.isTrail_def] using hp.isTrail
    have he₁₂ : e₁ ≠ e₂ := fun heq ↦
      List.disjoint_of_nodup_append hnodup he₁_mem (heq ▸ he₂_mem)
    have hv₁_mem : v₁ ∈ q.support := by
      have hsup := congrArg Walk.support hqrev
      rw [Walk.support_reverse] at hsup
      have hv₁_rev : v₁ ∈ q.support.reverse := by
        rw [hsup, Walk.support_cons]
        exact List.mem_cons_of_mem w q'.start_mem_support
      exact List.mem_reverse.mp hv₁_rev
    have hv₂_tail : v₂ ∈ r.support.tail := by
      rw [hr, Walk.support_cons, List.tail_cons]
      exact r'.start_mem_support
    exact ⟨e₁, e₂, v₁, v₂, he₁₂,
      by rw [Walk.support_append]; exact List.mem_append_left _ hv₁_mem,
      by rw [Walk.support_append]; exact List.mem_append_right _ hv₂_tail,
      h₁, h₂⟩

/-- `greeneT0` is acyclic. -/
theorem isForest_greeneT0 : greeneT0.IsForest := by
  rw [isForest_def]
  intro u p hp
  have hloopless : greeneT0.Loopless :=
    greeneGraph_simple.toLoopless.anti (by rw [greeneT0_def]; exact restrict_le)
  let S : Finset ℕ := p.support.toFinset
  have hSne : S.Nonempty := ⟨u, List.mem_toFinset.mpr p.start_mem_support⟩
  let m := S.max' hSne
  have hm_mem : m ∈ p.support := List.mem_toFinset.mp (S.max'_mem hSne)
  have hm_max : ∀ v ∈ p.support, v ≤ m := fun v hv ↦ S.le_max' v (List.mem_toFinset.mpr hv)
  obtain ⟨e₁, e₂, v₁, v₂, he₁₂, hv₁, hv₂, h₁, h₂⟩ := exists_two_edges_of_isCycle hp hm_mem
  have huniq : ∀ {e v}, greeneT0.IsLink e m v → v ≤ m → e = fEdge (m - 1) := by
    intro e v he hv
    rw [greeneT0_def, restrict_isLink, mem_greeneT0Edges_iff, greeneGraph_isLink_iff] at he
    obtain ⟨⟨k, rfl⟩, hs, _⟩ := he
    rw [fEdge_def, Sym2.eq_iff] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · congr 1; omega
  exact he₁₂ ((huniq h₁ (hm_max v₁ hv₁)).trans (huniq h₂ (hm_max v₂ hv₂)).symm)

/-- `greeneT0` is connected. -/
theorem connected_greeneT0 : greeneT0.Connected := by
  rw [connected_iff_forall_reachable]
  refine ⟨⟨0, by simp⟩, fun x y _ _ ↦ ?_⟩
  have hreach : ∀ n : ℕ, greeneT0.Reachable 0 n := by
    intro n
    induction n with
    | zero => exact Reachable.refl (by simp)
    | succ k ih =>
      refine ih.trans (IsLink.reachable (e := fEdge k) ?_)
      rw [greeneT0_def, restrict_isLink, mem_greeneT0Edges_iff]
      exact ⟨⟨k, rfl⟩, greeneGraph_isLink_fEdge k⟩
  exact (hreach x).symm.trans (hreach y)

/-- `greeneT0` is a spanning tree of `greeneGraph`. -/
theorem isSpanningTree_greeneT0 : greeneT0.IsSpanningTree greeneGraph := by
  rw [isSpanningTree_def, isTree_def]
  exact ⟨greeneGraph.restrict_isSpanningSubgraph greeneT0Edges,
    connected_greeneT0, isForest_greeneT0⟩

/-- `greeneT1` is acyclic. -/
theorem isForest_greeneT1 : greeneT1.IsForest := by
  rw [isForest_def]
  intro u p hp
  have hloopless : greeneT1.Loopless :=
    greeneGraph_simple.toLoopless.anti (by rw [greeneT1_def]; exact restrict_le)
  have hodd : ∀ w ∈ p.support, w % 2 = 1 := by
    intro w hw
    by_contra heven
    have hw2 : w % 2 = 0 := by omega
    obtain ⟨e₁, e₂, v₁, v₂, he₁₂, -, -, h₁, h₂⟩ := exists_two_edges_of_isCycle hp hw
    have huniq_even : ∀ {e v}, greeneT1.IsLink e w v → e = hEdge (w / 2) := by
      intro e v he
      rw [greeneT1_def, restrict_isLink, mem_greeneT1Edges_iff, greeneGraph_isLink_iff] at he
      obtain ⟨⟨k, rfl⟩ | ⟨k, rfl⟩, hs, _⟩ := he
      · rw [eEdge_def, Sym2.eq_iff] at hs; omega
      · rw [hEdge_def, Sym2.eq_iff] at hs
        rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · congr 1; omega
        · omega
    exact he₁₂ ((huniq_even h₁).trans (huniq_even h₂).symm)
  let S : Finset ℕ := p.support.toFinset
  have hSne : S.Nonempty := ⟨u, List.mem_toFinset.mpr p.start_mem_support⟩
  let m := S.max' hSne
  have hm_mem : m ∈ p.support := List.mem_toFinset.mp (S.max'_mem hSne)
  have hm_max : ∀ v ∈ p.support, v ≤ m := fun v hv ↦ S.le_max' v (List.mem_toFinset.mpr hv)
  have hm_odd : m % 2 = 1 := hodd m hm_mem
  obtain ⟨e₁, e₂, v₁, v₂, he₁₂, hv₁, hv₂, h₁, h₂⟩ := exists_two_edges_of_isCycle hp hm_mem
  have huniq_odd : ∀ {e v}, greeneT1.IsLink e m v → v ∈ p.support →
      ∃ j, e = eEdge j ∧ 2 * j + 3 = m := by
    intro e v he hv
    have hv_le : v ≤ m := hm_max v hv
    have hv_odd : v % 2 = 1 := hodd v hv
    rw [greeneT1_def, restrict_isLink, mem_greeneT1Edges_iff, greeneGraph_isLink_iff] at he
    obtain ⟨⟨k, rfl⟩ | ⟨k, rfl⟩, hs, _⟩ := he
    · rw [eEdge_def, Sym2.eq_iff] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · exact ⟨k, rfl, h2⟩
    · rw [hEdge_def, Sym2.eq_iff] at hs; omega
  obtain ⟨j₁, hj₁, hm₁⟩ := huniq_odd h₁ hv₁
  obtain ⟨j₂, hj₂, hm₂⟩ := huniq_odd h₂ hv₂
  have hj : j₁ = j₂ := by omega
  exact he₁₂ (hj₁.trans (hj ▸ hj₂.symm))

/-- `greeneT1` is connected. -/
theorem connected_greeneT1 : greeneT1.Connected := by
  rw [connected_iff_forall_reachable]
  refine ⟨⟨1, by simp⟩, fun x y _ _ ↦ ?_⟩
  have hodd : ∀ k : ℕ, greeneT1.Reachable 1 (2 * k + 1) := by
    intro k
    induction k with
    | zero => exact Reachable.refl (by simp)
    | succ j ih =>
      refine ih.trans (IsLink.reachable (e := eEdge j) ?_)
      rw [greeneT1_def, restrict_isLink, mem_greeneT1Edges_iff]
      exact ⟨Or.inl ⟨j, rfl⟩, greeneGraph_isLink_eEdge j⟩
  have hreach : ∀ n : ℕ, greeneT1.Reachable 1 n := by
    intro n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hstep : greeneT1.IsLink (hEdge k) (2 * k) (2 * k + 3) := by
        rw [greeneT1_def, restrict_isLink, mem_greeneT1Edges_iff]
        exact ⟨Or.inr ⟨k, rfl⟩, greeneGraph_isLink_hEdge k⟩
      exact (hodd (k + 1)).trans (by simpa [Nat.mul_add, Nat.add_assoc] using hstep.reachable.symm)
    · exact hodd k
  exact (hreach x).symm.trans (hreach y)

/-- `greeneT1` is a spanning tree of `greeneGraph`. -/
theorem isSpanningTree_greeneT1 : greeneT1.IsSpanningTree greeneGraph := by
  rw [isSpanningTree_def, isTree_def]
  exact ⟨greeneGraph.restrict_isSpanningSubgraph greeneT1Edges,
    connected_greeneT1, isForest_greeneT1⟩

/-- `greeneGraph` is connected. -/
theorem connected_greeneGraph : greeneGraph.Connected := isSpanningTree_greeneT0.connected

/-- The even-indexed edges `fEdge (2 * n)` of `greeneT0`. -/
def greeneX0 : Set (Sym2 ℕ) := {e | ∃ n, e = fEdge (2 * n)}

/-- Definitional unfolding of `greeneX0`. -/
theorem greeneX0_def : greeneX0 = {e | ∃ n, e = fEdge (2 * n)} := rfl

@[simp]
theorem mem_greeneX0_iff (e : Sym2 ℕ) : e ∈ greeneX0 ↔ ∃ n, e = fEdge (2 * n) := Iff.rfl

/-- The odd-indexed edges `fEdge (2 * n + 1)` of `greeneT0`. -/
def greeneX1 : Set (Sym2 ℕ) := {e | ∃ n, e = fEdge (2 * n + 1)}

/-- Definitional unfolding of `greeneX1`. -/
theorem greeneX1_def : greeneX1 = {e | ∃ n, e = fEdge (2 * n + 1)} := rfl

@[simp]
theorem mem_greeneX1_iff (e : Sym2 ℕ) : e ∈ greeneX1 ↔ ∃ n, e = fEdge (2 * n + 1) := Iff.rfl

/-- `greeneX0` and `greeneX1` are disjoint. -/
theorem disjoint_greeneX0_greeneX1 : Disjoint greeneX0 greeneX1 := by
  rw [Set.disjoint_left]
  rintro e ⟨m, rfl⟩ ⟨n, hm⟩
  rw [fEdge_inj] at hm
  omega

/-- `greeneX0` and `greeneX1` partition `E(greeneT0)`. -/
theorem greeneX0_union_greeneX1 : greeneX0 ∪ greeneX1 = E(greeneT0) := by
  ext e
  simp only [Set.mem_union, mem_greeneX0_iff, mem_greeneX1_iff, edgeSet_greeneT0,
    mem_greeneT0Edges_iff]
  constructor
  · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact ⟨2 * n, rfl⟩
    · exact ⟨2 * n + 1, rfl⟩
  · rintro ⟨n, rfl⟩
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr ⟨k, rfl⟩

end SpanningTreesAndBipartition

end Papers.arxiv_2204_09326
