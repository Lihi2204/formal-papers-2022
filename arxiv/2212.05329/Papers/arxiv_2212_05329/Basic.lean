module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nayana Shibu Deepthi, "Super edge-magic
   total strength of some unicyclic graphs", arXiv:2212.05329, https://arxiv.org/abs/2212.05329v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EdgeMagic
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Algebra.Order.Rearrangement

/-!
# Section 1 Setup, Canonical Unicyclic Family, Lower Bound, and Main Conjecture

This module formalizes Section 1 of Nayana Shibu Deepthi, *Super edge-magic
total strength of some unicyclic graphs*, `arXiv:2212.05329`
(`main.tex`, lines 62–162): the introductory recalls, the canonical
unicyclic pendant family `G(n; k_1, ..., k_n)`, the lower bound of Theorem 4,
and Conjecture. All results are proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2212_05329`:

* **Section 1 recalls**:
  `Papers.arxiv_2212_05329.lemma_sem_iff`,
  `Papers.arxiv_2212_05329.lemma_sem_extend`,
  `Papers.arxiv_2212_05329.lemma_cyc_odd_edges`,
  `Papers.arxiv_2212_05329.lemma_cyc_magicConstant`,
  `Papers.arxiv_2212_05329.lemma_cyc_strength`,
  `Papers.arxiv_2212_05329.cycleGraph_magicConstant_of_isSuperEdgeMagicTotalWith`,
  `Papers.arxiv_2212_05329.isLeast_edgeVertexSum_cycleGraph_of_isSuperEdgeMagicTotalWith`,
  `Papers.arxiv_2212_05329.cycleGraph_superEdgeMagicTotalStrength_of_odd`,
  `Papers.arxiv_2212_05329.theorem_new_with`,
  `Papers.arxiv_2212_05329.theorem_new`,
  `Papers.arxiv_2212_05329.eq_degree_sum_identity`,
  `Papers.arxiv_2212_05329.superEdgeMagicTotalStrength_bounds`.
* **Canonical unicyclic family `G(n; k_1, ..., k_n)`**:
  `Papers.arxiv_2212_05329.unicyclicPendantGraph`,
  `Papers.arxiv_2212_05329.unicyclicPendantGraph_def`,
  `Papers.arxiv_2212_05329.isUnicyclic_cycleGraph`,
  `Papers.arxiv_2212_05329.isUnicyclic_unicyclicPendantGraph`,
  `Papers.arxiv_2212_05329.card_vertex_unicyclicPendantGraph`,
  `Papers.arxiv_2212_05329.natCard_vertex_unicyclicPendantGraph`,
  `Papers.arxiv_2212_05329.card_edgeFinset_unicyclicPendantGraph`,
  `Papers.arxiv_2212_05329.edgeSet_ncard_unicyclicPendantGraph`,
  `Papers.arxiv_2212_05329.edgeSet_nonempty_unicyclicPendantGraph`,
  `Papers.arxiv_2212_05329.degree_unicyclicPendantGraph_inl`,
  `Papers.arxiv_2212_05329.degree_unicyclicPendantGraph_inr`,
  `Papers.arxiv_2212_05329.unicyclicEdgeEquiv`,
  `Papers.arxiv_2212_05329.unicyclicEdgeEquiv_inl`,
  `Papers.arxiv_2212_05329.unicyclicEdgeEquiv_inr`,
  `Papers.arxiv_2212_05329.edgeVertexSum_unicyclicEdgeEquiv_inl`,
  `Papers.arxiv_2212_05329.edgeVertexSum_unicyclicEdgeEquiv_inr`,
  `Papers.arxiv_2212_05329.q_mul_magicConstant_eq_of_unicyclicPendantGraph`.
* **Swaminathan–Jeyanthi lower bound (`\label{thm:uni}`, lower half)**:
  `Papers.arxiv_2212_05329.exists_perm_antitone_comp`,
  `Papers.arxiv_2212_05329.le_magicConstant_of_isSuperEdgeMagicTotalWith_unicyclicPendantGraph`,
  `Papers.arxiv_2212_05329.le_superEdgeMagicTotalStrength_unicyclicPendantGraph`.
* **Main conjecture**:
  `Papers.arxiv_2212_05329.UnicyclicSuperEdgeMagicConjecture`,
  `Papers.arxiv_2212_05329.unicyclicSuperEdgeMagicConjecture_def`.

## Source correspondence

Corresponds to `main.tex`:

* Section 1, Lemma `\label{lem:SEM}` (lines 84–88, repaired sharp bijection criterion):
  `lemma_sem_iff`, `lemma_sem_extend`.
* Section 1, Lemma `\label{lem:cyc}` (lines 93–95): `lemma_cyc_odd_edges`,
  `lemma_cyc_magicConstant`, `lemma_cyc_strength`.
* Section 1, odd-cycle consequences (lines 97–103 and line 115):
  `cycleGraph_magicConstant_of_isSuperEdgeMagicTotalWith`,
  `isLeast_edgeVertexSum_cycleGraph_of_isSuperEdgeMagicTotalWith`,
  `cycleGraph_superEdgeMagicTotalStrength_of_odd`.
* Section 1, Theorem `\label{thm:new}` (lines 108–110): `theorem_new_with`, `theorem_new`.
* Section 1, Equation `\eqref{eq:1}` (lines 119–121) and line 123 bounds:
  `eq_degree_sum_identity`, `superEdgeMagicTotalStrength_bounds`.
* Section 1, canonical unicyclic family (lines 117–128): `unicyclicPendantGraph`,
  `isUnicyclic_unicyclicPendantGraph`, `unicyclicEdgeEquiv`,
  `q_mul_magicConstant_eq_of_unicyclicPendantGraph`.
* Section 1, Theorem `\label{thm:uni}` lower bound (lines 130–140):
  `exists_perm_antitone_comp`,
  `le_magicConstant_of_isSuperEdgeMagicTotalWith_unicyclicPendantGraph`,
  `le_superEdgeMagicTotalStrength_unicyclicPendantGraph`.
* Section 1, Conjecture `\label{cnj:main}` (lines 150–153):
  `UnicyclicSuperEdgeMagicConjecture`, `unicyclicSuperEdgeMagicConjecture_def`.
-/

public section

namespace Papers.arxiv_2212_05329

open SimpleGraph

/-! ### 1. Section 1 Recalls -/

section IntroductionRecalls

/-- Consecutive edge-sum characterization of super edge-magic total graphs (sharp bijection
form): `G` is super edge-magic total iff there exist a vertex bijection onto
`{1, ..., Nat.card V}` and `s : ℕ` such that edge vertex sums biject `G.edgeSet` onto
`Set.Ico s (s + G.edgeSet.ncard)`. -/
theorem lemma_sem_iff {V : Type*} (G : SimpleGraph V) [Finite V] [Finite G.edgeSet] :
    G.IsSuperEdgeMagicTotal ↔
      ∃ (fV : V → ℕ) (s : ℕ),
        Set.BijOn fV Set.univ (Set.Icc 1 (Nat.card V)) ∧
        Set.BijOn (fun e : G.edgeSet ↦ edgeVertexSum fV e.1) Set.univ
          (Set.Ico s (s + G.edgeSet.ncard)) :=
  SimpleGraph.isSuperEdgeMagicTotal_iff_exists_bijOn_consecutive

/-- Extension of a consecutive vertex labeling `fV` to a super edge-magic total labeling of `G`
with magic constant `Nat.card V + G.edgeSet.ncard + s`. -/
theorem lemma_sem_extend {V : Type*} {G : SimpleGraph V} [Finite V] [Finite G.edgeSet]
    {fV : V → ℕ} {s : ℕ} (hfV : Set.BijOn fV Set.univ (Set.Icc 1 (Nat.card V)))
    (hs : Set.BijOn (fun e : G.edgeSet ↦ edgeVertexSum fV e.1) Set.univ
      (Set.Ico s (s + G.edgeSet.ncard))) :
    G.IsSuperEdgeMagicTotalWith (G.superEdgeMagicExtend fV s)
      (Nat.card V + G.edgeSet.ncard + s) :=
  SimpleGraph.isSuperEdgeMagicTotalWith_superEdgeMagicExtend hfV hs

/-- Every nonempty `r`-regular (`0 < r`) super edge-magic total graph has an odd number of
edges. -/
theorem lemma_cyc_odd_edges {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] [Nonempty V] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hr : 0 < r) (h : G.IsSuperEdgeMagicTotal) :
    Odd G.edgeSet.ncard :=
  hreg.odd_ncard_edgeSet_of_isSuperEdgeMagicTotal hr h

/-- Every super edge-magic total labeling of a nonempty `r`-regular (`0 < r`) graph satisfies
`2 * c = 4 * Nat.card V + G.edgeSet.ncard + 3`. -/
theorem lemma_cyc_magicConstant {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] [Nonempty V] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hr : 0 < r)
    {f : V ⊕ G.edgeSet → ℕ} {c : ℕ} (hf : G.IsSuperEdgeMagicTotalWith f c) :
    2 * c = 4 * Nat.card V + G.edgeSet.ncard + 3 :=
  hreg.two_mul_eq_of_isSuperEdgeMagicTotalWith hr hf

/-- Exact super edge-magic total strength of a nonempty `r`-regular (`0 < r`) super edge-magic
total graph. -/
theorem lemma_cyc_strength {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] [Nonempty V] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hr : 0 < r) (h : G.IsSuperEdgeMagicTotal) :
    G.superEdgeMagicTotalStrength =
      (((4 * Nat.card V + G.edgeSet.ncard + 3) / 2 : ℕ) : ℕ∞) :=
  hreg.superEdgeMagicTotalStrength_eq hr h

private lemma cycleGraph_isRegularOfDegree_two {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsRegularOfDegree 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro v
  exact cycleGraph_degree_three_le

private lemma cycleGraph_edgeSet_ncard {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).edgeSet.ncard = n := by
  have hhand := (cycleGraph n).sum_degrees_eq_twice_card_edges
  have hreg := cycleGraph_isRegularOfDegree_two hn
  have hsum : ∑ v : Fin n, (cycleGraph n).degree v = 2 * n := by
    calc ∑ v : Fin n, (cycleGraph n).degree v
        = ∑ _v : Fin n, 2 := Finset.sum_congr rfl fun v _ ↦ hreg.degree_eq v
      _ = 2 * n := by simp [mul_comm]
  have hcard : (cycleGraph n).edgeFinset.card = n := by omega
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← (cycleGraph n).edgeFinset_card, hcard]

/-- Every super edge-magic total labeling of an odd cycle `cycleGraph n` (`3 ≤ n`) has magic
constant `c = 2 * n + (n + 3) / 2`. -/
theorem cycleGraph_magicConstant_of_isSuperEdgeMagicTotalWith {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    {f : Fin n ⊕ (cycleGraph n).edgeSet → ℕ} {c : ℕ}
    (hf : (cycleGraph n).IsSuperEdgeMagicTotalWith f c) :
    c = 2 * n + (n + 3) / 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h2 := lemma_cyc_magicConstant (cycleGraph_isRegularOfDegree_two hn) (by decide) hf
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, cycleGraph_edgeSet_ncard hn] at h2
  obtain ⟨k, rfl⟩ := hodd
  omega

/-- For any super edge-magic total labeling of an odd cycle `cycleGraph n` (`3 ≤ n`), the minimum
edge vertex sum equals `(n + 3) / 2`. -/
theorem isLeast_edgeVertexSum_cycleGraph_of_isSuperEdgeMagicTotalWith {n : ℕ} (hn : 3 ≤ n)
    (hodd : Odd n) {f : Fin n ⊕ (cycleGraph n).edgeSet → ℕ} {c : ℕ}
    (hf : (cycleGraph n).IsSuperEdgeMagicTotalWith f c) :
    IsLeast
      (Set.range fun e : (cycleGraph n).edgeSet ↦ edgeVertexSum (fun v ↦ f (Sum.inl v)) e.1)
      ((n + 3) / 2) := by
  have hnc : (cycleGraph n).edgeSet.ncard = n := cycleGraph_edgeSet_ncard hn
  have hne : (cycleGraph n).edgeSet.Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  obtain ⟨s, hc_eq, _, hs⟩ := hf.exists_bijOn_consecutive hne
  have hc := cycleGraph_magicConstant_of_isSuperEdgeMagicTotalWith hn hodd hf
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, hnc] at hc_eq
  have hs_eq : s = (n + 3) / 2 := by omega
  rw [hs_eq] at hs
  refine ⟨?_, ?_⟩
  · obtain ⟨e, _, he⟩ := hs.surjOn ⟨le_rfl, by omega⟩
    exact ⟨e, he⟩
  · rintro _ ⟨e, rfl⟩
    exact (hs.mapsTo (Set.mem_univ e)).1

/-- For odd `n ≥ 3`, the super edge-magic total strength of `cycleGraph n` is `(5 * n + 3) / 2`. -/
theorem cycleGraph_superEdgeMagicTotalStrength_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (cycleGraph n).superEdgeMagicTotalStrength = (((5 * n + 3) / 2 : ℕ) : ℕ∞) :=
  SimpleGraph.superEdgeMagicTotalStrength_cycleGraph_of_odd hn hodd

/-- Pendant-attachment extension with explicit magic constant: attaching `m ≥ 1` pendant vertices
to a vertex `a` with label `t` when `max {f(u) + f(v)} = p + t` produces a super edge-magic total
labeling with constant `c + 2 * m`. -/
theorem theorem_new_with {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    [Finite V] [Finite G.edgeSet] {f : V ⊕ G.edgeSet → ℕ} {c t m : ℕ} {a : V}
    (hf : G.IsSuperEdgeMagicTotalWith f c) (hConn : G.Connected) (hp : 3 ≤ Nat.card V)
    (hmax : IsGreatest
      (Set.range fun e : G.edgeSet ↦ edgeVertexSum (fun v ↦ f (Sum.inl v)) e.1)
      (Nat.card V + t))
    (ha : f (Sum.inl a) = t) (hm : 1 ≤ m) :
    ∃ f', (G.attachPendants (fun v ↦ if v = a then m else 0)).IsSuperEdgeMagicTotalWith f'
      (c + 2 * m) :=
  hf.attachPendants_single hConn hp hmax ha hm

/-- Pendant-attachment extension: attaching `m ≥ 1` pendant vertices to a vertex `a` with label `t`
when `max {f(u) + f(v)} = p + t` yields a super edge-magic total graph. -/
theorem theorem_new {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    [Finite V] [Finite G.edgeSet] {f : V ⊕ G.edgeSet → ℕ} {c t m : ℕ} {a : V}
    (hf : G.IsSuperEdgeMagicTotalWith f c) (hConn : G.Connected) (hp : 3 ≤ Nat.card V)
    (hmax : IsGreatest
      (Set.range fun e : G.edgeSet ↦ edgeVertexSum (fun v ↦ f (Sum.inl v)) e.1)
      (Nat.card V + t))
    (ha : f (Sum.inl a) = t) (hm : 1 ≤ m) :
    (G.attachPendants (fun v ↦ if v = a then m else 0)).IsSuperEdgeMagicTotal := by
  obtain ⟨f', hf'⟩ := theorem_new_with hf hConn hp hmax ha hm
  exact ⟨f', c + 2 * m, hf'⟩

/-- Degree-sum identity for edge-magic total labelings:
`∑ v, G.degree v * f (Sum.inl v) + ∑ e, f (Sum.inr e) = G.edgeFinset.card * c`. -/
theorem eq_degree_sum_identity {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {f : V ⊕ G.edgeSet → ℕ} {c : ℕ} (hf : G.IsEdgeMagicTotalWith f c) :
    ∑ v : V, G.degree v * f (Sum.inl v) + ∑ e : G.edgeSet, f (Sum.inr e) =
      G.edgeFinset.card * c :=
  SimpleGraph.sum_degree_mul_add_sum_edge_eq_card_mul hf

/-- Universal bounds `p + q + 3 ≤ sm(G) ≤ 3 * p` for any non-edgeless super edge-magic total
graph. -/
theorem superEdgeMagicTotalStrength_bounds {V : Type*} {G : SimpleGraph V}
    [Finite V] [Finite G.edgeSet] (h : G.IsSuperEdgeMagicTotal) (hne : G.edgeSet.Nonempty) :
    ((Nat.card V + G.edgeSet.ncard + 3 : ℕ) : ℕ∞) ≤ G.superEdgeMagicTotalStrength ∧
      G.superEdgeMagicTotalStrength ≤ ((3 * Nat.card V : ℕ) : ℕ∞) :=
  ⟨SimpleGraph.natCard_add_ncard_add_three_le_superEdgeMagicTotalStrength hne,
    h.superEdgeMagicTotalStrength_le_three_mul_natCard hne⟩

end IntroductionRecalls

/-! ### 2. Canonical Unicyclic Family `G(n; k_1, ..., k_n)` -/

section CanonicalUnicyclicFamily

/-- The canonical unicyclic graph `G(n; k_0, ..., k_{n-1})` obtained by attaching `k i` pendant
vertices to each vertex `i : Fin n` of the cycle `cycleGraph n`. -/
abbrev unicyclicPendantGraph (n : ℕ) (k : Fin n → ℕ) :
    SimpleGraph (Fin n ⊕ Σ i : Fin n, Fin (k i)) :=
  (cycleGraph n).attachPendants k

lemma unicyclicPendantGraph_def (n : ℕ) (k : Fin n → ℕ) :
    unicyclicPendantGraph n k = (cycleGraph n).attachPendants k := rfl

/-- Every cycle graph `cycleGraph n` on `n ≥ 3` vertices is unicyclic. -/
theorem isUnicyclic_cycleGraph {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).IsUnicyclic := by
  rw [isUnicyclic_iff]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨connected_cycleGraph_add_one, ?_⟩
  have hhand := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 * (m + 3) := by
    calc ∑ v : Fin (m + 3), (cycleGraph (m + 3)).degree v
        = ∑ _v : Fin (m + 3), 2 :=
          Finset.sum_congr rfl fun v _ ↦ cycleGraph_degree_three_le
      _ = 2 * (m + 3) := by simp [mul_comm]
  rw [Fintype.card_fin]
  omega

/-- The pendant-attached cycle `unicyclicPendantGraph n k` is unicyclic whenever `3 ≤ n`. -/
theorem isUnicyclic_unicyclicPendantGraph {n : ℕ} (hn : 3 ≤ n) (k : Fin n → ℕ) :
    (unicyclicPendantGraph n k).IsUnicyclic :=
  (isUnicyclic_attachPendants_iff (cycleGraph n) k).mpr (isUnicyclic_cycleGraph hn)

/-- The vertex cardinality (`Fintype.card`) of `unicyclicPendantGraph n k` is `n + ∑ i, k i`. -/
theorem card_vertex_unicyclicPendantGraph (n : ℕ) (k : Fin n → ℕ) :
    Fintype.card (Fin n ⊕ Σ i : Fin n, Fin (k i)) = n + ∑ i : Fin n, k i := by
  simp

/-- The vertex cardinality (`Nat.card`) of `unicyclicPendantGraph n k` is `n + ∑ i, k i`. -/
theorem natCard_vertex_unicyclicPendantGraph (n : ℕ) (k : Fin n → ℕ) :
    Nat.card (Fin n ⊕ Σ i : Fin n, Fin (k i)) = n + ∑ i : Fin n, k i := by
  rw [Nat.card_eq_fintype_card, card_vertex_unicyclicPendantGraph]

/-- The edge count (`edgeFinset.card`) of `unicyclicPendantGraph n k` is `n + ∑ i, k i` when
`3 ≤ n`. -/
theorem card_edgeFinset_unicyclicPendantGraph {n : ℕ} (hn : 3 ≤ n) (k : Fin n → ℕ) :
    (unicyclicPendantGraph n k).edgeFinset.card = n + ∑ i : Fin n, k i := by
  rw [card_edgeFinset_attachPendants, (isUnicyclic_cycleGraph hn).2, Fintype.card_fin]

/-- The edge count (`edgeSet.ncard`) of `unicyclicPendantGraph n k` is `n + ∑ i, k i` when
`3 ≤ n`. -/
theorem edgeSet_ncard_unicyclicPendantGraph {n : ℕ} (hn : 3 ≤ n) (k : Fin n → ℕ) :
    (unicyclicPendantGraph n k).edgeSet.ncard = n + ∑ i : Fin n, k i := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    ← (unicyclicPendantGraph n k).edgeFinset_card, card_edgeFinset_unicyclicPendantGraph hn k]

/-- For `3 ≤ n`, `unicyclicPendantGraph n k` has at least one edge. -/
theorem edgeSet_nonempty_unicyclicPendantGraph {n : ℕ} (hn : 3 ≤ n) (k : Fin n → ℕ) :
    (unicyclicPendantGraph n k).edgeSet.Nonempty := by
  have : NeZero n := ⟨by omega⟩
  let v0 : Fin n := ⟨0, by omega⟩
  exact ⟨s(Sum.inl v0, Sum.inl (v0 + 1)),
    (unicyclicPendantGraph n k).mem_edgeSet.mpr
      ((attachPendants_adj_inl_inl (cycleGraph n) k v0 (v0 + 1)).mpr
        (TauCeti.cycleGraph_adj_add_one hn v0))⟩

/-- Every cycle vertex `Sum.inl i` has degree `k i + 2` in `unicyclicPendantGraph n k` when
`3 ≤ n`. -/
theorem degree_unicyclicPendantGraph_inl {n : ℕ} (hn : 3 ≤ n) (k : Fin n → ℕ) (i : Fin n) :
    (unicyclicPendantGraph n k).degree (Sum.inl i) = k i + 2 := by
  rw [degree_attachPendants_inl]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [cycleGraph_degree_three_le]
  omega

/-- Every attached pendant vertex `Sum.inr p` has degree `1` in `unicyclicPendantGraph n k`. -/
theorem degree_unicyclicPendantGraph_inr {n : ℕ} (k : Fin n → ℕ) (p : Σ i : Fin n, Fin (k i)) :
    (unicyclicPendantGraph n k).degree (Sum.inr p) = 1 :=
  degree_attachPendants_inr (cycleGraph n) k p

private lemma add_one_ne_sub_one_fin {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i j : Fin n)
    (h1 : i = j + 1) (h2 : i + 1 = j) : False := by
  have h11 : (1 : Fin n) + 1 = 0 := by
    calc (1 : Fin n) + 1 = j + (1 + 1) - j := (add_sub_cancel_left j _).symm
      _ = j + 1 + 1 - j := by rw [add_assoc]
      _ = j - j := by rw [← h1, h2]
      _ = 0 := sub_self j
  have hval := congrArg Fin.val h11
  simp only [Fin.val_add, Fin.val_one', Fin.val_zero] at hval
  rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 1 + 1 < n)] at hval
  omega

/-- Explicit equivalence between `Fin n ⊕ Σ i : Fin n, Fin (k i)` and the edge set of
`unicyclicPendantGraph n k`, mapping `Sum.inl i` to the cycle edge `s(Sum.inl i, Sum.inl (i + 1))`
and `Sum.inr p` to the pendant edge `s(Sum.inl p.1, Sum.inr p)`. -/
noncomputable def unicyclicEdgeEquiv {n : ℕ} (hn : 3 ≤ n) (k : Fin n → ℕ) :
    (Fin n ⊕ Σ i : Fin n, Fin (k i)) ≃ (unicyclicPendantGraph n k).edgeSet :=
  have : NeZero n := ⟨by omega⟩
  Equiv.ofBijective
    (fun
      | Sum.inl i =>
        ⟨s(Sum.inl i, Sum.inl (i + 1)),
          (unicyclicPendantGraph n k).mem_edgeSet.mpr
            ((attachPendants_adj_inl_inl (cycleGraph n) k i (i + 1)).mpr
              (TauCeti.cycleGraph_adj_add_one hn i))⟩
      | Sum.inr p =>
        ⟨s(Sum.inl p.1, Sum.inr p),
          (unicyclicPendantGraph n k).mem_edgeSet.mpr
            ((attachPendants_adj_inl_inr (cycleGraph n) k p.1 p).mpr rfl)⟩)
    (by
      refine ⟨fun x y hxy ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
      · have hs : _ = _ := congrArg Subtype.val hxy
        rcases x with i | p <;> rcases y with j | q
        · simp only at hs
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨hi, _⟩ | ⟨h1, h2⟩
          · exact congrArg Sum.inl (Sum.inl.inj hi)
          · exact absurd (Sum.inl.inj h2)
              (fun h2' ↦ add_one_ne_sub_one_fin hn i j (Sum.inl.inj h1) h2')
        · simp only at hs; rw [Sym2.eq_iff] at hs
          rcases hs with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
        · simp only at hs; rw [Sym2.eq_iff] at hs
          rcases hs with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        · simp only at hs; rw [Sym2.eq_iff] at hs
          rcases hs with ⟨_, hpq⟩ | ⟨h, _⟩
          · exact congrArg Sum.inr (Sum.inr.inj hpq)
          · cases h
      · induction e using Sym2.ind with | _ x y =>
        have hadj : (unicyclicPendantGraph n k).Adj x y :=
          (unicyclicPendantGraph n k).mem_edgeSet.mp he
        rcases x with u | p <;> rcases y with v | q
        · rw [attachPendants_adj_inl_inl] at hadj
          rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
          · exact ⟨Sum.inl u, rfl⟩
          · exact ⟨Sum.inl v, Subtype.ext Sym2.eq_swap⟩
        · rw [attachPendants_adj_inl_inr] at hadj; subst hadj; exact ⟨Sum.inr q, rfl⟩
        · rw [attachPendants_adj_inr_inl] at hadj; subst hadj
          exact ⟨Sum.inr p, Subtype.ext Sym2.eq_swap⟩
        · exact absurd hadj (attachPendants_adj_inr_inr (cycleGraph n) k p q).mp)

@[simp]
lemma unicyclicEdgeEquiv_inl {n : ℕ} [NeZero n] (hn : 3 ≤ n) (k : Fin n → ℕ) (i : Fin n) :
    (unicyclicEdgeEquiv hn k (Sum.inl i)).1 = s(Sum.inl i, Sum.inl (i + 1)) := by
  simp only [unicyclicEdgeEquiv]; rfl

@[simp]
lemma unicyclicEdgeEquiv_inr {n : ℕ} (hn : 3 ≤ n) (k : Fin n → ℕ)
    (p : Σ i : Fin n, Fin (k i)) :
    (unicyclicEdgeEquiv hn k (Sum.inr p)).1 = s(Sum.inl p.1, Sum.inr p) := by
  simp only [unicyclicEdgeEquiv]; rfl

lemma edgeVertexSum_unicyclicEdgeEquiv_inl {n : ℕ} [NeZero n] (hn : 3 ≤ n) (k : Fin n → ℕ)
    (fV : (Fin n ⊕ Σ i : Fin n, Fin (k i)) → ℕ) (i : Fin n) :
    edgeVertexSum fV (unicyclicEdgeEquiv hn k (Sum.inl i)).1 =
      fV (Sum.inl i) + fV (Sum.inl (i + 1)) := by
  simp

lemma edgeVertexSum_unicyclicEdgeEquiv_inr {n : ℕ} (hn : 3 ≤ n) (k : Fin n → ℕ)
    (fV : (Fin n ⊕ Σ i : Fin n, Fin (k i)) → ℕ) (p : Σ i : Fin n, Fin (k i)) :
    edgeVertexSum fV (unicyclicEdgeEquiv hn k (Sum.inr p)).1 =
      fV (Sum.inl p.1) + fV (Sum.inr p) := by
  simp

private lemma two_mul_sum_Icc_one_nat (m : ℕ) : 2 * ∑ j ∈ Finset.Icc 1 m, j = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]; ring

/-- Specialization of the super edge-magic degree-sum identity to `unicyclicPendantGraph n k`:
for `q = n + ∑ i, k i`, `q * c = q * (2 * q + 1) + ∑ i, (k i + 1) * f (Sum.inl (Sum.inl i))`. -/
theorem q_mul_magicConstant_eq_of_unicyclicPendantGraph {n : ℕ} (hn : 3 ≤ n) (k : Fin n → ℕ)
    {f : (Fin n ⊕ Σ i : Fin n, Fin (k i)) ⊕ (unicyclicPendantGraph n k).edgeSet → ℕ} {c : ℕ}
    (hf : (unicyclicPendantGraph n k).IsSuperEdgeMagicTotalWith f c) :
    (n + ∑ i : Fin n, k i) * c =
      (n + ∑ i : Fin n, k i) * (2 * (n + ∑ i : Fin n, k i) + 1) +
        ∑ i : Fin n, (k i + 1) * f (Sum.inl (Sum.inl i)) := by
  let V := Fin n ⊕ Σ i : Fin n, Fin (k i)
  let q := n + ∑ i : Fin n, k i
  have h2 := two_mul_card_edgeFinset_mul_eq_of_isSuperEdgeMagicTotalWith hf
  have hcardV : Fintype.card V = q := card_vertex_unicyclicPendantGraph n k
  have hcardE : (unicyclicPendantGraph n k).edgeFinset.card = q :=
    card_edgeFinset_unicyclicPendantGraph hn k
  have hnatV : Nat.card V = q := natCard_vertex_unicyclicPendantGraph n k
  have hdeg_split :
      ∑ v : V, (unicyclicPendantGraph n k).degree v * f (Sum.inl v) =
        ∑ i : Fin n, (k i + 1) * f (Sum.inl (Sum.inl i)) + ∑ v : V, f (Sum.inl v) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hleft :
        ∑ i : Fin n,
            (unicyclicPendantGraph n k).degree (Sum.inl i) * f (Sum.inl (Sum.inl i)) =
          ∑ i : Fin n, (k i + 1) * f (Sum.inl (Sum.inl i)) +
            ∑ i : Fin n, f (Sum.inl (Sum.inl i)) := by
      calc ∑ i : Fin n,
              (unicyclicPendantGraph n k).degree (Sum.inl i) * f (Sum.inl (Sum.inl i))
          = ∑ i : Fin n,
              ((k i + 1) * f (Sum.inl (Sum.inl i)) + f (Sum.inl (Sum.inl i))) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [degree_unicyclicPendantGraph_inl hn k i]; ring
        _ = ∑ i : Fin n, (k i + 1) * f (Sum.inl (Sum.inl i)) +
              ∑ i : Fin n, f (Sum.inl (Sum.inl i)) := Finset.sum_add_distrib
    have hright :
        ∑ p : Σ i : Fin n, Fin (k i),
            (unicyclicPendantGraph n k).degree (Sum.inr p) * f (Sum.inl (Sum.inr p)) =
          ∑ p : Σ i : Fin n, Fin (k i), f (Sum.inl (Sum.inr p)) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [degree_unicyclicPendantGraph_inr k p, one_mul]
    rw [hleft, hright]; ring
  have hsum_v : 2 * ∑ v : V, f (Sum.inl v) = q * (q + 1) := by
    have hinl := hf.bijOn_inl
    have hbij : ∑ v : V, f (Sum.inl v) = ∑ m ∈ Finset.Icc 1 q, m := by
      refine Finset.sum_bij (fun v _ ↦ f (Sum.inl v)) (fun v _ ↦ ?_) (fun _ _ _ _ h ↦ ?_)
        (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
      · have hv := hinl.mapsTo (Set.mem_univ v); rw [hnatV] at hv; exact Finset.mem_Icc.mpr hv
      · exact hinl.injOn (Set.mem_univ _) (Set.mem_univ _) h
      · rw [Finset.mem_Icc, ← hnatV] at hm
        obtain ⟨v, _, hv⟩ := hinl.surjOn hm; exact ⟨v, Finset.mem_univ v, hv⟩
    rw [hbij, two_mul_sum_Icc_one_nat]
  rw [hcardV, hcardE, hdeg_split] at h2
  have hsum_eq :
      2 * (∑ i : Fin n, (k i + 1) * f (Sum.inl (Sum.inl i)) + ∑ v : V, f (Sum.inl v)) +
          q * (2 * q + q + 1) =
        2 * (q * (2 * q + 1) + ∑ i : Fin n, (k i + 1) * f (Sum.inl (Sum.inl i))) := by
    calc 2 * (∑ i : Fin n, (k i + 1) * f (Sum.inl (Sum.inl i)) + ∑ v : V, f (Sum.inl v)) +
            q * (2 * q + q + 1)
        = 2 * ∑ i : Fin n, (k i + 1) * f (Sum.inl (Sum.inl i)) +
            (2 * ∑ v : V, f (Sum.inl v)) + q * (3 * q + 1) := by ring
      _ = 2 * ∑ i : Fin n, (k i + 1) * f (Sum.inl (Sum.inl i)) +
            q * (q + 1) + q * (3 * q + 1) := by rw [hsum_v]
      _ = 2 * (q * (2 * q + 1) + ∑ i : Fin n, (k i + 1) * f (Sum.inl (Sum.inl i))) := by ring
  dsimp only [q] at h2 hsum_eq
  linarith

end CanonicalUnicyclicFamily

/-! ### 3. Swaminathan–Jeyanthi Lower Bound (`\label{thm:uni}`, Lower Half) -/

section TheoremUniLowerBound

/-- Every `n`-tuple `k : Fin n → α` into a linear order admits a permutation `σ` making `k ∘ σ`
antitone (descending). -/
theorem exists_perm_antitone_comp {n : ℕ} {α : Type*} [LinearOrder α] (k : Fin n → α) :
    ∃ σ : Equiv.Perm (Fin n), Antitone (k ∘ σ) :=
  ⟨Tuple.sortDesc k, Tuple.antitone_sortDesc k⟩

private lemma two_mul_sum_fin_val (n : ℕ) : 2 * ∑ j : Fin n, j.1 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma add_one_le_strictMono_fin {n : ℕ} {g : Fin n → ℕ}
    (hg : StrictMono g) (h1 : ∀ j : Fin n, 1 ≤ g j) (j : Fin n) :
    j.1 + 1 ≤ g j := by
  rcases j with ⟨m, hm⟩
  induction m with
  | zero => exact h1 ⟨0, hm⟩
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_lt hm
    have hlt : g ⟨m, hm'⟩ < g ⟨m + 1, hm⟩ := hg (Nat.lt_succ_self m)
    have hih := ih hm'
    dsimp only at hih ⊢
    omega

/-- **Swaminathan–Jeyanthi lower bound on any magic constant**: for `3 ≤ n`, `q = n + ∑ i, k i`,
and any antitone permutation `k ∘ σ`, every super edge-magic total labeling of
`unicyclicPendantGraph n k` with constant `c` satisfies
`2 * q + 2 + (∑ j, j * k (σ j) + n * (n - 1) / 2) / q ≤ c`. -/
theorem le_magicConstant_of_isSuperEdgeMagicTotalWith_unicyclicPendantGraph
    {n : ℕ} (hn : 3 ≤ n) (k : Fin n → ℕ) {σ : Equiv.Perm (Fin n)} (hanti : Antitone (k ∘ σ))
    {f : (Fin n ⊕ Σ i : Fin n, Fin (k i)) ⊕ (unicyclicPendantGraph n k).edgeSet → ℕ} {c : ℕ}
    (hf : (unicyclicPendantGraph n k).IsSuperEdgeMagicTotalWith f c) :
    (2 : ℚ) * (n + ∑ i : Fin n, k i) + 2 +
        ((∑ j : Fin n, (j.1 : ℚ) * (k (σ j) : ℚ) + (n : ℚ) * ((n : ℚ) - 1) / 2) /
          ((n + ∑ i : Fin n, k i : ℕ) : ℚ)) ≤ (c : ℚ) := by
  let q : ℕ := n + ∑ i : Fin n, k i
  let fV : Fin n → ℕ := fun i ↦ f (Sum.inl (Sum.inl i))
  let τ : Equiv.Perm (Fin n) := Tuple.sort fV
  have hq_pos : (0 : ℚ) < (q : ℚ) := by
    have hq3 : 3 ≤ q := le_trans hn (Nat.le_add_right n _)
    exact_mod_cast (by omega : 0 < q)
  have hid := q_mul_magicConstant_eq_of_unicyclicPendantGraph hn k hf
  have hinj_fV : Function.Injective fV :=
    hf.isBijectiveTotalLabeling.injective.comp (Sum.inl_injective.comp Sum.inl_injective)
  have hmono_τ : Monotone (fV ∘ τ) := Tuple.monotone_sort fV
  have hstrict_τ : StrictMono (fV ∘ τ) := hmono_τ.strictMono_of_injective (hinj_fV.comp τ.injective)
  have h1_τ : ∀ j : Fin n, 1 ≤ (fV ∘ τ) j := fun j ↦
    hf.isBijectiveTotalLabeling.one_le (Sum.inl (Sum.inl (τ j)))
  have hge_τ : ∀ j : Fin n, j.1 + 1 ≤ fV (τ j) :=
    fun j ↦ add_one_le_strictMono_fin hstrict_τ h1_τ j
  have hantivary : Antivary (fun j ↦ k (σ j)) (fun j ↦ fV (τ j)) := by
    intro i j hij
    have hle_ij : i ≤ j := by
      by_contra hnot
      exact absurd (hmono_τ (le_of_not_ge hnot)) (not_le_of_gt hij)
    exact hanti hle_ij
  let ρ : Equiv.Perm (Fin n) := σ.trans τ.symm
  have hρ : ∀ j : Fin n, fV (τ (ρ j)) = fV (σ j) := fun j ↦ by simp [ρ]
  have hrearr : ∑ j : Fin n, k (σ j) * fV (τ j) ≤ ∑ j : Fin n, k (σ j) * fV (σ j) := by
    calc ∑ j : Fin n, k (σ j) * fV (τ j)
        ≤ ∑ j : Fin n, k (σ j) * fV (τ (ρ j)) := hantivary.sum_mul_le_sum_mul_comp_perm
      _ = ∑ j : Fin n, k (σ j) * fV (σ j) := Finset.sum_congr rfl fun j _ ↦ by rw [hρ j]
  have hmul_le : ∑ j : Fin n, k (σ j) * (j.1 + 1) ≤ ∑ j : Fin n, k (σ j) * fV (τ j) :=
    Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (hge_τ j)
  have hsum_fV_le : ∑ j : Fin n, (j.1 + 1) ≤ ∑ j : Fin n, fV (σ j) := by
    calc ∑ j : Fin n, (j.1 + 1)
        ≤ ∑ j : Fin n, fV (τ j) := Finset.sum_le_sum fun j _ ↦ hge_τ j
      _ = ∑ i : Fin n, fV i := Equiv.sum_comp τ fV
      _ = ∑ j : Fin n, fV (σ j) := (Equiv.sum_comp σ fV).symm
  have hsum_k : ∑ j : Fin n, k (σ j) = ∑ i : Fin n, k i := Equiv.sum_comp σ k
  have hnat_lb :
      q * (2 * q + 2) + ∑ j : Fin n, j.1 * k (σ j) + ∑ j : Fin n, j.1 ≤ q * c := by
    have hperm :
        ∑ i : Fin n, (k i + 1) * fV i = ∑ j : Fin n, (k (σ j) + 1) * fV (σ j) :=
      (Equiv.sum_comp σ (fun i ↦ (k i + 1) * fV i)).symm
    have hsplit1 :
        ∑ j : Fin n, (k (σ j) + 1) * fV (σ j) =
          ∑ j : Fin n, k (σ j) * fV (σ j) + ∑ j : Fin n, fV (σ j) := by
      simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
    have hsplit2 :
        ∑ j : Fin n, k (σ j) * (j.1 + 1) + ∑ j : Fin n, (j.1 + 1) =
          ∑ j : Fin n, j.1 * k (σ j) + ∑ j : Fin n, j.1 + q := by
      have hk_split :
          ∑ j : Fin n, k (σ j) * (j.1 + 1) =
            ∑ j : Fin n, j.1 * k (σ j) + ∑ j : Fin n, k (σ j) := by
        simp_rw [mul_add, mul_one, mul_comm (k (σ _)) _]
        exact Finset.sum_add_distrib
      have hj_split : ∑ j : Fin n, (j.1 + 1) = ∑ j : Fin n, j.1 + n := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
      rw [hk_split, hj_split, hsum_k]
      change ∑ j : Fin n, j.1 * k (σ j) + ∑ i : Fin n, k i + (∑ j : Fin n, j.1 + n) =
        ∑ j : Fin n, j.1 * k (σ j) + ∑ j : Fin n, j.1 + (n + ∑ i : Fin n, k i)
      omega
    have hcomb :
        ∑ j : Fin n, j.1 * k (σ j) + ∑ j : Fin n, j.1 + q ≤ ∑ i : Fin n, (k i + 1) * fV i := by
      rw [hperm, hsplit1, ← hsplit2]
      exact add_le_add (hmul_le.trans hrearr) hsum_fV_le
    have hq_mul : q * (2 * q + 2) = q * (2 * q + 1) + q := by ring
    dsimp only [q, fV] at hid hq_mul hcomb ⊢
    rw [hq_mul]
    linarith
  have hsum_j_rat :
      (∑ j : Fin n, (j.1 : ℚ)) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
    have h2j := two_mul_sum_fin_val n
    have hn1 : 1 ≤ n := by omega
    have hq2j : (2 : ℚ) * ∑ j : Fin n, (j.1 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) := by
      calc (2 : ℚ) * ∑ j : Fin n, (j.1 : ℚ)
          = ((2 * ∑ j : Fin n, j.1 : ℕ) : ℚ) := by push_cast; rfl
        _ = ((n * (n - 1) : ℕ) : ℚ) := by rw [h2j]
        _ = (n : ℚ) * ((n : ℚ) - 1) := by push_cast [hn1]; rfl
    linarith
  have hrat_lb :
      (q : ℚ) * ((2 : ℚ) * q + 2) +
          (∑ j : Fin n, (j.1 : ℚ) * (k (σ j) : ℚ) + (n : ℚ) * ((n : ℚ) - 1) / 2) ≤
        (q : ℚ) * (c : ℚ) := by
    have hcast :
        ((q * (2 * q + 2) + ∑ j : Fin n, j.1 * k (σ j) + ∑ j : Fin n, j.1 : ℕ) : ℚ) ≤
          ((q * c : ℕ) : ℚ) := by
      exact_mod_cast hnat_lb
    push_cast at hcast
    rw [hsum_j_rat] at hcast
    linarith
  have hdiv :
      (∑ j : Fin n, (j.1 : ℚ) * (k (σ j) : ℚ) + (n : ℚ) * ((n : ℚ) - 1) / 2) / (q : ℚ) ≤
        (c : ℚ) - ((2 : ℚ) * q + 2) := by
    rw [div_le_iff₀ hq_pos]
    nlinarith
  have hq_rat : (q : ℚ) = (n : ℚ) + ∑ i : Fin n, (k i : ℚ) := by simp [q]
  rw [hq_rat] at hdiv
  push_cast
  linarith

/-- **Swaminathan–Jeyanthi lower bound on `superEdgeMagicTotalStrength`**: for `3 ≤ n`, any antitone
permutation `k ∘ σ`, and `c : ℕ` equal to the super edge-magic total strength of
`unicyclicPendantGraph n k`, `2 * q + 2 + (∑ j, j * k (σ j) + n * (n - 1) / 2) / q ≤ c`. -/
theorem le_superEdgeMagicTotalStrength_unicyclicPendantGraph
    {n : ℕ} (hn : 3 ≤ n) (k : Fin n → ℕ) {σ : Equiv.Perm (Fin n)} (hanti : Antitone (k ∘ σ))
    {c : ℕ} (hc : (unicyclicPendantGraph n k).superEdgeMagicTotalStrength = (c : ℕ∞)) :
    (2 : ℚ) * (n + ∑ i : Fin n, k i) + 2 +
        ((∑ j : Fin n, (j.1 : ℚ) * (k (σ j) : ℚ) + (n : ℚ) * ((n : ℚ) - 1) / 2) /
          ((n + ∑ i : Fin n, k i : ℕ) : ℚ)) ≤ (c : ℚ) := by
  have hne := edgeSet_nonempty_unicyclicPendantGraph hn k
  have hsem : (unicyclicPendantGraph n k).IsSuperEdgeMagicTotal := by
    have hlt : (unicyclicPendantGraph n k).superEdgeMagicTotalStrength < ⊤ := by
      rw [hc]; exact ENat.natCast_lt_top c
    exact ((superEdgeMagicTotalStrength_lt_top_iff).mp hlt).2
  obtain ⟨f, c', hf, hc'⟩ := exists_isSuperEdgeMagicTotalWith_eq hne hsem
  have hceq : c' = c := Nat.cast_injective (hc'.trans hc)
  subst hceq
  exact le_magicConstant_of_isSuperEdgeMagicTotalWith_unicyclicPendantGraph hn k hanti hf

end TheoremUniLowerBound

/-! ### 4. Main Conjecture -/

section MainConjecture

/-- Conjectured super edge-magic total strength identity for unicyclic graphs on odd cycles: for
every odd `n ≥ 3` and every `k : Fin n → ℕ` such that `unicyclicPendantGraph n k` is super
edge-magic total with `q = n + ∑ i, k i` edges,
`sm(unicyclicPendantGraph n k) = 2 * q + (n + 3) / 2`. -/
@[expose]
def UnicyclicSuperEdgeMagicConjecture : Prop :=
  ∀ (n : ℕ), 3 ≤ n → Odd n → ∀ (k : Fin n → ℕ),
    (unicyclicPendantGraph n k).IsSuperEdgeMagicTotal →
      (unicyclicPendantGraph n k).superEdgeMagicTotalStrength =
        ((2 * (n + ∑ i : Fin n, k i) + (n + 3) / 2 : ℕ) : ℕ∞)

lemma unicyclicSuperEdgeMagicConjecture_def :
    UnicyclicSuperEdgeMagicConjecture =
      ∀ (n : ℕ), 3 ≤ n → Odd n → ∀ (k : Fin n → ℕ),
        (unicyclicPendantGraph n k).IsSuperEdgeMagicTotal →
          (unicyclicPendantGraph n k).superEdgeMagicTotalStrength =
            ((2 * (n + ∑ i : Fin n, k i) + (n + 3) / 2 : ℕ) : ℕ∞) := rfl

end MainConjecture

end Papers.arxiv_2212_05329
