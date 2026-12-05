module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Y. Chan, K. Morgan, J. Ugon, "Exact
   Counts of $C_{4}$s in Blow-Up Graphs", arXiv:2207.13007 (v1), https://arxiv.org/abs/2207.13007.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring

/-!
# Nested Blow-Up Graphs and Counting Primitives

This file defines the iterated nested blow-up `nestedBlowup G N` via the lexicographic graph
product `SimpleGraph.lexProd` (`PaperLib.Combinatorics.FailedZeroForcing.Products`), establishes
the edge and non-edge recurrence for graph compositions and nested blow-ups, and defines the
unlabeled induced $4$-cycle and $3$-path copy counts `inducedCycleFourCount` and
`inducedPathThreeCount` via `SimpleGraph.inducedSubgraphCopyCount`
(`PaperLib.Combinatorics.SimpleGraph.Kneser`).

## Main declarations

- `Papers.arxiv_2207_13007.NestedBlowupVert`: the vertex type at blow-up level `N`.
- `Papers.arxiv_2207_13007.nestedBlowup`: the level-`N` nested blow-up $G_N$ with $G_0 = G$ and
  $G_{N+1} = G[G_N]$ (`G.lexProd (nestedBlowup G N)`).
- `Papers.arxiv_2207_13007.nonEdgeCount`: the number of non-edges $m^c(G)$ in a finite graph.
- `Papers.arxiv_2207_13007.card_edgeFinset_lexProd`: edge count formula for `G.lexProd H`.
- `Papers.arxiv_2207_13007.nonEdgeCount_lexProd`: non-edge count formula for `G.lexProd H`.
- `Papers.arxiv_2207_13007.inducedCycleFourCount`: number of unlabeled induced $C_4$s in a graph.
- `Papers.arxiv_2207_13007.inducedPathThreeCount`: number of unlabeled induced $P_3$s in a graph.
- `Papers.arxiv_2207_13007.coord_edge_formula_typo_counterexample`: counterexample at `N = 1` for
  `cycleGraph 4` to the informal coordinate edge expression in `main.tex:192`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.13007v1`):
- Section 2 (`Notations and Definitions`, lines 81–192): graph composition `SimpleGraph.lexProd`,
  `nestedBlowup`, `nestedBlowup_zero`, `nestedBlowup_succ`, `nonEdgeCount`,
  `card_edgeFinset_lexProd`, and `nonEdgeCount_lexProd`.
- Section 3 (`Exact Counts`, lines 194–611): `inducedCycleFourCount` models $T_N$.
-/

namespace Papers.arxiv_2207_13007

open SimpleGraph Finset

public section

section NestedBlowup

/-- Iterated vertex type for the level-`N` nested blow-up of a graph on `V`:
level `0` has vertex type `V`, and level `N + 1` has vertex type `V × NestedBlowupVert V N`. -/
@[expose] def NestedBlowupVert (V : Type*) : ℕ → Type _
  | 0 => V
  | N + 1 => V × NestedBlowupVert V N

@[simp]
lemma nestedBlowupVert_zero (V : Type*) : NestedBlowupVert V 0 = V := rfl

@[simp]
lemma nestedBlowupVert_succ (V : Type*) (N : ℕ) :
    NestedBlowupVert V (N + 1) = (V × NestedBlowupVert V N) := rfl

/-- `Fintype` instance on `NestedBlowupVert V N`. -/
instance instFintypeNestedBlowupVert (V : Type*) [Fintype V] :
    (N : ℕ) → Fintype (NestedBlowupVert V N)
  | 0 => inferInstanceAs (Fintype V)
  | N + 1 =>
    let _ := instFintypeNestedBlowupVert V N
    inferInstanceAs (Fintype (V × NestedBlowupVert V N))

/-- `DecidableEq` instance on `NestedBlowupVert V N`. -/
instance instDecidableEqNestedBlowupVert (V : Type*) [DecidableEq V] :
    (N : ℕ) → DecidableEq (NestedBlowupVert V N)
  | 0 => inferInstanceAs (DecidableEq V)
  | N + 1 =>
    let _ := instDecidableEqNestedBlowupVert V N
    inferInstanceAs (DecidableEq (V × NestedBlowupVert V N))

/-- The cardinality of `NestedBlowupVert V N` is `|V| ^ (N + 1)`. -/
@[simp]
theorem card_nestedBlowupVert (V : Type*) [Fintype V] :
    ∀ N : ℕ, Fintype.card (NestedBlowupVert V N) = Fintype.card V ^ (N + 1)
  | 0 => by
    change Fintype.card V = Fintype.card V ^ 1
    exact (pow_one _).symm
  | N + 1 => by
    change Fintype.card (V × NestedBlowupVert V N) = Fintype.card V ^ (N + 1 + 1)
    rw [Fintype.card_prod, card_nestedBlowupVert V N, ← pow_succ']

/-- The level-`N` **nested blow-up graph** `nestedBlowup G N` (`G_N`):
`G_0 = G` and `G_{N+1} = G[G_N] = G.lexProd (nestedBlowup G N)`. -/
@[expose] def nestedBlowup {V : Type*} (G : SimpleGraph V) :
    (N : ℕ) → SimpleGraph (NestedBlowupVert V N)
  | 0 => G
  | N + 1 => G.lexProd (nestedBlowup G N)

/-- Base case `G_0 = G` of the nested blow-up. -/
@[simp]
lemma nestedBlowup_zero {V : Type*} (G : SimpleGraph V) :
    nestedBlowup G 0 = G := rfl

/-- Recursive step `G_{N+1} = G[G_N]` of the nested blow-up. -/
@[simp]
lemma nestedBlowup_succ {V : Type*} (G : SimpleGraph V) (N : ℕ) :
    nestedBlowup G (N + 1) = G.lexProd (nestedBlowup G N) := rfl

/-- Decidable adjacency for `nestedBlowup G N`. -/
instance instDecidableRelNestedBlowupAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ N : ℕ, DecidableRel (nestedBlowup G N).Adj
  | 0 => inferInstanceAs (DecidableRel G.Adj)
  | N + 1 =>
    let _ := instDecidableRelNestedBlowupAdj G N
    inferInstanceAs (DecidableRel (G.lexProd (nestedBlowup G N)).Adj)

/-- Counterexample at `N = 1` (`n = 4`) for `cycleGraph 4` to the informal modular edge expression
`{u + i * n^N, (v + i + j * n^N) mod n^(N+1)}`: for adjacent blobs `i = 3` and `j = 0` with
`u = 0, v = 1`, the endpoints `12` and `(1 + 3 + 0 * 4) % 16 = 4` lie in blobs `3` and `1`, which
are non-adjacent in `cycleGraph 4`. -/
theorem coord_edge_formula_typo_counterexample :
    (cycleGraph 4).Adj (3 : Fin 4) (0 : Fin 4) ∧
      ¬ (cycleGraph 4).Adj ⟨((1 + 3 + 0 * 4) % 16) / 4, by decide⟩ (3 : Fin 4) := by
  decide

end NestedBlowup

section EdgeAndNonEdgeCounting

variable {V W : Type*}

private lemma two_mul_card_edgeFinset_eq_sum_degrees {U : Type*} (G : SimpleGraph U)
    [Fintype U] [inst : Fintype G.edgeSet] [DecidableRel G.Adj] :
    2 * G.edgeFinset.card = ∑ u : U, G.degree u := by
  have h := G.sum_degrees_eq_twice_card_edges
  have hcard : @Fintype.card G.edgeSet inst = @Fintype.card G.edgeSet G.fintypeEdgeSet :=
    @Fintype.card_congr G.edgeSet G.edgeSet inst G.fintypeEdgeSet (Equiv.refl _)
  rw [edgeFinset_card, hcard, ← @edgeFinset_card U G G.fintypeEdgeSet]
  exact h.symm

private lemma degree_lexProd_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G.lexProd H).Adj] (p : V × W) :
    (G.lexProd H).degree p = Fintype.card W * G.degree p.1 + H.degree p.2 := by
  classical
  have hbij : (G.lexProd H).neighborFinset p =
      Finset.disjUnion
        ((G.neighborFinset p.1) ×ˢ (Finset.univ : Finset W))
        (({p.1} : Finset V) ×ˢ (H.neighborFinset p.2))
        (Finset.disjoint_left.mpr fun q hq1 hq2 ↦ by
          simp only [Finset.mem_product, Finset.mem_singleton, mem_neighborFinset] at hq1 hq2
          exact hq1.1.ne hq2.1.symm) := by
    ext q
    simp only [mem_neighborFinset, Finset.mem_disjUnion, Finset.mem_product, Finset.mem_univ,
      and_true, Finset.mem_singleton, lexProd_adj]
    refine ⟨fun h ↦ h.elim Or.inl fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, h2⟩,
      fun h ↦ h.elim Or.inl fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, h2⟩⟩
  rw [← card_neighborFinset_eq_degree, hbij, Finset.card_disjUnion, Finset.card_product,
    Finset.card_product, Finset.card_univ, Finset.card_singleton, one_mul, mul_comm,
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]

/-- Exact edge count of the graph composition `G.lexProd H`:
`#(G.lexProd H).edgeFinset = |W| ^ 2 * #G.edgeFinset + |V| * #H.edgeFinset`. -/
theorem card_edgeFinset_lexProd (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype V] [Fintype W] [Fintype G.edgeSet] [Fintype H.edgeSet]
    [Fintype (G.lexProd H).edgeSet] :
    (G.lexProd H).edgeFinset.card =
      Fintype.card W ^ 2 * G.edgeFinset.card + Fintype.card V * H.edgeFinset.card := by
  classical
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  let _ : DecidableRel (G.lexProd H).Adj := Classical.decRel (G.lexProd H).Adj
  have h2G := two_mul_card_edgeFinset_eq_sum_degrees G
  have h2H := two_mul_card_edgeFinset_eq_sum_degrees H
  have h2GH := two_mul_card_edgeFinset_eq_sum_degrees (G.lexProd H)
  have hsum : ∑ p : V × W, (G.lexProd H).degree p =
      Fintype.card W ^ 2 * ∑ v : V, G.degree v + Fintype.card V * ∑ w : W, H.degree w := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ v : V, ∑ w : W, (G.lexProd H).degree (v, w) =
        Fintype.card W * (Fintype.card W * G.degree v) + ∑ w : W, H.degree w := by
      intro v
      have heach : ∑ w : W, (G.lexProd H).degree (v, w) =
          ∑ w : W, (Fintype.card W * G.degree v + H.degree w) :=
        Finset.sum_congr rfl fun w _ ↦ degree_lexProd_eq (p := (v, w))
      rw [heach, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Finset.sum_congr rfl fun v _ ↦ hinner v, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring
  have hmul : 2 * (G.lexProd H).edgeFinset.card =
      2 * (Fintype.card W ^ 2 * G.edgeFinset.card + Fintype.card V * H.edgeFinset.card) := by
    calc 2 * (G.lexProd H).edgeFinset.card
        = ∑ p : V × W, (G.lexProd H).degree p := h2GH
      _ = Fintype.card W ^ 2 * ∑ v : V, G.degree v + Fintype.card V * ∑ w : W, H.degree w := hsum
      _ = Fintype.card W ^ 2 * (2 * G.edgeFinset.card) +
            Fintype.card V * (2 * H.edgeFinset.card) := by rw [h2G, h2H]
      _ = 2 * (Fintype.card W ^ 2 * G.edgeFinset.card + Fintype.card V * H.edgeFinset.card) := by
          ring
  exact Nat.eq_of_mul_eq_mul_left zero_lt_two hmul

/-- The number of non-edges $m^c(G)$ in a finite simple graph `G`: unordered pairs of distinct
non-adjacent vertices, i.e. the edge count of the complement graph `Gᶜ`. -/
noncomputable def nonEdgeCount [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical exact Gᶜ.edgeFinset.card

/-- Definitional unfolding of `nonEdgeCount`. -/
lemma nonEdgeCount_def [Fintype V] (G : SimpleGraph V) [Fintype Gᶜ.edgeSet] :
    nonEdgeCount G = Gᶜ.edgeFinset.card := by
  classical
  unfold nonEdgeCount
  congr 1
  ext e
  simp [mem_edgeFinset]

/-- Edges plus non-edges of a finite graph equal `(Fintype.card V).choose 2`. -/
theorem card_edgeFinset_add_nonEdgeCount [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeFinset.card + nonEdgeCount G = (Fintype.card V).choose 2 := by
  classical
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableRel Gᶜ.Adj := Classical.decRel Gᶜ.Adj
  rw [nonEdgeCount_def]
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeFinset, mem_edgeSet, compl_adj] at he1 he2
    exact he2.2 he1
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, compl_adj, top_adj]
    exact ⟨fun h ↦ h.elim (fun ha ↦ ha.ne) (fun hc ↦ hc.1),
      fun hne ↦ by by_cases ha : G.Adj u v <;> [exact Or.inl ha; exact Or.inr ⟨hne, ha⟩]⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_edgeFinset_top_eq_card_choose_two]

/-- Non-edge count of a finite graph equals `(Fintype.card V).choose 2 - G.edgeFinset.card`. -/
theorem nonEdgeCount_eq_choose_sub [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    nonEdgeCount G = (Fintype.card V).choose 2 - G.edgeFinset.card :=
  Nat.eq_sub_of_add_eq' (card_edgeFinset_add_nonEdgeCount G)

/-- Non-edge count of the lexicographic product `G.lexProd H` via complementation
`(G.lexProd H)ᶜ = Gᶜ.lexProd Hᶜ`. -/
theorem nonEdgeCount_lexProd [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    nonEdgeCount (G.lexProd H) =
      Fintype.card W ^ 2 * nonEdgeCount G + Fintype.card V * nonEdgeCount H := by
  classical
  have hcompl : (G.lexProd H)ᶜ = Gᶜ.lexProd Hᶜ := compl_lexProd G H
  rw [nonEdgeCount_def, nonEdgeCount_def, nonEdgeCount_def]
  have heq : (G.lexProd H)ᶜ.edgeFinset.card = (Gᶜ.lexProd Hᶜ).edgeFinset.card := by
    rw [edgeFinset_card, edgeFinset_card]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨e, he⟩ ↦ ⟨e, hcompl ▸ he⟩
        invFun := fun ⟨e, he⟩ ↦ ⟨e, hcompl.symm ▸ he⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [heq, card_edgeFinset_lexProd]

/-- Congruence of `nonEdgeCount` under graph isomorphism. -/
theorem nonEdgeCount_congr [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : nonEdgeCount G = nonEdgeCount H := by
  classical
  rw [nonEdgeCount_def, nonEdgeCount_def]
  have ec : Gᶜ ≃g Hᶜ :=
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {a b} ↦ by
        simp only [compl_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
        exact and_congr_right fun _ ↦ not_congr e.map_adj_iff }
  have hcard : @Fintype.card Gᶜ.edgeSet _ = @Fintype.card Hᶜ.edgeSet _ :=
    Fintype.card_congr ec.mapEdgeSet
  simpa only [edgeFinset_card] using hcard

end EdgeAndNonEdgeCounting

section InducedCounting

variable {V W : Type*}

/-- Number of unlabeled induced copies of `cycleGraph 4` in `G`. -/
noncomputable def inducedCycleFourCount (G : SimpleGraph V) : ℕ :=
  G.inducedSubgraphCopyCount (cycleGraph 4)

/-- Definitional unfolding of `inducedCycleFourCount`. -/
lemma inducedCycleFourCount_def (G : SimpleGraph V) :
    inducedCycleFourCount G = G.inducedSubgraphCopyCount (cycleGraph 4) := by
  unfold inducedCycleFourCount; rfl

/-- Number of induced `P_3` subgraphs (`3`-element vertex sets inducing `pathGraph 3`, i.e.,
having a center `u` adjacent to distinct non-adjacent `v, w`). -/
noncomputable def inducedPathThreeCount (G : SimpleGraph V) : ℕ :=
  G.inducedSubgraphCopyCount (pathGraph 3)

/-- Definitional unfolding of `inducedPathThreeCount`. -/
lemma inducedPathThreeCount_def (G : SimpleGraph V) :
    inducedPathThreeCount G = G.inducedSubgraphCopyCount (pathGraph 3) := by
  unfold inducedPathThreeCount; rfl

/-- Congruence of `inducedCycleFourCount` under graph isomorphism. -/
lemma inducedCycleFourCount_congr {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    inducedCycleFourCount G₁ = inducedCycleFourCount G₂ := by
  rw [inducedCycleFourCount_def, inducedCycleFourCount_def]
  exact inducedSubgraphCopyCount_congr_left e (cycleGraph 4)

/-- Congruence of `inducedPathThreeCount` under graph isomorphism. -/
lemma inducedPathThreeCount_congr {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    inducedPathThreeCount G₁ = inducedPathThreeCount G₂ := by
  rw [inducedPathThreeCount_def, inducedPathThreeCount_def]
  exact inducedSubgraphCopyCount_congr_left e (pathGraph 3)

end InducedCounting

end

end Papers.arxiv_2207_13007
