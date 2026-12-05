module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Metsch, "On the treewidth of
   generalized Kneser graphs", arXiv:2203.14036 (v1), https://arxiv.org/abs/2203.14036.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

import PaperLib.Combinatorics.SetFamily.Wilson
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Generalized Kneser Graphs and the Treewidth Upper Bound

This module formalizes under standard Lean axioms the generalized Kneser graph $K(n, k, t)$, the
Harvey–Wood star tree decomposition bound relating treewidth to maximum degree and independence
number, Wilson's independence number formula for $K(n, k, t)$, vertex degree and maximum degree
identities and binomial upper bounds, and both parts of Metsch's general upper bound on the
treewidth of $K(n, k, t)$ together with strict non-tightness below Wilson's threshold
$(t + 1)(k + 1 - t)$.

## Main declarations

* `Papers.arxiv_2203_14036.generalizedKneserGraph`,
  `Papers.arxiv_2203_14036.generalizedKneserGraph_adj_iff`,
  `Papers.arxiv_2203_14036.generalizedKneserGraph_one_eq_kneserGraph`,
  `Papers.arxiv_2203_14036.card_vertex_generalizedKneserGraph`,
  `Papers.arxiv_2203_14036.natCard_vertex_generalizedKneserGraph`,
  `Papers.arxiv_2203_14036.nonempty_vertex_generalizedKneserGraph`,
  `Papers.arxiv_2203_14036.exists_adj_generalizedKneserGraph`,
  `Papers.arxiv_2203_14036.generalizedKneserGraph_ne_bot`: the generalized Kneser graph
  $K(n, k, t)$ on $k$-element subsets of $\mathrm{Fin}\, n$, reduction to Kneser graphs at $t = 1$,
  vertex count $\binom{n}{k}$, and edge non-emptiness for $0 < t < k$ and $2k - t < n$.
* `Papers.arxiv_2203_14036.treewidth_le_max_maxDegree_sub_indepNum`: the Harvey–Wood upper bound
  $\mathrm{tw}(\Gamma) \le \max(\Delta(\Gamma), |V(\Gamma)| - \alpha(\Gamma) - 1)$ via a star tree
  decomposition centered on the complement of a maximum independent set.
* `Papers.arxiv_2203_14036.choose_sub_le_indepNum_generalizedKneserGraph`,
  `Papers.arxiv_2203_14036.indepNum_generalizedKneserGraph`,
  `Papers.arxiv_2203_14036.choose_sub_lt_indepNum_generalizedKneserGraph_of_lt`: point-pencil
  lower bound $\binom{n - t}{k - t} \le \alpha(K(n, k, t))$, Wilson's exact formula
  $\alpha(K(n, k, t)) = \binom{n - t}{k - t}$ for $n \ge (t + 1)(k + 1 - t)$, and strict inequality
  below $(t + 1)(k + 1 - t)$ via the Ahlswede–Khachatrian first family.
* `Papers.arxiv_2203_14036.choose_sub_add_mul_choose_add_sum_le_choose`,
  `Papers.arxiv_2203_14036.degree_generalizedKneserGraph`,
  `Papers.arxiv_2203_14036.maxDegree_generalizedKneserGraph`,
  `Papers.arxiv_2203_14036.maxDegree_generalizedKneserGraph_add_le`,
  `Papers.arxiv_2203_14036.maxDegree_generalizedKneserGraph_le_sub`,
  `Papers.arxiv_2203_14036.choose_sub_add_two_le_choose`: binomial sum inequality, regularity and
  maximum degree of $K(n, k, t)$, and maximum-degree deficit bounds.
* `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_le`,
  `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_lt_of_lt`,
  `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_ne_of_lt`,
  `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_le_and_lt_of_lt`: the upper bound
  $\mathrm{tw}(K(n, k, t)) \le \binom{n}{k} - \binom{n - t}{k - t} - 1$ for $0 < t < k$ and
  $2k - t < n$, and strict inequality when $n < (t + 1)(k + 1 - t)$.

## Source correspondence

Corresponds to Klaus Metsch, *On the treewidth of generalized Kneser graphs*, arXiv:2203.14036v1
(`main.tex`):

* Section 1, lines 55–66: definition of $K(n, k, t)$, specialization $K(n, k, 1) = K(n, k)$, vertex
  count $\binom{n}{k}$, and edge non-emptiness for $n > 2k - t$ (`generalizedKneserGraph`,
  `generalizedKneserGraph_one_eq_kneserGraph`, `card_vertex_generalizedKneserGraph`,
  `natCard_vertex_generalizedKneserGraph`, `nonempty_vertex_generalizedKneserGraph`,
  `exists_adj_generalizedKneserGraph`, `generalizedKneserGraph_ne_bot`).
* Section 2, lines 121–127, equation : Harvey–Wood star tree
  decomposition inequality (`treewidth_le_max_maxDegree_sub_indepNum`).
* Section 2, lines 129 and 180–186, Result : point-pencil lower bound, Wilson's
  exact independence number, and strict exceedance below threshold
  (`choose_sub_le_indepNum_generalizedKneserGraph`, `indepNum_generalizedKneserGraph`,
  `choose_sub_lt_indepNum_generalizedKneserGraph_of_lt`).
* Section 2, lines 132–153, unlabeled Lemma and Corollary : binomial sum bound
  and maximum degree comparison (`choose_sub_add_mul_choose_add_sum_le_choose`,
  `degree_generalizedKneserGraph`, `maxDegree_generalizedKneserGraph`,
  `maxDegree_generalizedKneserGraph_add_le`, `maxDegree_generalizedKneserGraph_le_sub`,
  `choose_sub_add_two_le_choose`).
* Section 1, Theorem  (lines 80–86) and Section 2, Proposition
   (lines 157–171): treewidth upper bound and non-tightness below
  $(t + 1)(k + 1 - t)$ (`treewidth_generalizedKneserGraph_le`,
  `treewidth_generalizedKneserGraph_lt_of_lt`, `treewidth_generalizedKneserGraph_ne_of_lt`,
  `treewidth_generalizedKneserGraph_le_and_lt_of_lt`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_14036

/-! ### 1. Generalized Kneser graphs -/

/-- The **generalized Kneser graph** $K(n, k, t)$ on the $k$-element subsets of $\mathrm{Fin}\, n$:
two distinct $k$-subsets $K$ and $K'$ are adjacent if and only if $|K \cap K'| < t$. -/
@[expose]
def generalizedKneserGraph (n k t : ℕ) : SimpleGraph {s : Finset (Fin n) // s.card = k} where
  Adj K K' := K ≠ K' ∧ (K.1 ∩ K'.1).card < t
  symm.symm := by
    intro K K' ⟨hne, hlt⟩
    exact ⟨hne.symm, by rwa [Finset.inter_comm]⟩
  loopless := by
    refine ⟨fun K h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `generalizedKneserGraph`. -/
theorem generalizedKneserGraph_def (n k t : ℕ) :
    (generalizedKneserGraph n k t).Adj = fun K K' ↦ K ≠ K' ∧ (K.1 ∩ K'.1).card < t :=
  rfl

/-- Characterization of adjacency in `generalizedKneserGraph`. -/
@[simp, grind =]
theorem generalizedKneserGraph_adj (n k t : ℕ) (K K' : {s : Finset (Fin n) // s.card = k}) :
    (generalizedKneserGraph n k t).Adj K K' ↔ K ≠ K' ∧ (K.1 ∩ K'.1).card < t :=
  Iff.rfl

/-- Whenever $t \le k$, adjacency in $K(n, k, t)$ is equivalent to $|K \cap K'| < t$ without a
separate distinctness guard. -/
theorem generalizedKneserGraph_adj_iff {n k t : ℕ} (htk : t ≤ k)
    (K K' : {s : Finset (Fin n) // s.card = k}) :
    (generalizedKneserGraph n k t).Adj K K' ↔ (K.1 ∩ K'.1).card < t := by
  rw [generalizedKneserGraph_adj]
  refine ⟨fun h ↦ h.2, fun hlt ↦ ⟨fun heq ↦ ?_, hlt⟩⟩
  rw [heq, Finset.inter_self, K'.2] at hlt
  exact not_lt_of_ge htk hlt

/-- Decidable adjacency relation on `generalizedKneserGraph n k t`. -/
instance instDecidableRelGeneralizedKneserGraphAdj (n k t : ℕ) :
    DecidableRel (generalizedKneserGraph n k t).Adj :=
  fun K K' ↦ inferInstanceAs (Decidable (K ≠ K' ∧ (K.1 ∩ K'.1).card < t))

/-- At $t = 0$, the generalized Kneser graph $K(n, k, 0)$ has no edges. -/
@[simp, grind =]
theorem generalizedKneserGraph_zero (n k : ℕ) : generalizedKneserGraph n k 0 = ⊥ := by
  ext K K'
  simp

/-- At $t = 1$, $K(n, k, 1)$ coincides with the classical Kneser graph on $\mathrm{Fin}\, n$. -/
@[simp, grind =]
theorem generalizedKneserGraph_one_eq_kneserGraph (n k : ℕ) :
    generalizedKneserGraph n k 1 = SimpleGraph.kneserGraph (Fin n) k := by
  ext K K'
  rw [generalizedKneserGraph_adj, SimpleGraph.kneserGraph_adj, Nat.lt_one_iff,
    Finset.card_eq_zero, Finset.disjoint_iff_inter_eq_empty]

/-- The vertex type of $K(n, k, t)$ has cardinality $\binom{n}{k}$. -/
theorem card_vertex_generalizedKneserGraph (n k : ℕ) :
    Fintype.card {s : Finset (Fin n) // s.card = k} = n.choose k := by
  rw [SimpleGraph.card_finset_card_eq, Fintype.card_fin]

/-- The `Nat.card` of the vertex type of $K(n, k, t)$ equals $\binom{n}{k}$. -/
theorem natCard_vertex_generalizedKneserGraph (n k : ℕ) :
    Nat.card {s : Finset (Fin n) // s.card = k} = n.choose k := by
  rw [Nat.card_eq_fintype_card, card_vertex_generalizedKneserGraph]

/-- Whenever $k \le n$, the vertex type of $K(n, k, t)$ is nonempty. -/
theorem nonempty_vertex_generalizedKneserGraph {n k : ℕ} (hkn : k ≤ n) :
    Nonempty {s : Finset (Fin n) // s.card = k} :=
  Fintype.card_pos_iff.mp (by rw [card_vertex_generalizedKneserGraph]; exact Nat.choose_pos hkn)

/-- When $n \le 2k - t$, no two $k$-subsets of $\mathrm{Fin}\, n$ can intersect in fewer than $t$
elements, so $K(n, k, t)$ has no edges. -/
theorem generalizedKneserGraph_eq_bot_of_le {n k t : ℕ} (hn : n ≤ 2 * k - t) :
    generalizedKneserGraph n k t = ⊥ := by
  ext K K'
  simp only [generalizedKneserGraph_adj, SimpleGraph.bot_adj, iff_false, not_and]
  intro hne hlt
  have hunion : (K.1 ∪ K'.1).card ≤ n := by
    simpa [Fintype.card_fin] using (K.1 ∪ K'.1).card_le_univ
  have hsum : (K.1 ∪ K'.1).card + (K.1 ∩ K'.1).card = 2 * k := by
    rw [Finset.card_union_add_card_inter, K.2, K'.2, two_mul]
  rcases le_or_gt t (2 * k) with htk2 | htk2
  · omega
  · have hn0 : n = 0 := by omega
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · exact hne (Subtype.ext ((Finset.card_eq_zero.mp (K.2.trans hk0)).trans
        (Finset.card_eq_zero.mp (K'.2.trans hk0)).symm))
    · have hK : K.1.card ≤ n := by simpa [Fintype.card_fin] using K.1.card_le_univ
      omega

/-- For $0 < t < k$ and $2k - t < n$, the generalized Kneser graph $K(n, k, t)$ has at least one
pair of adjacent vertices (constructed as two $k$-subsets sharing exactly $t - 1$ elements). -/
theorem exists_adj_generalizedKneserGraph {n k t : ℕ} (ht : 0 < t) (htk : t < k)
    (hn : 2 * k - t < n) :
    ∃ K K' : {s : Finset (Fin n) // s.card = k}, (generalizedKneserGraph n k t).Adj K K' := by
  let U : Finset (Fin n) := Finset.univ
  have hU : U.card = n := by simp [U]
  obtain ⟨I, hIU, hIcard⟩ := Finset.exists_subset_card_eq (s := U) (by omega : t - 1 ≤ U.card)
  have hUI : (U \ I).card = n - (t - 1) := by rw [Finset.card_sdiff_of_subset hIU, hU, hIcard]
  obtain ⟨A, hAUI, hAcard⟩ := Finset.exists_subset_card_eq (s := U \ I)
    (by omega : k - (t - 1) ≤ (U \ I).card)
  have hUIA : ((U \ I) \ A).card = n - (t - 1) - (k - (t - 1)) := by
    rw [Finset.card_sdiff_of_subset hAUI, hUI, hAcard]
  obtain ⟨B, hBUIA, hBcard⟩ := Finset.exists_subset_card_eq (s := (U \ I) \ A)
    (by omega : k - (t - 1) ≤ ((U \ I) \ A).card)
  have hdisjIA : Disjoint I A := disjoint_sdiff_self_right.mono_right hAUI
  have hdisjIB : Disjoint I B :=
    disjoint_sdiff_self_right.mono_right (hBUIA.trans Finset.sdiff_subset)
  have hdisjAB : Disjoint A B := disjoint_sdiff_self_right.mono_right hBUIA
  have hKcard : (I ∪ A).card = k := by
    rw [Finset.card_union_of_disjoint hdisjIA, hIcard, hAcard]; omega
  have hK'card : (I ∪ B).card = k := by
    rw [Finset.card_union_of_disjoint hdisjIB, hIcard, hBcard]; omega
  refine ⟨⟨I ∪ A, hKcard⟩, ⟨I ∪ B, hK'card⟩,
    (generalizedKneserGraph_adj_iff htk.le _ _).mpr ?_⟩
  have hinter : (I ∪ A) ∩ (I ∪ B) = I := by
    rw [← Finset.union_inter_distrib_left, Finset.disjoint_iff_inter_eq_empty.mp hdisjAB,
      Finset.union_empty]
  change ((I ∪ A) ∩ (I ∪ B)).card < t
  rw [hinter, hIcard]
  exact Nat.sub_lt ht Nat.one_pos

/-- For $0 < t < k$ and $2k - t < n$, the generalized Kneser graph $K(n, k, t)$ is not the empty
(edgeless) graph $\bot$. -/
theorem generalizedKneserGraph_ne_bot {n k t : ℕ} (ht : 0 < t) (htk : t < k)
    (hn : 2 * k - t < n) :
    generalizedKneserGraph n k t ≠ ⊥ := by
  intro hbot
  obtain ⟨K, K', hadj⟩ := exists_adj_generalizedKneserGraph ht htk hn
  rw [hbot] at hadj
  exact hadj

/-- Exact characterization of edge non-emptiness: when $0 < t < k$, $K(n, k, t) \ne \bot$ if and
only if $2k - t < n$. -/
theorem generalizedKneserGraph_ne_bot_iff {n k t : ℕ} (ht : 0 < t) (htk : t < k) :
    generalizedKneserGraph n k t ≠ ⊥ ↔ 2 * k - t < n :=
  ⟨fun hne ↦ not_le.mp fun hle ↦ hne (generalizedKneserGraph_eq_bot_of_le hle),
    generalizedKneserGraph_ne_bot ht htk⟩

/-- Concrete adjacency and non-adjacency witnesses in $K(5, 3, 2)$: `{0, 1, 2}` is adjacent to
`{0, 3, 4}` (intersection `{0}` of size $1 < 2$) and non-adjacent to `{0, 1, 3}` (intersection
`{0, 1}` of size $2 \ge 2$). -/
theorem adj_and_not_adj_generalizedKneserGraph_five_three_two :
    let K₁ : {s : Finset (Fin 5) // s.card = 3} := ⟨{0, 1, 2}, by decide⟩
    let K₂ : {s : Finset (Fin 5) // s.card = 3} := ⟨{0, 3, 4}, by decide⟩
    let K₃ : {s : Finset (Fin 5) // s.card = 3} := ⟨{0, 1, 3}, by decide⟩
    K₁ ≠ K₃ ∧ (generalizedKneserGraph 5 3 2).Adj K₁ K₂ ∧
      ¬ (generalizedKneserGraph 5 3 2).Adj K₁ K₃ := by
  decide

/-! ### 2. Harvey–Wood star tree decomposition upper bound -/

/-- Internal star graph on `Option α` with center `none` adjacent to every leaf `some a`. -/
private def starGraph (α : Type*) : SimpleGraph (Option α) where
  Adj
    | none, some _ => True
    | some _, none => True
    | _, _ => False
  symm.symm
    | none, some _ => fun _ ↦ trivial
    | some _, none => fun _ ↦ trivial
    | none, none => id
    | some _, some _ => id
  loopless := ⟨fun | none => id | some _ => id⟩

private lemma starGraph_isTree (α : Type*) : (starGraph α).IsTree where
  preconnected := by
    have hnone : ∀ x : Option α, (starGraph α).Reachable none x
      | none => SimpleGraph.Reachable.refl none
      | some a => SimpleGraph.Adj.reachable (by trivial : (starGraph α).Adj none (some a))
    exact fun x y ↦ (hnone x).symm.trans (hnone y)
  nonempty := ⟨none⟩
  isAcyclic := by
    intro v c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hnodup : c.edges.Nodup := hc.edges_nodup
    cases v with
    | none =>
      rcases c with _ | ⟨h1, _ | ⟨h2, c2⟩⟩
      · simp at hlen
      · simp at hlen
      · rename_i u1 u2
        cases u1 with
        | none => exact h1
        | some a =>
          cases u2 with
          | some _ => exact h2
          | none =>
            simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnodup
            exact hnodup.1 (Or.inl Sym2.eq_swap)
    | some a0 =>
      rcases c with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, c3⟩⟩⟩
      · simp at hlen
      · simp at hlen
      · simp at hlen
      · rename_i u1 u2 u3
        cases u1 with
        | some _ => exact h1
        | none =>
          cases u2 with
          | none => exact h2
          | some b =>
            cases u3 with
            | some _ => exact h3
            | none =>
              simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnodup
              exact hnodup.2.1 (Or.inl Sym2.eq_swap)

/-- **Harvey–Wood treewidth upper bound**: every finite simple graph $G$ satisfies
$\mathrm{tw}(G) \le \max(\Delta(G), |V(G)| - \alpha(G) - 1)$, realized by the star tree
decomposition whose center bag is the complement of a maximum independent set $A$ and whose leaf
bags are the closed neighborhoods $\{a\} \cup N_G(a)$ for $a \in A$. -/
theorem treewidth_le_max_maxDegree_sub_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.treewidth ≤ max G.maxDegree (Fintype.card V - G.indepNum - 1) := by
  classical
  obtain ⟨A, hA⟩ := G.exists_isNIndepSet_indepNum
  let B : Option {a : V // a ∈ A} → Set V
    | none => (A : Set V)ᶜ
    | some a => insert a.1 (G.neighborSet a.1)
  let w : ℕ := max G.maxDegree (Fintype.card V - G.indepNum - 1)
  have hTD : G.IsTreeDecomposition (starGraph {a : V // a ∈ A}) B := by
    refine ⟨starGraph_isTree _, ?_, ?_, ?_⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hv : v ∈ A
      · exact ⟨some ⟨v, hv⟩, Set.mem_insert v _⟩
      · exact ⟨none, hv⟩
    · intro u v hadj
      by_cases hu : u ∈ A
      · exact ⟨some ⟨u, hu⟩, Set.mem_insert u _, Set.mem_insert_of_mem u hadj⟩
      · by_cases hv : v ∈ A
        · exact ⟨some ⟨v, hv⟩, Set.mem_insert_of_mem v hadj.symm, Set.mem_insert v _⟩
        · exact ⟨none, hu, hv⟩
    · intro v ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
      by_cases hv : v ∈ A
      · have heq : ∀ {t : Option {a : V // a ∈ A}}, v ∈ B t → t = some ⟨v, hv⟩
          | none, ht => False.elim (ht hv)
          | some a, ht => by
            rcases Set.mem_insert_iff.mp ht with rfl | hadj
            · rfl
            · exact False.elim (hA.isIndepSet a.2 hv (G.ne_of_adj hadj) hadj)
        have h12 : (⟨t₁, ht₁⟩ : {t | v ∈ B t}) = ⟨t₂, ht₂⟩ :=
          Subtype.ext ((heq ht₁).trans (heq ht₂).symm)
        rw [h12]
      · have hc : v ∈ B none := hv
        have hreach : ∀ x : {t | v ∈ B t},
            ((starGraph {a : V // a ∈ A}).induce {t | v ∈ B t}).Reachable ⟨none, hc⟩ x := by
          rintro ⟨none | a, hx⟩
          · exact SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable (by trivial)
        exact (hreach ⟨t₁, ht₁⟩).symm.trans (hreach ⟨t₂, ht₂⟩)
  have hbags : ∀ t : Option {a : V // a ∈ A}, (B t).Finite ∧ (B t).ncard ≤ w + 1 := by
    rintro (none | a)
    · refine ⟨Set.toFinite _, ?_⟩
      have hBnone : B none = ((Aᶜ : Finset V) : Set V) := (Finset.coe_compl A).symm
      rw [hBnone, Set.ncard_coe_finset, Finset.card_compl, hA.card_eq]
      have hle : Fintype.card V - G.indepNum - 1 ≤ w := le_max_right _ _
      omega
    · refine ⟨Set.toFinite _, ?_⟩
      have hBsome : B (some a) = ((insert a.1 (G.neighborFinset a.1) : Finset V) : Set V) := by
        simp [B]
      rw [hBsome, Set.ncard_coe_finset,
        Finset.card_insert_of_notMem (G.notMem_neighborFinset_self a.1),
        G.card_neighborFinset_eq_degree]
      exact Nat.succ_le_succ ((G.degree_le_maxDegree a.1).trans (le_max_left _ _))
  exact G.treewidth_le_iff.mpr (SimpleGraph.HasTreewidthLe.of_finite ⟨hTD, hbags⟩)

/-! ### 3. Point-pencil lower bound and Wilson's independence number formula -/

/-- **Point-pencil lower bound**: for $t \le k \le n$, the $k$-subsets of $\mathrm{Fin}\, n$
containing a fixed $t$-subset form an independent set of size $\binom{n - t}{k - t}$ in
$K(n, k, t)$. -/
theorem choose_sub_le_indepNum_generalizedKneserGraph {n k t : ℕ} (htk : t ≤ k) (hkn : k ≤ n) :
    (n - t).choose (k - t) ≤ (generalizedKneserGraph n k t).indepNum := by
  have htn : t ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact htk.trans hkn
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq htn
  let 𝒮 : Finset (Finset (Fin n)) := Finset.trivialIntersectingStar T k
  let emb : {F // F ∈ 𝒮} ↪ {s : Finset (Fin n) // s.card = k} :=
    ⟨fun F ↦ ⟨F.1, Finset.sized_trivialIntersectingStar T k F.2⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let I : Finset {s : Finset (Fin n) // s.card = k} := 𝒮.attach.map emb
  have hind : (generalizedKneserGraph n k t).IsIndepSet
      (I : Set {s : Finset (Fin n) // s.card = k}) := by
    intro K hK K' hK' _ hadj
    obtain ⟨F, -, rfl⟩ := Finset.mem_map.mp hK
    obtain ⟨F', -, rfl⟩ := Finset.mem_map.mp hK'
    have hge : T.card ≤ (F.1 ∩ F'.1).card :=
      Finset.isTIntersecting_trivialIntersectingStar T k F.2 F'.2
    rw [hT] at hge
    exact not_lt_of_ge hge hadj.2
  have hcard : I.card = (n - t).choose (k - t) := by
    rw [Finset.card_map, Finset.card_attach, Finset.card_trivialIntersectingStar hT htk,
      Fintype.card_fin]
  rw [← hcard]
  exact hind.card_le_indepNum

/-- When $1 \le t < k$ and $(t + 1)(k + 1 - t) \le n$, Wilson's threshold implies $2k \le n$. -/
theorem two_mul_le_of_threshold {n k t : ℕ} (ht : 1 ≤ t) (htk : t < k)
    (hn : (t + 1) * (k + 1 - t) ≤ n) :
    2 * k ≤ n := by
  have hident : (t - 1) * (k - t - 1) + 2 * k = (t + 1) * (k + 1 - t) := by
    zify [ht, htk.le, Nat.sub_pos_of_lt htk, htk.le.trans (Nat.le_succ k)]
    ring
  exact (Nat.le_add_left (2 * k) _).trans (hident.trans_le hn)

/-- **Wilson's theorem for generalized Kneser graphs**: for $1 \le t < k$ and
$(t + 1)(k + 1 - t) \le n$, the independence number of $K(n, k, t)$ is $\binom{n - t}{k - t}$. -/
theorem indepNum_generalizedKneserGraph {n k t : ℕ} (ht : 1 ≤ t) (htk : t < k)
    (hn : (t + 1) * (k + 1 - t) ≤ n) :
    (generalizedKneserGraph n k t).indepNum = (n - t).choose (k - t) := by
  have hkn : k ≤ n :=
    (Nat.le_mul_of_pos_left k zero_lt_two).trans (two_mul_le_of_threshold ht htk hn)
  refine le_antisymm ?_ (choose_sub_le_indepNum_generalizedKneserGraph htk.le hkn)
  obtain ⟨s, hs⟩ := (generalizedKneserGraph n k t).exists_isNIndepSet_indepNum
  let ℱ : Finset (Finset (Fin n)) := s.map ⟨Subtype.val, Subtype.val_injective⟩
  have hsz : (ℱ : Set (Finset (Fin n))).Sized k := by
    intro F hF
    obtain ⟨K, -, rfl⟩ := Finset.mem_map.mp hF
    exact K.2
  have hint : (ℱ : Set (Finset (Fin n))).IsTIntersecting t := by
    intro A hA B hB
    obtain ⟨K, hK, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨K', hK', rfl⟩ := Finset.mem_map.mp hB
    change t ≤ (K.1 ∩ K'.1).card
    by_cases heq : K = K'
    · rw [heq, Finset.inter_self, K'.2]
      exact htk.le
    · by_contra hlt
      exact hs.isIndepSet hK hK' heq ⟨heq, Nat.lt_of_not_ge hlt⟩
  have hn' : (t + 1) * (k - t + 1) ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin, ← Nat.sub_add_comm htk.le]
    exact hn
  have hle := Finset.card_le_choose_sub_of_sized_isTIntersecting htk.le hn' hsz hint
  rwa [Finset.card_map, hs.card_eq, Fintype.card_fin] at hle

/-- Below Wilson's threshold ($n < (t + 1)(k + 1 - t)$ with $t < k$ and $2k - t < n$), the
Ahlswede–Khachatrian family of $k$-subsets meeting a fixed $(t + 2)$-subset in at least $t + 1$
elements witnesses $\binom{n - t}{k - t} < \alpha(K(n, k, t))$. -/
theorem choose_sub_lt_indepNum_generalizedKneserGraph_of_lt {n k t : ℕ} (htk : t < k)
    (hn : 2 * k - t < n) (hlt : n < (t + 1) * (k + 1 - t)) :
    (n - t).choose (k - t) < (generalizedKneserGraph n k t).indepNum := by
  have ht2 : t + 2 ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hkn : k < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨X, -, hX⟩ := Finset.exists_subset_card_eq ht2
  let ℱ : Finset (Finset (Fin n)) := Finset.akFirstFamily X t k
  let emb : {F // F ∈ ℱ} ↪ {s : Finset (Fin n) // s.card = k} :=
    ⟨fun F ↦ ⟨F.1, Finset.sized_akFirstFamily X t k F.2⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let I : Finset {s : Finset (Fin n) // s.card = k} := ℱ.attach.map emb
  have hind : (generalizedKneserGraph n k t).IsIndepSet
      (I : Set {s : Finset (Fin n) // s.card = k}) := by
    intro K hK K' hK' _ hadj
    obtain ⟨F, -, rfl⟩ := Finset.mem_map.mp hK
    obtain ⟨F', -, rfl⟩ := Finset.mem_map.mp hK'
    exact not_lt_of_ge (Finset.isTIntersecting_akFirstFamily hX.le k F.2 F'.2) hadj.2
  have hgt : (n - t).choose (k - t) < ℱ.card := by
    have hiff := Finset.choose_sub_lt_card_akFirstFamily_iff htk hkn hX
    rw [Fintype.card_fin, ← Nat.sub_add_comm htk.le] at hiff
    exact hiff.mpr hlt
  have hIcard : I.card = ℱ.card := by
    rw [Finset.card_map, Finset.card_attach]
  exact hgt.trans_le (hIcard ▸ hind.card_le_indepNum)

/-! ### 4. Binomial sum inequality, vertex degree, and maximum degree bounds -/

/-- For $0 < t \le k$, $1 + (k - t)t \le \binom{k}{t}$. -/
private lemma one_add_sub_mul_le_choose {k t : ℕ} (ht : 0 < t) (htk : t ≤ k) :
    1 + (k - t) * t ≤ k.choose t := by
  have hk_eq : t + (k - t) = k := Nat.add_sub_of_le htk
  have hvand : k.choose t = ∑ a ∈ Finset.range (t + 1), t.choose a * (k - t).choose (t - a) := by
    conv_lhs => rw [← hk_eq]
    rw [Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ t.choose a * (k - t).choose b),
      Nat.succ_eq_add_one]
  have hsub : ({t, t - 1} : Finset ℕ) ⊆ Finset.range (t + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    rcases hx with hx | hx <;> rw [hx]
    · exact Nat.lt_succ_self t
    · exact (Nat.sub_lt ht Nat.one_pos).trans (Nat.lt_succ_self t)
  have hne : t ≠ t - 1 := (Nat.sub_lt ht Nat.one_pos).ne'
  have hpair := Finset.sum_le_sum_of_subset (f := fun a ↦ t.choose a * (k - t).choose (t - a)) hsub
  rw [Finset.sum_pair hne, Nat.choose_self, Nat.sub_self, Nat.choose_zero_right, mul_one,
    ← Nat.choose_symm (Nat.sub_le t 1), Nat.sub_sub_self ht, Nat.choose_one_right,
    Nat.choose_one_right, mul_comm t (k - t), ← hvand] at hpair
  exact hpair

/-- For $t \le k$ and any $m \in \mathbb{N}$, $\binom{k - t}{m} \le \binom{k}{t + m}$. -/
private lemma choose_sub_le_choose_add {k t : ℕ} (htk : t ≤ k) (m : ℕ) :
    (k - t).choose m ≤ k.choose (t + m) := by
  have hk_eq : t + (k - t) = k := Nat.add_sub_of_le htk
  conv_rhs => rw [← hk_eq, Nat.add_choose_eq]
  have hmem : (t, m) ∈ Finset.antidiagonal (t + m) := Finset.mem_antidiagonal.mpr rfl
  have hle := Finset.single_le_sum
    (f := fun p : ℕ × ℕ ↦ t.choose p.1 * (k - t).choose p.2)
    (fun _ _ ↦ Nat.zero_le _) hmem
  simpa using hle

/-- **Binomial sum inequality**: for $0 < t \le k < n$,
$\binom{n - t}{k - t} + (k - t)t\binom{n - k}{k - t} +
\sum_{i = 0}^{t - 1} \binom{k}{i}\binom{n - k}{k - i} \le \binom{n}{k}$. -/
theorem choose_sub_add_mul_choose_add_sum_le_choose {n k t : ℕ} (ht : 0 < t) (htk : t ≤ k)
    (hkn : k < n) :
    (n - t).choose (k - t) + (k - t) * t * (n - k).choose (k - t) +
      ∑ i ∈ Finset.range t, k.choose i * (n - k).choose (k - i) ≤ n.choose k := by
  have hkn_le : k ≤ n := hkn.le
  have hn_eq : k + (n - k) = n := Nat.add_sub_of_le hkn_le
  have hnt_eq : (k - t) + (n - k) = n - t := by omega
  have hk1_eq : t + (k - t + 1) = k + 1 := by omega
  have hrhs : n.choose k = (∑ i ∈ Finset.range t, k.choose i * (n - k).choose (k - i)) +
      ∑ j ∈ Finset.range (k - t + 1), k.choose (t + j) * (n - k).choose (k - t - j) := by
    conv_lhs => rw [← hn_eq]
    rw [Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i b ↦ k.choose i * (n - k).choose b),
      Nat.succ_eq_add_one, ← hk1_eq, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.sub_add_eq]
  have hlhs1 : (n - t).choose (k - t) =
      ∑ j ∈ Finset.range (k - t + 1), (k - t).choose j * (n - k).choose (k - t - j) := by
    conv_lhs => rw [← hnt_eq]
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j b ↦ (k - t).choose j * (n - k).choose b), Nat.succ_eq_add_one]
  rw [hrhs, hlhs1, Finset.sum_range_succ' _ (k - t), Finset.sum_range_succ' _ (k - t),
    Nat.choose_zero_right, one_mul, Nat.sub_zero, add_zero]
  have htail : ∑ m ∈ Finset.range (k - t),
      (k - t).choose (m + 1) * (n - k).choose (k - t - (m + 1)) ≤
      ∑ m ∈ Finset.range (k - t),
        k.choose (t + (m + 1)) * (n - k).choose (k - t - (m + 1)) :=
    Finset.sum_le_sum fun m _ ↦ Nat.mul_le_mul_right _ (choose_sub_le_choose_add htk (m + 1))
  have hhead : (1 + (k - t) * t) * (n - k).choose (k - t) ≤
      k.choose t * (n - k).choose (k - t) :=
    Nat.mul_le_mul_right _ (one_add_sub_mul_le_choose ht htk)
  have hcomb : (∑ m ∈ Finset.range (k - t),
      (k - t).choose (m + 1) * (n - k).choose (k - t - (m + 1)) + (n - k).choose (k - t)) +
      (k - t) * t * (n - k).choose (k - t) =
      (∑ m ∈ Finset.range (k - t),
        (k - t).choose (m + 1) * (n - k).choose (k - t - (m + 1))) +
        (1 + (k - t) * t) * (n - k).choose (k - t) := by
    ring
  rw [hcomb, add_comm _ (∑ i ∈ Finset.range t, k.choose i * (n - k).choose (k - i))]
  exact Nat.add_le_add_left (Nat.add_le_add htail hhead) _

/-- Count of $k$-subsets of $\mathrm{Fin}\, n$ meeting a fixed $k$-subset $K$ in exactly $i \le k$
elements. -/
private lemma card_powersetCard_inter_eq {n k i : ℕ} (hik : i ≤ k) (K : Finset (Fin n))
    (hK : K.card = k) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun F ↦ (K ∩ F).card = i)).card =
      k.choose i * (n - k).choose (k - i) := by
  have hbij :
      (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun F ↦ (K ∩ F).card = i)).card =
        (K.powersetCard i ×ˢ (Finset.univ \ K).powersetCard (k - i)).card := by
    refine Finset.card_bij (fun F _ ↦ (K ∩ F, F \ K)) ?_ ?_ ?_
    · intro F hF
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hF
      have hsd : (F \ K).card + (F ∩ K).card = F.card := Finset.card_sdiff_add_card_inter F K
      rw [Finset.inter_comm F K, hF.2, hF.1] at hsd
      rw [Finset.mem_product]
      exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hF.2⟩,
        Finset.mem_powersetCard.mpr
          ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ F) (Finset.Subset.refl K),
            by dsimp only; omega⟩⟩
    · intro F₁ _ F₂ _ h
      have hsplit (F : Finset (Fin n)) : F = (K ∩ F) ∪ (F \ K) := by
        ext x
        by_cases hx : x ∈ K <;> simp [hx]
      rw [hsplit F₁, hsplit F₂, (Prod.mk.injEq ..).mp h |>.1, (Prod.mk.injEq ..).mp h |>.2]
    · rintro ⟨A, B⟩ hp
      simp only [Finset.mem_product, Finset.mem_powersetCard] at hp
      have hdisj : Disjoint A B := disjoint_sdiff_self_right.mono hp.1.1 hp.2.1
      have hdisjKB : Disjoint K B := disjoint_sdiff_self_right.mono_right hp.2.1
      have hinter : K ∩ (A ∪ B) = A := by
        rw [Finset.inter_union_distrib_left, Finset.inter_eq_right.mpr hp.1.1,
          Finset.disjoint_iff_inter_eq_empty.mp hdisjKB, Finset.union_empty]
      have hsdiff : (A ∪ B) \ K = B := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨hx, hxK⟩ ↦ hx.elim (fun hxA ↦ False.elim (hxK (hp.1.1 hxA))) id,
          fun hxB ↦ ⟨Or.inr hxB, (Finset.mem_sdiff.mp (hp.2.1 hxB)).2⟩⟩
      refine ⟨A ∪ B, ?_, Prod.ext hinter hsdiff⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      rw [Finset.card_union_of_disjoint hdisj, hp.1.2, hp.2.2, hinter, hp.1.2,
        Nat.add_sub_of_le hik]
      exact ⟨rfl, rfl⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hK,
    Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ, Fintype.card_fin, hK]

/-- Every vertex $K$ of $K(n, k, t)$ ($t \le k$) has degree
$\sum_{i = 0}^{t - 1} \binom{k}{i}\binom{n - k}{k - i}$. -/
theorem degree_generalizedKneserGraph {n k t : ℕ} (htk : t ≤ k)
    (K : {s : Finset (Fin n) // s.card = k}) :
    (generalizedKneserGraph n k t).degree K =
      ∑ i ∈ Finset.range t, k.choose i * (n - k).choose (k - i) := by
  rw [← (generalizedKneserGraph n k t).card_neighborFinset_eq_degree K]
  have hbij : ((generalizedKneserGraph n k t).neighborFinset K).card =
      (((Finset.univ : Finset (Fin n)).powersetCard k).filter
        (fun F ↦ (K.1 ∩ F).card < t)).card := by
    refine Finset.card_bij (fun K' _ ↦ K'.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro K' hK'
      rw [SimpleGraph.mem_neighborFinset, generalizedKneserGraph_adj_iff htk] at hK'
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, K'.2⟩, hK'⟩
    · intro F hF
      rcases Finset.mem_filter.mp hF with ⟨hFcard, hlt⟩
      refine ⟨⟨F, (Finset.mem_powersetCard.mp hFcard).2⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset, generalizedKneserGraph_adj_iff htk]
      exact hlt
  have hpart : ((Finset.univ : Finset (Fin n)).powersetCard k).filter
      (fun F ↦ (K.1 ∩ F).card < t) =
      (Finset.range t).biUnion (fun i ↦
        ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun F ↦ (K.1 ∩ F).card = i)) := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨fun ⟨hFk, hlt⟩ ↦ ⟨(K.1 ∩ F).card, hlt, hFk, rfl⟩,
      fun ⟨i, hi, hFk, heq⟩ ↦ ⟨hFk, heq ▸ hi⟩⟩
  have hdisj : Set.PairwiseDisjoint ((Finset.range t : Finset ℕ) : Set ℕ) (fun i ↦
      ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun F ↦ (K.1 ∩ F).card = i)) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun F hFi hFj ↦ hij ?_
    exact (Finset.mem_filter.mp hFi).2.symm.trans (Finset.mem_filter.mp hFj).2
  rw [hbij, hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact card_powersetCard_inter_eq ((Finset.mem_range.mp hi).le.trans htk) K.1 K.2

/-- For $t \le k$, the generalized Kneser graph $K(n, k, t)$ is regular of degree
$\sum_{i = 0}^{t - 1} \binom{k}{i}\binom{n - k}{k - i}$. -/
theorem isRegularOfDegree_generalizedKneserGraph {n k t : ℕ} (htk : t ≤ k) :
    (generalizedKneserGraph n k t).IsRegularOfDegree
      (∑ i ∈ Finset.range t, k.choose i * (n - k).choose (k - i)) :=
  fun K ↦ degree_generalizedKneserGraph htk K

/-- For $t \le k \le n$, the maximum degree of $K(n, k, t)$ equals
$\sum_{i = 0}^{t - 1} \binom{k}{i}\binom{n - k}{k - i}$. -/
theorem maxDegree_generalizedKneserGraph {n k t : ℕ} (htk : t ≤ k) (hkn : k ≤ n) :
    (generalizedKneserGraph n k t).maxDegree =
      ∑ i ∈ Finset.range t, k.choose i * (n - k).choose (k - i) := by
  have : Nonempty {s : Finset (Fin n) // s.card = k} := nonempty_vertex_generalizedKneserGraph hkn
  exact (isRegularOfDegree_generalizedKneserGraph htk).maxDegree_eq

/-- Additive maximum-degree bound for $K(n, k, t)$ ($0 < t < k$, $2k - t < n$):
$\Delta(K(n, k, t)) + \binom{n - t}{k - t} + (k - t)t\binom{n - k}{k - t} \le
|V(K(n, k, t))|$. -/
theorem maxDegree_generalizedKneserGraph_add_le {n k t : ℕ} (ht : 0 < t) (htk : t < k)
    (hn : 2 * k - t < n) :
    (generalizedKneserGraph n k t).maxDegree + (n - t).choose (k - t) +
      (k - t) * t * (n - k).choose (k - t) ≤
      Fintype.card {s : Finset (Fin n) // s.card = k} := by
  have hkn : k < n :=
    (Nat.le_sub_of_add_le (by rw [two_mul]; exact Nat.add_le_add_left htk.le k)).trans_lt hn
  rw [maxDegree_generalizedKneserGraph htk.le hkn.le, card_vertex_generalizedKneserGraph]
  have hle := choose_sub_add_mul_choose_add_sum_le_choose ht htk.le hkn
  omega

/-- Subtractive maximum-degree bound for $K(n, k, t)$ ($0 < t < k$, $2k - t < n$):
$\Delta(K(n, k, t)) \le |V(K(n, k, t))| - \binom{n - t}{k - t} -
(k - t)t\binom{n - k}{k - t}$. -/
theorem maxDegree_generalizedKneserGraph_le_sub {n k t : ℕ} (ht : 0 < t) (htk : t < k)
    (hn : 2 * k - t < n) :
    (generalizedKneserGraph n k t).maxDegree ≤
      Fintype.card {s : Finset (Fin n) // s.card = k} - (n - t).choose (k - t) -
        (k - t) * t * (n - k).choose (k - t) := by
  have h := maxDegree_generalizedKneserGraph_add_le ht htk hn
  omega

/-- For $0 < t < k$ and $2k - t < n$, the excess term satisfies
$2 \le (k - t)t\binom{n - k}{k - t}$. -/
theorem two_le_sub_mul_choose {n k t : ℕ} (ht : 0 < t) (htk : t < k) (hn : 2 * k - t < n) :
    2 ≤ (k - t) * t * (n - k).choose (k - t) := by
  have h1 : k - t + 1 ≤ n - k := by omega
  have hch : k - t + 1 ≤ (n - k).choose (k - t) := by
    have hmono := Nat.choose_le_choose (k - t) h1
    rwa [Nat.choose_succ_self_right] at hmono
  have h2 : 2 ≤ (n - k).choose (k - t) :=
    (Nat.succ_le_succ (Nat.sub_pos_of_lt htk)).trans hch
  have hpos : 1 ≤ (k - t) * t := Nat.mul_pos (Nat.sub_pos_of_lt htk) ht
  calc 2 = 1 * 2 := (one_mul 2).symm
    _ ≤ ((k - t) * t) * (n - k).choose (k - t) := Nat.mul_le_mul hpos h2

/-- Totalization guard: for $0 < t < k$ and $2k - t < n$,
$\binom{n - t}{k - t} + 2 \le \binom{n}{k}$, so $\binom{n}{k} - \binom{n - t}{k - t} - 1 \ge 1$
without $\mathbb{N}$-subtraction truncation. -/
theorem choose_sub_add_two_le_choose {n k t : ℕ} (ht : 0 < t) (htk : t < k)
    (hn : 2 * k - t < n) :
    (n - t).choose (k - t) + 2 ≤ n.choose k := by
  have hadd := maxDegree_generalizedKneserGraph_add_le ht htk hn
  rw [card_vertex_generalizedKneserGraph] at hadd
  have h2 := two_le_sub_mul_choose ht htk hn
  omega

/-- For $0 < t < k$ and $2k - t < n$,
$\Delta(K(n, k, t)) \le \binom{n}{k} - \binom{n - t}{k - t} - 2$. -/
theorem maxDegree_generalizedKneserGraph_le_choose_sub_two {n k t : ℕ} (ht : 0 < t) (htk : t < k)
    (hn : 2 * k - t < n) :
    (generalizedKneserGraph n k t).maxDegree ≤ n.choose k - (n - t).choose (k - t) - 2 := by
  have hadd := maxDegree_generalizedKneserGraph_add_le ht htk hn
  rw [card_vertex_generalizedKneserGraph] at hadd
  have h2 := two_le_sub_mul_choose ht htk hn
  omega

/-! ### 5. General treewidth upper bound and non-tightness below Wilson's threshold -/

/-- **General treewidth upper bound for generalized Kneser graphs**: for $0 < t < k$ and
$2k - t < n$,
$\mathrm{tw}(K(n, k, t)) \le \binom{n}{k} - \binom{n - t}{k - t} - 1$. -/
theorem treewidth_generalizedKneserGraph_le {n k t : ℕ} (ht : 0 < t) (htk : t < k)
    (hn : 2 * k - t < n) :
    (generalizedKneserGraph n k t).treewidth ≤ n.choose k - (n - t).choose (k - t) - 1 := by
  have hkn : k ≤ n :=
    ((Nat.le_sub_of_add_le (by rw [two_mul]; exact Nat.add_le_add_left htk.le k)).trans_lt hn).le
  refine (treewidth_le_max_maxDegree_sub_indepNum (generalizedKneserGraph n k t)).trans
    (max_le ?_ ?_)
  · exact (maxDegree_generalizedKneserGraph_le_choose_sub_two ht htk hn).trans (by omega)
  · rw [card_vertex_generalizedKneserGraph]
    have hind := choose_sub_le_indepNum_generalizedKneserGraph htk.le hkn
    omega

/-- **Strict non-tightness below Wilson's threshold**: for $0 < t < k$, $2k - t < n$, and
$n < (t + 1)(k + 1 - t)$,
$\mathrm{tw}(K(n, k, t)) < \binom{n}{k} - \binom{n - t}{k - t} - 1$. -/
theorem treewidth_generalizedKneserGraph_lt_of_lt {n k t : ℕ} (ht : 0 < t) (htk : t < k)
    (hn : 2 * k - t < n) (hlt : n < (t + 1) * (k + 1 - t)) :
    (generalizedKneserGraph n k t).treewidth < n.choose k - (n - t).choose (k - t) - 1 := by
  have hguard := choose_sub_add_two_le_choose ht htk hn
  refine (treewidth_le_max_maxDegree_sub_indepNum (generalizedKneserGraph n k t)).trans_lt
    (max_lt ?_ ?_)
  · have hdeg := maxDegree_generalizedKneserGraph_le_choose_sub_two ht htk hn
    omega
  · rw [card_vertex_generalizedKneserGraph]
    have hind := choose_sub_lt_indepNum_generalizedKneserGraph_of_lt htk hn hlt
    omega

/-- Inequality form of non-tightness below Wilson's threshold: when $0 < t < k$, $2k - t < n$, and
$n < (t + 1)(k + 1 - t)$,
$\mathrm{tw}(K(n, k, t)) \ne \binom{n}{k} - \binom{n - t}{k - t} - 1$. -/
theorem treewidth_generalizedKneserGraph_ne_of_lt {n k t : ℕ} (ht : 0 < t) (htk : t < k)
    (hn : 2 * k - t < n) (hlt : n < (t + 1) * (k + 1 - t)) :
    (generalizedKneserGraph n k t).treewidth ≠ n.choose k - (n - t).choose (k - t) - 1 :=
  (treewidth_generalizedKneserGraph_lt_of_lt ht htk hn hlt).ne

/-- Combined upper bound and strict non-tightness below Wilson's threshold for the treewidth of
$K(n, k, t)$ ($0 < t < k$, $2k - t < n$). -/
theorem treewidth_generalizedKneserGraph_le_and_lt_of_lt {n k t : ℕ} (ht : 0 < t) (htk : t < k)
    (hn : 2 * k - t < n) :
    (generalizedKneserGraph n k t).treewidth ≤ n.choose k - (n - t).choose (k - t) - 1 ∧
      (n < (t + 1) * (k + 1 - t) →
        (generalizedKneserGraph n k t).treewidth < n.choose k - (n - t).choose (k - t) - 1) :=
  ⟨treewidth_generalizedKneserGraph_le ht htk hn,
    treewidth_generalizedKneserGraph_lt_of_lt ht htk hn⟩

/-- Concrete non-vacuity witness on $K(5, 3, 2)$ ($n = 5$, $k = 3$, $t = 2$, where $2k - t = 4 < 5$
and $5 < (2 + 1)(3 + 1 - 2) = 6$): the treewidth is strictly below
$\binom{5}{3} - \binom{3}{1} - 1 = 6$. -/
theorem treewidth_generalizedKneserGraph_five_three_two_lt_six :
    (generalizedKneserGraph 5 3 2).treewidth < 6 := by
  have h := treewidth_generalizedKneserGraph_lt_of_lt
    (n := 5) (k := 3) (t := 2) (by decide) (by decide) (by decide) (by decide)
  have hval : (5 : ℕ).choose 3 - (5 - 2).choose (3 - 2) - 1 = 6 := by decide
  rwa [hval] at h

end Papers.arxiv_2203_14036
end
