module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Colucci, Stan van der Linde, Frank
   Phillipson, "Power network optimization: a quantum approach", arXiv:2212.01625 (v1),
   https://arxiv.org/abs/2212.01625. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01625.NoSharingQubo
import Mathlib.Tactic

/-!
# Two-Clique Synthetic QPU Benchmark

This module formalizes the synthetic two-clique barbell benchmark from Section 5.2 and Figure 1
(`images/clique_graphs.tex`) of Colucci, van der Linde, and
Phillipson (`arXiv:2212.01625v1`, `main_v1.tex`), where two
complete graphs $K_m$ are joined by a single bridge edge (tested for clique sizes $m = 3$ to $53$),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_01625.twoCliqueAdj`,
  `Papers.arxiv_2212_01625.twoCliqueGraph`,
  `Papers.arxiv_2212_01625.card_edgeFinset_twoCliqueGraph`:
  the two-clique graph on $\mathrm{Fin}\,m \oplus \mathrm{Fin}\,m$ and its exact edge count
  $|E| = m(m - 1) + 1$ for $1 \le m$.
* `Papers.arxiv_2212_01625.twoCliquePartition`,
  `Papers.arxiv_2212_01625.twoCliqueAssignment`,
  `Papers.arxiv_2212_01625.cutEdgeWeight_twoCliqueAssignment`,
  `Papers.arxiv_2212_01625.partitionObjective_twoCliqueAssignment`,
  `Papers.arxiv_2212_01625.twoClique_cutEdgeWeight_ge_one_of_nonconst`,
  `Papers.arxiv_2212_01625.partitionObjective_twoCliqueAssignment_le`,
  `Papers.arxiv_2212_01625.partitionObjective_twoCliqueAssignment_benchmark_le`:
  the canonical two-clique partition, its cut weight $1$, objective value $2\alpha m^2 + \beta$
  ($2m^2 + 10$ at $(\alpha, \beta) = (1, 10)$), and global optimality among all binary one-hot
  partitions whenever $\beta \le 2\alpha m^2$ (in particular for $(\alpha, \beta) = (1, 10)$ and
  $3 \le m$).
* `Papers.arxiv_2212_01625.twoCliqueSurplus`,
  `Papers.arxiv_2212_01625.avg_twoCliqueSurplus_clique_zero`,
  `Papers.arxiv_2212_01625.avg_twoCliqueSurplus_clique_one`,
  `Papers.arxiv_2212_01625.isBalanced_twoCliqueAssignment`,
  `Papers.arxiv_2212_01625.balanceLowerBound_twoClique_lt_zero`,
  `Papers.arxiv_2212_01625.violatingPartitions`,
  `Papers.arxiv_2212_01625.twoClique_more_than_one_third_violate`:
  explicit surplus profile satisfying both Property (1) (clique average surplus $0.45$, hence
  balanced on the two cliques, with `balanceLowerBound < 0`) and Property (2) (strictly more than
  $1/3$ of all $2^{2m}$ partitions violate `IsBalanced` at threshold $k = 0.5$ for $2 \le m$).

## Source correspondence

* Section 5.2 (`main_v1.tex` lines 394–424) and Figure 1 (`images/clique_graphs.tex`):
  `Papers.arxiv_2212_01625.twoCliqueGraph`,
  `Papers.arxiv_2212_01625.card_edgeFinset_twoCliqueGraph`,
  `Papers.arxiv_2212_01625.partitionObjective_twoCliqueAssignment_benchmark_le`,
  `Papers.arxiv_2212_01625.avg_twoCliqueSurplus_clique_zero`,
  `Papers.arxiv_2212_01625.avg_twoCliqueSurplus_clique_one`,
  `Papers.arxiv_2212_01625.isBalanced_twoCliqueAssignment`,
  `Papers.arxiv_2212_01625.twoClique_more_than_one_third_violate`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2212_01625

open Optimization Optimization.Qubo PaperLib.UnitCommitment

/-! ### 1. Two-clique barbell graph construction and edge count -/

/-- Adjacency relation on $\mathrm{Fin}\,m \oplus \mathrm{Fin}\,m$ for two cliques $K_m$ joined by
a single bridge edge between their hub vertices `Sum.inl 0` and `Sum.inr 0`. -/
def twoCliqueAdj (m : ℕ) (u v : Fin m ⊕ Fin m) : Prop :=
  match u, v with
  | Sum.inl i, Sum.inl j => i ≠ j
  | Sum.inr i, Sum.inr j => i ≠ j
  | Sum.inl i, Sum.inr j => (i : ℕ) = 0 ∧ (j : ℕ) = 0
  | Sum.inr i, Sum.inl j => (i : ℕ) = 0 ∧ (j : ℕ) = 0

theorem twoCliqueAdj_def (m : ℕ) (u v : Fin m ⊕ Fin m) :
    twoCliqueAdj m u v = match u, v with
      | Sum.inl i, Sum.inl j => i ≠ j
      | Sum.inr i, Sum.inr j => i ≠ j
      | Sum.inl i, Sum.inr j => (i : ℕ) = 0 ∧ (j : ℕ) = 0
      | Sum.inr i, Sum.inl j => (i : ℕ) = 0 ∧ (j : ℕ) = 0 := by rfl

@[simp] theorem twoCliqueAdj_inl_inl {m : ℕ} (i j : Fin m) :
    twoCliqueAdj m (Sum.inl i) (Sum.inl j) ↔ i ≠ j := by rfl

@[simp] theorem twoCliqueAdj_inr_inr {m : ℕ} (i j : Fin m) :
    twoCliqueAdj m (Sum.inr i) (Sum.inr j) ↔ i ≠ j := by rfl

@[simp] theorem twoCliqueAdj_inl_inr {m : ℕ} (i j : Fin m) :
    twoCliqueAdj m (Sum.inl i) (Sum.inr j) ↔ (i : ℕ) = 0 ∧ (j : ℕ) = 0 := by rfl

@[simp] theorem twoCliqueAdj_inr_inl {m : ℕ} (i j : Fin m) :
    twoCliqueAdj m (Sum.inr i) (Sum.inl j) ↔ (i : ℕ) = 0 ∧ (j : ℕ) = 0 := by rfl

/-- The two-clique benchmark graph on $\mathrm{Fin}\,m \oplus \mathrm{Fin}\,m$: two $K_m$ cliques
connected by the single bridge edge `{Sum.inl 0, Sum.inr 0}`. -/
def twoCliqueGraph (m : ℕ) : SimpleGraph (Fin m ⊕ Fin m) where
  Adj := twoCliqueAdj m
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [ne_comm]⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp_all⟩

@[simp] theorem twoCliqueGraph_adj (m : ℕ) (u v : Fin m ⊕ Fin m) :
    (twoCliqueGraph m).Adj u v ↔ twoCliqueAdj m u v := by rfl

/-- Decidable adjacency instance for `twoCliqueGraph m`. -/
instance instDecidableRelTwoCliqueGraphAdj (m : ℕ) :
    DecidableRel (twoCliqueGraph m).Adj
  | Sum.inl i, Sum.inl j => inferInstanceAs (Decidable (i ≠ j))
  | Sum.inr i, Sum.inr j => inferInstanceAs (Decidable (i ≠ j))
  | Sum.inl i, Sum.inr j => inferInstanceAs (Decidable ((i : ℕ) = 0 ∧ (j : ℕ) = 0))
  | Sum.inr i, Sum.inl j => inferInstanceAs (Decidable ((i : ℕ) = 0 ∧ (j : ℕ) = 0))

/-- Predicate identifying the unique bridge edge `{Sum.inl 0, Sum.inr 0}` of `twoCliqueGraph m`. -/
def IsTwoCliqueBridgeEdge {m : ℕ} (e : Sym2 (Fin m ⊕ Fin m)) : Prop :=
  ∃ i j : Fin m, (i : ℕ) = 0 ∧ (j : ℕ) = 0 ∧ e = s(Sum.inl i, Sum.inr j)

theorem isTwoCliqueBridgeEdge_def {m : ℕ} (e : Sym2 (Fin m ⊕ Fin m)) :
    IsTwoCliqueBridgeEdge e =
      (∃ i j : Fin m, (i : ℕ) = 0 ∧ (j : ℕ) = 0 ∧ e = s(Sum.inl i, Sum.inr j)) := by rfl

theorem isTwoCliqueBridgeEdge_iff {m : ℕ} (e : Sym2 (Fin m ⊕ Fin m)) :
    IsTwoCliqueBridgeEdge e ↔
      ∃ i j : Fin m, (i : ℕ) = 0 ∧ (j : ℕ) = 0 ∧ e = s(Sum.inl i, Sum.inr j) := by rfl

/-- Decidable membership instance for `IsTwoCliqueBridgeEdge`. -/
instance instDecidablePredIsTwoCliqueBridgeEdge (m : ℕ) :
    DecidablePred (@IsTwoCliqueBridgeEdge m) := fun e ↦ by
  rw [isTwoCliqueBridgeEdge_iff]; exact inferInstance

theorem isTwoCliqueBridgeEdge_iff_eq {m : ℕ} (hm : 1 ≤ m) (e : Sym2 (Fin m ⊕ Fin m)) :
    IsTwoCliqueBridgeEdge e ↔ e = s(Sum.inl ⟨0, hm⟩, Sum.inr ⟨0, hm⟩) := by
  rw [isTwoCliqueBridgeEdge_iff]
  constructor
  · rintro ⟨i, j, hi, hj, he⟩; subst he
    rw [show i = ⟨0, hm⟩ from Fin.ext hi, show j = ⟨0, hm⟩ from Fin.ext hj]
  · exact fun h ↦ ⟨⟨0, hm⟩, ⟨0, hm⟩, rfl, rfl, h⟩

private def leftCliqueEdges (m : ℕ) : Finset (Sym2 (Fin m ⊕ Fin m)) :=
  (⊤ : SimpleGraph (Fin m)).edgeFinset.image (Sym2.map Sum.inl)

private def rightCliqueEdges (m : ℕ) : Finset (Sym2 (Fin m ⊕ Fin m)) :=
  (⊤ : SimpleGraph (Fin m)).edgeFinset.image (Sym2.map Sum.inr)

private lemma mem_leftCliqueEdges {m : ℕ} {e : Sym2 (Fin m ⊕ Fin m)} :
    e ∈ leftCliqueEdges m ↔ ∃ i j : Fin m, i ≠ j ∧ e = s(Sum.inl i, Sum.inl j) := by
  rw [leftCliqueEdges, Finset.mem_image]
  constructor
  · rintro ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ i j =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he'
      exact ⟨i, j, he', by simp [Sym2.map_mk]⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨s(i, j), by simp [hij], by simp [Sym2.map_mk]⟩

private lemma mem_rightCliqueEdges {m : ℕ} {e : Sym2 (Fin m ⊕ Fin m)} :
    e ∈ rightCliqueEdges m ↔ ∃ i j : Fin m, i ≠ j ∧ e = s(Sum.inr i, Sum.inr j) := by
  rw [rightCliqueEdges, Finset.mem_image]
  constructor
  · rintro ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ i j =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he'
      exact ⟨i, j, he', by simp [Sym2.map_mk]⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨s(i, j), by simp [hij], by simp [Sym2.map_mk]⟩

private lemma disjoint_leftCliqueEdges_rightCliqueEdges (m : ℕ) :
    Disjoint (leftCliqueEdges m) (rightCliqueEdges m) := by
  rw [Finset.disjoint_left]
  intro e hl hr
  rcases mem_leftCliqueEdges.mp hl with ⟨i, j, _, rfl⟩
  rcases mem_rightCliqueEdges.mp hr with ⟨a, b, _, heq⟩
  simp at heq

private lemma bridge_not_mem_leftCliqueEdges {m : ℕ} (hm : 1 ≤ m) :
    s(Sum.inl ⟨0, hm⟩, Sum.inr ⟨0, hm⟩) ∉ leftCliqueEdges m := by
  intro h; rcases mem_leftCliqueEdges.mp h with ⟨i, j, _, heq⟩; simp at heq

private lemma bridge_not_mem_rightCliqueEdges {m : ℕ} (hm : 1 ≤ m) :
    s(Sum.inl ⟨0, hm⟩, Sum.inr ⟨0, hm⟩) ∉ rightCliqueEdges m := by
  intro h; rcases mem_rightCliqueEdges.mp h with ⟨i, j, _, heq⟩; simp at heq

private lemma twoCliqueGraph_edgeFinset_eq {m : ℕ} (hm : 1 ≤ m) :
    (twoCliqueGraph m).edgeFinset =
      insert s(Sum.inl ⟨0, hm⟩, Sum.inr ⟨0, hm⟩) (leftCliqueEdges m ∪ rightCliqueEdges m) := by
  ext e; induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
      Finset.mem_union, mem_leftCliqueEdges, mem_rightCliqueEdges]
    cases u <;> cases v <;> simp only [twoCliqueGraph_adj, twoCliqueAdj_inl_inl,
      twoCliqueAdj_inl_inr, twoCliqueAdj_inr_inl, twoCliqueAdj_inr_inr, Sym2.eq_iff,
      Sum.inl.injEq, Sum.inr.injEq]
    · refine ⟨fun h ↦ Or.inr (Or.inl ⟨_, _, h, Or.inl ⟨rfl, rfl⟩⟩), ?_⟩
      rintro (h | ⟨a, b, hab, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨a, b, _, h⟩) <;>
        first | exact hab | exact hab.symm | simp at h
    · refine ⟨fun ⟨hi, hj⟩ ↦ Or.inl (Or.inl ⟨Fin.ext hi, Fin.ext hj⟩), ?_⟩
      rintro ((⟨hi, hj⟩ | ⟨hi, _⟩) | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩) <;> simp_all
    · refine ⟨fun ⟨hi, hj⟩ ↦ Or.inl (Or.inr ⟨Fin.ext hi, Fin.ext hj⟩), ?_⟩
      rintro ((⟨hi, _⟩ | ⟨hi, hj⟩) | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩) <;> simp_all
    · refine ⟨fun h ↦ Or.inr (Or.inr ⟨_, _, h, Or.inl ⟨rfl, rfl⟩⟩), ?_⟩
      rintro (h | ⟨a, b, _, h⟩ | ⟨a, b, hab, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩) <;>
        first | exact hab | exact hab.symm | simp at h

private lemma card_leftCliqueEdges (m : ℕ) : (leftCliqueEdges m).card = m.choose 2 := by
  rw [leftCliqueEdges, Finset.card_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private lemma card_rightCliqueEdges (m : ℕ) : (rightCliqueEdges m).card = m.choose 2 := by
  rw [rightCliqueEdges, Finset.card_image_of_injective _ (Sym2.map.injective Sum.inr_injective),
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private lemma two_mul_choose_two (m : ℕ) : m.choose 2 + m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  rcases Nat.even_mul_pred_self m with ⟨k, hk⟩; omega

/-- For $1 \le m$, `twoCliqueGraph m` has exact edge count $|E| = m(m - 1) + 1$. -/
theorem card_edgeFinset_twoCliqueGraph {m : ℕ} (hm : 1 ≤ m) :
    (twoCliqueGraph m).edgeFinset.card = m * (m - 1) + 1 := by
  rw [twoCliqueGraph_edgeFinset_eq hm, Finset.card_insert_of_notMem,
    Finset.card_union_of_disjoint (disjoint_leftCliqueEdges_rightCliqueEdges m),
    card_leftCliqueEdges, card_rightCliqueEdges, two_mul_choose_two]
  simp [bridge_not_mem_leftCliqueEdges hm, bridge_not_mem_rightCliqueEdges hm]

/-! ### 2. Canonical two-clique partition, cut weight, and global optimality -/

/-- The canonical 2-partition mapping the left clique (`Sum.inl`) to cluster $0$ and the right
clique (`Sum.inr`) to cluster $1$. -/
def twoCliquePartition (m : ℕ) : Fin m ⊕ Fin m → Fin 2
  | Sum.inl _ => 0
  | Sum.inr _ => 1

theorem twoCliquePartition_def (m : ℕ) :
    twoCliquePartition m = fun u ↦ match u with | Sum.inl _ => 0 | Sum.inr _ => 1 := by rfl

@[simp] theorem twoCliquePartition_inl {m : ℕ} (i : Fin m) :
    twoCliquePartition m (Sum.inl i) = 0 := by rfl

@[simp] theorem twoCliquePartition_inr {m : ℕ} (i : Fin m) :
    twoCliquePartition m (Sum.inr i) = 1 := by rfl

/-- The binary one-hot assignment matrix corresponding to `twoCliquePartition m`. -/
def twoCliqueAssignment (m : ℕ) : Fin m ⊕ Fin m → Fin 2 → ℝ :=
  assignmentOfPartition (twoCliquePartition m)

theorem twoCliqueAssignment_def (m : ℕ) :
    twoCliqueAssignment m = assignmentOfPartition (twoCliquePartition m) := by rfl

theorem twoCliqueAssignment_apply (m : ℕ) (n : Fin m ⊕ Fin m) (p : Fin 2) :
    twoCliqueAssignment m n p = assignmentOfPartition (twoCliquePartition m) n p := by rfl

@[simp] theorem twoCliqueAssignment_eq (m : ℕ) (n : Fin m ⊕ Fin m) (p : Fin 2) :
    twoCliqueAssignment m n p = if twoCliquePartition m n = p then 1 else 0 := by
  rw [twoCliqueAssignment_def, assignmentOfPartition_apply]

/-- `twoCliqueAssignment m` is a binary partition assignment. -/
theorem isBinaryAssignment_twoCliqueAssignment (m : ℕ) :
    IsBinaryAssignment (twoCliqueAssignment m) := by
  rw [twoCliqueAssignment_def]
  exact isBinaryAssignment_assignmentOfPartition (twoCliquePartition m)

/-- `twoCliqueAssignment m` satisfies the one-hot constraint. -/
theorem isOneHot_twoCliqueAssignment (m : ℕ) : IsOneHot (twoCliqueAssignment m) := by
  rw [twoCliqueAssignment_def]
  exact isOneHot_assignmentOfPartition (twoCliquePartition m)

/-- Cluster $0$ under `twoCliqueAssignment m` has size $m$. -/
@[simp] theorem clusterSize_twoCliqueAssignment_zero (m : ℕ) :
    clusterSize (twoCliqueAssignment m) 0 = (m : ℝ) := by
  rw [clusterSize_def, Fintype.sum_sum_type]; simp

/-- Cluster $1$ under `twoCliqueAssignment m` has size $m$. -/
@[simp] theorem clusterSize_twoCliqueAssignment_one (m : ℕ) :
    clusterSize (twoCliqueAssignment m) 1 = (m : ℝ) := by
  rw [clusterSize_def, Fintype.sum_sum_type]; simp

/-- Every one-hot 2-partition assignment on $\mathrm{Fin}\,m \oplus \mathrm{Fin}\,m$ has sum of
squared cluster sizes at least $2m^2$. -/
theorem twoClique_sum_sq_clusterSize_le {m : ℕ} {v : Fin m ⊕ Fin m → Fin 2 → ℝ}
    (hoh : IsOneHot v) : 2 * (m : ℝ) ^ 2 ≤ ∑ p : Fin 2, (clusterSize v p) ^ 2 := by
  have hsum : ∑ p : Fin 2, clusterSize v p = 2 * (m : ℝ) := by
    rw [sum_clusterSize_eq_card hoh, Fintype.card_sum, Fintype.card_fin]; push_cast; ring
  rw [Fin.sum_univ_two] at hsum ⊢
  nlinarith [sq_nonneg (clusterSize v 0 - clusterSize v 1)]

/-- On the bridge edge, `twoCliqueAssignment m` contributes $0$ to the intra-cluster edge sum;
on every other edge of `twoCliqueGraph m`, it contributes $1$. -/
theorem sum_edgeSameClusterWeight_twoCliqueAssignment {m : ℕ}
    (e : Sym2 (Fin m ⊕ Fin m)) (he : e ∈ (twoCliqueGraph m).edgeFinset) :
    ∑ p : Fin 2, edgeSameClusterWeight (twoCliqueAssignment m) p e =
      if IsTwoCliqueBridgeEdge e then 0 else 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · induction e using Sym2.ind with | _ u _ => rcases u with i | i <;> exact i.elim0
  · rw [twoCliqueGraph_edgeFinset_eq hm, Finset.mem_insert, Finset.mem_union] at he
    rcases he with rfl | hleft | hright
    · have hbr : IsTwoCliqueBridgeEdge s(Sum.inl ⟨0, hm⟩, Sum.inr ⟨0, hm⟩) :=
        (isTwoCliqueBridgeEdge_iff_eq hm _).mpr rfl
      simp [hbr]
    · rcases mem_leftCliqueEdges.mp hleft with ⟨i, j, _, rfl⟩
      have hnbr : ¬ IsTwoCliqueBridgeEdge s(Sum.inl i, Sum.inl j) := by
        rw [isTwoCliqueBridgeEdge_iff_eq hm, Sym2.eq_iff]
        rintro (⟨_, h⟩ | ⟨h, _⟩) <;> simp at h
      simp [hnbr]
    · rcases mem_rightCliqueEdges.mp hright with ⟨i, j, _, rfl⟩
      have hnbr : ¬ IsTwoCliqueBridgeEdge s(Sum.inr i, Sum.inr j) := by
        rw [isTwoCliqueBridgeEdge_iff_eq hm, Sym2.eq_iff]
        rintro (⟨h, _⟩ | ⟨_, h⟩) <;> simp at h
      simp [hnbr]

/-- The total intra-cluster edge sum of `twoCliqueAssignment m` on `twoCliqueGraph m` is
$m(m - 1)$. -/
theorem internalEdgeSum_twoCliqueAssignment (m : ℕ) :
    internalEdgeSum (twoCliqueGraph m) (twoCliqueAssignment m) = (m : ℝ) * ((m : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [internalEdgeSum_eq_sum_edges]
    have hempty : (twoCliqueGraph 0).edgeFinset = ∅ := by
      ext e; induction e using Sym2.ind with | _ u _ => rcases u with i | i <;> exact i.elim0
    simp [hempty]
  · rw [internalEdgeSum_eq_sum_edges, twoCliqueGraph_edgeFinset_eq hm,
      Finset.sum_insert (by simp [bridge_not_mem_leftCliqueEdges hm,
        bridge_not_mem_rightCliqueEdges hm]),
      Finset.sum_union (disjoint_leftCliqueEdges_rightCliqueEdges m)]
    have hbr : ∑ p : Fin 2, edgeSameClusterWeight (twoCliqueAssignment m) p
        s(Sum.inl ⟨0, hm⟩, Sum.inr ⟨0, hm⟩) = 0 := by simp
    have hl : ∑ e ∈ leftCliqueEdges m,
        ∑ p : Fin 2, edgeSameClusterWeight (twoCliqueAssignment m) p e = (m.choose 2 : ℝ) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun e he ↦ by
        rcases mem_leftCliqueEdges.mp he with ⟨i, j, _, rfl⟩; simp]
      simp [card_leftCliqueEdges]
    have hr : ∑ e ∈ rightCliqueEdges m,
        ∑ p : Fin 2, edgeSameClusterWeight (twoCliqueAssignment m) p e = (m.choose 2 : ℝ) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun e he ↦ by
        rcases mem_rightCliqueEdges.mp he with ⟨i, j, _, rfl⟩; simp]
      simp [card_rightCliqueEdges]
    rw [hbr, hl, hr, zero_add]
    have hcast : (m.choose 2 : ℝ) + (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
      rw [← Nat.cast_add, two_mul_choose_two, Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one]
    linarith

/-- For $1 \le m$, the cut-edge weight of `twoCliqueAssignment m` on `twoCliqueGraph m` equals $1$,
corresponding to the single bridge edge `{Sum.inl 0, Sum.inr 0}`. -/
theorem cutEdgeWeight_twoCliqueAssignment {m : ℕ} (hm : 1 ≤ m) :
    cutEdgeWeight (twoCliqueGraph m) (twoCliqueAssignment m) = 1 := by
  rw [cutEdgeWeight_def, card_edgeFinset_twoCliqueGraph hm, internalEdgeSum_twoCliqueAssignment]
  have hcast : ((m * (m - 1) + 1 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) + 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one]
  linarith

/-- For $1 \le m$, `partitionObjective` at `twoCliqueAssignment m` equals $2\alpha m^2 + \beta$. -/
theorem partitionObjective_twoCliqueAssignment {m : ℕ} (hm : 1 ≤ m) (α β : ℝ) :
    partitionObjective (twoCliqueGraph m) α β (twoCliqueAssignment m) =
      2 * α * (m : ℝ) ^ 2 + β := by
  rw [partitionObjective_def, Fin.sum_univ_two, clusterSize_twoCliqueAssignment_zero,
    clusterSize_twoCliqueAssignment_one, cutEdgeWeight_twoCliqueAssignment hm]
  ring

/-- For $1 \le m$ and the Section 5.2 benchmark weights $(\alpha, \beta) = (1, 10)$, the objective
value of `twoCliqueAssignment m` is $2m^2 + 10$. -/
theorem partitionObjective_twoCliqueAssignment_benchmark {m : ℕ} (hm : 1 ≤ m) :
    partitionObjective (twoCliqueGraph m) 1 10 (twoCliqueAssignment m) =
      2 * (m : ℝ) ^ 2 + 10 := by
  rw [partitionObjective_twoCliqueAssignment hm]; ring

private lemma sum_edgeSameClusterWeight_partition_eq {V : Type*} {P : ℕ}
    (π : V → Fin P) (u w : V) :
    ∑ p : Fin P, edgeSameClusterWeight (assignmentOfPartition π) p s(u, w) =
      if π u = π w then 1 else 0 := by
  simp only [edgeSameClusterWeight_mk, assignmentOfPartition_apply]
  split_ifs with h
  · rw [h, Finset.sum_eq_single (π w)]
    · simp
    · intro p _ hp; simp [Ne.symm hp]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ (π w)))
  · refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hu : π u = p
    · have hw : π w ≠ p := fun hw' ↦ h (hu.trans hw'.symm)
      simp [hu, hw]
    · simp [hu]

/-- If every vertex maps to the same cluster in a binary one-hot assignment on
$\mathrm{Fin}\,m \oplus \mathrm{Fin}\,m$, then the sum of squared cluster sizes is $4m^2$. -/
theorem twoClique_sum_sq_clusterSize_eq_four_mul_sq_of_const {m : ℕ} (hm : 1 ≤ m)
    {v : Fin m ⊕ Fin m → Fin 2 → ℝ} (hv : IsBinaryAssignment v) (hoh : IsOneHot v)
    (hconst : ∀ u w : Fin m ⊕ Fin m, ∃ p : Fin 2, v u p = 1 ∧ v w p = 1) :
    ∑ p : Fin 2, (clusterSize v p) ^ 2 = 4 * (m : ℝ) ^ 2 := by
  obtain ⟨π, rfl⟩ := exists_assignmentOfPartition_of_isBinary_isOneHot hv hoh
  let u₀ : Fin m ⊕ Fin m := Sum.inl ⟨0, hm⟩
  have hpi : ∀ w : Fin m ⊕ Fin m, π w = π u₀ := by
    intro w; rcases hconst u₀ w with ⟨p, hp0, hpw⟩
    simp only [assignmentOfPartition_apply] at hp0 hpw
    by_cases h1 : π u₀ = p <;> by_cases h2 : π w = p <;> simp [h1, h2] at hp0 hpw
    exact h2.trans h1.symm
  have hsum : ∀ p : Fin 2, clusterSize (assignmentOfPartition π) p =
      if π u₀ = p then 2 * (m : ℝ) else 0 := by
    intro p; rw [clusterSize_def]; simp_rw [assignmentOfPartition_apply, hpi]
    split_ifs with hp <;> simp; linarith
  rw [Fin.sum_univ_two, hsum 0, hsum 1]
  rcases (by omega : π u₀ = 0 ∨ π u₀ = 1) with hp₀ | hp₀ <;> simp [hp₀] <;> ring

/-- For $1 \le m$ and any binary one-hot assignment `v`, either all vertices map to the same
cluster (giving $\sum_p (\mathrm{clusterSize}\,v\,p)^2 = 4m^2$), or the cut-edge weight is at
least $1$. -/
theorem twoClique_cutEdgeWeight_ge_one_of_nonconst {m : ℕ} (hm : 1 ≤ m)
    {v : Fin m ⊕ Fin m → Fin 2 → ℝ} (hv : IsBinaryAssignment v) (hoh : IsOneHot v) :
    (∀ u w : Fin m ⊕ Fin m, ∃ p : Fin 2, v u p = 1 ∧ v w p = 1) ∨
      1 ≤ cutEdgeWeight (twoCliqueGraph m) v := by
  obtain ⟨π, rfl⟩ := exists_assignmentOfPartition_of_isBinary_isOneHot hv hoh
  by_cases hadj : ∀ u w : Fin m ⊕ Fin m, (twoCliqueGraph m).Adj u w → π u = π w
  · left
    let z : Fin m := ⟨0, hm⟩
    have hL : ∀ i : Fin m, π (Sum.inl i) = π (Sum.inl z) := fun i ↦
      if hi : i = z then by rw [hi] else hadj (Sum.inl i) (Sum.inl z) (by simp [hi])
    have hB : π (Sum.inl z) = π (Sum.inr z) := hadj (Sum.inl z) (Sum.inr z) (by simp [z])
    have hR : ∀ i : Fin m, π (Sum.inr i) = π (Sum.inl z) := fun i ↦
      if hi : i = z then by rw [hi, ← hB]
      else (hadj (Sum.inr i) (Sum.inr z) (by simp [hi])).trans hB.symm
    have hall : ∀ u : Fin m ⊕ Fin m, π u = π (Sum.inl z) := fun u ↦ by
      cases u with | inl i => exact hL i | inr i => exact hR i
    exact fun u w ↦ ⟨π (Sum.inl z), by simp [hall u], by simp [hall w]⟩
  · right
    push Not at hadj
    rcases hadj with ⟨u, w, huw, hne⟩
    have he₀ : s(u, w) ∈ (twoCliqueGraph m).edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr huw)
    have hw0 : ∑ p : Fin 2, edgeSameClusterWeight (assignmentOfPartition π) p s(u, w) = 0 := by
      rw [sum_edgeSameClusterWeight_partition_eq]; simp [hne]
    have hle : internalEdgeSum (twoCliqueGraph m) (assignmentOfPartition π) ≤
        ((twoCliqueGraph m).edgeFinset.card : ℝ) - 1 := by
      classical
      rw [internalEdgeSum_eq_sum_edges, ← Finset.add_sum_erase _ _ he₀, hw0, zero_add]
      calc ∑ e ∈ (twoCliqueGraph m).edgeFinset.erase s(u, w),
            ∑ p : Fin 2, edgeSameClusterWeight (assignmentOfPartition π) p e
          ≤ ∑ _e ∈ (twoCliqueGraph m).edgeFinset.erase s(u, w), (1 : ℝ) :=
            Finset.sum_le_sum fun e _ ↦ sum_edgeSameClusterWeight_le_one hv hoh e
        _ = ((twoCliqueGraph m).edgeFinset.card : ℝ) - 1 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem he₀]
            have hpos : 1 ≤ (twoCliqueGraph m).edgeFinset.card := Finset.card_pos.mpr ⟨s(u, w), he₀⟩
            rw [Nat.cast_sub hpos, Nat.cast_one]
    rw [cutEdgeWeight_def]; linarith

/-- Global optimality of `twoCliqueAssignment m` among all binary one-hot assignments whenever
$1 \le m$, $\alpha, \beta \ge 0$, and $\beta \le 2\alpha m^2$. -/
theorem partitionObjective_twoCliqueAssignment_le {m : ℕ} (hm : 1 ≤ m) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hreg : β ≤ 2 * α * (m : ℝ) ^ 2)
    {v : Fin m ⊕ Fin m → Fin 2 → ℝ} (hv : IsBinaryAssignment v) (hoh : IsOneHot v) :
    partitionObjective (twoCliqueGraph m) α β (twoCliqueAssignment m) ≤
      partitionObjective (twoCliqueGraph m) α β v := by
  rw [partitionObjective_twoCliqueAssignment hm, partitionObjective_def]
  rcases twoClique_cutEdgeWeight_ge_one_of_nonconst hm hv hoh with hconst | hcut
  · have hsum_sq : ∑ p : Fin 2, α * (clusterSize v p) ^ 2 = 4 * α * (m : ℝ) ^ 2 := by
      rw [← Finset.mul_sum, twoClique_sum_sq_clusterSize_eq_four_mul_sq_of_const hm hv hoh hconst]
      ring
    have hcut_nonneg : 0 ≤ β * cutEdgeWeight (twoCliqueGraph m) v :=
      mul_nonneg hβ (cutEdgeWeight_nonneg (twoCliqueGraph m) hv hoh)
    linarith
  · have hsum_sq : 2 * α * (m : ℝ) ^ 2 ≤ ∑ p : Fin 2, α * (clusterSize v p) ^ 2 := by
      rw [← Finset.mul_sum]; nlinarith [twoClique_sum_sq_clusterSize_le hoh]
    have hcut_mul : β ≤ β * cutEdgeWeight (twoCliqueGraph m) v := by nlinarith
    linarith

/-- Global optimality of `twoCliqueAssignment m` for the Section 5.2 benchmark weights
$(\alpha, \beta) = (1, 10)$ and every clique size $3 \le m$. -/
theorem partitionObjective_twoCliqueAssignment_benchmark_le {m : ℕ} (hm : 3 ≤ m)
    {v : Fin m ⊕ Fin m → Fin 2 → ℝ} (hv : IsBinaryAssignment v) (hoh : IsOneHot v) :
    partitionObjective (twoCliqueGraph m) 1 10 (twoCliqueAssignment m) ≤
      partitionObjective (twoCliqueGraph m) 1 10 v := by
  have hm_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact partitionObjective_twoCliqueAssignment_le (by omega) (by norm_num) (by norm_num)
    (by nlinarith) hv hoh

/-! ### 3. Surplus profile satisfying Properties (1) and (2) -/

/-- Non-constant electricity surplus profile on `twoCliqueGraph m`: hub vertices `Sum.inl 0` and
`Sum.inr 0` carry surplus $0.45 m$, and all remaining vertices carry surplus $0$. -/
def twoCliqueSurplus (m : ℕ) : Fin m ⊕ Fin m → ℝ
  | Sum.inl i => if (i : ℕ) = 0 then (0.45 : ℝ) * (m : ℝ) else 0
  | Sum.inr i => if (i : ℕ) = 0 then (0.45 : ℝ) * (m : ℝ) else 0

theorem twoCliqueSurplus_def (m : ℕ) :
    twoCliqueSurplus m = fun u ↦ match u with
      | Sum.inl i => if (i : ℕ) = 0 then (0.45 : ℝ) * (m : ℝ) else 0
      | Sum.inr i => if (i : ℕ) = 0 then (0.45 : ℝ) * (m : ℝ) else 0 := by rfl

@[simp] theorem twoCliqueSurplus_inl {m : ℕ} (i : Fin m) :
    twoCliqueSurplus m (Sum.inl i) = if (i : ℕ) = 0 then (0.45 : ℝ) * (m : ℝ) else 0 := by rfl

@[simp] theorem twoCliqueSurplus_inr {m : ℕ} (i : Fin m) :
    twoCliqueSurplus m (Sum.inr i) = if (i : ℕ) = 0 then (0.45 : ℝ) * (m : ℝ) else 0 := by rfl

private lemma sum_twoCliqueSurplus_inl {m : ℕ} (hm : 1 ≤ m) :
    ∑ i : Fin m, twoCliqueSurplus m (Sum.inl i) = (0.45 : ℝ) * (m : ℝ) := by
  rw [Finset.sum_eq_single ⟨0, hm⟩]
  · simp
  · intro i _ hi; have hne : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hne]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma sum_twoCliqueSurplus_inr {m : ℕ} (hm : 1 ≤ m) :
    ∑ i : Fin m, twoCliqueSurplus m (Sum.inr i) = (0.45 : ℝ) * (m : ℝ) := by
  rw [Finset.sum_eq_single ⟨0, hm⟩]
  · simp
  · intro i _ hi; have hne : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hne]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Property (1) on the left clique: for $1 \le m$, the average surplus is $0.45$. -/
theorem avg_twoCliqueSurplus_clique_zero {m : ℕ} (hm : 1 ≤ m) :
    (∑ i : Fin m, twoCliqueSurplus m (Sum.inl i)) / (m : ℝ) = 0.45 := by
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  rw [sum_twoCliqueSurplus_inl hm, mul_div_cancel_right₀ _ hm_ne]

/-- Property (1) on the right clique: for $1 \le m$, the average surplus is $0.45$. -/
theorem avg_twoCliqueSurplus_clique_one {m : ℕ} (hm : 1 ≤ m) :
    (∑ i : Fin m, twoCliqueSurplus m (Sum.inr i)) / (m : ℝ) = 0.45 := by
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  rw [sum_twoCliqueSurplus_inr hm, mul_div_cancel_right₀ _ hm_ne]

/-- Property (1): `twoCliqueAssignment m` satisfies `IsBalanced` for threshold $k = 0.5$. -/
theorem isBalanced_twoCliqueAssignment (m : ℕ) :
    IsBalanced (twoCliqueSurplus m) 0.5 (twoCliqueAssignment m) := by
  rw [isBalanced_iff]
  intro p
  rw [clusterExcess_def]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · have h1 : ∑ i : Fin m, twoCliqueAssignment m (Sum.inl i) 0 *
          twoCliqueSurplus m (Sum.inl i) = (0.45 : ℝ) * (m : ℝ) := by
        simpa using sum_twoCliqueSurplus_inl hm
      rw [h1]; simp; linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
    · have h2 : ∑ i : Fin m, twoCliqueAssignment m (Sum.inr i) 1 *
          twoCliqueSurplus m (Sum.inr i) = (0.45 : ℝ) * (m : ℝ) := by
        simpa using sum_twoCliqueSurplus_inr hm
      rw [h2]; simp; linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]

/-- For every $1 \le m$, `balanceLowerBound (twoCliqueSurplus m) 0.5 < 0`, ensuring the CQM–BQM
penalty scaling hypothesis is satisfied. -/
theorem balanceLowerBound_twoClique_lt_zero {m : ℕ} (hm : 1 ≤ m) :
    balanceLowerBound (twoCliqueSurplus m) 0.5 < 0 := by
  refine balanceLowerBound_lt_zero_of_exists_lt ?_
  rcases eq_or_lt_of_le hm with rfl | hm2
  · exact ⟨Sum.inl (⟨0, hm⟩ : Fin 1), by norm_num⟩
  · exact ⟨Sum.inl (⟨1, hm2⟩ : Fin m), by norm_num⟩

/-- The finset of partitions $\pi : \mathrm{Fin}\,m \oplus \mathrm{Fin}\,m \to \mathrm{Fin}\,2$
that violate the self-sufficiency balancing constraint `IsBalanced (twoCliqueSurplus m) 0.5`. -/
def violatingPartitions (m : ℕ) : Finset (Fin m ⊕ Fin m → Fin 2) :=
  @Finset.filter (Fin m ⊕ Fin m → Fin 2)
    (fun π ↦ ¬ IsBalanced (twoCliqueSurplus m) 0.5 (assignmentOfPartition π))
    (Classical.decPred _) Finset.univ

theorem violatingPartitions_def (m : ℕ) :
    violatingPartitions m = @Finset.filter (Fin m ⊕ Fin m → Fin 2)
      (fun π ↦ ¬ IsBalanced (twoCliqueSurplus m) 0.5 (assignmentOfPartition π))
      (Classical.decPred _) Finset.univ := by rfl

@[simp] theorem mem_violatingPartitions {m : ℕ} (π : Fin m ⊕ Fin m → Fin 2) :
    π ∈ violatingPartitions m ↔
      ¬ IsBalanced (twoCliqueSurplus m) 0.5 (assignmentOfPartition π) := by
  simp only [violatingPartitions_def, Finset.mem_filter, Finset.mem_univ, true_and]

private def sameHubPartition (k : ℕ) (c : Fin 2) (s : Finset (Fin k ⊕ Fin k)) :
    Fin (k + 1) ⊕ Fin (k + 1) → Fin 2
  | Sum.inl i => Fin.cases c (fun j ↦ if Sum.inl j ∈ s then c else 1 - c) i
  | Sum.inr i => Fin.cases c (fun j ↦ if Sum.inr j ∈ s then c else 1 - c) i

private lemma sameHubPartition_injective (k : ℕ) :
    Function.Injective (fun cs : Fin 2 × Finset (Fin k ⊕ Fin k) ↦
      sameHubPartition k cs.1 cs.2) := by
  rintro ⟨c₁, s₁⟩ ⟨c₂, s₂⟩ h
  have hc : c₁ = c₂ := by simpa [sameHubPartition] using congrFun h (Sum.inl 0)
  subst hc
  have hne : c₁ ≠ 1 - c₁ := by fin_cases c₁ <;> decide
  have hs : s₁ = s₂ := by
    ext x
    cases x with
    | inl j =>
      have hj := congrFun h (Sum.inl j.succ)
      simp only [sameHubPartition, Fin.cases_succ] at hj
      by_cases h1 : Sum.inl j ∈ s₁ <;> by_cases h2 : Sum.inl j ∈ s₂ <;>
        simp [h1, h2, hne, hne.symm] at hj ⊢
    | inr j =>
      have hj := congrFun h (Sum.inr j.succ)
      simp only [sameHubPartition, Fin.cases_succ] at hj
      by_cases h1 : Sum.inr j ∈ s₁ <;> by_cases h2 : Sum.inr j ∈ s₂ <;>
        simp [h1, h2, hne, hne.symm] at hj ⊢
  exact Prod.ext rfl hs

private lemma clusterExcess_sameHubPartition (k : ℕ) (c : Fin 2) (s : Finset (Fin k ⊕ Fin k)) :
    clusterExcess (twoCliqueSurplus (k + 1)) 0.5
      (assignmentOfPartition (sameHubPartition k c s)) c =
      (0.9 : ℝ) * ((k : ℝ) + 1) - 0.5 * ((s.card : ℝ) + 2) := by
  have hne : 1 - c ≠ c := by fin_cases c <;> decide
  have hL : ∑ i : Fin (k + 1),
      assignmentOfPartition (sameHubPartition k c s) (Sum.inl i) c *
        twoCliqueSurplus (k + 1) (Sum.inl i) = (0.45 : ℝ) * ((k : ℝ) + 1) := by
    rw [Fin.sum_univ_succ]; simp [sameHubPartition]
  have hR : ∑ i : Fin (k + 1),
      assignmentOfPartition (sameHubPartition k c s) (Sum.inr i) c *
        twoCliqueSurplus (k + 1) (Sum.inr i) = (0.45 : ℝ) * ((k : ℝ) + 1) := by
    rw [Fin.sum_univ_succ]; simp [sameHubPartition]
  have hsz : ∑ n : Fin (k + 1) ⊕ Fin (k + 1),
      assignmentOfPartition (sameHubPartition k c s) n c = (s.card : ℝ) + 2 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hind (g : Fin k → Fin (k + 1) ⊕ Fin (k + 1)) (f : Fin k → Fin k ⊕ Fin k)
        (hfg : ∀ j, sameHubPartition k c s (g j) = if f j ∈ s then c else 1 - c) :
        ∑ j : Fin k, assignmentOfPartition (sameHubPartition k c s) (g j) c =
          ∑ j : Fin k, if f j ∈ s then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases hj : f j ∈ s <;> simp [assignmentOfPartition_apply, hfg, hj, hne]
    rw [hind _ Sum.inl (fun _ ↦ by simp [sameHubPartition]),
      hind _ Sum.inr (fun _ ↦ by simp [sameHubPartition])]
    simp only [assignmentOfPartition_apply, sameHubPartition, Fin.cases_zero, ↓reduceIte]
    have hsum_s : (∑ j : Fin k, if Sum.inl j ∈ s then (1 : ℝ) else 0) +
        (∑ j : Fin k, if Sum.inr j ∈ s then (1 : ℝ) else 0) = (s.card : ℝ) := by
      rw [← Fintype.sum_sum_type (f := fun x : Fin k ⊕ Fin k ↦ if x ∈ s then (1 : ℝ) else 0)]
      simp
    linarith
  rw [clusterExcess_def, Fintype.sum_sum_type, hL, hR, hsz]; ring

private lemma sameHubPartition_mem_violatingPartitions {k : ℕ} (hk : 1 ≤ k) (c : Fin 2)
    {s : Finset (Fin k ⊕ Fin k)} (hs : 5 * s.card < 9 * k - 1) :
    sameHubPartition k c s ∈ violatingPartitions (k + 1) := by
  rw [mem_violatingPartitions, isBalanced_iff]; push Not
  refine ⟨c, ?_⟩
  rw [clusterExcess_sameHubPartition]
  have hs_real : 5 * (s.card : ℝ) + 1 < 9 * (k : ℝ) := by
    have : 5 * s.card + 1 < 9 * k := by omega
    exact_mod_cast this
  linarith

private lemma sum_powerset_two_mul_card_sub_sq {α : Type*} (t : Finset α) :
    ∑ s ∈ t.powerset, (2 * (s.card : ℝ) - (t.card : ℝ)) ^ 2 =
      (t.card : ℝ) * (2 : ℝ) ^ t.card := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hdisj : Disjoint t.powerset (t.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      rcases Finset.mem_image.mp hs2 with ⟨s', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hs1 (Finset.mem_insert_self a s'))
    have hinj : Set.InjOn (insert a) (t.powerset : Set (Finset α)) := by
      intro s₁ hs₁ s₂ hs₂ heq
      have h1 : a ∉ s₁ := fun h ↦ ha (Finset.mem_powerset.mp hs₁ h)
      have h2 : a ∉ s₂ := fun h ↦ ha (Finset.mem_powerset.mp hs₂ h)
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (·.erase a) heq
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
      Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have hcomb :
        ∑ s ∈ t.powerset, (2 * (s.card : ℝ) - ((t.card : ℝ) + 1)) ^ 2 +
            ∑ s ∈ t.powerset, (2 * ((insert a s).card : ℝ) - ((t.card : ℝ) + 1)) ^ 2 =
          ∑ s ∈ t.powerset, (2 * (2 * (s.card : ℝ) - (t.card : ℝ)) ^ 2 + 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_powerset.mp hs h)),
        Nat.cast_add, Nat.cast_one]; ring
    rw [hcomb, Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const,
      Finset.card_powerset, nsmul_eq_mul, pow_succ]
    push_cast; ring

private lemma sum_finset_two_mul_card_sub_sq (α : Type*) [Fintype α] :
    ∑ s : Finset α, (2 * (s.card : ℝ) - (Fintype.card α : ℝ)) ^ 2 =
      (Fintype.card α : ℝ) * (2 : ℝ) ^ Fintype.card α := by
  simpa [Finset.powerset_univ] using sum_powerset_two_mul_card_sub_sq (Finset.univ : Finset α)

/-- Integer form of Property (2): for every $2 \le m$, strictly more than $1/3$ of all
$2^{2m}$ binary partitions violate `IsBalanced (twoCliqueSurplus m) 0.5`. -/
theorem card_lt_three_mul_card_violatingPartitions {m : ℕ} (hm : 2 ≤ m) :
    Fintype.card (Fin m ⊕ Fin m → Fin 2) < 3 * (violatingPartitions m).card := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hk : 1 ≤ k := by omega
  let α := Fin k ⊕ Fin k
  let U : Finset (Finset α) := Finset.univ
  let good : Finset (Finset α) := U.filter fun s ↦ 5 * s.card < 9 * k - 1
  let bad : Finset (Finset α) := U.filter fun s ↦ 9 * k - 1 ≤ 5 * s.card
  have hM : Fintype.card α = 2 * k := by
    dsimp [α]; rw [Fintype.card_sum, Fintype.card_fin]; omega
  have hU_card : U.card = 2 ^ (2 * k) := by
    dsimp [U]; rw [Fintype.card_finset, hM]
  have hsplit : good.card + bad.card = U.card := by
    have hdisj : Disjoint good bad := by
      rw [Finset.disjoint_left]; intro s h1 h2
      simp only [good, bad, Finset.mem_filter] at h1 h2; omega
    have hunion : good ∪ bad = U := by
      ext s; simp only [good, bad, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact Nat.lt_or_ge _ _
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hbad_lt : 3 * bad.card < 2 ^ (2 * k) := by
    rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
    · have hsub : bad ⊆ {Finset.univ} := fun s hs ↦ by
        simp only [bad, U, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hle : s.card ≤ 2 := by simpa [hM] using s.card_le_univ
        rw [Finset.mem_singleton]
        exact Finset.eq_univ_of_card s (by rw [hM]; omega)
      have := le_trans (Finset.card_le_card hsub) (Finset.card_singleton _).le; omega
    · have hsub : bad ⊆ {Finset.univ} := fun s hs ↦ by
        simp only [bad, U, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hle : s.card ≤ 4 := by simpa [hM] using s.card_le_univ
        rw [Finset.mem_singleton]
        exact Finset.eq_univ_of_card s (by rw [hM]; omega)
      have := le_trans (Finset.card_le_card hsub) (Finset.card_singleton _).le; omega
    · have hvar := sum_finset_two_mul_card_sub_sq α
      rw [hM] at hvar
      have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      have hterm_le : ∀ s ∈ bad,
          (8 * (k : ℝ) - 2) ^ 2 ≤ 25 * (2 * (s.card : ℝ) - ((2 * k : ℕ) : ℝ)) ^ 2 := by
        intro s hs
        simp only [bad, U, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hs_real : 9 * (k : ℝ) - 1 ≤ 5 * (s.card : ℝ) := by
          have : (9 * k : ℝ) ≤ (5 * s.card + 1 : ℝ) := by
            exact_mod_cast (by omega : 9 * k ≤ 5 * s.card + 1)
          linarith
        have hlin : 8 * (k : ℝ) - 2 ≤ 5 * (2 * (s.card : ℝ) - ((2 * k : ℕ) : ℝ)) := by
          push_cast; linarith
        have hsq := sq_le_sq' (by linarith) hlin
        linarith
      have hsum_bad :
          (bad.card : ℝ) * (8 * (k : ℝ) - 2) ^ 2 ≤ 25 * ((2 * k : ℕ) : ℝ) * (2 : ℝ) ^ (2 * k) := by
        calc (bad.card : ℝ) * (8 * (k : ℝ) - 2) ^ 2
            = ∑ _s ∈ bad, (8 * (k : ℝ) - 2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ s ∈ bad, 25 * (2 * (s.card : ℝ) - ((2 * k : ℕ) : ℝ)) ^ 2 :=
                Finset.sum_le_sum hterm_le
          _ ≤ ∑ s : Finset α, 25 * (2 * (s.card : ℝ) - ((2 * k : ℕ) : ℝ)) ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
          _ = 25 * ((2 * k : ℕ) : ℝ) * (2 : ℝ) ^ (2 * k) := by rw [← Finset.mul_sum, hvar]; ring
      have hquad : 75 * ((2 * k : ℕ) : ℝ) < (8 * (k : ℝ) - 2) ^ 2 := by
        push_cast
        have hprod : (0 : ℝ) ≤ ((k : ℝ) - 3) * (64 * (k : ℝ) + 10) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * k) := by positivity
      have hlt_real : 3 * (bad.card : ℝ) * (8 * (k : ℝ) - 2) ^ 2 <
          (2 : ℝ) ^ (2 * k) * (8 * (k : ℝ) - 2) ^ 2 := by
        have h1 : 3 * (bad.card : ℝ) * (8 * (k : ℝ) - 2) ^ 2 ≤
            75 * ((2 * k : ℕ) : ℝ) * (2 : ℝ) ^ (2 * k) := by linarith
        have h2 := mul_lt_mul_of_pos_right hquad hpow_pos
        linarith
      have h3bad_real : 3 * (bad.card : ℝ) < (2 : ℝ) ^ (2 * k) :=
        lt_of_mul_lt_mul_right hlt_real (by positivity)
      exact_mod_cast h3bad_real
  have hviol_card : 2 * good.card ≤ (violatingPartitions (k + 1)).card := by
    have himg : ((Finset.univ : Finset (Fin 2)) ×ˢ good).card ≤
        (violatingPartitions (k + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun cs ↦ sameHubPartition k cs.1 cs.2) ?_ ?_
      · rintro ⟨c, s⟩ hcs
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, good,
          Finset.mem_filter] at hcs
        exact sameHubPartition_mem_violatingPartitions hk c hcs.2
      · intro a _ b _ hab; exact sameHubPartition_injective k hab
    simpa [Finset.card_product] using himg
  have htotal : Fintype.card (Fin (k + 1) ⊕ Fin (k + 1) → Fin 2) = 4 * 2 ^ (2 * k) := by
    rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    rw [show (k + 1) + (k + 1) = 2 * k + 2 by omega, pow_add]; ring
  change Fintype.card (Fin (k + 1) ⊕ Fin (k + 1) → Fin 2) <
    3 * (violatingPartitions (k + 1)).card
  omega

/-- Property (2): for every $2 \le m$, strictly more than $1/3$ of all $2^{2m}$ binary
partitions violate `IsBalanced (twoCliqueSurplus m) 0.5` at threshold $k = 0.5$. -/
theorem twoClique_more_than_one_third_violate {m : ℕ} (hm : 2 ≤ m) :
    (1 / 3 : ℝ) < ((violatingPartitions m).card : ℝ) /
      (Fintype.card (Fin m ⊕ Fin m → Fin 2) : ℝ) := by
  have hpos : (0 : ℝ) < (Fintype.card (Fin m ⊕ Fin m → Fin 2) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin m ⊕ Fin m → Fin 2)
  rw [lt_div_iff₀ hpos]
  have hlt : (Fintype.card (Fin m ⊕ Fin m → Fin 2) : ℝ) <
      3 * ((violatingPartitions m).card : ℝ) := by
    exact_mod_cast card_lt_three_mul_card_violatingPartitions hm
  linarith

end Papers.arxiv_2212_01625

end
