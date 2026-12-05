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

public import Papers.arxiv_2212_01625.GraphPartitioning
import Mathlib.Tactic

/-!
# Graph Partitioning with Electricity Sharing and Linearized Flow

This module formalizes the power-grid graph partitioning model with electricity sharing
(Section 3.2) together with the cross-cluster edge indicators, cubic inter-partition flow,
off-diagonal partition pair count, ordered edge endpoints, and degree-reduced linear flow
(Section 4.2) from Colucci, van der Linde, and Phillipson (`arXiv:2212.01625v1`,
`main_v1.tex`).

## Main declarations

* `IsSkewSymmetricFlow`, `clusterExcessWithSharing`, `IsBalancedWithSharing`,
  `sum_clusterExcessWithSharing_eq_sum_clusterExcess`, `sum_weights_le_of_isBalancedWithSharing`:
  skew-symmetric inter-partition flows $F(\bm{v}; p, q) = -F(\bm{v}; q, p)$, cluster electricity
  surplus excess with sharing
  $\sum_{n \in V} v_{n,p} w_n + \sum_{q=1}^P F(\bm{v}; p, q) - k \sum_{n \in V} v_{n,p}$,
  and global surplus conservation across partitions.
* `edgeCrossClusterWeight`, `partitionFlow`, `isSkewSymmetricFlow_partitionFlow`:
  cross-cluster edge indicators $v_{n,p} v_{m,q} + v_{m,p} v_{n,q}$ and the cubic
  inter-partition electricity flow $F(\bm{v}, \bm{f}; p, q)$.
* `offDiagPartitionPairs`, `card_offDiagPartitionPairs`,
  `card_offDiagPartitionPairs_ne_sq_sub_one`, `edgeMin`, `edgeMax`, `linearizedFlow`,
  `partitionFlow_eq_linearizedFlow_of_aux_eq`:
  off-diagonal partition pairs $\mathcal{P} = \{(p, q) \in (\mathrm{Fin}\,P)^2 \mid p \ne q\}$
  of cardinality $P(P - 1) = P^2 - P$, ordered edge endpoints $(\min e, \max e)$, and the
  linearized flow $G(\bm{y}, \bm{z}; p, q)$ agreeing with $F(\bm{v}, \bm{f}; p, q)$.

## Source correspondence

* Section 3.2, Eq. (11),
  Eq. (12), and Eq. (13):
  `IsSkewSymmetricFlow`, `IsSkewSymmetricFlow.diag_eq_zero`, `IsSkewSymmetricFlow.sum_sum_eq_zero`,
  `clusterExcessWithSharing`, `IsBalancedWithSharing`,
  `sum_clusterExcessWithSharing_eq_sum_clusterExcess`, `sum_weights_le_of_isBalancedWithSharing`
  (in `Papers.arxiv_2212_01625`).
* Section 4.2, Eq. (20), line 290, and Eqs. (21)–(23):
  `edgeCrossClusterWeight`, `IsBinaryAssignment.isBinary_edgeCrossClusterWeight_of_isOneHot`,
  `IsBinaryAssignment.edgeCrossClusterWeight_mk_eq_one_iff`,
  `IsBinaryAssignment.edgeCrossClusterWeight_mk_eq_zero_iff`,
  `IsBinaryAssignment.sum_erase_edgeCrossClusterWeight_le_one`, `partitionFlow`,
  `partitionFlow_swap`, `partitionFlow_self` (in `Papers.arxiv_2212_01625`).
* Section 4.2, Eqs. (24)–(30) and lines 302, 341–342:
  `offDiagPartitionPairs`, `card_offDiagPartitionPairs`,
  `card_offDiagPartitionPairs_eq_sq_sub_self`, `card_offDiagPartitionPairs_ne_sq_sub_one`,
  `edgeMin`, `edgeMax`, `linearizedFlow`, `partitionFlow_eq_linearizedFlow_of_aux_eq`
  (in `Papers.arxiv_2212_01625`).

## Formalization Notes

* In Section 4.2, lines 341–342, the number of off-diagonal partition pairs
  $\mathcal{P} = \{(p, q) \in \{1, \dots, P\}^2 \mid p \ne q\}$ per edge is printed as $P^2 - 1$,
  whereas removing the $P$ diagonal pairs $(p, p)$ from $\{1, \dots, P\}^2$ yields
  $|\mathcal{P}| = P^2 - P = P(P - 1)$ (`card_offDiagPartitionPairs`,
  `card_offDiagPartitionPairs_ne_sq_sub_one`).
-/

public noncomputable section

namespace Papers.arxiv_2212_01625

open Optimization Optimization.Qubo PaperLib.UnitCommitment

/-! ### 1. Skew-symmetric inter-partition flows and sharing balance -/

/-- A partition flow matrix $F : \mathrm{Fin}\,P \to \mathrm{Fin}\,P \to \mathbb{R}$ is
skew-symmetric if $F(p, q) = -F(q, p)$ for all partitions $p, q \in \mathrm{Fin}\,P$. -/
def IsSkewSymmetricFlow {P : ℕ} (F : Fin P → Fin P → ℝ) : Prop :=
  ∀ p q : Fin P, F p q = -F q p

theorem isSkewSymmetricFlow_def {P : ℕ} (F : Fin P → Fin P → ℝ) :
    IsSkewSymmetricFlow F = ∀ p q : Fin P, F p q = -F q p := by rfl

@[grind =]
theorem isSkewSymmetricFlow_iff {P : ℕ} (F : Fin P → Fin P → ℝ) :
    IsSkewSymmetricFlow F ↔ ∀ p q : Fin P, F p q = -F q p := by rfl

@[simp]
theorem isSkewSymmetricFlow_zero {P : ℕ} :
    IsSkewSymmetricFlow (0 : Fin P → Fin P → ℝ) := fun _ _ ↦ by simp

/-- Any skew-symmetric partition flow vanishes on the diagonal: $F(p, p) = 0$. -/
theorem IsSkewSymmetricFlow.diag_eq_zero {P : ℕ} {F : Fin P → Fin P → ℝ}
    (hF : IsSkewSymmetricFlow F) (p : Fin P) : F p p = 0 := by
  have h := hF p p
  linarith

/-- For a skew-symmetric partition flow, the sum over all $q \in \mathrm{Fin}\,P$ coincides with
the sum over $q \ne p$. -/
theorem IsSkewSymmetricFlow.sum_eq_sum_erase {P : ℕ} {F : Fin P → Fin P → ℝ}
    (hF : IsSkewSymmetricFlow F) (p : Fin P) :
    ∑ q : Fin P, F p q = ∑ q ∈ Finset.univ.erase p, F p q := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), hF.diag_eq_zero p, zero_add]

/-- Reversing orientation in the off-diagonal sum of a skew-symmetric flow negates the sum. -/
theorem IsSkewSymmetricFlow.sum_erase_swap {P : ℕ} {F : Fin P → Fin P → ℝ}
    (hF : IsSkewSymmetricFlow F) (p : Fin P) :
    ∑ q ∈ Finset.univ.erase p, F q p = -∑ q ∈ Finset.univ.erase p, F p q := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ hF q p

/-- The total flow $\sum_{p=1}^P \sum_{q=1}^P F(p, q)$ of a skew-symmetric flow across all pairs of
partitions vanishes. -/
theorem IsSkewSymmetricFlow.sum_sum_eq_zero {P : ℕ} {F : Fin P → Fin P → ℝ}
    (hF : IsSkewSymmetricFlow F) : ∑ p : Fin P, ∑ q : Fin P, F p q = 0 := by
  have hneg : (∑ p : Fin P, ∑ q : Fin P, F p q) = -(∑ p : Fin P, ∑ q : Fin P, F p q) := by
    calc
      (∑ p : Fin P, ∑ q : Fin P, F p q)
        = ∑ p : Fin P, ∑ q : Fin P, (-F q p) :=
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ hF p q
      _ = -(∑ p : Fin P, ∑ q : Fin P, F p q) := by
          simp only [Finset.sum_neg_distrib]
          rw [Finset.sum_comm]
  linarith

/-- The electricity surplus excess
$\sum_{n \in V} v_{n,p} w_n + \sum_{q=1}^P F(\bm{v}; p, q) - k \sum_{n \in V} v_{n,p}$
of partition $p$ in the graph partitioning model with electricity sharing. -/
def clusterExcessWithSharing {V : Type*} [Fintype V] {P : ℕ} (w : V → ℝ) (k : ℝ)
    (F : (V → Fin P → ℝ) → Fin P → Fin P → ℝ) (v : V → Fin P → ℝ) (p : Fin P) : ℝ :=
  ∑ n : V, v n p * w n + ∑ q : Fin P, F v p q - k * ∑ n : V, v n p

theorem clusterExcessWithSharing_def {V : Type*} [Fintype V] {P : ℕ} (w : V → ℝ) (k : ℝ)
    (F : (V → Fin P → ℝ) → Fin P → Fin P → ℝ) (v : V → Fin P → ℝ) (p : Fin P) :
    clusterExcessWithSharing w k F v p =
      ∑ n : V, v n p * w n + ∑ q : Fin P, F v p q - k * ∑ n : V, v n p := by rfl

/-- The cluster excess with electricity sharing decomposes as the cluster excess without sharing
plus the net flow $\sum_{q=1}^P F(\bm{v}; p, q)$. -/
theorem clusterExcessWithSharing_eq_clusterExcess_add_flow {V : Type*} [Fintype V] {P : ℕ}
    (w : V → ℝ) (k : ℝ) (F : (V → Fin P → ℝ) → Fin P → Fin P → ℝ)
    (v : V → Fin P → ℝ) (p : Fin P) :
    clusterExcessWithSharing w k F v p = clusterExcess w k v p + ∑ q : Fin P, F v p q := by
  rw [clusterExcessWithSharing_def, clusterExcess_def]
  ring

/-- When $F(\bm{v}; \cdot, \cdot)$ is skew-symmetric, the self-flow $F(\bm{v}; p, p)$ vanishes and
the cluster excess with sharing sums only over $q \ne p$. -/
theorem clusterExcessWithSharing_of_skew {V : Type*} [Fintype V] {P : ℕ}
    (w : V → ℝ) (k : ℝ) (F : (V → Fin P → ℝ) → Fin P → Fin P → ℝ)
    (v : V → Fin P → ℝ) (hF : IsSkewSymmetricFlow (F v)) (p : Fin P) :
    clusterExcessWithSharing w k F v p =
      clusterExcess w k v p + ∑ q ∈ Finset.univ.erase p, F v p q := by
  rw [clusterExcessWithSharing_eq_clusterExcess_add_flow, hF.sum_eq_sum_erase]

/-- When the inter-partition flow vanishes identically, `clusterExcessWithSharing` reduces to
`clusterExcess`. -/
@[simp]
theorem clusterExcessWithSharing_zero {V : Type*} [Fintype V] {P : ℕ}
    (w : V → ℝ) (k : ℝ) (v : V → Fin P → ℝ) (p : Fin P) :
    clusterExcessWithSharing w k 0 v p = clusterExcess w k v p := by
  rw [clusterExcessWithSharing_eq_clusterExcess_add_flow]
  simp

/-- The balancing constraint with electricity sharing:
$\sum_{n \in V} v_{n,p} w_n + \sum_{q=1}^P F(\bm{v}; p, q) - k \sum_{n \in V} v_{n,p} \le 0$
for every partition $p \in \mathrm{Fin}\,P$. -/
def IsBalancedWithSharing {V : Type*} [Fintype V] {P : ℕ} (w : V → ℝ) (k : ℝ)
    (F : (V → Fin P → ℝ) → Fin P → Fin P → ℝ) (v : V → Fin P → ℝ) : Prop :=
  ∀ p : Fin P, clusterExcessWithSharing w k F v p ≤ 0

theorem isBalancedWithSharing_def {V : Type*} [Fintype V] {P : ℕ} (w : V → ℝ) (k : ℝ)
    (F : (V → Fin P → ℝ) → Fin P → Fin P → ℝ) (v : V → Fin P → ℝ) :
    IsBalancedWithSharing w k F v = ∀ p : Fin P, clusterExcessWithSharing w k F v p ≤ 0 := by rfl

@[grind =]
theorem isBalancedWithSharing_iff {V : Type*} [Fintype V] {P : ℕ} (w : V → ℝ) (k : ℝ)
    (F : (V → Fin P → ℝ) → Fin P → Fin P → ℝ) (v : V → Fin P → ℝ) :
    IsBalancedWithSharing w k F v ↔ ∀ p : Fin P, clusterExcessWithSharing w k F v p ≤ 0 := by rfl

/-- When the inter-partition flow vanishes identically, the balancing constraint with electricity
sharing reduces to `IsBalanced` without sharing. -/
@[simp]
theorem isBalancedWithSharing_zero_iff {V : Type*} [Fintype V] {P : ℕ}
    (w : V → ℝ) (k : ℝ) (v : V → Fin P → ℝ) :
    IsBalancedWithSharing w k 0 v ↔ IsBalanced w k v := by
  simp [isBalancedWithSharing_iff, isBalanced_iff]

/-- Under any skew-symmetric flow $F(\bm{v}; \cdot, \cdot)$, the sum of cluster excesses with
electricity sharing across all partitions equals the sum of cluster excesses without sharing. -/
theorem sum_clusterExcessWithSharing_eq_sum_clusterExcess {V : Type*} [Fintype V] {P : ℕ}
    (w : V → ℝ) (k : ℝ) (F : (V → Fin P → ℝ) → Fin P → Fin P → ℝ)
    (v : V → Fin P → ℝ) (hF : IsSkewSymmetricFlow (F v)) :
    ∑ p : Fin P, clusterExcessWithSharing w k F v p = ∑ p : Fin P, clusterExcess w k v p := by
  simp_rw [clusterExcessWithSharing_eq_clusterExcess_add_flow]
  rw [Finset.sum_add_distrib, hF.sum_sum_eq_zero, add_zero]

/-- Under the one-hot constraint, the sum of cluster excesses across all partitions equals the
global excess $\sum_{n \in V} w_n - k |V|$. -/
theorem sum_clusterExcess_of_isOneHot {V : Type*} [Fintype V] {P : ℕ}
    (w : V → ℝ) (k : ℝ) {v : V → Fin P → ℝ} (hoh : IsOneHot v) :
    ∑ p : Fin P, clusterExcess w k v p = ∑ n : V, w n - k * (Fintype.card V : ℝ) := by
  simp_rw [clusterExcess_def]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : (∑ p : Fin P, ∑ n : V, v n p * w n) = ∑ n : V, w n := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_mul, (isOneHot_iff v).mp hoh n, one_mul]
  have h2 : (∑ p : Fin P, ∑ n : V, v n p) = (Fintype.card V : ℝ) := by
    simpa [clusterSize_def] using sum_clusterSize_eq_card hoh
  rw [h1, h2]

/-- Global necessary condition for feasibility with electricity sharing: if a one-hot assignment
$\bm{v}$ is balanced under a skew-symmetric inter-partition flow, then the total network surplus
$\sum_{n \in V} w_n$ is at most $k |V|$. -/
theorem sum_weights_le_of_isBalancedWithSharing {V : Type*} [Fintype V] {P : ℕ}
    (w : V → ℝ) (k : ℝ) (F : (V → Fin P → ℝ) → Fin P → Fin P → ℝ)
    {v : V → Fin P → ℝ} (hoh : IsOneHot v) (hF : IsSkewSymmetricFlow (F v))
    (hbal : IsBalancedWithSharing w k F v) :
    ∑ n : V, w n ≤ k * (Fintype.card V : ℝ) := by
  have hsum_le : ∑ p : Fin P, clusterExcessWithSharing w k F v p ≤ 0 :=
    Finset.sum_nonpos fun p _ ↦ (isBalancedWithSharing_iff w k F v).mp hbal p
  rw [sum_clusterExcessWithSharing_eq_sum_clusterExcess w k F v hF,
    sum_clusterExcess_of_isOneHot w k hoh] at hsum_le
  linarith

/-! ### 2. Cross-cluster edge indicators and cubic partition flow -/

/-- The cross-cluster edge co-membership indicator
$v_{n,p} v_{m,q} + v_{m,p} v_{n,q}$ for an undirected edge $e = \{n, m\} \in \mathrm{Sym2}\,V$ and
partitions $p, q \in \mathrm{Fin}\,P$. -/
def edgeCrossClusterWeight {V : Type*} {P : ℕ} (v : V → Fin P → ℝ) (p q : Fin P)
    (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun n m ↦ v n p * v m q + v m p * v n q,
    fun n m ↦ add_comm (v n p * v m q) (v m p * v n q)⟩ e

theorem edgeCrossClusterWeight_def {V : Type*} {P : ℕ} (v : V → Fin P → ℝ) (p q : Fin P)
    (e : Sym2 V) :
    edgeCrossClusterWeight v p q e =
      Sym2.lift ⟨fun n m ↦ v n p * v m q + v m p * v n q,
        fun n m ↦ add_comm (v n p * v m q) (v m p * v n q)⟩ e := by rfl

@[simp]
theorem edgeCrossClusterWeight_mk {V : Type*} {P : ℕ} (v : V → Fin P → ℝ)
    (p q : Fin P) (n m : V) :
    edgeCrossClusterWeight v p q s(n, m) = v n p * v m q + v m p * v n q := by rfl

/-- The cross-cluster edge weight is symmetric under swapping the partitions $p$ and $q$. -/
theorem edgeCrossClusterWeight_comm {V : Type*} {P : ℕ} (v : V → Fin P → ℝ)
    (p q : Fin P) (e : Sym2 V) :
    edgeCrossClusterWeight v q p e = edgeCrossClusterWeight v p q e := by
  induction e using Sym2.ind with
  | _ n m =>
    simp only [edgeCrossClusterWeight_mk]
    ring

/-- On the diagonal $p = q$, the cross-cluster weight equals twice the intra-cluster weight
`edgeSameClusterWeight`. -/
theorem edgeCrossClusterWeight_self {V : Type*} {P : ℕ} (v : V → Fin P → ℝ)
    (p : Fin P) (e : Sym2 V) :
    edgeCrossClusterWeight v p p e = 2 * edgeSameClusterWeight v p e := by
  induction e using Sym2.ind with
  | _ n m =>
    simp only [edgeCrossClusterWeight_mk, edgeSameClusterWeight_mk]
    ring

/-- For a binary partition assignment, `edgeCrossClusterWeight v p q e` is nonnegative. -/
theorem edgeCrossClusterWeight_nonneg {V : Type*} {P : ℕ} {v : V → Fin P → ℝ}
    (hv : IsBinaryAssignment v) (p q : Fin P) (e : Sym2 V) :
    0 ≤ edgeCrossClusterWeight v p q e := by
  induction e using Sym2.ind with
  | _ n m =>
    simp only [edgeCrossClusterWeight_mk]
    exact add_nonneg (mul_nonneg (hv.nonneg n p) (hv.nonneg m q))
      (mul_nonneg (hv.nonneg m p) (hv.nonneg n q))

/-- For a binary one-hot assignment and distinct clusters $p \ne q$, the two cross-cluster product
terms $v_{n,p} v_{m,q}$ and $v_{m,p} v_{n,q}$ cannot both be nonzero. -/
theorem IsBinaryAssignment.mul_cross_eq_zero_of_isOneHot {V : Type*} {P : ℕ}
    {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v) (hoh : IsOneHot v)
    (n m : V) {p q : Fin P} (hpq : p ≠ q) :
    (v n p * v m q) * (v m p * v n q) = 0 := by
  calc
    (v n p * v m q) * (v m p * v n q) = (v n p * v n q) * (v m p * v m q) := by ring
    _ = 0 * 0 := by
        rw [hv.mul_eq_zero_of_isOneHot hoh n hpq, hv.mul_eq_zero_of_isOneHot hoh m hpq]
    _ = 0 := by ring

/-- For a binary one-hot assignment and distinct clusters $p \ne q$, the cross-cluster indicator
$v_{n,p} v_{m,q} + v_{m,p} v_{n,q}$ is binary ($\in \{0, 1\}$). -/
theorem IsBinaryAssignment.isBinary_edgeCrossClusterWeight_of_isOneHot {V : Type*} {P : ℕ}
    {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v) (hoh : IsOneHot v)
    {p q : Fin P} (hpq : p ≠ q) (e : Sym2 V) :
    IsBinary (edgeCrossClusterWeight v p q e) := by
  induction e using Sym2.ind with
  | _ n m =>
    simp only [edgeCrossClusterWeight_mk]
    have hbin := (isBinaryAssignment_iff v).mp hv
    have h1 : IsBinary (v n p * v m q) := (hbin n p).mul (hbin m q)
    have h2 : IsBinary (v m p * v n q) := (hbin m p).mul (hbin n q)
    have hprod := hv.mul_cross_eq_zero_of_isOneHot hoh n m hpq
    rcases (isBinary_iff _).mp h1 with h10 | h11 <;>
      rcases (isBinary_iff _).mp h2 with h20 | h21
    · rw [h10, h20, add_zero]; exact isBinary_zero
    · rw [h10, h21, zero_add]; exact isBinary_one
    · rw [h11, h20, add_zero]; exact isBinary_one
    · rw [h11, h21] at hprod; norm_num at hprod

/-- For a binary one-hot assignment and distinct clusters $p \ne q$, the cross-cluster indicator
$v_{n,p} v_{m,q} + v_{m,p} v_{n,q}$ equals $1$ if and only if $\{n, m\}$ connects partition $p$ and
partition $q$. -/
theorem IsBinaryAssignment.edgeCrossClusterWeight_mk_eq_one_iff {V : Type*} {P : ℕ}
    {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v) (hoh : IsOneHot v)
    {p q : Fin P} (hpq : p ≠ q) (n m : V) :
    edgeCrossClusterWeight v p q s(n, m) = 1 ↔
      (v n p = 1 ∧ v m q = 1) ∨ (v m p = 1 ∧ v n q = 1) := by
  simp only [edgeCrossClusterWeight_mk]
  have hbin := (isBinaryAssignment_iff v).mp hv
  have hprod := hv.mul_cross_eq_zero_of_isOneHot hoh n m hpq
  rcases (isBinary_iff _).mp (hbin n p) with hnp | hnp <;>
    rcases (isBinary_iff _).mp (hbin m q) with hmq | hmq <;>
    rcases (isBinary_iff _).mp (hbin m p) with hmp | hmp <;>
    rcases (isBinary_iff _).mp (hbin n q) with hnq | hnq <;>
    simp_all

/-- For a binary one-hot assignment and distinct clusters $p \ne q$, the cross-cluster indicator
$v_{n,p} v_{m,q} + v_{m,p} v_{n,q}$ equals $0$ if and only if $\{n, m\}$ is not an edge between
partition $p$ and partition $q$. -/
theorem IsBinaryAssignment.edgeCrossClusterWeight_mk_eq_zero_iff {V : Type*} {P : ℕ}
    {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v) (hoh : IsOneHot v)
    {p q : Fin P} (hpq : p ≠ q) (n m : V) :
    edgeCrossClusterWeight v p q s(n, m) = 0 ↔
      ¬ ((v n p = 1 ∧ v m q = 1) ∨ (v m p = 1 ∧ v n q = 1)) := by
  rw [← hv.edgeCrossClusterWeight_mk_eq_one_iff hoh hpq n m]
  rcases (isBinary_iff _).mp
    (hv.isBinary_edgeCrossClusterWeight_of_isOneHot hoh hpq s(n, m)) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For a binary one-hot assignment, any undirected edge $e = \{n, m\} \in \mathrm{Sym2}\,V$, and
any fixed partition $p$, the sum of cross-cluster weights over all $q \ne p$ is at most $1$. -/
theorem IsBinaryAssignment.sum_erase_edgeCrossClusterWeight_le_one {V : Type*} {P : ℕ}
    {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v) (hoh : IsOneHot v)
    (p : Fin P) (e : Sym2 V) :
    ∑ q ∈ Finset.univ.erase p, edgeCrossClusterWeight v p q e ≤ 1 := by
  induction e using Sym2.ind with
  | _ n m =>
    have hsub :
        ∑ q ∈ Finset.univ.erase p, edgeCrossClusterWeight v p q s(n, m) =
          v n p * (1 - v m p) + v m p * (1 - v n p) := by
      simp only [edgeCrossClusterWeight_mk]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hm_erase : ∑ q ∈ Finset.univ.erase p, v m q = 1 - v m p := by
        have h := Finset.add_sum_erase Finset.univ (fun q ↦ v m q) (Finset.mem_univ p)
        linarith [(isOneHot_iff v).mp hoh m]
      have hn_erase : ∑ q ∈ Finset.univ.erase p, v n q = 1 - v n p := by
        have h := Finset.add_sum_erase Finset.univ (fun q ↦ v n q) (Finset.mem_univ p)
        linarith [(isOneHot_iff v).mp hoh n]
      rw [hm_erase, hn_erase]
    rw [hsub]
    have hbin := (isBinaryAssignment_iff v).mp hv
    rcases (isBinary_iff _).mp (hbin n p) with hnp | hnp <;>
      rcases (isBinary_iff _).mp (hbin m p) with hmp | hmp <;>
      norm_num [hnp, hmp]

/-- The cubic inter-partition electricity flow function
$F(\bm{v}, \bm{f}; p, q) = \sum_{\{n,m\} \in E} w_{n,m} (f_{n,m,p} - f_{n,m,q})
(v_{n,p} v_{m,q} + v_{m,p} v_{n,q})$ between partition $p$ and partition $q$. -/
def partitionFlow {V : Type*} [Fintype V] {P : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (wE : Sym2 V → ℝ) (v : V → Fin P → ℝ) (f : Sym2 V → Fin P → ℝ) (p q : Fin P) : ℝ :=
  ∑ e ∈ G.edgeFinset, wE e * (f e p - f e q) * edgeCrossClusterWeight v p q e

theorem partitionFlow_def {V : Type*} [Fintype V] {P : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (wE : Sym2 V → ℝ) (v : V → Fin P → ℝ)
    (f : Sym2 V → Fin P → ℝ) (p q : Fin P) :
    partitionFlow G wE v f p q =
      ∑ e ∈ G.edgeFinset, wE e * (f e p - f e q) * edgeCrossClusterWeight v p q e := by rfl

/-- The inter-partition flow $F(\bm{v}, \bm{f}; p, q)$ is skew-symmetric:
$F(\bm{v}, \bm{f}; q, p) = -F(\bm{v}, \bm{f}; p, q)$. -/
theorem partitionFlow_swap {V : Type*} [Fintype V] {P : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (wE : Sym2 V → ℝ) (v : V → Fin P → ℝ)
    (f : Sym2 V → Fin P → ℝ) (p q : Fin P) :
    partitionFlow G wE v f q p = -partitionFlow G wE v f p q := by
  rw [partitionFlow_def, partitionFlow_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [edgeCrossClusterWeight_comm v q p e]
  ring

/-- The inter-partition flow $F(\bm{v}, \bm{f}; \cdot, \cdot)$ satisfies `IsSkewSymmetricFlow`. -/
theorem isSkewSymmetricFlow_partitionFlow {V : Type*} [Fintype V] {P : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (wE : Sym2 V → ℝ)
    (v : V → Fin P → ℝ) (f : Sym2 V → Fin P → ℝ) :
    IsSkewSymmetricFlow (partitionFlow G wE v f) :=
  fun p q ↦ partitionFlow_swap G wE v f q p

/-- The self-flow $F(\bm{v}, \bm{f}; p, p)$ from a partition $p$ to itself vanishes. -/
@[simp]
theorem partitionFlow_self {V : Type*} [Fintype V] {P : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (wE : Sym2 V → ℝ) (v : V → Fin P → ℝ)
    (f : Sym2 V → Fin P → ℝ) (p : Fin P) :
    partitionFlow G wE v f p p = 0 :=
  (isSkewSymmetricFlow_partitionFlow G wE v f).diag_eq_zero p

/-! ### 3. Off-diagonal partition pairs, ordered edge endpoints, and linearized flow -/

/-- The finite set $\mathcal{P} = \{(p, q) \in (\mathrm{Fin}\,P)^2 \mid p \ne q\}$ of distinct
ordered partition pairs. -/
def offDiagPartitionPairs (P : ℕ) : Finset (Fin P × Fin P) :=
  Finset.univ.filter fun pq ↦ pq.1 ≠ pq.2

theorem offDiagPartitionPairs_def (P : ℕ) :
    offDiagPartitionPairs P = Finset.univ.filter fun pq ↦ pq.1 ≠ pq.2 := by rfl

@[simp, grind =]
theorem mem_offDiagPartitionPairs_iff {P : ℕ} (pq : Fin P × Fin P) :
    pq ∈ offDiagPartitionPairs P ↔ pq.1 ≠ pq.2 := by
  simp [offDiagPartitionPairs_def]

/-- The cardinality of $\mathcal{P} = \{(p, q) \in (\mathrm{Fin}\,P)^2 \mid p \ne q\}$ is
$P(P - 1)$. -/
theorem card_offDiagPartitionPairs (P : ℕ) :
    (offDiagPartitionPairs P).card = P * (P - 1) := by
  have hsdiff :
      offDiagPartitionPairs P =
        Finset.univ \ Finset.univ.image (fun p : Fin P ↦ (p, p)) := by
    ext ⟨p, q⟩
    simp [offDiagPartitionPairs_def, eq_comm]
  rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
    Finset.card_image_of_injective _ (fun p q h ↦ (Prod.mk.injEq p p q q).mp h |>.1)]
  simp [Nat.mul_sub]

/-- Equivalently, $|\mathcal{P}| = P^2 - P$. -/
theorem card_offDiagPartitionPairs_eq_sq_sub_self (P : ℕ) :
    (offDiagPartitionPairs P).card = P ^ 2 - P := by
  rw [card_offDiagPartitionPairs, sq, Nat.mul_sub, mul_one]

/-- For $P \ge 2$ partitions, the cardinality $|\mathcal{P}| = P(P - 1) = P^2 - P$ differs from
$P^2 - 1$. -/
theorem card_offDiagPartitionPairs_ne_sq_sub_one {P : ℕ} (hP : 2 ≤ P) :
    (offDiagPartitionPairs P).card ≠ P ^ 2 - 1 := by
  rw [card_offDiagPartitionPairs_eq_sq_sub_self]
  have hsq : P < P ^ 2 := by nlinarith
  omega

/-- Canonical smaller endpoint $\min(n, m)$ of an undirected pair
$e = \{n, m\} \in \mathrm{Sym2}\,V$ on a linearly ordered vertex type $V$. -/
def edgeMin {V : Type*} [LinearOrder V] (e : Sym2 V) : V :=
  Sym2.lift ⟨min, min_comm⟩ e

theorem edgeMin_def {V : Type*} [LinearOrder V] (e : Sym2 V) :
    edgeMin e = Sym2.lift ⟨min, min_comm⟩ e := by rfl

@[simp]
theorem edgeMin_mk {V : Type*} [LinearOrder V] (n m : V) :
    edgeMin s(n, m) = min n m := by rfl

/-- Canonical larger endpoint $\max(n, m)$ of an undirected pair
$e = \{n, m\} \in \mathrm{Sym2}\,V$ on a linearly ordered vertex type $V$. -/
def edgeMax {V : Type*} [LinearOrder V] (e : Sym2 V) : V :=
  Sym2.lift ⟨max, max_comm⟩ e

theorem edgeMax_def {V : Type*} [LinearOrder V] (e : Sym2 V) :
    edgeMax e = Sym2.lift ⟨max, max_comm⟩ e := by rfl

@[simp]
theorem edgeMax_mk {V : Type*} [LinearOrder V] (n m : V) :
    edgeMax s(n, m) = max n m := by rfl

/-- Reconstructing an undirected pair $e \in \mathrm{Sym2}\,V$ from its ordered endpoints
`edgeMin e` and `edgeMax e`. -/
@[simp]
theorem mk_edgeMin_edgeMax {V : Type*} [LinearOrder V] (e : Sym2 V) :
    s(edgeMin e, edgeMax e) = e := by
  induction e using Sym2.ind with
  | _ n m =>
    simp only [edgeMin_mk, edgeMax_mk]
    rcases le_total n m with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, Sym2.eq_swap]

/-- Expressing `edgeCrossClusterWeight v p q e` in terms of the canonically ordered endpoints
`edgeMin e` and `edgeMax e`. -/
theorem edgeCrossClusterWeight_eq_edgeMin_edgeMax {V : Type*} [LinearOrder V] {P : ℕ}
    (v : V → Fin P → ℝ) (p q : Fin P) (e : Sym2 V) :
    edgeCrossClusterWeight v p q e =
      v (edgeMin e) p * v (edgeMax e) q + v (edgeMax e) p * v (edgeMin e) q := by
  conv_lhs => rw [← mk_edgeMin_edgeMax e, edgeCrossClusterWeight_mk]

/-- The degree-reduced linear flow function
$G(\bm{y}, \bm{z}; p, q) = \sum_{\{n,m\} \in E} w_{n,m}
(y_{n,m,p,q} + z_{n,m,p,q} - y_{n,m,q,p} - z_{n,m,q,p})$. -/
def linearizedFlow {V : Type*} [Fintype V] {P : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (wE : Sym2 V → ℝ) (y z : Sym2 V → Fin P → Fin P → ℝ) (p q : Fin P) : ℝ :=
  ∑ e ∈ G.edgeFinset, wE e * (y e p q + z e p q - y e q p - z e q p)

theorem linearizedFlow_def {V : Type*} [Fintype V] {P : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (wE : Sym2 V → ℝ) (y z : Sym2 V → Fin P → Fin P → ℝ)
    (p q : Fin P) :
    linearizedFlow G wE y z p q =
      ∑ e ∈ G.edgeFinset, wE e * (y e p q + z e p q - y e q p - z e q p) := by rfl

/-- The linearized flow $G(\bm{y}, \bm{z}; p, q)$ is skew-symmetric in $(p, q)$. -/
theorem linearizedFlow_swap {V : Type*} [Fintype V] {P : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (wE : Sym2 V → ℝ) (y z : Sym2 V → Fin P → Fin P → ℝ)
    (p q : Fin P) :
    linearizedFlow G wE y z q p = -linearizedFlow G wE y z p q := by
  rw [linearizedFlow_def, linearizedFlow_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ring

/-- The linearized flow $G(\bm{y}, \bm{z}; \cdot, \cdot)$ satisfies `IsSkewSymmetricFlow`. -/
theorem isSkewSymmetricFlow_linearizedFlow {V : Type*} [Fintype V] {P : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (wE : Sym2 V → ℝ)
    (y z : Sym2 V → Fin P → Fin P → ℝ) :
    IsSkewSymmetricFlow (linearizedFlow G wE y z) :=
  fun p q ↦ linearizedFlow_swap G wE y z q p

/-- The linearized self-flow $G(\bm{y}, \bm{z}; p, p)$ vanishes. -/
@[simp]
theorem linearizedFlow_self {V : Type*} [Fintype V] {P : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (wE : Sym2 V → ℝ) (y z : Sym2 V → Fin P → Fin P → ℝ) (p : Fin P) :
    linearizedFlow G wE y z p p = 0 :=
  (isSkewSymmetricFlow_linearizedFlow G wE y z).diag_eq_zero p

/-- Whenever the auxiliary variables $\bm{a}, \bm{y}, \bm{z}$ satisfy the defining product
identities on every edge $e \in E$ and distinct partition pair $(p, q) \in \mathcal{P}$, the
cubic flow `partitionFlow G wE v f p q` equals the linearized flow
`linearizedFlow G wE y z p q`. -/
theorem partitionFlow_eq_linearizedFlow_of_aux_eq {V : Type*} [Fintype V] [LinearOrder V] {P : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (wE : Sym2 V → ℝ)
    {v : V → Fin P → ℝ} {f : Sym2 V → Fin P → ℝ}
    {y z a : Sym2 V → Fin P → Fin P → ℝ}
    (haux : ∀ e ∈ G.edgeFinset, ∀ p q : Fin P, p ≠ q →
      v (edgeMin e) p * v (edgeMax e) q = a e p q ∧
        f e p * a e p q = y e p q ∧
        f e p * a e q p = z e p q)
    (p q : Fin P) :
    partitionFlow G wE v f p q = linearizedFlow G wE y z p q := by
  by_cases hpq : p = q
  · subst hpq
    simp
  · rw [partitionFlow_def, linearizedFlow_def]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rcases haux e he p q hpq with ⟨ha_pq, hy_pq, hz_pq⟩
    rcases haux e he q p (Ne.symm hpq) with ⟨ha_qp, hy_qp, hz_qp⟩
    rw [edgeCrossClusterWeight_eq_edgeMin_edgeMax,
      mul_comm (v (edgeMax e) p) (v (edgeMin e) q),
      ha_pq, ha_qp, ← hy_pq, ← hz_pq, ← hy_qp, ← hz_qp]
    ring

end Papers.arxiv_2212_01625

end
