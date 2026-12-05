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

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2212_01625.InequalityPenalty
import Mathlib.Tactic

/-!
# Graph Partitioning Model for Power Grids Without Electricity Sharing

This module formalizes the power-grid graph partitioning model without electricity sharing
(Section 3.1) and the objective and one-hot penalty components of its QUBO formulation
(Section 4.1) from Colucci, van der Linde, and Phillipson (`arXiv:2212.01625v1`,
`main_v1.tex`).

## Main declarations

* `Papers.arxiv_2212_01625.IsBinaryAssignment`,
  `Papers.arxiv_2212_01625.IsOneHot`,
  `Papers.arxiv_2212_01625.oneHotPenalty`,
  `Papers.arxiv_2212_01625.assignmentOfPartition`:
  binary partition assignments $\bm{v} \in \{0, 1\}^{V \times P}$, one-hot constraint
  $\sum_{p} v_{n,p} = 1$, quadratic penalty $P_{\mathrm{oh}}(\bm{v})$, unique-cluster
  characterization, and bijection with partition maps $\pi : V \to \mathrm{Fin}\,P$.
* `Papers.arxiv_2212_01625.clusterSize`,
  `Papers.arxiv_2212_01625.edgeSameClusterWeight`,
  `Papers.arxiv_2212_01625.internalEdgeSum`,
  `Papers.arxiv_2212_01625.cutEdgeWeight`,
  `Papers.arxiv_2212_01625.partitionObjective`,
  `Papers.arxiv_2212_01625.partitionObjectivePerCluster`:
  cluster sizes, cut-edge count, graph partitioning objective Hamiltonian $H(\bm{v})$, and
  comparison with the per-cluster sum scope reading.
* `Papers.arxiv_2212_01625.clusterExcess`,
  `Papers.arxiv_2212_01625.IsBalanced`,
  `Papers.arxiv_2212_01625.balanceLowerBound`:
  cluster surplus excess $\sum_{n \in V} v_{n,p} w_n - k \sum_{n \in V} v_{n,p}$,
  self-sufficiency balancing constraint, and lower bound constant
  $c = \frac{1}{2} \sum_{n \in V} (w_n - k - |w_n - k|)$.

## Source correspondence

* Section 3.1, Eq. (8),
  Eq. (9), and Eq. (10):
  `Papers.arxiv_2212_01625.IsBinaryAssignment`,
  `Papers.arxiv_2212_01625.partitionObjective`,
  `Papers.arxiv_2212_01625.partitionObjectivePerCluster`,
  `Papers.arxiv_2212_01625.IsOneHot`,
  `Papers.arxiv_2212_01625.IsBinaryAssignment.isOneHot_iff_existsUnique`,
  `Papers.arxiv_2212_01625.clusterExcess`,
  `Papers.arxiv_2212_01625.IsBalanced`,
  `Papers.arxiv_2212_01625.clusterExcess_le_zero_iff_avg_le`.
* Section 4.1,
  Eq. (15), Eq. (16), and Eq. (17):
  `Papers.arxiv_2212_01625.oneHotPenalty`,
  `Papers.arxiv_2212_01625.oneHotPenalty_eq_zero_iff`,
  `Papers.arxiv_2212_01625.balanceLowerBound`,
  `Papers.arxiv_2212_01625.balanceLowerBound_eq_sum_neg`,
  `Papers.arxiv_2212_01625.balanceLowerBound_le_clusterExcess`.

## Formalization Notes

* In Eq. (8) and Eq. (15), parentheses around
  $\sum_{p=1}^P$ are omitted so $p$ in the second summand appears outside an explicit outer sum.
  Under the cut-edge cost interpretation of Tanjo et al. (2016) (`partitionObjective`), the two
  summands sum over $p$ cleanly; under the per-cluster distribution reading
  (`partitionObjectivePerCluster`), the two differ only by the constant $\beta (P - 1) |E|$
  (`partitionObjectivePerCluster_eq_add_const`).
-/

public noncomputable section

namespace Papers.arxiv_2212_01625

open Optimization Optimization.Qubo PaperLib.UnitCommitment

/-! ### 1. Binary partition assignments -/

/-- A partition assignment matrix $\bm{v} : V \to \mathrm{Fin}\,P \to \mathbb{R}$ is binary
($\bm{v} \in \{0, 1\}^{V \times P}$) if $v_{n,p} \in \{0, 1\}$ for all $n \in V$ and
$p \in \mathrm{Fin}\,P$. -/
def IsBinaryAssignment {V : Type*} {P : ℕ} (v : V → Fin P → ℝ) : Prop :=
  ∀ (n : V) (p : Fin P), IsBinary (v n p)

theorem isBinaryAssignment_def {V : Type*} {P : ℕ} (v : V → Fin P → ℝ) :
    IsBinaryAssignment v = ∀ (n : V) (p : Fin P), IsBinary (v n p) := by rfl

@[grind =]
theorem isBinaryAssignment_iff {V : Type*} {P : ℕ} (v : V → Fin P → ℝ) :
    IsBinaryAssignment v ↔ ∀ (n : V) (p : Fin P), IsBinary (v n p) := by rfl

/-- `IsBinaryAssignment` agrees with the canonical `UnitCommitment.IsBinaryMatrix` predicate. -/
theorem isBinaryAssignment_iff_isBinaryMatrix {V : Type*} {P : ℕ} (v : V → Fin P → ℝ) :
    IsBinaryAssignment v ↔ IsBinaryMatrix v := by rfl

@[simp]
theorem isBinaryAssignment_zero {V : Type*} {P : ℕ} :
    IsBinaryAssignment (0 : V → Fin P → ℝ) := fun _ _ ↦ isBinary_zero

/-- Every entry $v_{n,p}$ of a binary partition assignment is nonnegative. -/
theorem IsBinaryAssignment.nonneg {V : Type*} {P : ℕ} {v : V → Fin P → ℝ}
    (hv : IsBinaryAssignment v) (n : V) (p : Fin P) : 0 ≤ v n p :=
  (hv n p).nonneg

/-- Every entry $v_{n,p}$ of a binary partition assignment is at most $1$. -/
theorem IsBinaryAssignment.le_one {V : Type*} {P : ℕ} {v : V → Fin P → ℝ}
    (hv : IsBinaryAssignment v) (n : V) (p : Fin P) : v n p ≤ 1 :=
  (hv n p).le_one

/-- Each vertex row $p \mapsto v_{n,p}$ of a binary partition assignment is a binary vector. -/
theorem IsBinaryAssignment.isBinaryVec_row {V : Type*} {P : ℕ} {v : V → Fin P → ℝ}
    (hv : IsBinaryAssignment v) (n : V) : IsBinaryVec (fun p ↦ v n p) :=
  fun p ↦ hv n p

/-- A partition assignment is binary if and only if each vertex row is a binary vector. -/
theorem isBinaryAssignment_iff_forall_row {V : Type*} {P : ℕ} (v : V → Fin P → ℝ) :
    IsBinaryAssignment v ↔ ∀ n : V, IsBinaryVec (fun p ↦ v n p) := by
  simp only [isBinaryAssignment_iff, isBinaryVec_iff, isBinary_iff]

/-- A partition assignment is binary if and only if each partition column is a binary vector. -/
theorem isBinaryAssignment_iff_forall_col {V : Type*} {P : ℕ} (v : V → Fin P → ℝ) :
    IsBinaryAssignment v ↔ ∀ p : Fin P, IsBinaryVec (fun n ↦ v n p) := by
  simp only [isBinaryAssignment_iff, isBinaryVec_iff, isBinary_iff]
  exact ⟨fun h p n ↦ h n p, fun h n p ↦ h p n⟩

/-- The set of all binary partition assignments $V \to \mathrm{Fin}\,P \to \mathbb{R}$ is finite
when $V$ is finite. -/
theorem finite_isBinaryAssignment {V : Type*} [Finite V] {P : ℕ} :
    {v : V → Fin P → ℝ | IsBinaryAssignment v}.Finite := by
  have hsub : {v : V → Fin P → ℝ | IsBinaryAssignment v} =
      Set.univ.pi (fun _ : V ↦ {r : Fin P → ℝ | IsBinaryVec r}) := by
    ext v
    simp [isBinaryAssignment_iff_forall_row, isBinaryVec_iff]
  rw [hsub]
  exact Set.Finite.pi fun _ ↦ PaperLib.UnitCommitment.finite_isBinaryVec

/-! ### 2. One-hot constraint and one-hot penalty -/

/-- The one-hot constraint $\sum_{p=1}^P v_{n,p} = 1$ for every vertex $n \in V$. -/
def IsOneHot {V : Type*} {P : ℕ} (v : V → Fin P → ℝ) : Prop :=
  ∀ n : V, ∑ p : Fin P, v n p = 1

theorem isOneHot_def {V : Type*} {P : ℕ} (v : V → Fin P → ℝ) :
    IsOneHot v = ∀ n : V, ∑ p : Fin P, v n p = 1 := by rfl

@[grind =]
theorem isOneHot_iff {V : Type*} {P : ℕ} (v : V → Fin P → ℝ) :
    IsOneHot v ↔ ∀ n : V, ∑ p : Fin P, v n p = 1 := by rfl

/-- The quadratic one-hot penalty function
$P_{\mathrm{oh}}(\bm{v}) = \sum_{n \in V} \left(\sum_{p=1}^P v_{n,p} - 1\right)^2$. -/
def oneHotPenalty {V : Type*} [Fintype V] {P : ℕ} (v : V → Fin P → ℝ) : ℝ :=
  ∑ n : V, (∑ p : Fin P, v n p - 1) ^ 2

theorem oneHotPenalty_def {V : Type*} [Fintype V] {P : ℕ} (v : V → Fin P → ℝ) :
    oneHotPenalty v = ∑ n : V, (∑ p : Fin P, v n p - 1) ^ 2 := by rfl

/-- `oneHotPenalty v` decomposes as the sum of linear equality penalties `eqPenalty` for
$\sum_{p=1}^P v_{n,p} = 1$. -/
theorem oneHotPenalty_eq_sum_eqPenalty {V : Type*} [Fintype V] {P : ℕ} (v : V → Fin P → ℝ) :
    oneHotPenalty v = ∑ n : V, eqPenalty (fun _ : Fin P ↦ (1 : ℝ)) 1 (fun p ↦ v n p) := by
  rw [oneHotPenalty_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [eqPenalty_def, dotProduct]

/-- The one-hot penalty $P_{\mathrm{oh}}(\bm{v})$ is always nonnegative. -/
theorem oneHotPenalty_nonneg {V : Type*} [Fintype V] {P : ℕ} (v : V → Fin P → ℝ) :
    0 ≤ oneHotPenalty v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The one-hot penalty $P_{\mathrm{oh}}(\bm{v})$ vanishes if and only if `IsOneHot v`. -/
@[simp]
theorem oneHotPenalty_eq_zero_iff {V : Type*} [Fintype V] {P : ℕ} (v : V → Fin P → ℝ) :
    oneHotPenalty v = 0 ↔ IsOneHot v := by
  rw [oneHotPenalty_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), isOneHot_iff]
  refine forall_congr' fun n ↦ ?_
  simp [sub_eq_zero]

/-- The one-hot penalty $P_{\mathrm{oh}}(\bm{v})$ is strictly positive if and only if $\bm{v}$
violates `IsOneHot`. -/
theorem oneHotPenalty_pos_iff {V : Type*} [Fintype V] {P : ℕ} (v : V → Fin P → ℝ) :
    0 < oneHotPenalty v ↔ ¬ IsOneHot v := by
  rw [← oneHotPenalty_eq_zero_iff]
  exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (oneHotPenalty_nonneg v) (Ne.symm h)⟩

private lemma exists_nat_sum_of_isBinaryVec {P : ℕ} {r : Fin P → ℝ} (hr : IsBinaryVec r) :
    ∃ m : ℕ, ∑ p : Fin P, r p = (m : ℝ) := by
  classical
  have hind : ∀ s : Finset (Fin P), ∃ m : ℕ, ∑ p ∈ s, r p = (m : ℝ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a s ha ih =>
      rcases ih with ⟨m, hm⟩
      rw [Finset.sum_insert ha, hm]
      rcases (isBinaryVec_iff r).mp hr a with h0 | h1
      · exact ⟨m, by rw [h0, zero_add]⟩
      · exact ⟨m + 1, by rw [h1]; push_cast; ring⟩
  exact hind Finset.univ

/-- Whenever a binary partition assignment $\bm{v}$ violates `IsOneHot`, its one-hot penalty is
at least $1$. -/
theorem one_le_oneHotPenalty_of_not_isOneHot {V : Type*} [Fintype V] {P : ℕ}
    {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v) (hnot : ¬ IsOneHot v) :
    1 ≤ oneHotPenalty v := by
  rw [isOneHot_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨n₀, hn₀⟩
  rcases exists_nat_sum_of_isBinaryVec (hv.isBinaryVec_row n₀) with ⟨m, hm⟩
  have hm_ne : m ≠ 1 := by
    intro h1
    apply hn₀
    rw [hm, h1, Nat.cast_one]
  have hterm : 1 ≤ (∑ p : Fin P, v n₀ p - 1) ^ 2 := by
    rw [hm]
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · norm_num
    · have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
      nlinarith
  have hsum := Finset.single_le_sum (f := fun n : V ↦ (∑ p : Fin P, v n p - 1) ^ 2)
    (fun n _ ↦ sq_nonneg _) (Finset.mem_univ n₀)
  rw [oneHotPenalty_def]
  linarith

/-- If $\bm{v}$ is a binary one-hot assignment, then $v_{n,p} v_{n,q} = 0$ for all $p \ne q$. -/
theorem IsBinaryAssignment.mul_eq_zero_of_isOneHot {V : Type*} {P : ℕ} {v : V → Fin P → ℝ}
    (hv : IsBinaryAssignment v) (hoh : IsOneHot v) (n : V) {p q : Fin P} (hpq : p ≠ q) :
    v n p * v n q = 0 := by
  have hle : v n p + v n q ≤ ∑ r : Fin P, v n r := by
    rw [← Finset.sum_pair hpq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun r _ _ ↦ (hv n r).nonneg)
  rw [(isOneHot_iff v).mp hoh n] at hle
  rcases (isBinary_iff _).mp (hv n p) with hp | hp <;>
    rcases (isBinary_iff _).mp (hv n q) with hq | hq
  · simp [hp, hq]
  · simp [hp, hq]
  · simp [hp, hq]
  · linarith

/-- A binary assignment is one-hot if and only if each vertex belongs to a unique cluster
($\exists! p,\ v_{n,p} = 1$). -/
theorem IsBinaryAssignment.isOneHot_iff_existsUnique {V : Type*} {P : ℕ} {v : V → Fin P → ℝ}
    (hv : IsBinaryAssignment v) :
    IsOneHot v ↔ ∀ n : V, ∃! p : Fin P, v n p = 1 := by
  constructor
  · intro hoh n
    have hex : ∃ p : Fin P, v n p = 1 := by
      by_contra! hnot
      have hzero : ∀ p : Fin P, v n p = 0 := fun p ↦ by
        rcases (isBinary_iff _).mp (hv n p) with h0 | h1
        · exact h0
        · exact False.elim (hnot p h1)
      have hsum : ∑ p : Fin P, v n p = 0 := Finset.sum_eq_zero fun p _ ↦ hzero p
      linarith [(isOneHot_iff v).mp hoh n]
    rcases hex with ⟨p, hp⟩
    refine ⟨p, hp, fun q hq ↦ ?_⟩
    by_contra hqp
    have hmul := hv.mul_eq_zero_of_isOneHot hoh n (Ne.symm hqp)
    rw [hp, hq] at hmul
    norm_num at hmul
  · intro huniq n
    rcases huniq n with ⟨p₀, hp₀, hun⟩
    rw [Finset.sum_eq_single p₀]
    · exact hp₀
    · intro p _ hne
      rcases (isBinary_iff _).mp (hv n p) with h0 | h1
      · exact h0
      · exact False.elim (hne (hun p h1))
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ p₀))

/-- The canonical binary partition assignment associated with a partition map
$\pi : V \to \mathrm{Fin}\,P$, defined by $v_{n,p} = 1$ if $\pi(n) = p$ and $0$ otherwise. -/
def assignmentOfPartition {V : Type*} {P : ℕ} (π : V → Fin P) : V → Fin P → ℝ :=
  fun n p ↦ if π n = p then 1 else 0

theorem assignmentOfPartition_def {V : Type*} {P : ℕ} (π : V → Fin P) :
    assignmentOfPartition π = fun n p ↦ if π n = p then 1 else 0 := by rfl

@[simp]
theorem assignmentOfPartition_apply {V : Type*} {P : ℕ} (π : V → Fin P) (n : V) (p : Fin P) :
    assignmentOfPartition π n p = if π n = p then 1 else 0 := by rfl

/-- `assignmentOfPartition π` is a binary partition assignment. -/
theorem isBinaryAssignment_assignmentOfPartition {V : Type*} {P : ℕ} (π : V → Fin P) :
    IsBinaryAssignment (assignmentOfPartition π) := by
  intro n p
  simp only [assignmentOfPartition_apply]
  split_ifs <;> simp

/-- `assignmentOfPartition π` satisfies the one-hot constraint. -/
theorem isOneHot_assignmentOfPartition {V : Type*} {P : ℕ} (π : V → Fin P) :
    IsOneHot (assignmentOfPartition π) := by
  intro n
  simp [assignmentOfPartition_apply]

/-- The one-hot penalty vanishes on `assignmentOfPartition π`. -/
@[simp]
theorem oneHotPenalty_assignmentOfPartition {V : Type*} [Fintype V] {P : ℕ}
    (π : V → Fin P) :
    oneHotPenalty (assignmentOfPartition π) = 0 :=
  (oneHotPenalty_eq_zero_iff _).mpr (isOneHot_assignmentOfPartition π)

/-- `assignmentOfPartition` is injective on partition maps $V \to \mathrm{Fin}\,P$. -/
theorem assignmentOfPartition_injective {V : Type*} {P : ℕ} :
    Function.Injective (assignmentOfPartition (V := V) (P := P)) := by
  intro π₁ π₂ h
  funext n
  have hval := congrArg (fun f ↦ f n (π₁ n)) h
  simp only [assignmentOfPartition_apply, ↓reduceIte] at hval
  split_ifs at hval with heq
  · exact heq.symm
  · norm_num at hval

/-- Every binary one-hot assignment $\bm{v}$ arises as `assignmentOfPartition π` for a partition
map $\pi : V \to \mathrm{Fin}\,P$. -/
theorem exists_assignmentOfPartition_of_isBinary_isOneHot {V : Type*} {P : ℕ}
    {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v) (hoh : IsOneHot v) :
    ∃ π : V → Fin P, v = assignmentOfPartition π := by
  classical
  have huniq := hv.isOneHot_iff_existsUnique.mp hoh
  refine ⟨fun n ↦ (huniq n).choose, ?_⟩
  funext n p
  have hp0 : v n (huniq n).choose = 1 := (huniq n).choose_spec.1
  rw [assignmentOfPartition_apply]
  split_ifs with heq
  · rw [← heq, hp0]
  · rcases (isBinary_iff _).mp (hv n p) with h0 | h1
    · exact h0
    · exact False.elim (heq ((huniq n).choose_spec.2 p h1).symm)

/-! ### 3. Objective function and cut-edge Hamiltonian -/

/-- The size $\sum_{n \in V} v_{n,p}$ of partition $p$ under assignment $\bm{v}$. -/
def clusterSize {V : Type*} [Fintype V] {P : ℕ} (v : V → Fin P → ℝ) (p : Fin P) : ℝ :=
  ∑ n : V, v n p

theorem clusterSize_def {V : Type*} [Fintype V] {P : ℕ} (v : V → Fin P → ℝ) (p : Fin P) :
    clusterSize v p = ∑ n : V, v n p := by rfl

/-- For a binary partition assignment, every cluster size is nonnegative. -/
theorem clusterSize_nonneg {V : Type*} [Fintype V] {P : ℕ} {v : V → Fin P → ℝ}
    (hv : IsBinaryAssignment v) (p : Fin P) : 0 ≤ clusterSize v p :=
  Finset.sum_nonneg fun n _ ↦ (hv n p).nonneg

/-- For a binary partition assignment, every cluster size is at most $|V|$. -/
theorem clusterSize_le_card {V : Type*} [Fintype V] {P : ℕ} {v : V → Fin P → ℝ}
    (hv : IsBinaryAssignment v) (p : Fin P) : clusterSize v p ≤ (Fintype.card V : ℝ) := by
  calc
    clusterSize v p ≤ ∑ _n : V, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ (hv n p).le_one
    _ = (Fintype.card V : ℝ) := by simp

/-- Under `IsOneHot v`, the sum of all cluster sizes equals $|V|$. -/
theorem sum_clusterSize_eq_card {V : Type*} [Fintype V] {P : ℕ} {v : V → Fin P → ℝ}
    (hoh : IsOneHot v) : ∑ p : Fin P, clusterSize v p = (Fintype.card V : ℝ) := by
  simp_rw [clusterSize_def]
  rw [Finset.sum_comm]
  simp [(isOneHot_iff v).mp hoh _]

/-- The intra-cluster co-membership weight $v_{n,p} v_{m,p}$ of an undirected edge
$e = \{n, m\} \in \mathrm{Sym2}\,V$ in partition $p$. -/
def edgeSameClusterWeight {V : Type*} {P : ℕ} (v : V → Fin P → ℝ) (p : Fin P)
    (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun n m ↦ v n p * v m p, fun n m ↦ mul_comm (v n p) (v m p)⟩ e

theorem edgeSameClusterWeight_def {V : Type*} {P : ℕ} (v : V → Fin P → ℝ) (p : Fin P)
    (e : Sym2 V) :
    edgeSameClusterWeight v p e =
      Sym2.lift ⟨fun n m ↦ v n p * v m p, fun n m ↦ mul_comm (v n p) (v m p)⟩ e := by rfl

@[simp]
theorem edgeSameClusterWeight_mk {V : Type*} {P : ℕ} (v : V → Fin P → ℝ)
    (p : Fin P) (n m : V) :
    edgeSameClusterWeight v p s(n, m) = v n p * v m p := by rfl

/-- For a binary assignment, `edgeSameClusterWeight v p e` is binary ($\in \{0, 1\}$). -/
theorem IsBinaryAssignment.isBinary_edgeSameClusterWeight {V : Type*} {P : ℕ}
    {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v) (p : Fin P) (e : Sym2 V) :
    IsBinary (edgeSameClusterWeight v p e) := by
  induction e using Sym2.ind with
  | _ n m => exact (hv n p).mul (hv m p)

/-- For a binary assignment, `edgeSameClusterWeight v p e` is nonnegative. -/
theorem edgeSameClusterWeight_nonneg {V : Type*} {P : ℕ} {v : V → Fin P → ℝ}
    (hv : IsBinaryAssignment v) (p : Fin P) (e : Sym2 V) :
    0 ≤ edgeSameClusterWeight v p e :=
  (hv.isBinary_edgeSameClusterWeight p e).nonneg

/-- For a binary assignment, `edgeSameClusterWeight v p e` is at most $1$. -/
theorem edgeSameClusterWeight_le_one {V : Type*} {P : ℕ} {v : V → Fin P → ℝ}
    (hv : IsBinaryAssignment v) (p : Fin P) (e : Sym2 V) :
    edgeSameClusterWeight v p e ≤ 1 :=
  (hv.isBinary_edgeSameClusterWeight p e).le_one

/-- For a binary one-hot assignment and any two vertices $n, m \in V$,
$\sum_{p=1}^P v_{n,p} v_{m,p} \in \{0, 1\}$. -/
theorem IsBinaryAssignment.isBinary_sum_mul_of_isOneHot {V : Type*} {P : ℕ}
    {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v) (hoh : IsOneHot v) (n m : V) :
    IsBinary (∑ p : Fin P, v n p * v m p) := by
  rcases (hv.isOneHot_iff_existsUnique.mp hoh) n with ⟨p₀, hp₀, hun⟩
  have hsum : ∑ p : Fin P, v n p * v m p = v m p₀ := by
    rw [Finset.sum_eq_single p₀]
    · rw [hp₀, one_mul]
    · intro p _ hne
      have h0 : v n p = 0 := by
        rcases (isBinary_iff _).mp (hv n p) with h0 | h1
        · exact h0
        · exact False.elim (hne (hun p h1))
      rw [h0, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ p₀))
  rw [hsum]
  exact hv m p₀

/-- For a binary one-hot assignment and any $e \in \mathrm{Sym2}\,V$, the sum
$\sum_{p=1}^P \mathrm{edgeSameClusterWeight}(v, p, e)$ is binary. -/
theorem IsBinaryAssignment.isBinary_sum_edgeSameClusterWeight_of_isOneHot {V : Type*} {P : ℕ}
    {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v) (hoh : IsOneHot v) (e : Sym2 V) :
    IsBinary (∑ p : Fin P, edgeSameClusterWeight v p e) := by
  induction e using Sym2.ind with
  | _ n m => exact hv.isBinary_sum_mul_of_isOneHot hoh n m

/-- For a binary one-hot assignment,
$\sum_{p=1}^P \mathrm{edgeSameClusterWeight}(v, p, e) \le 1$. -/
theorem sum_edgeSameClusterWeight_le_one {V : Type*} {P : ℕ} {v : V → Fin P → ℝ}
    (hv : IsBinaryAssignment v) (hoh : IsOneHot v) (e : Sym2 V) :
    ∑ p : Fin P, edgeSameClusterWeight v p e ≤ 1 :=
  (hv.isBinary_sum_edgeSameClusterWeight_of_isOneHot hoh e).le_one

/-- Total weight $\sum_{p=1}^P \sum_{\{n,m\} \in E} v_{n,p} v_{m,p}$ of intra-cluster edges. -/
def internalEdgeSum {V : Type*} [Fintype V] {P : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V → Fin P → ℝ) : ℝ :=
  ∑ p : Fin P, ∑ e ∈ G.edgeFinset, edgeSameClusterWeight v p e

theorem internalEdgeSum_def {V : Type*} [Fintype V] {P : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V → Fin P → ℝ) :
    internalEdgeSum G v = ∑ p : Fin P, ∑ e ∈ G.edgeFinset, edgeSameClusterWeight v p e := by
  rfl

/-- Swapping the order of summation expresses `internalEdgeSum G v` as a sum over edges. -/
theorem internalEdgeSum_eq_sum_edges {V : Type*} [Fintype V] {P : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V → Fin P → ℝ) :
    internalEdgeSum G v = ∑ e ∈ G.edgeFinset, ∑ p : Fin P, edgeSameClusterWeight v p e :=
  Finset.sum_comm

/-- For a binary partition assignment, the internal edge sum is nonnegative. -/
theorem internalEdgeSum_nonneg {V : Type*} [Fintype V] {P : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v) :
    0 ≤ internalEdgeSum G v :=
  Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun e _ ↦ edgeSameClusterWeight_nonneg hv p e

/-- For any binary assignment (without one-hotness), `internalEdgeSum G v ≤ P * |E|`. -/
theorem internalEdgeSum_le_mul_card_edgeFinset {V : Type*} [Fintype V] {P : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v) :
    internalEdgeSum G v ≤ (P : ℝ) * (G.edgeFinset.card : ℝ) := by
  rw [internalEdgeSum_def]
  calc
    (∑ p : Fin P, ∑ e ∈ G.edgeFinset, edgeSameClusterWeight v p e)
      ≤ ∑ _p : Fin P, ∑ _e ∈ G.edgeFinset, (1 : ℝ) :=
        Finset.sum_le_sum fun p _ ↦
          Finset.sum_le_sum fun e _ ↦ edgeSameClusterWeight_le_one hv p e
    _ = (P : ℝ) * (G.edgeFinset.card : ℝ) := by simp

/-- For a binary one-hot assignment, `internalEdgeSum G v ≤ |E|`. -/
theorem internalEdgeSum_le_card_edgeFinset {V : Type*} [Fintype V] {P : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v) (hoh : IsOneHot v) :
    internalEdgeSum G v ≤ (G.edgeFinset.card : ℝ) := by
  rw [internalEdgeSum_eq_sum_edges]
  calc
    (∑ e ∈ G.edgeFinset, ∑ p : Fin P, edgeSameClusterWeight v p e)
      ≤ ∑ _e ∈ G.edgeFinset, (1 : ℝ) :=
        Finset.sum_le_sum fun e _ ↦ sum_edgeSameClusterWeight_le_one hv hoh e
    _ = (G.edgeFinset.card : ℝ) := by simp

/-- The cut-edge weight $|E| - \sum_{p=1}^P \sum_{\{n,m\} \in E} v_{n,p} v_{m,p}$. -/
def cutEdgeWeight {V : Type*} [Fintype V] {P : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V → Fin P → ℝ) : ℝ :=
  (G.edgeFinset.card : ℝ) - internalEdgeSum G v

theorem cutEdgeWeight_def {V : Type*} [Fintype V] {P : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V → Fin P → ℝ) :
    cutEdgeWeight G v = (G.edgeFinset.card : ℝ) - internalEdgeSum G v := by rfl

/-- For a binary one-hot assignment, the cut-edge weight is nonnegative. -/
theorem cutEdgeWeight_nonneg {V : Type*} [Fintype V] {P : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v) (hoh : IsOneHot v) :
    0 ≤ cutEdgeWeight G v :=
  sub_nonneg.mpr (internalEdgeSum_le_card_edgeFinset G hv hoh)

/-- For a binary assignment, the cut-edge weight is at most $|E|$. -/
theorem cutEdgeWeight_le_card_edgeFinset {V : Type*} [Fintype V] {P : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v) :
    cutEdgeWeight G v ≤ (G.edgeFinset.card : ℝ) :=
  sub_le_self _ (internalEdgeSum_nonneg G hv)

/-- For any binary assignment (even without one-hotness), `-P * |E| ≤ cutEdgeWeight G v`. -/
theorem neg_mul_card_edgeFinset_le_cutEdgeWeight {V : Type*} [Fintype V] {P : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v) :
    -((P : ℝ) * (G.edgeFinset.card : ℝ)) ≤ cutEdgeWeight G v := by
  rw [cutEdgeWeight_def]
  linarith [internalEdgeSum_le_mul_card_edgeFinset G hv,
    (Nat.cast_nonneg G.edgeFinset.card : (0 : ℝ) ≤ G.edgeFinset.card)]

/-- The graph partitioning objective function
$H(\bm{v}) = \sum_{p=1}^P \alpha \left(\sum_{n \in V} v_{n,p}\right)^2 +
\beta \left(|E| - \sum_{p=1}^P \sum_{\{n,m\} \in E} v_{n,p} v_{m,p}\right)$. -/
def partitionObjective {V : Type*} [Fintype V] {P : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (α β : ℝ) (v : V → Fin P → ℝ) : ℝ :=
  ∑ p : Fin P, α * (clusterSize v p) ^ 2 + β * cutEdgeWeight G v

theorem partitionObjective_def {V : Type*} [Fintype V] {P : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (α β : ℝ) (v : V → Fin P → ℝ) :
    partitionObjective G α β v =
      ∑ p : Fin P, α * (clusterSize v p) ^ 2 + β * cutEdgeWeight G v := by rfl

/-- When $\alpha, \beta \ge 0$ and $\bm{v}$ is binary and one-hot, $H(\bm{v}) \ge 0$. -/
theorem partitionObjective_nonneg {V : Type*} [Fintype V] {P : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {v : V → Fin P → ℝ}
    (hv : IsBinaryAssignment v) (hoh : IsOneHot v) :
    0 ≤ partitionObjective G α β v := by
  rw [partitionObjective_def]
  refine add_nonneg (Finset.sum_nonneg fun p _ ↦ mul_nonneg hα (sq_nonneg _)) ?_
  exact mul_nonneg hβ (cutEdgeWeight_nonneg G hv hoh)

/-- Uniform lower bound on `partitionObjective G α β v` for any binary assignment $\bm{v}$
(without requiring one-hotness) when $\alpha, \beta \ge 0$. -/
theorem neg_mul_card_le_partitionObjective {V : Type*} [Fintype V] {P : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v) :
    -(β * ((P : ℝ) * (G.edgeFinset.card : ℝ))) ≤ partitionObjective G α β v := by
  rw [partitionObjective_def]
  have h1 : 0 ≤ ∑ p : Fin P, α * (clusterSize v p) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg hα (sq_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left (neg_mul_card_edgeFinset_le_cutEdgeWeight G hv) hβ
  linarith

/-- The per-cluster sum reading obtained when the outer $\sum_{p=1}^P$ in Eq. (8) / Eq. (15)
distributes over $|E|$ for every cluster. -/
def partitionObjectivePerCluster {V : Type*} [Fintype V] {P : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (α β : ℝ) (v : V → Fin P → ℝ) : ℝ :=
  ∑ p : Fin P,
    (α * (clusterSize v p) ^ 2 +
      β * ((G.edgeFinset.card : ℝ) - ∑ e ∈ G.edgeFinset, edgeSameClusterWeight v p e))

theorem partitionObjectivePerCluster_def {V : Type*} [Fintype V] {P : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (α β : ℝ) (v : V → Fin P → ℝ) :
    partitionObjectivePerCluster G α β v =
      ∑ p : Fin P,
        (α * (clusterSize v p) ^ 2 +
          β * ((G.edgeFinset.card : ℝ) - ∑ e ∈ G.edgeFinset, edgeSameClusterWeight v p e)) := by
  rfl

/-- `partitionObjectivePerCluster` differs from `partitionObjective` only by the additive constant
$\beta (P - 1) |E|$. -/
theorem partitionObjectivePerCluster_eq_add_const {V : Type*} [Fintype V] {P : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (α β : ℝ) (v : V → Fin P → ℝ) :
    partitionObjectivePerCluster G α β v =
      partitionObjective G α β v + β * ((P : ℝ) - 1) * (G.edgeFinset.card : ℝ) := by
  rw [partitionObjectivePerCluster_def, partitionObjective_def, cutEdgeWeight_def,
    internalEdgeSum_def, Finset.sum_add_distrib,
    ← Finset.mul_sum (s := Finset.univ) (a := β)
      (f := fun p : Fin P ↦
        (G.edgeFinset.card : ℝ) - ∑ e ∈ G.edgeFinset, edgeSameClusterWeight v p e),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### 4. Balancing constraint and lower-bound constant -/

/-- The electricity surplus excess
$\sum_{n \in V} v_{n,p} w_n - k \sum_{n \in V} v_{n,p}$ of cluster $p$ relative to threshold
$k$. -/
def clusterExcess {V : Type*} [Fintype V] {P : ℕ} (w : V → ℝ) (k : ℝ)
    (v : V → Fin P → ℝ) (p : Fin P) : ℝ :=
  ∑ n : V, v n p * w n - k * ∑ n : V, v n p

theorem clusterExcess_def {V : Type*} [Fintype V] {P : ℕ} (w : V → ℝ) (k : ℝ)
    (v : V → Fin P → ℝ) (p : Fin P) :
    clusterExcess w k v p = ∑ n : V, v n p * w n - k * ∑ n : V, v n p := by rfl

/-- Factoring $v_{n,p}$ expresses the cluster excess as $\sum_{n \in V} v_{n,p} (w_n - k)$. -/
theorem clusterExcess_eq_sum_mul_sub {V : Type*} [Fintype V] {P : ℕ} (w : V → ℝ) (k : ℝ)
    (v : V → Fin P → ℝ) (p : Fin P) :
    clusterExcess w k v p = ∑ n : V, v n p * (w n - k) := by
  rw [clusterExcess_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- `clusterExcess w k v p` equals the inner product `(fun n ↦ w n - k) ⬝ᵥ (fun n ↦ v n p)`. -/
theorem clusterExcess_eq_dotProduct {V : Type*} [Fintype V] {P : ℕ} (w : V → ℝ) (k : ℝ)
    (v : V → Fin P → ℝ) (p : Fin P) :
    clusterExcess w k v p = (fun n ↦ w n - k) ⬝ᵥ (fun n ↦ v n p) := by
  rw [clusterExcess_eq_sum_mul_sub, dotProduct]
  refine Finset.sum_congr rfl fun n _ ↦ mul_comm _ _

/-- The balancing constraint $\sum_{n \in V} v_{n,p} w_n - k \sum_{n \in V} v_{n,p} \le 0$ for
all clusters $p \in \mathrm{Fin}\,P$. -/
def IsBalanced {V : Type*} [Fintype V] {P : ℕ} (w : V → ℝ) (k : ℝ) (v : V → Fin P → ℝ) : Prop :=
  ∀ p : Fin P, clusterExcess w k v p ≤ 0

theorem isBalanced_def {V : Type*} [Fintype V] {P : ℕ} (w : V → ℝ) (k : ℝ)
    (v : V → Fin P → ℝ) :
    IsBalanced w k v = ∀ p : Fin P, clusterExcess w k v p ≤ 0 := by rfl

@[grind =]
theorem isBalanced_iff {V : Type*} [Fintype V] {P : ℕ} (w : V → ℝ) (k : ℝ)
    (v : V → Fin P → ℝ) :
    IsBalanced w k v ↔ ∀ p : Fin P, clusterExcess w k v p ≤ 0 := by rfl

/-- For a cluster with strictly positive size $\sum_{n \in V} v_{n,p} > 0$, `clusterExcess ≤ 0`
holds if and only if its average electricity surplus is at most $k$. -/
theorem clusterExcess_le_zero_iff_avg_le {V : Type*} [Fintype V] {P : ℕ} (w : V → ℝ) (k : ℝ)
    (v : V → Fin P → ℝ) (p : Fin P) (hsize : 0 < clusterSize v p) :
    clusterExcess w k v p ≤ 0 ↔ (∑ n : V, v n p * w n) / clusterSize v p ≤ k := by
  rw [clusterExcess_def, clusterSize_def] at *
  rw [div_le_iff₀ hsize, sub_nonpos]

/-- The lower bound constant $c = \frac{1}{2} \sum_{n \in V} (w_n - k - |w_n - k|)$ for the
balancing linear form $\sum_{n \in V} v_{n,p}(w_n - k)$. -/
def balanceLowerBound {V : Type*} [Fintype V] (w : V → ℝ) (k : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ n : V, (w n - k - |w n - k|)

theorem balanceLowerBound_def {V : Type*} [Fintype V] (w : V → ℝ) (k : ℝ) :
    balanceLowerBound w k = (1 / 2 : ℝ) * ∑ n : V, (w n - k - |w n - k|) := by rfl

/-- `balanceLowerBound w k` equals the sum of strictly negative $(w_n - k)$ values. -/
theorem balanceLowerBound_eq_sum_neg {V : Type*} [Fintype V] (w : V → ℝ) (k : ℝ) :
    balanceLowerBound w k = ∑ n : V, if w n - k < 0 then w n - k else 0 := by
  rw [balanceLowerBound_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases h : w n - k < 0
  · simp only [h, ↓reduceIte, abs_of_neg h]; ring
  · simp only [h, ↓reduceIte, abs_of_nonneg (not_lt.mp h)]; ring

/-- `balanceLowerBound w k` is always nonpositive. -/
theorem balanceLowerBound_le_zero {V : Type*} [Fintype V] (w : V → ℝ) (k : ℝ) :
    balanceLowerBound w k ≤ 0 := by
  rw [balanceLowerBound_eq_sum_neg]
  refine Finset.sum_nonpos fun n _ ↦ ?_
  split_ifs with h
  · exact le_of_lt h
  · exact le_rfl

/-- If some vertex $n \in V$ has surplus $w_n < k$, then `balanceLowerBound w k < 0`. -/
theorem balanceLowerBound_lt_zero_of_exists_lt {V : Type*} [Fintype V] {w : V → ℝ} {k : ℝ}
    (h : ∃ n : V, w n < k) : balanceLowerBound w k < 0 := by
  rcases h with ⟨n₀, hn₀⟩
  have hn₀_sub : w n₀ - k < 0 := sub_neg.mpr hn₀
  rw [balanceLowerBound_eq_sum_neg]
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n₀)]
  have h0 : (if w n₀ - k < 0 then w n₀ - k else 0) < 0 := by simp [hn₀_sub]
  have hrest : ∑ n ∈ Finset.univ.erase n₀, (if w n - k < 0 then w n - k else 0) ≤ 0 := by
    refine Finset.sum_nonpos fun n _ ↦ ?_
    split_ifs with hlt
    · exact le_of_lt hlt
    · exact le_rfl
  linarith

/-- For any binary partition assignment $\bm{v}$,
`balanceLowerBound w k ≤ clusterExcess w k v p`. -/
theorem balanceLowerBound_le_clusterExcess {V : Type*} [Fintype V] {P : ℕ} (w : V → ℝ) (k : ℝ)
    {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v) (p : Fin P) :
    balanceLowerBound w k ≤ clusterExcess w k v p := by
  rw [balanceLowerBound_eq_sum_neg, clusterExcess_eq_sum_mul_sub]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rcases (isBinary_iff _).mp (hv n p) with h0 | h1
  · rw [h0, zero_mul]
    split_ifs with h
    · exact le_of_lt h
    · exact le_rfl
  · rw [h1, one_mul]
    split_ifs with h
    · exact le_rfl
    · exact not_lt.mp h

/-- `balanceLowerBound w k` coincides with `tightLowerBound (fun n ↦ w n - k)`. -/
theorem balanceLowerBound_eq_tightLowerBound {V : Type*} [Fintype V] (w : V → ℝ) (k : ℝ) :
    balanceLowerBound w k = tightLowerBound (fun n ↦ w n - k) := by
  rw [balanceLowerBound_eq_sum_neg, tightLowerBound_def]

end Papers.arxiv_2212_01625

end
