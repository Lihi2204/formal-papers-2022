module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzin Ahmadi, Tinglong Dai, Kimia Ghobadi,
   "You Are What You Eat: A Preference-Aware Inverse Optimization Approach", arXiv:2212.05201,
   https://arxiv.org/abs/2212.05201. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05201.Foundations

/-!
# Mixed-Integer Bilinear Formulation of MLIO (`MLIO-MIBP`)

Formalization under standard Lean axioms of Section 3.3 and the accompanying Appendix proofs of
Ahmadi, Dai, and Ghobadi ("You Are What You Eat: A Preference-Aware Inverse Optimization Approach",
`arXiv:2212.05201`): the 1-to-1 correspondence between binary cluster assignment matrices and
partitions, the mixed-integer bilinear formulation `MLIO-MIBP`, global attainment, the
per-cluster `IO` optimality reduction, and a sharp equivalence analysis between `MLIO-MIBP` and
`MLIO`.

## Main declarations

- **Binary cluster matrices & partition bijection**: `IsBinaryClusterMatrix`,
  `IsBinaryClusterMatrix.existsUnique_eq_one`, `partitionOfMatrix`, `matrixOfPartition`,
  `IsBinaryClusterMatrix.isClusterPartition`, `isBinaryClusterMatrix_matrixOfPartition`,
  `binaryClusterMatrixEquivPartition`.
- **Mixed-integer bilinear program (`\label{MLIO_MIBP}`)**: `mibpObj`,
  `mibpObj_eq_indexedMlioObj`, `IsMIBPFeasible`, `IsSetMIBPFeasible`, `IsMIBPOptimal`,
  `IsSetMIBPOptimal`, `exists_glued_perturbation_of_partition`,
  `isMIBPFeasible_iff_forall_isIndexedIOFeasible`,
  `exists_isMIBPFeasible_of_nonempty_ne_univ`, `exists_isMIBPOptimal_of_nonempty_ne_univ`.
- **Per-cluster generalization of `IO` (`\label{prop:MIBP_generalization_IL}`)**:
  `IsMIBPOptimal.isIndexedIOOptimal`, `IsSetMIBPOptimal.isIOOptimal`,
  `isMIBPOptimal_fin_one_iff_isIndexedIOOptimal`, `isSetMIBPOptimal_fin_one_iff_isIOOptimal`.
- **Equivalence with `MLIO` (`\label{Thm:MLIO_Equal}`)**:
  `IsMIBPOptimal.isIndexedMLIOOptimal_of_slater`, `IsSetMIBPOptimal.isMLIOOptimal_of_slater`,
  `exists_smul_isMIBPOptimal_of_isIndexedMLIOOptimal`,
  `exists_smul_isSetMIBPOptimal_of_isMLIOOptimal`,
  `isMIBPOptimal_iff_exists_partition_isIndexedMLIOOptimal`,
  `isSetMIBPOptimal_iff_exists_partition_isMLIOOptimal`,
  `exists_isMIBPOptimal_iff_exists_isIndexedMLIOOptimal`,
  `exists_isSetMIBPOptimal_iff_exists_isMLIOOptimal`, and discrepancy witnesses
  `exists_isMLIOOptimal_not_exists_isMIBPOptimal_same_cost`,
  `exists_isMIBPOptimal_not_isMLIOOptimal_without_slater`,
  `exists_isMIBPOptimal_not_isMLIOMaxOptimal`.

## Source correspondence

Correspondence with `main.tex`:
- Section 3.3, binary assignment correspondence (line 520, eqs. `(4f)` and `(4h)`):
  `IsBinaryClusterMatrix`, `partitionOfMatrix`, `matrixOfPartition`,
  `binaryClusterMatrixEquivPartition`.
- `\label{MLIO_MIBP}` (lines 521–540, eqs. `(4a)–(4h)`): `mibpObj`, `IsMIBPFeasible`,
  `IsMIBPOptimal`, `exists_glued_perturbation_of_partition`,
  `isMIBPFeasible_iff_forall_isIndexedIOFeasible`.
- `\label{prop:MIBP_generalization_IL}` (lines 548–550, 945–947):
  `IsMIBPOptimal.isIndexedIOOptimal`, `IsSetMIBPOptimal.isIOOptimal`,
  `isMIBPOptimal_fin_one_iff_isIndexedIOOptimal`.
- `\label{Thm:MLIO_Equal}` (lines 555–557, 951–953):
  `IsMIBPOptimal.isIndexedMLIOOptimal_of_slater`,
  `exists_smul_isMIBPOptimal_of_isIndexedMLIOOptimal`,
  `isMIBPOptimal_iff_exists_partition_isIndexedMLIOOptimal`,
  `exists_isMIBPOptimal_iff_exists_isIndexedMLIOOptimal`, and discrepancy witnesses.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2212_05201

/-! ### Section 1: Binary Cluster Membership Matrices and Partition Bijection -/

section BinaryClusterMatrix

/-- Predicate asserting that `v : Matrix κ (Fin L) ℝ` is a binary cluster assignment matrix:
each row sums to `1` and every entry belongs to `{0, 1}`. -/
def IsBinaryClusterMatrix {κ : Type*} {L : ℕ} (v : Matrix κ (Fin L) ℝ) : Prop :=
  (∀ k : κ, ∑ l : Fin L, v k l = 1) ∧ ∀ (k : κ) (l : Fin L), v k l = 0 ∨ v k l = 1

lemma isBinaryClusterMatrix_def {κ : Type*} {L : ℕ} (v : Matrix κ (Fin L) ℝ) :
    IsBinaryClusterMatrix v =
      ((∀ k : κ, ∑ l : Fin L, v k l = 1) ∧ ∀ (k : κ) (l : Fin L), v k l = 0 ∨ v k l = 1) :=
  rfl

@[simp, grind =]
lemma isBinaryClusterMatrix_iff {κ : Type*} {L : ℕ} (v : Matrix κ (Fin L) ℝ) :
    IsBinaryClusterMatrix v ↔
      (∀ k : κ, ∑ l : Fin L, v k l = 1) ∧ ∀ (k : κ) (l : Fin L), v k l = 0 ∨ v k l = 1 :=
  Iff.rfl

section BinaryMatrixProps

variable {κ : Type*} {L : ℕ} {v : Matrix κ (Fin L) ℝ}

lemma IsBinaryClusterMatrix.row_sum_eq_one (hv : IsBinaryClusterMatrix v) (k : κ) :
    ∑ l : Fin L, v k l = 1 := hv.1 k

lemma IsBinaryClusterMatrix.entry_eq_zero_or_one (hv : IsBinaryClusterMatrix v)
    (k : κ) (l : Fin L) : v k l = 0 ∨ v k l = 1 := hv.2 k l

lemma IsBinaryClusterMatrix.nonneg (hv : IsBinaryClusterMatrix v) (k : κ) (l : Fin L) :
    0 ≤ v k l := by
  rcases hv.entry_eq_zero_or_one k l with h | h <;> linarith

lemma IsBinaryClusterMatrix.le_one (hv : IsBinaryClusterMatrix v) (k : κ) (l : Fin L) :
    v k l ≤ 1 := by
  rcases hv.entry_eq_zero_or_one k l with h | h <;> linarith

lemma IsBinaryClusterMatrix.ne_one_iff_eq_zero (hv : IsBinaryClusterMatrix v)
    (k : κ) (l : Fin L) : v k l ≠ 1 ↔ v k l = 0 := by
  rcases hv.entry_eq_zero_or_one k l with h | h <;> simp [h]

/-- For every row `k` of a binary cluster matrix `v`, there exists a unique column `l` with
`v k l = 1`. -/
theorem IsBinaryClusterMatrix.existsUnique_eq_one (hv : IsBinaryClusterMatrix v) (k : κ) :
    ∃! l : Fin L, v k l = 1 := by
  have hex : ∃ l : Fin L, v k l = 1 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ l : Fin L, v k l = 0 := fun l ↦
      (hv.ne_one_iff_eq_zero k l).mp (hnone l)
    have hsum := hv.row_sum_eq_one k
    simp [hzero] at hsum
  obtain ⟨l, hl⟩ := hex
  refine ⟨l, hl, fun l' hl' ↦ ?_⟩
  by_contra hne
  have hle : v k l' + v k l ≤ ∑ j : Fin L, v k j := by
    have hsub : ({l', l} : Finset (Fin L)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hv.nonneg k j
    simpa [Finset.sum_pair hne] using hsum
  rw [hl', hl, hv.row_sum_eq_one k] at hle
  linarith

/-- All entries other than the unique `1` in row `k` of a binary cluster matrix vanish. -/
lemma IsBinaryClusterMatrix.eq_zero_of_ne (hv : IsBinaryClusterMatrix v) {k : κ} {l l' : Fin L}
    (hl : v k l = 1) (hne : l' ≠ l) : v k l' = 0 := by
  refine (hv.ne_one_iff_eq_zero k l').mp fun hl' ↦ hne ?_
  obtain ⟨u, _, hu⟩ := hv.existsUnique_eq_one k
  exact (hu l' hl').trans (hu l hl).symm

lemma IsBinaryClusterMatrix.eq_one_iff (hv : IsBinaryClusterMatrix v) {k : κ} {l l' : Fin L}
    (hl : v k l = 1) : v k l' = 1 ↔ l' = l :=
  ⟨fun hl' ↦ by
    obtain ⟨u, _, hu⟩ := hv.existsUnique_eq_one k
    exact (hu l' hl').trans (hu l hl).symm, fun heq ↦ heq ▸ hl⟩

/-- Canonical cluster index assigned to observation `k` by a binary cluster matrix `v`. -/
noncomputable def uniqueCluster (hv : IsBinaryClusterMatrix v) (k : κ) : Fin L :=
  (hv.existsUnique_eq_one k).choose

lemma uniqueCluster_spec (hv : IsBinaryClusterMatrix v) (k : κ) :
    v k (uniqueCluster hv k) = 1 :=
  (hv.existsUnique_eq_one k).choose_spec.1

lemma uniqueCluster_unique (hv : IsBinaryClusterMatrix v) {k : κ} {l : Fin L}
    (hl : v k l = 1) : l = uniqueCluster hv k :=
  (hv.existsUnique_eq_one k).choose_spec.2 l hl

end BinaryMatrixProps

section PartitionBijection

/-- Binary membership matrix associated with a cluster family `X_part : Fin L → Finset κ`. -/
def matrixOfPartition {κ : Type*} {L : ℕ} [DecidableEq κ] (X_part : Fin L → Finset κ) :
    Matrix κ (Fin L) ℝ :=
  Matrix.of fun k l ↦ if k ∈ X_part l then 1 else 0

lemma matrixOfPartition_def {κ : Type*} {L : ℕ} [DecidableEq κ] (X_part : Fin L → Finset κ) :
    matrixOfPartition X_part = Matrix.of fun k l ↦ if k ∈ X_part l then 1 else 0 := rfl

@[simp, grind =]
lemma matrixOfPartition_apply {κ : Type*} {L : ℕ} [DecidableEq κ] (X_part : Fin L → Finset κ)
    (k : κ) (l : Fin L) :
    matrixOfPartition X_part k l = if k ∈ X_part l then 1 else 0 := rfl

variable {κ : Type*} [Fintype κ] {L : ℕ}

/-- Cluster partition induced by a binary cluster membership matrix `v : Matrix κ (Fin L) ℝ`:
cluster `l` consists of all indices `k` with `v k l = 1`. -/
noncomputable def partitionOfMatrix (v : Matrix κ (Fin L) ℝ) (l : Fin L) : Finset κ :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun k ↦ v k l = 1

lemma partitionOfMatrix_def (v : Matrix κ (Fin L) ℝ) (l : Fin L) :
    partitionOfMatrix v l =
      let _ := Classical.propDecidable
      Finset.univ.filter fun k ↦ v k l = 1 := rfl

@[simp, grind =]
lemma mem_partitionOfMatrix_iff (v : Matrix κ (Fin L) ℝ) (l : Fin L) (k : κ) :
    k ∈ partitionOfMatrix v l ↔ v k l = 1 := by
  classical
  simp [partitionOfMatrix]

/-- The partition induced by any binary cluster matrix `v` is a cluster partition of
`Finset.univ`. -/
theorem IsBinaryClusterMatrix.isClusterPartition [DecidableEq κ] {v : Matrix κ (Fin L) ℝ}
    (hv : IsBinaryClusterMatrix v) :
    ProbabilityTheory.IsClusterPartition (Finset.univ : Finset κ) Finset.univ
      (partitionOfMatrix v) := by
  rw [ProbabilityTheory.isClusterPartition_iff]
  refine ⟨Finset.ext fun k ↦ ?_, fun l₁ _ l₂ _ hne ↦ Finset.disjoint_left.mpr fun k h1 h2 ↦ ?_⟩
  · simp only [Finset.mem_biUnion, Finset.mem_univ, mem_partitionOfMatrix_iff, true_and, iff_true]
    exact (hv.existsUnique_eq_one k).exists
  · rw [mem_partitionOfMatrix_iff] at h1 h2
    exact absurd ((hv.eq_one_iff h2).mp h1) hne

/-- The membership matrix induced by any cluster partition of `Finset.univ` is a binary cluster
matrix. -/
theorem isBinaryClusterMatrix_matrixOfPartition [DecidableEq κ] {X_part : Fin L → Finset κ}
    (hpart : ProbabilityTheory.IsClusterPartition (Finset.univ : Finset κ) Finset.univ X_part) :
    IsBinaryClusterMatrix (matrixOfPartition X_part) := by
  refine ⟨fun k ↦ ?_, fun k l ↦ ?_⟩
  · obtain ⟨l₀, ⟨_, hl₀⟩, hl₀_uniq⟩ :=
      hpart.existsUnique_mem_of_mem (Finset.mem_univ k)
    rw [Finset.sum_eq_single l₀]
    · simp [hl₀]
    · intro l _ hne
      have hnot : k ∉ X_part l := fun hkl ↦ hne (hl₀_uniq l ⟨Finset.mem_univ l, hkl⟩)
      simp [hnot]
    · intro hnot
      exact absurd (Finset.mem_univ l₀) hnot
  · by_cases hk : k ∈ X_part l <;> simp [hk]

/-- `partitionOfMatrix` is an unconditional left inverse to `matrixOfPartition`. -/
@[simp]
theorem partitionOfMatrix_matrixOfPartition [DecidableEq κ] (X_part : Fin L → Finset κ) :
    partitionOfMatrix (matrixOfPartition X_part) = X_part := by
  ext l k
  simp [mem_partitionOfMatrix_iff, matrixOfPartition_apply]

/-- `matrixOfPartition` is a left inverse to `partitionOfMatrix` on binary cluster matrices. -/
theorem matrixOfPartition_partitionOfMatrix [DecidableEq κ] {v : Matrix κ (Fin L) ℝ}
    (hv : IsBinaryClusterMatrix v) :
    matrixOfPartition (partitionOfMatrix v) = v := by
  ext k l
  simp only [matrixOfPartition_apply, mem_partitionOfMatrix_iff]
  split_ifs with h
  · exact h.symm
  · exact ((hv.ne_one_iff_eq_zero k l).mp h).symm

/-- `IsBinaryClusterMatrix (matrixOfPartition X_part)` characterizes when `X_part` is a cluster
partition of `Finset.univ`. -/
theorem isBinaryClusterMatrix_matrixOfPartition_iff [DecidableEq κ]
    (X_part : Fin L → Finset κ) :
    IsBinaryClusterMatrix (matrixOfPartition X_part) ↔
      ProbabilityTheory.IsClusterPartition (Finset.univ : Finset κ) Finset.univ X_part :=
  ⟨fun hv ↦ by simpa only [partitionOfMatrix_matrixOfPartition] using hv.isClusterPartition,
    isBinaryClusterMatrix_matrixOfPartition⟩

end PartitionBijection

section PartitionEquiv

/-- Explicit 1-to-1 bijection between binary cluster membership matrices and `L`-cluster
partitions of `Finset.univ : Finset κ`. -/
noncomputable def binaryClusterMatrixEquivPartition (κ : Type*) [Fintype κ] [DecidableEq κ]
    (L : ℕ) :
    {v : Matrix κ (Fin L) ℝ // IsBinaryClusterMatrix v} ≃
      {X_part : Fin L → Finset κ //
        ProbabilityTheory.IsClusterPartition (Finset.univ : Finset κ) Finset.univ X_part} where
  toFun v := ⟨partitionOfMatrix v.1, v.2.isClusterPartition⟩
  invFun p := ⟨matrixOfPartition p.1, isBinaryClusterMatrix_matrixOfPartition p.2⟩
  left_inv v := Subtype.ext (matrixOfPartition_partitionOfMatrix v.2)
  right_inv p := Subtype.ext (partitionOfMatrix_matrixOfPartition p.1)

@[simp]
lemma binaryClusterMatrixEquivPartition_apply {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}
    (v : {v : Matrix κ (Fin L) ℝ // IsBinaryClusterMatrix v}) :
    (binaryClusterMatrixEquivPartition κ L v).1 = partitionOfMatrix v.1 := rfl

@[simp]
lemma binaryClusterMatrixEquivPartition_symm_apply {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}
    (p : {X_part : Fin L → Finset κ //
      ProbabilityTheory.IsClusterPartition (Finset.univ : Finset κ) Finset.univ X_part}) :
    ((binaryClusterMatrixEquivPartition κ L).symm p).1 = matrixOfPartition p.1 := rfl

end PartitionEquiv

end BinaryClusterMatrix

/-! ### Section 2: The Mixed-Integer Bilinear Formulation (`MLIO-MIBP`) -/

section MIBPFormulation

section MIBPObj

variable {L : ℕ} {κ n : Type*} [Fintype κ]

/-- Objective of the mixed-integer bilinear formulation `MLIO-MIBP`:
$\sum_{l=1}^L \sum_{k=1}^K d(x_l, x^k) \cdot v_{k,l}$. -/
def mibpObj (d : (n → ℝ) → (n → ℝ) → ℝ) (xObs : κ → (n → ℝ))
    (x : Fin L → (n → ℝ)) (v : Matrix κ (Fin L) ℝ) : ℝ :=
  ∑ l : Fin L, ∑ k : κ, d (x l) (xObs k) * v k l

lemma mibpObj_def (d : (n → ℝ) → (n → ℝ) → ℝ) (xObs : κ → (n → ℝ))
    (x : Fin L → (n → ℝ)) (v : Matrix κ (Fin L) ℝ) :
    mibpObj d xObs x v = ∑ l : Fin L, ∑ k : κ, d (x l) (xObs k) * v k l := rfl

@[simp, grind =]
lemma mibpObj_apply (d : (n → ℝ) → (n → ℝ) → ℝ) (xObs : κ → (n → ℝ))
    (x : Fin L → (n → ℝ)) (v : Matrix κ (Fin L) ℝ) :
    mibpObj d xObs x v = ∑ l : Fin L, ∑ k : κ, d (x l) (xObs k) * v k l := rfl

lemma mibpObj_nonneg {d : (n → ℝ) → (n → ℝ) → ℝ} {xObs : κ → (n → ℝ)}
    {x : Fin L → (n → ℝ)} {v : Matrix κ (Fin L) ℝ}
    (hd : ∀ l k, 0 ≤ d (x l) (xObs k)) (hv : IsBinaryClusterMatrix v) :
    0 ≤ mibpObj d xObs x v :=
  Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hd l k) (hv.nonneg k l)

/-- For any binary cluster matrix `v`, `mibpObj` equals `indexedMlioObj` on the induced
partition `partitionOfMatrix v`. -/
theorem mibpObj_eq_indexedMlioObj (d : (n → ℝ) → (n → ℝ) → ℝ) (xObs : κ → (n → ℝ))
    (x : Fin L → (n → ℝ)) {v : Matrix κ (Fin L) ℝ} (hv : IsBinaryClusterMatrix v) :
    mibpObj d xObs x v = indexedMlioObj d xObs (partitionOfMatrix v) x := by
  rw [mibpObj_apply, indexedMlioObj_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [indexedClusterLoss_apply,
    ← Finset.sum_subset (Finset.subset_univ (partitionOfMatrix v l))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [(mem_partitionOfMatrix_iff v l k).mp hk, mul_one]
  · intro k _ hk
    rw [mem_partitionOfMatrix_iff] at hk
    rw [(hv.ne_one_iff_eq_zero k l).mp hk, mul_zero]

/-- For any cluster family `X_part : Fin L → Finset κ`, `mibpObj` evaluated at
`matrixOfPartition X_part` equals `indexedMlioObj`. -/
theorem mibpObj_matrixOfPartition_eq_indexedMlioObj [DecidableEq κ]
    (d : (n → ℝ) → (n → ℝ) → ℝ) (xObs : κ → (n → ℝ))
    (X_part : Fin L → Finset κ) (x : Fin L → (n → ℝ)) :
    mibpObj d xObs x (matrixOfPartition X_part) = indexedMlioObj d xObs X_part x := by
  rw [mibpObj_apply, indexedMlioObj_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [indexedClusterLoss_apply, ← Finset.sum_subset (Finset.subset_univ (X_part l))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [matrixOfPartition_apply, hk]
  · intro k _ hk
    simp [matrixOfPartition_apply, hk]

end MIBPObj

section MIBPPreds

variable {L : ℕ} {m n κ : Type*} [Fintype m] [Fintype n]

/-- Feasibility predicate for `MLIO-MIBP` matching the primal feasibility, strong duality,
dual feasibility, bilinear cluster-perturbation coupling, dual simplex normalization,
row-stochastic assignment, dual nonnegativity, and binary constraints. -/
def IsMIBPFeasible (A : Matrix m n ℝ) (b : m → ℝ) (xObs : κ → (n → ℝ))
    (x : Fin L → (n → ℝ)) (v : Matrix κ (Fin L) ℝ)
    (Y : Fin L → (m → ℝ)) (C : Fin L → (n → ℝ)) (E : κ → (n → ℝ)) : Prop :=
  (∀ l : Fin L, ∀ i : m, b i ≤ (A *ᵥ x l) i) ∧ (∀ l : Fin L, C l ⬝ᵥ x l = b ⬝ᵥ Y l) ∧
  (∀ l : Fin L, Aᵀ *ᵥ Y l = C l) ∧
  (∀ (k : κ) (l : Fin L), v k l • x l = v k l • (xObs k - E k)) ∧
  (∀ l : Fin L, ∑ i : m, Y l i = 1) ∧ (∀ k : κ, ∑ l : Fin L, v k l = 1) ∧
  (∀ (l : Fin L) (i : m), 0 ≤ Y l i) ∧ (∀ (k : κ) (l : Fin L), v k l = 0 ∨ v k l = 1)

lemma isMIBPFeasible_def (A : Matrix m n ℝ) (b : m → ℝ) (xObs : κ → (n → ℝ))
    (x : Fin L → (n → ℝ)) (v : Matrix κ (Fin L) ℝ)
    (Y : Fin L → (m → ℝ)) (C : Fin L → (n → ℝ)) (E : κ → (n → ℝ)) :
    IsMIBPFeasible A b xObs x v Y C E =
      ((∀ l : Fin L, ∀ i : m, b i ≤ (A *ᵥ x l) i) ∧ (∀ l : Fin L, C l ⬝ᵥ x l = b ⬝ᵥ Y l) ∧
       (∀ l : Fin L, Aᵀ *ᵥ Y l = C l) ∧
       (∀ (k : κ) (l : Fin L), v k l • x l = v k l • (xObs k - E k)) ∧
       (∀ l : Fin L, ∑ i : m, Y l i = 1) ∧ (∀ k : κ, ∑ l : Fin L, v k l = 1) ∧
       (∀ (l : Fin L) (i : m), 0 ≤ Y l i) ∧ (∀ (k : κ) (l : Fin L), v k l = 0 ∨ v k l = 1)) := rfl

@[simp, grind =]
lemma isMIBPFeasible_iff (A : Matrix m n ℝ) (b : m → ℝ) (xObs : κ → (n → ℝ))
    (x : Fin L → (n → ℝ)) (v : Matrix κ (Fin L) ℝ)
    (Y : Fin L → (m → ℝ)) (C : Fin L → (n → ℝ)) (E : κ → (n → ℝ)) :
    IsMIBPFeasible A b xObs x v Y C E ↔
      (∀ l : Fin L, ∀ i : m, b i ≤ (A *ᵥ x l) i) ∧ (∀ l : Fin L, C l ⬝ᵥ x l = b ⬝ᵥ Y l) ∧
      (∀ l : Fin L, Aᵀ *ᵥ Y l = C l) ∧
      (∀ (k : κ) (l : Fin L), v k l • x l = v k l • (xObs k - E k)) ∧
      (∀ l : Fin L, ∑ i : m, Y l i = 1) ∧ (∀ k : κ, ∑ l : Fin L, v k l = 1) ∧
      (∀ (l : Fin L) (i : m), 0 ≤ Y l i) ∧ (∀ (k : κ) (l : Fin L), v k l = 0 ∨ v k l = 1) :=
  Iff.rfl

/-- Finite-set specialization of `IsMIBPFeasible` on `X : Finset (n → ℝ)` with `κ := X` and
`xObs := Subtype.val`. -/
def IsSetMIBPFeasible (A : Matrix m n ℝ) (b : m → ℝ) (X : Finset (n → ℝ))
    (x : Fin L → (n → ℝ)) (v : Matrix X (Fin L) ℝ)
    (Y : Fin L → (m → ℝ)) (C : Fin L → (n → ℝ)) (E : X → (n → ℝ)) : Prop :=
  IsMIBPFeasible A b Subtype.val x v Y C E

lemma isSetMIBPFeasible_def (A : Matrix m n ℝ) (b : m → ℝ) (X : Finset (n → ℝ))
    (x : Fin L → (n → ℝ)) (v : Matrix X (Fin L) ℝ)
    (Y : Fin L → (m → ℝ)) (C : Fin L → (n → ℝ)) (E : X → (n → ℝ)) :
    IsSetMIBPFeasible A b X x v Y C E =
      ((∀ l : Fin L, ∀ i : m, b i ≤ (A *ᵥ x l) i) ∧ (∀ l : Fin L, C l ⬝ᵥ x l = b ⬝ᵥ Y l) ∧
       (∀ l : Fin L, Aᵀ *ᵥ Y l = C l) ∧
       (∀ (k : X) (l : Fin L), v k l • x l = v k l • (k.1 - E k)) ∧
       (∀ l : Fin L, ∑ i : m, Y l i = 1) ∧ (∀ k : X, ∑ l : Fin L, v k l = 1) ∧
       (∀ (l : Fin L) (i : m), 0 ≤ Y l i) ∧ (∀ (k : X) (l : Fin L), v k l = 0 ∨ v k l = 1)) :=
  rfl

@[simp, grind =]
lemma isSetMIBPFeasible_iff (A : Matrix m n ℝ) (b : m → ℝ) (X : Finset (n → ℝ))
    (x : Fin L → (n → ℝ)) (v : Matrix X (Fin L) ℝ)
    (Y : Fin L → (m → ℝ)) (C : Fin L → (n → ℝ)) (E : X → (n → ℝ)) :
    IsSetMIBPFeasible A b X x v Y C E ↔
      (∀ l : Fin L, ∀ i : m, b i ≤ (A *ᵥ x l) i) ∧ (∀ l : Fin L, C l ⬝ᵥ x l = b ⬝ᵥ Y l) ∧
      (∀ l : Fin L, Aᵀ *ᵥ Y l = C l) ∧
      (∀ (k : X) (l : Fin L), v k l • x l = v k l • (k.1 - E k)) ∧
      (∀ l : Fin L, ∑ i : m, Y l i = 1) ∧ (∀ k : X, ∑ l : Fin L, v k l = 1) ∧
      (∀ (l : Fin L) (i : m), 0 ≤ Y l i) ∧ (∀ (k : X) (l : Fin L), v k l = 0 ∨ v k l = 1) :=
  Iff.rfl

/-- Global optimality predicate for `MLIO-MIBP`. -/
def IsMIBPOptimal [Fintype κ] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (A : Matrix m n ℝ) (b : m → ℝ) (xObs : κ → (n → ℝ))
    (x : Fin L → (n → ℝ)) (v : Matrix κ (Fin L) ℝ)
    (Y : Fin L → (m → ℝ)) (C : Fin L → (n → ℝ)) (E : κ → (n → ℝ)) : Prop :=
  IsMIBPFeasible A b xObs x v Y C E ∧
    ∀ (x' : Fin L → (n → ℝ)) (v' : Matrix κ (Fin L) ℝ)
      (Y' : Fin L → (m → ℝ)) (C' : Fin L → (n → ℝ)) (E' : κ → (n → ℝ)),
      IsMIBPFeasible A b xObs x' v' Y' C' E' → mibpObj d xObs x v ≤ mibpObj d xObs x' v'

lemma isMIBPOptimal_def [Fintype κ] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (A : Matrix m n ℝ) (b : m → ℝ) (xObs : κ → (n → ℝ))
    (x : Fin L → (n → ℝ)) (v : Matrix κ (Fin L) ℝ)
    (Y : Fin L → (m → ℝ)) (C : Fin L → (n → ℝ)) (E : κ → (n → ℝ)) :
    IsMIBPOptimal d A b xObs x v Y C E =
      (IsMIBPFeasible A b xObs x v Y C E ∧
        ∀ (x' : Fin L → (n → ℝ)) (v' : Matrix κ (Fin L) ℝ)
          (Y' : Fin L → (m → ℝ)) (C' : Fin L → (n → ℝ)) (E' : κ → (n → ℝ)),
          IsMIBPFeasible A b xObs x' v' Y' C' E' → mibpObj d xObs x v ≤ mibpObj d xObs x' v') :=
  rfl

@[simp, grind =]
lemma isMIBPOptimal_iff [Fintype κ] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (A : Matrix m n ℝ) (b : m → ℝ) (xObs : κ → (n → ℝ))
    (x : Fin L → (n → ℝ)) (v : Matrix κ (Fin L) ℝ)
    (Y : Fin L → (m → ℝ)) (C : Fin L → (n → ℝ)) (E : κ → (n → ℝ)) :
    IsMIBPOptimal d A b xObs x v Y C E ↔
      IsMIBPFeasible A b xObs x v Y C E ∧
        ∀ (x' : Fin L → (n → ℝ)) (v' : Matrix κ (Fin L) ℝ)
          (Y' : Fin L → (m → ℝ)) (C' : Fin L → (n → ℝ)) (E' : κ → (n → ℝ)),
          IsMIBPFeasible A b xObs x' v' Y' C' E' → mibpObj d xObs x v ≤ mibpObj d xObs x' v' :=
  Iff.rfl

/-- Finite-set specialization of `IsMIBPOptimal` on `X : Finset (n → ℝ)`. -/
def IsSetMIBPOptimal (d : (n → ℝ) → (n → ℝ) → ℝ)
    (A : Matrix m n ℝ) (b : m → ℝ) (X : Finset (n → ℝ))
    (x : Fin L → (n → ℝ)) (v : Matrix X (Fin L) ℝ)
    (Y : Fin L → (m → ℝ)) (C : Fin L → (n → ℝ)) (E : X → (n → ℝ)) : Prop :=
  IsMIBPOptimal d A b Subtype.val x v Y C E

lemma isSetMIBPOptimal_def (d : (n → ℝ) → (n → ℝ) → ℝ)
    (A : Matrix m n ℝ) (b : m → ℝ) (X : Finset (n → ℝ))
    (x : Fin L → (n → ℝ)) (v : Matrix X (Fin L) ℝ)
    (Y : Fin L → (m → ℝ)) (C : Fin L → (n → ℝ)) (E : X → (n → ℝ)) :
    IsSetMIBPOptimal d A b X x v Y C E =
      (IsSetMIBPFeasible A b X x v Y C E ∧
        ∀ (x' : Fin L → (n → ℝ)) (v' : Matrix X (Fin L) ℝ)
          (Y' : Fin L → (m → ℝ)) (C' : Fin L → (n → ℝ)) (E' : X → (n → ℝ)),
          IsSetMIBPFeasible A b X x' v' Y' C' E' →
            mibpObj d Subtype.val x v ≤ mibpObj d Subtype.val x' v') := rfl

@[simp, grind =]
lemma isSetMIBPOptimal_iff (d : (n → ℝ) → (n → ℝ) → ℝ)
    (A : Matrix m n ℝ) (b : m → ℝ) (X : Finset (n → ℝ))
    (x : Fin L → (n → ℝ)) (v : Matrix X (Fin L) ℝ)
    (Y : Fin L → (m → ℝ)) (C : Fin L → (n → ℝ)) (E : X → (n → ℝ)) :
    IsSetMIBPOptimal d A b X x v Y C E ↔
      IsSetMIBPFeasible A b X x v Y C E ∧
        ∀ (x' : Fin L → (n → ℝ)) (v' : Matrix X (Fin L) ℝ)
          (Y' : Fin L → (m → ℝ)) (C' : Fin L → (n → ℝ)) (E' : X → (n → ℝ)),
          IsSetMIBPFeasible A b X x' v' Y' C' E' →
            mibpObj d Subtype.val x v ≤ mibpObj d Subtype.val x' v' := Iff.rfl

section MIBPProjections

variable {A : Matrix m n ℝ} {b : m → ℝ} {xObs : κ → (n → ℝ)}
  {x : Fin L → (n → ℝ)} {v : Matrix κ (Fin L) ℝ}
  {Y : Fin L → (m → ℝ)} {C : Fin L → (n → ℝ)} {E : κ → (n → ℝ)}

lemma IsMIBPFeasible.primalFeasible (h : IsMIBPFeasible A b xObs x v Y C E) (l : Fin L) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible A b (x l) := h.1 l

lemma IsMIBPFeasible.mem_polyhedronOmega (h : IsMIBPFeasible A b xObs x v Y C E) (l : Fin L) :
    x l ∈ polyhedronOmega A b := h.1 l

lemma IsMIBPFeasible.dotProduct_eq (h : IsMIBPFeasible A b xObs x v Y C E) (l : Fin L) :
    C l ⬝ᵥ x l = b ⬝ᵥ Y l := h.2.1 l

lemma IsMIBPFeasible.dualFeasible (h : IsMIBPFeasible A b xObs x v Y C E) (l : Fin L) :
    LinearProgramming.IsUnrestrictedIneqDualFeasible A (C l) (Y l) :=
  ⟨h.2.2.1 l, h.2.2.2.2.2.2.1 l⟩

lemma IsMIBPFeasible.bilinear_perturbation (h : IsMIBPFeasible A b xObs x v Y C E)
    (k : κ) (l : Fin L) : v k l • x l = v k l • (xObs k - E k) := h.2.2.2.1 k l

lemma IsMIBPFeasible.sum_dual_eq_one (h : IsMIBPFeasible A b xObs x v Y C E) (l : Fin L) :
    ∑ i : m, Y l i = 1 := h.2.2.2.2.1 l

lemma IsMIBPFeasible.dual_nonneg (h : IsMIBPFeasible A b xObs x v Y C E) (l : Fin L) (i : m) :
    0 ≤ Y l i := h.2.2.2.2.2.2.1 l i

lemma IsMIBPFeasible.isBinaryClusterMatrix (h : IsMIBPFeasible A b xObs x v Y C E) :
    IsBinaryClusterMatrix v := ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- Every feasible `MLIO-MIBP` cluster vector is forward minimization-optimal for `C l`. -/
theorem IsMIBPFeasible.isForwardMinOptimal (h : IsMIBPFeasible A b xObs x v Y C E) (l : Fin L) :
    IsForwardMinOptimal (polyhedronOmega A b) (C l) (x l) :=
  (LinearProgramming.isUnrestrictedIneqPrimalOptimal_iff_exists_isUnrestrictedIneqDualFeasible_eq
    ).mpr ⟨h.primalFeasible l, Y l, h.dualFeasible l, h.dotProduct_eq l⟩

/-- Every feasible `MLIO-MIBP` cluster vector is forward maximization-optimal for `-C l`. -/
theorem IsMIBPFeasible.isForwardMaxOptimal_neg (h : IsMIBPFeasible A b xObs x v Y C E)
    (l : Fin L) : IsForwardMaxOptimal (polyhedronOmega A b) (-C l) (x l) :=
  (isForwardMinOptimal_iff_isForwardMaxOptimal_neg _ _ _).mp (h.isForwardMinOptimal l)

lemma IsMIBPOptimal.isMIBPFeasible [Fintype κ] {d : (n → ℝ) → (n → ℝ) → ℝ}
    (h : IsMIBPOptimal d A b xObs x v Y C E) : IsMIBPFeasible A b xObs x v Y C E := h.1

lemma IsMIBPOptimal.le_obj [Fintype κ] {d : (n → ℝ) → (n → ℝ) → ℝ}
    (h : IsMIBPOptimal d A b xObs x v Y C E)
    {x' : Fin L → (n → ℝ)} {v' : Matrix κ (Fin L) ℝ}
    {Y' : Fin L → (m → ℝ)} {C' : Fin L → (n → ℝ)} {E' : κ → (n → ℝ)}
    (h' : IsMIBPFeasible A b xObs x' v' Y' C' E') :
    mibpObj d xObs x v ≤ mibpObj d xObs x' v' := h.2 x' v' Y' C' E' h'

end MIBPProjections

end MIBPPreds

section ClusterEquivalence

section Gluing

variable {L : ℕ} {n κ : Type*}

/-- Gluing lemma: given a binary cluster matrix `v`, any cluster-representative family `x` and
observations `xObs` admit a single global perturbation vector `E` satisfying the bilinear
coupling `v k l • x l = v k l • (xObs k - E k)`. -/
theorem exists_perturbation_of_isBinaryClusterMatrix {v : Matrix κ (Fin L) ℝ}
    (hv : IsBinaryClusterMatrix v) (xObs : κ → (n → ℝ)) (x : Fin L → (n → ℝ)) :
    ∃ E : κ → (n → ℝ), ∀ (k : κ) (l : Fin L), v k l • x l = v k l • (xObs k - E k) := by
  classical
  refine ⟨fun k ↦ xObs k - x (uniqueCluster hv k), fun k l ↦ ?_⟩
  rcases hv.entry_eq_zero_or_one k l with h0 | h1
  · simp [h0]
  · rw [h1, one_smul, one_smul, uniqueCluster_unique hv h1, sub_sub_cancel]

/-- Gluing lemma for clusterwise `IO` perturbations: given a binary cluster matrix `v` and
per-cluster perturbations `E_cluster l` matching `x l = xObs k - E_cluster l k` on
`partitionOfMatrix v l`, gluing along the unique cluster of each `k` produces a single global
perturbation `E` satisfying the bilinear `MIBP` coupling and agreeing with `E_cluster l` on each
cluster `l`. -/
theorem exists_glued_perturbation_of_partition [Fintype κ] {v : Matrix κ (Fin L) ℝ}
    (hv : IsBinaryClusterMatrix v) (xObs : κ → (n → ℝ)) (x : Fin L → (n → ℝ))
    (E_cluster : Fin L → κ → (n → ℝ))
    (hE : ∀ (l : Fin L), ∀ k ∈ partitionOfMatrix v l, x l = xObs k - E_cluster l k) :
    ∃ E : κ → (n → ℝ),
      (∀ (k : κ) (l : Fin L), v k l • x l = v k l • (xObs k - E k)) ∧
      (∀ (l : Fin L), ∀ k ∈ partitionOfMatrix v l, E k = E_cluster l k) := by
  classical
  refine ⟨fun k ↦ E_cluster (uniqueCluster hv k) k, fun k l ↦ ?_, fun l k hk ↦ ?_⟩
  · rcases hv.entry_eq_zero_or_one k l with h0 | h1
    · simp [h0]
    · have hl_eq : l = uniqueCluster hv k := uniqueCluster_unique hv h1
      have hmem : k ∈ partitionOfMatrix v l := (mem_partitionOfMatrix_iff v l k).mpr h1
      dsimp only
      rw [h1, one_smul, one_smul, ← hl_eq]
      exact hE l k hmem
  · have h1 : v k l = 1 := (mem_partitionOfMatrix_iff v l k).mp hk
    dsimp only
    rw [← uniqueCluster_unique hv h1]

end Gluing

variable {L : ℕ} {m n κ : Type*} [Fintype m] [Fintype n]

/-- Exact equivalence between `MIBP` feasibility and binary cluster assignment together with
per-cluster `IO` feasibility over `partitionOfMatrix v l`. -/
theorem isMIBPFeasible_iff_forall_isIndexedIOFeasible [Fintype κ]
    (A : Matrix m n ℝ) (b : m → ℝ) (xObs : κ → (n → ℝ))
    (x : Fin L → (n → ℝ)) (v : Matrix κ (Fin L) ℝ)
    (Y : Fin L → (m → ℝ)) (C : Fin L → (n → ℝ)) (E : κ → (n → ℝ)) :
    IsMIBPFeasible A b xObs x v Y C E ↔
      IsBinaryClusterMatrix v ∧
      ∀ l : Fin L, IsIndexedIOFeasible A b (partitionOfMatrix v l) xObs (C l) (Y l) (x l) E := by
  constructor
  · intro h
    refine ⟨h.isBinaryClusterMatrix, fun l ↦ ?_⟩
    refine ⟨h.1 l, h.2.1 l, h.2.2.1 l, fun k hk ↦ ?_, h.2.2.2.2.1 l, h.2.2.2.2.2.2.1 l⟩
    have h1 : v k l = 1 := (mem_partitionOfMatrix_iff v l k).mp hk
    have hbil := h.bilinear_perturbation k l
    rwa [h1, one_smul, one_smul] at hbil
  · rintro ⟨hv, hio⟩
    refine ⟨fun l ↦ (hio l).1, fun l ↦ (hio l).2.1, fun l ↦ (hio l).2.2.1, fun k l ↦ ?_,
      fun l ↦ (hio l).2.2.2.2.1, hv.1, fun l ↦ (hio l).2.2.2.2.2, hv.2⟩
    rcases hv.entry_eq_zero_or_one k l with h0 | h1
    · simp [h0]
    · rw [h1, one_smul, one_smul]
      exact (hio l).perturbation_eq ((mem_partitionOfMatrix_iff v l k).mpr h1)

/-- Constructing a feasible `MIBP` tuple from any cluster partition and per-cluster `IO`-feasible
solutions (with cluster-dependent perturbations `E_cluster l`). -/
theorem exists_isMIBPFeasible_of_forall_isIndexedIOFeasible [Fintype κ] [DecidableEq κ]
    {A : Matrix m n ℝ} {b : m → ℝ} {xObs : κ → (n → ℝ)} {X_part : Fin L → Finset κ}
    {x : Fin L → (n → ℝ)} {Y : Fin L → (m → ℝ)} {C : Fin L → (n → ℝ)}
    {E_cluster : Fin L → κ → (n → ℝ)}
    (hpart : ProbabilityTheory.IsClusterPartition (Finset.univ : Finset κ) Finset.univ X_part)
    (hio : ∀ l : Fin L, IsIndexedIOFeasible A b (X_part l) xObs (C l) (Y l) (x l) (E_cluster l)) :
    ∃ E : κ → (n → ℝ), IsMIBPFeasible A b xObs x (matrixOfPartition X_part) Y C E := by
  have hv : IsBinaryClusterMatrix (matrixOfPartition X_part) :=
    isBinaryClusterMatrix_matrixOfPartition hpart
  have hE : ∀ l : Fin L, ∀ k ∈ partitionOfMatrix (matrixOfPartition X_part) l,
      x l = xObs k - E_cluster l k := by
    intro l k hk
    rw [partitionOfMatrix_matrixOfPartition] at hk
    exact (hio l).perturbation_eq hk
  obtain ⟨E, hbil, _⟩ := exists_glued_perturbation_of_partition hv xObs x E_cluster hE
  refine ⟨E, fun l ↦ (hio l).1, fun l ↦ (hio l).2.1, fun l ↦ (hio l).2.2.1, hbil,
    fun l ↦ (hio l).2.2.2.2.1, hv.1, fun l ↦ (hio l).2.2.2.2.2, hv.2⟩

end ClusterEquivalence

section SetPartitionBridge

section PartitionMap

variable {L : ℕ} {n : Type*} [DecidableEq (n → ℝ)]

/-- Restrict a finite-set cluster family `X_part : Fin L → Finset (n → ℝ)` to the subtype `X`. -/
def subPartition (X : Finset (n → ℝ)) (X_part : Fin L → Finset (n → ℝ))
    (l : Fin L) : Finset X :=
  Finset.univ.filter fun u : X ↦ u.1 ∈ X_part l

lemma subPartition_def (X : Finset (n → ℝ)) (X_part : Fin L → Finset (n → ℝ)) (l : Fin L) :
    subPartition X X_part l = Finset.univ.filter fun u : X ↦ u.1 ∈ X_part l := rfl

@[simp, grind =]
lemma mem_subPartition_iff (X : Finset (n → ℝ)) (X_part : Fin L → Finset (n → ℝ))
    (l : Fin L) (u : X) : u ∈ subPartition X X_part l ↔ u.1 ∈ X_part l := by
  simp [subPartition]

/-- Lift a subtype cluster family `S_part : Fin L → Finset X` to `Fin L → Finset (n → ℝ)`. -/
def liftPartition (X : Finset (n → ℝ)) (S_part : Fin L → Finset X)
    (l : Fin L) : Finset (n → ℝ) :=
  (S_part l).image Subtype.val

lemma liftPartition_def (X : Finset (n → ℝ)) (S_part : Fin L → Finset X) (l : Fin L) :
    liftPartition X S_part l = (S_part l).image Subtype.val := rfl

@[simp, grind =]
lemma mem_liftPartition_iff (X : Finset (n → ℝ)) (S_part : Fin L → Finset X)
    (l : Fin L) (z : n → ℝ) :
    z ∈ liftPartition X S_part l ↔ ∃ hz : z ∈ X, (⟨z, hz⟩ : X) ∈ S_part l := by
  simp [liftPartition]

@[simp]
lemma subPartition_liftPartition (X : Finset (n → ℝ)) (S_part : Fin L → Finset X) :
    subPartition X (liftPartition X S_part) = S_part := by
  ext l u
  simp [mem_subPartition_iff, mem_liftPartition_iff]

lemma liftPartition_subPartition (X : Finset (n → ℝ)) {X_part : Fin L → Finset (n → ℝ)}
    (hsub : ∀ l, X_part l ⊆ X) : liftPartition X (subPartition X X_part) = X_part := by
  ext l z
  simp only [mem_liftPartition_iff, mem_subPartition_iff]
  exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hsub l hz, hz⟩⟩

lemma isClusterPartition_liftPartition_iff (X : Finset (n → ℝ))
    (S_part : Fin L → Finset X) :
    ProbabilityTheory.IsClusterPartition X Finset.univ (liftPartition X S_part) ↔
      ProbabilityTheory.IsClusterPartition (Finset.univ : Finset X) Finset.univ S_part := by
  rw [ProbabilityTheory.isClusterPartition_iff, ProbabilityTheory.isClusterPartition_iff]
  constructor
  · rintro ⟨hbi, hdisj⟩
    refine ⟨Finset.ext fun u ↦ ?_, fun l₁ _ l₂ _ hne ↦ Finset.disjoint_left.mpr fun u h1 h2 ↦ ?_⟩
    · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      have hu : u.1 ∈ Finset.univ.biUnion (liftPartition X S_part) := hbi.symm ▸ u.2
      rw [Finset.mem_biUnion] at hu
      obtain ⟨l, _, hl⟩ := hu
      rw [mem_liftPartition_iff] at hl
      obtain ⟨_, hl'⟩ := hl
      exact ⟨l, hl'⟩
    · have hdl := Finset.disjoint_left.mp (hdisj (Finset.mem_univ l₁) (Finset.mem_univ l₂) hne)
      exact hdl ((mem_liftPartition_iff X S_part l₁ u.1).mpr ⟨u.2, h1⟩)
        ((mem_liftPartition_iff X S_part l₂ u.1).mpr ⟨u.2, h2⟩)
  · rintro ⟨hbi, hdisj⟩
    refine ⟨Finset.ext fun z ↦ ?_, fun l₁ _ l₂ _ hne ↦ Finset.disjoint_left.mpr fun z h1 h2 ↦ ?_⟩
    · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_liftPartition_iff]
      refine ⟨fun ⟨l, hz, _⟩ ↦ hz, fun hz ↦ ?_⟩
      have hu : (⟨z, hz⟩ : X) ∈ Finset.univ := Finset.mem_univ _
      rw [← hbi, Finset.mem_biUnion] at hu
      obtain ⟨l, _, hl⟩ := hu
      exact ⟨l, hz, hl⟩
    · rw [mem_liftPartition_iff] at h1 h2
      obtain ⟨hz, h1'⟩ := h1
      obtain ⟨_, h2'⟩ := h2
      exact Finset.disjoint_left.mp (hdisj (Finset.mem_univ l₁) (Finset.mem_univ l₂) hne) h1' h2'

lemma indexedMlioObj_eq_mlioObj_liftPartition (d : (n → ℝ) → (n → ℝ) → ℝ)
    (X : Finset (n → ℝ)) (S_part : Fin L → Finset X) (x : Fin L → (n → ℝ)) :
    indexedMlioObj d Subtype.val S_part x = mlioObj d (liftPartition X S_part) x := by
  rw [indexedMlioObj_apply, mlioObj_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [indexedClusterLoss_apply, clusterLoss_apply, liftPartition_def,
    Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)]

end PartitionMap

variable {L : ℕ} {m n : Type*} [Fintype m] [Fintype n] [DecidableEq (n → ℝ)]

lemma isIndexedMLIOFeasible_liftPartition_iff (X : Finset (n → ℝ)) (Ω : Set (n → ℝ))
    (S_part : Fin L → Finset X) (x c : Fin L → (n → ℝ)) :
    IsIndexedMLIOFeasible (Finset.univ : Finset X) Ω S_part x c ↔
      IsMLIOFeasible X Ω (liftPartition X S_part) x c := by
  simp only [isIndexedMLIOFeasible_iff, isMLIOFeasible_iff, isClusterPartition_liftPartition_iff]

lemma isIndexedMLIOOptimal_liftPartition_iff (d : (n → ℝ) → (n → ℝ) → ℝ)
    (X : Finset (n → ℝ)) (Ω : Set (n → ℝ))
    (S_part : Fin L → Finset X) (x c : Fin L → (n → ℝ)) :
    IsIndexedMLIOOptimal d Finset.univ Subtype.val Ω S_part x c ↔
      IsMLIOOptimal d X Ω (liftPartition X S_part) x c := by
  rw [isIndexedMLIOOptimal_iff, isMLIOOptimal_iff, isIndexedMLIOFeasible_liftPartition_iff]
  refine and_congr_right fun _ ↦ ⟨fun h X_part' x' c' h' ↦ ?_, fun h S_part' x' c' h' ↦ ?_⟩
  · have hsub : ∀ l, X_part' l ⊆ X := fun l ↦ h'.2.1.subset (Finset.mem_univ l)
    have hEq := liftPartition_subPartition X hsub
    have hS' : IsIndexedMLIOFeasible (Finset.univ : Finset X) Ω
        (subPartition X X_part') x' c' := by
      rw [isIndexedMLIOFeasible_liftPartition_iff, hEq]
      exact h'
    simpa only [indexedMlioObj_eq_mlioObj_liftPartition, hEq] using
      h (subPartition X X_part') x' c' hS'
  · simpa only [indexedMlioObj_eq_mlioObj_liftPartition] using
      h (liftPartition X S_part') x' c'
        ((isIndexedMLIOFeasible_liftPartition_iff X Ω S_part' x' c').mp h')

lemma isIOFeasible_liftPartition_iff (A : Matrix m n ℝ) (b : m → ℝ)
    (X : Finset (n → ℝ)) (S_part_l : Finset X) (c : n → ℝ) (y : m → ℝ) (z : n → ℝ)
    (E : X → (n → ℝ)) :
    IsIndexedIOFeasible A b S_part_l Subtype.val c y z E ↔
      IsIOFeasible A b (S_part_l.image Subtype.val) c y z
        (fun u ↦ if hu : u ∈ X then E ⟨u, hu⟩ else 0) := by
  simp only [isIndexedIOFeasible_iff, isIOFeasible_iff, Finset.mem_image, Subtype.exists]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ ⟨fun h u ⟨a, ha, hmem, haeq⟩ ↦ ?_, fun h k hk ↦ ?_⟩
  · subst haeq
    simp only [ha, ↓reduceDIte]
    exact h ⟨a, ha⟩ hmem
  · have h1 := h k.1 ⟨k.1, k.2, hk, rfl⟩
    simpa only [k.2, ↓reduceDIte] using h1

end SetPartitionBridge

section MIBPExistence

variable {L : ℕ} {m n κ : Type*} [Fintype m] [Fintype n]

/-- Feasibility of `MLIO-MIBP` whenever `0 < L`, `\Omega` is nonempty, and `\Omega ≠ \mathbb{R}^n`.
-/
theorem exists_isMIBPFeasible_of_nonempty_ne_univ
    (A : Matrix m n ℝ) (b : m → ℝ) (xObs : κ → (n → ℝ)) {L : ℕ} (hL : 0 < L)
    (hΩ : (polyhedronOmega A b).Nonempty) (hne : polyhedronOmega A b ≠ Set.univ) :
    ∃ (x : Fin L → (n → ℝ)) (v : Matrix κ (Fin L) ℝ)
      (Y : Fin L → (m → ℝ)) (C : Fin L → (n → ℝ)) (E : κ → (n → ℝ)),
      IsMIBPFeasible A b xObs x v Y C E := by
  obtain ⟨c₀, y₀, z₀, E₀, hio, _⟩ :=
    exists_isIndexedIOFeasible_of_nonempty_ne_univ A b (∅ : Finset κ) xObs hΩ hne
  let l₀ : Fin L := ⟨0, hL⟩
  let v : Matrix κ (Fin L) ℝ := Matrix.of fun _ l ↦ if l = l₀ then 1 else 0
  refine ⟨fun _ ↦ z₀, v, fun _ ↦ y₀, fun _ ↦ c₀, fun k ↦ xObs k - z₀,
    fun _ ↦ hio.1, fun _ ↦ hio.2.1, fun _ ↦ hio.2.2.1, fun k l ↦ ?_,
    fun _ ↦ hio.2.2.2.2.1, fun k ↦ ?_, fun _ ↦ hio.2.2.2.2.2, fun k l ↦ ?_⟩
  · simp [sub_sub_cancel]
  · simp only [v, Matrix.of_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [v, Matrix.of_apply]
    split_ifs <;> simp

/-- Global attainment of `MLIO-MIBP` whenever `0 < L`, `\Omega` is nonempty,
`\Omega ≠ \mathbb{R}^n`, and `d` is continuous, nonnegative, and coercive in its first argument. -/
theorem exists_isMIBPOptimal_of_nonempty_ne_univ [Fintype κ]
    {d : (n → ℝ) → (n → ℝ) → ℝ} (hd_cont : ∀ x, Continuous fun z ↦ d z x)
    (hd_nonneg : ∀ z x, 0 ≤ d z x)
    (hd_coercive : ∀ x, Filter.Tendsto (fun z ↦ d z x) (Filter.cocompact (n → ℝ)) Filter.atTop)
    (A : Matrix m n ℝ) (b : m → ℝ) (xObs : κ → (n → ℝ)) {L : ℕ} (hL : 0 < L)
    (hΩ : (polyhedronOmega A b).Nonempty) (hne : polyhedronOmega A b ≠ Set.univ) :
    ∃ (x : Fin L → (n → ℝ)) (v : Matrix κ (Fin L) ℝ)
      (Y : Fin L → (m → ℝ)) (C : Fin L → (n → ℝ)) (E : κ → (n → ℝ)),
      IsMIBPOptimal d A b xObs x v Y C E := by
  classical
  let P_set : Set (Fin L → Finset κ) := indexedAllPartitions (Finset.univ : Finset κ) L
  have hP_finite : P_set.Finite :=
    (Set.Finite.pi fun _ : Fin L ↦ Finset.finite_toSet (Finset.univ : Finset κ).powerset).subset
      fun X_part hpart l _ ↦ Finset.mem_powerset.mpr (hpart.subset (Finset.mem_univ l))
  have hP_ne : P_set.Nonempty := by
    obtain ⟨_, v₀, _, _, _, hfeas₀⟩ :=
      exists_isMIBPFeasible_of_nonempty_ne_univ A b xObs hL hΩ hne
    exact ⟨partitionOfMatrix v₀, hfeas₀.isBinaryClusterMatrix.isClusterPartition⟩
  let P_fin : Finset (Fin L → Finset κ) := hP_finite.toFinset
  have hP_fin_ne : P_fin.Nonempty := by
    obtain ⟨p, hp⟩ := hP_ne; exact ⟨p, hP_finite.mem_toFinset.mpr hp⟩
  have hbest_for_part : ∀ p : {X_part // X_part ∈ P_fin},
      ∃ (x : Fin L → (n → ℝ)) (Y : Fin L → (m → ℝ)) (C : Fin L → (n → ℝ)) (E : κ → (n → ℝ)),
        IsMIBPFeasible A b xObs x (matrixOfPartition p.1) Y C E ∧
        ∀ (x' : Fin L → (n → ℝ)) (Y' : Fin L → (m → ℝ)) (C' : Fin L → (n → ℝ))
          (E' : κ → (n → ℝ)),
          IsMIBPFeasible A b xObs x' (matrixOfPartition p.1) Y' C' E' →
            indexedMlioObj d xObs p.1 x ≤ indexedMlioObj d xObs p.1 x' := by
    intro p
    have hex : ∀ l : Fin L, ∃ c y z E_cl,
        IsIndexedIOOptimal d A b (p.1 l) xObs c y z E_cl :=
      fun l ↦ exists_isIndexedIOOptimal_of_nonempty_ne_univ hd_cont hd_nonneg hd_coercive
        A b (p.1 l) xObs hΩ hne
    choose C Y x E_cl hopt using hex
    obtain ⟨E, hfeas⟩ := exists_isMIBPFeasible_of_forall_isIndexedIOFeasible
      (hP_finite.mem_toFinset.mp p.2) fun l ↦ (hopt l).isIndexedIOFeasible
    refine ⟨x, Y, C, E, hfeas, fun x' Y' C' E' hfeas' ↦ ?_⟩
    rw [isMIBPFeasible_iff_forall_isIndexedIOFeasible,
      partitionOfMatrix_matrixOfPartition] at hfeas'
    exact Finset.sum_le_sum fun l _ ↦ (hopt l).le_loss (hfeas'.2 l)
  choose optX optY optC optE hspec using hbest_for_part
  obtain ⟨X_star, _, hX_star_min⟩ := P_fin.attach.exists_min_image
    (fun p ↦ indexedMlioObj d xObs p.1 (optX p)) (Finset.attach_nonempty_iff.mpr hP_fin_ne)
  refine ⟨optX X_star, matrixOfPartition X_star.1, optY X_star, optC X_star, optE X_star,
    (hspec X_star).1, fun x' v' Y' C' E' hfeas' ↦ ?_⟩
  have hv' := hfeas'.isBinaryClusterMatrix
  let p' : {X_part // X_part ∈ P_fin} := ⟨partitionOfMatrix v',
    hP_finite.mem_toFinset.mpr hv'.isClusterPartition⟩
  have h1 := hX_star_min p' (Finset.mem_attach _ p')
  have h2 := (hspec p').2 x' Y' C' E' (by rwa [matrixOfPartition_partitionOfMatrix hv'])
  rw [mibpObj_matrixOfPartition_eq_indexedMlioObj, mibpObj_eq_indexedMlioObj d xObs x' hv']
  exact h1.trans h2

end MIBPExistence

end MIBPFormulation

/-! ### Section 3: Generalization of Inverse Learning (`IO`) and `L = 1` Reduction -/

section MIBPGeneralizesIO

variable {L : ℕ} {m n κ : Type*} [Fintype m] [Fintype n]

/-- Every optimal solution to `MLIO-MIBP` induces an optimal solution to `IO` on each cluster
`partitionOfMatrix vStar l`. -/
theorem IsMIBPOptimal.isIndexedIOOptimal [Fintype κ]
    {d : (n → ℝ) → (n → ℝ) → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {xObs : κ → (n → ℝ)}
    {xStar : Fin L → (n → ℝ)} {vStar : Matrix κ (Fin L) ℝ}
    {YStar : Fin L → (m → ℝ)} {CStar : Fin L → (n → ℝ)} {EStar : κ → (n → ℝ)}
    (hopt : IsMIBPOptimal d A b xObs xStar vStar YStar CStar EStar) (l : Fin L) :
    IsIndexedIOOptimal d A b (partitionOfMatrix vStar l) xObs
      (CStar l) (YStar l) (xStar l) EStar := by
  classical
  have hfeas :=
    (isMIBPFeasible_iff_forall_isIndexedIOFeasible A b xObs xStar vStar YStar CStar EStar).mp
      hopt.isMIBPFeasible
  refine ⟨hfeas.2 l, fun c' y' z' E' h' ↦ ?_⟩
  let xNew : Fin L → (n → ℝ) := Function.update xStar l z'
  let YNew : Fin L → (m → ℝ) := Function.update YStar l y'
  let CNew : Fin L → (n → ℝ) := Function.update CStar l c'
  let ENew : κ → (n → ℝ) := fun k ↦ if vStar k l = 1 then E' k else EStar k
  have hfeasNew : IsMIBPFeasible A b xObs xNew vStar YNew CNew ENew := by
    rw [isMIBPFeasible_iff_forall_isIndexedIOFeasible]
    refine ⟨hfeas.1, fun l' ↦ ?_⟩
    by_cases hl : l' = l
    · subst hl
      simp only [xNew, YNew, CNew, Function.update_self]
      refine ⟨h'.1, h'.2.1, h'.2.2.1, fun k hk ↦ ?_, h'.2.2.2.2.1, h'.2.2.2.2.2⟩
      have hv1 : vStar k l' = 1 := (mem_partitionOfMatrix_iff vStar l' k).mp hk
      simpa only [ENew, hv1, ↓reduceIte] using h'.perturbation_eq hk
    · simp only [xNew, YNew, CNew, Function.update_of_ne hl]
      have hio := hfeas.2 l'
      refine ⟨hio.1, hio.2.1, hio.2.2.1, fun k hk ↦ ?_, hio.2.2.2.2.1, hio.2.2.2.2.2⟩
      have hv1 : vStar k l' = 1 := (mem_partitionOfMatrix_iff vStar l' k).mp hk
      have hv0 : vStar k l = 0 := hfeas.1.eq_zero_of_ne hv1 (Ne.symm hl)
      have hvne : vStar k l ≠ 1 := by rw [hv0]; norm_num
      simpa only [ENew, hvne, ↓reduceIte] using hio.perturbation_eq hk
  have hle := hopt.le_obj hfeasNew
  rw [mibpObj_eq_indexedMlioObj d xObs xStar hfeas.1,
    mibpObj_eq_indexedMlioObj d xObs xNew hfeas.1, indexedMlioObj_apply, indexedMlioObj_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ l),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hle
  have hsum_eq : ∑ l' ∈ Finset.univ.erase l,
      indexedClusterLoss d (xNew l') (partitionOfMatrix vStar l') xObs =
      ∑ l' ∈ Finset.univ.erase l,
        indexedClusterLoss d (xStar l') (partitionOfMatrix vStar l') xObs :=
    Finset.sum_congr rfl fun l' hl' ↦ by
      simp [xNew, Function.update_of_ne (Finset.ne_of_mem_erase hl')]
  rw [hsum_eq] at hle
  simpa only [xNew, Function.update_self] using (add_le_add_iff_right _).mp hle

/-- Finite-set version of the per-cluster `IO` optimality theorem for `MLIO-MIBP`. -/
theorem IsSetMIBPOptimal.isIOOptimal [DecidableEq (n → ℝ)]
    {d : (n → ℝ) → (n → ℝ) → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {X : Finset (n → ℝ)}
    {xStar : Fin L → (n → ℝ)} {vStar : Matrix X (Fin L) ℝ}
    {YStar : Fin L → (m → ℝ)} {CStar : Fin L → (n → ℝ)} {EStar : X → (n → ℝ)}
    (hopt : IsSetMIBPOptimal d A b X xStar vStar YStar CStar EStar) (l : Fin L) :
    IsIOOptimal d A b (liftPartition X (partitionOfMatrix vStar) l)
      (CStar l) (YStar l) (xStar l) (fun u ↦ if hu : u ∈ X then EStar ⟨u, hu⟩ else 0) := by
  have hio := IsMIBPOptimal.isIndexedIOOptimal hopt l
  refine ⟨(isIOFeasible_liftPartition_iff A b X (partitionOfMatrix vStar l)
    (CStar l) (YStar l) (xStar l) EStar).mp hio.1, fun c' y' z' E' h' ↦ ?_⟩
  have hsub : IsIndexedIOFeasible A b (partitionOfMatrix vStar l) Subtype.val
      c' y' z' (fun k ↦ E' k.1) := by
    refine ⟨h'.1, h'.2.1, h'.2.2.1, fun k hk ↦ ?_, h'.2.2.2.2.1, h'.2.2.2.2.2⟩
    exact h'.perturbation_eq (Finset.mem_image_of_mem Subtype.val hk)
  have hloss := hio.le_loss hsub
  simpa only [clusterLoss_apply, indexedClusterLoss_apply, liftPartition_def,
    Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext hab), id_eq] using hloss

section FinOneReduction

lemma isBinaryClusterMatrix_fin_one_iff (v : Matrix κ (Fin 1) ℝ) :
    IsBinaryClusterMatrix v ↔ ∀ k : κ, v k 0 = 1 := by
  rw [isBinaryClusterMatrix_iff]
  refine ⟨fun ⟨hsum, _⟩ k ↦ by simpa using hsum k, fun hv ↦ ⟨fun k ↦ by simp [hv k], ?_⟩⟩
  intro k l
  rw [Fin.eq_zero l]
  exact Or.inr (hv k)

lemma partitionOfMatrix_fin_one_eq_univ [Fintype κ] {v : Matrix κ (Fin 1) ℝ}
    (hv : ∀ k : κ, v k 0 = 1) : partitionOfMatrix v 0 = Finset.univ := by
  ext k
  simp [hv k]

/-- Single-cluster reduction (`L = 1`) of `IsMIBPFeasible` to indexed `IO` feasibility. -/
theorem isMIBPFeasible_fin_one_iff_isIndexedIOFeasible [Fintype κ]
    (A : Matrix m n ℝ) (b : m → ℝ) (xObs : κ → (n → ℝ))
    (x : Fin 1 → (n → ℝ)) (v : Matrix κ (Fin 1) ℝ)
    (Y : Fin 1 → (m → ℝ)) (C : Fin 1 → (n → ℝ)) (E : κ → (n → ℝ)) :
    IsMIBPFeasible A b xObs x v Y C E ↔
      (∀ k : κ, v k 0 = 1) ∧ IsIndexedIOFeasible A b Finset.univ xObs (C 0) (Y 0) (x 0) E := by
  rw [isMIBPFeasible_iff_forall_isIndexedIOFeasible, isBinaryClusterMatrix_fin_one_iff,
    Fin.forall_fin_one]
  constructor
  · rintro ⟨hv, hio⟩
    rw [partitionOfMatrix_fin_one_eq_univ hv] at hio
    exact ⟨hv, hio⟩
  · rintro ⟨hv, hio⟩
    rw [partitionOfMatrix_fin_one_eq_univ hv]
    exact ⟨hv, hio⟩

/-- Single-cluster reduction (`L = 1`) of `IsMIBPOptimal` to indexed `IO` optimality. -/
theorem isMIBPOptimal_fin_one_iff_isIndexedIOOptimal [Fintype κ]
    (d : (n → ℝ) → (n → ℝ) → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (xObs : κ → (n → ℝ))
    (x : Fin 1 → (n → ℝ)) (v : Matrix κ (Fin 1) ℝ)
    (Y : Fin 1 → (m → ℝ)) (C : Fin 1 → (n → ℝ)) (E : κ → (n → ℝ)) :
    IsMIBPOptimal d A b xObs x v Y C E ↔
      (∀ k : κ, v k 0 = 1) ∧
      IsIndexedIOOptimal d A b Finset.univ xObs (C 0) (Y 0) (x 0) E := by
  rw [isMIBPOptimal_iff, isIndexedIOOptimal_iff, isMIBPFeasible_fin_one_iff_isIndexedIOFeasible]
  constructor
  · rintro ⟨⟨hv, hio⟩, hmin⟩
    refine ⟨hv, hio, fun c' y' z' E' h' ↦ ?_⟩
    let v1 : Matrix κ (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    have hfeas' : IsMIBPFeasible A b xObs (fun _ ↦ z') v1 (fun _ ↦ y') (fun _ ↦ c') E' :=
      (isMIBPFeasible_fin_one_iff_isIndexedIOFeasible A b xObs _ v1 _ _ E').mpr
        ⟨fun _ ↦ rfl, h'⟩
    have hle := hmin (fun _ ↦ z') v1 (fun _ ↦ y') (fun _ ↦ c') E' hfeas'
    simpa [mibpObj_apply, indexedClusterLoss_apply, hv, v1] using hle
  · rintro ⟨hv, hio, hmin⟩
    refine ⟨⟨hv, hio⟩, fun x' v' Y' C' E' h' ↦ ?_⟩
    obtain ⟨hv', hio'⟩ :=
      (isMIBPFeasible_fin_one_iff_isIndexedIOFeasible A b xObs x' v' Y' C' E').mp h'
    have hle := hmin (C' 0) (Y' 0) (x' 0) E' hio'
    simpa [mibpObj_apply, indexedClusterLoss_apply, hv, hv'] using hle

/-- Single-cluster reduction (`L = 1`) of `IsSetMIBPOptimal` to `IO` optimality. -/
theorem isSetMIBPOptimal_fin_one_iff_isIOOptimal [DecidableEq (n → ℝ)]
    (d : (n → ℝ) → (n → ℝ) → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (X : Finset (n → ℝ))
    (x : Fin 1 → (n → ℝ)) (v : Matrix X (Fin 1) ℝ)
    (Y : Fin 1 → (m → ℝ)) (C : Fin 1 → (n → ℝ)) (E : X → (n → ℝ)) :
    IsSetMIBPOptimal d A b X x v Y C E ↔
      (∀ k : X, v k 0 = 1) ∧
      IsIOOptimal d A b X (C 0) (Y 0) (x 0) (fun u ↦ if hu : u ∈ X then E ⟨u, hu⟩ else 0) := by
  have himg : (Finset.univ : Finset X).image Subtype.val = X := by ext u; simp
  rw [IsSetMIBPOptimal, isMIBPOptimal_fin_one_iff_isIndexedIOOptimal, isIndexedIOOptimal_iff,
    isIOOptimal_iff, isIOFeasible_liftPartition_iff, himg]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h c' y' z' E' h' ↦ ?_, fun h c' y' z' E' h' ↦ ?_⟩
  · have hsub : IsIndexedIOFeasible A b Finset.univ Subtype.val c' y' z' (fun k ↦ E' k.1) :=
      ⟨h'.1, h'.2.1, h'.2.2.1, fun k _ ↦ h'.perturbation_eq k.2, h'.2.2.2.2.1, h'.2.2.2.2.2⟩
    simpa only [indexedClusterLoss_apply, clusterLoss_apply, ← himg,
      Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext hab), id_eq] using
      h c' y' z' (fun k ↦ E' k.1) hsub
  · have h'set : IsIOFeasible A b X c' y' z' (fun u ↦ if hu : u ∈ X then E' ⟨u, hu⟩ else 0) :=
      ⟨h'.1, h'.2.1, h'.2.2.1,
        fun u hu ↦ by simpa [hu] using h'.perturbation_eq (Finset.mem_univ ⟨u, hu⟩),
        h'.2.2.2.2.1, h'.2.2.2.2.2⟩
    simpa only [indexedClusterLoss_apply, clusterLoss_apply, ← himg,
      Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext hab), id_eq] using
      h c' y' z' (fun u ↦ if hu : u ∈ X then E' ⟨u, hu⟩ else 0) h'set

end FinOneReduction

end MIBPGeneralizesIO

/-! ### Section 4: Equivalence Between `MLIO-MIBP` and `MLIO` (`\label{Thm:MLIO_Equal}`) -/

section MLIOEquivalence

section RegularityHelpers

variable {m n : Type*} [Fintype n]

/-- If every row of `A` is nonzero and `m` is nonempty, then `polyhedronOmega A b ≠ Set.univ`. -/
theorem polyhedronOmega_ne_univ_of_forall_row_ne_zero [Nonempty m]
    {A : Matrix m n ℝ} {b : m → ℝ} (hA : ∀ i : m, A i ≠ 0) :
    polyhedronOmega A b ≠ Set.univ := by
  intro huniv
  obtain ⟨i₀⟩ := ‹Nonempty m›
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp (hA i₀)
  have hpos : 0 < A i₀ ⬝ᵥ A i₀ :=
    Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (A i₀ j))
      ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hj₀⟩
  let x : n → ℝ := ((b i₀ - 1) / (A i₀ ⬝ᵥ A i₀)) • A i₀
  have hle : b i₀ ≤ (A *ᵥ x) i₀ := (huniv ▸ Set.mem_univ x) i₀
  have hcalc : (A *ᵥ x) i₀ = b i₀ - 1 := by
    change A i₀ ⬝ᵥ x = b i₀ - 1
    dsimp only [x]
    rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne']
  linarith

private lemma ne_univ_of_isForwardMinOptimal_ne_zero {Ω : Set (n → ℝ)} {c z : n → ℝ}
    (hopt : IsForwardMinOptimal Ω c z) (hc : c ≠ 0) : Ω ≠ Set.univ := by
  intro huniv
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc
  have hpos : 0 < c ⬝ᵥ c :=
    Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (c j))
      ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hj₀⟩
  have hle := hopt.le_dotProduct (huniv ▸ Set.mem_univ (z - c))
  rw [dotProduct_sub] at hle
  linarith

end RegularityHelpers

section RepairedTheorem1

variable {L : ℕ} {m n κ : Type*} [Fintype m] [Fintype n]

private lemma exists_rescaled_mibp_of_isIndexedMLIOFeasible [Fintype κ] [DecidableEq κ]
    {A : Matrix m n ℝ} {b : m → ℝ} (xObs : κ → (n → ℝ))
    (hne : polyhedronOmega A b ≠ Set.univ)
    {X_part : Fin L → Finset κ} {x c : Fin L → (n → ℝ)}
    (hmlio : IsIndexedMLIOFeasible (Finset.univ : Finset κ) (polyhedronOmega A b) X_part x c) :
    ∃ (s : Fin L → ℝ) (Y : Fin L → (m → ℝ)) (E : κ → (n → ℝ)), (∀ l : Fin L, 0 < s l) ∧
      IsMIBPFeasible A b xObs x (matrixOfPartition X_part) Y (fun l ↦ s l • c l) E := by
  have hc : ∀ l : Fin L, c l ≠ 0 := fun l ↦ mt (hmlio.2.2 l).mp hne
  have hex : ∀ l : Fin L, ∃ (s : ℝ) (y : m → ℝ) (E : κ → (n → ℝ)),
      0 < s ∧ IsIndexedIOFeasible A b (X_part l) xObs (s • c l) y (x l) E := fun l ↦ by
    obtain ⟨s, hs, y, E, hio⟩ :=
      exists_smul_isIndexedIOFeasible_of_isForwardMinOptimal (X_part l) xObs (hc l) (hmlio.1 l)
    exact ⟨s, y, E, hs, hio⟩
  choose s Y E_cl hs hio using hex
  obtain ⟨E, hfeas⟩ := exists_isMIBPFeasible_of_forall_isIndexedIOFeasible hmlio.2.1 hio
  exact ⟨s, Y, E, hs, hfeas⟩

/-- Forward equivalence under Slater's condition: every optimal solution to `MLIO-MIBP` induces an
optimal solution to `MLIO` with the exact same `(xStar, CStar)`. -/
theorem IsMIBPOptimal.isIndexedMLIOOptimal_of_slater [Fintype κ] [DecidableEq κ]
    {d : (n → ℝ) → (n → ℝ) → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {xObs : κ → (n → ℝ)}
    {xStar : Fin L → (n → ℝ)} {vStar : Matrix κ (Fin L) ℝ}
    {YStar : Fin L → (m → ℝ)} {CStar : Fin L → (n → ℝ)} {EStar : κ → (n → ℝ)}
    (hslater : ∃ x₀ : n → ℝ, ∀ i, b i < (A *ᵥ x₀) i)
    (hopt : IsMIBPOptimal d A b xObs xStar vStar YStar CStar EStar) :
    IsIndexedMLIOOptimal d Finset.univ xObs (polyhedronOmega A b)
      (partitionOfMatrix vStar) xStar CStar := by
  have hfeas :=
    (isMIBPFeasible_iff_forall_isIndexedIOFeasible A b xObs xStar vStar YStar CStar EStar).mp
      hopt.isMIBPFeasible
  have hc_ne : ∀ l : Fin L, CStar l ≠ 0 :=
    fun l ↦ (hfeas.2 l).cost_ne_zero_of_slater hslater
  have hne : ∀ l : Fin L, polyhedronOmega A b ≠ Set.univ :=
    fun l ↦ ne_univ_of_isForwardMinOptimal_ne_zero (hfeas.2 l).isForwardMinOptimal (hc_ne l)
  refine ⟨⟨fun l ↦ (hfeas.2 l).isForwardMinOptimal, hfeas.1.isClusterPartition,
    fun l ↦ iff_of_false (hc_ne l) (hne l)⟩, fun X_part' x' c' h' ↦ ?_⟩
  by_cases hL : L = 0
  · subst hL; simp [indexedMlioObj_apply]
  · obtain ⟨_, _, _, _, hmibp'⟩ :=
      exists_rescaled_mibp_of_isIndexedMLIOFeasible xObs (hne ⟨0, Nat.pos_of_ne_zero hL⟩) h'
    have hle := hopt.le_obj hmibp'
    rwa [mibpObj_eq_indexedMlioObj d xObs xStar hfeas.1,
      mibpObj_matrixOfPartition_eq_indexedMlioObj d xObs X_part' x'] at hle

/-- Finite-set forward equivalence from `MLIO-MIBP` to `MLIO` under Slater's condition. -/
theorem IsSetMIBPOptimal.isMLIOOptimal_of_slater [DecidableEq (n → ℝ)]
    {d : (n → ℝ) → (n → ℝ) → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {X : Finset (n → ℝ)}
    {xStar : Fin L → (n → ℝ)} {vStar : Matrix X (Fin L) ℝ}
    {YStar : Fin L → (m → ℝ)} {CStar : Fin L → (n → ℝ)} {EStar : X → (n → ℝ)}
    (hslater : ∃ x₀ : n → ℝ, ∀ i, b i < (A *ᵥ x₀) i)
    (hopt : IsSetMIBPOptimal d A b X xStar vStar YStar CStar EStar) :
    IsMLIOOptimal d X (polyhedronOmega A b)
      (liftPartition X (partitionOfMatrix vStar)) xStar CStar :=
  (isIndexedMLIOOptimal_liftPartition_iff d X (polyhedronOmega A b)
    (partitionOfMatrix vStar) xStar CStar).mp
    (IsMIBPOptimal.isIndexedMLIOOptimal_of_slater hslater hopt)

/-- Converse equivalence up to positive simplex rescaling: under `∀ i, A i ≠ 0` and
`\Omega ≠ \mathbb{R}^n` (without Slater's condition), any `MLIO` optimum yields an `MIBP`
optimum with positive scalar rescalings `s l • CStar l`. -/
theorem exists_smul_isMIBPOptimal_of_isIndexedMLIOOptimal [Fintype κ] [DecidableEq κ]
    {d : (n → ℝ) → (n → ℝ) → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {xObs : κ → (n → ℝ)}
    {X_part : Fin L → Finset κ} {xStar CStar : Fin L → (n → ℝ)}
    (hA : ∀ i : m, A i ≠ 0) (hne : polyhedronOmega A b ≠ Set.univ)
    (hopt : IsIndexedMLIOOptimal d Finset.univ xObs (polyhedronOmega A b) X_part xStar CStar) :
    ∃ (s : Fin L → ℝ) (YStar : Fin L → (m → ℝ)) (EStar : κ → (n → ℝ)),
      (∀ l : Fin L, 0 < s l) ∧
      IsMIBPOptimal d A b xObs xStar (matrixOfPartition X_part) YStar
        (fun l ↦ s l • CStar l) EStar := by
  obtain ⟨s, YStar, EStar, hs, hfeas⟩ :=
    exists_rescaled_mibp_of_isIndexedMLIOFeasible xObs hne hopt.1
  refine ⟨s, YStar, EStar, hs, hfeas, fun x' v' Y' C' E' hfeas' ↦ ?_⟩
  have hio' :=
    (isMIBPFeasible_iff_forall_isIndexedIOFeasible A b xObs x' v' Y' C' E').mp hfeas'
  have hfr : ∀ l : Fin L, ∃ c'' : n → ℝ,
      c'' ≠ 0 ∧ IsForwardMinOptimal (polyhedronOmega A b) c'' (x' l) := fun l ↦ by
    have hmem : x' l ∈ frontier (polyhedronOmega A b) :=
      (hio'.2 l).mem_frontier_of_forall_row_ne_zero hA
    rw [← omegaOptSet_polyhedronOmega_eq_frontier] at hmem
    exact hmem.2
  choose c'' hc''_ne hc''_opt using hfr
  have hmlio' : IsIndexedMLIOFeasible (Finset.univ : Finset κ) (polyhedronOmega A b)
      (partitionOfMatrix v') x' c'' :=
    ⟨hc''_opt, hio'.1.isClusterPartition, fun l ↦ iff_of_false (hc''_ne l) hne⟩
  have hle := hopt.2 (partitionOfMatrix v') x' c'' hmlio'
  rwa [mibpObj_matrixOfPartition_eq_indexedMlioObj d xObs X_part xStar,
    mibpObj_eq_indexedMlioObj d xObs x' hio'.1]

/-- Finite-set converse equivalence from `MLIO` to `MLIO-MIBP` up to positive simplex rescaling.
-/
theorem exists_smul_isSetMIBPOptimal_of_isMLIOOptimal [DecidableEq (n → ℝ)]
    {d : (n → ℝ) → (n → ℝ) → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {X : Finset (n → ℝ)}
    {X_part : Fin L → Finset (n → ℝ)} {xStar CStar : Fin L → (n → ℝ)}
    (hA : ∀ i : m, A i ≠ 0) (hne : polyhedronOmega A b ≠ Set.univ)
    (hopt : IsMLIOOptimal d X (polyhedronOmega A b) X_part xStar CStar) :
    ∃ (s : Fin L → ℝ) (YStar : Fin L → (m → ℝ)) (EStar : X → (n → ℝ)),
      (∀ l : Fin L, 0 < s l) ∧
      IsSetMIBPOptimal d A b X xStar (matrixOfPartition (subPartition X X_part)) YStar
        (fun l ↦ s l • CStar l) EStar := by
  have hsub : ∀ l, X_part l ⊆ X := fun l ↦ hopt.1.2.1.subset (Finset.mem_univ l)
  have hEq := liftPartition_subPartition X hsub
  have hidx : IsIndexedMLIOOptimal d Finset.univ Subtype.val (polyhedronOmega A b)
      (subPartition X X_part) xStar CStar :=
    (isIndexedMLIOOptimal_liftPartition_iff d X (polyhedronOmega A b)
      (subPartition X X_part) xStar CStar).mpr (by rwa [hEq])
  exact exists_smul_isMIBPOptimal_of_isIndexedMLIOOptimal hA hne hidx

/-- Exact bidirectional equivalence for fixed `(xStar, CStar)` under Slater's condition and
nonzero rows of `A`: `(xStar, CStar)` extends to an `MIBP` optimum iff it extends to an `MLIO`
optimum and each `CStar l` lies in the dual simplex image matching `CStar l ⬝ᵥ xStar l = b ⬝ᵥ y`.
-/
theorem isMIBPOptimal_iff_exists_partition_isIndexedMLIOOptimal [Nonempty m]
    [Fintype κ] [DecidableEq κ]
    (d : (n → ℝ) → (n → ℝ) → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (xObs : κ → (n → ℝ))
    (xStar CStar : Fin L → (n → ℝ))
    (hA : ∀ i : m, A i ≠ 0) (hslater : ∃ x₀ : n → ℝ, ∀ i, b i < (A *ᵥ x₀) i) :
    (∃ (vStar : Matrix κ (Fin L) ℝ) (YStar : Fin L → (m → ℝ)) (EStar : κ → (n → ℝ)),
      IsMIBPOptimal d A b xObs xStar vStar YStar CStar EStar) ↔
      (∃ X_part, IsIndexedMLIOOptimal d Finset.univ xObs (polyhedronOmega A b)
        X_part xStar CStar) ∧
      ∀ l : Fin L, ∃ y : m → ℝ,
        (∑ i : m, y i = 1) ∧ (∀ i : m, 0 ≤ y i) ∧
        Aᵀ *ᵥ y = CStar l ∧ CStar l ⬝ᵥ xStar l = b ⬝ᵥ y := by
  have hne : polyhedronOmega A b ≠ Set.univ := polyhedronOmega_ne_univ_of_forall_row_ne_zero hA
  constructor
  · rintro ⟨vStar, YStar, EStar, hopt⟩
    have hfeas := hopt.isMIBPFeasible
    refine ⟨⟨partitionOfMatrix vStar, hopt.isIndexedMLIOOptimal_of_slater hslater⟩, fun l ↦ ?_⟩
    exact ⟨YStar l, hfeas.sum_dual_eq_one l, hfeas.dual_nonneg l, hfeas.2.2.1 l,
      hfeas.dotProduct_eq l⟩
  · rintro ⟨⟨X_part, hmlio⟩, hdual⟩
    choose YStar hYsum hYnn hYeq hYdot using hdual
    let vStar : Matrix κ (Fin L) ℝ := matrixOfPartition X_part
    have hv : IsBinaryClusterMatrix vStar :=
      isBinaryClusterMatrix_matrixOfPartition hmlio.1.2.1
    obtain ⟨EStar, hbil⟩ := exists_perturbation_of_isBinaryClusterMatrix hv xObs xStar
    refine ⟨vStar, YStar, EStar, ⟨fun l ↦ (hmlio.1.1 l).mem, hYdot, hYeq, hbil, hYsum, hv.1,
      hYnn, hv.2⟩, fun x' v' Y' C' E' hfeas' ↦ ?_⟩
    have hio' :=
      (isMIBPFeasible_iff_forall_isIndexedIOFeasible A b xObs x' v' Y' C' E').mp hfeas'
    have hmlio' : IsIndexedMLIOFeasible (Finset.univ : Finset κ) (polyhedronOmega A b)
        (partitionOfMatrix v') x' C' :=
      ⟨fun l ↦ (hio'.2 l).isForwardMinOptimal, hio'.1.isClusterPartition,
        fun l ↦ iff_of_false ((hio'.2 l).cost_ne_zero_of_slater hslater) hne⟩
    have hle := hmlio.2 (partitionOfMatrix v') x' C' hmlio'
    rwa [mibpObj_matrixOfPartition_eq_indexedMlioObj d xObs X_part xStar,
      mibpObj_eq_indexedMlioObj d xObs x' hio'.1]

/-- Finite-set bidirectional equivalence between `MLIO-MIBP` and `MLIO` for fixed
`(xStar, CStar)`. -/
theorem isSetMIBPOptimal_iff_exists_partition_isMLIOOptimal [Nonempty m] [DecidableEq (n → ℝ)]
    (d : (n → ℝ) → (n → ℝ) → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (X : Finset (n → ℝ))
    (xStar CStar : Fin L → (n → ℝ))
    (hA : ∀ i : m, A i ≠ 0) (hslater : ∃ x₀ : n → ℝ, ∀ i, b i < (A *ᵥ x₀) i) :
    (∃ (vStar : Matrix X (Fin L) ℝ) (YStar : Fin L → (m → ℝ)) (EStar : X → (n → ℝ)),
      IsSetMIBPOptimal d A b X xStar vStar YStar CStar EStar) ↔
      (∃ X_part, IsMLIOOptimal d X (polyhedronOmega A b) X_part xStar CStar) ∧
      ∀ l : Fin L, ∃ y : m → ℝ,
        (∑ i : m, y i = 1) ∧ (∀ i : m, 0 ≤ y i) ∧
        Aᵀ *ᵥ y = CStar l ∧ CStar l ⬝ᵥ xStar l = b ⬝ᵥ y := by
  simp only [IsSetMIBPOptimal]
  rw [isMIBPOptimal_iff_exists_partition_isIndexedMLIOOptimal d A b Subtype.val xStar CStar hA
    hslater]
  refine and_congr_left fun _ ↦ ⟨fun ⟨S_part, h⟩ ↦ ⟨liftPartition X S_part,
    (isIndexedMLIOOptimal_liftPartition_iff d X (polyhedronOmega A b) S_part xStar CStar).mp h⟩,
    fun ⟨X_part, h⟩ ↦ ?_⟩
  have hsub : ∀ l, X_part l ⊆ X := fun l ↦ h.1.2.1.subset (Finset.mem_univ l)
  exact ⟨subPartition X X_part, (isIndexedMLIOOptimal_liftPartition_iff d X (polyhedronOmega A b)
    (subPartition X X_part) xStar CStar).mpr (by rwa [liftPartition_subPartition X hsub])⟩

/-- Projected `(X_part, xStar)` equivalence without Slater's condition: assuming only
`Nonempty m` and `∀ i, A i ≠ 0`, a pair `(X_part, xStar)` extends to an `MIBP` optimum iff it
extends to an `MLIO` optimum. -/
theorem exists_isMIBPOptimal_iff_exists_isIndexedMLIOOptimal [Nonempty m] [Fintype κ]
    [DecidableEq κ] (d : (n → ℝ) → (n → ℝ) → ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (xObs : κ → (n → ℝ)) (X_part : Fin L → Finset κ) (xStar : Fin L → (n → ℝ))
    (hA : ∀ i : m, A i ≠ 0) :
    (∃ (YStar : Fin L → (m → ℝ)) (CStar : Fin L → (n → ℝ)) (EStar : κ → (n → ℝ)),
      IsMIBPOptimal d A b xObs xStar (matrixOfPartition X_part) YStar CStar EStar) ↔
      ∃ CStar : Fin L → (n → ℝ),
        IsIndexedMLIOOptimal d Finset.univ xObs (polyhedronOmega A b) X_part xStar CStar := by
  have hne : polyhedronOmega A b ≠ Set.univ := polyhedronOmega_ne_univ_of_forall_row_ne_zero hA
  constructor
  · rintro ⟨YStar, CStar, EStar, hopt⟩
    have hfeas :=
      (isMIBPFeasible_iff_forall_isIndexedIOFeasible A b xObs xStar (matrixOfPartition X_part)
        YStar CStar EStar).mp hopt.isMIBPFeasible
    have hpart := (isBinaryClusterMatrix_matrixOfPartition_iff X_part).mp hfeas.1
    rw [partitionOfMatrix_matrixOfPartition] at hfeas
    have hfr : ∀ l : Fin L, ∃ c : n → ℝ,
        c ≠ 0 ∧ IsForwardMinOptimal (polyhedronOmega A b) c (xStar l) := fun l ↦ by
      have hmem : xStar l ∈ frontier (polyhedronOmega A b) :=
        (hfeas.2 l).mem_frontier_of_forall_row_ne_zero hA
      rw [← omegaOptSet_polyhedronOmega_eq_frontier] at hmem
      exact hmem.2
    choose C' hC'_ne hC'_opt using hfr
    refine ⟨C', ⟨hC'_opt, hpart, fun l ↦ iff_of_false (hC'_ne l) hne⟩,
      fun X_part' x' c' h' ↦ ?_⟩
    obtain ⟨_, _, _, _, hmibp'⟩ := exists_rescaled_mibp_of_isIndexedMLIOFeasible xObs hne h'
    have hle := hopt.le_obj hmibp'
    rwa [mibpObj_matrixOfPartition_eq_indexedMlioObj d xObs X_part xStar,
      mibpObj_matrixOfPartition_eq_indexedMlioObj d xObs X_part' x'] at hle
  · rintro ⟨CStar, hmlio⟩
    obtain ⟨s, YStar, EStar, _, hopt⟩ :=
      exists_smul_isMIBPOptimal_of_isIndexedMLIOOptimal hA hne hmlio
    exact ⟨YStar, fun l ↦ s l • CStar l, EStar, hopt⟩

/-- Finite-set projected `(X_part, xStar)` equivalence between `MLIO-MIBP` and `MLIO` without
Slater's condition. -/
theorem exists_isSetMIBPOptimal_iff_exists_isMLIOOptimal [Nonempty m] [DecidableEq (n → ℝ)]
    (d : (n → ℝ) → (n → ℝ) → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (X : Finset (n → ℝ))
    (X_part : Fin L → Finset (n → ℝ)) (xStar : Fin L → (n → ℝ))
    (hA : ∀ i : m, A i ≠ 0) :
    (∃ (vStar : Matrix X (Fin L) ℝ) (YStar : Fin L → (m → ℝ)) (CStar : Fin L → (n → ℝ))
        (EStar : X → (n → ℝ)),
      liftPartition X (partitionOfMatrix vStar) = X_part ∧
      IsSetMIBPOptimal d A b X xStar vStar YStar CStar EStar) ↔
      ∃ CStar : Fin L → (n → ℝ),
        IsMLIOOptimal d X (polyhedronOmega A b) X_part xStar CStar := by
  constructor
  · rintro ⟨vStar, YStar, CStar, EStar, rfl, hopt⟩
    have hv : IsBinaryClusterMatrix vStar := hopt.isMIBPFeasible.isBinaryClusterMatrix
    have hopt' : IsMIBPOptimal d A b Subtype.val xStar
        (matrixOfPartition (partitionOfMatrix vStar)) YStar CStar EStar := by
      rwa [matrixOfPartition_partitionOfMatrix hv]
    obtain ⟨C', hC'⟩ := (exists_isMIBPOptimal_iff_exists_isIndexedMLIOOptimal d A b Subtype.val
      (partitionOfMatrix vStar) xStar hA).mp ⟨YStar, CStar, EStar, hopt'⟩
    exact ⟨C', (isIndexedMLIOOptimal_liftPartition_iff d X (polyhedronOmega A b)
      (partitionOfMatrix vStar) xStar C').mp hC'⟩
  · rintro ⟨CStar, hopt⟩
    have hsub : ∀ l, X_part l ⊆ X := fun l ↦ hopt.1.2.1.subset (Finset.mem_univ l)
    have hEq := liftPartition_subPartition X hsub
    have hidx : IsIndexedMLIOOptimal d Finset.univ Subtype.val (polyhedronOmega A b)
        (subPartition X X_part) xStar CStar :=
      (isIndexedMLIOOptimal_liftPartition_iff d X (polyhedronOmega A b)
        (subPartition X X_part) xStar CStar).mpr (by rwa [hEq])
    obtain ⟨YStar, C', EStar, hmibp⟩ :=
      (exists_isMIBPOptimal_iff_exists_isIndexedMLIOOptimal d A b Subtype.val
        (subPartition X X_part) xStar hA).mpr ⟨CStar, hidx⟩
    exact ⟨matrixOfPartition (subPartition X X_part), YStar, C', EStar,
      by rw [partitionOfMatrix_matrixOfPartition, hEq], hmibp⟩

/-- Optimal objective value equality between `MLIO-MIBP` and indexed `MLIO` under nonzero rows of
`A` and `[Nonempty m]`. -/
theorem IsMIBPOptimal.mibpObj_eq_of_isIndexedMLIOOptimal [Nonempty m] [Fintype κ] [DecidableEq κ]
    {d : (n → ℝ) → (n → ℝ) → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {xObs : κ → (n → ℝ)}
    {xStar : Fin L → (n → ℝ)} {vStar : Matrix κ (Fin L) ℝ}
    {YStar : Fin L → (m → ℝ)} {CStar : Fin L → (n → ℝ)} {EStar : κ → (n → ℝ)}
    {X_part' : Fin L → Finset κ} {x' c' : Fin L → (n → ℝ)}
    (hA : ∀ i : m, A i ≠ 0)
    (hmibp : IsMIBPOptimal d A b xObs xStar vStar YStar CStar EStar)
    (hmlio : IsIndexedMLIOOptimal d Finset.univ xObs (polyhedronOmega A b) X_part' x' c') :
    mibpObj d xObs xStar vStar = indexedMlioObj d xObs X_part' x' := by
  have hv := hmibp.isMIBPFeasible.isBinaryClusterMatrix
  have hmibp_mat : IsMIBPOptimal d A b xObs xStar
      (matrixOfPartition (partitionOfMatrix vStar)) YStar CStar EStar := by
    rwa [matrixOfPartition_partitionOfMatrix hv]
  obtain ⟨C1, hC1⟩ := (exists_isMIBPOptimal_iff_exists_isIndexedMLIOOptimal d A b xObs
    (partitionOfMatrix vStar) xStar hA).mp ⟨YStar, CStar, EStar, hmibp_mat⟩
  rw [mibpObj_eq_indexedMlioObj d xObs xStar hv]
  exact le_antisymm (hC1.2 X_part' x' c' hmlio.1)
    (hmlio.2 (partitionOfMatrix vStar) xStar C1 hC1.1)

/-- Optimal objective value equality between finite-set `MLIO-MIBP` and `MLIO`. -/
theorem IsSetMIBPOptimal.mibpObj_eq_of_isMLIOOptimal [Nonempty m] [DecidableEq (n → ℝ)]
    {d : (n → ℝ) → (n → ℝ) → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {X : Finset (n → ℝ)}
    {xStar : Fin L → (n → ℝ)} {vStar : Matrix X (Fin L) ℝ}
    {YStar : Fin L → (m → ℝ)} {CStar : Fin L → (n → ℝ)} {EStar : X → (n → ℝ)}
    {X_part' : Fin L → Finset (n → ℝ)} {x' c' : Fin L → (n → ℝ)}
    (hA : ∀ i : m, A i ≠ 0)
    (hmibp : IsSetMIBPOptimal d A b X xStar vStar YStar CStar EStar)
    (hmlio : IsMLIOOptimal d X (polyhedronOmega A b) X_part' x' c') :
    mibpObj d Subtype.val xStar vStar = mlioObj d X_part' x' := by
  have hsub : ∀ l, X_part' l ⊆ X := fun l ↦ hmlio.1.2.1.subset (Finset.mem_univ l)
  have hEq := liftPartition_subPartition X hsub
  have hidx : IsIndexedMLIOOptimal d Finset.univ Subtype.val (polyhedronOmega A b)
      (subPartition X X_part') x' c' :=
    (isIndexedMLIOOptimal_liftPartition_iff d X (polyhedronOmega A b)
      (subPartition X X_part') x' c').mpr (by rwa [hEq])
  have heq := IsMIBPOptimal.mibpObj_eq_of_isIndexedMLIOOptimal hA hmibp hidx
  rwa [indexedMlioObj_eq_mlioObj_liftPartition, hEq] at heq

end RepairedTheorem1

section Theorem1Counterexamples

private lemma isSetMIBPOptimal_singleton_fin1 {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (z₀ : n → ℝ) (Y₀ : m → ℝ) (C₀ : n → ℝ)
    (hprimal : ∀ i : m, b i ≤ (A *ᵥ z₀) i) (hdot : C₀ ⬝ᵥ z₀ = b ⬝ᵥ Y₀)
    (hdual : Aᵀ *ᵥ Y₀ = C₀) (hsum : ∑ i : m, Y₀ i = 1) (hnn : ∀ i : m, 0 ≤ Y₀ i) :
    IsSetMIBPOptimal (fun z x ↦ ‖z - x‖) A b {z₀} (fun (_ : Fin 1) ↦ z₀)
      (Matrix.of fun _ _ ↦ 1) (fun _ ↦ Y₀) (fun _ ↦ C₀) (fun _ ↦ 0) := by
  refine ⟨⟨fun _ ↦ hprimal, fun _ ↦ hdot, fun _ ↦ hdual, fun k _ ↦ ?_,
    fun _ ↦ hsum, fun _ ↦ by simp, fun _ ↦ hnn, fun _ _ ↦ Or.inr rfl⟩,
    fun x' v' Y' C' E' h' ↦ ?_⟩
  · have hk : k.1 = z₀ := Finset.mem_singleton.mp k.2
    simp [hk]
  · have h0 : mibpObj (fun z x ↦ ‖z - x‖) Subtype.val (fun _ ↦ z₀)
        (Matrix.of fun (_ : ({z₀} : Finset (n → ℝ))) (_ : Fin 1) ↦ (1 : ℝ)) = 0 := by
      simp only [mibpObj_apply, Fin.sum_univ_one]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk : k.1 = z₀ := Finset.mem_singleton.mp k.2
      simp [hk]
    rw [h0]
    exact mibpObj_nonneg (fun _ _ ↦ norm_nonneg _) h'.isBinaryClusterMatrix

/-- Converse scaling counterexample: on `\Omega = [1, 5]` (`x ≥ 1, -x ≥ -5`) satisfying Slater's
condition and `∀ i, A i ≠ 0`, `C^* = ![2]` gives an `MLIO` optimum with zero loss, yet no
`(v^*, Y^*, E^*)` makes `(x^*, v^*, Y^*, C^*, E^*)` feasible for `MLIO-MIBP`. -/
theorem exists_isMLIOOptimal_not_exists_isMIBPOptimal_same_cost :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (b : Fin 2 → ℝ) (X₀ : Finset (Fin 1 → ℝ))
      (X_part : Fin 1 → Finset (Fin 1 → ℝ)) (xStar CStar : Fin 1 → (Fin 1 → ℝ)),
      (∃ x₀ : Fin 1 → ℝ, ∀ i, b i < (A *ᵥ x₀) i) ∧
      (∀ i, A i ≠ 0) ∧ polyhedronOmega A b ≠ Set.univ ∧
      IsMLIOOptimal (fun z x ↦ ‖z - x‖) X₀ (polyhedronOmega A b) X_part xStar CStar ∧
      ¬ ∃ vStar YStar EStar, IsSetMIBPFeasible A b X₀ xStar vStar YStar CStar EStar := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]
  let b : Fin 2 → ℝ := ![1, -5]
  let X₀ : Finset (Fin 1 → ℝ) := {![1]}
  let X_part : Fin 1 → Finset (Fin 1 → ℝ) := fun _ ↦ X₀
  let xStar : Fin 1 → (Fin 1 → ℝ) := fun _ ↦ ![1]
  let CStar : Fin 1 → (Fin 1 → ℝ) := fun _ ↦ ![2]
  have hslater : ∃ x₀ : Fin 1 → ℝ, ∀ i, b i < (A *ᵥ x₀) i :=
    ⟨![3], fun i ↦ by fin_cases i <;> norm_num [A, b, Matrix.mulVec, dotProduct]⟩
  have hA : ∀ i, A i ≠ 0 := fun i hi ↦ by
    have h0 := congrFun hi 0
    fin_cases i <;> norm_num [A] at h0
  have hne : polyhedronOmega A b ≠ Set.univ := polyhedronOmega_ne_univ_of_forall_row_ne_zero hA
  have hmlio : IsMLIOOptimal (fun z x ↦ ‖z - x‖) X₀ (polyhedronOmega A b) X_part xStar CStar := by
    rw [isMLIOOptimal_fin_one_iff]
    refine ⟨rfl, ⟨fun i ↦ ?_, fun x' hx' ↦ ?_⟩, ?_, fun z' c' _ _ ↦ ?_⟩
    · fin_cases i <;> norm_num [A, b, xStar, Matrix.mulVec, dotProduct]
    · have hx0 : 1 ≤ x' 0 := by simpa [A, b, Matrix.mulVec, dotProduct] using hx' 0
      change ![2] ⬝ᵥ ![1] ≤ ![2] ⬝ᵥ x'
      simp only [dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]
      linarith
    · exact iff_of_false (fun h0 ↦ by have := congrFun h0 0; norm_num [CStar] at this) hne
    · simp only [X₀, xStar, clusterLoss_apply, Finset.sum_singleton, sub_self, norm_zero]
      exact norm_nonneg _
  refine ⟨A, b, X₀, X_part, xStar, CStar, hslater, hA, hne, hmlio, ?_⟩
  rintro ⟨vStar, YStar, EStar, hfeas⟩
  have hdual := congrFun (hfeas.2.2.1 0) 0
  have hsum := hfeas.sum_dual_eq_one 0
  have hnn : 0 ≤ YStar 0 1 := hfeas.dual_nonneg 0 1
  norm_num [A, CStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hdual hsum
  linarith

/-- Forward zero-cost counterexample without Slater's condition: on `\Omega = {![0]}` via
`x ≥ 0, -x ≥ 0`, `C^* = 0` gives a zero-loss `MLIO-MIBP` optimum, yet violates the nonzero cost
condition of `MLIO`. -/
theorem exists_isMIBPOptimal_not_isMLIOOptimal_without_slater :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (b : Fin 2 → ℝ) (X₀ : Finset (Fin 1 → ℝ))
      (xStar : Fin 1 → (Fin 1 → ℝ)) (vStar : Matrix X₀ (Fin 1) ℝ)
      (YStar : Fin 1 → (Fin 2 → ℝ)) (CStar : Fin 1 → (Fin 1 → ℝ)) (EStar : X₀ → (Fin 1 → ℝ)),
      (∀ i, A i ≠ 0) ∧ polyhedronOmega A b ≠ Set.univ ∧
      IsSetMIBPOptimal (fun z x ↦ ‖z - x‖) A b X₀ xStar vStar YStar CStar EStar ∧
      ¬ ∃ X_part, IsMLIOFeasible X₀ (polyhedronOmega A b) X_part xStar CStar := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]
  let b : Fin 2 → ℝ := ![0, 0]
  have hA : ∀ i, A i ≠ 0 := fun i hi ↦ by
    have h0 := congrFun hi 0
    fin_cases i <;> norm_num [A] at h0
  have hne : polyhedronOmega A b ≠ Set.univ := polyhedronOmega_ne_univ_of_forall_row_ne_zero hA
  have hopt := isSetMIBPOptimal_singleton_fin1 A b ![0] ![1 / 2, 1 / 2] 0
    (fun i ↦ by fin_cases i <;> norm_num [A, b, Matrix.mulVec, dotProduct])
    (by simp [b]) (by ext j; fin_cases j; norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (by norm_num [Fin.sum_univ_two]) (fun i ↦ by fin_cases i <;> norm_num)
  refine ⟨A, b, {![0]}, _, _, _, _, _, hA, hne, hopt, ?_⟩
  rintro ⟨X_part, hmlio⟩
  exact hne ((hmlio.2.2 0).mp rfl)

/-- Sign-convention witness for literal maximization `MLIO`: on `\Omega = [1, 5]` with
`X_0 = {![1]}` and strict Slater interior point `![3]`, `C^* = ![1]` is optimal for `MLIO-MIBP`,
yet no partition makes `(X_part, x^*, C^*)` feasible for literal maximization
`IsMLIOMaxFeasible`. -/
theorem exists_isMIBPOptimal_not_isMLIOMaxOptimal :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (b : Fin 2 → ℝ) (X₀ : Finset (Fin 1 → ℝ))
      (xStar : Fin 1 → (Fin 1 → ℝ)) (vStar : Matrix X₀ (Fin 1) ℝ)
      (YStar : Fin 1 → (Fin 2 → ℝ)) (CStar : Fin 1 → (Fin 1 → ℝ)) (EStar : X₀ → (Fin 1 → ℝ)),
      (∃ x₀ : Fin 1 → ℝ, ∀ i, b i < (A *ᵥ x₀) i) ∧
      IsSetMIBPOptimal (fun z x ↦ ‖z - x‖) A b X₀ xStar vStar YStar CStar EStar ∧
      ¬ ∃ X_part, IsMLIOMaxFeasible X₀ (polyhedronOmega A b) X_part xStar CStar := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]
  let b : Fin 2 → ℝ := ![1, -5]
  have hslater : ∃ x₀ : Fin 1 → ℝ, ∀ i, b i < (A *ᵥ x₀) i :=
    ⟨![3], fun i ↦ by fin_cases i <;> norm_num [A, b, Matrix.mulVec, dotProduct]⟩
  have hopt := isSetMIBPOptimal_singleton_fin1 A b ![1] ![1, 0] ![1]
    (fun i ↦ by fin_cases i <;> norm_num [A, b, Matrix.mulVec, dotProduct])
    (by norm_num [b, dotProduct, Fin.sum_univ_two])
    (by ext j; fin_cases j; norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (by norm_num [Fin.sum_univ_two]) (fun i ↦ by fin_cases i <;> norm_num)
  refine ⟨A, b, {![1]}, _, _, _, _, _, hslater, hopt, ?_⟩
  rintro ⟨X_part, hmax⟩
  have h5 : ![5] ∈ polyhedronOmega A b := fun i ↦ by
    fin_cases i <;> norm_num [A, b, Matrix.mulVec, dotProduct]
  have hle := (hmax.1 0).dotProduct_le h5
  norm_num [dotProduct] at hle

end Theorem1Counterexamples

end MLIOEquivalence

end Papers.arxiv_2212_05201
