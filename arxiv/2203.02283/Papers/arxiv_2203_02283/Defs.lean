module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "An attack on Zarankiewicz's
   problem through SAT solving", arXiv:2203.02283, https://arxiv.org/abs/2203.02283. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Zarankiewicz
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Multiset.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

/-!
# Core Definitions for Zarankiewicz's Problem (`arXiv:2203.02283`)

This module defines the oriented binary-matrix Zarankiewicz function $z_{a,b}(m, n)$, admissible
and maximal binary matrices, row/column sums and total weight, the canonical bridge to Mathlib's
`SimpleGraph.zarankiewicz` when $a = b \ge 1$, and the $(a+1)$-subset packing number $T_{a,b}(m)$
from Sections 1.1 and 2 of Jeremy Tan, *An attack on Zarankiewicz's problem through SAT solving*
(`arXiv:2203.02283`).
-/

public section

open Finset Matrix

namespace Papers.arxiv_2203_02283

/-! ### 1. Binary Matrices, Minors, Admissibility, and Weight -/

/-- A binary matrix `A : Matrix (Fin m) (Fin n) Bool` has an all-one `a × b` minor if there exist
`a` rows and `b` columns whose intersection entries are all `true`. -/
def HasAllOneMinor {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (a b : ℕ) : Prop :=
  ∃ R : Finset (Fin m), ∃ C : Finset (Fin n),
    R.card = a ∧ C.card = b ∧ ∀ i ∈ R, ∀ j ∈ C, A i j = true

lemma hasAllOneMinor_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (a b : ℕ) :
    HasAllOneMinor A a b =
      (∃ R : Finset (Fin m), ∃ C : Finset (Fin n),
        R.card = a ∧ C.card = b ∧ ∀ i ∈ R, ∀ j ∈ C, A i j = true) := by
  unfold HasAllOneMinor
  rfl

@[simp]
lemma hasAllOneMinor_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (a b : ℕ) :
    HasAllOneMinor A a b ↔
      ∃ R : Finset (Fin m), ∃ C : Finset (Fin n),
        R.card = a ∧ C.card = b ∧ ∀ i ∈ R, ∀ j ∈ C, A i j = true := by
  rw [hasAllOneMinor_def]

lemma hasAllOneMinor_iff_powersetCard {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (a b : ℕ) :
    HasAllOneMinor A a b ↔
      ∃ R ∈ (Finset.univ : Finset (Fin m)).powersetCard a,
        ∃ C ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
          ∀ i ∈ R, ∀ j ∈ C, A i j = true := by
  rw [hasAllOneMinor_iff]
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
  exact ⟨fun ⟨R, C, hR, hC, h⟩ ↦ ⟨R, hR, C, hC, h⟩,
    fun ⟨R, hR, C, hC, h⟩ ↦ ⟨R, C, hR, hC, h⟩⟩

/-- Scoped decidability instance for `HasAllOneMinor`. -/
scoped instance instDecidableHasAllOneMinor {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (a b : ℕ) :
    Decidable (HasAllOneMinor A a b) :=
  @decidable_of_iff' _ _ (hasAllOneMinor_iff_powersetCard A a b) <|
    Finset.decidableExistsAndFinset (p := fun R ↦
      ∃ C ∈ (Finset.univ : Finset (Fin n)).powersetCard b, ∀ i ∈ R, ∀ j ∈ C, A i j = true)
      (_hp := fun R ↦ Finset.decidableExistsAndFinset (p := fun C ↦
        ∀ i ∈ R, ∀ j ∈ C, A i j = true)
        (_hp := fun _ ↦ @Finset.decidableDforallFinset _ _ _
          (fun _ _ ↦ @Finset.decidableDforallFinset _ _ _ (fun _ _ ↦ inferInstance))))

/-- A binary matrix is `(a, b)`-admissible if it contains no all-one `a × b` minor. -/
def IsAdmissible {m n : ℕ} (a b : ℕ) (A : Matrix (Fin m) (Fin n) Bool) : Prop :=
  ¬ HasAllOneMinor A a b

lemma isAdmissible_def {m n : ℕ} (a b : ℕ) (A : Matrix (Fin m) (Fin n) Bool) :
    IsAdmissible a b A = ¬ HasAllOneMinor A a b := by
  unfold IsAdmissible
  rfl

@[simp]
lemma isAdmissible_iff {m n : ℕ} (a b : ℕ) (A : Matrix (Fin m) (Fin n) Bool) :
    IsAdmissible a b A ↔
      ∀ (R : Finset (Fin m)) (C : Finset (Fin n)),
        R.card = a → C.card = b → ∃ i ∈ R, ∃ j ∈ C, A i j = false := by
  rw [isAdmissible_def, hasAllOneMinor_def]
  push Not
  simp only [Bool.not_eq_true]

/-- Scoped decidability instance for `IsAdmissible`. -/
scoped instance instDecidableIsAdmissible {m n : ℕ} (a b : ℕ) (A : Matrix (Fin m) (Fin n) Bool) :
    Decidable (IsAdmissible a b A) :=
  decidable_of_iff' (¬ HasAllOneMinor A a b) (by rw [isAdmissible_def])

/-- The number of `true` entries in row `i` of a binary matrix `A`. -/
def rowSum {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ A i j = true).card

lemma rowSum_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) :
    rowSum A i = (Finset.univ.filter fun j : Fin n ↦ A i j = true).card := by
  unfold rowSum
  rfl

lemma rowSum_eq_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) :
    rowSum A i = ∑ j : Fin n, if A i j then 1 else 0 := by
  rw [rowSum_def, Finset.card_filter]

lemma rowSum_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) :
    rowSum A i ≤ n := by
  rw [rowSum_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The number of `true` entries in column `j` of a binary matrix `A`. -/
def colSum {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ A i j = true).card

lemma colSum_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (j : Fin n) :
    colSum A j = (Finset.univ.filter fun i : Fin m ↦ A i j = true).card := by
  unfold colSum
  rfl

lemma colSum_eq_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (j : Fin n) :
    colSum A j = ∑ i : Fin m, if A i j then 1 else 0 := by
  rw [colSum_def, Finset.card_filter]

lemma colSum_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (j : Fin n) :
    colSum A j ≤ m := by
  rw [colSum_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The total number of `true` (one) entries in a binary matrix `A`. -/
def onesCount {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) : ℕ :=
  ∑ i : Fin m, rowSum A i

lemma onesCount_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    onesCount A = ∑ i : Fin m, rowSum A i := by
  unfold onesCount
  rfl

lemma onesCount_eq_sum_rowSum {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    onesCount A = ∑ i : Fin m, rowSum A i :=
  onesCount_def A

lemma onesCount_eq_sum_colSum {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    onesCount A = ∑ j : Fin n, colSum A j := by
  rw [onesCount_def]
  simp_rw [rowSum_eq_sum, colSum_eq_sum]
  exact Finset.sum_comm

lemma onesCount_eq_card_filter {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    onesCount A = (Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 = true).card := by
  rw [onesCount_def]
  simp_rw [rowSum_eq_sum, Finset.card_filter, Fintype.sum_prod_type]

lemma onesCount_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    onesCount A ≤ m * n := by
  calc
    onesCount A = ∑ i : Fin m, rowSum A i := onesCount_def A
    _ ≤ ∑ _i : Fin m, n := Finset.sum_le_sum fun i _ ↦ rowSum_le A i
    _ = m * n := by simp

/-- The all-false `m × n` binary matrix. -/
def zeroMatrix (m n : ℕ) : Matrix (Fin m) (Fin n) Bool :=
  Matrix.of fun _ _ ↦ false

@[simp]
lemma zeroMatrix_apply {m n : ℕ} (i : Fin m) (j : Fin n) :
    zeroMatrix m n i j = false := by
  unfold zeroMatrix
  rfl

@[simp]
lemma onesCount_zeroMatrix (m n : ℕ) : onesCount (zeroMatrix m n) = 0 := by
  simp [onesCount_def, rowSum_eq_sum]

lemma isAdmissible_zeroMatrix {a b m n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsAdmissible a b (zeroMatrix m n) := by
  rw [isAdmissible_iff]
  intro R C hR hC
  have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  rcases hRne with ⟨i, hi⟩
  rcases hCne with ⟨j, hj⟩
  exact ⟨i, hi, j, hj, zeroMatrix_apply i j⟩

@[simp]
lemma rowSum_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (j : Fin n) :
    rowSum Aᵀ j = colSum A j := by
  rw [rowSum_def, colSum_def]
  rfl

@[simp]
lemma colSum_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) :
    colSum Aᵀ i = rowSum A i := by
  rw [colSum_def, rowSum_def]
  rfl

@[simp]
lemma onesCount_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    onesCount Aᵀ = onesCount A := by
  rw [onesCount_eq_sum_rowSum, onesCount_eq_sum_colSum]
  simp

lemma hasAllOneMinor_transpose_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (a b : ℕ) :
    HasAllOneMinor Aᵀ b a ↔ HasAllOneMinor A a b := by
  simp only [hasAllOneMinor_iff, Matrix.transpose_apply]
  exact ⟨fun ⟨C, R, hC, hR, h⟩ ↦ ⟨R, C, hR, hC, fun i hi j hj ↦ h j hj i hi⟩,
    fun ⟨R, C, hR, hC, h⟩ ↦ ⟨C, R, hC, hR, fun j hj i hi ↦ h i hi j hj⟩⟩

lemma isAdmissible_transpose_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (a b : ℕ) :
    IsAdmissible b a Aᵀ ↔ IsAdmissible a b A := by
  simp only [isAdmissible_def, hasAllOneMinor_transpose_iff]

lemma isAdmissible_submatrix {m m' n n' a b : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    {f : Fin m' → Fin m} {g : Fin n' → Fin n}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hA : IsAdmissible a b A) :
    IsAdmissible a b (A.submatrix f g) := by
  intro ⟨R, C, hR, hC, hall⟩
  apply hA
  refine ⟨R.image f, C.image g, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf, hR]
  · rw [Finset.card_image_of_injective _ hg, hC]
  · intro i hi j hj
    rcases Finset.mem_image.mp hi with ⟨i', hi', rfl⟩
    rcases Finset.mem_image.mp hj with ⟨j', hj', rfl⟩
    exact hall i' hi' j' hj'

lemma isAdmissible_permute_iff {m n a b : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    IsAdmissible a b (A.submatrix σ τ) ↔ IsAdmissible a b A := by
  constructor
  · intro h
    have h' := isAdmissible_submatrix (A.submatrix σ τ) σ.symm.injective τ.symm.injective h
    convert h' using 1
    ext i j
    simp
  · exact isAdmissible_submatrix A σ.injective τ.injective

lemma onesCount_submatrix_perm {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    onesCount (A.submatrix σ τ) = onesCount A := by
  simp only [onesCount_def, rowSum_eq_sum, Matrix.submatrix_apply]
  trans ∑ i : Fin m, ∑ j : Fin n, if A (σ i) j then 1 else 0
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Equiv.sum_comp τ (fun j ↦ if A (σ i) j then 1 else 0)
  · exact Equiv.sum_comp σ (fun i ↦ ∑ j : Fin n, if A i j then 1 else 0)

/-! ### 2. The Oriented Zarankiewicz Function `zarankiewiczMatrix` -/

/-- The oriented binary-matrix Zarankiewicz function $z_{a,b}(m, n)$ (Definition 1,
`main.tex:60-62`): the maximum number of ones in an `(a, b)`-admissible `m × n` binary matrix. -/
def zarankiewiczMatrix (a b m n : ℕ) : ℕ :=
  (Finset.univ.filter fun A : Matrix (Fin m) (Fin n) Bool ↦ IsAdmissible a b A).sup onesCount

lemma zarankiewiczMatrix_def (a b m n : ℕ) :
    zarankiewiczMatrix a b m n =
      (Finset.univ.filter
        fun A : Matrix (Fin m) (Fin n) Bool ↦ IsAdmissible a b A).sup onesCount := by
  unfold zarankiewiczMatrix
  rfl

/-- An `(a, b)`-admissible matrix is maximal if its number of ones equals $z_{a,b}(m, n)$. -/
def IsMaximal {m n : ℕ} (a b : ℕ) (A : Matrix (Fin m) (Fin n) Bool) : Prop :=
  IsAdmissible a b A ∧ onesCount A = zarankiewiczMatrix a b m n

lemma isMaximal_def {m n : ℕ} (a b : ℕ) (A : Matrix (Fin m) (Fin n) Bool) :
    IsMaximal a b A = (IsAdmissible a b A ∧ onesCount A = zarankiewiczMatrix a b m n) := by
  unfold IsMaximal
  rfl

@[simp]
lemma isMaximal_iff {m n : ℕ} (a b : ℕ) (A : Matrix (Fin m) (Fin n) Bool) :
    IsMaximal a b A ↔ IsAdmissible a b A ∧ onesCount A = zarankiewiczMatrix a b m n := by
  rw [isMaximal_def]

lemma onesCount_le_zarankiewiczMatrix {m n a b : ℕ} {A : Matrix (Fin m) (Fin n) Bool}
    (hA : IsAdmissible a b A) :
    onesCount A ≤ zarankiewiczMatrix a b m n := by
  rw [zarankiewiczMatrix_def]
  exact Finset.le_sup (f := onesCount) (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA⟩)

lemma zarankiewiczMatrix_le_iff {a b m n k : ℕ} :
    zarankiewiczMatrix a b m n ≤ k ↔
      ∀ A : Matrix (Fin m) (Fin n) Bool, IsAdmissible a b A → onesCount A ≤ k := by
  rw [zarankiewiczMatrix_def, Finset.sup_le_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma exists_maximal_matrix {a b m n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ A : Matrix (Fin m) (Fin n) Bool, IsMaximal a b A := by
  let S := Finset.univ.filter fun A : Matrix (Fin m) (Fin n) Bool ↦ IsAdmissible a b A
  have hne : S.Nonempty := ⟨zeroMatrix m n, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, isAdmissible_zeroMatrix ha hb⟩⟩
  rcases Finset.exists_mem_eq_sup S hne onesCount with ⟨A, hAmem, hAsup⟩
  exact ⟨A, (Finset.mem_filter.mp hAmem).2, hAsup.symm⟩

lemma zarankiewiczMatrix_le_mul (a b m n : ℕ) :
    zarankiewiczMatrix a b m n ≤ m * n :=
  zarankiewiczMatrix_le_iff.mpr fun A _ ↦ onesCount_le A

lemma zarankiewiczMatrix_symm (a b m n : ℕ) :
    zarankiewiczMatrix a b m n = zarankiewiczMatrix b a n m := by
  apply le_antisymm
  · rw [zarankiewiczMatrix_le_iff]
    intro A hA
    rw [← onesCount_transpose]
    exact onesCount_le_zarankiewiczMatrix ((isAdmissible_transpose_iff A a b).mpr hA)
  · rw [zarankiewiczMatrix_le_iff]
    intro A hA
    rw [← onesCount_transpose]
    exact onesCount_le_zarankiewiczMatrix ((isAdmissible_transpose_iff A b a).mpr hA)

/-! ### 3. Canonical Bridge to Mathlib's `SimpleGraph.zarankiewicz` -/

/-- The canonical bipartite `SimpleGraph (Fin m ⊕ Fin n)` associated with a binary matrix `A`. -/
def biadjGraph {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) : SimpleGraph (Fin m ⊕ Fin n) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr j => A i j = true
    | Sum.inr j, Sum.inl i => A i j = true
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp at h⟩

@[simp]
lemma biadjGraph_adj_inl_inr {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) (j : Fin n) :
    (biadjGraph A).Adj (Sum.inl i) (Sum.inr j) ↔ A i j = true := by
  unfold biadjGraph
  rfl

@[simp]
lemma biadjGraph_adj_inr_inl {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (j : Fin n) (i : Fin m) :
    (biadjGraph A).Adj (Sum.inr j) (Sum.inl i) ↔ A i j = true := by
  unfold biadjGraph
  rfl

@[simp]
lemma biadjGraph_adj_inl_inl {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i₁ i₂ : Fin m) :
    ¬ (biadjGraph A).Adj (Sum.inl i₁) (Sum.inl i₂) := by
  unfold biadjGraph
  exact not_false

@[simp]
lemma biadjGraph_adj_inr_inr {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (j₁ j₂ : Fin n) :
    ¬ (biadjGraph A).Adj (Sum.inr j₁) (Sum.inr j₂) := by
  unfold biadjGraph
  exact not_false

/-- Scoped decidability instance for adjacency in `biadjGraph A`. -/
scoped instance instDecidableRelBiadjGraph {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    DecidableRel (biadjGraph A).Adj := fun u v ↦
  match u, v with
  | Sum.inl i, Sum.inr j => decidable_of_iff' _ (biadjGraph_adj_inl_inr A i j)
  | Sum.inr j, Sum.inl i => decidable_of_iff' _ (biadjGraph_adj_inr_inl A j i)
  | Sum.inl i₁, Sum.inl i₂ => isFalse (biadjGraph_adj_inl_inl A i₁ i₂)
  | Sum.inr j₁, Sum.inr j₂ => isFalse (biadjGraph_adj_inr_inr A j₁ j₂)

lemma biadjGraph_le_completeBipartiteGraph {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    biadjGraph A ≤ completeBipartiteGraph (Fin m) (Fin n) := by
  intro u v huv
  cases u <;> cases v <;> simp [completeBipartiteGraph_adj] at huv ⊢

lemma card_edgeFinset_biadjGraph {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    #(biadjGraph A).edgeFinset = onesCount A := by
  rw [← SimpleGraph.sum_degree_inl_eq_card_edgeFinset (biadjGraph_le_completeBipartiteGraph A),
    onesCount_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, rowSum_def]
  have hnb : (biadjGraph A).neighborFinset (Sum.inl i) =
      (Finset.univ.filter fun j : Fin n ↦ A i j = true).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext u
    cases u with
    | inl i' => simp [SimpleGraph.mem_neighborFinset]
    | inr j => simp [SimpleGraph.mem_neighborFinset]
  rw [hnb, Finset.card_map]

/-- Extract the binary biadjacency matrix of any subgraph of `completeBipartiteGraph`. -/
def matrixOfBipartiteGraph {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin m) (Fin n) Bool :=
  Matrix.of fun i j ↦ decide (G.Adj (Sum.inl i) (Sum.inr j))

@[simp]
lemma matrixOfBipartiteGraph_apply {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n))
    [DecidableRel G.Adj] (i : Fin m) (j : Fin n) :
    matrixOfBipartiteGraph G i j = true ↔ G.Adj (Sum.inl i) (Sum.inr j) := by
  unfold matrixOfBipartiteGraph
  simp

lemma biadjGraph_matrixOfBipartiteGraph {m n : ℕ} {G : SimpleGraph (Fin m ⊕ Fin n)}
    [DecidableRel G.Adj] (hG : G ≤ completeBipartiteGraph (Fin m) (Fin n)) :
    biadjGraph (matrixOfBipartiteGraph G) = G := by
  ext u v
  cases u with
  | inl i =>
    cases v with
    | inl i' =>
      simp only [biadjGraph_adj_inl_inl, false_iff]
      intro hadj
      have := hG hadj
      simp [completeBipartiteGraph_adj] at this
    | inr j => simp
  | inr j =>
    cases v with
    | inl i => simp [SimpleGraph.adj_comm]
    | inr j' =>
      simp only [biadjGraph_adj_inr_inr, false_iff]
      intro hadj
      have := hG hadj
      simp [completeBipartiteGraph_adj] at this

lemma isAdmissible_of_free_completeBipartiteGraph {m n a b : ℕ}
    (A : Matrix (Fin m) (Fin n) Bool)
    (hfree : (completeBipartiteGraph (Fin a) (Fin b)).Free (biadjGraph A)) :
    IsAdmissible a b A := by
  intro ⟨R, C, hR, hC, hall⟩
  let eR : Fin a ≃ R := (Fintype.equivFinOfCardEq (by simpa using hR)).symm
  let eC : Fin b ≃ C := (Fintype.equivFinOfCardEq (by simpa using hC)).symm
  let f : Fin a ⊕ Fin b ↪ Fin m ⊕ Fin n :=
    ⟨Sum.map (fun x ↦ (eR x).1) (fun y ↦ (eC y).1), by
      intro u v huv
      cases u <;> cases v <;> simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at huv
      · exact congrArg Sum.inl (eR.injective (Subtype.ext huv))
      · exact congrArg Sum.inr (eC.injective (Subtype.ext huv))⟩
  have hcopy : SimpleGraph.Copy (completeBipartiteGraph (Fin a) (Fin b)) (biadjGraph A) :=
    ⟨⟨f, by
      intro u v huv
      cases u with
      | inl x =>
        cases v with
        | inl x' => simp [completeBipartiteGraph_adj] at huv
        | inr y =>
          exact (biadjGraph_adj_inl_inr A _ _).mpr
            (hall (eR x).1 (eR x).2 (eC y).1 (eC y).2)
      | inr y =>
        cases v with
        | inl x =>
          exact (biadjGraph_adj_inr_inl A _ _).mpr
            (hall (eR x).1 (eR x).2 (eC y).1 (eC y).2)
        | inr y' => simp [completeBipartiteGraph_adj] at huv⟩, f.injective⟩
  exact hfree ⟨hcopy⟩

lemma free_completeBipartiteGraph_diag_of_isAdmissible {m n a : ℕ} (ha : 1 ≤ a)
    {A : Matrix (Fin m) (Fin n) Bool} (hA : IsAdmissible a a A) :
    (completeBipartiteGraph (Fin a) (Fin a)).Free (biadjGraph A) := by
  intro ⟨φ⟩
  let i0 : Fin a := ⟨0, ha⟩
  cases h0 : φ (Sum.inl i0) with
  | inl r0 =>
    have hright : ∀ y : Fin a, ∃ c : Fin n, φ (Sum.inr y) = Sum.inr c := by
      intro y
      have hadj : (biadjGraph A).Adj (φ (Sum.inl i0)) (φ (Sum.inr y)) :=
        φ.toHom.map_rel (by simp [completeBipartiteGraph_adj])
      rw [h0] at hadj
      cases hy : φ (Sum.inr y) with
      | inl r' => rw [hy] at hadj; exact False.elim (biadjGraph_adj_inl_inl A _ _ hadj)
      | inr c => exact ⟨c, rfl⟩
    have hleft : ∀ x : Fin a, ∃ r : Fin m, φ (Sum.inl x) = Sum.inl r := by
      intro x
      rcases hright i0 with ⟨c0, hc0⟩
      have hadj : (biadjGraph A).Adj (φ (Sum.inl x)) (φ (Sum.inr i0)) :=
        φ.toHom.map_rel (by simp [completeBipartiteGraph_adj])
      rw [hc0] at hadj
      cases hx : φ (Sum.inl x) with
      | inl r => exact ⟨r, rfl⟩
      | inr c' => rw [hx] at hadj; exact False.elim (biadjGraph_adj_inr_inr A _ _ hadj)
    choose fL hfL using hleft
    choose fR hfR using hright
    have hfL_inj : Function.Injective fL := by
      intro x₁ x₂ h
      have : φ (Sum.inl x₁) = φ (Sum.inl x₂) := by rw [hfL, hfL, h]
      exact Sum.inl.inj (φ.injective this)
    have hfR_inj : Function.Injective fR := by
      intro y₁ y₂ h
      have : φ (Sum.inr y₁) = φ (Sum.inr y₂) := by rw [hfR, hfR, h]
      exact Sum.inr.inj (φ.injective this)
    apply hA
    refine ⟨Finset.univ.image fL, Finset.univ.image fR, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hfL_inj, Finset.card_fin]
    · rw [Finset.card_image_of_injective _ hfR_inj, Finset.card_fin]
    · intro r hr c hc
      rcases Finset.mem_image.mp hr with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hc with ⟨y, _, rfl⟩
      have hadj : (biadjGraph A).Adj (φ (Sum.inl x)) (φ (Sum.inr y)) :=
        φ.toHom.map_rel (by simp [completeBipartiteGraph_adj])
      rw [hfL, hfR] at hadj
      exact (biadjGraph_adj_inl_inr A _ _).mp hadj
  | inr c0 =>
    have hright : ∀ y : Fin a, ∃ r : Fin m, φ (Sum.inr y) = Sum.inl r := by
      intro y
      have hadj : (biadjGraph A).Adj (φ (Sum.inl i0)) (φ (Sum.inr y)) :=
        φ.toHom.map_rel (by simp [completeBipartiteGraph_adj])
      rw [h0] at hadj
      cases hy : φ (Sum.inr y) with
      | inl r => exact ⟨r, rfl⟩
      | inr c' => rw [hy] at hadj; exact False.elim (biadjGraph_adj_inr_inr A _ _ hadj)
    have hleft : ∀ x : Fin a, ∃ c : Fin n, φ (Sum.inl x) = Sum.inr c := by
      intro x
      rcases hright i0 with ⟨r0, hr0⟩
      have hadj : (biadjGraph A).Adj (φ (Sum.inl x)) (φ (Sum.inr i0)) :=
        φ.toHom.map_rel (by simp [completeBipartiteGraph_adj])
      rw [hr0] at hadj
      cases hx : φ (Sum.inl x) with
      | inl r' => rw [hx] at hadj; exact False.elim (biadjGraph_adj_inl_inl A _ _ hadj)
      | inr c => exact ⟨c, rfl⟩
    choose fR hfR using hright
    choose fL hfL using hleft
    have hfR_inj : Function.Injective fR := by
      intro y₁ y₂ h
      have : φ (Sum.inr y₁) = φ (Sum.inr y₂) := by rw [hfR, hfR, h]
      exact Sum.inr.inj (φ.injective this)
    have hfL_inj : Function.Injective fL := by
      intro x₁ x₂ h
      have : φ (Sum.inl x₁) = φ (Sum.inl x₂) := by rw [hfL, hfL, h]
      exact Sum.inl.inj (φ.injective this)
    apply hA
    refine ⟨Finset.univ.image fR, Finset.univ.image fL, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hfR_inj, Finset.card_fin]
    · rw [Finset.card_image_of_injective _ hfL_inj, Finset.card_fin]
    · intro r hr c hc
      rcases Finset.mem_image.mp hr with ⟨y, _, rfl⟩
      rcases Finset.mem_image.mp hc with ⟨x, _, rfl⟩
      have hadj : (biadjGraph A).Adj (φ (Sum.inl x)) (φ (Sum.inr y)) :=
        φ.toHom.map_rel (by simp [completeBipartiteGraph_adj])
      rw [hfL, hfR] at hadj
      exact (biadjGraph_adj_inr_inl A _ _).mp hadj

/-- Mathlib's unoriented bipartite Zarankiewicz function is always at most the oriented matrix
Zarankiewicz function. -/
theorem simpleGraph_zarankiewicz_le_zarankiewiczMatrix (a b m n : ℕ) :
    SimpleGraph.zarankiewicz m n a b ≤ zarankiewiczMatrix a b m n := by
  rw [SimpleGraph.zarankiewicz_le_iff (Fintype.card_fin m) (Fintype.card_fin n)
    (Fintype.card_fin a) (Fintype.card_fin b)]
  intro G _ hG hfree
  let A := matrixOfBipartiteGraph G
  have hGA : biadjGraph A = G := biadjGraph_matrixOfBipartiteGraph hG
  have hfreeA : (completeBipartiteGraph (Fin a) (Fin b)).Free (biadjGraph A) := by
    rwa [hGA]
  have hAdm : IsAdmissible a b A := isAdmissible_of_free_completeBipartiteGraph A hfreeA
  have hcard : #G.edgeFinset = onesCount A := by
    rw [← card_edgeFinset_biadjGraph A]
    congr 1
    ext e
    simp [SimpleGraph.mem_edgeFinset, hGA]
  rw [hcard]
  exact onesCount_le_zarankiewiczMatrix hAdm

/-- For square forbidden minors (`a = b ≥ 1`), the oriented matrix Zarankiewicz function coincides
identically with Mathlib's `SimpleGraph.zarankiewicz m n a a`. -/
theorem zarankiewiczMatrix_diag_eq_simpleGraph_zarankiewicz {a : ℕ} (ha : 1 ≤ a) (m n : ℕ) :
    zarankiewiczMatrix a a m n = SimpleGraph.zarankiewicz m n a a := by
  apply le_antisymm
  · rw [zarankiewiczMatrix_le_iff]
    intro A hA
    rw [← card_edgeFinset_biadjGraph A]
    exact (SimpleGraph.zarankiewicz_le_iff (Fintype.card_fin m) (Fintype.card_fin n)
      (Fintype.card_fin a) (Fintype.card_fin a) _).mp le_rfl
      (biadjGraph_le_completeBipartiteGraph A)
      (free_completeBipartiteGraph_diag_of_isAdmissible ha hA)
  · exact simpleGraph_zarankiewicz_le_zarankiewiczMatrix a a m n

/-! ### 4. Subset Packing Number `T_{a,b}(m)` -/

/-- The multiplicity with which a multiset `C` of subsets of `Fin m` covers a subset `S`. -/
def coverCount {m : ℕ} (C : Multiset (Finset (Fin m))) (S : Finset (Fin m)) : ℕ :=
  (C.filter fun E ↦ S ⊆ E).card

lemma coverCount_def {m : ℕ} (C : Multiset (Finset (Fin m))) (S : Finset (Fin m)) :
    coverCount C S = (C.filter fun E ↦ S ⊆ E).card := by
  unfold coverCount
  rfl

/-- A multiset `C` of `(a + 1)`-subsets of `Fin m` is an `(a, b)`-packing if every `a`-subset of
`Fin m` is contained in at most `b - 1` sets of `C` (counted with multiplicity). -/
def IsPacking (a b m : ℕ) (C : Multiset (Finset (Fin m))) : Prop :=
  (∀ E ∈ C, E.card = a + 1) ∧
    ∀ S : Finset (Fin m), S.card = a → coverCount C S ≤ b - 1

lemma isPacking_def (a b m : ℕ) (C : Multiset (Finset (Fin m))) :
    IsPacking a b m C =
      ((∀ E ∈ C, E.card = a + 1) ∧
        ∀ S : Finset (Fin m), S.card = a → coverCount C S ≤ b - 1) := by
  unfold IsPacking
  rfl

@[simp]
lemma isPacking_iff (a b m : ℕ) (C : Multiset (Finset (Fin m))) :
    IsPacking a b m C ↔
      (∀ E ∈ C, E.card = a + 1) ∧
        ∀ S : Finset (Fin m), S.card = a → coverCount C S ≤ b - 1 := by
  rw [isPacking_def]

lemma isPacking_zero (a b m : ℕ) : IsPacking a b m (0 : Multiset (Finset (Fin m))) := by
  simp [isPacking_iff, coverCount_def]

lemma coverCount_le_of_isPacking {a b m : ℕ} {C : Multiset (Finset (Fin m))}
    (hC : IsPacking a b m C) {S : Finset (Fin m)} (hS : S.card = a) :
    coverCount C S ≤ b - 1 :=
  hC.2 S hS

/-- Double counting on an `(a, b)`-packing: `(a + 1) * C.card ≤ (b - 1) * m.choose a`. -/
lemma mul_card_le_of_isPacking {a b m : ℕ} {C : Multiset (Finset (Fin m))}
    (hC : IsPacking a b m C) :
    (a + 1) * C.card ≤ (b - 1) * m.choose a := by
  have h1 : (a + 1) * C.card =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard a, coverCount C S := by
    have hlhs : (a + 1) * C.card = (C.map fun E ↦ (E.powersetCard a).card).sum := by
      have hmap : C.map (fun E ↦ (E.powersetCard a).card) = C.map (fun _ ↦ a + 1) := by
        refine Multiset.map_congr rfl fun E hE ↦ ?_
        rw [Finset.card_powersetCard, hC.1 E hE, Nat.choose_succ_self_right]
      rw [hmap, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_comm]
    rw [hlhs]
    have hswap : ∀ M : Multiset (Finset (Fin m)),
        (M.map fun E ↦ (E.powersetCard a).card).sum =
          ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard a, coverCount M S := by
      intro M
      induction M using Multiset.induction_on with
      | empty => simp [coverCount_def]
      | cons E M ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, ih]
        have hstep : ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard a,
            coverCount (E ::ₘ M) S =
            (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard a, if S ⊆ E then 1 else 0) +
            ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard a, coverCount M S := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [coverCount_def, coverCount_def, Multiset.filter_cons]
          split_ifs <;> simp [Nat.add_comm]
        rw [hstep]
        congr 1
        rw [← Finset.card_filter]
        congr 1
        ext S
        simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]
        tauto
    exact hswap C
  rw [h1]
  calc
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard a, coverCount C S
        ≤ ∑ _S ∈ (Finset.univ : Finset (Fin m)).powersetCard a, (b - 1) :=
      Finset.sum_le_sum fun S hS ↦ hC.2 S (Finset.mem_powersetCard.mp hS).2
    _ = (b - 1) * m.choose a := by
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul, mul_comm]

/-- The packing number $T_{a,b}(m)$ (Section 2, `main.tex:95`): the maximum cardinality of an
`(a, b)`-packing of `(a + 1)`-subsets of a set of size `m`. -/
noncomputable def packingNumber (a b m : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ C : Multiset (Finset (Fin m)), IsPacking a b m C ∧ C.card = k }

lemma packingNumber_bddAbove (a b m : ℕ) :
    BddAbove { k : ℕ | ∃ C : Multiset (Finset (Fin m)), IsPacking a b m C ∧ C.card = k } := by
  refine ⟨(b - 1) * m.choose a, ?_⟩
  rintro k ⟨C, hC, rfl⟩
  have h := mul_card_le_of_isPacking hC
  exact le_trans (Nat.le_mul_of_pos_left C.card (Nat.succ_pos a)) h

lemma packingNumber_nonempty (a b m : ℕ) :
    { k : ℕ | ∃ C : Multiset (Finset (Fin m)), IsPacking a b m C ∧ C.card = k }.Nonempty :=
  ⟨0, 0, isPacking_zero a b m, rfl⟩

lemma card_le_packingNumber_of_isPacking {a b m : ℕ} {C : Multiset (Finset (Fin m))}
    (hC : IsPacking a b m C) :
    C.card ≤ packingNumber a b m :=
  le_csSup (packingNumber_bddAbove a b m) ⟨C, hC, rfl⟩

lemma packingNumber_le_iff {a b m k : ℕ} :
    packingNumber a b m ≤ k ↔
      ∀ C : Multiset (Finset (Fin m)), IsPacking a b m C → C.card ≤ k := by
  constructor
  · intro h C hC
    exact (card_le_packingNumber_of_isPacking hC).trans h
  · intro h
    refine csSup_le (packingNumber_nonempty a b m) ?_
    rintro _ ⟨C, hC, rfl⟩
    exact h C hC

lemma exists_optimal_packing (a b m : ℕ) :
    ∃ C : Multiset (Finset (Fin m)), IsPacking a b m C ∧ C.card = packingNumber a b m :=
  Nat.sSup_mem (packingNumber_nonempty a b m) (packingNumber_bddAbove a b m)

lemma mul_packingNumber_le (a b m : ℕ) :
    (a + 1) * packingNumber a b m ≤ (b - 1) * m.choose a := by
  rcases exists_optimal_packing a b m with ⟨C, hC, hcard⟩
  rw [← hcard]
  exact mul_card_le_of_isPacking hC

end Papers.arxiv_2203_02283
