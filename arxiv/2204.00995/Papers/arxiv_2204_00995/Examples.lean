module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lanhao Zhao, Zhijian Ji, Yungang Liu, Chong
   Lin, "Controllability and observability of linear multi-agent systems over matrix-weighted
   signed networks", arXiv:2204.00995, https://arxiv.org/abs/2204.00995. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_00995.SignedNetwork
public import Papers.arxiv_2204_00995.FixedTopology
public import Papers.arxiv_2204_00995.SwitchingAndUnion
public import Papers.arxiv_2204_00995.HeterogeneousAndObservability

import Mathlib.Tactic.FinCases

/-!
# Worked Examples from Sections 2 and 7 of `arXiv:2204.00995v1`

This module formalizes the worked examples of Section 2 (Example 1) and Section 7 (Examples 1–6)
of Zhao, Ji, Liu, and Lin (`arXiv:2204.00995v1`):

1. **Section 2 Example 1 (`sec2Ex1Partition`)**: the 5-vertex partition
   $\pi = \{\{0, 1\}, \{2, 3, 4\}\}$ (`{{1, 2}, {3, 4, 5}}` in 1-based indexing), the exact
   $5 \times 2$ block structure of `charScalarMatrix` and `charMatrix`, and
   `finrank_range_charMatrix sec2Ex1Partition d = 2 * d`.
2. **Section 7 Examples 1–6 (literal system matrices and rank computations)**:
   - Example 1: 4-node fixed topology with $A = K = I_2$, $B = C = 2 I_2$, leader `0`, and
     `controllabilityRank = 6 < 8` (uncontrollable).
   - Example 2: 4-node switching topology $(G_a, G_b)$ with leader `0`, mode-$a$ rank `4`, and
     switched controllable subspace dimension `6 < 8` (uncontrollable).
   - Example 3: 4-node heterogeneous network with $A_0 = I_2$, $A_1 = A_2 = W_2$, $A_3 = W_1$,
     and `controllabilityRank = 6 < 8` (uncontrollable).
   - Example 4: 3-node switching topology $(G_{3a}, G_{3b})$ with leader `0`, where the switched
     system has controllable subspace dimension `6` (controllable) while the union graph system has
     `controllabilityRank = 4 < 6` (uncontrollable), illustrating Remark 6.
   - Example 5: 3-node switching topology $(G_{4a}, G_{4b})$ with leader `0` and common nontrivial
     cell $\{1, 2\}$, where both the switched controllable subspace dimension and the union graph
     `controllabilityRank` equal `4 < 6` (uncontrollable).
   - Example 6: 4-node network with node `0` as output point, where the dual system has
     `controllabilityRank = 6 < 8`, so System (5) is unobservable.

## Main declarations

- `Papers.arxiv_2204_00995.sec2Ex1Partition`,
  `Papers.arxiv_2204_00995.finrank_range_charMatrix_sec2Ex1Partition`.
- `Papers.arxiv_2204_00995.ex1Partition`,
  `Papers.arxiv_2204_00995.ex45Partition`,
  `Papers.arxiv_2204_00995.ex3HeteroA`.
- `Papers.arxiv_2204_00995.ex1LiteralSystemMatrix`,
  `Papers.arxiv_2204_00995.ex1Literal_controllabilityRank`,
  `Papers.arxiv_2204_00995.ex2LiteralSystemModes`,
  `Papers.arxiv_2204_00995.ex2LiteralSwitched_finrank`,
  `Papers.arxiv_2204_00995.ex3LiteralHeteroSystemMatrix`,
  `Papers.arxiv_2204_00995.ex3Literal_controllabilityRank`,
  `Papers.arxiv_2204_00995.ex4LiteralSystemModes`,
  `Papers.arxiv_2204_00995.ex4LiteralUnionSystemMatrix`,
  `Papers.arxiv_2204_00995.ex4LiteralSwitched_finrank`,
  `Papers.arxiv_2204_00995.ex4LiteralUnion_controllabilityRank`,
  `Papers.arxiv_2204_00995.ex5LiteralSystemModes`,
  `Papers.arxiv_2204_00995.ex5LiteralUnionSystemMatrix`,
  `Papers.arxiv_2204_00995.ex5LiteralSwitched_finrank`,
  `Papers.arxiv_2204_00995.ex5LiteralUnion_controllabilityRank`,
  `Papers.arxiv_2204_00995.ex6LiteralDual_controllabilityRank`,
  `Papers.arxiv_2204_00995.ex6Literal_not_isObservable`.

## Source correspondence

- Section 2, Example 1 (`NO3.tex`, lines 121–132): `sec2Ex1Partition`,
  `charScalarMatrix_sec2Ex1Partition_cell0`, `charScalarMatrix_sec2Ex1Partition_cell1`,
  `finrank_range_charMatrix_sec2Ex1Partition`.
- Section 7, Example 1 (`NO3.tex`, lines 899–939): `ex1LiteralLaplacian`, `ex1LiteralSystemMatrix`,
  `ex1Literal_controllabilityRank`, `ex1Literal_not_isControllable`.
- Section 7, Example 2 (`NO3.tex`, lines 940–966): `ex2LiteralLaplacianA`, `ex2LiteralLaplacianB`,
  `ex2LiteralSystemModes`, `ex2LiteralModeA_controllabilityRank`,
  `ex2LiteralModeB_controllabilityRank`, `ex2LiteralSwitched_finrank`,
  `ex2Literal_not_isSwitchedControllable`.
- Section 7, Example 3 (`NO3.tex`, lines 967–982): `ex3HeteroA`, `ex3LiteralHeteroSystemMatrix`,
  `ex3Literal_controllabilityRank`, `ex3Literal_not_isControllable`.
- Section 7, Example 4 (`NO3.tex`, lines 983–1007): `ex4LiteralLaplacianA`, `ex4LiteralLaplacianB`,
  `ex4LiteralSystemModes`, `ex4LiteralUnionSystemMatrix`, `ex4LiteralSwitched_finrank`,
  `ex4Literal_isSwitchedControllable`, `ex4LiteralUnion_controllabilityRank`,
  `ex4LiteralUnion_not_isControllable`.
- Section 7, Example 5 (`NO3.tex`, lines 1008–1032): `ex5LiteralLaplacianA`, `ex5LiteralLaplacianB`,
  `ex5LiteralSystemModes`, `ex5LiteralUnionSystemMatrix`, `ex5LiteralSwitched_finrank`,
  `ex5Literal_not_isSwitchedControllable`, `ex5LiteralUnion_controllabilityRank`,
  `ex5LiteralUnion_not_isControllable`.
- Section 7, Example 6 (`NO3.tex`, lines 1033–1035): `ex6LiteralDual_controllabilityRank`,
  `ex6Literal_not_isObservable`.

## Formalization Notes

- In Section 7 Examples 1–6 (`NO3.tex`, lines 912–1035), the literal edge weight matrix
  $W_1 = \begin{pmatrix} 1 & 2 \\ 2 & 1 \end{pmatrix}$ has eigenvalues $3$ and $-1$ and is thus
  indefinite rather than positive or negative semidefinite as required in Section 2 (`NO3.tex`,
  line 105); accordingly, this module formalizes the exact literal matrices of Section 7
  Examples 1–6, while `Witnesses` formalizes positive/negative semidefinite
  `MatrixWeightedSignedGraph` instantiations applying Theorems 1–6 and Corollary 3.
- In Section 7 Example 2 (`NO3.tex`, lines 948–965), $\pi_a = \{\{0\}, \{1, 2, 3\}\}$ is equitable
  for mode $a$ alone (giving mode-$a$ fixed-topology controllability rank `4`), whereas the
  finest common leader-singleton equitable partition of $(G_a, G_b)$ is $\{\{0\}, \{1, 3\}, \{2\}\}$
  of cardinality `3`, so the true switched controllable subspace dimension is `6 < 8` (still
  uncontrollable) rather than `4`.
- In Section 7 Example 3 (`NO3.tex`, lines 973–979), $A_2 = A_2 = \dots, A_3 = \dots$ is a
  typographical index shift for $A_2 = A_3 = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ and
  $A_4 = \begin{pmatrix} 1 & 2 \\ 2 & 1 \end{pmatrix}$ in 1-based vertex numbering.
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2204_00995

section Section2Example1

/-- The 5-vertex partition $\pi = \{\{0, 1\}, \{2, 3, 4\}\}$ from Section 2 Example 1
(`NO3.tex`, line 122). -/
def sec2Ex1Partition : Finpartition (Finset.univ : Finset (Fin 5)) where
  parts := {{0, 1}, {2, 3, 4}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- Definitional unfolding of `sec2Ex1Partition`. -/
theorem sec2Ex1Partition_def :
    sec2Ex1Partition.parts = ({({0, 1} : Finset (Fin 5)), {2, 3, 4}} : Finset (Finset (Fin 5))) :=
  rfl

/-- `sec2Ex1Partition` has two cells. -/
theorem sec2Ex1Partition_parts_card : sec2Ex1Partition.parts.card = 2 := by decide

/-- First cell $\{0, 1\}$ of `sec2Ex1Partition`. -/
def sec2Ex1Cell0 : ↥sec2Ex1Partition.parts := ⟨{0, 1}, by decide⟩

/-- Second cell $\{2, 3, 4\}$ of `sec2Ex1Partition`. -/
def sec2Ex1Cell1 : ↥sec2Ex1Partition.parts := ⟨{2, 3, 4}, by decide⟩

/-- First column of `charScalarMatrix sec2Ex1Partition` is `1` on `{0, 1}` and `0` on
`{2, 3, 4}`. -/
theorem charScalarMatrix_sec2Ex1Partition_cell0 (i : Fin 5) :
    charScalarMatrix sec2Ex1Partition i sec2Ex1Cell0 = if i = 0 ∨ i = 1 then 1 else 0 := by
  fin_cases i <;> simp [charScalarMatrix_apply, sec2Ex1Cell0]

/-- Second column of `charScalarMatrix sec2Ex1Partition` is `0` on `{0, 1}` and `1` on
`{2, 3, 4}`. -/
theorem charScalarMatrix_sec2Ex1Partition_cell1 (i : Fin 5) :
    charScalarMatrix sec2Ex1Partition i sec2Ex1Cell1 = if i = 2 ∨ i = 3 ∨ i = 4 then 1 else 0 := by
  fin_cases i <;> simp [charScalarMatrix_apply, sec2Ex1Cell1]

/-- First block column of `charMatrix sec2Ex1Partition d` equals $I_d$ on rows `{0, 1}` and $0$ on
rows `{2, 3, 4}`. -/
theorem charMatrix_sec2Ex1Partition_cell0 (d : ℕ) (i : Fin 5) (α β : Fin d) :
    charMatrix sec2Ex1Partition d (i, α) (sec2Ex1Cell0, β) =
      (if i = 0 ∨ i = 1 then (1 : Matrix (Fin d) (Fin d) ℝ) else 0) α β := by
  rw [charMatrix_apply]
  fin_cases i <;> simp [sec2Ex1Cell0]

/-- Second block column of `charMatrix sec2Ex1Partition d` equals $0$ on rows `{0, 1}` and $I_d$ on
rows `{2, 3, 4}`. -/
theorem charMatrix_sec2Ex1Partition_cell1 (d : ℕ) (i : Fin 5) (α β : Fin d) :
    charMatrix sec2Ex1Partition d (i, α) (sec2Ex1Cell1, β) =
      (if i = 2 ∨ i = 3 ∨ i = 4 then (1 : Matrix (Fin d) (Fin d) ℝ) else 0) α β := by
  rw [charMatrix_apply]
  fin_cases i <;> simp [sec2Ex1Cell1]

/-- The range of `charMatrix sec2Ex1Partition d` has dimension `2 * d`. -/
theorem finrank_range_charMatrix_sec2Ex1Partition (d : ℕ) :
    Module.finrank ℝ (LinearMap.range (charMatrix sec2Ex1Partition d).mulVecLin) = 2 * d := by
  rw [finrank_range_charMatrix, sec2Ex1Partition_parts_card]

end Section2Example1

section HelperLemmas

private lemma finrank_le_of_le_range_charMatrix {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {π : Finpartition (Finset.univ : Finset V)} {S : Submodule ℝ (V × Fin d → ℝ)}
    (h : S ≤ LinearMap.range (charMatrix π d).mulVecLin) :
    Module.finrank ℝ S ≤ π.parts.card * d :=
  le_trans (Submodule.finrank_mono h) (le_of_eq (finrank_range_charMatrix π d))

private lemma le_finrank_of_linearIndependent {n : Type*} [Finite n] {r : ℕ}
    {S : Submodule ℝ (n → ℝ)} {v : Fin r → (n → ℝ)}
    (hmem : ∀ j : Fin r, v j ∈ S) (hli : LinearIndependent ℝ v) :
    r ≤ Module.finrank ℝ S := by
  let v' : Fin r → S := fun j ↦ ⟨v j, hmem j⟩
  have hli' : LinearIndependent ℝ v' :=
    LinearIndependent.of_comp S.subtype (by simpa [Function.comp_def, v'] using hli)
  simpa using hli'.fintype_card_le_finrank

private lemma linearIndependent_fin4_of_coords {n : Type*} {v : Fin 4 → (n → ℝ)}
    (p₀ p₁ p₂ p₃ : n)
    (h : ∀ g : Fin 4 → ℝ,
      (∑ i : Fin 4, g i • v i) p₀ = 0 →
      (∑ i : Fin 4, g i • v i) p₁ = 0 →
      (∑ i : Fin 4, g i • v i) p₂ = 0 →
      (∑ i : Fin 4, g i • v i) p₃ = 0 →
      ∀ i : Fin 4, g i = 0) :
    LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  exact h g (congrFun hg p₀) (congrFun hg p₁) (congrFun hg p₂) (congrFun hg p₃)

private lemma linearIndependent_fin6_of_coords {n : Type*} {v : Fin 6 → (n → ℝ)}
    (p₀ p₁ p₂ p₃ p₄ p₅ : n)
    (h : ∀ g : Fin 6 → ℝ,
      (∑ i : Fin 6, g i • v i) p₀ = 0 →
      (∑ i : Fin 6, g i • v i) p₁ = 0 →
      (∑ i : Fin 6, g i • v i) p₂ = 0 →
      (∑ i : Fin 6, g i • v i) p₃ = 0 →
      (∑ i : Fin 6, g i • v i) p₄ = 0 →
      (∑ i : Fin 6, g i • v i) p₅ = 0 →
      ∀ i : Fin 6, g i = 0) :
    LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  exact h g (congrFun hg p₀) (congrFun hg p₁) (congrFun hg p₂)
    (congrFun hg p₃) (congrFun hg p₄) (congrFun hg p₅)

private lemma pow_mul_mulVec_mem_controllabilitySubspace {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (L : Matrix n n ℝ) (M : Matrix n m ℝ) (k : ℕ) (u : m → ℝ) :
    (L ^ k * M) *ᵥ u ∈ Matrix.controllabilitySubspace L M := by
  rw [Matrix.controllabilitySubspace_eq_reachableSubmodule]
  exact Matrix.range_pow_mul_le_reachableSubmodule L M k ⟨u, rfl⟩

private lemma mulVec_mem_switchedControllableSubspace_zero {V LIdx : Type*} [Fintype V]
    [DecidableEq V] [Fintype LIdx] {t d q : ℕ} (ht : 0 < t) (hn : 0 < Fintype.card (V × Fin d))
    (L_sys : Fin t → Matrix (V × Fin d) (V × Fin d) ℝ)
    (M : Matrix (V × Fin d) (LIdx × Fin q) ℝ) (u : LIdx × Fin q → ℝ) :
    M *ᵥ u ∈ switchedControllableSubspace L_sys M := by
  rw [switchedControllableSubspace_def]
  exact switchedSubspaceSeq_mono ht L_sys M hn
    (range_le_switchedSubspaceSeq_one ht L_sys M ⟨u, rfl⟩)

private lemma mulVec_mem_switchedControllableSubspace_one {V LIdx : Type*} [Fintype V]
    [DecidableEq V] [Fintype LIdx] {t d q : ℕ} (hn1 : 1 < Fintype.card (V × Fin d))
    (L_sys : Fin t → Matrix (V × Fin d) (V × Fin d) ℝ)
    (M : Matrix (V × Fin d) (LIdx × Fin q) ℝ) (r : Fin t) (u : LIdx × Fin q → ℝ) :
    L_sys r *ᵥ (M *ᵥ u) ∈ switchedControllableSubspace L_sys M := by
  have ht : 0 < t := Nat.zero_lt_of_lt r.isLt
  have hn0 : 0 < Fintype.card (V × Fin d) := Nat.zero_lt_of_lt hn1
  rw [switchedControllableSubspace_def]
  refine switchedSubspaceSeq_mono ht L_sys M hn0 ?_
  rw [switchedSubspaceSeq_one]
  refine Submodule.mem_iSup_of_mem r ?_
  rw [krylovSpan_def]
  refine Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (Finset.mem_range.mpr hn1) ?_)
  exact ⟨M *ᵥ u, ⟨u, rfl⟩, by simp⟩

end HelperLemmas

section Section7Examples

/-- Literal $2 \times 2$ weight matrix $W_1 = \begin{pmatrix} 1 & 2 \\ 2 & 1 \end{pmatrix}$ used
in Section 7 Examples 1–6 (`NO3.tex`, line 912). -/
def exWeight1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else 2

/-- Definitional unfolding of `exWeight1`. -/
theorem exWeight1_def : exWeight1 = Matrix.of fun i j ↦ if i = j then 1 else 2 := rfl

/-- Entrywise evaluation of `exWeight1`. -/
@[simp]
theorem exWeight1_apply (i j : Fin 2) : exWeight1 i j = if i = j then 1 else 2 := rfl

/-- Literal $2 \times 2$ weight matrix $W_2 = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ used
in Section 7 Examples 1 and 3 (`NO3.tex`, line 915). -/
def exWeight2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

/-- Definitional unfolding of `exWeight2`. -/
theorem exWeight2_def : exWeight2 = Matrix.of fun i j ↦ if i = j then 2 else 1 := rfl

/-- Entrywise evaluation of `exWeight2`. -/
@[simp]
theorem exWeight2_apply (i j : Fin 2) : exWeight2 i j = if i = j then 2 else 1 := rfl

/-- Partition $\pi_1 = \{\{0\}, \{1, 2\}, \{3\}\}$ of `Fin 4` used in Section 7 Examples 1, 3,
and 6 (`NO3.tex`, line 920). -/
def ex1Partition : Finpartition (Finset.univ : Finset (Fin 4)) where
  parts := {{0}, {1, 2}, {3}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- `ex1Partition` has three cells. -/
theorem ex1Partition_parts_card : ex1Partition.parts.card = 3 := by decide

/-- Parts of `ex1Partition`. -/
@[simp]
theorem ex1Partition_parts :
    ex1Partition.parts = ({({0} : Finset (Fin 4)), {1, 2}, {3}} : Finset (Finset (Fin 4))) :=
  rfl

/-- Leader `0` forms a singleton cell in `ex1Partition`. -/
theorem isLeaderSingletonPartition_ex1 :
    IsLeaderSingletonPartition (prefixLeaderEmbedding 4 1 (by omega)) ex1Partition := by
  intro l
  fin_cases l
  decide

/-- Mode-$a$ partition $\pi_a = \{\{0\}, \{1, 2, 3\}\}$ of `Fin 4` in Section 7 Example 2
(`NO3.tex`, line 948). -/
def ex2PartitionA : Finpartition (Finset.univ : Finset (Fin 4)) where
  parts := {{0}, {1, 2, 3}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- Common equitable partition $\pi_{\mathrm{common}} = \{\{0\}, \{1, 3\}, \{2\}\}$ of the
two modes in Section 7 Example 2. -/
def ex2CommonPartition : Finpartition (Finset.univ : Finset (Fin 4)) where
  parts := {{0}, {1, 3}, {2}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- `ex2CommonPartition` has three cells. -/
theorem ex2CommonPartition_parts_card : ex2CommonPartition.parts.card = 3 := by decide

/-- Partition $\pi_{45} = \{\{0\}, \{1, 2\}\}$ of `Fin 3` used in Section 7 Examples 4 and 5. -/
def ex45Partition : Finpartition (Finset.univ : Finset (Fin 3)) where
  parts := {{0}, {1, 2}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- `ex45Partition` has two cells. -/
theorem ex45Partition_parts_card : ex45Partition.parts.card = 2 := by decide

/-- Parts of `ex45Partition`. -/
@[simp]
theorem ex45Partition_parts :
    ex45Partition.parts = ({({0} : Finset (Fin 3)), {1, 2}} : Finset (Finset (Fin 3))) :=
  rfl

/-- Leader `0` forms a singleton cell in `ex45Partition`. -/
theorem isLeaderSingletonPartition_ex45 :
    IsLeaderSingletonPartition (prefixLeaderEmbedding 3 1 (by omega)) ex45Partition := by
  intro l
  fin_cases l
  decide

private lemma mem_range_charMatrix_of_cell_const {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {π : Finpartition (Finset.univ : Finset V)} {v : V × Fin d → ℝ}
    (hv : ∀ U ∈ π.parts, ∀ i ∈ U, ∀ j ∈ U, ∀ α : Fin d, v (i, α) = v (j, α)) :
    v ∈ LinearMap.range (charMatrix π d).mulVecLin := by
  refine ⟨fun p ↦ v (MatrixWeightedSignedGraph.cellRep p.1, p.2), ?_⟩
  ext ⟨i, α⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    charMatrix_apply]
  let U₀ : ↥π.parts := ⟨π.part i, π.part_mem.mpr (Finset.mem_univ i)⟩
  have hiU₀ : i ∈ U₀.1 := π.mem_part_self.mpr (Finset.mem_univ i)
  rw [Finset.sum_eq_single U₀]
  · simp only [hiU₀, ↓reduceIte, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single α]
    · simp only [↓reduceIte]
      exact hv U₀.1 U₀.2 _ (MatrixWeightedSignedGraph.cellRep_mem U₀) i hiU₀ α
    · intro β _ hβα
      simp [Ne.symm hβα]
    · intro hα
      exact False.elim (hα (Finset.mem_univ _))
  · intro W _ hWU
    have hiW : i ∉ W.1 := Finset.disjoint_right.mp
      (π.disjoint W.2 U₀.2 (Subtype.coe_ne_coe.mpr hWU)) hiU₀
    simp [hiW]
  · intro hU
    exact False.elim (hU (Finset.mem_univ _))

private lemma mem_range_charMatrix_ex1Partition_iff (v : Fin 4 × Fin 2 → ℝ) :
    v ∈ LinearMap.range (charMatrix ex1Partition 2).mulVecLin ↔
      ∀ α : Fin 2, v (1, α) = v (2, α) := by
  constructor
  · rintro ⟨w, rfl⟩ α
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      charMatrix_apply]
    refine Finset.sum_congr rfl fun U _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    have hmem : ((1 : Fin 4) ∈ U.1) ↔ ((2 : Fin 4) ∈ U.1) := by
      have hU := U.2
      simp only [ex1Partition_parts, Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with h | h | h <;> simp [h]
    simp [hmem]
  · intro hv
    refine mem_range_charMatrix_of_cell_const fun U hU i hi j hj α ↦ ?_
    simp only [ex1Partition_parts, Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with rfl | rfl | rfl
    · simp only [Finset.mem_singleton] at hi hj; rw [hi, hj]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [hv α]
    · simp only [Finset.mem_singleton] at hi hj; rw [hi, hj]

private lemma mem_range_charMatrix_ex2CommonPartition_iff (v : Fin 4 × Fin 2 → ℝ) :
    v ∈ LinearMap.range (charMatrix ex2CommonPartition 2).mulVecLin ↔
      ∀ α : Fin 2, v (1, α) = v (3, α) := by
  constructor
  · rintro ⟨w, rfl⟩ α
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      charMatrix_apply]
    refine Finset.sum_congr rfl fun U _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    have hmem : ((1 : Fin 4) ∈ U.1) ↔ ((3 : Fin 4) ∈ U.1) := by
      have hU := U.2
      simp only [ex2CommonPartition, Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with h | h | h <;> simp [h]
    simp [hmem]
  · intro hv
    refine mem_range_charMatrix_of_cell_const fun U hU i hi j hj α ↦ ?_
    simp only [ex2CommonPartition, Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with rfl | rfl | rfl
    · simp only [Finset.mem_singleton] at hi hj; rw [hi, hj]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [hv α]
    · simp only [Finset.mem_singleton] at hi hj; rw [hi, hj]

private lemma mem_range_charMatrix_ex45Partition_iff (v : Fin 3 × Fin 2 → ℝ) :
    v ∈ LinearMap.range (charMatrix ex45Partition 2).mulVecLin ↔
      ∀ α : Fin 2, v (1, α) = v (2, α) := by
  constructor
  · rintro ⟨w, rfl⟩ α
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      charMatrix_apply]
    refine Finset.sum_congr rfl fun U _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    have hmem : ((1 : Fin 3) ∈ U.1) ↔ ((2 : Fin 3) ∈ U.1) := by
      have hU := U.2
      simp only [ex45Partition_parts, Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with h | h <;> simp [h]
    simp [hmem]
  · intro hv
    refine mem_range_charMatrix_of_cell_const fun U hU i hi j hj α ↦ ?_
    simp only [ex45Partition_parts, Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with rfl | rfl
    · simp only [Finset.mem_singleton] at hi hj; rw [hi, hj]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [hv α]

private lemma controllabilitySubspace_le_of_invariant {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {L : Matrix n n ℝ} {M : Matrix n m ℝ} {S : Submodule ℝ (n → ℝ)}
    (hM : LinearMap.range M.mulVecLin ≤ S) (hinv : ∀ v ∈ S, L *ᵥ v ∈ S) :
    Matrix.controllabilitySubspace L M ≤ S := by
  rw [Matrix.controllabilitySubspace_eq_reachableSubmodule, Matrix.reachableSubmodule_def]
  refine iSup_le fun k ↦ ?_
  rintro _ ⟨u, rfl⟩
  induction k with
  | zero =>
    change (L ^ 0 * M) *ᵥ u ∈ S
    rw [pow_zero, Matrix.one_mul]
    exact hM ⟨u, rfl⟩
  | succ k ih =>
    change (L ^ (k + 1) * M) *ᵥ u ∈ S
    rw [pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    exact hinv _ ih

/-! ### Section 7 Example 1 (`NO3.tex`, lines 899–939) -/

/-- Literal $4 \times 4$ block Laplacian matrix $L$ of Section 7 Example 1 (`NO3.tex`,
lines 931–936). -/
def ex1LiteralLaplacianBlock : Matrix (Fin 4) (Fin 4) (Matrix (Fin 2) (Fin 2) ℝ) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => exWeight1 + exWeight1
    | 0, 1 => -exWeight1
    | 0, 2 => -exWeight1
    | 1, 0 => -exWeight1
    | 1, 1 => exWeight1 - exWeight2
    | 1, 3 => -exWeight2
    | 2, 0 => -exWeight1
    | 2, 2 => exWeight1 - exWeight2
    | 2, 3 => -exWeight2
    | 3, 1 => -exWeight2
    | 3, 2 => -exWeight2
    | 3, 3 => -exWeight2 - exWeight2
    | _, _ => 0

/-- Flattened $8 \times 8$ literal Laplacian matrix $L$ of Section 7 Example 1. -/
def ex1LiteralLaplacian : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ :=
  Matrix.comp (Fin 4) (Fin 4) (Fin 2) (Fin 2) ℝ ex1LiteralLaplacianBlock

/-- Definitional unfolding of `ex1LiteralLaplacian`. -/
theorem ex1LiteralLaplacian_def :
    ex1LiteralLaplacian =
      Matrix.comp (Fin 4) (Fin 4) (Fin 2) (Fin 2) ℝ ex1LiteralLaplacianBlock := rfl

/-- Literal $8 \times 8$ system matrix $\tilde{L} = I_8 - 2 L$ of Section 7 Example 1. -/
def ex1LiteralSystemMatrix : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ :=
  1 - (2 : ℝ) • ex1LiteralLaplacian

/-- Definitional unfolding of `ex1LiteralSystemMatrix`. -/
theorem ex1LiteralSystemMatrix_def :
    ex1LiteralSystemMatrix = 1 - (2 : ℝ) • ex1LiteralLaplacian := rfl

private lemma ex1LiteralSystemMatrix_invariant :
    ∀ v ∈ LinearMap.range (charMatrix ex1Partition 2).mulVecLin,
      ex1LiteralSystemMatrix *ᵥ v ∈ LinearMap.range (charMatrix ex1Partition 2).mulVecLin := by
  intro v hv
  rw [mem_range_charMatrix_ex1Partition_iff] at hv ⊢
  intro α
  have h1 := hv 0
  have h2 := hv 1
  fin_cases α <;>
    simp [ex1LiteralSystemMatrix_def, ex1LiteralLaplacian_def, ex1LiteralLaplacianBlock,
      exWeight1_apply, exWeight2_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_four, Fin.sum_univ_two] <;>
    linarith

/-- **Section 7 Example 1 (`NO3.tex`, line 938):** $\mathrm{rank}(\tilde{L}, \tilde{M}) = 6$. -/
theorem ex1Literal_controllabilityRank :
    Matrix.controllabilityRank ex1LiteralSystemMatrix
      (inputMatrix (prefixLeaderEmbedding 4 1 (by omega))
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) = 6 := by
  set L := ex1LiteralSystemMatrix
  set M := inputMatrix (prefixLeaderEmbedding 4 1 (by omega))
    ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  refine le_antisymm ?_ ?_
  · have hle : Matrix.controllabilitySubspace L M ≤
        LinearMap.range (charMatrix ex1Partition 2).mulVecLin :=
      controllabilitySubspace_le_of_invariant
        (le_trans (range_inputMatrix_le_range_extCharMatrix isLeaderSingletonPartition_ex1 _)
          (range_extCharMatrix_le_range_charMatrix ex1Partition _))
        ex1LiteralSystemMatrix_invariant
    rw [Matrix.controllabilityRank_def]
    exact (finrank_le_of_le_range_charMatrix hle).trans_eq (by decide)
  · let e0 : Fin 1 × Fin 2 → ℝ := Pi.single (0, 0) 1
    let e1 : Fin 1 × Fin 2 → ℝ := Pi.single (0, 1) 1
    let v00 : Fin 4 × Fin 2 → ℝ := M *ᵥ e0
    let v01 : Fin 4 × Fin 2 → ℝ := M *ᵥ e1
    let v10 : Fin 4 × Fin 2 → ℝ := L *ᵥ v00
    let v11 : Fin 4 × Fin 2 → ℝ := L *ᵥ v01
    let v : Fin 6 → (Fin 4 × Fin 2 → ℝ) := ![v00, v01, v10, v11, L *ᵥ v10, L *ᵥ v11]
    have hmem : ∀ j : Fin 6, v j ∈ Matrix.controllabilitySubspace L M := by
      intro j
      fin_cases j
      · simpa [v, v00] using pow_mul_mulVec_mem_controllabilitySubspace L M 0 e0
      · simpa [v, v01] using pow_mul_mulVec_mem_controllabilitySubspace L M 0 e1
      · simpa [v, v10, v00] using pow_mul_mulVec_mem_controllabilitySubspace L M 1 e0
      · simpa [v, v11, v01] using pow_mul_mulVec_mem_controllabilitySubspace L M 1 e1
      · simpa [v, v10, v00, sq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec] using
          pow_mul_mulVec_mem_controllabilitySubspace L M 2 e0
      · simpa [v, v11, v01, sq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec] using
          pow_mul_mulVec_mem_controllabilitySubspace L M 2 e1
    have hv00 : ∀ p, v00 p = if p = (0, 0) then 2 else 0 := by
      intro ⟨i, α⟩
      fin_cases i <;> fin_cases α <;>
        simp [v00, e0, M, inputMatrix_apply, prefixLeaderEmbedding_apply]
    have hv01 : ∀ p, v01 p = if p = (0, 1) then 2 else 0 := by
      intro ⟨i, α⟩
      fin_cases i <;> fin_cases α <;>
        simp [v01, e1, M, inputMatrix_apply, prefixLeaderEmbedding_apply]
    have hv10 : ∀ p, v10 p =
        match p with
        | (0, 0) => -6
        | (0, 1) => -16
        | (1, 0) => 4
        | (1, 1) => 8
        | (2, 0) => 4
        | (2, 1) => 8
        | _ => 0 := by
      intro ⟨i, α⟩
      fin_cases i <;> fin_cases α <;>
        simp [v10, hv00, L, ex1LiteralSystemMatrix_def, ex1LiteralLaplacian_def,
          ex1LiteralLaplacianBlock, exWeight1_apply, Matrix.mulVec, dotProduct] <;> norm_num
    have hv11 : ∀ p, v11 p =
        match p with
        | (0, 0) => -16
        | (0, 1) => -6
        | (1, 0) => 8
        | (1, 1) => 4
        | (2, 0) => 8
        | (2, 1) => 4
        | _ => 0 := by
      intro ⟨i, α⟩
      fin_cases i <;> fin_cases α <;>
        simp [v11, hv01, L, ex1LiteralSystemMatrix_def, ex1LiteralLaplacian_def,
          ex1LiteralLaplacianBlock, exWeight1_apply, Matrix.mulVec, dotProduct] <;> norm_num
    have hli : LinearIndependent ℝ v := by
      refine linearIndependent_fin6_of_coords (0, 0) (0, 1) (1, 0) (1, 1) (3, 0) (3, 1) ?_
      intro g hr00 hr01 hr10 hr11 hr30 hr31
      simp [Fin.sum_univ_six, v, hv00, hv01, hv10, hv11, L, ex1LiteralSystemMatrix_def,
        ex1LiteralLaplacian_def, ex1LiteralLaplacianBlock, exWeight1_apply, exWeight2_apply,
        Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
        Fin.sum_univ_two] at hr00 hr01 hr10 hr11 hr30 hr31
      intro i
      fin_cases i <;> dsimp at * <;> linarith
    simpa [Matrix.controllabilityRank_def] using le_finrank_of_linearIndependent hmem hli

/-- **Section 7 Example 1:** the literal 4-node network is uncontrollable ($6 < 8$). -/
theorem ex1Literal_not_isControllable :
    ¬ Matrix.IsControllable ex1LiteralSystemMatrix
      (inputMatrix (prefixLeaderEmbedding 4 1 (by omega))
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  intro hctrl
  have hrank := (Matrix.controllabilityRank_eq_card_iff_isControllable _ _).mpr hctrl
  rw [ex1Literal_controllabilityRank] at hrank
  norm_num at hrank

/-! ### Section 7 Example 2 (`NO3.tex`, lines 940–966) -/

/-- Literal Laplacian $L_a$ of mode $a$ in Section 7 Example 2 (`NO3.tex`, lines 950–955). -/
def ex2LiteralLaplacianA : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ :=
  Matrix.comp (Fin 4) (Fin 4) (Fin 2) (Fin 2) ℝ
    (Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (3 : ℝ) • exWeight1
      | 0, 1 => -exWeight1
      | 0, 2 => -exWeight1
      | 0, 3 => -exWeight1
      | 1, 0 => -exWeight1
      | 1, 1 => exWeight1
      | 2, 0 => -exWeight1
      | 2, 2 => exWeight1
      | 3, 0 => -exWeight1
      | 3, 3 => exWeight1
      | _, _ => 0)

/-- Literal Laplacian $L_b$ of mode $b$ in Section 7 Example 2 (`NO3.tex`, lines 958–963). -/
def ex2LiteralLaplacianB : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ :=
  Matrix.comp (Fin 4) (Fin 4) (Fin 2) (Fin 2) ℝ
    (Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (2 : ℝ) • exWeight1
      | 0, 1 => -exWeight1
      | 0, 3 => -exWeight1
      | 1, 0 => -exWeight1
      | 1, 1 => exWeight1
      | 3, 0 => -exWeight1
      | 3, 3 => exWeight1
      | _, _ => 0)

/-- Literal switching system matrices $(\tilde{L}_a, \tilde{L}_b)$ of Section 7 Example 2. -/
def ex2LiteralSystemModes : Fin 2 → Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ
  | 0 => 1 - (2 : ℝ) • ex2LiteralLaplacianA
  | 1 => 1 - (2 : ℝ) • ex2LiteralLaplacianB

private lemma ex2LiteralSystemModes_invariant (r : Fin 2) :
    ∀ v ∈ LinearMap.range (charMatrix ex2CommonPartition 2).mulVecLin,
      ex2LiteralSystemModes r *ᵥ v ∈
        LinearMap.range (charMatrix ex2CommonPartition 2).mulVecLin := by
  intro v hv
  rw [mem_range_charMatrix_ex2CommonPartition_iff] at hv ⊢
  intro α
  have h1 := hv 0
  have h2 := hv 1
  fin_cases r <;> fin_cases α <;>
    simp [ex2LiteralSystemModes, ex2LiteralLaplacianA, ex2LiteralLaplacianB, exWeight1_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two] <;>
    linarith

private lemma ex2LiteralModeA_invariant_partA :
    ∀ v ∈ LinearMap.range (charMatrix ex2PartitionA 2).mulVecLin,
      ex2LiteralSystemModes 0 *ᵥ v ∈ LinearMap.range (charMatrix ex2PartitionA 2).mulVecLin := by
  rintro _ ⟨w, rfl⟩
  let U₀ : ↥ex2PartitionA.parts := ⟨{0}, by decide⟩
  let U₁ : ↥ex2PartitionA.parts := ⟨{1, 2, 3}, by decide⟩
  let c0 := ex2LiteralSystemModes 0 *ᵥ (charMatrix ex2PartitionA 2 *ᵥ w)
  let w' : ↥ex2PartitionA.parts × Fin 2 → ℝ := fun p ↦
    if p.1 = U₀ then c0 (0, p.2) else c0 (1, p.2)
  refine ⟨w', ?_⟩
  ext ⟨i, α⟩
  have hsum_parts : ∀ f : ↥ex2PartitionA.parts → ℝ, ∑ x, f x = f U₀ + f U₁ := by
    intro f
    have huniv : (Finset.univ : Finset ↥ex2PartitionA.parts) = {U₀, U₁} := by
      ext x
      simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton,
        Subtype.ext_iff, U₀, U₁]
      have hx := x.2
      simp only [ex2PartitionA, Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx
    rw [huniv, Finset.sum_pair]
    decide
  have hcol : ∀ (j : Fin 4) (β : Fin 2),
      (charMatrix ex2PartitionA 2 *ᵥ w) (j, β) =
        if j = 0 then w (U₀, β) else w (U₁, β) := by
    intro j β
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, charMatrix_apply, hsum_parts]
    fin_cases j <;> fin_cases β <;>
      simp [U₀, U₁, Matrix.one_apply]
  have hrow : ∀ (j : Fin 4) (β : Fin 2),
      (charMatrix ex2PartitionA 2 *ᵥ w') (j, β) =
        if j = 0 then c0 (0, β) else c0 (1, β) := by
    intro j β
    have hne : U₁ ≠ U₀ := by decide
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, charMatrix_apply, hsum_parts]
    fin_cases j <;> fin_cases β <;>
      simp [U₀, U₁, w', Matrix.one_apply, hne]
  rw [Matrix.mulVecLin_apply, hrow i α]
  change (if i = 0 then c0 (0, α) else c0 (1, α)) = c0 (i, α)
  have hmul : ∀ (j : Fin 4) (β : Fin 2),
      c0 (j, β) =
        ∑ k : Fin 4, ∑ γ : Fin 2,
          ex2LiteralSystemModes 0 (j, β) (k, γ) * (if k = 0 then w (U₀, γ) else w (U₁, γ)) := by
    intro j β
    dsimp [c0]
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [hcol]
  rw [hmul, hmul, hmul]
  dsimp [ex2LiteralSystemModes]
  fin_cases i <;> fin_cases α <;>
    simp [ex2LiteralLaplacianA, Matrix.comp_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, Prod.mk.injEq, exWeight1_apply, Fin.sum_univ_four,
      Fin.sum_univ_two]

/-- Mode $a$ alone in Section 7 Example 2 has fixed-topology controllability rank `4`
(`NO3.tex`, line 965). -/
theorem ex2LiteralModeA_controllabilityRank :
    Matrix.controllabilityRank (ex2LiteralSystemModes 0)
      (inputMatrix (prefixLeaderEmbedding 4 1 (by omega))
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) = 4 := by
  set La := ex2LiteralSystemModes 0
  set M := inputMatrix (prefixLeaderEmbedding 4 1 (by omega))
    ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hleadA :
      IsLeaderSingletonPartition (prefixLeaderEmbedding 4 1 (by omega)) ex2PartitionA := by
    intro l; fin_cases l; decide
  refine le_antisymm ?_ ?_
  · have hle : Matrix.controllabilitySubspace La M ≤
        LinearMap.range (charMatrix ex2PartitionA 2).mulVecLin :=
      controllabilitySubspace_le_of_invariant
        (le_trans (range_inputMatrix_le_range_extCharMatrix hleadA _)
          (range_extCharMatrix_le_range_charMatrix ex2PartitionA _))
        ex2LiteralModeA_invariant_partA
    rw [Matrix.controllabilityRank_def]
    exact (finrank_le_of_le_range_charMatrix hle).trans_eq (by decide)
  · let e0 : Fin 1 × Fin 2 → ℝ := Pi.single (0, 0) 1
    let e1 : Fin 1 × Fin 2 → ℝ := Pi.single (0, 1) 1
    let v : Fin 4 → (Fin 4 × Fin 2 → ℝ) :=
      ![(La ^ 0 * M) *ᵥ e0, (La ^ 0 * M) *ᵥ e1, (La ^ 1 * M) *ᵥ e0, (La ^ 1 * M) *ᵥ e1]
    have hmem : ∀ j : Fin 4, v j ∈ Matrix.controllabilitySubspace La M := by
      intro j; fin_cases j <;> exact pow_mul_mulVec_mem_controllabilitySubspace La M _ _
    have hli : LinearIndependent ℝ v := by
      refine linearIndependent_fin4_of_coords (0, 0) (0, 1) (1, 0) (1, 1) ?_
      intro g hr00 hr01 hr10 hr11
      simp [Fin.sum_univ_four, v, e0, e1, La, M, pow_zero, pow_one,
        ex2LiteralSystemModes, ex2LiteralLaplacianA, exWeight1_apply,
        Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        inputMatrix_apply, prefixLeaderEmbedding_apply] at hr00 hr01 hr10 hr11
      intro i
      fin_cases i <;> dsimp at * <;> linarith
    simpa [Matrix.controllabilityRank_def] using le_finrank_of_linearIndependent hmem hli

/-- **Section 7 Example 2 (`NO3.tex`, lines 940–966):** the switched controllable subspace of
$(\tilde{L}_a, \tilde{L}_b)$ has dimension `6`. -/
theorem ex2LiteralSwitched_finrank :
    Module.finrank ℝ (switchedControllableSubspace ex2LiteralSystemModes
      (inputMatrix (prefixLeaderEmbedding 4 1 (by omega))
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))) = 6 := by
  set L_sys := ex2LiteralSystemModes
  set M := inputMatrix (prefixLeaderEmbedding 4 1 (by omega))
    ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hleadC :
      IsLeaderSingletonPartition (prefixLeaderEmbedding 4 1 (by omega)) ex2CommonPartition := by
    intro l; fin_cases l; decide
  refine le_antisymm ?_ ?_
  · set P := LinearMap.range (charMatrix ex2CommonPartition 2).mulVecLin
    have hinv : ∀ r : Fin 2, krylovSpan (L_sys r) P ≤ P := fun r ↦
      krylovSpan_le_of_invariant (L_sys r) (ex2LiteralSystemModes_invariant r)
    have hseq : ∀ k : ℕ, switchedSubspaceSeq L_sys M k ≤ P := by
      intro k
      induction k with
      | zero => exact bot_le
      | succ m ih =>
        cases m with
        | zero =>
          rw [switchedSubspaceSeq_one]
          exact iSup_le fun r ↦ le_trans (krylovSpan_mono _
            (le_trans (range_inputMatrix_le_range_extCharMatrix hleadC _)
              (range_extCharMatrix_le_range_charMatrix ex2CommonPartition _))) (hinv r)
        | succ m =>
          rw [switchedSubspaceSeq_succ_succ]
          exact iSup_le fun r ↦ le_trans (krylovSpan_mono _ ih) (hinv r)
    have hle := hseq (Fintype.card (Fin 4 × Fin 2))
    rw [switchedControllableSubspace_def]
    exact (finrank_le_of_le_range_charMatrix hle).trans_eq (by decide)
  · let e0 : Fin 1 × Fin 2 → ℝ := Pi.single (0, 0) 1
    let e1 : Fin 1 × Fin 2 → ℝ := Pi.single (0, 1) 1
    let v : Fin 6 → (Fin 4 × Fin 2 → ℝ) :=
      ![M *ᵥ e0, M *ᵥ e1,
        L_sys 1 *ᵥ (M *ᵥ e0), L_sys 1 *ᵥ (M *ᵥ e1),
        L_sys 0 *ᵥ (M *ᵥ e0), L_sys 0 *ᵥ (M *ᵥ e1)]
    have hmem : ∀ j : Fin 6, v j ∈ switchedControllableSubspace L_sys M := by
      intro j
      fin_cases j
      · exact mulVec_mem_switchedControllableSubspace_zero (by omega) (by decide) L_sys M e0
      · exact mulVec_mem_switchedControllableSubspace_zero (by omega) (by decide) L_sys M e1
      · exact mulVec_mem_switchedControllableSubspace_one (by decide) L_sys M 1 e0
      · exact mulVec_mem_switchedControllableSubspace_one (by decide) L_sys M 1 e1
      · exact mulVec_mem_switchedControllableSubspace_one (by decide) L_sys M 0 e0
      · exact mulVec_mem_switchedControllableSubspace_one (by decide) L_sys M 0 e1
    have hli : LinearIndependent ℝ v := by
      refine linearIndependent_fin6_of_coords (0, 0) (0, 1) (1, 0) (1, 1) (2, 0) (2, 1) ?_
      intro g hr00 hr01 hr10 hr11 hr20 hr21
      simp [Fin.sum_univ_six, v, e0, e1, L_sys, M,
        ex2LiteralSystemModes, ex2LiteralLaplacianA, ex2LiteralLaplacianB, exWeight1_apply,
        Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two,
        inputMatrix_apply, prefixLeaderEmbedding_apply] at hr00 hr01 hr10 hr11 hr20 hr21
      intro i
      fin_cases i <;> dsimp at * <;> linarith
    exact le_finrank_of_linearIndependent hmem hli

/-- **Section 7 Example 2:** the 4-node switched system is uncontrollable ($6 < 8$). -/
theorem ex2Literal_not_isSwitchedControllable :
    ¬ IsSwitchedControllable ex2LiteralSystemModes
      (inputMatrix (prefixLeaderEmbedding 4 1 (by omega))
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  intro hsw
  have hfin := ex2LiteralSwitched_finrank
  rw [isSwitchedControllable_def] at hsw
  rw [hsw, finrank_top, Module.finrank_fintype_fun_eq_card] at hfin
  norm_num at hfin

/-! ### Section 7 Example 3 (`NO3.tex`, lines 967–982) -/

/-- Heterogeneous individual state matrices $A_0 = I_2$, $A_1 = A_2 = W_2$, $A_3 = W_1$ of
Section 7 Example 3 (`NO3.tex`, lines 970–979). -/
def ex3HeteroA : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => (1 : Matrix (Fin 2) (Fin 2) ℝ)
  | 1 => exWeight2
  | 2 => exWeight2
  | 3 => exWeight1

/-- `ex3HeteroA` together with $B_i = 2 I_2$ is constant on each cell of `ex1Partition`. -/
theorem isCellConstantDynamics_ex3 :
    IsCellConstantDynamics ex1Partition ex3HeteroA
      (fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro U hU i hi j hj
  simp only [ex1Partition_parts, Finset.mem_insert, Finset.mem_singleton] at hU
  rcases hU with rfl | rfl | rfl
  · simp only [Finset.mem_singleton] at hi hj; subst hi hj; exact ⟨rfl, rfl⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · simp only [Finset.mem_singleton] at hi hj; subst hi hj; exact ⟨rfl, rfl⟩

/-- Literal heterogeneous system matrix $\tilde{L}'$ of Section 7 Example 3 (`NO3.tex`,
line 981). -/
def ex3LiteralHeteroSystemMatrix : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ :=
  Matrix.comp (Fin 4) (Fin 4) (Fin 2) (Fin 2) ℝ
    (Matrix.of fun i j ↦ if i = j then ex3HeteroA i else 0) - (2 : ℝ) • ex1LiteralLaplacian

private lemma ex3LiteralHeteroSystemMatrix_invariant :
    ∀ v ∈ LinearMap.range (charMatrix ex1Partition 2).mulVecLin,
      ex3LiteralHeteroSystemMatrix *ᵥ v ∈
        LinearMap.range (charMatrix ex1Partition 2).mulVecLin := by
  intro v hv
  rw [mem_range_charMatrix_ex1Partition_iff] at hv ⊢
  intro α
  have h1 := hv 0
  have h2 := hv 1
  fin_cases α <;>
    simp [ex3LiteralHeteroSystemMatrix, ex3HeteroA, ex1LiteralLaplacian_def,
      ex1LiteralLaplacianBlock, exWeight1_apply, exWeight2_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two] <;>
    linarith

/-- **Section 7 Example 3 (`NO3.tex`, line 981):** $\mathrm{rank}(\tilde{L}', \tilde{M}) = 6$
(uncontrollable). -/
theorem ex3Literal_controllabilityRank :
    Matrix.controllabilityRank ex3LiteralHeteroSystemMatrix
      (inputMatrix (prefixLeaderEmbedding 4 1 (by omega))
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) = 6 := by
  set L' := ex3LiteralHeteroSystemMatrix
  set M := inputMatrix (prefixLeaderEmbedding 4 1 (by omega))
    ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  refine le_antisymm ?_ ?_
  · have hle : Matrix.controllabilitySubspace L' M ≤
        LinearMap.range (charMatrix ex1Partition 2).mulVecLin :=
      controllabilitySubspace_le_of_invariant
        (le_trans (range_inputMatrix_le_range_extCharMatrix isLeaderSingletonPartition_ex1 _)
          (range_extCharMatrix_le_range_charMatrix ex1Partition _))
        ex3LiteralHeteroSystemMatrix_invariant
    rw [Matrix.controllabilityRank_def]
    exact (finrank_le_of_le_range_charMatrix hle).trans_eq (by decide)
  · let e0 : Fin 1 × Fin 2 → ℝ := Pi.single (0, 0) 1
    let e1 : Fin 1 × Fin 2 → ℝ := Pi.single (0, 1) 1
    let v00 : Fin 4 × Fin 2 → ℝ := M *ᵥ e0
    let v01 : Fin 4 × Fin 2 → ℝ := M *ᵥ e1
    let v10 : Fin 4 × Fin 2 → ℝ := L' *ᵥ v00
    let v11 : Fin 4 × Fin 2 → ℝ := L' *ᵥ v01
    let v : Fin 6 → (Fin 4 × Fin 2 → ℝ) := ![v00, v01, v10, v11, L' *ᵥ v10, L' *ᵥ v11]
    have hmem : ∀ j : Fin 6, v j ∈ Matrix.controllabilitySubspace L' M := by
      intro j
      fin_cases j
      · simpa [v, v00] using pow_mul_mulVec_mem_controllabilitySubspace L' M 0 e0
      · simpa [v, v01] using pow_mul_mulVec_mem_controllabilitySubspace L' M 0 e1
      · simpa [v, v10, v00] using pow_mul_mulVec_mem_controllabilitySubspace L' M 1 e0
      · simpa [v, v11, v01] using pow_mul_mulVec_mem_controllabilitySubspace L' M 1 e1
      · simpa [v, v10, v00, sq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec] using
          pow_mul_mulVec_mem_controllabilitySubspace L' M 2 e0
      · simpa [v, v11, v01, sq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec] using
          pow_mul_mulVec_mem_controllabilitySubspace L' M 2 e1
    have hv00 : ∀ p, v00 p = if p = (0, 0) then 2 else 0 := by
      intro ⟨i, α⟩
      fin_cases i <;> fin_cases α <;>
        simp [v00, e0, M, inputMatrix_apply, prefixLeaderEmbedding_apply]
    have hv01 : ∀ p, v01 p = if p = (0, 1) then 2 else 0 := by
      intro ⟨i, α⟩
      fin_cases i <;> fin_cases α <;>
        simp [v01, e1, M, inputMatrix_apply, prefixLeaderEmbedding_apply]
    have hv10 : ∀ p, v10 p =
        match p with
        | (0, 0) => -6
        | (0, 1) => -16
        | (1, 0) => 4
        | (1, 1) => 8
        | (2, 0) => 4
        | (2, 1) => 8
        | _ => 0 := by
      intro ⟨i, α⟩
      fin_cases i <;> fin_cases α <;>
        simp [v10, hv00, L', ex3LiteralHeteroSystemMatrix, ex3HeteroA,
          ex1LiteralLaplacian_def, ex1LiteralLaplacianBlock, exWeight1_apply,
          Matrix.mulVec, dotProduct] <;> norm_num
    have hv11 : ∀ p, v11 p =
        match p with
        | (0, 0) => -16
        | (0, 1) => -6
        | (1, 0) => 8
        | (1, 1) => 4
        | (2, 0) => 8
        | (2, 1) => 4
        | _ => 0 := by
      intro ⟨i, α⟩
      fin_cases i <;> fin_cases α <;>
        simp [v11, hv01, L', ex3LiteralHeteroSystemMatrix, ex3HeteroA,
          ex1LiteralLaplacian_def, ex1LiteralLaplacianBlock, exWeight1_apply,
          Matrix.mulVec, dotProduct] <;> norm_num
    have hli : LinearIndependent ℝ v := by
      refine linearIndependent_fin6_of_coords (0, 0) (0, 1) (1, 0) (1, 1) (3, 0) (3, 1) ?_
      intro g hr00 hr01 hr10 hr11 hr30 hr31
      simp [Fin.sum_univ_six, v, hv00, hv01, hv10, hv11, L', ex3LiteralHeteroSystemMatrix,
        ex3HeteroA, ex1LiteralLaplacian_def, ex1LiteralLaplacianBlock, exWeight1_apply,
        exWeight2_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
        Fin.sum_univ_two] at hr00 hr01 hr10 hr11 hr30 hr31
      intro i
      fin_cases i <;> dsimp at * <;> linarith
    simpa [Matrix.controllabilityRank_def] using le_finrank_of_linearIndependent hmem hli

/-- **Section 7 Example 3 (`NO3.tex`, line 981):** the literal heterogeneous 4-node network is
uncontrollable ($6 < 8$). -/
theorem ex3Literal_not_isControllable :
    ¬ Matrix.IsControllable ex3LiteralHeteroSystemMatrix
      (inputMatrix (prefixLeaderEmbedding 4 1 (by omega))
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  intro hctrl
  have hrank := (Matrix.controllabilityRank_eq_card_iff_isControllable _ _).mpr hctrl
  rw [ex3Literal_controllabilityRank] at hrank
  norm_num at hrank

/-! ### Section 7 Example 4 (`NO3.tex`, lines 983–1007) -/

/-- Literal Laplacian $L_{3a}$ of Section 7 Example 4 (`NO3.tex`, lines 993–997). -/
def ex4LiteralLaplacianA : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ :=
  Matrix.comp (Fin 3) (Fin 3) (Fin 2) (Fin 2) ℝ
    (Matrix.of fun i j ↦ match i, j with
      | 0, 0 => exWeight1
      | 0, 1 => -exWeight1
      | 1, 0 => -exWeight1
      | 1, 1 => exWeight1
      | _, _ => 0)

/-- Literal Laplacian $L_{3b}$ of Section 7 Example 4 (`NO3.tex`, lines 1000–1004). -/
def ex4LiteralLaplacianB : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ :=
  Matrix.comp (Fin 3) (Fin 3) (Fin 2) (Fin 2) ℝ
    (Matrix.of fun i j ↦ match i, j with
      | 0, 0 => exWeight1
      | 0, 2 => -exWeight1
      | 2, 0 => -exWeight1
      | 2, 2 => exWeight1
      | _, _ => 0)

/-- Literal switching system matrices $(\tilde{L}_{3a}, \tilde{L}_{3b})$ of Section 7 Example 4. -/
def ex4LiteralSystemModes : Fin 2 → Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ
  | 0 => 1 - (2 : ℝ) • ex4LiteralLaplacianA
  | 1 => 1 - (2 : ℝ) • ex4LiteralLaplacianB

/-- Literal union system matrix $\tilde{L}^* = 2 I_6 - 2 (L_{3a} + L_{3b})$ of Section 7
Example 4. -/
def ex4LiteralUnionSystemMatrix : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ :=
  (2 : ℝ) • 1 - (2 : ℝ) • (ex4LiteralLaplacianA + ex4LiteralLaplacianB)

/-- **Section 7 Example 4 (`NO3.tex`, line 1006):** the 3-node switched system has controllable
subspace dimension `6` (full state dimension). -/
theorem ex4LiteralSwitched_finrank :
    Module.finrank ℝ (switchedControllableSubspace ex4LiteralSystemModes
      (inputMatrix (prefixLeaderEmbedding 3 1 (by omega))
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))) = 6 := by
  set L_sys := ex4LiteralSystemModes
  set M := inputMatrix (prefixLeaderEmbedding 3 1 (by omega))
    ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  refine le_antisymm ?_ ?_
  · have htop := Submodule.finrank_le (switchedControllableSubspace L_sys M)
    rw [Module.finrank_fintype_fun_eq_card] at htop
    simpa using htop
  · let e0 : Fin 1 × Fin 2 → ℝ := Pi.single (0, 0) 1
    let e1 : Fin 1 × Fin 2 → ℝ := Pi.single (0, 1) 1
    let v : Fin 6 → (Fin 3 × Fin 2 → ℝ) :=
      ![M *ᵥ e0, M *ᵥ e1,
        L_sys 0 *ᵥ (M *ᵥ e0), L_sys 0 *ᵥ (M *ᵥ e1),
        L_sys 1 *ᵥ (M *ᵥ e0), L_sys 1 *ᵥ (M *ᵥ e1)]
    have hmem : ∀ j : Fin 6, v j ∈ switchedControllableSubspace L_sys M := by
      intro j
      fin_cases j
      · exact mulVec_mem_switchedControllableSubspace_zero (by omega) (by decide) L_sys M e0
      · exact mulVec_mem_switchedControllableSubspace_zero (by omega) (by decide) L_sys M e1
      · exact mulVec_mem_switchedControllableSubspace_one (by decide) L_sys M 0 e0
      · exact mulVec_mem_switchedControllableSubspace_one (by decide) L_sys M 0 e1
      · exact mulVec_mem_switchedControllableSubspace_one (by decide) L_sys M 1 e0
      · exact mulVec_mem_switchedControllableSubspace_one (by decide) L_sys M 1 e1
    have hli : LinearIndependent ℝ v := by
      refine linearIndependent_fin6_of_coords (0, 0) (0, 1) (1, 0) (1, 1) (2, 0) (2, 1) ?_
      intro g hr00 hr01 hr10 hr11 hr20 hr21
      simp [Fin.sum_univ_six, v, e0, e1, L_sys, M,
        ex4LiteralSystemModes, ex4LiteralLaplacianA, ex4LiteralLaplacianB, exWeight1_apply,
        Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
        inputMatrix_apply, prefixLeaderEmbedding_apply] at hr00 hr01 hr10 hr11 hr20 hr21
      intro i
      fin_cases i <;> dsimp at * <;> linarith
    exact le_finrank_of_linearIndependent hmem hli

/-- **Section 7 Example 4 (`NO3.tex`, line 1006):** the 3-node switched system is controllable. -/
theorem ex4Literal_isSwitchedControllable :
    IsSwitchedControllable ex4LiteralSystemModes
      (inputMatrix (prefixLeaderEmbedding 3 1 (by omega))
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  rw [isSwitchedControllable_def]
  apply Submodule.eq_top_of_finrank_eq
  rw [ex4LiteralSwitched_finrank, Module.finrank_fintype_fun_eq_card]
  decide

private lemma ex4LiteralUnion_invariant :
    ∀ v ∈ LinearMap.range (charMatrix ex45Partition 2).mulVecLin,
      ex4LiteralUnionSystemMatrix *ᵥ v ∈
        LinearMap.range (charMatrix ex45Partition 2).mulVecLin := by
  intro v hv
  rw [mem_range_charMatrix_ex45Partition_iff] at hv ⊢
  intro α
  have h1 := hv 0
  have h2 := hv 1
  fin_cases α <;>
    simp [ex4LiteralUnionSystemMatrix, ex4LiteralLaplacianA, ex4LiteralLaplacianB,
      exWeight1_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fin.sum_univ_two] <;>
    linarith

/-- **Section 7 Example 4 (`NO3.tex`, line 1006):** the union graph system has controllability
rank `4 < 6` and is therefore uncontrollable. -/
theorem ex4LiteralUnion_controllabilityRank :
    Matrix.controllabilityRank ex4LiteralUnionSystemMatrix
      (inputMatrix (prefixLeaderEmbedding 3 1 (by omega))
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) = 4 := by
  set Lstar := ex4LiteralUnionSystemMatrix
  set M := inputMatrix (prefixLeaderEmbedding 3 1 (by omega))
    ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  refine le_antisymm ?_ ?_
  · have hle : Matrix.controllabilitySubspace Lstar M ≤
        LinearMap.range (charMatrix ex45Partition 2).mulVecLin :=
      controllabilitySubspace_le_of_invariant
        (le_trans (range_inputMatrix_le_range_extCharMatrix isLeaderSingletonPartition_ex45 _)
          (range_extCharMatrix_le_range_charMatrix ex45Partition _))
        ex4LiteralUnion_invariant
    rw [Matrix.controllabilityRank_def]
    exact (finrank_le_of_le_range_charMatrix hle).trans_eq (by decide)
  · let e0 : Fin 1 × Fin 2 → ℝ := Pi.single (0, 0) 1
    let e1 : Fin 1 × Fin 2 → ℝ := Pi.single (0, 1) 1
    let v : Fin 4 → (Fin 3 × Fin 2 → ℝ) :=
      ![(Lstar ^ 0 * M) *ᵥ e0, (Lstar ^ 0 * M) *ᵥ e1,
        (Lstar ^ 1 * M) *ᵥ e0, (Lstar ^ 1 * M) *ᵥ e1]
    have hmem : ∀ j : Fin 4, v j ∈ Matrix.controllabilitySubspace Lstar M := by
      intro j; fin_cases j <;> exact pow_mul_mulVec_mem_controllabilitySubspace Lstar M _ _
    have hli : LinearIndependent ℝ v := by
      refine linearIndependent_fin4_of_coords (0, 0) (0, 1) (1, 0) (1, 1) ?_
      intro g hr00 hr01 hr10 hr11
      simp [Fin.sum_univ_four, v, e0, e1, Lstar, M, pow_zero, pow_one,
        ex4LiteralUnionSystemMatrix, ex4LiteralLaplacianA, ex4LiteralLaplacianB,
        exWeight1_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_three, Fin.sum_univ_two, inputMatrix_apply,
        prefixLeaderEmbedding_apply] at hr00 hr01 hr10 hr11
      intro i
      fin_cases i <;> dsimp at * <;> linarith
    simpa [Matrix.controllabilityRank_def] using le_finrank_of_linearIndependent hmem hli

/-- **Section 7 Example 4 (`NO3.tex`, line 1006):** the union graph system is uncontrollable
($4 < 6$). -/
theorem ex4LiteralUnion_not_isControllable :
    ¬ Matrix.IsControllable ex4LiteralUnionSystemMatrix
      (inputMatrix (prefixLeaderEmbedding 3 1 (by omega))
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  intro hctrl
  have hrank := (Matrix.controllabilityRank_eq_card_iff_isControllable _ _).mpr hctrl
  rw [ex4LiteralUnion_controllabilityRank] at hrank
  norm_num at hrank

/-! ### Section 7 Example 5 (`NO3.tex`, lines 1008–1032) -/

/-- Literal Laplacian $L_{4a}$ of Section 7 Example 5 (`NO3.tex`, lines 1018–1022). -/
def ex5LiteralLaplacianA : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ :=
  Matrix.comp (Fin 3) (Fin 3) (Fin 2) (Fin 2) ℝ
    (Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (2 : ℝ) • exWeight1
      | 0, 1 => -exWeight1
      | 0, 2 => -exWeight1
      | 1, 0 => -exWeight1
      | 1, 1 => exWeight1
      | 2, 0 => -exWeight1
      | 2, 2 => exWeight1
      | _, _ => 0)

/-- Literal Laplacian $L_{4b}$ of Section 7 Example 5 (`NO3.tex`, lines 1025–1029). -/
def ex5LiteralLaplacianB : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ :=
  Matrix.comp (Fin 3) (Fin 3) (Fin 2) (Fin 2) ℝ
    (Matrix.of fun i j ↦ match i, j with
      | 1, 1 => exWeight1
      | 1, 2 => -exWeight1
      | 2, 1 => -exWeight1
      | 2, 2 => exWeight1
      | _, _ => 0)

/-- Literal switching system matrices $(\tilde{L}_{4a}, \tilde{L}_{4b})$ of Section 7 Example 5. -/
def ex5LiteralSystemModes : Fin 2 → Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ
  | 0 => 1 - (2 : ℝ) • ex5LiteralLaplacianA
  | 1 => 1 - (2 : ℝ) • ex5LiteralLaplacianB

/-- Literal union system matrix $\tilde{L}^* = 2 I_6 - 2 (L_{4a} + L_{4b})$ of Section 7
Example 5. -/
def ex5LiteralUnionSystemMatrix : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ :=
  (2 : ℝ) • 1 - (2 : ℝ) • (ex5LiteralLaplacianA + ex5LiteralLaplacianB)

private lemma ex5LiteralSystemModes_invariant (r : Fin 2) :
    ∀ v ∈ LinearMap.range (charMatrix ex45Partition 2).mulVecLin,
      ex5LiteralSystemModes r *ᵥ v ∈
        LinearMap.range (charMatrix ex45Partition 2).mulVecLin := by
  intro v hv
  rw [mem_range_charMatrix_ex45Partition_iff] at hv ⊢
  intro α
  have h1 := hv 0
  have h2 := hv 1
  fin_cases r <;> fin_cases α <;>
    simp [ex5LiteralSystemModes, ex5LiteralLaplacianA, ex5LiteralLaplacianB, exWeight1_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two] <;>
    linarith

private lemma ex5LiteralUnion_invariant :
    ∀ v ∈ LinearMap.range (charMatrix ex45Partition 2).mulVecLin,
      ex5LiteralUnionSystemMatrix *ᵥ v ∈
        LinearMap.range (charMatrix ex45Partition 2).mulVecLin := by
  intro v hv
  rw [mem_range_charMatrix_ex45Partition_iff] at hv ⊢
  intro α
  have h1 := hv 0
  have h2 := hv 1
  fin_cases α <;>
    simp [ex5LiteralUnionSystemMatrix, ex5LiteralLaplacianA, ex5LiteralLaplacianB,
      exWeight1_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fin.sum_univ_two] <;>
    linarith

/-- **Section 7 Example 5 (`NO3.tex`, line 1031):** the 3-node switched system with common
nontrivial cell $\{1, 2\}$ has controllable subspace dimension `4 < 6` (uncontrollable). -/
theorem ex5LiteralSwitched_finrank :
    Module.finrank ℝ (switchedControllableSubspace ex5LiteralSystemModes
      (inputMatrix (prefixLeaderEmbedding 3 1 (by omega))
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))) = 4 := by
  set L_sys := ex5LiteralSystemModes
  set M := inputMatrix (prefixLeaderEmbedding 3 1 (by omega))
    ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  refine le_antisymm ?_ ?_
  · set P := LinearMap.range (charMatrix ex45Partition 2).mulVecLin
    have hinv : ∀ r : Fin 2, krylovSpan (L_sys r) P ≤ P := fun r ↦
      krylovSpan_le_of_invariant (L_sys r) (ex5LiteralSystemModes_invariant r)
    have hseq : ∀ k : ℕ, switchedSubspaceSeq L_sys M k ≤ P := by
      intro k
      induction k with
      | zero => exact bot_le
      | succ m ih =>
        cases m with
        | zero =>
          rw [switchedSubspaceSeq_one]
          exact iSup_le fun r ↦ le_trans (krylovSpan_mono _
            (le_trans (range_inputMatrix_le_range_extCharMatrix isLeaderSingletonPartition_ex45 _)
              (range_extCharMatrix_le_range_charMatrix ex45Partition _))) (hinv r)
        | succ m =>
          rw [switchedSubspaceSeq_succ_succ]
          exact iSup_le fun r ↦ le_trans (krylovSpan_mono _ ih) (hinv r)
    have hle := hseq (Fintype.card (Fin 3 × Fin 2))
    rw [switchedControllableSubspace_def]
    exact (finrank_le_of_le_range_charMatrix hle).trans_eq (by decide)
  · let e0 : Fin 1 × Fin 2 → ℝ := Pi.single (0, 0) 1
    let e1 : Fin 1 × Fin 2 → ℝ := Pi.single (0, 1) 1
    let v : Fin 4 → (Fin 3 × Fin 2 → ℝ) :=
      ![M *ᵥ e0, M *ᵥ e1, L_sys 0 *ᵥ (M *ᵥ e0), L_sys 0 *ᵥ (M *ᵥ e1)]
    have hmem : ∀ j : Fin 4, v j ∈ switchedControllableSubspace L_sys M := by
      intro j
      fin_cases j
      · exact mulVec_mem_switchedControllableSubspace_zero (by omega) (by decide) L_sys M e0
      · exact mulVec_mem_switchedControllableSubspace_zero (by omega) (by decide) L_sys M e1
      · exact mulVec_mem_switchedControllableSubspace_one (by decide) L_sys M 0 e0
      · exact mulVec_mem_switchedControllableSubspace_one (by decide) L_sys M 0 e1
    have hli : LinearIndependent ℝ v := by
      refine linearIndependent_fin4_of_coords (0, 0) (0, 1) (1, 0) (1, 1) ?_
      intro g hr00 hr01 hr10 hr11
      simp [Fin.sum_univ_four, v, e0, e1, L_sys, M,
        ex5LiteralSystemModes, ex5LiteralLaplacianA, exWeight1_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
        inputMatrix_apply, prefixLeaderEmbedding_apply] at hr00 hr01 hr10 hr11
      intro i
      fin_cases i <;> dsimp at * <;> linarith
    exact le_finrank_of_linearIndependent hmem hli

/-- **Section 7 Example 5 (`NO3.tex`, line 1031):** the 3-node switched system is uncontrollable
($4 < 6$). -/
theorem ex5Literal_not_isSwitchedControllable :
    ¬ IsSwitchedControllable ex5LiteralSystemModes
      (inputMatrix (prefixLeaderEmbedding 3 1 (by omega))
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  intro hsw
  have hfin := ex5LiteralSwitched_finrank
  rw [isSwitchedControllable_def] at hsw
  rw [hsw, finrank_top, Module.finrank_fintype_fun_eq_card] at hfin
  norm_num at hfin

/-- **Section 7 Example 5 (`NO3.tex`, line 1031):** the union graph system also has
controllability rank `4 < 6` (uncontrollable). -/
theorem ex5LiteralUnion_controllabilityRank :
    Matrix.controllabilityRank ex5LiteralUnionSystemMatrix
      (inputMatrix (prefixLeaderEmbedding 3 1 (by omega))
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) = 4 := by
  set Lstar := ex5LiteralUnionSystemMatrix
  set M := inputMatrix (prefixLeaderEmbedding 3 1 (by omega))
    ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  refine le_antisymm ?_ ?_
  · have hle : Matrix.controllabilitySubspace Lstar M ≤
        LinearMap.range (charMatrix ex45Partition 2).mulVecLin :=
      controllabilitySubspace_le_of_invariant
        (le_trans (range_inputMatrix_le_range_extCharMatrix isLeaderSingletonPartition_ex45 _)
          (range_extCharMatrix_le_range_charMatrix ex45Partition _))
        ex5LiteralUnion_invariant
    rw [Matrix.controllabilityRank_def]
    exact (finrank_le_of_le_range_charMatrix hle).trans_eq (by decide)
  · let e0 : Fin 1 × Fin 2 → ℝ := Pi.single (0, 0) 1
    let e1 : Fin 1 × Fin 2 → ℝ := Pi.single (0, 1) 1
    let v : Fin 4 → (Fin 3 × Fin 2 → ℝ) :=
      ![(Lstar ^ 0 * M) *ᵥ e0, (Lstar ^ 0 * M) *ᵥ e1,
        (Lstar ^ 1 * M) *ᵥ e0, (Lstar ^ 1 * M) *ᵥ e1]
    have hmem : ∀ j : Fin 4, v j ∈ Matrix.controllabilitySubspace Lstar M := by
      intro j; fin_cases j <;> exact pow_mul_mulVec_mem_controllabilitySubspace Lstar M _ _
    have hli : LinearIndependent ℝ v := by
      refine linearIndependent_fin4_of_coords (0, 0) (0, 1) (1, 0) (1, 1) ?_
      intro g hr00 hr01 hr10 hr11
      simp [Fin.sum_univ_four, v, e0, e1, Lstar, M, pow_zero, pow_one,
        ex5LiteralUnionSystemMatrix, ex5LiteralLaplacianA, ex5LiteralLaplacianB,
        exWeight1_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_three, Fin.sum_univ_two, inputMatrix_apply,
        prefixLeaderEmbedding_apply] at hr00 hr01 hr10 hr11
      intro i
      fin_cases i <;> dsimp at * <;> linarith
    simpa [Matrix.controllabilityRank_def] using le_finrank_of_linearIndependent hmem hli

/-- **Section 7 Example 5 (`NO3.tex`, line 1031):** the union graph system is uncontrollable
($4 < 6$). -/
theorem ex5LiteralUnion_not_isControllable :
    ¬ Matrix.IsControllable ex5LiteralUnionSystemMatrix
      (inputMatrix (prefixLeaderEmbedding 3 1 (by omega))
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  intro hctrl
  have hrank := (Matrix.controllabilityRank_eq_card_iff_isControllable _ _).mpr hctrl
  rw [ex5LiteralUnion_controllabilityRank] at hrank
  norm_num at hrank

/-! ### Section 7 Example 6 (`NO3.tex`, lines 1033–1035) -/

/-- The literal system matrix `ex1LiteralSystemMatrix` is symmetric. -/
theorem ex1LiteralSystemMatrix_transpose :
    (ex1LiteralSystemMatrix)ᵀ = ex1LiteralSystemMatrix := by
  ext ⟨i, α⟩ ⟨j, β⟩
  fin_cases i <;> fin_cases j <;> fin_cases α <;> fin_cases β <;>
    simp [ex1LiteralSystemMatrix_def, ex1LiteralLaplacian_def, ex1LiteralLaplacianBlock,
      exWeight1_apply, exWeight2_apply]

/-- **Section 7 Example 6 (`NO3.tex`, line 1034):** $\mathrm{rank}(\tilde{L}^\top, \tilde{M}) = 6$.
-/
theorem ex6LiteralDual_controllabilityRank :
    Matrix.controllabilityRank (ex1LiteralSystemMatrix)ᵀ
      (inputMatrix (prefixLeaderEmbedding 4 1 (by omega))
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) = 6 := by
  rw [ex1LiteralSystemMatrix_transpose]
  exact ex1Literal_controllabilityRank

/-- **Section 7 Example 6 (`NO3.tex`, line 1034):** System (5) with output node `0` is
unobservable. -/
theorem ex6Literal_not_isObservable :
    ¬ Matrix.IsObservable ex1LiteralSystemMatrix
      (inputMatrix (prefixLeaderEmbedding 4 1 (by omega))
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))ᵀ := by
  rw [Matrix.isObservable_iff_isControllable_transpose, Matrix.transpose_transpose]
  intro hctrl
  have hrank := (Matrix.controllabilityRank_eq_card_iff_isControllable _ _).mpr hctrl
  rw [ex6LiteralDual_controllabilityRank] at hrank
  norm_num at hrank

end Section7Examples

end Papers.arxiv_2204_00995
