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

public import Papers.arxiv_2204_00995.Examples

import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases

/-!
# Genuine Matrix-Weighted Signed Network Witnesses

This module constructs non-degenerate undirected `MatrixWeightedSignedGraph` instances on `Fin 4`
and `Fin 3` with $d = 2$ using positive semidefinite edge weight
$W_+ = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ and negative semidefinite edge weight
$W_- = -\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$, and verifies joint satisfiability of the
main theorems of Zhao, Ji, Liu, and Lin (`arXiv:2204.00995v1`):

- `signedWitnessGraph4_theorem1_bound` (Theorem 1 and Corollary 1),
- `signedWitnessModes4_theorem2_bound` (Theorem 2),
- `signedWitnessGraph4_theorem3_hetero_not_isControllable` (Theorem 3),
- `signedWitnessModes3_theorem5_union_not_isControllable` (Theorem 5),
- `signedWitnessGraph4_theorem6_not_isObservable` (Theorem 6),
- `signedWitnessGraph4_corollary3_firstOrder` (Corollary 3).

## Main declarations

- `Papers.arxiv_2204_00995.psdWeight2`,
  `Papers.arxiv_2204_00995.nsdWeight2`,
  `Papers.arxiv_2204_00995.signedWitnessGraph4`,
  `Papers.arxiv_2204_00995.signedWitnessGraph4B`,
  `Papers.arxiv_2204_00995.signedWitnessModes4`,
  `Papers.arxiv_2204_00995.signedWitnessGraph3A`,
  `Papers.arxiv_2204_00995.signedWitnessGraph3B`,
  `Papers.arxiv_2204_00995.signedWitnessModes3`.
- `Papers.arxiv_2204_00995.signedWitnessGraph4_theorem1_bound`,
  `Papers.arxiv_2204_00995.signedWitnessModes4_theorem2_bound`,
  `Papers.arxiv_2204_00995.signedWitnessGraph4_theorem3_hetero_not_isControllable`,
  `Papers.arxiv_2204_00995.signedWitnessModes3_theorem5_union_not_isControllable`,
  `Papers.arxiv_2204_00995.signedWitnessGraph4_theorem6_not_isObservable`,
  `Papers.arxiv_2204_00995.signedWitnessGraph4_corollary3_firstOrder`.

## Source correspondence

- Sections 4–6 (`NO3.tex`, lines 440–855): concrete instantiations of Theorems 1, 2, 3, 5, 6 and
  Corollaries 1–3 on genuine positive/negative semidefinite matrix-weighted signed networks.

## Formalization Notes

- None.
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2204_00995

section GenuineSignedWitnesses

/-- Genuine positive semidefinite $2 \times 2$ weight matrix
$W_+ = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$. -/
def psdWeight2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

/-- Definitional unfolding of `psdWeight2`. -/
theorem psdWeight2_def : psdWeight2 = Matrix.of fun i j ↦ if i = j then 2 else 1 := rfl

/-- Entrywise evaluation of `psdWeight2`. -/
@[simp]
theorem psdWeight2_apply (i j : Fin 2) : psdWeight2 i j = if i = j then 2 else 1 := rfl

/-- Genuine negative semidefinite $2 \times 2$ weight matrix
$W_- = -\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$. -/
def nsdWeight2 : Matrix (Fin 2) (Fin 2) ℝ := -psdWeight2

/-- `psdWeight2` is positive semidefinite. -/
theorem psdWeight2_posSemidef : psdWeight2.PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two,
      Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Fin.sum_univ_two, star_trivial, psdWeight2_apply, ↓reduceIte, zero_ne_one,
      one_ne_zero]
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]

/-- `-nsdWeight2` is positive semidefinite. -/
theorem neg_nsdWeight2_posSemidef : (-nsdWeight2).PosSemidef := by
  simpa [nsdWeight2] using psdWeight2_posSemidef

private lemma psdWeight2_ne_zero : psdWeight2 ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h (0 : Fin 2)) (0 : Fin 2)
  simp at h00

private lemma nsdWeight2_ne_zero : nsdWeight2 ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h (0 : Fin 2)) (0 : Fin 2)
  simp [nsdWeight2] at h00

private lemma psdWeight2_symm : psdWeight2ᵀ = psdWeight2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma nsdWeight2_symm : nsdWeight2ᵀ = nsdWeight2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nsdWeight2]

/-- Genuine signed 4-node undirected network with positive edges $(0,1), (0,2)$ weighted by
$W_+$ and negative edges $(1,3), (2,3)$ weighted by $W_-$. -/
def signedWitnessGraph4 : MatrixWeightedSignedGraph (Fin 4) 2 where
  adj i j := match i, j with
    | 0, 1 | 0, 2 | 1, 0 | 2, 0 => psdWeight2
    | 1, 3 | 2, 3 | 3, 1 | 3, 2 => nsdWeight2
    | _, _ => 0
  loopless i := by fin_cases i <;> rfl
  symm_block i j := by
    fin_cases i <;> fin_cases j <;> simp [psdWeight2_symm, nsdWeight2_symm]
  semidef_dichotomy i j := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact Or.inl Matrix.PosSemidef.zero
      | exact Or.inl psdWeight2_posSemidef
      | exact Or.inr neg_nsdWeight2_posSemidef

/-- `signedWitnessGraph4` is undirected. -/
theorem signedWitnessGraph4_isUndirected : signedWitnessGraph4.IsUndirected := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `ex1Partition = {{0}, {1, 2}, {3}}` is an equitable partition of `signedWitnessGraph4`. -/
theorem signedWitnessGraph4_isEquitable :
    signedWitnessGraph4.IsEquitablePartition ex1Partition := by
  classical
  intro U hU W hW r hr s hs
  simp only [ex1Partition_parts, Finset.mem_insert, Finset.mem_singleton] at hU hW
  rcases hU with rfl | rfl | rfl
  · simp only [Finset.mem_singleton] at hr hs; subst hr hs; exact ⟨rfl, rfl⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hr hs
    rcases hW with rfl | rfl | rfl <;>
      rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
      simp only [Finset.sum_filter, Finset.sum_singleton, Finset.sum_insert
        (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4)))] <;>
      refine ⟨?_, ?_⟩ <;>
      simp [signedWitnessGraph4, MatrixWeightedSignedGraph.posEdge_def,
        MatrixWeightedSignedGraph.negEdge_def, psdWeight2_ne_zero, nsdWeight2_ne_zero,
        psdWeight2_posSemidef, neg_nsdWeight2_posSemidef]
  · simp only [Finset.mem_singleton] at hr hs; subst hr hs; exact ⟨rfl, rfl⟩

/-- Second signed 4-node switching mode with positive edges $(0,1), (0,2)$ and internal negative
edge $(1,2)$, sharing the equitable partition `ex1Partition`. -/
def signedWitnessGraph4B : MatrixWeightedSignedGraph (Fin 4) 2 where
  adj i j := match i, j with
    | 0, 1 | 0, 2 | 1, 0 | 2, 0 => psdWeight2
    | 1, 2 | 2, 1 => nsdWeight2
    | _, _ => 0
  loopless i := by fin_cases i <;> rfl
  symm_block i j := by
    fin_cases i <;> fin_cases j <;> simp [psdWeight2_symm, nsdWeight2_symm]
  semidef_dichotomy i j := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact Or.inl Matrix.PosSemidef.zero
      | exact Or.inl psdWeight2_posSemidef
      | exact Or.inr neg_nsdWeight2_posSemidef

/-- `ex1Partition` is also an equitable partition of `signedWitnessGraph4B`. -/
theorem signedWitnessGraph4B_isEquitable :
    signedWitnessGraph4B.IsEquitablePartition ex1Partition := by
  classical
  intro U hU W hW r hr s hs
  simp only [ex1Partition_parts, Finset.mem_insert, Finset.mem_singleton] at hU hW
  rcases hU with rfl | rfl | rfl
  · simp only [Finset.mem_singleton] at hr hs; subst hr hs; exact ⟨rfl, rfl⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hr hs
    rcases hW with rfl | rfl | rfl <;>
      rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
      simp only [Finset.sum_filter, Finset.sum_singleton, Finset.sum_insert
        (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4)))] <;>
      refine ⟨?_, ?_⟩ <;>
      simp [signedWitnessGraph4B, MatrixWeightedSignedGraph.posEdge_def,
        MatrixWeightedSignedGraph.negEdge_def, psdWeight2_ne_zero, nsdWeight2_ne_zero,
        psdWeight2_posSemidef, neg_nsdWeight2_posSemidef]
  · simp only [Finset.mem_singleton] at hr hs; subst hr hs; exact ⟨rfl, rfl⟩

/-- Two-mode signed switching family on `Fin 4` sharing `ex1Partition`. -/
def signedWitnessModes4 : Fin 2 → MatrixWeightedSignedGraph (Fin 4) 2
  | 0 => signedWitnessGraph4
  | 1 => signedWitnessGraph4B

/-- First 3-node signed switching mode with positive edges $(0,1), (0,2)$ weighted by $W_+$. -/
def signedWitnessGraph3A : MatrixWeightedSignedGraph (Fin 3) 2 where
  adj i j := match i, j with
    | 0, 1 | 0, 2 | 1, 0 | 2, 0 => psdWeight2
    | _, _ => 0
  loopless i := by fin_cases i <;> rfl
  symm_block i j := by
    fin_cases i <;> fin_cases j <;> simp [psdWeight2_symm]
  semidef_dichotomy i j := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact Or.inl Matrix.PosSemidef.zero
      | exact Or.inl psdWeight2_posSemidef

/-- Second 3-node signed switching mode with negative edge $(1,2)$ weighted by $W_-$. -/
def signedWitnessGraph3B : MatrixWeightedSignedGraph (Fin 3) 2 where
  adj i j := match i, j with
    | 1, 2 | 2, 1 => nsdWeight2
    | _, _ => 0
  loopless i := by fin_cases i <;> rfl
  symm_block i j := by
    fin_cases i <;> fin_cases j <;> simp [nsdWeight2_symm]
  semidef_dichotomy i j := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact Or.inl Matrix.PosSemidef.zero
      | exact Or.inr neg_nsdWeight2_posSemidef

/-- Two-mode signed switching family on `Fin 3` with common equitable partition `ex45Partition`. -/
def signedWitnessModes3 : Fin 2 → MatrixWeightedSignedGraph (Fin 3) 2
  | 0 => signedWitnessGraph3A
  | 1 => signedWitnessGraph3B

/-- Sign consistency across the two modes of `signedWitnessModes3`. -/
theorem signedWitnessModes3_align (i j : Fin 3) :
    (∀ r : Fin 2, ((signedWitnessModes3 r).adj i j).PosSemidef) ∨
      (∀ r : Fin 2, (-((signedWitnessModes3 r).adj i j)).PosSemidef) := by
  fin_cases i <;> fin_cases j
  · exact Or.inl fun r ↦ by fin_cases r <;> exact Matrix.PosSemidef.zero
  · exact Or.inl fun r ↦ by
      fin_cases r
      · exact psdWeight2_posSemidef
      · exact Matrix.PosSemidef.zero
  · exact Or.inl fun r ↦ by
      fin_cases r
      · exact psdWeight2_posSemidef
      · exact Matrix.PosSemidef.zero
  · exact Or.inl fun r ↦ by
      fin_cases r
      · exact psdWeight2_posSemidef
      · exact Matrix.PosSemidef.zero
  · exact Or.inl fun r ↦ by fin_cases r <;> exact Matrix.PosSemidef.zero
  · exact Or.inr fun r ↦ by
      fin_cases r
      · simpa [signedWitnessModes3, signedWitnessGraph3A] using Matrix.PosSemidef.zero
      · exact neg_nsdWeight2_posSemidef
  · exact Or.inl fun r ↦ by
      fin_cases r
      · exact psdWeight2_posSemidef
      · exact Matrix.PosSemidef.zero
  · exact Or.inr fun r ↦ by
      fin_cases r
      · simpa [signedWitnessModes3, signedWitnessGraph3A] using Matrix.PosSemidef.zero
      · exact neg_nsdWeight2_posSemidef
  · exact Or.inl fun r ↦ by fin_cases r <;> exact Matrix.PosSemidef.zero

/-- Semidefinite dichotomy of the summed edge weights of `signedWitnessModes3`. -/
theorem signedWitnessModes3_union_semidef (i j : Fin 3) :
    (∑ r : Fin 2, (signedWitnessModes3 r).adj i j).PosSemidef ∨
      (-(∑ r : Fin 2, (signedWitnessModes3 r).adj i j)).PosSemidef := by
  rcases signedWitnessModes3_align i j with hp | hn
  · exact Or.inl (by
      rw [Fin.sum_univ_two]
      exact (hp 0).add (hp 1))
  · refine Or.inr ?_
    rw [Fin.sum_univ_two, neg_add]
    exact (hn 0).add (hn 1)

private theorem signedWitnessModes3_isEquitable (r : Fin 2) :
    (signedWitnessModes3 r).IsEquitablePartition ex45Partition := by
  classical
  intro U hU W hW a ha b hb
  simp only [ex45Partition_parts, Finset.mem_insert, Finset.mem_singleton] at hU hW
  rcases hU with rfl | rfl
  · simp only [Finset.mem_singleton] at ha hb; subst ha hb; exact ⟨rfl, rfl⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    fin_cases r <;> rcases hW with rfl | rfl <;>
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp only [Finset.sum_filter, Finset.sum_singleton, Finset.sum_insert
        (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)))] <;>
      refine ⟨?_, ?_⟩ <;>
      simp [signedWitnessModes3, signedWitnessGraph3A, signedWitnessGraph3B,
        MatrixWeightedSignedGraph.posEdge_def, MatrixWeightedSignedGraph.negEdge_def,
        psdWeight2_ne_zero, nsdWeight2_ne_zero, psdWeight2_posSemidef,
        neg_nsdWeight2_posSemidef]

private lemma isUnit_two_mul_one_fin2 : IsUnit ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  simp

private lemma exists_nontrivial_ex1Partition :
    ∃ U ∈ ex1Partition.parts, IsNontrivialCell U :=
  ⟨{1, 2}, by decide, by rw [isNontrivialCell_def]; decide⟩

private lemma exists_nontrivial_ex45Partition :
    ∃ U ∈ ex45Partition.parts, IsNontrivialCell U :=
  ⟨{1, 2}, by decide, by rw [isNontrivialCell_def]; decide⟩

/-- **Joint-satisfiability witness for Theorem 1 and Corollary 1:** `signedWitnessGraph4`
satisfies all hypotheses of Theorem 1 with nontrivial cell `{1, 2}` and is uncontrollable. -/
theorem signedWitnessGraph4_theorem1_bound :
    Matrix.controllabilitySubspace
        (signedWitnessGraph4.systemMatrix (p := 2) (1 : Matrix (Fin 2) (Fin 2) ℝ) ((2 : ℝ) • 1) 1)
        (inputMatrix (prefixLeaderEmbedding 4 1 (by omega))
          ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ≤
      LinearMap.range
        (extCharMatrix ex1Partition ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).mulVecLin ∧
    ¬ Matrix.IsControllable
        (signedWitnessGraph4.systemMatrix (p := 2) (1 : Matrix (Fin 2) (Fin 2) ℝ) ((2 : ℝ) • 1) 1)
        (inputMatrix (prefixLeaderEmbedding 4 1 (by omega))
          ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  have hQ := signedWitnessGraph4.hasQuotientSystemMatrix_of_isUnit (p := 2)
    ex1Partition 1 ((2 : ℝ) • 1) 1 isUnit_two_mul_one_fin2
  refine ⟨signedWitnessGraph4.controllableSubspace_le_range_extCharMatrix
    signedWitnessGraph4_isEquitable isLeaderSingletonPartition_ex1 hQ, fun hctrl ↦ ?_⟩
  have htriv := signedWitnessGraph4.forall_isTrivialCell_of_isControllable (by omega)
    signedWitnessGraph4_isEquitable isLeaderSingletonPartition_ex1 hQ hctrl
  obtain ⟨U, hU, hnontriv⟩ := exists_nontrivial_ex1Partition
  have h1 := htriv U hU
  rw [isTrivialCell_def] at h1
  rw [isNontrivialCell_def] at hnontriv
  omega

/-- **Joint-satisfiability witness for Theorem 2:** `signedWitnessModes4` satisfies all
hypotheses of Theorem 2 with common equitable partition `ex1Partition`, bounding the switched
controllable subspace dimension by `6`. -/
theorem signedWitnessModes4_theorem2_bound :
    Module.finrank ℝ (switchedControllableSubspace
      (switchedSystemMatrix (p := 2) signedWitnessModes4
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ((2 : ℝ) • 1) 1)
      (inputMatrix (prefixLeaderEmbedding 4 1 (by omega))
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))) ≤ 6 := by
  have hπ : ∀ r : Fin 2, (signedWitnessModes4 r).IsEquitablePartition ex1Partition := by
    intro r
    fin_cases r
    · exact signedWitnessGraph4_isEquitable
    · exact signedWitnessGraph4B_isEquitable
  have hQ : ∀ r : Fin 2,
      (signedWitnessModes4 r).HasQuotientSystemMatrix (p := 2) ex1Partition 1 ((2 : ℝ) • 1) 1
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := fun r ↦
    (signedWitnessModes4 r).hasQuotientSystemMatrix_of_isUnit (p := 2)
      ex1Partition 1 ((2 : ℝ) • 1) 1 isUnit_two_mul_one_fin2
  have hcard : ex1Partition.parts.card * 2 = 6 := by decide
  rw [← hcard]
  exact finrank_switchedControllableSubspace_le hπ isLeaderSingletonPartition_ex1 hQ

/-- **Joint-satisfiability witness for Theorem 3:** heterogeneous dynamics `ex3HeteroA` on
`signedWitnessGraph4` satisfy all hypotheses of Theorem 3 and are uncontrollable. -/
theorem signedWitnessGraph4_theorem3_hetero_not_isControllable :
    ¬ Matrix.IsControllable
      (signedWitnessGraph4.heteroSystemMatrix (p := 2) ex3HeteroA (fun _ ↦ (2 : ℝ) • 1) 1)
      (inputMatrix (prefixLeaderEmbedding 4 1 (by omega))
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  have hQ' : signedWitnessGraph4.HasHeteroQuotientSystemMatrix (p := 2) ex1Partition ex3HeteroA
      (fun _ ↦ (2 : ℝ) • 1) 1 ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    refine ⟨fun U ↦ ex3HeteroA (MatrixWeightedSignedGraph.cellRep U),
      fun U W ↦ (2 : ℝ) • signedWitnessGraph4.quotientLaplacianBlock ex1Partition U W, ?_, ?_⟩
    · intro U
      ext α β
      fin_cases α <;> fin_cases β <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · intro U W
      ext α β
      fin_cases α <;> fin_cases β <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  intro hctrl
  have htriv := signedWitnessGraph4.forall_isTrivialCell_of_hetero_isControllable (by omega)
    signedWitnessGraph4_isEquitable isLeaderSingletonPartition_ex1
    isCellConstantDynamics_ex3 hQ' hctrl
  obtain ⟨U, hU, hnontriv⟩ := exists_nontrivial_ex1Partition
  have h1 := htriv U hU
  rw [isTrivialCell_def] at h1
  rw [isNontrivialCell_def] at hnontriv
  omega

/-- **Joint-satisfiability witness for Theorem 5:** `signedWitnessModes3` satisfies all
hypotheses of Theorem 5 with common nontrivial cell `{1, 2}`, so neither the switched system nor
the union system is controllable. -/
theorem signedWitnessModes3_theorem5_union_not_isControllable :
    ¬ IsSwitchedControllable
        (switchedSystemMatrix (p := 2) signedWitnessModes3
          (1 : Matrix (Fin 2) (Fin 2) ℝ) ((2 : ℝ) • 1) 1)
        (inputMatrix (prefixLeaderEmbedding 3 1 (by omega))
          ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
    ¬ Matrix.IsControllable
        (unionSystemMatrix (p := 2) signedWitnessModes3 signedWitnessModes3_union_semidef
          (1 : Matrix (Fin 2) (Fin 2) ℝ) ((2 : ℝ) • 1) 1)
        (inputMatrix (prefixLeaderEmbedding 3 1 (by omega))
          ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) :=
  union_not_isControllable_of_common_nontrivial_cell (by omega) (by omega)
    signedWitnessModes3_align signedWitnessModes3_isEquitable isLeaderSingletonPartition_ex45
    (fun r ↦ (signedWitnessModes3 r).hasQuotientSystemMatrix_of_isUnit (p := 2)
      ex45Partition 1 ((2 : ℝ) • 1) 1 isUnit_two_mul_one_fin2)
    exists_nontrivial_ex45Partition

/-- **Joint-satisfiability witness for Theorem 6:** `signedWitnessGraph4` satisfies all
hypotheses of Theorem 6 with output node `0` and nontrivial cell `{1, 2}`, so System (5) is
unobservable. -/
theorem signedWitnessGraph4_theorem6_not_isObservable :
    ¬ Matrix.IsObservable
      (signedWitnessGraph4.systemMatrix (p := 2) (1 : Matrix (Fin 2) (Fin 2) ℝ) ((2 : ℝ) • 1) 1)
      (inputMatrix (prefixLeaderEmbedding 4 1 (by omega))
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))ᵀ := by
  have hQs : signedWitnessGraph4.HasDualQuotientSystemMatrix (p := 2) ex1Partition
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ((2 : ℝ) • 1) 1
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    refine ⟨1, fun U W ↦ (2 : ℝ) • signedWitnessGraph4.quotientLaplacianBlock ex1Partition U W,
      by simp, fun U W ↦ ?_⟩
    ext α β
    fin_cases α <;> fin_cases β <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  exact signedWitnessGraph4.system_not_isObservable_of_nontrivial_cell (by omega)
    signedWitnessGraph4_isUndirected signedWitnessGraph4_isEquitable
    isLeaderSingletonPartition_ex1 hQs exists_nontrivial_ex1Partition

/-- **Joint-satisfiability witness for Corollary 3:** `signedWitnessGraph4` in the first-order
regime $A = 0$, $B = K = C = I_2$ is both uncontrollable and unobservable. -/
theorem signedWitnessGraph4_corollary3_firstOrder :
    ¬ Matrix.IsControllable
        (signedWitnessGraph4.systemMatrix (p := 2) 0 1 1)
        (inputMatrix (q := 2) (prefixLeaderEmbedding 4 1 (by omega)) 1) ∧
    ¬ Matrix.IsObservable
        (signedWitnessGraph4.systemMatrix (p := 2) 0 1 1)
        (inputMatrix (q := 2) (prefixLeaderEmbedding 4 1 (by omega)) 1)ᵀ :=
  signedWitnessGraph4.firstOrder_not_isControllable_and_not_isObservable (by omega)
    signedWitnessGraph4_isUndirected signedWitnessGraph4_isEquitable
    isLeaderSingletonPartition_ex1 exists_nontrivial_ex1Partition

end GenuineSignedWitnesses

end Papers.arxiv_2204_00995
