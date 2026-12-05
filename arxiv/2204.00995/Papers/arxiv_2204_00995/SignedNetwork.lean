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

public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Matrix-Weighted Signed Graphs, Equitable Partitions, and Quotient Laplacians

This module formalizes the foundational graph-theoretic and block-matrix constructions of
Sections 2 and 4 of Zhao, Ji, Liu, and Lin (`arXiv:2204.00995v1`):

1. **Matrix-weighted signed graphs (`MatrixWeightedSignedGraph`)**: finite loopless graphs on
   vertex type `V` with symmetric `d × d` real matrix weights $\mathcal{A}_{ij}$ that are either
   positive semidefinite ($E_+$) or negative semidefinite ($E_-$), matrix modulus
   $|\mathcal{A}_{ij}|$, vertex degree $d_i = \sum_{j \in N_i} |\mathcal{A}_{ij}|$, and block
   Laplacian $L = D - \mathcal{A}$.
2. **Partitions and characteristic matrices**: finite vertex partitions
   `π : Finpartition (Finset.univ : Finset V)`, trivial versus nontrivial cells, characteristic
   matrix $P_\pi = P_{\mathrm{scalar}} \otimes I_d$, column-injectivity, and exact range dimension
   $\dim \mathrm{im}(P_\pi) = |\pi| \cdot d$.
3. **Equitable partitions, quotient Laplacians, and $L$-invariance**: equitable partitions
   (`IsEquitablePartition`, Definition 1), the paper's unsigned quotient Laplacian
   (`quotientLaplacianUnsigned`, Definition 2), the signed quotient Laplacian (`quotientLaplacian`),
   and the intertwining identity $L P_\pi = P_\pi \widehat{L}_\pi$ together with $L$-invariance of
   $\mathrm{im}(P_\pi)$ (Lemma 1).

## Main declarations

- `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.posEdge`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.negEdge`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.absWeight`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.deg`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.laplacian`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.IsUndirected`.
- `Papers.arxiv_2204_00995.charScalarMatrix`,
  `Papers.arxiv_2204_00995.charMatrix`,
  `Papers.arxiv_2204_00995.finrank_range_charMatrix`,
  `Papers.arxiv_2204_00995.parts_card_le`,
  `Papers.arxiv_2204_00995.parts_card_lt_iff_exists_nontrivial`.
- `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.IsEquitablePartition`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.quotientLaplacianUnsigned`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.quotientLaplacian`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.laplacian_mul_charMatrix`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.range_charMatrix_laplacian_invariant`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.quotientLaplacian_eq_unsigned`.

## Source correspondence

- Section 2 (`NO3.tex`, lines 103–132): `MatrixWeightedSignedGraph`, `absWeight`, `deg`,
  `laplacian`, `charMatrix`.
- Section 4, Definition 1 (`NO3.tex`, lines 207–213):
  `MatrixWeightedSignedGraph.IsEquitablePartition`.
- Section 4, Definition 2 (`NO3.tex`, lines 221–233): `MatrixWeightedSignedGraph.cellDegree`,
  `MatrixWeightedSignedGraph.quotientLaplacianUnsigned`.
- Section 4, Lemma 1 (`NO3.tex`, lines 234–240):
  `MatrixWeightedSignedGraph.laplacian_mul_charMatrix`,
  `MatrixWeightedSignedGraph.range_charMatrix_laplacian_invariant`,
  `MatrixWeightedSignedGraph.quotientLaplacian_eq_unsigned`.

## Formalization Notes

- In Lemma 1 (`NO3.tex`, lines 228–240), $L_\pi$ is written with unsigned off-diagonal blocks
  $-d(V_i, V_j) = -\sum_{k \in V_j} |\mathcal{A}_{lk}|$ and diagonal blocks
  $\sum_r d(V_i, V_r)$, which satisfies $L P_\pi = P_\pi L_\pi$ when all edges are positive
  semidefinite and cells have no internal edges (`quotientLaplacian_eq_unsigned`), whereas in
  general signed networks $L P_\pi = P_\pi \widehat{L}_\pi$ holds with the signed quotient
  Laplacian `quotientLaplacian` (whose $(U, W)$ off-diagonal block is
  $-\sum_{t \in W} \mathcal{A}_{rt}$ and diagonal block is
  $\sum_{R \neq U} d(U, R) - 2 \sum_{t \in U \cap N_{r-}} \mathcal{A}_{rt}$),
  leaving $\mathrm{im}(P_\pi)$ unconditionally $L$-invariant.
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2204_00995

section SignedGraph

/-- A matrix-weighted signed graph on finite vertex set `V` with `d × d` symmetric real matrix
weights $\mathcal{A}_{ij}$ that are either positive semidefinite or negative semidefinite. -/
@[ext]
structure MatrixWeightedSignedGraph (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ) where
  /-- The block adjacency matrix $\mathcal{A}_{ij} \in \mathbb{R}^{d \times d}$. -/
  adj : V → V → Matrix (Fin d) (Fin d) ℝ
  /-- Absence of self-loops ($\mathcal{A}_{ii} = 0$). -/
  loopless : ∀ i : V, adj i i = 0
  /-- Symmetry of each matrix edge weight ($\mathcal{A}_{ij}^\top = \mathcal{A}_{ij}$). -/
  symm_block : ∀ i j : V, (adj i j)ᵀ = adj i j
  /-- Signed semidefiniteness dichotomy: each $\mathcal{A}_{ij}$ satisfies
  $\mathcal{A}_{ij} \succeq 0$ or $-\mathcal{A}_{ij} \succeq 0$. -/
  semidef_dichotomy : ∀ i j : V, (adj i j).PosSemidef ∨ (-adj i j).PosSemidef

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

namespace MatrixWeightedSignedGraph

/-- A symmetric matrix that is both positive semidefinite and negative semidefinite is zero. -/
theorem eq_zero_of_posSemidef_of_neg_posSemidef {H : Matrix (Fin d) (Fin d) ℝ}
    (hpos : H.PosSemidef) (hneg : (-H).PosSemidef) : H = 0 := by
  have hquad : ∀ x : Fin d → ℝ, x ⬝ᵥ (H *ᵥ x) = 0 := by
    intro x
    have h1 : 0 ≤ x ⬝ᵥ (H *ᵥ x) := by simpa using hpos.dotProduct_mulVec_nonneg x
    have h2 : 0 ≤ x ⬝ᵥ ((-H) *ᵥ x) := by simpa using hneg.dotProduct_mulVec_nonneg x
    rw [Matrix.neg_mulVec, dotProduct_neg] at h2
    linarith
  have hsymm : Hᵀ = H := hpos.isHermitian.eq
  have hsingle : ∀ k : Fin d, H k k = 0 := by
    intro k
    have hk := hquad (Pi.single k 1)
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hk
  have hbilin : ∀ a b : Fin d, (Pi.single a (1 : ℝ)) ⬝ᵥ (H *ᵥ Pi.single b 1) = H a b := by
    intro a b
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  ext i j
  have hpair := hquad (Pi.single i 1 + Pi.single j 1)
  have hji : H j i = H i j := congrFun (congrFun hsymm i) j
  have hexp :
      (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ (H *ᵥ (Pi.single i 1 + Pi.single j 1)) =
        H i i + H i j + H j i + H j j := by
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      hbilin i i, hbilin j i, hbilin i j, hbilin j j]
    ring
  rw [hexp, hsingle i, hsingle j, hji] at hpair
  have h2 : (2 : ℝ) * H i j = 0 := by linarith
  have hzero : H i j = 0 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
  exact hzero

/-- Positive edge predicate $(j, i) \in E_+$: nonzero positive-semidefinite matrix weight
$\mathcal{A}_{ij} \succeq 0$. -/
def posEdge (G : MatrixWeightedSignedGraph V d) (i j : V) : Prop :=
  G.adj i j ≠ 0 ∧ (G.adj i j).PosSemidef

/-- Definitional unfolding of `posEdge`. -/
theorem posEdge_def (G : MatrixWeightedSignedGraph V d) (i j : V) :
    G.posEdge i j ↔ G.adj i j ≠ 0 ∧ (G.adj i j).PosSemidef := Iff.rfl

/-- Negative edge predicate $(j, i) \in E_-$: nonzero negative-semidefinite matrix weight
$-\mathcal{A}_{ij} \succeq 0$. -/
def negEdge (G : MatrixWeightedSignedGraph V d) (i j : V) : Prop :=
  G.adj i j ≠ 0 ∧ (-G.adj i j).PosSemidef

/-- Definitional unfolding of `negEdge`. -/
theorem negEdge_def (G : MatrixWeightedSignedGraph V d) (i j : V) :
    G.negEdge i j ↔ G.adj i j ≠ 0 ∧ (-G.adj i j).PosSemidef := Iff.rfl

/-- Positive and negative edges are mutually exclusive. -/
theorem not_negEdge_of_posEdge {G : MatrixWeightedSignedGraph V d} {i j : V}
    (hp : G.posEdge i j) : ¬ G.negEdge i j := by
  intro hn
  exact hp.1 (eq_zero_of_posSemidef_of_neg_posSemidef hp.2 hn.2)

/-- Every nonzero matrix edge weight is either positive or negative. -/
theorem posEdge_or_negEdge_of_adj_ne_zero (G : MatrixWeightedSignedGraph V d) {i j : V}
    (hne : G.adj i j ≠ 0) : G.posEdge i j ∨ G.negEdge i j := by
  rcases G.semidef_dichotomy i j with hp | hn
  · exact Or.inl ⟨hne, hp⟩
  · exact Or.inr ⟨hne, hn⟩

/-- Signed matrix modulus $|H| = H$ when $H \succeq 0$ and $|H| = -H$ when $H \preceq 0$. -/
noncomputable def absWeight (H : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := by
  classical
  exact if H.PosSemidef then H else -H

/-- Definitional unfolding of `absWeight`. -/
theorem absWeight_def (H : Matrix (Fin d) (Fin d) ℝ) :
    absWeight H = by classical exact if H.PosSemidef then H else -H := rfl

/-- For positive semidefinite `H`, `absWeight H = H`. -/
@[simp]
theorem absWeight_of_posSemidef {H : Matrix (Fin d) (Fin d) ℝ} (h : H.PosSemidef) :
    absWeight H = H := by
  simp [absWeight_def, h]

/-- For nonzero negative semidefinite `H`, `absWeight H = -H`. -/
theorem absWeight_of_neg_posSemidef {H : Matrix (Fin d) (Fin d) ℝ} (hne : H ≠ 0)
    (h : (-H).PosSemidef) : absWeight H = -H := by
  have hnot : ¬ H.PosSemidef := fun hp ↦ hne (eq_zero_of_posSemidef_of_neg_posSemidef hp h)
  simp [absWeight_def, hnot]

/-- At zero, `absWeight 0 = 0`. -/
@[simp]
theorem absWeight_zero : absWeight (0 : Matrix (Fin d) (Fin d) ℝ) = 0 :=
  absWeight_of_posSemidef Matrix.PosSemidef.zero

/-- On positive edges, `absWeight (G.adj i j) = G.adj i j`. -/
theorem absWeight_adj_of_posEdge {G : MatrixWeightedSignedGraph V d} {i j : V}
    (h : G.posEdge i j) : absWeight (G.adj i j) = G.adj i j :=
  absWeight_of_posSemidef h.2

/-- On negative edges, `absWeight (G.adj i j) = -G.adj i j`. -/
theorem absWeight_adj_of_negEdge {G : MatrixWeightedSignedGraph V d} {i j : V}
    (h : G.negEdge i j) : absWeight (G.adj i j) = -G.adj i j :=
  absWeight_of_neg_posSemidef h.1 h.2

/-- For every edge weight of `G`, `absWeight (G.adj i j)` is positive semidefinite. -/
theorem posSemidef_absWeight_adj (G : MatrixWeightedSignedGraph V d) (i j : V) :
    (absWeight (G.adj i j)).PosSemidef := by
  rcases G.semidef_dichotomy i j with hp | hn
  · rwa [absWeight_of_posSemidef hp]
  · by_cases h0 : G.adj i j = 0
    · simp [h0, Matrix.PosSemidef.zero]
    · rwa [absWeight_of_neg_posSemidef h0 hn]

/-- For every edge weight of `G`, `absWeight (G.adj i j)` is symmetric. -/
theorem transpose_absWeight_adj (G : MatrixWeightedSignedGraph V d) (i j : V) :
    (absWeight (G.adj i j))ᵀ = absWeight (G.adj i j) :=
  (G.posSemidef_absWeight_adj i j).isHermitian.eq

/-- Matrix degree $d_i = \sum_{j \in V} |\mathcal{A}_{ij}|$ of vertex `i`. -/
noncomputable def deg (G : MatrixWeightedSignedGraph V d) (i : V) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ j : V, absWeight (G.adj i j)

/-- Definitional unfolding of `deg`. -/
theorem deg_def (G : MatrixWeightedSignedGraph V d) (i : V) :
    G.deg i = ∑ j : V, absWeight (G.adj i j) := rfl

/-- Each vertex degree matrix `G.deg i` is symmetric. -/
theorem transpose_deg (G : MatrixWeightedSignedGraph V d) (i : V) :
    (G.deg i)ᵀ = G.deg i := by
  simp only [deg_def, Matrix.transpose_sum, G.transpose_absWeight_adj]

/-- Block Laplacian matrix $L = D - \mathcal{A}$ in $\mathbb{R}^{|V|d \times |V|d}$, with $(i, i)$
block $d_i$ and $(i, j)$ block $-\mathcal{A}_{ij}$ for $i \neq j$. -/
noncomputable def laplacianBlock (G : MatrixWeightedSignedGraph V d) :
    Matrix V V (Matrix (Fin d) (Fin d) ℝ) :=
  Matrix.of fun i j ↦ if i = j then G.deg i else -G.adj i j

/-- Definitional unfolding of `laplacianBlock`. -/
theorem laplacianBlock_def (G : MatrixWeightedSignedGraph V d) :
    G.laplacianBlock = Matrix.of fun i j ↦ if i = j then G.deg i else -G.adj i j := rfl

/-- Entrywise evaluation of `laplacianBlock`. -/
@[simp]
theorem laplacianBlock_apply (G : MatrixWeightedSignedGraph V d) (i j : V) :
    G.laplacianBlock i j = if i = j then G.deg i else -G.adj i j := rfl

/-- Flattened Laplacian matrix $L \in \mathbb{R}^{(V \times \mathrm{Fin}\, d) \times
(V \times \mathrm{Fin}\, d)}$. -/
noncomputable def laplacian (G : MatrixWeightedSignedGraph V d) :
    Matrix (V × Fin d) (V × Fin d) ℝ :=
  Matrix.comp V V (Fin d) (Fin d) ℝ G.laplacianBlock

/-- Definitional unfolding of `laplacian`. -/
theorem laplacian_def (G : MatrixWeightedSignedGraph V d) :
    G.laplacian = Matrix.comp V V (Fin d) (Fin d) ℝ G.laplacianBlock := rfl

/-- Entrywise evaluation of `laplacian`. -/
@[simp]
theorem laplacian_apply (G : MatrixWeightedSignedGraph V d) (i j : V) (α β : Fin d) :
    G.laplacian (i, α) (j, β) = (if i = j then G.deg i else -G.adj i j) α β := rfl

/-- Predicate stating that `G` is undirected ($\mathcal{A}_{ji} = \mathcal{A}_{ij}$). -/
def IsUndirected (G : MatrixWeightedSignedGraph V d) : Prop :=
  ∀ i j : V, G.adj j i = G.adj i j

/-- Definitional unfolding of `IsUndirected`. -/
theorem isUndirected_def (G : MatrixWeightedSignedGraph V d) :
    G.IsUndirected ↔ ∀ i j : V, G.adj j i = G.adj i j := Iff.rfl

/-- For an undirected matrix-weighted signed graph, the Laplacian matrix $L$ is symmetric. -/
theorem laplacian_transpose_of_isUndirected {G : MatrixWeightedSignedGraph V d}
    (hundir : G.IsUndirected) : G.laplacianᵀ = G.laplacian := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp only [Matrix.transpose_apply, laplacian_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    exact congrFun (congrFun (G.transpose_deg i) α) β
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, Matrix.neg_apply]
    have hblock : (G.adj j i)ᵀ = G.adj i j := by
      calc
        (G.adj j i)ᵀ = (G.adj i j)ᵀ := by rw [hundir j i]
        _ = G.adj i j := G.symm_block i j
    exact congrArg Neg.neg (congrFun (congrFun hblock α) β)

end MatrixWeightedSignedGraph

end SignedGraph

section PartitionsAndCharMatrix

section CellPredicates

variable {V : Type*}

/-- A cell `U : Finset V` is trivial if it is a singleton (`U.card = 1`). -/
def IsTrivialCell (U : Finset V) : Prop := U.card = 1

/-- Definitional unfolding of `IsTrivialCell`. -/
theorem isTrivialCell_def (U : Finset V) : IsTrivialCell U ↔ U.card = 1 := Iff.rfl

/-- A cell `U : Finset V` is nontrivial if it contains at least two vertices (`1 < U.card`). -/
def IsNontrivialCell (U : Finset V) : Prop := 1 < U.card

/-- Definitional unfolding of `IsNontrivialCell`. -/
theorem isNontrivialCell_def (U : Finset V) : IsNontrivialCell U ↔ 1 < U.card := Iff.rfl

end CellPredicates

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every part of a `Finpartition` of `Finset.univ` is nonempty. -/
theorem nonempty_of_mem_parts {π : Finpartition (Finset.univ : Finset V)} {U : Finset V}
    (hU : U ∈ π.parts) : U.Nonempty :=
  π.nonempty_of_mem_parts hU

/-- The sum of the cardinalities of the parts of `π` equals `Fintype.card V`. -/
theorem sum_card_parts (π : Finpartition (Finset.univ : Finset V)) :
    ∑ U ∈ π.parts, U.card = Fintype.card V := by
  have hdisj : (π.parts : Set (Finset V)).PairwiseDisjoint id := π.supIndep.pairwiseDisjoint
  have hbi := Finset.card_biUnion hdisj
  have hsup : π.parts.biUnion id = Finset.univ := by
    rw [← Finset.sup_eq_biUnion, π.sup_parts]
  rw [hsup, Finset.card_univ] at hbi
  exact hbi.symm

/-- The number of cells of `π` is at most `Fintype.card V`. -/
theorem parts_card_le (π : Finpartition (Finset.univ : Finset V)) :
    π.parts.card ≤ Fintype.card V := by
  calc
    π.parts.card = ∑ _U ∈ π.parts, 1 := by simp
    _ ≤ ∑ U ∈ π.parts, U.card := Finset.sum_le_sum fun U hU ↦ (nonempty_of_mem_parts hU).card_pos
    _ = Fintype.card V := sum_card_parts π

/-- All cells of `π` are trivial if and only if `π.parts.card = Fintype.card V`. -/
theorem forall_isTrivialCell_iff_parts_card_eq (π : Finpartition (Finset.univ : Finset V)) :
    (∀ U ∈ π.parts, IsTrivialCell U) ↔ π.parts.card = Fintype.card V := by
  rw [← sum_card_parts π]
  constructor
  · intro h
    calc
      π.parts.card = ∑ _U ∈ π.parts, 1 := by simp
      _ = ∑ U ∈ π.parts, U.card := Finset.sum_congr rfl fun U hU ↦ (h U hU).symm
  · intro h U hU
    have hle : ∀ W ∈ π.parts, 1 ≤ W.card := fun W hW ↦ (nonempty_of_mem_parts hW).card_pos
    have hsum : ∑ _W ∈ π.parts, 1 = ∑ W ∈ π.parts, W.card := by simpa using h
    exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum U hU).symm

/-- `π` has strictly fewer than `Fintype.card V` cells if and only if it contains a nontrivial
cell. -/
theorem parts_card_lt_iff_exists_nontrivial (π : Finpartition (Finset.univ : Finset V)) :
    π.parts.card < Fintype.card V ↔ ∃ U ∈ π.parts, IsNontrivialCell U := by
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    have htriv : ∀ U ∈ π.parts, IsTrivialCell U := by
      intro U hU
      have h1 : 1 ≤ U.card := (nonempty_of_mem_parts hU).card_pos
      have h2 : U.card ≤ 1 := by simpa [IsNontrivialCell] using hno U hU
      exact Nat.le_antisymm h2 h1
    exact Nat.ne_of_lt hlt ((forall_isTrivialCell_iff_parts_card_eq π).mp htriv)
  · rintro ⟨U, hU, hgt⟩
    have hle : ∀ W ∈ π.parts, 1 ≤ W.card := fun W hW ↦ (nonempty_of_mem_parts hW).card_pos
    have hlt_sum : ∑ _W ∈ π.parts, 1 < ∑ W ∈ π.parts, W.card :=
      Finset.sum_lt_sum hle ⟨U, hU, hgt⟩
    simpa [sum_card_parts π] using hlt_sum

/-- Scalar characteristic matrix of a partition `π`: entry `(i, U)` is `1` if `i ∈ U` and `0`
otherwise. -/
def charScalarMatrix (π : Finpartition (Finset.univ : Finset V)) :
    Matrix V ↥π.parts ℝ :=
  Matrix.of fun i U ↦ if i ∈ U.1 then 1 else 0

/-- Definitional unfolding of `charScalarMatrix`. -/
theorem charScalarMatrix_def (π : Finpartition (Finset.univ : Finset V)) :
    charScalarMatrix π = Matrix.of fun i U ↦ if i ∈ U.1 then 1 else 0 := rfl

/-- Entrywise evaluation of `charScalarMatrix`. -/
@[simp]
theorem charScalarMatrix_apply (π : Finpartition (Finset.univ : Finset V)) (i : V)
    (U : ↥π.parts) :
    charScalarMatrix π i U = if i ∈ U.1 then 1 else 0 := rfl

/-- Block characteristic matrix $P_\pi = P_{\mathrm{scalar}} \otimes I_d$ of a partition `π`. -/
def charMatrix (π : Finpartition (Finset.univ : Finset V)) (d : ℕ) :
    Matrix (V × Fin d) (↥π.parts × Fin d) ℝ :=
  charScalarMatrix π ⊗ₖ 1

/-- Definitional unfolding of `charMatrix`. -/
theorem charMatrix_def (π : Finpartition (Finset.univ : Finset V)) (d : ℕ) :
    charMatrix π d = charScalarMatrix π ⊗ₖ 1 := rfl

/-- Entrywise evaluation of `charMatrix`. -/
@[simp]
theorem charMatrix_apply (π : Finpartition (Finset.univ : Finset V)) (d : ℕ)
    (i : V) (α : Fin d) (U : ↥π.parts) (β : Fin d) :
    charMatrix π d (i, α) (U, β) =
      (if i ∈ U.1 then (1 : Matrix (Fin d) (Fin d) ℝ) else 0) α β := by
  simp only [charMatrix_def, Matrix.kronecker_apply, charScalarMatrix_apply]
  split_ifs <;> simp

/-- Multiplication by `charMatrix π d` is injective on vectors. -/
theorem charMatrix_mulVec_injective (π : Finpartition (Finset.univ : Finset V)) (d : ℕ) :
    Function.Injective (charMatrix π d).mulVec := by
  change Function.Injective (charMatrix π d).mulVecLin
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  ext ⟨U, α⟩
  obtain ⟨i, hi⟩ := nonempty_of_mem_parts U.2
  have hrow := congrFun hv (i, α)
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    charMatrix_apply, Pi.zero_apply] at hrow
  rw [Finset.sum_eq_single U] at hrow
  · simp only [hi, ↓reduceIte, Matrix.one_apply] at hrow
    rw [Finset.sum_eq_single α] at hrow
    · simpa using hrow
    · intro β _ hβα
      simp [Ne.symm hβα]
    · intro hα
      exact False.elim (hα (Finset.mem_univ _))
  · intro W _ hWU
    have hdisj : Disjoint W.1 U.1 := π.disjoint W.2 U.2 (Subtype.coe_ne_coe.mpr hWU)
    have hiW : i ∉ W.1 := Finset.disjoint_right.mp hdisj hi
    simp [hiW]
  · intro hU
    exact False.elim (hU (Finset.mem_univ _))

/-- The column space $\mathrm{im}(P_\pi)$ has dimension $\mathrm{card}(\pi) \cdot d$. -/
theorem finrank_range_charMatrix (π : Finpartition (Finset.univ : Finset V)) (d : ℕ) :
    Module.finrank ℝ (LinearMap.range (charMatrix π d).mulVecLin) = π.parts.card * d := by
  have hinj : Function.Injective (charMatrix π d).mulVecLin := charMatrix_mulVec_injective π d
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]

end PartitionsAndCharMatrix

section EquitablePartitionAndQuotient

/-- The discrete partition of `Finset.univ` into singleton cells `{v}`. -/
def discretePartition (V : Type*) [Fintype V] [DecidableEq V] :
    Finpartition (Finset.univ : Finset V) where
  parts := Finset.univ.image singleton
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_image] at hA hB
    obtain ⟨a, _, rfl⟩ := hA
    obtain ⟨b, _, rfl⟩ := hB
    change Disjoint ({a} : Finset V) {b}
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [Finset.mem_singleton] at hxA hxB
    exact hAB (congrArg singleton (hxA.symm.trans hxB))
  sup_parts := by
    ext x
    simp
  bot_notMem := by
    rw [Finset.bot_eq_empty]
    simp

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

namespace MatrixWeightedSignedGraph

/-- Definition 1: `π` is an equitable partition (EP) of the matrix-weighted signed graph `G` if
for all cells $U, W \in \pi$ and all $r, s \in U$, the positive-edge weight sums and negative-edge
weight sums from $r$ and $s$ into $W$ coincide. -/
def IsEquitablePartition (G : MatrixWeightedSignedGraph V d)
    (π : Finpartition (Finset.univ : Finset V)) : Prop := by
  classical
  exact ∀ U ∈ π.parts, ∀ W ∈ π.parts, ∀ r ∈ U, ∀ s ∈ U,
    (∑ t ∈ W with G.posEdge r t, G.adj r t) =
      (∑ t ∈ W with G.posEdge s t, G.adj s t) ∧
    (∑ t ∈ W with G.negEdge r t, G.adj r t) =
      (∑ t ∈ W with G.negEdge s t, G.adj s t)

/-- Definitional unfolding of `IsEquitablePartition`. -/
theorem isEquitablePartition_def (G : MatrixWeightedSignedGraph V d)
    (π : Finpartition (Finset.univ : Finset V)) :
    G.IsEquitablePartition π ↔ by
      classical
      exact ∀ U ∈ π.parts, ∀ W ∈ π.parts, ∀ r ∈ U, ∀ s ∈ U,
        (∑ t ∈ W with G.posEdge r t, G.adj r t) =
          (∑ t ∈ W with G.posEdge s t, G.adj s t) ∧
        (∑ t ∈ W with G.negEdge r t, G.adj r t) =
          (∑ t ∈ W with G.negEdge s t, G.adj s t) := Iff.rfl

/-- Every discrete partition is equitable on any matrix-weighted signed graph. -/
theorem isEquitablePartition_discrete (G : MatrixWeightedSignedGraph V d) :
    G.IsEquitablePartition (discretePartition V) := by
  intro U hU _ _ r hr s hs
  change U ∈ Finset.univ.image singleton at hU
  rw [Finset.mem_image] at hU
  obtain ⟨v, _, rfl⟩ := hU
  simp only [Finset.mem_singleton] at hr hs
  subst hr hs
  exact ⟨rfl, rfl⟩

/-- Decomposition of the net cell weight sum $\sum_{t \in W} \mathcal{A}_{rt}$ into positive and
negative edge sums. -/
theorem sum_adj_eq_pos_add_neg (G : MatrixWeightedSignedGraph V d) (r : V) (W : Finset V) :
    ∑ t ∈ W, G.adj r t = by
      classical
      exact (∑ t ∈ W with G.posEdge r t, G.adj r t) +
        (∑ t ∈ W with G.negEdge r t, G.adj r t) := by
  classical
  have h1 :
      (∑ t ∈ W with G.posEdge r t, G.adj r t) =
        ∑ t ∈ W, if G.posEdge r t then G.adj r t else 0 := by
    rw [Finset.sum_filter]
  have h2 :
      (∑ t ∈ W with G.negEdge r t, G.adj r t) =
        ∑ t ∈ W, if G.negEdge r t then G.adj r t else 0 := by
    rw [Finset.sum_filter]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h0 : G.adj r t = 0
  · simp [posEdge, negEdge, h0]
  · rcases G.posEdge_or_negEdge_of_adj_ne_zero h0 with hp | hn
    · have hnn : ¬ G.negEdge r t := not_negEdge_of_posEdge hp
      simp [hp, hnn]
    · have hnp : ¬ G.posEdge r t := fun hp ↦ not_negEdge_of_posEdge hp hn
      simp [hn, hnp]

/-- Decomposition of the unsigned cell weight sum $\sum_{t \in W} |\mathcal{A}_{rt}|$ into
positive minus negative edge sums. -/
theorem sum_absWeight_eq_pos_sub_neg (G : MatrixWeightedSignedGraph V d) (r : V) (W : Finset V) :
    ∑ t ∈ W, absWeight (G.adj r t) = by
      classical
      exact (∑ t ∈ W with G.posEdge r t, G.adj r t) -
        (∑ t ∈ W with G.negEdge r t, G.adj r t) := by
  classical
  have h1 :
      (∑ t ∈ W with G.posEdge r t, G.adj r t) =
        ∑ t ∈ W, if G.posEdge r t then G.adj r t else 0 := by
    rw [Finset.sum_filter]
  have h2 :
      (∑ t ∈ W with G.negEdge r t, G.adj r t) =
        ∑ t ∈ W, if G.negEdge r t then G.adj r t else 0 := by
    rw [Finset.sum_filter]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h0 : G.adj r t = 0
  · simp [posEdge, negEdge, h0]
  · rcases G.posEdge_or_negEdge_of_adj_ne_zero h0 with hp | hn
    · have hnn : ¬ G.negEdge r t := not_negEdge_of_posEdge hp
      simp [hp, hnn, absWeight_adj_of_posEdge hp]
    · have hnp : ¬ G.posEdge r t := fun hp ↦ not_negEdge_of_posEdge hp hn
      simp [hn, hnp, absWeight_adj_of_negEdge hn]

/-- Under an equitable partition, the unsigned cell weight sum $\sum_{t \in W} |\mathcal{A}_{rt}|$
is independent of the choice of $r \in U$. -/
theorem IsEquitablePartition.sum_absWeight_eq {G : MatrixWeightedSignedGraph V d}
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsEquitablePartition π)
    {U W : Finset V} (hU : U ∈ π.parts) (hW : W ∈ π.parts) {r s : V} (hr : r ∈ U) (hs : s ∈ U) :
    ∑ t ∈ W, absWeight (G.adj r t) = ∑ t ∈ W, absWeight (G.adj s t) := by
  classical
  rw [G.sum_absWeight_eq_pos_sub_neg r W, G.sum_absWeight_eq_pos_sub_neg s W]
  obtain ⟨hp, hn⟩ := hπ U hU W hW r hr s hs
  rw [hp, hn]

/-- Under an equitable partition, the net cell weight sum $\sum_{t \in W} \mathcal{A}_{rt}$
is independent of the choice of $r \in U$. -/
theorem IsEquitablePartition.sum_adj_eq {G : MatrixWeightedSignedGraph V d}
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsEquitablePartition π)
    {U W : Finset V} (hU : U ∈ π.parts) (hW : W ∈ π.parts) {r s : V} (hr : r ∈ U) (hs : s ∈ U) :
    ∑ t ∈ W, G.adj r t = ∑ t ∈ W, G.adj s t := by
  classical
  rw [G.sum_adj_eq_pos_add_neg r W, G.sum_adj_eq_pos_add_neg s W]
  obtain ⟨hp, hn⟩ := hπ U hU W hW r hr s hs
  rw [hp, hn]

/-- Chosen representative vertex of a cell `U : ↥π.parts`. -/
noncomputable def cellRep {π : Finpartition (Finset.univ : Finset V)} (U : ↥π.parts) : V :=
  (nonempty_of_mem_parts U.2).choose

/-- `cellRep U` belongs to `U.1`. -/
theorem cellRep_mem {π : Finpartition (Finset.univ : Finset V)} (U : ↥π.parts) :
    cellRep U ∈ U.1 :=
  (nonempty_of_mem_parts U.2).choose_spec

/-- Cell degree weight $d(U, W) = \sum_{t \in W} |\mathcal{A}_{r t}|$ evaluated at
$r = \mathrm{cellRep}(U)$. -/
noncomputable def cellDegree (G : MatrixWeightedSignedGraph V d)
    {π : Finpartition (Finset.univ : Finset V)} (U W : ↥π.parts) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ t ∈ W.1, absWeight (G.adj (cellRep U) t)

/-- Definitional unfolding of `cellDegree`. -/
theorem cellDegree_def (G : MatrixWeightedSignedGraph V d)
    {π : Finpartition (Finset.univ : Finset V)} (U W : ↥π.parts) :
    G.cellDegree U W = ∑ t ∈ W.1, absWeight (G.adj (cellRep U) t) := rfl

/-- Under an equitable partition, `G.cellDegree U W` equals $\sum_{t \in W} |\mathcal{A}_{it}|$ for
every $i \in U$. -/
theorem IsEquitablePartition.cellDegree_eq_sum {G : MatrixWeightedSignedGraph V d}
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsEquitablePartition π)
    (U W : ↥π.parts) {i : V} (hi : i ∈ U.1) :
    G.cellDegree U W = ∑ t ∈ W.1, absWeight (G.adj i t) :=
  hπ.sum_absWeight_eq U.2 W.2 (cellRep_mem U) hi

/-- Net cell weight $w(U, W) = \sum_{t \in W} \mathcal{A}_{r t}$ evaluated at
$r = \mathrm{cellRep}(U)$. -/
noncomputable def cellNetWeight (G : MatrixWeightedSignedGraph V d)
    {π : Finpartition (Finset.univ : Finset V)} (U W : ↥π.parts) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ t ∈ W.1, G.adj (cellRep U) t

/-- Definitional unfolding of `cellNetWeight`. -/
theorem cellNetWeight_def (G : MatrixWeightedSignedGraph V d)
    {π : Finpartition (Finset.univ : Finset V)} (U W : ↥π.parts) :
    G.cellNetWeight U W = ∑ t ∈ W.1, G.adj (cellRep U) t := rfl

/-- Under an equitable partition, `G.cellNetWeight U W` equals $\sum_{t \in W} \mathcal{A}_{it}$
for every $i \in U$. -/
theorem IsEquitablePartition.cellNetWeight_eq_sum {G : MatrixWeightedSignedGraph V d}
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsEquitablePartition π)
    (U W : ↥π.parts) {i : V} (hi : i ∈ U.1) :
    G.cellNetWeight U W = ∑ t ∈ W.1, G.adj i t :=
  hπ.sum_adj_eq U.2 W.2 (cellRep_mem U) hi

/-- Negative cell weight $w^-(U, W) = \sum_{t \in W \cap N_{r-}} \mathcal{A}_{rt}$ evaluated at
$r = \mathrm{cellRep}(U)$. -/
noncomputable def cellNegWeight (G : MatrixWeightedSignedGraph V d)
    {π : Finpartition (Finset.univ : Finset V)} (U W : ↥π.parts) :
    Matrix (Fin d) (Fin d) ℝ := by
  classical
  exact ∑ t ∈ W.1 with G.negEdge (cellRep U) t, G.adj (cellRep U) t

/-- Definitional unfolding of `cellNegWeight`. -/
theorem cellNegWeight_def (G : MatrixWeightedSignedGraph V d)
    {π : Finpartition (Finset.univ : Finset V)} (U W : ↥π.parts) :
    G.cellNegWeight U W = by
      classical
      exact ∑ t ∈ W.1 with G.negEdge (cellRep U) t, G.adj (cellRep U) t := rfl

/-- Under an equitable partition, `G.cellNegWeight U W` equals the negative-edge sum from any
$i \in U$. -/
theorem IsEquitablePartition.cellNegWeight_eq_sum {G : MatrixWeightedSignedGraph V d}
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsEquitablePartition π)
    (U W : ↥π.parts) {i : V} (hi : i ∈ U.1) :
    G.cellNegWeight U W = by
      classical
      exact ∑ t ∈ W.1 with G.negEdge i t, G.adj i t := by
  classical
  simpa [cellNegWeight_def] using
    (hπ U.1 U.2 W.1 W.2 (cellRep U) (cellRep_mem U) i hi).2

/-- Block form of the paper's unsigned quotient Laplacian $L_\pi$ (Definition 2). -/
noncomputable def quotientLaplacianUnsignedBlock (G : MatrixWeightedSignedGraph V d)
    (π : Finpartition (Finset.univ : Finset V)) :
    Matrix ↥π.parts ↥π.parts (Matrix (Fin d) (Fin d) ℝ) :=
  Matrix.of fun U W ↦
    if U = W then ∑ R : ↥π.parts, G.cellDegree U R else -G.cellDegree U W

/-- Definitional unfolding of `quotientLaplacianUnsignedBlock`. -/
theorem quotientLaplacianUnsignedBlock_def (G : MatrixWeightedSignedGraph V d)
    (π : Finpartition (Finset.univ : Finset V)) :
    G.quotientLaplacianUnsignedBlock π =
      Matrix.of fun U W ↦
        if U = W then ∑ R : ↥π.parts, G.cellDegree U R else -G.cellDegree U W := rfl

/-- The paper's unsigned quotient Laplacian $L_\pi$ (Definition 2) in $\mathbb{R}^{|\pi|d \times
|\pi|d}$. -/
noncomputable def quotientLaplacianUnsigned (G : MatrixWeightedSignedGraph V d)
    (π : Finpartition (Finset.univ : Finset V)) :
    Matrix (↥π.parts × Fin d) (↥π.parts × Fin d) ℝ :=
  Matrix.comp ↥π.parts ↥π.parts (Fin d) (Fin d) ℝ (G.quotientLaplacianUnsignedBlock π)

/-- Definitional unfolding of `quotientLaplacianUnsigned`. -/
theorem quotientLaplacianUnsigned_def (G : MatrixWeightedSignedGraph V d)
    (π : Finpartition (Finset.univ : Finset V)) :
    G.quotientLaplacianUnsigned π =
      Matrix.comp ↥π.parts ↥π.parts (Fin d) (Fin d) ℝ
        (G.quotientLaplacianUnsignedBlock π) := rfl

/-- Block form of the signed quotient Laplacian $\widehat{L}_\pi$, whose $(U, W)$ entry is
$-\sum_{t \in W} \mathcal{A}_{rt}$ for $U \neq W$ and
$\sum_{R \neq U} d(U, R) - 2 \sum_{t \in U \cap N_{r-}} \mathcal{A}_{rt}$ for $U = W$. -/
noncomputable def quotientLaplacianBlock (G : MatrixWeightedSignedGraph V d)
    (π : Finpartition (Finset.univ : Finset V)) :
    Matrix ↥π.parts ↥π.parts (Matrix (Fin d) (Fin d) ℝ) :=
  Matrix.of fun U W ↦
    if U = W then
      (∑ R : ↥π.parts, if R ≠ U then G.cellDegree U R else 0) - (2 : ℝ) • G.cellNegWeight U U
    else
      -G.cellNetWeight U W

/-- Definitional unfolding of `quotientLaplacianBlock`. -/
theorem quotientLaplacianBlock_def (G : MatrixWeightedSignedGraph V d)
    (π : Finpartition (Finset.univ : Finset V)) :
    G.quotientLaplacianBlock π =
      Matrix.of fun U W ↦
        if U = W then
          (∑ R : ↥π.parts, if R ≠ U then G.cellDegree U R else 0) -
            (2 : ℝ) • G.cellNegWeight U U
        else
          -G.cellNetWeight U W := rfl

/-- Entrywise block evaluation of `quotientLaplacianBlock`. -/
@[simp]
theorem quotientLaplacianBlock_apply (G : MatrixWeightedSignedGraph V d)
    (π : Finpartition (Finset.univ : Finset V)) (U W : ↥π.parts) :
    G.quotientLaplacianBlock π U W =
      if U = W then
        (∑ R : ↥π.parts, if R ≠ U then G.cellDegree U R else 0) - (2 : ℝ) • G.cellNegWeight U U
      else
        -G.cellNetWeight U W := rfl

/-- The signed quotient Laplacian $\widehat{L}_\pi \in \mathbb{R}^{|\pi|d \times |\pi|d}$. -/
noncomputable def quotientLaplacian (G : MatrixWeightedSignedGraph V d)
    (π : Finpartition (Finset.univ : Finset V)) :
    Matrix (↥π.parts × Fin d) (↥π.parts × Fin d) ℝ :=
  Matrix.comp ↥π.parts ↥π.parts (Fin d) (Fin d) ℝ (G.quotientLaplacianBlock π)

/-- Definitional unfolding of `quotientLaplacian`. -/
theorem quotientLaplacian_def (G : MatrixWeightedSignedGraph V d)
    (π : Finpartition (Finset.univ : Finset V)) :
    G.quotientLaplacian π =
      Matrix.comp ↥π.parts ↥π.parts (Fin d) (Fin d) ℝ (G.quotientLaplacianBlock π) := rfl

/-- Entrywise evaluation of `quotientLaplacian`. -/
@[simp]
theorem quotientLaplacian_apply (G : MatrixWeightedSignedGraph V d)
    (π : Finpartition (Finset.univ : Finset V)) (U W : ↥π.parts) (α β : Fin d) :
    G.quotientLaplacian π (U, α) (W, β) = G.quotientLaplacianBlock π U W α β := rfl

/-- Partitioning a sum over `V` across the cells of `π : Finpartition (Finset.univ : Finset V)`. -/
theorem sum_univ_eq_sum_parts {M : Type*} [AddCommMonoid M]
    (π : Finpartition (Finset.univ : Finset V)) (f : V → M) :
    ∑ j : V, f j = ∑ R : ↥π.parts, ∑ t ∈ R.1, f t := by
  have hdisj : (π.parts : Set (Finset V)).PairwiseDisjoint id := π.supIndep.pairwiseDisjoint
  have hbi := Finset.sum_biUnion hdisj (f := f)
  have hsup : π.parts.biUnion id = Finset.univ := by
    rw [← Finset.sup_eq_biUnion, π.sup_parts]
  rw [hsup] at hbi
  rw [hbi]
  exact (Finset.sum_coe_sort π.parts fun R ↦ ∑ t ∈ R, f t).symm

private lemma matrix_sum_apply {ι m n R : Type*} [AddCommMonoid R]
    (s : Finset ι) (f : ι → Matrix m n R) (a : m) (b : n) :
    (∑ i ∈ s, f i) a b = ∑ i ∈ s, f i a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx _ => simp [Finset.sum_insert hx]

/-- **Lemma 1 (Signed Intertwining Identity).** For any equitable partition `π` of a
matrix-weighted signed graph `G`, $L P_\pi = P_\pi \widehat{L}_\pi$. -/
theorem laplacian_mul_charMatrix {G : MatrixWeightedSignedGraph V d}
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsEquitablePartition π) :
    G.laplacian * charMatrix π d = charMatrix π d * G.quotientLaplacian π := by
  ext ⟨i, α⟩ ⟨W, β⟩
  let U : ↥π.parts := ⟨π.part i, π.part_mem.mpr (Finset.mem_univ i)⟩
  have hiU : i ∈ U.1 := π.mem_part_self.mpr (Finset.mem_univ i)
  have hLHS :
      (G.laplacian * charMatrix π d) (i, α) (W, β) =
        (∑ j ∈ W.1, G.laplacianBlock i j) α β := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, laplacian_apply, charMatrix_apply]
    have hinner :
        ∀ j : V, (∑ γ : Fin d, (G.laplacianBlock i j) α γ *
          (if j ∈ W.1 then (1 : Matrix (Fin d) (Fin d) ℝ) else 0) γ β) =
          if j ∈ W.1 then G.laplacianBlock i j α β else 0 := by
      intro j
      by_cases hj : j ∈ W.1
      · simp only [hj, ↓reduceIte, Matrix.one_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single β]
        · simp
        · intro γ _ hγ
          simp [hγ]
        · intro hβ
          exact False.elim (hβ (Finset.mem_univ _))
      · simp [hj]
    rw [Finset.sum_congr rfl fun j _ ↦ by simpa [laplacianBlock_apply] using hinner j,
      ← Finset.sum_filter, matrix_sum_apply]
    simp [laplacianBlock_apply]
  have hRHS :
      (charMatrix π d * G.quotientLaplacian π) (i, α) (W, β) =
        G.quotientLaplacianBlock π U W α β := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, charMatrix_apply, quotientLaplacian_apply]
    rw [Finset.sum_eq_single U]
    · simp only [hiU, ↓reduceIte, Matrix.one_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single α]
      · simp
      · intro γ _ hγ
        simp [Ne.symm hγ]
      · intro hα
        exact False.elim (hα (Finset.mem_univ _))
    · intro R _ hRU
      have hdisj : Disjoint R.1 U.1 := π.disjoint R.2 U.2 (Subtype.coe_ne_coe.mpr hRU)
      have hiR : i ∉ R.1 := Finset.disjoint_right.mp hdisj hiU
      simp [hiR]
    · intro hU_mem
      exact False.elim (hU_mem (Finset.mem_univ _))
  rw [hLHS, hRHS]
  by_cases hUW : U = W
  · subst hUW
    simp only [quotientLaplacianBlock_apply, ↓reduceIte]
    have hsplit :
        (∑ j ∈ U.1, G.laplacianBlock i j) =
          G.deg i - ∑ j ∈ U.1, G.adj i j := by
      rw [← Finset.sum_erase_add _ _ hiU]
      have hself : G.laplacianBlock i i = G.deg i := by simp
      have herase :
          ∑ j ∈ U.1.erase i, G.laplacianBlock i j = -∑ j ∈ U.1.erase i, G.adj i j := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
        simp [laplacianBlock_apply, hji]
      rw [hself, herase, ← Finset.sum_erase_add _ _ hiU, G.loopless i, add_zero]
      abel
    have hdeg_split :
        G.deg i = (∑ R : ↥π.parts, if R ≠ U then G.cellDegree U R else 0) +
          ∑ j ∈ U.1, absWeight (G.adj i j) := by
      rw [G.deg_def, sum_univ_eq_sum_parts π, ← Finset.add_sum_erase _ _ (Finset.mem_univ U)]
      rw [add_comm]
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext R; simp) fun R _ ↦ ?_
      exact (hπ.cellDegree_eq_sum U R hiU).symm
    have hdiag_diff :
        (∑ j ∈ U.1, absWeight (G.adj i j)) - (∑ j ∈ U.1, G.adj i j) =
          -(2 : ℝ) • G.cellNegWeight U U := by
      rw [G.sum_absWeight_eq_pos_sub_neg i U.1, G.sum_adj_eq_pos_add_neg i U.1,
        hπ.cellNegWeight_eq_sum U U hiU]
      module
    rw [hsplit, hdeg_split, add_sub_assoc, hdiag_diff, neg_smul, sub_eq_add_neg]
  · have hiW : i ∉ W.1 := by
      have hdisj : Disjoint U.1 W.1 := π.disjoint U.2 W.2 (Subtype.coe_ne_coe.mpr hUW)
      exact Finset.disjoint_left.mp hdisj hiU
    have hsum : (∑ j ∈ W.1, G.laplacianBlock i j) = -∑ j ∈ W.1, G.adj i j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := fun h ↦ hiW (h ▸ hj)
      simp [laplacianBlock_apply, hij]
    rw [hsum]
    simp [quotientLaplacianBlock_apply, hUW, hπ.cellNetWeight_eq_sum U W hiU]

/-- **Lemma 1 ($\mathrm{im}(P_\pi)$ Invariance).** For any equitable partition `π` of `G`,
the column space $\mathrm{im}(P_\pi)$ is $L$-invariant. -/
theorem range_charMatrix_laplacian_invariant {G : MatrixWeightedSignedGraph V d}
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsEquitablePartition π) :
    ∀ v ∈ LinearMap.range (charMatrix π d).mulVecLin,
      G.laplacian *ᵥ v ∈ LinearMap.range (charMatrix π d).mulVecLin := by
  rintro _ ⟨w, rfl⟩
  refine ⟨G.quotientLaplacian π *ᵥ w, ?_⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, G.laplacian_mul_charMatrix hπ]

/-- When `G` has no negative edges and no intra-cell edges, the signed quotient Laplacian agrees
with the paper's unsigned quotient Laplacian (`L P_π = P_π L_π`). -/
theorem quotientLaplacian_eq_unsigned {G : MatrixWeightedSignedGraph V d}
    {π : Finpartition (Finset.univ : Finset V)}
    (hpos : ∀ i j : V, ¬ G.negEdge i j)
    (hindep : ∀ U ∈ π.parts, ∀ i ∈ U, ∀ j ∈ U, G.adj i j = 0) :
    G.quotientLaplacian π = G.quotientLaplacianUnsigned π := by
  classical
  ext ⟨U, α⟩ ⟨W, β⟩
  simp only [quotientLaplacian_apply, quotientLaplacianUnsigned_def, Matrix.comp_apply,
    quotientLaplacianBlock_apply, quotientLaplacianUnsignedBlock_def, Matrix.of_apply]
  by_cases hUW : U = W
  · subst hUW
    simp only [↓reduceIte, Matrix.sub_apply, Matrix.smul_apply, matrix_sum_apply]
    have hneg0 : G.cellNegWeight U U = 0 := by
      rw [cellNegWeight_def]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      exact False.elim (hpos _ _ (Finset.mem_filter.mp ht).2)
    have hdegUU : G.cellDegree U U = 0 := by
      rw [cellDegree_def]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      rw [hindep U.1 U.2 (cellRep U) (cellRep_mem U) t ht, absWeight_zero]
    rw [hneg0, Matrix.zero_apply, smul_zero, sub_zero]
    rw [← Finset.add_sum_erase Finset.univ
        (fun R ↦ (if R ≠ U then G.cellDegree U R else 0) α β) (Finset.mem_univ U),
      ← Finset.add_sum_erase Finset.univ (fun R ↦ G.cellDegree U R α β) (Finset.mem_univ U),
      hdegUU]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, Matrix.zero_apply, zero_add]
    refine Finset.sum_congr rfl fun R hR ↦ ?_
    have hRU : R ≠ U := (Finset.mem_erase.mp hR).1
    simp [hRU]
  · simp only [hUW, ↓reduceIte, Matrix.neg_apply]
    congr 1
    rw [cellNetWeight_def, cellDegree_def]
    simp only [matrix_sum_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h0 : G.adj (cellRep U) t = 0
    · simp [h0]
    · rcases G.posEdge_or_negEdge_of_adj_ne_zero h0 with hp | hn
      · exact congrFun (congrFun (absWeight_adj_of_posEdge hp).symm α) β
      · exact False.elim (hpos _ _ hn)

end MatrixWeightedSignedGraph

end EquitablePartitionAndQuotient

end Papers.arxiv_2204_00995
