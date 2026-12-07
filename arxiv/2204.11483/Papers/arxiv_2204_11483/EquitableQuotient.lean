module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lanhao Zhao, "Estimation of Strong
   Structural Controllable Subspace of Network: Equitable Partition Method", arXiv:2204.11483v2,
   https://arxiv.org/abs/2204.11483. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11483.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Quotient Laplacians, Invariance under Equitable Partitions, and Partition Coarsening

This module formalizes the equitable-partition quotient Laplacian calculus, invariance of the
characteristic subspace $\mathrm{im}(P_\pi)$, the four-node diamond example, and partition
coarsening / dimension bounds under standard Lean axioms:

1. **Quotient Laplacian block entries**: `quotientGraph_weight_self`,
   `quotientLaplacian_apply_same`, and `quotientLaplacian_apply_ne`.
2. **Lemma 2 (`laplacianMatrix_mul_charMatrix_eq`, `map_laplacian_range_charMatrix_le`)**: for any
   equitable partition $\pi$ of $G$, $L P_\pi = P_\pi L_\pi$ and $\mathrm{im}(P_\pi)$ is
   $L$-invariant.
3. **Quotient Laplacian diagonal verification (`laplacianMatrix_mul_charMatrix_eq_literal_iff`,
   `exists_literal_quotientLaplacian_counterexample`)**: the literal diagonal formula
   $(L_\pi)_{ii} = \sum_{v_j \in V(G/\pi)} d(V_i, V_j)$ from line 154 of `conference_101719.tex`
   satisfies $L P_\pi = P_\pi L_\pi^{\mathrm{lit}}$ iff every self-cell sum $d(V_c, V_c)$
   vanishes, and fails on the two-vertex complete graph $K_2$ with a single cell.
4. **Figure 1 (`fourNodeDiamondGraph`, `fourNodeDiamondPartition`,
   `isEquitablePartition_fourNodeDiamond_iff`)**: on the four-node diamond graph with partition
   $\{\{0\}, \{1, 2\}, \{3\}\}$, equitability holds iff $A_{01} = A_{02}$ and $A_{13} = A_{23}$.
5. **Coarsening and dimension of $\mathrm{im}(P_\pi)$ (`GraphPartition.IsCoarsening`,
   `GraphPartition.card_le_of_isCoarsening`, `GraphPartition.range_charMatrix_le_of_isCoarsening`,
   `GraphPartition.charMatrix_mulVec_injective`, `GraphPartition.finrank_range_charMatrix_eq`,
   `GraphPartition.rank_charMatrix_eq`)**: sub-cell coarsening yields $k_1 \le k_2$ and
   $\mathrm{im}(P_{\pi_{\mathrm{coarse}}}) \subseteq \mathrm{im}(P_{\pi_{\mathrm{fine}}})$, while
   $P_\pi$ has full column rank $\dim \mathrm{im}(P_\pi) = k d$.

## Source correspondence

Formalizes Section II (sub-cell definitions, line 64) and Section IV.B (Definition 2, Lemma 2,
Figure 1, and the coarsest-partition dimension analysis, lines 145--202) of Lanhao
Zhao, *Estimation of Strong Structural Controllable Subspace of Network: Equitable Partition
Method*, `arXiv:2204.11483v2` (`conference_101719.tex`).

## Formalization Notes

In `conference_101719.tex` (line 154), $(L_\pi)_{ii}$ is written as
$\sum_{v_j \in V(G/\pi)} d(V_i, V_j)$, including the self-cell term $d(V_i, V_i)$. Here
`laplacianMatrix_mul_charMatrix_eq_literal_iff` and
`exists_literal_quotientLaplacian_counterexample` verify that $L P_\pi = P_\pi L_\pi$ requires the
loopless diagonal $\sum_{j \neq i} d(V_i, V_j)$.
-/

namespace Papers.arxiv_2204_11483

open Matrix Finset

public section

section QuotientLaplacian

variable {V : Type*} [Fintype V] {d k : ℕ} {R : Type*} [Ring R]

omit [Fintype V] in
private theorem charMatrix_mul_apply {M : Matrix (Fin k × Fin d) (Fin k × Fin d) R}
    (π : GraphPartition V k) (i : V) (a : Fin d) (c : Fin k) (b : Fin d) :
    (π.charMatrix d R * M) (i, a) (c, b) = M (π.cell i, a) (c, b) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (π.cell i)]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'
      simp [Ne.symm ha']
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  · intro c' _ hc'
    simp [Ne.symm hc']
  · intro hc
    exact False.elim (hc (Finset.mem_univ (π.cell i)))

@[simp]
theorem quotientGraph_weight_self (G : MatrixWeightedGraph V d R) (π : GraphPartition V k)
    (c : Fin k) :
    (quotientGraph G π).weight c c = 0 :=
  (quotientGraph G π).weight_diag c

@[simp]
theorem quotientLaplacian_apply_same [DecidableEq R]
    (G : MatrixWeightedGraph V d R) (π : GraphPartition V k)
    (c₁ : Fin k) (a b : Fin d) :
    quotientLaplacian G π (c₁, a) (c₁, b) =
      ∑ c₂ ∈ Finset.univ.erase c₁, cellWeight G π c₁ c₂ a b := by
  rw [quotientLaplacian_def, MatrixWeightedGraph.laplacianMatrix_apply_same,
    MatrixWeightedGraph.vertexDegree_eq_sum, Matrix.sum_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₁),
    quotientGraph_weight_self, Matrix.zero_apply, zero_add]
  refine Finset.sum_congr rfl fun c₂ hc₂ ↦ ?_
  rw [quotientGraph_weight_ne G π (Finset.ne_of_mem_erase hc₂).symm]

@[simp]
theorem quotientLaplacian_apply_ne [DecidableEq R]
    (G : MatrixWeightedGraph V d R) (π : GraphPartition V k)
    {c₁ c₂ : Fin k} (hc : c₁ ≠ c₂) (a b : Fin d) :
    quotientLaplacian G π (c₁, a) (c₂, b) = -cellWeight G π c₁ c₂ a b := by
  simp [quotientLaplacian_def G π, hc]

private theorem laplacianMatrix_mul_charMatrix_apply [DecidableEq V] [DecidableEq R]
    (G : MatrixWeightedGraph V d R) (π : GraphPartition V k)
    (i : V) (a : Fin d) (c : Fin k) (b : Fin d) :
    (G.laplacianMatrix * π.charMatrix d R) (i, a) (c, b) =
      ∑ j ∈ Finset.univ.filter (fun j : V ↦ π.cell j = c), G.laplacianMatrix (i, a) (j, b) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjc : π.cell j = c
  · subst hjc
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single b]
    · simp
    · intro a' _ ha'
      simp [ha']
    · intro hb
      exact False.elim (hb (Finset.mem_univ b))
  · simp [hjc]

/-- **Lemma 2 (`L P_\pi = P_\pi L_\pi`)**: for any equitable partition $\pi$ of a matrix-weighted
graph $G$, the block Laplacian $L$ intertwines with $P_\pi$ via the quotient Laplacian $L_\pi$. -/
theorem laplacianMatrix_mul_charMatrix_eq [DecidableEq V] [DecidableEq R]
    {G : MatrixWeightedGraph V d R} {π : GraphPartition V k}
    (hπ : IsEquitablePartition G π) :
    G.laplacianMatrix * π.charMatrix d R = π.charMatrix d R * quotientLaplacian G π := by
  ext ⟨i, a⟩ ⟨c, b⟩
  rw [laplacianMatrix_mul_charMatrix_apply, charMatrix_mul_apply]
  by_cases hic : π.cell i = c
  · subst hic
    rw [quotientLaplacian_apply_same]
    have hi_mem : i ∈ Finset.univ.filter (fun j : V ↦ π.cell j = π.cell i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
    rw [← Finset.add_sum_erase _ _ hi_mem, MatrixWeightedGraph.laplacianMatrix_apply_same,
      MatrixWeightedGraph.vertexDegree_eq_sum, Matrix.sum_apply]
    have hdeg :
        (∑ j : V, G.weight i j a b) =
          cellWeight G π (π.cell i) (π.cell i) a b +
            ∑ c₂ ∈ Finset.univ.erase (π.cell i), cellWeight G π (π.cell i) c₂ a b := by
      have hfib := Finset.sum_fiberwise Finset.univ (fun j : V ↦ π.cell j)
        (fun j : V ↦ G.weight i j a b)
      rw [← hfib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (π.cell i))]
      congr 1
      · rw [cellWeight_eq_sum_of_mem hπ (π.cell i) rfl, Matrix.sum_apply]
      · refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
        rw [cellWeight_eq_sum_of_mem hπ c₂ rfl, Matrix.sum_apply]
    have hself :
        cellWeight G π (π.cell i) (π.cell i) a b =
          ∑ j ∈ (Finset.univ.filter (fun j : V ↦ π.cell j = π.cell i)).erase i,
            G.weight i j a b := by
      rw [cellWeight_eq_sum_of_mem hπ (π.cell i) rfl, Matrix.sum_apply,
        ← Finset.add_sum_erase _ _ hi_mem, G.weight_diag i]
      simp
    have hoff :
        (∑ j ∈ (Finset.univ.filter (fun j : V ↦ π.cell j = π.cell i)).erase i,
            G.laplacianMatrix (i, a) (j, b)) =
          -(∑ j ∈ (Finset.univ.filter (fun j : V ↦ π.cell j = π.cell i)).erase i,
            G.weight i j a b) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      exact MatrixWeightedGraph.laplacianMatrix_apply_ne G hij a b
    rw [hdeg, hself, hoff]
    abel
  · rw [quotientLaplacian_apply_ne G π hic, cellWeight_eq_sum_of_mem hπ c rfl,
      Matrix.sum_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := by
      rintro rfl
      exact hic (Finset.mem_filter.mp hj).2
    exact MatrixWeightedGraph.laplacianMatrix_apply_ne G hij a b

end QuotientLaplacian

section SubspaceInvariance

/-- **Lemma 2 ($L$-invariance of $\mathrm{im}(P_\pi)$)**: over a commutative ring $R$, the column
space $\mathrm{im}(P_\pi)$ is invariant under multiplication by $L$. -/
theorem map_laplacian_range_charMatrix_le {V : Type*} [Fintype V] [DecidableEq V] {d k : ℕ}
    {R : Type*} [CommRing R] [DecidableEq R]
    {G : MatrixWeightedGraph V d R} {π : GraphPartition V k}
    (hπ : IsEquitablePartition G π) :
    Submodule.map G.laplacianMatrix.mulVecLin (LinearMap.range (π.charMatrix d R).mulVecLin) ≤
      LinearMap.range (π.charMatrix d R).mulVecLin := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  refine ⟨quotientLaplacian G π *ᵥ x, ?_⟩
  simp only [mulVecLin_apply, Matrix.mulVec_mulVec]
  rw [laplacianMatrix_mul_charMatrix_eq hπ]

end SubspaceInvariance

section ErratumVerification

variable {V : Type*} [Fintype V] [DecidableEq V] {d k : ℕ} {R : Type*} [Ring R] [DecidableEq R]

/-- Verification of the source erratum (`conference_101719.tex`, line 154): the literal diagonal
formula $(L_\pi)_{ii} = \sum_{v_j \in V(G/\pi)} d(V_i, V_j)$ satisfies $L P_\pi = P_\pi L_\pi$
if and only if every intra-cell weight sum $d(V_c, V_c)$ is zero. -/
theorem laplacianMatrix_mul_charMatrix_eq_literal_iff
    {G : MatrixWeightedGraph V d R} {π : GraphPartition V k}
    (hπ : IsEquitablePartition G π) :
    G.laplacianMatrix * π.charMatrix d R =
        π.charMatrix d R * paperQuotientLaplacianLiteral G π ↔
      ∀ c : Fin k, cellWeight G π c c = 0 := by
  rw [laplacianMatrix_mul_charMatrix_eq hπ]
  constructor
  · intro h c
    obtain ⟨i, rfl⟩ := π.surjective c
    ext a b
    have hentry := congr_fun (congr_fun h (i, a)) (π.cell i, b)
    rw [charMatrix_mul_apply, charMatrix_mul_apply, quotientLaplacian_apply_same,
      paperQuotientLaplacianLiteral_def] at hentry
    simp only [Matrix.of_apply, ↓reduceIte, Matrix.sum_apply] at hentry
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (π.cell i))] at hentry
    have hsub :
        (∑ x : Fin k, cellWeight G π (π.cell i) x a b) =
          (∑ x : Fin k, cellWeight G π (π.cell i) x a b) -
            cellWeight G π (π.cell i) (π.cell i) a b := by
      simpa using hentry.symm
    exact sub_eq_self.mp hsub.symm
  · intro hzero
    ext ⟨i, a⟩ ⟨c, b⟩
    rw [charMatrix_mul_apply, charMatrix_mul_apply, paperQuotientLaplacianLiteral_def]
    simp only [Matrix.of_apply]
    split_ifs with hic
    · subst hic
      rw [quotientLaplacian_apply_same, Matrix.sum_apply,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (π.cell i)), hzero]
      simp
    · rw [quotientLaplacian_apply_ne G π hic]

/-- Concrete counterexample to the literal diagonal formula from line 154 of
`conference_101719.tex`: on the two-vertex complete graph $K_2$ with unit scalar weights and the
single-cell partition $\pi = \{\{0, 1\}\}$, $\pi$ is equitable with $d(V_0, V_0) = 1 \neq 0$,
so $L P_\pi \neq P_\pi L_\pi^{\mathrm{lit}}$. -/
theorem exists_literal_quotientLaplacian_counterexample :
    ∃ (G : MatrixWeightedGraph (Fin 2) 1 ℝ) (π : GraphPartition (Fin 2) 1),
      IsEquitablePartition G π ∧
        G.laplacianMatrix * π.charMatrix 1 ℝ ≠
          π.charMatrix 1 ℝ * paperQuotientLaplacianLiteral G π := by
  let G : MatrixWeightedGraph (Fin 2) 1 ℝ :=
    { weight := fun i j ↦ if i = j then 0 else 1
      weight_diag := fun i ↦ by simp }
  let π : GraphPartition (Fin 2) 1 :=
    { cell := fun _ ↦ 0
      surjective := fun c ↦ ⟨0, (Fin.eq_zero c).symm⟩ }
  have hπ : IsEquitablePartition G π := by
    rw [isEquitablePartition_iff_sum_cell]
    intro c₁ c₂ r s _ _
    fin_cases c₂
    · fin_cases r <;> fin_cases s <;> simp [G, π, Fin.sum_univ_two]
  refine ⟨G, π, hπ, ?_⟩
  intro heq
  have hcw : cellWeight G π 0 0 = 0 :=
    (laplacianMatrix_mul_charMatrix_eq_literal_iff hπ).mp heq 0
  have hval : cellWeight G π 0 0 0 0 = (1 : ℝ) := by
    rw [cellWeight_eq_sum_of_mem hπ 0 (r := 0) rfl, Matrix.sum_apply]
    simp [G, π, Fin.sum_univ_two]
  have hzero : cellWeight G π 0 0 0 0 = (0 : ℝ) := by
    rw [hcw]
    rfl
  exact one_ne_zero (hval.symm.trans hzero)

end ErratumVerification

section FourNodeDiamond

/-- The four-node diamond matrix-weighted graph from Figure 1 (`conference_101719.tex`,
lines 169--176) on vertices `Fin 4`, with symmetric undirected edges `(0, 1)`, `(0, 2)`,
`(1, 3)`, and `(2, 3)` carrying matrix weights $A_{01}, A_{02}, A_{13}, A_{23} \in R^{d \times d}$
and zero weight elsewhere. -/
@[expose, nolint defsWithUnderscore]
def fourNodeDiamondGraph {d : ℕ} {R : Type*} [Zero R]
    (A₀₁ A₀₂ A₁₃ A₂₃ : Matrix (Fin d) (Fin d) R) :
    MatrixWeightedGraph (Fin 4) d R where
  weight i j :=
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then A₀₁
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then A₀₂
    else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then A₁₃
    else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then A₂₃
    else 0
  weight_diag i := by
    fin_cases i <;> simp

theorem fourNodeDiamondGraph_def {d : ℕ} {R : Type*} [Zero R]
    (A₀₁ A₀₂ A₁₃ A₂₃ : Matrix (Fin d) (Fin d) R) :
    fourNodeDiamondGraph A₀₁ A₀₂ A₁₃ A₂₃ =
      { weight := fun i j ↦
          if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then A₀₁
          else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then A₀₂
          else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then A₁₃
          else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then A₂₃
          else 0
        weight_diag := fun i ↦ by fin_cases i <;> simp } :=
  rfl

/-- The nontrivial three-cell partition $\pi = \{\{0\}, \{1, 2\}, \{3\}\}$ of the four-node
diamond graph in Figure 1 (`conference_101719.tex`, lines 169--176). -/
@[expose, nolint defsWithUnderscore]
def fourNodeDiamondPartition : GraphPartition (Fin 4) 3 where
  cell i := if i = 0 then 0 else if i = 3 then 2 else 1
  surjective c := by
    fin_cases c
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨3, by decide⟩

theorem fourNodeDiamondPartition_def :
    fourNodeDiamondPartition =
      { cell := fun i ↦ if i = 0 then 0 else if i = 3 then 2 else 1
        surjective := fun c ↦ by
          fin_cases c
          · exact ⟨0, by decide⟩
          · exact ⟨1, by decide⟩
          · exact ⟨3, by decide⟩ } :=
  rfl

@[simp]
theorem fourNodeDiamondPartition_cell_zero : fourNodeDiamondPartition.cell 0 = 0 := by decide

@[simp]
theorem fourNodeDiamondPartition_cell_one : fourNodeDiamondPartition.cell 1 = 1 := by decide

@[simp]
theorem fourNodeDiamondPartition_cell_two : fourNodeDiamondPartition.cell 2 = 1 := by decide

@[simp]
theorem fourNodeDiamondPartition_cell_three : fourNodeDiamondPartition.cell 3 = 2 := by decide

/-- **Figure 1 characterization (`conference_101719.tex`, line 169)**: the partition
$\{\{0\}, \{1, 2\}, \{3\}\}$ is equitable for the four-node diamond graph if and only if
$A_{01} = A_{02}$ and $A_{13} = A_{23}$. -/
theorem isEquitablePartition_fourNodeDiamond_iff {d : ℕ} {R : Type*} [Ring R] [DecidableEq R]
    (A₀₁ A₀₂ A₁₃ A₂₃ : Matrix (Fin d) (Fin d) R) :
    IsEquitablePartition (fourNodeDiamondGraph A₀₁ A₀₂ A₁₃ A₂₃) fourNodeDiamondPartition ↔
      A₀₁ = A₀₂ ∧ A₁₃ = A₂₃ := by
  rw [isEquitablePartition_iff_sum_cell]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h 1 0 1 2 fourNodeDiamondPartition_cell_one fourNodeDiamondPartition_cell_two
      simpa [Finset.sum_filter, Fin.sum_univ_four, fourNodeDiamondGraph] using h0
    · have h2 := h 1 2 1 2 fourNodeDiamondPartition_cell_one fourNodeDiamondPartition_cell_two
      simpa [Finset.sum_filter, Fin.sum_univ_four, fourNodeDiamondGraph] using h2
  · rintro ⟨h01, h13⟩ c₁ c₂ r s hr hs
    fin_cases c₁ <;> fin_cases c₂ <;> fin_cases r <;> fin_cases s <;>
      simp_all [Finset.sum_filter, Fin.sum_univ_four, fourNodeDiamondGraph]

end FourNodeDiamond

namespace GraphPartition

section Coarsening

variable {V : Type*} {k₁ k₂ : ℕ}

/-- A partition $\pi_{\mathrm{coarse}}$ is a coarsening of $\pi_{\mathrm{fine}}$ (equivalently,
each cell of $\pi_{\mathrm{fine}}$ is a sub-cell of a cell of $\pi_{\mathrm{coarse}}$,
`conference_101719.tex`, line 64) if vertices in the same cell of $\pi_{\mathrm{fine}}$ also
lie in the same cell of $\pi_{\mathrm{coarse}}$. -/
@[expose, nolint defsWithUnderscore]
def IsCoarsening (π_coarse : GraphPartition V k₁) (π_fine : GraphPartition V k₂) : Prop :=
  ∀ u v : V, π_fine.cell u = π_fine.cell v → π_coarse.cell u = π_coarse.cell v

theorem isCoarsening_def (π_coarse : GraphPartition V k₁) (π_fine : GraphPartition V k₂) :
    π_coarse.IsCoarsening π_fine =
      ∀ u v : V, π_fine.cell u = π_fine.cell v → π_coarse.cell u = π_coarse.cell v :=
  rfl

@[simp]
theorem isCoarsening_iff (π_coarse : GraphPartition V k₁) (π_fine : GraphPartition V k₂) :
    π_coarse.IsCoarsening π_fine ↔
      ∀ u v : V, π_fine.cell u = π_fine.cell v → π_coarse.cell u = π_coarse.cell v :=
  Iff.rfl

/-- If $\pi_{\mathrm{coarse}}$ coarsens $\pi_{\mathrm{fine}}$, then $\pi_{\mathrm{coarse}}$ has
at most as many cells as $\pi_{\mathrm{fine}}$ ($k_1 \le k_2$). -/
theorem card_le_of_isCoarsening {π_coarse : GraphPartition V k₁} {π_fine : GraphPartition V k₂}
    (h : π_coarse.IsCoarsening π_fine) :
    k₁ ≤ k₂ := by
  let f : Fin k₂ → Fin k₁ := fun c₂ ↦ π_coarse.cell (π_fine.surjective c₂).choose
  have hf : Function.Surjective f := by
    intro c₁
    obtain ⟨v, rfl⟩ := π_coarse.surjective c₁
    refine ⟨π_fine.cell v, ?_⟩
    exact h _ v (π_fine.surjective (π_fine.cell v)).choose_spec
  simpa using Fintype.card_le_of_surjective f hf

private theorem charMatrix_mulVec_apply {k d : ℕ} {R : Type*} [Semiring R]
    (π : GraphPartition V k) (x : Fin k × Fin d → R) (i : V) (a : Fin d) :
    (π.charMatrix d R *ᵥ x) (i, a) = x (π.cell i, a) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (π.cell i)]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  · intro c _ hc
    simp [Ne.symm hc]
  · intro hc
    exact False.elim (hc (Finset.mem_univ (π.cell i)))

/-- Column-space inclusion under partition coarsening (`conference_101719.tex`, line 200): if
$\pi_{\mathrm{coarse}}$ coarsens $\pi_{\mathrm{fine}}$, then
$\mathrm{im}(P_{\pi_{\mathrm{coarse}}}) \subseteq \mathrm{im}(P_{\pi_{\mathrm{fine}}})$. -/
theorem range_charMatrix_le_of_isCoarsening {d : ℕ} {R : Type*} [CommRing R]
    {π_coarse : GraphPartition V k₁} {π_fine : GraphPartition V k₂}
    (h : π_coarse.IsCoarsening π_fine) :
    LinearMap.range (π_coarse.charMatrix d R).mulVecLin ≤
      LinearMap.range (π_fine.charMatrix d R).mulVecLin := by
  rintro _ ⟨x, rfl⟩
  refine ⟨fun q ↦ x (π_coarse.cell (π_fine.surjective q.1).choose, q.2), ?_⟩
  ext ⟨i, a⟩
  simp only [mulVecLin_apply, charMatrix_mulVec_apply]
  congr 1
  exact Prod.ext (h _ i (π_fine.surjective (π_fine.cell i)).choose_spec) rfl

end Coarsening

section Dimension

variable {V : Type*} {k d : ℕ}

/-- Multiplication by the characteristic matrix $P_\pi$ is injective over any ring $R$. -/
theorem charMatrix_mulVec_injective {R : Type*} [Ring R]
    (π : GraphPartition V k) :
    Function.Injective (π.charMatrix d R).mulVec := by
  intro x y hxy
  ext ⟨c, b⟩
  obtain ⟨i, rfl⟩ := π.surjective c
  have h := congr_fun hxy (i, b)
  simpa [charMatrix_mulVec_apply] using h

/-- Over a field $K$, the image of the characteristic matrix $P_\pi$ has dimension
$\dim_K \mathrm{im}(P_\pi) = k d$ (`conference_101719.tex`, line 195). -/
theorem finrank_range_charMatrix_eq {K : Type*} [Field K]
    (π : GraphPartition V k) :
    Module.finrank K (LinearMap.range (π.charMatrix d K).mulVecLin) = k * d := by
  rw [LinearMap.finrank_range_of_inj (π.charMatrix_mulVec_injective)]
  simp

/-- Over a field $K$, the matrix rank of $P_\pi$ equals $k d$. -/
theorem rank_charMatrix_eq {K : Type*} [Field K]
    (π : GraphPartition V k) :
    (π.charMatrix d K).rank = k * d :=
  finrank_range_charMatrix_eq π

end Dimension

end GraphPartition

end

end Papers.arxiv_2204_11483
