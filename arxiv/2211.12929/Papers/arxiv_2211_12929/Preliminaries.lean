module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contreras-Aso, Regino Criado,
   Miguel Romance, "Can the PageRank centrality be manipulated to obtain any desired ranking?",
   arXiv:2211.12929, https://arxiv.org/abs/2211.12929, DOI: https://doi.org/10.1063/5.0156226.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contreras-Aso, Regino Criado,
Miguel Romance, "Can the PageRank centrality be manipulated to obtain any desired ranking?"
("Parametric control of PageRank centrality rankings: a geometrical approach"),
arXiv:2211.12929 (v2), https://arxiv.org/abs/2211.12929, DOI: 10.1063/5.0156226,
Chaos 33, 083152 (2023). Original paper copyright (c) 2022 Gonzalo Contreras-Aso,
Regino Criado, Miguel Romance, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.DampedStochastic
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.Linarith

/-!
# Preliminaries, Row-Normalized Adjacency Matrices, and Row-Stochastic Damped Resolvents

Formalization of Section 2 ("Preliminaries and notation") and the foundational simplex and
row-stochastic damped resolvent infrastructure for Section 3 of Contreras-Aso, Criado, and Romance,
*Can the PageRank centrality be manipulated to obtain any desired ranking?* (`arXiv:2211.12929v2`).

We define weighted graph in-degrees and out-degrees, dangling-node predicates, the row-normalized
adjacency matrix `P = (a_{ij} / deg_out(i))`, the directed cycle weight-invariance example
(Figure 1), strictly positive vectors `ℝ^n_+`, the open unit-`ℓ¹` probability simplex `Δ_n`
bridged to `Convexity.StdSimplex ℝ V`, and row-stochastic damped resolvent identities bridged by
transposition to `PaperLib.NumericalAnalysis.LinearAlgebra.DampedStochastic`.

## Main declarations

- `Papers.arxiv_2211_12929.inDegree`, `Papers.arxiv_2211_12929.outDegree`,
  `Papers.arxiv_2211_12929.inDegree_eq_outDegree_of_isSymm`:
  weighted in-degree `deg_in(i) = ∑ j, A j i` and out-degree `deg_out(i) = ∑ j, A i j`, with
  equality for symmetric (undirected) adjacency matrices.
- `Papers.arxiv_2211_12929.IsDanglingNode`, `Papers.arxiv_2211_12929.HasNoDanglingNodes`,
  `Papers.arxiv_2211_12929.hasNoDanglingNodes_adjMatrix_of_forall_exists_adj`,
  `Papers.arxiv_2211_12929.rowNormalizedAdj`,
  `Papers.arxiv_2211_12929.rowNormalizedAdj_mem_rowStochastic`,
  `Papers.arxiv_2211_12929.rowNormalizedAdj_diag_eq_zero`:
  dangling nodes, networks without dangling nodes (including the bridge from `SimpleGraph`), and
  the row-normalized adjacency matrix `P_{ij} = a_{ij} / deg_out(i) ∈ Matrix.rowStochastic ℝ V`.
- `Papers.arxiv_2211_12929.directedCycleAdj`,
  `Papers.arxiv_2211_12929.outDegree_directedCycleAdj`,
  `Papers.arxiv_2211_12929.hasNoDanglingNodes_directedCycleAdj`,
  `Papers.arxiv_2211_12929.rowNormalizedAdj_directedCycleAdj`,
  `Papers.arxiv_2211_12929.rowNormalizedAdj_directedCycleAdj_eq_of_pos`,
  `Papers.arxiv_2211_12929.rowNormalizedAdj_directedCycleAdj_six_eq_of_pos`:
  directed cycle adjacency matrices and exact invariance of the row-normalized transition matrix
  under arbitrary positive edge reweightings.
- `Papers.arxiv_2211_12929.IsPosVec`, `Papers.arxiv_2211_12929.IsPosProbVec`,
  `Papers.arxiv_2211_12929.IsPosProbVec.convexComb`,
  `Papers.arxiv_2211_12929.isProbVec_iff_mem_stdSimplex`,
  `Papers.arxiv_2211_12929.posSimplex`, `Papers.arxiv_2211_12929.posSimplex_subset_stdSimplex`,
  `Papers.arxiv_2211_12929.convex_posSimplex`:
  strictly positive vectors `ℝ^n_+` and the open unit-`ℓ¹` simplex
  `Δ_n = {x ∈ ℝ^n_+ | |x|_1 = 1}` bridged to `Convexity.StdSimplex ℝ V`.
- `Papers.arxiv_2211_12929.isUnit_one_sub_smul_of_mem_rowStochastic`,
  `Papers.arxiv_2211_12929.isUnit_det_one_sub_smul_of_mem_rowStochastic`,
  `Papers.arxiv_2211_12929.inv_one_sub_smul_mulVec_one_of_mem_rowStochastic`,
  `Papers.arxiv_2211_12929.vecMul_inv_one_sub_smul_eq_dampedStationaryDist`,
  `Papers.arxiv_2211_12929.isProbVec_smul_vecMul_inv_one_sub_smul_of_mem_rowStochastic`,
  `Papers.arxiv_2211_12929.nonneg_inv_one_sub_smul_of_mem_rowStochastic`,
  `Papers.arxiv_2211_12929.smul_inv_one_sub_smul_mem_rowStochastic`,
  `Papers.arxiv_2211_12929.inv_one_sub_smul_eq_one_add`,
  `Papers.arxiv_2211_12929.isPosProbVec_smul_vecMul_inv_one_sub_smul_of_mem_rowStochastic`:
  invertibility, entrywise nonnegativity, row-stochasticity, Neumann unfolding, and open-simplex
  preservation for the row-stochastic damped resolvent `(1 - c • P)⁻¹`.

## Source correspondence

- `main.tex` and
  `notation.tex` (Equations II.1–II.3 and positive vector notation):
  `inDegree`, `outDegree`, `inDegree_eq_outDegree_of_isSymm`, `IsDanglingNode`,
  `HasNoDanglingNodes`, `rowNormalizedAdj`, `rowNormalizedAdj_mem_rowStochastic`, `IsPosVec`.
- `monoplex.tex`, Figure 1:
  `directedCycleAdj`, `outDegree_directedCycleAdj`, `hasNoDanglingNodes_directedCycleAdj`,
  `rowNormalizedAdj_directedCycleAdj`, `rowNormalizedAdj_directedCycleAdj_eq_of_pos`,
  `rowNormalizedAdj_directedCycleAdj_six_eq_of_pos`.
- `monoplex.tex`, Equation III.10:
  `IsPosProbVec`, `IsPosProbVec.convexComb`, `posSimplex`, `convex_posSimplex`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2211_12929

open Matrix

@[expose] public section

/-! ### Weighted graphs, degrees, dangling nodes, and row-normalized adjacency matrices -/

section WeightedGraph

variable {V : Type*} [Fintype V]

/-- The weighted in-degree `deg_in(i) = ∑ j, A j i` of node `i` in a graph with adjacency matrix
`A`. -/
def inDegree (A : Matrix V V ℝ) (i : V) : ℝ :=
  ∑ j, A j i

/-- Definitional formula for `inDegree`. -/
theorem inDegree_def (A : Matrix V V ℝ) (i : V) : inDegree A i = ∑ j, A j i :=
  rfl

/-- The weighted out-degree `deg_out(i) = ∑ j, A i j` of node `i` in a graph with adjacency matrix
`A`. -/
def outDegree (A : Matrix V V ℝ) (i : V) : ℝ :=
  ∑ j, A i j

/-- Definitional formula for `outDegree`. -/
theorem outDegree_def (A : Matrix V V ℝ) (i : V) : outDegree A i = ∑ j, A i j :=
  rfl

/-- For an undirected (symmetric) adjacency matrix `A`, the in-degree and out-degree of every node
coincide (`deg_in(i) = deg_out(i)`). -/
theorem inDegree_eq_outDegree_of_isSymm {A : Matrix V V ℝ} (hA : A.IsSymm) (i : V) :
    inDegree A i = outDegree A i := by
  rw [inDegree_def, outDegree_def]
  exact Finset.sum_congr rfl fun j _ ↦ hA.apply i j

/-- A node `i` is a dangling node of `A` if it has zero outgoing weight (`deg_out(i) = 0`). -/
def IsDanglingNode (A : Matrix V V ℝ) (i : V) : Prop :=
  outDegree A i = 0

/-- Definitional unfolding of `IsDanglingNode`. -/
theorem isDanglingNode_def (A : Matrix V V ℝ) (i : V) :
    IsDanglingNode A i ↔ outDegree A i = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isDanglingNode_iff {A : Matrix V V ℝ} {i : V} :
    IsDanglingNode A i ↔ outDegree A i = 0 :=
  Iff.rfl

/-- A weighted adjacency matrix `A` represents a network with no dangling nodes if all edge weights
are nonnegative and every node has strictly positive out-degree (`deg_out(i) > 0`). -/
def HasNoDanglingNodes (A : Matrix V V ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ i, 0 < outDegree A i

/-- Definitional unfolding of `HasNoDanglingNodes`. -/
theorem hasNoDanglingNodes_def (A : Matrix V V ℝ) :
    HasNoDanglingNodes A ↔ (∀ i j, 0 ≤ A i j) ∧ ∀ i, 0 < outDegree A i :=
  Iff.rfl

@[simp, grind =]
theorem hasNoDanglingNodes_iff {A : Matrix V V ℝ} :
    HasNoDanglingNodes A ↔ (∀ i j, 0 ≤ A i j) ∧ ∀ i, 0 < outDegree A i :=
  Iff.rfl

/-- Every entry of a network without dangling nodes is nonnegative. -/
theorem HasNoDanglingNodes.nonneg {A : Matrix V V ℝ} (hA : HasNoDanglingNodes A) (i j : V) :
    0 ≤ A i j :=
  hA.1 i j

/-- Every node in a network without dangling nodes has strictly positive out-degree. -/
theorem HasNoDanglingNodes.outDegree_pos {A : Matrix V V ℝ} (hA : HasNoDanglingNodes A) (i : V) :
    0 < outDegree A i :=
  hA.2 i

/-- No node in a network satisfying `HasNoDanglingNodes` is a dangling node. -/
theorem HasNoDanglingNodes.not_isDanglingNode {A : Matrix V V ℝ} (hA : HasNoDanglingNodes A)
    (i : V) : ¬ IsDanglingNode A i :=
  (hA.outDegree_pos i).ne'

/-- Bridge to Mathlib's `SimpleGraph`: the real adjacency matrix `G.adjMatrix ℝ` of any finite
simple graph with no isolated vertices satisfies `HasNoDanglingNodes` and has zero diagonal. -/
theorem hasNoDanglingNodes_adjMatrix_of_forall_exists_adj (G : SimpleGraph V)
    [DecidableRel G.Adj] (hiso : ∀ i : V, ∃ j : V, G.Adj i j) :
    HasNoDanglingNodes (G.adjMatrix ℝ) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]
  · rcases hiso i with ⟨j, hij⟩
    rw [outDegree_def]
    refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · by_cases h : G.Adj i k <;> simp [SimpleGraph.adjMatrix_apply, h]
    · simp [SimpleGraph.adjMatrix_apply, hij]

/-- The row-normalized adjacency matrix `P = (a_{ij} / deg_out(i))`. -/
noncomputable def rowNormalizedAdj (A : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ A i j / outDegree A i

/-- Definitional formula for `rowNormalizedAdj`. -/
theorem rowNormalizedAdj_def (A : Matrix V V ℝ) :
    rowNormalizedAdj A = Matrix.of fun i j ↦ A i j / outDegree A i :=
  rfl

@[simp, grind =]
theorem rowNormalizedAdj_apply (A : Matrix V V ℝ) (i j : V) :
    rowNormalizedAdj A i j = A i j / outDegree A i :=
  rfl

/-- If `A` has no dangling nodes, its row-normalized adjacency matrix `rowNormalizedAdj A` is
row-stochastic (`rowNormalizedAdj A ∈ Matrix.rowStochastic ℝ V`). -/
theorem rowNormalizedAdj_mem_rowStochastic [DecidableEq V] {A : Matrix V V ℝ}
    (hA : HasNoDanglingNodes A) : rowNormalizedAdj A ∈ rowStochastic ℝ V := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ div_nonneg (hA.nonneg i j) (hA.outDegree_pos i).le, fun i ↦ ?_⟩
  simp only [rowNormalizedAdj_apply, ← Finset.sum_div, ← outDegree_def,
    div_self (hA.outDegree_pos i).ne']

/-- If `A` has no self-loops (`A i i = 0` for all `i`), then the diagonal entries of
`rowNormalizedAdj A` also vanish (`P_{ii} = 0`). -/
theorem rowNormalizedAdj_diag_eq_zero {A : Matrix V V ℝ} (hdiag : ∀ i, A i i = 0) (i : V) :
    rowNormalizedAdj A i i = 0 := by
  rw [rowNormalizedAdj_apply, hdiag i, zero_div]

end WeightedGraph

/-! ### Directed cycle weight-invariance -/

section DirectedCycle

/-- Weighted adjacency matrix of the directed `n`-cycle `C_n` with outgoing edge weights
`w : Fin n → ℝ` along the directed edges `i → i + 1`. -/
def directedCycleAdj (n : ℕ) [NeZero n] (w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j = i + 1 then w i else 0

/-- Definitional formula for `directedCycleAdj`. -/
theorem directedCycleAdj_def (n : ℕ) [NeZero n] (w : Fin n → ℝ) :
    directedCycleAdj n w = Matrix.of fun i j ↦ if j = i + 1 then w i else 0 :=
  rfl

@[simp, grind =]
theorem directedCycleAdj_apply (n : ℕ) [NeZero n] (w : Fin n → ℝ) (i j : Fin n) :
    directedCycleAdj n w i j = if j = i + 1 then w i else 0 :=
  rfl

/-- In the weighted directed cycle `C_n`, the out-degree of node `i` equals its unique outgoing
edge weight `w i`. -/
theorem outDegree_directedCycleAdj (n : ℕ) [NeZero n] (w : Fin n → ℝ) (i : Fin n) :
    outDegree (directedCycleAdj n w) i = w i := by
  simp [outDegree_def]

/-- A weighted directed cycle with strictly positive edge weights has no dangling nodes. -/
theorem hasNoDanglingNodes_directedCycleAdj {n : ℕ} [NeZero n] {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) : HasNoDanglingNodes (directedCycleAdj n w) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [directedCycleAdj_apply]
    split_ifs
    · exact (hw i).le
    · exact le_rfl
  · rw [outDegree_directedCycleAdj]
    exact hw i

/-- Row-normalizing a positively weighted directed cycle `C_n` cancels all edge weights and yields
the unweighted cycle shift matrix. -/
theorem rowNormalizedAdj_directedCycleAdj {n : ℕ} [NeZero n] {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) :
    rowNormalizedAdj (directedCycleAdj n w) =
      Matrix.of fun i j ↦ if j = i + 1 then 1 else 0 := by
  ext i j
  rw [rowNormalizedAdj_apply, directedCycleAdj_apply, outDegree_directedCycleAdj, of_apply]
  split_ifs
  · exact div_self (hw i).ne'
  · exact zero_div (w i)

/-- Any two strictly positive edge weightings of the directed cycle `C_n` produce the exact same
row-normalized adjacency matrix `P`. -/
theorem rowNormalizedAdj_directedCycleAdj_eq_of_pos {n : ℕ} [NeZero n] {w₁ w₂ : Fin n → ℝ}
    (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ i, 0 < w₂ i) :
    rowNormalizedAdj (directedCycleAdj n w₁) = rowNormalizedAdj (directedCycleAdj n w₂) := by
  rw [rowNormalizedAdj_directedCycleAdj hw₁, rowNormalizedAdj_directedCycleAdj hw₂]

/-- Concrete specialization of `rowNormalizedAdj_directedCycleAdj_eq_of_pos` to the `6`-node
directed cycle `C_6`. -/
theorem rowNormalizedAdj_directedCycleAdj_six_eq_of_pos {w₁ w₂ : Fin 6 → ℝ}
    (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ i, 0 < w₂ i) :
    rowNormalizedAdj (directedCycleAdj 6 w₁) = rowNormalizedAdj (directedCycleAdj 6 w₂) :=
  rowNormalizedAdj_directedCycleAdj_eq_of_pos hw₁ hw₂

end DirectedCycle

/-! ### Positive vectors `ℝ^n_+` and the open unit-`ℓ¹` simplex `Δ_n` -/

section PosVec

variable {V : Type*}

/-- A real vector `v : V → ℝ` belongs to the positive orthant `ℝ^n_+` if every coordinate is
strictly positive (`v i > 0` for all `i`). -/
def IsPosVec (v : V → ℝ) : Prop :=
  ∀ i, 0 < v i

/-- Definitional unfolding of `IsPosVec`. -/
theorem isPosVec_def (v : V → ℝ) : IsPosVec v ↔ ∀ i, 0 < v i :=
  Iff.rfl

@[simp, grind =]
theorem isPosVec_iff {v : V → ℝ} : IsPosVec v ↔ ∀ i, 0 < v i :=
  Iff.rfl

/-- Every coordinate of a strictly positive vector is nonnegative. -/
theorem IsPosVec.nonneg {v : V → ℝ} (hv : IsPosVec v) (i : V) : 0 ≤ v i :=
  (hv i).le

end PosVec

section PosSimplex

variable {V : Type*} [Fintype V]

/-- Bridge between `Matrix.IsProbVec` and Mathlib's closed standard simplex
`Convexity.StdSimplex ℝ V`. -/
theorem isProbVec_iff_mem_stdSimplex {v : V → ℝ} :
    IsProbVec v ↔ v ∈ Set.range (fun t : Convexity.StdSimplex ℝ V ↦ ⇑t.weights) := by
  rw [isProbVec_iff, Convexity.StdSimplex.range_toFun_comp_weights]
  simp

/-- A real vector `v : V → ℝ` is a strictly positive probability vector (`v ∈ Δ_n`) if every
coordinate is strictly positive and the coordinates sum to `1`. -/
def IsPosProbVec (v : V → ℝ) : Prop :=
  (∀ i, 0 < v i) ∧ ∑ i, v i = 1

/-- Definitional unfolding of `IsPosProbVec`. -/
theorem isPosProbVec_def (v : V → ℝ) :
    IsPosProbVec v ↔ (∀ i, 0 < v i) ∧ ∑ i, v i = 1 :=
  Iff.rfl

@[simp, grind =]
theorem isPosProbVec_iff {v : V → ℝ} :
    IsPosProbVec v ↔ (∀ i, 0 < v i) ∧ ∑ i, v i = 1 :=
  Iff.rfl

/-- Every coordinate of a strictly positive probability vector is strictly positive. -/
theorem IsPosProbVec.pos {v : V → ℝ} (hv : IsPosProbVec v) (i : V) : 0 < v i :=
  hv.1 i

/-- Every coordinate of a strictly positive probability vector is nonnegative. -/
theorem IsPosProbVec.nonneg {v : V → ℝ} (hv : IsPosProbVec v) (i : V) : 0 ≤ v i :=
  (hv.1 i).le

/-- The coordinates of a strictly positive probability vector sum to `1`. -/
theorem IsPosProbVec.sum_eq_one {v : V → ℝ} (hv : IsPosProbVec v) : ∑ i, v i = 1 :=
  hv.2

/-- A strictly positive probability vector lies in the positive orthant `ℝ^n_+`. -/
theorem IsPosProbVec.isPosVec {v : V → ℝ} (hv : IsPosProbVec v) : IsPosVec v :=
  hv.1

/-- A strictly positive probability vector is a probability vector (`Matrix.IsProbVec`). -/
theorem IsPosProbVec.isProbVec {v : V → ℝ} (hv : IsPosProbVec v) : IsProbVec v :=
  isProbVec_iff.mpr ⟨hv.nonneg, hv.2⟩

/-- A strictly positive probability vector lies in the image of `Convexity.StdSimplex ℝ V`. -/
theorem IsPosProbVec.mem_stdSimplex {v : V → ℝ} (hv : IsPosProbVec v) :
    v ∈ Set.range (fun t : Convexity.StdSimplex ℝ V ↦ ⇑t.weights) :=
  isProbVec_iff_mem_stdSimplex.mp hv.isProbVec

/-- Every strictly positive probability vector has unit `ℓ¹` norm (`|v|_1 = 1`). -/
theorem IsPosProbVec.l1Norm_eq_one {v : V → ℝ} (hv : IsPosProbVec v) : l1Norm v = 1 :=
  hv.isProbVec.l1Norm_eq_one

/-- Every strictly positive probability vector has unit dot product with the all-ones vector
`e = 1` (`⟨v, e⟩ = 1`). -/
theorem IsPosProbVec.dotProduct_one_eq_one {v : V → ℝ} (hv : IsPosProbVec v) :
    v ⬝ᵥ (1 : V → ℝ) = 1 := by
  simpa [dotProduct] using hv.sum_eq_one

/-- Any convex combination of two strictly positive probability vectors is a strictly positive
probability vector. -/
theorem IsPosProbVec.convexComb {u v : V → ℝ} (hu : IsPosProbVec u) (hv : IsPosProbVec v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsPosProbVec (a • u + b • v) := by
  refine ⟨fun i ↦ ?_, (hu.isProbVec.convexComb hv.isProbVec ha hb hab).sum_eq_one⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab
    subst hab
    linarith [hv.pos i]
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hu.pos i)) (mul_nonneg hb (hv.nonneg i))

variable (V) in
/-- The open unit-`ℓ¹` probability simplex `Δ_n = {x ∈ ℝ^n_+ | |x|_1 = 1}`. -/
def posSimplex : Set (V → ℝ) :=
  {v | IsPosProbVec v}

variable (V) in
/-- Definitional formula for `posSimplex`. -/
theorem posSimplex_def : posSimplex V = {v | IsPosProbVec v} :=
  rfl

@[simp, grind =]
theorem mem_posSimplex_iff {v : V → ℝ} : v ∈ posSimplex V ↔ IsPosProbVec v :=
  Iff.rfl

/-- Characterization of `posSimplex V` as the strictly positive locus inside the closed standard
simplex `Convexity.StdSimplex ℝ V`. -/
theorem mem_posSimplex_iff_mem_stdSimplex {v : V → ℝ} :
    v ∈ posSimplex V ↔
      v ∈ Set.range (fun t : Convexity.StdSimplex ℝ V ↦ ⇑t.weights) ∧ ∀ i, 0 < v i := by
  rw [mem_posSimplex_iff, isPosProbVec_iff, ← isProbVec_iff_mem_stdSimplex, isProbVec_iff]
  exact ⟨fun ⟨hpos, hsum⟩ ↦ ⟨⟨fun i ↦ (hpos i).le, hsum⟩, hpos⟩,
    fun ⟨⟨_, hsum⟩, hpos⟩ ↦ ⟨hpos, hsum⟩⟩

/-- Inclusion of `posSimplex V` into the closed standard simplex `Convexity.StdSimplex ℝ V`. -/
theorem posSimplex_subset_stdSimplex :
    posSimplex V ⊆ Set.range (fun t : Convexity.StdSimplex ℝ V ↦ ⇑t.weights) :=
  fun _ hv ↦ (mem_posSimplex_iff_mem_stdSimplex.mp hv).1

/-- The open unit-`ℓ¹` probability simplex `Δ_n = posSimplex V` is convex. -/
theorem convex_posSimplex : Convex ℝ (posSimplex V) :=
  fun _ hu _ hv _ _ ha hb hab ↦ hu.convexComb hv ha hb hab

end PosSimplex

/-! ### Row-stochastic damped resolvent infrastructure -/

section RowStochasticResolvent

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For `0 ≤ c < 1` and any row-stochastic matrix `P ∈ Matrix.rowStochastic ℝ V`, the damped
resolvent matrix `I - c • P` is invertible. -/
theorem isUnit_one_sub_smul_of_mem_rowStochastic {c : ℝ} (hc_nn : 0 ≤ c) (hc_lt : c < 1)
    {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V) :
    IsUnit ((1 : Matrix V V ℝ) - c • P) := by
  have hPT : Pᵀ ∈ colStochastic ℝ V := transpose_mem_colStochastic_iff_mem_rowStochastic.mpr hP
  have hUnitT : IsUnit ((1 : Matrix V V ℝ) - (1 - (1 - c)) • Pᵀ) :=
    isUnit_one_sub_smul_of_mem_colStochastic (by linarith) (by linarith) hPT
  rw [sub_sub_cancel] at hUnitT
  have hEqT : (1 : Matrix V V ℝ) - c • Pᵀ = ((1 : Matrix V V ℝ) - c • P)ᵀ := by
    rw [transpose_sub, transpose_one, transpose_smul]
  rw [hEqT] at hUnitT
  rw [isUnit_iff_isUnit_det, ← det_transpose]
  exact ((1 : Matrix V V ℝ) - c • P)ᵀ.isUnit_iff_isUnit_det.mp hUnitT

/-- For `0 ≤ c < 1` and `P ∈ Matrix.rowStochastic ℝ V`, the determinant of `I - c • P` is a
unit. -/
theorem isUnit_det_one_sub_smul_of_mem_rowStochastic {c : ℝ} (hc_nn : 0 ≤ c) (hc_lt : c < 1)
    {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V) :
    IsUnit ((1 : Matrix V V ℝ) - c • P).det :=
  ((1 : Matrix V V ℝ) - c • P).isUnit_iff_isUnit_det.mp
    (isUnit_one_sub_smul_of_mem_rowStochastic hc_nn hc_lt hP)

/-- Action of the row-stochastic damped resolvent `(I - c • P)⁻¹` on the all-ones vector `e = 1`:
`(I - c • P)⁻¹ *ᵥ 1 = (1 - c)⁻¹ • 1`. -/
theorem inv_one_sub_smul_mulVec_one_of_mem_rowStochastic {c : ℝ} (hc_nn : 0 ≤ c)
    (hc_lt : c < 1) {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V) :
    ((1 : Matrix V V ℝ) - c • P)⁻¹ *ᵥ (1 : V → ℝ) = (1 - c)⁻¹ • (1 : V → ℝ) := by
  set M : Matrix V V ℝ := 1 - c • P
  have hdet : IsUnit M.det := isUnit_det_one_sub_smul_of_mem_rowStochastic hc_nn hc_lt hP
  have hM1 : M *ᵥ (1 : V → ℝ) = (1 - c) • (1 : V → ℝ) := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, one_vecMul_of_mem_rowStochastic hP, sub_smul,
      one_smul]
  have hinv : M⁻¹ *ᵥ (M *ᵥ (1 : V → ℝ)) = (1 : V → ℝ) := by
    rw [mulVec_mulVec, nonsing_inv_mul M hdet, one_mulVec]
  rw [hM1, mulVec_smul] at hinv
  have hc_ne : 1 - c ≠ 0 := by linarith
  calc
    M⁻¹ *ᵥ (1 : V → ℝ) = (1 - c)⁻¹ • ((1 - c) • (M⁻¹ *ᵥ (1 : V → ℝ))) := by
      rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
    _ = (1 - c)⁻¹ • (1 : V → ℝ) := by rw [hinv]

/-- Transposition bridge between left-multiplication by the row-stochastic damped resolvent
`(1 - c) • (v ᵥ* (I - c • P)⁻¹)` and `Matrix.dampedStationaryDist (1 - c) v Pᵀ`. -/
theorem vecMul_inv_one_sub_smul_eq_dampedStationaryDist (c : ℝ) (P : Matrix V V ℝ)
    (v : V → ℝ) :
    (1 - c) • (v ᵥ* ((1 : Matrix V V ℝ) - c • P)⁻¹) =
      dampedStationaryDist (1 - c) v Pᵀ := by
  rw [dampedStationaryDist_def, sub_sub_cancel]
  have hsub : (1 : Matrix V V ℝ) - c • Pᵀ = ((1 : Matrix V V ℝ) - c • P)ᵀ := by
    rw [transpose_sub, transpose_one, transpose_smul]
  rw [hsub, ← transpose_nonsing_inv, mulVec_transpose]

/-- For `0 ≤ c < 1`, `P ∈ Matrix.rowStochastic ℝ V`, and a probability vector `v`, the normalized
resolvent image `(1 - c) • (v ᵥ* (I - c • P)⁻¹)` is a probability vector. -/
theorem isProbVec_smul_vecMul_inv_one_sub_smul_of_mem_rowStochastic {c : ℝ} (hc_nn : 0 ≤ c)
    (hc_lt : c < 1) {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V) {v : V → ℝ}
    (hv : IsProbVec v) :
    IsProbVec ((1 - c) • (v ᵥ* ((1 : Matrix V V ℝ) - c • P)⁻¹)) := by
  rw [vecMul_inv_one_sub_smul_eq_dampedStationaryDist]
  exact isProbVec_dampedStationaryDist (by linarith) (by linarith)
    (transpose_mem_colStochastic_iff_mem_rowStochastic.mpr hP) hv

/-- Entrywise nonnegativity of the row-stochastic damped resolvent `(I - c • P)⁻¹` for `0 ≤ c < 1`
and `P ∈ Matrix.rowStochastic ℝ V`. -/
theorem nonneg_inv_one_sub_smul_of_mem_rowStochastic {c : ℝ} (hc_nn : 0 ≤ c) (hc_lt : c < 1)
    {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V) (i j : V) :
    0 ≤ ((1 : Matrix V V ℝ) - c • P)⁻¹ i j := by
  have hsingle : IsProbVec (Pi.single i (1 : ℝ)) := by
    rw [isProbVec_iff]
    refine ⟨fun k ↦ ?_, by simp⟩
    by_cases hik : k = i
    · subst hik; simp
    · simp [hik]
  have hprob :=
    isProbVec_smul_vecMul_inv_one_sub_smul_of_mem_rowStochastic hc_nn hc_lt hP hsingle
  have hj : 0 ≤ ((1 - c) • (Pi.single i (1 : ℝ) ᵥ* ((1 : Matrix V V ℝ) - c • P)⁻¹)) j :=
    hprob.nonneg j
  rw [Pi.smul_apply, single_vecMul, one_smul, smul_eq_mul] at hj
  exact nonneg_of_mul_nonneg_right hj (by linarith)

/-- For `0 ≤ c < 1` and `P ∈ Matrix.rowStochastic ℝ V`, the normalized damped resolvent
`(1 - c) • (I - c • P)⁻¹` is itself a row-stochastic matrix. -/
theorem smul_inv_one_sub_smul_mem_rowStochastic {c : ℝ} (hc_nn : 0 ≤ c) (hc_lt : c < 1)
    {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V) :
    (1 - c) • ((1 : Matrix V V ℝ) - c • P)⁻¹ ∈ rowStochastic ℝ V := by
  rw [mem_rowStochastic]
  refine ⟨fun i j ↦ mul_nonneg (by linarith)
    (nonneg_inv_one_sub_smul_of_mem_rowStochastic hc_nn hc_lt hP i j), ?_⟩
  rw [smul_mulVec, inv_one_sub_smul_mulVec_one_of_mem_rowStochastic hc_nn hc_lt hP, smul_smul,
    mul_inv_cancel₀ (by linarith), one_smul]

/-- First-step Neumann resolvent identity `(I - c • P)⁻¹ = I + c • (P * (I - c • P)⁻¹)` for
`0 ≤ c < 1` and `P ∈ Matrix.rowStochastic ℝ V`. -/
theorem inv_one_sub_smul_eq_one_add {c : ℝ} (hc_nn : 0 ≤ c) (hc_lt : c < 1)
    {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V) :
    ((1 : Matrix V V ℝ) - c • P)⁻¹ =
      1 + c • (P * ((1 : Matrix V V ℝ) - c • P)⁻¹) := by
  set M : Matrix V V ℝ := 1 - c • P
  have hdet : IsUnit M.det := isUnit_det_one_sub_smul_of_mem_rowStochastic hc_nn hc_lt hP
  have hmul : M * M⁻¹ = 1 := mul_nonsing_inv M hdet
  have hexp : M * M⁻¹ = M⁻¹ - c • (P * M⁻¹) := by
    simp only [M, sub_mul, Matrix.one_mul, smul_mul_assoc]
  rw [hexp] at hmul
  exact eq_add_of_sub_eq hmul

/-- For `0 ≤ c < 1`, `P ∈ Matrix.rowStochastic ℝ V`, and a strictly positive probability vector
`v ∈ Δ_n`, the normalized resolvent image `(1 - c) • (v ᵥ* (I - c • P)⁻¹)` is a strictly
positive probability vector (`∈ Δ_n`). -/
theorem isPosProbVec_smul_vecMul_inv_one_sub_smul_of_mem_rowStochastic {c : ℝ}
    (hc_nn : 0 ≤ c) (hc_lt : c < 1) {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V)
    {v : V → ℝ} (hv : IsPosProbVec v) :
    IsPosProbVec ((1 - c) • (v ᵥ* ((1 : Matrix V V ℝ) - c • P)⁻¹)) := by
  have hprob :=
    isProbVec_smul_vecMul_inv_one_sub_smul_of_mem_rowStochastic hc_nn hc_lt hP hv.isProbVec
  refine ⟨fun j ↦ ?_, hprob.sum_eq_one⟩
  have hdecomp :
      (v ᵥ* ((1 : Matrix V V ℝ) - c • P)⁻¹) j =
        v j + c * (v ᵥ* (P * ((1 : Matrix V V ℝ) - c • P)⁻¹)) j := by
    conv_lhs => rw [inv_one_sub_smul_eq_one_add hc_nn hc_lt hP]
    simp [vecMul_add, vecMul_one, vecMul_smul]
  have hrest_nn : 0 ≤ (v ᵥ* (P * ((1 : Matrix V V ℝ) - c • P)⁻¹)) j := by
    rw [← vecMul_vecMul]
    have hvP_nn : ∀ k, 0 ≤ (v ᵥ* P) k := nonneg_vecMul_of_mem_rowStochastic hP hv.nonneg
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hvP_nn k) (nonneg_inv_one_sub_smul_of_mem_rowStochastic hc_nn hc_lt hP k j)
  have hpos : 0 < (v ᵥ* ((1 : Matrix V V ℝ) - c • P)⁻¹) j := by
    rw [hdecomp]
    exact add_pos_of_pos_of_nonneg (hv.pos j) (mul_nonneg hc_nn hrest_nn)
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_pos (by linarith) hpos

end RowStochasticResolvent

end

end Papers.arxiv_2211_12929
