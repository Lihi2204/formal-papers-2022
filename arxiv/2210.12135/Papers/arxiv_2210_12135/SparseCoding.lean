module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marshall Mueller, Shuchin Aeron, James M.
   Murphy, Abiy Tasissa, "Geometric Sparse Coding in Wasserstein Space", arXiv:2210.12135 (v1),
   https://arxiv.org/abs/2210.12135. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.BarycentricCoding.WerenskiTheorem
public import Papers.arxiv_2210_12135.Objectives

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Order.Compact
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Sparse Coding for a Fixed Dictionary and Linear Programming Equivalence

This module formalizes Section 3 (*Sparse Coding for Fixed Dictionary*, Proposition 1,
`eqn:SparseCode`, `prop:LP`, `eqn:SparseCodeLP`) and Appendix A (*Precise Statement and Proof of
Proposition 1*, assumptions A1–A3, `eqn:SparseCodeAppdx`) of Marshall Mueller, Shuchin Aeron,
James M. Murphy, and Abiy Tasissa, *"Geometric Sparse Coding in Wasserstein Space"*
(`arXiv:2210.12135v1`), completely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Cost vector and barycentric Gram matrix** (`sparseCodeCost`, `sparseCodeMatrix`): the cost
   vector $c_j = W_2^2(\mathcal{D}_j, \mu)$, the symmetric positive semidefinite Gram matrix
   $A_{j\ell} = \int \langle T_j(x) - x, T_\ell(x) - x \rangle \, \mathrm{d}\mu(x)$, and
   uniqueness of $A$ independently of the choice of quadratic optimal transport maps
   (`sparseCodeMatrix_eq_of_isKantorovichOptimalTransportMap`).
2. **Constrained sparse coding problem and linear program** (`sparseCodingObj`,
   `sparseCodingFeasible`, `sparseCodingBaryFeasible`, `sparseCodingArgmin`,
   `sparseCodingBaryArgmin`, `lpObj`, `lpFeasible`, `lpArgmin`): the exact-reconstruction sparse
   coding problem in both relational (`IsBary`) and functional (`bary`) forms, alongside the
   equivalent linear program minimizing $\lambda^\top c$ over $\Delta^m \cap \ker A$.
3. **Proposition 1 and existence of minimizers** (`proposition_1_sparse_coding_feasible_eq`,
   `proposition_1_sparse_coding_bary_feasible_eq`, `proposition_1_sparse_coding_lp`,
   `proposition_1_sparse_coding_lp_bary`, `proposition_1_sparse_coding_lp_of_open_convex`,
   `isCompact_simplex`, `isCompact_lpFeasible`, `exists_mem_lpArgmin`,
   `exists_mem_sparseCodingArgmin`): exact equivalence of feasible sets and argmin sets under
   barycentric coding regularity (and in the more general open-convex support regime), together
   with compactness of the LP feasible set and existence of minimizers.
4. **Non-degenerate Gaussian witness** (`exists_collinear_gaussian_sparse_coding_witness`): three
   distinct unit-variance Gaussians $\mathcal{N}(-2, 1)$, $\mathcal{N}(0, 1)$, $\mathcal{N}(2, 1)$
   on $\mathbb{R}^1$ with target $\mu = \mathcal{N}(0, 1)$, verifying regularity, exact cost
   vector $(4, 0, 4)$, exact Gram matrix, non-uniqueness of unregularized barycentric coding
   (both $(1/2, 0, 1/2)$ and $(0, 1, 0)$ are feasible), and unique selection of the $1$-sparse
   minimizer $(0, 1, 0)$ by both the sparse coding problem and the equivalent linear program.

## Main declarations

- `Papers.«arxiv-2210.12135».sparseCodeCost`, `Papers.«arxiv-2210.12135».sparseCodeCost_def`,
  `Papers.«arxiv-2210.12135».sparseCodeCost_apply`,
  `Papers.«arxiv-2210.12135».sparseCodeCost_nonneg`,
  `Papers.«arxiv-2210.12135».sparseCodeMatrix`, `Papers.«arxiv-2210.12135».sparseCodeMatrix_def`,
  `Papers.«arxiv-2210.12135».sparseCodeMatrix_apply`,
  `Papers.«arxiv-2210.12135».sparseCodeMatrix_isSymm`,
  `Papers.«arxiv-2210.12135».sparseCodeMatrix_posSemidef`,
  `Papers.«arxiv-2210.12135».sparseCodeMatrix_eq_of_isKantorovichOptimalTransportMap`.
- `Papers.«arxiv-2210.12135».sparseCodingObj`, `Papers.«arxiv-2210.12135».sparseCodingObj_def`,
  `Papers.«arxiv-2210.12135».sparseCodingFeasible`,
  `Papers.«arxiv-2210.12135».sparseCodingFeasible_def`,
  `Papers.«arxiv-2210.12135».mem_sparseCodingFeasible_iff`,
  `Papers.«arxiv-2210.12135».sparseCodingBaryFeasible`,
  `Papers.«arxiv-2210.12135».sparseCodingBaryFeasible_def`,
  `Papers.«arxiv-2210.12135».mem_sparseCodingBaryFeasible_iff`,
  `Papers.«arxiv-2210.12135».sparseCodingArgmin`,
  `Papers.«arxiv-2210.12135».sparseCodingArgmin_def`,
  `Papers.«arxiv-2210.12135».mem_sparseCodingArgmin_iff`,
  `Papers.«arxiv-2210.12135».sparseCodingBaryArgmin`,
  `Papers.«arxiv-2210.12135».sparseCodingBaryArgmin_def`,
  `Papers.«arxiv-2210.12135».mem_sparseCodingBaryArgmin_iff`,
  `Papers.«arxiv-2210.12135».lpObj`, `Papers.«arxiv-2210.12135».lpObj_def`,
  `Papers.«arxiv-2210.12135».sparseCodingObj_eq_lpObj`,
  `Papers.«arxiv-2210.12135».lpFeasible`, `Papers.«arxiv-2210.12135».lpFeasible_def`,
  `Papers.«arxiv-2210.12135».mem_lpFeasible_iff`,
  `Papers.«arxiv-2210.12135».lpArgmin`, `Papers.«arxiv-2210.12135».lpArgmin_def`,
  `Papers.«arxiv-2210.12135».mem_lpArgmin_iff`.
- `Papers.«arxiv-2210.12135».proposition_1_sparse_coding_feasible_eq`,
  `Papers.«arxiv-2210.12135».proposition_1_sparse_coding_bary_feasible_eq`,
  `Papers.«arxiv-2210.12135».proposition_1_sparse_coding_lp`,
  `Papers.«arxiv-2210.12135».proposition_1_sparse_coding_lp_bary`,
  `Papers.«arxiv-2210.12135».proposition_1_sparse_coding_lp_of_open_convex`,
  `Papers.«arxiv-2210.12135».isCompact_simplex`,
  `Papers.«arxiv-2210.12135».isCompact_lpFeasible`,
  `Papers.«arxiv-2210.12135».exists_mem_lpArgmin`,
  `Papers.«arxiv-2210.12135».exists_mem_sparseCodingArgmin`.
- `Papers.«arxiv-2210.12135».exists_collinear_gaussian_sparse_coding_witness`.

## Source correspondence

- `arxiv.tex`, Section 3 (`eqn:SparseCode`, `prop:LP`,
  `eqn:SparseCodeLP`) and Appendix A (`eqn:SparseCodeAppdx`, assumptions A1–A3).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2210_12135

/-! ### 1. Cost Vector and Barycentric Gram Matrix -/

section SparseCodingDefs

/-- The sparse coding linear cost vector `c j = w2Sq (D j) μ` recording the squared quadratic
Wasserstein distances from each dictionary atom `D j` to the target measure `μ`. -/
def sparseCodeCost {d m : ℕ} (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Fin m → ℝ :=
  fun j ↦ w2Sq (D j) μ

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».sparseCodeCost`. -/
theorem sparseCodeCost_def {d m : ℕ} (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    sparseCodeCost D μ = fun j ↦ w2Sq (D j) μ :=
  rfl

/-- Coordinate evaluation of `Papers.«arxiv-2210.12135».sparseCodeCost`. -/
@[simp]
theorem sparseCodeCost_apply {d m : ℕ} (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (j : Fin m) :
    sparseCodeCost D μ j = w2Sq (D j) μ :=
  rfl

/-- Every coordinate of `sparseCodeCost D μ` is nonnegative. -/
theorem sparseCodeCost_nonneg {d m : ℕ} (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (j : Fin m) :
    0 ≤ sparseCodeCost D μ j :=
  w2Sq_nonneg (D j) μ

/-- The barycentric Gram matrix `A ∈ ℝ^{m × m}` associated with a target measure `μ` and fixed
dictionary `D`, with `(j, l)`-entry
`∫ x, ⟪brenierMap μ (D j) x - x, brenierMap μ (D l) x - x⟫ ∂μ`. -/
def sparseCodeMatrix {d m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d))) : Matrix (Fin m) (Fin m) ℝ :=
  MeasureTheory.barycentricGramMatrix μ D

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».sparseCodeMatrix`. -/
theorem sparseCodeMatrix_def {d m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d))) :
    sparseCodeMatrix μ D = MeasureTheory.barycentricGramMatrix μ D :=
  rfl

/-- Entrywise evaluation of `Papers.«arxiv-2210.12135».sparseCodeMatrix`. -/
theorem sparseCodeMatrix_apply {d m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d))) (j l : Fin m) :
    sparseCodeMatrix μ D j l =
      ∫ x, inner ℝ (MeasureTheory.brenierMap μ (D j) x - x)
        (MeasureTheory.brenierMap μ (D l) x - x) ∂μ :=
  rfl

/-- The sparse coding Gram matrix `sparseCodeMatrix μ D` is symmetric. -/
theorem sparseCodeMatrix_isSymm {d m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d))) :
    (sparseCodeMatrix μ D).IsSymm :=
  MeasureTheory.barycentricGramMatrix_isSymm μ D

/-- When `μ` is an absolutely continuous probability measure with finite second moment and every
dictionary atom `D j` is a probability measure with finite second moment, `sparseCodeMatrix μ D`
is positive semidefinite. -/
theorem sparseCodeMatrix_posSemidef {d m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsProbabilityMeasure μ] (hμ : μ ≪ MeasureTheory.volume)
    (hμ2 : TauCeti.HasFiniteMoment 2 μ)
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j)) :
    (sparseCodeMatrix μ D).PosSemidef :=
  MeasureTheory.barycentricGramMatrix_posSemidef hμ hμ2 hD

/-- **Uniqueness of the sparse coding Gram matrix.** When `μ` is an absolutely continuous
probability measure with finite second moment and every `D j` is a probability measure with finite
second moment, `sparseCodeMatrix μ D` agrees with the Gram matrix built from any family `T` of
quadratic Kantorovich optimal transport maps from `μ` to `D j`. -/
theorem sparseCodeMatrix_eq_of_isKantorovichOptimalTransportMap {d m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsProbabilityMeasure μ] (hμ : μ ≪ MeasureTheory.volume)
    (hμ2 : TauCeti.HasFiniteMoment 2 μ)
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    {T : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hT : ∀ j, TauCeti.IsKantorovichOptimalTransportMap
      (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ (D j) (T j)) :
    sparseCodeMatrix μ D =
      Matrix.of fun j l ↦ ∫ x, inner ℝ (T j x - x) (T l x - x) ∂μ := by
  ext j l
  rw [sparseCodeMatrix_apply, Matrix.of_apply]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [MeasureTheory.brenierMap_ae_eq hμ hμ2 (hD j).1 (hD j).2 (hT j),
    MeasureTheory.brenierMap_ae_eq hμ hμ2 (hD l).1 (hD l).2 (hT l)] with x hxj hxl
  rw [hxj, hxl]

end SparseCodingDefs

/-! ### 2. Constrained Sparse Coding Problem and Linear Program -/

section LinearProgram

/-- The geometric sparse coding objective `∑ j, lam j * w2Sq (D j) μ` for a fixed dictionary `D`
and target measure `μ`. -/
def sparseCodingObj {d m : ℕ} (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (lam : Fin m → ℝ) : ℝ :=
  ∑ j, lam j * w2Sq (D j) μ

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».sparseCodingObj`. -/
theorem sparseCodingObj_def {d m : ℕ} (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (lam : Fin m → ℝ) :
    sparseCodingObj D μ lam = ∑ j, lam j * w2Sq (D j) μ :=
  rfl

/-- Feasible set for exact barycentric sparse coding in relational form: simplex weight vectors
`lam` such that `μ` is a quadratic Wasserstein barycenter of `(D, lam)`. -/
def sparseCodingFeasible {d m : ℕ} (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Set (Fin m → ℝ) :=
  {lam | lam ∈ simplex m ∧ IsBary D lam μ}

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».sparseCodingFeasible`. -/
theorem sparseCodingFeasible_def {d m : ℕ} (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    sparseCodingFeasible D μ = {lam | lam ∈ simplex m ∧ IsBary D lam μ} :=
  rfl

/-- Characterization of membership in `Papers.«arxiv-2210.12135».sparseCodingFeasible`. -/
@[simp]
theorem mem_sparseCodingFeasible_iff {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {lam : Fin m → ℝ} :
    lam ∈ sparseCodingFeasible D μ ↔ lam ∈ simplex m ∧ IsBary D lam μ :=
  Iff.rfl

/-- Feasible set for exact barycentric sparse coding written with the barycenter operator `bary`:
simplex weight vectors `lam` satisfying `μ = bary D lam hD hlam`. -/
def sparseCodingBaryFeasible {d m : ℕ} (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j)) :
    Set (Fin m → ℝ) :=
  {lam | ∃ hlam : lam ∈ simplex m, μ = bary D lam hD hlam}

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».sparseCodingBaryFeasible`. -/
theorem sparseCodingBaryFeasible_def {d m : ℕ} (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j)) :
    sparseCodingBaryFeasible D μ hD =
      {lam | ∃ hlam : lam ∈ simplex m, μ = bary D lam hD hlam} :=
  rfl

/-- Characterization of membership in `Papers.«arxiv-2210.12135».sparseCodingBaryFeasible`. -/
theorem mem_sparseCodingBaryFeasible_iff {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j)}
    {lam : Fin m → ℝ} :
    lam ∈ sparseCodingBaryFeasible D μ hD ↔ ∃ hlam : lam ∈ simplex m, μ = bary D lam hD hlam :=
  Iff.rfl

/-- Set of global minimizers of `sparseCodingObj D μ` over `sparseCodingFeasible D μ`. -/
def sparseCodingArgmin {d m : ℕ} (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Set (Fin m → ℝ) :=
  {lam ∈ sparseCodingFeasible D μ | IsMinOn (sparseCodingObj D μ) (sparseCodingFeasible D μ) lam}

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».sparseCodingArgmin`. -/
theorem sparseCodingArgmin_def {d m : ℕ} (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    sparseCodingArgmin D μ =
      {lam ∈ sparseCodingFeasible D μ |
        IsMinOn (sparseCodingObj D μ) (sparseCodingFeasible D μ) lam} :=
  rfl

/-- Characterization of membership in `Papers.«arxiv-2210.12135».sparseCodingArgmin`. -/
@[simp]
theorem mem_sparseCodingArgmin_iff {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {lam : Fin m → ℝ} :
    lam ∈ sparseCodingArgmin D μ ↔
      lam ∈ sparseCodingFeasible D μ ∧
        IsMinOn (sparseCodingObj D μ) (sparseCodingFeasible D μ) lam :=
  Iff.rfl

/-- Set of global minimizers of `sparseCodingObj D μ` over `sparseCodingBaryFeasible D μ hD`. -/
def sparseCodingBaryArgmin {d m : ℕ} (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j)) :
    Set (Fin m → ℝ) :=
  {lam ∈ sparseCodingBaryFeasible D μ hD |
    IsMinOn (sparseCodingObj D μ) (sparseCodingBaryFeasible D μ hD) lam}

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».sparseCodingBaryArgmin`. -/
theorem sparseCodingBaryArgmin_def {d m : ℕ} (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j)) :
    sparseCodingBaryArgmin D μ hD =
      {lam ∈ sparseCodingBaryFeasible D μ hD |
        IsMinOn (sparseCodingObj D μ) (sparseCodingBaryFeasible D μ hD) lam} :=
  rfl

/-- Characterization of membership in `Papers.«arxiv-2210.12135».sparseCodingBaryArgmin`. -/
@[simp]
theorem mem_sparseCodingBaryArgmin_iff {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j)}
    {lam : Fin m → ℝ} :
    lam ∈ sparseCodingBaryArgmin D μ hD ↔
      lam ∈ sparseCodingBaryFeasible D μ hD ∧
        IsMinOn (sparseCodingObj D μ) (sparseCodingBaryFeasible D μ hD) lam :=
  Iff.rfl

/-- Linear objective function `lam ↦ dotProduct lam c` of the sparse coding linear program. -/
def lpObj {m : ℕ} (c lam : Fin m → ℝ) : ℝ :=
  dotProduct lam c

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».lpObj`. -/
theorem lpObj_def {m : ℕ} (c lam : Fin m → ℝ) : lpObj c lam = dotProduct lam c :=
  rfl

/-- The sparse coding objective `sparseCodingObj D μ lam` coincides with the linear program
objective `lpObj (sparseCodeCost D μ) lam`. -/
theorem sparseCodingObj_eq_lpObj {d m : ℕ} (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (lam : Fin m → ℝ) :
    sparseCodingObj D μ lam = lpObj (sparseCodeCost D μ) lam :=
  rfl

/-- Feasible polyhedron `{lam ∈ simplex m | A.mulVec lam = 0}` of the sparse coding linear
program. -/
def lpFeasible {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : Set (Fin m → ℝ) :=
  {lam | lam ∈ simplex m ∧ A.mulVec lam = 0}

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».lpFeasible`. -/
theorem lpFeasible_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    lpFeasible A = {lam | lam ∈ simplex m ∧ A.mulVec lam = 0} :=
  rfl

/-- Characterization of membership in `Papers.«arxiv-2210.12135».lpFeasible`. -/
@[simp]
theorem mem_lpFeasible_iff {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} :
    lam ∈ lpFeasible A ↔ lam ∈ simplex m ∧ A.mulVec lam = 0 :=
  Iff.rfl

/-- Set of global minimizers of `lpObj c` over `lpFeasible A`. -/
def lpArgmin {m : ℕ} (c : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) : Set (Fin m → ℝ) :=
  {lam ∈ lpFeasible A | IsMinOn (lpObj c) (lpFeasible A) lam}

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».lpArgmin`. -/
theorem lpArgmin_def {m : ℕ} (c : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    lpArgmin c A = {lam ∈ lpFeasible A | IsMinOn (lpObj c) (lpFeasible A) lam} :=
  rfl

/-- Characterization of membership in `Papers.«arxiv-2210.12135».lpArgmin`. -/
@[simp]
theorem mem_lpArgmin_iff {m : ℕ} {c : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} :
    lam ∈ lpArgmin c A ↔ lam ∈ lpFeasible A ∧ IsMinOn (lpObj c) (lpFeasible A) lam :=
  Iff.rfl

end LinearProgram

/-! ### 3. Linear Program Equivalence and Existence of Minimizers -/

section PropositionOne

/-- **Feasible-set equivalence (relational form).** Under barycentric coding regularity
`MeasureTheory.IsBarycentricCodingRegular D μ`, the feasible set `sparseCodingFeasible D μ`
equals the linear program feasible set `lpFeasible (sparseCodeMatrix μ D)`. -/
theorem proposition_1_sparse_coding_feasible_eq {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hreg : MeasureTheory.IsBarycentricCodingRegular D μ) :
    sparseCodingFeasible D μ = lpFeasible (sparseCodeMatrix μ D) := by
  ext lam
  simp only [mem_sparseCodingFeasible_iff, mem_lpFeasible_iff]
  refine and_congr_right fun hlam ↦ ?_
  rw [isBary_iff, sparseCodeMatrix_def]
  exact MeasureTheory.werenski_isWassersteinBarycenter_iff_mulVec_eq_zero hreg hlam

/-- **Feasible-set equivalence (barycenter-operator form).** Under
`MeasureTheory.IsBarycentricCodingRegular D μ`, the feasible set
`sparseCodingBaryFeasible D μ _` defined by `μ = bary D lam _ hlam` coincides with
`lpFeasible (sparseCodeMatrix μ D)`. -/
theorem proposition_1_sparse_coding_bary_feasible_eq {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hreg : MeasureTheory.IsBarycentricCodingRegular D μ) :
    sparseCodingBaryFeasible D μ
      (fun j ↦ ⟨hreg.isProbabilityMeasure_atom j, hreg.hasFiniteMoment_atom j⟩) =
      lpFeasible (sparseCodeMatrix μ D) := by
  rw [← proposition_1_sparse_coding_feasible_eq hreg]
  ext lam
  rw [mem_sparseCodingBaryFeasible_iff, mem_sparseCodingFeasible_iff]
  constructor
  · rintro ⟨hlam, hμ⟩
    exact ⟨hlam, hμ.symm ▸ bary_isBary D lam _ hlam⟩
  · rintro ⟨hlam, hbary⟩
    obtain ⟨j₀, hj₀⟩ := (mem_simplex_iff.1 hlam).exists_pos
    exact ⟨hlam, (isBary_iff_eq_bary _ hlam ⟨j₀, hj₀, hreg.absolutelyContinuous_atom j₀⟩).1 hbary⟩

/-- **Linear program equivalence for sparse coding (relational form).** Under
`MeasureTheory.IsBarycentricCodingRegular D μ`, the minimizers of the exact-reconstruction sparse
coding problem coincide with the minimizers of the linear program with cost
`sparseCodeCost D μ` and constraint matrix `sparseCodeMatrix μ D`. -/
theorem proposition_1_sparse_coding_lp {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hreg : MeasureTheory.IsBarycentricCodingRegular D μ) :
    sparseCodingArgmin D μ = lpArgmin (sparseCodeCost D μ) (sparseCodeMatrix μ D) := by
  have hobj : sparseCodingObj D μ = lpObj (sparseCodeCost D μ) :=
    funext (sparseCodingObj_eq_lpObj D μ)
  ext lam
  simp only [mem_sparseCodingArgmin_iff, mem_lpArgmin_iff,
    proposition_1_sparse_coding_feasible_eq hreg, hobj]

/-- **Linear program equivalence for sparse coding (barycenter-operator form).** Under
`MeasureTheory.IsBarycentricCodingRegular D μ`, the minimizers of the exact-reconstruction sparse
coding problem formulated with `μ = bary D lam _ hlam` coincide with the minimizers of the linear
program with cost `sparseCodeCost D μ` and constraint matrix `sparseCodeMatrix μ D`. -/
theorem proposition_1_sparse_coding_lp_bary {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hreg : MeasureTheory.IsBarycentricCodingRegular D μ) :
    sparseCodingBaryArgmin D μ
      (fun j ↦ ⟨hreg.isProbabilityMeasure_atom j, hreg.hasFiniteMoment_atom j⟩) =
      lpArgmin (sparseCodeCost D μ) (sparseCodeMatrix μ D) := by
  have hobj : sparseCodingObj D μ = lpObj (sparseCodeCost D μ) :=
    funext (sparseCodingObj_eq_lpObj D μ)
  ext lam
  simp only [mem_sparseCodingBaryArgmin_iff, mem_lpArgmin_iff,
    proposition_1_sparse_coding_bary_feasible_eq hreg, hobj]

/-- **Generalized linear program equivalence on an open convex support.** Without requiring uniform
density bounds or Hölder regularity, if `μ` and every `D j` are probability measures with finite
second moments supported on `Ω` (either `Set.univ` or bounded, open, and convex) with `μ ≪ volume`
and `μ` having full support on `Ω` (`∀ U, IsOpen U → (U ∩ Ω).Nonempty → 0 < μ U`), then
`sparseCodingArgmin D μ` equals the linear program argmin set
`lpArgmin (sparseCodeCost D μ) (sparseCodeMatrix μ D)`. -/
theorem proposition_1_sparse_coding_lp_of_open_convex {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsProbabilityMeasure μ] (hμac : μ ≪ MeasureTheory.volume)
    (hμ2 : TauCeti.HasFiniteMoment 2 μ)
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Ω = Set.univ ∨ (IsOpen Ω ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω))
    (hμΩ : μ Ωᶜ = 0) (hDΩ : ∀ j, D j Ωᶜ = 0)
    (hsupp : ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → (U ∩ Ω).Nonempty → 0 < μ U) :
    sparseCodingArgmin D μ = lpArgmin (sparseCodeCost D μ) (sparseCodeMatrix μ D) := by
  have hfeas : sparseCodingFeasible D μ = lpFeasible (sparseCodeMatrix μ D) := by
    ext lam
    simp only [mem_sparseCodingFeasible_iff, mem_lpFeasible_iff]
    refine and_congr_right fun hlam ↦ ?_
    rw [isBary_iff, sparseCodeMatrix_def,
      MeasureTheory.isWassersteinBarycenter_iff_quadraticForm_eq_zero_of_open_convex
        hμac hμ2 hD hΩ hμΩ hDΩ hsupp hlam,
      ← MeasureTheory.mulVec_barycentricGramMatrix_eq_zero_iff hμac hμ2 hD lam]
  have hobj : sparseCodingObj D μ = lpObj (sparseCodeCost D μ) :=
    funext (sparseCodingObj_eq_lpObj D μ)
  ext lam
  simp only [mem_sparseCodingArgmin_iff, mem_lpArgmin_iff, hfeas, hobj]

/-- The discrete probability simplex `simplex m` is compact in `Fin m → ℝ`. -/
theorem isCompact_simplex {m : ℕ} : IsCompact (simplex m) := by
  have hbox : IsCompact (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : simplex m ⊆ Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1 := by
    intro x hx j _
    have hxw := mem_simplex_iff.1 hx
    exact ⟨hxw.nonneg j, hxw.le_one j⟩
  have hclosed : IsClosed (simplex m) := by
    have heq : simplex m =
        (⋂ j : Fin m, {x : Fin m → ℝ | 0 ≤ x j}) ∩ {x : Fin m → ℝ | ∑ j, x j = 1} := by
      ext x
      simp [mem_simplex_iff, MeasureTheory.isSimplexWeight_iff]
    rw [heq]
    refine IsClosed.inter
      (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j))
      (isClosed_eq (by fun_prop) continuous_const)
  exact hbox.of_isClosed_subset hclosed hsub

/-- The feasible set `lpFeasible A` of the sparse coding linear program is compact. -/
theorem isCompact_lpFeasible {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    IsCompact (lpFeasible A) := by
  have hcont : Continuous (fun lam : Fin m → ℝ ↦ A.mulVec lam) := by
    refine continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hclosed : IsClosed {lam : Fin m → ℝ | A.mulVec lam = 0} :=
    isClosed_eq hcont continuous_const
  exact isCompact_simplex.inter_right hclosed

/-- Whenever the linear program feasible set `lpFeasible A` is nonempty, `lpArgmin c A` is
nonempty. -/
theorem exists_mem_lpArgmin {m : ℕ} (c : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (hne : (lpFeasible A).Nonempty) :
    (lpArgmin c A).Nonempty := by
  have hcont : Continuous (lpObj c) := by
    change Continuous (fun lam : Fin m → ℝ ↦ ∑ j, lam j * c j)
    fun_prop
  obtain ⟨lam, hmem, hmin⟩ := (isCompact_lpFeasible A).exists_isMinOn hne hcont.continuousOn
  exact ⟨lam, hmem, hmin⟩

/-- Under `MeasureTheory.IsBarycentricCodingRegular D μ`, whenever the linear program feasible set
`lpFeasible (sparseCodeMatrix μ D)` is nonempty, `sparseCodingArgmin D μ` is nonempty. -/
theorem exists_mem_sparseCodingArgmin {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hreg : MeasureTheory.IsBarycentricCodingRegular D μ)
    (hne : (lpFeasible (sparseCodeMatrix μ D)).Nonempty) :
    (sparseCodingArgmin D μ).Nonempty := by
  rw [proposition_1_sparse_coding_lp hreg]
  exact exists_mem_lpArgmin (sparseCodeCost D μ) (sparseCodeMatrix μ D) hne

end PropositionOne

/-! ### 4. Non-Degenerate Collinear Gaussian Witness -/

section GaussianWitness

private def coordEquiv1D : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

private theorem coordEquiv1D_symm_apply (x : EuclideanSpace ℝ (Fin 1)) :
    coordEquiv1D.symm x = x 0 :=
  rfl

private theorem measurePreserving_coordEquiv1D :
    MeasurePreserving coordEquiv1D volume volume :=
  (PiLp.volume_preserving_toLp (Fin 1)).comp ((volume_preserving_funUnique (Fin 1) ℝ).symm _)

private theorem norm_coordEquiv1D (t : ℝ) : ‖coordEquiv1D t‖ = |t| := by
  rw [EuclideanSpace.norm_eq]
  simp [coordEquiv1D, Real.sqrt_sq_eq_abs]

private theorem inner_coordEquiv1D (s t : ℝ) :
    inner ℝ (coordEquiv1D s) (coordEquiv1D t) = s * t := by
  rw [PiLp.inner_apply]
  simp [coordEquiv1D, mul_comm]

private def gauss1DPDF (a : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (√(2 * Real.pi))⁻¹ * Real.exp (-(x 0 - a) ^ 2 / 2)

private def gauss1D (a : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (gauss1DPDF a x))

private theorem gauss1D_eq_map (a : ℝ) : (gaussianReal a 1).map coordEquiv1D = gauss1D a := by
  rw [gaussianReal_of_var_ne_zero a one_ne_zero, MeasurableEquiv.map_withDensity,
    measurePreserving_coordEquiv1D.map_eq]
  congr 1
  ext x
  simp [gauss1DPDF, gaussianPDF, gaussianPDFReal, coordEquiv1D_symm_apply]

private theorem isProbabilityMeasure_gauss1D (a : ℝ) : IsProbabilityMeasure (gauss1D a) := by
  rw [← gauss1D_eq_map]
  exact (Measure.isProbabilityMeasure_map_iff coordEquiv1D.measurable.aemeasurable).2 inferInstance

private theorem memLp_id_gauss1D (a : ℝ) : MemLp id 2 (gauss1D a) := by
  rw [← gauss1D_eq_map,
    memLp_map_measure_iff aestronglyMeasurable_id coordEquiv1D.measurable.aemeasurable]
  refine (memLp_id_gaussianReal 2).congr_eNorm coordEquiv1D.measurable.aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  simp only [Function.comp_apply, id_eq]
  change ‖t‖ₑ = (‖coordEquiv1D t‖₊ : ℝ≥0∞)
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, norm_coordEquiv1D, Real.eNorm_eq_ofReal_abs]

private theorem hasFiniteMoment_gauss1D (a : ℝ) : TauCeti.HasFiniteMoment 2 (gauss1D a) := by
  refine TauCeti.hasFiniteMoment_def.2 ⟨0, (memLp_id_gauss1D a).congr_eNorm
    measurable_edist_right.aestronglyMeasurable (.of_forall fun y ↦ ?_)⟩
  simp [eDist_eq_eNorm_sub]

private theorem gauss1D_eq_map_translate (a : ℝ) :
    (gauss1D 0).map (fun x ↦ x + coordEquiv1D a) = gauss1D a := by
  rw [← gauss1D_eq_map 0, ← gauss1D_eq_map a,
    Measure.map_map (measurable_add_const _) coordEquiv1D.measurable]
  have hcomp : (fun x ↦ x + coordEquiv1D a) ∘ coordEquiv1D = coordEquiv1D ∘ (· + a) := by
    ext t i
    fin_cases i
    rfl
  rw [hcomp, ← Measure.map_map coordEquiv1D.measurable (measurable_add_const a),
    gaussianReal_map_add_const a, zero_add]

private theorem gauss1DPDF_le (a : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    gauss1DPDF a x ≤ (√(2 * Real.pi))⁻¹ :=
  mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by norm_num)))

private theorem holderOnWith_gauss1DPDF (a : ℝ) :
    HolderOnWith ⟨(√(2 * Real.pi))⁻¹, by positivity⟩ 1 (gauss1DPDF a) Set.univ := by
  have hexp_lip : LipschitzWith 1 (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) := by
    have hexp_diff : Differentiable ℝ (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) := by fun_prop
    refine lipschitzWith_of_nnNorm_deriv_le hexp_diff fun t ↦ ?_
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) (-t * Real.exp (-t ^ 2 / 2)) t := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2) (-t) t :=
        (((hasDerivAt_id t).pow 2).neg.div_const 2).congr_deriv (by simp; ring)
      simpa [mul_comm] using hd1.exp
    rw [← NNReal.coe_le_coe, coe_nnNorm, hd.deriv, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (Real.exp_pos _), show -t ^ 2 / 2 = -(t ^ 2 / 2) by ring, Real.exp_neg,
      NNReal.coe_one]
    have h1 : |t| ≤ 1 + t ^ 2 / 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
    have h2 : 1 + t ^ 2 / 2 ≤ Real.exp (t ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (t ^ 2 / 2)]
    exact mul_inv_le_one_of_le₀ (h1.trans h2) (Real.exp_pos _).le
  have hcoord_lip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 - a) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, sub_sub_sub_cancel_right, dist_eq_norm]
    exact PiLp.norm_apply_le (x - y) 0
  let C : ℝ≥0 := ⟨(√(2 * Real.pi))⁻¹, by positivity⟩
  have hmul_lip : LipschitzWith C (fun u : ℝ ↦ (√(2 * Real.pi))⁻¹ * u) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity), Real.dist_eq]
    rfl
  have hlip : LipschitzWith C (gauss1DPDF a) := by
    have hcomp := (hmul_lip.comp hexp_lip).comp hcoord_lip
    rw [mul_one, mul_one] at hcomp
    exact hcomp
  exact hlip.holderWith.holderOnWith Set.univ

private theorem isKantorovichOptimalTransportMap_add_const {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ2 : TauCeti.HasFiniteMoment 2 μ) (v : EuclideanSpace ℝ (Fin d)) :
    TauCeti.IsKantorovichOptimalTransportMap
      (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ (μ.map (· + v)) (· + v) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hμ_lp : MemLp id 2 μ := hμ2.memLp_id
  have hν_lp : MemLp id 2 (μ.map (· + v)) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id (measurable_add_const v).aemeasurable]
    exact hμ_lp.add (memLp_const v)
  have hT_law : HasLaw (· + v) (μ.map (· + v)) μ :=
    ⟨(measurable_add_const v).aemeasurable, rfl⟩
  let u : E → EReal := fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪x, v⟫ : ℝ) : EReal)
  have hsub : ∀ x : E, x + v ∈ TauCeti.subdifferential (innerₗ E) u x := by
    intro x
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun x' ↦ ?_⟩
    dsimp only [u]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply]
    have hinner : ⟪x' - x, x + v⟫ = ⟪x', x⟫ - ‖x‖ ^ 2 + ⟪x', v⟫ - ⟪x, v⟫ := by
      rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
      ring
    have hsq : ‖x' - x‖ ^ 2 = ‖x'‖ ^ 2 - 2 * ⟪x', x⟫ + ‖x‖ ^ 2 := norm_sub_sq_real x' x
    nlinarith [sq_nonneg ‖x' - x‖]
  exact TauCeti.isKantorovichOptimalTransportMap_of_ae_mem_subdifferential hμ_lp hν_lp hT_law
    (.of_forall hsub)

private theorem isKantorovichOptimalTransportMap_gauss1D (a : ℝ) :
    TauCeti.IsKantorovichOptimalTransportMap
      (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) (gauss1D 0) (gauss1D a)
      (fun x ↦ x + coordEquiv1D a) := by
  have := isProbabilityMeasure_gauss1D 0
  simpa only [gauss1D_eq_map_translate a] using
    isKantorovichOptimalTransportMap_add_const (hasFiniteMoment_gauss1D 0) (coordEquiv1D a)

private theorem w2Sq_gauss1D_zero (a : ℝ) : w2Sq (gauss1D a) (gauss1D 0) = a ^ 2 := by
  have h0prob : IsProbabilityMeasure (gauss1D 0) := isProbabilityMeasure_gauss1D 0
  have h0ac : gauss1D 0 ≪ volume := withDensity_absolutelyContinuous volume _
  have hbren :
      MeasureTheory.brenierMap (gauss1D 0) (gauss1D a) =ᵐ[gauss1D 0]
        fun x ↦ x + coordEquiv1D a :=
    MeasureTheory.brenierMap_ae_eq h0ac (hasFiniteMoment_gauss1D 0)
      (isProbabilityMeasure_gauss1D a) (hasFiniteMoment_gauss1D a)
      (isKantorovichOptimalTransportMap_gauss1D a)
  rw [w2Sq_comm, w2Sq_def,
    ← MeasureTheory.integral_norm_brenierMap_sub_sq h0ac (hasFiniteMoment_gauss1D 0)
      (isProbabilityMeasure_gauss1D a) (hasFiniteMoment_gauss1D a)]
  have hcongr :
      ∫ x, ‖MeasureTheory.brenierMap (gauss1D 0) (gauss1D a) x - x‖ ^ 2 ∂(gauss1D 0) =
        ∫ _x, a ^ 2 ∂(gauss1D 0) := by
    refine integral_congr_ae ?_
    filter_upwards [hbren] with x hx
    rw [hx, add_sub_cancel_left, norm_coordEquiv1D, sq_abs]
  rw [hcongr, integral_const]
  simp

/-- **Non-degenerate collinear Gaussian witness.** On `EuclideanSpace ℝ (Fin 1)`, the three
distinct unit-variance Gaussians `D = ![N(-2, 1), N(0, 1), N(2, 1)]` and target `μ = N(0, 1)`
satisfy `MeasureTheory.IsBarycentricCodingRegular D μ`, have cost vector `![4, 0, 4]` and Gram
matrix `![![4, 0, -4], ![0, 0, 0], ![-4, 0, 4]]`, admit multiple distinct feasible barycentric
representations (`![1 / 2, 0, 1 / 2]` and `![0, 1, 0]`), and have unique sparse coding and linear
program minimizer `![0, 1, 0]`. -/
theorem exists_collinear_gaussian_sparse_coding_witness :
    ∃ (D : Fin 3 → Measure (EuclideanSpace ℝ (Fin 1)))
      (μ : Measure (EuclideanSpace ℝ (Fin 1))),
      Function.Injective D ∧
      MeasureTheory.IsBarycentricCodingRegular D μ ∧
      sparseCodeCost D μ = ![(4 : ℝ), 0, 4] ∧
      sparseCodeMatrix μ D = Matrix.of ![![(4 : ℝ), 0, -4], ![0, 0, 0], ![-4, 0, 4]] ∧
      (![(1 / 2 : ℝ), 0, 1 / 2] ∈ sparseCodingFeasible D μ) ∧
      (![(0 : ℝ), 1, 0] ∈ sparseCodingFeasible D μ) ∧
      sparseCodingArgmin D μ = {![(0 : ℝ), 1, 0]} ∧
      lpArgmin (sparseCodeCost D μ) (sparseCodeMatrix μ D) = {![(0 : ℝ), 1, 0]} := by
  let means : Fin 3 → ℝ := ![-2, 0, 2]
  let D : Fin 3 → Measure (EuclideanSpace ℝ (Fin 1)) := fun j ↦ gauss1D (means j)
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := gauss1D 0
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_gauss1D 0
  have hμ_ac : μ ≪ volume := withDensity_absolutelyContinuous volume _
  have hD_prob : ∀ j, IsProbabilityMeasure (D j) := fun j ↦ isProbabilityMeasure_gauss1D (means j)
  have hD_mom : ∀ j, TauCeti.HasFiniteMoment 2 (D j) := fun j ↦ hasFiniteMoment_gauss1D (means j)
  have hreg : MeasureTheory.IsBarycentricCodingRegular D μ := by
    have hμ_supp : ∀ U : Set (EuclideanSpace ℝ (Fin 1)),
        IsOpen U → (U ∩ Set.univ).Nonempty → 0 < μ U := by
      intro U hU hne
      have hcont : Continuous (gauss1DPDF 0) :=
        continuousOn_univ.1 ((holderOnWith_gauss1DPDF 0).continuousOn zero_lt_one)
      have hm : Measurable (fun x ↦ ENNReal.ofReal (gauss1DPDF 0 x)) :=
        ENNReal.measurable_ofReal.comp hcont.measurable
      dsimp only [μ, gauss1D]
      rw [withDensity_apply' _ U, lintegral_pos_iff_support hm]
      have hsup : Function.support (fun x ↦ ENNReal.ofReal (gauss1DPDF 0 x)) = Set.univ := by
        ext x
        simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true]
        exact (ENNReal.ofReal_pos.2 (by dsimp [gauss1DPDF]; positivity)).ne'
      rw [hsup, Measure.restrict_apply_univ]
      exact hU.measure_pos volume (by simpa using hne)
    refine ⟨hμ_prob, hD_prob, hasFiniteMoment_gauss1D 0, hD_mom, Set.univ, gauss1DPDF 0,
      fun j ↦ gauss1DPDF (means j), Or.inl rfl, by simp, fun _ ↦ by simp, hμ_supp,
      fun x ↦ by dsimp [gauss1DPDF]; positivity,
      fun j x ↦ by dsimp [gauss1DPDF]; positivity, rfl, fun _ ↦ rfl,
      ⟨(√(2 * Real.pi))⁻¹, fun x _ ↦ gauss1DPDF_le 0 x, fun j x _ ↦ gauss1DPDF_le (means j) x⟩,
      fun j x _ ↦ by dsimp [gauss1DPDF]; positivity,
      Or.inl ⟨rfl,
        fun _ ↦ ⟨Set.univ, Filter.univ_mem, _, 1, zero_lt_one, holderOnWith_gauss1DPDF 0⟩,
        fun j _ ↦ ⟨Set.univ, Filter.univ_mem, _, 1, zero_lt_one,
          holderOnWith_gauss1DPDF (means j)⟩⟩⟩
  have hcost : sparseCodeCost D μ = ![(4 : ℝ), 0, 4] := by
    ext j
    fin_cases j <;> simp [sparseCodeCost_apply, D, μ, means, w2Sq_gauss1D_zero] <;> norm_num
  have hmat :
      sparseCodeMatrix μ D = Matrix.of ![![(4 : ℝ), 0, -4], ![0, 0, 0], ![-4, 0, 4]] := by
    have hT : ∀ j : Fin 3, TauCeti.IsKantorovichOptimalTransportMap
        (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ (D j)
        (fun x ↦ x + coordEquiv1D (means j)) :=
      fun j ↦ isKantorovichOptimalTransportMap_gauss1D (means j)
    rw [sparseCodeMatrix_eq_of_isKantorovichOptimalTransportMap hμ_ac (hasFiniteMoment_gauss1D 0)
      (fun j ↦ ⟨hD_prob j, hD_mom j⟩) hT]
    ext j l
    simp only [Matrix.of_apply, add_sub_cancel_left, inner_coordEquiv1D, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    fin_cases j <;> fin_cases l <;> simp [means] <;> norm_num
  have hinj : Function.Injective D := by
    intro j l hjl
    have hdiag : sparseCodeMatrix μ D j j = sparseCodeMatrix μ D l l := by
      simp only [sparseCodeMatrix_apply, hjl]
    have hoff : sparseCodeMatrix μ D j l = sparseCodeMatrix μ D j j := by
      simp only [sparseCodeMatrix_apply, hjl]
    rw [hmat] at hdiag hoff
    fin_cases j <;> fin_cases l <;>
      solve | rfl | norm_num at hdiag | norm_num at hoff
  let lamHalf : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]
  let lamSparse : Fin 3 → ℝ := ![0, 1, 0]
  have hlamHalf_lp : lamHalf ∈ lpFeasible (sparseCodeMatrix μ D) := by
    rw [mem_lpFeasible_iff, mem_simplex_iff, MeasureTheory.isSimplexWeight_iff, hmat]
    refine ⟨⟨fun j ↦ ?_, ?_⟩, ?_⟩
    · fin_cases j <;> norm_num [lamHalf]
    · simp [Fin.sum_univ_three, lamHalf]; norm_num
    · ext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, lamHalf]
  have hlamSparse_lp : lamSparse ∈ lpFeasible (sparseCodeMatrix μ D) := by
    rw [mem_lpFeasible_iff, mem_simplex_iff, MeasureTheory.isSimplexWeight_iff, hmat]
    refine ⟨⟨fun j ↦ ?_, ?_⟩, ?_⟩
    · fin_cases j <;> norm_num [lamSparse]
    · simp [Fin.sum_univ_three, lamSparse]
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, lamSparse]
  have hlamHalf_feas : lamHalf ∈ sparseCodingFeasible D μ := by
    rwa [proposition_1_sparse_coding_feasible_eq hreg]
  have hlamSparse_feas : lamSparse ∈ sparseCodingFeasible D μ := by
    rwa [proposition_1_sparse_coding_feasible_eq hreg]
  have hlp_argmin : lpArgmin (sparseCodeCost D μ) (sparseCodeMatrix μ D) = {lamSparse} := by
    ext lam
    simp only [mem_lpArgmin_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hfeas, hmin⟩
      have hle : lpObj (sparseCodeCost D μ) lam ≤ lpObj (sparseCodeCost D μ) lamSparse :=
        hmin hlamSparse_lp
      have hsimp := mem_simplex_iff.1 (mem_lpFeasible_iff.1 hfeas).1
      have h0 : 0 ≤ lam 0 := hsimp.nonneg 0
      have h2 : 0 ≤ lam 2 := hsimp.nonneg 2
      have hsum : lam 0 + lam 1 + lam 2 = 1 := by
        simpa [Fin.sum_univ_three, add_assoc] using hsimp.sum_eq_one
      simp only [lpObj_def, dotProduct, Fin.sum_univ_three, hcost, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, lamSparse] at hle
      have hlam0 : lam 0 = 0 := by linarith
      have hlam2 : lam 2 = 0 := by linarith
      have hlam1 : lam 1 = 1 := by linarith
      ext j
      fin_cases j
      · simpa [lamSparse] using hlam0
      · simpa [lamSparse] using hlam1
      · simpa [lamSparse] using hlam2
    · rintro rfl
      refine ⟨hlamSparse_lp, fun lam hfeas ↦ ?_⟩
      have hsimp := mem_simplex_iff.1 (mem_lpFeasible_iff.1 hfeas).1
      have h0 : 0 ≤ lam 0 := hsimp.nonneg 0
      have h2 : 0 ≤ lam 2 := hsimp.nonneg 2
      change lpObj (sparseCodeCost D μ) lamSparse ≤ lpObj (sparseCodeCost D μ) lam
      simp only [lpObj_def, dotProduct, Fin.sum_univ_three, hcost, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, lamSparse]
      linarith
  have hsc_argmin : sparseCodingArgmin D μ = {lamSparse} := by
    rw [proposition_1_sparse_coding_lp hreg, hlp_argmin]
  exact ⟨D, μ, hinj, hreg, hcost, hmat, hlamHalf_feas, hlamSparse_feas, hsc_argmin, hlp_argmin⟩

end GaussianWitness

end Papers.arxiv_2210_12135
