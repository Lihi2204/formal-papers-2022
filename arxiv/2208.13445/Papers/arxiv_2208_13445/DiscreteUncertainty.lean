module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Biefel and Martin Schmidt,
   "On the Relation Between Affinely Adjustable Robust Linear Complementarity and Mixed-Integer
   Linear Feasibility Problems", arXiv:2208.13445 (v2), https://arxiv.org/abs/2208.13445.
   Original paper copyright (c) 2022 Christian Biefel and Martin Schmidt, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.Q0Matrix
public import Papers.arxiv_2208_13445.Defs

/-!
# Discrete Uncertainty Sets, Solvable Cones, and $Q_0$-Matrix Convex-Hull Solvability

This module formalizes Subsection 4.2 (*Discrete Uncertainty Sets*) of Christian Biefel and Martin
Schmidt, *"On the Relation Between Affinely Adjustable Robust Linear Complementarity and
Mixed-Integer Linear Feasibility Problems"* (`arXiv:2208.13445v2`).

Unlike classic robust linear optimization—where an uncertainty set $\mathcal{U}$ can always be
replaced by its convex hull $\mathrm{conv}(\mathcal{U})$—an uncertain linear complementarity
problem $\mathrm{LCP}(q + T u, M)$ may admit solutions at every point of a discrete set
$\mathcal{U}$ while failing to admit any solution at interior points of
$\mathrm{conv}(\mathcal{U})$. Using the solvable cone
$$K(M) = \{q \in \mathbb{R}^n \mid \mathrm{SOL}(q, M) \neq \emptyset\}$$
and the Cottle–Pang–Stone characterization ($K(M)$ is convex if and only if $M$ is a $Q_0$-matrix),
we prove that $Q_0$-matricity of $M$ suffices to extend pointwise solvability of
$\mathrm{LCP}(q + T u, M)$ from $\mathcal{U}$ to $\mathrm{conv}(\mathcal{U})$, and formalize the
two-dimensional counterexample showing sharpness when $M$ is not a $Q_0$-matrix.

## Main declarations

- **Uncertain LCP solvability and $K(M)$**:
  `Papers.arxiv_2208_13445.lcpSolvableCone_eq_setOf_lcpSolSet_nonempty`,
  `Papers.arxiv_2208_13445.exists_isLCPSolution_add_mulVec_iff_mem_lcpSolvableCone`,
  `Papers.arxiv_2208_13445.exists_isLCPSolution_add_smul_iff_mem_lcpSolvableCone`,
  `Papers.arxiv_2208_13445.convex_setOf_exists_isLCPSolution_of_isQ0Matrix`,
  `Papers.arxiv_2208_13445.convex_setOf_exists_isLCPSolution_smul_of_isQ0Matrix`.
- **Convex-hull solvability under $Q_0$-matrices**:
  `Papers.arxiv_2208_13445.exists_isLCPSolution_convexHull_of_isQ0Matrix`,
  `Papers.arxiv_2208_13445.forall_mem_convexHull_exists_isLCPSolution_iff_of_isQ0Matrix`,
  `Papers.arxiv_2208_13445.exists_isLCPSolution_convexHull_real_of_isQ0Matrix`,
  `Papers.arxiv_2208_13445.forall_mem_convexHull_real_exists_isLCPSolution_iff_of_isQ0Matrix`.
- **Discrete-uncertainty counterexample and $Q_0$-sharpness**:
  `Papers.arxiv_2208_13445.example2M`, `Papers.arxiv_2208_13445.example2q`,
  `Papers.arxiv_2208_13445.example2U`, `Papers.arxiv_2208_13445.example2q0`,
  `Papers.arxiv_2208_13445.example2T`, `Papers.arxiv_2208_13445.example2q_eq_add_smul`,
  `Papers.arxiv_2208_13445.example2q_eq_add_mulVec`,
  `Papers.arxiv_2208_13445.isLCPSolution_example2_pos_one`,
  `Papers.arxiv_2208_13445.isLCPSolution_example2_neg_one`,
  `Papers.arxiv_2208_13445.forall_mem_example2U_exists_isLCPSolution`,
  `Papers.arxiv_2208_13445.neg_half_mem_convexHull_example2U`,
  `Papers.arxiv_2208_13445.not_exists_isLCPSolution_example2_neg_half`,
  `Papers.arxiv_2208_13445.not_forall_mem_convexHull_example2U_exists_isLCPSolution`,
  `Papers.arxiv_2208_13445.not_isQ0Matrix_example2M`,
  `Papers.arxiv_2208_13445.not_convex_lcpSolvableCone_example2M`,
  `Papers.arxiv_2208_13445.witness_corollary1_fin_two`.

## Source correspondence

- `arXiv:2208.13445v2`, Section 4.2 (`remarks.tex`, lines 60–108):
  - Solvable cone $K(M) = \{q \in \mathbb{R}^n : \mathrm{SOL}(q, M) \neq \emptyset\}$ and citation
    of Cottle–Pang–Stone Proposition 3.2.1 (`remarks.tex`, lines 92–101):
    `Papers.arxiv_2208_13445.lcpSolvableCone_eq_setOf_lcpSolSet_nonempty`,
    `Papers.arxiv_2208_13445.exists_isLCPSolution_add_mulVec_iff_mem_lcpSolvableCone`,
    `Matrix.isQ0Matrix_iff_convex_lcpSolvableCone` (imported from
    `PaperLib.Optimization.Complementarity.Q0Matrix`),
    `Papers.arxiv_2208_13445.convex_setOf_exists_isLCPSolution_of_isQ0Matrix`.
  - Corollary 1 (`remarks.tex`, lines 103–107):
    `Papers.arxiv_2208_13445.exists_isLCPSolution_convexHull_of_isQ0Matrix`,
    `Papers.arxiv_2208_13445.forall_mem_convexHull_exists_isLCPSolution_iff_of_isQ0Matrix`,
    `Papers.arxiv_2208_13445.exists_isLCPSolution_convexHull_real_of_isQ0Matrix`,
    `Papers.arxiv_2208_13445.forall_mem_convexHull_real_exists_isLCPSolution_iff_of_isQ0Matrix`.
  - Example 2 (`remarks.tex`, lines 68–86): `Papers.arxiv_2208_13445.example2M`,
    `Papers.arxiv_2208_13445.example2q`, `Papers.arxiv_2208_13445.example2U`,
    `Papers.arxiv_2208_13445.example2q0`, `Papers.arxiv_2208_13445.example2T`,
    `Papers.arxiv_2208_13445.example2q_eq_add_mulVec`,
    `Papers.arxiv_2208_13445.isLCPSolution_example2_pos_one`,
    `Papers.arxiv_2208_13445.isLCPSolution_example2_neg_one`,
    `Papers.arxiv_2208_13445.forall_mem_example2U_exists_isLCPSolution`,
    `Papers.arxiv_2208_13445.neg_half_mem_convexHull_example2U`,
    `Papers.arxiv_2208_13445.not_exists_isLCPSolution_example2_neg_half`,
    `Papers.arxiv_2208_13445.not_forall_mem_convexHull_example2U_exists_isLCPSolution`,
    `Papers.arxiv_2208_13445.not_isQ0Matrix_example2M`,
    `Papers.arxiv_2208_13445.not_convex_lcpSolvableCone_example2M`,
    `Papers.arxiv_2208_13445.witness_corollary1_fin_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_13445

open Complementarity Matrix

/-! ### 1. Uncertain LCP pointwise solvability and the solvable cone $K(M)$ -/

section SolvableConeAndUncertainty

variable {ι κ : Type*} [Fintype ι]

/-- Identification of the solvable cone `Complementarity.lcpSolvableCone M` with the set of
right-hand sides `q` for which the deterministic solution set
`Papers.arxiv_2208_13445.lcpSolSet M q` is nonempty:
$K(M) = \{q \in \mathbb{R}^\iota \mid \mathrm{SOL}(q, M) \neq \emptyset\}$. -/
theorem lcpSolvableCone_eq_setOf_lcpSolSet_nonempty (M : Matrix ι ι ℝ) :
    lcpSolvableCone M = {q : ι → ℝ | (lcpSolSet M q).Nonempty} := by
  ext q
  simp only [mem_lcpSolvableCone_iff, Set.mem_ofPred_eq, Set.Nonempty, mem_lcpSolSet]

/-- For an affinely perturbed right-hand side $q(u) = q + T u$, the uncertain problem
$\mathrm{LCP}(q + T u, M)$ admits a solution if and only if $q + T u$ belongs to the solvable cone
`Complementarity.lcpSolvableCone M`. -/
theorem exists_isLCPSolution_add_mulVec_iff_mem_lcpSolvableCone [Fintype κ]
    {M : Matrix ι ι ℝ} {q : ι → ℝ} {T : Matrix ι κ ℝ} {u : κ → ℝ} :
    (∃ z : ι → ℝ, IsLCPSolution M (q + T *ᵥ u) z) ↔ q + T *ᵥ u ∈ lcpSolvableCone M :=
  mem_lcpSolvableCone_iff.symm

/-- For a one-dimensional affinely perturbed right-hand side $q(u) = q + u t$, the problem
$\mathrm{LCP}(q + u t, M)$ admits a solution if and only if $q + u t$ belongs to
`Complementarity.lcpSolvableCone M`. -/
theorem exists_isLCPSolution_add_smul_iff_mem_lcpSolvableCone
    {M : Matrix ι ι ℝ} {q t : ι → ℝ} {u : ℝ} :
    (∃ z : ι → ℝ, IsLCPSolution M (q + u • t) z) ↔ q + u • t ∈ lcpSolvableCone M :=
  mem_lcpSolvableCone_iff.symm

/-- When `M` is a $Q_0$-matrix, the set of uncertainty realizations `u : κ → ℝ` for which the
perturbed linear complementarity problem `LCP(M, q + T *ᵥ u)` admits a solution is convex. -/
theorem convex_setOf_exists_isLCPSolution_of_isQ0Matrix [Fintype κ] {M : Matrix ι ι ℝ}
    (hM : M.IsQ0Matrix) {q : ι → ℝ} {T : Matrix ι κ ℝ} :
    Convex ℝ {u : κ → ℝ | ∃ z : ι → ℝ, IsLCPSolution M (q + T *ᵥ u) z} := by
  have hK : Convex ℝ (lcpSolvableCone M) := Matrix.isQ0Matrix_iff_convex_lcpSolvableCone.mp hM
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  change q + T *ᵥ (a • u₁ + b • u₂) ∈ lcpSolvableCone M
  have hmem := hK (mem_lcpSolvableCone_iff.mpr hu₁) (mem_lcpSolvableCone_iff.mpr hu₂) ha hb hab
  have haff : a • (q + T *ᵥ u₁) + b • (q + T *ᵥ u₂) = q + T *ᵥ (a • u₁ + b • u₂) := by
    ext i
    simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination q i * hab
  exact haff ▸ hmem

/-- Scalar perturbation companion of
`Papers.arxiv_2208_13445.convex_setOf_exists_isLCPSolution_of_isQ0Matrix`: when `M` is a
$Q_0$-matrix, `{u : ℝ | ∃ z, Complementarity.IsLCPSolution M (q + u • t) z}` is convex. -/
theorem convex_setOf_exists_isLCPSolution_smul_of_isQ0Matrix {M : Matrix ι ι ℝ}
    (hM : M.IsQ0Matrix) {q t : ι → ℝ} :
    Convex ℝ {u : ℝ | ∃ z : ι → ℝ, IsLCPSolution M (q + u • t) z} := by
  have hK : Convex ℝ (lcpSolvableCone M) := Matrix.isQ0Matrix_iff_convex_lcpSolvableCone.mp hM
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  change q + (a • u₁ + b • u₂) • t ∈ lcpSolvableCone M
  have hmem := hK (mem_lcpSolvableCone_iff.mpr hu₁) (mem_lcpSolvableCone_iff.mpr hu₂) ha hb hab
  have haff : a • (q + u₁ • t) + b • (q + u₂ • t) = q + (a • u₁ + b • u₂) • t := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination q i * hab
  exact haff ▸ hmem

end SolvableConeAndUncertainty

/-! ### 2. Convex-hull solvability under $Q_0$-matrices -/

section ConvexHullSolvability

variable {ι κ : Type*} [Fintype ι]

/-- If `M` is a $Q_0$-matrix and the uncertain linear complementarity problem `LCP(M, q + T *ᵥ u)`
has a solution for every realization `u ∈ U`, then `LCP(M, q + T *ᵥ u)` has a solution for every
`u ∈ convexHull ℝ U`. -/
theorem exists_isLCPSolution_convexHull_of_isQ0Matrix [Fintype κ] {M : Matrix ι ι ℝ}
    (hM : M.IsQ0Matrix) {q : ι → ℝ} {T : Matrix ι κ ℝ} {U : Set (κ → ℝ)}
    (hU : ∀ u ∈ U, ∃ z : ι → ℝ, IsLCPSolution M (q + T *ᵥ u) z) :
    ∀ u ∈ convexHull ℝ U, ∃ z : ι → ℝ, IsLCPSolution M (q + T *ᵥ u) z :=
  convexHull_min (fun u hu ↦ hU u hu) (convex_setOf_exists_isLCPSolution_of_isQ0Matrix hM)

/-- Under a $Q_0$-matrix `M`, pointwise solvability of `LCP(M, q + T *ᵥ u)` over `convexHull ℝ U`
is equivalent to pointwise solvability over `U`. -/
theorem forall_mem_convexHull_exists_isLCPSolution_iff_of_isQ0Matrix [Fintype κ]
    {M : Matrix ι ι ℝ} (hM : M.IsQ0Matrix) {q : ι → ℝ} {T : Matrix ι κ ℝ} {U : Set (κ → ℝ)} :
    (∀ u ∈ convexHull ℝ U, ∃ z : ι → ℝ, IsLCPSolution M (q + T *ᵥ u) z) ↔
      ∀ u ∈ U, ∃ z : ι → ℝ, IsLCPSolution M (q + T *ᵥ u) z :=
  ⟨fun h u hu ↦ h u (subset_convexHull ℝ U hu),
    exists_isLCPSolution_convexHull_of_isQ0Matrix hM⟩

/-- Scalar uncertainty specialization: if `M` is a $Q_0$-matrix and `LCP(M, q + u • t)` has a
solution for every `u ∈ U` (`U : Set ℝ`), then `LCP(M, q + u • t)` has a solution for every
`u ∈ convexHull ℝ U`. -/
theorem exists_isLCPSolution_convexHull_real_of_isQ0Matrix {M : Matrix ι ι ℝ}
    (hM : M.IsQ0Matrix) {q t : ι → ℝ} {U : Set ℝ}
    (hU : ∀ u ∈ U, ∃ z : ι → ℝ, IsLCPSolution M (q + u • t) z) :
    ∀ u ∈ convexHull ℝ U, ∃ z : ι → ℝ, IsLCPSolution M (q + u • t) z :=
  convexHull_min (fun u hu ↦ hU u hu) (convex_setOf_exists_isLCPSolution_smul_of_isQ0Matrix hM)

/-- Equivalence form of scalar convex-hull solvability under a $Q_0$-matrix `M`. -/
theorem forall_mem_convexHull_real_exists_isLCPSolution_iff_of_isQ0Matrix {M : Matrix ι ι ℝ}
    (hM : M.IsQ0Matrix) {q t : ι → ℝ} {U : Set ℝ} :
    (∀ u ∈ convexHull ℝ U, ∃ z : ι → ℝ, IsLCPSolution M (q + u • t) z) ↔
      ∀ u ∈ U, ∃ z : ι → ℝ, IsLCPSolution M (q + u • t) z :=
  ⟨fun h u hu ↦ h u (subset_convexHull ℝ U hu),
    exists_isLCPSolution_convexHull_real_of_isQ0Matrix hM⟩

end ConvexHullSolvability

/-! ### 3. Discrete uncertainty counterexample and intended-domain witnesses -/

section DiscreteUncertaintyWitnesses

/-- The $2 \times 2$ lower-triangular matrix
$M = \begin{bmatrix} 0 & 0 \\ 1 & 0 \end{bmatrix}$ demonstrating failure of convex-hull replacement
for discrete uncertainty sets when $M$ is not a $Q_0$-matrix. -/
def example2M : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(0 : ℝ), 0], ![1, 0]]

/-- Definitional equality for `Papers.arxiv_2208_13445.example2M`. -/
theorem example2M_def :
    example2M = Matrix.of ![![(0 : ℝ), 0], ![1, 0]] := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2208_13445.example2M`. -/
@[simp, grind =]
theorem example2M_apply (i j : Fin 2) :
    example2M i j = ![![(0 : ℝ), 0], ![1, 0]] i j := by
  rfl

/-- The scalar-parameterized right-hand side $q(u) = (1 + u, u)^\top$ on `Fin 2 → ℝ`. -/
def example2q (u : ℝ) : Fin 2 → ℝ :=
  ![1 + u, u]

/-- Definitional equality for `Papers.arxiv_2208_13445.example2q`. -/
theorem example2q_def (u : ℝ) :
    example2q u = ![1 + u, u] := by
  rfl

/-- First coordinate of `Papers.arxiv_2208_13445.example2q u`. -/
@[simp, grind =]
theorem example2q_apply_zero (u : ℝ) :
    example2q u 0 = 1 + u := by
  rfl

/-- Second coordinate of `Papers.arxiv_2208_13445.example2q u`. -/
@[simp, grind =]
theorem example2q_apply_one (u : ℝ) :
    example2q u 1 = u := by
  rfl

/-- The discrete two-point uncertainty set $\mathcal{U} = \{-1, 1\} \subseteq \mathbb{R}$. -/
def example2U : Set ℝ :=
  {-1, 1}

/-- Definitional equality for `Papers.arxiv_2208_13445.example2U`. -/
theorem example2U_def :
    example2U = {-1, 1} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2208_13445.example2U`. -/
@[simp, grind =]
theorem mem_example2U_iff {u : ℝ} :
    u ∈ example2U ↔ u = -1 ∨ u = 1 := by
  rfl

/-- Nominal right-hand side vector $q_0 = (1, 0)^\top$ for the matrix-perturbation representation
of `Papers.arxiv_2208_13445.example2q`. -/
def example2q0 : Fin 2 → ℝ :=
  ![1, 0]

/-- Definitional equality for `Papers.arxiv_2208_13445.example2q0`. -/
theorem example2q0_def :
    example2q0 = ![1, 0] := by
  rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2208_13445.example2q0`. -/
@[simp, grind =]
theorem example2q0_apply (i : Fin 2) :
    example2q0 i = ![(1 : ℝ), 0] i := by
  rfl

/-- Perturbation matrix $T = \begin{bmatrix} 1 \\ 1 \end{bmatrix} \in \mathbb{R}^{2 \times 1}$ for
the matrix-perturbation representation of `Papers.arxiv_2208_13445.example2q`. -/
def example2T : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![(1 : ℝ)], ![1]]

/-- Definitional equality for `Papers.arxiv_2208_13445.example2T`. -/
theorem example2T_def :
    example2T = Matrix.of ![![(1 : ℝ)], ![1]] := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2208_13445.example2T`. -/
@[simp, grind =]
theorem example2T_apply (i : Fin 2) (j : Fin 1) :
    example2T i j = ![![(1 : ℝ)], ![1]] i j := by
  rfl

/-- Decomposition of `Papers.arxiv_2208_13445.example2q u` as the scalar affine perturbation
`Papers.arxiv_2208_13445.example2q0 + u • ![1, 1]`. -/
theorem example2q_eq_add_smul (u : ℝ) :
    example2q u = example2q0 + u • ![(1 : ℝ), 1] := by
  ext i
  fin_cases i <;> simp [add_comm]

/-- Decomposition of `Papers.arxiv_2208_13445.example2q (u 0)` in matrix-perturbation form
`Papers.arxiv_2208_13445.example2q0 + Papers.arxiv_2208_13445.example2T *ᵥ u`. -/
theorem example2q_eq_add_mulVec (u : Fin 1 → ℝ) :
    example2q (u 0) = example2q0 + example2T *ᵥ u := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct]

/-- At uncertainty realization $u = 1$, the vector $z = (0, 0)^\top$ solves
$\mathrm{LCP}(q(1), M)$ for `Papers.arxiv_2208_13445.example2M` and
`Papers.arxiv_2208_13445.example2q`. -/
theorem isLCPSolution_example2_pos_one :
    IsLCPSolution example2M (example2q 1) ![0, 0] := by
  refine isLCPSolution_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two],
    fun i ↦ by fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]⟩

/-- At uncertainty realization $u = -1$, the vector $z = (1, 0)^\top$ solves
$\mathrm{LCP}(q(-1), M)$ for `Papers.arxiv_2208_13445.example2M` and
`Papers.arxiv_2208_13445.example2q`. -/
theorem isLCPSolution_example2_neg_one :
    IsLCPSolution example2M (example2q (-1)) ![1, 0] := by
  refine isLCPSolution_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two],
    fun i ↦ by fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]⟩

/-- For every uncertainty realization $u \in \{-1, 1\}$ in `Papers.arxiv_2208_13445.example2U`,
the linear complementarity problem $\mathrm{LCP}(q(u), M)$ admits a solution. -/
theorem forall_mem_example2U_exists_isLCPSolution :
    ∀ u ∈ example2U, ∃ z : Fin 2 → ℝ, IsLCPSolution example2M (example2q u) z := by
  intro u hu
  rcases mem_example2U_iff.mp hu with rfl | rfl
  · exact ⟨![1, 0], isLCPSolution_example2_neg_one⟩
  · exact ⟨![0, 0], isLCPSolution_example2_pos_one⟩

/-- The point $u = -1 / 2$ belongs to the convex hull $\mathrm{conv}(\{-1, 1\})$ of
`Papers.arxiv_2208_13445.example2U` (as the convex combination
$\frac{3}{4}(-1) + \frac{1}{4}(1)$). -/
theorem neg_half_mem_convexHull_example2U :
    (-1 / 2 : ℝ) ∈ convexHull ℝ example2U := by
  have hm1 : (-1 : ℝ) ∈ convexHull ℝ example2U :=
    subset_convexHull ℝ example2U (mem_example2U_iff.mpr (Or.inl rfl))
  have hp1 : (1 : ℝ) ∈ convexHull ℝ example2U :=
    subset_convexHull ℝ example2U (mem_example2U_iff.mpr (Or.inr rfl))
  have hcomb := (convex_convexHull ℝ example2U) hm1 hp1
    (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (3 / 4 : ℝ) + 1 / 4 = 1)
  norm_num [smul_eq_mul] at hcomb
  simpa [neg_div] using hcomb

/-- At the interior convex-hull point $u = -1 / 2$, the linear complementarity problem
$\mathrm{LCP}(q(-1 / 2), M)$ has no solution. -/
theorem not_exists_isLCPSolution_example2_neg_half :
    ¬ ∃ z : Fin 2 → ℝ, IsLCPSolution example2M (example2q (-1 / 2)) z := by
  rintro ⟨z, hz⟩
  obtain ⟨-, hw_nn, hcomp⟩ := isLCPSolution_iff.mp hz
  have hc0 := hcomp 0
  have hw1 := hw_nn 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, example2M_apply, example2q_apply_zero,
    example2q_apply_one, cons_val_zero, cons_val_one, cons_val_fin_one, Pi.add_apply] at hc0 hw1
  linarith

/-- Solvability of $\mathrm{LCP}(q(u), M)$ fails to extend from
`Papers.arxiv_2208_13445.example2U` to its convex hull
`convexHull ℝ Papers.arxiv_2208_13445.example2U`. -/
theorem not_forall_mem_convexHull_example2U_exists_isLCPSolution :
    ¬ ∀ u ∈ convexHull ℝ example2U, ∃ z : Fin 2 → ℝ, IsLCPSolution example2M (example2q u) z :=
  fun h ↦ not_exists_isLCPSolution_example2_neg_half (h (-1 / 2) neg_half_mem_convexHull_example2U)

/-- `Papers.arxiv_2208_13445.example2M` is not a $Q_0$-matrix, demonstrating necessity of the
`Matrix.IsQ0Matrix` hypothesis in
`Papers.arxiv_2208_13445.exists_isLCPSolution_convexHull_of_isQ0Matrix` and
`Papers.arxiv_2208_13445.exists_isLCPSolution_convexHull_real_of_isQ0Matrix`. -/
theorem not_isQ0Matrix_example2M : ¬ example2M.IsQ0Matrix := by
  intro hQ0
  have hU : ∀ u ∈ example2U,
      ∃ z : Fin 2 → ℝ, IsLCPSolution example2M (example2q0 + u • ![(1 : ℝ), 1]) z := by
    intro u hu
    rw [← example2q_eq_add_smul]
    exact forall_mem_example2U_exists_isLCPSolution u hu
  have hconv := exists_isLCPSolution_convexHull_real_of_isQ0Matrix hQ0 hU
  refine not_forall_mem_convexHull_example2U_exists_isLCPSolution fun u hu ↦ ?_
  rw [example2q_eq_add_smul]
  exact hconv u hu

/-- The solvable cone $K(M)$ of `Papers.arxiv_2208_13445.example2M` is not convex. -/
theorem not_convex_lcpSolvableCone_example2M : ¬ Convex ℝ (lcpSolvableCone example2M) :=
  mt Matrix.isQ0Matrix_iff_convex_lcpSolvableCone.mpr not_isQ0Matrix_example2M

/-- Positive intended-domain witness on `Fin 2`: the singular matrix
$M = \begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix}$ is a $Q_0$-matrix that is neither a $P$-matrix
nor a $Q$-matrix; for the non-convex discrete uncertainty set
$\mathcal{U} = \{(-1), (1)\} \subseteq \mathbb{R}^1$ with $q = (0, 1)^\top$ and
$T = \begin{bmatrix} 1 \\ 0 \end{bmatrix}$, $\mathrm{LCP}(q + T u, M)$ switches active
complementarity support across $\mathcal{U}$ yet admits a solution for every
$u \in \mathrm{conv}(\mathcal{U})$. -/
theorem witness_corollary1_fin_two :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (q : Fin 2 → ℝ) (T : Matrix (Fin 2) (Fin 1) ℝ)
      (U : Set (Fin 1 → ℝ)),
      M.IsQ0Matrix ∧ ¬ M.IsQMatrix ∧ ¬ M.IsPMatrix ∧ U.Nonempty ∧ ¬ Convex ℝ U ∧
        (∀ u ∈ U, ∃ z : Fin 2 → ℝ, IsLCPSolution M (q + T *ᵥ u) z) ∧
        (∀ u ∈ convexHull ℝ U, ∃ z : Fin 2 → ℝ, IsLCPSolution M (q + T *ᵥ u) z) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
  let q : Fin 2 → ℝ := ![(0 : ℝ), 1]
  let T : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0]]
  let u₁ : Fin 1 → ℝ := ![(-1 : ℝ)]
  let u₂ : Fin 1 → ℝ := ![(1 : ℝ)]
  let U : Set (Fin 1 → ℝ) := {u₁, u₂}
  have hQ0 : M.IsQ0Matrix := by
    rintro p ⟨w, -, hpw⟩
    have hp1 : 0 ≤ p 1 := by
      have h1 := hpw 1
      simpa [M, mulVec, dotProduct, Fin.sum_univ_two] using h1
    refine ⟨![max (-p 0) 0, 0], isLCPSolution_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · intro i
      fin_cases i <;> simp
    · intro i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, M, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
          cons_val_zero, cons_val_one, cons_val_fin_one, Pi.add_apply, mul_zero, add_zero, one_mul]
        linarith [le_max_left (-p 0) 0]
      · simpa [M, mulVec, dotProduct, Fin.sum_univ_two] using hp1
    · intro i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, M, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
          cons_val_zero, cons_val_one, cons_val_fin_one, Pi.add_apply, mul_zero, add_zero, one_mul]
        rcases le_total (-p 0) 0 with hle | hge
        · rw [max_eq_right hle, zero_mul]
        · rw [max_eq_left hge]; ring
      · simp
  have hnotQ : ¬ M.IsQMatrix := by
    intro hQ
    obtain ⟨z, hz⟩ := hQ.exists_isLCPSolution ![(0 : ℝ), -1]
    have hw1 := (isLCPSolution_iff.mp hz).2.1 1
    simp only [M, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one,
      cons_val_fin_one, Pi.add_apply] at hw1
    linarith
  have hnotP : ¬ M.IsPMatrix := fun hP ↦ hnotQ hP.isQMatrix
  have hTq : ∀ u : Fin 1 → ℝ, q + T *ᵥ u = ![u 0, 1] := fun u ↦ by
    ext i
    fin_cases i <;> simp [q, T, dotProduct]
  have hU_sol : ∀ u ∈ U, ∃ z : Fin 2 → ℝ, IsLCPSolution M (q + T *ᵥ u) z := by
    rintro u (rfl | rfl)
    · rw [hTq u₁]
      refine ⟨![(1 : ℝ), 0], isLCPSolution_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num,
        fun i ↦ by fin_cases i <;> norm_num [M, u₁, mulVec, dotProduct, Fin.sum_univ_two],
        fun i ↦ by fin_cases i <;> norm_num [M, u₁, mulVec, dotProduct, Fin.sum_univ_two]⟩⟩
    · rw [hTq u₂]
      refine ⟨![(0 : ℝ), 0], isLCPSolution_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num,
        fun i ↦ by fin_cases i <;> norm_num [M, u₂, mulVec, dotProduct, Fin.sum_univ_two],
        fun i ↦ by fin_cases i <;> norm_num [M, u₂, mulVec, dotProduct, Fin.sum_univ_two]⟩⟩
  have hnot_conv : ¬ Convex ℝ U := by
    intro hconv
    have hmid := hconv (Or.inl rfl : u₁ ∈ U) (Or.inr rfl : u₂ ∈ U)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    rcases hmid with h1 | h2
    · have h0 := congrFun h1 0
      norm_num [u₁, u₂] at h0
    · have h0 := congrFun h2 0
      norm_num [u₁, u₂] at h0
  exact ⟨M, q, T, U, hQ0, hnotQ, hnotP, ⟨u₁, Or.inl rfl⟩, hnot_conv, hU_sol,
    exists_isLCPSolution_convexHull_of_isQ0Matrix hQ0 hU_sol⟩

end DiscreteUncertaintyWitnesses

end Papers.arxiv_2208_13445
