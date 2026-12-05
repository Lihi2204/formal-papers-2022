module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Aslani, Davod Khojasteh Salkuyeh, "A
   block triangular preconditioner for a class of three-by-three block saddle point problems",
   arXiv:2201.11282 (v1), https://arxiv.org/abs/2201.11282. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2201_11282.BenchmarkMatrices
public import Papers.arxiv_2201_11282.Preconditioner
public import Papers.arxiv_2201_11282.QuadraticProgram

/-!
# End-to-End Convergence and Preconditioning for 3×3 Saddle-Point Benchmarks

Formalizes under standard Lean axioms the end-to-end preconditioning, stationary-iteration
convergence, preconditioned eigenvalue enclosure, iterative Karush–Kuhn–Tucker (KKT) optimization,
and rank-deficient preconditioner comparisons connecting Section 2's theory to Section 3's concrete
partial-differential-equation (PDE), Kronecker, and quadratic-programming benchmarks in Hamed Aslani
and Davod Khojasteh Salkuyeh, *A block triangular preconditioner for a class of three-by-three block
saddle point problems* (`arXiv:2201.11282v1`):

1. **2D finite-difference Kronecker family**: unconditional invertibility and exact three-step
   symmetric positive definite (SPD) back-substitution of
   `Papers.arxiv_2201_11282.blockTriangularPrecond` for all $p \in \mathbb{N}$, positivity of
   `Papers.arxiv_2201_11282.saddleParamAlphaTilde` and
   `Papers.arxiv_2201_11282.averageBetaHeuristic` for all $p > 0$, global linear convergence and
   open-disk $(1, 1)$ preconditioned spectrum enclosure for $\alpha > \tilde{\alpha}$ and $\beta \ge
   \alpha$, asymptotic convergence in $\beta$, and exact Xie–Li comparison spectra.
2. **Weighted block-diagonal Kronecker family**: unconditional invertibility and exact three-step
   back-substitution of `Papers.arxiv_2201_11282.blockTriangularPrecond` for all $p \in
   \mathbb{N}$ (including the rank-deficient case $p = 1$ where $\mathcal{P}_{D2}$ and
   $\mathcal{P}_1$ are singular), and for all $p \ge 2$ the strict rectangular dimension chain $n >
   m > l > 0$, positivity of $\tilde{\alpha}$ and the $\beta$-averaging heuristic, global iterate
   convergence, open-disk $(1, 1)$ preconditioned spectrum enclosure, asymptotic convergence in
   $\beta$, and exact three-point Xie–Li spectrum $\sigma(\mathcal{P}_3^{-1} \mathcal{A}) = \{1,
   \tfrac{1}{2}, -\tfrac{1}{2}\}$.
3. **Iterative KKT quadratic-programming solver and rank-deficient preconditioner comparison**:
   convergence of `(Papers.arxiv_2201_11282.blockTriangularIterStep A B C α β (Matrix.vec3 (-r)
   (-b) (-q)))^[k] u₀` to `Matrix.vec3 xStar lamStar yStar` where `(xStar, yStar, lamStar)` is the
   unique KKT stationary triple and `(xStar, yStar)` is the unique global minimizer of
   `Papers.arxiv_2201_11282.saddleQPObj` over `Papers.arxiv_2201_11282.IsSaddleQPFeasible`,
   together with the general rank-deficient comparison proving that when $C$ lacks full row rank, $C
   S^{-1} C^T$ is positive semidefinite and $\mathcal{P}_{D2}$, $\mathcal{P}_1$ are singular while
   $\mathcal{P}_{D1}$ and $\mathcal{P}$ remain invertible.

## Main declarations

- **2D finite-difference Kronecker convergence & preconditioning**:
  `Papers.arxiv_2201_11282.isUnit_blockTriangularPrecond_example1`,
  `Papers.arxiv_2201_11282.posDef_blockTriangularSolve_subsystems_example1`,
  `Papers.arxiv_2201_11282.blockTriangularPrecond_mulVec_blockTriangularSolve_example1`,
  `Papers.arxiv_2201_11282.blockTriangularSolve_eq_inv_mulVec_example1`,
  `Papers.arxiv_2201_11282.saddleParamAlphaTilde_example1_pos`,
  `Papers.arxiv_2201_11282.averageBetaHeuristic_example1_pos`,
  `Papers.arxiv_2201_11282.tendsto_blockTriangularIterStep_example1_of_alphaTilde_lt`,
  `Papers.arxiv_2201_11282.exists_beta_tendsto_blockTriangularIterStep_example1`,
  `Papers.arxiv_2201_11282.spectra_xieLiPreconds_example1`.
- **Weighted block-diagonal Kronecker convergence & preconditioning**:
  `Papers.arxiv_2201_11282.isUnit_blockTriangularPrecond_example2`,
  `Papers.arxiv_2201_11282.posDef_blockTriangularSolve_subsystems_example2`,
  `Papers.arxiv_2201_11282.blockTriangularPrecond_mulVec_blockTriangularSolve_example2`,
  `Papers.arxiv_2201_11282.blockTriangularSolve_eq_inv_mulVec_example2`,
  `Papers.arxiv_2201_11282.singular_schurPreconds_and_isUnit_blockTriangularPrecond_example2_one`,
  `Papers.arxiv_2201_11282.saddleParamAlphaTilde_example2_pos`,
  `Papers.arxiv_2201_11282.averageBetaHeuristic_example2_pos`,
  `Papers.arxiv_2201_11282.tendsto_blockTriangularIterStep_example2_of_alphaTilde_lt`,
  `Papers.arxiv_2201_11282.exists_beta_tendsto_blockTriangularIterStep_example2`,
  `Papers.arxiv_2201_11282.spectra_xieLiPreconds_example2`.
- **Iterative KKT solver & rank-deficient comparison**:
  `Papers.arxiv_2201_11282.tendsto_blockTriangularIterStep_to_saddleQPKKT`,
  `Papers.arxiv_2201_11282.tendsto_blockTriangularIterStep_to_saddleQPKKT_of_alphaTilde_lt`,
  `Papers.arxiv_2201_11282.mosarqp_rankDeficient_precond_comparison`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2201.11282v1`), connecting Section
2 (Theorem 1, equations `(8)` and `(25)`) to Section 3:
- Example 1 (lines 341–425):
  `Papers.arxiv_2201_11282.isUnit_blockTriangularPrecond_example1`,
  `Papers.arxiv_2201_11282.posDef_blockTriangularSolve_subsystems_example1`,
  `Papers.arxiv_2201_11282.blockTriangularPrecond_mulVec_blockTriangularSolve_example1`,
  `Papers.arxiv_2201_11282.blockTriangularSolve_eq_inv_mulVec_example1`,
  `Papers.arxiv_2201_11282.saddleParamAlphaTilde_example1_pos`,
  `Papers.arxiv_2201_11282.averageBetaHeuristic_example1_pos`,
  `Papers.arxiv_2201_11282.tendsto_blockTriangularIterStep_example1_of_alphaTilde_lt`,
  `Papers.arxiv_2201_11282.exists_beta_tendsto_blockTriangularIterStep_example1`,
  `Papers.arxiv_2201_11282.spectra_xieLiPreconds_example1`.
- Example 2 (lines 426–516):
  `Papers.arxiv_2201_11282.isUnit_blockTriangularPrecond_example2`,
  `Papers.arxiv_2201_11282.posDef_blockTriangularSolve_subsystems_example2`,
  `Papers.arxiv_2201_11282.blockTriangularPrecond_mulVec_blockTriangularSolve_example2`,
  `Papers.arxiv_2201_11282.blockTriangularSolve_eq_inv_mulVec_example2`,
  `Papers.arxiv_2201_11282.singular_schurPreconds_and_isUnit_blockTriangularPrecond_example2_one`,
  `Papers.arxiv_2201_11282.saddleParamAlphaTilde_example2_pos`,
  `Papers.arxiv_2201_11282.averageBetaHeuristic_example2_pos`,
  `Papers.arxiv_2201_11282.tendsto_blockTriangularIterStep_example2_of_alphaTilde_lt`,
  `Papers.arxiv_2201_11282.exists_beta_tendsto_blockTriangularIterStep_example2`,
  `Papers.arxiv_2201_11282.spectra_xieLiPreconds_example2`.
- Example 3 (equation `(26)`, lines 517–579):
  `Papers.arxiv_2201_11282.tendsto_blockTriangularIterStep_to_saddleQPKKT`,
  `Papers.arxiv_2201_11282.tendsto_blockTriangularIterStep_to_saddleQPKKT_of_alphaTilde_lt`,
  `Papers.arxiv_2201_11282.mosarqp_rankDeficient_precond_comparison`.

## Formalization notes

One statement discrepancy in Section 3, Example 2 (lines 433–435) of
`arXiv:2201.11282v1` affects the convergence and preconditioning regime:

- **Grid-parameter threshold $p \ge 2$ in Example 2**: Lines 433–435 state without a lower bound on
  $p$ that $B$ and $C = E^T$ are full row-rank matrices. At $p = 1$, $C = E^T \in \mathbb{R}^{2
  \times 2}$ fails to have full row rank, so the Schur-complement preconditioners $\mathcal{P}_{D2}$
  and $\mathcal{P}_1$ are singular whereas $\mathcal{P}_{D1}$ and the block upper-triangular
  preconditioner $\mathcal{P}$ remain nonsingular for all $\alpha > 0$, $\beta \ge 0$; see
  `Papers.arxiv_2201_11282.singular_schurPreconds_and_isUnit_blockTriangularPrecond_example2_one`.
  For every $p \ge 2$, $C = E^T$ has full row rank, $n > m > l > 0$, and the full stationary
  convergence and preconditioned eigenvalue bounds hold
  (`Papers.arxiv_2201_11282.tendsto_blockTriangularIterStep_example2_of_alphaTilde_lt`).
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2201_11282

open Matrix

/-! ### 1. 2D Finite-Difference Kronecker Family: Preconditioning and Convergence -/

section Example1Convergence

private lemma nonempty_example1ConstraintIndex {p : ℕ} (hp : 0 < p) :
    Nonempty (Fin p × Fin p) := ⟨(⟨0, hp⟩, ⟨0, hp⟩)⟩

private lemma nonempty_example1PrimalIndex {p : ℕ} (hp : 0 < p) :
    Nonempty ((Fin p × Fin p) ⊕ (Fin p × Fin p)) := ⟨Sum.inl (⟨0, hp⟩, ⟨0, hp⟩)⟩

/-- Unconditional invertibility of `Papers.arxiv_2201_11282.blockTriangularPrecond` on the 2D
finite-difference Kronecker benchmark family for every `p : ℕ`, `0 < α`, and `0 ≤ β`. -/
theorem isUnit_blockTriangularPrecond_example1 (p : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    IsUnit (blockTriangularPrecond (example1MatrixA p) (example1MatrixB p)
      (example1MatrixC p) α β) :=
  isUnit_blockTriangularPrecond (posDef_example1MatrixA p) (example1MatrixB p)
    (example1MatrixC p) hα hβ

/-- Positive definiteness of all three linear subsystem matrices in
`Papers.arxiv_2201_11282.blockTriangularSolve` for the 2D finite-difference Kronecker benchmark
family (`0 < α`, `0 ≤ β`). -/
theorem posDef_blockTriangularSolve_subsystems_example1 (p : ℕ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) :
    (α • (1 : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) +
        β • (example1MatrixC p * (example1MatrixC p)ᵀ)).PosDef ∧
      (α • (1 : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) +
        β • (example1MatrixB p * (example1MatrixB p)ᵀ)).PosDef ∧
      (example1MatrixA p).PosDef :=
  posDef_blockTriangularSolve_subsystems (posDef_example1MatrixA p) (example1MatrixB p)
    (example1MatrixC p) hα hβ

/-- Exact preconditioner linear-system solution identity `P *ᵥ v = vec3 w₁ w₂ w₃` via
`Papers.arxiv_2201_11282.blockTriangularSolve` on the 2D finite-difference Kronecker family for
every `p : ℕ`, `0 < α`, and `0 ≤ β`. -/
theorem blockTriangularPrecond_mulVec_blockTriangularSolve_example1 (p : ℕ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β)
    (w₁ : (Fin p × Fin p) ⊕ (Fin p × Fin p) → ℝ) (w₂ w₃ : Fin p × Fin p → ℝ) :
    blockTriangularPrecond (example1MatrixA p) (example1MatrixB p) (example1MatrixC p) α β *ᵥ
      blockTriangularSolve (example1MatrixA p) (example1MatrixB p) (example1MatrixC p) α β
        w₁ w₂ w₃ = vec3 w₁ w₂ w₃ :=
  blockTriangularPrecond_mulVec_blockTriangularSolve (posDef_example1MatrixA p)
    (example1MatrixB p) (example1MatrixC p) hα hβ w₁ w₂ w₃

/-- Exact inverse action `blockTriangularSolve = P⁻¹ *ᵥ vec3 w₁ w₂ w₃` on the 2D finite-difference
Kronecker benchmark family for every `p : ℕ`, `0 < α`, and `0 ≤ β`. -/
theorem blockTriangularSolve_eq_inv_mulVec_example1 (p : ℕ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β)
    (w₁ : (Fin p × Fin p) ⊕ (Fin p × Fin p) → ℝ) (w₂ w₃ : Fin p × Fin p → ℝ) :
    blockTriangularSolve (example1MatrixA p) (example1MatrixB p) (example1MatrixC p) α β w₁ w₂ w₃ =
      (blockTriangularPrecond (example1MatrixA p) (example1MatrixB p)
        (example1MatrixC p) α β)⁻¹ *ᵥ vec3 w₁ w₂ w₃ :=
  blockTriangularSolve_eq_inv_mulVec (posDef_example1MatrixA p) (example1MatrixB p)
    (example1MatrixC p) hα hβ w₁ w₂ w₃

/-- Strict positivity of the quadratic parameter threshold
`Papers.arxiv_2201_11282.saddleParamAlphaTilde` on the 2D finite-difference Kronecker benchmark
family for every `0 < p`. -/
theorem saddleParamAlphaTilde_example1_pos {p : ℕ} (hp : 0 < p) :
    0 < saddleParamAlphaTilde (posDef_example1MatrixA p) (example1MatrixB p)
      (example1MatrixC p) := by
  have := nonempty_example1PrimalIndex hp; have := nonempty_example1ConstraintIndex hp
  exact saddleParamAlphaTilde_pos (posDef_example1MatrixA p) (example1MatrixB p)
    (hasFullRowRank_example1MatrixC p)

/-- Strict positivity of the spectral-norm averaging heuristic
`Papers.arxiv_2201_11282.averageBetaHeuristic` on the 2D finite-difference Kronecker benchmark
family for every `0 < p` and `0 < α`. -/
theorem averageBetaHeuristic_example1_pos {p : ℕ} (hp : 0 < p) {α : ℝ} (hα : 0 < α) :
    0 < averageBetaHeuristic (example1MatrixB p) (example1MatrixC p) α := by
  have := nonempty_example1ConstraintIndex hp
  exact averageBetaHeuristic_pos (hasFullRowRank_example1MatrixB p)
    (hasFullRowRank_example1MatrixC p) hα

/-- **End-to-end convergence and preconditioned spectrum enclosure on the 2D finite-difference
Kronecker family**: for every `0 < p`, `saddleParamAlphaTilde ... < α`, and `α ≤ β`, the
singular-value convergence bound holds, `blockTriangularIterMatrix` has complex spectral radius
strictly less than `1`, `blockTriangularIterStep` converges globally to the unique solution of the
unsymmetric saddle-point system for every right-hand side `b` and initial vector `x₀`, and every
complex eigenvalue `μ` of `P⁻¹ B` satisfies `‖μ - 1‖ < 1` and `0 < μ.re`. -/
theorem tendsto_blockTriangularIterStep_example1_of_alphaTilde_lt {p : ℕ} (hp : 0 < p) {α β : ℝ}
    (hα : saddleParamAlphaTilde (posDef_example1MatrixA p) (example1MatrixB p)
      (example1MatrixC p) < α)
    (hβ : α ≤ β) :
    ((example1MatrixC p).maxSingularValue ^ 2 /
        (α + β * ((example1MatrixC p)ᵀ).minSingularValue ^ 2) +
      2 * ((example1MatrixB p)ᵀ).maxSingularValue ^ 2 /
        (posDef_example1MatrixA p).isHermitian.isSymm.minEigenvalue <
      4 * (α + β * ((example1MatrixB p)ᵀ).minSingularValue ^ 2)) ∧
      spectralRadius ℂ ((blockTriangularIterMatrix (example1MatrixA p) (example1MatrixB p)
        (example1MatrixC p) α β).map Complex.ofReal) < 1 ∧
      (∀ b x₀ : (((Fin p × Fin p) ⊕ (Fin p × Fin p)) ⊕ (Fin p × Fin p)) ⊕ (Fin p × Fin p) → ℝ,
        Tendsto (fun k : ℕ ↦ (blockTriangularIterStep (example1MatrixA p) (example1MatrixB p)
          (example1MatrixC p) α β b)^[k] x₀) atTop
          (nhds ((unsymmThreeBlockSaddleMatrix (example1MatrixA p) (example1MatrixB p)
            (example1MatrixC p))⁻¹ *ᵥ b))) ∧
      (∀ μ ∈ spectrum ℂ (((blockTriangularPrecond (example1MatrixA p) (example1MatrixB p)
          (example1MatrixC p) α β)⁻¹ * unsymmThreeBlockSaddleMatrix (example1MatrixA p)
          (example1MatrixB p) (example1MatrixC p)).map Complex.ofReal),
        ‖μ - 1‖ < 1 ∧ 0 < μ.re) := by
  have := nonempty_example1PrimalIndex hp; have := nonempty_example1ConstraintIndex hp
  have hA := posDef_example1MatrixA p
  have hB := hasFullRowRank_example1MatrixB p
  have hC := hasFullRowRank_example1MatrixC p
  obtain ⟨_, _, _, _, hassump⟩ :=
    saddle_convergence_bound_of_alphaTilde_lt hA (example1MatrixB p) hC hα hβ
  exact ⟨hassump, spectralRadius_lt_one_of_alphaTilde_lt hA hB hC hα hβ,
    fun b x₀ ↦ (tendsto_blockTriangularIterStep_of_alphaTilde_lt hA hB hC hα hβ b x₀).2,
    fun _ hμ ↦
      norm_sub_one_lt_one_of_mem_spectrum_preconditioned_of_alphaTilde_lt hA hB hC hα hβ hμ⟩

/-- Asymptotic convergence in `β` on the 2D finite-difference Kronecker family: for every `0 < p`
and fixed `0 < α`, there exists `β₀ > 0` such that `blockTriangularIterStep` converges globally for
all `β ≥ β₀`. -/
theorem exists_beta_tendsto_blockTriangularIterStep_example1 {p : ℕ} (hp : 0 < p)
    {α : ℝ} (hα : 0 < α) :
    ∃ β₀ > 0, ∀ β ≥ β₀,
      spectralRadius ℂ ((blockTriangularIterMatrix (example1MatrixA p) (example1MatrixB p)
        (example1MatrixC p) α β).map Complex.ofReal) < 1 ∧
        ∀ b x₀ : (((Fin p × Fin p) ⊕ (Fin p × Fin p)) ⊕ (Fin p × Fin p)) ⊕ (Fin p × Fin p) → ℝ,
          Tendsto (fun k : ℕ ↦ (blockTriangularIterStep (example1MatrixA p) (example1MatrixB p)
            (example1MatrixC p) α β b)^[k] x₀) atTop
            (nhds ((unsymmThreeBlockSaddleMatrix (example1MatrixA p) (example1MatrixB p)
              (example1MatrixC p))⁻¹ *ᵥ b)) := by
  have := nonempty_example1PrimalIndex hp; have := nonempty_example1ConstraintIndex hp
  exact exists_beta_tendsto_blockTriangularIterStep (posDef_example1MatrixA p)
    (hasFullRowRank_example1MatrixB p) (hasFullRowRank_example1MatrixC p) hα

/-- Exact complex spectra `{1}`, `{1, -1}`, and `{1, -1 / 2}` of the three Xie–Li preconditioned
operators on the 2D finite-difference Kronecker family for every `0 < p` (where `m = l = p²`). -/
theorem spectra_xieLiPreconds_example1 {p : ℕ} (hp : 0 < p) :
    spectrum ℂ (((xieLiPrecond1 (example1MatrixA p) (example1MatrixB p) (example1MatrixC p))⁻¹ *
        threeBlockSaddleMatrix (example1MatrixA p) (example1MatrixB p)
          (example1MatrixC p)).map Complex.ofReal) = {1} ∧
      spectrum ℂ (((xieLiPrecond2 (example1MatrixA p) (example1MatrixB p) (example1MatrixC p))⁻¹ *
        threeBlockSaddleMatrix (example1MatrixA p) (example1MatrixB p)
          (example1MatrixC p)).map Complex.ofReal) = {1, -1} ∧
      spectrum ℂ (((xieLiPrecond3 (example1MatrixA p) (example1MatrixB p) (example1MatrixC p))⁻¹ *
        threeBlockSaddleMatrix (example1MatrixA p) (example1MatrixB p)
          (example1MatrixC p)).map Complex.ofReal) = {1, -(1 : ℂ) / 2} := by
  have := nonempty_example1PrimalIndex hp; have := nonempty_example1ConstraintIndex hp
  have hA := posDef_example1MatrixA p
  have hB := hasFullRowRank_example1MatrixB p
  have hC := hasFullRowRank_example1MatrixC p
  exact ⟨spectrum_xieLiPrecond1_inv_mul hA hB hC, spectrum_xieLiPrecond2_inv_mul hA hB hC,
    spectrum_xieLiPrecond3_inv_mul_eq_of_card_eq hA hB hC rfl⟩

end Example1Convergence

/-! ### 2. Weighted Block-Diagonal Kronecker Family: Preconditioning and Sharp Convergence -/

section Example2Convergence

private lemma nonempty_example2BottomIndex {p : ℕ} (hp : 0 < p) :
    Nonempty (Fin (p * (p + 1))) := ⟨⟨0, Nat.mul_pos hp (Nat.succ_pos p)⟩⟩

private lemma nonempty_example2MiddleIndex {p : ℕ} (hp : 0 < p) :
    Nonempty (Fin (2 * p ^ 2)) := ⟨⟨0, by positivity⟩⟩

private lemma nonempty_example2PrimalIndex {p : ℕ} (hp : 0 < p) :
    Nonempty ((Fin (p * (p + 1)) ⊕ Fin (2 * p ^ 2)) ⊕ Fin (2 * p ^ 2)) :=
  ⟨Sum.inl (Sum.inl ⟨0, Nat.mul_pos hp (Nat.succ_pos p)⟩)⟩

/-- Unconditional invertibility of `Papers.arxiv_2201_11282.blockTriangularPrecond` on the
weighted block-diagonal Kronecker benchmark family for every `p : ℕ` (including `p = 1`), `0 < α`,
and `0 ≤ β`. -/
theorem isUnit_blockTriangularPrecond_example2 (p : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    IsUnit (blockTriangularPrecond (example2MatrixA p) (example2MatrixB p)
      (example2MatrixC p) α β) :=
  isUnit_blockTriangularPrecond (posDef_example2MatrixA p) (example2MatrixB p)
    (example2MatrixC p) hα hβ

/-- Positive definiteness of all three linear subsystem matrices in
`Papers.arxiv_2201_11282.blockTriangularSolve` for the weighted block-diagonal Kronecker family
for every `p : ℕ`, `0 < α`, and `0 ≤ β`. -/
theorem posDef_blockTriangularSolve_subsystems_example2 (p : ℕ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) :
    (α • (1 : Matrix (Fin (p * (p + 1))) (Fin (p * (p + 1))) ℝ) +
        β • (example2MatrixC p * (example2MatrixC p)ᵀ)).PosDef ∧
      (α • (1 : Matrix (Fin (2 * p ^ 2)) (Fin (2 * p ^ 2)) ℝ) +
        β • (example2MatrixB p * (example2MatrixB p)ᵀ)).PosDef ∧
      (example2MatrixA p).PosDef :=
  posDef_blockTriangularSolve_subsystems (posDef_example2MatrixA p) (example2MatrixB p)
    (example2MatrixC p) hα hβ

/-- Exact preconditioner linear-system solution identity `P *ᵥ v = vec3 w₁ w₂ w₃` via
`Papers.arxiv_2201_11282.blockTriangularSolve` on the weighted block-diagonal Kronecker family for
every `p : ℕ`, `0 < α`, and `0 ≤ β`. -/
theorem blockTriangularPrecond_mulVec_blockTriangularSolve_example2 (p : ℕ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β)
    (w₁ : (Fin (p * (p + 1)) ⊕ Fin (2 * p ^ 2)) ⊕ Fin (2 * p ^ 2) → ℝ)
    (w₂ : Fin (2 * p ^ 2) → ℝ) (w₃ : Fin (p * (p + 1)) → ℝ) :
    blockTriangularPrecond (example2MatrixA p) (example2MatrixB p) (example2MatrixC p) α β *ᵥ
      blockTriangularSolve (example2MatrixA p) (example2MatrixB p) (example2MatrixC p) α β
        w₁ w₂ w₃ = vec3 w₁ w₂ w₃ :=
  blockTriangularPrecond_mulVec_blockTriangularSolve (posDef_example2MatrixA p)
    (example2MatrixB p) (example2MatrixC p) hα hβ w₁ w₂ w₃

/-- Exact inverse action `blockTriangularSolve = P⁻¹ *ᵥ vec3 w₁ w₂ w₃` on the weighted
block-diagonal Kronecker family for every `p : ℕ`, `0 < α`, and `0 ≤ β`. -/
theorem blockTriangularSolve_eq_inv_mulVec_example2 (p : ℕ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β)
    (w₁ : (Fin (p * (p + 1)) ⊕ Fin (2 * p ^ 2)) ⊕ Fin (2 * p ^ 2) → ℝ)
    (w₂ : Fin (2 * p ^ 2) → ℝ) (w₃ : Fin (p * (p + 1)) → ℝ) :
    blockTriangularSolve (example2MatrixA p) (example2MatrixB p) (example2MatrixC p) α β w₁ w₂ w₃ =
      (blockTriangularPrecond (example2MatrixA p) (example2MatrixB p)
        (example2MatrixC p) α β)⁻¹ *ᵥ vec3 w₁ w₂ w₃ :=
  blockTriangularSolve_eq_inv_mulVec (posDef_example2MatrixA p) (example2MatrixB p)
    (example2MatrixC p) hα hβ w₁ w₂ w₃

/-- At the rank-deficient boundary `p = 1` of the weighted Kronecker family, `example2MatrixC 1`
lacks full row rank and both exact-Schur preconditioners `blockDiagPrecond2` and `xieLiPrecond1`
are singular, whereas `blockDiagPrecond1` and `blockTriangularPrecond` remain invertible for all
`0 < α` and `0 ≤ β`. -/
theorem singular_schurPreconds_and_isUnit_blockTriangularPrecond_example2_one
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    ¬ (example2MatrixC 1).HasFullRowRank ∧
      (schurComplement2 (example2MatrixA 1) (example2MatrixB 1) (example2MatrixC 1)).PosSemidef ∧
      ¬ IsUnit (blockDiagPrecond2 (example2MatrixA 1) (example2MatrixB 1) (example2MatrixC 1)) ∧
      ¬ IsUnit (xieLiPrecond1 (example2MatrixA 1) (example2MatrixB 1) (example2MatrixC 1)) ∧
      IsUnit (blockDiagPrecond1 (example2MatrixA 1) (example2MatrixB 1) (example2MatrixC 1) α β) ∧
      IsUnit (blockTriangularPrecond (example2MatrixA 1) (example2MatrixB 1)
        (example2MatrixC 1) α β) :=
  ⟨not_hasFullRowRank_example2MatrixC_one,
    posSemidef_schurComplement2 (posDef_example2MatrixA 1) (hasFullRowRank_example2MatrixB 1)
      (example2MatrixC 1),
    not_isUnit_blockDiagPrecond2_of_not_hasFullRowRank _ _ not_hasFullRowRank_example2MatrixC_one,
    not_isUnit_xieLiPrecond1_of_not_hasFullRowRank _ _ not_hasFullRowRank_example2MatrixC_one,
    (posDef_blockDiagPrecond1_example2 1 hα hβ).isUnit,
    isUnit_blockTriangularPrecond_example2 1 hα hβ⟩

/-- Strict positivity of `Papers.arxiv_2201_11282.saddleParamAlphaTilde` on the weighted
block-diagonal Kronecker benchmark family for every `2 ≤ p`. -/
theorem saddleParamAlphaTilde_example2_pos {p : ℕ} (hp : 2 ≤ p) :
    0 < saddleParamAlphaTilde (posDef_example2MatrixA p) (example2MatrixB p)
      (example2MatrixC p) := by
  have hp_pos : 0 < p := by omega
  have := nonempty_example2PrimalIndex hp_pos; have := nonempty_example2BottomIndex hp_pos
  exact saddleParamAlphaTilde_pos (posDef_example2MatrixA p) (example2MatrixB p)
    (hasFullRowRank_example2MatrixC hp)

/-- Strict positivity of `Papers.arxiv_2201_11282.averageBetaHeuristic` on the weighted
block-diagonal Kronecker benchmark family for every `2 ≤ p` and `0 < α`. -/
theorem averageBetaHeuristic_example2_pos {p : ℕ} (hp : 2 ≤ p) {α : ℝ} (hα : 0 < α) :
    0 < averageBetaHeuristic (example2MatrixB p) (example2MatrixC p) α := by
  have hp_pos : 0 < p := by omega
  have := nonempty_example2MiddleIndex hp_pos; have := nonempty_example2BottomIndex hp_pos
  exact averageBetaHeuristic_pos (hasFullRowRank_example2MatrixB p)
    (hasFullRowRank_example2MatrixC hp) hα

/-- **End-to-end convergence, strict rectangularity, and preconditioned spectrum enclosure on the
weighted block-diagonal Kronecker family**: for every `2 ≤ p`, `saddleParamAlphaTilde ... < α`,
and `α ≤ β`, the block dimensions satisfy the strict chain `0 < l < m < n`, the singular-value
convergence bound holds, `blockTriangularIterMatrix` has complex spectral radius strictly less than
`1`, `blockTriangularIterStep` converges globally to the unique solution for every `b` and `x₀`,
and every complex eigenvalue `μ` of `P⁻¹ B` satisfies `‖μ - 1‖ < 1` and `0 < μ.re`. -/
theorem tendsto_blockTriangularIterStep_example2_of_alphaTilde_lt {p : ℕ} (hp : 2 ≤ p) {α β : ℝ}
    (hα : saddleParamAlphaTilde (posDef_example2MatrixA p) (example2MatrixB p)
      (example2MatrixC p) < α)
    (hβ : α ≤ β) :
    0 < Fintype.card (Fin (p * (p + 1))) ∧
      Fintype.card (Fin (p * (p + 1))) < Fintype.card (Fin (2 * p ^ 2)) ∧
      Fintype.card (Fin (2 * p ^ 2)) <
        Fintype.card ((Fin (p * (p + 1)) ⊕ Fin (2 * p ^ 2)) ⊕ Fin (2 * p ^ 2)) ∧
      ((example2MatrixC p).maxSingularValue ^ 2 /
          (α + β * ((example2MatrixC p)ᵀ).minSingularValue ^ 2) +
        2 * ((example2MatrixB p)ᵀ).maxSingularValue ^ 2 /
          (posDef_example2MatrixA p).isHermitian.isSymm.minEigenvalue <
        4 * (α + β * ((example2MatrixB p)ᵀ).minSingularValue ^ 2)) ∧
      spectralRadius ℂ ((blockTriangularIterMatrix (example2MatrixA p) (example2MatrixB p)
        (example2MatrixC p) α β).map Complex.ofReal) < 1 ∧
      (∀ b x₀ : ((((Fin (p * (p + 1)) ⊕ Fin (2 * p ^ 2)) ⊕ Fin (2 * p ^ 2)) ⊕
          Fin (2 * p ^ 2)) ⊕ Fin (p * (p + 1))) → ℝ,
        Tendsto (fun k : ℕ ↦ (blockTriangularIterStep (example2MatrixA p) (example2MatrixB p)
          (example2MatrixC p) α β b)^[k] x₀) atTop
          (nhds ((unsymmThreeBlockSaddleMatrix (example2MatrixA p) (example2MatrixB p)
            (example2MatrixC p))⁻¹ *ᵥ b))) ∧
      (∀ μ ∈ spectrum ℂ (((blockTriangularPrecond (example2MatrixA p) (example2MatrixB p)
          (example2MatrixC p) α β)⁻¹ * unsymmThreeBlockSaddleMatrix (example2MatrixA p)
          (example2MatrixB p) (example2MatrixC p)).map Complex.ofReal),
        ‖μ - 1‖ < 1 ∧ 0 < μ.re) := by
  have hp_pos : 0 < p := by omega
  have := nonempty_example2PrimalIndex hp_pos
  have := nonempty_example2MiddleIndex hp_pos
  have := nonempty_example2BottomIndex hp_pos
  have hA := posDef_example2MatrixA p
  have hB := hasFullRowRank_example2MatrixB p
  have hC := hasFullRowRank_example2MatrixC hp
  obtain ⟨_, _, _, _, hassump⟩ :=
    saddle_convergence_bound_of_alphaTilde_lt hA (example2MatrixB p) hC hα hβ
  have hl_pos : 0 < Fintype.card (Fin (p * (p + 1))) := by rw [card_example2BottomIndex]; nlinarith
  have hlm_lt : Fintype.card (Fin (p * (p + 1))) < Fintype.card (Fin (2 * p ^ 2)) := by
    rw [card_example2BottomIndex, card_example2MiddleIndex]; nlinarith
  have hmn_lt : Fintype.card (Fin (2 * p ^ 2)) <
      Fintype.card ((Fin (p * (p + 1)) ⊕ Fin (2 * p ^ 2)) ⊕ Fin (2 * p ^ 2)) := by
    rw [card_example2MiddleIndex, card_example2PrimalIndex]; nlinarith
  exact ⟨hl_pos, hlm_lt, hmn_lt, hassump, spectralRadius_lt_one_of_alphaTilde_lt hA hB hC hα hβ,
    fun b x₀ ↦ (tendsto_blockTriangularIterStep_of_alphaTilde_lt hA hB hC hα hβ b x₀).2,
    fun _ hμ ↦
      norm_sub_one_lt_one_of_mem_spectrum_preconditioned_of_alphaTilde_lt hA hB hC hα hβ hμ⟩

/-- Asymptotic convergence in `β` on the weighted block-diagonal Kronecker family: for every
`2 ≤ p` and fixed `0 < α`, there exists `β₀ > 0` such that `blockTriangularIterStep` converges
globally for all `β ≥ β₀`. -/
theorem exists_beta_tendsto_blockTriangularIterStep_example2 {p : ℕ} (hp : 2 ≤ p)
    {α : ℝ} (hα : 0 < α) :
    ∃ β₀ > 0, ∀ β ≥ β₀,
      spectralRadius ℂ ((blockTriangularIterMatrix (example2MatrixA p) (example2MatrixB p)
        (example2MatrixC p) α β).map Complex.ofReal) < 1 ∧
        ∀ b x₀ : ((((Fin (p * (p + 1)) ⊕ Fin (2 * p ^ 2)) ⊕ Fin (2 * p ^ 2)) ⊕
            Fin (2 * p ^ 2)) ⊕ Fin (p * (p + 1))) → ℝ,
          Tendsto (fun k : ℕ ↦ (blockTriangularIterStep (example2MatrixA p) (example2MatrixB p)
            (example2MatrixC p) α β b)^[k] x₀) atTop
            (nhds ((unsymmThreeBlockSaddleMatrix (example2MatrixA p) (example2MatrixB p)
              (example2MatrixC p))⁻¹ *ᵥ b)) := by
  have hp_pos : 0 < p := by omega
  have := nonempty_example2PrimalIndex hp_pos
  have := nonempty_example2MiddleIndex hp_pos
  have := nonempty_example2BottomIndex hp_pos
  exact exists_beta_tendsto_blockTriangularIterStep (posDef_example2MatrixA p)
    (hasFullRowRank_example2MatrixB p) (hasFullRowRank_example2MatrixC hp) hα

/-- Exact complex spectra `{1}`, `{1, -1}`, and `{1, 1 / 2, -1 / 2}` of the three Xie–Li
preconditioned operators on the weighted block-diagonal Kronecker family for every `2 ≤ p` (where
`l = p(p + 1) < 2p² = m`). -/
theorem spectra_xieLiPreconds_example2 {p : ℕ} (hp : 2 ≤ p) :
    spectrum ℂ (((xieLiPrecond1 (example2MatrixA p) (example2MatrixB p) (example2MatrixC p))⁻¹ *
        threeBlockSaddleMatrix (example2MatrixA p) (example2MatrixB p)
           (example2MatrixC p)).map Complex.ofReal) = {1} ∧
      spectrum ℂ (((xieLiPrecond2 (example2MatrixA p) (example2MatrixB p) (example2MatrixC p))⁻¹ *
        threeBlockSaddleMatrix (example2MatrixA p) (example2MatrixB p)
          (example2MatrixC p)).map Complex.ofReal) = {1, -1} ∧
      spectrum ℂ (((xieLiPrecond3 (example2MatrixA p) (example2MatrixB p) (example2MatrixC p))⁻¹ *
        threeBlockSaddleMatrix (example2MatrixA p) (example2MatrixB p)
          (example2MatrixC p)).map Complex.ofReal) = {1, (1 : ℂ) / 2, -(1 : ℂ) / 2} := by
  have hp_pos : 0 < p := by omega
  have := nonempty_example2PrimalIndex hp_pos
  have := nonempty_example2MiddleIndex hp_pos
  have := nonempty_example2BottomIndex hp_pos
  have hA := posDef_example2MatrixA p
  have hB := hasFullRowRank_example2MatrixB p
  have hC := hasFullRowRank_example2MatrixC hp
  have hlt : Fintype.card (Fin (p * (p + 1))) < Fintype.card (Fin (2 * p ^ 2)) := by
    rw [card_example2BottomIndex, card_example2MiddleIndex]; nlinarith
  exact ⟨spectrum_xieLiPrecond1_inv_mul hA hB hC, spectrum_xieLiPrecond2_inv_mul hA hB hC,
    spectrum_xieLiPrecond3_inv_mul_eq_of_card_lt hA hB hC hlt⟩

end Example2Convergence

/-! ### 3. End-to-End Iterative KKT Solution and Rank-Deficient Preconditioner Comparison -/

section IterativeKKTAndRankDeficiency

variable {n m l : Type*} [Fintype n] [Fintype m] [Fintype l]
  [DecidableEq n] [DecidableEq m] [DecidableEq l]

/-- **General rank-deficient preconditioner comparison**: when `A` is symmetric positive definite,
`B` has full row rank, and `C` lacks full row rank, the second Schur complement
`schurComplement2 A B C` is symmetric positive semidefinite and both exact-Schur preconditioners
`blockDiagPrecond2 A B C` and `xieLiPrecond1 A B C` are singular, whereas `blockDiagPrecond1` and
`blockTriangularPrecond` remain invertible for all `0 < α` and `0 ≤ β`. -/
theorem mosarqp_rankDeficient_precond_comparison
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ} {α β : ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : ¬ C.HasFullRowRank)
    (hα : 0 < α) (hβ : 0 ≤ β) :
    (schurComplement2 A B C).PosSemidef ∧
      ¬ IsUnit (blockDiagPrecond2 A B C) ∧
      ¬ IsUnit (xieLiPrecond1 A B C) ∧
      IsUnit (blockDiagPrecond1 A B C α β) ∧
      IsUnit (blockTriangularPrecond A B C α β) :=
  ⟨posSemidef_schurComplement2 hA hB C,
    not_isUnit_blockDiagPrecond2_of_not_hasFullRowRank A B hC,
    not_isUnit_xieLiPrecond1_of_not_hasFullRowRank A B hC,
    isUnit_blockDiagPrecond1 hA B C hα hβ,
    isUnit_blockTriangularPrecond hA B C hα hβ⟩

section NonemptyKKT

variable [Nonempty n] [Nonempty m] [Nonempty l]

/-- **End-to-end iterative solution of the equality-constrained quadratic program**: if `A` is
symmetric positive definite, `B` and `C` have full row rank on nonempty finite index types,
`0 < α`, `0 < β`, and the singular-value convergence bound holds, then for any linear cost vectors
`r : n → ℝ`, `q : l → ℝ`, and right-hand side `b : m → ℝ`, there exists a unique KKT stationary
triple `(xStar, yStar, lamStar)` satisfying `IsSaddleQPKKT A B C r q b xStar yStar lamStar`,
`(xStar, yStar)` is the unique global minimizer of `saddleQPObj A r q` over
`IsSaddleQPFeasible B C b`, and for every initial vector `u₀` the block upper-triangular iterates
`(blockTriangularIterStep A B C α β (vec3 (-r) (-b) (-q)))^[k] u₀` converge to
`vec3 xStar lamStar yStar`. -/
theorem tendsto_blockTriangularIterStep_to_saddleQPKKT
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ} {α β : ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank)
    (hα : 0 < α) (hβ : 0 < β)
    (hassump : C.maxSingularValue ^ 2 / (α + β * (Cᵀ).minSingularValue ^ 2) +
      2 * (Bᵀ).maxSingularValue ^ 2 / hA.isHermitian.isSymm.minEigenvalue <
        4 * (α + β * (Bᵀ).minSingularValue ^ 2))
    (r : n → ℝ) (q : l → ℝ) (b : m → ℝ) :
    ∃ (xStar : n → ℝ) (yStar : l → ℝ) (lamStar : m → ℝ),
      IsSaddleQPKKT A B C r q b xStar yStar lamStar ∧
        (∀ (x : n → ℝ) (y : l → ℝ) (lam : m → ℝ),
          IsSaddleQPKKT A B C r q b x y lam ↔ x = xStar ∧ y = yStar ∧ lam = lamStar) ∧
        (∀ (x : n → ℝ) (y : l → ℝ),
          (IsSaddleQPFeasible B C b x y ∧
            ∀ (x' : n → ℝ) (y' : l → ℝ), IsSaddleQPFeasible B C b x' y' →
              saddleQPObj A r q x y ≤ saddleQPObj A r q x' y') ↔
            x = xStar ∧ y = yStar) ∧
        (∀ u₀ : (n ⊕ m) ⊕ l → ℝ,
          Tendsto (fun k : ℕ ↦ (blockTriangularIterStep A B C α β (vec3 (-r) (-b) (-q)))^[k] u₀)
            atTop (nhds (vec3 xStar lamStar yStar))) := by
  obtain ⟨⟨xStar, yStar, lamStar⟩, ⟨hkktStar, hfeasStar, hoptStar⟩, huniqKKT⟩ :=
    existsUnique_isSaddleQPKKT_of_posDef hA hB hC r q b
  have hkkt_iff : ∀ (x : n → ℝ) (y : l → ℝ) (lam : m → ℝ),
      IsSaddleQPKKT A B C r q b x y lam ↔ x = xStar ∧ y = yStar ∧ lam = lamStar := fun x y lam ↦
    ⟨fun hkkt ↦ by
      obtain ⟨hfeas, hopt⟩ := saddleQPObj_le_of_isSaddleQPKKT hA.posSemidef hkkt
      have heq := huniqKKT (x, y, lam) ⟨hkkt, hfeas, hopt⟩
      exact ⟨congrArg Prod.fst heq, congrArg (fun p ↦ p.2.1) heq, congrArg (fun p ↦ p.2.2) heq⟩,
     by rintro ⟨rfl, rfl, rfl⟩; exact hkktStar⟩
  have hmin_iff : ∀ (x : n → ℝ) (y : l → ℝ),
      (IsSaddleQPFeasible B C b x y ∧
        ∀ (x' : n → ℝ) (y' : l → ℝ), IsSaddleQPFeasible B C b x' y' →
          saddleQPObj A r q x y ≤ saddleQPObj A r q x' y') ↔
        x = xStar ∧ y = yStar := fun x y ↦
    ⟨fun ⟨hfeas, hopt⟩ ↦ by
      by_contra hne_and
      have hne : (x, y) ≠ (xStar, yStar) := fun h ↦
        hne_and ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      linarith [saddleQPObj_lt_of_isSaddleQPKKT_of_ne hA hC hkktStar hfeas hne,
        hopt xStar yStar hfeasStar],
     by rintro ⟨rfl, rfl⟩; exact ⟨hfeasStar, hoptStar⟩⟩
  have hBu : unsymmThreeBlockSaddleMatrix A B C *ᵥ vec3 xStar lamStar yStar = vec3 (-r) (-b) (-q) :=
    (isSaddleQPKKT_iff_unsymmThreeBlockSaddleMatrix hA.isHermitian.isSymm B C r q b
      xStar yStar lamStar).mp hkktStar
  have hB_det : IsUnit (unsymmThreeBlockSaddleMatrix A B C).det :=
    (unsymmThreeBlockSaddleMatrix A B C).isUnit_iff_isUnit_det.mp
      (isUnit_unsymmThreeBlockSaddleMatrix hA hB hC)
  have hsol_eq : (unsymmThreeBlockSaddleMatrix A B C)⁻¹ *ᵥ vec3 (-r) (-b) (-q) =
      vec3 xStar lamStar yStar := by
    rw [← hBu, mulVec_mulVec, nonsing_inv_mul _ hB_det, one_mulVec]
  refine ⟨xStar, yStar, lamStar, hkktStar, hkkt_iff, hmin_iff, fun u₀ ↦ ?_⟩
  rw [← hsol_eq]
  exact (tendsto_blockTriangularIterStep_iterate hA hB hC hα hβ hassump (vec3 (-r) (-b) (-q)) u₀).2

/-- Specialization of `Papers.arxiv_2201_11282.tendsto_blockTriangularIterStep_to_saddleQPKKT`
under the explicit quadratic parameter selection `saddleParamAlphaTilde hA B C < α` and `α ≤ β`. -/
theorem tendsto_blockTriangularIterStep_to_saddleQPKKT_of_alphaTilde_lt
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ} {α β : ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank)
    (hα : saddleParamAlphaTilde hA B C < α) (hβ : α ≤ β)
    (r : n → ℝ) (q : l → ℝ) (b : m → ℝ) :
    ∃ (xStar : n → ℝ) (yStar : l → ℝ) (lamStar : m → ℝ),
      IsSaddleQPKKT A B C r q b xStar yStar lamStar ∧
        (∀ (x : n → ℝ) (y : l → ℝ) (lam : m → ℝ),
          IsSaddleQPKKT A B C r q b x y lam ↔ x = xStar ∧ y = yStar ∧ lam = lamStar) ∧
        (∀ (x : n → ℝ) (y : l → ℝ),
          (IsSaddleQPFeasible B C b x y ∧
            ∀ (x' : n → ℝ) (y' : l → ℝ), IsSaddleQPFeasible B C b x' y' →
              saddleQPObj A r q x y ≤ saddleQPObj A r q x' y') ↔
            x = xStar ∧ y = yStar) ∧
        (∀ u₀ : (n ⊕ m) ⊕ l → ℝ,
          Tendsto (fun k : ℕ ↦ (blockTriangularIterStep A B C α β (vec3 (-r) (-b) (-q)))^[k] u₀)
            atTop (nhds (vec3 xStar lamStar yStar))) := by
  obtain ⟨hα_pos, hβ_pos, _, _, hassump⟩ := saddle_convergence_bound_of_alphaTilde_lt hA B hC hα hβ
  exact tendsto_blockTriangularIterStep_to_saddleQPKKT hA hB hC hα_pos hβ_pos hassump r q b

end NonemptyKKT

end IterativeKKTAndRankDeficiency

end Papers.arxiv_2201_11282
