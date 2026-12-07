module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Sinha, S. P. Nandanoori,
   D. A. Barajas-Solano, "Online Real-time Learning of Dynamical Systems from Noisy Streaming
   Data: A Koopman Operator Approach", arXiv:2212.05259 (v2), https://arxiv.org/abs/2212.05259.
   Dedicated to the public domain (2022) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2212_05259.TransferOperators

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Extended Dynamic Mode Decomposition and Robust Linearized Approximation

This module formalizes Section 3 (`\label{sec_robust_koopman}`, lines 246–312) of S. Sinha,
S. P. Nandanoori, and D. A. Barajas-Solano, *"Online Real-time Learning of Dynamical Systems from
Noisy Streaming Data: A Koopman Operator Approach"*, `arXiv:2212.05259v2`, under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Extended Dynamic Mode Decomposition (`EDMD`, Section 3.1, lines 251–269)**:
   - Vector-valued observable dictionary $\Psi : \mathbb{R}^N \to \mathbb{R}^K$ and componentwise
     $L^2(\mu)$ integrability equivalence (`memLp_edmdObservables_iff`) together with Koopman
     invariance along invariant probability measures (`memLp_discreteKoopmanOp_edmdObservables`).
   - Snapshot data matrices `edmdDataMatrix`, `edmdNextDataMatrix` and empirical covariance
     matrices `edmdGram` ($\mathbf{G}$) and `edmdCross` ($\mathbf{A}$) from Eq. (2), together
     with transpose-product factorizations, symmetry,
     positive semidefiniteness of $\mathbf{G}$, and trajectory evaluations against
     `Dynamics.Semigroup.discreteKoopmanOp`.
   - The Frobenius least-squares EDMD optimization problem (`edmdResidual`) from Eq. (3),
     columnwise Euclidean splitting (`edmdResidual_sq_eq_sum_col`), global
     optimality of `G.pinv * A` (`isLeast_edmdResidual_pinv`), and unique minimum-Frobenius-norm
     characterization (`existsUnique_edmdMinimizer_minNorm`) via
     `PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`.
2. **Perturbed EDMD, Linearization, Frobenius Bounds, and Compactness (Section 3.2, lines
   271–312)**:
   - Measurement-perturbed Gram and cross-covariance matrices `edmdPerturbedGram`
     ($\mathbf{G}_\delta$), `edmdPerturbedCross` ($\mathbf{A}_\delta$) from Eq. (6), and the
     minimax residual `edmdPerturbedResidual` from Eq. (5).
   - First-order Fréchet-linearized matrix perturbations `edmdLinearizedPerturbG`
     ($\delta\mathbf{G}$) and `edmdLinearizedPerturbA` ($\delta\mathbf{A}$), exact rank-1
     Frobenius norm identity `frobenius_norm_vecMulVec`, and explicit Frobenius bounds matching
     lines 307–310.
   - Continuity and compactness of the linearized perturbation sets $\mathcal{U}_1$,
     $\mathcal{U}_2$, and $\mathcal{U} = \mathcal{U}_1 \cup \mathcal{U}_2$
     (`isCompact_edmdUncertaintySet`) for any compact state-perturbation set $\Delta$.
3. **First-Order Taylor Approximation Error (Proposition 4, Eq. (7))**:
   - Quadratic $O(\Lambda^2)$ Frobenius error bounds on $\mathbf{G}_\delta - (\mathbf{G} +
     \delta\mathbf{G})$ and $\mathbf{A}_\delta - (\mathbf{A} + \delta\mathbf{A})$ under local
     $L$-Lipschitz Fréchet derivatives, together with `IsLittleO` and $\varepsilon$–$\delta$
     approximation under plain $C^1$ (`ContDiff ℝ 1 Ψ`) observables.
   - Residual perturbation comparison bound against `‖(G + dG) * K - (A + dA)‖` and outer
     minimax attainment over $\mathcal{U} \times \mathcal{U}$.
4. **Non-vacuity witness**:
   - Concrete $C^\infty$ quadratic dictionary `quadDictionary` on `EuclideanSpace ℝ (Fin 2)` into
     `EuclideanSpace ℝ (Fin 3)` with globally $2$-Lipschitz derivative, evaluated along
     `cubicRadialContraction`, witnessing nonzero Gram/cross matrices, unique minimum-norm
     pseudoinverse solution, nontrivial compact uncertainty sets, and explicit $O(\Lambda^2)$
     Taylor approximation.

## Main declarations

- `memLp_edmdObservables_iff`, `memLp_discreteKoopmanOp_edmdObservables`, `edmdDataMatrix`,
  `edmdNextDataMatrix`, `edmdGram`, `edmdCross`, `edmdGram_eq_transpose_mul`,
  `edmdCross_eq_transpose_mul`, `edmdGram_isSymm`, `edmdGram_posSemidef`,
  `edmdCross_trajectory_apply`.
- `edmdResidual`, `edmdResidual_sq_eq_sum_col`, `isLeast_edmdResidual_pinv`,
  `isLeast_edmdResidual_sq_pinv`, `existsUnique_edmdMinimizer_minNorm`.
- `edmdPerturbedGram`, `edmdPerturbedCross`, `edmdPerturbedResidual`, `edmdLinearizedPerturbG`,
  `edmdLinearizedPerturbA`, `frobenius_norm_vecMulVec`,
  `frobenius_norm_edmdLinearizedPerturbG_le_of_bound`,
  `frobenius_norm_edmdLinearizedPerturbA_le_of_bound`, `edmdUncertaintySet`,
  `isCompact_edmdUncertaintySet`.
- `frobenius_norm_edmdPerturbedGram_sub_linearized_le_of_bound`,
  `frobenius_norm_edmdPerturbedCross_sub_linearized_le_of_bound`,
  `isLittleO_edmdPerturbedGram_sub_linearized`, `isLittleO_edmdPerturbedCross_sub_linearized`,
  `exists_bound_edmdPerturbed_sub_linearized_of_contDiff`,
  `abs_edmdPerturbedResidual_sub_linearized_le_of_lipschitz`,
  `exists_isMaxOn_edmdLinearizedResidual`.
- `quadDictionary`, `contDiff_quadDictionary`, `fderiv_quadDictionary_apply`,
  `norm_fderiv_quadDictionary_sub_le`, `quadDictionary_edmd_witness`.

## Source correspondence

Formalizes Section 3.1 and Section 3.2 through Proposition 4 (`\label{sec_robust_koopman}`,
lines 246–312) of `arXiv:2212.05259v2`:

- Section 3.1 observable dictionary & Eq. (2) (`\label{G_and_A_formula}`, lines 252–262):
  `memLp_edmdObservables_iff`, `memLp_discreteKoopmanOp_edmdObservables`, `edmdDataMatrix`,
  `edmdNextDataMatrix`, `edmdGram`, `edmdCross`, `edmdGram_eq_transpose_mul`,
  `edmdCross_eq_transpose_mul`, `edmdGram_isSymm`, `edmdGram_posSemidef`,
  `edmdCross_eq_koopman_of_step`, `edmdCross_trajectory_apply`.
- Section 3.1 Eq. (3) (`\label{EDMD_opt}`, lines 264–268): `edmdResidual`,
  `edmdResidual_sq_eq_sum_col`, `edmdResidual_pinv_le`, `isLeast_edmdResidual_pinv`,
  `isLeast_edmdResidual_sq_pinv`, `frobenius_norm_sq_eq_norm_pinv_sq_add_norm_sub_sq_of_min`,
  `existsUnique_edmdMinimizer_minNorm`.
- Section 3.2 Eqs. (4)–(6) (`\label{edmd_robust}`, lines 272–288): `edmdPerturbedGram`,
  `edmdPerturbedCross`, `edmdPerturbedResidual`, `edmdPerturbedGram_zero`,
  `edmdPerturbedCross_zero`, `edmdPerturbedResidual_zero`.
- Section 3.2 Proposition 4 & Eq. (7) (`\label{edmd_robust_convex}`, lines 290–312):
  `edmdLinearizedPerturbG`, `edmdLinearizedPerturbA`, `frobenius_norm_edmdLinearizedPerturbG_le`,
  `frobenius_norm_edmdLinearizedPerturbG_le_of_bound`, `frobenius_norm_edmdLinearizedPerturbA_le`,
  `frobenius_norm_edmdLinearizedPerturbA_le_of_bound`, `edmdUncertaintySet`,
  `isCompact_edmdUncertaintySet`, `frobenius_norm_edmdPerturbedGram_sub_linearized_le_of_bound`,
  `frobenius_norm_edmdPerturbedCross_sub_linearized_le_of_bound`,
  `isLittleO_edmdPerturbedGram_sub_linearized`, `isLittleO_edmdPerturbedCross_sub_linearized`,
  `exists_bound_edmdPerturbed_sub_linearized_of_contDiff`,
  `abs_edmdPerturbedResidual_sub_linearized_le_of_lipschitz`,
  `exists_isMaxOn_edmdLinearizedResidual`.

## Formalization Notes

None (minor notational conventions in lines 286 and 300–310—switching between $\mathbb{C}^{K
\times K}$ and $\mathbb{R}^{K \times K}$, writing $z_i$ for $x_i$, summing $1 \dots M$ vs
$1 \dots M - 1$, and writing $\Psi^\top(x_i)\delta x_i\Psi'(x_i)$ for the outer product
$\Psi(x_i)^\top (D\Psi(x_i)\,\delta x_i)$ of Eq. (6)—are normalized over `ℝ` with `Fin (M - 1)`
indexing and `fderiv ℝ Ψ`).
-/

public section

namespace Papers.arxiv_2212_05259

open Dynamics MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Extended Dynamic Mode Decomposition (`EDMD`, Section 3.1) -/

section EDMDBasic

/-- A vector-valued observable dictionary `Ψ : ℝ^N → ℝ^K` lies in `L²(μ)` if and only if each
scalar component `fun x ↦ Ψ x j` lies in `L²(μ)`. -/
theorem memLp_edmdObservables_iff {N K : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K)) :
    (∀ j : Fin K, MemLp (fun x ↦ Ψ x j) 2 μ) ↔ MemLp Ψ 2 μ :=
  MeasureTheory.memLp_piLp_iff.symm

/-- Along a measurable dynamical system `T` preserving a probability measure `μ`, square
integrability of an observable dictionary `Ψ` is preserved under one-step Koopman pullback on each
component. -/
theorem memLp_discreteKoopmanOp_edmdObservables {N K : ℕ}
    {T : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hμ : IsInvariantProbabilityMeasure T μ) (hT : Measurable T)
    {Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K)}
    (hΨ : ∀ j : Fin K, MemLp (fun x ↦ Ψ x j) 2 μ) :
    ∀ j : Fin K, MemLp (Semigroup.discreteKoopmanOp T (fun x ↦ Ψ x j)) 2 μ :=
  fun j ↦ (hΨ j).comp_measurePreserving (hμ.measurePreserving hT)

/-- Snapshot observable matrix with `(M - 1)` rows `Ψ (x_i)` for `i = 0, ..., M - 2`. -/
def edmdDataMatrix {N K M : ℕ} (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) : Matrix (Fin (M - 1)) (Fin K) ℝ :=
  Matrix.of fun i j ↦ Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩) j

theorem edmdDataMatrix_def {N K M : ℕ} (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    edmdDataMatrix Ψ x = Matrix.of fun i j ↦ Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩) j := by rfl

@[simp] theorem edmdDataMatrix_apply {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (i : Fin (M - 1)) (j : Fin K) :
    edmdDataMatrix Ψ x i j = Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩) j := by rfl

/-- Time-shifted snapshot observable matrix with rows `Ψ (x_{i + 1})` for `i = 0, ..., M - 2`. -/
def edmdNextDataMatrix {N K M : ℕ} (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) : Matrix (Fin (M - 1)) (Fin K) ℝ :=
  Matrix.of fun i j ↦ Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩) j

theorem edmdNextDataMatrix_def {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    edmdNextDataMatrix Ψ x =
      Matrix.of fun i j ↦ Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩) j := by rfl

@[simp] theorem edmdNextDataMatrix_apply {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (i : Fin (M - 1)) (j : Fin K) :
    edmdNextDataMatrix Ψ x i j = Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩) j := by rfl

/-- Empirical EDMD Gram matrix
$\mathbf{G} = \frac{1}{M} \sum_{i=1}^{M-1} \Psi(x_i)^\top \Psi(x_i)$. -/
noncomputable def edmdGram {N K M : ℕ} (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) : Matrix (Fin K) (Fin K) ℝ :=
  (1 / (M : ℝ)) • ∑ i : Fin (M - 1),
    Matrix.vecMulVec (Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩))
      (Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩))

theorem edmdGram_def {N K M : ℕ} (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    edmdGram Ψ x = (1 / (M : ℝ)) • ∑ i : Fin (M - 1),
      Matrix.vecMulVec (Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩))
        (Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)) := by rfl

@[simp] theorem edmdGram_apply {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (j k : Fin K) :
    edmdGram Ψ x j k = (1 / (M : ℝ)) * ∑ i : Fin (M - 1),
      Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩) j * Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩) k := by
  simp only [edmdGram_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]

/-- Empirical EDMD cross-covariance matrix
$\mathbf{A} = \frac{1}{M} \sum_{i=1}^{M-1} \Psi(x_i)^\top \Psi(x_{i+1})$. -/
noncomputable def edmdCross {N K M : ℕ} (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) : Matrix (Fin K) (Fin K) ℝ :=
  (1 / (M : ℝ)) • ∑ i : Fin (M - 1),
    Matrix.vecMulVec (Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩))
      (Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩))

theorem edmdCross_def {N K M : ℕ} (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    edmdCross Ψ x = (1 / (M : ℝ)) • ∑ i : Fin (M - 1),
      Matrix.vecMulVec (Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩))
        (Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩)) := by rfl

@[simp] theorem edmdCross_apply {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (j k : Fin K) :
    edmdCross Ψ x j k = (1 / (M : ℝ)) * ∑ i : Fin (M - 1),
      Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩) j *
        Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩) k := by
  simp only [edmdCross_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]

/-- Snapshot matrix factorization $\mathbf{G} = \frac{1}{M} \mathbf{X}^\top \mathbf{X}$. -/
theorem edmdGram_eq_transpose_mul {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    edmdGram Ψ x = (1 / (M : ℝ)) • ((edmdDataMatrix Ψ x)ᵀ * edmdDataMatrix Ψ x) := by
  ext j k; simp [Matrix.mul_apply]

/-- Snapshot matrix factorization $\mathbf{A} = \frac{1}{M} \mathbf{X}^\top \mathbf{X}_+$. -/
theorem edmdCross_eq_transpose_mul {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    edmdCross Ψ x = (1 / (M : ℝ)) • ((edmdDataMatrix Ψ x)ᵀ * edmdNextDataMatrix Ψ x) := by
  ext j k; simp [Matrix.mul_apply]

/-- The empirical EDMD Gram matrix `edmdGram Ψ x` is symmetric. -/
theorem edmdGram_isSymm {N K M : ℕ} (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) : (edmdGram Ψ x).IsSymm := by
  rw [Matrix.IsSymm, edmdGram_eq_transpose_mul, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- The empirical EDMD Gram matrix `edmdGram Ψ x` is positive semidefinite. -/
theorem edmdGram_posSemidef {N K M : ℕ} (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) : (edmdGram Ψ x).PosSemidef := by
  rw [edmdGram_eq_transpose_mul]
  have hgram : ((edmdDataMatrix Ψ x)ᵀ * edmdDataMatrix Ψ x).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (edmdDataMatrix Ψ x)
  exact hgram.smul (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))

/-- Along any sequence satisfying $x_{i+1} = T(x_i)$, entries of `edmdCross Ψ x` pair
$\psi_j(x_i)$ with $(\mathbb{U}_T \psi_k)(x_i)$. -/
theorem edmdCross_eq_koopman_of_step {N K M : ℕ}
    {T : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    {x : Fin M → EuclideanSpace ℝ (Fin N)}
    (hstep : ∀ i : Fin (M - 1),
      x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩ = T (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩))
    (j k : Fin K) :
    edmdCross Ψ x j k = (1 / (M : ℝ)) * ∑ i : Fin (M - 1),
      Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩) j *
        Semigroup.discreteKoopmanOp T (fun y ↦ Ψ y k) (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩) := by
  rw [edmdCross_apply]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hstep i, Semigroup.discreteKoopmanOp_apply]

/-- Along a `discreteTrajectory T x₀`, entries of `edmdCross` equal the empirical average of
$\psi_j(x_i) (\mathbb{U}_T \psi_k)(x_i)$. -/
theorem edmdCross_trajectory_apply {N K M : ℕ}
    (T : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (x₀ : EuclideanSpace ℝ (Fin N))
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K)) (j k : Fin K) :
    edmdCross Ψ (fun i : Fin M ↦ discreteTrajectory T x₀ i.1) j k =
      (1 / (M : ℝ)) * ∑ i : Fin (M - 1),
        Ψ (discreteTrajectory T x₀ i.1) j *
          Semigroup.discreteKoopmanOp T (fun y ↦ Ψ y k) (discreteTrajectory T x₀ i.1) :=
  edmdCross_eq_koopman_of_step Ψ (fun i ↦ discreteTrajectory_succ T x₀ i.1) j k

end EDMDBasic

section EDMDLeastSquares

/-- Frobenius residual `‖G * Kmat - A‖` of the EDMD least-squares problem. -/
noncomputable def edmdResidual {K : ℕ} (G A Kmat : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  ‖G * Kmat - A‖

theorem edmdResidual_def {K : ℕ} (G A Kmat : Matrix (Fin K) (Fin K) ℝ) :
    edmdResidual G A Kmat = ‖G * Kmat - A‖ := by rfl

/-- Columnwise Euclidean decomposition of the squared Frobenius norm of any real matrix. -/
theorem frobenius_norm_sq_eq_sum_col_sq {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) : ‖B‖ ^ 2 = ∑ j : n, ‖WithLp.toLp 2 (fun i : m ↦ B i j)‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]

/-- Columnwise Euclidean least-squares decomposition of `edmdResidual G A Kmat ^ 2`. -/
theorem edmdResidual_sq_eq_sum_col {K : ℕ} (G A Kmat : Matrix (Fin K) (Fin K) ℝ) :
    edmdResidual G A Kmat ^ 2 = ∑ j : Fin K,
      ‖G.toEuclideanLin (WithLp.toLp 2 (fun i ↦ Kmat i j)) -
        WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2 := by
  rw [edmdResidual_def, frobenius_norm_sq_eq_sum_col_sq]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (fun v : EuclideanSpace ℝ (Fin K) ↦ ‖v‖ ^ 2) ?_
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec,
    dotProduct]

private lemma toLp_col_pinv_mul {K : ℕ} (G A : Matrix (Fin K) (Fin K) ℝ) (j : Fin K) :
    WithLp.toLp 2 (fun i ↦ (G.pinv * A) i j) =
      G.pinv.toEuclideanLin (WithLp.toLp 2 (fun r ↦ A r j)) := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec,
    dotProduct]

/-- The Moore–Penrose pseudoinverse solution `G.pinv * A` achieves residual at most that of any
matrix `Kmat : Matrix (Fin K) (Fin K) ℝ`. -/
theorem edmdResidual_pinv_le {K : ℕ} (G A Kmat : Matrix (Fin K) (Fin K) ℝ) :
    edmdResidual G A (G.pinv * A) ≤ edmdResidual G A Kmat := by
  have h1 : 0 ≤ edmdResidual G A (G.pinv * A) := by rw [edmdResidual_def]; exact norm_nonneg _
  have h2 : 0 ≤ edmdResidual G A Kmat := by rw [edmdResidual_def]; exact norm_nonneg _
  refine (sq_le_sq₀ h1 h2).mp ?_
  rw [edmdResidual_sq_eq_sum_col, edmdResidual_sq_eq_sum_col]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [toLp_col_pinv_mul]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (Matrix.isLeastSquaresSol_pinv G (WithLp.toLp 2 (fun r ↦ A r j))
      (WithLp.toLp 2 (fun i ↦ Kmat i j))) 2

/-- `G.pinv * A` is a global minimizer of `edmdResidual G A`. -/
theorem isLeast_edmdResidual_pinv {K : ℕ} (G A : Matrix (Fin K) (Fin K) ℝ) :
    IsLeast (Set.range (edmdResidual G A)) (edmdResidual G A (G.pinv * A)) :=
  ⟨⟨G.pinv * A, rfl⟩, by rintro _ ⟨Kmat, rfl⟩; exact edmdResidual_pinv_le G A Kmat⟩

/-- `G.pinv * A` is a global minimizer of `fun Kmat ↦ edmdResidual G A Kmat ^ 2`. -/
theorem isLeast_edmdResidual_sq_pinv {K : ℕ} (G A : Matrix (Fin K) (Fin K) ℝ) :
    IsLeast (Set.range (fun Kmat ↦ edmdResidual G A Kmat ^ 2))
      (edmdResidual G A (G.pinv * A) ^ 2) :=
  ⟨⟨G.pinv * A, rfl⟩, by
    rintro _ ⟨Kmat, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (edmdResidual_pinv_le G A Kmat) 2⟩

/-- Pythagorean Frobenius norm decomposition for every global minimizer `Kmat` of
`edmdResidual G A`: `‖Kmat‖ ^ 2 = ‖G.pinv * A‖ ^ 2 + ‖Kmat - G.pinv * A‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_norm_pinv_sq_add_norm_sub_sq_of_min {K : ℕ}
    {G A Kmat : Matrix (Fin K) (Fin K) ℝ}
    (hmin : ∀ L : Matrix (Fin K) (Fin K) ℝ, edmdResidual G A Kmat ≤ edmdResidual G A L) :
    ‖Kmat‖ ^ 2 = ‖G.pinv * A‖ ^ 2 + ‖Kmat - G.pinv * A‖ ^ 2 := by
  have heq_sq : edmdResidual G A Kmat ^ 2 = edmdResidual G A (G.pinv * A) ^ 2 :=
    congrArg (· ^ 2) (le_antisymm (hmin (G.pinv * A)) (edmdResidual_pinv_le G A Kmat))
  rw [edmdResidual_sq_eq_sum_col, edmdResidual_sq_eq_sum_col] at heq_sq
  have hdiff_zero : ∑ j : Fin K,
      (‖G.toEuclideanLin (WithLp.toLp 2 (fun i ↦ Kmat i j)) -
          WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2 -
        ‖G.toEuclideanLin (WithLp.toLp 2 (fun i ↦ (G.pinv * A) i j)) -
          WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib, heq_sq, sub_self]
  have hcol_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin K)),
      0 ≤ ‖G.toEuclideanLin (WithLp.toLp 2 (fun i ↦ Kmat i j)) -
          WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2 -
        ‖G.toEuclideanLin (WithLp.toLp 2 (fun i ↦ (G.pinv * A) i j)) -
          WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2 := fun j _ ↦ by
    rw [sub_nonneg, toLp_col_pinv_mul]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (Matrix.isLeastSquaresSol_pinv G (WithLp.toLp 2 (fun r ↦ A r j))
        (WithLp.toLp 2 (fun i ↦ Kmat i j))) 2
  have hcol_eq := (Finset.sum_eq_zero_iff_of_nonneg hcol_nonneg).mp hdiff_zero
  have hcol_ls : ∀ j : Fin K,
      G.IsLeastSquaresSol (WithLp.toLp 2 (fun i ↦ A i j))
        (WithLp.toLp 2 (fun i ↦ Kmat i j)) := fun j y ↦ by
    have h0 := sub_eq_zero.mp (hcol_eq j (Finset.mem_univ j))
    have hsq : ‖G.toEuclideanLin (WithLp.toLp 2 (fun i ↦ Kmat i j)) -
          WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2 =
        ‖G.toEuclideanLin (G.pinv.toEuclideanLin (WithLp.toLp 2 (fun r ↦ A r j))) -
          WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2 := by simpa only [toLp_col_pinv_mul] using h0
    rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq]
    exact Matrix.isLeastSquaresSol_pinv G (WithLp.toLp 2 (fun r ↦ A r j)) y
  rw [frobenius_norm_sq_eq_sum_col_sq, frobenius_norm_sq_eq_sum_col_sq,
    frobenius_norm_sq_eq_sum_col_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.norm_sq_eq_norm_pinv_sq_add_norm_sub_sq (hcol_ls j), toLp_col_pinv_mul]
  have hsub : (WithLp.toLp 2 fun i ↦ Kmat i j) -
      G.pinv.toEuclideanLin (WithLp.toLp 2 fun r ↦ A r j) =
      WithLp.toLp 2 fun i ↦ (Kmat - G.pinv * A) i j := by
    rw [← toLp_col_pinv_mul]; ext i; simp
  rw [hsub]

/-- `G.pinv * A` is the unique minimum-Frobenius-norm global minimizer of `edmdResidual G A`. -/
theorem existsUnique_edmdMinimizer_minNorm {K : ℕ} (G A : Matrix (Fin K) (Fin K) ℝ) :
    ∃! Kmat : Matrix (Fin K) (Fin K) ℝ,
      (∀ L : Matrix (Fin K) (Fin K) ℝ, edmdResidual G A Kmat ≤ edmdResidual G A L) ∧
        ∀ L : Matrix (Fin K) (Fin K) ℝ,
          (∀ M' : Matrix (Fin K) (Fin K) ℝ, edmdResidual G A L ≤ edmdResidual G A M') →
            ‖Kmat‖ ≤ ‖L‖ := by
  refine ⟨G.pinv * A, ⟨edmdResidual_pinv_le G A, fun L hL ↦ ?_⟩, ?_⟩
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [frobenius_norm_sq_eq_norm_pinv_sq_add_norm_sub_sq_of_min hL]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rintro Kmat ⟨hKmin, hKnorm⟩
    have hpy := frobenius_norm_sq_eq_norm_pinv_sq_add_norm_sub_sq_of_min hKmin
    have hnorm_sq_le := pow_le_pow_left₀ (norm_nonneg _)
      (hKnorm (G.pinv * A) (edmdResidual_pinv_le G A)) 2
    have hsub_sq : ‖Kmat - G.pinv * A‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖Kmat - G.pinv * A‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub_sq))

end EDMDLeastSquares

/-! ### 2. Perturbed EDMD, Linearized Perturbations, and Compactness (Section 3.2) -/

section PerturbedEDMD

/-- Measurement-perturbed Gram matrix
$\mathbf{G}_\delta = \frac{1}{M}\sum_{i=1}^{M-1}\Psi(x_i)^\top\Psi(x_i+\delta x_i)$. -/
noncomputable def edmdPerturbedGram {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x δ : Fin M → EuclideanSpace ℝ (Fin N)) : Matrix (Fin K) (Fin K) ℝ :=
  (1 / (M : ℝ)) • ∑ i : Fin (M - 1),
    Matrix.vecMulVec (Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩))
      (Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩ + δ ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩))

theorem edmdPerturbedGram_def {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x δ : Fin M → EuclideanSpace ℝ (Fin N)) :
    edmdPerturbedGram Ψ x δ = (1 / (M : ℝ)) • ∑ i : Fin (M - 1),
      Matrix.vecMulVec (Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩))
        (Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩ + δ ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)) := by rfl

@[simp] theorem edmdPerturbedGram_apply {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x δ : Fin M → EuclideanSpace ℝ (Fin N)) (j k : Fin K) :
    edmdPerturbedGram Ψ x δ j k = (1 / (M : ℝ)) * ∑ i : Fin (M - 1),
      Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩) j *
        Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩ + δ ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩) k := by
  simp only [edmdPerturbedGram_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]

@[simp] theorem edmdPerturbedGram_zero {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) : edmdPerturbedGram Ψ x 0 = edmdGram Ψ x := by
  ext j k; simp

/-- Measurement-perturbed cross-covariance matrix
$\mathbf{A}_\delta = \frac{1}{M}\sum_{i=1}^{M-1}\Psi(x_i)^\top\Psi(x_{i+1}+\delta x_{i+1})$. -/
noncomputable def edmdPerturbedCross {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x δ : Fin M → EuclideanSpace ℝ (Fin N)) : Matrix (Fin K) (Fin K) ℝ :=
  (1 / (M : ℝ)) • ∑ i : Fin (M - 1),
    Matrix.vecMulVec (Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩))
      (Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩ +
        δ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩))

theorem edmdPerturbedCross_def {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x δ : Fin M → EuclideanSpace ℝ (Fin N)) :
    edmdPerturbedCross Ψ x δ = (1 / (M : ℝ)) • ∑ i : Fin (M - 1),
      Matrix.vecMulVec (Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩))
        (Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩ +
          δ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩)) := by rfl

@[simp] theorem edmdPerturbedCross_apply {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x δ : Fin M → EuclideanSpace ℝ (Fin N)) (j k : Fin K) :
    edmdPerturbedCross Ψ x δ j k = (1 / (M : ℝ)) * ∑ i : Fin (M - 1),
      Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩) j *
        Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩ +
          δ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩) k := by
  simp only [edmdPerturbedCross_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]

@[simp] theorem edmdPerturbedCross_zero {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) : edmdPerturbedCross Ψ x 0 = edmdCross Ψ x := by
  ext j k; simp

/-- Perturbed EDMD cost $\mathcal{J}(\mathbf{K}, \mathbf{G}_\delta, \mathbf{A}_\delta) =
\|\mathbf{G}_\delta \mathbf{K} - \mathbf{A}_\delta\|_F$. -/
noncomputable def edmdPerturbedResidual {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (Kmat : Matrix (Fin K) (Fin K) ℝ)
    (δ : Fin M → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ‖edmdPerturbedGram Ψ x δ * Kmat - edmdPerturbedCross Ψ x δ‖

theorem edmdPerturbedResidual_def {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (Kmat : Matrix (Fin K) (Fin K) ℝ)
    (δ : Fin M → EuclideanSpace ℝ (Fin N)) :
    edmdPerturbedResidual Ψ x Kmat δ =
      ‖edmdPerturbedGram Ψ x δ * Kmat - edmdPerturbedCross Ψ x δ‖ := by rfl

theorem edmdPerturbedResidual_eq_edmdResidual {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (Kmat : Matrix (Fin K) (Fin K) ℝ)
    (δ : Fin M → EuclideanSpace ℝ (Fin N)) :
    edmdPerturbedResidual Ψ x Kmat δ =
      edmdResidual (edmdPerturbedGram Ψ x δ) (edmdPerturbedCross Ψ x δ) Kmat := by rfl

@[simp] theorem edmdPerturbedResidual_zero {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (Kmat : Matrix (Fin K) (Fin K) ℝ) :
    edmdPerturbedResidual Ψ x Kmat 0 = edmdResidual (edmdGram Ψ x) (edmdCross Ψ x) Kmat := by
  simp [edmdPerturbedResidual_def, edmdResidual_def]

/-- First-order linearized Gram perturbation
$\delta\mathbf{G} = \frac{1}{M}\sum_{i=1}^{M-1}\Psi(x_i)^\top(D\Psi(x_i)\,\delta x_i)$. -/
noncomputable def edmdLinearizedPerturbG {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x δ : Fin M → EuclideanSpace ℝ (Fin N)) : Matrix (Fin K) (Fin K) ℝ :=
  (1 / (M : ℝ)) • ∑ i : Fin (M - 1),
    Matrix.vecMulVec (Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩))
      (fderiv ℝ Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩) (δ ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩))

theorem edmdLinearizedPerturbG_def {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x δ : Fin M → EuclideanSpace ℝ (Fin N)) :
    edmdLinearizedPerturbG Ψ x δ = (1 / (M : ℝ)) • ∑ i : Fin (M - 1),
      Matrix.vecMulVec (Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩))
        (fderiv ℝ Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩) (δ ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)) := by
  rfl

@[simp] theorem edmdLinearizedPerturbG_apply {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x δ : Fin M → EuclideanSpace ℝ (Fin N)) (j k : Fin K) :
    edmdLinearizedPerturbG Ψ x δ j k = (1 / (M : ℝ)) * ∑ i : Fin (M - 1),
      Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩) j *
        fderiv ℝ Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩) (δ ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩) k := by
  simp only [edmdLinearizedPerturbG_def, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]

@[simp] theorem edmdLinearizedPerturbG_zero {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) : edmdLinearizedPerturbG Ψ x 0 = 0 := by ext j k; simp

/-- First-order linearized cross-covariance perturbation
$\delta\mathbf{A} = \frac{1}{M}\sum_{i=1}^{M-1}\Psi(x_i)^\top(D\Psi(x_{i+1})\,\delta x_{i+1})$. -/
noncomputable def edmdLinearizedPerturbA {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x δ : Fin M → EuclideanSpace ℝ (Fin N)) : Matrix (Fin K) (Fin K) ℝ :=
  (1 / (M : ℝ)) • ∑ i : Fin (M - 1),
    Matrix.vecMulVec (Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩))
      (fderiv ℝ Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩)
        (δ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩))

theorem edmdLinearizedPerturbA_def {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x δ : Fin M → EuclideanSpace ℝ (Fin N)) :
    edmdLinearizedPerturbA Ψ x δ = (1 / (M : ℝ)) • ∑ i : Fin (M - 1),
      Matrix.vecMulVec (Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩))
        (fderiv ℝ Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩)
          (δ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩)) := by rfl

@[simp] theorem edmdLinearizedPerturbA_apply {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x δ : Fin M → EuclideanSpace ℝ (Fin N)) (j k : Fin K) :
    edmdLinearizedPerturbA Ψ x δ j k = (1 / (M : ℝ)) * ∑ i : Fin (M - 1),
      Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩) j *
        fderiv ℝ Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩)
          (δ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩) k := by
  simp only [edmdLinearizedPerturbA_def, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]

@[simp] theorem edmdLinearizedPerturbA_zero {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) : edmdLinearizedPerturbA Ψ x 0 = 0 := by ext j k; simp

/-- Bundled `ℝ`-linear map `δ ↦ edmdLinearizedPerturbG Ψ x δ`. -/
noncomputable def edmdLinearizedPerturbGLinearMap {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    (Fin M → EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] Matrix (Fin K) (Fin K) ℝ where
  toFun := edmdLinearizedPerturbG Ψ x
  map_add' _ _ := by ext j k; simp [Finset.sum_add_distrib, mul_add]
  map_smul' _ _ := by ext j k; simp [Finset.mul_sum, mul_left_comm]

theorem edmdLinearizedPerturbGLinearMap_def {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    ⇑(edmdLinearizedPerturbGLinearMap Ψ x) = edmdLinearizedPerturbG Ψ x := by rfl

@[simp] theorem edmdLinearizedPerturbGLinearMap_apply {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x δ : Fin M → EuclideanSpace ℝ (Fin N)) :
    edmdLinearizedPerturbGLinearMap Ψ x δ = edmdLinearizedPerturbG Ψ x δ := by rfl

/-- Bundled `ℝ`-linear map `δ ↦ edmdLinearizedPerturbA Ψ x δ`. -/
noncomputable def edmdLinearizedPerturbALinearMap {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    (Fin M → EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] Matrix (Fin K) (Fin K) ℝ where
  toFun := edmdLinearizedPerturbA Ψ x
  map_add' _ _ := by ext j k; simp [Finset.sum_add_distrib, mul_add]
  map_smul' _ _ := by ext j k; simp [Finset.mul_sum, mul_left_comm]

theorem edmdLinearizedPerturbALinearMap_def {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    ⇑(edmdLinearizedPerturbALinearMap Ψ x) = edmdLinearizedPerturbA Ψ x := by rfl

@[simp] theorem edmdLinearizedPerturbALinearMap_apply {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x δ : Fin M → EuclideanSpace ℝ (Fin N)) :
    edmdLinearizedPerturbALinearMap Ψ x δ = edmdLinearizedPerturbA Ψ x δ := by rfl

/-- Continuity of `δ ↦ edmdLinearizedPerturbG Ψ x δ` on `Fin M → EuclideanSpace ℝ (Fin N)`. -/
theorem continuous_edmdLinearizedPerturbG {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) : Continuous (edmdLinearizedPerturbG Ψ x) :=
  (edmdLinearizedPerturbGLinearMap Ψ x).continuous_of_finiteDimensional

/-- Continuity of `δ ↦ edmdLinearizedPerturbA Ψ x δ` on `Fin M → EuclideanSpace ℝ (Fin N)`. -/
theorem continuous_edmdLinearizedPerturbA {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) : Continuous (edmdLinearizedPerturbA Ψ x) :=
  (edmdLinearizedPerturbALinearMap Ψ x).continuous_of_finiteDimensional

/-- Exact rank-1 Frobenius norm identity: `‖Matrix.vecMulVec u v‖ = ‖u‖ * ‖v‖`. -/
theorem frobenius_norm_vecMulVec {m n : Type*} [Fintype m] [Fintype n]
    (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) : ‖Matrix.vecMulVec u v‖ = ‖u‖ * ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul, mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, Real.norm_eq_abs, sq_abs]; ring

/-- Frobenius norm bound on the linearized Gram perturbation `δG`:
`‖δG‖ ≤ (1 / M) * ∑ i, ‖Ψ (x_i)‖ * ‖fderiv ℝ Ψ (x_i)‖ * ‖δ_i‖`. -/
theorem frobenius_norm_edmdLinearizedPerturbG_le {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x δ : Fin M → EuclideanSpace ℝ (Fin N)) :
    ‖edmdLinearizedPerturbG Ψ x δ‖ ≤ (1 / (M : ℝ)) * ∑ i : Fin (M - 1),
      ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ * ‖fderiv ℝ Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ *
        ‖δ ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩‖ := by
  rw [edmdLinearizedPerturbG_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
    (by positivity)
  rw [frobenius_norm_vecMulVec, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)

/-- Uniform Frobenius norm bound on `δG` when `∀ i, ‖δ i‖ ≤ Λ`. -/
theorem frobenius_norm_edmdLinearizedPerturbG_le_of_bound {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x δ : Fin M → EuclideanSpace ℝ (Fin N)) {Λ : ℝ} (hδ : ∀ i : Fin M, ‖δ i‖ ≤ Λ) :
    ‖edmdLinearizedPerturbG Ψ x δ‖ ≤ (Λ / (M : ℝ)) * ∑ i : Fin (M - 1),
      ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ *
        ‖fderiv ℝ Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ := by
  refine (frobenius_norm_edmdLinearizedPerturbG_le Ψ x δ).trans ?_
  calc
    (1 / (M : ℝ)) * ∑ i : Fin (M - 1),
        ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ *
          ‖fderiv ℝ Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ *
          ‖δ ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩‖
      ≤ (1 / (M : ℝ)) * ∑ i : Fin (M - 1),
          ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ *
            ‖fderiv ℝ Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ * Λ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hδ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
            (by positivity)
    _ = (Λ / (M : ℝ)) * ∑ i : Fin (M - 1),
          ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ *
            ‖fderiv ℝ Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ := by rw [← Finset.sum_mul]; ring

/-- Frobenius norm bound on the linearized cross-covariance perturbation `δA`:
`‖δA‖ ≤ (1 / M) * ∑ i, ‖Ψ (x_i)‖ * ‖fderiv ℝ Ψ (x_{i+1})‖ * ‖δ_{i+1}‖`. -/
theorem frobenius_norm_edmdLinearizedPerturbA_le {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x δ : Fin M → EuclideanSpace ℝ (Fin N)) :
    ‖edmdLinearizedPerturbA Ψ x δ‖ ≤ (1 / (M : ℝ)) * ∑ i : Fin (M - 1),
      ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ *
        ‖fderiv ℝ Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩)‖ *
        ‖δ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩‖ := by
  rw [edmdLinearizedPerturbA_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
    (by positivity)
  rw [frobenius_norm_vecMulVec, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)

/-- Uniform Frobenius norm bound on `δA` when `∀ i, ‖δ i‖ ≤ Λ`. -/
theorem frobenius_norm_edmdLinearizedPerturbA_le_of_bound {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x δ : Fin M → EuclideanSpace ℝ (Fin N)) {Λ : ℝ} (hδ : ∀ i : Fin M, ‖δ i‖ ≤ Λ) :
    ‖edmdLinearizedPerturbA Ψ x δ‖ ≤ (Λ / (M : ℝ)) * ∑ i : Fin (M - 1),
      ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ *
        ‖fderiv ℝ Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩)‖ := by
  refine (frobenius_norm_edmdLinearizedPerturbA_le Ψ x δ).trans ?_
  calc
    (1 / (M : ℝ)) * ∑ i : Fin (M - 1),
        ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ *
          ‖fderiv ℝ Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩)‖ *
          ‖δ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩‖
      ≤ (1 / (M : ℝ)) * ∑ i : Fin (M - 1),
          ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ *
            ‖fderiv ℝ Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩)‖ * Λ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hδ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
            (by positivity)
    _ = (Λ / (M : ℝ)) * ∑ i : Fin (M - 1),
          ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ *
            ‖fderiv ℝ Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩)‖ := by
          rw [← Finset.sum_mul]; ring

/-- The linearized matrix uncertainty set $\mathcal{U} = \mathcal{U}_1 \cup \mathcal{U}_2$
associated with state-perturbation constraint `Δ : Set (EuclideanSpace ℝ (Fin N))`. -/
noncomputable def edmdUncertaintySet {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N))
    (Δ : Set (EuclideanSpace ℝ (Fin N))) : Set (Matrix (Fin K) (Fin K) ℝ) :=
  (edmdLinearizedPerturbG Ψ x '' {δ | ∀ i, δ i ∈ Δ}) ∪
    (edmdLinearizedPerturbA Ψ x '' {δ | ∀ i, δ i ∈ Δ})

theorem edmdUncertaintySet_def {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (Δ : Set (EuclideanSpace ℝ (Fin N))) :
    edmdUncertaintySet Ψ x Δ =
      (edmdLinearizedPerturbG Ψ x '' {δ | ∀ i, δ i ∈ Δ}) ∪
        (edmdLinearizedPerturbA Ψ x '' {δ | ∀ i, δ i ∈ Δ}) := by rfl

@[simp] theorem mem_edmdUncertaintySet_iff {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (Δ : Set (EuclideanSpace ℝ (Fin N)))
    (U : Matrix (Fin K) (Fin K) ℝ) :
    U ∈ edmdUncertaintySet Ψ x Δ ↔
      U ∈ edmdLinearizedPerturbG Ψ x '' {δ | ∀ i, δ i ∈ Δ} ∨
        U ∈ edmdLinearizedPerturbA Ψ x '' {δ | ∀ i, δ i ∈ Δ} := Iff.rfl

/-- Compactness of the product perturbation domain `{δ : Fin M → ℝ^N | ∀ i, δ i ∈ Δ}`. -/
theorem isCompact_pi_edmdDelta {N M : ℕ} {Δ : Set (EuclideanSpace ℝ (Fin N))} (hΔ : IsCompact Δ) :
    IsCompact ({δ : Fin M → EuclideanSpace ℝ (Fin N) | ∀ i, δ i ∈ Δ}) := by
  have hset : ({δ : Fin M → EuclideanSpace ℝ (Fin N) | ∀ i, δ i ∈ Δ}) =
      Set.pi Set.univ (fun _ : Fin M ↦ Δ) := by ext δ; simp
  rw [hset]; exact isCompact_univ_pi fun _ ↦ hΔ

/-- Compactness of the linearized Gram uncertainty image `U₁`. -/
theorem isCompact_edmdLinearizedPerturbG_image {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N))
    {Δ : Set (EuclideanSpace ℝ (Fin N))} (hΔ : IsCompact Δ) :
    IsCompact (edmdLinearizedPerturbG Ψ x '' {δ | ∀ i, δ i ∈ Δ}) :=
  (isCompact_pi_edmdDelta hΔ).image (continuous_edmdLinearizedPerturbG Ψ x)

/-- Compactness of the linearized cross-covariance uncertainty image `U₂`. -/
theorem isCompact_edmdLinearizedPerturbA_image {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N))
    {Δ : Set (EuclideanSpace ℝ (Fin N))} (hΔ : IsCompact Δ) :
    IsCompact (edmdLinearizedPerturbA Ψ x '' {δ | ∀ i, δ i ∈ Δ}) :=
  (isCompact_pi_edmdDelta hΔ).image (continuous_edmdLinearizedPerturbA Ψ x)

/-- Compactness of the combined matrix uncertainty set
$\mathcal{U} = \mathcal{U}_1 \cup \mathcal{U}_2 \subseteq \mathbb{R}^{K \times K}$. -/
theorem isCompact_edmdUncertaintySet {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N))
    {Δ : Set (EuclideanSpace ℝ (Fin N))} (hΔ : IsCompact Δ) :
    IsCompact (edmdUncertaintySet Ψ x Δ) :=
  (isCompact_edmdLinearizedPerturbG_image Ψ x hΔ).union
    (isCompact_edmdLinearizedPerturbA_image Ψ x hΔ)

end PerturbedEDMD

/-! ### 3. First-Order Taylor Error and Minimax Approximation -/

section TaylorApproximation

/-- Pointwise first-order Taylor remainder bound under a local `L`-Lipschitz Fréchet derivative on
a closed ball around `z`. -/
theorem norm_sub_sub_fderiv_le_of_lipschitz {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ψ : E → F} {z h : E} {Λ L : ℝ} (hL : 0 ≤ L) (hh : ‖h‖ ≤ Λ)
    (hdiff : ∀ w ∈ Metric.closedBall z Λ, DifferentiableAt ℝ Ψ w)
    (hlip : ∀ w ∈ Metric.closedBall z Λ, ‖fderiv ℝ Ψ w - fderiv ℝ Ψ z‖ ≤ L * ‖w - z‖) :
    ‖Ψ (z + h) - Ψ z - fderiv ℝ Ψ z h‖ ≤ L * ‖h‖ ^ 2 := by
  have hsub : Metric.closedBall z ‖h‖ ⊆ Metric.closedBall z Λ :=
    Metric.closedBall_subset_closedBall hh
  have hbound : ∀ w ∈ Metric.closedBall z ‖h‖, ‖fderiv ℝ Ψ w - fderiv ℝ Ψ z‖ ≤ L * ‖h‖ :=
    fun w hw ↦ by
      have hw_dist : ‖w - z‖ ≤ ‖h‖ := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
      exact (hlip w (hsub hw)).trans (mul_le_mul_of_nonneg_left hw_dist hL)
  have hzh_mem : z + h ∈ Metric.closedBall z ‖h‖ := by simp [Metric.mem_closedBall, dist_eq_norm]
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le' (fun w hw ↦ hdiff w (hsub hw)) hbound
    (convex_closedBall z ‖h‖) (Metric.mem_closedBall_self (norm_nonneg h)) hzh_mem
  simpa only [add_sub_cancel_left, sq, mul_assoc] using hmv

/-- Exact remainder decomposition of `edmdPerturbedGram Ψ x δ - (edmdGram Ψ x + dG)`. -/
theorem edmdPerturbedGram_sub_linearized_eq {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x δ : Fin M → EuclideanSpace ℝ (Fin N)) :
    edmdPerturbedGram Ψ x δ - (edmdGram Ψ x + edmdLinearizedPerturbG Ψ x δ) =
      (1 / (M : ℝ)) • ∑ i : Fin (M - 1),
        Matrix.vecMulVec (Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩))
          (Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩ + δ ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩) -
            Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩) -
            fderiv ℝ Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)
              (δ ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)) := by
  ext j k
  simp only [Matrix.sub_apply, Matrix.add_apply, edmdPerturbedGram_apply, edmdGram_apply,
    edmdLinearizedPerturbG_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, PiLp.sub_apply]
  rw [← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Exact remainder decomposition of `edmdPerturbedCross Ψ x δ - (edmdCross Ψ x + dA)`. -/
theorem edmdPerturbedCross_sub_linearized_eq {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x δ : Fin M → EuclideanSpace ℝ (Fin N)) :
    edmdPerturbedCross Ψ x δ - (edmdCross Ψ x + edmdLinearizedPerturbA Ψ x δ) =
      (1 / (M : ℝ)) • ∑ i : Fin (M - 1),
        Matrix.vecMulVec (Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩))
          (Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩ +
              δ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩) -
            Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩) -
            fderiv ℝ Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩)
              (δ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩)) := by
  ext j k
  simp only [Matrix.sub_apply, Matrix.add_apply, edmdPerturbedCross_apply, edmdCross_apply,
    edmdLinearizedPerturbA_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, PiLp.sub_apply]
  rw [← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Quadratic pointwise Frobenius remainder bound on `G_δ - (G + δG)` under a local
`L`-Lipschitz Fréchet derivative on `Metric.closedBall (x i) Λ`. -/
theorem frobenius_norm_edmdPerturbedGram_sub_linearized_le {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x δ : Fin M → EuclideanSpace ℝ (Fin N)) {Λ L : ℝ} (hL : 0 ≤ L)
    (hdiff : ∀ i : Fin M, ∀ w ∈ Metric.closedBall (x i) Λ, DifferentiableAt ℝ Ψ w)
    (hlip : ∀ i : Fin M, ∀ w ∈ Metric.closedBall (x i) Λ,
      ‖fderiv ℝ Ψ w - fderiv ℝ Ψ (x i)‖ ≤ L * ‖w - x i‖)
    (hδ : ∀ i : Fin M, ‖δ i‖ ≤ Λ) :
    ‖edmdPerturbedGram Ψ x δ - (edmdGram Ψ x + edmdLinearizedPerturbG Ψ x δ)‖ ≤
      (L / (M : ℝ)) * ∑ i : Fin (M - 1),
        ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ *
          ‖δ ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩‖ ^ 2 := by
  rw [edmdPerturbedGram_sub_linearized_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    (1 / (M : ℝ)) * ‖∑ i : Fin (M - 1),
        Matrix.vecMulVec (Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩))
          (Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩ + δ ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩) -
            Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩) -
            fderiv ℝ Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)
              (δ ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩))‖
      ≤ (1 / (M : ℝ)) * ∑ i : Fin (M - 1),
          ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ *
            (L * ‖δ ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)) (by positivity)
          rw [frobenius_norm_vecMulVec]
          exact mul_le_mul_of_nonneg_left
            (norm_sub_sub_fderiv_le_of_lipschitz hL (hδ _) (hdiff _) (hlip _)) (norm_nonneg _)
    _ = (L / (M : ℝ)) * ∑ i : Fin (M - 1),
          ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ *
            ‖δ ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩‖ ^ 2 := by
          have hpull : ∀ i : Fin (M - 1),
              ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ *
                  (L * ‖δ ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩‖ ^ 2) =
                L * (‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ *
                  ‖δ ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩‖ ^ 2) := fun _ ↦ by ring
          simp_rw [hpull, ← Finset.mul_sum]; ring

/-- Uniform `O(Λ^2)` Frobenius remainder bound on `G_δ - (G + δG)`. -/
theorem frobenius_norm_edmdPerturbedGram_sub_linearized_le_of_bound {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x δ : Fin M → EuclideanSpace ℝ (Fin N)) {Λ L : ℝ} (hL : 0 ≤ L)
    (hdiff : ∀ i : Fin M, ∀ w ∈ Metric.closedBall (x i) Λ, DifferentiableAt ℝ Ψ w)
    (hlip : ∀ i : Fin M, ∀ w ∈ Metric.closedBall (x i) Λ,
      ‖fderiv ℝ Ψ w - fderiv ℝ Ψ (x i)‖ ≤ L * ‖w - x i‖)
    (hδ : ∀ i : Fin M, ‖δ i‖ ≤ Λ) :
    ‖edmdPerturbedGram Ψ x δ - (edmdGram Ψ x + edmdLinearizedPerturbG Ψ x δ)‖ ≤
      (L * Λ ^ 2 / (M : ℝ)) * ∑ i : Fin (M - 1),
        ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ := by
  refine (frobenius_norm_edmdPerturbedGram_sub_linearized_le Ψ x δ hL hdiff hlip hδ).trans ?_
  calc
    (L / (M : ℝ)) * ∑ i : Fin (M - 1),
        ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ * ‖δ ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩‖ ^ 2
      ≤ (L / (M : ℝ)) * ∑ i : Fin (M - 1),
          ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ * Λ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hδ _) 2) (norm_nonneg _))
            (by positivity)
    _ = (L * Λ ^ 2 / (M : ℝ)) * ∑ i : Fin (M - 1),
          ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ := by rw [← Finset.sum_mul]; ring

/-- Quadratic pointwise Frobenius remainder bound on `A_δ - (A + δA)` under a local
`L`-Lipschitz Fréchet derivative on `Metric.closedBall (x i) Λ`. -/
theorem frobenius_norm_edmdPerturbedCross_sub_linearized_le {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x δ : Fin M → EuclideanSpace ℝ (Fin N)) {Λ L : ℝ} (hL : 0 ≤ L)
    (hdiff : ∀ i : Fin M, ∀ w ∈ Metric.closedBall (x i) Λ, DifferentiableAt ℝ Ψ w)
    (hlip : ∀ i : Fin M, ∀ w ∈ Metric.closedBall (x i) Λ,
      ‖fderiv ℝ Ψ w - fderiv ℝ Ψ (x i)‖ ≤ L * ‖w - x i‖)
    (hδ : ∀ i : Fin M, ‖δ i‖ ≤ Λ) :
    ‖edmdPerturbedCross Ψ x δ - (edmdCross Ψ x + edmdLinearizedPerturbA Ψ x δ)‖ ≤
      (L / (M : ℝ)) * ∑ i : Fin (M - 1),
        ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ *
          ‖δ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩‖ ^ 2 := by
  rw [edmdPerturbedCross_sub_linearized_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    (1 / (M : ℝ)) * ‖∑ i : Fin (M - 1),
        Matrix.vecMulVec (Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩))
          (Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩ +
              δ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩) -
            Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩) -
            fderiv ℝ Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩)
              (δ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩))‖
      ≤ (1 / (M : ℝ)) * ∑ i : Fin (M - 1),
          ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ *
            (L * ‖δ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)) (by positivity)
          rw [frobenius_norm_vecMulVec]
          exact mul_le_mul_of_nonneg_left
            (norm_sub_sub_fderiv_le_of_lipschitz hL (hδ _) (hdiff _) (hlip _)) (norm_nonneg _)
    _ = (L / (M : ℝ)) * ∑ i : Fin (M - 1),
          ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ *
            ‖δ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩‖ ^ 2 := by
          have hpull : ∀ i : Fin (M - 1),
              ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ *
                  (L * ‖δ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩‖ ^ 2) =
                L * (‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ *
                  ‖δ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩‖ ^ 2) := fun _ ↦ by ring
          simp_rw [hpull, ← Finset.mul_sum]; ring

/-- Uniform `O(Λ^2)` Frobenius remainder bound on `A_δ - (A + δA)`. -/
theorem frobenius_norm_edmdPerturbedCross_sub_linearized_le_of_bound {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x δ : Fin M → EuclideanSpace ℝ (Fin N)) {Λ L : ℝ} (hL : 0 ≤ L)
    (hdiff : ∀ i : Fin M, ∀ w ∈ Metric.closedBall (x i) Λ, DifferentiableAt ℝ Ψ w)
    (hlip : ∀ i : Fin M, ∀ w ∈ Metric.closedBall (x i) Λ,
      ‖fderiv ℝ Ψ w - fderiv ℝ Ψ (x i)‖ ≤ L * ‖w - x i‖)
    (hδ : ∀ i : Fin M, ‖δ i‖ ≤ Λ) :
    ‖edmdPerturbedCross Ψ x δ - (edmdCross Ψ x + edmdLinearizedPerturbA Ψ x δ)‖ ≤
      (L * Λ ^ 2 / (M : ℝ)) * ∑ i : Fin (M - 1),
        ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ := by
  refine (frobenius_norm_edmdPerturbedCross_sub_linearized_le Ψ x δ hL hdiff hlip hδ).trans ?_
  calc
    (L / (M : ℝ)) * ∑ i : Fin (M - 1),
        ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ *
          ‖δ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩‖ ^ 2
      ≤ (L / (M : ℝ)) * ∑ i : Fin (M - 1),
          ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ * Λ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hδ _) 2) (norm_nonneg _))
            (by positivity)
    _ = (L * Λ ^ 2 / (M : ℝ)) * ∑ i : Fin (M - 1),
          ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ := by rw [← Finset.sum_mul]; ring

private lemma isLittleO_term_vecMulVec {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N))
    (hdiff : ∀ i : Fin M, DifferentiableAt ℝ Ψ (x i)) (i₀ j₀ : Fin M) :
    (fun δ : Fin M → EuclideanSpace ℝ (Fin N) ↦
      Matrix.vecMulVec (Ψ (x i₀)) (Ψ (x j₀ + δ j₀) - Ψ (x j₀) - fderiv ℝ Ψ (x j₀) (δ j₀)))
      =o[nhds (0 : Fin M → EuclideanSpace ℝ (Fin N))] (fun δ ↦ δ) := by
  have hcomp : (fun δ : Fin M → EuclideanSpace ℝ (Fin N) ↦
        Ψ (x j₀ + δ j₀) - Ψ (x j₀) - fderiv ℝ Ψ (x j₀) (δ j₀))
        =o[nhds (0 : Fin M → EuclideanSpace ℝ (Fin N))] (fun δ ↦ δ j₀) :=
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp (hdiff j₀).hasFDerivAt).comp_tendsto
      ((continuous_apply j₀).tendsto 0)
  have hrem := hcomp.trans_isBigO (Asymptotics.IsBigO.of_bound 1
    (Filter.Eventually.of_forall fun δ ↦ by simpa only [one_mul] using norm_le_pi_norm δ j₀))
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  by_cases hzero : ‖Ψ (x i₀)‖ = 0
  · refine Filter.Eventually.of_forall fun δ ↦ ?_
    rw [frobenius_norm_vecMulVec, hzero, zero_mul]
    exact mul_nonneg hε.le (norm_nonneg δ)
  · have hpos : 0 < ‖Ψ (x i₀)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    filter_upwards [Asymptotics.isLittleO_iff.mp hrem (div_pos hε hpos)] with δ hδ
    rw [frobenius_norm_vecMulVec]
    exact (mul_le_mul_of_nonneg_left hδ hpos.le).trans_eq (by field_simp [hzero])

/-- Asymptotic `o(‖δ‖)` Taylor approximation of `edmdPerturbedGram` by
`edmdGram + edmdLinearizedPerturbG` for observables differentiable at the trajectory states. -/
theorem isLittleO_edmdPerturbedGram_sub_linearized {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (hdiff : ∀ i : Fin M, DifferentiableAt ℝ Ψ (x i)) :
    (fun δ : Fin M → EuclideanSpace ℝ (Fin N) ↦
      edmdPerturbedGram Ψ x δ - (edmdGram Ψ x + edmdLinearizedPerturbG Ψ x δ))
      =o[nhds (0 : Fin M → EuclideanSpace ℝ (Fin N))] (fun δ ↦ δ) := by
  have heq : (fun δ : Fin M → EuclideanSpace ℝ (Fin N) ↦
        edmdPerturbedGram Ψ x δ - (edmdGram Ψ x + edmdLinearizedPerturbG Ψ x δ)) =
      (1 / (M : ℝ)) • ∑ i : Fin (M - 1), fun δ ↦
        Matrix.vecMulVec (Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩))
          (Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩ + δ ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩) -
            Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩) -
            fderiv ℝ Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)
              (δ ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)) := by
    ext δ j k
    simpa only [Pi.smul_apply, Finset.sum_apply, Matrix.smul_apply, Matrix.sum_apply] using
      congrArg (fun M' : Matrix (Fin K) (Fin K) ℝ ↦ M' j k)
        (edmdPerturbedGram_sub_linearized_eq Ψ x δ)
  rw [heq]
  exact (Asymptotics.IsLittleO.sum fun i _ ↦
    isLittleO_term_vecMulVec Ψ x hdiff _ _).const_smul_left (1 / (M : ℝ))

/-- Asymptotic `o(‖δ‖)` Taylor approximation of `edmdPerturbedCross` by
`edmdCross + edmdLinearizedPerturbA` for observables differentiable at the trajectory states. -/
theorem isLittleO_edmdPerturbedCross_sub_linearized {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (hdiff : ∀ i : Fin M, DifferentiableAt ℝ Ψ (x i)) :
    (fun δ : Fin M → EuclideanSpace ℝ (Fin N) ↦
      edmdPerturbedCross Ψ x δ - (edmdCross Ψ x + edmdLinearizedPerturbA Ψ x δ))
      =o[nhds (0 : Fin M → EuclideanSpace ℝ (Fin N))] (fun δ ↦ δ) := by
  have heq : (fun δ : Fin M → EuclideanSpace ℝ (Fin N) ↦
        edmdPerturbedCross Ψ x δ - (edmdCross Ψ x + edmdLinearizedPerturbA Ψ x δ)) =
      (1 / (M : ℝ)) • ∑ i : Fin (M - 1), fun δ ↦
        Matrix.vecMulVec (Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩))
          (Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩ +
              δ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩) -
            Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩) -
            fderiv ℝ Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩)
              (δ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩)) := by
    ext δ j k
    simpa only [Pi.smul_apply, Finset.sum_apply, Matrix.smul_apply, Matrix.sum_apply] using
      congrArg (fun M' : Matrix (Fin K) (Fin K) ℝ ↦ M' j k)
        (edmdPerturbedCross_sub_linearized_eq Ψ x δ)
  rw [heq]
  exact (Asymptotics.IsLittleO.sum fun i _ ↦
    isLittleO_term_vecMulVec Ψ x hdiff _ _).const_smul_left (1 / (M : ℝ))

/-- Quantitative `ε`–`δ` first-order Taylor approximation of `edmdPerturbedGram` and
`edmdPerturbedCross` for any `C¹` observable dictionary (`ContDiff ℝ 1 Ψ`). -/
theorem exists_bound_edmdPerturbed_sub_linearized_of_contDiff {N K M : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K)}
    (hΨ : ContDiff ℝ 1 Ψ) (x : Fin M → EuclideanSpace ℝ (Fin N)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ δ : Fin M → EuclideanSpace ℝ (Fin N), (∀ i : Fin M, ‖δ i‖ ≤ ρ) →
      ‖edmdPerturbedGram Ψ x δ - (edmdGram Ψ x + edmdLinearizedPerturbG Ψ x δ)‖ ≤ ε * ‖δ‖ ∧
      ‖edmdPerturbedCross Ψ x δ - (edmdCross Ψ x + edmdLinearizedPerturbA Ψ x δ)‖ ≤ ε * ‖δ‖ := by
  have hdiff : ∀ i : Fin M, DifferentiableAt ℝ Ψ (x i) :=
    fun i ↦ (hΨ.differentiable one_ne_zero) (x i)
  have hG :=
    Asymptotics.isLittleO_iff.mp (isLittleO_edmdPerturbedGram_sub_linearized Ψ x hdiff) hε
  have hA :=
    Asymptotics.isLittleO_iff.mp (isLittleO_edmdPerturbedCross_sub_linearized Ψ x hdiff) hε
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (hG.and hA)
  refine ⟨r / 2, half_pos hr_pos, fun δ hδ ↦ hr ?_⟩
  rw [dist_zero_right]
  have hpi : ‖δ‖ ≤ r / 2 := (pi_norm_le_iff_of_nonneg (half_pos hr_pos).le).mpr hδ
  linarith

/-- Linearized residual comparison bound: the difference between the true perturbed EDMD residual
`edmdPerturbedResidual Ψ x Kmat δ` and the linearized residual `‖(G + dG) * Kmat - (A + dA)‖`
is bounded by `‖G_δ - (G + dG)‖ * ‖Kmat‖ + ‖A_δ - (A + dA)‖`. -/
theorem abs_edmdPerturbedResidual_sub_linearized_le {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x δ : Fin M → EuclideanSpace ℝ (Fin N)) (Kmat : Matrix (Fin K) (Fin K) ℝ) :
    |edmdPerturbedResidual Ψ x Kmat δ -
        ‖(edmdGram Ψ x + edmdLinearizedPerturbG Ψ x δ) * Kmat -
          (edmdCross Ψ x + edmdLinearizedPerturbA Ψ x δ)‖| ≤
      ‖edmdPerturbedGram Ψ x δ - (edmdGram Ψ x + edmdLinearizedPerturbG Ψ x δ)‖ * ‖Kmat‖ +
        ‖edmdPerturbedCross Ψ x δ - (edmdCross Ψ x + edmdLinearizedPerturbA Ψ x δ)‖ := by
  rw [edmdPerturbedResidual_def]
  have hrev := abs_norm_sub_norm_le (edmdPerturbedGram Ψ x δ * Kmat - edmdPerturbedCross Ψ x δ)
    ((edmdGram Ψ x + edmdLinearizedPerturbG Ψ x δ) * Kmat -
      (edmdCross Ψ x + edmdLinearizedPerturbA Ψ x δ))
  have hsplit : (edmdPerturbedGram Ψ x δ * Kmat - edmdPerturbedCross Ψ x δ) -
        ((edmdGram Ψ x + edmdLinearizedPerturbG Ψ x δ) * Kmat -
          (edmdCross Ψ x + edmdLinearizedPerturbA Ψ x δ)) =
      (edmdPerturbedGram Ψ x δ - (edmdGram Ψ x + edmdLinearizedPerturbG Ψ x δ)) * Kmat -
        (edmdPerturbedCross Ψ x δ - (edmdCross Ψ x + edmdLinearizedPerturbA Ψ x δ)) := by
    rw [sub_sub_sub_comm, Matrix.sub_mul]
  refine hrev.trans ?_
  rw [hsplit]
  exact (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)

/-- Explicit `O(Λ^2)` linearized residual comparison bound under local `L`-Lipschitz Fréchet
derivatives. -/
theorem abs_edmdPerturbedResidual_sub_linearized_le_of_lipschitz {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x δ : Fin M → EuclideanSpace ℝ (Fin N)) (Kmat : Matrix (Fin K) (Fin K) ℝ)
    {Λ L : ℝ} (hL : 0 ≤ L)
    (hdiff : ∀ i : Fin M, ∀ w ∈ Metric.closedBall (x i) Λ, DifferentiableAt ℝ Ψ w)
    (hlip : ∀ i : Fin M, ∀ w ∈ Metric.closedBall (x i) Λ,
      ‖fderiv ℝ Ψ w - fderiv ℝ Ψ (x i)‖ ≤ L * ‖w - x i‖)
    (hδ : ∀ i : Fin M, ‖δ i‖ ≤ Λ) :
    |edmdPerturbedResidual Ψ x Kmat δ -
        ‖(edmdGram Ψ x + edmdLinearizedPerturbG Ψ x δ) * Kmat -
          (edmdCross Ψ x + edmdLinearizedPerturbA Ψ x δ)‖| ≤
      ((L * Λ ^ 2 / (M : ℝ)) * ∑ i : Fin (M - 1),
        ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖) * (‖Kmat‖ + 1) := by
  have hG := frobenius_norm_edmdPerturbedGram_sub_linearized_le_of_bound Ψ x δ hL hdiff hlip hδ
  have hA := frobenius_norm_edmdPerturbedCross_sub_linearized_le_of_bound Ψ x δ hL hdiff hlip hδ
  exact ((abs_edmdPerturbedResidual_sub_linearized_le Ψ x δ Kmat).trans
    (add_le_add (mul_le_mul_of_nonneg_right hG (norm_nonneg _)) hA)).trans_eq (by ring)

private lemma continuous_edmdLinearizedResidual {K : ℕ} (G A Kmat : Matrix (Fin K) (Fin K) ℝ) :
    Continuous fun p : Matrix (Fin K) (Fin K) ℝ × Matrix (Fin K) (Fin K) ℝ ↦
      ‖(G + p.1) * Kmat - (A + p.2)‖ := by
  refine continuous_iff_continuousAt.mpr fun p ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / (‖Kmat‖ + 1), div_pos hε (by positivity), fun {q} hq ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 := abs_norm_sub_norm_le ((G + q.1) * Kmat - (A + q.2)) ((G + p.1) * Kmat - (A + p.2))
  have h2 : ((G + q.1) * Kmat - (A + q.2)) - ((G + p.1) * Kmat - (A + p.2)) =
      (q.1 - p.1) * Kmat - (q.2 - p.2) := by
    rw [sub_sub_sub_comm, ← Matrix.sub_mul, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
  have hq1 : ‖q.1 - p.1‖ ≤ dist q p := by
    rw [dist_eq_norm, Prod.norm_def, Prod.fst_sub]; exact le_max_left _ _
  have hq2 : ‖q.2 - p.2‖ ≤ dist q p := by
    rw [dist_eq_norm, Prod.norm_def, Prod.snd_sub]; exact le_max_right _ _
  have h3 : ‖(q.1 - p.1) * Kmat - (q.2 - p.2)‖ ≤ (‖Kmat‖ + 1) * dist q p :=
    ((norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) le_rfl).trans
      (add_le_add (mul_le_mul_of_nonneg_right hq1 (norm_nonneg _)) hq2))).trans_eq (by ring)
  exact ((h1.trans (by rw [h2]; exact h3)).trans_lt
    (mul_lt_mul_of_pos_left hq (by positivity))).trans_eq (mul_div_cancel₀ _ (by positivity))

private lemma exists_max_linearizedResidual {K : ℕ} (G A Kmat : Matrix (Fin K) (Fin K) ℝ)
    {U : Set (Matrix (Fin K) (Fin K) ℝ)} (hU_comp : IsCompact U) (hU_ne : U.Nonempty) :
    ∃ dG_max ∈ U, ∃ dA_max ∈ U, ∀ dG ∈ U, ∀ dA ∈ U,
      ‖(G + dG) * Kmat - (A + dA)‖ ≤ ‖(G + dG_max) * Kmat - (A + dA_max)‖ := by
  have hcont := continuous_edmdLinearizedResidual G A Kmat
  obtain ⟨⟨dG_max, dA_max⟩, hmem, hmax⟩ :=
    (hU_comp.prod hU_comp).exists_isMaxOn (hU_ne.prod hU_ne) hcont.continuousOn
  have hmax' := isMaxOn_iff.mp hmax
  exact ⟨dG_max, hmem.1, dA_max, hmem.2, fun dG hdG dA hdA ↦ hmax' (dG, dA) ⟨hdG, hdA⟩⟩

/-- For any nonempty compact state-perturbation set `Δ`, the inner maximization of the linearized
robust residual over `(dG, dA) ∈ U × U` is attained and provides an outer upper bound on
`edmdPerturbedResidual Ψ x Kmat δ` up to the `O(Λ^2)` Taylor error. -/
theorem exists_isMaxOn_edmdLinearizedResidual {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (Kmat : Matrix (Fin K) (Fin K) ℝ)
    {Δ : Set (EuclideanSpace ℝ (Fin N))} (hΔ : IsCompact Δ) (hΔ_ne : Δ.Nonempty) :
    ∃ dG_max ∈ edmdUncertaintySet Ψ x Δ, ∃ dA_max ∈ edmdUncertaintySet Ψ x Δ,
      (∀ dG ∈ edmdUncertaintySet Ψ x Δ, ∀ dA ∈ edmdUncertaintySet Ψ x Δ,
        ‖(edmdGram Ψ x + dG) * Kmat - (edmdCross Ψ x + dA)‖ ≤
          ‖(edmdGram Ψ x + dG_max) * Kmat - (edmdCross Ψ x + dA_max)‖) ∧
      (∀ {Λ L : ℝ} {δ : Fin M → EuclideanSpace ℝ (Fin N)}, 0 ≤ L →
        (∀ i : Fin M, ∀ w ∈ Metric.closedBall (x i) Λ, DifferentiableAt ℝ Ψ w) →
        (∀ i : Fin M, ∀ w ∈ Metric.closedBall (x i) Λ,
          ‖fderiv ℝ Ψ w - fderiv ℝ Ψ (x i)‖ ≤ L * ‖w - x i‖) →
        (∀ i : Fin M, δ i ∈ Δ) → (∀ i : Fin M, ‖δ i‖ ≤ Λ) →
        edmdPerturbedResidual Ψ x Kmat δ ≤
          ‖(edmdGram Ψ x + dG_max) * Kmat - (edmdCross Ψ x + dA_max)‖ +
            ((L * Λ ^ 2 / (M : ℝ)) * ∑ i : Fin (M - 1),
              ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖) * (‖Kmat‖ + 1)) := by
  obtain ⟨z₀, hz₀⟩ := hΔ_ne
  let δ₀ : Fin M → EuclideanSpace ℝ (Fin N) := fun _ ↦ z₀
  have hU_ne : (edmdUncertaintySet Ψ x Δ).Nonempty :=
    ⟨edmdLinearizedPerturbG Ψ x δ₀, Or.inl ⟨δ₀, fun _ ↦ hz₀, rfl⟩⟩
  obtain ⟨dG_max, hdG_max, dA_max, hdA_max, hmax⟩ := exists_max_linearizedResidual
    (edmdGram Ψ x) (edmdCross Ψ x) Kmat (isCompact_edmdUncertaintySet Ψ x hΔ) hU_ne
  refine ⟨dG_max, hdG_max, dA_max, hdA_max, hmax, fun hL hdiff hlip hδΔ hδΛ ↦ ?_⟩
  have hlin_le := hmax _ (Or.inl ⟨_, hδΔ, rfl⟩) _ (Or.inr ⟨_, hδΔ, rfl⟩)
  have herr' := (abs_le.mp (abs_edmdPerturbedResidual_sub_linearized_le_of_lipschitz
    Ψ x _ Kmat hL hdiff hlip hδΛ)).2
  linarith

end TaylorApproximation

/-! ### 4. Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityWitness

open scoped InnerProductSpace

/-- Concrete quadratic EDMD observable dictionary `Ψ(x) = (x₀, x₁, ‖x‖²)` mapping
`EuclideanSpace ℝ (Fin 2)` into `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def quadDictionary (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0, x 1, ‖x‖ ^ 2]

theorem quadDictionary_def (x : EuclideanSpace ℝ (Fin 2)) :
    quadDictionary x = WithLp.toLp 2 ![x 0, x 1, ‖x‖ ^ 2] := by rfl

@[simp] theorem quadDictionary_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    quadDictionary x 0 = x 0 := by rfl

@[simp] theorem quadDictionary_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    quadDictionary x 1 = x 1 := by rfl

@[simp] theorem quadDictionary_apply_two (x : EuclideanSpace ℝ (Fin 2)) :
    quadDictionary x 2 = ‖x‖ ^ 2 := by rfl

/-- `quadDictionary` is smooth (`ContDiff ℝ n`) for every order `n : WithTop ℕ∞`. -/
theorem contDiff_quadDictionary {n : WithTop ℕ∞} : ContDiff ℝ n quadDictionary := by
  rw [contDiff_euclidean]; intro j; fin_cases j
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  · exact contDiff_norm_sq ℝ

private noncomputable def quadFDerivCLM (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2), 2 • innerSL ℝ x])

private lemma hasStrictFDerivAt_quadDictionary (x : EuclideanSpace ℝ (Fin 2)) :
    HasStrictFDerivAt quadDictionary (quadFDerivCLM x) x := by
  rw [hasStrictFDerivAt_euclidean]; intro j; fin_cases j
  · have hcomp : PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0 ∘L quadFDerivCLM x =
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by ext h; simp [quadFDerivCLM]
    change HasStrictFDerivAt (fun y ↦ y 0)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0 ∘L quadFDerivCLM x) x
    rw [hcomp]; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasStrictFDerivAt
  · have hcomp : PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1 ∘L quadFDerivCLM x =
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by ext h; simp [quadFDerivCLM]
    change HasStrictFDerivAt (fun y ↦ y 1)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1 ∘L quadFDerivCLM x) x
    rw [hcomp]; exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasStrictFDerivAt
  · have hcomp : PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2 ∘L quadFDerivCLM x =
        2 • innerSL ℝ x := by ext h; simp [quadFDerivCLM]
    change HasStrictFDerivAt (fun y ↦ ‖y‖ ^ 2)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2 ∘L quadFDerivCLM x) x
    rw [hcomp]; exact hasStrictFDerivAt_norm_sq x

/-- `quadDictionary` is differentiable everywhere on `EuclideanSpace ℝ (Fin 2)`. -/
theorem differentiableAt_quadDictionary (x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ quadDictionary x :=
  (hasStrictFDerivAt_quadDictionary x).hasFDerivAt.differentiableAt

/-- Coordinatewise Fréchet derivative of `quadDictionary` at `x`:
`D quadDictionary(x)(h) = (h₀, h₁, 2 ⟪x, h⟫)`. -/
theorem fderiv_quadDictionary_apply (x h : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ quadDictionary x h = WithLp.toLp 2 ![h 0, h 1, 2 * ⟪x, h⟫_ℝ] := by
  rw [(hasStrictFDerivAt_quadDictionary x).hasFDerivAt.fderiv]
  ext j; fin_cases j <;> simp [quadFDerivCLM]

/-- Global `2`-Lipschitz bound on the Fréchet derivative of `quadDictionary`. -/
theorem norm_fderiv_quadDictionary_sub_le (w z : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ quadDictionary w - fderiv ℝ quadDictionary z‖ ≤ 2 * ‖w - z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [FunLike.coe_sub, Pi.sub_apply, fderiv_quadDictionary_apply,
    fderiv_quadDictionary_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
  have hinner : 2 * ⟪w, h⟫_ℝ - 2 * ⟪z, h⟫_ℝ = 2 * ⟪w - z, h⟫_ℝ := by rw [inner_sub_left]; ring
  rw [hinner, Real.norm_eq_abs, sq_abs]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (w - z) h) 2
  nlinarith [sq_abs ⟪w - z, h⟫_ℝ]

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` using `quadDictionary` along a
two-point trajectory of `cubicRadialContraction`, demonstrating nonzero Gram/cross matrices,
unique minimum-norm pseudoinverse solution, nontrivial compact uncertainty sets, and explicit
`O(Λ^2)` Taylor approximation. -/
theorem quadDictionary_edmd_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ discreteTrajectory cubicRadialContraction e₀ i.1
    let δ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ (1 / 4 : ℝ) • e₀
    let Δ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (1 / 4)
    let G := edmdGram quadDictionary x
    let A := edmdCross quadDictionary x
    let dG := edmdLinearizedPerturbG quadDictionary x δ
    let dA := edmdLinearizedPerturbA quadDictionary x δ
    G ≠ 0 ∧ G.IsSymm ∧ G.PosSemidef ∧ A ≠ 0 ∧ dG ≠ 0 ∧ dA ≠ 0 ∧
      IsCompact (edmdUncertaintySet quadDictionary x Δ) ∧
      (edmdUncertaintySet quadDictionary x Δ).Nonempty ∧
      (∀ L : Matrix (Fin 3) (Fin 3) ℝ, edmdResidual G A (G.pinv * A) ≤ edmdResidual G A L) ∧
      ‖edmdPerturbedGram quadDictionary x δ - (G + dG)‖ ≤
        (2 * (1 / 4 : ℝ) ^ 2 / 2) * ‖quadDictionary e₀‖ ∧
      ‖edmdPerturbedCross quadDictionary x δ - (A + dA)‖ ≤
        (2 * (1 / 4 : ℝ) ^ 2 / 2) * ‖quadDictionary e₀‖ := by
  intro e₀ x δ Δ G A dG dA
  have hx0 : x 0 = e₀ := by simp [x]
  have hx1 : x 1 = (1 / 2 : ℝ) • e₀ := by simp [x, cubicRadialContraction_def, e₀]
  have hG00 : G 0 0 = 1 / 2 := by simp [G, edmdGram_apply, hx0, e₀]
  have hA00 : A 0 0 = 1 / 4 := by simp [A, edmdCross_apply, hx0, hx1, e₀]; norm_num
  have hdG00 : dG 0 0 = 1 / 8 := by
    simp [dG, edmdLinearizedPerturbG_apply, fderiv_quadDictionary_apply, hx0, δ, e₀]; norm_num
  have hdA00 : dA 0 0 = 1 / 8 := by
    simp [dA, edmdLinearizedPerturbA_apply, fderiv_quadDictionary_apply, hx0, hx1, δ, e₀]
    norm_num
  have hG_ne : G ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h; simp [hG00] at h0
  have hA_ne : A ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h; simp [hA00] at h0
  have hdG_ne : dG ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h; simp [hdG00] at h0
  have hdA_ne : dA ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h; simp [hdA00] at h0
  have hδ_mem : ∀ i : Fin 2, δ i ∈ Δ := fun _ ↦ by
    simp [Δ, Metric.mem_closedBall, dist_zero_right, δ, norm_smul, e₀]
  have hδ_norm : ∀ i : Fin 2, ‖δ i‖ ≤ (1 / 4 : ℝ) := fun i ↦ by
    simpa [Δ, Metric.mem_closedBall, dist_zero_right] using hδ_mem i
  have hdiff : ∀ i : Fin 2, ∀ w ∈ Metric.closedBall (x i) (1 / 4),
      DifferentiableAt ℝ quadDictionary w := fun _ w _ ↦ differentiableAt_quadDictionary w
  have hlip : ∀ i : Fin 2, ∀ w ∈ Metric.closedBall (x i) (1 / 4),
      ‖fderiv ℝ quadDictionary w - fderiv ℝ quadDictionary (x i)‖ ≤ 2 * ‖w - x i‖ :=
    fun i w _ ↦ norm_fderiv_quadDictionary_sub_le w (x i)
  have hG_err := frobenius_norm_edmdPerturbedGram_sub_linearized_le_of_bound
    quadDictionary x δ (by norm_num : (0 : ℝ) ≤ 2) hdiff hlip hδ_norm
  have hA_err := frobenius_norm_edmdPerturbedCross_sub_linearized_le_of_bound
    quadDictionary x δ (by norm_num : (0 : ℝ) ≤ 2) hdiff hlip hδ_norm
  have hsum_eq : (∑ i : Fin (2 - 1), ‖quadDictionary (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖) =
      ‖quadDictionary e₀‖ := by simp [hx0]
  rw [hsum_eq] at hG_err hA_err
  refine ⟨hG_ne, edmdGram_isSymm quadDictionary x, edmdGram_posSemidef quadDictionary x,
    hA_ne, hdG_ne, hdA_ne,
    isCompact_edmdUncertaintySet quadDictionary x (isCompact_closedBall 0 _),
    ⟨dG, Or.inl ⟨δ, hδ_mem, rfl⟩⟩, edmdResidual_pinv_le G A, ?_, ?_⟩
  · simpa using hG_err
  · simpa using hA_err

end NonVacuityWitness

end Papers.arxiv_2212_05259
