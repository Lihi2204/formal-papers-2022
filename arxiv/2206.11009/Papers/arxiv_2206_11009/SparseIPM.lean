module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Zanetti, Jacek Gondzio, "An
   Interior-Point-Inspired algorithm for Linear Programs arising in Discrete Optimal Transport",
   arXiv:2206.11009 (v2), https://arxiv.org/abs/2206.11009, DOI:
   https://doi.org/10.1287/ijoc.2022.0184. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2206_11009.KantorovichLP

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Interior-Point-Inspired Method, Pricing, and Normal Equations for Optimal Transport

This module formalizes under standard Lean axioms the hybrid interior-point and column-generation
formulation for discrete optimal transport from Section 3 of `arXiv:2206.11009v2`:

1. **Logarithmic barrier Lagrangian and primal–dual Newton direction**: coordinate partial
   derivatives of the logarithmic barrier Lagrangian, equivalence between stationarity and
   `LinearProgramming.IsCentralPathPoint`, the three-block primal–dual Newton matrix and residuals,
   and exact bidirectional reduction to the `(m + n) × (m + n)` normal equations.
2. **Outer-product approximation and active-support restriction**: outer-product decomposition of
   `A Θ Aᵀ`, basis/nonbasis residual splitting and entrywise truncation error bound, active-support
   column restriction and zero-extension identities, support-pattern and nonzero-count (`nnz`)
   monotonicity with a strict `Fin 2 × Fin 2` witness, exact `√μ` warm-start complementarity
   invariance, and primal–dual LP optimality reconstruction at stopping tolerance zero when no
   negative reduced costs remain outside the active support.
3. **Column-major pricing and threshold heuristic**: exact optimal transport reduced costs,
   1-indexed column-major source/sink node formulas, ceiling equivalence, repaired flat-vector
   pricing identity, a counterexample to the unshifted sink index on a strictly feasible central
   path instance, and the cost-threshold heuristic pricing set.
4. **Block structure of the optimal transport normal equations matrix**: diagonal row-sum and
   column-sum blocks `otDiagM` and `otDiagN`, the `2 × 2` block representation
   `otNormalBlockMatrix`, flat column-major diagonal sum formulas, and the all-ones row/column sum
   identities.

## Main declarations

- `Papers.arxiv_2206_11009.barrierLagrangian`,
  `Papers.arxiv_2206_11009.hasDerivAt_barrierLagrangian_primal`,
  `Papers.arxiv_2206_11009.hasDerivAt_barrierLagrangian_dual`,
  `Papers.arxiv_2206_11009.barrierLagrangian_stationary_iff_isCentralPathPoint`.
- `Papers.arxiv_2206_11009.ipmResidual1`, `Papers.arxiv_2206_11009.ipmResidual2`,
  `Papers.arxiv_2206_11009.ipmResidual3`, `Papers.arxiv_2206_11009.ipmNewtonMatrix`,
  `Papers.arxiv_2206_11009.ipmNewtonMatrix_mulVec_eq_iff`,
  `Papers.arxiv_2206_11009.ipmThetaVec`, `Papers.arxiv_2206_11009.ipmNormalMatrix`,
  `Papers.arxiv_2206_11009.ipmNormalRhs`,
  `Papers.arxiv_2206_11009.ipmNewtonMatrix_mulVec_eq_iff_normalEquations`.
- `Papers.arxiv_2206_11009.ipmNormalMatrix_eq_sum_vecMulVec`,
  `Papers.arxiv_2206_11009.ipmNormalMatrix_sub_sum_basis`,
  `Papers.arxiv_2206_11009.abs_ipmNormalMatrix_sub_sum_basis_apply_le`,
  `Papers.arxiv_2206_11009.reducedColMatrix`, `Papers.arxiv_2206_11009.restrictToSupport`,
  `Papers.arxiv_2206_11009.zeroExtendFromSupport`,
  `Papers.arxiv_2206_11009.reducedComplementarity`,
  `Papers.arxiv_2206_11009.reducedColMatrix_mulVec_eq_mulVec_zeroExtendFromSupport`,
  `Papers.arxiv_2206_11009.ipmNormalMatrix_reducedColMatrix_eq`,
  `Papers.arxiv_2206_11009.supportPattern_ipmNormalMatrix_reducedColMatrix_subset`,
  `Papers.arxiv_2206_11009.nnz_ipmNormalMatrix_reducedColMatrix_le`,
  `Papers.arxiv_2206_11009.warmStartExtend`,
  `Papers.arxiv_2206_11009.reducedComplementarity_warmStartExtend`,
  `Papers.arxiv_2206_11009.sparseIPMStopIndicator`,
  `Papers.arxiv_2206_11009.isPrimalOptimal_and_isDualOptimal_of_stop`.
- `Papers.arxiv_2206_11009.dualSlack_otConstraintMatrix_apply`,
  `Papers.arxiv_2206_11009.pricingSource1Idx`, `Papers.arxiv_2206_11009.pricingSink1Idx`,
  `Papers.arxiv_2206_11009.pricingSink1Idx_eq_natCeil`,
  `Papers.arxiv_2206_11009.otColMajorEquiv`, `Papers.arxiv_2206_11009.otFlatReducedCost_eq`,
  `Papers.arxiv_2206_11009.otFlatPricing_unshifted_counterexample`,
  `Papers.arxiv_2206_11009.heuristicPricingSet`.
- `Papers.arxiv_2206_11009.otDiagM`, `Papers.arxiv_2206_11009.otDiagN`,
  `Papers.arxiv_2206_11009.otNormalBlockMatrix`,
  `Papers.arxiv_2206_11009.ipmNormalMatrix_otConstraintMatrix`,
  `Papers.arxiv_2206_11009.otDiagM_fin_eq_sum_flat`,
  `Papers.arxiv_2206_11009.otDiagN_fin_eq_sum_flat`,
  `Papers.arxiv_2206_11009.mulVec_onesVec_eq_otDiagM_mulVec_onesVec`,
  `Papers.arxiv_2206_11009.transpose_mulVec_onesVec_eq_otDiagN_mulVec_onesVec`,
  `Papers.arxiv_2206_11009.exists_nnz_ipmNormalMatrix_otConstraintMatrix_lt_fin2`.

## Source correspondence

`main.tex` (`arXiv:2206.11009v2`):
- Section 3.1 (`Interior point method`, Equations (7)–(8), lines 217–235): `barrierLagrangian`,
  partial derivatives and central-path KKT equivalence, `ipmResidual1`, `ipmResidual2`,
  `ipmResidual3`, `ipmNewtonMatrix`, `ipmThetaVec`, `ipmNormalMatrix`, `ipmNormalRhs`, and
  `ipmNewtonMatrix_mulVec_eq_iff_normalEquations`.
- Section 3.2 & Section 3.3 (`Sparse approach` & `Comments on the method`, Equations (9)–(10),
  lines 238–291): `ipmNormalMatrix_eq_sum_vecMulVec`, `ipmNormalMatrix_sub_sum_basis`,
  `reducedColMatrix`, `restrictToSupport`, `zeroExtendFromSupport`, `reducedComplementarity`,
  sparsity monotonicity, `warmStartExtend`, `reducedComplementarity_warmStartExtend`,
  `sparseIPMStopIndicator`, and post-termination optimality reconstruction.
- Section 3.4 (`Pricing method`, lines 294–304): `dualSlack_otConstraintMatrix_apply`,
  `pricingSource1Idx`, `pricingSink1Idx`, `pricingSink1Idx_eq_natCeil`, `otFlatReducedCost_eq`,
  `otFlatPricing_unshifted_counterexample`, and `heuristicPricingSet`.
- Section 3.5 (`Structure of the normal equations matrix`, Equations (11)–(12), lines 342–358):
  `otDiagM`, `otDiagN`, `otNormalBlockMatrix`, `ipmNormalMatrix_otConstraintMatrix`,
  `otDiagM_fin_eq_sum_flat`, `otDiagN_fin_eq_sum_flat`,
  `mulVec_onesVec_eq_otDiagM_mulVec_onesVec`, and
  `transpose_mulVec_onesVec_eq_otDiagN_mulVec_onesVec`.

## Formalization Notes

- **Section 3.4, line 297 (`arXiv:2206.11009v2`)**: In the flat `1`-indexed pricing display
  $(\mathbf{c} - A^T \mathbf{y})_j = \mathbf{c}_j - \mathbf{y}_{k_{1j}} - \mathbf{y}_{k_{2j}}$
  with $k_{1j} \in \{1, \dots, m\}$ and $k_{2j} = \lceil j / m \rceil \in \{1, \dots, n\}$, the
  Lagrange multiplier $\mathbf{y} \in \mathbb{R}^{m + n}$ stacks the $m$ source multipliers ahead of
  the $n$ sink multipliers, so column $\mathbf{a}_j$ of
  $A = [\mathbf{e}_n^T \otimes I_m;\; I_n \otimes \mathbf{e}_m^T]$ has its second nonzero entry in
  row $m + k_{2j}$ rather than row $k_{2j}$ (and line 301 also writes $j \bmod k = 0$ where
  $j \bmod m = 0$ is intended). For instance, on $m = n = 2$ with positive balanced marginals
  $\mathbf{a} = \mathbf{b} = (1, 1)$, strictly positive cost $\mathcal{C}_{ij} = 2$, strictly
  positive coupling $\mathcal{P}_{ij} = 1/2$, and central-path dual multiplier
  $\mathbf{y} = (0, 0, 1, 1)$, edge $j = 1$ has $k_{1,1} = 1$ and $k_{2,1} = 1$: the true reduced
  cost is $(\mathbf{c} - A^T \mathbf{y})_1 = 2 - 0 - 1 = 1$, whereas the unshifted expression
  $\mathbf{c}_1 - \mathbf{y}_{k_{1,1}} - \mathbf{y}_{k_{2,1}}$ evaluates to $2 - 0 - 0 = 2$
  (`otFlatPricing_unshifted_counterexample`). Shifting the sink index by $+ m$ yields the exact
  identity $(\mathbf{c} - A^T \mathbf{y})_j = \mathbf{c}_j - \mathbf{y}_{k_{1j}} -
  \mathbf{y}_{m + k_{2j}}$ (`otFlatReducedCost_eq`).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2206_11009

/-! ### Logarithmic barrier Lagrangian and central-path stationarity -/

section BarrierLagrangian

/-- Logarithmic barrier Lagrangian
`c ⬝ᵥ p - y ⬝ᵥ (A *ᵥ p - f) - μ * ∑ j, Real.log (p j)` for a standard-form linear program
`min {c ⬝ᵥ p : A *ᵥ p = f, p ≥ 0}` with barrier parameter `μ`. -/
noncomputable def barrierLagrangian {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (f : m → ℝ) (c p : n → ℝ) (y : m → ℝ) (μ : ℝ) : ℝ :=
  c ⬝ᵥ p - y ⬝ᵥ (A *ᵥ p - f) - μ * ∑ j, Real.log (p j)

theorem barrierLagrangian_def {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (f : m → ℝ) (c p : n → ℝ) (y : m → ℝ) (μ : ℝ) :
    barrierLagrangian A f c p y μ = c ⬝ᵥ p - y ⬝ᵥ (A *ᵥ p - f) - μ * ∑ j, Real.log (p j) := rfl

private lemma hasDerivAt_dotProduct_update_right {k : Type*} [Fintype k] [DecidableEq k]
    (v x : k → ℝ) (j : k) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ v ⬝ᵥ Function.update x j t) (v j) t₀ := by
  have heq : (fun t ↦ v ⬝ᵥ Function.update x j t) =
      fun t ↦ v j * t + ∑ i ∈ Finset.univ.erase j, v i * x i := by
    ext t
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [heq]
  simpa using ((hasDerivAt_id t₀).const_mul (v j)).add_const (∑ i ∈ Finset.univ.erase j, v i * x i)

private lemma hasDerivAt_dotProduct_update_left {k : Type*} [Fintype k] [DecidableEq k]
    (x v : k → ℝ) (i : k) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ Function.update x i t ⬝ᵥ v) (v i) t₀ := by
  simpa only [dotProduct_comm] using hasDerivAt_dotProduct_update_right v x i t₀

private lemma hasDerivAt_sum_log_update {n : Type*} [Fintype n] [DecidableEq n]
    (p : n → ℝ) (j : n) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    HasDerivAt (fun t ↦ ∑ k, Real.log (Function.update p j t k)) t₀⁻¹ t₀ := by
  have heq : (fun t ↦ ∑ k, Real.log (Function.update p j t k)) =
      fun t ↦ Real.log t + ∑ k ∈ Finset.univ.erase j, Real.log (p k) := by
    ext t
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [heq]
  simpa using (Real.hasDerivAt_log ht₀).add_const (∑ k ∈ Finset.univ.erase j, Real.log (p k))

/-- Coordinate partial derivative of `barrierLagrangian` with respect to `p j` at `p j > 0`:
equals `c j - (Aᵀ *ᵥ y) j - μ / p j`. -/
theorem hasDerivAt_barrierLagrangian_primal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (f : m → ℝ) (c p : n → ℝ) (y : m → ℝ) (μ : ℝ) (j : n) (hp : 0 < p j) :
    HasDerivAt (fun t ↦ barrierLagrangian A f c (Function.update p j t) y μ)
      (c j - (Aᵀ *ᵥ y) j - μ / p j) (p j) := by
  have hlin : (fun t ↦ y ⬝ᵥ (A *ᵥ Function.update p j t - f)) =
      fun t ↦ (Aᵀ *ᵥ y) ⬝ᵥ Function.update p j t - y ⬝ᵥ f := by
    ext t
    rw [dotProduct_sub, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h1 := hasDerivAt_dotProduct_update_right c p j (p j)
  have h2 : HasDerivAt (fun t ↦ y ⬝ᵥ (A *ᵥ Function.update p j t - f)) ((Aᵀ *ᵥ y) j) (p j) := by
    rw [hlin]
    simpa using (hasDerivAt_dotProduct_update_right (Aᵀ *ᵥ y) p j (p j)).sub_const (y ⬝ᵥ f)
  have h3 : HasDerivAt (fun t ↦ μ * ∑ k, Real.log (Function.update p j t k))
      (μ / p j) (p j) := by
    rw [div_eq_mul_inv]
    exact (hasDerivAt_sum_log_update p j hp.ne').const_mul μ
  exact (h1.sub h2).sub h3

/-- Value of `deriv` of `barrierLagrangian` along primal coordinate `p j` when `0 < p j`. -/
theorem deriv_barrierLagrangian_primal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (f : m → ℝ) (c p : n → ℝ) (y : m → ℝ) (μ : ℝ) (j : n) (hp : 0 < p j) :
    deriv (fun t ↦ barrierLagrangian A f c (Function.update p j t) y μ) (p j) =
      c j - (Aᵀ *ᵥ y) j - μ / p j :=
  (hasDerivAt_barrierLagrangian_primal A f c p y μ j hp).deriv

/-- Coordinate partial derivative of `barrierLagrangian` with respect to `y i`:
equals `f i - (A *ᵥ p) i`. -/
theorem hasDerivAt_barrierLagrangian_dual {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) (f : m → ℝ) (c p : n → ℝ) (y : m → ℝ) (μ : ℝ) (i : m) :
    HasDerivAt (fun t ↦ barrierLagrangian A f c p (Function.update y i t) μ)
      (f i - (A *ᵥ p) i) (y i) := by
  have h1 : HasDerivAt (fun t ↦ c ⬝ᵥ p - Function.update y i t ⬝ᵥ (A *ᵥ p - f))
      (f i - (A *ᵥ p) i) (y i) := by
    convert (hasDerivAt_const (y i) (c ⬝ᵥ p)).sub
      (hasDerivAt_dotProduct_update_left y (A *ᵥ p - f) i (y i)) using 1
    simp [Pi.sub_apply]
  simpa [barrierLagrangian_def] using h1.sub_const (μ * ∑ j, Real.log (p j))

/-- Value of `deriv` of `barrierLagrangian` along dual coordinate `y i`. -/
theorem deriv_barrierLagrangian_dual {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) (f : m → ℝ) (c p : n → ℝ) (y : m → ℝ) (μ : ℝ) (i : m) :
    deriv (fun t ↦ barrierLagrangian A f c p (Function.update y i t) μ) (y i) =
      f i - (A *ᵥ p) i :=
  (hasDerivAt_barrierLagrangian_dual A f c p y μ i).deriv

/-- On the central path, the dual slack vector satisfies `s j = μ / p j` for every `j`. -/
theorem eq_div_of_isCentralPathPoint {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {f : m → ℝ} {c p s : n → ℝ} {y : m → ℝ} {μ : ℝ}
    (hcp : LinearProgramming.IsCentralPathPoint A f c μ p y s) (j : n) :
    s j = μ / p j :=
  eq_div_of_mul_eq (hcp.primal_pos j).ne' (by rw [mul_comm]; exact hcp.compSlack j)

/-- Exact central-path KKT characterization: for `0 < μ` and `∀ j, 0 < p j`, all dual and primal
coordinate partial derivatives of `barrierLagrangian` vanish if and only if
`(p, y, fun j ↦ μ / p j)` lies on the central path (`LinearProgramming.IsCentralPathPoint`). -/
theorem barrierLagrangian_stationary_iff_isCentralPathPoint {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m n ℝ} {f : m → ℝ} {c p : n → ℝ} {y : m → ℝ}
    {μ : ℝ} (hμ : 0 < μ) (hp : ∀ j, 0 < p j) :
    ((∀ i, deriv (fun t ↦ barrierLagrangian A f c p (Function.update y i t) μ) (y i) = 0) ∧
      (∀ j, deriv (fun t ↦ barrierLagrangian A f c (Function.update p j t) y μ) (p j) = 0)) ↔
      LinearProgramming.IsCentralPathPoint A f c μ p y (fun j ↦ μ / p j) := by
  simp_rw [deriv_barrierLagrangian_dual, deriv_barrierLagrangian_primal A f c p y μ _ (hp _),
    LinearProgramming.isCentralPathPoint_iff]
  constructor
  · rintro ⟨hy, hp'⟩
    refine ⟨?_, ?_, hp, fun j ↦ div_pos hμ (hp j), fun j ↦ mul_div_cancel₀ μ (hp j).ne'⟩
    · ext i; linarith [hy i]
    · ext j; simp only [Pi.add_apply]; linarith [hp' j]
  · rintro ⟨hprim, hdual, _, _, _⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi := congrFun hprim i; linarith
    · have hj := congrFun hdual j; simp only [Pi.add_apply] at hj; linarith

end BarrierLagrangian

/-! ### Full primal–dual Newton direction and normal equations reduction -/

section NewtonAndNormalEquations

/-- Primal feasibility residual `f - A *ᵥ p` on the right-hand side of the interior-point Newton
linear equations. -/
def ipmResidual1 {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (f : m → ℝ) (p : n → ℝ) : m → ℝ :=
  f - A *ᵥ p
theorem ipmResidual1_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (f : m → ℝ) (p : n → ℝ) :
    ipmResidual1 A f p = f - A *ᵥ p := rfl
@[simp, grind =] theorem ipmResidual1_apply {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (f : m → ℝ) (p : n → ℝ) (i : m) :
    ipmResidual1 A f p i = f i - (A *ᵥ p) i := rfl

/-- `ipmResidual1` is the negation of `LinearProgramming.primalResidual`. -/
theorem ipmResidual1_eq_neg_primalResidual {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (f : m → ℝ) (p : n → ℝ) :
    ipmResidual1 A f p = -LinearProgramming.primalResidual A f p := by
  rw [ipmResidual1_def, LinearProgramming.primalResidual_def, neg_sub]

@[simp] theorem ipmResidual1_eq_zero_iff {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {f : m → ℝ} {p : n → ℝ} :
    ipmResidual1 A f p = 0 ↔ A *ᵥ p = f := by
  rw [ipmResidual1_def, sub_eq_zero, eq_comm]

/-- Dual feasibility residual `c - Aᵀ *ᵥ y - s` on the right-hand side of the interior-point
Newton linear equations. -/
def ipmResidual2 {m n : Type*} [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ)
    (s : n → ℝ) : n → ℝ :=
  c - Aᵀ *ᵥ y - s
theorem ipmResidual2_def {m n : Type*} [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ)
    (s : n → ℝ) : ipmResidual2 A c y s = c - Aᵀ *ᵥ y - s := rfl
@[simp, grind =] theorem ipmResidual2_apply {m n : Type*} [Fintype m]
    (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) (s : n → ℝ) (j : n) :
    ipmResidual2 A c y s j = c j - (Aᵀ *ᵥ y) j - s j := rfl

/-- `ipmResidual2` equals `LinearProgramming.dualSlack A c y - s`. -/
theorem ipmResidual2_eq_dualSlack_sub {m n : Type*} [Fintype m]
    (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) (s : n → ℝ) :
    ipmResidual2 A c y s = LinearProgramming.dualSlack A c y - s := by
  rw [ipmResidual2_def, LinearProgramming.dualSlack_def]

/-- `ipmResidual2` is the negation of `LinearProgramming.dualResidual`. -/
theorem ipmResidual2_eq_neg_dualResidual {m n : Type*} [Fintype m]
    (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) (s : n → ℝ) :
    ipmResidual2 A c y s = -LinearProgramming.dualResidual A c y s := by
  ext j; simp [LinearProgramming.dualResidual_apply]; ring

@[simp] theorem ipmResidual2_eq_zero_iff {m n : Type*} [Fintype m]
    {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ} {s : n → ℝ} :
    ipmResidual2 A c y s = 0 ↔ LinearProgramming.dualSlack A c y = s := by
  rw [ipmResidual2_eq_dualSlack_sub, sub_eq_zero]

/-- Complementarity residual `σ • μ • onesVec n - diag(p) *ᵥ (diag(s) *ᵥ onesVec n)` for centering
parameter `σ` and barrier parameter `μ`. -/
def ipmResidual3 {n : Type*} [Fintype n] [DecidableEq n] (σ μ : ℝ) (p s : n → ℝ) : n → ℝ :=
  σ • μ • onesVec n - Matrix.diagonal p *ᵥ (Matrix.diagonal s *ᵥ onesVec n)
theorem ipmResidual3_def {n : Type*} [Fintype n] [DecidableEq n] (σ μ : ℝ) (p s : n → ℝ) :
    ipmResidual3 σ μ p s =
      σ • μ • onesVec n - Matrix.diagonal p *ᵥ (Matrix.diagonal s *ᵥ onesVec n) := rfl
@[simp, grind =] theorem ipmResidual3_apply {n : Type*} [Fintype n] [DecidableEq n]
    (σ μ : ℝ) (p s : n → ℝ) (j : n) :
    ipmResidual3 σ μ p s j = σ * μ - p j * s j := by
  simp [ipmResidual3_def, Matrix.mulVec_diagonal]

/-- The `3 × 3` block primal–dual interior-point Newton matrix
`[A, 0, 0; 0, Aᵀ, I; diag(s), 0, diag(p)]` indexed by `(m ⊕ (n ⊕ n)) × (n ⊕ (m ⊕ n))`. -/
def ipmNewtonMatrix {m n : Type*} [DecidableEq n] (A : Matrix m n ℝ) (p s : n → ℝ) :
    Matrix (m ⊕ (n ⊕ n)) (n ⊕ (m ⊕ n)) ℝ :=
  Matrix.fromBlocks A 0
    (Matrix.of fun r j ↦ Sum.casesOn r (fun _ ↦ 0) (fun k ↦ Matrix.diagonal s k j))
    (Matrix.fromBlocks Aᵀ (1 : Matrix n n ℝ) 0 (Matrix.diagonal p))
theorem ipmNewtonMatrix_def {m n : Type*} [DecidableEq n] (A : Matrix m n ℝ) (p s : n → ℝ) :
    ipmNewtonMatrix A p s =
      Matrix.fromBlocks A 0
        (Matrix.of fun r j ↦ Sum.casesOn r (fun _ ↦ 0) (fun k ↦ Matrix.diagonal s k j))
        (Matrix.fromBlocks Aᵀ (1 : Matrix n n ℝ) 0 (Matrix.diagonal p)) := rfl

/-- Action of `ipmNewtonMatrix A p s` on a stacked direction `(Δp, Δy, Δs)`. -/
theorem ipmNewtonMatrix_mulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (p s Δp : n → ℝ) (Δy : m → ℝ) (Δs : n → ℝ) :
    ipmNewtonMatrix A p s *ᵥ Sum.elim Δp (Sum.elim Δy Δs) =
      Sum.elim (A *ᵥ Δp)
        (Sum.elim (Aᵀ *ᵥ Δy + Δs) (Matrix.diagonal s *ᵥ Δp + Matrix.diagonal p *ᵥ Δs)) := by
  rw [ipmNewtonMatrix_def, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, Matrix.one_mulVec, zero_add]
  congr 1
  ext (j | j) <;> simp [Matrix.mulVec, dotProduct]

/-- Exact blockwise characterization of the primal–dual interior-point Newton equations
`ipmNewtonMatrix A p s *ᵥ (Δp, Δy, Δs) = (r₁, r₂, r₃)`. -/
theorem ipmNewtonMatrix_mulVec_eq_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {p s Δp : n → ℝ} {Δy r₁ : m → ℝ} {Δs r₂ r₃ : n → ℝ} :
    ipmNewtonMatrix A p s *ᵥ Sum.elim Δp (Sum.elim Δy Δs) = Sum.elim r₁ (Sum.elim r₂ r₃) ↔
      A *ᵥ Δp = r₁ ∧ Aᵀ *ᵥ Δy + Δs = r₂ ∧
        Matrix.diagonal s *ᵥ Δp + Matrix.diagonal p *ᵥ Δs = r₃ := by
  rw [ipmNewtonMatrix_mulVec]
  simp [funext_iff, Sum.forall]

/-- Primal-to-dual scaling vector `θ j = p j / s j` for the interior-point normal equations. -/
noncomputable def ipmThetaVec {n : Type*} (p s : n → ℝ) : n → ℝ := fun j ↦ p j / s j
theorem ipmThetaVec_def {n : Type*} (p s : n → ℝ) : ipmThetaVec p s = fun j ↦ p j / s j := rfl
@[simp, grind =] theorem ipmThetaVec_apply {n : Type*} (p s : n → ℝ) (j : n) :
    ipmThetaVec p s j = p j / s j := rfl
theorem ipmThetaVec_pos {n : Type*} {p s : n → ℝ} (hp : ∀ j, 0 < p j) (hs : ∀ j, 0 < s j)
    (j : n) : 0 < ipmThetaVec p s j := div_pos (hp j) (hs j)

/-- Interior-point normal equations matrix `A * diag(θ) * Aᵀ` of dimension `m × m`. -/
def ipmNormalMatrix {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (θ : n → ℝ) : Matrix m m ℝ :=
  A * Matrix.diagonal θ * Aᵀ
theorem ipmNormalMatrix_def {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (θ : n → ℝ) :
    ipmNormalMatrix A θ = A * Matrix.diagonal θ * Aᵀ := rfl

/-- Symmetry of `ipmNormalMatrix A θ`. -/
theorem isSymm_ipmNormalMatrix {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (θ : n → ℝ) : (ipmNormalMatrix A θ).IsSymm := by
  rw [Matrix.IsSymm, ipmNormalMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Quadratic form identity `y ⬝ᵥ (ipmNormalMatrix A θ *ᵥ y) = ∑ j, θ j * ((Aᵀ *ᵥ y) j) ^ 2`. -/
theorem dotProduct_ipmNormalMatrix_mulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (θ : n → ℝ) (y : m → ℝ) :
    y ⬝ᵥ (ipmNormalMatrix A θ *ᵥ y) = ∑ j : n, θ j * (Aᵀ *ᵥ y) j ^ 2 := by
  rw [ipmNormalMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
  simp [Matrix.mulVec_diagonal, dotProduct, sq, mul_left_comm]

/-- Positive semidefiniteness of the quadratic form of `ipmNormalMatrix A θ` when `θ ≥ 0`. -/
theorem dotProduct_ipmNormalMatrix_mulVec_nonneg {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) {θ : n → ℝ} (hθ : ∀ j, 0 ≤ θ j) (y : m → ℝ) :
    0 ≤ y ⬝ᵥ (ipmNormalMatrix A θ *ᵥ y) := by
  rw [dotProduct_ipmNormalMatrix_mulVec]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hθ j) (sq_nonneg _)

/-- Right-hand side `r₁ + (A * diag(θ)) *ᵥ (r₂ - (diag(p))⁻¹ *ᵥ r₃)` of the interior-point normal
equations. -/
noncomputable def ipmNormalRhs {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (p θ : n → ℝ) (r₁ : m → ℝ) (r₂ r₃ : n → ℝ) : m → ℝ :=
  r₁ + (A * Matrix.diagonal θ) *ᵥ (r₂ - (Matrix.diagonal p)⁻¹ *ᵥ r₃)
theorem ipmNormalRhs_def {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (p θ : n → ℝ) (r₁ : m → ℝ) (r₂ r₃ : n → ℝ) :
    ipmNormalRhs A p θ r₁ r₂ r₃ =
      r₁ + (A * Matrix.diagonal θ) *ᵥ (r₂ - (Matrix.diagonal p)⁻¹ *ᵥ r₃) := rfl

private lemma inv_diagonal_eq_of_forall_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {p : n → ℝ} (hp : ∀ j, p j ≠ 0) :
    (Matrix.diagonal p)⁻¹ = Matrix.diagonal (fun j ↦ (p j)⁻¹) :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    ext j; exact mul_inv_cancel₀ (hp j)

/-- **Normal equations reduction**: whenever `p j ≠ 0` and `s j ≠ 0` for all `j`, `(Δp, Δy, Δs)`
solves the full `3 × 3` block Newton equations if and only if `Δy` solves the normal equations
`ipmNormalMatrix A θ *ᵥ Δy = ipmNormalRhs A p θ r₁ r₂ r₃` (with `θ = ipmThetaVec p s`) and
`(Δs, Δp)` are recovered by back-substitution. -/
theorem ipmNewtonMatrix_mulVec_eq_iff_normalEquations {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} {p s Δp : n → ℝ} {Δy r₁ : m → ℝ} {Δs r₂ r₃ : n → ℝ}
    (hp : ∀ j, p j ≠ 0) (hs : ∀ j, s j ≠ 0) :
    ipmNewtonMatrix A p s *ᵥ Sum.elim Δp (Sum.elim Δy Δs) = Sum.elim r₁ (Sum.elim r₂ r₃) ↔
      ipmNormalMatrix A (ipmThetaVec p s) *ᵥ Δy =
          ipmNormalRhs A p (ipmThetaVec p s) r₁ r₂ r₃ ∧
        Δs = r₂ - Aᵀ *ᵥ Δy ∧
        Δp = Matrix.diagonal (ipmThetaVec p s) *ᵥ
          (Aᵀ *ᵥ Δy - (r₂ - (Matrix.diagonal p)⁻¹ *ᵥ r₃)) := by
  rw [ipmNewtonMatrix_mulVec_eq_iff, inv_diagonal_eq_of_forall_ne_zero hp]
  let w : n → ℝ := r₂ - Matrix.diagonal (fun j ↦ (p j)⁻¹) *ᵥ r₃
  have hstep3 : ∀ (hds : Δs = r₂ - Aᵀ *ᵥ Δy),
      Matrix.diagonal s *ᵥ Δp + Matrix.diagonal p *ᵥ Δs = r₃ ↔
        Δp = Matrix.diagonal (ipmThetaVec p s) *ᵥ (Aᵀ *ᵥ Δy - w) := by
    intro hds; rw [hds]
    simp only [funext_iff, Pi.add_apply, Pi.sub_apply, Matrix.mulVec_diagonal, ipmThetaVec_apply, w]
    refine forall_congr' fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
    · have hpj := hp j; have hsj := hs j
      have hmul : s j * Δp j = p j * ((Aᵀ *ᵥ Δy) j - (r₂ j - (p j)⁻¹ * r₃ j)) := by
        calc
          s j * Δp j = r₃ j - p j * (r₂ j - (Aᵀ *ᵥ Δy) j) := by linarith
          _ = p j * (p j)⁻¹ * r₃ j - p j * (r₂ j - (Aᵀ *ᵥ Δy) j) := by
            rw [mul_inv_cancel₀ hpj, one_mul]
          _ = p j * ((Aᵀ *ᵥ Δy) j - (r₂ j - (p j)⁻¹ * r₃ j)) := by ring
      calc
        Δp j = (s j * Δp j) / s j := (mul_div_cancel_left₀ (Δp j) hsj).symm
        _ = p j / s j * ((Aᵀ *ᵥ Δy) j - (r₂ j - (p j)⁻¹ * r₃ j)) := by rw [hmul, mul_div_right_comm]
    · rw [hj]
      calc
        s j * (p j / s j * ((Aᵀ *ᵥ Δy) j - (r₂ j - (p j)⁻¹ * r₃ j))) +
            p j * (r₂ j - (Aᵀ *ᵥ Δy) j)
          = (s j * (p j / s j)) * ((Aᵀ *ᵥ Δy) j - r₂ j) +
              (s j * (p j / s j)) * ((p j)⁻¹ * r₃ j) + p j * (r₂ j - (Aᵀ *ᵥ Δy) j) := by ring
        _ = p j * ((Aᵀ *ᵥ Δy) j - r₂ j) + p j * ((p j)⁻¹ * r₃ j) +
              p j * (r₂ j - (Aᵀ *ᵥ Δy) j) := by rw [mul_div_cancel₀ _ (hs j)]
        _ = (p j * (p j)⁻¹) * r₃ j := by ring
        _ = r₃ j := by rw [mul_inv_cancel₀ (hp j), one_mul]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hds : Δs = r₂ - Aᵀ *ᵥ Δy := eq_sub_of_add_eq' h2
    have hdp : Δp = Matrix.diagonal (ipmThetaVec p s) *ᵥ (Aᵀ *ᵥ Δy - w) := (hstep3 hds).mp h3
    refine ⟨?_, hds, hdp⟩
    rw [ipmNormalMatrix_def, ipmNormalRhs_def, inv_diagonal_eq_of_forall_ne_zero hp, ← h1, hdp,
      Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    exact (sub_add_cancel _ _).symm
  · rintro ⟨hnorm, hds, hdp⟩
    refine ⟨?_, by rw [hds, add_sub_cancel], (hstep3 hds).mpr hdp⟩
    rw [hdp, Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      ← ipmNormalMatrix_def, hnorm, ipmNormalRhs_def, inv_diagonal_eq_of_forall_ne_zero hp]
    exact add_sub_cancel_right _ _

end NewtonAndNormalEquations

/-! ### Outer-product expansion, active-support IPM, sparsity, warm start, and stopping -/

section SparseIPM

/-- Column outer-product decomposition of the normal equations matrix:
`ipmNormalMatrix A θ = ∑ j, θ j • vecMulVec (A · j) (A · j)`. -/
theorem ipmNormalMatrix_eq_sum_vecMulVec {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (θ : n → ℝ) :
    ipmNormalMatrix A θ = ∑ j : n, θ j • Matrix.vecMulVec (fun i ↦ A i j) (fun i ↦ A i j) := by
  ext i₁ i₂
  rw [ipmNormalMatrix_def, Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  ring

/-- Splitting of `ipmNormalMatrix A θ` into a sum over a basis subset `B` and a nonbasic residual
sum over `Bᶜ`. -/
theorem ipmNormalMatrix_sub_sum_basis {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (θ : n → ℝ) (B : Finset n) :
    ipmNormalMatrix A θ - ∑ j ∈ B, θ j • Matrix.vecMulVec (fun i ↦ A i j) (fun i ↦ A i j) =
      ∑ j ∈ Bᶜ, θ j • Matrix.vecMulVec (fun i ↦ A i j) (fun i ↦ A i j) := by
  rw [ipmNormalMatrix_eq_sum_vecMulVec, ← Finset.sum_add_sum_compl B]
  exact add_sub_cancel_left _ _

/-- Entrywise error bound when truncating `ipmNormalMatrix A θ` to a basis subset `B` whenever all
nonbasic weights satisfy `|θ j| ≤ ε`. -/
theorem abs_ipmNormalMatrix_sub_sum_basis_apply_le {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (θ : n → ℝ) (B : Finset n) {ε : ℝ} (hθ : ∀ j ∉ B, |θ j| ≤ ε)
    (i₁ i₂ : m) :
    |(ipmNormalMatrix A θ -
        ∑ j ∈ B, θ j • Matrix.vecMulVec (fun i ↦ A i j) (fun i ↦ A i j)) i₁ i₂| ≤
      ε * ∑ j ∈ Bᶜ, |A i₁ j * A i₂ j| := by
  rw [ipmNormalMatrix_sub_sum_basis, Matrix.sum_apply, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  rw [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hθ j (Finset.mem_compl.mp hj)) (abs_nonneg _)

/-- Column-restricted submatrix `A_red` retaining only columns in the active support `idx`. -/
def reducedColMatrix {m n : Type*} (A : Matrix m n ℝ) (idx : Finset n) : Matrix m idx ℝ :=
  A.submatrix id Subtype.val
theorem reducedColMatrix_def {m n : Type*} (A : Matrix m n ℝ) (idx : Finset n) :
    reducedColMatrix A idx = A.submatrix id Subtype.val := rfl
@[simp, grind =] theorem reducedColMatrix_apply {m n : Type*} (A : Matrix m n ℝ) (idx : Finset n)
    (i : m) (j : idx) : reducedColMatrix A idx i j = A i j.1 := rfl

/-- Restriction of a vector `v : n → ℝ` to an active support `idx : Finset n`. -/
def restrictToSupport {n : Type*} (v : n → ℝ) (idx : Finset n) : idx → ℝ := fun j ↦ v j.1
theorem restrictToSupport_def {n : Type*} (v : n → ℝ) (idx : Finset n) :
    restrictToSupport v idx = fun j ↦ v j.1 := rfl
@[simp, grind =] theorem restrictToSupport_apply {n : Type*} (v : n → ℝ) (idx : Finset n)
    (j : idx) : restrictToSupport v idx j = v j.1 := rfl

/-- Zero-extension of a support-indexed vector `v : idx → ℝ` to the full variable space `n → ℝ`. -/
def zeroExtendFromSupport {n : Type*} {idx : Finset n} [DecidableEq n] (v : idx → ℝ) : n → ℝ :=
  fun j ↦ if h : j ∈ idx then v ⟨j, h⟩ else 0
theorem zeroExtendFromSupport_def {n : Type*} {idx : Finset n} [DecidableEq n] (v : idx → ℝ) :
    zeroExtendFromSupport v = fun j ↦ if h : j ∈ idx then v ⟨j, h⟩ else 0 := rfl
@[simp, grind =] theorem zeroExtendFromSupport_apply {n : Type*} {idx : Finset n} [DecidableEq n]
    (v : idx → ℝ) (j : n) :
    zeroExtendFromSupport v j = if h : j ∈ idx then v ⟨j, h⟩ else 0 := rfl
theorem zeroExtendFromSupport_of_mem {n : Type*} {idx : Finset n} [DecidableEq n]
    (v : idx → ℝ) {j : n} (hj : j ∈ idx) : zeroExtendFromSupport v j = v ⟨j, hj⟩ := dite_eq_left hj
theorem zeroExtendFromSupport_of_notMem {n : Type*} {idx : Finset n} [DecidableEq n]
    (v : idx → ℝ) {j : n} (hj : j ∉ idx) : zeroExtendFromSupport v j = 0 := dite_eq_right hj
@[simp] theorem restrictToSupport_zeroExtendFromSupport {n : Type*} {idx : Finset n}
    [DecidableEq n] (v : idx → ℝ) : restrictToSupport (zeroExtendFromSupport v) idx = v := by
  ext ⟨j, hj⟩; simp [hj]

/-- Coordinatewise nonnegativity of `zeroExtendFromSupport v` when `v ≥ 0`. -/
theorem zeroExtendFromSupport_nonneg {n : Type*} {idx : Finset n} [DecidableEq n]
    {v : idx → ℝ} (hv : ∀ j, 0 ≤ v j) (j : n) : 0 ≤ zeroExtendFromSupport v j := by
  rw [zeroExtendFromSupport_apply]; split_ifs with hj
  · exact hv ⟨j, hj⟩
  · exact le_rfl

/-- `(reducedColMatrix A idx)ᵀ *ᵥ y` restricts `Aᵀ *ᵥ y` to `idx`. -/
theorem transpose_reducedColMatrix_mulVec {m n : Type*} [Fintype m]
    (A : Matrix m n ℝ) (idx : Finset n) (y : m → ℝ) :
    (reducedColMatrix A idx)ᵀ *ᵥ y = restrictToSupport (Aᵀ *ᵥ y) idx := by
  ext ⟨j, hj⟩; simp [Matrix.mulVec, dotProduct]

/-- Dot product against `zeroExtendFromSupport v` equals the support dot product with
`restrictToSupport c idx`. -/
theorem dotProduct_zeroExtendFromSupport {n : Type*} [Fintype n] [DecidableEq n]
    {idx : Finset n} (c : n → ℝ) (v : idx → ℝ) :
    c ⬝ᵥ zeroExtendFromSupport v = restrictToSupport c idx ⬝ᵥ v := by
  rw [dotProduct, dotProduct, ← Finset.sum_subset (Finset.subset_univ idx)]
  · rw [← idx.sum_coe_sort]; exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [hj]
  · intro j _ hj; simp [hj]

/-- Zero-extension matrix–vector product identity:
`reducedColMatrix A idx *ᵥ pRed = A *ᵥ zeroExtendFromSupport pRed`. -/
theorem reducedColMatrix_mulVec_eq_mulVec_zeroExtendFromSupport {m n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) {idx : Finset n} (pRed : idx → ℝ) :
    reducedColMatrix A idx *ᵥ pRed = A *ᵥ zeroExtendFromSupport pRed := by
  ext i
  simpa only [Matrix.mulVec, reducedColMatrix_apply, restrictToSupport_def] using
    (dotProduct_zeroExtendFromSupport (fun j ↦ A i j) pRed).symm

/-- Zero-extension normal-matrix identity:
`ipmNormalMatrix (reducedColMatrix A idx) θRed = ipmNormalMatrix A (zeroExtendFromSupport θRed)`. -/
theorem ipmNormalMatrix_reducedColMatrix_eq {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {idx : Finset n} (θRed : idx → ℝ) :
    ipmNormalMatrix (reducedColMatrix A idx) θRed =
      ipmNormalMatrix A (zeroExtendFromSupport θRed) := by
  ext i₁ i₂
  rw [ipmNormalMatrix_eq_sum_vecMulVec, ipmNormalMatrix_eq_sum_vecMulVec, Matrix.sum_apply,
    Matrix.sum_apply, ← Finset.sum_subset (Finset.subset_univ idx)]
  · rw [← idx.sum_coe_sort]; exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [hj]
  · intro j _ hj; simp [hj]

/-- Complementarity measure `(pRed ⬝ᵥ sRed) / idx.card` on the active support `idx`. -/
noncomputable def reducedComplementarity {n : Type*} {idx : Finset n} (pRed sRed : idx → ℝ) : ℝ :=
  (pRed ⬝ᵥ sRed) / (idx.card : ℝ)
theorem reducedComplementarity_def {n : Type*} {idx : Finset n} (pRed sRed : idx → ℝ) :
    reducedComplementarity pRed sRed = (pRed ⬝ᵥ sRed) / (idx.card : ℝ) := rfl

/-- Nonnegativity of `reducedComplementarity pRed sRed` when `pRed ≥ 0` and `sRed ≥ 0`. -/
theorem reducedComplementarity_nonneg {n : Type*} {idx : Finset n} {pRed sRed : idx → ℝ}
    (hp : ∀ j, 0 ≤ pRed j) (hs : ∀ j, 0 ≤ sRed j) :
    0 ≤ reducedComplementarity pRed sRed :=
  div_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (hs j)) (Nat.cast_nonneg _)

/-- On a nonempty support `idx` with `pRed ≥ 0` and `sRed ≥ 0`, `reducedComplementarity` vanishes
if and only if `pRed j * sRed j = 0` for every `j : idx`. -/
theorem reducedComplementarity_eq_zero_iff {n : Type*} {idx : Finset n} (hidx : idx.Nonempty)
    {pRed sRed : idx → ℝ} (hp : ∀ j, 0 ≤ pRed j) (hs : ∀ j, 0 ≤ sRed j) :
    reducedComplementarity pRed sRed = 0 ↔ ∀ j : idx, pRed j * sRed j = 0 := by
  have hcard : (idx.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hidx.card_pos.ne'
  rw [reducedComplementarity_def, div_eq_zero_iff, or_iff_left hcard, dotProduct,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (hp j) (hs j))]
  simp

/-- Exact blockwise characterization of the active-support reduced Newton equations on `idx`. -/
theorem ipmNewtonMatrix_reducedColMatrix_mulVec_eq_iff {m n : Type*} [Fintype m] [DecidableEq n]
    (A : Matrix m n ℝ) (f : m → ℝ) (c : n → ℝ) (idx : Finset n)
    (pRed sRed ΔpRed : idx → ℝ) (y Δy : m → ℝ) (ΔsRed : idx → ℝ) (σ : ℝ) :
    ipmNewtonMatrix (reducedColMatrix A idx) pRed sRed *ᵥ Sum.elim ΔpRed (Sum.elim Δy ΔsRed) =
      Sum.elim (ipmResidual1 (reducedColMatrix A idx) f pRed)
        (Sum.elim (ipmResidual2 (reducedColMatrix A idx) (restrictToSupport c idx) y sRed)
          (ipmResidual3 σ (reducedComplementarity pRed sRed) pRed sRed)) ↔
      reducedColMatrix A idx *ᵥ ΔpRed = f - reducedColMatrix A idx *ᵥ pRed ∧
        (reducedColMatrix A idx)ᵀ *ᵥ Δy + ΔsRed =
          restrictToSupport c idx - (reducedColMatrix A idx)ᵀ *ᵥ y - sRed ∧
        Matrix.diagonal sRed *ᵥ ΔpRed + Matrix.diagonal pRed *ᵥ ΔsRed =
          ipmResidual3 σ (reducedComplementarity pRed sRed) pRed sRed :=
  ipmNewtonMatrix_mulVec_eq_iff

/-- Entrywise nonnegativity of `ipmNormalMatrix A θ` when `A ≥ 0` and `θ ≥ 0`. -/
theorem ipmNormalMatrix_nonneg {m n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) {θ : n → ℝ} (hθ : ∀ j, 0 ≤ θ j) (i₁ i₂ : m) :
    0 ≤ ipmNormalMatrix A θ i₁ i₂ := by
  rw [ipmNormalMatrix_eq_sum_vecMulVec, Matrix.sum_apply]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  exact mul_nonneg (hθ j) (mul_nonneg (hA i₁ j) (hA i₂ j))

/-- **Sparsity monotonicity**: for any entrywise nonnegative constraint matrix `A ≥ 0`, reduced
weights `θRed` on `idx`, and strictly positive full weights `θFull > 0`, the support pattern of
the reduced normal matrix is contained in that of the full normal matrix. -/
theorem supportPattern_ipmNormalMatrix_reducedColMatrix_subset {m n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) {idx : Finset n}
    (θRed : idx → ℝ) {θFull : n → ℝ} (hθFull : ∀ j, 0 < θFull j) :
    (ipmNormalMatrix (reducedColMatrix A idx) θRed).supportPattern ⊆
      (ipmNormalMatrix A θFull).supportPattern := by
  rw [ipmNormalMatrix_reducedColMatrix_eq]
  rintro ⟨i₁, i₂⟩ hmem
  rw [Matrix.mem_supportPattern_iff] at hmem ⊢
  rw [ipmNormalMatrix_eq_sum_vecMulVec, Matrix.sum_apply] at hmem ⊢
  have hex : ∃ j ∈ (Finset.univ : Finset n),
      zeroExtendFromSupport θRed j * (A i₁ j * A i₂ j) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hmem <| Finset.sum_eq_zero fun j hj ↦ by
      simpa [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul] using hall j hj
  obtain ⟨j₀, _, hj₀⟩ := hex
  have hA1 : 0 < A i₁ j₀ :=
    lt_of_le_of_ne (hA i₁ j₀) fun h ↦ hj₀ (by rw [← h, zero_mul, mul_zero])
  have hA2 : 0 < A i₂ j₀ :=
    lt_of_le_of_ne (hA i₂ j₀) fun h ↦ hj₀ (by rw [← h, mul_zero, mul_zero])
  have hpos : 0 < ∑ j : n, (θFull j • Matrix.vecMulVec (fun i ↦ A i j) (fun i ↦ A i j)) i₁ i₂ :=
    lt_of_lt_of_le (by
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      exact mul_pos (hθFull j₀) (mul_pos hA1 hA2))
      (Finset.single_le_sum (fun j _ ↦ by
        simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
        exact mul_nonneg (hθFull j).le (mul_nonneg (hA i₁ j) (hA i₂ j)))
        (Finset.mem_univ j₀))
  exact hpos.ne'

/-- Nonzero-count (`nnz`) monotonicity for the reduced normal equations matrix when `A ≥ 0` and
`θFull > 0`. -/
theorem nnz_ipmNormalMatrix_reducedColMatrix_le {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) {idx : Finset n}
    (θRed : idx → ℝ) {θFull : n → ℝ} (hθFull : ∀ j, 0 < θFull j) :
    (ipmNormalMatrix (reducedColMatrix A idx) θRed).nnz ≤
      (ipmNormalMatrix A θFull).nnz := by
  rw [Matrix.nnz_def, Matrix.nnz_def]
  exact Set.ncard_le_ncard
    (supportPattern_ipmNormalMatrix_reducedColMatrix_subset hA θRed hθFull) (Set.toFinite _)

/-- Entrywise nonnegativity of `otConstraintMatrix ι κ`. -/
theorem otConstraintMatrix_nonneg {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (r : ι ⊕ κ) (ji : κ × ι) : 0 ≤ otConstraintMatrix ι κ r ji := by
  cases r with
  | inl i => rw [otConstraintMatrix_inl]; split_ifs <;> norm_num
  | inr j => rw [otConstraintMatrix_inr]; split_ifs <;> norm_num

/-- Sparsity-pattern monotonicity specialized to `otConstraintMatrix ι κ`. -/
theorem supportPattern_ipmNormalMatrix_otConstraintMatrix_reduced_subset {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {idx : Finset (κ × ι)}
    (θRed : idx → ℝ) {θFull : κ × ι → ℝ} (hθFull : ∀ j, 0 < θFull j) :
    (ipmNormalMatrix (reducedColMatrix (otConstraintMatrix ι κ) idx) θRed).supportPattern ⊆
      (ipmNormalMatrix (otConstraintMatrix ι κ) θFull).supportPattern :=
  supportPattern_ipmNormalMatrix_reducedColMatrix_subset otConstraintMatrix_nonneg θRed hθFull

/-- Nonzero-count (`nnz`) monotonicity specialized to `otConstraintMatrix ι κ`. -/
theorem nnz_ipmNormalMatrix_otConstraintMatrix_reduced_le {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {idx : Finset (κ × ι)}
    (θRed : idx → ℝ) {θFull : κ × ι → ℝ} (hθFull : ∀ j, 0 < θFull j) :
    (ipmNormalMatrix (reducedColMatrix (otConstraintMatrix ι κ) idx) θRed).nnz ≤
      (ipmNormalMatrix (otConstraintMatrix ι κ) θFull).nnz :=
  nnz_ipmNormalMatrix_reducedColMatrix_le otConstraintMatrix_nonneg θRed hθFull

/-- Warm-start vector extension to `idx ∪ newVars` that retains `vRed` on `idx` and initializes
newly added variables to `√μ`. -/
noncomputable def warmStartExtend {n : Type*} [DecidableEq n] {idx newVars : Finset n}
    (vRed : idx → ℝ) (μ : ℝ) : ↥(idx ∪ newVars) → ℝ :=
  fun j ↦ if h : j.1 ∈ idx then vRed ⟨j.1, h⟩ else Real.sqrt μ

theorem warmStartExtend_def {n : Type*} [DecidableEq n] {idx newVars : Finset n}
    (vRed : idx → ℝ) (μ : ℝ) :
    warmStartExtend (newVars := newVars) vRed μ =
      fun j ↦ if h : j.1 ∈ idx then vRed ⟨j.1, h⟩ else Real.sqrt μ := rfl

theorem warmStartExtend_of_mem_left {n : Type*} [DecidableEq n] {idx newVars : Finset n}
    (vRed : idx → ℝ) (μ : ℝ) (j : ↥(idx ∪ newVars)) (hj : j.1 ∈ idx) :
    warmStartExtend vRed μ j = vRed ⟨j.1, hj⟩ :=
  dite_eq_left hj

theorem warmStartExtend_of_mem_right {n : Type*} [DecidableEq n] {idx newVars : Finset n}
    (hdisj : Disjoint idx newVars) (vRed : idx → ℝ) (μ : ℝ) (j : ↥(idx ∪ newVars))
    (hj : j.1 ∈ newVars) :
    warmStartExtend vRed μ j = Real.sqrt μ :=
  dite_eq_right (Finset.disjoint_right.mp hdisj hj)

/-- **Warm-start `√μ` complementarity invariance**: extending `(pRed, sRed)` from a nonempty
support `idx` to `idx ∪ newVars` (`Disjoint idx newVars`) by setting new primal and slack entries
to `√μ` (`0 ≤ μ`) preserves `reducedComplementarity` identically equal to `μ`. -/
theorem reducedComplementarity_warmStartExtend {n : Type*} [DecidableEq n]
    {idx newVars : Finset n} (hidx : idx.Nonempty) (hdisj : Disjoint idx newVars)
    {pRed sRed : idx → ℝ} {μ : ℝ} (hμ : 0 ≤ μ)
    (hcomp : reducedComplementarity pRed sRed = μ) :
    reducedComplementarity (warmStartExtend (newVars := newVars) pRed μ)
      (warmStartExtend (newVars := newVars) sRed μ) = μ := by
  have hcard_idx : (idx.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hidx.card_pos.ne'
  have hps : pRed ⬝ᵥ sRed = μ * (idx.card : ℝ) :=
    (div_eq_iff hcard_idx).mp hcomp
  have hdot : warmStartExtend (newVars := newVars) pRed μ ⬝ᵥ
      warmStartExtend (newVars := newVars) sRed μ =
        μ * ((idx ∪ newVars).card : ℝ) := by
    let g : n → ℝ := fun x ↦
      (if h : x ∈ idx then pRed ⟨x, h⟩ else Real.sqrt μ) *
        (if h : x ∈ idx then sRed ⟨x, h⟩ else Real.sqrt μ)
    have hsum_eq : warmStartExtend (newVars := newVars) pRed μ ⬝ᵥ
        warmStartExtend (newVars := newVars) sRed μ = ∑ x ∈ idx ∪ newVars, g x := by
      rw [dotProduct, ← (idx ∪ newVars).sum_coe_sort]
      rfl
    have hg_idx : ∑ x ∈ idx, g x = pRed ⬝ᵥ sRed := by
      rw [dotProduct, ← idx.sum_coe_sort]
      refine Finset.sum_congr rfl fun ⟨x, hx⟩ _ ↦ ?_
      simp [g, hx]
    have hg_new : ∑ x ∈ newVars, g x = μ * (newVars.card : ℝ) := by
      have hconst : ∀ x ∈ newVars, g x = μ := fun x hx ↦ by
        have hxnot : x ∉ idx := Finset.disjoint_right.mp hdisj hx
        simp [g, hxnot, Real.mul_self_sqrt hμ]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum_eq, Finset.sum_union hdisj, hg_idx, hg_new, hps, Finset.card_union_of_disjoint hdisj,
      Nat.cast_add, mul_add]
  have hcard_union : ((idx ∪ newVars).card : ℝ) ≠ 0 := by
    rw [Finset.card_union_of_disjoint hdisj]
    exact Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by have := hidx.card_pos; omega)).ne'
  rw [reducedComplementarity_def, hdot, mul_div_cancel_right₀ μ hcard_union]

/-- Relative primal–dual stopping indicator
`max (‖r₁‖ / (1 + ‖f‖)) (max (‖r₂Red‖ / (1 + ‖cRed‖)) μ)` for the sparse IPM on support `idx`. -/
noncomputable def sparseIPMStopIndicator {m n : Type*} [Fintype m]
    (A : Matrix m n ℝ) (f : m → ℝ) (c : n → ℝ) (idx : Finset n)
    (pRed : idx → ℝ) (y : m → ℝ) (sRed : idx → ℝ) : ℝ :=
  max (‖ipmResidual1 (reducedColMatrix A idx) f pRed‖ / (1 + ‖f‖))
    (max (‖ipmResidual2 (reducedColMatrix A idx) (restrictToSupport c idx) y sRed‖ /
        (1 + ‖restrictToSupport c idx‖))
      (reducedComplementarity pRed sRed))

theorem sparseIPMStopIndicator_def {m n : Type*} [Fintype m]
    (A : Matrix m n ℝ) (f : m → ℝ) (c : n → ℝ) (idx : Finset n)
    (pRed : idx → ℝ) (y : m → ℝ) (sRed : idx → ℝ) :
    sparseIPMStopIndicator A f c idx pRed y sRed =
      max (‖ipmResidual1 (reducedColMatrix A idx) f pRed‖ / (1 + ‖f‖))
        (max (‖ipmResidual2 (reducedColMatrix A idx) (restrictToSupport c idx) y sRed‖ /
            (1 + ‖restrictToSupport c idx‖))
          (reducedComplementarity pRed sRed)) := rfl

/-- Nonnegativity of `sparseIPMStopIndicator`. -/
theorem sparseIPMStopIndicator_nonneg {m n : Type*} [Fintype m]
    (A : Matrix m n ℝ) (f : m → ℝ) (c : n → ℝ) (idx : Finset n)
    (pRed : idx → ℝ) (y : m → ℝ) (sRed : idx → ℝ) :
    0 ≤ sparseIPMStopIndicator A f c idx pRed y sRed :=
  le_max_of_le_left (div_nonneg (norm_nonneg _) (by positivity))

/-- Tolerance extraction from `sparseIPMStopIndicator ≤ tol`. -/
theorem residuals_le_of_sparseIPMStopIndicator_le {m n : Type*} [Fintype m]
    {A : Matrix m n ℝ} {f : m → ℝ} {c : n → ℝ} {idx : Finset n}
    {pRed : idx → ℝ} {y : m → ℝ} {sRed : idx → ℝ} {tol : ℝ}
    (hstop : sparseIPMStopIndicator A f c idx pRed y sRed ≤ tol) :
    ‖ipmResidual1 (reducedColMatrix A idx) f pRed‖ ≤ tol * (1 + ‖f‖) ∧
      ‖ipmResidual2 (reducedColMatrix A idx) (restrictToSupport c idx) y sRed‖ ≤
        tol * (1 + ‖restrictToSupport c idx‖) ∧
      reducedComplementarity pRed sRed ≤ tol := by
  rw [sparseIPMStopIndicator_def, max_le_iff, max_le_iff] at hstop
  exact ⟨(div_le_iff₀ (by positivity)).mp hstop.1,
    (div_le_iff₀ (by positivity)).mp hstop.2.1, hstop.2.2⟩

/-- Dual optimality certificate when `sparseIPMStopIndicator ≤ 0` on nonempty `idx` with
`pRed ≥ 0`, `sRed ≥ 0`, and all reduced costs outside `idx` are nonnegative. -/
theorem isDualOptimal_of_stop {m n : Type*} [Fintype m]
    {A : Matrix m n ℝ} {f : m → ℝ} {c : n → ℝ} {idx : Finset n}
    (hidx : idx.Nonempty) {pRed : idx → ℝ} (hp : ∀ j, 0 ≤ pRed j) {y : m → ℝ}
    {sRed : idx → ℝ} (hs : ∀ j, 0 ≤ sRed j)
    (hstop : sparseIPMStopIndicator A f c idx pRed y sRed ≤ 0)
    (hout : ∀ j ∉ idx, 0 ≤ LinearProgramming.dualSlack A c y j) :
    LinearProgramming.IsDualOptimal A f c y := by
  classical
  obtain ⟨hr1, hr2, hmu⟩ := residuals_le_of_sparseIPMStopIndicator_le hstop
  rw [zero_mul] at hr1 hr2
  have hr1_eq := ipmResidual1_eq_zero_iff.mp (norm_le_zero_iff.mp hr1)
  have hr2_eq := ipmResidual2_eq_zero_iff.mp (norm_le_zero_iff.mp hr2)
  have hmu_eq : reducedComplementarity pRed sRed = 0 :=
    le_antisymm hmu (reducedComplementarity_nonneg hp hs)
  have hcs_idx : ∀ j : idx, pRed j * sRed j = 0 :=
    (reducedComplementarity_eq_zero_iff hidx hp hs).mp hmu_eq
  have hprim_red : LinearProgramming.IsPrimalFeasible (reducedColMatrix A idx) f pRed :=
    ⟨hr1_eq, hp⟩
  have hdual_red : LinearProgramming.IsDualFeasible (reducedColMatrix A idx)
      (restrictToSupport c idx) y := by
    rw [LinearProgramming.isDualFeasible_iff_dualSlack_nonneg, hr2_eq]
    exact hs
  have hopt_red : LinearProgramming.IsDualOptimal (reducedColMatrix A idx) f
      (restrictToSupport c idx) y :=
    LinearProgramming.isDualOptimal_of_complementary_slackness hprim_red hdual_red fun j ↦ by
      rw [hr2_eq, mul_comm]; exact hcs_idx j
  have hdual : LinearProgramming.IsDualFeasible A c y := by
    rw [LinearProgramming.isDualFeasible_iff_dualSlack_nonneg]
    intro j
    by_cases hj : j ∈ idx
    · have hsub := congrFun hr2_eq ⟨j, hj⟩
      have heq : LinearProgramming.dualSlack A c y j = sRed ⟨j, hj⟩ := by
        simpa [LinearProgramming.dualSlack_apply, transpose_reducedColMatrix_mulVec] using hsub
      rw [heq]; exact hs ⟨j, hj⟩
    · exact hout j hj
  refine ⟨hdual, fun y' hy' ↦ hopt_red.dotProduct_le ?_⟩
  rw [LinearProgramming.isDualFeasible_iff]
  intro j
  rw [transpose_reducedColMatrix_mulVec, restrictToSupport_apply, restrictToSupport_apply]
  exact hy'.le j.1

/-- **Post-termination optimality reconstruction**: when `sparseIPMStopIndicator ≤ 0` on a nonempty
support `idx` with `pRed ≥ 0`, `sRed ≥ 0`, and the reconstructed full dual slack
`LinearProgramming.dualSlack A c y = c - Aᵀ *ᵥ y` has no negative components outside `idx`,
`zeroExtendFromSupport pRed` is primal optimal and `y` is dual optimal for the full LP. -/
theorem isPrimalOptimal_and_isDualOptimal_of_stop {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} {f : m → ℝ} {c : n → ℝ} {idx : Finset n}
    (hidx : idx.Nonempty) {pRed : idx → ℝ} (hp : ∀ j, 0 ≤ pRed j) {y : m → ℝ}
    {sRed : idx → ℝ} (hs : ∀ j, 0 ≤ sRed j)
    (hstop : sparseIPMStopIndicator A f c idx pRed y sRed ≤ 0)
    (hout : ∀ j ∉ idx, 0 ≤ LinearProgramming.dualSlack A c y j) :
    LinearProgramming.IsPrimalOptimal A f c (zeroExtendFromSupport pRed) ∧
      LinearProgramming.IsDualOptimal A f c y := by
  have hdual_opt := isDualOptimal_of_stop hidx hp hs hstop hout
  obtain ⟨hr1, hr2, hmu⟩ := residuals_le_of_sparseIPMStopIndicator_le hstop
  rw [zero_mul] at hr1 hr2
  have hr1_eq := ipmResidual1_eq_zero_iff.mp (norm_le_zero_iff.mp hr1)
  have hr2_eq := ipmResidual2_eq_zero_iff.mp (norm_le_zero_iff.mp hr2)
  have hcs_idx : ∀ j : idx, pRed j * sRed j = 0 :=
    (reducedComplementarity_eq_zero_iff hidx hp hs).mp
      (le_antisymm hmu (reducedComplementarity_nonneg hp hs))
  have hprim : LinearProgramming.IsPrimalFeasible A f (zeroExtendFromSupport pRed) := by
    rw [LinearProgramming.isPrimalFeasible_iff,
      ← reducedColMatrix_mulVec_eq_mulVec_zeroExtendFromSupport]
    exact ⟨hr1_eq, zeroExtendFromSupport_nonneg hp⟩
  refine ⟨LinearProgramming.isPrimalOptimal_of_complementary_slackness hprim
    hdual_opt.isDualFeasible fun j ↦ ?_, hdual_opt⟩
  by_cases hj : j ∈ idx
  · have hsub := congrFun hr2_eq ⟨j, hj⟩
    have hslack : LinearProgramming.dualSlack A c y j = sRed ⟨j, hj⟩ := by
      simpa [LinearProgramming.dualSlack_apply, transpose_reducedColMatrix_mulVec] using hsub
    rw [hslack, zeroExtendFromSupport_of_mem pRed hj, mul_comm]
    exact hcs_idx ⟨j, hj⟩
  · rw [zeroExtendFromSupport_of_notMem pRed hj, mul_zero]

/-- Primal optimality projection of `isPrimalOptimal_and_isDualOptimal_of_stop`. -/
theorem isPrimalOptimal_zeroExtendFromSupport_of_stop {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} {f : m → ℝ} {c : n → ℝ} {idx : Finset n}
    (hidx : idx.Nonempty) {pRed : idx → ℝ} (hp : ∀ j, 0 ≤ pRed j) {y : m → ℝ}
    {sRed : idx → ℝ} (hs : ∀ j, 0 ≤ sRed j)
    (hstop : sparseIPMStopIndicator A f c idx pRed y sRed ≤ 0)
    (hout : ∀ j ∉ idx, 0 ≤ LinearProgramming.dualSlack A c y j) :
    LinearProgramming.IsPrimalOptimal A f c (zeroExtendFromSupport pRed) :=
  (isPrimalOptimal_and_isDualOptimal_of_stop hidx hp hs hstop hout).1

/-- Optimal Kantorovich coupling reconstruction when `sparseIPMStopIndicator ≤ 0` on a nonempty
support `idx` for `otConstraintMatrix ι κ` and no negative reduced costs remain outside `idx`. -/
theorem isOptimalCoupling_of_stop {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {a : ι → ℝ} {b : κ → ℝ} {C : Matrix ι κ ℝ}
    {idx : Finset (κ × ι)} (hidx : idx.Nonempty) {pRed : idx → ℝ} (hp : ∀ j, 0 ≤ pRed j)
    {y : ι ⊕ κ → ℝ} {sRed : idx → ℝ} (hs : ∀ j, 0 ≤ sRed j)
    (hstop : sparseIPMStopIndicator (otConstraintMatrix ι κ) (otRhsVec a b) C.vec idx
      pRed y sRed ≤ 0)
    (hout : ∀ j ∉ idx, 0 ≤ LinearProgramming.dualSlack (otConstraintMatrix ι κ) C.vec y j) :
    IsOptimalCoupling a b C (Matrix.of fun i j ↦ zeroExtendFromSupport pRed (j, i)) := by
  rw [isOptimalCoupling_iff_isPrimalOptimal]
  exact isPrimalOptimal_zeroExtendFromSupport_of_stop hidx hp hs hstop hout

end SparseIPM

/-! ### Pricing method, 1-indexed column-major node maps, and source discrepancy counterexample -/

section PricingMethod

/-- Exact reduced cost formula for the discrete Kantorovich optimal transport LP: for edge
`ji : κ × ι`, `(c - Aᵀ y) ji = C ji.2 ji.1 - y (.inl ji.2) - y (.inr ji.1)`. -/
@[grind =] theorem dualSlack_otConstraintMatrix_apply {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (C : Matrix ι κ ℝ) (y : ι ⊕ κ → ℝ) (ji : κ × ι) :
    LinearProgramming.dualSlack (otConstraintMatrix ι κ) C.vec y ji =
      C ji.2 ji.1 - y (Sum.inl ji.2) - y (Sum.inr ji.1) := by
  rw [LinearProgramming.dualSlack_apply, transpose_otConstraintMatrix_mulVec_apply, Matrix.vec,
    sub_add_eq_sub_sub]

/-- Pairwise form of `dualSlack_otConstraintMatrix_apply` at `(j, i) : κ × ι`. -/
theorem dualSlack_otConstraintMatrix_mk {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (C : Matrix ι κ ℝ) (y : ι ⊕ κ → ℝ) (j : κ) (i : ι) :
    LinearProgramming.dualSlack (otConstraintMatrix ι κ) C.vec y (j, i) =
      C i j - y (Sum.inl i) - y (Sum.inr j) :=
  dualSlack_otConstraintMatrix_apply C y (j, i)

/-- `1`-indexed source node `k_{1j} ∈ {1, ..., m}` of column-major edge `j`. -/
def pricingSource1Idx (m j : ℕ) : ℕ :=
  if j % m = 0 then m else j % m

theorem pricingSource1Idx_def (m j : ℕ) :
    pricingSource1Idx m j = if j % m = 0 then m else j % m := rfl

/-- `1`-indexed destination (sink) node `k_{2j} = (j + m - 1) / m` of column-major edge `j`. -/
def pricingSink1Idx (m j : ℕ) : ℕ :=
  (j + m - 1) / m

theorem pricingSink1Idx_def (m j : ℕ) :
    pricingSink1Idx m j = (j + m - 1) / m := rfl

/-- Exact equivalence between `pricingSink1Idx m j` and the real ceiling `⌈(j : ℝ) / (m : ℝ)⌉₊`
for `0 < m`. -/
theorem pricingSink1Idx_eq_natCeil {m : ℕ} (hm : 0 < m) (j : ℕ) :
    pricingSink1Idx m j = ⌈(j : ℝ) / (m : ℝ)⌉₊ := by
  rw [pricingSink1Idx_def]
  rcases eq_or_ne j 0 with rfl | hj
  · have h0 : (0 + m - 1) / m = 0 := Nat.div_eq_of_lt (by omega)
    rw [h0]
    simp
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hrewrite : j + m - 1 = (j - 1) + m := by omega
    rw [hrewrite, Nat.add_div_right (j - 1) hm]
    symm
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _)]
    constructor
    · change (((j - 1) / m : ℕ) : ℝ) < (j : ℝ) / (m : ℝ)
      rw [lt_div_iff₀ hm_pos, ← Nat.cast_mul]
      exact Nat.cast_lt.mpr (by have := Nat.div_mul_le_self (j - 1) m; omega)
    · rw [div_le_iff₀ hm_pos, ← Nat.cast_mul]
      refine Nat.cast_le.mpr ?_
      have hlt := Nat.mod_lt (j - 1) hm
      have hdiv := Nat.div_add_mod (j - 1) m
      calc
        j = m * ((j - 1) / m) + (j - 1) % m + 1 := by omega
        _ ≤ m * ((j - 1) / m) + m := by omega
        _ = ((j - 1) / m + 1) * m := by ring

/-- For `0 < m` and `1 ≤ j`, `pricingSource1Idx m j - 1 = (j - 1) % m`. -/
theorem pricingSource1Idx_sub_one_eq_mod {m j : ℕ} (hm : 0 < m) (hj : 1 ≤ j) :
    pricingSource1Idx m j - 1 = (j - 1) % m := by
  rw [pricingSource1Idx_def]
  have hdiv := Nat.div_add_mod j m
  have hmod_lt := Nat.mod_lt j hm
  split_ifs with hmod0
  · have hq_ne : j / m ≠ 0 := by
      intro hq0
      rw [hq0, hmod0] at hdiv
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hq_ne
    have hmul : m * (k + 1) = m * k + m := by ring
    have hj_sub : j - 1 = (m - 1) + m * k := by
      rw [hk, hmod0, Nat.add_zero, hmul] at hdiv
      omega
    rw [hj_sub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.sub_lt hm zero_lt_one)]
  · have hr_pos : 1 ≤ j % m := Nat.pos_of_ne_zero hmod0
    have hj_sub : j - 1 = (j % m - 1) + m * (j / m) := by omega
    rw [hj_sub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ((Nat.sub_le _ 1).trans_lt hmod_lt)]

/-- Range bounds `1 ≤ pricingSource1Idx m j` and `pricingSource1Idx m j ≤ m` when `0 < m`. -/
theorem pricingSource1Idx_bounds {m : ℕ} (hm : 0 < m) (j : ℕ) :
    1 ≤ pricingSource1Idx m j ∧ pricingSource1Idx m j ≤ m := by
  rw [pricingSource1Idx_def]
  split_ifs with h
  · omega
  · exact ⟨Nat.pos_of_ne_zero h, (Nat.mod_lt j hm).le⟩

/-- For `0 < m` and `1 ≤ j`, `pricingSink1Idx m j - 1 = (j - 1) / m`. -/
theorem pricingSink1Idx_sub_one_eq_div {m j : ℕ} (hm : 0 < m) (hj : 1 ≤ j) :
    pricingSink1Idx m j - 1 = (j - 1) / m := by
  rw [pricingSink1Idx_def, show j + m - 1 = (j - 1) + m by omega, Nat.add_div_right (j - 1) hm]
  rfl

/-- Range bounds `1 ≤ pricingSink1Idx m j` and `pricingSink1Idx m j ≤ n` when `0 < m`, `1 ≤ j`,
and `j ≤ m * n`. -/
theorem pricingSink1Idx_bounds {m n j : ℕ} (hm : 0 < m) (hj1 : 1 ≤ j) (hjn : j ≤ m * n) :
    1 ≤ pricingSink1Idx m j ∧ pricingSink1Idx m j ≤ n := by
  rw [pricingSink1Idx_def, show j + m - 1 = (j - 1) + m by omega, Nat.add_div_right (j - 1) hm]
  have hlt : (j - 1) / m < n :=
    (Nat.div_lt_iff_lt_mul hm).mpr (by rw [Nat.mul_comm]; omega)
  exact ⟨Nat.le_add_left 1 _, hlt⟩

/-- Column-major equivalence between `(j, i) : Fin n × Fin m` (the index type of `C.vec` for
`C : Matrix (Fin m) (Fin n) ℝ`) and flat `0`-based indices `Fin (m * n)`, sending `(j, i)` to
`i.val + j.val * m`. -/
def otColMajorEquiv (m n : ℕ) : Fin n × Fin m ≃ Fin (m * n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n m))

theorem otColMajorEquiv_def (m n : ℕ) :
    otColMajorEquiv m n = finProdFinEquiv.trans (finCongr (Nat.mul_comm n m)) := rfl

@[simp, grind =] theorem otColMajorEquiv_apply_val {m n : ℕ} (ji : Fin n × Fin m) :
    (otColMajorEquiv m n ji).val = ji.2.val + ji.1.val * m := by
  simp [otColMajorEquiv_def, Nat.mul_comm]

@[simp, grind =] theorem otColMajorEquiv_symm_fst_val {m n : ℕ} (k : Fin (m * n)) :
    ((otColMajorEquiv m n).symm k).1.val = k.val / m := by
  simp [otColMajorEquiv_def, Fin.divNat]

@[simp, grind =] theorem otColMajorEquiv_symm_snd_val {m n : ℕ} (k : Fin (m * n)) :
    ((otColMajorEquiv m n).symm k).2.val = k.val % m := by
  simp [otColMajorEquiv_def, Fin.modNat]

/-- **Repaired flat-vector pricing identity**: for `0 < m`, `0 < n`, flat cost vector
`cFlat = C.vec ∘ (otColMajorEquiv m n).symm`, flat dual vector `yFlat : Fin (m + n) → ℝ`
identified with `Fin m ⊕ Fin n → ℝ` via `finSumFinEquiv`, and any `1`-indexed edge
`j ∈ {1, ..., m * n}`, the `(j - 1)`-th flat reduced cost equals
`cFlat (j - 1) - yFlat (k₁ - 1) - yFlat (m + k₂ - 1)` where `k₁ = pricingSource1Idx m j` and
`k₂ = pricingSink1Idx m j`. -/
theorem otFlatReducedCost_eq {m n : ℕ} (hm : 0 < m) (C : Matrix (Fin m) (Fin n) ℝ)
    (yFlat : Fin (m + n) → ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ m * n) :
    let idx0 : Fin (m * n) := ⟨j - 1, by omega⟩
    let cFlat : Fin (m * n) → ℝ := C.vec ∘ (otColMajorEquiv m n).symm
    let k₁ := pricingSource1Idx m j
    let k₂ := pricingSink1Idx m j
    have hk₁ := pricingSource1Idx_bounds hm j
    have hk₂ := pricingSink1Idx_bounds hm hj1 hjn
    (LinearProgramming.dualSlack (otConstraintMatrix (Fin m) (Fin n)) C.vec
        (yFlat ∘ finSumFinEquiv) ∘ (otColMajorEquiv m n).symm) idx0 =
      cFlat idx0 - yFlat ⟨k₁ - 1, by omega⟩ - yFlat ⟨m + k₂ - 1, by omega⟩ := by
  intro idx0 cFlat k₁ k₂ hk₁ hk₂
  simp only [Function.comp_apply, dualSlack_otConstraintMatrix_apply, cFlat]
  have h1 : finSumFinEquiv (Sum.inl ((otColMajorEquiv m n).symm idx0).2) =
      (⟨k₁ - 1, by omega⟩ : Fin (m + n)) := by
    apply Fin.ext
    simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, otColMajorEquiv_symm_snd_val, idx0, k₁]
    exact (pricingSource1Idx_sub_one_eq_mod hm hj1).symm
  have h2 : finSumFinEquiv (Sum.inr ((otColMajorEquiv m n).symm idx0).1) =
      (⟨m + k₂ - 1, by omega⟩ : Fin (m + n)) := by
    apply Fin.ext
    simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, otColMajorEquiv_symm_fst_val, idx0, k₂]
    have hdiv := pricingSink1Idx_sub_one_eq_div hm hj1
    omega
  rw [h1, h2]
  rfl

/-- **Counterexample to the unshifted sink index in flat pricing**: on `m = n = 2`, there exist
strictly positive balanced marginals `a, b : Fin 2 → ℝ`, a strictly positive cost matrix `C`, a
strictly positive coupling `P ∈ couplingRegion a b`, and a dual vector `yFlat : Fin 4 → ℝ` such
that `(P.vec, yFlat ∘ finSumFinEquiv, s)` lies on the interior-point central path (`μ = 1 / 2`),
yet at `j = 1` (`k₁ = 1`, `k₂ = 1`) the true reduced cost `(c - Aᵀ y)_1 = 1` differs strictly
from the unshifted expression `c_1 - y_{k₁} - y_{k₂} = 2`. -/
theorem otFlatPricing_unshifted_counterexample :
    ∃ (a b : Fin 2 → ℝ) (C P : Matrix (Fin 2) (Fin 2) ℝ) (yFlat : Fin 4 → ℝ),
      (∀ i, 0 < a i) ∧ (∀ j, 0 < b j) ∧ ∑ i, a i = ∑ j, b j ∧
      (∀ i j, 0 ≤ C i j) ∧ P ∈ couplingRegion a b ∧
      LinearProgramming.IsCentralPathPoint (otConstraintMatrix (Fin 2) (Fin 2))
        (otRhsVec a b) C.vec (1 / 2) P.vec (yFlat ∘ finSumFinEquiv)
        (LinearProgramming.dualSlack (otConstraintMatrix (Fin 2) (Fin 2)) C.vec
          (yFlat ∘ finSumFinEquiv)) ∧
      let idx0 : Fin (2 * 2) := ⟨1 - 1, by decide⟩
      let cFlat : Fin (2 * 2) → ℝ := C.vec ∘ (otColMajorEquiv 2 2).symm
      let k₁ := pricingSource1Idx 2 1
      let k₂ := pricingSink1Idx 2 1
      (LinearProgramming.dualSlack (otConstraintMatrix (Fin 2) (Fin 2)) C.vec
          (yFlat ∘ finSumFinEquiv) ∘ (otColMajorEquiv 2 2).symm) idx0 ≠
        cFlat idx0 - yFlat ⟨k₁ - 1, by decide⟩ - yFlat ⟨k₂ - 1, by decide⟩ := by
  let a : Fin 2 → ℝ := fun _ ↦ 1
  let b : Fin 2 → ℝ := fun _ ↦ 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 2
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2
  let yFlat : Fin 4 → ℝ := ![0, 0, 1, 1]
  let y : Fin 2 ⊕ Fin 2 → ℝ := yFlat ∘ finSumFinEquiv
  have hP : P ∈ couplingRegion a b := by
    rw [mem_couplingRegion_iff_sum]
    refine ⟨fun _ _ ↦ by norm_num [P], fun i ↦ ?_, fun j ↦ ?_⟩ <;> simp [P, a, b]
  have hy_inl : ∀ i : Fin 2, y (Sum.inl i) = 0 := by
    intro i; fin_cases i <;> rfl
  have hy_inr : ∀ j : Fin 2, y (Sum.inr j) = 1 := by
    intro j; fin_cases j <;> rfl
  have hslack : ∀ ji : Fin 2 × Fin 2,
      LinearProgramming.dualSlack (otConstraintMatrix (Fin 2) (Fin 2)) C.vec y ji = 1 := by
    rintro ⟨j, i⟩
    rw [dualSlack_otConstraintMatrix_apply, hy_inl i, hy_inr j]
    norm_num [C]
  have hcp : LinearProgramming.IsCentralPathPoint (otConstraintMatrix (Fin 2) (Fin 2))
      (otRhsVec a b) C.vec (1 / 2) P.vec y
      (LinearProgramming.dualSlack (otConstraintMatrix (Fin 2) (Fin 2)) C.vec y) := by
    rw [LinearProgramming.isCentralPathPoint_iff]
    refine ⟨(mem_couplingRegion_iff_isPrimalFeasible.mp hP).mulVec_eq,
      LinearProgramming.transpose_mulVec_add_dualSlack _ _ _,
      fun ⟨j, i⟩ ↦ by norm_num [P, Matrix.vec],
      fun ji ↦ by rw [hslack ji]; exact zero_lt_one,
      fun ⟨j, i⟩ ↦ by rw [hslack (j, i)]; norm_num [P, Matrix.vec]⟩
  refine ⟨a, b, C, P, yFlat, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, rfl,
    fun _ _ ↦ by norm_num [C], hP, hcp, ?_⟩
  change LinearProgramming.dualSlack (otConstraintMatrix (Fin 2) (Fin 2)) C.vec y
      ((otColMajorEquiv 2 2).symm ⟨0, by decide⟩) ≠
    C.vec ((otColMajorEquiv 2 2).symm ⟨0, by decide⟩) - yFlat 0 - yFlat 0
  rw [hslack]
  norm_num [C, Matrix.vec, yFlat]

/-- Cost-threshold heuristic pricing candidate set `{j | c j < cMax}`. -/
def heuristicPricingSet {n : Type*} (c : n → ℝ) (cMax : ℝ) : Set n := {j | c j < cMax}
theorem heuristicPricingSet_def {n : Type*} (c : n → ℝ) (cMax : ℝ) :
    heuristicPricingSet c cMax = {j | c j < cMax} := rfl
@[simp, grind =] theorem mem_heuristicPricingSet_iff {n : Type*} {c : n → ℝ} {cMax : ℝ} {j : n} :
    j ∈ heuristicPricingSet c cMax ↔ c j < cMax := Iff.rfl
theorem heuristicPricingSet_mono {n : Type*} (c : n → ℝ) {cMax₁ cMax₂ : ℝ} (h : cMax₁ ≤ cMax₂) :
    heuristicPricingSet c cMax₁ ⊆ heuristicPricingSet c cMax₂ := fun _ hj ↦ lt_of_lt_of_le hj h
theorem heuristicPricingSet_eq_empty_of_forall_le {n : Type*} {c : n → ℝ} {cMax : ℝ}
    (h : ∀ j, cMax ≤ c j) : heuristicPricingSet c cMax = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun j hj ↦ not_lt_of_ge (h j) hj

end PricingMethod

/-! ### Block structure of the optimal transport normal equations matrix -/

section NormalBlockStructure

/-- Upper-left diagonal block `M = diag(V *ᵥ onesVec κ)` of the optimal transport normal equations
matrix, whose `i`-th diagonal entry is the `i`-th row sum of `V`. -/
def otDiagM {ι κ : Type*} [Fintype κ] [DecidableEq ι] (V : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (V *ᵥ onesVec κ)
theorem otDiagM_def {ι κ : Type*} [Fintype κ] [DecidableEq ι] (V : Matrix ι κ ℝ) :
    otDiagM V = Matrix.diagonal (V *ᵥ onesVec κ) := rfl
@[simp, grind =] theorem otDiagM_apply_self {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (V : Matrix ι κ ℝ) (i : ι) : otDiagM V i i = ∑ j : κ, V i j := by
  rw [otDiagM_def, Matrix.diagonal_apply_eq, mulVec_onesVec]
@[simp, grind =] theorem otDiagM_apply_of_ne {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (V : Matrix ι κ ℝ) {i i' : ι} (h : i ≠ i') : otDiagM V i i' = 0 := by
  rw [otDiagM_def, Matrix.diagonal_apply_ne _ h]
theorem otDiagM_apply {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (V : Matrix ι κ ℝ) (i i' : ι) :
    otDiagM V i i' = if i = i' then ∑ j : κ, V i j else 0 := by
  by_cases h : i = i'; · subst h; simp
  · simp [h]
theorem isDiag_otDiagM {ι κ : Type*} [Fintype κ] [DecidableEq ι] (V : Matrix ι κ ℝ) :
    (otDiagM V).IsDiag := Matrix.isDiag_diagonal _
@[simp] theorem transpose_otDiagM {ι κ : Type*} [Fintype κ] [DecidableEq ι] (V : Matrix ι κ ℝ) :
    (otDiagM V)ᵀ = otDiagM V := Matrix.diagonal_transpose _

/-- Lower-right diagonal block `N = diag(Vᵀ *ᵥ onesVec ι)` of the optimal transport normal
equations matrix, whose `j`-th diagonal entry is the `j`-th column sum of `V`. -/
def otDiagN {ι κ : Type*} [Fintype ι] [DecidableEq κ] (V : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  Matrix.diagonal (Vᵀ *ᵥ onesVec ι)
theorem otDiagN_def {ι κ : Type*} [Fintype ι] [DecidableEq κ] (V : Matrix ι κ ℝ) :
    otDiagN V = Matrix.diagonal (Vᵀ *ᵥ onesVec ι) := rfl
@[simp, grind =] theorem otDiagN_apply_self {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (V : Matrix ι κ ℝ) (j : κ) : otDiagN V j j = ∑ i : ι, V i j := by
  rw [otDiagN_def, Matrix.diagonal_apply_eq, transpose_mulVec_onesVec]
@[simp, grind =] theorem otDiagN_apply_of_ne {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (V : Matrix ι κ ℝ) {j j' : κ} (h : j ≠ j') : otDiagN V j j' = 0 := by
  rw [otDiagN_def, Matrix.diagonal_apply_ne _ h]
theorem otDiagN_apply {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (V : Matrix ι κ ℝ) (j j' : κ) :
    otDiagN V j j' = if j = j' then ∑ i : ι, V i j else 0 := by
  by_cases h : j = j'; · subst h; simp
  · simp [h]
theorem isDiag_otDiagN {ι κ : Type*} [Fintype ι] [DecidableEq κ] (V : Matrix ι κ ℝ) :
    (otDiagN V).IsDiag := Matrix.isDiag_diagonal _
@[simp] theorem transpose_otDiagN {ι κ : Type*} [Fintype ι] [DecidableEq κ] (V : Matrix ι κ ℝ) :
    (otDiagN V)ᵀ = otDiagN V := Matrix.diagonal_transpose _
@[simp] theorem otDiagM_transpose {ι κ : Type*} [Fintype ι] [DecidableEq κ] (V : Matrix ι κ ℝ) :
    otDiagM Vᵀ = otDiagN V := rfl
@[simp] theorem otDiagN_transpose {ι κ : Type*} [Fintype κ] [DecidableEq ι] (V : Matrix ι κ ℝ) :
    otDiagN Vᵀ = otDiagM V := by rw [otDiagN_def, Matrix.transpose_transpose, otDiagM_def]

/-- Symmetric `2 × 2` block representation `[otDiagM V, V; Vᵀ, otDiagN V]` of the optimal transport
normal equations matrix on `ι ⊕ κ`. -/
def otNormalBlockMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (V : Matrix ι κ ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks (otDiagM V) V Vᵀ (otDiagN V)
theorem otNormalBlockMatrix_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (V : Matrix ι κ ℝ) :
    otNormalBlockMatrix V = Matrix.fromBlocks (otDiagM V) V Vᵀ (otDiagN V) := rfl
@[simp, grind =] theorem otNormalBlockMatrix_inl_inl {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (V : Matrix ι κ ℝ) (i i' : ι) :
    otNormalBlockMatrix V (Sum.inl i) (Sum.inl i') = otDiagM V i i' := rfl
@[simp, grind =] theorem otNormalBlockMatrix_inl_inr {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (V : Matrix ι κ ℝ) (i : ι) (j : κ) :
    otNormalBlockMatrix V (Sum.inl i) (Sum.inr j) = V i j := rfl
@[simp, grind =] theorem otNormalBlockMatrix_inr_inl {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (V : Matrix ι κ ℝ) (j : κ) (i : ι) :
    otNormalBlockMatrix V (Sum.inr j) (Sum.inl i) = V i j := rfl
@[simp, grind =] theorem otNormalBlockMatrix_inr_inr {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (V : Matrix ι κ ℝ) (j j' : κ) :
    otNormalBlockMatrix V (Sum.inr j) (Sum.inr j') = otDiagN V j j' := rfl

/-- Symmetry of `otNormalBlockMatrix V`. -/
theorem isSymm_otNormalBlockMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (V : Matrix ι κ ℝ) :
    (otNormalBlockMatrix V).IsSymm := by
  rw [Matrix.IsSymm, otNormalBlockMatrix_def, Matrix.fromBlocks_transpose, transpose_otDiagM,
    transpose_otDiagN, Matrix.transpose_transpose]

private lemma ipmNormalMatrix_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (θ : n → ℝ) (r c : m) :
    ipmNormalMatrix A θ r c = ∑ p : n, θ p * A r p * A c p := by
  rw [ipmNormalMatrix_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring

/-- **Block structure of the optimal transport normal equations matrix**: for `θ = V.vec`,
`ipmNormalMatrix (otConstraintMatrix ι κ) V.vec = otNormalBlockMatrix V`. -/
theorem ipmNormalMatrix_otConstraintMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (V : Matrix ι κ ℝ) :
    ipmNormalMatrix (otConstraintMatrix ι κ) V.vec = otNormalBlockMatrix V := by
  ext (i | j) (i' | j')
  · rw [ipmNormalMatrix_apply, Fintype.sum_prod_type]
    by_cases h : i = i'
    · subst h; rw [otNormalBlockMatrix_inl_inl, otDiagM_apply_self]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [Matrix.vec]
      · intro l _ hl; simp [Ne.symm hl]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · rw [otNormalBlockMatrix_inl_inl, otDiagM_apply_of_ne V h]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hil : i = l; · subst hil; simp [Ne.symm h]
      · simp [hil]
  · rw [ipmNormalMatrix_apply, Fintype.sum_prod_type, otNormalBlockMatrix_inl_inr,
      Finset.sum_eq_single j']
    · rw [Finset.sum_eq_single i]
      · simp [Matrix.vec]
      · intro l _ hl; simp [Ne.symm hl]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · intro k _ hk; exact Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hk]
    · intro hj; exact False.elim (hj (Finset.mem_univ j'))
  · rw [ipmNormalMatrix_apply, Fintype.sum_prod_type, otNormalBlockMatrix_inr_inl,
      Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i']
      · simp [Matrix.vec]
      · intro l _ hl; simp [Ne.symm hl]
      · intro hi; exact False.elim (hi (Finset.mem_univ i'))
    · intro k _ hk; exact Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hk]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · rw [ipmNormalMatrix_apply, Fintype.sum_prod_type]
    by_cases h : j = j'
    · subst h; rw [otNormalBlockMatrix_inr_inr, otDiagN_apply_self, Finset.sum_eq_single j]
      · exact Finset.sum_congr rfl fun l _ ↦ by simp [Matrix.vec]
      · intro k _ hk; exact Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hk]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    · rw [otNormalBlockMatrix_inr_inr, otDiagN_apply_of_ne V h]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hjk : j = k; · subst hjk; simp [Ne.symm h]
      · simp [hjk]

/-- Unfolded matrix-product form of `ipmNormalMatrix_otConstraintMatrix`. -/
theorem otConstraintMatrix_mul_diagonal_vec_mul_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (V : Matrix ι κ ℝ) :
    otConstraintMatrix ι κ * Matrix.diagonal V.vec * (otConstraintMatrix ι κ)ᵀ =
      Matrix.fromBlocks (otDiagM V) V Vᵀ (otDiagN V) :=
  ipmNormalMatrix_otConstraintMatrix V

/-- Flat column-major diagonal formula for `otDiagM V` with
`θ = V.vec ∘ (otColMajorEquiv m n).symm`. -/
theorem otDiagM_fin_eq_sum_flat {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    let θ : Fin (m * n) → ℝ := V.vec ∘ (otColMajorEquiv m n).symm
    otDiagM V i i = ∑ t : Fin n, θ ⟨i.val + t.val * m,
      otColMajorEquiv_apply_val (t, i) ▸ (otColMajorEquiv m n (t, i)).isLt⟩ := by
  intro θ; rw [otDiagM_apply_self]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have heq : otColMajorEquiv m n (t, i) =
      ⟨i.val + t.val * m,
        otColMajorEquiv_apply_val (t, i) ▸ (otColMajorEquiv m n (t, i)).isLt⟩ := by
    apply Fin.ext; simp
  simp only [θ, Function.comp_apply, ← heq, Equiv.symm_apply_apply, Matrix.vec]

/-- Flat column-major diagonal formula for `otDiagN V` with
`θ = V.vec ∘ (otColMajorEquiv m n).symm`. -/
theorem otDiagN_fin_eq_sum_flat {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    let θ : Fin (m * n) → ℝ := V.vec ∘ (otColMajorEquiv m n).symm
    otDiagN V j j = ∑ t : Fin m, θ ⟨j.val * m + t.val,
      Nat.add_comm t.val (j.val * m) ▸ otColMajorEquiv_apply_val (j, t) ▸
        (otColMajorEquiv m n (j, t)).isLt⟩ := by
  intro θ; rw [otDiagN_apply_self]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have heq : otColMajorEquiv m n (j, t) =
      ⟨j.val * m + t.val,
        Nat.add_comm t.val (j.val * m) ▸ otColMajorEquiv_apply_val (j, t) ▸
          (otColMajorEquiv m n (j, t)).isLt⟩ := by
    apply Fin.ext; simp [Nat.add_comm]
  simp only [θ, Function.comp_apply, ← heq, Equiv.symm_apply_apply, Matrix.vec]

/-- Row-sum relation `V *ᵥ onesVec κ = otDiagM V *ᵥ onesVec ι`. -/
theorem mulVec_onesVec_eq_otDiagM_mulVec_onesVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (V : Matrix ι κ ℝ) :
    V *ᵥ onesVec κ = otDiagM V *ᵥ onesVec ι := by
  ext i; simp [otDiagM_def, Matrix.mulVec_diagonal]

/-- Column-sum relation `Vᵀ *ᵥ onesVec ι = otDiagN V *ᵥ onesVec κ`. -/
theorem transpose_mulVec_onesVec_eq_otDiagN_mulVec_onesVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (V : Matrix ι κ ℝ) :
    Vᵀ *ᵥ onesVec ι = otDiagN V *ᵥ onesVec κ := by
  ext j; simp [otDiagN_def, Matrix.mulVec_diagonal]

/-- Nullspace corollary: `otNormalBlockMatrix V` annihilates `Sum.elim (onesVec ι) (-onesVec κ)`. -/
theorem otNormalBlockMatrix_mulVec_onesVec_neg_onesVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (V : Matrix ι κ ℝ) :
    otNormalBlockMatrix V *ᵥ Sum.elim (onesVec ι) (-onesVec κ) = 0 := by
  rw [otNormalBlockMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.mulVec_neg, Matrix.mulVec_neg,
    ← mulVec_onesVec_eq_otDiagM_mulVec_onesVec,
    ← transpose_mulVec_onesVec_eq_otDiagN_mulVec_onesVec, add_neg_cancel, add_neg_cancel]
  ext (i | j) <;> rfl

/-- Concrete `Fin 2 × Fin 2` witness that active-support sparsification strictly reduces `nnz` of
the optimal transport normal equations matrix relative to any dense interior-point iterate
`θFull > 0`. -/
theorem exists_nnz_ipmNormalMatrix_otConstraintMatrix_lt_fin2 :
    ∃ (idx : Finset (Fin 2 × Fin 2)) (θRed : idx → ℝ),
      idx.Nonempty ∧ (∀ j, 0 < θRed j) ∧
      ∀ (θFull : Fin 2 × Fin 2 → ℝ), (∀ j, 0 < θFull j) →
        (ipmNormalMatrix (reducedColMatrix (otConstraintMatrix (Fin 2) (Fin 2)) idx) θRed).nnz <
          (ipmNormalMatrix (otConstraintMatrix (Fin 2) (Fin 2)) θFull).nnz := by
  let idx : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
  let θRed : idx → ℝ := fun _ ↦ 1
  refine ⟨idx, θRed, ⟨(0, 0), by simp [idx]⟩, fun _ ↦ zero_lt_one, fun θFull hθFull ↦ ?_⟩
  rw [Matrix.nnz_def, Matrix.nnz_def]
  have hsub := supportPattern_ipmNormalMatrix_otConstraintMatrix_reduced_subset θRed hθFull
  refine Set.ncard_lt_ncard ⟨hsub, fun hsup ↦ ?_⟩ (Set.toFinite _)
  let VFull : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ θFull (j, i)
  have hVFull_vec : VFull.vec = θFull := rfl
  let VRed : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ zeroExtendFromSupport θRed (j, i)
  have hVRed_vec : VRed.vec = zeroExtendFromSupport θRed := rfl
  have hmem_full : (Sum.inl (0 : Fin 2), Sum.inr (1 : Fin 2)) ∈
      (ipmNormalMatrix (otConstraintMatrix (Fin 2) (Fin 2)) θFull).supportPattern := by
    rw [← hVFull_vec, ipmNormalMatrix_otConstraintMatrix, Matrix.mem_supportPattern_iff,
      otNormalBlockMatrix_inl_inr]
    exact (hθFull (1, 0)).ne'
  have hnot_red : (Sum.inl (0 : Fin 2), Sum.inr (1 : Fin 2)) ∉
      (ipmNormalMatrix (reducedColMatrix (otConstraintMatrix (Fin 2) (Fin 2)) idx)
        θRed).supportPattern := by
    rw [ipmNormalMatrix_reducedColMatrix_eq, ← hVRed_vec, ipmNormalMatrix_otConstraintMatrix,
      Matrix.mem_supportPattern_iff, otNormalBlockMatrix_inl_inr]
    have hnot_idx : ((1 : Fin 2), (0 : Fin 2)) ∉ idx := by decide
    simp [VRed, hnot_idx]
  exact hnot_red (hsup hmem_full)

end NormalBlockStructure

end Papers.arxiv_2206_11009
