module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Jacek Gondzio, "Proximal
   stabilized Interior Point Methods for quadratic programming and low-frequency-updates
   preconditioning techniques", arXiv:2205.01775v1, https://arxiv.org/abs/2205.01775. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2205_01775.ConvexFormulation
public import Papers.arxiv_2205_01775.SlackPreconditioning

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Primal–Dual Interior-Point Method for Proximal Point Subproblems (PS-IPM)

Formalization of Section 3 (`\label{sec:PD_REG_IPM}`) and the regularized primal–dual subproblem
formulation (`\eqref{eq:QP_R_problem}`) of Cipolla and Gondzio (`arXiv:2205.01775v1`) under
standard Lean axioms (with central-path neighborhood and warm-starting in
`Papers/arxiv_2205_01775/PrimalDualIPMConvergence.lean`):

1. **Regularized primal–dual QP (`(RP)`, `(RL)`, `(RD)`) and duality gap**: regularized objectives
   (`regPrimalObj`, `regDualObj`), feasibility (`IsRegPrimalFeasible`, `IsRegDualFeasible`),
   classical regularized Lagrangian (`regLagrangian`), KKT optimality (`IsRegPrimalDualKKT`),
   equivalence of `saddleProxOp` with both `(RP)`–`(RD)` KKT solutions and primal minimization of
   `(RP)` (`eq_saddleProxOp_iff_exists_regKKT`, `isMinOn_regPrimalObj_of_isRegPrimalDualKKT`,
   `eq_saddleProxOp_iff_isMinOn_regPrimalObj`), two-point and single-point duality gaps
   (`regPrimalObj_sub_regDualObj_eq`, `lemma2_regDualityGap_eq_complementarity`), weak duality
   (`regDualObj_le_regPrimalObj`), and a 1D counterexample
   (`exists_counterexample_lemma2_literal`) to the literal un-squared / un-shifted dual expression.
2. **Regularized barrier Lagrangian, IPM map $F_k^{\mu,\sigma}$, and Newton elimination**:
   logarithmic barrier Lagrangian (`regBarrierLagrangian`), Fréchet differentiability and
   stationarity equivalence (`hasFDerivAt_regBarrierLagrangian`,
   `regBarrierStationarity_iff_ipmBarrierMap`), nonlinear KKT map (`ipmBarrierMap`), unreduced
   $3 \times 3$ and reduced $2 \times 2$ Newton matrices (`unreducedIPMNewtonMatrix`,
   `reducedIPMNewtonMatrix`), block elimination (`unreducedIPMNewton_eq_iff_reducedIPMNewton`),
   congruence with `stdNewtonMatrix` at `dFree = 0`
   (`reducedIPMNewtonMatrix_dFree_zero_eq_stdNewtonMatrix`), and unconditional invertibility without
   full row rank on $A$ (`posDef_reducedIPMNewton_topLeft`, `isUnit_reducedIPMNewtonMatrix`,
   `existsUnique_ipmNewtonDirection`).

## Source correspondence

- `\eqref{eq:QP_R_problem}`: `regPrimalObj`, `IsRegPrimalFeasible`,
  `isMinOn_regPrimalObj_of_isRegPrimalDualKKT`, `eq_saddleProxOp_iff_isMinOn_regPrimalObj`.
- `\eqref{eq:Lagrangian_R_Classic1}`: `regLagrangian`, `IsRegPrimalDualKKT`,
  `eq_saddleProxOp_iff_exists_regKKT`.
- `\eqref{eq:Dual_R_QP_problem}` and Lemma 2: `regDualObj`, `IsRegDualFeasible`,
  `regPrimalObj_sub_regDualObj_eq`, `lemma2_regDualityGap_eq_complementarity`,
  `regDualObj_le_regPrimalObj`, `exists_counterexample_lemma2_literal`.
- Barrier Lagrangian and `\eqref{eq:KKT_map}`: `regBarrierLagrangian`, `ipmBarrierMap`,
  `ipmBarrierMap_eq_zero_iff`, `hasFDerivAt_regBarrierLagrangian`,
  `regBarrierStationarity_iff_ipmBarrierMap`.
- Unreduced Newton system and `\eqref{eq:Newton_System}`: `unreducedIPMNewtonMatrix`,
  `reducedIPMNewtonMatrix`, `unreducedIPMNewton_eq_iff_reducedIPMNewton`,
  `reducedIPMNewtonMatrix_dFree_zero_eq_stdNewtonMatrix`, `posDef_reducedIPMNewton_topLeft`,
  `isUnit_reducedIPMNewtonMatrix`, `existsUnique_ipmNewtonDirection`.

## Formalization notes

- In `(RD)` (`\eqref{eq:Dual_R_QP_problem}`) and Lemma 2 (`Reg_Aug_IPM.tex`, lines 478–498), the
  regularization norms $-\frac{\rho}{2}\|\mathbf{x}\|$ and $-\frac{\delta}{2}\|\mathbf{y} -
  \mathbf{y}_k\|$ are missing squares (`^2`), and the dual objective omits the proximal shift
  terms $+\frac{\rho}{2}\|\mathbf{x}_k\|^2 + \frac{\delta}{2}\|\mathbf{y}_k\|^2$. Without the
  squares and shift terms, the duality gap fails to equal $\mathbf{x}_{\mathcal{C}}^T \mathbf{s}$
  even at $\mathbf{x}_k = 0, \mathbf{y}_k = 0$ (`exists_counterexample_lemma2_literal`).
-/

public section

namespace Papers.arxiv_2205_01775

open InnerProductSpace Matrix

section Helpers

private lemma inner_transpose_toEuclideanLin {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (M : Matrix p q ℝ)
    (y : EuclideanSpace ℝ p) (x : EuclideanSpace ℝ q) :
    ⟪Mᵀ.toEuclideanLin y, x⟫_ℝ = ⟪y, M.toEuclideanLin x⟫_ℝ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial M,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma regDual_stationarity_eq_zero_iff {dFree dPos : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (g : PrimalSpace dFree dPos)
    (ρ : ℝ) (xk x w : PrimalSpace dFree dPos) (s : Fin dPos → ℝ) :
    (H + ρ • 1) *ᵥ x.ofLp + (g.ofLp - ρ • xk.ofLp) - w.ofLp - Sum.elim (0 : Fin dFree → ℝ) s = 0 ↔
      (H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - w =
        WithLp.toLp 2 (Sum.elim (0 : Fin dFree → ℝ) s) := by
  rw [← (WithLp.ofLp_injective 2).eq_iff, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_sub,
    WithLp.ofLp_smul, WithLp.ofLp_toLp, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, sub_eq_zero]

private lemma regPrimal_eq_iff {dFree dPos m : ℕ}
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ) (b : DualSpace m) (δ : ℝ)
    (x : PrimalSpace dFree dPos) (yk y : DualSpace m) :
    A *ᵥ x.ofLp + δ • (y - yk).ofLp = b.ofLp ↔ A.toEuclideanLin x + δ • (y - yk) - b = 0 := by
  rw [sub_eq_zero, ← (WithLp.ofLp_injective 2).eq_iff, WithLp.ofLp_add, WithLp.ofLp_smul,
    WithLp.ofLp_sub, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]

private lemma inner_sumElim_zero_left {dFree dPos : ℕ}
    (s : Fin dPos → ℝ) (x : PrimalSpace dFree dPos) :
    ⟪WithLp.toLp 2 (Sum.elim (0 : Fin dFree → ℝ) s), x⟫_ℝ =
      ∑ i : Fin dPos, x (Sum.inr i) * s i := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]; simp [RCLike.inner_apply]

private lemma inner_add_rho_one {dFree dPos : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (ρ : ℝ) (u v : PrimalSpace dFree dPos) :
    ⟪u, (H + ρ • 1).toEuclideanLin v⟫_ℝ = ⟪u, H.toEuclideanLin v⟫_ℝ + ρ * ⟪u, v⟫_ℝ := by
  rw [Matrix.toLpLin_apply, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    WithLp.toLp_add, WithLp.toLp_smul, inner_add_right, real_inner_smul_right]
  rfl

private lemma inner_add_rho_one_left {dFree dPos : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (ρ : ℝ) (u v : PrimalSpace dFree dPos) :
    ⟪(H + ρ • 1).toEuclideanLin u, v⟫_ℝ = ⟪H.toEuclideanLin u, v⟫_ℝ + ρ * ⟪u, v⟫_ℝ := by
  rw [real_inner_comm, inner_add_rho_one H ρ, real_inner_comm v, real_inner_comm v u]

private lemma sumElim_eq_iff' {α β γ : Type*} {a c : α → γ} {b d : β → γ} :
    Sum.elim a b = Sum.elim c d ↔ a = c ∧ b = d :=
  ⟨fun h ↦ ⟨funext fun i ↦ congr_fun h (Sum.inl i), funext fun j ↦ congr_fun h (Sum.inr j)⟩,
    by rintro ⟨rfl, rfl⟩; rfl⟩

end Helpers

/-! ### 1. Regularized Primal–Dual QP `(RP)`, `(RL)`, `(RD)`, and Duality Gap -/

section RegularizedQP

/-- Primal objective of the proximal regularized quadratic subproblem. -/
noncomputable def regPrimalObj {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (g : PrimalSpace dFree dPos)
    (ρ δ : ℝ) (xk x : PrimalSpace dFree dPos) (y : DualSpace m) : ℝ :=
  qpObjective H g x + (ρ / 2 : ℝ) * ‖x - xk‖ ^ 2 + (δ / 2 : ℝ) * ‖y‖ ^ 2

/-- Definitional unfolding of `regPrimalObj`. -/
theorem regPrimalObj_def {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (g : PrimalSpace dFree dPos)
    (ρ δ : ℝ) (xk : PrimalSpace dFree dPos) :
    regPrimalObj (m := m) H g ρ δ xk =
      fun x y ↦ qpObjective H g x + (ρ / 2 : ℝ) * ‖x - xk‖ ^ 2 + (δ / 2 : ℝ) * ‖y‖ ^ 2 := by
  rfl

/-- Evaluation formula for `regPrimalObj`. -/
@[simp, grind =]
theorem regPrimalObj_apply {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (g : PrimalSpace dFree dPos)
    (ρ δ : ℝ) (xk x : PrimalSpace dFree dPos) (y : DualSpace m) :
    regPrimalObj H g ρ δ xk x y =
      qpObjective H g x + (ρ / 2 : ℝ) * ‖x - xk‖ ^ 2 + (δ / 2 : ℝ) * ‖y‖ ^ 2 := by
  rfl

/-- Primal feasibility for the proximal regularized quadratic subproblem. -/
def IsRegPrimalFeasible {dFree dPos m : ℕ} (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) (δ : ℝ) (yk : DualSpace m)
    (x : PrimalSpace dFree dPos) (y : DualSpace m) : Prop :=
  A *ᵥ x.ofLp + δ • (y - yk).ofLp = b.ofLp ∧ ∀ i : Fin dPos, 0 ≤ x (Sum.inr i)

/-- Definitional unfolding of `IsRegPrimalFeasible`. -/
theorem isRegPrimalFeasible_def {dFree dPos m : ℕ} (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) (δ : ℝ) (yk : DualSpace m)
    (x : PrimalSpace dFree dPos) (y : DualSpace m) :
    IsRegPrimalFeasible A b δ yk x y =
      (A *ᵥ x.ofLp + δ • (y - yk).ofLp = b.ofLp ∧ ∀ i : Fin dPos, 0 ≤ x (Sum.inr i)) := by
  rfl

/-- Logical characterization of `IsRegPrimalFeasible`. -/
@[simp, grind =]
theorem isRegPrimalFeasible_iff {dFree dPos m : ℕ} {A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ}
    {b : DualSpace m} {δ : ℝ} {yk : DualSpace m}
    {x : PrimalSpace dFree dPos} {y : DualSpace m} :
    IsRegPrimalFeasible A b δ yk x y ↔
      A *ᵥ x.ofLp + δ • (y - yk).ofLp = b.ofLp ∧ ∀ i : Fin dPos, 0 ≤ x (Sum.inr i) := by
  rfl

/-- Dual objective of the proximal regularized quadratic subproblem. -/
noncomputable def regDualObj {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (b : DualSpace m)
    (ρ δ : ℝ) (xk : PrimalSpace dFree dPos) (yk : DualSpace m)
    (x : PrimalSpace dFree dPos) (y : DualSpace m) : ℝ :=
  ⟪b, y⟫_ℝ - (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ - (ρ / 2 : ℝ) * ‖x‖ ^ 2 -
    (δ / 2 : ℝ) * ‖y - yk‖ ^ 2 + (ρ / 2 : ℝ) * ‖xk‖ ^ 2 + (δ / 2 : ℝ) * ‖yk‖ ^ 2

/-- Definitional unfolding of `regDualObj`. -/
theorem regDualObj_def {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (b : DualSpace m)
    (ρ δ : ℝ) (xk : PrimalSpace dFree dPos) (yk : DualSpace m) :
    regDualObj H b ρ δ xk yk = fun x y ↦
      ⟪b, y⟫_ℝ - (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ - (ρ / 2 : ℝ) * ‖x‖ ^ 2 -
        (δ / 2 : ℝ) * ‖y - yk‖ ^ 2 + (ρ / 2 : ℝ) * ‖xk‖ ^ 2 + (δ / 2 : ℝ) * ‖yk‖ ^ 2 := by
  rfl

/-- Evaluation formula for `regDualObj`. -/
@[simp, grind =]
theorem regDualObj_apply {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (b : DualSpace m)
    (ρ δ : ℝ) (xk : PrimalSpace dFree dPos) (yk : DualSpace m)
    (x : PrimalSpace dFree dPos) (y : DualSpace m) :
    regDualObj H b ρ δ xk yk x y =
      ⟪b, y⟫_ℝ - (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ - (ρ / 2 : ℝ) * ‖x‖ ^ 2 -
        (δ / 2 : ℝ) * ‖y - yk‖ ^ 2 + (ρ / 2 : ℝ) * ‖xk‖ ^ 2 + (δ / 2 : ℝ) * ‖yk‖ ^ 2 := by
  rfl

/-- Dual feasibility for the proximal regularized quadratic subproblem. -/
def IsRegDualFeasible {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ) (ρ : ℝ) (xk x : PrimalSpace dFree dPos)
    (y : DualSpace m) (s : Fin dPos → ℝ) : Prop :=
  (H + ρ • 1) *ᵥ x.ofLp + (g.ofLp - ρ • xk.ofLp) - Aᵀ *ᵥ y.ofLp -
    Sum.elim (0 : Fin dFree → ℝ) s = 0 ∧ ∀ i : Fin dPos, 0 ≤ s i

/-- Definitional unfolding of `IsRegDualFeasible`. -/
theorem isRegDualFeasible_def {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ) (ρ : ℝ) (xk x : PrimalSpace dFree dPos)
    (y : DualSpace m) (s : Fin dPos → ℝ) :
    IsRegDualFeasible H g A ρ xk x y s = ((H + ρ • 1) *ᵥ x.ofLp + (g.ofLp - ρ • xk.ofLp) -
      Aᵀ *ᵥ y.ofLp - Sum.elim (0 : Fin dFree → ℝ) s = 0 ∧ ∀ i : Fin dPos, 0 ≤ s i) := by
  rfl

/-- Logical characterization of `IsRegDualFeasible`. -/
@[simp, grind =]
theorem isRegDualFeasible_iff {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} {g : PrimalSpace dFree dPos}
    {A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ} {ρ : ℝ} {xk x : PrimalSpace dFree dPos}
    {y : DualSpace m} {s : Fin dPos → ℝ} :
    IsRegDualFeasible H g A ρ xk x y s ↔ (H + ρ • 1) *ᵥ x.ofLp + (g.ofLp - ρ • xk.ofLp) -
      Aᵀ *ᵥ y.ofLp - Sum.elim (0 : Fin dFree → ℝ) s = 0 ∧ ∀ i : Fin dPos, 0 ≤ s i := by
  rfl

/-- Classical regularized Lagrangian for the proximal subproblem. -/
noncomputable def regLagrangian {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ) (b : DualSpace m) (ρ δ : ℝ)
    (xk : PrimalSpace dFree dPos) (yk : DualSpace m)
    (x : PrimalSpace dFree dPos) (y : DualSpace m) (s : Fin dPos → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, (H + ρ • 1).toEuclideanLin x⟫_ℝ + (δ / 2 : ℝ) * ‖y‖ ^ 2 +
    ⟪g - ρ • xk, x⟫_ℝ - ⟪y, A.toEuclideanLin x + δ • (y - yk) - b⟫_ℝ -
    ∑ i : Fin dPos, s i * x (Sum.inr i)

/-- Definitional unfolding of `regLagrangian`. -/
theorem regLagrangian_def {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ) (b : DualSpace m) (ρ δ : ℝ)
    (xk : PrimalSpace dFree dPos) (yk : DualSpace m) :
    regLagrangian H g A b ρ δ xk yk = fun x y s ↦
      (1 / 2 : ℝ) * ⟪x, (H + ρ • 1).toEuclideanLin x⟫_ℝ + (δ / 2 : ℝ) * ‖y‖ ^ 2 +
        ⟪g - ρ • xk, x⟫_ℝ - ⟪y, A.toEuclideanLin x + δ • (y - yk) - b⟫_ℝ -
        ∑ i : Fin dPos, s i * x (Sum.inr i) := by
  rfl

/-- Evaluation formula for `regLagrangian`. -/
@[simp, grind =]
theorem regLagrangian_apply {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ) (b : DualSpace m) (ρ δ : ℝ)
    (xk : PrimalSpace dFree dPos) (yk : DualSpace m)
    (x : PrimalSpace dFree dPos) (y : DualSpace m) (s : Fin dPos → ℝ) :
    regLagrangian H g A b ρ δ xk yk x y s =
      (1 / 2 : ℝ) * ⟪x, (H + ρ • 1).toEuclideanLin x⟫_ℝ + (δ / 2 : ℝ) * ‖y‖ ^ 2 +
        ⟪g - ρ • xk, x⟫_ℝ - ⟪y, A.toEuclideanLin x + δ • (y - yk) - b⟫_ℝ -
        ∑ i : Fin dPos, s i * x (Sum.inr i) := by
  rfl

/-- Karush–Kuhn–Tucker optimality conditions `(x, y, s)` for the proximal regularized subproblem. -/
def IsRegPrimalDualKKT {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ) (b : DualSpace m) (ρ δ : ℝ)
    (xk : PrimalSpace dFree dPos) (yk : DualSpace m)
    (x : PrimalSpace dFree dPos) (y : DualSpace m) (s : Fin dPos → ℝ) : Prop :=
  A *ᵥ x.ofLp + δ • (y - yk).ofLp = b.ofLp ∧ (∀ i : Fin dPos, 0 ≤ x (Sum.inr i)) ∧
  (H + ρ • 1) *ᵥ x.ofLp + (g.ofLp - ρ • xk.ofLp) - Aᵀ *ᵥ y.ofLp -
    Sum.elim (0 : Fin dFree → ℝ) s = 0 ∧
  (∀ i : Fin dPos, 0 ≤ s i) ∧ (∀ i : Fin dPos, s i * x (Sum.inr i) = 0)

/-- Definitional unfolding of `IsRegPrimalDualKKT`. -/
theorem isRegPrimalDualKKT_def {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ) (b : DualSpace m) (ρ δ : ℝ)
    (xk : PrimalSpace dFree dPos) (yk : DualSpace m)
    (x : PrimalSpace dFree dPos) (y : DualSpace m) (s : Fin dPos → ℝ) :
    IsRegPrimalDualKKT H g A b ρ δ xk yk x y s =
      (A *ᵥ x.ofLp + δ • (y - yk).ofLp = b.ofLp ∧ (∀ i : Fin dPos, 0 ≤ x (Sum.inr i)) ∧
      (H + ρ • 1) *ᵥ x.ofLp + (g.ofLp - ρ • xk.ofLp) - Aᵀ *ᵥ y.ofLp -
        Sum.elim (0 : Fin dFree → ℝ) s = 0 ∧
      (∀ i : Fin dPos, 0 ≤ s i) ∧ (∀ i : Fin dPos, s i * x (Sum.inr i) = 0)) := by
  rfl

/-- Logical characterization of `IsRegPrimalDualKKT`. -/
@[simp, grind =]
theorem isRegPrimalDualKKT_iff {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} {g : PrimalSpace dFree dPos}
    {A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ} {b : DualSpace m} {ρ δ : ℝ}
    {xk : PrimalSpace dFree dPos} {yk : DualSpace m}
    {x : PrimalSpace dFree dPos} {y : DualSpace m} {s : Fin dPos → ℝ} :
    IsRegPrimalDualKKT H g A b ρ δ xk yk x y s ↔
      A *ᵥ x.ofLp + δ • (y - yk).ofLp = b.ofLp ∧ (∀ i : Fin dPos, 0 ≤ x (Sum.inr i)) ∧
      (H + ρ • 1) *ᵥ x.ofLp + (g.ofLp - ρ • xk.ofLp) - Aᵀ *ᵥ y.ofLp -
        Sum.elim (0 : Fin dFree → ℝ) s = 0 ∧
      (∀ i : Fin dPos, 0 ≤ s i) ∧ (∀ i : Fin dPos, s i * x (Sum.inr i) = 0) := by
  rfl

/-- Every regularized KKT point satisfies `IsRegPrimalFeasible`. -/
theorem IsRegPrimalDualKKT.primalFeasible {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} {g : PrimalSpace dFree dPos}
    {A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ} {b : DualSpace m} {ρ δ : ℝ}
    {xk : PrimalSpace dFree dPos} {yk : DualSpace m}
    {x : PrimalSpace dFree dPos} {y : DualSpace m} {s : Fin dPos → ℝ}
    (hkkt : IsRegPrimalDualKKT H g A b ρ δ xk yk x y s) :
    IsRegPrimalFeasible A b δ yk x y := by
  exact ⟨hkkt.1, hkkt.2.1⟩

/-- Every regularized KKT point satisfies `IsRegDualFeasible`. -/
theorem IsRegPrimalDualKKT.dualFeasible {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} {g : PrimalSpace dFree dPos}
    {A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ} {b : DualSpace m} {ρ δ : ℝ}
    {xk : PrimalSpace dFree dPos} {yk : DualSpace m}
    {x : PrimalSpace dFree dPos} {y : DualSpace m} {s : Fin dPos → ℝ}
    (hkkt : IsRegPrimalDualKKT H g A b ρ δ xk yk x y s) :
    IsRegDualFeasible H g A ρ xk x y s := by
  exact ⟨hkkt.2.2.1, hkkt.2.2.2.1⟩

/-- Exact off-feasible identity relating `regLagrangian` to `regPrimalObj`. -/
theorem regLagrangian_add_shift_eq_regPrimalObj {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ) (b : DualSpace m) (ρ δ : ℝ)
    (xk : PrimalSpace dFree dPos) (yk : DualSpace m)
    (x : PrimalSpace dFree dPos) (y : DualSpace m) (s : Fin dPos → ℝ) :
    regLagrangian H g A b ρ δ xk yk x y s + (ρ / 2 : ℝ) * ‖xk‖ ^ 2 =
      regPrimalObj H g ρ δ xk x y - ⟪y, A.toEuclideanLin x + δ • (y - yk) - b⟫_ℝ -
        ∑ i : Fin dPos, s i * x (Sum.inr i) := by
  have hnorm_sub : ‖x - xk‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, xk⟫_ℝ + ‖xk‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm xk x]; ring
  simp only [regLagrangian_apply, regPrimalObj_apply, qpObjective_apply, inner_add_rho_one,
    inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm x xk,
    hnorm_sub]
  ring

/-- Under primal feasibility, `regLagrangian + (ρ / 2) * ‖xk‖ ^ 2` equals `regPrimalObj` minus the
complementarity product. -/
theorem regLagrangian_add_shift_eq_regPrimalObj_of_feasible {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (g : PrimalSpace dFree dPos)
    {A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ} {b : DualSpace m} {ρ δ : ℝ}
    (xk : PrimalSpace dFree dPos) {yk : DualSpace m}
    {x : PrimalSpace dFree dPos} {y : DualSpace m} (s : Fin dPos → ℝ)
    (hp : IsRegPrimalFeasible A b δ yk x y) :
    regLagrangian H g A b ρ δ xk yk x y s + (ρ / 2 : ℝ) * ‖xk‖ ^ 2 =
      regPrimalObj H g ρ δ xk x y - ∑ i : Fin dPos, s i * x (Sum.inr i) := by
  rw [regLagrangian_add_shift_eq_regPrimalObj, (regPrimal_eq_iff A b δ x yk y).mp hp.1,
    inner_zero_right, sub_zero]

/-- Exact off-feasible identity relating `regLagrangian` to `regDualObj`. -/
theorem regLagrangian_add_shift_eq_regDualObj {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ) (b : DualSpace m) (ρ δ : ℝ)
    (xk : PrimalSpace dFree dPos) (yk : DualSpace m)
    (x : PrimalSpace dFree dPos) (y : DualSpace m) (s : Fin dPos → ℝ) :
    regLagrangian H g A b ρ δ xk yk x y s + (ρ / 2 : ℝ) * ‖xk‖ ^ 2 =
      regDualObj H b ρ δ xk yk x y +
        ⟪(H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - Aᵀ.toEuclideanLin y -
          WithLp.toLp 2 (Sum.elim (0 : Fin dFree → ℝ) s), x⟫_ℝ := by
  have hnorm_y : ‖y - yk‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, yk⟫_ℝ + ‖yk‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm yk y]; ring
  have hs_in : ⟪WithLp.toLp 2 (Sum.elim (0 : Fin dFree → ℝ) s), x⟫_ℝ =
      ∑ i : Fin dPos, s i * x (Sum.inr i) := by
    rw [inner_sumElim_zero_left]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hAy : ⟪y, A.toEuclideanLin x⟫_ℝ = ⟪Aᵀ.toEuclideanLin y, x⟫_ℝ :=
    (inner_transpose_toEuclideanLin A y x).symm
  simp only [regLagrangian_apply, regDualObj_apply, inner_sub_left, inner_add_left,
    inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm y b, hAy, hs_in, hnorm_y]
  rw [inner_add_rho_one H ρ, inner_add_rho_one_left H ρ, real_inner_comm (H.toEuclideanLin x) x,
    real_inner_self_eq_norm_sq]
  ring

/-- Under dual feasibility, `regLagrangian + (ρ / 2) * ‖xk‖ ^ 2` equals `regDualObj`. -/
theorem regLagrangian_add_shift_eq_regDualObj_of_feasible {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} {g : PrimalSpace dFree dPos}
    {A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ} (b : DualSpace m) {ρ : ℝ} (δ : ℝ)
    {xk x : PrimalSpace dFree dPos} (yk y : DualSpace m) {s : Fin dPos → ℝ}
    (hd : IsRegDualFeasible H g A ρ xk x y s) :
    regLagrangian H g A b ρ δ xk yk x y s + (ρ / 2 : ℝ) * ‖xk‖ ^ 2 =
      regDualObj H b ρ δ xk yk x y := by
  have hd_lin : (H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - Aᵀ.toEuclideanLin y -
      WithLp.toLp 2 (Sum.elim (0 : Fin dFree → ℝ) s) = 0 :=
    sub_eq_zero.mpr ((regDual_stationarity_eq_zero_iff H g ρ xk x _ s).mp hd.1)
  rw [regLagrangian_add_shift_eq_regDualObj, hd_lin, inner_zero_left, add_zero]

/-- Exact equivalence between evaluating `saddleProxOp H g A b ρ δ` at `(xk, yk)` and solving
`IsRegPrimalDualKKT`. -/
theorem eq_saddleProxOp_iff_exists_regKKT {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (xk : PrimalSpace dFree dPos) (yk : DualSpace m)
    (x : PrimalSpace dFree dPos) (y : DualSpace m) :
    WithLp.toLp 2 (x, y) = saddleProxOp H g A b ρ δ (WithLp.toLp 2 (xk, yk)) ↔
      ∃ s : Fin dPos → ℝ, IsRegPrimalDualKKT H g A b ρ δ xk yk x y s := by
  rw [eq_saddleProxOp_iff_regVI_matrix hH g A b hρ hδ, mem_convexNormalCone_primalDualDomain_iff]
  let rd : PrimalSpace dFree dPos :=
    (H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - Aᵀ.toEuclideanLin y
  let rp : DualSpace m := A.toEuclideanLin x + δ • (y - yk) - b
  have hrd_neg : -((H + ρ • (1 : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
      ).toEuclideanLin x - Aᵀ.toEuclideanLin y) + (-g + ρ • xk) = -rd := by dsimp [rd]; abel
  have hrp_neg : -(A.toEuclideanLin x +
      (δ • (1 : Matrix (Fin m) (Fin m) ℝ)).toEuclideanLin y) + (b + δ • yk) = -rp := by
    dsimp [rp]; ext j; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, smul_sub]; ring
  rw [hrd_neg, hrp_neg]
  simp only [PiLp.neg_apply, neg_eq_zero, neg_nonpos]
  constructor
  · rintro ⟨hprimal, hfree, hpos, hdual⟩
    refine ⟨fun i : Fin dPos ↦ rd (Sum.inr i), ?_, hprimal, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · exact (regPrimal_eq_iff A b δ x yk y).mpr (by ext j; exact hdual j)
    · rw [regDual_stationarity_eq_zero_iff]; ext (i | i)
      · simpa [rd] using hfree i
      · rfl
    · rcases lt_or_eq_of_le (hprimal i) with hi_pos | hi_zero
      · exact le_of_eq ((hpos i).1 hi_pos).symm
      · exact (hpos i).2 hi_zero.symm
    · dsimp only; rcases lt_or_eq_of_le (hprimal i) with hi_pos | hi_zero
      · rw [(hpos i).1 hi_pos, zero_mul]
      · rw [← hi_zero, mul_zero]
  · rintro ⟨s, hp_eq, hp_nn, hd_eq, hs_nn, hcomp⟩
    have hrp_zero : rp = 0 := (regPrimal_eq_iff A b δ x yk y).mp hp_eq
    have hrd_eq : rd = WithLp.toLp 2 (Sum.elim (0 : Fin dFree → ℝ) s) :=
      (regDual_stationarity_eq_zero_iff H g ρ xk x (Aᵀ.toEuclideanLin y) s).mp hd_eq
    refine ⟨hp_nn, fun i ↦ ?_, fun i ↦ ⟨fun hi_pos ↦ ?_, fun _ ↦ ?_⟩, fun j ↦ ?_⟩
    · simp [hrd_eq]
    · simp only [hrd_eq, PiLp.toLp_apply, Sum.elim_inr]
      exact (mul_eq_zero.mp (hcomp i)).resolve_right hi_pos.ne'
    · simp only [hrd_eq, PiLp.toLp_apply, Sum.elim_inr]; exact hs_nn i
    · rw [hrp_zero, PiLp.zero_apply]

/-- Two-point regularized duality gap identity between `regPrimalObj` and `regDualObj`. -/
theorem regPrimalObj_sub_regDualObj_eq {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.IsSymm)
    {g : PrimalSpace dFree dPos} {A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ}
    {b : DualSpace m} {ρ δ : ℝ} {xk x x' : PrimalSpace dFree dPos}
    {yk y y' : DualSpace m} {s' : Fin dPos → ℝ}
    (hp_eq : A *ᵥ x.ofLp + δ • (y - yk).ofLp = b.ofLp)
    (hd_eq : (H + ρ • 1) *ᵥ x'.ofLp + (g.ofLp - ρ • xk.ofLp) - Aᵀ *ᵥ y'.ofLp -
      Sum.elim (0 : Fin dFree → ℝ) s' = 0) :
    regPrimalObj H g ρ δ xk x y - regDualObj H b ρ δ xk yk x' y' =
      (1 / 2 : ℝ) * ⟪x - x', (H + ρ • 1).toEuclideanLin (x - x')⟫_ℝ +
        (δ / 2 : ℝ) * ‖y - y'‖ ^ 2 + ∑ i : Fin dPos, x (Sum.inr i) * s' i := by
  have hsym : H.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hH)
  have hb : b = A.toEuclideanLin x + δ • (y - yk) := by
    rw [← (WithLp.ofLp_injective 2).eq_iff, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
      Matrix.ofLp_toLpLin, Matrix.toLin'_apply]; exact hp_eq.symm
  have hg : g = Aᵀ.toEuclideanLin y' + WithLp.toLp 2 (Sum.elim (0 : Fin dFree → ℝ) s') -
      (H + ρ • 1).toEuclideanLin x' + ρ • xk := by
    have h1 := (regDual_stationarity_eq_zero_iff H g ρ xk x' (Aᵀ.toEuclideanLin y') s').mp hd_eq
    rw [← sub_eq_zero] at h1 ⊢; rw [← h1]; abel
  have hgx_by' : ⟪g, x⟫_ℝ - ⟪b, y'⟫_ℝ =
      (∑ i : Fin dPos, x (Sum.inr i) * s' i) - ⟪x', H.toEuclideanLin x⟫_ℝ -
        ρ * ⟪x', x⟫_ℝ + ρ * ⟪xk, x⟫_ℝ - δ * ⟪y, y'⟫_ℝ + δ * ⟪yk, y'⟫_ℝ := by
    rw [hg, hb]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left,
      inner_transpose_toEuclideanLin A y' x, real_inner_comm (A.toEuclideanLin x) y',
      inner_sumElim_zero_left]
    rw [inner_add_rho_one_left H ρ, hsym x' x]; ring
  have hquad_H : (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ - ⟪x', H.toEuclideanLin x⟫_ℝ +
      (1 / 2 : ℝ) * ⟪x', H.toEuclideanLin x'⟫_ℝ =
      (1 / 2 : ℝ) * ⟪x - x', H.toEuclideanLin (x - x')⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ← hsym x x',
      real_inner_comm x' (H.toEuclideanLin x)]; ring
  have hquad_x : ‖x - xk‖ ^ 2 + 2 * ⟪xk, x⟫_ℝ - 2 * ⟪x', x⟫_ℝ + ‖x'‖ ^ 2 - ‖xk‖ ^ 2 =
      ‖x - x'‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_comm xk x, real_inner_comm x' x]; ring
  have hquad_y : ‖y‖ ^ 2 - 2 * ⟪y, y'⟫_ℝ + 2 * ⟪yk, y'⟫_ℝ + ‖y' - yk‖ ^ 2 - ‖yk‖ ^ 2 =
      ‖y - y'‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_comm yk y', real_inner_comm y' y]; ring
  simp only [regPrimalObj_apply, qpObjective_apply, regDualObj_apply]
  have hcomb : (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ + ⟪g, x⟫_ℝ + (ρ / 2 : ℝ) * ‖x - xk‖ ^ 2 +
      (δ / 2 : ℝ) * ‖y‖ ^ 2 - (⟪b, y'⟫_ℝ - (1 / 2 : ℝ) * ⟪x', H.toEuclideanLin x'⟫_ℝ -
      (ρ / 2 : ℝ) * ‖x'‖ ^ 2 - (δ / 2 : ℝ) * ‖y' - yk‖ ^ 2 + (ρ / 2 : ℝ) * ‖xk‖ ^ 2 +
      (δ / 2 : ℝ) * ‖yk‖ ^ 2) =
      ((1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ - ⟪x', H.toEuclideanLin x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪x', H.toEuclideanLin x'⟫_ℝ) +
      (ρ / 2 : ℝ) * (‖x - xk‖ ^ 2 + 2 * ⟪xk, x⟫_ℝ - 2 * ⟪x', x⟫_ℝ + ‖x'‖ ^ 2 - ‖xk‖ ^ 2) +
      (δ / 2 : ℝ) * (‖y‖ ^ 2 - 2 * ⟪y, y'⟫_ℝ + 2 * ⟪yk, y'⟫_ℝ + ‖y' - yk‖ ^ 2 - ‖yk‖ ^ 2) +
      ∑ i : Fin dPos, x (Sum.inr i) * s' i := by linear_combination hgx_by'
  rw [hcomb, hquad_H, hquad_x, hquad_y, inner_add_rho_one, real_inner_self_eq_norm_sq]; ring

/-- Single-point regularized duality gap identity: for symmetric $H$, under `IsRegPrimalFeasible`
and `IsRegDualFeasible` at `(x, y, s)`, the duality gap equals
$\mathbf{x}_{\mathcal{C}}^T \mathbf{s}$. -/
theorem lemma2_regDualityGap_eq_complementarity {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.IsSymm)
    {g : PrimalSpace dFree dPos} {A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ}
    {b : DualSpace m} {ρ δ : ℝ} {xk x : PrimalSpace dFree dPos} {yk y : DualSpace m}
    {s : Fin dPos → ℝ} (hp : IsRegPrimalFeasible A b δ yk x y)
    (hd : IsRegDualFeasible H g A ρ xk x y s) :
    regPrimalObj H g ρ δ xk x y - regDualObj H b ρ δ xk yk x y =
      ∑ i : Fin dPos, x (Sum.inr i) * s i := by
  have hgap := regPrimalObj_sub_regDualObj_eq hH hp.1 hd.1
  simpa only [sub_self, map_zero, inner_zero_right, mul_zero, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add] using hgap

/-- Weak duality between `regDualObj` and `regPrimalObj` when $H \succeq 0$, $\rho \ge 0$, and
$\delta \ge 0$. -/
theorem regDualObj_le_regPrimalObj {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    {g : PrimalSpace dFree dPos} {A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ}
    {b : DualSpace m} {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) {xk x x' : PrimalSpace dFree dPos}
    {yk y y' : DualSpace m} {s' : Fin dPos → ℝ} (hp : IsRegPrimalFeasible A b δ yk x y)
    (hd : IsRegDualFeasible H g A ρ xk x' y' s') :
    regDualObj H b ρ δ xk yk x' y' ≤ regPrimalObj H g ρ δ xk x y := by
  have hgap := regPrimalObj_sub_regDualObj_eq hH.isHermitian.isSymm hp.1 hd.1
  have hH_nn : 0 ≤ ⟪x - x', H.toEuclideanLin (x - x')⟫_ℝ :=
    (Matrix.isPositive_toEuclideanLin_iff.mpr hH).inner_nonneg_right (x - x')
  have hHR_nn : 0 ≤ ⟪x - x', (H + ρ • 1).toEuclideanLin (x - x')⟫_ℝ := by
    rw [inner_add_rho_one]; exact add_nonneg hH_nn (mul_nonneg hρ real_inner_self_nonneg)
  have hy_nn : 0 ≤ (δ / 2 : ℝ) * ‖y - y'‖ ^ 2 :=
    mul_nonneg (div_nonneg hδ zero_le_two) (sq_nonneg _)
  have hcomp_nn : 0 ≤ ∑ i : Fin dPos, x (Sum.inr i) * s' i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp.2 i) (hd.2 i)
  linarith

/-- Strong duality at regularized KKT points when $H \succeq 0$. -/
theorem regDualObj_eq_regPrimalObj_of_isRegPrimalDualKKT {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    {g : PrimalSpace dFree dPos} {A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ}
    {b : DualSpace m} {ρ δ : ℝ} {xk x : PrimalSpace dFree dPos} {yk y : DualSpace m}
    {s : Fin dPos → ℝ} (hkkt : IsRegPrimalDualKKT H g A b ρ δ xk yk x y s) :
    regDualObj H b ρ δ xk yk x y = regPrimalObj H g ρ δ xk x y := by
  have hgap := lemma2_regDualityGap_eq_complementarity hH.isHermitian.isSymm
    hkkt.primalFeasible hkkt.dualFeasible
  have hzero : ∑ i : Fin dPos, x (Sum.inr i) * s i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ mul_comm (x (Sum.inr i)) (s i) ▸ hkkt.2.2.2.2 i
  linarith

/-- Every regularized KKT point `(x, y, s)` minimizes `regPrimalObj` over the primal-feasible set
when $H \succeq 0$, $\rho \ge 0$, and $\delta \ge 0$. -/
theorem isMinOn_regPrimalObj_of_isRegPrimalDualKKT {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    {g : PrimalSpace dFree dPos} {A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ}
    {b : DualSpace m} {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    {xk x : PrimalSpace dFree dPos} {yk y : DualSpace m} {s : Fin dPos → ℝ}
    (hkkt : IsRegPrimalDualKKT H g A b ρ δ xk yk x y s) :
    IsMinOn (fun p : PrimalSpace dFree dPos × DualSpace m ↦ regPrimalObj H g ρ δ xk p.1 p.2)
      {p | IsRegPrimalFeasible A b δ yk p.1 p.2} (x, y) := by
  intro p hp
  change regPrimalObj H g ρ δ xk x y ≤ regPrimalObj H g ρ δ xk p.1 p.2
  rw [← regDualObj_eq_regPrimalObj_of_isRegPrimalDualKKT hH hkkt]
  exact regDualObj_le_regPrimalObj hH hρ hδ hp hkkt.dualFeasible

/-- Equivalence between evaluating the proximal operator `saddleProxOp H g A b ρ δ` at `(xk, yk)`
and minimizing the strictly convex regularized primal quadratic objective `regPrimalObj` when
$H \succeq 0$, $\rho > 0$, and $\delta > 0$. -/
theorem eq_saddleProxOp_iff_isMinOn_regPrimalObj {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (xk : PrimalSpace dFree dPos) (yk : DualSpace m)
    (x : PrimalSpace dFree dPos) (y : DualSpace m) :
    WithLp.toLp 2 (x, y) = saddleProxOp H g A b ρ δ (WithLp.toLp 2 (xk, yk)) ↔
      IsRegPrimalFeasible A b δ yk x y ∧
        IsMinOn (fun p : PrimalSpace dFree dPos × DualSpace m ↦ regPrimalObj H g ρ δ xk p.1 p.2)
          {p | IsRegPrimalFeasible A b δ yk p.1 p.2} (x, y) := by
  constructor
  · intro hprox
    obtain ⟨s, hkkt⟩ := (eq_saddleProxOp_iff_exists_regKKT hH g A b hρ hδ xk yk x y).mp hprox
    exact ⟨hkkt.primalFeasible, isMinOn_regPrimalObj_of_isRegPrimalDualKKT hH hρ.le hδ.le hkkt⟩
  · rintro ⟨hp, hmin⟩
    let zStar := saddleProxOp H g A b ρ δ (WithLp.toLp 2 (xk, yk))
    let xStar : PrimalSpace dFree dPos := zStar.ofLp.1
    let yStar : DualSpace m := zStar.ofLp.2
    have hzStar : WithLp.toLp 2 (xStar, yStar) = zStar := rfl
    obtain ⟨sStar, hkktStar⟩ :=
      (eq_saddleProxOp_iff_exists_regKKT hH g A b hρ hδ xk yk xStar yStar).mp hzStar
    have hle : regPrimalObj H g ρ δ xk x y ≤ regPrimalObj H g ρ δ xk xStar yStar :=
      hmin hkktStar.primalFeasible
    have hdual_eq := regDualObj_eq_regPrimalObj_of_isRegPrimalDualKKT hH hkktStar
    have hgap := regPrimalObj_sub_regDualObj_eq hH.isHermitian.isSymm hp.1 hkktStar.2.2.1
    have hH_nn : 0 ≤ ⟪x - xStar, H.toEuclideanLin (x - xStar)⟫_ℝ :=
      (Matrix.isPositive_toEuclideanLin_iff.mpr hH).inner_nonneg_right (x - xStar)
    have hcomp_nn : 0 ≤ ∑ i : Fin dPos, x (Sum.inr i) * sStar i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp.2 i) (hkktStar.2.2.2.1 i)
    rw [inner_add_rho_one, real_inner_self_eq_norm_sq] at hgap
    have hnx : ‖x - xStar‖ ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg ‖x - xStar‖, sq_nonneg ‖y - yStar‖]
    have hny : ‖y - yStar‖ ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg ‖x - xStar‖, sq_nonneg ‖y - yStar‖]
    have hx_eq : x = xStar := sub_eq_zero.mp <| norm_eq_zero.mp <|
      sq_eq_zero_iff.mp (le_antisymm hnx (sq_nonneg _))
    have hy_eq : y = yStar := sub_eq_zero.mp <| norm_eq_zero.mp <|
      sq_eq_zero_iff.mp (le_antisymm hny (sq_nonneg _))
    rw [hx_eq, hy_eq, hzStar]

/-- Explicit 1D counterexample ($d_{\mathrm{free}} = 0, d_{\mathrm{pos}} = 1, m = 1$) showing
that the un-squared and un-shifted dual objective expression produces an objective difference of
`5 ≠ 6 = ∑ i, x (Sum.inr i) * s i` despite primal–dual feasibility and nonempty saddle zero set. -/
theorem exists_counterexample_lemma2_literal :
    ∃ (H : Matrix (Fin 0 ⊕ Fin 1) (Fin 0 ⊕ Fin 1) ℝ) (g : PrimalSpace 0 1)
      (A : Matrix (Fin 1) (Fin 0 ⊕ Fin 1) ℝ) (b : DualSpace 1) (ρ δ : ℝ)
      (xk x : PrimalSpace 0 1) (yk y : DualSpace 1) (s : Fin 1 → ℝ),
      H.PosSemidef ∧ 0 < ρ ∧ 0 < δ ∧
      (MonotoneOperator.zeroSet (saddleOperator H g A b)).Nonempty ∧
      IsRegPrimalFeasible A b δ yk x y ∧ IsRegDualFeasible H g A ρ xk x y s ∧
      (qpObjective H g x + (ρ / 2 : ℝ) * ‖x - xk‖ ^ 2 + (δ / 2 : ℝ) * ‖y‖ ^ 2 -
        (⟪b, y⟫_ℝ - (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ -
          (ρ / 2 : ℝ) * ‖x‖ - (δ / 2 : ℝ) * ‖y - yk‖)) = 5 ∧
      (∑ i : Fin 1, x (Sum.inr i) * s i) = 6 ∧ (5 : ℝ) ≠ 6 := by
  let H : Matrix (Fin 0 ⊕ Fin 1) (Fin 0 ⊕ Fin 1) ℝ := 0
  let g : PrimalSpace 0 1 := 0
  let A : Matrix (Fin 1) (Fin 0 ⊕ Fin 1) ℝ :=
    Matrix.of (fun _ : Fin 1 ↦ Sum.elim Fin.elim0 (fun _ : Fin 1 ↦ (1 : ℝ)))
  let b : DualSpace 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let xk : PrimalSpace 0 1 := 0; let yk : DualSpace 1 := 0
  let x : PrimalSpace 0 1 := WithLp.toLp 2 (Sum.elim Fin.elim0 (fun _ : Fin 1 ↦ (2 : ℝ)))
  let y : DualSpace 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))
  let s : Fin 1 → ℝ := fun _ ↦ 3
  let xStar : PrimalSpace 0 1 := WithLp.toLp 2 (Sum.elim Fin.elim0 (fun _ : Fin 1 ↦ (1 : ℝ)))
  have hzero : WithLp.toLp 2 (xStar, (0 : DualSpace 1)) ∈
      MonotoneOperator.zeroSet (saddleOperator H g A b) := by
    rw [mem_zeroSet_saddleOperator_iff_exists_kkt]
    refine ⟨fun _ ↦ 0, ?_⟩
    rw [isQPPrimalDualKKT_iff]
    refine ⟨?_, fun i ↦ by fin_cases i; simp [xStar], ?_, fun _ ↦ le_rfl, fun _ ↦ zero_mul _⟩
    · ext j; fin_cases j
      simp [A, xStar, b, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · ext (i | i)
      · exact i.elim0
      · fin_cases i; simp [H, g, A]
  refine ⟨H, g, A, b, 1, 1, xk, x, yk, y, s, PosSemidef.zero, zero_lt_one, zero_lt_one,
    ⟨_, hzero⟩, ?_, ?_, ?_, ?_, by norm_num⟩
  · refine ⟨?_, fun i ↦ by fin_cases i; simp [x]⟩
    ext j; fin_cases j
    simp [A, x, y, yk, b, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; norm_num
  · refine ⟨?_, fun i ↦ by fin_cases i; simp [s]⟩
    ext (i | i)
    · exact i.elim0
    · fin_cases i; simp [H, g, xk, x, A, y, s, Matrix.mulVec, dotProduct]; norm_num
  · have hx_norm : ‖x‖ = 2 := by rw [EuclideanSpace.norm_eq]; simp [x, Fintype.sum_sum_type]
    have hy_norm : ‖y‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [y]
    have hby : ⟪b, y⟫_ℝ = -1 := by rw [PiLp.inner_apply]; simp [b, y]
    simp only [qpObjective_apply, H, g, xk, yk, Matrix.toLpLin_apply, Matrix.zero_mulVec,
      WithLp.toLp_zero, inner_zero_right, inner_zero_left, add_zero, sub_zero, hx_norm, hy_norm,
      hby]
    norm_num
  · simp [x, s]; norm_num

end RegularizedQP

/-! ### 2. Regularized Barrier Lagrangian, IPM Map $F_k^{\mu,\sigma}$, and Newton Elimination -/

section BarrierAndNewton

/-- Regularized logarithmic barrier Lagrangian $\mathcal{L}_k^\mu(\mathbf{x}, \mathbf{y})$. -/
noncomputable def regBarrierLagrangian {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ) (b : DualSpace m) (ρ δ μ : ℝ)
    (xk : PrimalSpace dFree dPos) (yk : DualSpace m) (x : PrimalSpace dFree dPos)
    (y : DualSpace m) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, (H + ρ • 1).toEuclideanLin x⟫_ℝ + (δ / 2 : ℝ) * ‖y‖ ^ 2 +
    ⟪g - ρ • xk, x⟫_ℝ - ⟪y, A.toEuclideanLin x + δ • (y - yk) - b⟫_ℝ -
    μ * ∑ i : Fin dPos, Real.log (x (Sum.inr i))

/-- Definitional unfolding of `regBarrierLagrangian`. -/
theorem regBarrierLagrangian_def {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ) (b : DualSpace m) (ρ δ μ : ℝ)
    (xk : PrimalSpace dFree dPos) (yk : DualSpace m) :
    regBarrierLagrangian H g A b ρ δ μ xk yk = fun x y ↦
      (1 / 2 : ℝ) * ⟪x, (H + ρ • 1).toEuclideanLin x⟫_ℝ + (δ / 2 : ℝ) * ‖y‖ ^ 2 +
        ⟪g - ρ • xk, x⟫_ℝ - ⟪y, A.toEuclideanLin x + δ • (y - yk) - b⟫_ℝ -
        μ * ∑ i : Fin dPos, Real.log (x (Sum.inr i)) := by
  rfl

/-- Evaluation formula for `regBarrierLagrangian`. -/
@[simp, grind =]
theorem regBarrierLagrangian_apply {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ) (b : DualSpace m) (ρ δ μ : ℝ)
    (xk : PrimalSpace dFree dPos) (yk : DualSpace m) (x : PrimalSpace dFree dPos)
    (y : DualSpace m) :
    regBarrierLagrangian H g A b ρ δ μ xk yk x y =
      (1 / 2 : ℝ) * ⟪x, (H + ρ • 1).toEuclideanLin x⟫_ℝ + (δ / 2 : ℝ) * ‖y‖ ^ 2 +
        ⟪g - ρ • xk, x⟫_ℝ - ⟪y, A.toEuclideanLin x + δ • (y - yk) - b⟫_ℝ -
        μ * ∑ i : Fin dPos, Real.log (x (Sum.inr i)) := by
  rfl

/-- Nonlinear primal–dual interior-point KKT map $F_k^{\mu, \sigma}(\mathbf{x}, \mathbf{y},
\mathbf{s})$. -/
noncomputable def ipmBarrierMap {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ) (b : DualSpace m) (ρ δ μ σ : ℝ)
    (xk : PrimalSpace dFree dPos) (yk : DualSpace m) (x : PrimalSpace dFree dPos)
    (y : DualSpace m) (s : Fin dPos → ℝ) : ((Fin dFree ⊕ Fin dPos) ⊕ Fin m) ⊕ Fin dPos → ℝ :=
  Matrix.vec3
    ((H + ρ • 1) *ᵥ x.ofLp + (g.ofLp - ρ • xk.ofLp) - Aᵀ *ᵥ y.ofLp -
      Sum.elim (0 : Fin dFree → ℝ) s)
    (A *ᵥ x.ofLp + δ • (y - yk).ofLp - b.ofLp)
    (fun i : Fin dPos ↦ s i * x (Sum.inr i) - σ * μ)

/-- Definitional unfolding of `ipmBarrierMap`. -/
theorem ipmBarrierMap_def {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ) (b : DualSpace m) (ρ δ μ σ : ℝ)
    (xk : PrimalSpace dFree dPos) (yk : DualSpace m) (x : PrimalSpace dFree dPos)
    (y : DualSpace m) (s : Fin dPos → ℝ) :
    ipmBarrierMap H g A b ρ δ μ σ xk yk x y s =
      Matrix.vec3 ((H + ρ • 1) *ᵥ x.ofLp + (g.ofLp - ρ • xk.ofLp) - Aᵀ *ᵥ y.ofLp -
        Sum.elim (0 : Fin dFree → ℝ) s) (A *ᵥ x.ofLp + δ • (y - yk).ofLp - b.ofLp)
        (fun i : Fin dPos ↦ s i * x (Sum.inr i) - σ * μ) := by
  rfl

/-- Evaluation of the dual residual block of `ipmBarrierMap`. -/
@[simp, grind =]
theorem ipmBarrierMap_apply_dual {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ) (b : DualSpace m) (ρ δ μ σ : ℝ)
    (xk : PrimalSpace dFree dPos) (yk : DualSpace m) (x : PrimalSpace dFree dPos)
    (y : DualSpace m) (s : Fin dPos → ℝ) (k : Fin dFree ⊕ Fin dPos) :
    ipmBarrierMap H g A b ρ δ μ σ xk yk x y s (Sum.inl (Sum.inl k)) =
      (((H + ρ • 1) *ᵥ x.ofLp + (g.ofLp - ρ • xk.ofLp) - Aᵀ *ᵥ y.ofLp -
        Sum.elim (0 : Fin dFree → ℝ) s : Fin dFree ⊕ Fin dPos → ℝ) k) := by
  rw [ipmBarrierMap_def]; exact Matrix.vec3_inl_inl _ _ _ k

/-- Evaluation of the primal residual block of `ipmBarrierMap`. -/
@[simp, grind =]
theorem ipmBarrierMap_apply_primal {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ) (b : DualSpace m) (ρ δ μ σ : ℝ)
    (xk : PrimalSpace dFree dPos) (yk : DualSpace m) (x : PrimalSpace dFree dPos)
    (y : DualSpace m) (s : Fin dPos → ℝ) (j : Fin m) :
    ipmBarrierMap H g A b ρ δ μ σ xk yk x y s (Sum.inl (Sum.inr j)) =
      (A *ᵥ x.ofLp + δ • (y - yk).ofLp - b.ofLp) j := by
  rw [ipmBarrierMap_def]; exact Matrix.vec3_inl_inr _ _ _ j

/-- Evaluation of the complementarity block of `ipmBarrierMap`. -/
@[simp, grind =]
theorem ipmBarrierMap_apply_comp {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ) (b : DualSpace m) (ρ δ μ σ : ℝ)
    (xk : PrimalSpace dFree dPos) (yk : DualSpace m) (x : PrimalSpace dFree dPos)
    (y : DualSpace m) (s : Fin dPos → ℝ) (i : Fin dPos) :
    ipmBarrierMap H g A b ρ δ μ σ xk yk x y s (Sum.inr i) = s i * x (Sum.inr i) - σ * μ := by
  rw [ipmBarrierMap_def]; exact Matrix.vec3_inr _ _ _ i

/-- Characterization of roots of `ipmBarrierMap` as the perturbed primal–dual KKT system. -/
theorem ipmBarrierMap_eq_zero_iff {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ) (b : DualSpace m) (ρ δ μ σ : ℝ)
    (xk : PrimalSpace dFree dPos) (yk : DualSpace m) (x : PrimalSpace dFree dPos)
    (y : DualSpace m) (s : Fin dPos → ℝ) :
    ipmBarrierMap H g A b ρ δ μ σ xk yk x y s = 0 ↔
      (H + ρ • 1) *ᵥ x.ofLp + (g.ofLp - ρ • xk.ofLp) - Aᵀ *ᵥ y.ofLp -
        Sum.elim (0 : Fin dFree → ℝ) s = 0 ∧
      A *ᵥ x.ofLp + δ • (y - yk).ofLp - b.ofLp = 0 ∧
      ∀ i : Fin dPos, s i * x (Sum.inr i) = σ * μ := by
  rw [ipmBarrierMap_def, Matrix.vec3_eq_zero_iff]
  simp only [funext_iff, Pi.zero_apply, sub_eq_zero]

private noncomputable def primalDualFstCLM (dFree dPos m : ℕ) :
    PrimalDualSpace dFree dPos m →L[ℝ] PrimalSpace dFree dPos :=
  (ContinuousLinearMap.fst ℝ (PrimalSpace dFree dPos) (DualSpace m)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (PrimalSpace dFree dPos) (DualSpace m)).toContinuousLinearMap

private noncomputable def primalDualSndCLM (dFree dPos m : ℕ) :
    PrimalDualSpace dFree dPos m →L[ℝ] DualSpace m :=
  (ContinuousLinearMap.snd ℝ (PrimalSpace dFree dPos) (DualSpace m)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (PrimalSpace dFree dPos) (DualSpace m)).toContinuousLinearMap

/-- Explicit Fréchet derivative of `regBarrierLagrangian` at any point `(x, y)` with
`∀ i, 0 < x (Sum.inr i)` when $H$ is symmetric. -/
theorem hasFDerivAt_regBarrierLagrangian {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.IsSymm)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) (ρ δ μ : ℝ) (xk : PrimalSpace dFree dPos) (yk : DualSpace m)
    {x : PrimalSpace dFree dPos} (hx : ∀ i : Fin dPos, 0 < x (Sum.inr i)) (y : DualSpace m) :
    HasFDerivAt
      (fun z : PrimalDualSpace dFree dPos m ↦
        regBarrierLagrangian H g A b ρ δ μ xk yk z.ofLp.1 z.ofLp.2)
      (innerSL ℝ (WithLp.toLp 2
        ((H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - Aᵀ.toEuclideanLin y -
          WithLp.toLp 2 (Sum.elim (0 : Fin dFree → ℝ) (fun i : Fin dPos ↦ μ / x (Sum.inr i))),
         -(A.toEuclideanLin x + δ • (y - yk) - b))))
      (WithLp.toLp 2 (x, y)) := by
  let fst := primalDualFstCLM dFree dPos m
  let snd := primalDualSndCLM dFree dPos m
  let T : PrimalSpace dFree dPos →L[ℝ] PrimalSpace dFree dPos :=
    (H + ρ • 1).toEuclideanLin.toContinuousLinearMap
  let AL : PrimalSpace dFree dPos →L[ℝ] DualSpace m := A.toEuclideanLin.toContinuousLinearMap
  let z₀ : PrimalDualSpace dFree dPos m := WithLp.toLp 2 (x, y)
  have hsymT : ∀ u v : PrimalSpace dFree dPos, ⟪u, T v⟫_ℝ = ⟪T u, v⟫_ℝ := by
    have hsymH : H.toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hH)
    intro u v
    change ⟪u, (H + ρ • 1).toEuclideanLin v⟫_ℝ = ⟪(H + ρ • 1).toEuclideanLin u, v⟫_ℝ
    rw [inner_add_rho_one H ρ, inner_add_rho_one_left H ρ, hsymH u v]
  have h1 : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ⟪z.ofLp.1, T z.ofLp.1⟫_ℝ)
      ((innerSL ℝ (T x)).comp fst) z₀ := by
    refine ((fst.hasFDerivAt.inner ℝ (T.comp fst).hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv
      ?_
    ext dz
    change (1 / 2 : ℝ) * (⟪x, T dz.ofLp.1⟫_ℝ + ⟪dz.ofLp.1, T x⟫_ℝ) = ⟪T x, dz.ofLp.1⟫_ℝ
    rw [hsymT x dz.ofLp.1, real_inner_comm dz.ofLp.1 (T x)]; ring
  have h2 : HasFDerivAt (fun z ↦ (δ / 2 : ℝ) * ‖z.ofLp.2‖ ^ 2)
      ((innerSL ℝ (δ • y)).comp snd) z₀ := by
    have hsq : (fun z : PrimalDualSpace dFree dPos m ↦ (δ / 2 : ℝ) * ‖z.ofLp.2‖ ^ 2) =
        (fun z ↦ (δ / 2 : ℝ) * ⟪snd z, snd z⟫_ℝ) := by ext z; rw [real_inner_self_eq_norm_sq]; rfl
    rw [hsq]
    refine ((snd.hasFDerivAt.inner ℝ snd.hasFDerivAt).const_mul (δ / 2 : ℝ)).congr_fderiv ?_
    ext dz
    change (δ / 2 : ℝ) * (⟪y, dz.ofLp.2⟫_ℝ + ⟪dz.ofLp.2, y⟫_ℝ) = ⟪δ • y, dz.ofLp.2⟫_ℝ
    rw [real_inner_smul_left, real_inner_comm dz.ofLp.2 y]; ring
  have h3 : HasFDerivAt (fun z ↦ ⟪g - ρ • xk, z.ofLp.1⟫_ℝ)
      ((innerSL ℝ (g - ρ • xk)).comp fst) z₀ :=
    ((innerSL ℝ (g - ρ • xk)).comp fst).hasFDerivAt
  have h4 : HasFDerivAt (fun z ↦ ⟪z.ofLp.2, AL z.ofLp.1 + δ • (z.ofLp.2 - yk) - b⟫_ℝ)
      ((innerSL ℝ (Aᵀ.toEuclideanLin y)).comp fst +
        (innerSL ℝ (A.toEuclideanLin x + (2 * δ) • y - δ • yk - b)).comp snd) z₀ := by
    have hg_lin : HasFDerivAt (fun z ↦ AL (fst z) + δ • (snd z - yk) - b)
        (AL.comp fst + δ • snd) z₀ := by
      have haff : (fun z : PrimalDualSpace dFree dPos m ↦ AL (fst z) + δ • (snd z - yk) - b) =
          fun z ↦ (AL.comp fst + δ • snd) z + (-(δ • yk + b)) := by
        ext z i; simp; ring
      rw [haff]; exact (AL.comp fst + δ • snd).hasFDerivAt.add_const _
    refine (snd.hasFDerivAt.inner ℝ hg_lin).congr_fderiv ?_
    ext dz
    have hAy : ⟪y, AL dz.ofLp.1⟫_ℝ = ⟪Aᵀ.toEuclideanLin y, dz.ofLp.1⟫_ℝ :=
      (inner_transpose_toEuclideanLin A y dz.ofLp.1).symm
    change ⟪y, AL dz.ofLp.1 + δ • dz.ofLp.2⟫_ℝ +
        ⟪dz.ofLp.2, A.toEuclideanLin x + δ • (y - yk) - b⟫_ℝ =
      ⟪Aᵀ.toEuclideanLin y, dz.ofLp.1⟫_ℝ +
        ⟪A.toEuclideanLin x + (2 * δ) • y - δ • yk - b, dz.ofLp.2⟫_ℝ
    rw [inner_add_right, real_inner_smul_right, hAy]
    simp only [inner_sub_left, inner_add_left, inner_sub_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm dz.ofLp.2 y, real_inner_comm dz.ofLp.2 yk,
      real_inner_comm dz.ofLp.2 (A.toEuclideanLin x), real_inner_comm dz.ofLp.2 b]
    ring
  let sLog : Fin dPos → ℝ := fun i ↦ μ / x (Sum.inr i)
  have h5 : HasFDerivAt (fun z ↦ μ * ∑ i : Fin dPos, Real.log (z.ofLp.1 (Sum.inr i)))
      ((innerSL ℝ (WithLp.toLp 2 (Sum.elim (0 : Fin dFree → ℝ) sLog))).comp fst) z₀ := by
    have hsum_fn : (fun z : PrimalDualSpace dFree dPos m ↦
          μ * ∑ i : Fin dPos, Real.log (fst z (Sum.inr i))) =
        ∑ i : Fin dPos, fun z : PrimalDualSpace dFree dPos m ↦
          μ * Real.log (fst z (Sum.inr i)) := by ext z; simp [Finset.mul_sum]
    have hsum : HasFDerivAt (fun z ↦ μ * ∑ i : Fin dPos, Real.log (fst z (Sum.inr i)))
        (∑ i : Fin dPos, (μ * (x (Sum.inr i))⁻¹) •
          ((innerSL ℝ (EuclideanSpace.single (Sum.inr i) (1 : ℝ))).comp fst)) z₀ := by
      rw [hsum_fn]
      refine HasFDerivAt.sum fun i _ ↦ ?_
      have hcoord : ∀ z : PrimalDualSpace dFree dPos m, fst z (Sum.inr i) =
          ((innerSL ℝ (EuclideanSpace.single (Sum.inr i) (1 : ℝ))).comp fst) z := by
        intro z; simp [EuclideanSpace.inner_single_left]
      simp_rw [hcoord]
      have hlog : HasDerivAt Real.log (x (Sum.inr i))⁻¹
          (((innerSL ℝ (EuclideanSpace.single (Sum.inr i) (1 : ℝ))).comp fst) z₀) := by
        convert Real.hasDerivAt_log (hx i).ne' using 1
        simp [EuclideanSpace.inner_single_left]; rfl
      rw [mul_smul]
      exact (hlog.comp_hasFDerivAt z₀ ((innerSL ℝ
        (EuclideanSpace.single (Sum.inr i) (1 : ℝ))).comp fst).hasFDerivAt).const_mul μ
    refine hsum.congr_fderiv ?_
    ext dz
    rw [FunLike.coe_sum, Finset.sum_apply]
    simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      innerSL_apply_apply, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one,
      one_mul, smul_eq_mul]
    rw [inner_sumElim_zero_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [sLog]; ring
  refine (((h1.add h2).add h3).sub h4).sub h5 |>.congr_fderiv ?_
  ext dz
  change ⟪(H + ρ • 1).toEuclideanLin x, dz.ofLp.1⟫_ℝ + ⟪δ • y, dz.ofLp.2⟫_ℝ +
      ⟪g - ρ • xk, dz.ofLp.1⟫_ℝ -
      (⟪Aᵀ.toEuclideanLin y, dz.ofLp.1⟫_ℝ +
        ⟪A.toEuclideanLin x + (2 * δ) • y - δ • yk - b, dz.ofLp.2⟫_ℝ) -
      ⟪WithLp.toLp 2 (Sum.elim (0 : Fin dFree → ℝ) sLog), dz.ofLp.1⟫_ℝ =
    ⟪(H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - Aᵀ.toEuclideanLin y -
        WithLp.toLp 2 (Sum.elim (0 : Fin dFree → ℝ) sLog), dz.ofLp.1⟫_ℝ +
      ⟪-(A.toEuclideanLin x + δ • (y - yk) - b), dz.ofLp.2⟫_ℝ
  simp only [inner_sub_left, inner_add_left, inner_neg_left, real_inner_smul_left]; ring

/-- Stationarity of `regBarrierLagrangian` at `(x, y)` is equivalent to vanishing of
`ipmBarrierMap` at `σ = 1` and `s i = μ / x (Sum.inr i)`. -/
theorem regBarrierStationarity_iff_ipmBarrierMap {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.IsSymm)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) (ρ δ μ : ℝ) (xk : PrimalSpace dFree dPos) (yk : DualSpace m)
    {x : PrimalSpace dFree dPos} (hx : ∀ i : Fin dPos, 0 < x (Sum.inr i))
    (y : DualSpace m) {s : Fin dPos → ℝ} (hs : ∀ i : Fin dPos, s i = μ / x (Sum.inr i)) :
    HasFDerivAt
        (fun z : PrimalDualSpace dFree dPos m ↦
          regBarrierLagrangian H g A b ρ δ μ xk yk z.ofLp.1 z.ofLp.2)
        (0 : PrimalDualSpace dFree dPos m →L[ℝ] ℝ) (WithLp.toLp 2 (x, y)) ↔
      ipmBarrierMap H g A b ρ δ μ 1 xk yk x y s = 0 := by
  have hf := hasFDerivAt_regBarrierLagrangian hH g A b ρ δ μ xk yk hx y
  have hs_fun : (fun i : Fin dPos ↦ μ / x (Sum.inr i)) = s := funext fun i ↦ (hs i).symm
  rw [hs_fun] at hf
  rw [ipmBarrierMap_eq_zero_iff]
  constructor
  · intro h0
    let v : PrimalDualSpace dFree dPos m := WithLp.toLp 2
      ((H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - Aᵀ.toEuclideanLin y -
        WithLp.toLp 2 (Sum.elim (0 : Fin dFree → ℝ) s),
       -(A.toEuclideanLin x + δ • (y - yk) - b))
    have heq : innerSL ℝ (E := PrimalDualSpace dFree dPos m) v = 0 := hf.unique h0
    have hv : ⟪v, v⟫_ℝ = 0 := DFunLike.congr_fun heq v
    have hvec : v = 0 := inner_self_eq_zero.mp hv
    have hpair := congrArg WithLp.ofLp hvec
    simp only [v, WithLp.ofLp_zero, Prod.mk_eq_zero, neg_eq_zero] at hpair
    refine ⟨?_, ?_, fun i ↦ ?_⟩
    · rw [regDual_stationarity_eq_zero_iff]; exact sub_eq_zero.mp hpair.1
    · exact sub_eq_zero.mpr ((regPrimal_eq_iff A b δ x yk y).mpr hpair.2)
    · rw [hs i, one_mul, div_mul_cancel₀ _ (hx i).ne']
  · rintro ⟨hd, hp, _⟩
    have hd_lin : (H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - Aᵀ.toEuclideanLin y -
        WithLp.toLp 2 (Sum.elim (0 : Fin dFree → ℝ) s) = 0 :=
      sub_eq_zero.mpr ((regDual_stationarity_eq_zero_iff H g ρ xk x (Aᵀ.toEuclideanLin y) s).mp hd)
    have hp_lin : A.toEuclideanLin x + δ • (y - yk) - b = 0 :=
      (regPrimal_eq_iff A b δ x yk y).mp (sub_eq_zero.mp hp)
    have hvec : WithLp.toLp 2
        ((H + ρ • 1).toEuclideanLin x + (g - ρ • xk) - Aᵀ.toEuclideanLin y -
          WithLp.toLp 2 (Sum.elim (0 : Fin dFree → ℝ) s),
         -(A.toEuclideanLin x + δ • (y - yk) - b)) = 0 := by
      rw [hd_lin, hp_lin, neg_zero]; rfl
    rwa [hvec, map_zero] at hf

/-- Explicit gradient-equation equivalence between the regularized barrier KKT equations and
`ipmBarrierMap` with `σ = 1` and `s i = μ / x (Sum.inr i)`. -/
theorem regBarrierStationarity_equations_iff_ipmBarrierMap {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ) (b : DualSpace m) (ρ δ μ : ℝ)
    (xk : PrimalSpace dFree dPos) (yk : DualSpace m)
    {x : PrimalSpace dFree dPos} (hx : ∀ i : Fin dPos, 0 < x (Sum.inr i))
    (y : DualSpace m) {s : Fin dPos → ℝ} (hs : ∀ i : Fin dPos, s i = μ / x (Sum.inr i)) :
    ((H + ρ • 1) *ᵥ x.ofLp + (g.ofLp - ρ • xk.ofLp) - Aᵀ *ᵥ y.ofLp -
        Sum.elim (0 : Fin dFree → ℝ) (fun i : Fin dPos ↦ μ / x (Sum.inr i)) = 0 ∧
      A *ᵥ x.ofLp + δ • (y - yk).ofLp - b.ofLp = 0) ↔
      ipmBarrierMap H g A b ρ δ μ 1 xk yk x y s = 0 := by
  have hs_fun : (fun i : Fin dPos ↦ μ / x (Sum.inr i)) = s := funext fun i ↦ (hs i).symm
  rw [hs_fun, ipmBarrierMap_eq_zero_iff]
  refine ⟨fun ⟨hd, hp⟩ ↦ ⟨hd, hp, fun i ↦ ?_⟩, fun ⟨hd, hp, _⟩ ↦ ⟨hd, hp⟩⟩
  rw [hs i, one_mul, div_mul_cancel₀ _ (hx i).ne']

/-- Unreduced $3 \times 3$ block Jacobian matrix of `ipmBarrierMap` at `(x, y, s)`. -/
noncomputable def unreducedIPMNewtonMatrix {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (A : Matrix (Fin m)
      (Fin dFree ⊕ Fin dPos) ℝ) (ρ δ : ℝ) (x : PrimalSpace dFree dPos) (s : Fin dPos → ℝ) :
    Matrix (((Fin dFree ⊕ Fin dPos) ⊕ Fin m) ⊕ Fin dPos)
      (((Fin dFree ⊕ Fin dPos) ⊕ Fin m) ⊕ Fin dPos) ℝ :=
  Matrix.fromBlocks3 (H + ρ • 1) (-Aᵀ)
    (Matrix.fromRows (0 : Matrix (Fin dFree) (Fin dPos) ℝ)
      (-1 : Matrix (Fin dPos) (Fin dPos) ℝ))
    A (δ • 1) 0
    (Matrix.fromCols (0 : Matrix (Fin dPos) (Fin dFree) ℝ) (Matrix.diagonal s)) 0
    (Matrix.diagonal (fun i : Fin dPos ↦ x (Sum.inr i)))

/-- Definitional unfolding of `unreducedIPMNewtonMatrix`. -/
theorem unreducedIPMNewtonMatrix_def {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (A : Matrix (Fin m)
      (Fin dFree ⊕ Fin dPos) ℝ) (ρ δ : ℝ) (x : PrimalSpace dFree dPos) (s : Fin dPos → ℝ) :
    unreducedIPMNewtonMatrix H A ρ δ x s =
      Matrix.fromBlocks3 (H + ρ • 1) (-Aᵀ)
        (Matrix.fromRows (0 : Matrix (Fin dFree) (Fin dPos) ℝ)
          (-1 : Matrix (Fin dPos) (Fin dPos) ℝ))
        A (δ • 1) 0
        (Matrix.fromCols (0 : Matrix (Fin dPos) (Fin dFree) ℝ) (Matrix.diagonal s)) 0
        (Matrix.diagonal (fun i : Fin dPos ↦ x (Sum.inr i))) := by
  rfl

/-- Top-left `(1, 1)` block entry of `unreducedIPMNewtonMatrix`. -/
@[simp, grind =]
theorem unreducedIPMNewtonMatrix_apply₁₁ {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (A : Matrix (Fin m)
      (Fin dFree ⊕ Fin dPos) ℝ) (ρ δ : ℝ) (x : PrimalSpace dFree dPos) (s : Fin dPos → ℝ)
    (i j : Fin dFree ⊕ Fin dPos) :
    unreducedIPMNewtonMatrix H A ρ δ x s (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) =
      H i j + if i = j then ρ else 0 := by
  rw [unreducedIPMNewtonMatrix_def, Matrix.fromBlocks3_apply₁₁]; simp [Matrix.one_apply]

/-- Top-middle `(1, 2)` block entry of `unreducedIPMNewtonMatrix`. -/
@[simp, grind =]
theorem unreducedIPMNewtonMatrix_apply₁₂ {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (A : Matrix (Fin m)
      (Fin dFree ⊕ Fin dPos) ℝ) (ρ δ : ℝ) (x : PrimalSpace dFree dPos) (s : Fin dPos → ℝ)
    (i : Fin dFree ⊕ Fin dPos) (j : Fin m) :
    unreducedIPMNewtonMatrix H A ρ δ x s (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) =
      -A j i := by
  rw [unreducedIPMNewtonMatrix_def, Matrix.fromBlocks3_apply₁₂]; rfl

/-- Top-right `(1, 3)` block entry of `unreducedIPMNewtonMatrix`. -/
@[simp, grind =]
theorem unreducedIPMNewtonMatrix_apply₁₃ {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (A : Matrix (Fin m)
      (Fin dFree ⊕ Fin dPos) ℝ) (ρ δ : ℝ) (x : PrimalSpace dFree dPos) (s : Fin dPos → ℝ)
    (i : Fin dFree ⊕ Fin dPos) (j : Fin dPos) :
    unreducedIPMNewtonMatrix H A ρ δ x s (Sum.inl (Sum.inl i)) (Sum.inr j) =
      Matrix.fromRows (0 : Matrix (Fin dFree) (Fin dPos) ℝ)
        (-1 : Matrix (Fin dPos) (Fin dPos) ℝ) i j := by
  rw [unreducedIPMNewtonMatrix_def, Matrix.fromBlocks3_apply₁₃]

/-- Middle-left `(2, 1)` block entry of `unreducedIPMNewtonMatrix`. -/
@[simp, grind =]
theorem unreducedIPMNewtonMatrix_apply₂₁ {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (A : Matrix (Fin m)
      (Fin dFree ⊕ Fin dPos) ℝ) (ρ δ : ℝ) (x : PrimalSpace dFree dPos) (s : Fin dPos → ℝ)
    (i : Fin m) (j : Fin dFree ⊕ Fin dPos) :
    unreducedIPMNewtonMatrix H A ρ δ x s (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl j)) =
      A i j := by
  rw [unreducedIPMNewtonMatrix_def, Matrix.fromBlocks3_apply₂₁]

/-- Center `(2, 2)` block entry of `unreducedIPMNewtonMatrix`. -/
@[simp, grind =]
theorem unreducedIPMNewtonMatrix_apply₂₂ {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (A : Matrix (Fin m)
      (Fin dFree ⊕ Fin dPos) ℝ) (ρ δ : ℝ) (x : PrimalSpace dFree dPos) (s : Fin dPos → ℝ)
    (i j : Fin m) :
    unreducedIPMNewtonMatrix H A ρ δ x s (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) =
      if i = j then δ else 0 := by
  rw [unreducedIPMNewtonMatrix_def, Matrix.fromBlocks3_apply₂₂]; simp [Matrix.one_apply]

/-- Middle-right `(2, 3)` block entry of `unreducedIPMNewtonMatrix`. -/
@[simp, grind =]
theorem unreducedIPMNewtonMatrix_apply₂₃ {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (A : Matrix (Fin m)
      (Fin dFree ⊕ Fin dPos) ℝ) (ρ δ : ℝ) (x : PrimalSpace dFree dPos) (s : Fin dPos → ℝ)
    (i : Fin m) (j : Fin dPos) :
    unreducedIPMNewtonMatrix H A ρ δ x s (Sum.inl (Sum.inr i)) (Sum.inr j) = 0 := by
  rw [unreducedIPMNewtonMatrix_def, Matrix.fromBlocks3_apply₂₃]; rfl

/-- Bottom-left `(3, 1)` block entry of `unreducedIPMNewtonMatrix`. -/
@[simp, grind =]
theorem unreducedIPMNewtonMatrix_apply₃₁ {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (A : Matrix (Fin m)
      (Fin dFree ⊕ Fin dPos) ℝ) (ρ δ : ℝ) (x : PrimalSpace dFree dPos) (s : Fin dPos → ℝ)
    (i : Fin dPos) (j : Fin dFree ⊕ Fin dPos) :
    unreducedIPMNewtonMatrix H A ρ δ x s (Sum.inr i) (Sum.inl (Sum.inl j)) =
      Matrix.fromCols (0 : Matrix (Fin dPos) (Fin dFree) ℝ) (Matrix.diagonal s) i j := by
  rw [unreducedIPMNewtonMatrix_def, Matrix.fromBlocks3_apply₃₁]

/-- Bottom-middle `(3, 2)` block entry of `unreducedIPMNewtonMatrix`. -/
@[simp, grind =]
theorem unreducedIPMNewtonMatrix_apply₃₂ {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (A : Matrix (Fin m)
      (Fin dFree ⊕ Fin dPos) ℝ) (ρ δ : ℝ) (x : PrimalSpace dFree dPos) (s : Fin dPos → ℝ)
    (i : Fin dPos) (j : Fin m) :
    unreducedIPMNewtonMatrix H A ρ δ x s (Sum.inr i) (Sum.inl (Sum.inr j)) = 0 := by
  rw [unreducedIPMNewtonMatrix_def, Matrix.fromBlocks3_apply₃₂]; rfl

/-- Bottom-right `(3, 3)` block entry of `unreducedIPMNewtonMatrix`. -/
@[simp, grind =]
theorem unreducedIPMNewtonMatrix_apply₃₃ {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (A : Matrix (Fin m)
      (Fin dFree ⊕ Fin dPos) ℝ) (ρ δ : ℝ) (x : PrimalSpace dFree dPos) (s : Fin dPos → ℝ)
    (i j : Fin dPos) :
    unreducedIPMNewtonMatrix H A ρ δ x s (Sum.inr i) (Sum.inr j) =
      if i = j then x (Sum.inr i) else 0 := by
  rw [unreducedIPMNewtonMatrix_def, Matrix.fromBlocks3_apply₃₃]; simp [Matrix.diagonal_apply]

/-- Reduced $2 \times 2$ block Newton matrix $\mathcal{N}_{\rho,\delta,\Theta}$ obtained after
eliminating $\Delta \mathbf{s}$. -/
noncomputable def reducedIPMNewtonMatrix {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (A : Matrix (Fin m)
      (Fin dFree ⊕ Fin dPos) ℝ) (ρ δ : ℝ) (x : PrimalSpace dFree dPos) (s : Fin dPos → ℝ) :
    Matrix ((Fin dFree ⊕ Fin dPos) ⊕ Fin m) ((Fin dFree ⊕ Fin dPos) ⊕ Fin m) ℝ :=
  Matrix.fromBlocks
    (H + ρ • 1 +
      Matrix.diagonal (Sum.elim (0 : Fin dFree → ℝ) (fun i : Fin dPos ↦ s i / x (Sum.inr i))))
    (-Aᵀ) A (δ • 1)

/-- Definitional unfolding of `reducedIPMNewtonMatrix`. -/
theorem reducedIPMNewtonMatrix_def {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (A : Matrix (Fin m)
      (Fin dFree ⊕ Fin dPos) ℝ) (ρ δ : ℝ) (x : PrimalSpace dFree dPos) (s : Fin dPos → ℝ) :
    reducedIPMNewtonMatrix H A ρ δ x s =
      Matrix.fromBlocks
        (H + ρ • 1 +
          Matrix.diagonal
            (Sum.elim (0 : Fin dFree → ℝ) (fun i : Fin dPos ↦ s i / x (Sum.inr i))))
        (-Aᵀ) A (δ • 1) := by
  rfl

/-- Top-left `(1, 1)` block entry of `reducedIPMNewtonMatrix`. -/
@[simp, grind =]
theorem reducedIPMNewtonMatrix_apply₁₁ {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (A : Matrix (Fin m)
      (Fin dFree ⊕ Fin dPos) ℝ) (ρ δ : ℝ) (x : PrimalSpace dFree dPos) (s : Fin dPos → ℝ)
    (i j : Fin dFree ⊕ Fin dPos) :
    reducedIPMNewtonMatrix H A ρ δ x s (Sum.inl i) (Sum.inl j) =
      H i j + (if i = j then ρ else 0) +
        if i = j then Sum.elim (0 : Fin dFree → ℝ) (fun k : Fin dPos ↦ s k / x (Sum.inr k)) i
        else 0 := by
  rw [reducedIPMNewtonMatrix_def, Matrix.fromBlocks_apply₁₁]
  simp [Matrix.one_apply, Matrix.diagonal_apply]

/-- Top-right `(1, 2)` block entry of `reducedIPMNewtonMatrix`. -/
@[simp, grind =]
theorem reducedIPMNewtonMatrix_apply₁₂ {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (A : Matrix (Fin m)
      (Fin dFree ⊕ Fin dPos) ℝ) (ρ δ : ℝ) (x : PrimalSpace dFree dPos) (s : Fin dPos → ℝ)
    (i : Fin dFree ⊕ Fin dPos) (j : Fin m) :
    reducedIPMNewtonMatrix H A ρ δ x s (Sum.inl i) (Sum.inr j) = -A j i := by
  rfl

/-- Bottom-left `(2, 1)` block entry of `reducedIPMNewtonMatrix`. -/
@[simp, grind =]
theorem reducedIPMNewtonMatrix_apply₂₁ {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (A : Matrix (Fin m)
      (Fin dFree ⊕ Fin dPos) ℝ) (ρ δ : ℝ) (x : PrimalSpace dFree dPos) (s : Fin dPos → ℝ)
    (i : Fin m) (j : Fin dFree ⊕ Fin dPos) :
    reducedIPMNewtonMatrix H A ρ δ x s (Sum.inr i) (Sum.inl j) = A i j := by
  rfl

/-- Bottom-right `(2, 2)` block entry of `reducedIPMNewtonMatrix`. -/
@[simp, grind =]
theorem reducedIPMNewtonMatrix_apply₂₂ {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ) (A : Matrix (Fin m)
      (Fin dFree ⊕ Fin dPos) ℝ) (ρ δ : ℝ) (x : PrimalSpace dFree dPos) (s : Fin dPos → ℝ)
    (i j : Fin m) :
    reducedIPMNewtonMatrix H A ρ δ x s (Sum.inr i) (Sum.inr j) = if i = j then δ else 0 := by
  rw [reducedIPMNewtonMatrix_def, Matrix.fromBlocks_apply₂₂]; simp [Matrix.one_apply]

private lemma fromRows_zero_negOne_mulVec {dFree dPos : ℕ} (v : Fin dPos → ℝ) :
    Matrix.fromRows (0 : Matrix (Fin dFree) (Fin dPos) ℝ)
      (-1 : Matrix (Fin dPos) (Fin dPos) ℝ) *ᵥ v = -Sum.elim (0 : Fin dFree → ℝ) v := by
  ext (i | i) <;> simp [Matrix.neg_mulVec]

private lemma fromCols_zero_diag_mulVec {dFree dPos : ℕ} (s : Fin dPos → ℝ)
    (dx : Fin dFree ⊕ Fin dPos → ℝ) :
    Matrix.fromCols (0 : Matrix (Fin dPos) (Fin dFree) ℝ) (Matrix.diagonal s) *ᵥ dx =
      fun i : Fin dPos ↦ s i * dx (Sum.inr i) := by
  ext i
  rw [← Sum.elim_comp_inl_inr dx, Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec, zero_add,
    Matrix.mulVec_diagonal]
  rfl

private lemma diag_mulVec_eq {n : ℕ} (v w : Fin n → ℝ) :
    Matrix.diagonal v *ᵥ w = fun i : Fin n ↦ v i * w i := by
  ext i; rw [Matrix.mulVec_diagonal]

/-- Exact block-elimination equivalence between the unreduced $3 \times 3$ Newton system and the
reduced $2 \times 2$ Newton system with `reducedIPMNewtonMatrix`, whenever
`∀ i, x (Sum.inr i) ≠ 0`. -/
theorem unreducedIPMNewton_eq_iff_reducedIPMNewton {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (ρ δ : ℝ) {x : PrimalSpace dFree dPos} {s : Fin dPos → ℝ}
    (hx : ∀ i : Fin dPos, x (Sum.inr i) ≠ 0)
    (dx : Fin dFree ⊕ Fin dPos → ℝ) (dy : Fin m → ℝ) (ds : Fin dPos → ℝ)
    (ξd : Fin dFree ⊕ Fin dPos → ℝ) (ξp : Fin m → ℝ) (ξμσ : Fin dPos → ℝ) :
    unreducedIPMNewtonMatrix H A ρ δ x s *ᵥ Matrix.vec3 dx dy ds =
      Matrix.vec3 ξd ξp ξμσ ↔
    reducedIPMNewtonMatrix H A ρ δ x s *ᵥ Sum.elim dx dy =
      Sum.elim
        (ξd + Sum.elim (0 : Fin dFree → ℝ) (fun i : Fin dPos ↦ (x (Sum.inr i))⁻¹ * ξμσ i))
        ξp ∧
    ∀ i : Fin dPos,
      ds i = (x (Sum.inr i))⁻¹ * ξμσ i - (s i / x (Sum.inr i)) * dx (Sum.inr i) := by
  have hcomp :
      ((fun i : Fin dPos ↦ s i * dx (Sum.inr i) + x (Sum.inr i) * ds i) = ξμσ) ↔
      ∀ i : Fin dPos,
        ds i = (x (Sum.inr i))⁻¹ * ξμσ i - (s i / x (Sum.inr i)) * dx (Sum.inr i) := by
    rw [funext_iff]
    refine forall_congr' fun i ↦ ?_
    have hxi : x (Sum.inr i) ≠ 0 := hx i
    constructor
    · intro h
      have h' : x (Sum.inr i) * ds i = ξμσ i - s i * dx (Sum.inr i) := by linarith
      calc
        ds i = (x (Sum.inr i))⁻¹ * (x (Sum.inr i) * ds i) := by field_simp
        _ = (x (Sum.inr i))⁻¹ * (ξμσ i - s i * dx (Sum.inr i)) := by rw [h']
        _ = (x (Sum.inr i))⁻¹ * ξμσ i - (s i / x (Sum.inr i)) * dx (Sum.inr i) := by field_simp
    · intro h; rw [h]; field_simp; ring
  rw [unreducedIPMNewtonMatrix_def, Matrix.fromBlocks3_mulVec_vec3, Matrix.vec3_ext_iff,
    reducedIPMNewtonMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sumElim_eq_iff', fromRows_zero_negOne_mulVec, fromCols_zero_diag_mulVec,
    Matrix.zero_mulVec, diag_mulVec_eq, Matrix.neg_mulVec]
  simp only [Matrix.zero_mulVec, add_zero]
  have hcomp' :
      ((fun i ↦ s i * dx (Sum.inr i)) + (fun i ↦ x (Sum.inr i) * ds i) = ξμσ) ↔
      ∀ i : Fin dPos,
        ds i = (x (Sum.inr i))⁻¹ * ξμσ i - (s i / x (Sum.inr i)) * dx (Sum.inr i) := hcomp
  rw [hcomp']
  have hrow1 : ∀ (hds : ∀ i : Fin dPos,
      ds i = (x (Sum.inr i))⁻¹ * ξμσ i - (s i / x (Sum.inr i)) * dx (Sum.inr i)),
      ((H + ρ • 1) *ᵥ dx + -(Aᵀ *ᵥ dy) + -Sum.elim (0 : Fin dFree → ℝ) ds = ξd ↔
      (H + ρ • 1 + Matrix.diagonal
          (Sum.elim (0 : Fin dFree → ℝ) (fun i ↦ s i / x (Sum.inr i)))) *ᵥ dx +
        -(Aᵀ *ᵥ dy) = ξd + Sum.elim (0 : Fin dFree → ℝ) (fun i ↦ (x (Sum.inr i))⁻¹ * ξμσ i)) := by
    intro hds
    simp only [funext_iff, Matrix.add_mulVec, Matrix.mulVec_diagonal, Pi.add_apply,
      Pi.neg_apply, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, neg_zero, zero_mul,
      add_zero]
    refine ⟨fun ⟨hl, hr⟩ ↦ ⟨hl, fun i ↦ ?_⟩, fun ⟨hl, hr⟩ ↦ ⟨hl, fun i ↦ ?_⟩⟩
    · have hi := hr i; rw [hds i] at hi; linarith
    · have hi := hr i; rw [hds i]; linarith
  exact ⟨fun ⟨h1, h2, hds⟩ ↦ ⟨⟨(hrow1 hds).mp h1, h2⟩, hds⟩,
    fun ⟨⟨h1, h2⟩, hds⟩ ↦ ⟨(hrow1 hds).mpr h1, h2, hds⟩⟩

/-- Congruence relation between `reducedIPMNewtonMatrix` at `dFree = 0` and `stdNewtonMatrix`
from `SlackPreconditioning.lean` via the sign-flip involution `fromBlocks 1 0 0 (-1)`. -/
theorem reducedIPMNewtonMatrix_dFree_zero_eq_stdNewtonMatrix {dPos m : ℕ}
    (H : Matrix (Fin 0 ⊕ Fin dPos) (Fin 0 ⊕ Fin dPos) ℝ)
    (A : Matrix (Fin m) (Fin 0 ⊕ Fin dPos) ℝ)
    (ρ δ : ℝ) (x : PrimalSpace 0 dPos) (s : Fin dPos → ℝ) :
    let e₀ : Fin 0 ⊕ Fin dPos ≃ Fin dPos := Equiv.emptySum (Fin 0) (Fin dPos)
    let e : (Fin 0 ⊕ Fin dPos) ⊕ Fin m ≃ Fin dPos ⊕ Fin m := e₀.sumCongr (Equiv.refl (Fin m))
    Matrix.reindex e e (reducedIPMNewtonMatrix H A ρ δ x s) *
      Matrix.fromBlocks (1 : Matrix (Fin dPos) (Fin dPos) ℝ) 0 0
        (-1 : Matrix (Fin m) (Fin m) ℝ) =
      stdNewtonMatrix (Matrix.reindex e₀ e₀ H) (Matrix.reindex (Equiv.refl (Fin m)) e₀ A)
        ρ δ (fun i : Fin dPos ↦ s i / x (Sum.inr i)) := by
  intro e₀ e
  have he₀_symm : ∀ i : Fin dPos, e₀.symm i = Sum.inr i := fun _ ↦ rfl
  ext (i | i) (j | j)
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, Matrix.one_apply, mul_ite, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, e, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl,
      he₀_symm, reducedIPMNewtonMatrix_apply₁₁, Sum.inr.injEq, Sum.elim_inr,
      stdNewtonMatrix_apply₁₁]
    split_ifs <;> ring
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add, Matrix.neg_apply, Matrix.one_apply, mul_ite, mul_neg,
      mul_one, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, e,
      Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_symm,
      Equiv.refl_apply, he₀_symm, reducedIPMNewtonMatrix_apply₁₂, stdNewtonMatrix_apply₁₂]
    ring
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, Matrix.one_apply, mul_ite, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, e, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr,
      Sum.map_inl, Equiv.refl_symm, Equiv.refl_apply, he₀_symm, reducedIPMNewtonMatrix_apply₂₁,
      stdNewtonMatrix_apply₂₁]
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add, Matrix.neg_apply, Matrix.one_apply, mul_ite, mul_neg,
      mul_one, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, e,
      Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_symm, Equiv.refl_apply,
      reducedIPMNewtonMatrix_apply₂₂, stdNewtonMatrix_apply₂₂]
    split_ifs <;> ring

/-- Linear-system equivalence between `reducedIPMNewtonMatrix` at `dFree = 0` and
`stdNewtonMatrix` under negating the dual step `dy`. -/
theorem reducedIPMNewtonMatrix_dFree_zero_mulVec_iff {dPos m : ℕ}
    (H : Matrix (Fin 0 ⊕ Fin dPos) (Fin 0 ⊕ Fin dPos) ℝ)
    (A : Matrix (Fin m) (Fin 0 ⊕ Fin dPos) ℝ)
    (ρ δ : ℝ) (x : PrimalSpace 0 dPos) (s : Fin dPos → ℝ)
    (dx : Fin dPos → ℝ) (dy : Fin m → ℝ) (ξd : Fin dPos → ℝ) (ξp : Fin m → ℝ) :
    let e₀ : Fin 0 ⊕ Fin dPos ≃ Fin dPos := Equiv.emptySum (Fin 0) (Fin dPos)
    reducedIPMNewtonMatrix H A ρ δ x s *ᵥ Sum.elim (Sum.elim Fin.elim0 dx) dy =
      Sum.elim (Sum.elim Fin.elim0 ξd) ξp ↔
    stdNewtonMatrix (Matrix.reindex e₀ e₀ H) (Matrix.reindex (Equiv.refl (Fin m)) e₀ A)
      ρ δ (fun i : Fin dPos ↦ s i / x (Sum.inr i)) *ᵥ Sum.elim dx (-dy) =
      Sum.elim ξd ξp := by
  intro e₀
  have he₀_symm : ∀ i : Fin dPos, e₀.symm i = Sum.inr i := fun _ ↦ rfl
  let e : (Fin 0 ⊕ Fin dPos) ⊕ Fin m ≃ Fin dPos ⊕ Fin m := e₀.sumCongr (Equiv.refl (Fin m))
  have hcong := reducedIPMNewtonMatrix_dFree_zero_eq_stdNewtonMatrix H A ρ δ x s
  dsimp only at hcong
  rw [← hcong, ← Matrix.mulVec_mulVec]
  have hJ : Matrix.fromBlocks (1 : Matrix (Fin dPos) (Fin dPos) ℝ) 0 0
      (-1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ Sum.elim dx (-dy) = Sum.elim dx dy := by
    rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec,
      Matrix.zero_mulVec, add_zero, Matrix.zero_mulVec, zero_add, Matrix.neg_mulVec,
      Matrix.one_mulVec, neg_neg]
  rw [hJ]
  have hre : Matrix.reindex e e (reducedIPMNewtonMatrix H A ρ δ x s) *ᵥ Sum.elim dx dy =
      (reducedIPMNewtonMatrix H A ρ δ x s *ᵥ Sum.elim (Sum.elim Fin.elim0 dx) dy) ∘ e.symm := by
    ext (i | j)
    · simp [Matrix.mulVec, dotProduct, e, he₀_symm]
    · simp [Matrix.mulVec, dotProduct, e, he₀_symm]
  rw [hre]
  constructor
  · intro h; ext (i | j)
    · simpa [e, he₀_symm] using congr_fun h (Sum.inl (Sum.inr i))
    · simpa [e] using congr_fun h (Sum.inr j)
  · intro h; ext ((i | i) | j)
    · exact i.elim0
    · simpa [e, he₀_symm] using congr_fun h (Sum.inl i)
    · simpa [e] using congr_fun h (Sum.inr j)

/-- Positive definiteness of the top-left primal block $H + \rho I + \Theta^\dagger$ of
`reducedIPMNewtonMatrix` whenever $H \succeq 0$, $\rho > 0$, and $x_{\mathrm{inr}(i)} > 0,
s_i > 0$. -/
theorem posDef_reducedIPMNewton_topLeft {dFree dPos : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ}
    (hH : H.PosSemidef) {ρ : ℝ} (hρ : 0 < ρ)
    {x : PrimalSpace dFree dPos} {s : Fin dPos → ℝ}
    (hxs : ∀ i : Fin dPos, 0 < x (Sum.inr i) ∧ 0 < s i) :
    (H + ρ • 1 +
      Matrix.diagonal (Sum.elim (0 : Fin dFree → ℝ)
        (fun i : Fin dPos ↦ s i / x (Sum.inr i)))).PosDef := by
  have h1 : (ρ • (1 : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hρ
  have h2 : (Matrix.diagonal (Sum.elim (0 : Fin dFree → ℝ)
      (fun i : Fin dPos ↦ s i / x (Sum.inr i)))).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun k ↦ ?_
    rcases k with _ | i
    · simp
    · exact div_nonneg (hxs i).2.le (hxs i).1.le
  exact (h1.posSemidef_add hH).add_posSemidef h2

/-- Unconditional invertibility of `reducedIPMNewtonMatrix` when $H \succeq 0$, $\rho > 0$,
$\delta > 0$, and $x_{\mathrm{inr}(i)} > 0, s_i > 0$ — valid for arbitrary (possibly rank-deficient
or zero) constraint matrices $A$. -/
theorem isUnit_reducedIPMNewtonMatrix {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {x : PrimalSpace dFree dPos} {s : Fin dPos → ℝ}
    (hxs : ∀ i : Fin dPos, 0 < x (Sum.inr i) ∧ 0 < s i) :
    IsUnit (reducedIPMNewtonMatrix H A ρ δ x s) := by
  have hM := posDef_reducedIPMNewton_topLeft hH hρ hxs
  let _ := hM.isUnit.invertible
  rw [reducedIPMNewtonMatrix_def, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁]
  have hschur : (δ • (1 : Matrix (Fin m) (Fin m) ℝ)) -
      A * ⅟(H + ρ • 1 + Matrix.diagonal
        (Sum.elim (0 : Fin dFree → ℝ) (fun i : Fin dPos ↦ s i / x (Sum.inr i)))) * (-Aᵀ) =
      δ • 1 + A * (H + ρ • 1 + Matrix.diagonal
        (Sum.elim (0 : Fin dFree → ℝ) (fun i : Fin dPos ↦ s i / x (Sum.inr i))))⁻¹ * Aᵀ := by
    rw [Matrix.invOf_eq_nonsing_inv, Matrix.mul_neg, sub_neg_eq_add]
  rw [hschur]
  have h1 : (δ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := Matrix.PosDef.one.smul hδ
  have h2 : (A * (H + ρ • 1 + Matrix.diagonal
      (Sum.elim (0 : Fin dFree → ℝ) (fun i : Fin dPos ↦ s i / x (Sum.inr i))))⁻¹ * Aᵀ
      ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.inv.posSemidef.mul_mul_conjTranspose_same A
  exact (h1.add_posSemidef h2).isUnit

/-- Unique solvability of the unreduced $3 \times 3$ regularized Newton system for any
right-hand side `(ξd, ξp, ξμσ)` whenever $H \succeq 0$, $\rho > 0$, $\delta > 0$, and
$x_{\mathrm{inr}(i)} > 0, s_i > 0$. -/
theorem existsUnique_ipmNewtonDirection {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {x : PrimalSpace dFree dPos} {s : Fin dPos → ℝ}
    (hxs : ∀ i : Fin dPos, 0 < x (Sum.inr i) ∧ 0 < s i)
    (ξd : Fin dFree ⊕ Fin dPos → ℝ) (ξp : Fin m → ℝ) (ξμσ : Fin dPos → ℝ) :
    ∃! sol : (Fin dFree ⊕ Fin dPos → ℝ) × (Fin m → ℝ) × (Fin dPos → ℝ),
      unreducedIPMNewtonMatrix H A ρ δ x s *ᵥ Matrix.vec3 sol.1 sol.2.1 sol.2.2 =
        Matrix.vec3 ξd ξp ξμσ := by
  have hxne : ∀ i : Fin dPos, x (Sum.inr i) ≠ 0 := fun i ↦ (hxs i).1.ne'
  have hN := isUnit_reducedIPMNewtonMatrix hH A hρ hδ hxs
  have hNdet : IsUnit (reducedIPMNewtonMatrix H A ρ δ x s).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hN
  let rhs : (Fin dFree ⊕ Fin dPos) ⊕ Fin m → ℝ :=
    Sum.elim
      (ξd + Sum.elim (0 : Fin dFree → ℝ) (fun i : Fin dPos ↦ (x (Sum.inr i))⁻¹ * ξμσ i)) ξp
  let w : (Fin dFree ⊕ Fin dPos) ⊕ Fin m → ℝ :=
    (reducedIPMNewtonMatrix H A ρ δ x s)⁻¹ *ᵥ rhs
  let dx : Fin dFree ⊕ Fin dPos → ℝ := w ∘ Sum.inl
  let dy : Fin m → ℝ := w ∘ Sum.inr
  let ds : Fin dPos → ℝ :=
    fun i ↦ (x (Sum.inr i))⁻¹ * ξμσ i - (s i / x (Sum.inr i)) * dx (Sum.inr i)
  have hw_elim : Sum.elim dx dy = w := by ext (i | j) <;> rfl
  have hred : reducedIPMNewtonMatrix H A ρ δ x s *ᵥ Sum.elim dx dy = rhs := by
    rw [hw_elim, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hNdet, Matrix.one_mulVec]
  refine ⟨(dx, dy, ds),
    (unreducedIPMNewton_eq_iff_reducedIPMNewton H A ρ δ hxne dx dy ds ξd ξp ξμσ).mpr
      ⟨hred, fun _ ↦ rfl⟩,
    ?_⟩
  rintro ⟨dx', dy', ds'⟩ hsol
  obtain ⟨hred', hds'⟩ :=
    (unreducedIPMNewton_eq_iff_reducedIPMNewton H A ρ δ hxne dx' dy' ds' ξd ξp ξμσ).mp hsol
  dsimp only at hred' hds'
  have hw' : Sum.elim dx' dy' = w := by
    calc
      Sum.elim dx' dy' =
          (reducedIPMNewtonMatrix H A ρ δ x s)⁻¹ *ᵥ
            (reducedIPMNewtonMatrix H A ρ δ x s *ᵥ Sum.elim dx' dy') := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hNdet, Matrix.one_mulVec]
      _ = w := by rw [hred']
  have hdx' : dx' = dx := funext fun i ↦ congr_fun hw' (Sum.inl i)
  have hdy' : dy' = dy := funext fun j ↦ congr_fun hw' (Sum.inr j)
  have hds'' : ds' = ds := funext fun i ↦ by rw [hds' i, hdx']
  simp only [Prod.mk.injEq]
  exact ⟨hdx', hdy', hds''⟩

end BarrierAndNewton

end Papers.arxiv_2205_01775

end
