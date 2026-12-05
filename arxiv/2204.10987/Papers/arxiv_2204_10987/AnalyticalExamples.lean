module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Krolicki, Sarang Sutavani, and Umesh Vaidya, "Koopman-based Policy Iteration for Robust
Optimal Control", arXiv:2204.10987 (v1), https://arxiv.org/abs/2204.10987v1. Original paper
copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/
public import Papers.arxiv_2204_10987.KoopmanHJI

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Analytical Benchmarks for Koopman HJI / HJB Equations and Policy Iteration

This module formalizes the three analytical control benchmark systems validated in Section V of
Krolicki, Sutavani, and Vaidya, *Koopman-based Policy Iteration for Robust Optimal Control*
(`arXiv:2204.10987v1`):

1. **Linear systems, the Game Algebraic Riccati Equation (GARE), and quadratic monomial bases**
   (Section V.A, Example 1): on `EuclideanSpace ℝ (Fin n)`, linear dynamics
   $\dot{x} = A x + b u + d \omega$ satisfy the smooth equilibrium assumptions, symmetric quadratic
   value functions $V(x) = \langle x, P x \rangle$ have gradient $\nabla V(x) = 2 P x$, and
   $V(x) = \langle x, P x \rangle$ solves both the classical and Koopman Hamilton–Jacobi–Isaacs
   equations if and only if $P$ satisfies the symmetric Game Algebraic Riccati Equation
   $$A^\top P + P A - r^{-1} P b b^\top P + \gamma^{-2} P d d^\top P + Q = 0.$$
   We also verify the 6-monomial quadratic basis representation on `EuclideanSpace ℝ (Fin 3)` and
   exhibit a concrete 3-dimensional positive-definite witness showing that the printed sign/exponent
   $-\gamma^2 I$ in Eq. `\eqref{hcare}` (which should be $-\gamma^{-2} I$) does not hold for the
   true GARE solution when $\gamma = 5$.
2. **Two-dimensional nonlinear Hamilton–Jacobi–Bellman benchmark** (Section V.B, Example 2): on
   `EuclideanSpace ℝ (Fin 2)`, we verify the smooth equilibrium property, exact gradient of
   $V^\star(x) = \frac{1}{2} x_1^2 + x_2^2$, optimal control $u^\star(x) = -x_1 x_2$,
   zero-disturbance classical and Koopman HJB/HJI satisfaction for $q(x) = x_1^2 + x_2^2$ and
   $r = 1$, and exact 7-monomial basis recovery.
3. **Two-dimensional nonlinear Hamilton–Jacobi–Isaacs benchmark** (Section V.C, Example 3): on
   `EuclideanSpace ℝ (Fin 2)`, we verify the smooth equilibrium property, exact gradient of
   $V^\star(x) = \frac{1}{4} x_1^4 + \frac{1}{2} x_2^2$, exact classical and Koopman HJIE
   satisfaction for every $\gamma \neq 0$ (including $\gamma = 8$) with $q(x) = x_1^4 + x_2^4$ and
   $r = 1$, optimal feedback policies
   $u^\star(x) = -\frac{1}{2}(\cos(2x_1)+2)x_2$ and
   $\omega^\star(x) = \frac{1}{2\gamma^2}(\sin(4x_1)+2)x_2$, exact 7-monomial basis representation,
   and closed-loop polynomial reduction under the initial stabilizing controller. We also prove two
   source-discrepancy witnesses: (i) the printed disturbance vector field $[0, \sin(4x_1)+4]^\top$
   admits no nonnegative state cost $q \ge 0$ solving the HJIE for $V^\star$, and (ii) the printed
   un-halved feedback policies fail the pointwise Isaacs saddle-point condition.

## Main declarations

- `Papers.arxiv_2204_10987.linearDrift`, `Papers.arxiv_2204_10987.constField`,
  `Papers.arxiv_2204_10987.quadObservable`,
  `Papers.arxiv_2204_10987.isSmoothEquilibriumDynamics_linear`,
  `Papers.arxiv_2204_10987.hasGradientAt_quadObservable`,
  `Papers.arxiv_2204_10987.gradient_quadObservable`: linear vector fields and quadratic
  observables on `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2204_10987.gareResidual`, `Papers.arxiv_2204_10987.IsGARESol`,
  `Papers.arxiv_2204_10987.gareResidual_eq_col_mul`,
  `Papers.arxiv_2204_10987.isClassicalHJISol_quadObservable_iff_isGARESol`,
  `Papers.arxiv_2204_10987.isKoopmanHJISol_quadObservable_iff_isGARESol`,
  `Papers.arxiv_2204_10987.printedHCAREResidual`,
  `Papers.arxiv_2204_10987.printed_hcare_typo_counterexample`,
  `Papers.arxiv_2204_10987.quadBasis3D`, `Papers.arxiv_2204_10987.quadBasis3DCoeff`,
  `Papers.arxiv_2204_10987.basisApprox_quadBasis3D_eq_quadObservable`: GARE–HJIE equivalence,
  3D quadratic monomial basis, and printed-GARE counterexample.
- `Papers.arxiv_2204_10987.example2Drift`, `Papers.arxiv_2204_10987.example2ControlField`,
  `Papers.arxiv_2204_10987.example2AdversaryField`, `Papers.arxiv_2204_10987.example2StateCost`,
  `Papers.arxiv_2204_10987.example2Value`, `Papers.arxiv_2204_10987.example2Basis`,
  `Papers.arxiv_2204_10987.example2ExactCoeff`,
  `Papers.arxiv_2204_10987.isSmoothEquilibriumDynamics_example2`,
  `Papers.arxiv_2204_10987.optimalControlLaw_example2`,
  `Papers.arxiv_2204_10987.example2_hjb_pde`,
  `Papers.arxiv_2204_10987.isClassicalHJISol_example2_zero_disturbance`,
  `Papers.arxiv_2204_10987.isKoopmanHJISol_example2_zero_disturbance`,
  `Papers.arxiv_2204_10987.basisApprox_example2Basis_eq`: Example 2 analytical HJBE verification.
- `Papers.arxiv_2204_10987.example3Drift`, `Papers.arxiv_2204_10987.example3ControlField`,
  `Papers.arxiv_2204_10987.example3AdversaryField`,
  `Papers.arxiv_2204_10987.example3AdversaryFieldPrinted`,
  `Papers.arxiv_2204_10987.example3StateCost`, `Papers.arxiv_2204_10987.example3Value`,
  `Papers.arxiv_2204_10987.example3InitControl`, `Papers.arxiv_2204_10987.example3Basis`,
  `Papers.arxiv_2204_10987.example3ExactCoeff`,
  `Papers.arxiv_2204_10987.isSmoothEquilibriumDynamics_example3`,
  `Papers.arxiv_2204_10987.isClassicalHJISol_example3`,
  `Papers.arxiv_2204_10987.isKoopmanHJISol_example3`,
  `Papers.arxiv_2204_10987.closedLoopField_example3InitControl`,
  `Papers.arxiv_2204_10987.not_isClassicalHJISol_example3_printed_adversary_any_nonneg_cost`,
  `Papers.arxiv_2204_10987.example3_printed_policies_not_saddlePoint`: Example 3 analytical HJIE
  verification and discrepancy witnesses.

## Source correspondence

Corresponds to `root.tex` (`arXiv:2204.10987v1`):
- Section V.A, Example 1, Eq. `\eqref{3D sys}` and Eq. `\eqref{hcare}` (lines 324--373):
  `Papers.arxiv_2204_10987.linearDrift`, `Papers.arxiv_2204_10987.constField`,
  `Papers.arxiv_2204_10987.quadObservable`, `Papers.arxiv_2204_10987.gareResidual`,
  `Papers.arxiv_2204_10987.IsGARESol`, `Papers.arxiv_2204_10987.gareResidual_eq_col_mul`,
  `Papers.arxiv_2204_10987.isClassicalHJISol_quadObservable_iff_isGARESol`,
  `Papers.arxiv_2204_10987.isKoopmanHJISol_quadObservable_iff_isGARESol`,
  `Papers.arxiv_2204_10987.printed_hcare_typo_counterexample`,
  `Papers.arxiv_2204_10987.quadBasis3D`, `Papers.arxiv_2204_10987.quadBasis3DCoeff`,
  `Papers.arxiv_2204_10987.basisApprox_quadBasis3D_eq_quadObservable`,
  `Papers.arxiv_2204_10987.f16A`, `Papers.arxiv_2204_10987.f16B`,
  `Papers.arxiv_2204_10987.f16H`.
- Section V.B, Example 2 (lines 383--403):
  `Papers.arxiv_2204_10987.example2Drift`, `Papers.arxiv_2204_10987.example2ControlField`,
  `Papers.arxiv_2204_10987.example2AdversaryField`, `Papers.arxiv_2204_10987.example2StateCost`,
  `Papers.arxiv_2204_10987.example2Value`, `Papers.arxiv_2204_10987.example2Basis`,
  `Papers.arxiv_2204_10987.example2ExactCoeff`,
  `Papers.arxiv_2204_10987.isSmoothEquilibriumDynamics_example2`,
  `Papers.arxiv_2204_10987.optimalControlLaw_example2`,
  `Papers.arxiv_2204_10987.example2_hjb_pde`,
  `Papers.arxiv_2204_10987.isClassicalHJISol_example2_zero_disturbance`,
  `Papers.arxiv_2204_10987.isKoopmanHJISol_example2_zero_disturbance`,
  `Papers.arxiv_2204_10987.basisApprox_example2Basis_eq`.
- Section V.C, Example 3 (lines 404--426):
  `Papers.arxiv_2204_10987.example3Drift`, `Papers.arxiv_2204_10987.example3ControlField`,
  `Papers.arxiv_2204_10987.example3AdversaryField`,
  `Papers.arxiv_2204_10987.example3AdversaryFieldPrinted`,
  `Papers.arxiv_2204_10987.example3StateCost`, `Papers.arxiv_2204_10987.example3Value`,
  `Papers.arxiv_2204_10987.example3InitControl`, `Papers.arxiv_2204_10987.example3Basis`,
  `Papers.arxiv_2204_10987.example3ExactCoeff`,
  `Papers.arxiv_2204_10987.isSmoothEquilibriumDynamics_example3`,
  `Papers.arxiv_2204_10987.isClassicalHJISol_example3`,
  `Papers.arxiv_2204_10987.isKoopmanHJISol_example3`,
  `Papers.arxiv_2204_10987.closedLoopField_example3InitControl`,
  `Papers.arxiv_2204_10987.not_isClassicalHJISol_example3_printed_adversary_any_nonneg_cost`,
  `Papers.arxiv_2204_10987.example3_printed_policies_not_saddlePoint`.

## Formalization Notes

Four typographical discrepancies in Section V of `arXiv:2204.10987v1` are documented and proven:
1. In Section V.A, Eq. `\eqref{hcare}` (line 349), the Riccati weight block prints $-\gamma^2 I$
   instead of $-\gamma^{-2} I$ (`Papers.arxiv_2204_10987.printed_hcare_typo_counterexample`).
2. In Section V.C (line 419), the disturbance vector field $h(x)$ prints $[0, \sin(4x_1)+4]^\top$
   instead of $[0, \sin(4x_1)+2]^\top$ matching $f(x)$ (line 412) and $\omega^\star$ (line 424)
   (`Papers.arxiv_2204_10987.not_isClassicalHJISol_example3_printed_adversary_any_nonneg_cost`).
3. In Section V.C (line 424), the printed formulas $u^\star = -(\cos(2x_1)+2)x_2$ and
   $\omega^\star = \frac{1}{\gamma^2}(\sin(4x_1)+2)x_2$ omit the factor $\frac{1}{2}$ from Eq. (8)
   and Theorem 1 (`Papers.arxiv_2204_10987.example3_printed_policies_not_saddlePoint`).
4. In Section V.C (line 424), the printed initial controller
   $u = \frac{(\frac{x_2(\cos(2x_1)+2)^2}{4}-\frac{x_2(\sin(4x_1)+2)^2}{4\gamma^2})}{\cos(2x_1)+2}$
   omits the leading minus sign required to cancel the trigonometric drift terms in
   `example3Drift` (`Papers.arxiv_2204_10987.example3_printed_init_control_not_cancelling`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2204_10987

/-! ### 1. Linear Systems, GARE, and Quadratic Monomial Bases (Section V.A) -/

section LinearGARE

variable {n : ℕ}

/-- Linear drift vector field `x ↦ A.toEuclideanLin x` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def linearDrift (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  A.toEuclideanLin x

/-- Definitional formula for `Papers.arxiv_2204_10987.linearDrift`. -/
theorem linearDrift_def (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    linearDrift A x = A.toEuclideanLin x := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2204_10987.linearDrift`. -/
@[simp, grind =]
theorem linearDrift_apply (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    linearDrift A x = A.toEuclideanLin x := by rfl

/-- Constant input or disturbance vector field `x ↦ b` on `EuclideanSpace ℝ (Fin n)`. -/
def constField (b : EuclideanSpace ℝ (Fin n)) (_ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  b

/-- Definitional formula for `Papers.arxiv_2204_10987.constField`. -/
theorem constField_def (b x : EuclideanSpace ℝ (Fin n)) :
    constField b x = b := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2204_10987.constField`. -/
@[simp, grind =]
theorem constField_apply (b x : EuclideanSpace ℝ (Fin n)) :
    constField b x = b := by rfl

/-- Quadratic form observable `x ↦ ⟪x, P.toEuclideanLin x⟫_ℝ` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def quadObservable (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  ⟪x, P.toEuclideanLin x⟫_ℝ

/-- Definitional formula for `Papers.arxiv_2204_10987.quadObservable`. -/
theorem quadObservable_def (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadObservable P x = ⟪x, P.toEuclideanLin x⟫_ℝ := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2204_10987.quadObservable`. -/
@[simp, grind =]
theorem quadObservable_apply (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadObservable P x = ⟪x, P.toEuclideanLin x⟫_ℝ := by rfl

/-- Every quadratic observable vanishes at the origin. -/
theorem quadObservable_zero (P : Matrix (Fin n) (Fin n) ℝ) : quadObservable P 0 = 0 := by
  simp [quadObservable_apply]

/-- Linear control-affine dynamics `ẋ = A x + b u + d ω` satisfy `IsSmoothEquilibriumDynamics`. -/
theorem isSmoothEquilibriumDynamics_linear (A : Matrix (Fin n) (Fin n) ℝ)
    (b d : EuclideanSpace ℝ (Fin n)) :
    IsSmoothEquilibriumDynamics (linearDrift A) (constField b) (constField d) := by
  have hlin : linearDrift A = fun x ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A x := by
    ext x i
    exact (congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp)
      (Matrix.toEuclideanCLM_apply A x)) i).symm
  rw [isSmoothEquilibriumDynamics_iff]
  refine ⟨?_, contDiff_const, contDiff_const, by simp [linearDrift_apply]⟩
  rw [hlin]
  exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A).contDiff

private lemma inner_toEuclideanLin_transpose (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ = ⟪A.toEuclideanLin x, y⟫_ℝ := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, RCLike.inner_apply, conj_trivial]
  calc ∑ i, (∑ j, A j i * y.ofLp j) * x.ofLp i
      = ∑ i, ∑ j, A j i * y.ofLp j * x.ofLp i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
    _ = ∑ j, y.ofLp j * ∑ i, A j i * x.ofLp i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma inner_toEuclideanLin_symm {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, P.toEuclideanLin y⟫_ℝ = ⟪P.toEuclideanLin x, y⟫_ℝ := by
  have h := inner_toEuclideanLin_transpose P x y
  rwa [hP.eq] at h

/-- For a symmetric matrix `P`, the quadratic observable `quadObservable P` has gradient
`(2 : ℝ) • P.toEuclideanLin x` at every `x`. -/
theorem hasGradientAt_quadObservable {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadObservable P) ((2 : ℝ) • P.toEuclideanLin x) x := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) P
  have hL_eq : ∀ y : EuclideanSpace ℝ (Fin n), L y = P.toEuclideanLin y := fun y ↦ by
    ext i
    exact congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp)
      (Matrix.toEuclideanCLM_apply P y)) i
  have hfun : quadObservable P = fun y ↦ ⟪y, L y⟫_ℝ := by
    ext y
    rw [quadObservable_apply, hL_eq]
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  have hfd := HasFDerivAt.inner ℝ (hasFDerivAt_id x) L.hasFDerivAt
  refine hfd.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, id_eq, InnerProductSpace.toDual_apply_apply, inner_smul_left,
    conj_trivial]
  rw [hL_eq x, hL_eq v, inner_toEuclideanLin_symm hP x v, real_inner_comm (P.toEuclideanLin x) v]
  ring

/-- For a symmetric matrix `P`, `gradient (quadObservable P) x = (2 : ℝ) • P.toEuclideanLin x`. -/
theorem gradient_quadObservable {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (quadObservable P) x = (2 : ℝ) • P.toEuclideanLin x :=
  (hasGradientAt_quadObservable hP x).gradient

/-- Koopman generator of `linearDrift A` applied to a symmetric quadratic observable
`quadObservable P`. -/
theorem koopmanGen_linearDrift_quadObservable (A : Matrix (Fin n) (Fin n) ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) (x : EuclideanSpace ℝ (Fin n)) :
    koopmanGen (linearDrift A) (quadObservable P) x =
      quadObservable (Aᵀ * P + P * A) x := by
  rw [koopmanGen_apply, linearDrift_apply, gradient_quadObservable hP, inner_smul_right,
    quadObservable_apply]
  have hlin : (Aᵀ * P + P * A).toEuclideanLin x =
      Aᵀ.toEuclideanLin (P.toEuclideanLin x) + P.toEuclideanLin (A.toEuclideanLin x) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hlin, inner_add_right, inner_toEuclideanLin_transpose A x,
    inner_toEuclideanLin_symm hP x (A.toEuclideanLin x),
    real_inner_comm (P.toEuclideanLin x) (A.toEuclideanLin x)]
  ring

/-- Koopman generator of a constant vector field `constField b` applied to a symmetric quadratic
observable `quadObservable P`. -/
theorem koopmanGen_constField_quadObservable (b : EuclideanSpace ℝ (Fin n))
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) (x : EuclideanSpace ℝ (Fin n)) :
    koopmanGen (constField b) (quadObservable P) x = 2 * ⟪b, P.toEuclideanLin x⟫_ℝ := by
  rw [koopmanGen_apply, constField_apply, gradient_quadObservable hP, inner_smul_right]

/-- Rank-one quadratic identity `(K_b (xᵀ P x))² = 4 xᵀ (P b bᵀ P) x` for symmetric `P`. -/
theorem koopmanGen_constField_quadObservable_sq (b : Fin n → ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) (x : EuclideanSpace ℝ (Fin n)) :
    (koopmanGen (constField (WithLp.toLp 2 b)) (quadObservable P) x) ^ 2 =
      4 * quadObservable (P * Matrix.vecMulVec b b * P) x := by
  rw [koopmanGen_constField_quadObservable (WithLp.toLp 2 b) hP x, quadObservable_apply]
  have hinner : ⟪x, (P * Matrix.vecMulVec b b * P).toEuclideanLin x⟫_ℝ =
      ⟪WithLp.toLp 2 b, P.toEuclideanLin x⟫_ℝ ^ 2 := by
    have hprod : ⟪x, (P * Matrix.vecMulVec b b * P).toEuclideanLin x⟫_ℝ =
        ⟪P.toEuclideanLin x, WithLp.toLp 2 b⟫_ℝ *
          ⟪x, P.toEuclideanLin (WithLp.toLp 2 b)⟫_ℝ := by
      simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Matrix.mul_apply, Matrix.vecMulVec_apply, RCLike.inner_apply, conj_trivial,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hprod, inner_toEuclideanLin_symm hP x (WithLp.toLp 2 b),
      real_inner_comm (P.toEuclideanLin x) (WithLp.toLp 2 b), sq]
  rw [hinner]
  ring

/-- Game Algebraic Riccati Equation (GARE) matrix residual
`Aᵀ P + P A - r⁻¹ • (P b bᵀ P) + (γ²)⁻¹ • (P d dᵀ P) + Q`. -/
noncomputable def gareResidual (A : Matrix (Fin n) (Fin n) ℝ) (b d : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r γ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Aᵀ * P + P * A - r⁻¹ • (P * Matrix.vecMulVec b b * P) +
    (γ ^ 2)⁻¹ • (P * Matrix.vecMulVec d d * P) + Q

/-- Definitional formula for `Papers.arxiv_2204_10987.gareResidual`. -/
theorem gareResidual_def (A : Matrix (Fin n) (Fin n) ℝ) (b d : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r γ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    gareResidual A b d Q r γ P =
      Aᵀ * P + P * A - r⁻¹ • (P * Matrix.vecMulVec b b * P) +
        (γ ^ 2)⁻¹ • (P * Matrix.vecMulVec d d * P) + Q := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2204_10987.gareResidual`. -/
@[simp, grind =]
theorem gareResidual_apply (A : Matrix (Fin n) (Fin n) ℝ) (b d : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r γ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    gareResidual A b d Q r γ P i j =
      (Aᵀ * P + P * A - r⁻¹ • (P * Matrix.vecMulVec b b * P) +
        (γ ^ 2)⁻¹ • (P * Matrix.vecMulVec d d * P) + Q) i j := by rfl

/-- Column-matrix form of `gareResidual` for `r = 1` and `Q = Cᵀ * C`, matching the block Riccati
equation in Section V.A with the corrected `γ⁻²` disturbance weight. -/
theorem gareResidual_eq_col_mul {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b d : Fin n → ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    let B : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i (_ : Fin 1) ↦ b i
    let H : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i (_ : Fin 1) ↦ d i
    gareResidual A b d (Cᵀ * C) 1 γ P =
      Aᵀ * P + P * A - P * B * Bᵀ * P + (γ ^ 2)⁻¹ • (P * H * Hᵀ * P) + Cᵀ * C := by
  intro B H
  have hB : Matrix.vecMulVec b b = B * Bᵀ := by
    ext i j
    simp [B, Matrix.vecMulVec_apply, Matrix.mul_apply]
  have hH : Matrix.vecMulVec d d = H * Hᵀ := by
    ext i j
    simp [H, Matrix.vecMulVec_apply, Matrix.mul_apply]
  rw [gareResidual_def, inv_one, one_smul, hB, hH, Matrix.mul_assoc P B, Matrix.mul_assoc P H]

/-- Predicate asserting that `P` is a symmetric solution of the Game Algebraic Riccati Equation. -/
def IsGARESol (A : Matrix (Fin n) (Fin n) ℝ) (b d : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r γ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P.IsSymm ∧ gareResidual A b d Q r γ P = 0

/-- Definitional unfolding of `Papers.arxiv_2204_10987.IsGARESol`. -/
theorem isGARESol_def (A : Matrix (Fin n) (Fin n) ℝ) (b d : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r γ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    IsGARESol A b d Q r γ P = (P.IsSymm ∧ gareResidual A b d Q r γ P = 0) := by rfl

/-- Simplification characterization of `Papers.arxiv_2204_10987.IsGARESol`. -/
@[simp, grind =]
theorem isGARESol_iff {A : Matrix (Fin n) (Fin n) ℝ} {b d : Fin n → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {r γ : ℝ} {P : Matrix (Fin n) (Fin n) ℝ} :
    IsGARESol A b d Q r γ P ↔ P.IsSymm ∧ gareResidual A b d Q r γ P = 0 := by rfl

private lemma isSymm_rankOne_sandwich {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (v : Fin n → ℝ) :
    (P * Matrix.vecMulVec v v * P).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_vecMulVec,
    hP.eq, Matrix.mul_assoc]

private lemma isSymm_gareResidual {A Q P : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (hP : P.IsSymm) (b d : Fin n → ℝ) (r γ : ℝ) :
    (gareResidual A b d Q r γ P).IsSymm := by
  rw [gareResidual_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_smul,
    (isSymm_rankOne_sandwich hP b).eq, (isSymm_rankOne_sandwich hP d).eq, hP.eq, hQ.eq,
    add_comm (P * A)]

private lemma eq_zero_of_isSymm_of_quadObservable_eq_zero {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (hquad : ∀ x : EuclideanSpace ℝ (Fin n), quadObservable M x = 0) :
    M = 0 := by
  classical
  have heval : ∀ i j : Fin n, M i j = 0 := by
    have hdiag : ∀ i : Fin n, M i i = 0 := fun i ↦ by
      have hi := hquad (WithLp.toLp 2 (Pi.single i (1 : ℝ)))
      simpa [quadObservable_apply, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Pi.single_apply] using hi
    intro i j
    by_cases hij : i = j
    · subst hij; exact hdiag i
    · have hij' : j ≠ i := Ne.symm hij
      have hsum := hquad
        (WithLp.toLp 2 (Pi.single i (1 : ℝ)) + WithLp.toLp 2 (Pi.single j (1 : ℝ)))
      simp only [quadObservable_apply, PiLp.inner_apply, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.add_apply,
        Pi.single_apply, RCLike.inner_apply, conj_trivial] at hsum
      have hcoord : ∀ k : Fin n,
          (∑ l, M k l * ((if l = i then (1 : ℝ) else 0) + if l = j then 1 else 0)) *
            ((if k = i then 1 else 0) + if k = j then 1 else 0) =
            (if k = i then M i i + M i j else 0) + if k = j then M j i + M j j else 0 := by
        intro k
        have hinner_k :
            (∑ l, M k l * ((if l = i then (1 : ℝ) else 0) + if l = j then 1 else 0)) =
              M k i + M k j := by
          simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hinner_k]
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j
          · subst hkj; simp [hij']
          · simp [hki, hkj]
      simp only [hcoord, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at hsum
      have hij_eq : M j i = M i j := (hM.apply j i).symm
      rw [hdiag i, hdiag j, hij_eq] at hsum
      linarith
  ext i j
  exact heval i j

/-- Pointwise classical HJI residual of `quadObservable P` equals `quadObservable` applied to
`gareResidual A b d Q r γ P`. -/
theorem classicalHJIResidual_quadObservable (A : Matrix (Fin n) (Fin n) ℝ) (b d : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r γ : ℝ) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) :
    classicalHJIResidual (linearDrift A) (constField (WithLp.toLp 2 b))
      (constField (WithLp.toLp 2 d)) (quadObservable Q) r γ (quadObservable P) x =
      quadObservable (gareResidual A b d Q r γ P) x := by
  rw [classicalHJIResidual_apply, koopmanGen_linearDrift_quadObservable A hP x,
    koopmanGen_constField_quadObservable_sq b hP x,
    koopmanGen_constField_quadObservable_sq d hP x,
    gareResidual_def, quadObservable_apply, quadObservable_apply, quadObservable_apply,
    quadObservable_apply, quadObservable_apply]
  simp only [Matrix.toEuclideanLin, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, inner_add_right, inner_sub_right, inner_smul_right]
  field_simp [show (4 : ℝ) ≠ 0 by norm_num]
  ring

/-- Linear optimal feedback control law for a symmetric quadratic value function
`quadObservable P`. -/
theorem optimalControlLaw_quadObservable (r : ℝ) (b : EuclideanSpace ℝ (Fin n))
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) (x : EuclideanSpace ℝ (Fin n)) :
    optimalControlLaw r (constField b) (quadObservable P) x =
      -r⁻¹ * ⟪b, P.toEuclideanLin x⟫_ℝ := by
  rw [optimalControlLaw_apply, koopmanGen_constField_quadObservable b hP x]
  ring

/-- Linear optimal adversarial feedback law for a symmetric quadratic value function
`quadObservable P`. -/
theorem optimalAdversaryLaw_quadObservable (γ : ℝ) (d : EuclideanSpace ℝ (Fin n))
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) (x : EuclideanSpace ℝ (Fin n)) :
    optimalAdversaryLaw γ (constField d) (quadObservable P) x =
      (γ ^ 2)⁻¹ * ⟪d, P.toEuclideanLin x⟫_ℝ := by
  rw [optimalAdversaryLaw_apply, koopmanGen_constField_quadObservable d hP x]
  ring

/-- **GARE equivalence for the classical HJIE:** for symmetric `Q` and `P`, `quadObservable P`
solves `IsClassicalHJISol` for the linear system `(A, b, d)` if and only if
`IsGARESol A b d Q r γ P` holds. -/
theorem isClassicalHJISol_quadObservable_iff_isGARESol (A : Matrix (Fin n) (Fin n) ℝ)
    (b d : Fin n → ℝ) {Q P : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (hP : P.IsSymm)
    (r γ : ℝ) :
    IsClassicalHJISol (linearDrift A) (constField (WithLp.toLp 2 b))
        (constField (WithLp.toLp 2 d)) (quadObservable Q) r γ (quadObservable P) ↔
      IsGARESol A b d Q r γ P := by
  rw [isClassicalHJISol_iff, isGARESol_iff]
  refine ⟨fun ⟨_, hres⟩ ↦
      ⟨hP, eq_zero_of_isSymm_of_quadObservable_eq_zero (isSymm_gareResidual hQ hP b d r γ)
        fun x ↦ ?_⟩,
    fun ⟨_, hgare⟩ ↦ ⟨quadObservable_zero P, ?_⟩⟩
  · rw [← classicalHJIResidual_quadObservable A b d Q r γ hP x]
    exact hres x
  · intro x
    rw [classicalHJIResidual_quadObservable A b d Q r γ hP x, hgare]
    simp [quadObservable_apply]

/-- **GARE equivalence for the Koopman HJIE:** for symmetric `Q` and `P` and nonzero `r, γ`,
`quadObservable P` solves `IsKoopmanHJISol` for the linear system `(A, b, d)` if and only if
`IsGARESol A b d Q r γ P` holds. -/
theorem isKoopmanHJISol_quadObservable_iff_isGARESol (A : Matrix (Fin n) (Fin n) ℝ)
    (b d : Fin n → ℝ) {Q P : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (hP : P.IsSymm)
    {r γ : ℝ} (hr : r ≠ 0) (hγ : γ ≠ 0) :
    IsKoopmanHJISol (linearDrift A) (constField (WithLp.toLp 2 b))
        (constField (WithLp.toLp 2 d)) (quadObservable Q) r γ (quadObservable P) ↔
      IsGARESol A b d Q r γ P := by
  rw [← isClassicalHJISol_quadObservable_iff_isGARESol A b d hQ hP r γ,
    ← isKoopmanHJISol_and_zero_iff_isClassicalHJISol hr hγ]
  simp

/-- The Riccati expression printed in Section V.A with `-γ² I` instead of `-γ⁻² I`:
`Aᵀ P + P A - P b bᵀ P + γ² P d dᵀ P + Q`. -/
def printedHCAREResidual (A : Matrix (Fin n) (Fin n) ℝ) (b d : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Aᵀ * P + P * A - P * Matrix.vecMulVec b b * P +
    (γ ^ 2) • (P * Matrix.vecMulVec d d * P) + Q

/-- Definitional formula for `Papers.arxiv_2204_10987.printedHCAREResidual`. -/
theorem printedHCAREResidual_def (A : Matrix (Fin n) (Fin n) ℝ) (b d : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    printedHCAREResidual A b d Q γ P =
      Aᵀ * P + P * A - P * Matrix.vecMulVec b b * P +
        (γ ^ 2) • (P * Matrix.vecMulVec d d * P) + Q := by rfl

/-- **Erratum witness for Section V.A, Eq. `\eqref{hcare}`:** on `EuclideanSpace ℝ (Fin 3)` with
`γ = 5`, `r = 1`, `b = [0, 0, 1]ᵀ`, and `d = [1, 0, 0]ᵀ`, the symmetric positive-definite matrix
`P = I₃` solves the true `γ⁻²`-weighted GARE as well as both the classical and Koopman HJIEs for
`A = -I₃` and positive-definite `Q = diag(49/25, 2, 3)`, yet `printedHCAREResidual A b d Q 5 P ≠ 0`
because the `(0, 0)` entry evaluates to `624 / 25 ≠ 0`. -/
theorem printed_hcare_typo_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℝ := -(1 : Matrix (Fin 3) (Fin 3) ℝ)
    let b : Fin 3 → ℝ := ![0, 0, 1]
    let d : Fin 3 → ℝ := ![1, 0, 0]
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![49 / 25, 2, 3]
    let P : Matrix (Fin 3) (Fin 3) ℝ := (1 : Matrix (Fin 3) (Fin 3) ℝ)
    P.IsSymm ∧ Q.IsSymm ∧
      IsGARESol A b d Q 1 5 P ∧
      IsClassicalHJISol (linearDrift A) (constField (WithLp.toLp 2 b))
        (constField (WithLp.toLp 2 d)) (quadObservable Q) 1 5 (quadObservable P) ∧
      IsKoopmanHJISol (linearDrift A) (constField (WithLp.toLp 2 b))
        (constField (WithLp.toLp 2 d)) (quadObservable Q) 1 5 (quadObservable P) ∧
      printedHCAREResidual A b d Q 5 P ≠ 0 := by
  intro A b d Q P
  have hP : P.IsSymm := Matrix.isSymm_one
  have hQ : Q.IsSymm := Matrix.isSymm_diagonal _
  have hgare : IsGARESol A b d Q 1 5 P := by
    refine ⟨hP, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, b, d, Q, P] <;> norm_num
  have hclass : IsClassicalHJISol (linearDrift A) (constField (WithLp.toLp 2 b))
      (constField (WithLp.toLp 2 d)) (quadObservable Q) 1 5 (quadObservable P) :=
    (isClassicalHJISol_quadObservable_iff_isGARESol A b d hQ hP 1 5).mpr hgare
  have hkoop : IsKoopmanHJISol (linearDrift A) (constField (WithLp.toLp 2 b))
      (constField (WithLp.toLp 2 d)) (quadObservable Q) 1 5 (quadObservable P) :=
    (isKoopmanHJISol_quadObservable_iff_isGARESol A b d hQ hP one_ne_zero
      (by norm_num : (5 : ℝ) ≠ 0)).mpr hgare
  have hne : printedHCAREResidual A b d Q 5 P ≠ 0 := by
    intro hzero
    have h00 := congrFun (congrFun hzero 0) 0
    simp [A, b, d, Q, P, printedHCAREResidual_def] at h00
    norm_num at h00
  exact ⟨hP, hQ, hgare, hclass, hkoop, hne⟩

/-- Six-monomial quadratic basis `[x₀², x₀ x₁, x₀ x₂, x₁², x₁ x₂, x₂²]` on
`EuclideanSpace ℝ (Fin 3)` from Section V.A. -/
def quadBasis3D (x : EuclideanSpace ℝ (Fin 3)) : Fin 6 → ℝ :=
  ![x 0 ^ 2, x 0 * x 1, x 0 * x 2, x 1 ^ 2, x 1 * x 2, x 2 ^ 2]

/-- Definitional formula for `Papers.arxiv_2204_10987.quadBasis3D`. -/
theorem quadBasis3D_def (x : EuclideanSpace ℝ (Fin 3)) :
    quadBasis3D x = ![x 0 ^ 2, x 0 * x 1, x 0 * x 2, x 1 ^ 2, x 1 * x 2, x 2 ^ 2] := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2204_10987.quadBasis3D`. -/
@[simp, grind =]
theorem quadBasis3D_apply (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 6) :
    quadBasis3D x j = (![x 0 ^ 2, x 0 * x 1, x 0 * x 2, x 1 ^ 2, x 1 * x 2, x 2 ^ 2]) j := by
  rfl

/-- Coefficient vector `[P₀₀, 2 P₀₁, 2 P₀₂, P₁₁, 2 P₁₂, P₂₂]` representing `quadObservable P` in
`quadBasis3D`. -/
def quadBasis3DCoeff (P : Matrix (Fin 3) (Fin 3) ℝ) : Fin 6 → ℝ :=
  ![P 0 0, 2 * P 0 1, 2 * P 0 2, P 1 1, 2 * P 1 2, P 2 2]

/-- Definitional formula for `Papers.arxiv_2204_10987.quadBasis3DCoeff`. -/
theorem quadBasis3DCoeff_def (P : Matrix (Fin 3) (Fin 3) ℝ) :
    quadBasis3DCoeff P = ![P 0 0, 2 * P 0 1, 2 * P 0 2, P 1 1, 2 * P 1 2, P 2 2] := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2204_10987.quadBasis3DCoeff`. -/
@[simp, grind =]
theorem quadBasis3DCoeff_apply (P : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 6) :
    quadBasis3DCoeff P j = (![P 0 0, 2 * P 0 1, 2 * P 0 2, P 1 1, 2 * P 1 2, P 2 2]) j := by
  rfl

/-- Exact representation of any symmetric 3D quadratic form `quadObservable P` in the 6-monomial
basis `quadBasis3D`. -/
theorem basisApprox_quadBasis3D_eq_quadObservable {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : P.IsSymm)
    (x : EuclideanSpace ℝ (Fin 3)) :
    basisApprox quadBasis3D (quadBasis3DCoeff P) x = quadObservable P x := by
  simp only [basisApprox_apply, dotProduct, Fin.sum_univ_six, quadBasis3D_apply,
    quadBasis3DCoeff_apply, quadObservable_apply, PiLp.inner_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  dsimp [Fin.isValue]
  have h10 : P 1 0 = P 0 1 := (hP.apply 1 0).symm
  have h20 : P 2 0 = P 0 2 := (hP.apply 2 0).symm
  have h21 : P 2 1 = P 1 2 := (hP.apply 2 1).symm
  rw [h10, h20, h21]
  ring

/-- F-16 longitudinal state matrix `A` from Example 1 (`\eqref{3D sys}`). -/
noncomputable def f16A : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-101887 / 100000, 90506 / 100000, -215 / 100000;
     82225 / 100000, -107741 / 100000, -17555 / 100000;
     0, 0, -1]

/-- F-16 control input vector `B = [0, 0, 1]ᵀ` from Example 1. -/
noncomputable def f16B : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, 1]

/-- F-16 disturbance input vector `H = [1, 0, 0]ᵀ` from Example 1. -/
noncomputable def f16H : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 0, 0]

/-- The F-16 linear model from Example 1 satisfies `IsSmoothEquilibriumDynamics`. -/
theorem isSmoothEquilibriumDynamics_f16 :
    IsSmoothEquilibriumDynamics (linearDrift f16A) (constField f16B) (constField f16H) :=
  isSmoothEquilibriumDynamics_linear f16A f16B f16H

end LinearGARE

/-! ### Calculus helpers on `EuclideanSpace ℝ (Fin 2)` -/

section Fin2Calculus

private noncomputable def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

private lemma coordCLM_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coordCLM i x = x i := rfl

private lemma contDiff_toLp2_fin2 {f₀ f₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf₀ : ContDiff ℝ 1 f₀) (hf₁ : ContDiff ℝ 1 f₁) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![f₀ x, f₁ x]) := by
  have hpi : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (![f₀ x, f₁ x] : Fin 2 → ℝ)) :=
    contDiff_pi.mpr fun i ↦ by fin_cases i <;> assumption
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp hpi

private lemma hasGradientAt_fin2 {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {g₀ g₁ : ℝ}
    (hf : HasFDerivAt f (g₀ • coordCLM 0 + g₁ • coordCLM 1) x) :
    HasGradientAt f (WithLp.toLp 2 ![g₀, g₁]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, coordCLM_apply,
    smul_eq_mul, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial]
  change g₀ * v 0 + g₁ * v 1 = v 0 * g₀ + v 1 * g₁
  ring

private lemma hasFDerivAt_coord0 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (coordCLM 0) x :=
  (coordCLM 0).hasFDerivAt

private lemma hasFDerivAt_coord1 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) (coordCLM 1) x :=
  (coordCLM 1).hasFDerivAt

private lemma contDiff_coord0 : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) :=
  (coordCLM 0).contDiff

private lemma contDiff_coord1 : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) :=
  (coordCLM 1).contDiff

end Fin2Calculus

/-! ### 2. Example 2: 2D Nonlinear System HJBE (Section V.B) -/

section Example2

/-- Nonlinear drift vector field `f(x)` of Example 2 (Section V.B). -/
noncomputable def example2Drift (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x 0 + x 1, -(1 / 2 : ℝ) * (x 0 + x 1) + (1 / 2 : ℝ) * (x 0 ^ 2 * x 1)]

/-- Definitional formula for `Papers.arxiv_2204_10987.example2Drift`. -/
theorem example2Drift_def (x : EuclideanSpace ℝ (Fin 2)) :
    example2Drift x =
      WithLp.toLp 2
        ![-x 0 + x 1, -(1 / 2 : ℝ) * (x 0 + x 1) + (1 / 2 : ℝ) * (x 0 ^ 2 * x 1)] := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2204_10987.example2Drift`. -/
@[simp, grind =]
theorem example2Drift_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example2Drift x =
      WithLp.toLp 2
        ![-x 0 + x 1, -(1 / 2 : ℝ) * (x 0 + x 1) + (1 / 2 : ℝ) * (x 0 ^ 2 * x 1)] := by
  rfl

/-- Control vector field `g(x) = [0, x₁]ᵀ` of Example 2. -/
noncomputable def example2ControlField (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, x 0]

/-- Definitional formula for `Papers.arxiv_2204_10987.example2ControlField`. -/
theorem example2ControlField_def (x : EuclideanSpace ℝ (Fin 2)) :
    example2ControlField x = WithLp.toLp 2 ![0, x 0] := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2204_10987.example2ControlField`. -/
@[simp, grind =]
theorem example2ControlField_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example2ControlField x = WithLp.toLp 2 ![0, x 0] := by rfl

/-- Disturbance vector field `h(x) = [0.1, 0.5 x₂]ᵀ` of Example 2. -/
noncomputable def example2AdversaryField (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 / 10 : ℝ), (1 / 2 : ℝ) * x 1]

/-- Definitional formula for `Papers.arxiv_2204_10987.example2AdversaryField`. -/
theorem example2AdversaryField_def (x : EuclideanSpace ℝ (Fin 2)) :
    example2AdversaryField x = WithLp.toLp 2 ![(1 / 10 : ℝ), (1 / 2 : ℝ) * x 1] := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2204_10987.example2AdversaryField`. -/
@[simp, grind =]
theorem example2AdversaryField_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example2AdversaryField x = WithLp.toLp 2 ![(1 / 10 : ℝ), (1 / 2 : ℝ) * x 1] := by rfl

/-- Unit quadratic state cost `q(x) = x₁² + x₂²` for Example 2. -/
def example2StateCost (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2

/-- Definitional formula for `Papers.arxiv_2204_10987.example2StateCost`. -/
theorem example2StateCost_def (x : EuclideanSpace ℝ (Fin 2)) :
    example2StateCost x = x 0 ^ 2 + x 1 ^ 2 := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2204_10987.example2StateCost`. -/
@[simp, grind =]
theorem example2StateCost_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example2StateCost x = x 0 ^ 2 + x 1 ^ 2 := by rfl

/-- Analytical HJBE optimal value function `V*(x) = 0.5 x₁² + x₂²` of Example 2. -/
noncomputable def example2Value (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * x 0 ^ 2 + x 1 ^ 2

/-- Definitional formula for `Papers.arxiv_2204_10987.example2Value`. -/
theorem example2Value_def (x : EuclideanSpace ℝ (Fin 2)) :
    example2Value x = (1 / 2 : ℝ) * x 0 ^ 2 + x 1 ^ 2 := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2204_10987.example2Value`. -/
@[simp, grind =]
theorem example2Value_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example2Value x = (1 / 2 : ℝ) * x 0 ^ 2 + x 1 ^ 2 := by rfl

/-- Seven-monomial polynomial basis `[x₁² x₂, x₁², x₁ x₂, x₂², x₁² x₂², x₁⁴, x₂⁴]` of
Example 2. -/
def example2Basis (x : EuclideanSpace ℝ (Fin 2)) : Fin 7 → ℝ :=
  ![x 0 ^ 2 * x 1, x 0 ^ 2, x 0 * x 1, x 1 ^ 2, x 0 ^ 2 * x 1 ^ 2, x 0 ^ 4, x 1 ^ 4]

/-- Definitional formula for `Papers.arxiv_2204_10987.example2Basis`. -/
theorem example2Basis_def (x : EuclideanSpace ℝ (Fin 2)) :
    example2Basis x =
      ![x 0 ^ 2 * x 1, x 0 ^ 2, x 0 * x 1, x 1 ^ 2, x 0 ^ 2 * x 1 ^ 2, x 0 ^ 4, x 1 ^ 4] := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2204_10987.example2Basis`. -/
@[simp, grind =]
theorem example2Basis_apply (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 7) :
    example2Basis x j =
      (![x 0 ^ 2 * x 1, x 0 ^ 2, x 0 * x 1, x 1 ^ 2, x 0 ^ 2 * x 1 ^ 2, x 0 ^ 4, x 1 ^ 4]) j := by
  rfl

/-- Exact value-function coefficient vector `[0, 1/2, 0, 1, 0, 0, 0]` for Example 2. -/
noncomputable def example2ExactCoeff : Fin 7 → ℝ :=
  ![0, 1 / 2, 0, 1, 0, 0, 0]

/-- Definitional formula for `Papers.arxiv_2204_10987.example2ExactCoeff`. -/
theorem example2ExactCoeff_def :
    example2ExactCoeff = ![0, 1 / 2, 0, 1, 0, 0, 0] := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2204_10987.example2ExactCoeff`. -/
@[simp, grind =]
theorem example2ExactCoeff_apply (j : Fin 7) :
    example2ExactCoeff j = (![0, 1 / 2, 0, 1, 0, 0, 0]) j := by rfl

/-- Example 2 satisfies `IsSmoothEquilibriumDynamics`. -/
theorem isSmoothEquilibriumDynamics_example2 :
    IsSmoothEquilibriumDynamics example2Drift example2ControlField example2AdversaryField := by
  rw [isSmoothEquilibriumDynamics_iff]
  refine ⟨contDiff_toLp2_fin2 ?_ ?_, contDiff_toLp2_fin2 contDiff_const contDiff_coord0,
    contDiff_toLp2_fin2 contDiff_const (contDiff_const.mul contDiff_coord1), ?_⟩
  · exact contDiff_coord0.neg.add contDiff_coord1
  · exact (contDiff_const.mul (contDiff_coord0.add contDiff_coord1)).add
      (contDiff_const.mul ((contDiff_coord0.pow 2).mul contDiff_coord1))
  · ext i
    fin_cases i <;> simp [example2Drift_apply]

/-- Exact gradient `∇ V*(x) = [x₁, 2 x₂]ᵀ` of `example2Value`. -/
theorem hasGradientAt_example2Value (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt example2Value (WithLp.toLp 2 ![x 0, 2 * x 1]) x := by
  apply hasGradientAt_fin2
  have h1 := ((hasFDerivAt_coord0 x).pow 2).const_mul (1 / 2 : ℝ)
  have h2 := (hasFDerivAt_coord1 x).pow 2
  refine (h1.add h2).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, coordCLM_apply, smul_eq_mul]
  ring

/-- `gradient example2Value x = WithLp.toLp 2 ![x 0, 2 * x 1]`. -/
theorem gradient_example2Value (x : EuclideanSpace ℝ (Fin 2)) :
    gradient example2Value x = WithLp.toLp 2 ![x 0, 2 * x 1] :=
  (hasGradientAt_example2Value x).gradient

/-- Koopman generator `(K_f V*)(x) = -x₁² - x₂² + x₁² x₂²` for Example 2. -/
theorem koopmanGen_example2Drift_example2Value (x : EuclideanSpace ℝ (Fin 2)) :
    koopmanGen example2Drift example2Value x = -(x 0 ^ 2) - x 1 ^ 2 + x 0 ^ 2 * x 1 ^ 2 := by
  rw [koopmanGen_apply, example2Drift_apply, gradient_example2Value, PiLp.inner_apply,
    Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Koopman generator `(K_g V*)(x) = 2 x₁ x₂` for Example 2. -/
theorem koopmanGen_example2ControlField_example2Value (x : EuclideanSpace ℝ (Fin 2)) :
    koopmanGen example2ControlField example2Value x = 2 * x 0 * x 1 := by
  rw [koopmanGen_apply, example2ControlField_apply, gradient_example2Value, PiLp.inner_apply,
    Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Optimal HJBE control policy `u*(x) = -x₁ x₂` for Example 2 with `r = 1`. -/
theorem optimalControlLaw_example2 (x : EuclideanSpace ℝ (Fin 2)) :
    optimalControlLaw 1 example2ControlField example2Value x = -(x 0 * x 1) := by
  rw [optimalControlLaw_apply, koopmanGen_example2ControlField_example2Value]
  ring

/-- Zero-disturbance HJBE PDE identity for Example 2 with `q(x) = x₁² + x₂²` and `r = 1`. -/
theorem example2_hjb_pde (x : EuclideanSpace ℝ (Fin 2)) :
    example2StateCost x + koopmanGen example2Drift example2Value x -
      (1 / 4 : ℝ) * (koopmanGen example2ControlField example2Value x) ^ 2 = 0 := by
  rw [example2StateCost_apply, koopmanGen_example2Drift_example2Value,
    koopmanGen_example2ControlField_example2Value]
  ring

/-- `example2Value` solves `IsClassicalHJISol` in the zero-disturbance (`ω = 0`) HJBE regime. -/
theorem isClassicalHJISol_example2_zero_disturbance :
    IsClassicalHJISol example2Drift example2ControlField 0 example2StateCost 1 1 example2Value := by
  rw [isClassicalHJISol_iff]
  refine ⟨by simp [example2Value_apply], fun x ↦ ?_⟩
  rw [classicalHJIResidual_apply, koopmanGen_zero_field, inv_one]
  have hpde := example2_hjb_pde x
  linarith

/-- `example2Value` solves `IsKoopmanHJISol` in the zero-disturbance (`ω = 0`) HJBE regime. -/
theorem isKoopmanHJISol_example2_zero_disturbance :
    IsKoopmanHJISol example2Drift example2ControlField 0 example2StateCost 1 1 example2Value :=
  ((isKoopmanHJISol_and_zero_iff_isClassicalHJISol one_ne_zero one_ne_zero).mpr
    isClassicalHJISol_example2_zero_disturbance).1

/-- Exact representation `basisApprox example2Basis example2ExactCoeff = example2Value`. -/
theorem basisApprox_example2Basis_eq :
    basisApprox example2Basis example2ExactCoeff = example2Value := by
  ext x
  simp only [basisApprox_apply, dotProduct, Fin.sum_univ_seven, example2Basis_apply,
    example2ExactCoeff_apply, example2Value_apply]
  dsimp [Fin.isValue]
  ring

/-- KPI control policy update evaluated at `example2ExactCoeff` yields `u*(x) = -x₁ x₂`. -/
theorem kpiControlUpdate_example2 (x : EuclideanSpace ℝ (Fin 2)) :
    kpiControlUpdate 1 example2ControlField example2Basis example2ExactCoeff x = -(x 0 * x 1) := by
  rw [kpiControlUpdate_eq_optimalControlLaw, basisApprox_example2Basis_eq,
    optimalControlLaw_example2]

end Example2

/-! ### 3. Example 3: 2D Nonlinear System HJIE (Section V.C) -/

section Example3

/-- Nonlinear drift vector field `f(x)` of Example 3 parameterized by disturbance attenuation
`γ`. -/
noncomputable def example3Drift (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-x 0 + x 1,
      -x 0 ^ 3 - x 1 ^ 3 + x 1 * (Real.cos (2 * x 0) + 2) ^ 2 / 4 -
        x 1 * (Real.sin (4 * x 0) + 2) ^ 2 / (4 * γ ^ 2)]

/-- Definitional formula for `Papers.arxiv_2204_10987.example3Drift`. -/
theorem example3Drift_def (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example3Drift γ x =
      WithLp.toLp 2
        ![-x 0 + x 1,
          -x 0 ^ 3 - x 1 ^ 3 + x 1 * (Real.cos (2 * x 0) + 2) ^ 2 / 4 -
            x 1 * (Real.sin (4 * x 0) + 2) ^ 2 / (4 * γ ^ 2)] := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2204_10987.example3Drift`. -/
@[simp, grind =]
theorem example3Drift_apply (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example3Drift γ x =
      WithLp.toLp 2
        ![-x 0 + x 1,
          -x 0 ^ 3 - x 1 ^ 3 + x 1 * (Real.cos (2 * x 0) + 2) ^ 2 / 4 -
            x 1 * (Real.sin (4 * x 0) + 2) ^ 2 / (4 * γ ^ 2)] := by
  rfl

/-- Control vector field `g(x) = [0, cos(2 x₁) + 2]ᵀ` of Example 3. -/
noncomputable def example3ControlField (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, Real.cos (2 * x 0) + 2]

/-- Definitional formula for `Papers.arxiv_2204_10987.example3ControlField`. -/
theorem example3ControlField_def (x : EuclideanSpace ℝ (Fin 2)) :
    example3ControlField x = WithLp.toLp 2 ![0, Real.cos (2 * x 0) + 2] := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2204_10987.example3ControlField`. -/
@[simp, grind =]
theorem example3ControlField_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example3ControlField x = WithLp.toLp 2 ![0, Real.cos (2 * x 0) + 2] := by rfl

/-- Consistent disturbance vector field `h(x) = [0, sin(4 x₁) + 2]ᵀ` of Example 3 matching the
drift term and optimal policy formula. -/
noncomputable def example3AdversaryField (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, Real.sin (4 * x 0) + 2]

/-- Definitional formula for `Papers.arxiv_2204_10987.example3AdversaryField`. -/
theorem example3AdversaryField_def (x : EuclideanSpace ℝ (Fin 2)) :
    example3AdversaryField x = WithLp.toLp 2 ![0, Real.sin (4 * x 0) + 2] := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2204_10987.example3AdversaryField`. -/
@[simp, grind =]
theorem example3AdversaryField_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example3AdversaryField x = WithLp.toLp 2 ![0, Real.sin (4 * x 0) + 2] := by rfl

/-- Disturbance vector field `h_printed(x) = [0, sin(4 x₁) + 4]ᵀ` as printed in Section V.C. -/
noncomputable def example3AdversaryFieldPrinted (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, Real.sin (4 * x 0) + 4]

/-- Definitional formula for `Papers.arxiv_2204_10987.example3AdversaryFieldPrinted`. -/
theorem example3AdversaryFieldPrinted_def (x : EuclideanSpace ℝ (Fin 2)) :
    example3AdversaryFieldPrinted x = WithLp.toLp 2 ![0, Real.sin (4 * x 0) + 4] := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2204_10987.example3AdversaryFieldPrinted`. -/
@[simp, grind =]
theorem example3AdversaryFieldPrinted_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example3AdversaryFieldPrinted x = WithLp.toLp 2 ![0, Real.sin (4 * x 0) + 4] := by rfl

/-- Nonnegative quartic state cost `q(x) = x₁⁴ + x₂⁴` for Example 3. -/
def example3StateCost (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 ^ 4 + x 1 ^ 4

/-- Definitional formula for `Papers.arxiv_2204_10987.example3StateCost`. -/
theorem example3StateCost_def (x : EuclideanSpace ℝ (Fin 2)) :
    example3StateCost x = x 0 ^ 4 + x 1 ^ 4 := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2204_10987.example3StateCost`. -/
@[simp, grind =]
theorem example3StateCost_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example3StateCost x = x 0 ^ 4 + x 1 ^ 4 := by rfl

/-- Analytical HJIE optimal value function `V*(x) = (1/4) x₁⁴ + (1/2) x₂²` of Example 3. -/
noncomputable def example3Value (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 4 : ℝ) * x 0 ^ 4 + (1 / 2 : ℝ) * x 1 ^ 2

/-- Definitional formula for `Papers.arxiv_2204_10987.example3Value`. -/
theorem example3Value_def (x : EuclideanSpace ℝ (Fin 2)) :
    example3Value x = (1 / 4 : ℝ) * x 0 ^ 4 + (1 / 2 : ℝ) * x 1 ^ 2 := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2204_10987.example3Value`. -/
@[simp, grind =]
theorem example3Value_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example3Value x = (1 / 4 : ℝ) * x 0 ^ 4 + (1 / 2 : ℝ) * x 1 ^ 2 := by rfl

/-- Initial stabilizing feedback controller `u₀(x)` of Example 3 cancelling the trigonometric
terms in `example3Drift γ`. -/
noncomputable def example3InitControl (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(x 1 * (Real.cos (2 * x 0) + 2) ^ 2 / 4 -
      x 1 * (Real.sin (4 * x 0) + 2) ^ 2 / (4 * γ ^ 2)) /
    (Real.cos (2 * x 0) + 2)

/-- Definitional formula for `Papers.arxiv_2204_10987.example3InitControl`. -/
theorem example3InitControl_def (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example3InitControl γ x =
      -(x 1 * (Real.cos (2 * x 0) + 2) ^ 2 / 4 -
          x 1 * (Real.sin (4 * x 0) + 2) ^ 2 / (4 * γ ^ 2)) /
        (Real.cos (2 * x 0) + 2) := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2204_10987.example3InitControl`. -/
@[simp, grind =]
theorem example3InitControl_apply (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example3InitControl γ x =
      -(x 1 * (Real.cos (2 * x 0) + 2) ^ 2 / 4 -
          x 1 * (Real.sin (4 * x 0) + 2) ^ 2 / (4 * γ ^ 2)) /
        (Real.cos (2 * x 0) + 2) := by
  rfl

/-- Seven-monomial polynomial basis `[x₁, x₂, x₁² x₂, x₁³, x₂², x₂³, x₁⁴]` of Example 3. -/
def example3Basis (x : EuclideanSpace ℝ (Fin 2)) : Fin 7 → ℝ :=
  ![x 0, x 1, x 0 ^ 2 * x 1, x 0 ^ 3, x 1 ^ 2, x 1 ^ 3, x 0 ^ 4]

/-- Definitional formula for `Papers.arxiv_2204_10987.example3Basis`. -/
theorem example3Basis_def (x : EuclideanSpace ℝ (Fin 2)) :
    example3Basis x = ![x 0, x 1, x 0 ^ 2 * x 1, x 0 ^ 3, x 1 ^ 2, x 1 ^ 3, x 0 ^ 4] := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2204_10987.example3Basis`. -/
@[simp, grind =]
theorem example3Basis_apply (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 7) :
    example3Basis x j = (![x 0, x 1, x 0 ^ 2 * x 1, x 0 ^ 3, x 1 ^ 2, x 1 ^ 3, x 0 ^ 4]) j := by
  rfl

/-- Exact value-function coefficient vector `[0, 0, 0, 0, 1/2, 0, 1/4]` for Example 3. -/
noncomputable def example3ExactCoeff : Fin 7 → ℝ :=
  ![0, 0, 0, 0, 1 / 2, 0, 1 / 4]

/-- Definitional formula for `Papers.arxiv_2204_10987.example3ExactCoeff`. -/
theorem example3ExactCoeff_def :
    example3ExactCoeff = ![0, 0, 0, 0, 1 / 2, 0, 1 / 4] := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2204_10987.example3ExactCoeff`. -/
@[simp, grind =]
theorem example3ExactCoeff_apply (j : Fin 7) :
    example3ExactCoeff j = (![0, 0, 0, 0, 1 / 2, 0, 1 / 4]) j := by rfl

/-- Example 3 satisfies `IsSmoothEquilibriumDynamics` for every parameter `γ : ℝ`. -/
theorem isSmoothEquilibriumDynamics_example3 (γ : ℝ) :
    IsSmoothEquilibriumDynamics (example3Drift γ) example3ControlField example3AdversaryField := by
  rw [isSmoothEquilibriumDynamics_iff]
  have hcos : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (2 * x 0) + 2) :=
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_coord0)).add contDiff_const
  have hsin : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (4 * x 0) + 2) :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_coord0)).add contDiff_const
  refine ⟨contDiff_toLp2_fin2 (contDiff_coord0.neg.add contDiff_coord1) ?_,
    contDiff_toLp2_fin2 contDiff_const hcos,
    contDiff_toLp2_fin2 contDiff_const hsin, ?_⟩
  · exact (((contDiff_coord0.pow 3).neg.sub (contDiff_coord1.pow 3)).add
      ((contDiff_coord1.mul (hcos.pow 2)).div_const 4)).sub
      ((contDiff_coord1.mul (hsin.pow 2)).div_const (4 * γ ^ 2))
  · ext i
    fin_cases i <;> simp [example3Drift_apply]

/-- Exact gradient `∇ V*(x) = [x₁³, x₂]ᵀ` of `example3Value`. -/
theorem hasGradientAt_example3Value (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt example3Value (WithLp.toLp 2 ![x 0 ^ 3, x 1]) x := by
  apply hasGradientAt_fin2
  have h1 := ((hasFDerivAt_coord0 x).pow 4).const_mul (1 / 4 : ℝ)
  have h2 := ((hasFDerivAt_coord1 x).pow 2).const_mul (1 / 2 : ℝ)
  refine (h1.add h2).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, coordCLM_apply, smul_eq_mul]
  ring

/-- `gradient example3Value x = WithLp.toLp 2 ![x 0 ^ 3, x 1]`. -/
theorem gradient_example3Value (x : EuclideanSpace ℝ (Fin 2)) :
    gradient example3Value x = WithLp.toLp 2 ![x 0 ^ 3, x 1] :=
  (hasGradientAt_example3Value x).gradient

/-- Koopman generator `(K_f V*)(x)` for Example 3. -/
theorem koopmanGen_example3Drift_example3Value (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    koopmanGen (example3Drift γ) example3Value x =
      -x 0 ^ 4 - x 1 ^ 4 + x 1 ^ 2 * (Real.cos (2 * x 0) + 2) ^ 2 / 4 -
        x 1 ^ 2 * (Real.sin (4 * x 0) + 2) ^ 2 / (4 * γ ^ 2) := by
  rw [koopmanGen_apply, example3Drift_apply, gradient_example3Value, PiLp.inner_apply,
    Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Koopman generator `(K_g V*)(x) = (cos(2 x₁) + 2) x₂` for Example 3. -/
theorem koopmanGen_example3ControlField_example3Value (x : EuclideanSpace ℝ (Fin 2)) :
    koopmanGen example3ControlField example3Value x = (Real.cos (2 * x 0) + 2) * x 1 := by
  rw [koopmanGen_apply, example3ControlField_apply, gradient_example3Value, PiLp.inner_apply,
    Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Koopman generator `(K_h V*)(x) = (sin(4 x₁) + 2) x₂` for Example 3. -/
theorem koopmanGen_example3AdversaryField_example3Value (x : EuclideanSpace ℝ (Fin 2)) :
    koopmanGen example3AdversaryField example3Value x = (Real.sin (4 * x 0) + 2) * x 1 := by
  rw [koopmanGen_apply, example3AdversaryField_apply, gradient_example3Value, PiLp.inner_apply,
    Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Optimal HJIE control policy `u*(x) = -(1/2)(cos(2 x₁) + 2) x₂` for Example 3 with `r = 1`. -/
theorem optimalControlLaw_example3 (x : EuclideanSpace ℝ (Fin 2)) :
    optimalControlLaw 1 example3ControlField example3Value x =
      -(1 / 2 : ℝ) * (Real.cos (2 * x 0) + 2) * x 1 := by
  rw [optimalControlLaw_apply, koopmanGen_example3ControlField_example3Value]
  ring

/-- Optimal HJIE adversarial policy `ω*(x) = (1 / (2 γ²))(sin(4 x₁) + 2) x₂` for Example 3. -/
theorem optimalAdversaryLaw_example3 (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    optimalAdversaryLaw γ example3AdversaryField example3Value x =
      (1 / (2 * γ ^ 2)) * (Real.sin (4 * x 0) + 2) * x 1 := by
  rw [optimalAdversaryLaw_apply, koopmanGen_example3AdversaryField_example3Value]
  ring

/-- `example3Value` solves the classical HJIE (`IsClassicalHJISol`) for every `γ ≠ 0` (including
`γ = 8`) with `q(x) = x₁⁴ + x₂⁴` and `r = 1`. -/
theorem isClassicalHJISol_example3 {γ : ℝ} (hγ : γ ≠ 0) :
    IsClassicalHJISol (example3Drift γ) example3ControlField example3AdversaryField
      example3StateCost 1 γ example3Value := by
  rw [isClassicalHJISol_iff]
  refine ⟨by simp [example3Value_apply], fun x ↦ ?_⟩
  rw [classicalHJIResidual_apply, example3StateCost_apply,
    koopmanGen_example3Drift_example3Value, koopmanGen_example3ControlField_example3Value,
    koopmanGen_example3AdversaryField_example3Value, inv_one]
  field_simp [hγ]
  ring

/-- `example3Value` solves the Koopman HJIE (`IsKoopmanHJISol`) for every `γ ≠ 0` (including
`γ = 8`) with `q(x) = x₁⁴ + x₂⁴` and `r = 1`. -/
theorem isKoopmanHJISol_example3 {γ : ℝ} (hγ : γ ≠ 0) :
    IsKoopmanHJISol (example3Drift γ) example3ControlField example3AdversaryField
      example3StateCost 1 γ example3Value :=
  ((isKoopmanHJISol_and_zero_iff_isClassicalHJISol one_ne_zero hγ).mpr
    (isClassicalHJISol_example3 hγ)).1

/-- Exact representation `basisApprox example3Basis example3ExactCoeff = example3Value`. -/
theorem basisApprox_example3Basis_eq :
    basisApprox example3Basis example3ExactCoeff = example3Value := by
  ext x
  simp only [basisApprox_apply, dotProduct, Fin.sum_univ_seven, example3Basis_apply,
    example3ExactCoeff_apply, example3Value_apply]
  dsimp [Fin.isValue]
  ring

/-- KPI control policy update evaluated at `example3ExactCoeff` yields
`-(1/2)(cos(2 x₁) + 2) x₂`. -/
theorem kpiControlUpdate_example3 (x : EuclideanSpace ℝ (Fin 2)) :
    kpiControlUpdate 1 example3ControlField example3Basis example3ExactCoeff x =
      -(1 / 2 : ℝ) * (Real.cos (2 * x 0) + 2) * x 1 := by
  rw [kpiControlUpdate_eq_optimalControlLaw, basisApprox_example3Basis_eq,
    optimalControlLaw_example3]

/-- KPI adversary policy update evaluated at `example3ExactCoeff` yields
`(1 / (2 γ²))(sin(4 x₁) + 2) x₂`. -/
theorem kpiAdversaryUpdate_example3 (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    kpiAdversaryUpdate γ example3AdversaryField example3Basis example3ExactCoeff x =
      (1 / (2 * γ ^ 2)) * (Real.sin (4 * x 0) + 2) * x 1 := by
  rw [kpiAdversaryUpdate_eq_optimalAdversaryLaw, basisApprox_example3Basis_eq,
    optimalAdversaryLaw_example3]

/-- Positivity `0 < cos(2 t) + 2` ensuring `example3InitControl` never divides by zero. -/
private lemma cos_two_mul_add_two_pos (t : ℝ) : 0 < Real.cos (2 * t) + 2 := by
  linarith [Real.neg_one_le_cos (2 * t)]

/-- Under `example3InitControl γ` and zero disturbance, the closed-loop drift of Example 3 cancels
all trigonometric terms and reduces to `[-x₁ + x₂, -x₁³ - x₂³]ᵀ`. -/
theorem closedLoopField_example3InitControl (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    closedLoopField (example3Drift γ) example3ControlField example3AdversaryField
        (example3InitControl γ) 0 x =
      WithLp.toLp 2 ![-x 0 + x 1, -x 0 ^ 3 - x 1 ^ 3] := by
  have hpos : Real.cos (2 * x 0) + 2 ≠ 0 := (cos_two_mul_add_two_pos (x 0)).ne'
  ext i
  fin_cases i
  · simp only [closedLoopField_apply, example3Drift_apply, example3ControlField_apply,
      example3AdversaryField_apply, example3InitControl_apply, Pi.zero_apply, zero_smul, add_zero,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp [Fin.isValue]
    ring
  · simp only [closedLoopField_apply, example3Drift_apply, example3ControlField_apply,
      example3AdversaryField_apply, example3InitControl_apply, Pi.zero_apply, zero_smul, add_zero,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp [Fin.isValue]
    rw [div_mul_cancel₀ _ hpos]
    ring

/-- **Erratum witness 1 for Section V.C (line 419):** with the printed disturbance vector field
`example3AdversaryFieldPrinted x = [0, sin(4 x₁) + 4]ᵀ` and `γ ≠ 0`, `example3Value` cannot solve
the classical HJIE for *any* nonnegative state cost `q : EuclideanSpace ℝ (Fin 2) → ℝ` (`q ≥ 0`),
because evaluating at `x = [0, γ⁻¹]ᵀ` forces `q(x) = -2 / γ⁴ < 0`. -/
theorem not_isClassicalHJISol_example3_printed_adversary_any_nonneg_cost {γ : ℝ} (hγ : γ ≠ 0)
    {q : EuclideanSpace ℝ (Fin 2) → ℝ} (hq : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ q x) :
    ¬ IsClassicalHJISol (example3Drift γ) example3ControlField example3AdversaryFieldPrinted
      q 1 γ example3Value := by
  intro hsol
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, γ⁻¹]
  have hres := (isClassicalHJISol_iff.mp hsol).2 x₀
  have hgen_h : koopmanGen example3AdversaryFieldPrinted example3Value x₀ = 4 * γ⁻¹ := by
    rw [koopmanGen_apply, example3AdversaryFieldPrinted_apply, gradient_example3Value,
      PiLp.inner_apply, Fin.sum_univ_two]
    simp only [x₀, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, Real.sin_zero]
    ring
  rw [classicalHJIResidual_apply, koopmanGen_example3Drift_example3Value,
    koopmanGen_example3ControlField_example3Value, hgen_h, inv_one] at hres
  have hval : q x₀ + 2 / γ ^ 4 = 0 := by
    have hx0 : x₀ 0 = 0 := rfl
    have hx1 : x₀ 1 = γ⁻¹ := rfl
    rw [hx0, hx1] at hres
    simp only [mul_zero, Real.cos_zero, Real.sin_zero] at hres
    have halg : q x₀ + (-0 ^ 4 - (γ⁻¹) ^ 4 + (γ⁻¹) ^ 2 * (1 + 2) ^ 2 / 4 -
        (γ⁻¹) ^ 2 * (0 + 2) ^ 2 / (4 * γ ^ 2)) -
        1 / 4 * ((1 + 2) * γ⁻¹) ^ 2 + 1 / (4 * γ ^ 2) * (4 * γ⁻¹) ^ 2 = q x₀ + 2 / γ ^ 4 := by
      field_simp [hγ]
      ring
    linarith
  have hpos : 0 < 2 / γ ^ 4 := div_pos two_pos (by positivity)
  linarith [hq x₀]

/-- **Erratum witness 2 for Section V.C (line 424):** for `γ > 0` (such as `γ = 8`), the un-halved
formulas `k_printed(x) = -(cos(2 x₁) + 2) x₂` and `l_printed(x) = γ⁻²(sin(4 x₁) + 2) x₂` printed in
Section V.C fail the Isaacs saddle-point condition at `x = [0, 1]ᵀ`. -/
theorem example3_printed_policies_not_saddlePoint {γ : ℝ} (hγ : 0 < γ) :
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let u_printed : ℝ := -(Real.cos (2 * x₁ 0) + 2) * x₁ 1
    let w_printed : ℝ := (1 / γ ^ 2) * (Real.sin (4 * x₁ 0) + 2) * x₁ 1
    ¬ IsSaddlePointOn Set.univ Set.univ
      (isaacsHamiltonian (example3Drift γ) example3ControlField example3AdversaryField
        example3StateCost 1 γ example3Value x₁)
      u_printed w_printed := by
  intro x₁ u_printed w_printed hsaddle
  have hu_eq := ((isSaddlePointOn_isaacsHamiltonian_iff zero_lt_one hγ
    (example3Drift γ) example3ControlField example3AdversaryField
    example3StateCost example3Value x₁ u_printed w_printed).mp hsaddle).1
  rw [optimalControlLaw_example3] at hu_eq
  have hx10 : x₁ 0 = 0 := rfl
  have hx11 : x₁ 1 = 1 := rfl
  simp only [u_printed, hx10, hx11, mul_zero, Real.cos_zero] at hu_eq
  norm_num at hu_eq

/-- **Erratum witness 3 for Section V.C (line 424):** omitting the leading minus sign in the
printed initial controller fails to cancel the trigonometric drift terms in `example3Drift 8` at
`x = [0, 1]ᵀ`. -/
theorem example3_printed_init_control_not_cancelling :
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let u_printed : ℝ :=
      (x₁ 1 * (Real.cos (2 * x₁ 0) + 2) ^ 2 / 4 -
        x₁ 1 * (Real.sin (4 * x₁ 0) + 2) ^ 2 / (4 * (8 : ℝ) ^ 2)) /
        (Real.cos (2 * x₁ 0) + 2)
    closedLoopField (example3Drift 8) example3ControlField example3AdversaryField
        (fun _ ↦ u_printed) 0 x₁ ≠
      WithLp.toLp 2 ![-x₁ 0 + x₁ 1, -x₁ 0 ^ 3 - x₁ 1 ^ 3] := by
  intro x₁ u_printed heq
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
  have hx10 : x₁ 0 = 0 := rfl
  have hx11 : x₁ 1 = 1 := rfl
  simp only [u_printed, closedLoopField_apply, example3Drift_apply, example3ControlField_apply,
    example3AdversaryField_apply, Pi.zero_apply, zero_smul, add_zero, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, hx10, hx11, mul_zero, Real.cos_zero, Real.sin_zero] at h1
  norm_num at h1

end Example3

end Papers.arxiv_2204_10987
