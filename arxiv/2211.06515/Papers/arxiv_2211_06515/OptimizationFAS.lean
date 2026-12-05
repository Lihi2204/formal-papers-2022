module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Ponce, Ruipeng Li, Christina Mao,
   Panayot Vassilevski, "Multilevel-in-Layer Training for Deep Neural Network Regression",
   arXiv:2211.06515 (v1), https://arxiv.org/abs/2211.06515. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Topology.MetricSpace.Lipschitz
public import PaperLib.Optimization.FirstOrder.SubspaceGradientDescent
public import Papers.arxiv_2211_06515.Defs
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Operator.Asymptotics
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.Gradient

/-!
# Two-Level FAS Optimization Theory and Galerkin Coarse Functional Guidelines

Abstract two-level Full Approximation Scheme (FAS) optimization calculus, coarse stationarity,
exact quadratic and asymptotic $C^2$ first-order optimality after coarse-to-fine correction,
coarse-space projection and orthogonality properties, and chain-rule guidelines for the exact
Galerkin coarse functional $g_c(x_c) = g(P x_c)$, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2211.06515».fasNonlinearRHS`,
  `Papers.«arxiv-2211.06515».fas_linear_coarse_eq_iff`: algebraic reduction of the nonlinear FAS
  coarse equation $A_c x_c = R b + (A_c(R x) - R(A x))$ to the linear coarse-grid residual
  correction equation $A_c(x_c - R x) = R(b - A x)$.
- `Papers.«arxiv-2211.06515».gradient_auxCoarseObj`,
  `Papers.«arxiv-2211.06515».gradient_dampedCoarseObj`,
  `Papers.«arxiv-2211.06515».gradient_coarseFASObj`,
  `Papers.«arxiv-2211.06515».gradient_coarseFASObj_at_pi`: Fréchet gradients of the $\tau$-corrected
  coarse functionals and exact first-order gradient matching $\nabla \widehat{g}_c(\Pi x) =
  R \nabla g(x)$.
- `Papers.«arxiv-2211.06515».gradLinearRemainder`,
  `Papers.«arxiv-2211.06515».fas_correction_property`,
  `Papers.«arxiv-2211.06515».restricted_gradient_fasUpdate_expansion`: Taylor linearization of
  coarse stationarity and of the post-correction restricted gradient
  $R \nabla g(x_{\mathrm{new}})$.
- `Papers.«arxiv-2211.06515».fas_theorem_quadratic`,
  `Papers.«arxiv-2211.06515».fas_theorem_first_order`,
  `Papers.«arxiv-2211.06515».fas_theorem_isLittleO`: exact post-correction vanishing
  $R \nabla g(x_{\mathrm{new}}) = 0$ on self-adjoint quadratic objectives under
  $R H_g(x) P = H_{g_c}(\Pi x)$, exact second-order remainder cancellation on differentiable
  objectives, and $o(\|x_c - \Pi x\|)$ asymptotic optimality on $C^2$ objectives.
- `Papers.«arxiv-2211.06515».exists_nonquadratic_fas_theorem_nonzero`,
  `Papers.«arxiv-2211.06515».exists_nonsymmetric_restricted_hessian_of_ne_adjoint`: smooth
  counterexample witnessing non-vanishing higher-order remainder for non-quadratic functionals,
  and 2D witness demonstrating necessity of $R = P^*$ for Hessian symmetry.
- `Papers.«arxiv-2211.06515».isIdempotentElem_coarseProjector`,
  `Papers.«arxiv-2211.06515».adjoint_eq_zero_iff_mem_range_orthogonal`: idempotence of
  $Q = P \Pi$ under $\Pi P = I$, and coarse-range orthogonality of post-correction gradients.
- `Papers.«arxiv-2211.06515».gradient_galerkinCoarseObj`,
  `Papers.«arxiv-2211.06515».hessianOperator_galerkinCoarseObj`,
  `Papers.«arxiv-2211.06515».norm_hessianOperator_galerkinCoarseObj_sub_le`: gradient and Hessian
  chain rules and approximation error bounds for $g_c(x_c) = g(P x_c)$.

## Source correspondence

- `arXiv:2211.06515v1`, Section 2.1.1 (`multigrid_background.tex`, Equation `FAS coarse problem`).
- `arXiv:2211.06515v1`, Section 3 (`fas.tex`, Equations `fine level problem`,
  `eq:tau_corrected_aux`, `TL FAS correction`).
- `arXiv:2211.06515v1`, Section 3.1 (`fas.tex`, Equation `FAS correction property`).
- `arXiv:2211.06515v1`, Section 3.2 (`fas.tex`, Equation `expansion for FAS correction`,
  Theorem 3.1, Equations `FAS identity`, `R is P transpose`, `coarse level projection`, and
  Remark 3.1).
- `arXiv:2211.06515v1`, Section 3.3 (`fas.tex`, Equation `exact choice` and Guidelines (A)–(C)).
-/

public section

namespace Papers.arxiv_2211_06515

open Filter Topology Asymptotics
open scoped InnerProductSpace Matrix

/-! ### 1. Background FAS Nonlinear-to-Linear Residual Reduction -/

section BackgroundFASEquation

variable {E E_c : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E_c] [NormedSpace ℝ E_c]

/-- Right-hand side $R b + (g_c(R x) - R(g(x)))$ of the nonlinear Full Approximation Scheme
coarse-grid equation associated with a fine system $g(x) = b$. -/
def fasNonlinearRHS (ROp : E →L[ℝ] E_c) (g : E → E) (g_c : E_c → E_c) (b x : E) : E_c :=
  ROp b + (g_c (ROp x) - ROp (g x))

/-- Unapplied definitional form of `fasNonlinearRHS`. -/
theorem fasNonlinearRHS_def (ROp : E →L[ℝ] E_c) (g : E → E) (g_c : E_c → E_c) (b : E) :
    fasNonlinearRHS ROp g g_c b = fun x ↦ ROp b + (g_c (ROp x) - ROp (g x)) := by
  rfl

@[simp, grind =]
theorem fasNonlinearRHS_apply (ROp : E →L[ℝ] E_c) (g : E → E) (g_c : E_c → E_c) (b x : E) :
    fasNonlinearRHS ROp g g_c b x = ROp b + (g_c (ROp x) - ROp (g x)) := by
  rfl

/-- For linear operators $A$ and $A_c$, the FAS coarse equation
$A_c x_c = R b + (A_c(R x) - R(A x))$ is algebraically equivalent to the coarse-grid residual
correction equation $A_c(x_c - R x) = R(b - A x)$. -/
theorem fas_linear_coarse_eq_iff (A : E →L[ℝ] E) (A_c : E_c →L[ℝ] E_c) (ROp : E →L[ℝ] E_c)
    (b x : E) (x_c : E_c) :
    A_c x_c = ROp b + (A_c (ROp x) - ROp (A x)) ↔ A_c (x_c - ROp x) = ROp (b - A x) := by
  rw [map_sub, map_sub]
  constructor <;> intro h
  · rw [h]
    abel
  · have h' := congr_arg (· + A_c (ROp x)) h
    calc
      A_c x_c = A_c x_c - A_c (ROp x) + A_c (ROp x) := (sub_add_cancel _ _).symm
      _ = ROp b - ROp (A x) + A_c (ROp x) := by exact h'
      _ = ROp b + (A_c (ROp x) - ROp (A x)) := by abel

/-- Linear residual formulation of the FAS coarse equation in terms of
`Optimization.linearResidual`. -/
theorem fas_linear_coarse_eq_linearResidual_iff {H H_c : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H_c] [InnerProductSpace ℝ H_c]
    (A : H →L[ℝ] H) (A_c : H_c →L[ℝ] H_c) (ROp : H →L[ℝ] H_c) (b x : H) (x_c : H_c) :
    A_c x_c = fasNonlinearRHS ROp A A_c b x ↔
      A_c (x_c - ROp x) = ROp (Optimization.linearResidual A b x) := by
  rw [fasNonlinearRHS_apply, Optimization.linearResidual_def]
  exact fas_linear_coarse_eq_iff A A_c ROp b x x_c

end BackgroundFASEquation

/-! ### 2. Coarse FAS Functional Calculus and Stationarity -/

section CoarseFASCalculus

variable {E E_c : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E_c] [InnerProductSpace ℝ E_c] [CompleteSpace E_c]

private theorem hasGradientAt_inner_const (τ x_c : E_c) :
    HasGradientAt (fun y : E_c ↦ ⟪y, τ⟫_ℝ) τ x_c := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin : (fun y : E_c ↦ ⟪y, τ⟫_ℝ) = ⇑(InnerProductSpace.toDual ℝ E_c τ) := by
    ext y
    exact real_inner_comm τ y
  rw [hlin]
  exact (InnerProductSpace.toDual ℝ E_c τ).hasFDerivAt

/-- Fréchet gradient of `auxCoarseObj g_c τ` at a point `x_c`. -/
theorem hasGradientAt_auxCoarseObj {g_c : E_c → ℝ} {v τ x_c : E_c}
    (hg_c : HasGradientAt g_c v x_c) :
    HasGradientAt (auxCoarseObj g_c τ) (v - τ) x_c := by
  rw [auxCoarseObj_def, hasGradientAt_iff_hasFDerivAt, map_sub]
  exact (hasGradientAt_iff_hasFDerivAt.mp hg_c).sub
    (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_inner_const τ x_c))

/-- Gradient formula $\nabla \widehat{g}_c(x_c) = \nabla g_c(x_c) - \tau$ for `auxCoarseObj`. -/
theorem gradient_auxCoarseObj {g_c : E_c → ℝ} {x_c : E_c} (τ : E_c)
    (hg_c : DifferentiableAt ℝ g_c x_c) :
    gradient (auxCoarseObj g_c τ) x_c = gradient g_c x_c - τ :=
  (hasGradientAt_auxCoarseObj hg_c.hasGradientAt).gradient

/-- Fréchet gradient of `dampedCoarseObj g_c γ τ` at a point `x_c`. -/
theorem hasGradientAt_dampedCoarseObj {g_c : E_c → ℝ} {v τ x_c : E_c} (γ : ℝ)
    (hg_c : HasGradientAt g_c v x_c) :
    HasGradientAt (dampedCoarseObj g_c γ τ) (v - γ • τ) x_c := by
  rw [dampedCoarseObj_def, hasGradientAt_iff_hasFDerivAt, map_sub, map_smul]
  exact (hasGradientAt_iff_hasFDerivAt.mp hg_c).sub
    ((hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_inner_const τ x_c)).const_mul γ)

/-- Gradient formula $\nabla \widehat{g}_{c,\gamma}(x_c) = \nabla g_c(x_c) - \gamma \tau$ for
`dampedCoarseObj`. -/
theorem gradient_dampedCoarseObj {g_c : E_c → ℝ} {x_c : E_c} (γ : ℝ) (τ : E_c)
    (hg_c : DifferentiableAt ℝ g_c x_c) :
    gradient (dampedCoarseObj g_c γ τ) x_c = gradient g_c x_c - γ • τ :=
  (hasGradientAt_dampedCoarseObj γ hg_c.hasGradientAt).gradient

/-- Fréchet gradient of the two-level `coarseFASObj` functional at `x_c`. -/
theorem hasGradientAt_coarseFASObj (PiOp ROp : E →L[ℝ] E_c) (g : E → ℝ) {g_c : E_c → ℝ}
    (x : E) {v x_c : E_c} (hg_c : HasGradientAt g_c v x_c) :
    HasGradientAt (coarseFASObj PiOp ROp g g_c x)
      (v - gradient g_c (PiOp x) + ROp (gradient g x)) x_c := by
  have heq : coarseFASObj PiOp ROp g g_c x =
      auxCoarseObj g_c (tauCorrection PiOp ROp g g_c x) := by
    ext y_c
    rw [coarseFASObj_apply, auxCoarseObj_apply, tauCorrection_apply]
  rw [heq]
  have hgrad := hasGradientAt_auxCoarseObj (τ := tauCorrection PiOp ROp g g_c x) hg_c
  rw [tauCorrection_apply] at hgrad
  have hvec : v - (gradient g_c (PiOp x) - ROp (gradient g x)) =
      v - gradient g_c (PiOp x) + ROp (gradient g x) := by abel
  rw [tauCorrection_apply]
  rwa [hvec] at hgrad

/-- Gradient of the two-level `coarseFASObj` functional:
$\nabla \widehat{g}_c(x_c) = \nabla g_c(x_c) - \nabla g_c(\Pi x) + R \nabla g(x)$. -/
theorem gradient_coarseFASObj (PiOp ROp : E →L[ℝ] E_c) (g : E → ℝ) {g_c : E_c → ℝ}
    (x : E) {x_c : E_c} (hg_c : DifferentiableAt ℝ g_c x_c) :
    gradient (coarseFASObj PiOp ROp g g_c x) x_c =
      gradient g_c x_c - gradient g_c (PiOp x) + ROp (gradient g x) :=
  (hasGradientAt_coarseFASObj PiOp ROp g x hg_c.hasGradientAt).gradient

/-- Exact first-order gradient consistency at the restricted iterate $x_c = \Pi x$: the gradient
of `coarseFASObj` at $\Pi x$ equals the restricted fine gradient $R \nabla g(x)$. -/
theorem gradient_coarseFASObj_at_pi (PiOp ROp : E →L[ℝ] E_c) (g : E → ℝ) {g_c : E_c → ℝ}
    (x : E) (hg_c : DifferentiableAt ℝ g_c (PiOp x)) :
    gradient (coarseFASObj PiOp ROp g g_c x) (PiOp x) = ROp (gradient g x) := by
  rw [gradient_coarseFASObj PiOp ROp g x hg_c, sub_self, zero_add]

/-- First-order stationarity characterization for `coarseFASObj` at a differentiable point `x_c`. -/
theorem gradient_coarseFASObj_eq_zero_iff (PiOp ROp : E →L[ℝ] E_c) (g : E → ℝ) {g_c : E_c → ℝ}
    (x : E) {x_c : E_c} (hg_c : DifferentiableAt ℝ g_c x_c) :
    gradient (coarseFASObj PiOp ROp g g_c x) x_c = 0 ↔
      gradient g_c x_c - gradient g_c (PiOp x) + ROp (gradient g x) = 0 := by
  rw [gradient_coarseFASObj PiOp ROp g x hg_c]

/-- Any local minimizer `x_c` of `coarseFASObj` at which `g_c` is differentiable satisfies the
coarse FAS stationarity equation $\nabla g_c(x_c) - \nabla g_c(\Pi x) + R \nabla g(x) = 0$. -/
theorem coarse_stationarity_of_isLocalMin {PiOp ROp : E →L[ℝ] E_c} {g : E → ℝ} {g_c : E_c → ℝ}
    {x : E} {x_c : E_c} (hmin : IsLocalMin (coarseFASObj PiOp ROp g g_c x) x_c)
    (hg_c : DifferentiableAt ℝ g_c x_c) :
    gradient g_c x_c - gradient g_c (PiOp x) + ROp (gradient g x) = 0 := by
  have h0 : gradient (coarseFASObj PiOp ROp g g_c x) x_c = 0 :=
    TauCeti.gradient_eq_zero_iff.mpr hmin.fderiv_eq_zero
  exact (gradient_coarseFASObj_eq_zero_iff PiOp ROp g x hg_c).mp h0

/-- First-order Taylor remainder $\nabla f(z) - \nabla f(y) - H_f(y)(z - y)$ of the gradient map
about a base point `y`. -/
noncomputable def gradLinearRemainder (f : E → ℝ) (y z : E) : E :=
  gradient f z - gradient f y - TauCeti.hessianOperator f y (z - y)

/-- Unapplied definitional form of `gradLinearRemainder`. -/
theorem gradLinearRemainder_def (f : E → ℝ) (y : E) :
    gradLinearRemainder f y =
      fun z ↦ gradient f z - gradient f y - TauCeti.hessianOperator f y (z - y) := by
  rfl

@[simp, grind =]
theorem gradLinearRemainder_apply (f : E → ℝ) (y z : E) :
    gradLinearRemainder f y z =
      gradient f z - gradient f y - TauCeti.hessianOperator f y (z - y) := by
  rfl

theorem gradLinearRemainder_self (f : E → ℝ) (y : E) :
    gradLinearRemainder f y y = 0 := by
  rw [gradLinearRemainder_apply, sub_self, sub_self, map_zero, sub_zero]

/-- Exact decomposition of $\nabla f(z)$ around $y$ into constant, Hessian, and remainder terms. -/
theorem gradient_eq_add_hessianOperator_add_remainder (f : E → ℝ) (y z : E) :
    gradient f z = gradient f y + TauCeti.hessianOperator f y (z - y) +
      gradLinearRemainder f y z := by
  rw [gradLinearRemainder_apply]
  abel

/-- For any functional $f$ that is $C^2$ at $y$, the gradient linearization remainder is
$o(\|z - y\|)$ as $z \to y$. -/
theorem gradLinearRemainder_isLittleO {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) :
    gradLinearRemainder f y =o[𝓝 y] (· - y) := by
  rw [gradLinearRemainder_def]
  exact hasFDerivAt_iff_isLittleO.mp hf.hasFDerivAt_gradient

/-- Linearized coarse FAS correction identity: at any stationary point `x_c` of `coarseFASObj`,
$R \nabla g(x) + H_{g_c}(\Pi x)(x_c - \Pi x) + r_{g_c}(\Pi x, x_c) = 0$. -/
theorem fas_correction_property {PiOp ROp : E →L[ℝ] E_c} {g : E → ℝ} {g_c : E_c → ℝ}
    {x : E} {x_c : E_c} (hg_c : DifferentiableAt ℝ g_c x_c)
    (hstat : gradient (coarseFASObj PiOp ROp g g_c x) x_c = 0) :
    ROp (gradient g x) + TauCeti.hessianOperator g_c (PiOp x) (x_c - PiOp x) +
      gradLinearRemainder g_c (PiOp x) x_c = 0 := by
  have h := (gradient_coarseFASObj_eq_zero_iff PiOp ROp g x hg_c).mp hstat
  rw [gradLinearRemainder_apply]
  calc
    ROp (gradient g x) + TauCeti.hessianOperator g_c (PiOp x) (x_c - PiOp x) +
        (gradient g_c x_c - gradient g_c (PiOp x) -
          TauCeti.hessianOperator g_c (PiOp x) (x_c - PiOp x)) =
      gradient g_c x_c - gradient g_c (PiOp x) + ROp (gradient g x) := by abel
    _ = 0 := h

end CoarseFASCalculus

/-! ### 3. Post-Correction First-Order Optimality, Projection, and Smoothing -/

section FASTheoremAndProjection

variable {E E_c : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E_c] [InnerProductSpace ℝ E_c]

/-- Linearized expansion of the restricted post-update fine gradient
$R \nabla g(x + P(x_c - \Pi x))$ around $x$. -/
theorem restricted_gradient_fasUpdate_expansion [CompleteSpace E]
    (PiOp ROp : E →L[ℝ] E_c) (POp : E_c →L[ℝ] E)
    (g : E → ℝ) (x : E) (x_c : E_c) :
    ROp (gradient g (fasUpdate PiOp POp x x_c)) =
      ROp (gradient g x) + ROp (TauCeti.hessianOperator g x (POp (x_c - PiOp x))) +
        ROp (gradLinearRemainder g x (fasUpdate PiOp POp x x_c)) := by
  have hexp := gradient_eq_add_hessianOperator_add_remainder g x (fasUpdate PiOp POp x x_c)
  have hdiff : fasUpdate PiOp POp x x_c - x = POp (x_c - PiOp x) := by
    rw [fasUpdate_apply, add_sub_cancel_left]
  rw [hdiff] at hexp
  rw [hexp, map_add, map_add]

/-- Every `Optimization.quadraticEnergy A c` functional is smooth ($C^n$ for any $n$). -/
theorem contDiff_quadraticEnergy (A : E →L[ℝ] E) (c : E) {n : WithTop ℕ∞} :
    ContDiff ℝ n (Optimization.quadraticEnergy A c) := by
  have h1 : ContDiff ℝ n fun x : E ↦ ⟪x, A x⟫_ℝ :=
    (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).contDiff.comp (contDiff_id.prodMk A.contDiff)
  have h2 : ContDiff ℝ n fun x : E ↦ ⟪x, c⟫_ℝ :=
    (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).contDiff.comp
      (contDiff_id.prodMk contDiff_const)
  rw [funext (Optimization.quadraticEnergy_def A c)]
  exact (contDiff_const.mul h1).sub h2

/-- Gradient of `Optimization.quadraticEnergy A c` for a self-adjoint operator `A`. -/
theorem gradient_quadraticEnergy [CompleteSpace E] {A : E →L[ℝ] E} (hA : IsSelfAdjoint A)
    (c x : E) :
    gradient (Optimization.quadraticEnergy A c) x = A x - c :=
  (Optimization.hasGradientAt_quadraticEnergy hA c x).gradient

/-- The Hessian operator of `Optimization.quadraticEnergy A c` is identically `A` everywhere for
any self-adjoint operator `A`. -/
theorem hessianOperator_quadraticEnergy [CompleteSpace E] {A : E →L[ℝ] E} (hA : IsSelfAdjoint A)
    (c x : E) :
    TauCeti.hessianOperator (Optimization.quadraticEnergy A c) x = A := by
  rw [← TauCeti.fderiv_gradient]
  have hgrad : gradient (Optimization.quadraticEnergy A c) = fun y ↦ A y - c := by
    ext y
    exact gradient_quadraticEnergy hA c y
  rw [hgrad]
  exact (A.hasFDerivAt.sub_const c).fderiv

/-- The gradient linearization remainder of `Optimization.quadraticEnergy A c` vanishes
identically for any self-adjoint operator `A`. -/
theorem gradLinearRemainder_quadraticEnergy [CompleteSpace E] {A : E →L[ℝ] E}
    (hA : IsSelfAdjoint A) (c y z : E) :
    gradLinearRemainder (Optimization.quadraticEnergy A c) y z = 0 := by
  rw [gradLinearRemainder_apply, gradient_quadraticEnergy hA, gradient_quadraticEnergy hA,
    hessianOperator_quadraticEnergy hA, map_sub]
  abel

/-- Exact first-order cancellation after FAS coarse-to-fine update: when `x_c` is stationary for
`coarseFASObj` and the restricted Hessian condition $R H_g(x) P = H_{g_c}(\Pi x)$ holds, all
zeroth- and first-order terms cancel identically, leaving only the difference of higher-order
gradient remainders. -/
theorem fas_theorem_first_order [CompleteSpace E] [CompleteSpace E_c]
    {PiOp ROp : E →L[ℝ] E_c} {POp : E_c →L[ℝ] E}
    {g : E → ℝ} {g_c : E_c → ℝ} {x : E} {x_c : E_c}
    (hg_c : DifferentiableAt ℝ g_c x_c)
    (hstat : gradient (coarseFASObj PiOp ROp g g_c x) x_c = 0)
    (hH : ROp.comp ((TauCeti.hessianOperator g x).comp POp) =
      TauCeti.hessianOperator g_c (PiOp x)) :
    ROp (gradient g (fasUpdate PiOp POp x x_c)) =
      ROp (gradLinearRemainder g x (fasUpdate PiOp POp x x_c)) -
        gradLinearRemainder g_c (PiOp x) x_c := by
  rw [restricted_gradient_fasUpdate_expansion]
  have hH_apply : ROp (TauCeti.hessianOperator g x (POp (x_c - PiOp x))) =
      TauCeti.hessianOperator g_c (PiOp x) (x_c - PiOp x) := by
    change (ROp.comp ((TauCeti.hessianOperator g x).comp POp)) (x_c - PiOp x) = _
    rw [hH]
  have hcorr := fas_correction_property hg_c hstat
  rw [hH_apply]
  calc
    ROp (gradient g x) + TauCeti.hessianOperator g_c (PiOp x) (x_c - PiOp x) +
        ROp (gradLinearRemainder g x (fasUpdate PiOp POp x x_c)) =
      (ROp (gradient g x) + TauCeti.hessianOperator g_c (PiOp x) (x_c - PiOp x) +
        gradLinearRemainder g_c (PiOp x) x_c) +
        (ROp (gradLinearRemainder g x (fasUpdate PiOp POp x x_c)) -
          gradLinearRemainder g_c (PiOp x) x_c) := by abel
    _ = 0 + (ROp (gradLinearRemainder g x (fasUpdate PiOp POp x x_c)) -
          gradLinearRemainder g_c (PiOp x) x_c) := by rw [hcorr]
    _ = ROp (gradLinearRemainder g x (fasUpdate PiOp POp x x_c)) -
          gradLinearRemainder g_c (PiOp x) x_c := zero_add _

/-- Exact FAS optimality on self-adjoint quadratic objectives: if
$R H_g(x) P = H_{g_c}(\Pi x)$ and `x_c` is stationary for `coarseFASObj`, then the updated
fine iterate $x_{\mathrm{new}} = x + P(x_c - \Pi x)$ satisfies $R \nabla g(x_{\mathrm{new}}) = 0$
with zero remainder. -/
theorem fas_theorem_quadratic [CompleteSpace E] [CompleteSpace E_c]
    {PiOp ROp : E →L[ℝ] E_c} {POp : E_c →L[ℝ] E}
    {A : E →L[ℝ] E} {A_c : E_c →L[ℝ] E_c} (hA : IsSelfAdjoint A) (hA_c : IsSelfAdjoint A_c)
    {c : E} {c_c : E_c} {x : E} {x_c : E_c}
    (hstat : gradient (coarseFASObj PiOp ROp (Optimization.quadraticEnergy A c)
      (Optimization.quadraticEnergy A_c c_c) x) x_c = 0)
    (hH : ROp.comp ((TauCeti.hessianOperator (Optimization.quadraticEnergy A c) x).comp POp) =
      TauCeti.hessianOperator (Optimization.quadraticEnergy A_c c_c) (PiOp x)) :
    ROp (gradient (Optimization.quadraticEnergy A c) (fasUpdate PiOp POp x x_c)) = 0 := by
  have hg_c : DifferentiableAt ℝ (Optimization.quadraticEnergy A_c c_c) x_c :=
    (Optimization.hasGradientAt_quadraticEnergy hA_c c_c x_c).differentiableAt
  rw [fas_theorem_first_order hg_c hstat hH, gradLinearRemainder_quadraticEnergy hA,
    gradLinearRemainder_quadraticEnergy hA_c, map_zero, sub_self]

/-- For $C^2$ objectives $g$ and $g_c$, the higher-order remainder
$R r_g(x, x + P(x_c - \Pi x)) - r_{g_c}(\Pi x, x_c)$ is $o(\|x_c - \Pi x\|)$ as
$x_c \to \Pi x$. -/
theorem fas_remainder_isLittleO [CompleteSpace E] [CompleteSpace E_c]
    (PiOp ROp : E →L[ℝ] E_c) (POp : E_c →L[ℝ] E)
    {g : E → ℝ} {g_c : E_c → ℝ} {x : E}
    (hg : ContDiffAt ℝ 2 g x) (hg_c : ContDiffAt ℝ 2 g_c (PiOp x)) :
    (fun x_c ↦ ROp (gradLinearRemainder g x (fasUpdate PiOp POp x x_c)) -
      gradLinearRemainder g_c (PiOp x) x_c) =o[𝓝 (PiOp x)] (· - PiOp x) := by
  have hcont : Continuous (fasUpdate PiOp POp x) := by
    rw [fasUpdate_def]
    exact continuous_const.add (POp.continuous.comp (continuous_id.sub continuous_const))
  have htend : Tendsto (fasUpdate PiOp POp x) (𝓝 (PiOp x)) (𝓝 x) := by
    have hval : fasUpdate PiOp POp x (PiOp x) = x := by
      rw [fasUpdate_apply, sub_self, map_zero, add_zero]
    simpa [hval] using (hcont.continuousAt (x := PiOp x)).tendsto
  have hrem_g : (fun x_c ↦ gradLinearRemainder g x (fasUpdate PiOp POp x x_c)) =o[𝓝 (PiOp x)]
      (fun x_c ↦ POp (x_c - PiOp x)) := by
    have hcomp := (gradLinearRemainder_isLittleO hg).comp_tendsto htend
    have hsub : ((· - x) ∘ fasUpdate PiOp POp x) = fun x_c ↦ POp (x_c - PiOp x) := by
      ext x_c
      simp [fasUpdate_apply]
    rwa [hsub] at hcomp
  have hPOp : (fun x_c ↦ POp (x_c - PiOp x)) =O[𝓝 (PiOp x)] (· - PiOp x) :=
    POp.isBigO_comp (· - PiOp x) (𝓝 (PiOp x))
  have hROp : (fun x_c ↦ ROp (gradLinearRemainder g x (fasUpdate PiOp POp x x_c))) =O[𝓝 (PiOp x)]
      (fun x_c ↦ gradLinearRemainder g x (fasUpdate PiOp POp x x_c)) :=
    ROp.isBigO_comp _ (𝓝 (PiOp x))
  exact ((hROp.trans_isLittleO hrem_g).trans_isBigO hPOp).sub (gradLinearRemainder_isLittleO hg_c)

/-- Asymptotic $C^2$ first-order optimality after FAS update: under $R H_g(x) P = H_{g_c}(\Pi x)$,
the discrepancy between the restricted post-update gradient $R \nabla g(x_{\mathrm{new}})$ and the
coarse FAS gradient $\nabla \widehat{g}_c(x_c)$ is $o(\|x_c - \Pi x\|)$ as $x_c \to \Pi x$, and
$R \nabla g(x_{\mathrm{new}}) = o(\|x_c - \Pi x\|)$ along stationary points of `coarseFASObj`. -/
theorem fas_theorem_isLittleO [CompleteSpace E] [CompleteSpace E_c]
    {PiOp ROp : E →L[ℝ] E_c} {POp : E_c →L[ℝ] E}
    {g : E → ℝ} {g_c : E_c → ℝ} {x : E}
    (hg : ContDiffAt ℝ 2 g x) (hg_c : ContDiffAt ℝ 2 g_c (PiOp x))
    (hH : ROp.comp ((TauCeti.hessianOperator g x).comp POp) =
      TauCeti.hessianOperator g_c (PiOp x)) :
    ((fun x_c ↦ ROp (gradient g (fasUpdate PiOp POp x x_c)) -
        gradient (coarseFASObj PiOp ROp g g_c x) x_c) =o[𝓝 (PiOp x)] (· - PiOp x)) ∧
      ((fun x_c ↦ ROp (gradient g (fasUpdate PiOp POp x x_c))) =o[𝓝 (PiOp x) ⊓
        𝓟 {x_c | gradient (coarseFASObj PiOp ROp g g_c x) x_c = 0}] (· - PiOp x)) := by
  have hdiff_ev : ∀ᶠ x_c in 𝓝 (PiOp x), DifferentiableAt ℝ g_c x_c :=
    hg_c.eventually_differentiableAt (by norm_num)
  have heq : (fun x_c ↦ ROp (gradient g (fasUpdate PiOp POp x x_c)) -
        gradient (coarseFASObj PiOp ROp g g_c x) x_c) =ᶠ[𝓝 (PiOp x)]
      (fun x_c ↦ ROp (gradLinearRemainder g x (fasUpdate PiOp POp x x_c)) -
        gradLinearRemainder g_c (PiOp x) x_c) := by
    filter_upwards [hdiff_ev] with x_c hxc
    rw [restricted_gradient_fasUpdate_expansion, gradient_coarseFASObj PiOp ROp g x hxc,
      gradLinearRemainder_apply g_c]
    have hH_apply : ROp (TauCeti.hessianOperator g x (POp (x_c - PiOp x))) =
        TauCeti.hessianOperator g_c (PiOp x) (x_c - PiOp x) := by
      change (ROp.comp ((TauCeti.hessianOperator g x).comp POp)) (x_c - PiOp x) = _
      rw [hH]
    rw [hH_apply]
    abel
  have hmain := (fas_remainder_isLittleO PiOp ROp POp hg hg_c).congr' heq.symm EventuallyEq.rfl
  refine ⟨hmain, ?_⟩
  have hmono := hmain.mono (inf_le_left :
    𝓝 (PiOp x) ⊓ 𝓟 {x_c | gradient (coarseFASObj PiOp ROp g g_c x) x_c = 0} ≤ 𝓝 (PiOp x))
  have hstat_eq : (fun x_c ↦ ROp (gradient g (fasUpdate PiOp POp x x_c)) -
        gradient (coarseFASObj PiOp ROp g g_c x) x_c) =ᶠ[𝓝 (PiOp x) ⊓
          𝓟 {x_c | gradient (coarseFASObj PiOp ROp g g_c x) x_c = 0}]
      (fun x_c ↦ ROp (gradient g (fasUpdate PiOp POp x x_c))) := by
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with x_c hxc
    have hxc' : gradient (coarseFASObj PiOp ROp g g_c x) x_c = 0 := hxc
    rw [hxc', sub_zero]
  exact hmono.congr' hstat_eq EventuallyEq.rfl

/-- Concrete smooth ($C^\infty$) non-quadratic counterexample on `EuclideanSpace ℝ (Fin 1)`
showing that when $g$ has nonzero third-order terms, the restricted post-update gradient
$R \nabla g(x_{\mathrm{new}})$ need not vanish identically even when $R = P^*$, $\Pi P = I$,
$R H_g(x) P = H_{g_c}(\Pi x)$ holds exactly, and $x_c$ is the unique global minimizer (and
stationary point) of `coarseFASObj`. -/
theorem exists_nonquadratic_fas_theorem_nonzero :
    ∃ (PiOp ROp : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (POp : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (g g_c : EuclideanSpace ℝ (Fin 1) → ℝ)
      (x x_c : EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ (⊤ : ℕ∞) g ∧ ContDiff ℝ (⊤ : ℕ∞) g_c ∧
      ROp = POp.adjoint ∧ PiOp.comp POp = ContinuousLinearMap.id ℝ _ ∧
      IsMinOn (coarseFASObj PiOp ROp g g_c x) Set.univ x_c ∧
      gradient (coarseFASObj PiOp ROp g g_c x) x_c = 0 ∧
      ROp.comp ((TauCeti.hessianOperator g x).comp POp) =
        TauCeti.hessianOperator g_c (PiOp x) ∧
      ROp (gradient g (fasUpdate PiOp POp x x_c)) ≠ 0 := by
  let idOp := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  let coord : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e1d : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  let g : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun y ↦ (1 / 3 : ℝ) * (coord y) ^ 3 + (1 / 2 : ℝ) * (coord y) ^ 2 - coord y
  let g_c : EuclideanSpace ℝ (Fin 1) → ℝ := Optimization.quadraticEnergy idOp 0
  let x : EuclideanSpace ℝ (Fin 1) := 0
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := by
    change ContDiff ℝ (⊤ : ℕ∞)
      (fun y ↦ (1 / 3 : ℝ) * (coord y) ^ 3 + (1 / 2 : ℝ) * (coord y) ^ 2 - coord y)
    fun_prop
  have hgc_smooth : ContDiff ℝ (⊤ : ℕ∞) g_c := contDiff_quadraticEnergy idOp 0
  have hgrad_g : ∀ y : EuclideanSpace ℝ (Fin 1),
      HasGradientAt g (((coord y) ^ 2 + coord y - 1) • e1d) y := by
    intro y
    rw [hasGradientAt_iff_hasFDerivAt]
    have hpoly : HasDerivAt (fun t : ℝ ↦ (1 / 3 : ℝ) * t ^ 3 + (1 / 2 : ℝ) * t ^ 2 - t)
        ((coord y) ^ 2 + coord y - 1) (coord y) := by
      have hp := (((hasDerivAt_pow 3 (coord y)).const_mul (1 / 3 : ℝ)).add
        ((hasDerivAt_pow 2 (coord y)).const_mul (1 / 2 : ℝ))).sub (hasDerivAt_id (coord y))
      have hd : (1 / 3 : ℝ) * (((3 : ℕ) : ℝ) * (coord y) ^ (3 - 1)) +
          (1 / 2 : ℝ) * (((2 : ℕ) : ℝ) * (coord y) ^ (2 - 1)) - 1 =
          (coord y) ^ 2 + coord y - 1 := by
        simp only [Nat.cast_ofNat]
        ring
      rwa [hd] at hp
    have hfderiv : HasFDerivAt g (((coord y) ^ 2 + coord y - 1) • coord) y :=
      hpoly.comp_hasFDerivAt y coord.hasFDerivAt
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)))
          (((coord y) ^ 2 + coord y - 1) • e1d) =
        ((coord y) ^ 2 + coord y - 1) • coord := by
      ext v
      simp [e1d, coord, PiLp.inner_apply, mul_comm]
    rwa [hdual]
  have hgrad_g_eq : gradient g = fun y ↦ ((coord y) ^ 2 + coord y - 1) • e1d :=
    funext fun y ↦ (hgrad_g y).gradient
  have hhess_g_zero : TauCeti.hessianOperator g x = idOp := by
    rw [← TauCeti.fderiv_gradient, hgrad_g_eq]
    have hpoly' : HasDerivAt (fun t : ℝ ↦ t ^ 2 + t - 1) 1 (coord x) := by
      have hx0 : coord x = 0 := rfl
      rw [hx0]
      have hp := ((hasDerivAt_pow 2 (0 : ℝ)).add (hasDerivAt_id (0 : ℝ))).sub
        (hasDerivAt_const (0 : ℝ) (1 : ℝ))
      have hd : ((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) + 1 - 0 = 1 := by norm_num
      rwa [hd] at hp
    have hsc : HasFDerivAt (fun y ↦ (coord y) ^ 2 + coord y - 1) ((1 : ℝ) • coord) x :=
      hpoly'.comp_hasFDerivAt x coord.hasFDerivAt
    rw [(hsc.smul_const e1d).fderiv]
    ext v i
    fin_cases i
    simp [idOp, coord, e1d]
  have hid_sa : IsSelfAdjoint idOp := Optimization.isSPD_id.isSelfAdjoint
  have hmin : IsMinOn (coarseFASObj idOp idOp g g_c x) Set.univ e1d := by
    intro z _
    change coarseFASObj idOp idOp g g_c x e1d ≤ coarseFASObj idOp idOp g g_c x z
    have hgc_0 : gradient g_c (idOp x) = 0 := by
      rw [gradient_quadraticEnergy hid_sa]
      simp [idOp, x]
    have hgx : gradient g x = (-1 : ℝ) • e1d := by
      rw [hgrad_g_eq]
      have hx0 : coord x = 0 := rfl
      dsimp only
      rw [hx0]
      norm_num
    rw [coarseFASObj_apply, coarseFASObj_apply, hgc_0, hgx]
    simp only [g_c, idOp, Optimization.quadraticEnergy_def, ContinuousLinearMap.id_apply,
      inner_zero_right, sub_zero, zero_sub, map_smul, inner_neg_right, inner_smul_right,
      sub_neg_eq_add, PiLp.inner_apply, Fin.sum_univ_one, real_inner_self_eq_norm_mul_norm]
    simp [e1d] at *
    linarith [sq_nonneg (z.ofLp 0 - 1)]
  have hstat : gradient (coarseFASObj idOp idOp g g_c x) e1d = 0 :=
    TauCeti.gradient_eq_zero_iff.mpr (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero
  refine ⟨idOp, idOp, idOp, g, g_c, x, e1d, hg_smooth, hgc_smooth,
    ContinuousLinearMap.adjoint_id.symm, ContinuousLinearMap.id_comp _, hmin, hstat, ?_, ?_⟩
  · rw [hhess_g_zero, hessianOperator_quadraticEnergy hid_sa]
    rfl
  · have hupd : fasUpdate idOp idOp x e1d = e1d := by
      simp [fasUpdate_apply, idOp, x]
    rw [ContinuousLinearMap.id_apply, hupd, hgrad_g_eq]
    intro h0
    have hval := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) h0
    change ((1 : ℝ) ^ 2 + 1 - 1) * 1 = 0 at hval
    norm_num at hval

/-- When $R = P^*$ and $g$ is $C^2$ at $x$, the restricted Hessian operator
$R H_g(x) P$ is self-adjoint, matching the symmetry of any $C^2$ coarse Hessian $H_{g_c}(\Pi x)$. -/
theorem isSelfAdjoint_comp_hessianOperator_comp [CompleteSpace E] [CompleteSpace E_c]
    {ROp : E →L[ℝ] E_c} {POp : E_c →L[ℝ] E} {g : E → ℝ} {x : E}
    (hg : ContDiffAt ℝ 2 g x) (hR : ROp = POp.adjoint) :
    IsSelfAdjoint (ROp.comp ((TauCeti.hessianOperator g x).comp POp)) := by
  rw [hR, ← Optimization.reducedOp_def]
  exact Optimization.isSelfAdjoint_reducedOp hg.isSelfAdjoint_hessianOperator POp

/-- Concrete 2D witness demonstrating necessity of $R = P^*$: when $R \ne P^*$, even for the
smooth SPD quadratic $g(x) = \frac{1}{2}\|x\|^2$, $R H_g(x) P$ can fail to be self-adjoint and
therefore cannot equal $H_{g_c}(\Pi x)$ for any $C^2$ coarse functional $g_c$. -/
theorem exists_nonsymmetric_restricted_hessian_of_ne_adjoint :
    ∃ (ROp : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (POp : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ (⊤ : ℕ∞) g ∧ ROp ≠ POp.adjoint ∧
      ¬ IsSelfAdjoint (ROp.comp ((TauCeti.hessianOperator g x).comp POp)) ∧
      ∀ (PiOp : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
        (g_c : EuclideanSpace ℝ (Fin 2) → ℝ),
        ContDiffAt ℝ 2 g_c (PiOp x) →
        ROp.comp ((TauCeti.hessianOperator g x).comp POp) ≠
          TauCeti.hessianOperator g_c (PiOp x) := by
  let Rmat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let ROp := Rmat.toEuclideanLin.toContinuousLinearMap
  let POp := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let g := Optimization.quadraticEnergy POp 0
  let x : EuclideanSpace ℝ (Fin 2) := 0
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_quadraticEnergy POp 0
  have hhess : TauCeti.hessianOperator g x = POp :=
    hessianOperator_quadraticEnergy Optimization.isSPD_id.isSelfAdjoint 0 x
  have hcomp : ROp.comp ((TauCeti.hessianOperator g x).comp POp) = ROp := by
    rw [hhess]
    ext v i
    simp [POp]
  have hnot_sa : ¬ IsSelfAdjoint ROp := by
    intro hsa
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 1 else 0
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 1 then 1 else 0
    have hsymm : ⟪ROp e1, e0⟫_ℝ = ⟪e1, ROp e0⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hsa.adjoint_eq]
    have hlhs : ⟪ROp e1, e0⟫_ℝ = 1 := by
      simp [ROp, Rmat, e0, e1, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct]
    have hrhs : ⟪e1, ROp e0⟫_ℝ = 0 := by
      simp [ROp, Rmat, e0, e1, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct]
    linarith
  have hne_adj : ROp ≠ POp.adjoint := by
    intro heq
    apply hnot_sa
    rw [heq, ContinuousLinearMap.adjoint_id]
    exact Optimization.isSPD_id.isSelfAdjoint
  refine ⟨ROp, POp, g, x, hg_smooth, hne_adj, ?_, ?_⟩
  · rwa [hcomp]
  · intro PiOp g_c hg_c heq
    apply hnot_sa
    rw [← hcomp, heq]
    exact hg_c.isSelfAdjoint_hessianOperator

end FASTheoremAndProjection

section ProjectionAndSmoothing

variable {E E_c : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E_c] [InnerProductSpace ℝ E_c]

/-- Under the coarse-level projection identity $\Pi P = I$, the coarse-space operator $Q = P \Pi$
satisfies $Q \circ Q = Q$. -/
theorem coarseProjector_comp_self {PiOp : E →L[ℝ] E_c} {POp : E_c →L[ℝ] E}
    (hproj : PiOp.comp POp = ContinuousLinearMap.id ℝ E_c) :
    (coarseProjector PiOp POp).comp (coarseProjector PiOp POp) = coarseProjector PiOp POp := by
  rw [coarseProjector_def]
  calc
    (POp.comp PiOp).comp (POp.comp PiOp) = POp.comp ((PiOp.comp POp).comp PiOp) := rfl
    _ = POp.comp ((ContinuousLinearMap.id ℝ E_c).comp PiOp) := by rw [hproj]
    _ = POp.comp PiOp := by rw [ContinuousLinearMap.id_comp]

/-- Under $\Pi P = I$, `coarseProjector PiOp POp` is an idempotent continuous linear operator. -/
theorem isIdempotentElem_coarseProjector {PiOp : E →L[ℝ] E_c} {POp : E_c →L[ℝ] E}
    (hproj : PiOp.comp POp = ContinuousLinearMap.id ℝ E_c) :
    IsIdempotentElem (coarseProjector PiOp POp) :=
  coarseProjector_comp_self hproj

/-- Under $\Pi P = I$, restricting the FAS-updated fine parameter vector recovers $x_c$
identically: $\Pi(x + P(x_c - \Pi x)) = x_c$. -/
theorem pi_fasUpdate {PiOp : E →L[ℝ] E_c} {POp : E_c →L[ℝ] E}
    (hproj : PiOp.comp POp = ContinuousLinearMap.id ℝ E_c) (x : E) (x_c : E_c) :
    PiOp (fasUpdate PiOp POp x x_c) = x_c := by
  rw [fasUpdate_apply, map_add]
  have h1 : PiOp (POp (x_c - PiOp x)) = x_c - PiOp x := by
    change (PiOp.comp POp) (x_c - PiOp x) = _
    rw [hproj, ContinuousLinearMap.id_apply]
  rw [h1, add_sub_cancel]

/-- Updating $x$ from its own coarse restriction $x_c = \Pi x$ leaves $x$ unchanged. -/
theorem fasUpdate_pi_self (PiOp : E →L[ℝ] E_c) (POp : E_c →L[ℝ] E) (x : E) :
    fasUpdate PiOp POp x (PiOp x) = x := by
  rw [fasUpdate_apply, sub_self, map_zero, add_zero]

/-- When $R = P^*$, a fine vector $v$ has zero restriction $R v = 0$ if and only if $v$ is
orthogonal to $P u_c$ for every coarse vector $u_c \in E_c$. -/
theorem adjoint_eq_zero_iff_forall_inner_eq_zero [CompleteSpace E] [CompleteSpace E_c]
    {ROp : E →L[ℝ] E_c} {POp : E_c →L[ℝ] E} (hR : ROp = POp.adjoint) (v : E) :
    ROp v = 0 ↔ ∀ u_c : E_c, ⟪v, POp u_c⟫_ℝ = 0 := by
  rw [hR]
  constructor
  · intro hv u_c
    rw [← ContinuousLinearMap.adjoint_inner_left, hv, inner_zero_left]
  · intro hv
    have hself : ⟪POp.adjoint v, POp.adjoint v⟫_ℝ = 0 := by
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact hv (POp.adjoint v)
    exact inner_self_eq_zero.mp hself

/-- When $R = P^*$, $R v = 0$ holds if and only if $v$ belongs to the orthogonal complement
$(\mathrm{Range}(P))^\perp$. -/
theorem adjoint_eq_zero_iff_mem_range_orthogonal [CompleteSpace E] [CompleteSpace E_c]
    {ROp : E →L[ℝ] E_c} {POp : E_c →L[ℝ] E} (hR : ROp = POp.adjoint) (v : E) :
    ROp v = 0 ↔ v ∈ (LinearMap.range POp.toLinearMap)ᗮ := by
  rw [adjoint_eq_zero_iff_forall_inner_eq_zero hR, Submodule.mem_orthogonal']
  constructor
  · rintro hv w ⟨u_c, rfl⟩
    exact hv u_c
  · intro hv u_c
    exact hv (POp u_c) ⟨u_c, rfl⟩

/-- Post-update gradient orthogonality and complementary smoothing characterization on quadratic
objectives: when $R = P^*$ and $R \nabla g(x_{\mathrm{new}}) = 0$, the post-update gradient lies
in $(\mathrm{Range}(P))^\perp$, and a fine correction $x^\perp$ achieves full fine optimality
$\nabla g(x_{\mathrm{new}} + x^\perp) = 0$ only if $A x^\perp \in (\mathrm{Range}(P))^\perp$. -/
theorem quadratic_complementary_smoothing_orthogonal [CompleteSpace E] [CompleteSpace E_c]
    {PiOp ROp : E →L[ℝ] E_c} {POp : E_c →L[ℝ] E} {A : E →L[ℝ] E} (hA : IsSelfAdjoint A)
    (hR : ROp = POp.adjoint) {c x x_perp : E} {x_c : E_c}
    (hopt : ROp (gradient (Optimization.quadraticEnergy A c) (fasUpdate PiOp POp x x_c)) = 0) :
    gradient (Optimization.quadraticEnergy A c) (fasUpdate PiOp POp x x_c) ∈
        (LinearMap.range POp.toLinearMap)ᗮ ∧
      (gradient (Optimization.quadraticEnergy A c) (fasUpdate PiOp POp x x_c + x_perp) = 0 →
        A x_perp ∈ (LinearMap.range POp.toLinearMap)ᗮ) := by
  refine ⟨(adjoint_eq_zero_iff_mem_range_orthogonal hR _).mp hopt, fun hfull ↦ ?_⟩
  rw [← adjoint_eq_zero_iff_mem_range_orthogonal hR]
  have hsum : gradient (Optimization.quadraticEnergy A c) (fasUpdate PiOp POp x x_c + x_perp) =
      gradient (Optimization.quadraticEnergy A c) (fasUpdate PiOp POp x x_c) + A x_perp := by
    rw [gradient_quadraticEnergy hA, gradient_quadraticEnergy hA, map_add]
    abel
  have hRsum : ROp (gradient (Optimization.quadraticEnergy A c)
      (fasUpdate PiOp POp x x_c + x_perp)) = 0 := by
    rw [hfull, map_zero]
  rw [hsum, map_add, hopt, zero_add] at hRsum
  exact hRsum

end ProjectionAndSmoothing

/-! ### 4. Chain Rule and Hessian Guidelines for the Galerkin Coarse Functional -/

section GalerkinCoarseGuidelines

variable {E E_c : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E_c] [InnerProductSpace ℝ E_c] [CompleteSpace E_c]

/-- Chain rule for `HasGradientAt` of the Galerkin coarse objective $g_c(x_c) = g(P x_c)$. -/
theorem hasGradientAt_galerkinCoarseObj (POp : E_c →L[ℝ] E) {g : E → ℝ} {v : E} {x_c : E_c}
    (hg : HasGradientAt g v (POp x_c)) :
    HasGradientAt (galerkinCoarseObj POp g) (POp.adjoint v) x_c := by
  rw [galerkinCoarseObj_def, hasGradientAt_iff_hasFDerivAt]
  have hcomp := (hasGradientAt_iff_hasFDerivAt.mp hg).comp x_c POp.hasFDerivAt
  have hdual : (InnerProductSpace.toDual ℝ E_c) (POp.adjoint v) =
      ((InnerProductSpace.toDual ℝ E) v).comp POp := by
    ext u_c
    exact ContinuousLinearMap.adjoint_inner_left POp u_c v
  rwa [hdual]

/-- Gradient chain rule $\nabla g_c(x_c) = P^* \nabla g(P x_c)$ for $g_c(x_c) = g(P x_c)$. -/
theorem gradient_galerkinCoarseObj (POp : E_c →L[ℝ] E) {g : E → ℝ} {x_c : E_c}
    (hg : DifferentiableAt ℝ g (POp x_c)) :
    gradient (galerkinCoarseObj POp g) x_c = POp.adjoint (gradient g (POp x_c)) :=
  (hasGradientAt_galerkinCoarseObj POp hg.hasGradientAt).gradient

/-- Hessian chain rule $H_{g_c}(x_c) = P^* H_g(P x_c) P$ for the Galerkin coarse objective
$g_c(x_c) = g(P x_c)$ when $g$ is $C^2$ at $P x_c$. -/
theorem hessianOperator_galerkinCoarseObj (POp : E_c →L[ℝ] E) {g : E → ℝ} {x_c : E_c}
    (hg : ContDiffAt ℝ 2 g (POp x_c)) :
    TauCeti.hessianOperator (galerkinCoarseObj POp g) x_c =
      POp.adjoint.comp ((TauCeti.hessianOperator g (POp x_c)).comp POp) := by
  rw [← TauCeti.fderiv_gradient]
  have hdiff_ev : ∀ᶠ y_c in 𝓝 x_c, DifferentiableAt ℝ g (POp y_c) :=
    POp.continuous.continuousAt.eventually (hg.eventually_differentiableAt (by norm_num))
  have hgrad_ev : gradient (galerkinCoarseObj POp g) =ᶠ[𝓝 x_c]
      fun y_c ↦ POp.adjoint (gradient g (POp y_c)) :=
    hdiff_ev.mono fun y_c hy_c ↦ gradient_galerkinCoarseObj POp hy_c
  have hfderiv : HasFDerivAt (fun y_c ↦ POp.adjoint (gradient g (POp y_c)))
      (POp.adjoint.comp ((TauCeti.hessianOperator g (POp x_c)).comp POp)) x_c :=
    POp.adjoint.hasFDerivAt.comp x_c (hg.hasFDerivAt_gradient.comp x_c POp.hasFDerivAt)
  exact (hfderiv.congr_of_eventuallyEq hgrad_ev).fderiv

/-- Exact decomposition of $H_{g_c}(\Pi x)$ for $g_c(x_c) = g(P x_c)$ into the target restricted
Hessian $P^* H_g(x) P$ plus the projection-approximation defect
$P^*(H_g(P \Pi x) - H_g(x))P$. -/
theorem hessianOperator_galerkinCoarseObj_at_pi (PiOp : E →L[ℝ] E_c) (POp : E_c →L[ℝ] E)
    {g : E → ℝ} (x : E) (hg : ContDiffAt ℝ 2 g (POp (PiOp x))) :
    TauCeti.hessianOperator (galerkinCoarseObj POp g) (PiOp x) =
      POp.adjoint.comp ((TauCeti.hessianOperator g x).comp POp) +
        POp.adjoint.comp
          ((TauCeti.hessianOperator g (POp (PiOp x)) - TauCeti.hessianOperator g x).comp POp) := by
  rw [hessianOperator_galerkinCoarseObj POp hg, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_sub, add_sub_cancel]

/-- Operator-norm bound on the Hessian consistency defect of $g_c(x_c) = g(P x_c)$ at $\Pi x$:
$\|H_{g_c}(\Pi x) - P^* H_g(x) P\| \le \|P\|^2 \|H_g(P \Pi x) - H_g(x)\|$. -/
theorem norm_hessianOperator_galerkinCoarseObj_sub_le (PiOp : E →L[ℝ] E_c) (POp : E_c →L[ℝ] E)
    {g : E → ℝ} (x : E) (hg : ContDiffAt ℝ 2 g (POp (PiOp x))) :
    ‖TauCeti.hessianOperator (galerkinCoarseObj POp g) (PiOp x) -
        POp.adjoint.comp ((TauCeti.hessianOperator g x).comp POp)‖ ≤
      ‖POp‖ ^ 2 * ‖TauCeti.hessianOperator g (POp (PiOp x)) - TauCeti.hessianOperator g x‖ := by
  rw [hessianOperator_galerkinCoarseObj_at_pi PiOp POp x hg, add_sub_cancel_left]
  set ΔH := TauCeti.hessianOperator g (POp (PiOp x)) - TauCeti.hessianOperator g x
  calc
    ‖POp.adjoint.comp (ΔH.comp POp)‖ ≤ ‖POp.adjoint‖ * ‖ΔH.comp POp‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖POp.adjoint‖ * (‖ΔH‖ * ‖POp‖) := by
      gcongr
      exact ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖POp‖ * (‖ΔH‖ * ‖POp‖) := by rw [ContinuousLinearMap.adjoint.norm_map]
    _ = ‖POp‖ ^ 2 * ‖ΔH‖ := by ring

/-- Quantitative Hessian consistency error bound under Lipschitz continuity of $H_g$:
$\|H_{g_c}(\Pi x) - P^* H_g(x) P\| \le L \|P\|^2 \|P \Pi x - x\|$. -/
theorem norm_hessianOperator_galerkinCoarseObj_sub_le_of_lipschitzWith
    (PiOp : E →L[ℝ] E_c) (POp : E_c →L[ℝ] E) {g : E → ℝ} {L : NNReal} (x : E)
    (hg : ContDiffAt ℝ 2 g (POp (PiOp x)))
    (hLip : LipschitzWith L (TauCeti.hessianOperator g)) :
    ‖TauCeti.hessianOperator (galerkinCoarseObj POp g) (PiOp x) -
        POp.adjoint.comp ((TauCeti.hessianOperator g x).comp POp)‖ ≤
      (L : ℝ) * ‖POp‖ ^ 2 * ‖POp (PiOp x) - x‖ := by
  have h1 := norm_hessianOperator_galerkinCoarseObj_sub_le PiOp POp x hg
  have h2 : ‖TauCeti.hessianOperator g (POp (PiOp x)) - TauCeti.hessianOperator g x‖ ≤
      (L : ℝ) * ‖POp (PiOp x) - x‖ := by
    simpa [dist_eq_norm] using hLip.dist_le_mul (POp (PiOp x)) x
  calc
    ‖TauCeti.hessianOperator (galerkinCoarseObj POp g) (PiOp x) -
        POp.adjoint.comp ((TauCeti.hessianOperator g x).comp POp)‖ ≤
      ‖POp‖ ^ 2 * ((L : ℝ) * ‖POp (PiOp x) - x‖) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
    _ = (L : ℝ) * ‖POp‖ ^ 2 * ‖POp (PiOp x) - x‖ := by ring

/-- Continuity formulation of the coarse approximation guideline: when $g$ is globally $C^2$,
small projection error $\|x - P \Pi x\|$ guarantees small Hessian defect
$\|H_{g_c}(\Pi x) - P^* H_g(x) P\|$. -/
theorem exists_delta_hessianOperator_galerkinCoarseObj_sub_le (POp : E_c →L[ℝ] E)
    {g : E → ℝ} (hg : ContDiff ℝ 2 g) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ PiOp : E →L[ℝ] E_c, ‖x - POp (PiOp x)‖ < δ →
      ‖TauCeti.hessianOperator (galerkinCoarseObj POp g) (PiOp x) -
          POp.adjoint.comp ((TauCeti.hessianOperator g x).comp POp)‖ ≤ ‖POp‖ ^ 2 * ε := by
  have hcont : Continuous (TauCeti.hessianOperator g) :=
    contDiff_zero.mp (hg.contDiff_hessianOperator (m := 0) (by norm_num))
  rw [Metric.continuous_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont x ε hε
  refine ⟨δ, hδ, fun PiOp hdist ↦ ?_⟩
  have hdist' : dist (POp (PiOp x)) x < δ := by
    rwa [dist_comm, dist_eq_norm]
  have hH_lt : ‖TauCeti.hessianOperator g (POp (PiOp x)) - TauCeti.hessianOperator g x‖ ≤ ε :=
    le_of_lt (by simpa [dist_eq_norm] using hball (POp (PiOp x)) hdist')
  exact (norm_hessianOperator_galerkinCoarseObj_sub_le PiOp POp x (hg.contDiffAt)).trans
    (mul_le_mul_of_nonneg_left hH_lt (sq_nonneg _))

/-- Non-degenerate 2D-to-1D intended-domain witness on `EuclideanSpace ℝ (Fin 2)` and
`EuclideanSpace ℝ (Fin 1)` simultaneously instantiating coarse projection $\Pi P = I$, the
Galerkin coarse functional $g_c(x_c) = g(P x_c)$, exact Hessian consistency, unique global coarse
minimization, vanishing post-update restricted gradient $R \nabla g(x_{\mathrm{new}}) = 0$, and a
nontrivial orthogonal residual $\nabla g(x_{\mathrm{new}}) \ne 0$ requiring complementary
smoothing. -/
theorem exists_two_to_one_dim_fas_witness :
    ∃ (PiOp ROp : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (POp : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (c x : EuclideanSpace ℝ (Fin 2)) (x_c : EuclideanSpace ℝ (Fin 1)),
      Optimization.IsSPD A ∧ Function.Injective POp ∧
      ROp = POp.adjoint ∧ PiOp.comp POp = ContinuousLinearMap.id ℝ _ ∧
      IsIdempotentElem (coarseProjector PiOp POp) ∧ POp (PiOp x) ≠ x ∧ x_c ≠ PiOp x ∧
      ROp.comp ((TauCeti.hessianOperator (Optimization.quadraticEnergy A c) x).comp POp) =
        TauCeti.hessianOperator (galerkinCoarseObj POp (Optimization.quadraticEnergy A c))
          (PiOp x) ∧
      IsMinOn (coarseFASObj PiOp ROp (Optimization.quadraticEnergy A c)
        (galerkinCoarseObj POp (Optimization.quadraticEnergy A c)) x) Set.univ x_c ∧
      ROp (gradient (Optimization.quadraticEnergy A c) (fasUpdate PiOp POp x x_c)) = 0 ∧
      gradient (Optimization.quadraticEnergy A c) (fasUpdate PiOp POp x x_c) ∈
        (LinearMap.range POp.toLinearMap)ᗮ ∧
      gradient (Optimization.quadraticEnergy A c) (fasUpdate PiOp POp x x_c) ≠ 0 := by
  let Amat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let Pmat : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let A := Amat.toEuclideanLin.toContinuousLinearMap
  let POp := Pmat.toEuclideanLin.toContinuousLinearMap
  let ROp := POp.adjoint
  let PiOp := POp.adjoint
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 2 else 0
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 1 then 1 else 0
  let x_c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  have hA_pos : Amat.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Amat]
    · have hval : star v ⬝ᵥ Amat *ᵥ v = (v 0) ^ 2 + (v 1) ^ 2 + (v 0 + v 1) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Amat,
          Matrix.of_apply]
        norm_num
        ring
      rw [hval]
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hv
        ext i
        fin_cases i
        · exact h.1
        · exact h.2
      rcases hne with h0 | h1
      · have : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero h0
        nlinarith [sq_nonneg (v 1), sq_nonneg (v 0 + v 1)]
      · have : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero h1
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 + v 1)]
  have hA : Optimization.IsSPD A := Optimization.isSPD_toEuclideanCLM_of_posDef hA_pos
  have hP_inj : Function.Injective POp := by
    intro u v huv
    ext i
    fin_cases i
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) huv
    simpa [POp, Pmat, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      using h0
  have hproj : PiOp.comp POp = ContinuousLinearMap.id ℝ _ := by
    ext u i
    fin_cases i
    change ((POp.adjoint) (POp u)).ofLp 0 = u.ofLp 0
    rw [Optimization.adjoint_toEuclideanCLM]
    simp [POp, Pmat, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply]
  have hgal_eq : galerkinCoarseObj POp (Optimization.quadraticEnergy A c) =
      Optimization.quadraticEnergy (Optimization.reducedOp A POp) (POp.adjoint c) := by
    ext u_c
    rw [galerkinCoarseObj_apply, Optimization.quadraticEnergy_def,
      Optimization.quadraticEnergy_def, Optimization.inner_reducedOp_right,
      ContinuousLinearMap.adjoint_inner_right]
  have hAc_sa : IsSelfAdjoint (Optimization.reducedOp A POp) :=
    Optimization.isSelfAdjoint_reducedOp hA.isSelfAdjoint POp
  have hH : ROp.comp ((TauCeti.hessianOperator (Optimization.quadraticEnergy A c) x).comp POp) =
      TauCeti.hessianOperator (galerkinCoarseObj POp (Optimization.quadraticEnergy A c))
        (PiOp x) := by
    rw [hgal_eq, hessianOperator_quadraticEnergy hA.isSelfAdjoint,
      hessianOperator_quadraticEnergy hAc_sa, Optimization.reducedOp_def]
  have hPi_x : PiOp x = 0 := by
    ext i
    fin_cases i
    change (POp.adjoint x).ofLp 0 = 0
    rw [Optimization.adjoint_toEuclideanCLM]
    simp [Pmat, x, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hx_ne : POp (PiOp x) ≠ x := by
    rw [hPi_x, map_zero]
    intro h0
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) h0
    change (0 : ℝ) = 1 at h1
    norm_num at h1
  have hxc_ne : x_c ≠ PiOp x := by
    rw [hPi_x]
    intro h0
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) h0
    change (1 / 2 : ℝ) = 0 at h1
    norm_num at h1
  have hmin : IsMinOn (coarseFASObj PiOp ROp (Optimization.quadraticEnergy A c)
      (galerkinCoarseObj POp (Optimization.quadraticEnergy A c)) x) Set.univ x_c := by
    intro z _
    change coarseFASObj PiOp ROp (Optimization.quadraticEnergy A c)
        (galerkinCoarseObj POp (Optimization.quadraticEnergy A c)) x x_c ≤
      coarseFASObj PiOp ROp (Optimization.quadraticEnergy A c)
        (galerkinCoarseObj POp (Optimization.quadraticEnergy A c)) x z
    rw [coarseFASObj_apply, coarseFASObj_apply, hgal_eq, hPi_x,
      gradient_quadraticEnergy hAc_sa, gradient_quadraticEnergy hA.isSelfAdjoint]
    dsimp only [ROp, POp, A]
    simp only [Optimization.quadraticEnergy_def, Optimization.reducedOp_toEuclideanCLM,
      Optimization.adjoint_toEuclideanCLM, map_zero, zero_sub, map_sub]
    have h_mul : ∀ w : EuclideanSpace ℝ (Fin 1),
        ((Pmatᵀ * Amat * Pmat).toEuclideanLin.toContinuousLinearMap w).ofLp 0 =
          2 * w.ofLp 0 := fun w ↦ by
      simp [Amat, Pmat, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Fin.sum_univ_two]
    have h_c : (Pmatᵀ.toEuclideanLin.toContinuousLinearMap c).ofLp 0 = 2 := by
      simp [Pmat, c, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have h_x : (Pmatᵀ.toEuclideanLin.toContinuousLinearMap
        (Amat.toEuclideanLin.toContinuousLinearMap x)).ofLp 0 = 1 := by
      simp [Amat, Pmat, x, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Fin.sum_univ_two]
    simp only [PiLp.inner_apply, Fin.sum_univ_one, PiLp.sub_apply, PiLp.neg_apply, h_mul, h_c,
      h_x, x_c, RCLike.inner_apply, conj_trivial]
    linarith [sq_nonneg (z.ofLp 0 - 1 / 2)]
  have hstat : gradient (coarseFASObj PiOp ROp (Optimization.quadraticEnergy A c)
      (galerkinCoarseObj POp (Optimization.quadraticEnergy A c)) x) x_c = 0 :=
    TauCeti.gradient_eq_zero_iff.mpr (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero
  have hstat' : gradient (coarseFASObj PiOp ROp (Optimization.quadraticEnergy A c)
      (Optimization.quadraticEnergy (Optimization.reducedOp A POp) (POp.adjoint c)) x) x_c = 0 := by
    rwa [← hgal_eq]
  have hH' : ROp.comp ((TauCeti.hessianOperator (Optimization.quadraticEnergy A c) x).comp POp) =
      TauCeti.hessianOperator
        (Optimization.quadraticEnergy (Optimization.reducedOp A POp) (POp.adjoint c)) (PiOp x) := by
    rwa [← hgal_eq]
  have hR_zero : ROp (gradient (Optimization.quadraticEnergy A c) (fasUpdate PiOp POp x x_c)) = 0 :=
    fas_theorem_quadratic hA.isSelfAdjoint hAc_sa hstat' hH'
  have horth : gradient (Optimization.quadraticEnergy A c) (fasUpdate PiOp POp x x_c) ∈
      (LinearMap.range POp.toLinearMap)ᗮ :=
    (adjoint_eq_zero_iff_mem_range_orthogonal rfl _).mp hR_zero
  have hgrad_ne : gradient (Optimization.quadraticEnergy A c) (fasUpdate PiOp POp x x_c) ≠ 0 := by
    rw [gradient_quadraticEnergy hA.isSelfAdjoint, fasUpdate_apply, hPi_x, sub_zero]
    intro h0
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) h0
    simp [A, Amat, POp, Pmat, c, x, x_c, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    norm_num at h1
  exact ⟨PiOp, ROp, POp, A, c, x, x_c, hA, hP_inj, rfl, hproj,
    isIdempotentElem_coarseProjector hproj, hx_ne, hxc_ne, hH, hmin, hR_zero, horth, hgrad_ne⟩

end GalerkinCoarseGuidelines

end Papers.arxiv_2211_06515
