module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengang Zhong, Ehecatl Antonio del Rio-Chanona, and Panagiotis Petsagkourakis, "Tube-based
Distributionally Robust Model Predictive Control for Nonlinear Process Systems via Linearization",
arXiv:2211.14595 (v1), https://arxiv.org/abs/2211.14595. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Optimization.FeedbackLinearization.NormalForm
public import PaperLib.Optimization.FeedbackLinearization.Stability
public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import PaperLib.Optimization.Control.StateRollout

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Successive Linearization and Feedback Linearization for Nonlinear DRMPC

Formalization of Section 4.1 of Zhengang Zhong, Ehecatl Antonio del Rio-Chanona, and Panagiotis
Petsagkourakis, *"Tube-based Distributionally Robust Model Predictive Control for Nonlinear Process
Systems via Linearization"* (`arXiv:2211.14595v1`, `main.tex`),
covering:

1. **Successive linearization**: Jacobian matrices `succLinStateMatrix`
   ($A_k$) and `succLinInputMatrix` ($B_k$), linearization error `succLinError` ($\delta_k$),
   disturbed affine transition `succLinStep`, value agreement at `(xk, uPrev)`
   (`succLinStep_self`), first-order Jacobian matching (`fderiv_succLinStep_state`,
   `fderiv_succLinStep_input`), and exactness on affine dynamics (`succLin_exact_of_affine`).
2. **MIMO input-output decoupling**: decoupling matrix
   `mimoDecouplingMatrix` ($\Lambda(x)$), drift vector `mimoDriftVector`, static feedback policy
   `mimoDecouplingControl`, algebraic cancellation (`mimo_decoupling_identity`), and closed-loop
   decoupled derivatives (`mimo_hasDerivAt_decoupled`, `mimo_iteratedDeriv_decoupled`).
3. **SISO full relative degree and Brunovsky normal form**:
   normal-form drift `sisoNormalAlpha` ($\alpha(z)$), input gain `sisoNormalBeta` ($\beta(z)$),
   exact linearizing law `sisoFeedbackControl`, equivalence with
   `Dynamics.feedbackLinearizingInput` (`sisoFeedbackControl_eq_feedbackLinearizingInput`), local
   $C^m$ diffeomorphism and bidirectional Brunovsky ODE equivalence
   (`siso_fullRelativeDegree_brunovsky_normalForm`), and nonlinear mass-spring plant verification
   (`massSpringDrift`, `massSpringInput`, `massSpringOutput`,
   `massSpring_feedbackLinearization_witness`).
4. **Discrete-time feedback-linearized rollout and inner polytopic input approximation**:
   disturbed discrete-time trajectory `discreteFeedbackLinearizedRollout`, undisturbed recovery of
   `Matrix.controlTrajectory` (`discreteFeedbackLinearizedRollout_zero_disturbance`), and
   soundness of inner polytopic approximations (`inner_polytopic_input_approx_sound`).

## Main declarations

* `Papers.arxiv_2211_14595.succLinStateMatrix`,
  `Papers.arxiv_2211_14595.succLinStateMatrix_def`,
  `Papers.arxiv_2211_14595.succLinStateMatrix_apply`,
  `Papers.arxiv_2211_14595.succLinInputMatrix`,
  `Papers.arxiv_2211_14595.succLinInputMatrix_def`,
  `Papers.arxiv_2211_14595.succLinInputMatrix_apply`,
  `Papers.arxiv_2211_14595.succLinError`, `Papers.arxiv_2211_14595.succLinError_def`,
  `Papers.arxiv_2211_14595.succLinError_apply`,
  `Papers.arxiv_2211_14595.succLinStep`, `Papers.arxiv_2211_14595.succLinStep_def`,
  `Papers.arxiv_2211_14595.succLinStep_apply`,
  `Papers.arxiv_2211_14595.succLinStep_self`,
  `Papers.arxiv_2211_14595.fderiv_succLinStep_state`,
  `Papers.arxiv_2211_14595.fderiv_succLinStep_input`,
  `Papers.arxiv_2211_14595.succLin_exact_of_affine`.
* `Papers.arxiv_2211_14595.mimoDecouplingMatrix`,
  `Papers.arxiv_2211_14595.mimoDecouplingMatrix_def`,
  `Papers.arxiv_2211_14595.mimoDecouplingMatrix_apply`,
  `Papers.arxiv_2211_14595.mimoDriftVector`,
  `Papers.arxiv_2211_14595.mimoDriftVector_def`,
  `Papers.arxiv_2211_14595.mimoDriftVector_apply`,
  `Papers.arxiv_2211_14595.mimoDecouplingControl`,
  `Papers.arxiv_2211_14595.mimoDecouplingControl_def`,
  `Papers.arxiv_2211_14595.mimoDecouplingControl_apply`,
  `Papers.arxiv_2211_14595.mimo_decoupling_identity`,
  `Papers.arxiv_2211_14595.mimo_hasDerivAt_decoupled`,
  `Papers.arxiv_2211_14595.mimo_iteratedDeriv_decoupled`.
* `Papers.arxiv_2211_14595.sisoNormalAlpha`, `Papers.arxiv_2211_14595.sisoNormalAlpha_def`,
  `Papers.arxiv_2211_14595.sisoNormalAlpha_apply`, `Papers.arxiv_2211_14595.sisoNormalBeta`,
  `Papers.arxiv_2211_14595.sisoNormalBeta_def`, `Papers.arxiv_2211_14595.sisoNormalBeta_apply`,
  `Papers.arxiv_2211_14595.sisoFeedbackControl`,
  `Papers.arxiv_2211_14595.sisoFeedbackControl_def`,
  `Papers.arxiv_2211_14595.sisoFeedbackControl_apply`,
  `Papers.arxiv_2211_14595.sisoFeedbackControl_eq_feedbackLinearizingInput`,
  `Papers.arxiv_2211_14595.siso_fullRelativeDegree_brunovsky_normalForm`.
* `Papers.arxiv_2211_14595.massSpringDrift`, `Papers.arxiv_2211_14595.massSpringDrift_def`,
  `Papers.arxiv_2211_14595.massSpringDrift_apply`, `Papers.arxiv_2211_14595.massSpringInput`,
  `Papers.arxiv_2211_14595.massSpringInput_def`,
  `Papers.arxiv_2211_14595.massSpringInput_apply`,
  `Papers.arxiv_2211_14595.massSpringOutput`, `Papers.arxiv_2211_14595.massSpringOutput_def`,
  `Papers.arxiv_2211_14595.massSpringOutput_apply`,
  `Papers.arxiv_2211_14595.massSpring_relDegTwo`,
  `Papers.arxiv_2211_14595.massSpring_feedbackLinearization_witness`.
* `Papers.arxiv_2211_14595.discreteFeedbackLinearizedRollout`,
  `Papers.arxiv_2211_14595.discreteFeedbackLinearizedRollout_def`,
  `Papers.arxiv_2211_14595.discreteFeedbackLinearizedRollout_apply`,
  `Papers.arxiv_2211_14595.discreteFeedbackLinearizedRollout_zero`,
  `Papers.arxiv_2211_14595.discreteFeedbackLinearizedRollout_succ`,
  `Papers.arxiv_2211_14595.discreteFeedbackLinearizedRollout_zero_disturbance`,
  `Papers.arxiv_2211_14595.inner_polytopic_input_approx_sound`.

## Source correspondence

* `main.tex` (`arXiv:2211.14595v1`, Section 4.1, lines 312–398):
  - Section 4.1.1 (`\label{sec:suc_lin}`, Eqs. `\eqref{eq:linearized_system_dist}`–
    `\eqref{eq:seq_linear_pair}`, lines 312–328): `Papers.arxiv_2211_14595.succLinStateMatrix`,
    `Papers.arxiv_2211_14595.succLinInputMatrix`, `Papers.arxiv_2211_14595.succLinError`,
    `Papers.arxiv_2211_14595.succLinStep`,
    `Papers.arxiv_2211_14595.succLinStep_self`,
    `Papers.arxiv_2211_14595.fderiv_succLinStep_state`,
    `Papers.arxiv_2211_14595.fderiv_succLinStep_input`,
    `Papers.arxiv_2211_14595.succLin_exact_of_affine`.
  - Section 4.1.2 MIMO decoupling (`\label{sec:feed_lin}`, Eq. `\eqref{eq:SISO_nonlinear}` and
    input-output decoupling, lines 331–353): `Papers.arxiv_2211_14595.mimoDecouplingMatrix`,
    `Papers.arxiv_2211_14595.mimoDriftVector`, `Papers.arxiv_2211_14595.mimoDecouplingControl`,
    `Papers.arxiv_2211_14595.mimo_decoupling_identity`,
    `Papers.arxiv_2211_14595.mimo_hasDerivAt_decoupled`,
    `Papers.arxiv_2211_14595.mimo_iteratedDeriv_decoupled`.
  - Section 4.1.2 SISO full relative degree and Brunovsky canonical form
    (`\label{assump:SISO_and_full_RD}`, Eq. `\eqref{eq:feedback_input_state}`, lines 354–382):
    `Papers.arxiv_2211_14595.sisoNormalAlpha`, `Papers.arxiv_2211_14595.sisoNormalBeta`,
    `Papers.arxiv_2211_14595.sisoFeedbackControl`,
    `Papers.arxiv_2211_14595.sisoFeedbackControl_eq_feedbackLinearizingInput`,
    `Papers.arxiv_2211_14595.siso_fullRelativeDegree_brunovsky_normalForm`,
    `Papers.arxiv_2211_14595.massSpring_feedbackLinearization_witness`.
  - Section 4.1.2 Discrete-time feedback-linearized system and inner polytopic input approximation
    (Eq. `\eqref{eq:feedback_sys}` and Remark 1, lines 384–398):
    `Papers.arxiv_2211_14595.discreteFeedbackLinearizedRollout`,
    `Papers.arxiv_2211_14595.discreteFeedbackLinearizedRollout_zero_disturbance`,
    `Papers.arxiv_2211_14595.inner_polytopic_input_approx_sound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_14595

open Filter
open scoped ContDiff Manifold Matrix Topology

/-! ### 4.1.1 Successive Linearization -/

section SuccessiveLinearization

/-- Jacobian state matrix $A_k = \left.\frac{\partial f(x, u)}{\partial x}\right|_{x = x_k,\,
u = u_{k-1}}$ for successive linearization of `fDyn` at `(xk, uPrev)`. -/
noncomputable def succLinStateMatrix {nx nu : ℕ}
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (xk : Fin nx → ℝ) (uPrev : Fin nu → ℝ) : Matrix (Fin nx) (Fin nx) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun x ↦ fDyn x uPrev i) xk (Pi.single j 1)

/-- Definitional unfolding of `Papers.arxiv_2211_14595.succLinStateMatrix`. -/
theorem succLinStateMatrix_def {nx nu : ℕ}
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (xk : Fin nx → ℝ) (uPrev : Fin nu → ℝ) :
    succLinStateMatrix fDyn xk uPrev =
      Matrix.of fun i j ↦ fderiv ℝ (fun x ↦ fDyn x uPrev i) xk (Pi.single j 1) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_14595.succLinStateMatrix`. -/
@[simp, grind =]
theorem succLinStateMatrix_apply {nx nu : ℕ}
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (xk : Fin nx → ℝ) (uPrev : Fin nu → ℝ) (i j : Fin nx) :
    succLinStateMatrix fDyn xk uPrev i j =
      fderiv ℝ (fun x ↦ fDyn x uPrev i) xk (Pi.single j 1) := rfl

/-- Jacobian input matrix $B_k = \left.\frac{\partial f(x, u)}{\partial u}\right|_{x = x_k,\,
u = u_{k-1}}$ for successive linearization of `fDyn` at `(xk, uPrev)`. -/
noncomputable def succLinInputMatrix {nx nu : ℕ}
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (xk : Fin nx → ℝ) (uPrev : Fin nu → ℝ) : Matrix (Fin nx) (Fin nu) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun u ↦ fDyn xk u i) uPrev (Pi.single j 1)

/-- Definitional unfolding of `Papers.arxiv_2211_14595.succLinInputMatrix`. -/
theorem succLinInputMatrix_def {nx nu : ℕ}
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (xk : Fin nx → ℝ) (uPrev : Fin nu → ℝ) :
    succLinInputMatrix fDyn xk uPrev =
      Matrix.of fun i j ↦ fderiv ℝ (fun u ↦ fDyn xk u i) uPrev (Pi.single j 1) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_14595.succLinInputMatrix`. -/
@[simp, grind =]
theorem succLinInputMatrix_apply {nx nu : ℕ}
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (xk : Fin nx → ℝ) (uPrev : Fin nu → ℝ) (i : Fin nx) (j : Fin nu) :
    succLinInputMatrix fDyn xk uPrev i j =
      fderiv ℝ (fun u ↦ fDyn xk u i) uPrev (Pi.single j 1) := rfl

/-- Linearization error $\delta_k := f(x_k, u_{k-1}) - A_k x_k - B_k u_{k-1}$ at `(xk, uPrev)`. -/
noncomputable def succLinError {nx nu : ℕ}
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (xk : Fin nx → ℝ) (uPrev : Fin nu → ℝ) : Fin nx → ℝ :=
  fDyn xk uPrev - succLinStateMatrix fDyn xk uPrev *ᵥ xk -
    succLinInputMatrix fDyn xk uPrev *ᵥ uPrev

/-- Definitional unfolding of `Papers.arxiv_2211_14595.succLinError`. -/
theorem succLinError_def {nx nu : ℕ}
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (xk : Fin nx → ℝ) (uPrev : Fin nu → ℝ) :
    succLinError fDyn xk uPrev =
      fDyn xk uPrev - succLinStateMatrix fDyn xk uPrev *ᵥ xk -
        succLinInputMatrix fDyn xk uPrev *ᵥ uPrev := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2211_14595.succLinError`. -/
@[simp, grind =]
theorem succLinError_apply {nx nu : ℕ}
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (xk : Fin nx → ℝ) (uPrev : Fin nu → ℝ) (i : Fin nx) :
    succLinError fDyn xk uPrev i =
      fDyn xk uPrev i - (succLinStateMatrix fDyn xk uPrev *ᵥ xk) i -
        (succLinInputMatrix fDyn xk uPrev *ᵥ uPrev) i := rfl

/-- Disturbed successively linearized transition step
$A_k x + B_k u + D w + \delta_k$ around `(xk, uPrev)`. -/
noncomputable def succLinStep {nx nu nw : ℕ}
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (xk : Fin nx → ℝ) (uPrev : Fin nu → ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) (w : Fin nw → ℝ) : Fin nx → ℝ :=
  succLinStateMatrix fDyn xk uPrev *ᵥ x + succLinInputMatrix fDyn xk uPrev *ᵥ u +
    D *ᵥ w + succLinError fDyn xk uPrev

/-- Definitional unfolding of `Papers.arxiv_2211_14595.succLinStep`. -/
theorem succLinStep_def {nx nu nw : ℕ}
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (xk : Fin nx → ℝ) (uPrev : Fin nu → ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) (w : Fin nw → ℝ) :
    succLinStep fDyn xk uPrev D x u w =
      succLinStateMatrix fDyn xk uPrev *ᵥ x + succLinInputMatrix fDyn xk uPrev *ᵥ u +
        D *ᵥ w + succLinError fDyn xk uPrev := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2211_14595.succLinStep`. -/
@[simp, grind =]
theorem succLinStep_apply {nx nu nw : ℕ}
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (xk : Fin nx → ℝ) (uPrev : Fin nu → ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) (w : Fin nw → ℝ) (i : Fin nx) :
    succLinStep fDyn xk uPrev D x u w i =
      (succLinStateMatrix fDyn xk uPrev *ᵥ x) i +
        (succLinInputMatrix fDyn xk uPrev *ᵥ u) i +
        (D *ᵥ w) i + succLinError fDyn xk uPrev i := rfl

/-- At the linearization point `(xk, uPrev)`, `succLinStep` evaluates to `fDyn xk uPrev + D *ᵥ w`.
-/
theorem succLinStep_self {nx nu nw : ℕ}
    (fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (xk : Fin nx → ℝ) (uPrev : Fin nu → ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (w : Fin nw → ℝ) :
    succLinStep fDyn xk uPrev D xk uPrev w = fDyn xk uPrev + D *ᵥ w := by
  ext i
  simp only [succLinStep_apply, succLinError_apply, Pi.add_apply]
  ring

private lemma matrixOf_fderiv_single_mulVec {m n : ℕ} {F : (Fin m → ℝ) → (Fin n → ℝ)}
    {x₀ : Fin m → ℝ} (hF : DifferentiableAt ℝ F x₀) (v : Fin m → ℝ) :
    (Matrix.of fun i j ↦ fderiv ℝ (fun x ↦ F x i) x₀ (Pi.single j 1)) *ᵥ v =
      fderiv ℝ F x₀ v := by
  ext i
  have hcomp : HasFDerivAt (fun x ↦ F x i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp (fderiv ℝ F x₀)) x₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp x₀
      hF.hasFDerivAt
  rw [Matrix.mulVec, dotProduct]
  simp only [Matrix.of_apply]
  have hsum : (∑ j : Fin m, fderiv ℝ (fun x ↦ F x i) x₀ (Pi.single j 1) * v j) =
      (fderiv ℝ F x₀ (∑ j : Fin m, v j • Pi.single j (1 : ℝ))) i := by
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, hcomp.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, mul_comm]
  have hv : (∑ j : Fin m, v j • Pi.single j (1 : ℝ)) = v := by ext k; simp [Pi.single_apply]
  rw [hsum, hv]

/-- When `x ↦ fDyn x uPrev` is differentiable at `xk`, the state Fréchet derivative of
`succLinStep` at `xk` equals that of `x ↦ fDyn x uPrev`. -/
theorem fderiv_succLinStep_state {nx nu nw : ℕ}
    {fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {xk : Fin nx → ℝ} {uPrev : Fin nu → ℝ}
    (hDiff : DifferentiableAt ℝ (fun x ↦ fDyn x uPrev) xk)
    {D : Matrix (Fin nx) (Fin nw) ℝ} {u : Fin nu → ℝ} {w : Fin nw → ℝ} :
    fderiv ℝ (fun x ↦ succLinStep fDyn xk uPrev D x u w) xk =
      fderiv ℝ (fun x ↦ fDyn x uPrev) xk := by
  let Aclm : (Fin nx → ℝ) →L[ℝ] (Fin nx → ℝ) :=
    (succLinStateMatrix fDyn xk uPrev).mulVecLin.toContinuousLinearMap
  have hstep : HasFDerivAt (fun x ↦ succLinStep fDyn xk uPrev D x u w) Aclm xk := by
    have heq : (fun x ↦ succLinStep fDyn xk uPrev D x u w) =
        fun x ↦ Aclm x + (succLinInputMatrix fDyn xk uPrev *ᵥ u + D *ᵥ w +
          succLinError fDyn xk uPrev) := by
      ext x i; simp [Aclm, add_assoc]
    rw [heq]
    exact Aclm.hasFDerivAt.add_const _
  rw [hstep.fderiv]
  ext1 v
  exact matrixOf_fderiv_single_mulVec hDiff v

/-- When `u ↦ fDyn xk u` is differentiable at `uPrev`, the input Fréchet derivative of
`succLinStep` at `uPrev` equals that of `u ↦ fDyn xk u`. -/
theorem fderiv_succLinStep_input {nx nu nw : ℕ}
    {fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {xk : Fin nx → ℝ} {uPrev : Fin nu → ℝ}
    (hDiff : DifferentiableAt ℝ (fun u ↦ fDyn xk u) uPrev)
    {D : Matrix (Fin nx) (Fin nw) ℝ} {x : Fin nx → ℝ} {w : Fin nw → ℝ} :
    fderiv ℝ (fun u ↦ succLinStep fDyn xk uPrev D x u w) uPrev =
      fderiv ℝ (fun u ↦ fDyn xk u) uPrev := by
  let Bclm : (Fin nu → ℝ) →L[ℝ] (Fin nx → ℝ) :=
    (succLinInputMatrix fDyn xk uPrev).mulVecLin.toContinuousLinearMap
  have hstep : HasFDerivAt (fun u ↦ succLinStep fDyn xk uPrev D x u w) Bclm uPrev := by
    have heq : (fun u ↦ succLinStep fDyn xk uPrev D x u w) =
        fun u ↦ Bclm u + (succLinStateMatrix fDyn xk uPrev *ᵥ x + D *ᵥ w +
          succLinError fDyn xk uPrev) := by
      ext u i; simp [Bclm, add_assoc]; ring
    rw [heq]
    exact Bclm.hasFDerivAt.add_const _
  rw [hstep.fderiv]
  ext1 v
  exact matrixOf_fderiv_single_mulVec hDiff v

/-- Exactness of successive linearization on affine dynamics `fDyn x u = A *ᵥ x + B *ᵥ u + c`:
`succLinStateMatrix` recovers `A`, `succLinInputMatrix` recovers `B`, `succLinError` recovers `c`,
and `succLinStep` reproduces `fDyn x u + D *ᵥ w` everywhere. -/
theorem succLin_exact_of_affine {nx nu nw : ℕ}
    {fDyn : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {A : Matrix (Fin nx) (Fin nx) ℝ} {B : Matrix (Fin nx) (Fin nu) ℝ} {c : Fin nx → ℝ}
    (hf : ∀ x u, fDyn x u = A *ᵥ x + B *ᵥ u + c)
    (xk : Fin nx → ℝ) (uPrev : Fin nu → ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) (w : Fin nw → ℝ) :
    succLinStateMatrix fDyn xk uPrev = A ∧
      succLinInputMatrix fDyn xk uPrev = B ∧
      succLinError fDyn xk uPrev = c ∧
      succLinStep fDyn xk uPrev D x u w = fDyn x u + D *ᵥ w := by
  let Aclm : (Fin nx → ℝ) →L[ℝ] (Fin nx → ℝ) := A.mulVecLin.toContinuousLinearMap
  let Bclm : (Fin nu → ℝ) →L[ℝ] (Fin nx → ℝ) := B.mulVecLin.toContinuousLinearMap
  have hx_fderiv : HasFDerivAt (fun z ↦ fDyn z uPrev) Aclm xk := by
    have heq : (fun z ↦ fDyn z uPrev) = fun z ↦ Aclm z + (B *ᵥ uPrev + c) := by
      ext z i; simp [hf, Aclm, add_assoc]
    rw [heq]; exact Aclm.hasFDerivAt.add_const _
  have hu_fderiv : HasFDerivAt (fun v ↦ fDyn xk v) Bclm uPrev := by
    have heq : (fun v ↦ fDyn xk v) = fun v ↦ Bclm v + (A *ᵥ xk + c) := by
      ext v i; simp [hf, Bclm, add_assoc]; ring
    rw [heq]; exact Bclm.hasFDerivAt.add_const _
  have hA : succLinStateMatrix fDyn xk uPrev = A := by
    ext i j
    have hmv := matrixOf_fderiv_single_mulVec hx_fderiv.differentiableAt (Pi.single j 1)
    rw [hx_fderiv.fderiv] at hmv
    have hcongr := congrFun hmv i
    simpa [succLinStateMatrix_def, Aclm, Matrix.mulVec_single] using hcongr
  have hB : succLinInputMatrix fDyn xk uPrev = B := by
    ext i j
    have hmv := matrixOf_fderiv_single_mulVec hu_fderiv.differentiableAt (Pi.single j 1)
    rw [hu_fderiv.fderiv] at hmv
    have hcongr := congrFun hmv i
    simpa [succLinInputMatrix_def, Bclm, Matrix.mulVec_single] using hcongr
  have hδ : succLinError fDyn xk uPrev = c := by
    ext i
    simp only [succLinError_apply, hA, hB, hf xk uPrev, Pi.add_apply]
    ring
  refine ⟨hA, hB, hδ, ?_⟩
  ext i
  simp only [succLinStep_apply, hA, hB, hδ, hf x u, Pi.add_apply]
  ring

end SuccessiveLinearization

/-! ### 4.1.2 Feedback Linearization: MIMO Input-Output Decoupling -/

section MimoDecoupling

/-- MIMO input-output decoupling matrix $\Lambda(x)$ with $(i, j)$-entry
$L_{g_j} L_f^{r_i - 1} h_i(x)$. -/
noncomputable def mimoDecouplingMatrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {nu : ℕ} (f : E → E) (g : Fin nu → E → E) (h : Fin nu → E → ℝ) (r : Fin nu → ℕ)
    (x : E) : Matrix (Fin nu) (Fin nu) ℝ :=
  Matrix.of fun i j ↦
    Dynamics.lieDeriv (g j) (Dynamics.iteratedLieDeriv f (r i - 1) (h i)) x

/-- Definitional unfolding of `Papers.arxiv_2211_14595.mimoDecouplingMatrix`. -/
theorem mimoDecouplingMatrix_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {nu : ℕ} (f : E → E) (g : Fin nu → E → E) (h : Fin nu → E → ℝ) (r : Fin nu → ℕ)
    (x : E) :
    mimoDecouplingMatrix f g h r x =
      Matrix.of fun i j ↦
        Dynamics.lieDeriv (g j) (Dynamics.iteratedLieDeriv f (r i - 1) (h i)) x := rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_14595.mimoDecouplingMatrix`. -/
@[simp, grind =]
theorem mimoDecouplingMatrix_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {nu : ℕ} (f : E → E) (g : Fin nu → E → E) (h : Fin nu → E → ℝ) (r : Fin nu → ℕ)
    (x : E) (i j : Fin nu) :
    mimoDecouplingMatrix f g h r x i j =
      Dynamics.lieDeriv (g j) (Dynamics.iteratedLieDeriv f (r i - 1) (h i)) x := rfl

/-- MIMO drift Lie-derivative vector $i \mapsto L_f^{r_i} h_i(x)$. -/
noncomputable def mimoDriftVector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {nu : ℕ} (f : E → E) (h : Fin nu → E → ℝ) (r : Fin nu → ℕ) (x : E) : Fin nu → ℝ :=
  fun i ↦ Dynamics.iteratedLieDeriv f (r i) (h i) x

/-- Definitional unfolding of `Papers.arxiv_2211_14595.mimoDriftVector`. -/
theorem mimoDriftVector_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {nu : ℕ} (f : E → E) (h : Fin nu → E → ℝ) (r : Fin nu → ℕ) (x : E) :
    mimoDriftVector f h r x = fun i ↦ Dynamics.iteratedLieDeriv f (r i) (h i) x := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2211_14595.mimoDriftVector`. -/
@[simp, grind =]
theorem mimoDriftVector_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {nu : ℕ} (f : E → E) (h : Fin nu → E → ℝ) (r : Fin nu → ℕ) (x : E) (i : Fin nu) :
    mimoDriftVector f h r x i = Dynamics.iteratedLieDeriv f (r i) (h i) x := rfl

/-- Static MIMO input-output decoupling control law
$u(x) = \Lambda(x)^{-1}\bigl(-L_f^r h(x) + \tilde{u}\bigr)$. -/
noncomputable def mimoDecouplingControl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {nu : ℕ} (f : E → E) (g : Fin nu → E → E) (h : Fin nu → E → ℝ) (r : Fin nu → ℕ)
    (x : E) (uTilde : Fin nu → ℝ) : Fin nu → ℝ :=
  (mimoDecouplingMatrix f g h r x)⁻¹ *ᵥ (-mimoDriftVector f h r x + uTilde)

/-- Definitional unfolding of `Papers.arxiv_2211_14595.mimoDecouplingControl`. -/
theorem mimoDecouplingControl_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {nu : ℕ} (f : E → E) (g : Fin nu → E → E) (h : Fin nu → E → ℝ) (r : Fin nu → ℕ)
    (x : E) (uTilde : Fin nu → ℝ) :
    mimoDecouplingControl f g h r x uTilde =
      (mimoDecouplingMatrix f g h r x)⁻¹ *ᵥ (-mimoDriftVector f h r x + uTilde) := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2211_14595.mimoDecouplingControl`. -/
@[simp, grind =]
theorem mimoDecouplingControl_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {nu : ℕ} (f : E → E) (g : Fin nu → E → E) (h : Fin nu → E → ℝ) (r : Fin nu → ℕ)
    (x : E) (uTilde : Fin nu → ℝ) (i : Fin nu) :
    mimoDecouplingControl f g h r x uTilde i =
      ((mimoDecouplingMatrix f g h r x)⁻¹ *ᵥ (-mimoDriftVector f h r x + uTilde)) i := rfl

/-- Algebraic cancellation identity for `mimoDecouplingControl` whenever the decoupling matrix
`mimoDecouplingMatrix f g h r x` has unit determinant. -/
theorem mimo_decoupling_identity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {nu : ℕ} {f : E → E} {g : Fin nu → E → E} {h : Fin nu → E → ℝ} {r : Fin nu → ℕ}
    {x : E} (uTilde : Fin nu → ℝ)
    (hDet : IsUnit (mimoDecouplingMatrix f g h r x).det) :
    mimoDriftVector f h r x +
        mimoDecouplingMatrix f g h r x *ᵥ mimoDecouplingControl f g h r x uTilde =
      uTilde := by
  rw [mimoDecouplingControl_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hDet, Matrix.one_mulVec, add_neg_cancel_left]

private lemma mimo_hasDerivAt_iteratedLieDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {nu : ℕ} {f : E → E} {g : Fin nu → E → E} {φ : E → ℝ}
    {x : ℝ → E} {u : Fin nu → ℝ} {t : ℝ}
    (hx : HasDerivAt x (f (x t) + ∑ j : Fin nu, u j • g j (x t)) t)
    (hφ : DifferentiableAt ℝ φ (x t)) :
    HasDerivAt (fun s ↦ φ (x s))
      (Dynamics.lieDeriv f φ (x t) +
        ∑ j : Fin nu, u j * Dynamics.lieDeriv (g j) φ (x t)) t := by
  have hcomp := hφ.hasFDerivAt.comp_hasDerivAt t hx
  simpa only [Function.comp_def, map_add, map_sum, map_smul, smul_eq_mul,
    Dynamics.lieDeriv_def] using hcomp

/-- Under `u = mimoDecouplingControl f g h r (x t) uTilde` at a nonsingular point `x t` with
relative-degree vanishing `L_{g_j} L_f^k h_i (x t) = 0` (`k < r i - 1`) and `0 < r i`, the lower
Lie derivatives form an integrator chain and the `(r i - 1)`-th Lie derivative has time
derivative `uTilde i`. -/
theorem mimo_hasDerivAt_decoupled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {nu : ℕ} {f : E → E} {g : Fin nu → E → E} {h : Fin nu → E → ℝ} {r : Fin nu → ℕ}
    {x : ℝ → E} {t : ℝ} {uTilde : Fin nu → ℝ} (i : Fin nu)
    (hri : 0 < r i)
    (hrel : ∀ k < r i - 1, ∀ j,
      Dynamics.lieDeriv (g j) (Dynamics.iteratedLieDeriv f k (h i)) (x t) = 0)
    (hDet : IsUnit (mimoDecouplingMatrix f g h r (x t)).det)
    (hx : HasDerivAt x
      (f (x t) + ∑ j : Fin nu, mimoDecouplingControl f g h r (x t) uTilde j • g j (x t)) t)
    (hdiff : ∀ k < r i, DifferentiableAt ℝ (Dynamics.iteratedLieDeriv f k (h i)) (x t)) :
    (∀ k, k + 1 < r i →
      HasDerivAt (fun s ↦ Dynamics.iteratedLieDeriv f k (h i) (x s))
        (Dynamics.iteratedLieDeriv f (k + 1) (h i) (x t)) t) ∧
    HasDerivAt (fun s ↦ Dynamics.iteratedLieDeriv f (r i - 1) (h i) (x s)) (uTilde i) t := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · have hc := mimo_hasDerivAt_iteratedLieDeriv hx (hdiff k (by omega))
    have hsum :
        (∑ j : Fin nu, mimoDecouplingControl f g h r (x t) uTilde j *
          Dynamics.lieDeriv (g j) (Dynamics.iteratedLieDeriv f k (h i)) (x t)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hrel k (by omega) j, mul_zero]
    rw [hsum, add_zero, ← Dynamics.iteratedLieDeriv_succ] at hc
    exact hc
  · have hc := mimo_hasDerivAt_iteratedLieDeriv hx (hdiff (r i - 1) (by omega))
    have hr_eq : (r i - 1) + 1 = r i := Nat.sub_add_cancel hri
    have hdrift :
        Dynamics.lieDeriv f (Dynamics.iteratedLieDeriv f (r i - 1) (h i)) (x t) =
          mimoDriftVector f h r (x t) i := by
      rw [← Dynamics.iteratedLieDeriv_succ, hr_eq, mimoDriftVector_apply]
    have hmv :
        (∑ j : Fin nu, mimoDecouplingControl f g h r (x t) uTilde j *
          Dynamics.lieDeriv (g j) (Dynamics.iteratedLieDeriv f (r i - 1) (h i)) (x t)) =
          (mimoDecouplingMatrix f g h r (x t) *ᵥ
            mimoDecouplingControl f g h r (x t) uTilde) i := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mimoDecouplingMatrix_apply, mul_comm]
    rw [hdrift, hmv, ← Pi.add_apply, mimo_decoupling_identity uTilde hDet] at hc
    exact hc

private lemma mimo_iteratedDeriv_eq_iteratedLieDeriv_aux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {nu : ℕ} {f : E → E} {g : Fin nu → E → E} {h : Fin nu → E → ℝ} {r : Fin nu → ℕ}
    {I : Set ℝ} (hI : IsOpen I) {x : ℝ → E} {uTilde : ℝ → Fin nu → ℝ} (i : Fin nu)
    (hrel : ∀ τ ∈ I, ∀ k < r i - 1, ∀ j,
      Dynamics.lieDeriv (g j) (Dynamics.iteratedLieDeriv f k (h i)) (x τ) = 0)
    (hx : ∀ τ ∈ I, HasDerivAt x
      (f (x τ) + ∑ j : Fin nu, mimoDecouplingControl f g h r (x τ) (uTilde τ) j • g j (x τ)) τ)
    (hdiff : ∀ τ ∈ I, ∀ k < r i, DifferentiableAt ℝ (Dynamics.iteratedLieDeriv f k (h i)) (x τ)) :
    ∀ k : ℕ, k < r i → ∀ τ ∈ I,
      iteratedDeriv k (fun s ↦ h i (x s)) τ = Dynamics.iteratedLieDeriv f k (h i) (x τ)
  | 0, _, _, _ => by simp
  | k + 1, hk, τ, hτ => by
    have hprev :
        Set.EqOn (iteratedDeriv k (fun s ↦ h i (x s)))
          (fun s ↦ Dynamics.iteratedLieDeriv f k (h i) (x s)) I :=
      mimo_iteratedDeriv_eq_iteratedLieDeriv_aux hI i hrel hx hdiff k (Nat.lt_of_succ_lt hk)
    have hev :
        iteratedDeriv k (fun s ↦ h i (x s)) =ᶠ[𝓝 τ]
          fun s ↦ Dynamics.iteratedLieDeriv f k (h i) (x s) :=
      Filter.eventuallyEq_of_mem (hI.mem_nhds hτ) hprev
    have hc := mimo_hasDerivAt_iteratedLieDeriv (hx τ hτ) (hdiff τ hτ k (Nat.lt_of_succ_lt hk))
    have hsum :
        (∑ j : Fin nu, mimoDecouplingControl f g h r (x τ) (uTilde τ) j *
          Dynamics.lieDeriv (g j) (Dynamics.iteratedLieDeriv f k (h i)) (x τ)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hrel τ hτ k (by omega) j, mul_zero]
    rw [hsum, add_zero, ← Dynamics.iteratedLieDeriv_succ] at hc
    rw [iteratedDeriv_succ, hev.deriv_eq, hc.deriv]

/-- Along a trajectory remaining in a decoupled region over an open time set `I`, the `r i`-th
time derivative of output `i` equals `uTilde t i`. -/
theorem mimo_iteratedDeriv_decoupled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {nu : ℕ} {f : E → E} {g : Fin nu → E → E} {h : Fin nu → E → ℝ} {r : Fin nu → ℕ}
    {I : Set ℝ} (hI : IsOpen I) {x : ℝ → E} {uTilde : ℝ → Fin nu → ℝ} (i : Fin nu)
    (hri : 0 < r i)
    (hrel : ∀ τ ∈ I, ∀ k < r i - 1, ∀ j,
      Dynamics.lieDeriv (g j) (Dynamics.iteratedLieDeriv f k (h i)) (x τ) = 0)
    (hx : ∀ τ ∈ I, HasDerivAt x
      (f (x τ) + ∑ j : Fin nu, mimoDecouplingControl f g h r (x τ) (uTilde τ) j • g j (x τ)) τ)
    (hdiff : ∀ τ ∈ I, ∀ k < r i, DifferentiableAt ℝ (Dynamics.iteratedLieDeriv f k (h i)) (x τ))
    {t : ℝ} (ht : t ∈ I) (hDet : IsUnit (mimoDecouplingMatrix f g h r (x t)).det) :
    iteratedDeriv (r i) (fun s ↦ h i (x s)) t = uTilde t i := by
  have hr_eq : (r i - 1) + 1 = r i := Nat.sub_add_cancel hri
  have hprev :
      Set.EqOn (iteratedDeriv (r i - 1) (fun s ↦ h i (x s)))
        (fun s ↦ Dynamics.iteratedLieDeriv f (r i - 1) (h i) (x s)) I :=
    mimo_iteratedDeriv_eq_iteratedLieDeriv_aux hI i hrel hx hdiff (r i - 1) (by omega)
  have hev :
      iteratedDeriv (r i - 1) (fun s ↦ h i (x s)) =ᶠ[𝓝 t]
        fun s ↦ Dynamics.iteratedLieDeriv f (r i - 1) (h i) (x s) :=
    Filter.eventuallyEq_of_mem (hI.mem_nhds ht) hprev
  have htop := (mimo_hasDerivAt_decoupled i hri (hrel t ht) hDet (hx t ht) (hdiff t ht)).2
  rw [← hr_eq, iteratedDeriv_succ, hev.deriv_eq, htop.deriv]

end MimoDecoupling

/-! ### 4.1.2 Feedback Linearization: SISO Full Relative Degree & Brunovsky Normal Form -/

section SisoBrunovskyNormalForm

/-- SISO normal-form drift coefficient $\alpha(z) = L_f^{n_x} h(\Phi^{-1}(z))$. -/
noncomputable def sisoNormalAlpha {nx : ℕ}
    (f : (Fin nx → ℝ) → (Fin nx → ℝ)) (h : (Fin nx → ℝ) → ℝ)
    (Φinv : (Fin nx → ℝ) → (Fin nx → ℝ)) (z : Fin nx → ℝ) : ℝ :=
  Dynamics.iteratedLieDeriv f nx h (Φinv z)

/-- Definitional unfolding of `Papers.arxiv_2211_14595.sisoNormalAlpha`. -/
theorem sisoNormalAlpha_def {nx : ℕ}
    (f : (Fin nx → ℝ) → (Fin nx → ℝ)) (h : (Fin nx → ℝ) → ℝ)
    (Φinv : (Fin nx → ℝ) → (Fin nx → ℝ)) :
    sisoNormalAlpha f h Φinv = fun z ↦ Dynamics.iteratedLieDeriv f nx h (Φinv z) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2211_14595.sisoNormalAlpha`. -/
@[simp, grind =]
theorem sisoNormalAlpha_apply {nx : ℕ}
    (f : (Fin nx → ℝ) → (Fin nx → ℝ)) (h : (Fin nx → ℝ) → ℝ)
    (Φinv : (Fin nx → ℝ) → (Fin nx → ℝ)) (z : Fin nx → ℝ) :
    sisoNormalAlpha f h Φinv z = Dynamics.iteratedLieDeriv f nx h (Φinv z) := rfl

/-- SISO normal-form input coefficient $\beta(z) = L_g L_f^{n_x - 1} h(\Phi^{-1}(z))$. -/
noncomputable def sisoNormalBeta {nx : ℕ}
    (f g : (Fin nx → ℝ) → (Fin nx → ℝ)) (h : (Fin nx → ℝ) → ℝ)
    (Φinv : (Fin nx → ℝ) → (Fin nx → ℝ)) (z : Fin nx → ℝ) : ℝ :=
  Dynamics.lieDeriv g (Dynamics.iteratedLieDeriv f (nx - 1) h) (Φinv z)

/-- Definitional unfolding of `Papers.arxiv_2211_14595.sisoNormalBeta`. -/
theorem sisoNormalBeta_def {nx : ℕ}
    (f g : (Fin nx → ℝ) → (Fin nx → ℝ)) (h : (Fin nx → ℝ) → ℝ)
    (Φinv : (Fin nx → ℝ) → (Fin nx → ℝ)) :
    sisoNormalBeta f g h Φinv =
      fun z ↦ Dynamics.lieDeriv g (Dynamics.iteratedLieDeriv f (nx - 1) h) (Φinv z) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2211_14595.sisoNormalBeta`. -/
@[simp, grind =]
theorem sisoNormalBeta_apply {nx : ℕ}
    (f g : (Fin nx → ℝ) → (Fin nx → ℝ)) (h : (Fin nx → ℝ) → ℝ)
    (Φinv : (Fin nx → ℝ) → (Fin nx → ℝ)) (z : Fin nx → ℝ) :
    sisoNormalBeta f g h Φinv z =
      Dynamics.lieDeriv g (Dynamics.iteratedLieDeriv f (nx - 1) h) (Φinv z) := rfl

/-- SISO exact feedback-linearizing control law
$u = \frac{1}{\beta(z)}(\tilde{u} - \alpha(z))$. -/
noncomputable def sisoFeedbackControl {nx : ℕ}
    (f g : (Fin nx → ℝ) → (Fin nx → ℝ)) (h : (Fin nx → ℝ) → ℝ)
    (Φinv : (Fin nx → ℝ) → (Fin nx → ℝ)) (z : Fin nx → ℝ) (uTilde : ℝ) : ℝ :=
  (sisoNormalBeta f g h Φinv z)⁻¹ * (uTilde - sisoNormalAlpha f h Φinv z)

/-- Definitional unfolding of `Papers.arxiv_2211_14595.sisoFeedbackControl`. -/
theorem sisoFeedbackControl_def {nx : ℕ}
    (f g : (Fin nx → ℝ) → (Fin nx → ℝ)) (h : (Fin nx → ℝ) → ℝ)
    (Φinv : (Fin nx → ℝ) → (Fin nx → ℝ)) :
    sisoFeedbackControl f g h Φinv =
      fun z uTilde ↦
        (sisoNormalBeta f g h Φinv z)⁻¹ * (uTilde - sisoNormalAlpha f h Φinv z) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2211_14595.sisoFeedbackControl`. -/
@[simp, grind =]
theorem sisoFeedbackControl_apply {nx : ℕ}
    (f g : (Fin nx → ℝ) → (Fin nx → ℝ)) (h : (Fin nx → ℝ) → ℝ)
    (Φinv : (Fin nx → ℝ) → (Fin nx → ℝ)) (z : Fin nx → ℝ) (uTilde : ℝ) :
    sisoFeedbackControl f g h Φinv z uTilde =
      (sisoNormalBeta f g h Φinv z)⁻¹ * (uTilde - sisoNormalAlpha f h Φinv z) := rfl

/-- Agreement of `sisoFeedbackControl f g h Φinv z uTilde` with
`Dynamics.feedbackLinearizingInput f g h nx (Φinv z) uTilde`. -/
theorem sisoFeedbackControl_eq_feedbackLinearizingInput {nx : ℕ}
    (f g : (Fin nx → ℝ) → (Fin nx → ℝ)) (h : (Fin nx → ℝ) → ℝ)
    (Φinv : (Fin nx → ℝ) → (Fin nx → ℝ)) (z : Fin nx → ℝ) (uTilde : ℝ) :
    sisoFeedbackControl f g h Φinv z uTilde =
      Dynamics.feedbackLinearizingInput f g h nx (Φinv z) uTilde := by
  rw [sisoFeedbackControl_apply, sisoNormalBeta_apply, sisoNormalAlpha_apply,
    Dynamics.feedbackLinearizingInput_def, sub_eq_neg_add]

/-- **SISO full-relative-degree Brunovsky normal form**: when `(f, g, h)` has nonlinear relative
degree `nx` on open `U` with `ContDiffOn` regularity, around any `x₀ ∈ U` the normal output
coordinates `z = Dynamics.normalOutputCoord f h nx x` define a local $C^m$ diffeomorphism
`Φ : U₀ ≃ₘ^m V₀` with inverse `Φinv` under which `y = brunovskyC nx ⬝ᵥ z` and the nonlinear
closed-loop ODE `x'(t) = f(x t) + sisoFeedbackControl f g h Φinv (z t) (uTilde t) • g(x t)` is
equivalent to the Brunovsky canonical ODE `z'(t) = brunovskyA nx *ᵥ z t + uTilde t • brunovskyB nx`.
-/
theorem siso_fullRelativeDegree_brunovsky_normalForm {nx : ℕ}
    {m : ℕ∞} (hm : 1 ≤ m) {f g : (Fin nx → ℝ) → (Fin nx → ℝ)} {h : (Fin nx → ℝ) → ℝ}
    {U : Set (Fin nx → ℝ)} (hU : IsOpen U)
    (hr : Dynamics.HasNonlinearRelativeDegreeOn f g h U nx)
    {nf ng nh : ℕ∞ω} (hf : ContDiffOn ℝ nf f U) (hg : ContDiffOn ℝ ng g U)
    (hh : ContDiffOn ℝ nh h U)
    (hrf : 1 < nx → (m : ℕ∞ω) + ((nx - 2 : ℕ) : ℕ∞ω) ≤ nf)
    (hrg : 1 < nx → ((nx - 1 : ℕ) : ℕ∞ω) ≤ ng)
    (hrh : (m : ℕ∞ω) + ((nx - 1 : ℕ) : ℕ∞ω) ≤ nh)
    {x₀ : Fin nx → ℝ} (hx₀ : x₀ ∈ U) :
    ∃ (U₀ : TopologicalSpace.Opens (Fin nx → ℝ))
      (V₀ : TopologicalSpace.Opens (Fin nx → ℝ))
      (Φ : U₀ ≃ₘ^(m : ℕ∞ω)⟮𝓘(ℝ, Fin nx → ℝ), 𝓘(ℝ, Fin nx → ℝ)⟯ V₀)
      (Φinv : (Fin nx → ℝ) → (Fin nx → ℝ)),
      x₀ ∈ U₀ ∧ (U₀ : Set (Fin nx → ℝ)) ⊆ U ∧
        (∀ (x : Fin nx → ℝ) (hx : x ∈ U₀),
          (Φ ⟨x, hx⟩).1 = Dynamics.normalOutputCoord f h nx x ∧
          Φinv (Dynamics.normalOutputCoord f h nx x) = x ∧
          Matrix.brunovskyC nx ⬝ᵥ Dynamics.normalOutputCoord f h nx x = h x) ∧
        (∀ z ∈ V₀,
          Φinv z ∈ U₀ ∧ Dynamics.normalOutputCoord f h nx (Φinv z) = z) ∧
        (∀ {s : Set ℝ} {t : ℝ}, s ∈ 𝓝 t →
          ∀ {x z : ℝ → (Fin nx → ℝ)} {uTilde : ℝ → ℝ},
          (∀ τ ∈ s, x τ ∈ U₀) →
          (∀ τ ∈ s, z τ = Dynamics.normalOutputCoord f h nx (x τ)) →
          (HasDerivAt x
            (f (x t) + sisoFeedbackControl f g h Φinv (z t) (uTilde t) • g (x t)) t ↔
            HasDerivAt z
              (Matrix.brunovskyA nx *ᵥ z t + uTilde t • Matrix.brunovskyB nx) t)) := by
  classical
  obtain ⟨U₀, V₀, Φ, hx₀U₀, hU₀U, hΦ⟩ :=
    Dynamics.exists_diffeomorph_normalOutputCoord_of_finrank_eq
      hm hU hr (Module.finrank_fin_fun ℝ).symm hf hg hh hrf hrg hrh hx₀
  let Φinv : (Fin nx → ℝ) → (Fin nx → ℝ) :=
    fun z ↦ if hz : z ∈ V₀ then (Φ.symm ⟨z, hz⟩).1 else 0
  have hΦinv_left : ∀ (x : Fin nx → ℝ) (hx : x ∈ U₀),
      Φinv (Dynamics.normalOutputCoord f h nx x) = x := by
    intro x hx
    have hzV : Dynamics.normalOutputCoord f h nx x ∈ V₀ := by
      rw [← hΦ x hx]
      exact (Φ ⟨x, hx⟩).2
    dsimp only [Φinv]
    rw [dite_eq_left hzV]
    have hsub : (⟨Dynamics.normalOutputCoord f h nx x, hzV⟩ : V₀) = Φ ⟨x, hx⟩ :=
      Subtype.ext (hΦ x hx).symm
    rw [hsub, Φ.symm_apply_apply]
  have hΦinv_right : ∀ (z : Fin nx → ℝ) (hz : z ∈ V₀),
      Φinv z ∈ U₀ ∧ Dynamics.normalOutputCoord f h nx (Φinv z) = z := by
    intro z hz
    have hmem : Φinv z ∈ U₀ := by
      dsimp only [Φinv]
      rw [dite_eq_left hz]
      exact (Φ.symm ⟨z, hz⟩).2
    refine ⟨hmem, ?_⟩
    rw [← hΦ (Φinv z) hmem]
    have hsub : (⟨Φinv z, hmem⟩ : U₀) = Φ.symm ⟨z, hz⟩ := by
      ext1
      dsimp only [Φinv]
      rw [dite_eq_left hz]
    rw [hsub, Φ.apply_symm_apply]
  have hOutput : ∀ x : Fin nx → ℝ,
      Matrix.brunovskyC nx ⬝ᵥ Dynamics.normalOutputCoord f h nx x = h x := by
    intro x
    rw [dotProduct, Finset.sum_eq_single ⟨0, hr.pos⟩]
    · simp [Matrix.brunovskyC_apply]
    · intro j _ hj
      have hj0 : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
      simp [Matrix.brunovskyC_apply, hj0]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  let Vprod : TopologicalSpace.Opens ((Fin 0 → ℝ) × (Fin nx → ℝ)) :=
    ⟨Prod.snd ⁻¹' (V₀ : Set (Fin nx → ℝ)), continuous_snd.isOpen_preimage _ V₀.isOpen⟩
  have hH_cd : ContDiffOn ℝ (m : ℕ∞ω) (Dynamics.normalOutputCoord f h nx) U₀ :=
    (Dynamics.contDiffOn_normalOutputCoord hU hf hh hrf hrh).mono hU₀U
  have hΦinv_cd : ContDiffOn ℝ (m : ℕ∞ω) Φinv V₀ := by
    intro z hz
    have hsymm_eq : ∀ (y : Fin nx → ℝ) (hy : y ∈ V₀), (Φ.symm ⟨y, hy⟩).1 = Φinv y :=
      fun y hy ↦ by dsimp only [Φinv]; rw [dite_eq_left hy]
    exact (Dynamics.contDiffAt_of_diffeomorph Φ.symm hsymm_eq hz).contDiffWithinAt
  let Φprod : U₀ ≃ₘ^(m : ℕ∞ω)⟮𝓘(ℝ, Fin nx → ℝ), 𝓘(ℝ, (Fin 0 → ℝ) × (Fin nx → ℝ))⟯ Vprod :=
    Diffeomorph.ofContDiffOn U₀ Vprod
      (fun x ↦ ((0 : Fin 0 → ℝ), Dynamics.normalOutputCoord f h nx x))
      (fun p ↦ Φinv p.2)
      (fun x hx ↦ by
        change Dynamics.normalOutputCoord f h nx x ∈ V₀
        rw [← hΦ x hx]
        exact (Φ ⟨x, hx⟩).2)
      (fun p hp ↦ (hΦinv_right p.2 hp).1)
      hΦinv_left
      (fun p hp ↦ Prod.ext (Subsingleton.elim _ _) (hΦinv_right p.2 hp).2)
      (contDiffOn_const.prodMk hH_cd)
      (fun p hp ↦ (hΦinv_cd.contDiffAt (V₀.isOpen.mem_nhds hp) |>.comp p
        contDiffAt_snd).contDiffWithinAt)
  have hΦprod : ∀ (x : Fin nx → ℝ) (hx : x ∈ U₀),
      (Φprod ⟨x, hx⟩).1 = ((0 : Fin 0 → ℝ), Dynamics.normalOutputCoord f h nx x) :=
    fun x hx ↦ Diffeomorph.coe_ofContDiffOn_apply U₀ Vprod _ _ _ _ _ _ _ _ ⟨x, hx⟩
  have hm1 : (1 : ℕ∞ω) ≤ (m : ℕ∞ω) := by exact_mod_cast hm
  refine ⟨U₀, V₀, Φ, Φinv, hx₀U₀, hU₀U,
    fun x hx ↦ ⟨hΦ x hx, hΦinv_left x hx, hOutput x⟩, hΦinv_right, ?_⟩
  intro s t hs x z uTilde hxU₀ hz_eq
  have ht : t ∈ s := mem_of_mem_nhds hs
  have hxtU₀ : x t ∈ U₀ := hxU₀ t ht
  have hzt_eq : z t = Dynamics.normalOutputCoord f h nx (x t) := hz_eq t ht
  have hu_eq :
      sisoFeedbackControl f g h Φinv (z t) (uTilde t) =
        Dynamics.feedbackLinearizingInput f g h nx (x t) (uTilde t) := by
    rw [sisoFeedbackControl_eq_feedbackLinearizingInput, hzt_eq, hΦinv_left (x t) hxtU₀]
  have hH_diff : ∀ i : Fin nx, DifferentiableAt ℝ (Dynamics.iteratedLieDeriv f i.1 h) (x t) :=
    (Dynamics.differentiableAt_normalForm_of_diffeomorph hm1 Φprod hΦprod hxtU₀).2
  constructor
  · intro hx_deriv
    rw [hu_eq] at hx_deriv
    have hnf := Dynamics.hasDerivAt_normalForm_feedbackLinearizing
      (hr.mono hU₀U) hxtU₀ hx_deriv hH_diff
    have hev : z =ᶠ[𝓝 t] fun τ ↦ Dynamics.normalOutputCoord f h nx (x τ) :=
      Filter.eventuallyEq_of_mem hs hz_eq
    rw [← hzt_eq] at hnf
    exact hnf.congr_of_eventuallyEq hev
  · intro hz_deriv
    have hVprod : ∀ τ ∈ s, ((0 : Fin 0 → ℝ), z τ) ∈ Vprod := fun τ hτ ↦ by
      change z τ ∈ V₀
      rw [hz_eq τ hτ, ← hΦ (x τ) (hxU₀ τ hτ)]
      exact (Φ ⟨x τ, hxU₀ τ hτ⟩).2
    have hx_pull : ∀ (τ : ℝ) (hτ : τ ∈ s),
        x τ = (Φprod.symm ⟨((0 : Fin 0 → ℝ), z τ), hVprod τ hτ⟩).1 := by
      intro τ hτ
      have hsymm_val :
          (Φprod.symm ⟨((0 : Fin 0 → ℝ), z τ), hVprod τ hτ⟩).1 = Φinv (z τ) := rfl
      rw [hsymm_val, hz_eq τ hτ, hΦinv_left (x τ) (hxU₀ τ hτ)]
    have hη :
        HasDerivAt (fun _ : ℝ ↦ (0 : Fin 0 → ℝ))
          (Dynamics.lieDeriv f (fun _ ↦ (0 : Fin 0 → ℝ)) (x t) +
            sisoFeedbackControl f g h Φinv (z t) (uTilde t) •
              Dynamics.lieDeriv g (fun _ ↦ (0 : Fin 0 → ℝ)) (x t)) t := by
      simpa using hasDerivAt_const t (0 : Fin 0 → ℝ)
    have hz_nf :
        HasDerivAt z
          (Matrix.brunovskyA nx *ᵥ z t +
            (Dynamics.iteratedLieDeriv f nx h (x t) +
              sisoFeedbackControl f g h Φinv (z t) (uTilde t) *
                Dynamics.lieDeriv g (Dynamics.iteratedLieDeriv f (nx - 1) h) (x t)) •
              Matrix.brunovskyB nx) t := by
      rw [hu_eq, Dynamics.feedbackLinearizingInput_identity
        ((hr.mono hU₀U).decoupling_ne_zero hxtU₀)]
      exact hz_deriv
    exact Dynamics.hasDerivAt_of_normalForm_diffeomorph
      hm1 Φprod (hr.mono hU₀U) hΦprod hs hVprod hx_pull hη hz_nf

/-- Drift vector field of the SISO nonlinear mass-spring system (Section 5.1 of
`arXiv:2211.14595v1`): $f(x_0, x_1) = (x_1,\, -\frac{k_2}{m} x_0^3 - \frac{k_1}{m} x_1)$. -/
noncomputable def massSpringDrift (m k₁ k₂ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 1, -(k₂ / m) * x 0 ^ 3 - (k₁ / m) * x 1]

/-- Definitional unfolding of `Papers.arxiv_2211_14595.massSpringDrift`. -/
theorem massSpringDrift_def (m k₁ k₂ : ℝ) :
    massSpringDrift m k₁ k₂ = fun x : Fin 2 → ℝ ↦ ![x 1, -(k₂ / m) * x 0 ^ 3 - (k₁ / m) * x 1] :=
  rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2211_14595.massSpringDrift`. -/
@[simp, grind =]
theorem massSpringDrift_apply (m k₁ k₂ : ℝ) (x : Fin 2 → ℝ) :
    massSpringDrift m k₁ k₂ x = ![x 1, -(k₂ / m) * x 0 ^ 3 - (k₁ / m) * x 1] := rfl

/-- Input vector field of the SISO nonlinear mass-spring system: $g(x) = (0, 1/m)$. -/
noncomputable def massSpringInput (m : ℝ) (_ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![0, 1 / m]

/-- Definitional unfolding of `Papers.arxiv_2211_14595.massSpringInput`. -/
theorem massSpringInput_def (m : ℝ) :
    massSpringInput m = fun _ : Fin 2 → ℝ ↦ ![0, 1 / m] := rfl

/-- Pointwise evaluation of `Papers.arxiv_2211_14595.massSpringInput`. -/
@[simp, grind =]
theorem massSpringInput_apply (m : ℝ) (x : Fin 2 → ℝ) :
    massSpringInput m x = ![0, 1 / m] := rfl

/-- Output map of the SISO nonlinear mass-spring system: $h(x) = x_0$. -/
def massSpringOutput (x : Fin 2 → ℝ) : ℝ := x 0

/-- Definitional unfolding of `Papers.arxiv_2211_14595.massSpringOutput`. -/
theorem massSpringOutput_def :
    massSpringOutput = fun x : Fin 2 → ℝ ↦ x 0 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2211_14595.massSpringOutput`. -/
@[simp, grind =]
theorem massSpringOutput_apply (x : Fin 2 → ℝ) :
    massSpringOutput x = x 0 := rfl

private lemma massSpring_iteratedLieDeriv_one (m k₁ k₂ : ℝ) :
    Dynamics.iteratedLieDeriv (massSpringDrift m k₁ k₂) 1 massSpringOutput =
      fun x : Fin 2 → ℝ ↦ x 1 := by
  ext x
  rw [Dynamics.iteratedLieDeriv_one, massSpringOutput_def, Dynamics.lieDeriv_apply,
    massSpringDrift_apply, Matrix.cons_val_zero]

/-- For nonzero mass `m ≠ 0`, the nonlinear mass-spring system has global relative degree `2` on
`Set.univ`. -/
theorem massSpring_relDegTwo {m : ℝ} (hm : m ≠ 0) (k₁ k₂ : ℝ) :
    Dynamics.HasNonlinearRelativeDegreeOn
      (massSpringDrift m k₁ k₂) (massSpringInput m) massSpringOutput Set.univ 2 := by
  refine ⟨by norm_num, fun k hk x _ ↦ ?_, fun x _ ↦ ?_⟩
  · have hk0 : k = 0 := by omega
    subst hk0
    rw [Dynamics.iteratedLieDeriv_zero, massSpringOutput_def, Dynamics.lieDeriv_apply,
      massSpringInput_apply, Matrix.cons_val_zero]
  · rw [show (2 - 1 : ℕ) = 1 by rfl, massSpring_iteratedLieDeriv_one,
      Dynamics.lieDeriv_apply, massSpringInput_apply, Matrix.cons_val_one]
    exact one_div_ne_zero hm

/-- Non-vacuity witness instantiating `siso_fullRelativeDegree_brunovsky_normalForm` on the
nonlinear mass-spring plant (`massSpringDrift`, `massSpringInput`, `massSpringOutput`) with nonzero
mass `m ≠ 0`, verifying `sisoNormalAlpha`, `sisoNormalBeta`, and `sisoFeedbackControl`. -/
theorem massSpring_feedbackLinearization_witness {m : ℝ} (hm : m ≠ 0) (k₁ k₂ : ℝ) :
    ∃ (U₀ : TopologicalSpace.Opens (Fin 2 → ℝ))
      (V₀ : TopologicalSpace.Opens (Fin 2 → ℝ))
      (Φ : U₀ ≃ₘ^(1 : ℕ∞ω)⟮𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, Fin 2 → ℝ)⟯ V₀)
      (Φinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      (0 : Fin 2 → ℝ) ∈ U₀ ∧
        (∀ hx₀ : (0 : Fin 2 → ℝ) ∈ U₀, (Φ ⟨0, hx₀⟩).1 = 0) ∧
        (∀ z ∈ V₀,
          sisoNormalAlpha (massSpringDrift m k₁ k₂) massSpringOutput Φinv z =
            -(k₂ / m) * z 0 ^ 3 - (k₁ / m) * z 1 ∧
          sisoNormalBeta (massSpringDrift m k₁ k₂) (massSpringInput m)
            massSpringOutput Φinv z = 1 / m ∧
          ∀ uTilde : ℝ,
            sisoFeedbackControl (massSpringDrift m k₁ k₂) (massSpringInput m)
              massSpringOutput Φinv z uTilde =
              m * uTilde + k₂ * z 0 ^ 3 + k₁ * z 1) := by
  have hf_cd : ContDiffOn ℝ ⊤ (massSpringDrift m k₁ k₂) Set.univ := by
    rw [massSpringDrift_def, contDiffOn_pi]
    intro i
    fin_cases i
    · exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).contDiffOn
    · exact ((contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 3)).sub
        (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1))).contDiffOn
  have hg_cd : ContDiffOn ℝ ⊤ (massSpringInput m) Set.univ := by
    rw [massSpringInput_def]
    exact contDiff_const.contDiffOn
  have hh_cd : ContDiffOn ℝ ⊤ massSpringOutput Set.univ := by
    rw [massSpringOutput_def]
    exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).contDiffOn
  obtain ⟨U₀, V₀, Φ, Φinv, hx₀U₀, _, hU₀, hV₀, _⟩ :=
    siso_fullRelativeDegree_brunovsky_normalForm (m := 1) le_rfl isOpen_univ
      (massSpring_relDegTwo hm k₁ k₂) hf_cd hg_cd hh_cd
      (fun _ ↦ le_top) (fun _ ↦ le_top) le_top (Set.mem_univ (0 : Fin 2 → ℝ))
  have hΦ0 : ∀ hx₀ : (0 : Fin 2 → ℝ) ∈ U₀, (Φ ⟨0, hx₀⟩).1 = 0 := by
    intro hx₀
    rw [(hU₀ 0 hx₀).1]
    ext i
    fin_cases i
    · rfl
    · change Dynamics.iteratedLieDeriv (massSpringDrift m k₁ k₂) 1 massSpringOutput 0 = 0
      rw [massSpring_iteratedLieDeriv_one]; rfl
  refine ⟨U₀, V₀, Φ, Φinv, hx₀U₀, hΦ0, fun z hz ↦ ?_⟩
  obtain ⟨_, hcoord⟩ := hV₀ z hz
  have hz0 : Φinv z 0 = z 0 := by simpa [Dynamics.normalOutputCoord_def] using congrFun hcoord 0
  have hz1 : Φinv z 1 = z 1 := by
    have h1 := congrFun hcoord 1
    rw [Dynamics.normalOutputCoord_def] at h1
    simp only [Fin.val_one] at h1
    rwa [massSpring_iteratedLieDeriv_one] at h1
  have hα :
      sisoNormalAlpha (massSpringDrift m k₁ k₂) massSpringOutput Φinv z =
        -(k₂ / m) * z 0 ^ 3 - (k₁ / m) * z 1 := by
    rw [sisoNormalAlpha_apply]
    change Dynamics.lieDeriv (massSpringDrift m k₁ k₂)
      (Dynamics.iteratedLieDeriv (massSpringDrift m k₁ k₂) 1 massSpringOutput) (Φinv z) = _
    rw [massSpring_iteratedLieDeriv_one, Dynamics.lieDeriv_apply, massSpringDrift_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, hz0, hz1]
  have hβ :
      sisoNormalBeta (massSpringDrift m k₁ k₂) (massSpringInput m)
        massSpringOutput Φinv z = 1 / m := by
    rw [sisoNormalBeta_apply, show (2 - 1 : ℕ) = 1 by rfl, massSpring_iteratedLieDeriv_one,
      Dynamics.lieDeriv_apply, massSpringInput_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  refine ⟨hα, hβ, fun uTilde ↦ ?_⟩
  rw [sisoFeedbackControl_apply, hα, hβ, one_div, inv_inv]
  field_simp [hm]
  ring

end SisoBrunovskyNormalForm

/-! ### 4.1.2 Discrete-Time Feedback-Linearized Rollout & Polytopic Input Approximation -/

section DiscreteFeedbackLinearization

/-- Discrete-time disturbed feedback-linearized state rollout
$z_{k+1} = A z_k + B \tilde{u}_k + D w_k$ from initial state `z0`. -/
def discreteFeedbackLinearizedRollout {nx nu nw : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (z0 : Fin nx → ℝ)
    (uTilde : ℕ → Fin nu → ℝ) (w : ℕ → Fin nw → ℝ) : ℕ → Fin nx → ℝ :=
  Dynamics.stateRollout (fun k z v ↦ A *ᵥ z + B *ᵥ v + D *ᵥ w k) z0 uTilde

/-- Definitional unfolding of `Papers.arxiv_2211_14595.discreteFeedbackLinearizedRollout`. -/
theorem discreteFeedbackLinearizedRollout_def {nx nu nw : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (z0 : Fin nx → ℝ)
    (uTilde : ℕ → Fin nu → ℝ) (w : ℕ → Fin nw → ℝ) :
    discreteFeedbackLinearizedRollout A B D z0 uTilde w =
      Dynamics.stateRollout (fun k z v ↦ A *ᵥ z + B *ᵥ v + D *ᵥ w k) z0 uTilde := rfl

/-- Stepwise evaluation of `Papers.arxiv_2211_14595.discreteFeedbackLinearizedRollout`. -/
@[simp, grind =]
theorem discreteFeedbackLinearizedRollout_apply {nx nu nw : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (z0 : Fin nx → ℝ)
    (uTilde : ℕ → Fin nu → ℝ) (w : ℕ → Fin nw → ℝ) (k : ℕ) :
    discreteFeedbackLinearizedRollout A B D z0 uTilde w k =
      Dynamics.stateRollout (fun j z v ↦ A *ᵥ z + B *ᵥ v + D *ᵥ w j) z0 uTilde k := rfl

/-- Initial state of `Papers.arxiv_2211_14595.discreteFeedbackLinearizedRollout`. -/
theorem discreteFeedbackLinearizedRollout_zero {nx nu nw : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (z0 : Fin nx → ℝ)
    (uTilde : ℕ → Fin nu → ℝ) (w : ℕ → Fin nw → ℝ) :
    discreteFeedbackLinearizedRollout A B D z0 uTilde w 0 = z0 :=
  Dynamics.stateRollout_zero _ z0 uTilde

/-- One-step transition of `Papers.arxiv_2211_14595.discreteFeedbackLinearizedRollout`. -/
theorem discreteFeedbackLinearizedRollout_succ {nx nu nw : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (z0 : Fin nx → ℝ)
    (uTilde : ℕ → Fin nu → ℝ) (w : ℕ → Fin nw → ℝ) (k : ℕ) :
    discreteFeedbackLinearizedRollout A B D z0 uTilde w (k + 1) =
      A *ᵥ discreteFeedbackLinearizedRollout A B D z0 uTilde w k +
        B *ᵥ uTilde k + D *ᵥ w k :=
  Dynamics.stateRollout_succ _ z0 uTilde k

/-- Under zero disturbance (`w = 0`), `discreteFeedbackLinearizedRollout` coincides with the linear
control trajectory `Matrix.controlTrajectory A B z0 uTilde`. -/
theorem discreteFeedbackLinearizedRollout_zero_disturbance {nx nu nw : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (z0 : Fin nx → ℝ)
    (uTilde : ℕ → Fin nu → ℝ) :
    discreteFeedbackLinearizedRollout A B D z0 uTilde 0 =
      Matrix.controlTrajectory A B z0 uTilde := by
  rw [discreteFeedbackLinearizedRollout_def]
  have hfun :
      (fun (k : ℕ) (z : Fin nx → ℝ) (v : Fin nu → ℝ) ↦
        A *ᵥ z + B *ᵥ v + D *ᵥ (0 : ℕ → Fin nw → ℝ) k) =
        fun _ z v ↦ A *ᵥ z + B *ᵥ v := by
    ext k z v i
    simp
  rw [hfun, Dynamics.stateRollout_linear_eq_controlTrajectory]

/-- Soundness of inner polytopic input approximation (Remark 1): if
`Matrix.matrixPolyhedron Gtilde gtilde` is contained in
`{v | feedbackMap v ∈ Matrix.matrixPolyhedron G g}`, then every
`v ∈ Matrix.matrixPolyhedron Gtilde gtilde` satisfies `G *ᵥ feedbackMap v ≤ g`. -/
theorem inner_polytopic_input_approx_sound {l ltilde nu nutilde : Type*}
    [Fintype nu] [Fintype nutilde]
    {Gtilde : Matrix ltilde nutilde ℝ} {gtilde : ltilde → ℝ}
    {G : Matrix l nu ℝ} {g : l → ℝ} {feedbackMap : (nutilde → ℝ) → (nu → ℝ)}
    (hSub : Matrix.matrixPolyhedron Gtilde gtilde ⊆
      {v | feedbackMap v ∈ Matrix.matrixPolyhedron G g})
    {v : nutilde → ℝ} (hv : v ∈ Matrix.matrixPolyhedron Gtilde gtilde) :
    G *ᵥ feedbackMap v ≤ g :=
  (Matrix.mem_matrixPolyhedron_iff).mp (hSub hv)

end DiscreteFeedbackLinearization

end Papers.arxiv_2211_14595
