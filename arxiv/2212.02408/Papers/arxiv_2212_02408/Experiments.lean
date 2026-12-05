module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongping Li, Xiuying Zhang, Hongjiong Tian,
   "A low-rank algorithm for solving Lyapunov operator $\varphi$-functions within the
   matrix-valued exponential integrators", arXiv:2212.02408, https://arxiv.org/abs/2212.02408.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02408.LowRankLDLT
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D
public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialRosenbrock.OrderConditions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Matrix Differential Equations, Exponential Integrators, and Numerical Experiments

This module formalizes the variation-of-constants formula and exponential Euler scheme for
matrix differential equations (`\label{1.1}`, `\label{1.1a}`, `\label{1.1b}`), together with the
relative Frobenius error (`\label{5.1}`) and the two numerical experiment formulations of Section 4
of `arXiv:2212.02408`:

1. **Differential Lyapunov Equation (`\label{exa1}`, `\label{5.1a}`)**:
   the 2D finite-difference Dirichlet heat-equation operator `heatDirichlet2DMatrix`, its
   Kronecker-sum identity, symmetry and negative definiteness, the exact $\varphi_1$ solution
   trajectory `dleExactSol`, and the low-rank $LDL^T$ exponential Euler factorization
   `dleExpEulerLDLT` built via Algorithm 3 (`phiLyapLDL`).
2. **Differential Riccati Equation (`\label{exa2}`, `\label{5.2}`)**:
   the quadratic Riccati right-hand side `dreRHS`, its Fréchet linearization
   `lyapunovCLM (A - X * B * Bᵀ)` at symmetric states `X`, the stiff order-3 tableau
   `exprb32Tableau` (`exprb3`), and explicit $\varphi_1$/$\varphi_3$ step reductions of
   `rosenbrockEulerTableau` (`exprb2`) and `exprb32Tableau` (`exprb3`).

## Source correspondence

- `arXiv:2212.02408v2`, Section 1 (`\label{sec:1}`): Equations `\label{1.1}`, `\label{1.1a}`,
  `\label{1.1b}`.
- `arXiv:2212.02408v2`, Section 4: Equation `\label{5.1}`, Example 2 (`\label{exa1}`,
  `\label{5.2c}`), and Example 3 (`\label{exa2}`, `\label{5.2}`).
-/

public section

namespace Papers.arxiv_2212_02408

open scoped Matrix Kronecker
open MeasureTheory NumericalAnalysis

section MatrixODE

private lemma continuous_matrixEuclideanEquiv (n : Type*) [Finite n] :
    Continuous (matrixEuclideanEquiv n) := by
  let _ : Fintype n := Fintype.ofFinite n
  exact (matrixEuclideanEquiv n).toLinearMap.continuous_of_finiteDimensional

variable {n : Type*} [Fintype n]

/-- Classical solution predicate on a set `s : Set ℝ` for the matrix differential equation
$X'(t) = A X(t) + X(t) A^T + N(t, X(t))$ (`\label{1.1}`), formulated in the Frobenius Euclidean
space `EuclideanSpace ℝ (n × n)`. -/
@[expose]
def IsMatrixODEOn (A : Matrix n n ℝ) (N : ℝ → Matrix n n ℝ → Matrix n n ℝ)
    (X : ℝ → Matrix n n ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt (fun r ↦ matrixEuclideanEquiv n (X r))
    (lyapunovCLM A (matrixEuclideanEquiv n (X t)) +
      matrixEuclideanEquiv n (N t (X t))) t

/-- Global classical solution predicate for the matrix differential equation
$X'(t) = A X(t) + X(t) A^T + N(t, X(t))$ (`\label{1.1}`). -/
@[expose]
def IsMatrixODE (A : Matrix n n ℝ) (N : ℝ → Matrix n n ℝ → Matrix n n ℝ)
    (X : ℝ → Matrix n n ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt (fun r ↦ matrixEuclideanEquiv n (X r))
    (lyapunovCLM A (matrixEuclideanEquiv n (X t)) +
      matrixEuclideanEquiv n (N t (X t))) t

theorem isMatrixODEOn_def (A : Matrix n n ℝ) (N : ℝ → Matrix n n ℝ → Matrix n n ℝ)
    (X : ℝ → Matrix n n ℝ) (s : Set ℝ) :
    IsMatrixODEOn A N X s =
      ∀ t ∈ s, HasDerivAt (fun r ↦ matrixEuclideanEquiv n (X r))
        (lyapunovCLM A (matrixEuclideanEquiv n (X t)) +
          matrixEuclideanEquiv n (N t (X t))) t := rfl

theorem isMatrixODE_def (A : Matrix n n ℝ) (N : ℝ → Matrix n n ℝ → Matrix n n ℝ)
    (X : ℝ → Matrix n n ℝ) :
    IsMatrixODE A N X =
      ∀ t : ℝ, HasDerivAt (fun r ↦ matrixEuclideanEquiv n (X r))
        (lyapunovCLM A (matrixEuclideanEquiv n (X t)) +
          matrixEuclideanEquiv n (N t (X t))) t := rfl

@[simp]
theorem isMatrixODEOn_iff {A : Matrix n n ℝ} {N : ℝ → Matrix n n ℝ → Matrix n n ℝ}
    {X : ℝ → Matrix n n ℝ} {s : Set ℝ} :
    IsMatrixODEOn A N X s ↔
      ∀ t ∈ s, HasDerivAt (fun r ↦ matrixEuclideanEquiv n (X r))
        (lyapunovCLM A (matrixEuclideanEquiv n (X t)) +
          matrixEuclideanEquiv n (N t (X t))) t := Iff.rfl

@[simp]
theorem isMatrixODE_iff {A : Matrix n n ℝ} {N : ℝ → Matrix n n ℝ → Matrix n n ℝ}
    {X : ℝ → Matrix n n ℝ} :
    IsMatrixODE A N X ↔
      ∀ t : ℝ, HasDerivAt (fun r ↦ matrixEuclideanEquiv n (X r))
        (lyapunovCLM A (matrixEuclideanEquiv n (X t)) +
          matrixEuclideanEquiv n (N t (X t))) t := Iff.rfl

theorem IsMatrixODE.isMatrixODEOn {A : Matrix n n ℝ} {N : ℝ → Matrix n n ℝ → Matrix n n ℝ}
    {X : ℝ → Matrix n n ℝ} (hX : IsMatrixODE A N X) (s : Set ℝ) :
    IsMatrixODEOn A N X s :=
  fun t _ ↦ hX t

private lemma mem_Icc_sub_div_of_mem_uIcc {tₙ h s : ℝ} (hh : h ≠ 0)
    (hs : s ∈ Set.uIcc tₙ (tₙ + h)) :
    (s - tₙ) / h ∈ Set.Icc (0 : ℝ) 1 := by
  rcases lt_or_gt_of_ne hh with hneg | hpos
  · rw [Set.uIcc_of_ge (by linarith)] at hs
    refine ⟨div_nonneg_of_nonpos (by linarith [hs.2]) hneg.le, ?_⟩
    rw [div_le_iff_of_neg hneg]
    linarith [hs.1]
  · rw [Set.uIcc_of_le (by linarith)] at hs
    refine ⟨div_nonneg (by linarith [hs.1]) hpos.le, ?_⟩
    rw [div_le_one hpos]
    linarith [hs.2]

/-- Variation-of-constants (Duhamel) formula (`\label{1.1a}`) on `[tₙ, tₙ + h]` for a classical
solution of $X'(t) = A X(t) + X(t) A^T + N(t, X(t))$:
$X(t_n + h) = e^{h \mathcal{L}_A}[X(t_n)] +
  h \int_0^1 e^{(1 - \tau) h \mathcal{L}_A}[N(t_n + \tau h, X(t_n + \tau h))]\,d\tau$. -/
theorem duhamel_of_isMatrixODEOn {A : Matrix n n ℝ} {N : ℝ → Matrix n n ℝ → Matrix n n ℝ}
    {X : ℝ → Matrix n n ℝ} {tₙ h : ℝ}
    (hX : IsMatrixODEOn A N X (Set.uIcc tₙ (tₙ + h)))
    (hN : ContinuousOn (fun τ : ℝ ↦ N (tₙ + τ * h) (X (tₙ + τ * h))) (Set.Icc 0 1)) :
    matrixEuclideanEquiv n (X (tₙ + h)) =
      NormedSpace.exp (h • lyapunovCLM A) (matrixEuclideanEquiv n (X tₙ)) +
        h • ∫ τ in (0 : ℝ)..1,
          NormedSpace.exp (((1 - τ) * h) • lyapunovCLM A)
            (matrixEuclideanEquiv n (N (tₙ + τ * h) (X (tₙ + τ * h)))) := by
  by_cases hh : h = 0
  · subst hh
    simp
  · let L : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n) := lyapunovCLM A
    let x : ℝ → EuclideanSpace ℝ (n × n) := fun s ↦ matrixEuclideanEquiv n (X s)
    let g : ℝ → EuclideanSpace ℝ (n × n) := fun s ↦ matrixEuclideanEquiv n (N s (X s))
    let F : ℝ → EuclideanSpace ℝ (n × n) := fun s ↦ NormedSpace.exp ((tₙ + h - s) • L) (x s)
    let f : ℝ → EuclideanSpace ℝ (n × n) := fun s ↦ NormedSpace.exp ((tₙ + h - s) • L) (g s)
    have hF_deriv : ∀ s ∈ Set.uIcc tₙ (tₙ + h), HasDerivAt F (f s) s := by
      intro s hs
      have hlin : HasDerivAt (fun r : ℝ ↦ tₙ + h - r) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub (tₙ + h)
      have hexp : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((tₙ + h - r) • L))
          (-(L * NormedSpace.exp ((tₙ + h - s) • L))) s := by
        simpa [Function.comp_def] using
          (hasDerivAt_exp_smul_const' L (tₙ + h - s)).scomp s hlin
      refine (hexp.clm_apply (hX s hs)).congr_deriv ?_
      have hcomm : L * NormedSpace.exp ((tₙ + h - s) • L) =
          NormedSpace.exp ((tₙ + h - s) • L) * L :=
        ((Commute.refl L).smul_right (tₙ + h - s)).exp_right
      have hcomm_apply : L (NormedSpace.exp ((tₙ + h - s) • L) (x s)) =
          NormedSpace.exp ((tₙ + h - s) • L) (L (x s)) := by
        simpa only [mul_apply_eq_comp] using
          congrArg (fun T : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n) ↦ T (x s)) hcomm
      dsimp only [f]
      rw [neg_apply, mul_apply_eq_comp, hcomm_apply, map_add]
      abel
    have hf_cont : ContinuousOn f (Set.uIcc tₙ (tₙ + h)) := by
      have hexp_cont : Continuous fun s : ℝ ↦ NormedSpace.exp ((tₙ + h - s) • L) :=
        (differentiable_exp_smul_const ℝ L).continuous.comp
          (continuous_const.sub continuous_id)
      have hparam_cont : Continuous fun s : ℝ ↦ (s - tₙ) / h :=
        (continuous_id.sub continuous_const).div_const h
      have hg_cont : ContinuousOn g (Set.uIcc tₙ (tₙ + h)) := by
        have hrew : Set.EqOn g
            (fun s : ℝ ↦ matrixEuclideanEquiv n
              (N (tₙ + ((s - tₙ) / h) * h) (X (tₙ + ((s - tₙ) / h) * h))))
            (Set.uIcc tₙ (tₙ + h)) := by
          intro s _
          dsimp only [g]
          rw [div_mul_cancel₀ _ hh, add_sub_cancel]
        exact ((continuous_matrixEuclideanEquiv n).comp_continuousOn
          (hN.comp hparam_cont.continuousOn
            (fun s hs ↦ mem_Icc_sub_div_of_mem_uIcc hh hs))).congr hrew
      exact hexp_cont.continuousOn.clm_apply hg_cont
    have hf_int : IntervalIntegrable f volume tₙ (tₙ + h) :=
      hf_cont.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hf_int
    have hcomp := intervalIntegral.integral_comp_mul_add
      (fun s : ℝ ↦ f s) (a := (0 : ℝ)) (b := (1 : ℝ)) hh tₙ
    simp only [mul_zero, zero_add, mul_one, add_comm h tₙ] at hcomp
    have hmul : h • ∫ τ in (0 : ℝ)..1, f (h * τ + tₙ) = F (tₙ + h) - F tₙ := by
      rw [hcomp, ← hftc, smul_smul, mul_inv_cancel₀ hh, one_smul]
    have hF_end : F (tₙ + h) = x (tₙ + h) := by
      dsimp only [F]
      rw [sub_self, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
    have hF_start : F tₙ = NormedSpace.exp (h • L) (x tₙ) := by
      dsimp only [F]
      rw [add_sub_cancel_left]
    rw [hF_end, hF_start] at hmul
    have hint_rew :
        (∫ τ in (0 : ℝ)..1, f (h * τ + tₙ)) =
          ∫ τ in (0 : ℝ)..1,
            NormedSpace.exp (((1 - τ) * h) • lyapunovCLM A)
              (matrixEuclideanEquiv n (N (tₙ + τ * h) (X (tₙ + τ * h)))) := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      dsimp only [f, g, L]
      rw [show tₙ + h - (h * τ + tₙ) = (1 - τ) * h by ring,
        show h * τ + tₙ = tₙ + τ * h by ring]
    rw [hint_rew] at hmul
    exact eq_add_of_sub_eq' hmul.symm

/-- Global-solution specialization of the variation-of-constants formula (`\label{1.1a}`). -/
theorem IsMatrixODE.duhamel_step {A : Matrix n n ℝ} {N : ℝ → Matrix n n ℝ → Matrix n n ℝ}
    {X : ℝ → Matrix n n ℝ} (hX : IsMatrixODE A N X) (tₙ h : ℝ)
    (hN : Continuous fun τ : ℝ ↦ N (tₙ + τ * h) (X (tₙ + τ * h))) :
    matrixEuclideanEquiv n (X (tₙ + h)) =
      NormedSpace.exp (h • lyapunovCLM A) (matrixEuclideanEquiv n (X tₙ)) +
        h • ∫ τ in (0 : ℝ)..1,
          NormedSpace.exp (((1 - τ) * h) • lyapunovCLM A)
            (matrixEuclideanEquiv n (N (tₙ + τ * h) (X (tₙ + τ * h)))) :=
  duhamel_of_isMatrixODEOn (hX.isMatrixODEOn _) hN.continuousOn

/-- Matrix-valued exponential Euler step (`\label{1.1b}`):
$X_{n+1} = e^{h \mathcal{L}_A}[X_n] + h \varphi_1(h \mathcal{L}_A)[N(t_n, X_n)]$. -/
@[expose]
noncomputable def expEulerStep (A : Matrix n n ℝ) (N : ℝ → Matrix n n ℝ → Matrix n n ℝ)
    (t h : ℝ) (X : Matrix n n ℝ) : Matrix n n ℝ :=
  lyapunovPhiApply 0 (h • A) X + h • lyapunovPhiApply 1 (h • A) (N t X)

theorem expEulerStep_def (A : Matrix n n ℝ) (N : ℝ → Matrix n n ℝ → Matrix n n ℝ)
    (t h : ℝ) (X : Matrix n n ℝ) :
    expEulerStep A N t h X =
      lyapunovPhiApply 0 (h • A) X + h • lyapunovPhiApply 1 (h • A) (N t X) := rfl

@[simp]
theorem expEulerStep_zero_step (A : Matrix n n ℝ) (N : ℝ → Matrix n n ℝ → Matrix n n ℝ)
    (t : ℝ) (X : Matrix n n ℝ) :
    expEulerStep A N t 0 X = X := by
  apply (matrixEuclideanEquiv n).injective
  simp [expEulerStep_def, lyapunovPhiApply_def, lyapunovPhi_def]

/-- Exact solution trajectory of the inhomogeneous linear matrix differential equation
$X'(t) = A X(t) + X(t) A^T + Q$ with initial value $X(t_0) = X_0$. -/
@[expose]
noncomputable def linearMDEExactSol (A X₀ Q : Matrix n n ℝ) (t₀ t : ℝ) : Matrix n n ℝ :=
  lyapunovPhiApply 0 ((t - t₀) • A) X₀ + (t - t₀) • lyapunovPhiApply 1 ((t - t₀) • A) Q

theorem linearMDEExactSol_def (A X₀ Q : Matrix n n ℝ) (t₀ t : ℝ) :
    linearMDEExactSol A X₀ Q t₀ t =
      lyapunovPhiApply 0 ((t - t₀) • A) X₀ +
        (t - t₀) • lyapunovPhiApply 1 ((t - t₀) • A) Q := rfl

@[simp]
theorem linearMDEExactSol_self (A X₀ Q : Matrix n n ℝ) (t₀ : ℝ) :
    linearMDEExactSol A X₀ Q t₀ t₀ = X₀ := by
  apply (matrixEuclideanEquiv n).injective
  simp [linearMDEExactSol_def, lyapunovPhiApply_def, lyapunovPhi_def]

/-- `linearMDEExactSol A X₀ Q t₀` solves the constant-inhomogeneity MDE
$X'(t) = A X(t) + X(t) A^T + Q$ globally. -/
theorem isMatrixODE_linearMDEExactSol (A X₀ Q : Matrix n n ℝ) (t₀ : ℝ) :
    IsMatrixODE A (fun _ _ ↦ Q) (linearMDEExactSol A X₀ Q t₀) := by
  intro t
  have hvec : ∀ s : ℝ,
      matrixEuclideanEquiv n (linearMDEExactSol A X₀ Q t₀ s) =
        NormedSpace.exp ((s - t₀) • lyapunovCLM A) (matrixEuclideanEquiv n X₀) +
          (s - t₀) • phiSeries 1 ((s - t₀) • lyapunovCLM A) (matrixEuclideanEquiv n Q) := by
    intro s
    simp only [linearMDEExactSol_def, lyapunovPhiApply_def, lyapunovPhi_def, lyapunovCLM_smul,
      phiSeries_zero, map_add, map_smul, LinearEquiv.apply_symm_apply]
  have heq : (fun s : ℝ ↦ matrixEuclideanEquiv n (linearMDEExactSol A X₀ Q t₀ s)) =
      fun s : ℝ ↦ NormedSpace.exp ((s - t₀) • lyapunovCLM A) (matrixEuclideanEquiv n X₀) +
        (s - t₀) • phiSeries 1 ((s - t₀) • lyapunovCLM A) (matrixEuclideanEquiv n Q) :=
    funext hvec
  rw [heq, hvec t]
  exact hasDerivAt_linearMDE A X₀ Q t₀ t

/-- Exactness of the exponential Euler scheme (`\label{1.1b}`) for constant inhomogeneity
$N(s, Y) \equiv Q$: `expEulerStep` reproduces `linearMDEExactSol A X Q t (t + h)`. -/
theorem expEulerStep_eq_exact_of_const
    {A Q : Matrix n n ℝ} {N : ℝ → Matrix n n ℝ → Matrix n n ℝ}
    (hN : ∀ s Y, N s Y = Q) (t h : ℝ) (X : Matrix n n ℝ) :
    expEulerStep A N t h X = linearMDEExactSol A X Q t (t + h) := by
  simp [expEulerStep_def, linearMDEExactSol_def, hN]

theorem expEulerStep_eq_linearMDEExactSol_of_const
    {A Q : Matrix n n ℝ} {N : ℝ → Matrix n n ℝ → Matrix n n ℝ}
    (hN : ∀ s Y, N s Y = Q) (t h : ℝ) (X : Matrix n n ℝ) :
    expEulerStep A N t h X = linearMDEExactSol A X Q t (t + h) :=
  expEulerStep_eq_exact_of_const hN t h X

end MatrixODE

section Experiment1

/-- Relative Frobenius error $\frac{\|Y - \widehat{Y}\|_F}{\|Y\|_F}$ from Equation `\label{5.1}`. -/
@[expose]
noncomputable def relFrobeniusError {n : Type*} [Fintype n]
    (Y Yhat : Matrix n n ℝ) : ℝ :=
  ‖matrixEuclideanEquiv n (Y - Yhat)‖ / ‖matrixEuclideanEquiv n Y‖

theorem relFrobeniusError_def {n : Type*} [Fintype n] (Y Yhat : Matrix n n ℝ) :
    relFrobeniusError Y Yhat =
      ‖matrixEuclideanEquiv n (Y - Yhat)‖ / ‖matrixEuclideanEquiv n Y‖ := rfl

theorem norm_matrixEuclideanEquiv_sq {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    ‖matrixEuclideanEquiv n M‖ ^ 2 = ∑ i : n, ∑ j : n, M i j ^ 2 := by
  rw [matrixEuclideanEquiv_apply, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

theorem relFrobeniusError_nonneg {n : Type*} [Fintype n] (Y Yhat : Matrix n n ℝ) :
    0 ≤ relFrobeniusError Y Yhat :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

@[simp]
theorem relFrobeniusError_self {n : Type*} [Fintype n] (Y : Matrix n n ℝ) :
    relFrobeniusError Y Y = 0 := by
  simp [relFrobeniusError_def]

/-- Two-dimensional five-point Dirichlet heat-equation discretization matrix
$A = -\alpha \Delta_h = \alpha (m + 1)^2 (I_m \otimes (-T_m) + (-T_m) \otimes I_m)$ on $(0, 1)^2$
with mesh size $h = 1 / (m + 1)$ from Experiment 1 (`\label{exa1}`). -/
@[expose]
noncomputable def heatDirichlet2DMatrix (α : ℝ) (m : ℕ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  -(α • NumericalAnalysis.dirichletLaplacian2DMatrix m m
    (1 / ((m : ℝ) + 1)) (1 / ((m : ℝ) + 1)))

theorem heatDirichlet2DMatrix_def (α : ℝ) (m : ℕ) :
    heatDirichlet2DMatrix α m =
      -(α • NumericalAnalysis.dirichletLaplacian2DMatrix m m
        (1 / ((m : ℝ) + 1)) (1 / ((m : ℝ) + 1))) := rfl

/-- Kronecker-sum representation of `heatDirichlet2DMatrix` (`\label{exa1}`). -/
theorem heatDirichlet2DMatrix_eq_kroneckerSum (α : ℝ) (m : ℕ) :
    heatDirichlet2DMatrix α m =
      α • (((m : ℝ) + 1) ^ 2 •
        Matrix.kroneckerSum (-Matrix.poissonTridiag m) (-Matrix.poissonTridiag m)) := by
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have h1d : Matrix.dirichletLaplacian1D m (1 / ((m : ℝ) + 1)) =
      ((m : ℝ) + 1) ^ 2 • Matrix.poissonTridiag m := by
    rw [Matrix.dirichletLaplacian1D_def]
    congr 1
    field_simp
  rw [heatDirichlet2DMatrix_def, dirichletLaplacian2DMatrix_def, h1d, Matrix.smul_kroneckerSum]
  ext p q
  simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.kroneckerSum_apply, smul_eq_mul]
  split_ifs <;> ring

theorem isSymm_heatDirichlet2DMatrix (α : ℝ) (m : ℕ) :
    (heatDirichlet2DMatrix α m).IsSymm := by
  rw [heatDirichlet2DMatrix_def]
  exact ((isSymm_dirichletLaplacian2DMatrix m m _ _).smul α).neg

theorem posDef_neg_heatDirichlet2DMatrix {α : ℝ} (hα : 0 < α) (m : ℕ) :
    (-heatDirichlet2DMatrix α m).PosDef := by
  have hh : 1 / ((m : ℝ) + 1) ≠ 0 := one_div_ne_zero (by positivity)
  rw [heatDirichlet2DMatrix_def, neg_neg]
  exact (posDef_dirichletLaplacian2DMatrix m m hh hh).smul hα

/-- Right-hand side $F(X) = A X + X A^T + B B^T$ of the differential Lyapunov equation
`\label{5.1a}`. -/
@[expose]
def dleRHS {n : Type*} [Fintype n] {rB : ℕ}
    (A : Matrix n n ℝ) (B : Matrix n (Fin rB) ℝ) (X : Matrix n n ℝ) : Matrix n n ℝ :=
  A * X + X * Aᵀ + B * Bᵀ

theorem dleRHS_def {n : Type*} [Fintype n] {rB : ℕ}
    (A : Matrix n n ℝ) (B : Matrix n (Fin rB) ℝ) (X : Matrix n n ℝ) :
    dleRHS A B X = A * X + X * Aᵀ + B * Bᵀ := rfl

/-- Exact solution $X(t) = e^{(t - t_0)\mathcal{L}_A}[L_0 L_0^T] +
(t - t_0)\varphi_1((t - t_0)\mathcal{L}_A)[B B^T]$ of the differential Lyapunov equation
`\label{5.1a}`. -/
@[expose]
noncomputable def dleExactSol {n : Type*} [Fintype n] {rB rL : ℕ}
    (A : Matrix n n ℝ) (B : Matrix n (Fin rB) ℝ) (L₀ : Matrix n (Fin rL) ℝ)
    (t₀ t : ℝ) : Matrix n n ℝ :=
  lyapunovPhiApply 0 ((t - t₀) • A) (L₀ * L₀ᵀ) +
    (t - t₀) • lyapunovPhiApply 1 ((t - t₀) • A) (B * Bᵀ)

theorem dleExactSol_def {n : Type*} [Fintype n] {rB rL : ℕ}
    (A : Matrix n n ℝ) (B : Matrix n (Fin rB) ℝ) (L₀ : Matrix n (Fin rL) ℝ)
    (t₀ t : ℝ) :
    dleExactSol A B L₀ t₀ t =
      lyapunovPhiApply 0 ((t - t₀) • A) (L₀ * L₀ᵀ) +
        (t - t₀) • lyapunovPhiApply 1 ((t - t₀) • A) (B * Bᵀ) := rfl

@[simp]
theorem dleExactSol_self {n : Type*} [Fintype n] {rB rL : ℕ}
    (A : Matrix n n ℝ) (B : Matrix n (Fin rB) ℝ) (L₀ : Matrix n (Fin rL) ℝ)
    (t₀ : ℝ) :
    dleExactSol A B L₀ t₀ t₀ = L₀ * L₀ᵀ :=
  linearMDEExactSol_self A (L₀ * L₀ᵀ) (B * Bᵀ) t₀

/-- `dleExactSol A B L₀ t₀` solves the differential Lyapunov equation `\label{5.1a}`:
$X'(t) = A X(t) + X(t) A^T + B B^T = F(X(t))$. -/
theorem hasDerivAt_dleExactSol {n : Type*} [Fintype n] {rB rL : ℕ}
    (A : Matrix n n ℝ) (B : Matrix n (Fin rB) ℝ) (L₀ : Matrix n (Fin rL) ℝ)
    (t₀ t : ℝ) :
    HasDerivAt (fun s ↦ matrixEuclideanEquiv n (dleExactSol A B L₀ t₀ s))
      (matrixEuclideanEquiv n (dleRHS A B (dleExactSol A B L₀ t₀ t))) t := by
  have hd := isMatrixODE_linearMDEExactSol A (L₀ * L₀ᵀ) (B * Bᵀ) t₀ t
  refine hd.congr_deriv ?_
  rw [lyapunovCLM_apply_equiv, ← map_add, dleRHS_def]
  rfl

/-- Exactness of `expEulerStep` (`\label{1.1b}`) on the differential Lyapunov equation
`\label{5.1a}`: when $N(s, Y) \equiv B B^T$, `expEulerStep` equals `dleExactSol` at `t + h`. -/
theorem expEulerStep_eq_dleExactSol_of_const {n : Type*} [Fintype n] {rB rL : ℕ}
    {A : Matrix n n ℝ} {B : Matrix n (Fin rB) ℝ} {N : ℝ → Matrix n n ℝ → Matrix n n ℝ}
    (hN : ∀ s Y, N s Y = B * Bᵀ) (L₀ : Matrix n (Fin rL) ℝ) (t h : ℝ) :
    expEulerStep A N t h (L₀ * L₀ᵀ) = dleExactSol A B L₀ t (t + h) :=
  expEulerStep_eq_linearMDEExactSol_of_const hN t h (L₀ * L₀ᵀ)

/-- Single-$\varphi_1$ exponential Euler representation of `dleExactSol` (Section 4, line 691):
$X(t) = L_0 L_0^T + (t - t_0) \varphi_1((t - t_0)\mathcal{L}_A)[F(L_0 L_0^T)]$. -/
theorem dleExactSol_eq_add_phi1_rhs {n : Type*} [Fintype n] {rB rL : ℕ}
    (A : Matrix n n ℝ) (B : Matrix n (Fin rB) ℝ) (L₀ : Matrix n (Fin rL) ℝ)
    (t₀ t : ℝ) :
    dleExactSol A B L₀ t₀ t =
      L₀ * L₀ᵀ + (t - t₀) • lyapunovPhiApply 1 ((t - t₀) • A) (dleRHS A B (L₀ * L₀ᵀ)) := by
  apply (matrixEuclideanEquiv n).injective
  rw [dleExactSol_def]
  simp only [lyapunovPhiApply_def, lyapunovPhi_def, lyapunovCLM_smul, phiSeries_zero,
    map_add, map_smul, LinearEquiv.apply_symm_apply]
  exact exp_lyapunov_add_phi1_eq A (L₀ * L₀ᵀ) (B * Bᵀ) (t - t₀)

/-- Low-rank $LDL^T$ splitting of $F(L_0 L_0^T) = A (L_0 L_0^T) + (L_0 L_0^T) A^T + B B^T$
(Section 4, line 692). -/
noncomputable def dleRHSLDLT {n : Type*} [Fintype n] {rB rL : ℕ}
    (A : Matrix n n ℝ) (B : Matrix n (Fin rB) ℝ) (L₀ : Matrix n (Fin rL) ℝ) :
    LDLFactorization n ℝ :=
  LDLFactorization.ofIndexed
    (blockRow3Step B L₀ A)
    (blockDiag3Step (1 : ℝ) (1 : Matrix (Fin rB) (Fin rB) ℝ)
      (1 : Matrix (Fin rL) (Fin rL) ℝ))

theorem dleRHSLDLT_prod_eq {n : Type*} [Fintype n] {rB rL : ℕ}
    (A : Matrix n n ℝ) (B : Matrix n (Fin rB) ℝ) (L₀ : Matrix n (Fin rL) ℝ) :
    (dleRHSLDLT A B L₀).prod = dleRHS A B (L₀ * L₀ᵀ) := by
  rw [dleRHSLDLT, LDLFactorization.prod_ofIndexed,
    blockRow3Step_mul_blockDiag3Step_mul_transpose, dleRHS_def]
  simp only [one_smul, Matrix.mul_one]
  abel

theorem dleRHSLDLT_mid_isSymm {n : Type*} [Fintype n] {rB rL : ℕ}
    (A : Matrix n n ℝ) (B : Matrix n (Fin rB) ℝ) (L₀ : Matrix n (Fin rL) ℝ) :
    (dleRHSLDLT A B L₀).mid.IsSymm :=
  LDLFactorization.mid_isSymm_ofIndexed
    (blockDiag3Step_isSymm Matrix.isSymm_one Matrix.isSymm_one)

/-- Low-rank $LDL^T$ exponential Euler approximation of $X(t_0 + h)$ for `\label{5.1a}`,
collecting $L_0 I L_0^T$ and $h \cdot \texttt{phi\_lyap\_ldl}(\text{compress}, 1, m, s, h A,
\text{dleRHSLDLT}(A, B, L_0))$ (Section 4, lines 692–694). -/
noncomputable def dleExpEulerLDLT {n : Type*} [Fintype n] [DecidableEq n] {rB rL : ℕ}
    (compress : ColumnCompressor n) (m s : ℕ)
    (A : Matrix n n ℝ) (B : Matrix n (Fin rB) ℝ) (L₀ : Matrix n (Fin rL) ℝ) (h : ℝ) :
    LDLFactorization n ℝ :=
  let rhs := dleRHSLDLT A B L₀
  let phiF := phiLyapLDL compress 1 m s (h • A) rhs.left rhs.mid
  LDLFactorization.ofIndexed
    (blockRow2 L₀ phiF.left)
    (blockDiag2 (1 : Matrix (Fin rL) (Fin rL) ℝ) (h • phiF.mid))

theorem dleExpEulerLDLT_mid_isSymm {n : Type*} [Fintype n] [DecidableEq n] {rB rL : ℕ}
    (compress : ColumnCompressor n) (m s : ℕ)
    (A : Matrix n n ℝ) (B : Matrix n (Fin rB) ℝ) (L₀ : Matrix n (Fin rL) ℝ) (h : ℝ) :
    (dleExpEulerLDLT compress m s A B L₀ h).mid.IsSymm := by
  refine LDLFactorization.mid_isSymm_ofIndexed (blockDiag2_isSymm Matrix.isSymm_one ?_)
  rw [Matrix.IsSymm, Matrix.transpose_smul,
    (phiLyapLDL_mid_isSymm compress 1 m s (h • A) _ (dleRHSLDLT_mid_isSymm A B L₀)).eq]

theorem dleExpEulerLDLT_prod_eq {n : Type*} [Fintype n] [DecidableEq n] {rB rL : ℕ}
    (compress : ColumnCompressor n) (m s : ℕ)
    (A : Matrix n n ℝ) (B : Matrix n (Fin rB) ℝ) (L₀ : Matrix n (Fin rL) ℝ) (h : ℝ) :
    (dleExpEulerLDLT compress m s A B L₀ h).prod =
      L₀ * L₀ᵀ + h • lowRankPhi 1 m s (h • A) (dleRHS A B (L₀ * L₀ᵀ)) s := by
  dsimp only [dleExpEulerLDLT]
  rw [LDLFactorization.prod_ofIndexed, blockRow2_mul_blockDiag2_mul_transpose, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  congr 1
  exact (LDLFactorization.prod_def _).symm.trans
    ((phiLyapLDL_prod_eq compress 1 m s (h • A) (dleRHSLDLT A B L₀).left
      (dleRHSLDLT A B L₀).mid).trans
      (congrArg (fun M ↦ lowRankPhi 1 m s (h • A) M s)
        ((LDLFactorization.prod_def _).symm.trans (dleRHSLDLT_prod_eq A B L₀))))

end Experiment1

section Experiment2

/-- Right-hand side $F(X) = A X + X A^T + C^T C - X B B^T X$ of the differential Riccati
equation `\label{5.2}` in Experiment 2 (`\label{exa2}`). -/
@[expose]
def dreRHS {n : Type*} [Fintype n] {rB rC : ℕ}
    (A : Matrix n n ℝ) (B : Matrix n (Fin rB) ℝ) (C : Matrix (Fin rC) n ℝ)
    (X : Matrix n n ℝ) : Matrix n n ℝ :=
  A * X + X * Aᵀ + Cᵀ * C - X * B * Bᵀ * X

theorem dreRHS_def {n : Type*} [Fintype n] {rB rC : ℕ}
    (A : Matrix n n ℝ) (B : Matrix n (Fin rB) ℝ) (C : Matrix (Fin rC) n ℝ)
    (X : Matrix n n ℝ) :
    dreRHS A B C X = A * X + X * Aᵀ + Cᵀ * C - X * B * Bᵀ * X := rfl

/-- Vectorized differential Riccati right-hand side on `EuclideanSpace ℝ (n × n)`. -/
@[expose]
noncomputable def dreCLMVecRHS {n : Type*} [Fintype n] {rB rC : ℕ}
    (A : Matrix n n ℝ) (B : Matrix n (Fin rB) ℝ) (C : Matrix (Fin rC) n ℝ)
    (x : EuclideanSpace ℝ (n × n)) : EuclideanSpace ℝ (n × n) :=
  matrixEuclideanEquiv n (dreRHS A B C ((matrixEuclideanEquiv n).symm x))

theorem dreCLMVecRHS_def {n : Type*} [Fintype n] {rB rC : ℕ}
    (A : Matrix n n ℝ) (B : Matrix n (Fin rB) ℝ) (C : Matrix (Fin rC) n ℝ)
    (x : EuclideanSpace ℝ (n × n)) :
    dreCLMVecRHS A B C x =
      matrixEuclideanEquiv n (dreRHS A B C ((matrixEuclideanEquiv n).symm x)) := rfl

theorem dreCLMVecRHS_apply_equiv {n : Type*} [Fintype n] {rB rC : ℕ}
    (A : Matrix n n ℝ) (B : Matrix n (Fin rB) ℝ) (C : Matrix (Fin rC) n ℝ)
    (X : Matrix n n ℝ) :
    dreCLMVecRHS A B C (matrixEuclideanEquiv n X) =
      matrixEuclideanEquiv n (dreRHS A B C X) := by
  simp [dreCLMVecRHS_def]

private noncomputable def quadRiccatiBilin {n : Type*} [Fintype n] {rB : ℕ}
    (B : Matrix n (Fin rB) ℝ) :
    EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun y ↦
              matrixEuclideanEquiv n
                (((matrixEuclideanEquiv n).symm x) * B * Bᵀ * ((matrixEuclideanEquiv n).symm y))
            map_add' := fun y₁ y₂ ↦ by
              simp [Matrix.mul_add]
            map_smul' := fun c y ↦ by
              simp [Matrix.mul_smul] }
      map_add' := fun x₁ x₂ ↦ by
        ext y ij
        simp [Matrix.add_mul]
      map_smul' := fun c x ↦ by
        ext y ij
        simp [Matrix.smul_mul] }

/-- Fréchet derivative of the vectorized Riccati right-hand side `dreCLMVecRHS A B C` at a
symmetric matrix state `X`:
$D F(X)[Y] = (A - X B B^T) Y + Y (A - X B B^T)^T = \mathcal{L}_{A - X B B^T}[Y]$. -/
theorem hasFDerivAt_dreCLMVecRHS {n : Type*} [Fintype n] {rB rC : ℕ}
    (A : Matrix n n ℝ) (B : Matrix n (Fin rB) ℝ) (C : Matrix (Fin rC) n ℝ)
    {X : Matrix n n ℝ} (hX : X.IsSymm) :
    HasFDerivAt (dreCLMVecRHS A B C) (lyapunovCLM (A - X * B * Bᵀ))
      (matrixEuclideanEquiv n X) := by
  let x₀ := matrixEuclideanEquiv n X
  have hlin : HasFDerivAt (fun x ↦ lyapunovCLM A x + matrixEuclideanEquiv n (Cᵀ * C))
      (lyapunovCLM A) x₀ :=
    (lyapunovCLM A).hasFDerivAt.add_const _
  have hquad : HasFDerivAt (fun x ↦ quadRiccatiBilin B x x)
      ((quadRiccatiBilin B x₀).comp (ContinuousLinearMap.id ℝ _) +
        (quadRiccatiBilin B).flip x₀) x₀ :=
    (quadRiccatiBilin B).hasFDerivAt.clm_apply (hasFDerivAt_id x₀)
  have hsplit : dreCLMVecRHS A B C =
      fun x ↦ (lyapunovCLM A x + matrixEuclideanEquiv n (Cᵀ * C)) - quadRiccatiBilin B x x := by
    ext x ij
    simp [dreCLMVecRHS_def, dreRHS_def, quadRiccatiBilin, lyapunovCLM_apply]
  rw [hsplit]
  refine (hlin.sub hquad).congr_fderiv ?_
  ext y ij
  have hsym : (A - X * B * Bᵀ)ᵀ = Aᵀ - B * Bᵀ * X := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hX.eq, Matrix.mul_assoc]
  have hmat :
      A * ((matrixEuclideanEquiv n).symm y) + ((matrixEuclideanEquiv n).symm y) * Aᵀ -
        (X * B * Bᵀ * ((matrixEuclideanEquiv n).symm y) +
          ((matrixEuclideanEquiv n).symm y) * B * Bᵀ * X) =
      (A - X * B * Bᵀ) * ((matrixEuclideanEquiv n).symm y) +
        ((matrixEuclideanEquiv n).symm y) * (A - X * B * Bᵀ)ᵀ := by
    rw [hsym, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc ((matrixEuclideanEquiv n).symm y) B,
      Matrix.mul_assoc ((matrixEuclideanEquiv n).symm y) (B * Bᵀ)]
    abel
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_apply, lyapunovCLM_apply, lyapunovLinearMap_apply,
    quadRiccatiBilin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.symm_apply_apply, x₀]
  rw [← map_add, ← map_sub, hmat]

/-- Dynamic Rosenbrock Jacobian of `dreCLMVecRHS A B C` at a symmetric state `X` equals
`lyapunovCLM (A - X * B * Bᵀ)`. -/
theorem rosenbrockJacobian_dreCLMVecRHS {n : Type*} [Fintype n] {rB rC : ℕ}
    (A : Matrix n n ℝ) (B : Matrix n (Fin rB) ℝ) (C : Matrix (Fin rC) n ℝ)
    {X : Matrix n n ℝ} (hX : X.IsSymm) :
    ODE.rosenbrockJacobian (dreCLMVecRHS A B C) (matrixEuclideanEquiv n X) =
      lyapunovCLM (A - X * B * Bᵀ) :=
  ODE.rosenbrockJacobian_eq_of_hasFDerivAt (hasFDerivAt_dreCLMVecRHS A B C hX)

/-- Exact quadratic Rosenbrock remainder increment for `dreCLMVecRHS A B C` around a symmetric
state `X`: $R_X(Y) - R_X(X) = - (Y - X) B B^T (Y - X)$. -/
theorem rosenbrockRemainder_dreCLMVecRHS_sub_self {n : Type*} [Fintype n] {rB rC : ℕ}
    (A : Matrix n n ℝ) (B : Matrix n (Fin rB) ℝ) (C : Matrix (Fin rC) n ℝ)
    {X : Matrix n n ℝ} (hX : X.IsSymm) (Y : Matrix n n ℝ) :
    ODE.rosenbrockRemainder (dreCLMVecRHS A B C) (matrixEuclideanEquiv n X)
        (matrixEuclideanEquiv n Y) -
      ODE.rosenbrockRemainder (dreCLMVecRHS A B C) (matrixEuclideanEquiv n X)
        (matrixEuclideanEquiv n X) =
      matrixEuclideanEquiv n (-((Y - X) * B * Bᵀ * (Y - X))) := by
  rw [ODE.rosenbrockRemainder_def, ODE.rosenbrockRemainder_def,
    rosenbrockJacobian_dreCLMVecRHS A B C hX]
  simp only [dreCLMVecRHS_apply_equiv, lyapunovCLM_apply_equiv]
  rw [← map_sub, ← map_sub, ← map_sub]
  congr 1
  have hsym : (A - X * B * Bᵀ)ᵀ = Aᵀ - B * Bᵀ * X := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hX.eq, Matrix.mul_assoc]
  rw [dreRHS_def, dreRHS_def, hsym]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- Two-stage third-order exponential Rosenbrock tableau `exprb32` (`\label{exa2}`):
$c = [0, 1]$, $a = 0$, $b_0 = 0$, $b_1(Z) = 2 \varphi_3(Z)$. -/
@[expose]
noncomputable def exprb32Tableau : NumericalAnalysis.ExpRosenbrockTableau 2 where
  c := ![0, 1]
  a := fun _ _ ↦ 0
  b := ![0, NumericalAnalysis.PhiWeight.phi 2 3]

@[simp] theorem exprb32Tableau_c_zero : exprb32Tableau.c 0 = 0 := rfl
@[simp] theorem exprb32Tableau_c_one : exprb32Tableau.c 1 = 1 := rfl
@[simp] theorem exprb32Tableau_a (i j : Fin 2) : exprb32Tableau.a i j = 0 := rfl
@[simp] theorem exprb32Tableau_b_zero : exprb32Tableau.b 0 = 0 := rfl
@[simp] theorem exprb32Tableau_b_one :
    exprb32Tableau.b 1 = NumericalAnalysis.PhiWeight.phi 2 3 := rfl

theorem exprb32Tableau_isExplicit : exprb32Tableau.IsExplicit :=
  ⟨fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- `exprb32` satisfies the strong stiff order-3 condition identically in every real Banach
algebra (`\label{exa2}`). -/
theorem exprb32Tableau_hasStiffOrderThree : exprb32Tableau.HasStiffOrderThree := by
  refine ⟨exprb32Tableau_isExplicit, fun Z ↦ ?_⟩
  rw [Fin.sum_univ_two]
  simp only [exprb32Tableau_c_zero, exprb32Tableau_c_one, exprb32Tableau_b_zero,
    exprb32Tableau_b_one, PhiWeight.eval_zero, PhiWeight.eval_phi, one_smul, smul_zero, zero_add]
  norm_num

section StepReductions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exprb32Tableau_stage_one (F : E → E) (h : ℝ) (uₙ : E) :
    exprb32Tableau.stage F h uₙ 1 =
      uₙ + h • phiSeries 1 (h • ODE.rosenbrockJacobian F uₙ) (F uₙ) := by
  rw [ExpRosenbrockTableau.stage_eq, Fin.sum_univ_two]
  simp

theorem exprb32Tableau_step (F : E → E) (h : ℝ) (uₙ : E) :
    exprb32Tableau.step F h uₙ =
      uₙ + h • phiSeries 1 (h • ODE.rosenbrockJacobian F uₙ) (F uₙ) +
        (2 * h) • phiSeries 3 (h • ODE.rosenbrockJacobian F uₙ)
          (ODE.rosenbrockRemainder F uₙ (exprb32Tableau.stage F h uₙ 1) -
            ODE.rosenbrockRemainder F uₙ uₙ) := by
  rw [ExpRosenbrockTableau.step_def, Fin.sum_univ_two]
  simp [ExpRosenbrockTableau.stageDefect_def, smul_smul, mul_comm h 2]

end StepReductions

/-- Second-order exponential Rosenbrock–Euler (`exprb2`, `rosenbrockEulerTableau`) step on the
differential Riccati equation `\label{5.2}` reduces to a single $\varphi_1(h \mathcal{L}_J)$
evaluation with $J = A - X B B^T$. -/
theorem rosenbrockEulerTableau_step_dreCLMVecRHS {n : Type*} [Fintype n] {rB rC : ℕ}
    (A : Matrix n n ℝ) (B : Matrix n (Fin rB) ℝ) (C : Matrix (Fin rC) n ℝ)
    {X : Matrix n n ℝ} (hX : X.IsSymm) (h : ℝ) :
    rosenbrockEulerTableau.step (dreCLMVecRHS A B C) h (matrixEuclideanEquiv n X) =
      matrixEuclideanEquiv n
        (X + h • lyapunovPhiApply 1 (h • (A - X * B * Bᵀ)) (dreRHS A B C X)) := by
  rw [rosenbrockEulerTableau_step, rosenbrockJacobian_dreCLMVecRHS A B C hX]
  simp only [dreCLMVecRHS_apply_equiv, lyapunovPhiApply_def, lyapunovPhi_def, lyapunovCLM_smul,
    map_add, map_smul, LinearEquiv.apply_symm_apply]

/-- Third-order exponential Rosenbrock (`exprb3`, `exprb32Tableau`) step on the differential
Riccati equation `\label{5.2}` reduces to one $\varphi_1(h \mathcal{L}_J)$ evaluation and one
$\varphi_3(h \mathcal{L}_J)$ evaluation with $J = A - X B B^T$. -/
theorem exprb32Tableau_step_dreCLMVecRHS {n : Type*} [Fintype n] {rB rC : ℕ}
    (A : Matrix n n ℝ) (B : Matrix n (Fin rB) ℝ) (C : Matrix (Fin rC) n ℝ)
    {X : Matrix n n ℝ} (hX : X.IsSymm) (h : ℝ) :
    let J := A - X * B * Bᵀ
    let Δ := h • lyapunovPhiApply 1 (h • J) (dreRHS A B C X)
    exprb32Tableau.step (dreCLMVecRHS A B C) h (matrixEuclideanEquiv n X) =
      matrixEuclideanEquiv n
        (X + Δ - (2 * h) • lyapunovPhiApply 3 (h • J) (Δ * B * Bᵀ * Δ)) := by
  dsimp only
  set J := A - X * B * Bᵀ
  set Δ := h • lyapunovPhiApply 1 (h • J) (dreRHS A B C X)
  have hstage : exprb32Tableau.stage (dreCLMVecRHS A B C) h (matrixEuclideanEquiv n X) 1 =
      matrixEuclideanEquiv n (X + Δ) := by
    rw [exprb32Tableau_stage_one, rosenbrockJacobian_dreCLMVecRHS A B C hX]
    simp only [Δ, J, dreCLMVecRHS_apply_equiv, lyapunovPhiApply_def, lyapunovPhi_def,
      lyapunovCLM_smul, map_add, map_smul, LinearEquiv.apply_symm_apply]
  rw [exprb32Tableau_step, hstage,
    rosenbrockRemainder_dreCLMVecRHS_sub_self A B C hX (X + Δ),
    rosenbrockJacobian_dreCLMVecRHS A B C hX]
  simp only [J, dreCLMVecRHS_apply_equiv, lyapunovPhiApply_def, lyapunovPhi_def, lyapunovCLM_smul,
    add_sub_cancel_left, map_add, map_sub, map_neg, map_smul, smul_neg,
    LinearEquiv.apply_symm_apply, Δ]
  abel

end Experiment2

end Papers.arxiv_2212_02408
