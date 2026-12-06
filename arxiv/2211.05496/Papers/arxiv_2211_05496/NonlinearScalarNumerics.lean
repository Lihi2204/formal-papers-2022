module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamran Pentland, Massimiliano Tamborrino,
   T. J. Sullivan, "Error bound analysis of the stochastic parareal algorithm",
   arXiv:2211.05496, https://arxiv.org/abs/2211.05496. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Papers.arxiv_2211_05496.StateIndependent

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Nonlinear Scalar ODE Benchmark for Stochastic Parareal

This module formalizes the scalar nonlinear ordinary differential equation benchmark from Section
5.2 of Pentland, Tamborrino, and Sullivan (arXiv:2211.05496):
$$\frac{\mathrm{d}u}{\mathrm{d}t} = \sqrt{u^2 + 2} \quad \text{over } t \in [-1, 1],
\qquad u(-1) = 5, \qquad N = 20 \quad (\Delta T = 0.1).$$

We establish global regularity and Lipschitz properties of the autonomous vector field, exactness
and global uniqueness of the analytical solution (together with a formal verification of the
typographical discrepancy in the published formula), the exact hyperbolic flow propagator and its
agreement with `TauCeti.flowOfLipschitz`, the forward Euler coarse propagator and its agreement
with `forwardEulerStep`, a proof that every positive step size forces the coarse-propagator
Lipschitz constant $L_G > 1$ and recurrence constant $B > 1$, a global order-$1$ coarse defect
Lipschitz bound on all of $\mathbb{R}$, and the resulting end-to-end superlinear mean-square error
bound for state-independent SParareal.

## Main declarations

- `Papers.arxiv_2211_05496.nonlinearScalarField`,
  `Papers.arxiv_2211_05496.sqrt_two_le_nonlinearScalarField`,
  `Papers.arxiv_2211_05496.nonlinearScalarField_pos`,
  `Papers.arxiv_2211_05496.hasDerivAt_nonlinearScalarField`,
  `Papers.arxiv_2211_05496.abs_deriv_nonlinearScalarField_lt_one`,
  `Papers.arxiv_2211_05496.lipschitzWith_nonlinearScalarField`: autonomous vector field
  $f(u) = \sqrt{u^2 + 2}$, strict positivity, exact derivative $u / \sqrt{u^2 + 2}$, strict
  derivative bound $< 1$, and global $1$-Lipschitz continuity on $\mathbb{R}$.
- `Papers.arxiv_2211_05496.nonlinearScalarSol`,
  `Papers.arxiv_2211_05496.nonlinearScalarSol_neg_one`,
  `Papers.arxiv_2211_05496.hasDerivAt_nonlinearScalarSol`,
  `Papers.arxiv_2211_05496.eq_nonlinearScalarSol`,
  `Papers.arxiv_2211_05496.eq_nonlinearScalarSol_iff`,
  `Papers.arxiv_2211_05496.erratum6c_typo_nonlinearScalarSol_neg_one`: exact IVP solution
  $u(t) = \sqrt{2} \sinh(t + 1 + \mathrm{arsinh}(5 / \sqrt{2}))$, global ODE uniqueness via
  `TauCeti.eq_flowOfLipschitz`, and verification that the literal formula with
  $\mathrm{arsinh}(5 / 2)$ evaluates at $t = -1$ to $5\sqrt{2} / 2 = 5 / \sqrt{2} \neq 5$.
- `Papers.arxiv_2211_05496.nonlinearExactFlow`,
  `Papers.arxiv_2211_05496.nonlinearExactFlow_zero`,
  `Papers.arxiv_2211_05496.nonlinearExactFlow_add`,
  `Papers.arxiv_2211_05496.nonlinearExactFlow_eq_cosh_mul_add_sinh_mul`,
  `Papers.arxiv_2211_05496.nonlinearExactFlow_eq_flowOfLipschitz`,
  `Papers.arxiv_2211_05496.meshStep_neg_one_one_twenty`,
  `Papers.arxiv_2211_05496.isExactFlowOn_nonlinearScalarSol`,
  `Papers.arxiv_2211_05496.hasPropagatorLipschitz_nonlinearExactFlow`: exact time-$\Delta T$
  propagator, flow group law, algebraic hyperbolic decomposition, agreement with
  `TauCeti.flowOfLipschitz`, benchmark step size $\Delta T = 1 / 10$, exact mesh trajectory
  property, and $\exp(\Delta T)$ Lipschitz bound.
- `Papers.arxiv_2211_05496.nonlinearForwardEuler`,
  `Papers.arxiv_2211_05496.nonlinearForwardEuler_eq_forwardEulerStep`,
  `Papers.arxiv_2211_05496.hasPropagatorLipschitz_nonlinearForwardEuler`,
  `Papers.arxiv_2211_05496.one_add_le_lipschitz_nonlinearForwardEuler`,
  `Papers.arxiv_2211_05496.one_lt_lipschitz_nonlinearForwardEuler`: forward Euler coarse
  propagator, agreement with `forwardEulerStep`, sharp $(1 + \Delta T)$-Lipschitz continuity, and
  proof that every global Lipschitz bound $L_G$ satisfies $1 + \Delta T \le L_G$, $1 < L_G$, and
  $1 < \mathrm{spararealConstB}(L_G, \Delta T)$ for all $\Delta T > 0$.
- `Papers.arxiv_2211_05496.hasDerivAt_nonlinearExactFlow_sub_nonlinearForwardEuler`,
  `Papers.arxiv_2211_05496.hasCoarseDefectBound_nonlinearForwardEuler`: exact spatial derivative
  of the local truncation defect and global `HasCoarseDefectBound` on all of $\mathbb{R}$ with
  $C_1 = \exp(\Delta T) / 2$ and $p = 1$.
- `Papers.arxiv_2211_05496.mse_nonlinearScalar_eq_zero_of_le`,
  `Papers.arxiv_2211_05496.mse_nonlinearScalar_le_doubleRecBound`,
  `Papers.arxiv_2211_05496.superlinear_bound_nonlinearScalar`,
  `Papers.arxiv_2211_05496.exists_witness_nonlinearScalar_benchmark`: exact prefix convergence,
  `doubleRecBound` estimate, end-to-end superlinear mean-square error bound, and non-vacuity
  witness at $N = 20$, $\Delta T = 1 / 10$.

## Source correspondence

- Section 5.2 and Eq. (5.3) (`5_Numerics.tex:123–174`):
  `Papers.arxiv_2211_05496.nonlinearScalarField`,
  `Papers.arxiv_2211_05496.hasDerivAt_nonlinearScalarField`,
  `Papers.arxiv_2211_05496.lipschitzWith_nonlinearScalarField`,
  `Papers.arxiv_2211_05496.nonlinearScalarSol`,
  `Papers.arxiv_2211_05496.nonlinearScalarSol_neg_one`,
  `Papers.arxiv_2211_05496.hasDerivAt_nonlinearScalarSol`,
  `Papers.arxiv_2211_05496.eq_nonlinearScalarSol`,
  `Papers.arxiv_2211_05496.eq_nonlinearScalarSol_iff`,
  `Papers.arxiv_2211_05496.erratum6c_typo_nonlinearScalarSol_neg_one`,
  `Papers.arxiv_2211_05496.nonlinearExactFlow`,
  `Papers.arxiv_2211_05496.nonlinearExactFlow_add`,
  `Papers.arxiv_2211_05496.nonlinearExactFlow_eq_flowOfLipschitz`,
  `Papers.arxiv_2211_05496.meshStep_neg_one_one_twenty`,
  `Papers.arxiv_2211_05496.isExactFlowOn_nonlinearScalarSol`,
  `Papers.arxiv_2211_05496.nonlinearForwardEuler`,
  `Papers.arxiv_2211_05496.nonlinearForwardEuler_eq_forwardEulerStep`.
- Theorem 4.6 and Section 5.2 (`5_Numerics.tex:138–142, 175–180`):
  `Papers.arxiv_2211_05496.hasPropagatorLipschitz_nonlinearExactFlow`,
  `Papers.arxiv_2211_05496.hasPropagatorLipschitz_nonlinearForwardEuler`,
  `Papers.arxiv_2211_05496.one_add_le_lipschitz_nonlinearForwardEuler`,
  `Papers.arxiv_2211_05496.one_lt_lipschitz_nonlinearForwardEuler`,
  `Papers.arxiv_2211_05496.hasDerivAt_nonlinearExactFlow_sub_nonlinearForwardEuler`,
  `Papers.arxiv_2211_05496.hasCoarseDefectBound_nonlinearForwardEuler`,
  `Papers.arxiv_2211_05496.mse_nonlinearScalar_eq_zero_of_le`,
  `Papers.arxiv_2211_05496.mse_nonlinearScalar_le_doubleRecBound`,
  `Papers.arxiv_2211_05496.superlinear_bound_nonlinearScalar`,
  `Papers.arxiv_2211_05496.exists_witness_nonlinearScalar_benchmark`.

## Formalization notes

- **Initial-value typo (`5_Numerics.tex:172`)**: the published closed-form expression
  $u(t) = \sqrt{2} \sinh(t + 1 + \sinh^{-1}(5/2))$ omits the factor $1/\sqrt{2}$ inside
  $\sinh^{-1}$; evaluating it at $t = -1$ gives $5\sqrt{2}/2 = 5/\sqrt{2} \neq 5$
  (`Papers.arxiv_2211_05496.erratum6c_typo_nonlinearScalarSol_neg_one`). Replacing
  $\sinh^{-1}(5/2)$ by $\mathrm{arsinh}(5/\sqrt{2})$ in
  `Papers.arxiv_2211_05496.nonlinearScalarSol` restores $u(-1) = 5$
  (`Papers.arxiv_2211_05496.nonlinearScalarSol_neg_one`) while solving
  $u'(t) = \sqrt{u(t)^2 + 2}$ globally
  (`Papers.arxiv_2211_05496.hasDerivAt_nonlinearScalarSol`). See
  `Papers/arxiv_2211_05496/README.md`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2211_05496

/-! ### 1. Scalar Nonlinear Vector Field -/

section VectorField

private lemma sqrt_two_pos : (0 : ℝ) < Real.sqrt 2 :=
  Real.sqrt_pos.mpr zero_lt_two

private lemma sqrt_two_ne_zero : Real.sqrt 2 ≠ 0 :=
  sqrt_two_pos.ne'

/-- Autonomous scalar vector field $f(u) = \sqrt{u^2 + 2}$ on $\mathbb{R}$. -/
def nonlinearScalarField (u : ℝ) : ℝ :=
  Real.sqrt (u ^ 2 + 2)

lemma nonlinearScalarField_def :
    nonlinearScalarField = fun u ↦ Real.sqrt (u ^ 2 + 2) := by rfl

@[simp, grind =]
lemma nonlinearScalarField_apply (u : ℝ) :
    nonlinearScalarField u = Real.sqrt (u ^ 2 + 2) := by rfl

/-- Uniform lower bound $\sqrt{2} \le \sqrt{u^2 + 2}$ for
`Papers.arxiv_2211_05496.nonlinearScalarField`. -/
theorem sqrt_two_le_nonlinearScalarField (u : ℝ) :
    Real.sqrt 2 ≤ nonlinearScalarField u := by
  rw [nonlinearScalarField_apply]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u])

/-- Strict positivity $0 < \sqrt{u^2 + 2}$ of
`Papers.arxiv_2211_05496.nonlinearScalarField` on all of $\mathbb{R}$. -/
theorem nonlinearScalarField_pos (u : ℝ) :
    0 < nonlinearScalarField u :=
  sqrt_two_pos.trans_le (sqrt_two_le_nonlinearScalarField u)

/-- Hyperbolic identity $f(\sqrt{2}\sinh\theta) = \sqrt{2}\cosh\theta$ for
`Papers.arxiv_2211_05496.nonlinearScalarField`. -/
theorem nonlinearScalarField_sqrt_two_mul_sinh (θ : ℝ) :
    nonlinearScalarField (Real.sqrt 2 * Real.sinh θ) = Real.sqrt 2 * Real.cosh θ := by
  rw [nonlinearScalarField_apply]
  have hsq : (Real.sqrt 2 * Real.sinh θ) ^ 2 + 2 = (Real.sqrt 2 * Real.cosh θ) ^ 2 := by
    calc
      (Real.sqrt 2 * Real.sinh θ) ^ 2 + 2
          = Real.sqrt 2 ^ 2 * Real.sinh θ ^ 2 + 2 := by ring
      _ = 2 * (Real.sinh θ ^ 2 + 1) := by rw [Real.sq_sqrt zero_le_two]; ring
      _ = 2 * Real.cosh θ ^ 2 := by rw [← Real.cosh_sq]
      _ = Real.sqrt 2 ^ 2 * Real.cosh θ ^ 2 := by rw [Real.sq_sqrt zero_le_two]
      _ = (Real.sqrt 2 * Real.cosh θ) ^ 2 := by ring
  rw [hsq]
  exact Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) (Real.cosh_pos θ).le)

/-- Rescaled hyperbolic identity $\sqrt{2}\cosh(\mathrm{arsinh}(u / \sqrt{2})) = \sqrt{u^2 + 2}$. -/
private lemma sqrt_two_mul_cosh_arsinh (u : ℝ) :
    Real.sqrt 2 * Real.cosh (Real.arsinh (u / Real.sqrt 2)) = nonlinearScalarField u := by
  rw [Real.cosh_arsinh, nonlinearScalarField_apply, ← Real.sqrt_mul zero_le_two]
  congr 1
  rw [div_pow, Real.sq_sqrt zero_le_two]
  ring

/-- Exact antiderivative identity
$\frac{\mathrm{d}}{\mathrm{d}u}\mathrm{arsinh}(u / \sqrt{2}) = \frac{1}{\sqrt{u^2 + 2}}$. -/
theorem hasDerivAt_arsinh_div_sqrt_two (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.arsinh (x / Real.sqrt 2))
      (1 / nonlinearScalarField u) u := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / Real.sqrt 2) (1 / Real.sqrt 2) u := by
    simpa only [one_div] using! (hasDerivAt_id u).div_const (Real.sqrt 2)
  have hcomp : HasDerivAt (fun x : ℝ ↦ Real.arsinh (x / Real.sqrt 2))
      ((Real.sqrt (1 + (u / Real.sqrt 2) ^ 2))⁻¹ * (1 / Real.sqrt 2)) u := by
    simpa only [Function.comp_def, smul_eq_mul] using!
      (Real.hasDerivAt_arsinh (u / Real.sqrt 2)).comp u hdiv
  refine hcomp.congr_deriv ?_
  have hden : Real.sqrt (1 + (u / Real.sqrt 2) ^ 2) * Real.sqrt 2 = nonlinearScalarField u := by
    rw [mul_comm, ← Real.cosh_arsinh]
    exact sqrt_two_mul_cosh_arsinh u
  rw [← hden]
  field_simp

/-- Exact derivative $f'(u) = u / \sqrt{u^2 + 2}$ of
`Papers.arxiv_2211_05496.nonlinearScalarField` at every $u \in \mathbb{R}$. -/
theorem hasDerivAt_nonlinearScalarField (u : ℝ) :
    HasDerivAt nonlinearScalarField (u / Real.sqrt (u ^ 2 + 2)) u := by
  have hquad : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).add_const (2 : ℝ)
  have hne : u ^ 2 + 2 ≠ 0 := by positivity
  rw [nonlinearScalarField_def]
  refine (hquad.sqrt hne).congr_deriv ?_
  exact mul_div_mul_left u (Real.sqrt (u ^ 2 + 2)) two_ne_zero

/-- Strict uniform derivative bound $|u / \sqrt{u^2 + 2}| < 1$ on all of $\mathbb{R}$. -/
theorem abs_deriv_nonlinearScalarField_lt_one (u : ℝ) :
    |u / Real.sqrt (u ^ 2 + 2)| < 1 := by
  have hden : 0 < Real.sqrt (u ^ 2 + 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hden, div_lt_one hden, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)

/-- Global $1$-Lipschitz continuity of `Papers.arxiv_2211_05496.nonlinearScalarField` on
$\mathbb{R}$. -/
theorem lipschitzWith_nonlinearScalarField :
    LipschitzWith 1 nonlinearScalarField := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun u ↦ (hasDerivAt_nonlinearScalarField u).differentiableAt) fun u ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs,
    (hasDerivAt_nonlinearScalarField u).deriv]
  exact (abs_deriv_nonlinearScalarField_lt_one u).le

end VectorField

/-! ### 2. Exact IVP Solution, Global Uniqueness, and Initial-Value Verification -/

section ExactSolution

/-- Exact global solution $u(t) = \sqrt{2}\sinh(t + 1 + \mathrm{arsinh}(5 / \sqrt{2}))$ of the
scalar initial value problem $u'(t) = \sqrt{u(t)^2 + 2}$ with $u(-1) = 5$. -/
def nonlinearScalarSol (t : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sinh (t + 1 + Real.arsinh (5 / Real.sqrt 2))

lemma nonlinearScalarSol_def (t : ℝ) :
    nonlinearScalarSol t =
      Real.sqrt 2 * Real.sinh (t + 1 + Real.arsinh (5 / Real.sqrt 2)) := by rfl

/-- Initial condition $u(-1) = 5$ for `Papers.arxiv_2211_05496.nonlinearScalarSol`. -/
@[simp, grind =]
theorem nonlinearScalarSol_neg_one :
    nonlinearScalarSol (-1) = 5 := by
  rw [nonlinearScalarSol_def, neg_add_cancel, zero_add, Real.sinh_arsinh,
    mul_div_cancel₀ 5 sqrt_two_ne_zero]

/-- `Papers.arxiv_2211_05496.nonlinearScalarSol` satisfies the differential equation
$u'(t) = \sqrt{u(t)^2 + 2}$ at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_nonlinearScalarSol (t : ℝ) :
    HasDerivAt nonlinearScalarSol (nonlinearScalarField (nonlinearScalarSol t)) t := by
  let θ : ℝ := t + 1 + Real.arsinh (5 / Real.sqrt 2)
  have hθ : HasDerivAt (fun s : ℝ ↦ s + 1 + Real.arsinh (5 / Real.sqrt 2)) 1 t := by
    simpa using! ((hasDerivAt_id t).add_const (1 : ℝ)).add_const (Real.arsinh (5 / Real.sqrt 2))
  have hsinh : HasDerivAt (fun s : ℝ ↦ Real.sinh (s + 1 + Real.arsinh (5 / Real.sqrt 2)))
      (Real.cosh θ) t := by
    simpa [θ] using! (Real.hasDerivAt_sinh θ).comp t hθ
  have hmul := hsinh.const_mul (Real.sqrt 2)
  have hval : Real.sqrt 2 * Real.cosh θ = nonlinearScalarField (nonlinearScalarSol t) := by
    rw [nonlinearScalarSol_def]
    exact (nonlinearScalarField_sqrt_two_mul_sinh θ).symm
  simpa only [nonlinearScalarSol_def, hval] using! hmul

private lemma shift_eq_flowOfLipschitz {γ : ℝ → ℝ} (h₀ : γ (-1) = 5)
    (hγ : ∀ t, HasDerivAt γ (nonlinearScalarField (γ t)) t) (τ : ℝ) :
    γ (τ - 1) =
      TauCeti.flowOfLipschitz nonlinearScalarField lipschitzWith_nonlinearScalarField τ 5 := by
  have hshift : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ ↦ γ (r - 1)) (nonlinearScalarField (γ (s - 1))) s := by
    intro s
    simpa using! (hγ (s - 1)).comp s ((hasDerivAt_id s).sub_const (1 : ℝ))
  have hflow := TauCeti.eq_flowOfLipschitz lipschitzWith_nonlinearScalarField hshift τ
  simpa [zero_sub, h₀] using hflow

/-- Global uniqueness of `Papers.arxiv_2211_05496.nonlinearScalarSol`: every function
$\gamma : \mathbb{R} \to \mathbb{R}$ satisfying $\gamma(-1) = 5$ and
$\gamma'(t) = \sqrt{\gamma(t)^2 + 2}$ for all $t \in \mathbb{R}$ equals `nonlinearScalarSol`
everywhere. -/
theorem eq_nonlinearScalarSol {γ : ℝ → ℝ} (h₀ : γ (-1) = 5)
    (hγ : ∀ t, HasDerivAt γ (nonlinearScalarField (γ t)) t) :
    γ = nonlinearScalarSol := by
  funext t
  have h1 := shift_eq_flowOfLipschitz h₀ hγ (t + 1)
  have h2 := shift_eq_flowOfLipschitz nonlinearScalarSol_neg_one hasDerivAt_nonlinearScalarSol
    (t + 1)
  rw [add_sub_cancel_right] at h1 h2
  exact h1.trans h2.symm

/-- Necessary and sufficient characterization of `Papers.arxiv_2211_05496.nonlinearScalarSol` as
the unique global solution of $u'(t) = \sqrt{u(t)^2 + 2}$ with $u(-1) = 5$. -/
theorem eq_nonlinearScalarSol_iff {γ : ℝ → ℝ} :
    γ = nonlinearScalarSol ↔
      γ (-1) = 5 ∧ ∀ t, HasDerivAt γ (nonlinearScalarField (γ t)) t := by
  refine ⟨?_, fun ⟨h₀, hγ⟩ ↦ eq_nonlinearScalarSol h₀ hγ⟩
  rintro rfl
  exact ⟨nonlinearScalarSol_neg_one, hasDerivAt_nonlinearScalarSol⟩

/-- Initial-value discrepancy for the closed-form formula with $\mathrm{arsinh}(5 / 2)$: the
expression $t \mapsto \sqrt{2}\sinh(t + 1 + \mathrm{arsinh}(5 / 2))$ evaluates at $t = -1$ to
$5\sqrt{2}/2 = 5/\sqrt{2}$, which strictly disagrees with the prescribed initial value $5$ (and
hence with `nonlinearScalarSol (-1)`). -/
theorem erratum6c_typo_nonlinearScalarSol_neg_one :
    (fun t : ℝ ↦ Real.sqrt 2 * Real.sinh (t + 1 + Real.arsinh (5 / 2))) (-1) =
        5 * Real.sqrt 2 / 2 ∧
      5 * Real.sqrt 2 / 2 = 5 / Real.sqrt 2 ∧
      (fun t : ℝ ↦ Real.sqrt 2 * Real.sinh (t + 1 + Real.arsinh (5 / 2))) (-1) ≠ 5 ∧
      (fun t : ℝ ↦ Real.sqrt 2 * Real.sinh (t + 1 + Real.arsinh (5 / 2))) (-1) ≠
        nonlinearScalarSol (-1) := by
  have heval :
      (fun t : ℝ ↦ Real.sqrt 2 * Real.sinh (t + 1 + Real.arsinh (5 / 2))) (-1) =
        5 * Real.sqrt 2 / 2 := by
    dsimp only
    rw [neg_add_cancel, zero_add, Real.sinh_arsinh]
    ring
  have hdiv : 5 * Real.sqrt 2 / 2 = 5 / Real.sqrt 2 := by
    rw [div_eq_div_iff two_ne_zero sqrt_two_ne_zero]
    calc
      5 * Real.sqrt 2 * Real.sqrt 2 = 5 * Real.sqrt 2 ^ 2 := by ring
      _ = 5 * 2 := by rw [Real.sq_sqrt zero_le_two]
  have hne : (fun t : ℝ ↦ Real.sqrt 2 * Real.sinh (t + 1 + Real.arsinh (5 / 2))) (-1) ≠ 5 := by
    rw [heval]
    intro h5
    have hsqrt2 : Real.sqrt 2 = 2 := by linarith
    have hsq : Real.sqrt 2 ^ 2 = 4 := by rw [hsqrt2]; norm_num
    rw [Real.sq_sqrt zero_le_two] at hsq
    norm_num at hsq
  exact ⟨heval, hdiv, hne, by rwa [nonlinearScalarSol_neg_one]⟩

end ExactSolution

/-! ### 3. Exact Propagator and Forward Euler Coarse Propagator -/

section Propagators

/-- Exact time-$\Delta T$ propagator
$F(\Delta T, u) = \sqrt{2}\sinh(\Delta T + \mathrm{arsinh}(u / \sqrt{2}))$ for the ODE
$u' = \sqrt{u^2 + 2}$. -/
def nonlinearExactFlow (ΔT u : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sinh (ΔT + Real.arsinh (u / Real.sqrt 2))

lemma nonlinearExactFlow_def (ΔT u : ℝ) :
    nonlinearExactFlow ΔT u =
      Real.sqrt 2 * Real.sinh (ΔT + Real.arsinh (u / Real.sqrt 2)) := by rfl

/-- Identity evaluation of `Papers.arxiv_2211_05496.nonlinearExactFlow` at step size
$\Delta T = 0$. -/
@[simp, grind =]
lemma nonlinearExactFlow_zero (u : ℝ) :
    nonlinearExactFlow 0 u = u := by
  rw [nonlinearExactFlow_def, zero_add, Real.sinh_arsinh, mul_div_cancel₀ u sqrt_two_ne_zero]

/-- Exact flow group law $F(s + t, u) = F(t, F(s, u))$ for
`Papers.arxiv_2211_05496.nonlinearExactFlow`. -/
theorem nonlinearExactFlow_add (s t u : ℝ) :
    nonlinearExactFlow (s + t) u = nonlinearExactFlow t (nonlinearExactFlow s u) := by
  rw [nonlinearExactFlow_def t, nonlinearExactFlow_def s,
    mul_div_cancel_left₀ _ sqrt_two_ne_zero, Real.arsinh_sinh, nonlinearExactFlow_def]
  congr 2
  ring

/-- Explicit hyperbolic addition-formula representation
$F(\Delta T, u) = \cosh(\Delta T)\,u + \sinh(\Delta T)\,\sqrt{u^2 + 2}$. -/
theorem nonlinearExactFlow_eq_cosh_mul_add_sinh_mul (ΔT u : ℝ) :
    nonlinearExactFlow ΔT u =
      Real.cosh ΔT * u + Real.sinh ΔT * nonlinearScalarField u := by
  rw [nonlinearExactFlow_def, Real.sinh_add, Real.sinh_arsinh]
  have hcosh := sqrt_two_mul_cosh_arsinh u
  calc
    Real.sqrt 2 * (Real.sinh ΔT * Real.cosh (Real.arsinh (u / Real.sqrt 2)) +
        Real.cosh ΔT * (u / Real.sqrt 2))
        = Real.cosh ΔT * (Real.sqrt 2 * (u / Real.sqrt 2)) +
            Real.sinh ΔT * (Real.sqrt 2 * Real.cosh (Real.arsinh (u / Real.sqrt 2))) := by ring
    _ = Real.cosh ΔT * u + Real.sinh ΔT * nonlinearScalarField u := by
          rw [mul_div_cancel₀ u sqrt_two_ne_zero, hcosh]

/-- Time derivative $\frac{\partial}{\partial t} F(t, u) = f(F(t, u))$ of
`Papers.arxiv_2211_05496.nonlinearExactFlow`. -/
theorem hasDerivAt_nonlinearExactFlow_time (ΔT u : ℝ) :
    HasDerivAt (fun t ↦ nonlinearExactFlow t u)
      (nonlinearScalarField (nonlinearExactFlow ΔT u)) ΔT := by
  let θ : ℝ := ΔT + Real.arsinh (u / Real.sqrt 2)
  have hθ : HasDerivAt (fun t : ℝ ↦ t + Real.arsinh (u / Real.sqrt 2)) 1 ΔT := by
    simpa using! (hasDerivAt_id ΔT).add_const (Real.arsinh (u / Real.sqrt 2))
  have hsinh : HasDerivAt (fun t : ℝ ↦ Real.sinh (t + Real.arsinh (u / Real.sqrt 2)))
      (Real.cosh θ) ΔT := by
    simpa [θ] using! (Real.hasDerivAt_sinh θ).comp ΔT hθ
  have hmul := hsinh.const_mul (Real.sqrt 2)
  have hval : Real.sqrt 2 * Real.cosh θ = nonlinearScalarField (nonlinearExactFlow ΔT u) := by
    rw [nonlinearExactFlow_def]
    exact (nonlinearScalarField_sqrt_two_mul_sinh θ).symm
  simpa only [nonlinearExactFlow_def, hval] using! hmul

/-- Agreement of `Papers.arxiv_2211_05496.nonlinearExactFlow` with the canonical Lipschitz ODE
flow `TauCeti.flowOfLipschitz nonlinearScalarField lipschitzWith_nonlinearScalarField`. -/
theorem nonlinearExactFlow_eq_flowOfLipschitz (ΔT u : ℝ) :
    nonlinearExactFlow ΔT u =
      TauCeti.flowOfLipschitz nonlinearScalarField lipschitzWith_nonlinearScalarField ΔT u := by
  have hflow := TauCeti.eq_flowOfLipschitz lipschitzWith_nonlinearScalarField
    (fun t ↦ hasDerivAt_nonlinearExactFlow_time t u) ΔT
  rwa [nonlinearExactFlow_zero] at hflow

/-- Representation of `Papers.arxiv_2211_05496.nonlinearScalarSol` as the orbit of
`nonlinearExactFlow` from $u(-1) = 5$ shifted by $t + 1$. -/
theorem nonlinearScalarSol_eq_nonlinearExactFlow (t : ℝ) :
    nonlinearScalarSol t = nonlinearExactFlow (t + 1) 5 := by rfl

/-- The uniform slice width dividing $[-1, 1]$ into $N = 20$ slices is $\Delta T = 1 / 10$. -/
theorem meshStep_neg_one_one_twenty :
    meshStep (-1) 1 20 = (1 : ℝ) / 10 := by
  rw [meshStep_def]
  norm_num

/-- Sampling `Papers.arxiv_2211_05496.nonlinearScalarSol` on the uniform mesh
$t_n = -1 + n \Delta T$ yields an exact discrete trajectory of `nonlinearExactFlow ΔT` over any
horizon $N \in \mathbb{N}$. -/
theorem isExactFlowOn_nonlinearScalarSol (ΔT : ℝ) (N : ℕ) :
    IsExactFlowOn (nonlinearExactFlow ΔT) N
      (fun n ↦ nonlinearScalarSol (meshNode (-1) ΔT n)) := by
  rw [isExactFlowOn_iff]
  intro n _hn
  rw [meshNode_succ, nonlinearScalarSol_eq_nonlinearExactFlow,
    nonlinearScalarSol_eq_nonlinearExactFlow,
    show meshNode (-1) ΔT n + ΔT + 1 = (meshNode (-1) ΔT n + 1) + ΔT by ring,
    nonlinearExactFlow_add]

/-- For every $\Delta T > 0$, `nonlinearExactFlow ΔT` is globally $\exp(\Delta T)$-Lipschitz on
$\mathbb{R}$. -/
theorem hasPropagatorLipschitz_nonlinearExactFlow {ΔT : ℝ} (hΔT : 0 < ΔT) :
    HasPropagatorLipschitz (nonlinearExactFlow ΔT) (Real.exp ΔT) := by
  rw [hasPropagatorLipschitz_iff_lipschitzWith _ (Real.exp_pos ΔT)]
  have heq : nonlinearExactFlow ΔT =
      TauCeti.flowOfLipschitz nonlinearScalarField lipschitzWith_nonlinearScalarField ΔT :=
    funext fun u ↦ nonlinearExactFlow_eq_flowOfLipschitz ΔT u
  rw [heq]
  simpa [abs_of_pos hΔT] using
    TauCeti.lipschitzWith_flowOfLipschitz lipschitzWith_nonlinearScalarField ΔT

/-- Forward Euler coarse propagator $G(\Delta T, u) = u + \Delta T \sqrt{u^2 + 2}$ for the ODE
$u' = \sqrt{u^2 + 2}$. -/
def nonlinearForwardEuler (ΔT u : ℝ) : ℝ :=
  u + ΔT * Real.sqrt (u ^ 2 + 2)

lemma nonlinearForwardEuler_def :
    nonlinearForwardEuler = fun ΔT u ↦ u + ΔT * Real.sqrt (u ^ 2 + 2) := by rfl

@[simp, grind =]
lemma nonlinearForwardEuler_apply (ΔT u : ℝ) :
    nonlinearForwardEuler ΔT u = u + ΔT * Real.sqrt (u ^ 2 + 2) := by rfl

/-- Agreement of `Papers.arxiv_2211_05496.nonlinearForwardEuler` with the canonical Runge–Kutta
`forwardEulerStep` applied to `Papers.arxiv_2211_05496.nonlinearScalarField`. -/
theorem nonlinearForwardEuler_eq_forwardEulerStep (ΔT u : ℝ) :
    nonlinearForwardEuler ΔT u = forwardEulerStep nonlinearScalarField ΔT u := by
  simp

/-- For every $\Delta T > 0$, `nonlinearForwardEuler ΔT` is globally $(1 + \Delta T)$-Lipschitz on
$\mathbb{R}$. -/
theorem hasPropagatorLipschitz_nonlinearForwardEuler {ΔT : ℝ} (hΔT : 0 < ΔT) :
    HasPropagatorLipschitz (nonlinearForwardEuler ΔT) (1 + ΔT) := by
  rw [hasPropagatorLipschitz_iff]
  refine ⟨by linarith, fun u v ↦ ?_⟩
  have hsplit : nonlinearForwardEuler ΔT u - nonlinearForwardEuler ΔT v =
      (u - v) + ΔT * (nonlinearScalarField u - nonlinearScalarField v) := by
    simp only [nonlinearForwardEuler_apply, nonlinearScalarField_apply]
    ring
  have hlip : ‖nonlinearScalarField u - nonlinearScalarField v‖ ≤ ‖u - v‖ := by
    simpa using lipschitzWith_nonlinearScalarField.norm_sub_le u v
  calc
    ‖nonlinearForwardEuler ΔT u - nonlinearForwardEuler ΔT v‖
        ≤ ‖u - v‖ + ‖ΔT * (nonlinearScalarField u - nonlinearScalarField v)‖ :=
          hsplit ▸ norm_add_le _ _
    _ = ‖u - v‖ + ΔT * ‖nonlinearScalarField u - nonlinearScalarField v‖ := by
          rw [norm_mul, Real.norm_of_nonneg hΔT.le]
    _ ≤ ‖u - v‖ + ΔT * ‖u - v‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hlip hΔT.le)
    _ = (1 + ΔT) * ‖u - v‖ := by ring

end Propagators

/-! ### 4. Necessity of the $B > 1$ Regime and Global Coarse Defect Bound -/

section DefectAndRegime

/-- Optimality of $L_G = 1 + \Delta T$: for every $\Delta T > 0$, any global Lipschitz constant
$L_G$ of `nonlinearForwardEuler ΔT` satisfies $1 + \Delta T \le L_G$. -/
theorem one_add_le_lipschitz_nonlinearForwardEuler {ΔT L_G : ℝ} (hΔT : 0 < ΔT)
    (hLip : HasPropagatorLipschitz (nonlinearForwardEuler ΔT) L_G) :
    1 + ΔT ≤ L_G := by
  by_contra! hlt
  have hgap : 0 < 1 + ΔT - L_G := sub_pos.mpr hlt
  let u : ℝ := (ΔT * Real.sqrt 2 + 1) / (1 + ΔT - L_G)
  have hu_pos : 0 < u := div_pos (by positivity) hgap
  have hu_le_sqrt : u ≤ Real.sqrt (u ^ 2 + 2) := by
    calc
      u = Real.sqrt (u ^ 2) := (Real.sqrt_sq hu_pos.le).symm
      _ ≤ Real.sqrt (u ^ 2 + 2) := Real.sqrt_le_sqrt (by linarith)
  have hlower : (1 + ΔT) * u - ΔT * Real.sqrt 2 ≤
      nonlinearForwardEuler ΔT u - nonlinearForwardEuler ΔT 0 := by
    simp only [nonlinearForwardEuler_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add]
    nlinarith
  have hupper : nonlinearForwardEuler ΔT u - nonlinearForwardEuler ΔT 0 ≤ L_G * u := by
    calc
      nonlinearForwardEuler ΔT u - nonlinearForwardEuler ΔT 0
          ≤ ‖nonlinearForwardEuler ΔT u - nonlinearForwardEuler ΔT 0‖ := le_abs_self _
      _ ≤ L_G * ‖u - 0‖ := hLip.norm_sub_le u 0
      _ = L_G * u := by rw [sub_zero, Real.norm_eq_abs, abs_of_pos hu_pos]
  have hcomb : (1 + ΔT - L_G) * u ≤ ΔT * Real.sqrt 2 := by linarith
  have heq : (1 + ΔT - L_G) * u = ΔT * Real.sqrt 2 + 1 := mul_div_cancel₀ _ hgap.ne'
  linarith

/-- Necessity of the $B > 1$ convergence regime: for every $\Delta T > 0$ and every $L_G \in
\mathbb{R}$ satisfying `HasPropagatorLipschitz (nonlinearForwardEuler ΔT) L_G`, both $1 < L_G$ and
$1 < \mathrm{spararealConstB}(L_G, \Delta T)$ hold. -/
theorem one_lt_lipschitz_nonlinearForwardEuler {ΔT L_G : ℝ} (hΔT : 0 < ΔT)
    (hLip : HasPropagatorLipschitz (nonlinearForwardEuler ΔT) L_G) :
    1 < L_G ∧ 1 < spararealConstB L_G ΔT := by
  have hle : 1 + ΔT ≤ L_G := one_add_le_lipschitz_nonlinearForwardEuler hΔT hLip
  have hLG : 1 < L_G := by linarith
  refine ⟨hLG, ?_⟩
  rw [spararealConstB_def]
  have hsq : 1 < L_G ^ 2 := by nlinarith
  nlinarith

/-- Exact spatial derivative of the local truncation defect
$u \mapsto F(\Delta T, u) - G(\Delta T, u)$ at every $u \in \mathbb{R}$. -/
theorem hasDerivAt_nonlinearExactFlow_sub_nonlinearForwardEuler (ΔT u : ℝ) :
    HasDerivAt (fun x ↦ nonlinearExactFlow ΔT x - nonlinearForwardEuler ΔT x)
      ((Real.cosh ΔT - 1) + (Real.sinh ΔT - ΔT) * (u / Real.sqrt (u ^ 2 + 2))) u := by
  have hfun : (fun x ↦ nonlinearExactFlow ΔT x - nonlinearForwardEuler ΔT x) =
      fun x ↦ (Real.cosh ΔT - 1) * x + (Real.sinh ΔT - ΔT) * nonlinearScalarField x := by
    ext x
    rw [nonlinearExactFlow_eq_cosh_mul_add_sinh_mul, nonlinearForwardEuler_apply,
      nonlinearScalarField_apply]
    ring
  rw [hfun]
  have h1 : HasDerivAt (fun x : ℝ ↦ (Real.cosh ΔT - 1) * x) (Real.cosh ΔT - 1) u := by
    simpa using (hasDerivAt_id u).const_mul (Real.cosh ΔT - 1)
  have h2 : HasDerivAt (fun x : ℝ ↦ (Real.sinh ΔT - ΔT) * nonlinearScalarField x)
      ((Real.sinh ΔT - ΔT) * (u / Real.sqrt (u ^ 2 + 2))) u :=
    (hasDerivAt_nonlinearScalarField u).const_mul (Real.sinh ΔT - ΔT)
  exact h1.add h2

/-- Quadratic exponential remainder bound $\exp(x) - 1 - x \le \frac{\exp(x)}{2} x^2$ for all
$x \ge 0$. -/
private lemma exp_sub_one_sub_le_half_exp_mul_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - 1 - x ≤ Real.exp x / 2 * x ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ (1 + t) * Real.exp (-t) + t ^ 2 / 2 - 1
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t * (1 - Real.exp (-t))) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using! (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    have hquad : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      refine ((hasDerivAt_pow 2 t).div_const 2).congr_deriv ?_
      ring
    refine (((hlin.mul hexp).add hquad).sub_const 1).congr_deriv ?_
    ring
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(hg_deriv t).deriv]
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact mul_nonneg ht.le (sub_nonneg.mpr hexp_le)
  have hg0 : g 0 ≤ g x := hg_mono (Set.mem_Ici.mpr le_rfl) hx hx
  have hg0_val : g 0 = 0 := by simp [g]
  rw [hg0_val] at hg0
  have hmul : 0 ≤ Real.exp x * g x := mul_nonneg (Real.exp_pos x).le hg0
  have hid : Real.exp x * g x =
      Real.exp x / 2 * x ^ 2 - (Real.exp x - 1 - x) := by
    dsimp only [g]
    have hcancel : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      Real.exp x * ((1 + x) * Real.exp (-x) + x ^ 2 / 2 - 1)
          = (1 + x) * (Real.exp x * Real.exp (-x)) + Real.exp x / 2 * x ^ 2 - Real.exp x := by ring
      _ = Real.exp x / 2 * x ^ 2 - (Real.exp x - 1 - x) := by rw [hcancel]; ring
  linarith

/-- Global order-$1$ coarse truncation defect Lipschitz bound on all of $\mathbb{R}$: for every
$\Delta T > 0$, `nonlinearForwardEuler ΔT` and `nonlinearExactFlow ΔT` satisfy
`HasCoarseDefectBound` with $C_1 = \exp(\Delta T) / 2$ and $p = 1$. -/
theorem hasCoarseDefectBound_nonlinearForwardEuler {ΔT : ℝ} (hΔT : 0 < ΔT) :
    HasCoarseDefectBound (nonlinearForwardEuler ΔT) (nonlinearExactFlow ΔT)
      (Real.exp ΔT / 2) ΔT 1 := by
  rw [hasCoarseDefectBound_iff]
  refine ⟨div_pos (Real.exp_pos ΔT) zero_lt_two, hΔT, le_rfl, fun u v ↦ ?_⟩
  let D : ℝ → ℝ := fun x ↦ nonlinearExactFlow ΔT x - nonlinearForwardEuler ΔT x
  have hD_deriv : ∀ x : ℝ, ‖deriv D x‖ ≤ Real.exp ΔT - 1 - ΔT := by
    intro x
    rw [(hasDerivAt_nonlinearExactFlow_sub_nonlinearForwardEuler ΔT x).deriv, Real.norm_eq_abs]
    have hcosh_nonneg : 0 ≤ Real.cosh ΔT - 1 := sub_nonneg.mpr (Real.one_le_cosh ΔT)
    have hsinh_nonneg : 0 ≤ Real.sinh ΔT - ΔT :=
      sub_nonneg.mpr (Real.self_le_sinh_iff.mpr hΔT.le)
    have hfrac : |x / Real.sqrt (x ^ 2 + 2)| ≤ 1 := (abs_deriv_nonlinearScalarField_lt_one x).le
    calc
      |(Real.cosh ΔT - 1) + (Real.sinh ΔT - ΔT) * (x / Real.sqrt (x ^ 2 + 2))|
          ≤ |Real.cosh ΔT - 1| + |(Real.sinh ΔT - ΔT) * (x / Real.sqrt (x ^ 2 + 2))| :=
            abs_add_le _ _
      _ = (Real.cosh ΔT - 1) + (Real.sinh ΔT - ΔT) * |x / Real.sqrt (x ^ 2 + 2)| := by
            rw [abs_of_nonneg hcosh_nonneg, abs_mul, abs_of_nonneg hsinh_nonneg]
      _ ≤ (Real.cosh ΔT - 1) + (Real.sinh ΔT - ΔT) * 1 :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hfrac hsinh_nonneg)
      _ = (Real.cosh ΔT + Real.sinh ΔT) - 1 - ΔT := by ring
      _ = Real.exp ΔT - 1 - ΔT := by rw [Real.cosh_add_sinh]
  have hmvt : ‖D u - D v‖ ≤ (Real.exp ΔT - 1 - ΔT) * ‖u - v‖ :=
    convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ (hasDerivAt_nonlinearExactFlow_sub_nonlinearForwardEuler ΔT x).differentiableAt)
      (fun x _ ↦ hD_deriv x) (Set.mem_univ v) (Set.mem_univ u)
  exact hmvt.trans
    (mul_le_mul_of_nonneg_right (exp_sub_one_sub_le_half_exp_mul_sq hΔT.le) (norm_nonneg _))

end DefectAndRegime

/-! ### 5. End-to-End SParareal Convergence Bounds on the Nonlinear Scalar Benchmark -/

section BenchmarkConvergence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Exact finite-step prefix convergence of state-independent SParareal on the scalar nonlinear
benchmark: at every slice $n \le \min(k, N)$, the mean-square error vanishes identically. -/
theorem mse_nonlinearScalar_eq_zero_of_le (P : Measure Ω) (ΔT : ℝ) (N : ℕ)
    (ξ : ℕ → ℕ → Ω → ℝ) {k n : ℕ} (hnk : n ≤ k) (hnN : n ≤ N) :
    mse P (fun m ↦ nonlinearScalarSol (meshNode (-1) ΔT m))
      (spararealIter (nonlinearForwardEuler ΔT) (nonlinearExactFlow ΔT) 5 ξ) k n = 0 :=
  mse_spararealIter_eq_zero_of_le P
    (by rw [meshNode_zero, nonlinearScalarSol_neg_one])
    (isExactFlowOn_nonlinearScalarSol ΔT N) ξ hnk hnN

/-- `doubleRecBound` mean-square error estimate for state-independent SParareal applied to the
scalar nonlinear ODE $u' = \sqrt{u^2 + 2}$ with $u(-1) = 5$, holding for all $k \ge 1$ and
$n \le N$. -/
theorem mse_nonlinearScalar_le_doubleRecBound [IsProbabilityMeasure P] {N : ℕ}
    {ξ : ℕ → ℕ → Ω → ℝ} {C₂ ΔT q : ℝ} {rMax : ℕ∞}
    (hMom : HasBoundedMoments P ξ C₂ ΔT q rMax) (hr₂ : (2 : ℕ∞) ≤ rMax)
    {k n : ℕ} (hk : 1 ≤ k) (hn : n ≤ N) :
    mse P (fun m ↦ nonlinearScalarSol (meshNode (-1) ΔT m))
        (spararealIter (nonlinearForwardEuler ΔT) (nonlinearExactFlow ΔT) 5 ξ) k n ≤
      doubleRecBound
        (spararealConstA (Real.exp ΔT / 2) ΔT 1 *
          maxMse P (fun m ↦ nonlinearScalarSol (meshNode (-1) ΔT m))
            (spararealIter (nonlinearForwardEuler ΔT) (nonlinearExactFlow ΔT) 5 ξ) N 0)
        (spararealConstA (Real.exp ΔT / 2) ΔT 1)
        (spararealConstB (1 + ΔT) ΔT)
        (spararealConstLambda C₂ ΔT q) k n :=
  mse_spararealIter_le_doubleRecBound
    (by rw [meshNode_zero, nonlinearScalarSol_neg_one])
    (isExactFlowOn_nonlinearScalarSol ΔT N)
    (hasCoarseDefectBound_nonlinearForwardEuler hMom.step_pos)
    (hasPropagatorLipschitz_nonlinearForwardEuler hMom.step_pos)
    hMom hr₂ hk hn

/-- End-to-end superlinear mean-square error bound for state-independent SParareal applied to the
scalar nonlinear ODE $u'(t) = \sqrt{u(t)^2 + 2}$ with initial state $u(-1) = 5$, coarse propagator
`nonlinearForwardEuler ΔT`, and fine propagator `nonlinearExactFlow ΔT` ($C_1 = \exp(\Delta T) / 2$,
$L_G = 1 + \Delta T$, $p = 1$), valid for any perturbation family satisfying
`HasBoundedMoments P ξ C₂ ΔT q rMax` with $(2 : \mathbb{N}_\infty) \le r_{\max}$ and any
$2 \le k \le n \le N$. -/
theorem superlinear_bound_nonlinearScalar [IsProbabilityMeasure P] {N : ℕ}
    {ξ : ℕ → ℕ → Ω → ℝ} {C₂ ΔT q : ℝ} {rMax : ℕ∞}
    (hMom : HasBoundedMoments P ξ C₂ ΔT q rMax) (hr₂ : (2 : ℕ∞) ≤ rMax)
    {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n ≤ N) :
    mse P (fun m ↦ nonlinearScalarSol (meshNode (-1) ΔT m))
        (spararealIter (nonlinearForwardEuler ΔT) (nonlinearExactFlow ΔT) 5 ξ) k n ≤
      (spararealConstA (Real.exp ΔT / 2) ΔT 1 *
          maxMse P (fun m ↦ nonlinearScalarSol (meshNode (-1) ΔT m))
            (spararealIter (nonlinearForwardEuler ΔT) (nonlinearExactFlow ΔT) 5 ξ) N 0) *
          spararealConstA (Real.exp ΔT / 2) ΔT 1 ^ (k - 1) *
          (∑ ℓ ∈ Finset.Iic (n - k),
            (Nat.choose (ℓ + k - 1) ℓ : ℝ) * spararealConstB (1 + ΔT) ΔT ^ ℓ) +
        spararealConstLambda C₂ ΔT q *
          ∑ j ∈ Finset.Iic (k - 2), ∑ ℓ ∈ Finset.Iic (n - (j + 1)),
            (Nat.choose (ℓ + j) ℓ : ℝ) *
              spararealConstA (Real.exp ΔT / 2) ΔT 1 ^ j *
              spararealConstB (1 + ΔT) ΔT ^ ℓ :=
  superlinear_bound
    (by rw [meshNode_zero, nonlinearScalarSol_neg_one])
    (isExactFlowOn_nonlinearScalarSol ΔT N)
    (hasCoarseDefectBound_nonlinearForwardEuler hMom.step_pos)
    (hasPropagatorLipschitz_nonlinearForwardEuler hMom.step_pos)
    hMom hr₂ hk hkn hn

/-- Non-vacuity witness on the benchmark horizon $N = 20$ and step size
$\Delta T = \mathrm{meshStep}(-1, 1, 20) = 1 / 10$: for every noise exponent $q \ge 0$, there exist
a probability measure on $\mathbb{R}$ and a non-constant perturbation family satisfying all
hypotheses of `Papers.arxiv_2211_05496.superlinear_bound_nonlinearScalar` up to moment order
$r_{\max} = \top$. -/
theorem exists_witness_nonlinearScalar_benchmark {q : ℝ} (hq : 0 ≤ q) :
    ∃ (P : Measure ℝ) (ξ : ℕ → ℕ → ℝ → ℝ),
      IsProbabilityMeasure P ∧
        (∃ ω₁ ω₂ : ℝ, ξ 1 2 ω₁ ≠ ξ 1 2 ω₂) ∧
        HasBoundedMoments P ξ 1 (meshStep (-1) 1 20) q ⊤ := by
  let ΔT : ℝ := meshStep (-1) 1 20
  have hΔT : 0 < ΔT := by
    dsimp only [ΔT]
    rw [meshStep_neg_one_one_twenty]
    norm_num
  let scale : ℝ := ΔT ^ (q + (1 : ℝ) / 2)
  have hscale_pos : 0 < scale := Real.rpow_pos_of_pos hΔT _
  let ξ : ℕ → ℕ → ℝ → ℝ := fun _ _ ω ↦ Real.sin ω * scale
  refine ⟨ProbabilityTheory.gaussianReal 0 1, ξ, inferInstance, ?_, ?_⟩
  · refine ⟨0, Real.pi / 2, ?_⟩
    dsimp only [ξ]
    rw [Real.sin_zero, Real.sin_pi_div_two, zero_mul, one_mul]
    exact hscale_pos.ne
  · rw [hasBoundedMoments_iff]
    refine ⟨zero_lt_one, hΔT, hq, ?_, fun k n r _ _ _ _ ↦ ?_⟩
    · intro _ _
      exact (Real.continuous_sin.mul continuous_const).measurable.aestronglyMeasurable
    · have hmeas : AEStronglyMeasurable (fun ω : ℝ ↦ ‖ξ k n ω‖ ^ r)
          (ProbabilityTheory.gaussianReal 0 1) :=
        ((Real.continuous_sin.mul continuous_const).norm.pow r).measurable.aestronglyMeasurable
      have hpw : ∀ ω : ℝ, ‖ξ k n ω‖ ^ r ≤ (1 * scale) ^ r := by
        intro ω
        dsimp only [ξ]
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hscale_pos.le]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one ω) hscale_pos.le) r
      refine ⟨Integrable.mono' (integrable_const ((1 * scale) ^ r)) hmeas (ae_of_all _ fun ω ↦ ?_),
        ?_⟩
      · rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) r)]
        exact hpw ω
      · calc
          (∫ ω, ‖ξ k n ω‖ ^ r ∂ProbabilityTheory.gaussianReal 0 1)
              ≤ ∫ _ : ℝ, (1 * scale) ^ r ∂ProbabilityTheory.gaussianReal 0 1 :=
                integral_mono_of_nonneg (ae_of_all _ fun _ ↦ pow_nonneg (norm_nonneg _) r)
                  (integrable_const _) (ae_of_all _ hpw)
          _ = (1 * scale) ^ r := by rw [integral_const, probReal_univ, one_smul]

end BenchmarkConvergence

end Papers.arxiv_2211_05496

end
