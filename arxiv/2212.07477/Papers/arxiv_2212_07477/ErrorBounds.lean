module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadim Saad, Gaurav Gupta, Shima Alizadeh,
   Danielle C. Maddix, "Guiding continuous operator learning through Physics-based boundary
   constraints", arXiv:2212.07477 (v2), https://arxiv.org/abs/2212.07477. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07477.ContinuousKernel
public import Papers.arxiv_2212_07477.KernelMatrices

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error Bounds and Boundedness Theorem (Theorem 3)

Formalization of Section 3.2 (`thm:boundedness`, `src/methods.tex:109-117`) and Appendix C.4
(`appssec:proof_thm_bounded`, `src/appendix.tex:449-641`) of Saad, Gupta, Alizadeh, and Maddix,
*Guiding continuous operator learning through Physics-based boundary constraints*
(`arXiv:2212.07477v2`), proved under standard Lean axioms.

## Main declarations

- **Periodic**: `periodicContinuousKernel`, `lemma_error_periodic_continuous` (`_norm`, `_half`),
  `periodic_error_factor_min`, `periodic_error_half_counterexample`,
  `lemma_error_periodic_discrete` (`_half`), `periodic_discrete_corollary_half_counterexample`.
- **Dirichlet**: `dirichletContinuousPiecewiseKernel`, `dirichletContinuousSchurKernel`,
  `lemma_error_dirichlet_piecewise` (`_norm`), `dirichlet_piecewise_eq_counterexample`,
  `lemma_error_dirichlet_schur` (`_norm`), `dirichlet_schur_witness_eq`,
  `lemma_error_dirichlet_discrete` (`_diag`).
- **Neumann**: `lemma_error_neumann`, `lemma_error_neumann_le`.
- **Boundedness & FNO triangle**: `DiscreteBoundaryCondition.discreteErrorBound`,
  `mulVec_sub_norm_le_frobenius`, `theorem_boundedness`,
  `theorem_boundedness_true_solution_triangle`, `theorem_boundedness_discrete_true_solution`,
  `dense_3x3_discrete_error_witness`.

## Source correspondence

- `src/methods.tex:109-117` (Theorem 3, universal FNO triangle remark).
- `src/appendix.tex:449-641` (Lemma 5 and Corollary 1, Lemma 6 and Corollary 2, Lemma 7, and
  proof of Theorem 3).

## Formalization notes

- In `arXiv:2212.07477v2` (Lemma 5, `src/appendix.tex:470`), the minimized periodic factor is
  stated as $1/2$ instead of $1/\sqrt{2}$; likewise Corollary 1 (`src/appendix.tex:508`) states
  $\|u - \tilde u\|_2 \le \frac{1}{2}|u[0] - \tilde u[0]|$ instead of
  $\sqrt{2}\,|u[0] - \tilde u[0]|$ (`periodic_error_half_counterexample`,
  `periodic_discrete_corollary_half_counterexample`).
- In `arXiv:2212.07477v2` (Lemma 6, `src/appendix.tex:517-529`), the piecewise kernel without
  interior Schur update yields $\|u - \tilde u\|_{L^2} = |u(x_0,t) - \alpha_{\mathrm{D}}(x_0,t)|$
  (`lemma_error_dirichlet_piecewise`), whereas the Schur formula (`src/appendix.tex:526`) holds
  for `dirichletContinuousSchurKernel` under atomic boundary mass $\mu(\{x_0\}) = 1$
  (`lemma_error_dirichlet_schur`, `dirichlet_piecewise_eq_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_07477

open Finset Matrix

private theorem integral_eq_two_atoms {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] (μ : MeasureTheory.Measure E) {x₀ x₁ : E}
    (hμ₀ : μ {x₀} = 1) (hμ₁ : μ {x₁} = 1) (hne : x₀ ≠ x₁)
    (f : E → ℝ) (hf : ∀ x, x ≠ x₀ → x ≠ x₁ → f x = 0) :
    ∫ x, f x ∂μ = f x₀ + f x₁ := by
  let g₀ : E → ℝ := Set.indicator {x₀} (fun _ ↦ f x₀)
  let g₁ : E → ℝ := Set.indicator {x₁} (fun _ ↦ f x₁)
  have hfg : f = fun x ↦ g₀ x + g₁ x := by
    ext x; by_cases hx₀ : x = x₀
    · subst hx₀; simp [g₀, g₁, hne]
    · by_cases hx₁ : x = x₁
      · subst hx₁; simp [g₀, g₁, hne.symm]
      · simp [g₀, g₁, hx₀, hx₁, hf x hx₀ hx₁]
  have hi : ∀ {a : E} (hμ : μ {a} = 1) (c : ℝ),
      MeasureTheory.Integrable (Set.indicator {a} (fun _ ↦ c)) μ := fun hμ _ ↦
    (MeasureTheory.integrable_indicator_iff (measurableSet_singleton _)).mpr
      (MeasureTheory.integrableOn_singleton eNorm_ne_top (by simp [hμ]))
  rw [show ∫ x, f x ∂μ = ∫ x, (g₀ x + g₁ x) ∂μ by rw [hfg],
    MeasureTheory.integral_add (hi hμ₀ _) (hi hμ₁ _)]
  simp [MeasureTheory.integral_indicator_const _ (measurableSet_singleton _),
    MeasureTheory.measureReal_def, hμ₀, hμ₁]

private theorem euclideanSpace_norm_toLp {N : ℕ} (v : Fin N → ℝ) :
    ‖WithLp.toLp 2 v‖ = √(∑ i : Fin N, v i ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs])

private theorem zero_ne_lastIdx_eb {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    (0 : Fin N) ≠ ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ := by
  intro h; have hv := congrArg Fin.val h; simp at hv; omega

private theorem dirac_zero_one_props :
    let μ : MeasureTheory.Measure ℝ := MeasureTheory.Measure.dirac 0 + MeasureTheory.Measure.dirac 1
    μ {0} = 1 ∧ μ {1} = 1 ∧ ∀ f : ℝ → ℝ, ∫ y, f y ∂μ = f 0 + f 1 := by
  intro μ
  refine ⟨by simp [μ, MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ))],
    by simp [μ, MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ))], fun f ↦ ?_⟩
  rw [MeasureTheory.integral_add_measure (MeasureTheory.integrable_dirac (by simp))
    (MeasureTheory.integrable_dirac (by simp))]; simp

/-! ### 1. Periodic Error Bounds -/

/-- Piecewise periodic-corrected continuous kernel matching $\alpha K(x_0, y) + \beta K(x_1, y)$
at both boundary points $x_0, x_1$ and preserving $K(x, y)$ elsewhere. -/
def periodicContinuousKernel {E : Type*} [DecidableEq E] (K : E → E → ℝ)
    (x₀ x₁ : E) (α β : ℝ) (x y : E) : ℝ :=
  if x = x₀ ∨ x = x₁ then α * K x₀ y + β * K x₁ y else K x y

/-- Unfolding lemma for `periodicContinuousKernel`. -/
theorem periodicContinuousKernel_def {E : Type*} [DecidableEq E] (K : E → E → ℝ)
    (x₀ x₁ : E) (α β : ℝ) : periodicContinuousKernel K x₀ x₁ α β =
      fun x y ↦ if x = x₀ ∨ x = x₁ then α * K x₀ y + β * K x₁ y else K x y := by rfl

/-- Pointwise evaluation formula for `periodicContinuousKernel`. -/
@[simp, grind =]
theorem periodicContinuousKernel_apply {E : Type*} [DecidableEq E] (K : E → E → ℝ)
    (x₀ x₁ : E) (α β : ℝ) (x y : E) : periodicContinuousKernel K x₀ x₁ α β x y =
      if x = x₀ ∨ x = x₁ then α * K x₀ y + β * K x₁ y else K x y := by rfl

private theorem integralKernelOp_periodicContinuous_bdy {E : Type*} [MeasurableSpace E]
    [DecidableEq E] (μ : MeasureTheory.Measure E) (K : E → E → ℝ) (u₀ : E → ℝ)
    {x₀ x₁ x : E} (hx : x = x₀ ∨ x = x₁) (α β : ℝ)
    (hInt₀ : MeasureTheory.Integrable (fun y ↦ K x₀ y * u₀ y) μ)
    (hInt₁ : MeasureTheory.Integrable (fun y ↦ K x₁ y * u₀ y) μ) :
    integralKernelOp μ (periodicContinuousKernel K x₀ x₁ α β) u₀ x =
      α * integralKernelOp μ K u₀ x₀ + β * integralKernelOp μ K u₀ x₁ := by
  simp only [integralKernelOp_apply, periodicContinuousKernel_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  rw [show (fun y ↦ (α * K x₀ y + β * K x₁ y) * u₀ y) =
      fun y ↦ α * (K x₀ y * u₀ y) + β * (K x₁ y * u₀ y) by ext y; ring,
    MeasureTheory.integral_add (hInt₀.const_mul α) (hInt₁.const_mul β),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

/-- Continuous periodic kernel $L^2(\mu)$ squared error identity when $\mu(\{x_0\}) =
\mu(\{x_1\}) = 1$, $x_0 \ne x_1$, and $\alpha + \beta = 1$. -/
theorem lemma_error_periodic_continuous {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E] (μ : MeasureTheory.Measure E)
    (K : E → E → ℝ) (u₀ : E → ℝ) (x₀ x₁ : E) (α β : ℝ)
    (hμ₀ : μ {x₀} = 1) (hμ₁ : μ {x₁} = 1) (hne : x₀ ≠ x₁) (hsum : α + β = 1)
    (hInt₀ : MeasureTheory.Integrable (fun y ↦ K x₀ y * u₀ y) μ)
    (hInt₁ : MeasureTheory.Integrable (fun y ↦ K x₁ y * u₀ y) μ) :
    ∫ x, (integralKernelOp μ K u₀ x -
      integralKernelOp μ (periodicContinuousKernel K x₀ x₁ α β) u₀ x) ^ 2 ∂μ =
      ((1 - α) ^ 2 + (1 - β) ^ 2) *
        (integralKernelOp μ K u₀ x₀ - integralKernelOp μ K u₀ x₁) ^ 2 := by
  let u := integralKernelOp μ K u₀
  let uBdy := integralKernelOp μ (periodicContinuousKernel K x₀ x₁ α β) u₀
  have hf : ∀ x, x ≠ x₀ → x ≠ x₁ → (u x - uBdy x) ^ 2 = 0 := fun x hx₀ hx₁ ↦ by
    have hu : uBdy x = u x := by
      simp only [uBdy, u, integralKernelOp_apply]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [hx₀, hx₁])
    rw [hu, sub_self, sq, mul_zero]
  rw [integral_eq_two_atoms μ hμ₀ hμ₁ hne (fun x ↦ (u x - uBdy x) ^ 2) hf]
  dsimp only [uBdy, u]
  rw [integralKernelOp_periodicContinuous_bdy μ K u₀ (Or.inl rfl) α β hInt₀ hInt₁,
    integralKernelOp_periodicContinuous_bdy μ K u₀ (Or.inr rfl) α β hInt₀ hInt₁,
    show integralKernelOp μ K u₀ x₀ - (α * integralKernelOp μ K u₀ x₀ +
      β * integralKernelOp μ K u₀ x₁) =
        (1 - α) * (integralKernelOp μ K u₀ x₀ - integralKernelOp μ K u₀ x₁) by
      rw [show β = 1 - α by linarith]; ring,
    show integralKernelOp μ K u₀ x₁ - (α * integralKernelOp μ K u₀ x₀ +
      β * integralKernelOp μ K u₀ x₁) =
        (1 - β) * (integralKernelOp μ K u₀ x₁ - integralKernelOp μ K u₀ x₀) by
      rw [show α = 1 - β by linarith]; ring]
  ring

/-- Square-root $L^2(\mu)$ norm form of the continuous periodic error identity. -/
theorem lemma_error_periodic_continuous_norm {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E] (μ : MeasureTheory.Measure E)
    (K : E → E → ℝ) (u₀ : E → ℝ) (x₀ x₁ : E) (α β : ℝ)
    (hμ₀ : μ {x₀} = 1) (hμ₁ : μ {x₁} = 1) (hne : x₀ ≠ x₁) (hsum : α + β = 1)
    (hInt₀ : MeasureTheory.Integrable (fun y ↦ K x₀ y * u₀ y) μ)
    (hInt₁ : MeasureTheory.Integrable (fun y ↦ K x₁ y * u₀ y) μ) :
    √(∫ x, (integralKernelOp μ K u₀ x -
      integralKernelOp μ (periodicContinuousKernel K x₀ x₁ α β) u₀ x) ^ 2 ∂μ) =
      √((1 - α) ^ 2 + (1 - β) ^ 2) *
        |integralKernelOp μ K u₀ x₀ - integralKernelOp μ K u₀ x₁| := by
  rw [lemma_error_periodic_continuous μ K u₀ x₀ x₁ α β hμ₀ hμ₁ hne hsum hInt₀ hInt₁,
    Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]

/-- Under $\alpha + \beta = 1$, $(1 - \alpha)^2 + (1 - \beta)^2$ achieves its minimum $1/2$ at
$\alpha = \beta = 1/2$, with square-root factor $1 / \sqrt{2}$. -/
theorem periodic_error_factor_min (α β : ℝ) (hsum : α + β = 1) :
    (1 / 2 : ℝ) ≤ (1 - α) ^ 2 + (1 - β) ^ 2 ∧ (1 / √2 : ℝ) ≤ √((1 - α) ^ 2 + (1 - β) ^ 2) ∧
      (1 - (1 / 2 : ℝ)) ^ 2 + (1 - (1 / 2 : ℝ)) ^ 2 = 1 / 2 ∧
      √((1 - (1 / 2 : ℝ)) ^ 2 + (1 - (1 / 2 : ℝ)) ^ 2) = 1 / √2 := by
  have hmin : (1 / 2 : ℝ) ≤ (1 - α) ^ 2 + (1 - β) ^ 2 := by
    rw [show β = 1 - α by linarith]; nlinarith [sq_nonneg (α - 1 / 2)]
  have hhalf_sq : (1 - (1 / 2 : ℝ)) ^ 2 + (1 - (1 / 2 : ℝ)) ^ 2 = 1 / 2 := by norm_num
  have hhalf_sqrt : √((1 / 2 : ℝ)) = 1 / √2 := by rw [one_div, Real.sqrt_inv, ← one_div]
  exact ⟨hmin, hhalf_sqrt.symm.trans_le (Real.sqrt_le_sqrt hmin), hhalf_sq,
    by rw [hhalf_sq, hhalf_sqrt]⟩

/-- Minimized continuous periodic $L^2(\mu)$ norm at $\alpha = \beta = 1/2$, giving exact
factor $1 / \sqrt{2}$. -/
theorem lemma_error_periodic_continuous_half {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E] (μ : MeasureTheory.Measure E)
    (K : E → E → ℝ) (u₀ : E → ℝ) (x₀ x₁ : E)
    (hμ₀ : μ {x₀} = 1) (hμ₁ : μ {x₁} = 1) (hne : x₀ ≠ x₁)
    (hInt₀ : MeasureTheory.Integrable (fun y ↦ K x₀ y * u₀ y) μ)
    (hInt₁ : MeasureTheory.Integrable (fun y ↦ K x₁ y * u₀ y) μ) :
    √(∫ x, (integralKernelOp μ K u₀ x -
      integralKernelOp μ (periodicContinuousKernel K x₀ x₁ (1 / 2) (1 / 2)) u₀ x) ^ 2 ∂μ) =
      (1 / √2) * |integralKernelOp μ K u₀ x₀ - integralKernelOp μ K u₀ x₁| := by
  rw [lemma_error_periodic_continuous_norm μ K u₀ x₀ x₁ (1 / 2) (1 / 2) hμ₀ hμ₁ hne
    (by norm_num) hInt₀ hInt₁, (periodic_error_factor_min (1 / 2) (1 / 2) (by norm_num)).2.2.2]

/-- Counterexample showing that at $\alpha = \beta = 1/2$, the continuous periodic $L^2$ norm
strictly exceeds $\frac{1}{2} |u(x_0) - u(x_1)|$ whenever $u(x_0) \ne u(x_1)$. -/
theorem periodic_error_half_counterexample :
    let μ : MeasureTheory.Measure ℝ := MeasureTheory.Measure.dirac 0 + MeasureTheory.Measure.dirac 1
    let K : ℝ → ℝ → ℝ := fun x _ ↦ x
    let u₀ : ℝ → ℝ := fun _ ↦ 1
    let u := integralKernelOp μ K u₀
    let uBdy := integralKernelOp μ (periodicContinuousKernel K 0 1 (1 / 2) (1 / 2)) u₀
    μ {0} = 1 ∧ μ {1} = 1 ∧ √(∫ x, (u x - uBdy x) ^ 2 ∂μ) = (1 / √2) * |u 0 - u 1| ∧
      ¬ (√(∫ x, (u x - uBdy x) ^ 2 ∂μ) ≤ (1 / 2) * |u 0 - u 1|) := by
  intro μ K u₀ u uBdy
  obtain ⟨hμ₀, hμ₁, hint⟩ := dirac_zero_one_props
  have : MeasureTheory.IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hInt : ∀ x : ℝ, MeasureTheory.Integrable (fun y ↦ K x y * u₀ y) μ :=
    fun x ↦ by simp [K, u₀]
  have hnorm := lemma_error_periodic_continuous_half μ K u₀ 0 1 hμ₀ hμ₁ (by norm_num)
    (hInt 0) (hInt 1)
  have hu0 : u 0 = 0 := by simp [u, integralKernelOp_apply, K]
  have hu1 : u 1 = 2 := by
    simp only [u, integralKernelOp_apply, K, u₀, one_mul, μ]; rw [hint]; norm_num
  have hsqrt2_lt : √2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2_pos : 0 < √2 := by positivity
  refine ⟨hμ₀, hμ₁, hnorm, ?_⟩
  rw [hnorm, show |u 0 - u 1| = 2 by rw [hu0, hu1]; norm_num]
  nlinarith [one_div_mul_cancel hsqrt2_pos.ne']

/-- Discrete periodic error formula: for $2 \le N$ and $\alpha + \beta = 1$,
$\|u - \tilde u\|_2 = \sqrt{(1 - \alpha)^2 + (1 - \beta)^2}\,|u_0 - u_{N-1}|$. -/
theorem lemma_error_periodic_discrete {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (K : Matrix (Fin N) (Fin N) ℝ) (u₀ : Fin N → ℝ) (α β : ℝ) (hsum : α + β = 1) :
    let u := K *ᵥ u₀
    let uBdy := periodicCorrectedKernel K α β *ᵥ u₀
    ‖WithLp.toLp 2 (u - uBdy)‖ = √((1 - α) ^ 2 + (1 - β) ^ 2) *
      |u 0 - u ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩| := by
  intro u uBdy
  let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
  have hu0 : uBdy 0 = α * u 0 + β * u last := by
    simp only [uBdy, u, Matrix.mulVec, dotProduct]
    simp_rw [periodicCorrectedKernel_zero hN K α β, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]; rfl
  have huL : uBdy last = α * u 0 + β * u last := by
    dsimp only [uBdy]; rw [← lemma_periodic hN K α β u₀]; exact hu0
  have hint : ∀ i : Fin N, i ≠ 0 → i ≠ last → uBdy i = u i := fun i hi0 hiL ↦ by
    simp only [uBdy, u, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [periodicCorrectedKernel_interior K α β hi0 hiL j]
  have hsum_sq : ∑ i : Fin N, (u i - uBdy i) ^ 2 =
      ((1 - α) ^ 2 + (1 - β) ^ 2) * (u 0 - u last) ^ 2 := by
    rw [sum_eq_add_erase _ 0, ← Finset.add_sum_erase (Finset.univ.erase 0) _
      (Finset.mem_erase.mpr ⟨(zero_ne_lastIdx_eb hN).symm, Finset.mem_univ last⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase (0 : Fin N)).erase last, (u i - uBdy i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hint i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          (Finset.mem_erase.mp hi).1, sub_self, sq, mul_zero]
    rw [hrest, add_zero, hu0, huL,
      show u 0 - (α * u 0 + β * u last) = (1 - α) * (u 0 - u last) by
        rw [show β = 1 - α by linarith]; ring,
      show u last - (α * u 0 + β * u last) = (1 - β) * (u last - u 0) by
        rw [show α = 1 - β by linarith]; ring]
    ring
  rw [euclideanSpace_norm_toLp]; simp_rw [Pi.sub_apply]
  rw [hsum_sq, Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]

/-- Discrete periodic error at $\alpha = \beta = 1/2$:
$\|u - \tilde u\|_2 = \frac{1}{\sqrt{2}} |u_0 - u_{N-1}| = \sqrt{2} |u_0 - \tilde u_0|$. -/
theorem lemma_error_periodic_discrete_half {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (K : Matrix (Fin N) (Fin N) ℝ) (u₀ : Fin N → ℝ) :
    let u := K *ᵥ u₀
    let uBdy := periodicCorrectedKernel K (1 / 2) (1 / 2) *ᵥ u₀
    ‖WithLp.toLp 2 (u - uBdy)‖ =
        (1 / √2) * |u 0 - u ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩| ∧
      ‖WithLp.toLp 2 (u - uBdy)‖ = √2 * |u 0 - uBdy 0| := by
  intro u uBdy
  let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
  have h1 : ‖WithLp.toLp 2 (u - uBdy)‖ = (1 / √2) * |u 0 - u last| := by
    rw [show ‖WithLp.toLp 2 (u - uBdy)‖ = ‖WithLp.toLp 2 (K *ᵥ u₀ -
        periodicCorrectedKernel K (1 / 2) (1 / 2) *ᵥ u₀)‖ from rfl,
      lemma_error_periodic_discrete hN K u₀ (1 / 2) (1 / 2) (by norm_num),
      (periodic_error_factor_min (1 / 2) (1 / 2) (by norm_num)).2.2.2]
  have hu0 : uBdy 0 = (1 / 2) * u 0 + (1 / 2) * u last := by
    simp only [uBdy, u, Matrix.mulVec, dotProduct]
    simp_rw [periodicCorrectedKernel_zero hN K (1 / 2) (1 / 2), add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]; rfl
  refine ⟨h1, ?_⟩
  rw [h1, show |u 0 - u last| = 2 * |u 0 - uBdy 0| by
    rw [show u 0 - u last = 2 * (u 0 - uBdy 0) by rw [hu0]; ring, abs_mul,
      show |(2 : ℝ)| = 2 by norm_num],
    show (1 / √2 : ℝ) * (2 * |u 0 - uBdy 0|) = ((1 / √2) * 2) * |u 0 - uBdy 0| by ring,
    show (1 / √2 : ℝ) * 2 = √2 by
      rw [one_div, inv_mul_eq_div, div_eq_iff (by positivity), Real.mul_self_sqrt (by norm_num)]]

/-- Concrete $N = 2$ counterexample refuting the $1/2$ discrete periodic bound
$\|u - \tilde u\|_2 \le \frac{1}{2}|u_0 - \tilde u_0|$. -/
theorem periodic_discrete_corollary_half_counterexample :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 1]]
    let u₀ : Fin 2 → ℝ := ![1, 0]
    let u := K *ᵥ u₀
    let uBdy := periodicCorrectedKernel K (1 / 2) (1 / 2) *ᵥ u₀
    ‖WithLp.toLp 2 (u - uBdy)‖ = √2 * |u 0 - uBdy 0| ∧
      ¬ (‖WithLp.toLp 2 (u - uBdy)‖ ≤ (1 / 2) * |u 0 - uBdy 0|) := by
  intro K u₀ u uBdy
  have hhalf := (lemma_error_periodic_discrete_half (by norm_num : 2 ≤ 2) K u₀).2
  have hu0 : u 0 = 2 := by simp [u, K, u₀]
  have huBdy0 : uBdy 0 = 3 / 2 := by
    simp only [uBdy, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      periodicCorrectedKernel_zero (by norm_num : 2 ≤ 2) K (1 / 2) (1 / 2)]; norm_num [K, u₀]
  have h2 : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hhalf, ?_⟩
  rw [hhalf, show |u 0 - uBdy 0| = 1 / 2 by rw [hu0, huBdy0]; norm_num]; linarith

/-! ### 2. Dirichlet Error Bounds -/

/-- Piecewise continuous Dirichlet kernel setting row $x_0$ to $C \mathbf{1}_{\{x_0\}}(y)$
without modifying rows $x \ne x_0$. -/
def dirichletContinuousPiecewiseKernel {E : Type*} [DecidableEq E] (K : E → E → ℝ)
    (x₀ : E) (C : ℝ) (x y : E) : ℝ :=
  if x = x₀ then (if y = x₀ then C else 0) else K x y

/-- Unfolding lemma for `dirichletContinuousPiecewiseKernel`. -/
theorem dirichletContinuousPiecewiseKernel_def {E : Type*} [DecidableEq E] (K : E → E → ℝ)
    (x₀ : E) (C : ℝ) : dirichletContinuousPiecewiseKernel K x₀ C =
      fun x y ↦ if x = x₀ then (if y = x₀ then C else 0) else K x y := by rfl

/-- Pointwise evaluation formula for `dirichletContinuousPiecewiseKernel`. -/
@[simp, grind =]
theorem dirichletContinuousPiecewiseKernel_apply {E : Type*} [DecidableEq E] (K : E → E → ℝ)
    (x₀ : E) (C : ℝ) (x y : E) : dirichletContinuousPiecewiseKernel K x₀ C x y =
      if x = x₀ then (if y = x₀ then C else 0) else K x y := by rfl

/-- Schur-corrected continuous Dirichlet kernel: sets row $x_0$ to $C \mathbf{1}_{\{x_0\}}(y)$
and subtracts $K(x, x_0) K(x_0, y) / K(x_0, x_0)$ on $x \ne x_0, y \ne x_0$. -/
def dirichletContinuousSchurKernel {E : Type*} [DecidableEq E] (K : E → E → ℝ)
    (x₀ : E) (C : ℝ) (x y : E) : ℝ :=
  if x = x₀ then (if y = x₀ then C else 0)
  else if y = x₀ then K x x₀ else K x y - (K x x₀ * K x₀ y) / K x₀ x₀

/-- Unfolding lemma for `dirichletContinuousSchurKernel`. -/
theorem dirichletContinuousSchurKernel_def {E : Type*} [DecidableEq E] (K : E → E → ℝ)
    (x₀ : E) (C : ℝ) : dirichletContinuousSchurKernel K x₀ C = fun x y ↦
      if x = x₀ then (if y = x₀ then C else 0)
      else if y = x₀ then K x x₀ else K x y - (K x x₀ * K x₀ y) / K x₀ x₀ := by rfl

/-- Pointwise evaluation formula for `dirichletContinuousSchurKernel`. -/
@[simp, grind =]
theorem dirichletContinuousSchurKernel_apply {E : Type*} [DecidableEq E] (K : E → E → ℝ)
    (x₀ : E) (C : ℝ) (x y : E) : dirichletContinuousSchurKernel K x₀ C x y =
      if x = x₀ then (if y = x₀ then C else 0)
      else if y = x₀ then K x x₀ else K x y - (K x x₀ * K x₀ y) / K x₀ x₀ := by rfl

private theorem integralKernelOp_dirichlet_row_zero {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E] (μ : MeasureTheory.Measure E)
    {x₀ : E} (hμ : μ {x₀} = 1) (K_bdy : E → E → ℝ) (u₀ : E → ℝ) (α₀ αt : ℝ)
    (hα₀ : α₀ ≠ 0) (hu₀ : u₀ x₀ = α₀)
    (hrow : ∀ y, K_bdy x₀ y = if y = x₀ then αt / α₀ else 0) :
    integralKernelOp μ K_bdy u₀ x₀ = αt := by
  rw [integralKernelOp_apply, integral_eq_at_atom_of_eq_zero_ne μ hμ (fun y ↦ K_bdy x₀ y * u₀ y)
    fun y hy ↦ by simp [hrow y, hy], hrow x₀, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hu₀,
    div_mul_cancel₀ _ hα₀]

/-- Squared $L^2(\mu)$ error for `dirichletContinuousPiecewiseKernel`: since rows $x \ne x_0$ are
unchanged, the error concentrates solely at the boundary atom $x_0$. -/
theorem lemma_error_dirichlet_piecewise {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E] (μ : MeasureTheory.Measure E)
    (K : E → E → ℝ) (u₀ : E → ℝ) (x₀ : E) (α₀ αt : ℝ)
    (hμ : μ {x₀} = 1) (hα₀ : α₀ ≠ 0) (hu₀ : u₀ x₀ = α₀) :
    ∫ x, (integralKernelOp μ K u₀ x -
      integralKernelOp μ (dirichletContinuousPiecewiseKernel K x₀ (αt / α₀)) u₀ x) ^ 2 ∂μ =
      (integralKernelOp μ K u₀ x₀ - αt) ^ 2 := by
  let Kpw := dirichletContinuousPiecewiseKernel K x₀ (αt / α₀)
  let u := integralKernelOp μ K u₀
  let uBdy := integralKernelOp μ Kpw u₀
  have hu0 : uBdy x₀ = αt :=
    integralKernelOp_dirichlet_row_zero μ hμ Kpw u₀ α₀ αt hα₀ hu₀ fun y ↦ by simp [Kpw]
  have hf : ∀ x, x ≠ x₀ → (u x - uBdy x) ^ 2 = 0 := fun x hx ↦ by
    have hu : uBdy x = u x := by
      simp only [uBdy, u, integralKernelOp_apply]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [Kpw, hx])
    rw [hu, sub_self, sq, mul_zero]
  rw [integral_eq_at_atom_of_eq_zero_ne μ hμ (fun x ↦ (u x - uBdy x) ^ 2) hf, hu0]

/-- Norm form of `lemma_error_dirichlet_piecewise`:
$\|u - \tilde u_{\mathrm{pw}}\|_{L^2(\mu)} = |u(x_0) - \alpha_t|$. -/
theorem lemma_error_dirichlet_piecewise_norm {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E] (μ : MeasureTheory.Measure E)
    (K : E → E → ℝ) (u₀ : E → ℝ) (x₀ : E) (α₀ αt : ℝ)
    (hμ : μ {x₀} = 1) (hα₀ : α₀ ≠ 0) (hu₀ : u₀ x₀ = α₀) :
    √(∫ x, (integralKernelOp μ K u₀ x -
      integralKernelOp μ (dirichletContinuousPiecewiseKernel K x₀ (αt / α₀)) u₀ x) ^ 2 ∂μ) =
      |integralKernelOp μ K u₀ x₀ - αt| := by
  rw [lemma_error_dirichlet_piecewise μ K u₀ x₀ α₀ αt hμ hα₀ hu₀, Real.sqrt_sq_eq_abs]

/-- Counterexample showing the piecewise continuous Dirichlet kernel (without interior Schur
update) gives $L^2$ error $2$, disagreeing with the Schur-term value $\sqrt{5}$. -/
theorem dirichlet_piecewise_eq_counterexample :
    let μ : MeasureTheory.Measure ℝ := MeasureTheory.Measure.dirac 0 + MeasureTheory.Measure.dirac 1
    let K : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let u₀ : ℝ → ℝ := fun _ ↦ 1
    let u := integralKernelOp μ K u₀
    let uPw := integralKernelOp μ (dirichletContinuousPiecewiseKernel K 0 0) u₀
    μ {0} = 1 ∧ √(∫ x, (u x - uPw x) ^ 2 ∂μ) = 2 ∧
      √((u 0 - 0) ^ 2 + (u 0 - K 0 0 * u₀ 0) ^ 2 * ((∫ x, K x 0 ^ 2 ∂μ) / K 0 0 ^ 2 - 1)) =
        √5 ∧
      √(∫ x, (u x - uPw x) ^ 2 ∂μ) ≠
        √((u 0 - 0) ^ 2 + (u 0 - K 0 0 * u₀ 0) ^ 2 * ((∫ x, K x 0 ^ 2 ∂μ) / K 0 0 ^ 2 - 1)) := by
  intro μ K u₀ u uPw
  obtain ⟨hμ₀, _, hint⟩ := dirac_zero_one_props
  have hu0 : u 0 = 2 := by
    simp only [u, integralKernelOp_apply, K, u₀, mul_one, μ]; rw [hint]; norm_num
  have hK2 : ∫ x, K x 0 ^ 2 ∂μ = 2 := by simp only [K, one_pow, μ]; rw [hint]; norm_num
  have hpw : √(∫ x, (u x - uPw x) ^ 2 ∂μ) = 2 := by
    have hp := lemma_error_dirichlet_piecewise_norm μ K u₀ 0 1 0 hμ₀ one_ne_zero (by simp [u₀])
    simp only [zero_div] at hp; rw [hp, show integralKernelOp μ K u₀ 0 = 2 from hu0]; norm_num
  have hschur : √((u 0 - 0) ^ 2 +
      (u 0 - K 0 0 * u₀ 0) ^ 2 * ((∫ x, K x 0 ^ 2 ∂μ) / K 0 0 ^ 2 - 1)) = √5 := by
    rw [hu0, hK2]; norm_num [K, u₀]
  refine ⟨hμ₀, hpw, hschur, ?_⟩
  rw [hpw, hschur]; intro heq
  have hsq := congrArg (fun t ↦ t ^ 2) heq
  norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at hsq

/-- Sharp $L^2(\mu)$ error identity for the continuous Dirichlet Schur kernel: separating the
boundary atom $\mu(\{x_0\}) = 1$ from $\{x_0\}^c$ via `integral_add_compl` yields the exact
squared error. -/
theorem lemma_error_dirichlet_schur {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E] (μ : MeasureTheory.Measure E)
    (K : E → E → ℝ) (u₀ : E → ℝ) (x₀ : E) (α₀ αt : ℝ)
    (hμ : μ {x₀} = 1) (hK₀ : K x₀ x₀ ≠ 0) (hα₀ : α₀ ≠ 0) (hu₀ : u₀ x₀ = α₀)
    (hK_L2 : MeasureTheory.MemLp (fun x ↦ K x x₀) 2 μ)
    (hInt : ∀ x, MeasureTheory.Integrable (fun y ↦ K x y * u₀ y) μ) :
    ∫ x, (integralKernelOp μ K u₀ x -
      integralKernelOp μ (dirichletContinuousSchurKernel K x₀ (αt / α₀)) u₀ x) ^ 2 ∂μ =
      (integralKernelOp μ K u₀ x₀ - αt) ^ 2 +
        (integralKernelOp μ K u₀ x₀ - K x₀ x₀ * u₀ x₀) ^ 2 *
          ((∫ x, K x x₀ ^ 2 ∂μ) / K x₀ x₀ ^ 2 - 1) := by
  let Ksc := dirichletContinuousSchurKernel K x₀ (αt / α₀)
  let u := integralKernelOp μ K u₀
  let uBdy := integralKernelOp μ Ksc u₀
  have hu0 : uBdy x₀ = αt :=
    integralKernelOp_dirichlet_row_zero μ hμ Ksc u₀ α₀ αt hα₀ hu₀ fun y ↦ by simp [Ksc]
  have hdiff_ne : ∀ x, x ≠ x₀ →
      u x - uBdy x = (K x x₀ / K x₀ x₀) * (u x₀ - K x₀ x₀ * u₀ x₀) := fun x hx ↦ by
    let c := K x x₀ / K x₀ x₀
    let g_ind : E → ℝ := Set.indicator {x₀} (fun _ ↦ c * (K x₀ x₀ * u₀ x₀))
    let diff : E → ℝ := fun y ↦ c * (K x₀ y * u₀ y) - g_ind y
    have hpt : ∀ y, K x y * u₀ y - Ksc x y * u₀ y = diff y := fun y ↦ by
      by_cases hy : y = x₀
      · subst hy; simp [Ksc, hx, diff, g_ind]
      · simp only [Ksc, hx, hy, ↓reduceIte, dirichletContinuousSchurKernel_apply, diff, g_ind, c]
        rw [Set.indicator_of_notMem (by simpa using hy)]; ring
    have hi_ind : MeasureTheory.Integrable g_ind μ :=
      (MeasureTheory.integrable_indicator_iff (measurableSet_singleton x₀)).mpr
        (MeasureTheory.integrableOn_singleton eNorm_ne_top (by simp [hμ]))
    have hi_sc : MeasureTheory.Integrable (fun y ↦ Ksc x y * u₀ y) μ := by
      rw [show (fun y ↦ Ksc x y * u₀ y) = fun y ↦ K x y * u₀ y - diff y by
        ext y; linarith [hpt y]]
      exact (hInt x).sub (((hInt x₀).const_mul c).sub hi_ind)
    have hsub : u x - uBdy x = ∫ y, diff y ∂μ := by
      simp only [u, uBdy, integralKernelOp_apply]
      rw [← MeasureTheory.integral_sub (hInt x) hi_sc]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)
    rw [hsub]; dsimp only [diff]
    rw [MeasureTheory.integral_sub ((hInt x₀).const_mul c) hi_ind, MeasureTheory.integral_const_mul,
      show ∫ y, g_ind y ∂μ = c * (K x₀ x₀ * u₀ x₀) by
        dsimp only [g_ind]; rw [MeasureTheory.integral_indicator_const _
          (measurableSet_singleton x₀), MeasureTheory.measureReal_def, hμ]; simp,
      ← mul_sub, ← integralKernelOp_apply]
  let A : ℝ := (u x₀ - K x₀ x₀ * u₀ x₀) ^ 2 / K x₀ x₀ ^ 2
  have hKsq_int : MeasureTheory.Integrable (fun x ↦ K x x₀ ^ 2) μ := hK_L2.integrable_sq
  have hKsq_split : ∫ x, K x x₀ ^ 2 ∂μ =
      K x₀ x₀ ^ 2 + ∫ x in ({x₀} : Set E)ᶜ, K x x₀ ^ 2 ∂μ := by
    rw [← MeasureTheory.integral_add_compl (measurableSet_singleton x₀) hKsq_int,
      MeasureTheory.integral_singleton, MeasureTheory.measureReal_def, hμ, ENNReal.toReal_one,
      one_smul]
  have hf_int : MeasureTheory.Integrable (fun x ↦ (u x - uBdy x) ^ 2) μ := by
    rw [← MeasureTheory.integrableOn_univ, ← Set.union_compl_self ({x₀} : Set E)]
    refine (MeasureTheory.integrableOn_singleton eNorm_ne_top (by simp [hμ])).union
      ((hKsq_int.const_mul A).integrableOn.congr_fun ?_ (measurableSet_singleton x₀).compl)
    intro x hx; dsimp only; rw [hdiff_ne x (by simpa using hx)]; dsimp only [A]; ring_nf
  have hcompl_val : ∫ x in ({x₀} : Set E)ᶜ, (u x - uBdy x) ^ 2 ∂μ =
      A * ∫ x in ({x₀} : Set E)ᶜ, K x x₀ ^ 2 ∂μ := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_singleton x₀).compl fun x hx ↦ ?_
    rw [hdiff_ne x (by simpa using hx)]; dsimp only [A]; ring_nf
  rw [← MeasureTheory.integral_add_compl (measurableSet_singleton x₀) hf_int,
    MeasureTheory.integral_singleton, MeasureTheory.measureReal_def, hμ, ENNReal.toReal_one,
    one_smul, hu0, hcompl_val, show ∫ x in ({x₀} : Set E)ᶜ, K x x₀ ^ 2 ∂μ =
      (∫ x, K x x₀ ^ 2 ∂μ) - K x₀ x₀ ^ 2 by linarith]
  dsimp only [A, u]; field_simp

/-- Square-root $L^2(\mu)$ norm form of `lemma_error_dirichlet_schur`. -/
theorem lemma_error_dirichlet_schur_norm {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E] (μ : MeasureTheory.Measure E)
    (K : E → E → ℝ) (u₀ : E → ℝ) (x₀ : E) (α₀ αt : ℝ)
    (hμ : μ {x₀} = 1) (hK₀ : K x₀ x₀ ≠ 0) (hα₀ : α₀ ≠ 0) (hu₀ : u₀ x₀ = α₀)
    (hK_L2 : MeasureTheory.MemLp (fun x ↦ K x x₀) 2 μ)
    (hInt : ∀ x, MeasureTheory.Integrable (fun y ↦ K x y * u₀ y) μ) :
    √(∫ x, (integralKernelOp μ K u₀ x -
      integralKernelOp μ (dirichletContinuousSchurKernel K x₀ (αt / α₀)) u₀ x) ^ 2 ∂μ) =
      √((integralKernelOp μ K u₀ x₀ - αt) ^ 2 +
        (integralKernelOp μ K u₀ x₀ - K x₀ x₀ * u₀ x₀) ^ 2 *
          ((∫ x, K x x₀ ^ 2 ∂μ) / K x₀ x₀ ^ 2 - 1)) := by
  rw [lemma_error_dirichlet_schur μ K u₀ x₀ α₀ αt hμ hK₀ hα₀ hu₀ hK_L2 hInt]

/-- Concrete witness instantiating `lemma_error_dirichlet_schur_norm` on $\mu = \delta_0 +
\delta_1$, $K \equiv 1$, $u_0 \equiv 1$, $\alpha_0 = 1$, $\alpha_t = 0$, verifying that the
Schur-corrected kernel gives $L^2(\mu)$ error $\sqrt{5}$ (while the piecewise kernel gives $2$). -/
theorem dirichlet_schur_witness_eq :
    let μ : MeasureTheory.Measure ℝ := MeasureTheory.Measure.dirac 0 + MeasureTheory.Measure.dirac 1
    let K : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let u₀ : ℝ → ℝ := fun _ ↦ 1
    let u := integralKernelOp μ K u₀
    let uSchur := integralKernelOp μ (dirichletContinuousSchurKernel K 0 0) u₀
    let uPw := integralKernelOp μ (dirichletContinuousPiecewiseKernel K 0 0) u₀
    √(∫ x, (u x - uSchur x) ^ 2 ∂μ) = √5 ∧ √(∫ x, (u x - uPw x) ^ 2 ∂μ) = 2 ∧
      √(∫ x, (u x - uSchur x) ^ 2 ∂μ) ≠ √(∫ x, (u x - uPw x) ^ 2 ∂μ) := by
  intro μ K u₀ u uSchur uPw
  obtain ⟨hμ₀, _, hint⟩ := dirac_zero_one_props
  have : MeasureTheory.IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hK_L2 : MeasureTheory.MemLp (fun x ↦ K x 0) 2 μ := MeasureTheory.memLp_const 1
  have hInt : ∀ x : ℝ, MeasureTheory.Integrable (fun y ↦ K x y * u₀ y) μ := fun _ ↦ by
    simp [K, u₀]
  have hschur := lemma_error_dirichlet_schur_norm μ K u₀ 0 1 0 hμ₀ one_ne_zero one_ne_zero
    (by simp [u₀]) hK_L2 hInt
  simp only [zero_div] at hschur
  have hu0 : integralKernelOp μ K u₀ 0 = 2 := by
    simp only [integralKernelOp_apply, K, u₀, mul_one, μ]; rw [hint]; norm_num
  have hK2 : ∫ x, K x 0 ^ 2 ∂μ = 2 := by simp only [K, one_pow, μ]; rw [hint]; norm_num
  have hS : √(∫ x, (u x - uSchur x) ^ 2 ∂μ) = √5 := by
    rw [hschur, hu0, hK2]; norm_num [K, u₀]
  have hP := dirichlet_piecewise_eq_counterexample.2.1
  refine ⟨hS, hP, ?_⟩
  rw [hS, hP]; intro heq
  have hsq := congrArg (fun t ↦ t ^ 2) heq
  norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at hsq

private theorem schur_offdiag_mulVec_sub {N : ℕ} [NeZero N]
    (K K_bdy : Matrix (Fin N) (Fin N) ℝ) (u₀ : Fin N → ℝ)
    (hcol0 : ∀ i, i ≠ 0 → K_bdy i 0 = K i 0)
    (hschur : ∀ i j, i ≠ 0 → j ≠ 0 → K_bdy i j = K i j - (1 / K 0 0) * K i 0 * K 0 j) :
    (∀ i, i ≠ 0 →
      (K *ᵥ u₀) i - (K_bdy *ᵥ u₀) i = (K i 0 / K 0 0) * ((K *ᵥ u₀) 0 - K 0 0 * u₀ 0)) ∧
      (∀ (_hK0 : K 0 0 ≠ 0),
        ∑ i ∈ Finset.univ.erase 0, ((K *ᵥ u₀) i - (K_bdy *ᵥ u₀) i) ^ 2 =
          ((K *ᵥ u₀) 0 - K 0 0 * u₀ 0) ^ 2 * ((∑ i : Fin N, K i 0 ^ 2 / K 0 0 ^ 2) - 1)) := by
  have hpt : ∀ i, i ≠ 0 →
      (K *ᵥ u₀) i - (K_bdy *ᵥ u₀) i = (K i 0 / K 0 0) * ((K *ᵥ u₀) 0 - K 0 0 * u₀ 0) := by
    intro i hi
    have hu0 : (K *ᵥ u₀) 0 - K 0 0 * u₀ 0 = ∑ j ∈ Finset.univ.erase 0, K 0 j * u₀ j := by
      rw [Matrix.mulVec, dotProduct, sum_eq_add_erase _ 0]; ring
    simp only [Matrix.mulVec, dotProduct] at hu0 ⊢
    rw [← Finset.sum_sub_distrib, sum_eq_add_erase _ 0, hcol0 i hi, sub_self, zero_add, hu0,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [← sub_mul, hschur i j hi (Finset.mem_erase.mp hj).1]; ring
  refine ⟨hpt, fun hK0 ↦ ?_⟩
  have hsum_er : ∑ i ∈ Finset.univ.erase 0, ((K *ᵥ u₀) i - (K_bdy *ᵥ u₀) i) ^ 2 =
      ((K *ᵥ u₀) 0 - K 0 0 * u₀ 0) ^ 2 * ∑ i ∈ Finset.univ.erase 0, K i 0 ^ 2 / K 0 0 ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hpt i (Finset.mem_erase.mp hi).1]; ring
  rw [hsum_er, show ∑ i : Fin N, K i 0 ^ 2 / K 0 0 ^ 2 =
      1 + ∑ i ∈ Finset.univ.erase 0, K i 0 ^ 2 / K 0 0 ^ 2 by
    rw [sum_eq_add_erase _ 0, div_self (pow_ne_zero 2 hK0)]]; ring

/-- Discrete Dirichlet $\ell^2$ error identity for `dirichletCorrectedKernel` applied to any
initial vector `u₀` satisfying `u₀ 0 = α₀ ≠ 0`. -/
theorem lemma_error_dirichlet_discrete {N : ℕ} [NeZero N]
    (K : Matrix (Fin N) (Fin N) ℝ) (u₀ : Fin N → ℝ) (α₀ αt : ℝ)
    (hK : K 0 0 ≠ 0) (hα : α₀ ≠ 0) (hu₀ : u₀ 0 = α₀) :
    let u := K *ᵥ u₀
    let uBdy := dirichletCorrectedKernel K (αt / α₀) *ᵥ u₀
    ‖WithLp.toLp 2 (u - uBdy)‖ = √((u 0 - αt) ^ 2 +
      (u 0 - K 0 0 * u₀ 0) ^ 2 * ((∑ i : Fin N, K i 0 ^ 2 / K 0 0 ^ 2) - 1)) := by
  intro u uBdy
  have hrow0 : uBdy 0 = αt := lemma_dirichlet K u₀ α₀ αt hK hα hu₀
  have hoff := (schur_offdiag_mulVec_sub K (dirichletCorrectedKernel K (αt / α₀)) u₀
    (fun i hi ↦ dirichletCorrectedKernel_ne_zero K _ hi)
    (fun i j hi hj ↦ dirichletCorrectedKernel_ne_ne K _ hi hj)).2 hK
  rw [euclideanSpace_norm_toLp]; simp_rw [Pi.sub_apply]
  rw [sum_eq_add_erase _ 0, hrow0, hoff]

/-- Diagonal-dominance specialization of `lemma_error_dirichlet_discrete`: when column `0` has
vanishing off-diagonal entries $K_{i,0} = 0$ ($i \ne 0$), the $\ell^2$ difference collapses to
$|u_0 - \alpha_t|$. -/
theorem lemma_error_dirichlet_discrete_diag {N : ℕ} [NeZero N]
    (K : Matrix (Fin N) (Fin N) ℝ) (u₀ : Fin N → ℝ) (α₀ αt : ℝ)
    (hK : K 0 0 ≠ 0) (hα : α₀ ≠ 0) (hu₀ : u₀ 0 = α₀) (hdiag : ∀ i : Fin N, i ≠ 0 → K i 0 = 0) :
    ‖WithLp.toLp 2 (K *ᵥ u₀ - dirichletCorrectedKernel K (αt / α₀) *ᵥ u₀)‖ =
      |(K *ᵥ u₀) 0 - αt| := by
  rw [lemma_error_dirichlet_discrete K u₀ α₀ αt hK hα hu₀,
    show ∑ i : Fin N, K i 0 ^ 2 / K 0 0 ^ 2 = 1 by
      rw [sum_eq_add_erase _ 0, div_self (pow_ne_zero 2 hK),
        Finset.sum_eq_zero fun i hi ↦ by simp [hdiag i (Finset.mem_erase.mp hi).1], add_zero],
    sub_self, mul_zero, add_zero, Real.sqrt_sq_eq_abs]

/-! ### 3. Neumann Error Bound -/

/-- Exact discrete Neumann $\ell^2$ error formula for `neumannCorrectedKernel`. -/
theorem lemma_error_neumann {N : ℕ} [NeZero N]
    (K : Matrix (Fin N) (Fin N) ℝ) (c u₀ : Fin N → ℝ) (αN : ℝ)
    (hK : K 0 0 ≠ 0) (hc0 : c 0 ≠ 0) (hu0 : u₀ 0 ≠ 0) :
    let u := K *ᵥ u₀
    let uBdy := neumannCorrectedKernel K (αN / (c 0 * u₀ 0)) c *ᵥ u₀
    let f₁ := u 0 - αN / c 0 + (1 / c 0) * ∑ k ∈ Finset.univ.erase 0, c k * u k +
      ∑ k ∈ Finset.univ.erase 0, (c k * K k 0) / (c 0 * K 0 0) * (K 0 0 * u₀ 0 - u 0)
    let f₂_sq := (u 0 - K 0 0 * u₀ 0) ^ 2 * ((∑ i : Fin N, K i 0 ^ 2 / K 0 0 ^ 2) - 1)
    ‖WithLp.toLp 2 (u - uBdy)‖ = √(f₁ ^ 2 + f₂_sq) := by
  intro u uBdy f₁ f₂_sq
  have hoff := schur_offdiag_mulVec_sub K (neumannCorrectedKernel K (αN / (c 0 * u₀ 0)) c) u₀
    (fun i hi ↦ neumannCorrectedKernel_ne_zero K _ c hi)
    (fun i j hi hj ↦ neumannCorrectedKernel_ne_ne K _ c hi hj)
  have hneu : discreteNeumannOp c uBdy = αN :=
    (lemma_neumann K c u₀ αN (αN / (c 0 * u₀ 0)) hK hc0 hu0 rfl).2.2
  have hu0_bdy : uBdy 0 = αN / c 0 - (1 / c 0) * ∑ k ∈ Finset.univ.erase 0, c k * uBdy k := by
    rw [discreteNeumannOp_eq_add_erase] at hneu
    rw [show αN / c 0 - (1 / c 0) * ∑ k ∈ Finset.univ.erase 0, c k * uBdy k =
        (αN - ∑ k ∈ Finset.univ.erase 0, c k * uBdy k) / c 0 by ring, eq_div_iff hc0]
    linarith
  have hrow0 : u 0 - uBdy 0 = f₁ := by
    have hsum_k : (1 / c 0) * ∑ k ∈ Finset.univ.erase 0, c k * uBdy k =
        (1 / c 0) * ∑ k ∈ Finset.univ.erase 0, c k * u k +
          ∑ k ∈ Finset.univ.erase 0,
            (c k * K k 0) / (c 0 * K 0 0) * (K 0 0 * u₀ 0 - u 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [show uBdy k = u k - (K k 0 / K 0 0) * (u 0 - K 0 0 * u₀ 0) by
        linarith [hoff.1 k (Finset.mem_erase.mp hk).1]]
      field_simp; ring
    rw [hu0_bdy, hsum_k]; dsimp only [f₁]; ring
  rw [euclideanSpace_norm_toLp]; simp_rw [Pi.sub_apply]
  rw [sum_eq_add_erase _ 0, hrow0, hoff.2 hK]

/-- Inequality form of `lemma_error_neumann`. -/
theorem lemma_error_neumann_le {N : ℕ} [NeZero N]
    (K : Matrix (Fin N) (Fin N) ℝ) (c u₀ : Fin N → ℝ) (αN : ℝ)
    (hK : K 0 0 ≠ 0) (hc0 : c 0 ≠ 0) (hu0 : u₀ 0 ≠ 0) :
    let u := K *ᵥ u₀
    let uBdy := neumannCorrectedKernel K (αN / (c 0 * u₀ 0)) c *ᵥ u₀
    let f₁ := u 0 - αN / c 0 + (1 / c 0) * ∑ k ∈ Finset.univ.erase 0, c k * u k +
      ∑ k ∈ Finset.univ.erase 0, (c k * K k 0) / (c 0 * K 0 0) * (K 0 0 * u₀ 0 - u 0)
    let f₂_sq := (u 0 - K 0 0 * u₀ 0) ^ 2 * ((∑ i : Fin N, K i 0 ^ 2 / K 0 0 ^ 2) - 1)
    ‖WithLp.toLp 2 (u - uBdy)‖ ≤ √(f₁ ^ 2 + f₂_sq) :=
  le_of_eq (lemma_error_neumann K c u₀ αN hK hc0 hu0)

/-! ### 4. Boundedness Theorem, FNO Triangle Inequality, and 3x3 Witness -/

/-- Closed-form discrete $\ell^2$ error expression associated with a boundary condition
`bc : DiscreteBoundaryCondition N`, kernel matrix `K`, and initial vector `u₀`. -/
def DiscreteBoundaryCondition.discreteErrorBound {N : ℕ} [NeZero N]
    (bc : DiscreteBoundaryCondition N) (K : Matrix (Fin N) (Fin N) ℝ) (u₀ : Fin N → ℝ) : ℝ :=
  let u := K *ᵥ u₀
  match bc with
  | .dirichlet _ αt =>
    √((u 0 - αt) ^ 2 + (u 0 - K 0 0 * u₀ 0) ^ 2 * ((∑ i : Fin N, K i 0 ^ 2 / K 0 0 ^ 2) - 1))
  | .neumann _ αN c =>
    let f₁ := u 0 - αN / c 0 + (1 / c 0) * ∑ k ∈ Finset.univ.erase 0, c k * u k +
      ∑ k ∈ Finset.univ.erase 0, (c k * K k 0) / (c 0 * K 0 0) * (K 0 0 * u₀ 0 - u 0)
    √(f₁ ^ 2 + (u 0 - K 0 0 * u₀ 0) ^ 2 * ((∑ i : Fin N, K i 0 ^ 2 / K 0 0 ^ 2) - 1))
  | .periodic α β =>
    √((1 - α) ^ 2 + (1 - β) ^ 2) * |u 0 - u ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩|

/-- Unfolding lemma for `DiscreteBoundaryCondition.discreteErrorBound`. -/
theorem DiscreteBoundaryCondition.discreteErrorBound_def {N : ℕ} [NeZero N]
    (bc : DiscreteBoundaryCondition N) : bc.discreteErrorBound = fun K u₀ ↦
      let u := K *ᵥ u₀; match bc with
      | .dirichlet _ αt =>
        √((u 0 - αt) ^ 2 + (u 0 - K 0 0 * u₀ 0) ^ 2 * ((∑ i : Fin N, K i 0 ^ 2 / K 0 0 ^ 2) - 1))
      | .neumann _ αN c =>
        let f₁ := u 0 - αN / c 0 + (1 / c 0) * ∑ k ∈ Finset.univ.erase 0, c k * u k +
          ∑ k ∈ Finset.univ.erase 0, (c k * K k 0) / (c 0 * K 0 0) * (K 0 0 * u₀ 0 - u 0)
        √(f₁ ^ 2 + (u 0 - K 0 0 * u₀ 0) ^ 2 * ((∑ i : Fin N, K i 0 ^ 2 / K 0 0 ^ 2) - 1))
      | .periodic α β => √((1 - α) ^ 2 + (1 - β) ^ 2) *
          |u 0 - u ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩| := by rfl

/-- Pointwise evaluation formula for `DiscreteBoundaryCondition.discreteErrorBound`. -/
@[simp, grind =]
theorem DiscreteBoundaryCondition.discreteErrorBound_apply {N : ℕ} [NeZero N]
    (bc : DiscreteBoundaryCondition N) (K : Matrix (Fin N) (Fin N) ℝ) (u₀ : Fin N → ℝ) :
    bc.discreteErrorBound K u₀ = let u := K *ᵥ u₀; match bc with
      | .dirichlet _ αt =>
        √((u 0 - αt) ^ 2 + (u 0 - K 0 0 * u₀ 0) ^ 2 * ((∑ i : Fin N, K i 0 ^ 2 / K 0 0 ^ 2) - 1))
      | .neumann _ αN c =>
        let f₁ := u 0 - αN / c 0 + (1 / c 0) * ∑ k ∈ Finset.univ.erase 0, c k * u k +
          ∑ k ∈ Finset.univ.erase 0, (c k * K k 0) / (c 0 * K 0 0) * (K 0 0 * u₀ 0 - u 0)
        √(f₁ ^ 2 + (u 0 - K 0 0 * u₀ 0) ^ 2 * ((∑ i : Fin N, K i 0 ^ 2 / K 0 0 ^ 2) - 1))
      | .periodic α β => √((1 - α) ^ 2 + (1 - β) ^ 2) *
          |u 0 - u ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩| := by rfl

/-- Frobenius-norm Cauchy–Schwarz bound for matrix-vector difference:
$\|(K - K_{\mathrm{bdy}}) u_0\|_2 \le \|K - K_{\mathrm{bdy}}\|_F \|u_0\|_2$. -/
theorem mulVec_sub_norm_le_frobenius {N : ℕ} (K K_bdy : Matrix (Fin N) (Fin N) ℝ)
    (u₀ : Fin N → ℝ) :
    ‖WithLp.toLp 2 (K *ᵥ u₀ - K_bdy *ᵥ u₀)‖ ≤
      √(∑ i : Fin N, ∑ j : Fin N, (K i j - K_bdy i j) ^ 2) * ‖WithLp.toLp 2 u₀‖ := by
  rw [(Matrix.sub_mulVec K K_bdy u₀).symm, euclideanSpace_norm_toLp, euclideanSpace_norm_toLp,
    ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin N, ((K - K_bdy) *ᵥ u₀) i ^ 2
        ≤ ∑ i : Fin N, (∑ j : Fin N, (K i j - K_bdy i j) ^ 2) * (∑ j : Fin N, u₀ j ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ by
        simpa [Matrix.mulVec, dotProduct] using
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ (K - K_bdy) i j) u₀
    _ = (∑ i : Fin N, ∑ j : Fin N, (K i j - K_bdy i j) ^ 2) * (∑ j : Fin N, u₀ j ^ 2) :=
      (Finset.sum_mul Finset.univ _ _).symm

/-- Unified boundedness theorem across Dirichlet, Neumann, and periodic boundary conditions:
there exists a boundary-refined kernel `K_bdy` achieving zero discrete boundary error on `D`,
a uniform Frobenius operator-norm bound independent of `u₀`, and the exact closed-form $\ell^2$
difference `bc.discreteErrorBound K u₀` for every admissible `u₀`. -/
theorem theorem_boundedness {N : ℕ} [NeZero N]
    (bc : DiscreteBoundaryCondition N) (K : Matrix (Fin N) (Fin N) ℝ)
    (hK : bc.AdmissibleKernel K)
    (hper : match bc with | .periodic α β => α + β = 1 | _ => True)
    {m : ℕ} (P : (Fin N → ℝ) → (Fin N → ℝ)) (D : Fin m → (Fin N → ℝ) × (Fin N → ℝ))
    (hP : ∀ k : Fin m, bc.linearBCOp (P (D k).1) = bc.target)
    (hdata : ∀ k : Fin m, bc.AdmissibleInput (D k).1) :
    ∃ K_bdy : Matrix (Fin N) (Fin N) ℝ,
      let C_K := √(∑ i : Fin N, ∑ j : Fin N, (K i j - K_bdy i j) ^ 2)
      discreteBoundaryError bc.linearBCOp P D (K_bdy *ᵥ ·) = 0 ∧
      discreteBdyError bc (K_bdy *ᵥ ·) (List.ofFn fun k ↦ (D k).1) = 0 ∧
      (∀ u₀ : Fin N → ℝ, bc.AdmissibleInput u₀ →
        ‖WithLp.toLp 2 (K *ᵥ u₀ - K_bdy *ᵥ u₀)‖ ≤ C_K * ‖WithLp.toLp 2 u₀‖ ∧
        ‖WithLp.toLp 2 (K *ᵥ u₀ - K_bdy *ᵥ u₀)‖ = bc.discreteErrorBound K u₀) := by
  have helper_err : ∀ K_bdy : Matrix (Fin N) (Fin N) ℝ,
      (∀ u₀ : Fin N → ℝ, bc.AdmissibleInput u₀ → bc.linearBCOp (K_bdy *ᵥ u₀) = bc.target) →
      discreteBoundaryError bc.linearBCOp P D (K_bdy *ᵥ ·) = 0 ∧
      discreteBdyError bc (K_bdy *ᵥ ·) (List.ofFn fun k ↦ (D k).1) = 0 := fun K_bdy hexact ↦
    ⟨discreteBoundaryError_eq_zero_of_exact bc.linearBCOp P D (K_bdy *ᵥ ·)
        fun k ↦ by rw [hexact _ (hdata k), hP k],
      discreteBdyError_eq_zero_of_forall bc (K_bdy *ᵥ ·) _ fun u₀ hu₀ ↦ by
        rw [List.mem_ofFn] at hu₀; rcases hu₀ with ⟨k, rfl⟩
        rw [bdyResidual_eq_zero_iff]; exact hexact (D k).1 (hdata k)⟩
  cases bc with
  | dirichlet α₀ αt =>
    rw [DiscreteBoundaryCondition.admissibleKernel_def] at hK
    let K_bdy := dirichletCorrectedKernel K (αt / α₀)
    have hzero := helper_err K_bdy fun u₀ hu₀ ↦ by
      rw [DiscreteBoundaryCondition.admissibleInput_def] at hu₀
      rw [DiscreteBoundaryCondition.linearBCOp_apply, DiscreteBoundaryCondition.target_def]
      exact lemma_dirichlet K u₀ α₀ αt hK.1 hK.2 hu₀
    refine ⟨K_bdy, hzero.1, hzero.2, fun u₀ hu₀ ↦ ?_⟩
    rw [DiscreteBoundaryCondition.admissibleInput_def] at hu₀
    exact ⟨mulVec_sub_norm_le_frobenius K K_bdy u₀, by
      simpa [DiscreteBoundaryCondition.discreteErrorBound_apply, K_bdy] using
        lemma_error_dirichlet_discrete K u₀ α₀ αt hK.1 hK.2 hu₀⟩
  | neumann α₀ αN c =>
    rw [DiscreteBoundaryCondition.admissibleKernel_def] at hK
    let K_bdy := neumannCorrectedKernel K (αN / (c 0 * α₀)) c
    have hzero := helper_err K_bdy fun u₀ hu₀ ↦ by
      rw [DiscreteBoundaryCondition.admissibleInput_def] at hu₀
      have hu0_ne : u₀ 0 ≠ 0 := by rw [hu₀]; exact hK.2.1
      rw [DiscreteBoundaryCondition.linearBCOp_apply, DiscreteBoundaryCondition.target_def]
      exact (lemma_neumann K c u₀ αN (αN / (c 0 * α₀)) hK.1 hK.2.2 hu0_ne (by rw [hu₀])).2.2
    refine ⟨K_bdy, hzero.1, hzero.2, fun u₀ hu₀ ↦ ?_⟩
    rw [DiscreteBoundaryCondition.admissibleInput_def] at hu₀
    have hu0_ne : u₀ 0 ≠ 0 := by rw [hu₀]; exact hK.2.1
    exact ⟨mulVec_sub_norm_le_frobenius K K_bdy u₀, by
      simpa [DiscreteBoundaryCondition.discreteErrorBound_apply, K_bdy, hu₀] using
        lemma_error_neumann K c u₀ αN hK.1 hK.2.2 hu0_ne⟩
  | periodic α β =>
    rw [DiscreteBoundaryCondition.admissibleKernel_def] at hK
    let K_bdy := periodicCorrectedKernel K α β
    have hzero := helper_err K_bdy fun u₀ _ ↦ by
      rw [DiscreteBoundaryCondition.linearBCOp_apply, DiscreteBoundaryCondition.target_def,
        sub_eq_zero]; exact lemma_periodic hK K α β u₀
    refine ⟨K_bdy, hzero.1, hzero.2, fun u₀ _ ↦ ⟨mulVec_sub_norm_le_frobenius K K_bdy u₀, ?_⟩⟩
    simpa [DiscreteBoundaryCondition.discreteErrorBound_apply, K_bdy] using
      lemma_error_periodic_discrete hK K u₀ α β hper

/-- Triangle inequality for combining a boundary-correction deviation bound
`‖T_bdy u₀ - T u₀‖ ≤ C_bdy` with a base-operator approximation bound `‖T u₀ - P u₀‖ ≤ ε_base`. -/
theorem theorem_boundedness_true_solution_triangle {A U : Type*} [SeminormedAddCommGroup U]
    (T T_bdy P : A → U) (u₀ : A) (C_bdy ε_base : ℝ)
    (hbdy : ‖T_bdy u₀ - T u₀‖ ≤ C_bdy) (hbase : ‖T u₀ - P u₀‖ ≤ ε_base) :
    ‖T_bdy u₀ - P u₀‖ ≤ C_bdy + ε_base :=
  (norm_sub_le_norm_sub_add_norm_sub (T_bdy u₀) (T u₀) (P u₀)).trans (add_le_add hbdy hbase)

/-- Discrete specialization of `theorem_boundedness_true_solution_triangle` in
`EuclideanSpace ℝ (Fin N)`. -/
theorem theorem_boundedness_discrete_true_solution {N : ℕ}
    (K K_bdy : Matrix (Fin N) (Fin N) ℝ) (P : (Fin N → ℝ) → (Fin N → ℝ))
    (u₀ : Fin N → ℝ) (C_bdy ε_base : ℝ)
    (hbdy : ‖WithLp.toLp 2 (K *ᵥ u₀ - K_bdy *ᵥ u₀)‖ ≤ C_bdy)
    (hbase : ‖WithLp.toLp 2 (K *ᵥ u₀ - P u₀)‖ ≤ ε_base) :
    ‖WithLp.toLp 2 (K_bdy *ᵥ u₀ - P u₀)‖ ≤ C_bdy + ε_base := by
  have hbdy' : ‖WithLp.toLp 2 (K_bdy *ᵥ u₀) - WithLp.toLp 2 (K *ᵥ u₀)‖ ≤ C_bdy := by
    rw [norm_sub_rev, ← WithLp.toLp_sub]; exact hbdy
  have hbase' : ‖WithLp.toLp 2 (K *ᵥ u₀) - WithLp.toLp 2 (P u₀)‖ ≤ ε_base := by
    rw [← WithLp.toLp_sub]; exact hbase
  simpa [← WithLp.toLp_sub] using theorem_boundedness_true_solution_triangle
    (fun v ↦ WithLp.toLp 2 (K *ᵥ v)) (fun v ↦ WithLp.toLp 2 (K_bdy *ᵥ v))
    (fun v ↦ WithLp.toLp 2 (P v)) u₀ C_bdy ε_base hbdy' hbase'

/-- Non-vacuous $3 \times 3$ dense kernel witness verifying all three discrete error formulas
(Dirichlet, Neumann with first-order forward stencil, and periodic at $\alpha = \beta = 1/2$)
and their boundary-residual satisfaction. -/
theorem dense_3x3_discrete_error_witness :
    let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 1, 1], ![1, 3, 1], ![1, 1, 4]]
    let u₀ : Fin 3 → ℝ := ![1, 2, -1]
    let c : Fin 3 → ℝ := ![-1, 1, 0]
    let u := K *ᵥ u₀
    let K_dir := dirichletCorrectedKernel K (5 / 1)
    let K_neu := neumannCorrectedKernel K (2 / (c 0 * u₀ 0)) c
    let K_per := periodicCorrectedKernel K (1 / 2) (1 / 2)
    u = ![3, 6, -1] ∧ (K_dir *ᵥ u₀) 0 = 5 ∧ ‖WithLp.toLp 2 (u - K_dir *ᵥ u₀)‖ = √(9 / 2) ∧
      discreteNeumannOp c (K_neu *ᵥ u₀) = 2 ∧ ‖WithLp.toLp 2 (u - K_neu *ᵥ u₀)‖ = √(3 / 4) ∧
      (K_per *ᵥ u₀) 0 = (K_per *ᵥ u₀) 2 ∧ ‖WithLp.toLp 2 (u - K_per *ᵥ u₀)‖ = 2 * √2 := by
  intro K u₀ c u K_dir K_neu K_per
  have hu : u = ![3, 6, -1] := by ext i; fin_cases i <;> simp [u, K, u₀] <;> norm_num
  have hu' : K *ᵥ u₀ = ![3, 6, -1] := hu
  have hK0 : K 0 0 ≠ 0 := by norm_num [K]
  have hc0 : c 0 ≠ 0 := by norm_num [c]
  have hu0 : u₀ 0 ≠ 0 := by norm_num [u₀]
  refine ⟨hu, lemma_dirichlet K u₀ 1 5 hK0 one_ne_zero (by simp [u₀]), ?_,
    (lemma_neumann K c u₀ 2 (2 / (c 0 * u₀ 0)) hK0 hc0 hu0 rfl).2.2, ?_,
    lemma_periodic (by norm_num : 2 ≤ 3) K (1 / 2) (1 / 2) u₀, ?_⟩
  · rw [lemma_error_dirichlet_discrete K u₀ 1 5 hK0 one_ne_zero (by simp [u₀]), hu',
      Fin.sum_univ_three]
    norm_num [K, u₀]
  · rw [lemma_error_neumann K c u₀ 2 hK0 hc0 hu0]
    have herase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    rw [herase, Finset.sum_pair (by decide), Finset.sum_pair (by decide), Fin.sum_univ_three, hu']
    norm_num [K, u₀, c]
  · rw [(lemma_error_periodic_discrete_half (by norm_num : 2 ≤ 3) K u₀).1, hu',
      show |((![3, 6, -1] : Fin 3 → ℝ) 0 - (![3, 6, -1] : Fin 3 → ℝ) ⟨3 - 1, by omega⟩)| = 4 by
        norm_num,
      one_div, inv_mul_eq_div, div_eq_iff (by positivity)]
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end Papers.arxiv_2212_07477
