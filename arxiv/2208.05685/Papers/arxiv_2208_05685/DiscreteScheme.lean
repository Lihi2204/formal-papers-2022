module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Quang A, Nguyen Thanh Huong, Dang
   Quang Long, "Existence results and numerical solution of fully fourth order nonlinear
   functional differential equations", arXiv:2208.05685 (v1), https://arxiv.org/abs/2208.05685.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05685.ContinuousIteration
public import PaperLib.Analysis.ODE.ClampedBeamBVP.Quadrature

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Discrete Iterative Scheme, Quadrature Analysis, and Counterexamples

Formalization of the composite-trapezoidal discrete iterative scheme on uniform grids of $[0, 1]$
for the fourth-order clamped-beam functional boundary value problem, together with discrete $L^1$
operator bounds, quadrature error estimates and $1/(4N)$ counterexamples, and counterexamples
demonstrating failure of unguarded $O(h^2)$ convergence and non-strict ball invariance under
standard Lean axioms.

## Main declarations

* Grid nodes and discrete operators: `gridNode`, `discOp0`, `discOp1`, `discOp2`, `discOp3`,
  nodal and interior $L^1$ bounds `abs_discOp0_le`–`abs_discOp3_le` and
  `abs_discOp0_le_interior`–`abs_discOp3_le_interior`.
* Discrete iterative scheme and grid norm: `BVPProblem.discState`, `BVPProblem.discOpA`,
  `discPsi`, `discU`, `discUbar`, `discY`, `discYbar`, `discV`, `discVbar`, `discZ`, `discZbar`,
  `discSupNorm`.
* Quadrature estimates and sharpness counterexamples: `prop3_op012`, `prop3_op3_interior`,
  `prop3_op3_global`, `prop3_op3_boundary_counterexample`, `prop3_op3_delay_counterexample`.
* Counterexamples to unguarded discrete convergence and ball invariance:
  `prop4_uncoupled_counterexample`, `prop4_coupled_counterexample`,
  `prop4_boundary_margin_counterexample`.

## Source correspondence

`Paper1_11-8_.tex` (`arXiv:2208.05685v1`):
* Section 3 (`\label{iter1d}`–`\label{iter3d}`): `gridNode`, `discOp0`, `discOp1`, `discOp2`,
  `discOp3`, `BVPProblem.discState`, `BVPProblem.discOpA`, `discPsi`, `discU`, `discUbar`,
  `discY`, `discYbar`, `discV`, `discVbar`, `discZ`, `discZbar`, `discSupNorm`.
* Section 3 (`\label{prop3}`, `\label{eqTp1}`–`\label{eqTp4}`): `prop3_op012`,
  `prop3_op3_interior`, `prop3_op3_global`, `prop3_op3_boundary_counterexample`,
  `prop3_op3_delay_counterexample`.
* Section 3: `prop4_uncoupled_counterexample`,
  `prop4_coupled_counterexample`, `prop4_boundary_margin_counterexample`.

## Formalization Notes

* `\label{prop3}` (`\label{eqTp2}` and `\label{eqTp4}`) claims $O(h^2)$ uniformly at all grid
  nodes $t_i$ and delayed nodes $\varphi_3(t_i)$; because $G_3(t, s)$ has a unit jump along
  $s = t$, $O(h^2)$ holds uniformly at interior grid nodes $t_i$ (`0 < i < N`,
  `prop3_op3_interior`), whereas boundary nodes and off-grid delayed points suffer $1/(4N)$ error
  (`prop3_op3_boundary_counterexample`, `prop3_op3_delay_counterexample`) and satisfy a global
  $O(h)$ bound (`prop3_op3_global`).
* `\label{prop4}` and `\label{thm3}` claim $O(h^2)$ grid error under the hypotheses of
  `\label{thm1}` alone; this fails even on $C^\infty$ problems (`prop4_uncoupled_counterexample`,
  `prop4_coupled_counterexample`), and discrete ball invariance fails when $|f| \le M$ is not
  strict (`prop4_boundary_margin_counterexample`).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2208_05685

/-! ### 1. Uniform Grid and Discrete Iterative Scheme -/

section DiscreteGridAndOperators

/-- `i`-th uniform grid node `tᵢ = i / N` on `[0, 1]`. -/
@[expose] noncomputable def gridNode (N i : ℕ) : ℝ :=
  intervalIntegral.trapezoidalNode 0 1 N i

/-- Definitional formula for `gridNode`. -/
theorem gridNode_def (N i : ℕ) :
    gridNode N i = intervalIntegral.trapezoidalNode 0 1 N i := rfl

@[simp, grind =] theorem gridNode_zero (N : ℕ) : gridNode N 0 = 0 := by
  rw [gridNode_def, intervalIntegral.trapezoidalNode_zero]

/-- Final grid node `gridNode N N = 1` when `0 < N`. -/
theorem gridNode_self {N : ℕ} (hN : 0 < N) : gridNode N N = 1 := by
  rw [gridNode_def, intervalIntegral.trapezoidalNode_self 0 1 hN.ne']

/-- Monotonicity of `gridNode N`. -/
theorem gridNode_mono (N : ℕ) {i j : ℕ} (hij : i ≤ j) : gridNode N i ≤ gridNode N j := by
  rw [gridNode_def, gridNode_def]
  exact intervalIntegral.trapezoidalNode_mono zero_le_one N hij

/-- Strict monotonicity of `gridNode N` when `0 < N`. -/
theorem gridNode_strictMono {N : ℕ} (hN : 0 < N) {i j : ℕ} (hij : i < j) :
    gridNode N i < gridNode N j := by
  rw [gridNode_def, gridNode_def, intervalIntegral.trapezoidalNode_def,
    intervalIntegral.trapezoidalNode_def]
  exact add_lt_add_right
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij)
      (intervalIntegral.trapezoidalStep_pos zero_lt_one hN)) 0

/-- Membership `gridNode N i ∈ [0, 1]` whenever `0 < N` and `i ≤ N`. -/
theorem gridNode_mem_Icc {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    gridNode N i ∈ Icc (0 : ℝ) 1 := by
  rw [gridNode_def]
  exact intervalIntegral.trapezoidalNode_mem_Icc zero_le_one hN.ne' hi

/-- Interior membership `gridNode N i ∈ (0, 1)` whenever `0 < i` and `i < N`. -/
theorem gridNode_mem_Ioo {N i : ℕ} (hi0 : 0 < i) (hiN : i < N) :
    gridNode N i ∈ Ioo (0 : ℝ) 1 := by
  have hN : 0 < N := hi0.trans hiN
  refine ⟨?_, ?_⟩
  · simpa only [gridNode_zero] using gridNode_strictMono hN hi0
  · simpa only [gridNode_self hN] using gridNode_strictMono hN hiN

/-- Closed form `gridNode N i = i / N`. -/
theorem gridNode_eq_div (N i : ℕ) : gridNode N i = (i : ℝ) / (N : ℝ) := by
  rw [gridNode_def, intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def]
  ring

/-- Composite trapezoidal discrete operator `G₀^N` approximating `ODE.clampedBeamOp0`. -/
@[expose] noncomputable def discOp0 (N : ℕ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  intervalIntegral.compositeTrapezoidal (fun s ↦ ODE.clampedBeamGreen0 x s * ψ s) 0 1 N
/-- Definitional formula for `discOp0`. -/
theorem discOp0_def (N : ℕ) (ψ : ℝ → ℝ) : discOp0 N ψ = fun x ↦
    intervalIntegral.compositeTrapezoidal (fun s ↦ ODE.clampedBeamGreen0 x s * ψ s) 0 1 N := rfl
/-- Pointwise formula for `discOp0`. -/
theorem discOp0_apply (N : ℕ) (ψ : ℝ → ℝ) (x : ℝ) : discOp0 N ψ x =
    intervalIntegral.compositeTrapezoidal (fun s ↦ ODE.clampedBeamGreen0 x s * ψ s) 0 1 N := rfl

/-- Composite trapezoidal discrete operator `G₁^N` approximating `ODE.clampedBeamOp1`. -/
@[expose] noncomputable def discOp1 (N : ℕ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  intervalIntegral.compositeTrapezoidal (fun s ↦ ODE.clampedBeamGreen1 x s * ψ s) 0 1 N
/-- Definitional formula for `discOp1`. -/
theorem discOp1_def (N : ℕ) (ψ : ℝ → ℝ) : discOp1 N ψ = fun x ↦
    intervalIntegral.compositeTrapezoidal (fun s ↦ ODE.clampedBeamGreen1 x s * ψ s) 0 1 N := rfl
/-- Pointwise formula for `discOp1`. -/
theorem discOp1_apply (N : ℕ) (ψ : ℝ → ℝ) (x : ℝ) : discOp1 N ψ x =
    intervalIntegral.compositeTrapezoidal (fun s ↦ ODE.clampedBeamGreen1 x s * ψ s) 0 1 N := rfl

/-- Composite trapezoidal discrete operator `G₂^N` approximating `ODE.clampedBeamOp2`. -/
@[expose] noncomputable def discOp2 (N : ℕ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  intervalIntegral.compositeTrapezoidal (fun s ↦ ODE.clampedBeamGreen2 x s * ψ s) 0 1 N
/-- Definitional formula for `discOp2`. -/
theorem discOp2_def (N : ℕ) (ψ : ℝ → ℝ) : discOp2 N ψ = fun x ↦
    intervalIntegral.compositeTrapezoidal (fun s ↦ ODE.clampedBeamGreen2 x s * ψ s) 0 1 N := rfl
/-- Pointwise formula for `discOp2`. -/
theorem discOp2_apply (N : ℕ) (ψ : ℝ → ℝ) (x : ℝ) : discOp2 N ψ x =
    intervalIntegral.compositeTrapezoidal (fun s ↦ ODE.clampedBeamGreen2 x s * ψ s) 0 1 N := rfl

/-- Composite trapezoidal discrete operator `G₃^{*,N}` using `ODE.clampedBeamGreen3Star`. -/
@[expose] noncomputable def discOp3 (N : ℕ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  intervalIntegral.compositeTrapezoidal (fun s ↦ ODE.clampedBeamGreen3Star x s * ψ s) 0 1 N
/-- Definitional formula for `discOp3`. -/
theorem discOp3_def (N : ℕ) (ψ : ℝ → ℝ) : discOp3 N ψ = fun x ↦
    intervalIntegral.compositeTrapezoidal
      (fun s ↦ ODE.clampedBeamGreen3Star x s * ψ s) 0 1 N := rfl
/-- Pointwise formula for `discOp3`. -/
theorem discOp3_apply (N : ℕ) (ψ : ℝ → ℝ) (x : ℝ) : discOp3 N ψ x =
    intervalIntegral.compositeTrapezoidal
      (fun s ↦ ODE.clampedBeamGreen3Star x s * ψ s) 0 1 N := rfl

private lemma compositeTrapezoidal_kernel_mul_eq_step_sum (K ψ : ℝ → ℝ) {N : ℕ} (hN : 0 < N) :
    intervalIntegral.compositeTrapezoidal (fun s ↦ K s * ψ s) 0 1 N =
      intervalIntegral.trapezoidalStep 0 1 N * ((K 0 * ψ 0 + K 1 * ψ 1) / 2 +
        ∑ j ∈ Finset.Ico 1 N, K (gridNode N j) * ψ (gridNode N j)) := by
  rw [intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico _ 0 1 hN.ne']; rfl

private lemma compositeTrapezoidal_kernel_mul_add (K ψ₁ ψ₂ : ℝ → ℝ) (N : ℕ) :
    intervalIntegral.compositeTrapezoidal (fun s ↦ K s * (ψ₁ s + ψ₂ s)) 0 1 N =
      intervalIntegral.compositeTrapezoidal (fun s ↦ K s * ψ₁ s) 0 1 N +
        intervalIntegral.compositeTrapezoidal (fun s ↦ K s * ψ₂ s) 0 1 N := by
  rw [show (fun s ↦ K s * (ψ₁ s + ψ₂ s)) = fun s ↦ K s * ψ₁ s + K s * ψ₂ s by ext; ring,
    intervalIntegral.compositeTrapezoidal_add]

private lemma compositeTrapezoidal_kernel_mul_sub (K ψ₁ ψ₂ : ℝ → ℝ) (N : ℕ) :
    intervalIntegral.compositeTrapezoidal (fun s ↦ K s * (ψ₁ s - ψ₂ s)) 0 1 N =
      intervalIntegral.compositeTrapezoidal (fun s ↦ K s * ψ₁ s) 0 1 N -
        intervalIntegral.compositeTrapezoidal (fun s ↦ K s * ψ₂ s) 0 1 N := by
  rw [show (fun s ↦ K s * (ψ₁ s - ψ₂ s)) = fun s ↦ K s * ψ₁ s - K s * ψ₂ s by ext; ring,
    intervalIntegral.compositeTrapezoidal_sub]

private lemma compositeTrapezoidal_kernel_mul_smul (K : ℝ → ℝ) (c : ℝ) (ψ : ℝ → ℝ) (N : ℕ) :
    intervalIntegral.compositeTrapezoidal (fun s ↦ K s * (c * ψ s)) 0 1 N =
      c * intervalIntegral.compositeTrapezoidal (fun s ↦ K s * ψ s) 0 1 N := by
  rw [show (fun s ↦ K s * (c * ψ s)) = fun s ↦ c * (K s * ψ s) by ext; ring,
    intervalIntegral.compositeTrapezoidal_smul]

private lemma compositeTrapezoidal_kernel_mul_congr_nodes (K : ℝ → ℝ) {ψ₁ ψ₂ : ℝ → ℝ} {N : ℕ}
    (hEq : ∀ j ≤ N, ψ₁ (gridNode N j) = ψ₂ (gridNode N j)) :
    intervalIntegral.compositeTrapezoidal (fun s ↦ K s * ψ₁ s) 0 1 N =
      intervalIntegral.compositeTrapezoidal (fun s ↦ K s * ψ₂ s) 0 1 N := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp only [intervalIntegral.compositeTrapezoidal_zero_steps]
  · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
    rw [compositeTrapezoidal_kernel_mul_eq_step_sum K ψ₁ hN_pos,
      compositeTrapezoidal_kernel_mul_eq_step_sum K ψ₂ hN_pos,
      show ψ₁ 0 = ψ₂ 0 by simpa only [gridNode_zero] using hEq 0 (Nat.zero_le N),
      show ψ₁ 1 = ψ₂ 1 by simpa only [gridNode_self hN_pos] using hEq N le_rfl]
    congr 2
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hEq j (Finset.mem_Ico.mp hj).2.le]

private lemma abs_compositeTrapezoidal_kernel_mul_le (K ψ : ℝ → ℝ) {B : ℝ} {N : ℕ}
    (hN : 0 < N) (hB : ∀ j ≤ N, |ψ (gridNode N j)| ≤ B) :
    |intervalIntegral.compositeTrapezoidal (fun s ↦ K s * ψ s) 0 1 N| ≤
      intervalIntegral.compositeTrapezoidal (fun s ↦ |K s|) 0 1 N * B := by
  have hh_nn := intervalIntegral.trapezoidalStep_nonneg zero_le_one N
  rw [compositeTrapezoidal_kernel_mul_eq_step_sum K ψ hN,
    intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico (fun s ↦ |K s|) 0 1 hN.ne',
    abs_mul, abs_of_nonneg hh_nn, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hh_nn
  have h0 : |ψ 0| ≤ B := by simpa only [gridNode_zero] using hB 0 (Nat.zero_le N)
  have h1 : |ψ 1| ≤ B := by simpa only [gridNode_self hN] using hB N le_rfl
  have h_end : |(K 0 * ψ 0 + K 1 * ψ 1) / 2| ≤ (|K 0| + |K 1|) / 2 * B := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h0' : |K 0 * ψ 0| ≤ |K 0| * B := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
    have h1' : |K 1 * ψ 1| ≤ |K 1| * B := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    nlinarith [(abs_add_le _ _).trans (add_le_add h0' h1')]
  have h_mid : |∑ j ∈ Finset.Ico 1 N, K (gridNode N j) * ψ (gridNode N j)| ≤
      (∑ j ∈ Finset.Ico 1 N, |K (gridNode N j)|) * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hB j (Finset.mem_Ico.mp hj).2.le) (abs_nonneg _)
  have h_grid : (∑ j ∈ Finset.Ico 1 N, |K (intervalIntegral.trapezoidalNode 0 1 N j)|) =
      ∑ j ∈ Finset.Ico 1 N, |K (gridNode N j)| := Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [h_grid, add_mul]; exact (abs_add_le _ _).trans (add_le_add h_end h_mid)

private lemma abs_compositeTrapezoidal_kernel_mul_le_interior (K ψ : ℝ → ℝ) {B : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hK0 : K 0 = 0) (hK1 : K 1 = 0)
    (hB : ∀ j, 0 < j → j < N → |ψ (gridNode N j)| ≤ B) :
    |intervalIntegral.compositeTrapezoidal (fun s ↦ K s * ψ s) 0 1 N| ≤
      intervalIntegral.compositeTrapezoidal (fun s ↦ |K s|) 0 1 N * B := by
  have hh_nn := intervalIntegral.trapezoidalStep_nonneg zero_le_one N
  rw [compositeTrapezoidal_kernel_mul_eq_step_sum K ψ (by omega),
    intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico (fun s ↦ |K s|) 0 1 (by omega),
    abs_mul, abs_of_nonneg hh_nn, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hh_nn
  simp only [hK0, hK1, zero_mul, abs_zero, add_zero, zero_div, zero_add]
  have h_grid : (∑ j ∈ Finset.Ico 1 N, |K (intervalIntegral.trapezoidalNode 0 1 N j)|) =
      ∑ j ∈ Finset.Ico 1 N, |K (gridNode N j)| := Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [h_grid, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hB j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2)
    (abs_nonneg _)

/-- Weighted-sum formula for `discOp0` when `0 < N`. -/
theorem discOp0_eq_step_mul_sum_Ico {N : ℕ} (hN : 0 < N) (ψ : ℝ → ℝ) (x : ℝ) :
    discOp0 N ψ x = intervalIntegral.trapezoidalStep 0 1 N *
      ((ODE.clampedBeamGreen0 x 0 * ψ 0 + ODE.clampedBeamGreen0 x 1 * ψ 1) / 2 +
        ∑ j ∈ Finset.Ico 1 N, ODE.clampedBeamGreen0 x (gridNode N j) * ψ (gridNode N j)) :=
  compositeTrapezoidal_kernel_mul_eq_step_sum (ODE.clampedBeamGreen0 x) ψ hN
/-- Weighted-sum formula for `discOp1` when `0 < N`. -/
theorem discOp1_eq_step_mul_sum_Ico {N : ℕ} (hN : 0 < N) (ψ : ℝ → ℝ) (x : ℝ) :
    discOp1 N ψ x = intervalIntegral.trapezoidalStep 0 1 N *
      ((ODE.clampedBeamGreen1 x 0 * ψ 0 + ODE.clampedBeamGreen1 x 1 * ψ 1) / 2 +
        ∑ j ∈ Finset.Ico 1 N, ODE.clampedBeamGreen1 x (gridNode N j) * ψ (gridNode N j)) :=
  compositeTrapezoidal_kernel_mul_eq_step_sum (ODE.clampedBeamGreen1 x) ψ hN
/-- Weighted-sum formula for `discOp2` when `0 < N`. -/
theorem discOp2_eq_step_mul_sum_Ico {N : ℕ} (hN : 0 < N) (ψ : ℝ → ℝ) (x : ℝ) :
    discOp2 N ψ x = intervalIntegral.trapezoidalStep 0 1 N *
      ((ODE.clampedBeamGreen2 x 0 * ψ 0 + ODE.clampedBeamGreen2 x 1 * ψ 1) / 2 +
        ∑ j ∈ Finset.Ico 1 N, ODE.clampedBeamGreen2 x (gridNode N j) * ψ (gridNode N j)) :=
  compositeTrapezoidal_kernel_mul_eq_step_sum (ODE.clampedBeamGreen2 x) ψ hN
/-- Weighted-sum formula for `discOp3` when `0 < N`. -/
theorem discOp3_eq_step_mul_sum_Ico {N : ℕ} (hN : 0 < N) (ψ : ℝ → ℝ) (x : ℝ) :
    discOp3 N ψ x = intervalIntegral.trapezoidalStep 0 1 N *
      ((ODE.clampedBeamGreen3Star x 0 * ψ 0 + ODE.clampedBeamGreen3Star x 1 * ψ 1) / 2 +
        ∑ j ∈ Finset.Ico 1 N, ODE.clampedBeamGreen3Star x (gridNode N j) * ψ (gridNode N j)) :=
  compositeTrapezoidal_kernel_mul_eq_step_sum (ODE.clampedBeamGreen3Star x) ψ hN

@[simp, grind =] theorem discOp0_zero (N : ℕ) (x : ℝ) : discOp0 N 0 x = 0 := by
  rw [discOp0_apply, show (fun s ↦ ODE.clampedBeamGreen0 x s * (0 : ℝ → ℝ) s) = 0 by ext; simp,
    intervalIntegral.compositeTrapezoidal_zero]
@[simp, grind =] theorem discOp1_zero (N : ℕ) (x : ℝ) : discOp1 N 0 x = 0 := by
  rw [discOp1_apply, show (fun s ↦ ODE.clampedBeamGreen1 x s * (0 : ℝ → ℝ) s) = 0 by ext; simp,
    intervalIntegral.compositeTrapezoidal_zero]
@[simp, grind =] theorem discOp2_zero (N : ℕ) (x : ℝ) : discOp2 N 0 x = 0 := by
  rw [discOp2_apply, show (fun s ↦ ODE.clampedBeamGreen2 x s * (0 : ℝ → ℝ) s) = 0 by ext; simp,
    intervalIntegral.compositeTrapezoidal_zero]
@[simp, grind =] theorem discOp3_zero (N : ℕ) (x : ℝ) : discOp3 N 0 x = 0 := by
  rw [discOp3_apply, show (fun s ↦ ODE.clampedBeamGreen3Star x s * (0 : ℝ → ℝ) s) = 0 by ext; simp,
    intervalIntegral.compositeTrapezoidal_zero]

/-- Additivity of `discOp0`. -/
theorem discOp0_add (N : ℕ) (ψ₁ ψ₂ : ℝ → ℝ) (x : ℝ) :
    discOp0 N (fun s ↦ ψ₁ s + ψ₂ s) x = discOp0 N ψ₁ x + discOp0 N ψ₂ x :=
  compositeTrapezoidal_kernel_mul_add (ODE.clampedBeamGreen0 x) ψ₁ ψ₂ N
/-- Subtractivity of `discOp0`. -/
theorem discOp0_sub (N : ℕ) (ψ₁ ψ₂ : ℝ → ℝ) (x : ℝ) :
    discOp0 N (fun s ↦ ψ₁ s - ψ₂ s) x = discOp0 N ψ₁ x - discOp0 N ψ₂ x :=
  compositeTrapezoidal_kernel_mul_sub (ODE.clampedBeamGreen0 x) ψ₁ ψ₂ N
/-- Homogeneity of `discOp0`. -/
theorem discOp0_smul (N : ℕ) (c : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    discOp0 N (fun s ↦ c * ψ s) x = c * discOp0 N ψ x :=
  compositeTrapezoidal_kernel_mul_smul (ODE.clampedBeamGreen0 x) c ψ N
/-- Node congruence of `discOp0`. -/
theorem discOp0_congr_nodes {N : ℕ} {ψ₁ ψ₂ : ℝ → ℝ}
    (hEq : ∀ j ≤ N, ψ₁ (gridNode N j) = ψ₂ (gridNode N j)) (x : ℝ) :
    discOp0 N ψ₁ x = discOp0 N ψ₂ x :=
  compositeTrapezoidal_kernel_mul_congr_nodes (ODE.clampedBeamGreen0 x) hEq

/-- Additivity of `discOp1`. -/
theorem discOp1_add (N : ℕ) (ψ₁ ψ₂ : ℝ → ℝ) (x : ℝ) :
    discOp1 N (fun s ↦ ψ₁ s + ψ₂ s) x = discOp1 N ψ₁ x + discOp1 N ψ₂ x :=
  compositeTrapezoidal_kernel_mul_add (ODE.clampedBeamGreen1 x) ψ₁ ψ₂ N
/-- Subtractivity of `discOp1`. -/
theorem discOp1_sub (N : ℕ) (ψ₁ ψ₂ : ℝ → ℝ) (x : ℝ) :
    discOp1 N (fun s ↦ ψ₁ s - ψ₂ s) x = discOp1 N ψ₁ x - discOp1 N ψ₂ x :=
  compositeTrapezoidal_kernel_mul_sub (ODE.clampedBeamGreen1 x) ψ₁ ψ₂ N
/-- Homogeneity of `discOp1`. -/
theorem discOp1_smul (N : ℕ) (c : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    discOp1 N (fun s ↦ c * ψ s) x = c * discOp1 N ψ x :=
  compositeTrapezoidal_kernel_mul_smul (ODE.clampedBeamGreen1 x) c ψ N
/-- Node congruence of `discOp1`. -/
theorem discOp1_congr_nodes {N : ℕ} {ψ₁ ψ₂ : ℝ → ℝ}
    (hEq : ∀ j ≤ N, ψ₁ (gridNode N j) = ψ₂ (gridNode N j)) (x : ℝ) :
    discOp1 N ψ₁ x = discOp1 N ψ₂ x :=
  compositeTrapezoidal_kernel_mul_congr_nodes (ODE.clampedBeamGreen1 x) hEq

/-- Additivity of `discOp2`. -/
theorem discOp2_add (N : ℕ) (ψ₁ ψ₂ : ℝ → ℝ) (x : ℝ) :
    discOp2 N (fun s ↦ ψ₁ s + ψ₂ s) x = discOp2 N ψ₁ x + discOp2 N ψ₂ x :=
  compositeTrapezoidal_kernel_mul_add (ODE.clampedBeamGreen2 x) ψ₁ ψ₂ N
/-- Subtractivity of `discOp2`. -/
theorem discOp2_sub (N : ℕ) (ψ₁ ψ₂ : ℝ → ℝ) (x : ℝ) :
    discOp2 N (fun s ↦ ψ₁ s - ψ₂ s) x = discOp2 N ψ₁ x - discOp2 N ψ₂ x :=
  compositeTrapezoidal_kernel_mul_sub (ODE.clampedBeamGreen2 x) ψ₁ ψ₂ N
/-- Homogeneity of `discOp2`. -/
theorem discOp2_smul (N : ℕ) (c : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    discOp2 N (fun s ↦ c * ψ s) x = c * discOp2 N ψ x :=
  compositeTrapezoidal_kernel_mul_smul (ODE.clampedBeamGreen2 x) c ψ N
/-- Node congruence of `discOp2`. -/
theorem discOp2_congr_nodes {N : ℕ} {ψ₁ ψ₂ : ℝ → ℝ}
    (hEq : ∀ j ≤ N, ψ₁ (gridNode N j) = ψ₂ (gridNode N j)) (x : ℝ) :
    discOp2 N ψ₁ x = discOp2 N ψ₂ x :=
  compositeTrapezoidal_kernel_mul_congr_nodes (ODE.clampedBeamGreen2 x) hEq

/-- Additivity of `discOp3`. -/
theorem discOp3_add (N : ℕ) (ψ₁ ψ₂ : ℝ → ℝ) (x : ℝ) :
    discOp3 N (fun s ↦ ψ₁ s + ψ₂ s) x = discOp3 N ψ₁ x + discOp3 N ψ₂ x :=
  compositeTrapezoidal_kernel_mul_add (ODE.clampedBeamGreen3Star x) ψ₁ ψ₂ N
/-- Subtractivity of `discOp3`. -/
theorem discOp3_sub (N : ℕ) (ψ₁ ψ₂ : ℝ → ℝ) (x : ℝ) :
    discOp3 N (fun s ↦ ψ₁ s - ψ₂ s) x = discOp3 N ψ₁ x - discOp3 N ψ₂ x :=
  compositeTrapezoidal_kernel_mul_sub (ODE.clampedBeamGreen3Star x) ψ₁ ψ₂ N
/-- Homogeneity of `discOp3`. -/
theorem discOp3_smul (N : ℕ) (c : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    discOp3 N (fun s ↦ c * ψ s) x = c * discOp3 N ψ x :=
  compositeTrapezoidal_kernel_mul_smul (ODE.clampedBeamGreen3Star x) c ψ N
/-- Node congruence of `discOp3`. -/
theorem discOp3_congr_nodes {N : ℕ} {ψ₁ ψ₂ : ℝ → ℝ}
    (hEq : ∀ j ≤ N, ψ₁ (gridNode N j) = ψ₂ (gridNode N j)) (x : ℝ) :
    discOp3 N ψ₁ x = discOp3 N ψ₂ x :=
  compositeTrapezoidal_kernel_mul_congr_nodes (ODE.clampedBeamGreen3Star x) hEq

/-- Discrete $L^1$ bound for `discOp0` from nodal bounds. -/
theorem abs_discOp0_le {N : ℕ} {ψ : ℝ → ℝ} {B x : ℝ} (hN : 0 < N) (hx : x ∈ Icc 0 1)
    (hB : ∀ j ≤ N, |ψ (gridNode N j)| ≤ B) :
    |discOp0 N ψ x| ≤ (greenL1Bound 0 + 1 / (64 * (N : ℝ))) * B := by
  rw [discOp0_apply, greenL1Bound_zero]
  exact (abs_compositeTrapezoidal_kernel_mul_le _ ψ hN hB).trans (mul_le_mul_of_nonneg_right
    (ODE.compositeTrapezoidal_abs_clampedBeamGreen0_le hx hN)
    ((abs_nonneg _).trans (hB 0 (Nat.zero_le N))))

/-- Discrete $L^1$ bound for `discOp1` from nodal bounds. -/
theorem abs_discOp1_le {N : ℕ} {ψ : ℝ → ℝ} {B x : ℝ} (hN : 0 < N) (hx : x ∈ Icc 0 1)
    (hB : ∀ j ≤ N, |ψ (gridNode N j)| ≤ B) :
    |discOp1 N ψ x| ≤ (greenL1Bound 1 + 1 / (24 * (N : ℝ))) * B := by
  rw [discOp1_apply, greenL1Bound_one]
  exact (abs_compositeTrapezoidal_kernel_mul_le _ ψ hN hB).trans (mul_le_mul_of_nonneg_right
    (ODE.compositeTrapezoidal_abs_clampedBeamGreen1_le hx hN)
    ((abs_nonneg _).trans (hB 0 (Nat.zero_le N))))

/-- Discrete $L^1$ bound for `discOp2` from nodal bounds. -/
theorem abs_discOp2_le {N : ℕ} {ψ : ℝ → ℝ} {B x : ℝ} (hN : 0 < N) (hx : x ∈ Icc 0 1)
    (hB : ∀ j ≤ N, |ψ (gridNode N j)| ≤ B) :
    |discOp2 N ψ x| ≤ (greenL1Bound 2 + 1 / (2 * (N : ℝ))) * B := by
  rw [discOp2_apply, greenL1Bound_two]
  exact (abs_compositeTrapezoidal_kernel_mul_le _ ψ hN hB).trans (mul_le_mul_of_nonneg_right
    (ODE.compositeTrapezoidal_abs_clampedBeamGreen2_le hx hN)
    ((abs_nonneg _).trans (hB 0 (Nat.zero_le N))))

/-- Discrete $L^1$ bound for `discOp3` from nodal bounds. -/
theorem abs_discOp3_le {N : ℕ} {ψ : ℝ → ℝ} {B x : ℝ} (hN : 0 < N) (hx : x ∈ Icc 0 1)
    (hB : ∀ j ≤ N, |ψ (gridNode N j)| ≤ B) :
    |discOp3 N ψ x| ≤ (greenL1Bound 3 + 11 / (4 * (N : ℝ))) * B := by
  rw [discOp3_apply, greenL1Bound_three]
  exact (abs_compositeTrapezoidal_kernel_mul_le _ ψ hN hB).trans (mul_le_mul_of_nonneg_right
    (ODE.compositeTrapezoidal_abs_clampedBeamGreen3Star_le hx hN)
    ((abs_nonneg _).trans (hB 0 (Nat.zero_le N))))

/-- Discrete $L^1$ bound for `discOp0` on `[0, 1]` from interior nodal bounds (`0 < j < N`). -/
theorem abs_discOp0_le_interior {N : ℕ} {ψ : ℝ → ℝ} {B x : ℝ} (hN : 2 ≤ N)
    (hx : x ∈ Icc 0 1) (hB : ∀ j, 0 < j → j < N → |ψ (gridNode N j)| ≤ B) :
    |discOp0 N ψ x| ≤ (greenL1Bound 0 + 1 / (64 * (N : ℝ))) * B := by
  rw [discOp0_apply, greenL1Bound_zero]
  exact (abs_compositeTrapezoidal_kernel_mul_le_interior _ ψ hN
    (ODE.clampedBeamGreen0_zero_right hx.1) (ODE.clampedBeamGreen0_one_right hx.2) hB).trans
    (mul_le_mul_of_nonneg_right (ODE.compositeTrapezoidal_abs_clampedBeamGreen0_le hx (by omega))
      ((abs_nonneg _).trans (hB 1 zero_lt_one (by omega))))

/-- Discrete $L^1$ bound for `discOp1` on `[0, 1]` from interior nodal bounds (`0 < j < N`). -/
theorem abs_discOp1_le_interior {N : ℕ} {ψ : ℝ → ℝ} {B x : ℝ} (hN : 2 ≤ N)
    (hx : x ∈ Icc 0 1) (hB : ∀ j, 0 < j → j < N → |ψ (gridNode N j)| ≤ B) :
    |discOp1 N ψ x| ≤ (greenL1Bound 1 + 1 / (24 * (N : ℝ))) * B := by
  rw [discOp1_apply, greenL1Bound_one]
  exact (abs_compositeTrapezoidal_kernel_mul_le_interior _ ψ hN
    (ODE.clampedBeamGreen1_zero_right hx.1) (ODE.clampedBeamGreen1_one_right hx.2) hB).trans
    (mul_le_mul_of_nonneg_right (ODE.compositeTrapezoidal_abs_clampedBeamGreen1_le hx (by omega))
      ((abs_nonneg _).trans (hB 1 zero_lt_one (by omega))))

/-- Discrete $L^1$ bound for `discOp2` on `[0, 1]` from interior nodal bounds (`0 < j < N`). -/
theorem abs_discOp2_le_interior {N : ℕ} {ψ : ℝ → ℝ} {B x : ℝ} (hN : 2 ≤ N)
    (hx : x ∈ Icc 0 1) (hB : ∀ j, 0 < j → j < N → |ψ (gridNode N j)| ≤ B) :
    |discOp2 N ψ x| ≤ (greenL1Bound 2 + 1 / (2 * (N : ℝ))) * B := by
  rw [discOp2_apply, greenL1Bound_two]
  exact (abs_compositeTrapezoidal_kernel_mul_le_interior _ ψ hN
    (ODE.clampedBeamGreen2_zero_right hx.1) (ODE.clampedBeamGreen2_one_right hx.2) hB).trans
    (mul_le_mul_of_nonneg_right (ODE.compositeTrapezoidal_abs_clampedBeamGreen2_le hx (by omega))
      ((abs_nonneg _).trans (hB 1 zero_lt_one (by omega))))

/-- Discrete $L^1$ bound for `discOp3` on `(0, 1)` from interior nodal bounds (`0 < j < N`). -/
theorem abs_discOp3_le_interior {N : ℕ} {ψ : ℝ → ℝ} {B x : ℝ} (hN : 2 ≤ N)
    (hx : x ∈ Ioo 0 1) (hB : ∀ j, 0 < j → j < N → |ψ (gridNode N j)| ≤ B) :
    |discOp3 N ψ x| ≤ (greenL1Bound 3 + 11 / (4 * (N : ℝ))) * B := by
  rw [discOp3_apply, greenL1Bound_three]
  exact (abs_compositeTrapezoidal_kernel_mul_le_interior _ ψ hN
    (ODE.clampedBeamGreen3Star_zero_right hx.1) (ODE.clampedBeamGreen3Star_one_right hx.2)
    hB).trans (mul_le_mul_of_nonneg_right
    (ODE.compositeTrapezoidal_abs_clampedBeamGreen3Star_le (Ioo_subset_Icc_self hx) (by omega))
    ((abs_nonneg _).trans (hB 1 zero_lt_one (by omega))))

namespace BVPProblem

/-- Discrete 8-component state vector induced by `ψ` via composite trapezoidal quadrature. -/
@[expose] noncomputable def discState (prob : BVPProblem) (N : ℕ) (ψ : ℝ → ℝ) (t : ℝ) :
    Fin 8 → ℝ
  | 0 => prob.hermitePoly t + discOp0 N ψ t
  | 1 => prob.hermitePoly (prob.φ 0 t) + discOp0 N ψ (prob.φ 0 t)
  | 2 => deriv prob.hermitePoly t + discOp1 N ψ t
  | 3 => deriv prob.hermitePoly (prob.φ 1 t) + discOp1 N ψ (prob.φ 1 t)
  | 4 => iteratedDeriv 2 prob.hermitePoly t + discOp2 N ψ t
  | 5 => iteratedDeriv 2 prob.hermitePoly (prob.φ 2 t) + discOp2 N ψ (prob.φ 2 t)
  | 6 => iteratedDeriv 3 prob.hermitePoly t + discOp3 N ψ t
  | 7 => iteratedDeriv 3 prob.hermitePoly (prob.φ 3 t) + discOp3 N ψ (prob.φ 3 t)

@[simp] theorem discState_zero (prob : BVPProblem) (N : ℕ) (ψ : ℝ → ℝ) (t : ℝ) :
    prob.discState N ψ t 0 = prob.hermitePoly t + discOp0 N ψ t := rfl
@[simp] theorem discState_one (prob : BVPProblem) (N : ℕ) (ψ : ℝ → ℝ) (t : ℝ) :
    prob.discState N ψ t 1 = prob.hermitePoly (prob.φ 0 t) + discOp0 N ψ (prob.φ 0 t) := rfl
@[simp] theorem discState_two (prob : BVPProblem) (N : ℕ) (ψ : ℝ → ℝ) (t : ℝ) :
    prob.discState N ψ t 2 = deriv prob.hermitePoly t + discOp1 N ψ t := rfl
@[simp] theorem discState_three (prob : BVPProblem) (N : ℕ) (ψ : ℝ → ℝ) (t : ℝ) :
    prob.discState N ψ t 3 = deriv prob.hermitePoly (prob.φ 1 t) + discOp1 N ψ (prob.φ 1 t) := rfl
@[simp] theorem discState_four (prob : BVPProblem) (N : ℕ) (ψ : ℝ → ℝ) (t : ℝ) :
    prob.discState N ψ t 4 = iteratedDeriv 2 prob.hermitePoly t + discOp2 N ψ t := rfl
@[simp] theorem discState_five (prob : BVPProblem) (N : ℕ) (ψ : ℝ → ℝ) (t : ℝ) :
    prob.discState N ψ t 5 =
      iteratedDeriv 2 prob.hermitePoly (prob.φ 2 t) + discOp2 N ψ (prob.φ 2 t) := rfl
@[simp] theorem discState_six (prob : BVPProblem) (N : ℕ) (ψ : ℝ → ℝ) (t : ℝ) :
    prob.discState N ψ t 6 = iteratedDeriv 3 prob.hermitePoly t + discOp3 N ψ t := rfl
@[simp] theorem discState_seven (prob : BVPProblem) (N : ℕ) (ψ : ℝ → ℝ) (t : ℝ) :
    prob.discState N ψ t 7 =
      iteratedDeriv 3 prob.hermitePoly (prob.φ 3 t) + discOp3 N ψ (prob.φ 3 t) := rfl

/-- Congruence of `BVPProblem.discState` under agreement on all grid nodes. -/
theorem discState_congr_nodes (prob : BVPProblem) {N : ℕ} {ψ₁ ψ₂ : ℝ → ℝ}
    (hEq : ∀ j ≤ N, ψ₁ (gridNode N j) = ψ₂ (gridNode N j)) (t : ℝ) :
    prob.discState N ψ₁ t = prob.discState N ψ₂ t := by
  ext i
  fin_cases i <;> simp [discOp0_congr_nodes hEq, discOp1_congr_nodes hEq,
    discOp2_congr_nodes hEq, discOp3_congr_nodes hEq]

/-- Discrete fixed-point operator `(A_N ψ)(t) = f(t, discState N ψ t)`. -/
@[expose] noncomputable def discOpA (prob : BVPProblem) (N : ℕ) (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  prob.f t (prob.discState N ψ t)
/-- Definitional formula for `BVPProblem.discOpA`. -/
theorem discOpA_def (prob : BVPProblem) (N : ℕ) (ψ : ℝ → ℝ) :
    prob.discOpA N ψ = fun t ↦ prob.f t (prob.discState N ψ t) := rfl
/-- Pointwise formula for `BVPProblem.discOpA`. -/
theorem discOpA_apply (prob : BVPProblem) (N : ℕ) (ψ : ℝ → ℝ) (t : ℝ) :
    prob.discOpA N ψ t = prob.f t (prob.discState N ψ t) := rfl
/-- Congruence of `BVPProblem.discOpA` under agreement on all grid nodes. -/
theorem discOpA_congr_nodes (prob : BVPProblem) {N : ℕ} {ψ₁ ψ₂ : ℝ → ℝ}
    (hEq : ∀ j ≤ N, ψ₁ (gridNode N j) = ψ₂ (gridNode N j)) (t : ℝ) :
    prob.discOpA N ψ₁ t = prob.discOpA N ψ₂ t := by
  simp only [discOpA_apply, prob.discState_congr_nodes hEq t]

end BVPProblem

/-- Discrete fixed-point iterate `Ψ_k` defined by `Ψ₀ = ψ₀` and `Ψ_{k+1} = discOpA N Ψ_k`. -/
@[expose] noncomputable def discPsi (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N : ℕ) : ℕ → ℝ → ℝ
  | 0 => ψ₀
  | k + 1 => prob.discOpA N (discPsi prob ψ₀ N k)

@[simp] theorem discPsi_zero (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N : ℕ) :
    discPsi prob ψ₀ N 0 = ψ₀ := rfl
@[simp] theorem discPsi_succ (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) :
    discPsi prob ψ₀ N (k + 1) = prob.discOpA N (discPsi prob ψ₀ N k) := rfl
/-- Pointwise successor formula for `discPsi`. -/
theorem discPsi_succ_apply (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) (t : ℝ) :
    discPsi prob ψ₀ N (k + 1) t = prob.discOpA N (discPsi prob ψ₀ N k) t := rfl
/-- Canonical discrete initialization at grid nodes: `Ψ₀(t_i) = f(t_i, 0)`. -/
theorem discPsi_canonical_zero_eq (prob : BVPProblem) (N i : ℕ) :
    discPsi prob (canonicalPsiZero prob) N 0 (gridNode N i) = prob.f (gridNode N i) 0 := by
  rw [discPsi_zero, canonicalPsiZero_apply]

/-- Discrete iterate `U_k(t) = g(t) + G₀^N(Ψ_k)(t)`. -/
@[expose] noncomputable def discU (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) (t : ℝ) : ℝ :=
  prob.hermitePoly t + discOp0 N (discPsi prob ψ₀ N k) t
/-- Definitional formula for `discU`. -/
theorem discU_def (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) :
    discU prob ψ₀ N k = fun t ↦ prob.hermitePoly t + discOp0 N (discPsi prob ψ₀ N k) t := rfl
/-- Pointwise formula for `discU`. -/
theorem discU_apply (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) (t : ℝ) :
    discU prob ψ₀ N k t = prob.hermitePoly t + discOp0 N (discPsi prob ψ₀ N k) t := rfl
/-- Delayed discrete iterate `Ū_k(t) = U_k(φ₀(t))`. -/
@[expose] noncomputable def discUbar (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) (t : ℝ) : ℝ :=
  discU prob ψ₀ N k (prob.φ 0 t)
/-- Definitional formula for `discUbar`. -/
theorem discUbar_def (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) :
    discUbar prob ψ₀ N k = fun t ↦ discU prob ψ₀ N k (prob.φ 0 t) := rfl
/-- Pointwise formula for `discUbar`. -/
theorem discUbar_apply (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) (t : ℝ) :
    discUbar prob ψ₀ N k t = discU prob ψ₀ N k (prob.φ 0 t) := rfl

/-- Discrete iterate `Y_k(t) = g'(t) + G₁^N(Ψ_k)(t)`. -/
@[expose] noncomputable def discY (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) (t : ℝ) : ℝ :=
  deriv prob.hermitePoly t + discOp1 N (discPsi prob ψ₀ N k) t
/-- Definitional formula for `discY`. -/
theorem discY_def (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) :
    discY prob ψ₀ N k = fun t ↦ deriv prob.hermitePoly t + discOp1 N (discPsi prob ψ₀ N k) t :=
  rfl
/-- Pointwise formula for `discY`. -/
theorem discY_apply (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) (t : ℝ) :
    discY prob ψ₀ N k t = deriv prob.hermitePoly t + discOp1 N (discPsi prob ψ₀ N k) t := rfl
/-- Delayed discrete iterate `Ȳ_k(t) = Y_k(φ₁(t))`. -/
@[expose] noncomputable def discYbar (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) (t : ℝ) : ℝ :=
  discY prob ψ₀ N k (prob.φ 1 t)
/-- Definitional formula for `discYbar`. -/
theorem discYbar_def (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) :
    discYbar prob ψ₀ N k = fun t ↦ discY prob ψ₀ N k (prob.φ 1 t) := rfl
/-- Pointwise formula for `discYbar`. -/
theorem discYbar_apply (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) (t : ℝ) :
    discYbar prob ψ₀ N k t = discY prob ψ₀ N k (prob.φ 1 t) := rfl

/-- Discrete iterate `V_k(t) = g''(t) + G₂^N(Ψ_k)(t)`. -/
@[expose] noncomputable def discV (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) (t : ℝ) : ℝ :=
  iteratedDeriv 2 prob.hermitePoly t + discOp2 N (discPsi prob ψ₀ N k) t
/-- Definitional formula for `discV`. -/
theorem discV_def (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) :
    discV prob ψ₀ N k = fun t ↦
      iteratedDeriv 2 prob.hermitePoly t + discOp2 N (discPsi prob ψ₀ N k) t := rfl
/-- Pointwise formula for `discV`. -/
theorem discV_apply (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) (t : ℝ) :
    discV prob ψ₀ N k t =
      iteratedDeriv 2 prob.hermitePoly t + discOp2 N (discPsi prob ψ₀ N k) t := rfl
/-- Delayed discrete iterate `V̄_k(t) = V_k(φ₂(t))`. -/
@[expose] noncomputable def discVbar (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) (t : ℝ) : ℝ :=
  discV prob ψ₀ N k (prob.φ 2 t)
/-- Definitional formula for `discVbar`. -/
theorem discVbar_def (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) :
    discVbar prob ψ₀ N k = fun t ↦ discV prob ψ₀ N k (prob.φ 2 t) := rfl
/-- Pointwise formula for `discVbar`. -/
theorem discVbar_apply (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) (t : ℝ) :
    discVbar prob ψ₀ N k t = discV prob ψ₀ N k (prob.φ 2 t) := rfl

/-- Discrete iterate `Z_k(t) = g'''(t) + G₃^{*,N}(Ψ_k)(t)`. -/
@[expose] noncomputable def discZ (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) (t : ℝ) : ℝ :=
  iteratedDeriv 3 prob.hermitePoly t + discOp3 N (discPsi prob ψ₀ N k) t
/-- Definitional formula for `discZ`. -/
theorem discZ_def (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) :
    discZ prob ψ₀ N k = fun t ↦
      iteratedDeriv 3 prob.hermitePoly t + discOp3 N (discPsi prob ψ₀ N k) t := rfl
/-- Pointwise formula for `discZ`. -/
theorem discZ_apply (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) (t : ℝ) :
    discZ prob ψ₀ N k t =
      iteratedDeriv 3 prob.hermitePoly t + discOp3 N (discPsi prob ψ₀ N k) t := rfl
/-- Delayed discrete iterate `Z̄_k(t) = Z_k(φ₃(t))`. -/
@[expose] noncomputable def discZbar (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) (t : ℝ) : ℝ :=
  discZ prob ψ₀ N k (prob.φ 3 t)
/-- Definitional formula for `discZbar`. -/
theorem discZbar_def (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) :
    discZbar prob ψ₀ N k = fun t ↦ discZ prob ψ₀ N k (prob.φ 3 t) := rfl
/-- Pointwise formula for `discZbar`. -/
theorem discZbar_apply (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) (t : ℝ) :
    discZbar prob ψ₀ N k t = discZ prob ψ₀ N k (prob.φ 3 t) := rfl

/-- Component `0` of `prob.discState N (discPsi prob ψ₀ N k) t` equals `discU`. -/
theorem discState_discPsi_zero (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) (t : ℝ) :
    prob.discState N (discPsi prob ψ₀ N k) t 0 = discU prob ψ₀ N k t := rfl
/-- Component `1` of `prob.discState N (discPsi prob ψ₀ N k) t` equals `discUbar`. -/
theorem discState_discPsi_one (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) (t : ℝ) :
    prob.discState N (discPsi prob ψ₀ N k) t 1 = discUbar prob ψ₀ N k t := rfl
/-- Component `2` of `prob.discState N (discPsi prob ψ₀ N k) t` equals `discY`. -/
theorem discState_discPsi_two (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) (t : ℝ) :
    prob.discState N (discPsi prob ψ₀ N k) t 2 = discY prob ψ₀ N k t := rfl
/-- Component `3` of `prob.discState N (discPsi prob ψ₀ N k) t` equals `discYbar`. -/
theorem discState_discPsi_three (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) (t : ℝ) :
    prob.discState N (discPsi prob ψ₀ N k) t 3 = discYbar prob ψ₀ N k t := rfl
/-- Component `4` of `prob.discState N (discPsi prob ψ₀ N k) t` equals `discV`. -/
theorem discState_discPsi_four (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) (t : ℝ) :
    prob.discState N (discPsi prob ψ₀ N k) t 4 = discV prob ψ₀ N k t := rfl
/-- Component `5` of `prob.discState N (discPsi prob ψ₀ N k) t` equals `discVbar`. -/
theorem discState_discPsi_five (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) (t : ℝ) :
    prob.discState N (discPsi prob ψ₀ N k) t 5 = discVbar prob ψ₀ N k t := rfl
/-- Component `6` of `prob.discState N (discPsi prob ψ₀ N k) t` equals `discZ`. -/
theorem discState_discPsi_six (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) (t : ℝ) :
    prob.discState N (discPsi prob ψ₀ N k) t 6 = discZ prob ψ₀ N k t := rfl
/-- Component `7` of `prob.discState N (discPsi prob ψ₀ N k) t` equals `discZbar`. -/
theorem discState_discPsi_seven (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (N k : ℕ) (t : ℝ) :
    prob.discState N (discPsi prob ψ₀ N k) t 7 = discZbar prob ψ₀ N k t := rfl

/-- Discrete grid max-norm `‖g‖_{ω̄_h} = max_{0 ≤ i ≤ N} |g(tᵢ)|`. -/
@[expose] noncomputable def discSupNorm (N : ℕ) (g : ℝ → ℝ) : ℝ :=
  (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ fun i ↦
    |g (gridNode N i)|

/-- Definitional formula for `discSupNorm`. -/
theorem discSupNorm_def (N : ℕ) (g : ℝ → ℝ) :
    discSupNorm N g =
      (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ fun i ↦
        |g (gridNode N i)| := rfl

/-- Nonnegativity of `discSupNorm`. -/
theorem discSupNorm_nonneg (N : ℕ) (g : ℝ → ℝ) : 0 ≤ discSupNorm N g := by
  rw [discSupNorm_def]
  exact (abs_nonneg _).trans
    (Finset.le_sup' (fun i ↦ |g (gridNode N i)|) (Finset.mem_range.mpr (Nat.succ_pos N)))

/-- Pointwise bound `|g (gridNode N i)| ≤ discSupNorm N g` for `i ≤ N`. -/
theorem abs_le_discSupNorm {N i : ℕ} (hi : i ≤ N) (g : ℝ → ℝ) :
    |g (gridNode N i)| ≤ discSupNorm N g := by
  rw [discSupNorm_def]
  exact Finset.le_sup' (fun j ↦ |g (gridNode N j)|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- Characterization of upper bounds on `discSupNorm`. -/
theorem discSupNorm_le_iff (N : ℕ) (g : ℝ → ℝ) (B : ℝ) :
    discSupNorm N g ≤ B ↔ ∀ i ≤ N, |g (gridNode N i)| ≤ B :=
  ⟨fun h i hi ↦ (abs_le_discSupNorm hi g).trans h, fun h ↦ by
    rw [discSupNorm_def]
    exact Finset.sup'_le _ _ fun i hi ↦ h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))⟩

end DiscreteGridAndOperators

/-! ### 2. Quadrature Estimates (Proposition 3) and $1/(4N)$ Counterexamples -/

section Proposition3

private lemma not_inv_sq_bound_of_inv_linear_on {S : ℕ → Prop} {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ m : ℕ, ∃ N : ℕ, m < N ∧ 0 < N ∧ S N ∧ c / (N : ℝ) ≤ f N) :
    ¬ ∃ C : ℝ, ∀ N : ℕ, 0 < N → S N → f N ≤ C / (N : ℝ) ^ 2 := by
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max C 0 / c)
  obtain ⟨N, hmN, hN, hSN, hfN⟩ := hf m
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 : c * (N : ℝ) ^ 2 ≤ C * (N : ℝ) :=
    (div_le_div_iff₀ hN_pos (pow_pos hN_pos 2)).mp (hfN.trans (hC N hN hSN))
  have hmul : c * (N : ℝ) ≤ C := by
    nlinarith [nonpos_of_mul_nonpos_left (show (c * (N : ℝ) - C) * (N : ℝ) ≤ 0 by linarith) hN_pos]
  have hN_le : (N : ℝ) ≤ max C 0 / c :=
    (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hmul.trans (le_max_left C 0))
  linarith [show (m : ℝ) < (N : ℝ) from Nat.cast_lt.mpr hmN]

private lemma not_inv_sq_bound_of_inv_linear {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ m : ℕ, ∃ N : ℕ, m < N ∧ 0 < N ∧ c / (N : ℝ) ≤ f N) :
    ¬ ∃ C : ℝ, ∀ N : ℕ, 0 < N → f N ≤ C / (N : ℝ) ^ 2 := fun ⟨C, hC⟩ ↦
  not_inv_sq_bound_of_inv_linear_on (S := fun _ ↦ True) hc
    (fun m ↦ let ⟨N, h1, h2, h3⟩ := hf m; ⟨N, h1, h2, trivial, h3⟩) ⟨C, fun N hN _ ↦ hC N hN⟩

/-- Uniform $O(N^{-2})$ composite trapezoidal quadrature estimate for `discOp0`, `discOp1`, and
`discOp2` across all `x ∈ [0, 1]` (covering both `gridNode N i` and delayed points `φ_m(t_i)`). -/
theorem prop3_op012 {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ (Icc 0 1)) :
    ∃ C ≥ 0, ∀ {N : ℕ}, 0 < N → ∀ {x : ℝ}, x ∈ Icc 0 1 →
      |ODE.clampedBeamOp0 ψ x - discOp0 N ψ x| ≤ C / (N : ℝ) ^ 2 ∧
      |ODE.clampedBeamOp1 ψ x - discOp1 N ψ x| ≤ C / (N : ℝ) ^ 2 ∧
      |ODE.clampedBeamOp2 ψ x - discOp2 N ψ x| ≤ C / (N : ℝ) ^ 2 := by
  obtain ⟨C₀, hC₀, h0⟩ := ODE.abs_clampedBeamOp0_sub_compositeTrapezoidal_le hψ
  obtain ⟨C₁, _, h1⟩ := ODE.abs_clampedBeamOp1_sub_compositeTrapezoidal_le hψ
  obtain ⟨C₂, _, h2⟩ := ODE.abs_clampedBeamOp2_sub_compositeTrapezoidal_le hψ
  refine ⟨max C₀ (max C₁ C₂), hC₀.trans (le_max_left _ _), fun {N} hN {x} hx ↦ ?_⟩
  have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
  exact ⟨(h0 hN hx).trans (div_le_div_of_nonneg_right (le_max_left _ _) hN2),
    (h1 hN hx).trans (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hN2),
    (h2 hN hx).trans (div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hN2)⟩

/-- Interior-node $O(N^{-2})$ composite trapezoidal quadrature estimate for `discOp3` at every
interior grid node `0 < i < N`. -/
theorem prop3_op3_interior {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ (Icc 0 1)) :
    ∃ C ≥ 0, ∀ {N i : ℕ}, 0 < N → 0 < i → i < N →
      |ODE.clampedBeamOp3 ψ (gridNode N i) - discOp3 N ψ (gridNode N i)| ≤ C / (N : ℝ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := ODE.abs_clampedBeamOp3_sub_compositeTrapezoidal_node_le hψ
  exact ⟨C, hC, fun {N i} hN hi0 hiN ↦ by
    simpa only [gridNode_def, discOp3_apply] using h hN hi0 hiN⟩

/-- Global $O(N^{-1})$ composite trapezoidal quadrature estimate for `discOp3` across all
`x ∈ [0, 1]` (covering boundary nodes `i = 0, N` and delayed points `φ₃(t_i)`). -/
theorem prop3_op3_global {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ (Icc 0 1)) :
    ∃ C ≥ 0, ∀ {N : ℕ}, 0 < N → ∀ {x : ℝ}, x ∈ Icc 0 1 →
      |ODE.clampedBeamOp3 ψ x - discOp3 N ψ x| ≤ C / (N : ℝ) := by
  obtain ⟨C, hC, h⟩ := ODE.abs_clampedBeamOp3_sub_compositeTrapezoidal_le hψ
  exact ⟨C, hC, fun {N} hN {x} hx ↦ by simpa only [discOp3_apply] using h hN hx⟩

/-- Counterexample showing that uniform $O(N^{-2})$ quadrature fails at boundary grid nodes for
`discOp3`: for `ψ ≡ 1`,
`|ODE.clampedBeamOp3 ψ (gridNode N 0) - discOp3 N ψ (gridNode N 0)| = 1 / (4 * N)` for all
`N ≥ 1`. -/
theorem prop3_op3_boundary_counterexample :
    let ψ : ℝ → ℝ := fun _ ↦ 1
    ContDiffOn ℝ ⊤ ψ (Icc 0 1) ∧
      (∀ N : ℕ, 0 < N →
        |ODE.clampedBeamOp3 ψ (gridNode N 0) - discOp3 N ψ (gridNode N 0)| = 1 / (4 * (N : ℝ))) ∧
      ¬ ∃ C : ℝ, ∀ N : ℕ, 0 < N →
        |ODE.clampedBeamOp3 ψ (gridNode N 0) - discOp3 N ψ (gridNode N 0)| ≤ C / (N : ℝ) ^ 2 := by
  intro ψ
  have hexact : ∀ N : ℕ, 0 < N →
      |ODE.clampedBeamOp3 ψ (gridNode N 0) - discOp3 N ψ (gridNode N 0)| = 1 / (4 * (N : ℝ)) :=
    fun N hN ↦ by
      rw [gridNode_zero, discOp3_apply, show (fun s ↦ ODE.clampedBeamGreen3Star 0 s * ψ s) =
        ODE.clampedBeamGreen3Star 0 by ext; simp [ψ], abs_sub_comm,
        ODE.compositeTrapezoidal_clampedBeamGreen3Star_zero_sub hN, abs_of_pos (by positivity)]
  refine ⟨contDiffOn_const, hexact, not_inv_sq_bound_of_inv_linear (by norm_num : (0 : ℝ) < 1 / 4)
    fun m ↦ ⟨m + 1, Nat.lt_succ_self m, Nat.succ_pos m, by
      rw [hexact (m + 1) (Nat.succ_pos m)]
      linarith [show (1 / 4 : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / (4 * ((m + 1 : ℕ) : ℝ)) by ring]⟩⟩

/-- Counterexample showing that uniform $O(N^{-2})$ quadrature fails at off-grid delayed nodes
`φ₃ (gridNode N i)` for `discOp3`: for `ψ ≡ 1` and `φ₃ ≡ 1 / 4`, at `N = 4 * m + 1` the error
equals `1 / (4 * N)`. -/
theorem prop3_op3_delay_counterexample :
    let ψ : ℝ → ℝ := fun _ ↦ 1
    let φ₃ : ℝ → ℝ := fun _ ↦ 1 / 4
    ContDiffOn ℝ ⊤ ψ (Icc 0 1) ∧ ContDiffOn ℝ ⊤ φ₃ (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, φ₃ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ m : ℕ, let N := 4 * m + 1
        |ODE.clampedBeamOp3 ψ (φ₃ (gridNode N 0)) - discOp3 N ψ (φ₃ (gridNode N 0))| =
          1 / (4 * (N : ℝ))) ∧
      ¬ ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ i ≤ N,
        |ODE.clampedBeamOp3 ψ (φ₃ (gridNode N i)) - discOp3 N ψ (φ₃ (gridNode N i))| ≤
          C / (N : ℝ) ^ 2 := by
  intro ψ φ₃
  have hexact : ∀ m : ℕ, let N := 4 * m + 1
      |ODE.clampedBeamOp3 ψ (φ₃ (gridNode N 0)) - discOp3 N ψ (φ₃ (gridNode N 0))| =
        1 / (4 * (N : ℝ)) := fun m ↦ by
    intro N
    dsimp only [φ₃, N]
    rw [discOp3_apply, show (fun s ↦ ODE.clampedBeamGreen3Star (1 / 4) s * ψ s) =
      ODE.clampedBeamGreen3Star (1 / 4) by ext; simp [ψ], abs_sub_comm,
      ODE.compositeTrapezoidal_clampedBeamGreen3Star_quarter_sub m, abs_of_pos (by positivity)]
  refine ⟨contDiffOn_const, contDiffOn_const, fun _ _ ↦ ⟨by norm_num, by norm_num⟩, hexact,
    fun ⟨C, hC⟩ ↦ not_inv_sq_bound_of_inv_linear (by norm_num : (0 : ℝ) < 1 / 4) (fun m ↦
      ⟨4 * m + 1, by omega, Nat.succ_pos _, by
        rw [hexact m]
        linarith [show (1 / 4 : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
          1 / (4 * ((4 * m + 1 : ℕ) : ℝ)) by ring]⟩)
      ⟨C, fun N hN ↦ hC N hN 0 (Nat.zero_le N)⟩⟩

end Proposition3

/-! ### 3. Counterexamples to Unguarded Proposition 4 and Theorem 3 -/

section Counterexamples

private lemma hermitePoly_zero_of_zero_bc (prob : BVPProblem)
    (ha : prob.a = 0) (hb : prob.b = 0) (hc : prob.c = 0) (hd : prob.d = 0) :
    prob.hermitePoly = fun _ ↦ 0 := by
  ext t; rw [prob.hermitePoly_apply, ODE.clampedBeamBoundaryPoly_def, ha, hb, hc, hd]; ring

private lemma hermiteDerivNorm_zero_of_zero_bc (prob : BVPProblem)
    (ha : prob.a = 0) (hb : prob.b = 0) (hc : prob.c = 0) (hd : prob.d = 0) (m : Fin 4) :
    prob.hermiteDerivNorm m = 0 := by
  refine le_antisymm ?_ (prob.hermiteDerivNorm_nonneg m)
  rw [prob.hermiteDerivNorm_le_iff]; intro t _
  rw [hermitePoly_zero_of_zero_bc prob ha hb hc hd]; fin_cases m <;> simp

/-- Uncoupled $C^\infty$ counterexample showing that uniform $O(N^{-2})$ grid error bounds fail
at the boundary node `gridNode N 0` for `discZ`: for `f ≡ 1`, `a = b = c = d = 0`, `M = 1`, and
`L = 0`, at every `k : ℕ` and `N ≥ 1` both `|discZ - iterZ|` and `|discZ - u'''|` at
`gridNode N 0` equal `1 / (4 * N)`. -/
theorem prop4_uncoupled_counterexample :
    let prob : BVPProblem := ⟨fun _ _ ↦ 1, fun _ t ↦ t, 0, 0, 0, 0⟩
    ContDiff ℝ ⊤ (Function.uncurry prob.f) ∧
      (∀ m, ContDiff ℝ ⊤ (prob.φ m)) ∧
      (∀ m, ∀ t ∈ Icc (0 : ℝ) 1, prob.φ m t ∈ Icc 0 1) ∧
      (∀ p ∈ prob.domainD 1, |prob.f p.1 p.2| ≤ 1) ∧
      (∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
        (t, x₁) ∈ prob.domainD 1 → (t, x₂) ∈ prob.domainD 1 →
        |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, (0 : Fin 8 → ℝ) i * |x₁ i - x₂ i|) ∧
      contractionConst 0 < 1 ∧
      ∃ u : ℝ → ℝ, prob.IsSolution u ∧ prob.SatisfiesAPrioriBound 1 u ∧
        (∀ v, prob.IsSolution v → prob.SatisfiesAPrioriBound 1 v → EqOn v u (Icc 0 1)) ∧
        (∀ k N : ℕ, 0 < N →
          |discZ prob (canonicalPsiZero prob) N k (gridNode N 0) -
              iterZ prob (canonicalPsiZero prob) k (gridNode N 0)| = 1 / (4 * (N : ℝ)) ∧
          |discZ prob (canonicalPsiZero prob) N k (gridNode N 0) -
              iteratedDerivWithin 3 u (Icc 0 1) (gridNode N 0)| = 1 / (4 * (N : ℝ))) ∧
        (∀ k : ℕ, ¬ ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ i ≤ N,
          |discZ prob (canonicalPsiZero prob) N k (gridNode N i) -
              iterZ prob (canonicalPsiZero prob) k (gridNode N i)| ≤ C / (N : ℝ) ^ 2) ∧
        (∀ k : ℕ, ¬ ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ i ≤ N,
          |discZ prob (canonicalPsiZero prob) N k (gridNode N i) -
              iteratedDerivWithin 3 u (Icc 0 1) (gridNode N i)| ≤ C / (N : ℝ) ^ 2) := by
  intro prob
  have hpoly : prob.hermitePoly = fun _ ↦ 0 := hermitePoly_zero_of_zero_bc prob rfl rfl rfl rfl
  have hiter_eq : ∀ k : ℕ, iterPsi prob (canonicalPsiZero prob) k = fun _ ↦ 1 := fun k ↦ by
    cases k <;> [rw [iterPsi_zero, canonicalPsiZero_def]; rw [iterPsi_succ, prob.opA_def]]
  have hdisc_eq : ∀ N k : ℕ, discPsi prob (canonicalPsiZero prob) N k = fun _ ↦ 1 := fun N k ↦ by
    cases k <;> [rw [discPsi_zero, canonicalPsiZero_def]; rw [discPsi_succ, prob.discOpA_def]]
  let u : ℝ → ℝ := fun t ↦ ODE.clampedBeamBoundaryPoly 0 0 0 0 t + ODE.clampedBeamOp0 (fun _ ↦ 1) t
  have hu_sol_lin : ODE.IsClampedBeamBVPSol 0 0 0 0 (fun _ ↦ 1) u :=
    ODE.isClampedBeamBVPSol_hermite_add_op 0 0 0 0 continuousOn_const
  have hu_ap : prob.SatisfiesAPrioriBound 1 u := fun m t ht ↦ by
    rw [hermiteDerivNorm_zero_of_zero_bc prob rfl rfl rfl rfl m, zero_add, mul_one]
    have hm1 : ∀ s ∈ Icc (0 : ℝ) 1, |(1 : ℝ)| ≤ 1 := fun _ _ ↦ by norm_num
    have h1 := ODE.eqOn_deriv_of_isClampedBeamBVPSol hu_sol_lin ht
    have h2 := ODE.eqOn_iteratedDerivWithin_two_of_isClampedBeamBVPSol hu_sol_lin ht
    have h3 := ODE.eqOn_iteratedDerivWithin_three_of_isClampedBeamBVPSol hu_sol_lin ht
    fin_cases m <;> dsimp only
    · rw [show (⟨0, by omega⟩ : Fin 4) = 0 from rfl, iteratedDerivWithin_zero, greenL1Bound_zero]
      dsimp only [u]; rw [ODE.clampedBeamBoundaryPoly_def]
      simpa only [zero_add, zero_sub, zero_mul, add_zero, mul_zero, neg_zero, mul_one] using
        ODE.abs_clampedBeamOp0_le continuousOn_const hm1 ht
    · rw [show (⟨1, by omega⟩ : Fin 4) = 1 from rfl, iteratedDerivWithin_one]; dsimp only at h1
      rw [h1, ODE.derivWithin_clampedBeamBoundaryPoly _ _ _ _ ht, greenL1Bound_one]
      simpa only [zero_add, zero_sub, zero_mul, add_zero, mul_zero, neg_zero, mul_one] using
        ODE.abs_clampedBeamOp1_le continuousOn_const hm1 ht
    · rw [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl]; dsimp only at h2
      rw [h2, ODE.iteratedDerivWithin_two_clampedBeamBoundaryPoly _ _ _ _ ht, greenL1Bound_two]
      simpa only [zero_add, zero_sub, zero_mul, add_zero, mul_zero, neg_zero, mul_one] using
        ODE.abs_clampedBeamOp2_le continuousOn_const hm1 ht
    · rw [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl]; dsimp only at h3
      rw [h3, ODE.iteratedDerivWithin_three_clampedBeamBoundaryPoly _ _ _ _ ht, greenL1Bound_three]
      simpa only [zero_add, zero_sub, zero_mul, add_zero, mul_zero, neg_zero, mul_one] using
        ODE.abs_clampedBeamOp3_le continuousOn_const hm1 ht
  have hu_uniq : ∀ v, prob.IsSolution v → prob.SatisfiesAPrioriBound 1 v → EqOn v u (Icc 0 1) :=
    fun v hv _ ↦ ((ODE.isClampedBeamBVPSol_iff_eqOn continuousOn_const).mp hv).trans fun _ _ ↦ rfl
  have hu3_zero : iteratedDerivWithin 3 u (Icc 0 1) 0 = ODE.clampedBeamOp3 (fun _ ↦ 1) 0 := by
    have h3 := ODE.eqOn_iteratedDerivWithin_three_of_isClampedBeamBVPSol hu_sol_lin
      (left_mem_Icc.mpr zero_le_one)
    dsimp only at h3
    rw [h3, ODE.iteratedDerivWithin_three_clampedBeamBoundaryPoly _ _ _ _
      (left_mem_Icc.mpr zero_le_one)]; ring
  have hexact : ∀ k N : ℕ, 0 < N →
      |discZ prob (canonicalPsiZero prob) N k (gridNode N 0) -
          iterZ prob (canonicalPsiZero prob) k (gridNode N 0)| = 1 / (4 * (N : ℝ)) ∧
      |discZ prob (canonicalPsiZero prob) N k (gridNode N 0) -
          iteratedDerivWithin 3 u (Icc 0 1) (gridNode N 0)| = 1 / (4 * (N : ℝ)) := by
    intro k N hN
    have hz1 : discZ prob (canonicalPsiZero prob) N k 0 = discOp3 N (fun _ ↦ 1) 0 := by
      rw [discZ_apply, hpoly, hdisc_eq N k]; simp
    have hz2 : iterZ prob (canonicalPsiZero prob) k 0 = ODE.clampedBeamOp3 (fun _ ↦ 1) 0 := by
      rw [iterZ_apply, hpoly, hiter_eq k]; simp
    have hval : |discOp3 N (fun _ ↦ 1) 0 - ODE.clampedBeamOp3 (fun _ ↦ 1) 0| =
        1 / (4 * (N : ℝ)) := by
      rw [discOp3_apply, show (fun s ↦ ODE.clampedBeamGreen3Star 0 s * (1 : ℝ)) =
        ODE.clampedBeamGreen3Star 0 by ext; ring,
        ODE.compositeTrapezoidal_clampedBeamGreen3Star_zero_sub hN, abs_of_pos (by positivity)]
    rw [gridNode_zero, hz1, hz2, hu3_zero]; exact ⟨hval, hval⟩
  refine ⟨contDiff_const, fun _ ↦ contDiff_id, fun _ _ ht ↦ ht, fun _ _ ↦ by norm_num,
    fun _ _ _ _ _ ↦ by simp [prob], by rw [contractionConst_def]; simp, u,
    (prob.isSolution_iff u).mpr hu_sol_lin, hu_ap, hu_uniq, hexact, ?_, ?_⟩
  · exact fun k ⟨C, hC⟩ ↦ not_inv_sq_bound_of_inv_linear (by norm_num : (0 : ℝ) < 1 / 4)
      (fun m ↦ ⟨m + 1, Nat.lt_succ_self m, Nat.succ_pos m, by
        rw [(hexact k (m + 1) (Nat.succ_pos m)).1]
        linarith [show (1 / 4 : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / (4 * ((m + 1 : ℕ) : ℝ)) by ring]⟩)
      ⟨C, fun N hN ↦ hC N hN 0 (Nat.zero_le N)⟩
  · exact fun k ⟨C, hC⟩ ↦ not_inv_sq_bound_of_inv_linear (by norm_num : (0 : ℝ) < 1 / 4)
      (fun m ↦ ⟨m + 1, Nat.lt_succ_self m, Nat.succ_pos m, by
        rw [(hexact k (m + 1) (Nat.succ_pos m)).2]
        linarith [show (1 / 4 : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / (4 * ((m + 1 : ℕ) : ℝ)) by ring]⟩)
      ⟨C, fun N hN ↦ hC N hN 0 (Nat.zero_le N)⟩

private lemma coupled_op012_fail_aux
    (op_d : ℕ → (ℝ → ℝ) → ℝ → ℝ) (op_c : (ℝ → ℝ) → ℝ → ℝ)
    (hsmul_d : ∀ N a ψ x, op_d N (fun s ↦ a * ψ s) x = a * op_d N ψ x)
    (hsmul_c : ∀ a ψ x, op_c (fun s ↦ a * ψ s) x = a * op_c ψ x)
    {c c_lin A_low Q_const : ℝ} {ε : ℕ → ℝ} (idx : ℕ → ℕ)
    (hc_nn : 0 ≤ c) (hc_lin : 0 < c_lin) (hA : 0 < A_low)
    (hidx_le : ∀ N : ℕ, 0 < N → idx N ≤ N)
    (hε : ∀ m : ℕ, let N := 4 * m + 1; c_lin / (N : ℝ) ≤ ε N ∧ c + ε N ≤ 1)
    (hop_low : ∀ m : ℕ, 100 ≤ m → let N := 4 * m + 1
      A_low ≤ op_c (fun _ ↦ 1) (gridNode N (idx N)))
    (hquad : ∀ m : ℕ, 100 ≤ m → let N := 4 * m + 1
      |op_d N (fun _ ↦ 1) (gridNode N (idx N)) - op_c (fun _ ↦ 1) (gridNode N (idx N))| ≤
        Q_const / (N : ℝ) ^ 2) :
    ¬ ∃ C : ℝ, ∀ m : ℕ, let N := 4 * m + 1; ∀ i ≤ N,
      |op_d N (fun _ ↦ c + ε N) (gridNode N i) - op_c (fun _ ↦ c) (gridNode N i)| ≤
        C / (N : ℝ) ^ 2 := by
  rintro ⟨C, hC⟩
  let c_half : ℝ := c_lin * A_low / 2
  have hc_half : 0 < c_half := by positivity
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * Q_const / (c_lin * A_low))
  refine not_inv_sq_bound_of_inv_linear_on (S := fun N ↦ ∃ m, N = 4 * m + 1)
    (f := fun N ↦ |op_d N (fun _ ↦ c + ε N) (gridNode N (idx N)) -
      op_c (fun _ ↦ c) (gridNode N (idx N))|) (c := c_half) hc_half (fun m_idx ↦ ?_)
    ⟨C, fun N hN ⟨m, hm_eq⟩ ↦ by subst hm_eq; exact hC m (idx (4 * m + 1)) (hidx_le _ hN)⟩
  let m := m_idx + M₀ + 100; let N := 4 * m + 1
  have hN : 0 < N := Nat.succ_pos _; have hm100 : 100 ≤ m := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_gt : 2 * Q_const / (c_lin * A_low) < (N : ℝ) :=
    hM₀.trans_le (by dsimp only [N, m]; push_cast; linarith)
  have hεm := hε m; have hop := hop_low m hm100
  have hε_nn : 0 ≤ ε N := le_trans (div_nonneg hc_lin.le hN_pos.le) hεm.1
  have hid : op_d N (fun _ ↦ c + ε N) (gridNode N (idx N)) -
      op_c (fun _ ↦ c) (gridNode N (idx N)) =
      ε N * op_c (fun _ ↦ 1) (gridNode N (idx N)) +
        (c + ε N) * (op_d N (fun _ ↦ 1) (gridNode N (idx N)) -
          op_c (fun _ ↦ 1) (gridNode N (idx N))) := by
    rw [show (fun _ : ℝ ↦ c + ε N) = fun _ ↦ (c + ε N) * (1 : ℝ) from by ext; ring,
      show (fun _ : ℝ ↦ c) = fun _ ↦ c * (1 : ℝ) from by ext; ring, hsmul_d, hsmul_c]; ring
  have hterm1 : (c_lin * A_low) / (N : ℝ) ≤
      |ε N * op_c (fun _ ↦ 1) (gridNode N (idx N))| := by
    rw [abs_of_nonneg (mul_nonneg hε_nn (hA.le.trans hop)),
      show (c_lin * A_low) / (N : ℝ) = (c_lin / (N : ℝ)) * A_low by ring]
    exact mul_le_mul hεm.1 hop hA.le hε_nn
  have hterm2 : |(c + ε N) * (op_d N (fun _ ↦ 1) (gridNode N (idx N)) -
      op_c (fun _ ↦ 1) (gridNode N (idx N)))| ≤ c_half / (N : ℝ) := by
    have hq1 : |(c + ε N) * (op_d N (fun _ ↦ 1) (gridNode N (idx N)) -
        op_c (fun _ ↦ 1) (gridNode N (idx N)))| ≤ Q_const / (N : ℝ) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (add_nonneg hc_nn hε_nn)]
      exact (mul_le_mul hεm.2 (hquad m hm100) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hlt : 2 * Q_const < (N : ℝ) * (c_lin * A_low) :=
      (div_lt_iff₀ (mul_pos hc_lin hA)).mp hN_gt
    exact hq1.trans (by
      rw [div_le_div_iff₀ (pow_pos hN_pos 2) hN_pos]; dsimp only [c_half]; nlinarith)
  have htri := abs_sub_abs_le_abs_sub (ε N * op_c (fun _ ↦ 1) (gridNode N (idx N)))
    (-((c + ε N) * (op_d N (fun _ ↦ 1) (gridNode N (idx N)) -
      op_c (fun _ ↦ 1) (gridNode N (idx N)))))
  simp only [sub_neg_eq_add, abs_neg, ← hid] at htri
  refine ⟨N, by omega, hN, ⟨m, rfl⟩, ?_⟩
  have hdiff : c_half / (N : ℝ) = (c_lin * A_low) / (N : ℝ) - c_half / (N : ℝ) := by
    dsimp only [c_half]; ring
  linarith [htri, hterm1, hterm2, hdiff]

/-- Coupled $C^\infty$ counterexample showing that the `1/(4N)` quadrature error at the delayed
third derivative `z̄_0(t_i) = G_3(1/4)` feeds a `1/(16N)` error into `Ψ_1(t_i)` at every grid node,
propagating $O(N^{-1})$ failure of $O(N^{-2})$ into `discPsi 1` as well as `discU, discY, discV,
discZ` at `k = 2`. -/
theorem prop4_coupled_counterexample :
    let prob : BVPProblem := ⟨fun _ x ↦ 1 + (1 / 4) * x 7, fun _ _ ↦ 1 / 4, 0, 0, 0, 0⟩
    let L : Fin 8 → ℝ := Function.update 0 7 (1 / 4)
    ContDiff ℝ ⊤ (Function.uncurry prob.f) ∧
      (∀ m, ContDiff ℝ ⊤ (prob.φ m)) ∧
      (∀ m, ∀ t ∈ Icc (0 : ℝ) 1, prob.φ m t ∈ Icc 0 1) ∧
      (∀ p ∈ prob.domainD 2, |prob.f p.1 p.2| ≤ 2) ∧
      (∀ i, 0 ≤ L i) ∧
      (∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
        (t, x₁) ∈ prob.domainD 2 → (t, x₂) ∈ prob.domainD 2 →
        |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|) ∧
      contractionConst L < 1 ∧
      (∀ m : ℕ, let N := 4 * m + 1; ∀ i ≤ N,
        |discPsi prob (canonicalPsiZero prob) N 1 (gridNode N i) -
            iterPsi prob (canonicalPsiZero prob) 1 (gridNode N i)| = 1 / (16 * (N : ℝ))) ∧
      (¬ ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ i ≤ N,
        |discPsi prob (canonicalPsiZero prob) N 1 (gridNode N i) -
            iterPsi prob (canonicalPsiZero prob) 1 (gridNode N i)| ≤ C / (N : ℝ) ^ 2) ∧
      (¬ ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ i ≤ N,
        |discU prob (canonicalPsiZero prob) N 2 (gridNode N i) -
            iterU prob (canonicalPsiZero prob) 2 (gridNode N i)| ≤ C / (N : ℝ) ^ 2) ∧
      (¬ ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ i ≤ N,
        |discY prob (canonicalPsiZero prob) N 2 (gridNode N i) -
            iterY prob (canonicalPsiZero prob) 2 (gridNode N i)| ≤ C / (N : ℝ) ^ 2) ∧
      (¬ ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ i ≤ N,
        |discV prob (canonicalPsiZero prob) N 2 (gridNode N i) -
            iterV prob (canonicalPsiZero prob) 2 (gridNode N i)| ≤ C / (N : ℝ) ^ 2) ∧
      (¬ ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ i ≤ N,
        |discZ prob (canonicalPsiZero prob) N 2 (gridNode N i) -
            iterZ prob (canonicalPsiZero prob) 2 (gridNode N i)| ≤ C / (N : ℝ) ^ 2) := by
  intro prob L
  have hproj7 : ContDiff ℝ ⊤ (fun p : ℝ × (Fin 8 → ℝ) ↦ p.2 7) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) 7).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin 8 → ℝ))).contDiff
  have hf_cd : ContDiff ℝ ⊤ (Function.uncurry prob.f) :=
    (contDiff_const (c := (1 : ℝ))).add ((contDiff_const (c := (1 / 4 : ℝ))).mul hproj7)
  have hpoly : prob.hermitePoly = fun _ ↦ 0 := hermitePoly_zero_of_zero_bc prob rfl rfl rfl rfl
  have hpoly_d1 : ∀ t, deriv prob.hermitePoly t = 0 := fun t ↦ by rw [hpoly]; simp
  have hpoly_d2 : ∀ t, iteratedDeriv 2 prob.hermitePoly t = 0 := fun t ↦ by rw [hpoly]; simp
  have hpoly_d3 : ∀ t, iteratedDeriv 3 prob.hermitePoly t = 0 := fun t ↦ by rw [hpoly]; simp
  have hnorm3 : prob.hermiteDerivNorm 3 = 0 :=
    hermiteDerivNorm_zero_of_zero_bc prob rfl rfl rfl rfl 3
  have hf_bd : ∀ p ∈ prob.domainD 2, |prob.f p.1 p.2| ≤ 2 := fun p hp ↦ by
    have h7 : |p.2 7| ≤ 1 := by
      simpa only [BVPProblem.stateBound_seven, hnorm3, zero_add,
        greenL1Bound_three, show (1 / 2 : ℝ) * 2 = 1 by norm_num] using hp.2 7
    change |1 + (1 / 4 : ℝ) * p.2 7| ≤ 2
    exact (abs_add_le _ _).trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith)
  have hL_nn : ∀ i, 0 ≤ L i := fun i ↦ by fin_cases i <;> simp [L]
  have hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD 2 → (t, x₂) ∈ prob.domainD 2 →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i| := fun t x₁ x₂ _ _ ↦ by
    have hsub : |prob.f t x₁ - prob.f t x₂| = L 7 * |x₁ 7 - x₂ 7| := by
      change |(1 + (1 / 4 : ℝ) * x₁ 7) - (1 + (1 / 4 : ℝ) * x₂ 7)| = _
      rw [show (1 + (1 / 4 : ℝ) * x₁ 7) - (1 + (1 / 4 : ℝ) * x₂ 7) =
        (1 / 4 : ℝ) * (x₁ 7 - x₂ 7) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; simp [L]
    rw [hsub]
    exact Finset.single_le_sum (f := fun i : Fin 8 ↦ L i * |x₁ i - x₂ i|)
      (fun i _ ↦ mul_nonneg (hL_nn i) (abs_nonneg _)) (Finset.mem_univ 7)
  have hq : contractionConst L < 1 := by
    rw [contractionConst_def]; simp [L, greenL1Bound_three]; norm_num
  have hpsi0 : canonicalPsiZero prob = fun _ ↦ 1 := by ext t; simp [canonicalPsiZero_apply, prob]
  have hop3_q : ODE.clampedBeamOp3 (fun _ ↦ 1) (1 / 4) = -(1 / 4) := by
    rw [ODE.clampedBeamOp3_const_one (⟨by norm_num, by norm_num⟩ : (1 / 4 : ℝ) ∈ Icc 0 1)]; norm_num
  have hpsi1_eq : iterPsi prob (canonicalPsiZero prob) 1 = fun _ ↦ 15 / 16 := by
    ext t; rw [iterPsi_succ_apply, prob.opA_apply]
    change 1 + (1 / 4 : ℝ) * (iteratedDeriv 3 prob.hermitePoly (prob.φ 3 t) +
      ODE.clampedBeamOp3 (iterPsi prob (canonicalPsiZero prob) 0) (prob.φ 3 t)) = _
    rw [iterPsi_zero, hpsi0, hpoly_d3, zero_add]; dsimp only [prob]; rw [hop3_q]; norm_num
  have hpsi2_eq : iterPsi prob (canonicalPsiZero prob) 2 = fun _ ↦ 241 / 256 := by
    ext t; rw [iterPsi_succ_apply, prob.opA_apply]
    change 1 + (1 / 4 : ℝ) * (iteratedDeriv 3 prob.hermitePoly (prob.φ 3 t) +
      ODE.clampedBeamOp3 (iterPsi prob (canonicalPsiZero prob) 1) (prob.φ 3 t)) = _
    rw [hpsi1_eq, hpoly_d3, zero_add]; dsimp only [prob]
    rw [show (fun _ : ℝ ↦ (15 / 16 : ℝ)) = fun _ ↦ (15 / 16 : ℝ) * (1 : ℝ) by ext; ring,
      ODE.clampedBeamOp3_smul, hop3_q]; norm_num
  have hdisc_op3_q : ∀ m : ℕ,
      discOp3 (4 * m + 1) (fun _ ↦ 1) (1 / 4) = -(1 / 4) + 1 / (4 * ((4 * m + 1 : ℕ) : ℝ)) :=
    fun m ↦ by
      have hsub := ODE.compositeTrapezoidal_clampedBeamGreen3Star_quarter_sub m
      rw [discOp3_apply, show (fun s ↦ ODE.clampedBeamGreen3Star (1 / 4) s * (1 : ℝ)) =
        ODE.clampedBeamGreen3Star (1 / 4) by ext; ring]; linarith
  have hdisc1_eq : ∀ m : ℕ, let N := 4 * m + 1
      discPsi prob (canonicalPsiZero prob) N 1 = fun _ ↦ 15 / 16 + 1 / (16 * (N : ℝ)) := fun m ↦ by
    ext t; rw [discPsi_succ_apply, prob.discOpA_apply]
    change 1 + (1 / 4 : ℝ) * (iteratedDeriv 3 prob.hermitePoly (prob.φ 3 t) +
      discOp3 (4 * m + 1) (discPsi prob (canonicalPsiZero prob) (4 * m + 1) 0) (prob.φ 3 t)) = _
    rw [discPsi_zero, hpsi0, hpoly_d3, zero_add]; dsimp only [prob]; rw [hdisc_op3_q m]; ring
  have hdisc2_eq : ∀ m : ℕ, let N := 4 * m + 1
      discPsi prob (canonicalPsiZero prob) N 2 =
        fun _ ↦ 241 / 256 + (7 / (128 * (N : ℝ)) + 1 / (256 * (N : ℝ) ^ 2)) := fun m ↦ by
    ext t; rw [discPsi_succ_apply, prob.discOpA_apply]
    change 1 + (1 / 4 : ℝ) * (iteratedDeriv 3 prob.hermitePoly (prob.φ 3 t) +
      discOp3 (4 * m + 1) (discPsi prob (canonicalPsiZero prob) (4 * m + 1) 1) (prob.φ 3 t)) = _
    rw [hdisc1_eq m, hpoly_d3, zero_add]; dsimp only [prob]
    rw [show (fun _ : ℝ ↦ (15 / 16 : ℝ) + 1 / (16 * ((4 * m + 1 : ℕ) : ℝ))) =
        fun _ ↦ ((15 / 16 : ℝ) + 1 / (16 * ((4 * m + 1 : ℕ) : ℝ))) * (1 : ℝ) by ext; ring,
      discOp3_smul, hdisc_op3_q m]; ring
  have hexact1 : ∀ m : ℕ, let N := 4 * m + 1; ∀ i ≤ N,
      |discPsi prob (canonicalPsiZero prob) N 1 (gridNode N i) -
          iterPsi prob (canonicalPsiZero prob) 1 (gridNode N i)| = 1 / (16 * (N : ℝ)) := by
    intro m N i _; rw [hdisc1_eq m, hpsi1_eq]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    rw [show (15 / 16 + 1 / (16 * (N : ℝ))) - 15 / 16 = 1 / (16 * (N : ℝ)) by ring,
      abs_of_pos (by positivity)]
  have hfail1 : ¬ ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ i ≤ N,
      |discPsi prob (canonicalPsiZero prob) N 1 (gridNode N i) -
          iterPsi prob (canonicalPsiZero prob) 1 (gridNode N i)| ≤ C / (N : ℝ) ^ 2 := by
    rintro ⟨C, hC⟩
    refine not_inv_sq_bound_of_inv_linear (by norm_num : (0 : ℝ) < 1 / 16) (fun m ↦
      ⟨4 * m + 1, by omega, Nat.succ_pos _, by
        rw [hexact1 m 0 (Nat.zero_le _)]
        linarith [show (1 / 16 : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
          1 / (16 * ((4 * m + 1 : ℕ) : ℝ)) by ring]⟩)
      ⟨C, fun N hN ↦ hC N hN 0 (Nat.zero_le N)⟩
  let ε : ℕ → ℝ := fun N ↦ 7 / (128 * (N : ℝ)) + 1 / (256 * (N : ℝ) ^ 2)
  have hc_lo : (0 : ℝ) ≤ 241 / 256 := by norm_num
  have hε : ∀ m : ℕ, let N := 4 * m + 1; (7 / 128 : ℝ) / (N : ℝ) ≤ ε N ∧ 241 / 256 + ε N ≤ 1 :=
    fun m ↦ by
      dsimp only [ε]
      have hN1 : (1 : ℝ) ≤ ((4 * m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
      have h1 : 7 / (128 * ((4 * m + 1 : ℕ) : ℝ)) ≤ 7 / 128 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
      have h2 : 1 / (256 * ((4 * m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 256 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith)
      refine ⟨by linarith [show (0 : ℝ) ≤ 1 / (256 * ((4 * m + 1 : ℕ) : ℝ) ^ 2) by positivity,
        show (7 / 128 : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
          7 / (128 * ((4 * m + 1 : ℕ) : ℝ)) by ring], by linarith⟩
  have hm0 : ∀ s ∈ Icc (0 : ℝ) 1, |(1 : ℝ)| ≤ 1 := fun _ _ ↦ by norm_num
  have hm1 : ∀ s ∈ Icc (0 : ℝ) 1, |derivWithin (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1) s| ≤ 0 :=
    fun _ _ ↦ by rw [show (fun _ : ℝ ↦ (1 : ℝ)) = Function.const ℝ 1 from rfl,
      derivWithin_const]; norm_num
  have hm2 : ∀ s ∈ Icc (0 : ℝ) 1,
      |iteratedDerivWithin 2 (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1) s| ≤ 0 := fun s hs ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      contDiff_const.contDiffAt hs, iteratedDeriv_const]; norm_num
  refine ⟨hf_cd, fun _ ↦ contDiff_const, fun _ _ _ ↦ ⟨by norm_num, by norm_num⟩,
    hf_bd, hL_nn, hf_lip, hq, hexact1, hfail1, ?_, ?_, ?_, ?_⟩
  · refine fun ⟨C, hC⟩ ↦ coupled_op012_fail_aux discOp0 ODE.clampedBeamOp0 discOp0_smul
      (fun a ψ x ↦ ODE.clampedBeamOp0_smul a ψ x) (Q_const := 1) (fun N ↦ 2 * ((N - 1) / 4))
      hc_lo (by norm_num : (0 : ℝ) < 7 / 128) (by norm_num : (0 : ℝ) < 1 / 600)
      (fun N _ ↦ by omega) hε ?_ ?_ ⟨C, fun m i hi ↦ ?_⟩
    · intro m hm100 N
      have hN : 0 < N := Nat.succ_pos _; have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      rw [show 2 * ((N - 1) / 4) = 2 * m by dsimp only [N]; omega]
      have hx_lo : (2 / 5 : ℝ) ≤ gridNode N (2 * m) := by
        rw [gridNode_eq_div, le_div_iff₀ hN_pos]; dsimp only [N]; push_cast
        linarith [show (100 : ℝ) ≤ m from by exact_mod_cast hm100]
      have hx_hi : gridNode N (2 * m) ≤ 1 / 2 := by
        rw [gridNode_eq_div, div_le_iff₀ hN_pos]; dsimp only [N]; push_cast; linarith
      rw [ODE.clampedBeamOp0_const_one (gridNode_mem_Icc hN (by omega))]
      nlinarith [mul_le_mul (sq_le_sq' (by linarith) hx_lo)
        (sq_le_sq' (by linarith) (by linarith : 1 / 2 ≤ 1 - gridNode N (2 * m)))
        (by positivity) (by positivity)]
    · intro m _ N
      have hN : 0 < N := Nat.succ_pos _
      rw [abs_sub_comm, discOp0_apply]
      have hq0 := ODE.abs_clampedBeamOp0_sub_compositeTrapezoidal_le_of_bounds
        contDiffOn_const hN (gridNode_mem_Icc hN (by omega) :
          gridNode N (2 * ((N - 1) / 4)) ∈ Icc 0 1) hm0 hm1 hm2
      rw [show ((145 / 432 : ℝ) * 1 + 3 / 32 * 0 + 1 / 192 * 0) / (12 * (N : ℝ) ^ 2) =
        (145 / 5184) / (N : ℝ) ^ 2 by ring] at hq0
      simpa only [mul_one] using
        hq0.trans (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
    · have := hC (4 * m + 1) (Nat.succ_pos _) i hi
      rw [discU_apply, iterU_apply, hpoly, hdisc2_eq m, hpsi2_eq] at this
      simpa only [zero_add, ε] using this
  · refine fun ⟨C, hC⟩ ↦ coupled_op012_fail_aux discOp1 ODE.clampedBeamOp1 discOp1_smul
      (fun a ψ x ↦ ODE.clampedBeamOp1_smul a ψ x) (Q_const := 1) (fun N ↦ (N - 1) / 4)
      hc_lo (by norm_num : (0 : ℝ) < 7 / 128) (by norm_num : (0 : ℝ) < 1 / 160)
      (fun N _ ↦ by omega) hε ?_ ?_ ⟨C, fun m i hi ↦ ?_⟩
    · intro m hm100 N
      have hN : 0 < N := Nat.succ_pos _; have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      rw [show (N - 1) / 4 = m by dsimp only [N]; omega]
      have hx_lo : (1 / 5 : ℝ) ≤ gridNode N m := by
        rw [gridNode_eq_div, le_div_iff₀ hN_pos]; dsimp only [N]; push_cast
        linarith [show (100 : ℝ) ≤ m from by exact_mod_cast hm100]
      have hx_hi : gridNode N m ≤ 1 / 4 := by
        rw [gridNode_eq_div, div_le_iff₀ hN_pos]; dsimp only [N]; push_cast; linarith
      rw [ODE.clampedBeamOp1_const_one (gridNode_mem_Icc hN (by omega))]
      have hprod : (1 / 5 : ℝ) * (3 / 4) * (1 / 2) ≤
          gridNode N m * (1 - gridNode N m) * (1 - 2 * gridNode N m) :=
        mul_le_mul (mul_le_mul hx_lo (by linarith : 3 / 4 ≤ 1 - gridNode N m)
          (by norm_num) (by linarith)) (by linarith : 1 / 2 ≤ 1 - 2 * gridNode N m)
          (by norm_num) (mul_nonneg (by linarith) (by linarith))
      linarith
    · intro m _ N
      have hN : 0 < N := Nat.succ_pos _
      rw [abs_sub_comm, discOp1_apply]
      have hq1 := ODE.abs_clampedBeamOp1_sub_compositeTrapezoidal_le_of_bounds
        contDiffOn_const hN (gridNode_mem_Icc hN (by omega) :
          gridNode N ((N - 1) / 4) ∈ Icc 0 1) hm0 hm1 hm2
      rw [show ((3 / 2 : ℝ) * 1 + 5 / 12 * 0 + 1 / 24 * 0) / (12 * (N : ℝ) ^ 2) =
        (1 / 8) / (N : ℝ) ^ 2 by ring] at hq1
      simpa only [mul_one] using
        hq1.trans (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
    · have := hC (4 * m + 1) (Nat.succ_pos _) i hi
      rw [discY_apply, iterY_apply, hpoly_d1, hdisc2_eq m, hpsi2_eq] at this
      simpa only [zero_add, ε] using this
  · refine fun ⟨C, hC⟩ ↦ coupled_op012_fail_aux discOp2 ODE.clampedBeamOp2 discOp2_smul
      (fun a ψ x ↦ ODE.clampedBeamOp2_smul a ψ x) (Q_const := 1) (fun _ ↦ 0)
      hc_lo (by norm_num : (0 : ℝ) < 7 / 128) (by norm_num : (0 : ℝ) < 1 / 12)
      (fun N _ ↦ Nat.zero_le N) hε
      (fun _ _ ↦ by
        dsimp only
        rw [gridNode_zero, ODE.clampedBeamOp2_const_one (left_mem_Icc.mpr zero_le_one)]; norm_num)
      (fun m _ ↦ by
        dsimp only; let N := 4 * m + 1
        rw [gridNode_zero, abs_sub_comm, discOp2_apply]
        have hq2 := ODE.abs_clampedBeamOp2_sub_compositeTrapezoidal_le_of_bounds (N := N)
          contDiffOn_const (Nat.succ_pos _) (left_mem_Icc.mpr zero_le_one) hm0 hm1 hm2
        rw [show (10 * (1 : ℝ) + 26 / 9 * 0 + 4 / 27 * 0) / (12 * (N : ℝ) ^ 2) =
          (5 / 6) / (N : ℝ) ^ 2 by ring] at hq2
        simpa only [mul_one] using
          hq2.trans (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)))
      ⟨C, fun m i hi ↦ by
        have := hC (4 * m + 1) (Nat.succ_pos _) i hi
        rw [discV_apply, iterV_apply, hpoly_d2, hdisc2_eq m, hpsi2_eq] at this
        simpa only [zero_add, ε] using this⟩
  · rintro ⟨C, hC⟩
    refine not_inv_sq_bound_of_inv_linear_on (S := fun N ↦ ∃ m, N = 4 * m + 1)
      (f := fun N ↦ |discOp3 N (fun _ ↦ 241 / 256 + ε N) (gridNode N 0) -
        ODE.clampedBeamOp3 (fun _ ↦ 241 / 256) (gridNode N 0)|)
      (by norm_num : (0 : ℝ) < 1 / 16) (fun m ↦ ?_) ⟨C, fun N _ ⟨m, hm_eq⟩ ↦ ?_⟩
    · let N := 4 * m + 1; have hN : 0 < N := Nat.succ_pos _
      have hop3_0 : ODE.clampedBeamOp3 (fun _ ↦ 1) 0 = -(1 / 2) := by
        rw [ODE.clampedBeamOp3_const_one (left_mem_Icc.mpr zero_le_one)]; norm_num
      have hdisc3_0 : discOp3 N (fun _ ↦ 1) 0 = -(1 / 2) + 1 / (4 * (N : ℝ)) := by
        have hsub := ODE.compositeTrapezoidal_clampedBeamGreen3Star_zero_sub hN
        rw [discOp3_apply, show (fun s ↦ ODE.clampedBeamGreen3Star 0 s * (1 : ℝ)) =
          ODE.clampedBeamGreen3Star 0 by ext; ring]; linarith
      have hdiff : discOp3 N (fun _ ↦ 241 / 256 + ε N) (gridNode N 0) -
          ODE.clampedBeamOp3 (fun _ ↦ 241 / 256) (gridNode N 0) =
          (241 / 256 : ℝ) / (4 * (N : ℝ)) - ε N / 2 + ε N / (4 * (N : ℝ)) := by
        rw [gridNode_zero,
          show (fun _ : ℝ ↦ 241 / 256 + ε N) = fun _ ↦ (241 / 256 + ε N) * (1 : ℝ) by ext; ring,
          show (fun _ : ℝ ↦ (241 / 256 : ℝ)) = fun _ ↦ (241 / 256 : ℝ) * (1 : ℝ) by ext; ring,
          discOp3_smul, ODE.clampedBeamOp3_smul, hop3_0, hdisc3_0]; ring
      have h1 : 1 / (256 * (N : ℝ) ^ 2) ≤ 1 / (256 * (N : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by nlinarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN])
      have h3 : (1 / 16 : ℝ) / (N : ℝ) ≤ (241 / 256 : ℝ) / (4 * (N : ℝ)) -
          (7 / (128 * (N : ℝ)) + 1 / (256 * (N : ℝ))) / 2 := by
        rw [show (1 / 16 : ℝ) / (N : ℝ) = 64 / (1024 * (N : ℝ)) by ring,
          show (241 / 256 : ℝ) / (4 * (N : ℝ)) -
            (7 / (128 * (N : ℝ)) + 1 / (256 * (N : ℝ))) / 2 = 211 / (1024 * (N : ℝ)) by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      have hlow : (1 / 16 : ℝ) / (N : ℝ) ≤
          (241 / 256 : ℝ) / (4 * (N : ℝ)) - ε N / 2 + ε N / (4 * (N : ℝ)) := by
        have h2 : (0 : ℝ) ≤ ε N / (4 * (N : ℝ)) := by dsimp only [ε]; positivity
        dsimp only [ε] at *; linarith [h1, h2, h3]
      refine ⟨N, by omega, hN, ⟨m, rfl⟩, ?_⟩
      rw [hdiff, abs_of_nonneg (le_trans (by positivity) hlow)]; exact hlow
    · subst hm_eq
      have := hC (4 * m + 1) (Nat.succ_pos _) 0 (Nat.zero_le _)
      rw [discZ_apply, iterZ_apply, hpoly_d3, hdisc2_eq m, hpsi2_eq] at this
      simpa only [zero_add, ε] using this

private lemma hasDerivAt_max_zero_pow (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (max 0 x) ^ n) ((n : ℝ) * (max 0 t) ^ (n - 1)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp only [max_eq_left ht.le, zero_pow (Nat.sub_ne_zero_iff_lt.mpr hn), mul_zero]
    exact (hasDerivAt_const t 0).congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds ht)
      fun x hx ↦ by simp only [max_eq_left hx.le]; exact zero_pow (by omega))
  · simp only [max_self, zero_pow (Nat.sub_ne_zero_iff_lt.mpr hn), mul_zero]
    have hL : HasDerivWithinAt (fun x : ℝ ↦ (max 0 x) ^ n) 0 (Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) 0).hasDerivWithinAt.congr_of_mem
        (fun x hx ↦ by simp only [max_eq_left hx]; exact zero_pow (by omega)) (mem_Iic.mpr le_rfl)
    have hR : HasDerivWithinAt (fun x : ℝ ↦ (max 0 x) ^ n) 0 (Ici 0) 0 :=
      ((hasDerivAt_pow n (0 : ℝ)).congr_deriv (by
        simp [zero_pow (Nat.sub_ne_zero_iff_lt.mpr hn)])).hasDerivWithinAt.congr_of_mem
        (fun x hx ↦ by simp only [max_eq_right hx]) (mem_Ici.mpr le_rfl)
    exact ((Iic_union_Ici (a := (0 : ℝ))) ▸ hL.union hR).hasDerivAt Filter.univ_mem
  · simp only [max_eq_right ht.le]
    exact (hasDerivAt_pow n t).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds ht)
      fun x hx ↦ by simp only [max_eq_right hx.le])

private lemma contDiff_two_max_zero_cube : ContDiff ℝ 2 (fun t : ℝ ↦ (max 0 t) ^ 3) := by
  have hcd1 : ContDiff ℝ 1 (fun t : ℝ ↦ (max 0 t) ^ 2) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_max_zero_pow 2 le_rfl t).differentiableAt, ?_⟩
    rw [show deriv (fun x : ℝ ↦ (max 0 x) ^ 2) = fun t ↦ 2 * max 0 t from funext fun t ↦ by
      simpa using (hasDerivAt_max_zero_pow 2 le_rfl t).deriv]; fun_prop
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from by norm_cast, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_max_zero_pow 3 (by omega) t).differentiableAt,
    fun htop ↦ by simp at htop, ?_⟩
  rw [show deriv (fun x : ℝ ↦ (max 0 x) ^ 3) = fun t ↦ 3 * (max 0 t) ^ 2 from funext fun t ↦ by
    simpa using (hasDerivAt_max_zero_pow 3 (by omega) t).deriv]
  exact (contDiff_const (c := (3 : ℝ))).mul (by simpa using hcd1)

/-- Boundary-margin counterexample showing why strict `|f| ≤ M_b < M` is needed for discrete ball
invariance (`discState` staying in `domainD M`): even when `f ∈ C^2`, `f = 1` on `domainD 1`,
and `L = 0`, at `N = 3` the composite trapezoidal rule overshoots `stateBound 1 3 = 1 / (72 √3)`
(`discYbar = 7 / 864 > 1 / (72 √3)`), leaving `domainD 1` and producing `Ψ₁(0) = 2 > 1`. -/
theorem prop4_boundary_margin_counterexample :
    let f : ℝ → (Fin 8 → ℝ) → ℝ :=
      fun _ x ↦ 1 + 48 ^ 3 * (max 0 (15552 * (x 3) ^ 2 - 1)) ^ 3
    let prob : BVPProblem := ⟨f, fun _ _ ↦ 1 / 4, 0, 0, 0, 0⟩
    ContDiff ℝ 2 (Function.uncurry prob.f) ∧
      (∀ m, ContDiff ℝ ⊤ (prob.φ m)) ∧
      (∀ m, ∀ t ∈ Icc (0 : ℝ) 1, prob.φ m t ∈ Icc 0 1) ∧
      (∀ p ∈ prob.domainD 1, prob.f p.1 p.2 = 1 ∧ |prob.f p.1 p.2| ≤ 1) ∧
      (∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
        (t, x₁) ∈ prob.domainD 1 → (t, x₂) ∈ prob.domainD 1 →
        |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, (0 : Fin 8 → ℝ) i * |x₁ i - x₂ i|) ∧
      contractionConst 0 < 1 ∧
      (gridNode 3 0, prob.discState 3 (canonicalPsiZero prob) (gridNode 3 0)) ∉ prob.domainD 1 ∧
      discPsi prob (canonicalPsiZero prob) 3 1 (gridNode 3 0) = 2 ∧
      1 < |discPsi prob (canonicalPsiZero prob) 3 1 (gridNode 3 0)| := by
  intro f prob
  have hproj3 : ContDiff ℝ 2 (fun p : ℝ × (Fin 8 → ℝ) ↦ p.2 3) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) 3).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin 8 → ℝ))).contDiff
  have hf_cd : ContDiff ℝ 2 (Function.uncurry prob.f) :=
    (contDiff_const (c := (1 : ℝ))).add ((contDiff_const (c := (48 : ℝ) ^ 3)).mul
      (contDiff_two_max_zero_cube.comp
        (((contDiff_const (c := (15552 : ℝ))).mul (hproj3.pow 2)).sub
          (contDiff_const (c := (1 : ℝ))))))
  have hnorm1 : prob.hermiteDerivNorm 1 = 0 :=
    hermiteDerivNorm_zero_of_zero_bc prob rfl rfl rfl rfl 1
  have hsq_eq : (1 / (72 * Real.sqrt 3)) ^ 2 = 1 / 15552 := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hf_on : ∀ p ∈ prob.domainD 1, prob.f p.1 p.2 = 1 := fun p hp ↦ by
    have h3 : |p.2 3| ≤ 1 / (72 * Real.sqrt 3) := by
      simpa only [BVPProblem.stateBound_three, hnorm1, zero_add,
        greenL1Bound_one, mul_one] using hp.2 3
    have hs : (p.2 3) ^ 2 ≤ (1 / (72 * Real.sqrt 3)) ^ 2 := by
      simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (p.2 3)]) h3
    change 1 + 48 ^ 3 * (max 0 (15552 * (p.2 3) ^ 2 - 1)) ^ 3 = 1
    rw [max_eq_left (by linarith)]; norm_num
  have hpsi0 : canonicalPsiZero prob = fun _ ↦ 1 := by
    ext t; rw [canonicalPsiZero_apply]; simp [prob, f]
  have hpoly : prob.hermitePoly = fun _ ↦ 0 := hermitePoly_zero_of_zero_bc prob rfl rfl rfl rfl
  have hop1_3 : discOp1 3 (fun _ ↦ 1) (1 / 4) = 7 / 864 := by
    rw [discOp1_eq_step_mul_sum_Ico (by norm_num) (fun _ ↦ 1) (1 / 4),
      intervalIntegral.trapezoidalStep_def, ODE.clampedBeamGreen1_zero_right (by norm_num),
      ODE.clampedBeamGreen1_one_right (by norm_num),
      show ∑ j ∈ Finset.Ico 1 3, ODE.clampedBeamGreen1 (1 / 4) (gridNode 3 j) * (1 : ℝ) =
        ODE.clampedBeamGreen1 (1 / 4) (1 / 3) + ODE.clampedBeamGreen1 (1 / 4) (2 / 3) by
        rw [show Finset.Ico 1 3 = ({1, 2} : Finset ℕ) from by decide,
          Finset.sum_pair (by norm_num),
          show gridNode 3 1 = 1 / 3 by rw [gridNode_eq_div]; norm_num,
          show gridNode 3 2 = 2 / 3 by rw [gridNode_eq_div]; norm_num, mul_one, mul_one],
      show ODE.clampedBeamGreen1 (1 / 4) (1 / 3) = 1 / 72 by
        rw [ODE.clampedBeamGreen1_of_ge (by norm_num)]; norm_num,
      show ODE.clampedBeamGreen1 (1 / 4) (2 / 3) = 1 / 96 by
        rw [ODE.clampedBeamGreen1_of_ge (by norm_num)]; norm_num]; norm_num
  have hstate3 : prob.discState 3 (canonicalPsiZero prob) (gridNode 3 0) 3 = 7 / 864 := by
    rw [prob.discState_three, hpoly, gridNode_zero, hpsi0]
    change deriv (fun _ : ℝ ↦ (0 : ℝ)) (1 / 4) + discOp1 3 (fun _ ↦ 1) (1 / 4) = 7 / 864
    rw [deriv_const, zero_add, hop1_3]
  have hnot_mem : (gridNode 3 0, prob.discState 3 (canonicalPsiZero prob) (gridNode 3 0)) ∉
      prob.domainD 1 := fun hmem ↦ by
    have h3 :
        |prob.discState 3 (canonicalPsiZero prob) (gridNode 3 0) 3| ≤ 1 / (72 * Real.sqrt 3) := by
      simpa only [BVPProblem.stateBound_three, hnorm1, zero_add,
        greenL1Bound_one, mul_one] using hmem.2 3
    rw [hstate3, abs_of_pos (by norm_num)] at h3
    have hsq := sq_le_sq' (by linarith [show (0 : ℝ) ≤ 1 / (72 * Real.sqrt 3) by positivity]) h3
    rw [hsq_eq] at hsq; norm_num at hsq
  have hpsi1_val : discPsi prob (canonicalPsiZero prob) 3 1 (gridNode 3 0) = 2 := by
    rw [discPsi_succ_apply, prob.discOpA_apply]
    change 1 + 48 ^ 3 * (max 0 (15552 * (prob.discState 3
      (discPsi prob (canonicalPsiZero prob) 3 0) (gridNode 3 0) 3) ^ 2 - 1)) ^ 3 = 2
    rw [discPsi_zero, hstate3]; norm_num
  refine ⟨hf_cd, fun _ ↦ contDiff_const, fun _ _ _ ↦ ⟨by norm_num, by norm_num⟩,
    fun p hp ↦ ⟨hf_on p hp, by rw [hf_on p hp, abs_one]⟩, fun t x₁ x₂ h1 h2 ↦ by
      rw [hf_on (t, x₁) h1, hf_on (t, x₂) h2, sub_self, abs_zero]; simp,
    by rw [contractionConst_def]; simp, hnot_mem, hpsi1_val, by rw [hpsi1_val]; norm_num⟩

end Counterexamples

end Papers.arxiv_2208_05685

end
