module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Ngondiep, "Unconditional Stability Of
   A Two-Step Fourth-Order Modified Explicit Euler/Crank-Nicolson Approach For Solving
   Time-Variable Fractional Mobile-Immobile Advection-Dispersion Equation", arXiv:2205.05077v1,
   https://arxiv.org/abs/2205.05077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05077.EnergyStability

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Numerical Examples, Joint Non-Vacuity, and Source Discrepancies

Formalizes Section 4 (`\label{sec4}`) of Eric Ngondiep (`arXiv:2205.05077v1`) under standard
Lean axioms:

1. **Example 1** (`u₁(x, t) = 10 (1 + t) x^2 (1 - x)^2`, `β₁(x, t) = 1 - (1/2) e^{-xt}`):
   exact classical PDE satisfaction (`IsMobileImmobilePdeSolOn`) for both the variable-order
   `β₁` (which attains `β₁(1, 1) > 2 / 3`, proved in `example1Beta_one_one_gt_two_thirds`) and
   the non-constant time-variable order `example1TimeBeta t = 1 / 2 - (1 / 4) e^{-t} ∈ (0, 1/2]`,
   `IsBoundedContDiff63On 0 1 2 example1U 1080`, unique discrete solvability
   (`existsUnique_isTwoStepEulerCNSol`), and **joint intended-domain non-vacuity** of both
   constant-order (`theorem31_example1_nonvacuity`, `theorem31_example1_concrete_witness`) and
   non-constant time-variable (`theorem31_timeVar_example1_nonvacuity`,
   `theorem31_timeVar_example1_concrete_witness`) Theorem 3.1 bounds (including at the paper's
   parameter choices `α = 1/4` and `α = 49/100`).
2. **Example 2 & Table 2 discrepancies**:
   - `example2Beta x t = 4/3 - 5e-3 cos(xt) sin(xt) > 1` everywhere, violating `β(x, t) ∈ (0, 1)`;
   - printed `example2UPaper (x, t) = 5 (1 + t) x^2 sin(π x)` violates `u(x, 0) = 5 sin(π x)` at
     `x = 1/2`;
   - even for the IC-consistent `example2URepaired (x, t) = 5 (1 + t) sin(π x)` and any
     `β(x, t) ∈ (0, 1)`, the printed forcing `example2FPaper` has the wrong sign on the advection
     term `-5 π (1 + t) cos(π x)`, whereas `example2FRepaired` with `+5 π (1 + t) cos(π x)` makes
     `example2URepaired` an exact classical solution;
   - Table 2 row 4 (`L1398`) printed norms violate the reverse triangle inequality.

## Main declarations

- **Example 1**: `example1Beta`, `example1Beta_one_one_gt_two_thirds`, `example1TimeBeta`,
  `example1TimeBeta_mem_Ioc`, `example1TimeBeta_nonconst`, `example1U`, `example1U0`, `example1F`,
  `example1Beta_mem_Ico`, `example1Beta_mem_Ioo`, `example1_isMobileImmobilePdeSolOn`,
  `example1_variableOrder_pdeSol`, `example1_isBoundedContDiff63On`,
  `example1_variableOrder_existsUnique_sol`, `exists_gridStepT_le_stabilityK0`,
  `theorem31_example1_nonvacuity`, `theorem31_example1_concrete_witness`,
  `theorem31_timeVar_example1_nonvacuity`, `theorem31_timeVar_example1_concrete_witness`.
- **Example 2 & Table 2**: `example2Beta`, `example2Beta_gt_one`, `example2UPaper`, `example2U0`,
  `not_example2UPaper_ic`, `example2URepaired`, `example2FPaper`, `example2FRepaired`,
  `not_example2URepaired_pdeSol_paperForcing`, `example2URepaired_pdeSol_repairedForcing`,
  `table2_row4_triangle_inconsistent`.

## Source correspondence

- `A_two_step_explicit_Euler_Crank_Nicolson_mobile_immobile_model.tex`:
  - Section 4 (`\label{sec4}`, lines 1346–1460): Example 1, Table 2 row 4, and Example 2.
-/

public section

namespace Papers.arxiv_2205_05077

noncomputable section

open MeasureTheory NumericalAnalysis
open scoped ContDiff Topology

/-! ### 1. Shared Caputo Evaluation Helper for Linear-in-Time Separable Functions -/

section CaputoHelpers

private lemma hasDerivAt_linear_time (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 + s) * c) c t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
    simpa using (hasDerivAt_id t).const_add (1 : ℝ)
  simpa using h1.mul_const c

private lemma caputoDeriv_one_add_mul {β t : ℝ} (hβ1 : β < 1) (ht : 0 ≤ t) (c : ℝ) :
    caputoDeriv β 0 (fun s : ℝ ↦ (1 + s) * c) t =
      c * t ^ (1 - β) / Real.Gamma (2 - β) := by
  rw [caputoDeriv_def]
  have hderiv : deriv (fun s : ℝ ↦ (1 + s) * c) = fun _ ↦ c :=
    funext fun s ↦ (hasDerivAt_linear_time c s).deriv
  rw [hderiv, riemannLiouvilleIntegral_const (sub_pos.mpr hβ1) ht c, sub_zero, smul_eq_mul,
    show (1 - β) + 1 = 2 - β by ring]
  ring

end CaputoHelpers

/-! ### 2. Section 4, Example 1 and Joint Theorem 3.1 Non-Vacuity -/

section Example1

/-- Variable fractional order `β₁(x, t) = 1 - (1 / 2) exp(-x t)` from Section 4, Example 1. -/
def example1Beta (x t : ℝ) : ℝ := 1 - (1 / 2 : ℝ) * Real.exp (-x * t)

lemma example1Beta_def (x t : ℝ) :
    example1Beta x t = 1 - (1 / 2 : ℝ) * Real.exp (-x * t) := by rfl

/-- Example 1's variable order `β₁(x, t) = 1 - (1 / 2) e^{-x t}` exceeds `2 / 3` at `(1, 1)`
(outside the `β̄ < 2 / 3` hypothesis of Lemma 3.2 and Theorem 3.1). -/
theorem example1Beta_one_one_gt_two_thirds : (2 / 3 : ℝ) < example1Beta 1 1 := by
  rw [example1Beta_def]
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hinv : Real.exp (-1 * 1) < 1 / 2 := by
    rw [show (-1 : ℝ) * 1 = -1 by ring, Real.exp_neg]
    exact (inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)
  linarith

/-- Non-constant purely time-varying fractional order `β(t) = 1 / 2 - (1 / 4) e^{-t} ∈ (0, 1/2]`
used to instantiate `theorem31_error_estimate_timeVar` and
`theorem31_unconditional_stability_timeVar` on Example 1. -/
def example1TimeBeta (t : ℝ) : ℝ := 1 / 2 - (1 / 4 : ℝ) * Real.exp (-t)

lemma example1TimeBeta_def (t : ℝ) :
    example1TimeBeta t = 1 / 2 - (1 / 4 : ℝ) * Real.exp (-t) := by rfl

lemma example1TimeBeta_mem_Ioc {t : ℝ} (ht : 0 ≤ t) :
    0 < example1TimeBeta t ∧ example1TimeBeta t ≤ 1 / 2 := by
  rw [example1TimeBeta_def]
  have hpos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

theorem example1TimeBeta_nonconst : example1TimeBeta 0 ≠ example1TimeBeta 1 := by
  rw [example1TimeBeta_def, example1TimeBeta_def, neg_zero, Real.exp_zero]
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Exact analytical solution `u₁(x, t) = 10 (1 + t) x^2 (1 - x)^2` from Section 4, Example 1. -/
def example1U (x t : ℝ) : ℝ := 10 * (1 + t) * x ^ 2 * (1 - x) ^ 2

lemma example1U_def (x t : ℝ) :
    example1U x t = 10 * (1 + t) * x ^ 2 * (1 - x) ^ 2 := by rfl

/-- Initial datum `u₀₁(x) = 10 x^2 (1 - x)^2` from Section 4, Example 1. -/
def example1U0 (x : ℝ) : ℝ := 10 * x ^ 2 * (1 - x) ^ 2

lemma example1U0_def (x : ℝ) : example1U0 x = 10 * x ^ 2 * (1 - x) ^ 2 := by rfl

/-- Exact forcing function `f₁` for Example 1 parameterized by the fractional order `β`. -/
def example1F (β : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  10 * x ^ 2 * (1 - x) ^ 2 +
    10 * x ^ 2 * (1 - x) ^ 2 * t ^ (1 - β x t) / Real.Gamma (2 - β x t) +
    10 * (1 + t) * (2 * x - 6 * x ^ 2 + 4 * x ^ 3) -
    10 * (1 + t) * (2 - 12 * x + 12 * x ^ 2)

lemma example1F_def (β : ℝ → ℝ → ℝ) (x t : ℝ) :
    example1F β x t =
      10 * x ^ 2 * (1 - x) ^ 2 +
        10 * x ^ 2 * (1 - x) ^ 2 * t ^ (1 - β x t) / Real.Gamma (2 - β x t) +
        10 * (1 + t) * (2 * x - 6 * x ^ 2 + 4 * x ^ 3) -
        10 * (1 + t) * (2 - 12 * x + 12 * x ^ 2) := by rfl

/-- On `0 ≤ x * t`, the Example 1 order satisfies `1 / 2 ≤ β₁(x, t) < 1`. -/
lemma example1Beta_mem_Ico {x t : ℝ} (hxt : 0 ≤ x * t) :
    1 / 2 ≤ example1Beta x t ∧ example1Beta x t < 1 := by
  rw [example1Beta_def]
  have hexp_pos : 0 < Real.exp (-x * t) := Real.exp_pos _
  have hexp_le : Real.exp (-x * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  constructor <;> linarith

lemma example1Beta_mem_Ioo {x t : ℝ} (hxt : 0 ≤ x * t) :
    0 < example1Beta x t ∧ example1Beta x t < 1 :=
  ⟨by linarith [(example1Beta_mem_Ico hxt).1], (example1Beta_mem_Ico hxt).2⟩

private def ex1Poly (x : ℝ) : ℝ := x ^ 2 - 2 * x ^ 3 + x ^ 4

private lemma example1U_eq_poly (x t : ℝ) :
    example1U x t = (1 + t) * (10 * ex1Poly x) := by
  rw [example1U_def, ex1Poly]; ring

private lemma hasDerivAt_ex1Poly (x : ℝ) :
    HasDerivAt ex1Poly (2 * x - 6 * x ^ 2 + 4 * x ^ 3) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y ^ 3) (6 * x ^ 2) x := by
    convert (hasDerivAt_pow 3 x).const_mul (2 : ℝ) using 1; ring
  have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 4) (4 * x ^ 3) x := by
    simpa using hasDerivAt_pow 4 x
  exact (h1.sub h2).add h3

private lemma hasDerivAt_ex1Poly_d1 (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 2 * y - 6 * y ^ 2 + 4 * y ^ 3) (2 - 12 * x + 12 * x ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun y : ℝ ↦ 6 * y ^ 2) (12 * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul (6 : ℝ) using 1; ring
  have h3 : HasDerivAt (fun y : ℝ ↦ 4 * y ^ 3) (12 * x ^ 2) x := by
    convert (hasDerivAt_pow 3 x).const_mul (4 : ℝ) using 1; ring
  exact (h1.sub h2).add h3

private lemma hasDerivAt_ex1Poly_d2 (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 2 - 12 * y + 12 * y ^ 2) (-12 + 24 * x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (2 : ℝ) - 12 * y) (-12) x :=
    (((hasDerivAt_id x).const_mul (12 : ℝ)).const_sub (2 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun y : ℝ ↦ 12 * y ^ 2) (24 * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul (12 : ℝ) using 1; ring
  exact h1.add h2

private lemma hasDerivAt_ex1Poly_d3 (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (-12 : ℝ) + 24 * y) 24 x :=
  (((hasDerivAt_id x).const_mul (24 : ℝ)).const_add (-12 : ℝ)).congr_deriv (by ring)

private lemma hasDerivAt_example1U_x (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ example1U y t)
      (10 * (1 + t) * (2 * x - 6 * x ^ 2 + 4 * x ^ 3)) x := by
  have hfn : (fun y : ℝ ↦ example1U y t) = fun y ↦ (10 * (1 + t)) * ex1Poly y :=
    funext fun y ↦ by rw [example1U_eq_poly]; ring
  rw [hfn]
  exact (hasDerivAt_ex1Poly x).const_mul (10 * (1 + t))

private lemma deriv_example1U_x (t : ℝ) :
    deriv (fun y : ℝ ↦ example1U y t) =
      fun y ↦ 10 * (1 + t) * (2 * y - 6 * y ^ 2 + 4 * y ^ 3) :=
  funext fun y ↦ (hasDerivAt_example1U_x y t).deriv

private lemma hasDerivAt_example1U_xx (x t : ℝ) :
    HasDerivAt (deriv (fun y : ℝ ↦ example1U y t))
      (10 * (1 + t) * (2 - 12 * x + 12 * x ^ 2)) x := by
  rw [deriv_example1U_x t]
  exact (hasDerivAt_ex1Poly_d1 x).const_mul (10 * (1 + t))

private lemma deriv2_example1U_x (t : ℝ) :
    deriv (deriv (fun y : ℝ ↦ example1U y t)) =
      fun y ↦ 10 * (1 + t) * (2 - 12 * y + 12 * y ^ 2) :=
  funext fun y ↦ (hasDerivAt_example1U_xx y t).deriv

private lemma iteratedDeriv_example1U_x (t : ℝ) :
    (iteratedDeriv 0 (fun y ↦ example1U y t) = fun y ↦ 10 * (1 + t) * ex1Poly y) ∧
    (iteratedDeriv 1 (fun y ↦ example1U y t) =
      fun y ↦ 10 * (1 + t) * (2 * y - 6 * y ^ 2 + 4 * y ^ 3)) ∧
    (iteratedDeriv 2 (fun y ↦ example1U y t) =
      fun y ↦ 10 * (1 + t) * (2 - 12 * y + 12 * y ^ 2)) ∧
    (iteratedDeriv 3 (fun y ↦ example1U y t) = fun y ↦ 10 * (1 + t) * (-12 + 24 * y)) ∧
    (iteratedDeriv 4 (fun y ↦ example1U y t) = fun _ ↦ 10 * (1 + t) * 24) ∧
    (iteratedDeriv 5 (fun y ↦ example1U y t) = fun _ ↦ 0) ∧
    (iteratedDeriv 6 (fun y ↦ example1U y t) = fun _ ↦ 0) := by
  have h0 : iteratedDeriv 0 (fun y ↦ example1U y t) = fun y ↦ 10 * (1 + t) * ex1Poly y :=
    funext fun y ↦ by rw [iteratedDeriv_zero, example1U_eq_poly]; ring
  have h1 : iteratedDeriv 1 (fun y ↦ example1U y t) =
      fun y ↦ 10 * (1 + t) * (2 * y - 6 * y ^ 2 + 4 * y ^ 3) := by
    rw [iteratedDeriv_one, deriv_example1U_x]
  have h2 : iteratedDeriv 2 (fun y ↦ example1U y t) =
      fun y ↦ 10 * (1 + t) * (2 - 12 * y + 12 * y ^ 2) := by
    rw [iteratedDeriv_succ, h1]; exact funext fun y ↦ ((hasDerivAt_ex1Poly_d1 y).const_mul _).deriv
  have h3 : iteratedDeriv 3 (fun y ↦ example1U y t) = fun y ↦ 10 * (1 + t) * (-12 + 24 * y) := by
    rw [iteratedDeriv_succ, h2]; exact funext fun y ↦ ((hasDerivAt_ex1Poly_d2 y).const_mul _).deriv
  have h4 : iteratedDeriv 4 (fun y ↦ example1U y t) = fun _ ↦ 10 * (1 + t) * 24 := by
    rw [iteratedDeriv_succ, h3]; exact funext fun y ↦ ((hasDerivAt_ex1Poly_d3 y).const_mul _).deriv
  have h5 : iteratedDeriv 5 (fun y ↦ example1U y t) = fun _ ↦ 0 := by
    rw [iteratedDeriv_succ, h4]; exact funext fun _ ↦ deriv_const _ _
  have h6 : iteratedDeriv 6 (fun y ↦ example1U y t) = fun _ ↦ 0 := by
    rw [iteratedDeriv_succ, h5]; exact funext fun _ ↦ deriv_const _ _
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

private lemma iteratedDeriv_linear_time (c : ℝ) :
    (iteratedDeriv 0 (fun s : ℝ ↦ (1 + s) * c) = fun s ↦ (1 + s) * c) ∧
    (iteratedDeriv 1 (fun s : ℝ ↦ (1 + s) * c) = fun _ ↦ c) ∧
    (iteratedDeriv 2 (fun s : ℝ ↦ (1 + s) * c) = fun _ ↦ 0) ∧
    (iteratedDeriv 3 (fun s : ℝ ↦ (1 + s) * c) = fun _ ↦ 0) := by
  have h0 : iteratedDeriv 0 (fun s : ℝ ↦ (1 + s) * c) = fun s ↦ (1 + s) * c := by
    funext s; rw [iteratedDeriv_zero]
  have h1 : iteratedDeriv 1 (fun s : ℝ ↦ (1 + s) * c) = fun _ ↦ c := by
    rw [iteratedDeriv_one]; exact funext fun s ↦ (hasDerivAt_linear_time c s).deriv
  have h2 : iteratedDeriv 2 (fun s : ℝ ↦ (1 + s) * c) = fun _ ↦ 0 := by
    rw [iteratedDeriv_succ, h1]; exact funext fun _ ↦ deriv_const _ _
  have h3 : iteratedDeriv 3 (fun s : ℝ ↦ (1 + s) * c) = fun _ ↦ 0 := by
    rw [iteratedDeriv_succ, h2]; exact funext fun _ ↦ deriv_const _ _
  exact ⟨h0, h1, h2, h3⟩

/-- Example 1 (`\label{sec4}`, lines 1346–1363) satisfies the exact classical PDE
`IsMobileImmobilePdeSolOn 0 1 T_ext β (example1F β) example1U0 0 0 example1U` for any
fractional order `β` taking values in `(0, 1)` on `(0, 1) × (0, T_ext]`. -/
theorem example1_isMobileImmobilePdeSolOn {T_ext : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) T_ext, 0 < β x t ∧ β x t < 1) :
    IsMobileImmobilePdeSolOn 0 1 T_ext β (example1F β) example1U0
      (fun _ ↦ 0) (fun _ ↦ 0) example1U := by
  rw [isMobileImmobilePdeSolOn_iff]
  refine ⟨fun x hx t ht ↦ ?_, fun x _ ↦ ?_, fun t _ ↦ ?_⟩
  · obtain ⟨hβ0, hβ1⟩ := hβ x hx t ht
    refine ⟨hβ0, hβ1, ?_⟩
    have htime : (fun s : ℝ ↦ example1U x s) = fun s ↦ (1 + s) * (10 * x ^ 2 * (1 - x) ^ 2) :=
      funext fun s ↦ by rw [example1U_def]; ring
    rw [htime, (hasDerivAt_linear_time (10 * x ^ 2 * (1 - x) ^ 2) t).deriv,
      caputoDeriv_one_add_mul hβ1 ht.1.le (10 * x ^ 2 * (1 - x) ^ 2),
      continuousAdvDiffOp_def, deriv2_example1U_x, deriv_example1U_x, example1F_def]
    ring
  · rw [example1U_def, example1U0_def]; ring
  · exact ⟨by rw [example1U_def]; ring, by rw [example1U_def]; ring⟩

/-- Variable-order Example 1 (`β₁(x, t) = 1 - (1 / 2) exp(-x t)`) is an exact classical solution
on `[0, 1] × [0, T_ext]` for every `T_ext > 0` (including the paper's `D = [0, 1] × [0, 1]`). -/
theorem example1_variableOrder_pdeSol (T_ext : ℝ) :
    IsMobileImmobilePdeSolOn 0 1 T_ext example1Beta (example1F example1Beta) example1U0
      (fun _ ↦ 0) (fun _ ↦ 0) example1U :=
  example1_isMobileImmobilePdeSolOn fun _ hx _ ht ↦
    example1Beta_mem_Ioo (mul_nonneg hx.1.le ht.1.le)

/-- `example1U` satisfies the bounded `C^{6,3}` space-time regularity predicate on `[0, 1] × [0, 2]`
with explicit uniform derivative bound `B = 1080`. -/
theorem example1_isBoundedContDiff63On :
    IsBoundedContDiff63On 0 1 2 example1U 1080 := by
  rw [isBoundedContDiff63On_iff]
  have hpoly_cd : ContDiff ℝ ∞ ex1Poly :=
    ((contDiff_id.pow 2).sub (contDiff_const.mul (contDiff_id.pow 3))).add (contDiff_id.pow 4)
  have hlin_cd : ∀ c : ℝ, ContDiff ℝ ∞ (fun s : ℝ ↦ (1 + s) * c) := fun c ↦
    (contDiff_const.add contDiff_id).mul contDiff_const
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    have hfn : (fun y : ℝ ↦ example1U y t) = fun y ↦ (10 * (1 + t)) * ex1Poly y :=
      funext fun y ↦ by rw [example1U_eq_poly]; ring
    rw [hfn]
    exact ((contDiff_const.mul hpoly_cd).of_le (by simp)).contDiffOn
  · intro t ht x hx r hr
    obtain ⟨ht0, ht2⟩ := ht; obtain ⟨hx0, hx1⟩ := hx
    have hx2 : 0 ≤ x ^ 2 ∧ x ^ 2 ≤ 1 := ⟨sq_nonneg x, by nlinarith⟩
    have hx3 : 0 ≤ x ^ 3 ∧ x ^ 3 ≤ 1 := ⟨by positivity, by nlinarith⟩
    have hx4 : 0 ≤ x ^ 4 ∧ x ^ 4 ≤ 1 := ⟨by positivity, by nlinarith⟩
    have h1t : 0 ≤ 1 + t ∧ 1 + t ≤ 3 := ⟨by linarith, by linarith⟩
    have hd := iteratedDeriv_example1U_x t
    interval_cases r
    · rw [hd.1]; dsimp only [ex1Poly]; rw [abs_le]; constructor <;> nlinarith
    · rw [hd.2.1]; rw [abs_le]; constructor <;> nlinarith
    · rw [hd.2.2.1]; rw [abs_le]; constructor <;> nlinarith
    · rw [hd.2.2.2.1]; rw [abs_le]; constructor <;> nlinarith
    · rw [hd.2.2.2.2.1]; rw [abs_le]; constructor <;> nlinarith
    · rw [hd.2.2.2.2.2.1]; norm_num
    · rw [hd.2.2.2.2.2.2]; norm_num
  · intro x _
    have hfn : (fun s : ℝ ↦ example1U x s) = fun s ↦ (1 + s) * (10 * ex1Poly x) :=
      funext fun s ↦ example1U_eq_poly x s
    rw [hfn]
    exact ((hlin_cd (10 * ex1Poly x)).of_le (by simp)).contDiffOn
  · intro x hx t ht s hs
    obtain ⟨ht0, ht2⟩ := ht; obtain ⟨hx0, hx1⟩ := hx
    have hx2 : 0 ≤ x ^ 2 ∧ x ^ 2 ≤ 1 := ⟨sq_nonneg x, by nlinarith⟩
    have hx3 : 0 ≤ x ^ 3 ∧ x ^ 3 ≤ 1 := ⟨by positivity, by nlinarith⟩
    have hx4 : 0 ≤ x ^ 4 ∧ x ^ 4 ≤ 1 := ⟨by positivity, by nlinarith⟩
    have h1t : 0 ≤ 1 + t ∧ 1 + t ≤ 3 := ⟨by linarith, by linarith⟩
    have hfn : (fun t' : ℝ ↦ example1U x t') = fun t' ↦ (1 + t') * (10 * ex1Poly x) :=
      funext fun t' ↦ example1U_eq_poly x t'
    rw [hfn]
    have hd := iteratedDeriv_linear_time (10 * ex1Poly x)
    interval_cases s
    · rw [hd.1]; dsimp only [ex1Poly]; rw [abs_le]; constructor <;> nlinarith
    · rw [hd.2.1]; dsimp only [ex1Poly]; rw [abs_le]; constructor <;> nlinarith
    · rw [hd.2.2.1]; norm_num
    · rw [hd.2.2.2]; norm_num
  · intro r hr x _
    interval_cases r
    · have hfn : (fun t' ↦ iteratedDeriv 0 (fun y ↦ example1U y t') x) =
          fun t' ↦ (1 + t') * (10 * ex1Poly x) :=
        funext fun t' ↦ by rw [(iteratedDeriv_example1U_x t').1]; ring
      rw [hfn]; exact ((hlin_cd _).of_le (by simp)).contDiffOn
    · have hfn : (fun t' ↦ iteratedDeriv 1 (fun y ↦ example1U y t') x) =
          fun t' ↦ (1 + t') * (10 * (2 * x - 6 * x ^ 2 + 4 * x ^ 3)) :=
        funext fun t' ↦ by rw [(iteratedDeriv_example1U_x t').2.1]; ring
      rw [hfn]; exact ((hlin_cd _).of_le (by simp)).contDiffOn
    · have hfn : (fun t' ↦ iteratedDeriv 2 (fun y ↦ example1U y t') x) =
          fun t' ↦ (1 + t') * (10 * (2 - 12 * x + 12 * x ^ 2)) :=
        funext fun t' ↦ by rw [(iteratedDeriv_example1U_x t').2.2.1]; ring
      rw [hfn]; exact ((hlin_cd _).of_le (by simp)).contDiffOn
  · intro r hr s hs x hx t ht
    obtain ⟨ht0, ht2⟩ := ht; obtain ⟨hx0, hx1⟩ := hx
    have hx2 : 0 ≤ x ^ 2 ∧ x ^ 2 ≤ 1 := ⟨sq_nonneg x, by nlinarith⟩
    have hx3 : 0 ≤ x ^ 3 ∧ x ^ 3 ≤ 1 := ⟨by positivity, by nlinarith⟩
    have hx4 : 0 ≤ x ^ 4 ∧ x ^ 4 ≤ 1 := ⟨by positivity, by nlinarith⟩
    have h1t : 0 ≤ 1 + t ∧ 1 + t ≤ 3 := ⟨by linarith, by linarith⟩
    interval_cases r
    · have hfn : (fun t' ↦ iteratedDeriv 0 (fun y ↦ example1U y t') x) =
          fun t' ↦ (1 + t') * (10 * ex1Poly x) :=
        funext fun t' ↦ by rw [(iteratedDeriv_example1U_x t').1]; ring
      rw [hfn]
      have hd := iteratedDeriv_linear_time (10 * ex1Poly x)
      interval_cases s
      · rw [hd.1]; dsimp only [ex1Poly]; rw [abs_le]; constructor <;> nlinarith
      · rw [hd.2.1]; dsimp only [ex1Poly]; rw [abs_le]; constructor <;> nlinarith
      · rw [hd.2.2.1]; norm_num
    · have hfn : (fun t' ↦ iteratedDeriv 1 (fun y ↦ example1U y t') x) =
          fun t' ↦ (1 + t') * (10 * (2 * x - 6 * x ^ 2 + 4 * x ^ 3)) :=
        funext fun t' ↦ by rw [(iteratedDeriv_example1U_x t').2.1]; ring
      rw [hfn]
      have hd := iteratedDeriv_linear_time (10 * (2 * x - 6 * x ^ 2 + 4 * x ^ 3))
      interval_cases s
      · rw [hd.1]; rw [abs_le]; constructor <;> nlinarith
      · rw [hd.2.1]; rw [abs_le]; constructor <;> nlinarith
      · rw [hd.2.2.1]; norm_num
    · have hfn : (fun t' ↦ iteratedDeriv 2 (fun y ↦ example1U y t') x) =
          fun t' ↦ (1 + t') * (10 * (2 - 12 * x + 12 * x ^ 2)) :=
        funext fun t' ↦ by rw [(iteratedDeriv_example1U_x t').2.2.1]; ring
      rw [hfn]
      have hd := iteratedDeriv_linear_time (10 * (2 - 12 * x + 12 * x ^ 2))
      interval_cases s
      · rw [hd.1]; rw [abs_le]; constructor <;> nlinarith
      · rw [hd.2.1]; rw [abs_le]; constructor <;> nlinarith
      · rw [hd.2.2.1]; norm_num

/-- Unique discrete solvability of the two-step Euler/Crank–Nicolson scheme for variable-order
Example 1 (`β₁(x, t) = 1 - (1 / 2) exp(-x t)`) with exact two-layer boundary data from
`example1U`, for every `M ≥ 4`, `N > 0`, and `0 < α`. -/
theorem example1_variableOrder_existsUnique_sol {M N : ℕ} {α : ℝ}
    (hM : 4 ≤ M) (hN : 0 < N) (hα : 0 < α) :
    ∃! U : ℕ → Fin (M + 1) → ℝ,
      IsTwoStepEulerCNSol 0 1 1 M N α example1Beta (example1F example1Beta) example1U0
        (fun _ ↦ 0) (fun _ ↦ 0) U ∧
      HasExactTwoLayerBC 0 1 1 M N example1U U ∧
      (∀ m, 2 * N < m → U m = 0) := by
  let h := gridStepX 0 1 M
  let k := gridStepT 1 N
  have hL : (0 : ℝ) < 1 := zero_lt_one
  have hT : (0 : ℝ) < 1 := zero_lt_one
  have hk : 0 < k := gridStepT_pos hT hN
  have hβ_mem : ∀ m ≤ 2 * N, ∀ j, 2 ≤ j → j ≤ M - 2 →
      0 < example1Beta (gridNodeX 0 h j) (gridNodeTShift k α m) ∧
        example1Beta (gridNodeX 0 h j) (gridNodeTShift k α m) < 1 := by
    intro m _ j _ hjM
    have hx : 0 ≤ gridNodeX 0 h j := (gridNodeX_mem_Icc hL.le (by omega) (by omega)).1
    have ht : 0 ≤ gridNodeTShift k α m := by rw [gridNodeTShift_def]; positivity
    exact example1Beta_mem_Ioo (mul_nonneg hx ht)
  have hex := existsUnique_isTwoStepEulerCNSol hL hT hM hN hα
    (β := example1Beta) (f := example1F example1Beta) (u₀ := example1U0)
    (g₁ := fun _ ↦ 0) (g₂ := fun _ ↦ 0)
    (b₁ := fun m ↦ example1U (gridNodeX 0 h 1) (gridNodeHalfT k m))
    (b₂ := fun m ↦ example1U (gridNodeX 0 h (M - 1)) (gridNodeHalfT k m))
    (by rw [example1U0_def]; ring) (by rw [example1U0_def]; ring)
    (fun m hm j hj2 hjM ↦ (hβ_mem m hm j hj2 hjM).2.trans (by norm_num))
    (fun n hn j hj2 hjM ↦ by
      have hb := hβ_mem (2 * n + 2) (by omega) j hj2 hjM
      have hbd := (caputoCoeffFull_last_bounds hα hb.1 hb.2 n).1
      exact (Real.rpow_pos_of_pos hα _).le.trans hbd.le)
  simpa only [hasExactTwoLayerBC_iff] using hex

/-- For every `T > 0` and `βbar : ℝ`, there exists `N > 0` with
`gridStepT T N ≤ stabilityK0 βbar`. -/
theorem exists_gridStepT_le_stabilityK0 {T βbar : ℝ} (hT : 0 < T) :
    ∃ N : ℕ, 0 < N ∧ gridStepT T N ≤ stabilityK0 βbar := by
  have hk0 : 0 < stabilityK0 βbar := stabilityK0_pos βbar
  obtain ⟨N, hN⟩ := exists_nat_gt (T / stabilityK0 βbar)
  have hNpos : 0 < N := by
    by_contra h0
    have hNz : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hNz, Nat.cast_zero] at hN
    linarith [div_pos hT hk0]
  refine ⟨N, hNpos, ?_⟩
  rw [gridStepT_def, div_le_iff₀ (Nat.cast_pos.mpr hNpos)]
  have hmul : T < (N : ℝ) * stabilityK0 βbar := by
    have := (div_lt_iff₀ hk0).mp hN
    linarith
  linarith

/-- Joint intended-domain non-vacuity of `theorem31_error_estimate` and
`theorem31_unconditional_stability` on Example 1 (`D = [0, 1] × [0, 1]`, `T_ext = 2`,
`β̄ = 1 / 2`, `B = 1080`): for every `α ∈ [1 / 5, 1 / 2)`, `M ≥ 4`, and `N > 0` with
`gridStepT 1 N ≤ stabilityK0 (1 / 2)`, the unique discrete solution `U` satisfies all hypotheses
and conclusions of Theorem 3.1. -/
theorem theorem31_example1_nonvacuity {α : ℝ} {M N : ℕ}
    (hαlo : 1 / 5 ≤ α) (hαhi : α < 1 / 2) (hM : 4 ≤ M) (hN : 0 < N)
    (hk0 : gridStepT 1 N ≤ stabilityK0 (1 / 2)) :
    ∃! U : ℕ → Fin (M + 1) → ℝ,
      IsTwoStepEulerCNSol 0 1 1 M N α (fun _ _ ↦ 1 / 2)
        (example1F (fun _ _ ↦ 1 / 2)) example1U0 (fun _ ↦ 0) (fun _ ↦ 0) U ∧
      HasExactTwoLayerBC 0 1 1 M N example1U U ∧
      (∀ m, 2 * N < m → U m = 0) ∧
      (let h := gridStepX 0 1 M; let k := gridStepT 1 N
       let e := gridError 0 1 1 M N example1U U
       let uE := exactGrid 0 1 1 M N example1U
       let R := k + k ^ (2 - (1 / 2 : ℝ)) + k ^ 2 + h ^ 4
       let C := stabilityConst 0 1 2 1 1080
       let Cint := stabilityIntConst 0 1 2 1 1080
       gridMaxNorm h (2 * N) e ≤ 3 * Real.sqrt (2 * C * 1) * (k + h ^ 4) ∧
       gridMaxNorm h (2 * N) U ≤ gridMaxNorm h (2 * N) uE + Real.sqrt (2 * C * 1) * R ∧
       gridIntMaxNorm h N U ≤ gridIntMaxNorm h N uE + Real.sqrt (2 * C * 1) * R ∧
       gridOddHalfMaxNorm h N U ≤ gridIntMaxNorm h N uE + Real.sqrt (2 * Cint * 1) * R) := by
  have hL : (0 : ℝ) < 1 := zero_lt_one
  have hT : (0 : ℝ) < 1 := zero_lt_one
  have hα0 : 0 < α := by linarith
  have hβ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ23 : (1 / 2 : ℝ) < 2 / 3 := by norm_num
  have hk1 : gridStepT 1 N ≤ 1 := (hk0.trans_eq (stabilityK0_def (1 / 2))).trans (min_le_left _ _)
  have hExt : (1 : ℝ) + α * gridStepT 1 N < 2 := by
    have hk_pos : 0 < gridStepT 1 N := gridStepT_pos hT hN
    nlinarith
  have hsol : IsMobileImmobilePdeSolOn 0 1 2 (fun _ _ ↦ 1 / 2)
      (example1F (fun _ _ ↦ 1 / 2)) example1U0 (fun _ ↦ 0) (fun _ ↦ 0) example1U :=
    example1_isMobileImmobilePdeSolOn fun _ _ _ _ ↦ ⟨by norm_num, by norm_num⟩
  let h := gridStepX 0 1 M; let k := gridStepT 1 N
  obtain ⟨U, ⟨hU, hbc, hgt⟩, huniq⟩ := existsUnique_isTwoStepEulerCNSol hL hT hM hN hα0
    (β := fun _ _ ↦ 1 / 2) (f := example1F (fun _ _ ↦ 1 / 2)) (u₀ := example1U0)
    (g₁ := fun _ ↦ 0) (g₂ := fun _ ↦ 0)
    (b₁ := fun m ↦ example1U (gridNodeX 0 h 1) (gridNodeHalfT k m))
    (b₂ := fun m ↦ example1U (gridNodeX 0 h (M - 1)) (gridNodeHalfT k m))
    (by rw [example1U0_def]; ring) (by rw [example1U0_def]; ring)
    (fun _ _ _ _ _ ↦ by norm_num)
    (fun n _ _ _ _ ↦ (Real.rpow_pos_of_pos hα0 _).le.trans
      (caputoCoeffFull_last_bounds hα0 hβ0 (by norm_num) n).1.le)
  have hbc2 : HasExactTwoLayerBC 0 1 1 M N example1U U := (hasExactTwoLayerBC_iff ..).mpr hbc
  have herr := theorem31_error_estimate hL hT hM hN hαlo hαhi hβ0 hβ23 hExt hk0
    example1_isBoundedContDiff63On hsol hU hbc2
  have hstab := theorem31_unconditional_stability hL hT hM hN hαlo hαhi hβ0 hβ23 hExt hk0
    example1_isBoundedContDiff63On hsol hU hbc2
  refine ⟨U, ⟨hU, hbc2, hgt, herr.2.1, hstab.1, hstab.2.1, hstab.2.2⟩,
    fun V ⟨hV, hVbc, hVgt, _⟩ ↦ huniq V ⟨hV, (hasExactTwoLayerBC_iff ..).mp hVbc, hVgt⟩⟩

/-- Concrete existential non-vacuity witness instantiating `theorem31_example1_nonvacuity` at both
Section 4 paper parameter values `α = 1 / 4` (`0.25`) and `α = 49 / 100` (`0.49`) with `M = 4`. -/
theorem theorem31_example1_concrete_witness :
    ∀ α ∈ ({(1 / 4 : ℝ), (49 / 100 : ℝ)} : Set ℝ),
      ∃ (N : ℕ) (U : ℕ → Fin 5 → ℝ), 0 < N ∧ gridStepT 1 N ≤ stabilityK0 (1 / 2) ∧
        IsTwoStepEulerCNSol 0 1 1 4 N α (fun _ _ ↦ 1 / 2)
          (example1F (fun _ _ ↦ 1 / 2)) example1U0 (fun _ ↦ 0) (fun _ ↦ 0) U ∧
        HasExactTwoLayerBC 0 1 1 4 N example1U U ∧
        gridMaxNorm (gridStepX 0 1 4) (2 * N) (gridError 0 1 1 4 N example1U U) ≤
          3 * Real.sqrt (2 * stabilityConst 0 1 2 1 1080 * 1) *
            (gridStepT 1 N + gridStepX 0 1 4 ^ 4) := by
  intro α hα
  have hα_bounds : 1 / 5 ≤ α ∧ α < 1 / 2 := by
    rcases hα with rfl | rfl <;> constructor <;> norm_num
  obtain ⟨N, hN, hk0⟩ := exists_gridStepT_le_stabilityK0 (T := 1) (βbar := 1 / 2) zero_lt_one
  obtain ⟨U, ⟨hU, hbc2, _, herr, _⟩, _⟩ :=
    theorem31_example1_nonvacuity hα_bounds.1 hα_bounds.2 le_rfl hN hk0
  exact ⟨N, U, hN, hk0, hU, hbc2, herr⟩

/-- Joint intended-domain non-vacuity of `theorem31_error_estimate_timeVar` and
`theorem31_unconditional_stability_timeVar` on Example 1 (`D = [0, 1] × [0, 1]`, `T_ext = 2`,
`β̄ = 1 / 2`, `B = 1080`) with the genuinely non-constant time-variable order
`example1TimeBeta t = 1 / 2 - (1 / 4) e^{-t}`. -/
theorem theorem31_timeVar_example1_nonvacuity {α : ℝ} {M N : ℕ}
    (hαlo : 1 / 5 ≤ α) (hαhi : α < 1 / 2) (hM : 4 ≤ M) (hN : 0 < N)
    (hk0 : gridStepT 1 N ≤ stabilityK0 (1 / 2)) :
    ∃! U : ℕ → Fin (M + 1) → ℝ,
      IsTwoStepEulerCNSol 0 1 1 M N α (fun _ t ↦ example1TimeBeta t)
        (example1F (fun _ t ↦ example1TimeBeta t)) example1U0 (fun _ ↦ 0) (fun _ ↦ 0) U ∧
      HasExactTwoLayerBC 0 1 1 M N example1U U ∧
      (∀ m, 2 * N < m → U m = 0) ∧
      (let h := gridStepX 0 1 M; let k := gridStepT 1 N
       let e := gridError 0 1 1 M N example1U U
       let uE := exactGrid 0 1 1 M N example1U
       let R := k + k ^ (2 - (1 / 2 : ℝ)) + k ^ 2 + h ^ 4
       let C := stabilityConst 0 1 2 1 1080
       let Cint := stabilityIntConst 0 1 2 1 1080
       gridMaxNorm h (2 * N) e ≤ 3 * Real.sqrt (2 * C * 1) * (k + h ^ 4) ∧
       gridMaxNorm h (2 * N) U ≤ gridMaxNorm h (2 * N) uE + Real.sqrt (2 * C * 1) * R ∧
       gridIntMaxNorm h N U ≤ gridIntMaxNorm h N uE + Real.sqrt (2 * C * 1) * R ∧
       gridOddHalfMaxNorm h N U ≤ gridIntMaxNorm h N uE + Real.sqrt (2 * Cint * 1) * R) := by
  have hL : (0 : ℝ) < 1 := zero_lt_one
  have hT : (0 : ℝ) < 1 := zero_lt_one
  have hα0 : 0 < α := by linarith
  have hβ23 : (1 / 2 : ℝ) < 2 / 3 := by norm_num
  have hk1 : gridStepT 1 N ≤ 1 := (hk0.trans_eq (stabilityK0_def (1 / 2))).trans (min_le_left _ _)
  have hExt : (1 : ℝ) + α * gridStepT 1 N < 2 := by
    have hk_pos : 0 < gridStepT 1 N := gridStepT_pos hT hN
    nlinarith
  have hβt : ∀ t ∈ Set.Icc (0 : ℝ) 2, 0 < example1TimeBeta t ∧ example1TimeBeta t ≤ 1 / 2 :=
    fun _ ht ↦ example1TimeBeta_mem_Ioc ht.1
  have hsol : IsMobileImmobilePdeSolOn 0 1 2 (fun _ t ↦ example1TimeBeta t)
      (example1F (fun _ t ↦ example1TimeBeta t)) example1U0 (fun _ ↦ 0) (fun _ ↦ 0) example1U :=
    example1_isMobileImmobilePdeSolOn fun _ _ t ht ↦
      ⟨(example1TimeBeta_mem_Ioc ht.1.le).1,
        (example1TimeBeta_mem_Ioc ht.1.le).2.trans_lt (by norm_num)⟩
  let h := gridStepX 0 1 M; let k := gridStepT 1 N
  have htn_nn : ∀ m : ℕ, 0 ≤ gridNodeTShift k α m := fun m ↦ by
    rw [gridNodeTShift_def]; have hk_pos := gridStepT_pos hT hN; positivity
  obtain ⟨U, ⟨hU, hbc, hgt⟩, huniq⟩ := existsUnique_isTwoStepEulerCNSol hL hT hM hN hα0
    (β := fun _ t ↦ example1TimeBeta t) (f := example1F (fun _ t ↦ example1TimeBeta t))
    (u₀ := example1U0) (g₁ := fun _ ↦ 0) (g₂ := fun _ ↦ 0)
    (b₁ := fun m ↦ example1U (gridNodeX 0 h 1) (gridNodeHalfT k m))
    (b₂ := fun m ↦ example1U (gridNodeX 0 h (M - 1)) (gridNodeHalfT k m))
    (by rw [example1U0_def]; ring) (by rw [example1U0_def]; ring)
    (fun m _ _ _ _ ↦ (example1TimeBeta_mem_Ioc (htn_nn m)).2.trans_lt (by norm_num))
    (fun n _ _ _ _ ↦
      have hb := example1TimeBeta_mem_Ioc (htn_nn (2 * n + 2))
      (Real.rpow_pos_of_pos hα0 _).le.trans
        (caputoCoeffFull_last_bounds hα0 hb.1 (hb.2.trans_lt (by norm_num)) n).1.le)
  have hbc2 : HasExactTwoLayerBC 0 1 1 M N example1U U := (hasExactTwoLayerBC_iff ..).mpr hbc
  have herr := theorem31_error_estimate_timeVar hL hT hM hN hαlo hαhi hβ23 hβt hExt hk0
    example1_isBoundedContDiff63On hsol hU hbc2
  have hstab := theorem31_unconditional_stability_timeVar hL hT hM hN hαlo hαhi hβ23 hβt hExt hk0
    example1_isBoundedContDiff63On hsol hU hbc2
  refine ⟨U, ⟨hU, hbc2, hgt, herr.2.1, hstab.1, hstab.2.1, hstab.2.2⟩,
    fun V ⟨hV, hVbc, hVgt, _⟩ ↦ huniq V ⟨hV, (hasExactTwoLayerBC_iff ..).mp hVbc, hVgt⟩⟩

/-- Concrete existential non-vacuity witness instantiating `theorem31_timeVar_example1_nonvacuity`
at `α = 1 / 4` and `α = 49 / 100` with `M = 4` and non-constant `example1TimeBeta`. -/
theorem theorem31_timeVar_example1_concrete_witness :
    example1TimeBeta 0 ≠ example1TimeBeta 1 ∧
      ∀ α ∈ ({(1 / 4 : ℝ), (49 / 100 : ℝ)} : Set ℝ),
        ∃ (N : ℕ) (U : ℕ → Fin 5 → ℝ), 0 < N ∧ gridStepT 1 N ≤ stabilityK0 (1 / 2) ∧
          IsTwoStepEulerCNSol 0 1 1 4 N α (fun _ t ↦ example1TimeBeta t)
            (example1F (fun _ t ↦ example1TimeBeta t)) example1U0 (fun _ ↦ 0) (fun _ ↦ 0) U ∧
          HasExactTwoLayerBC 0 1 1 4 N example1U U ∧
          gridMaxNorm (gridStepX 0 1 4) (2 * N) (gridError 0 1 1 4 N example1U U) ≤
            3 * Real.sqrt (2 * stabilityConst 0 1 2 1 1080 * 1) *
              (gridStepT 1 N + gridStepX 0 1 4 ^ 4) := by
  refine ⟨example1TimeBeta_nonconst, fun α hα ↦ ?_⟩
  have hα_bounds : 1 / 5 ≤ α ∧ α < 1 / 2 := by
    rcases hα with rfl | rfl <;> constructor <;> norm_num
  obtain ⟨N, hN, hk0⟩ := exists_gridStepT_le_stabilityK0 (T := 1) (βbar := 1 / 2) zero_lt_one
  obtain ⟨U, ⟨hU, hbc2, _, herr, _⟩, _⟩ :=
    theorem31_timeVar_example1_nonvacuity hα_bounds.1 hα_bounds.2 le_rfl hN hk0
  exact ⟨N, U, hN, hk0, hU, hbc2, herr⟩

end Example1

/-! ### 3. Section 4, Example 2 and Table 2 Source Discrepancies -/

section Example2AndTable2

/-- Order function `β₂(x, t) = 4 / 3 - 5 × 10^{-3} cos(x t) sin(x t)` printed in Example 2. -/
def example2Beta (x t : ℝ) : ℝ :=
  4 / 3 - (5 / 1000 : ℝ) * Real.cos (x * t) * Real.sin (x * t)

lemma example2Beta_def (x t : ℝ) :
    example2Beta x t = 4 / 3 - (5 / 1000 : ℝ) * Real.cos (x * t) * Real.sin (x * t) := by rfl

/-- Discrepancy witness for Example 2 (`L1335`, `L1404`): `β₂(x, t) > 1` everywhere on `ℝ × ℝ`,
violating the paper's standing requirement `0 < β(x, t) < 1`. -/
theorem example2Beta_gt_one (x t : ℝ) : 1 < example2Beta x t := by
  rw [example2Beta_def]
  have hcs : |Real.cos (x * t) * Real.sin (x * t)| ≤ 1 := by
    rw [abs_mul]
    nlinarith [Real.abs_cos_le_one (x * t), Real.abs_sin_le_one (x * t),
      abs_nonneg (Real.cos (x * t)), abs_nonneg (Real.sin (x * t))]
  have hle : Real.cos (x * t) * Real.sin (x * t) ≤ 1 := (le_abs_self _).trans hcs
  linarith

/-- Printed exact solution `u₂(x, t) = 5 (1 + t) x^2 sin(π x)` in Example 2 (`L1420`). -/
def example2UPaper (x t : ℝ) : ℝ := 5 * (1 + t) * x ^ 2 * Real.sin (Real.pi * x)

lemma example2UPaper_def (x t : ℝ) :
    example2UPaper x t = 5 * (1 + t) * x ^ 2 * Real.sin (Real.pi * x) := by rfl

/-- Printed initial datum `u₀₂(x) = 5 sin(π x)` in Example 2 (`L1411`). -/
def example2U0 (x : ℝ) : ℝ := 5 * Real.sin (Real.pi * x)

lemma example2U0_def (x : ℝ) : example2U0 x = 5 * Real.sin (Real.pi * x) := by rfl

/-- Discrepancy witness for Example 2 (`L1411` vs `L1420`): `example2UPaper` disagrees with the
printed initial condition `u₀₂` at `x = 1 / 2`, so it cannot solve the printed IBVP for any
order `β` and forcing `f`. -/
theorem not_example2UPaper_ic :
    example2UPaper (1 / 2) 0 ≠ example2U0 (1 / 2) ∧
      ∀ β f : ℝ → ℝ → ℝ,
        ¬ IsMobileImmobilePdeSolOn 0 1 1 β f example2U0 (fun _ ↦ 0) (fun _ ↦ 0)
            example2UPaper := by
  have hsin : Real.sin (Real.pi * (1 / 2 : ℝ)) = 1 := by
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hne : example2UPaper (1 / 2) 0 ≠ example2U0 (1 / 2) := by
    rw [example2UPaper_def, example2U0_def, hsin]; norm_num
  refine ⟨hne, fun β f hsol ↦ hne (hsol.ic_eq ⟨by norm_num, by norm_num⟩)⟩

/-- IC-consistent Example 2 profile `u₂'(x, t) = 5 (1 + t) sin(π x)` (without the stray `x^2`). -/
def example2URepaired (x t : ℝ) : ℝ := 5 * (1 + t) * Real.sin (Real.pi * x)

lemma example2URepaired_def (x t : ℝ) :
    example2URepaired x t = 5 * (1 + t) * Real.sin (Real.pi * x) := by rfl

/-- Printed forcing term `f₂` in Example 2 (`L1417`) with `-5 π (1 + t) cos(π x)`. -/
def example2FPaper (β : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  5 * (1 + Real.pi ^ 2 * (1 + t)) * Real.sin (Real.pi * x) +
    5 * Real.sin (Real.pi * x) * t ^ (1 - β x t) / Real.Gamma (2 - β x t) -
    5 * Real.pi * (1 + t) * Real.cos (Real.pi * x)

lemma example2FPaper_def (β : ℝ → ℝ → ℝ) (x t : ℝ) :
    example2FPaper β x t =
      5 * (1 + Real.pi ^ 2 * (1 + t)) * Real.sin (Real.pi * x) +
        5 * Real.sin (Real.pi * x) * t ^ (1 - β x t) / Real.Gamma (2 - β x t) -
        5 * Real.pi * (1 + t) * Real.cos (Real.pi * x) := by rfl

/-- Sign-repaired forcing term `f₂'` for `example2URepaired` with `+5 π (1 + t) cos(π x)`. -/
def example2FRepaired (β : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  5 * (1 + Real.pi ^ 2 * (1 + t)) * Real.sin (Real.pi * x) +
    5 * Real.sin (Real.pi * x) * t ^ (1 - β x t) / Real.Gamma (2 - β x t) +
    5 * Real.pi * (1 + t) * Real.cos (Real.pi * x)

lemma example2FRepaired_def (β : ℝ → ℝ → ℝ) (x t : ℝ) :
    example2FRepaired β x t =
      5 * (1 + Real.pi ^ 2 * (1 + t)) * Real.sin (Real.pi * x) +
        5 * Real.sin (Real.pi * x) * t ^ (1 - β x t) / Real.Gamma (2 - β x t) +
        5 * Real.pi * (1 + t) * Real.cos (Real.pi * x) := by rfl

private lemma hasDerivAt_example2URepaired_x (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ example2URepaired y t)
      (5 * Real.pi * (1 + t) * Real.cos (Real.pi * x)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (Real.pi * y))
      (Real.cos (Real.pi * x) * Real.pi) x := (Real.hasDerivAt_sin (Real.pi * x)).comp x hlin
  have hfn : (fun y : ℝ ↦ example2URepaired y t) =
      fun y ↦ (5 * (1 + t)) * Real.sin (Real.pi * y) :=
    funext fun y ↦ by rw [example2URepaired_def]
  rw [hfn]
  convert hsin.const_mul (5 * (1 + t)) using 1; ring

private lemma deriv_example2URepaired_x (t : ℝ) :
    deriv (fun y : ℝ ↦ example2URepaired y t) =
      fun y ↦ 5 * Real.pi * (1 + t) * Real.cos (Real.pi * y) :=
  funext fun y ↦ (hasDerivAt_example2URepaired_x y t).deriv

private lemma hasDerivAt_example2URepaired_xx (x t : ℝ) :
    HasDerivAt (deriv (fun y : ℝ ↦ example2URepaired y t))
      (-5 * Real.pi ^ 2 * (1 + t) * Real.sin (Real.pi * x)) x := by
  rw [deriv_example2URepaired_x t]
  have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (Real.pi * y))
      (-Real.sin (Real.pi * x) * Real.pi) x := (Real.hasDerivAt_cos (Real.pi * x)).comp x hlin
  convert hcos.const_mul (5 * Real.pi * (1 + t)) using 1; ring

private lemma deriv2_example2URepaired_x (t : ℝ) :
    deriv (deriv (fun y : ℝ ↦ example2URepaired y t)) =
      fun y ↦ -5 * Real.pi ^ 2 * (1 + t) * Real.sin (Real.pi * y) :=
  funext fun y ↦ (hasDerivAt_example2URepaired_xx y t).deriv

/-- Discrepancy witness for Example 2 (`L1417`): even for the IC-consistent solution
`example2URepaired (x, t) = 5 (1 + t) sin(π x)` and any fractional order `β`, the printed forcing
`example2FPaper` has the opposite advection sign (`-5 π (1 + t) cos(π x)` instead of `+`), so
`example2URepaired` is not a classical PDE solution for `example2FPaper`. -/
theorem not_example2URepaired_pdeSol_paperForcing (β : ℝ → ℝ → ℝ) :
    ¬ IsMobileImmobilePdeSolOn 0 1 1 β (example2FPaper β) example2U0
        (fun _ ↦ 0) (fun _ ↦ 0) example2URepaired := by
  intro hsol
  obtain ⟨_, hβ1, heq⟩ := hsol.pde_eq (x := 1 / 4) (t := 1 / 2)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have htime : (fun s : ℝ ↦ example2URepaired (1 / 4) s) =
      fun s ↦ (1 + s) * (5 * Real.sin (Real.pi * (1 / 4))) :=
    funext fun s ↦ by rw [example2URepaired_def]; ring
  rw [htime, (hasDerivAt_linear_time _ (1 / 2)).deriv,
    caputoDeriv_one_add_mul hβ1 (by norm_num) _,
    continuousAdvDiffOp_def, deriv2_example2URepaired_x, deriv_example2URepaired_x,
    example2FPaper_def] at heq
  have hcos_pos : 0 < Real.cos (Real.pi * (1 / 4 : ℝ)) := by
    rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.cos_pi_div_four]
    positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hprod : 0 < 15 * Real.pi * Real.cos (Real.pi * (1 / 4 : ℝ)) := by positivity
  linarith

/-- Repair for Example 2: with the corrected advection sign `+5 π (1 + t) cos(π x)` in
`example2FRepaired` and any valid fractional order `β(x, t) ∈ (0, 1)` on `(0, 1) × (0, T_ext]`,
`example2URepaired` is an exact classical solution on `[0, 1] × [0, T_ext]`. -/
theorem example2URepaired_pdeSol_repairedForcing {T_ext : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) T_ext, 0 < β x t ∧ β x t < 1) :
    IsMobileImmobilePdeSolOn 0 1 T_ext β (example2FRepaired β) example2U0
      (fun _ ↦ 0) (fun _ ↦ 0) example2URepaired := by
  rw [isMobileImmobilePdeSolOn_iff]
  refine ⟨fun x hx t ht ↦ ?_, fun x _ ↦ ?_, fun t _ ↦ ?_⟩
  · obtain ⟨hβ0, hβ1⟩ := hβ x hx t ht
    refine ⟨hβ0, hβ1, ?_⟩
    have htime : (fun s : ℝ ↦ example2URepaired x s) =
        fun s ↦ (1 + s) * (5 * Real.sin (Real.pi * x)) :=
      funext fun s ↦ by rw [example2URepaired_def]; ring
    rw [htime, (hasDerivAt_linear_time _ t).deriv, caputoDeriv_one_add_mul hβ1 ht.1.le _,
      continuousAdvDiffOp_def, deriv2_example2URepaired_x, deriv_example2URepaired_x,
      example2FRepaired_def]
    ring
  · rw [example2URepaired_def, example2U0_def]; ring
  · exact ⟨by rw [example2URepaired_def]; simp,
      by rw [example2URepaired_def]; simp [Real.sin_pi]⟩

/-- Discrepancy witness for Table 2, row 4 (`L1398`): the printed norms
`‖|u|‖_{∞,2} = 1.9925 × 10^{-2}`, `‖|U|‖_{∞,2} = 1.9727 × 10^{-1}`, and
`‖|E(h)|‖_{∞,2} = 1.1488 × 10^{-6}` violate the reverse triangle inequality
`|‖|u|‖_{∞,2} - ‖|U|‖_{∞,2}| ≤ ‖|E(h)|‖_{∞,2}`. -/
theorem table2_row4_triangle_inconsistent :
    (1.1488e-6 : ℝ) < |(1.9925e-2 : ℝ) - 1.9727e-1| := by norm_num

end Example2AndTable2

end

end Papers.arxiv_2205_05077
