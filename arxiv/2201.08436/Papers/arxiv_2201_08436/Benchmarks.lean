module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cody Karcher and Robert Haimes, "A Method of Sequential Log-Convex Programming for Engineering
Design", arXiv:2201.08436 (v1), https://arxiv.org/abs/2201.08436. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2201_08436.Algorithm

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Benchmark Engineering Design Problems: Simple GP, Floudas, and Kirschen–Ozturk

Formalization of Sections 5, 6.2, and 6.3 of Cody Karcher and Robert Haimes,
*A Method of Sequential Log-Convex Programming for Engineering Design*
(`arXiv:2201.08436v1`, `slcp.tex`):

1. **Simple 2-Variable Test Case (Section 5, Equations `\ref{exampleProblem}`,
   `\ref{exampleProblemTransformed}`)**: constructs `simpleExampleGP` and its `SLCPProblem`
   embedding `simpleExampleSLCP`, verifies exact equality with the transformed objective and
   constraint in Equation `\ref{exampleProblemTransformed}`, proves convexity of the transformed
   objective and feasible set, verifies joint feasibility for both `simpleExampleSLCP` (including
   the initial guess `(0.3, 0.05)`) and `simpleExampleGP (10⁻⁹)`, and proves a concrete
   step-overshoot separation from a feasible iterate `y₀` where a step is feasible for the LSQP
   linearization of the posynomial constraint while violating the exact SLCP posynomial constraint
   (Figure `\ref{iteration6}`).
2. **Floudas Heat Exchanger Problem (Section 6.2, Equation `\ref{floudas}`)**: models the
   8-variable, 6-constraint heat exchanger design problem `floudasSLCP` with its 1 exact
   posynomial constraint (`0.0025 x₄ + 0.0025 x₆ ≤ 1`) and 5 non-posynomial (signomial)
   inequality constraints, proving convexity of its SLCP subproblem feasible set and verifying
   joint primal feasibility at a concrete point in `positiveOrthant (Fin 8)`.
3. **Kirschen–Ozturk Aircraft Sizing Problem (Section 6.3, Equation `\ref{kirschenozturk}`)**:
   models the positive-parameter aircraft sizing signomial program `KirschenOzturkParams` /
   `KirschenOzturkVars` with all 17 constraints (`KirschenOzturkParams.IsFeasible`) and verifies
   concrete joint feasibility (`KirschenOzturkParams.exists_feasible_witness`).

## Main declarations

- `Papers.arxiv_2201_08436.simpleExampleObj`, `Papers.arxiv_2201_08436.simpleExampleCon`,
  `Papers.arxiv_2201_08436.simpleExampleGP`, `Papers.arxiv_2201_08436.simpleExampleSLCP`,
  `Papers.arxiv_2201_08436.simpleExampleObj_log_coordExp`,
  `Papers.arxiv_2201_08436.simpleExampleCon_log_coordExp`,
  `Papers.arxiv_2201_08436.convexOn_simpleExample_logObj`,
  `Papers.arxiv_2201_08436.convex_simpleExample_logFeasibleSet`,
  `Papers.arxiv_2201_08436.simpleExample_slcp_subproblem_convex`,
  `Papers.arxiv_2201_08436.simpleExample_lsqp_overshoot_witness`,
  `Papers.arxiv_2201_08436.simpleExample_feasible_witness`,
  `Papers.arxiv_2201_08436.simpleExampleGP_feasible_witness`,
  `Papers.arxiv_2201_08436.simpleExampleSLCP_initial_guess_feasible`.
- `Papers.arxiv_2201_08436.floudasPosyCon`, `Papers.arxiv_2201_08436.floudasSLCP`,
  `Papers.arxiv_2201_08436.floudasSLCP_subFeasible_convex`,
  `Papers.arxiv_2201_08436.floudasSLCP_feasible_witness`.
- `Papers.arxiv_2201_08436.KirschenOzturkParams`,
  `Papers.arxiv_2201_08436.KirschenOzturkVars`,
  `Papers.arxiv_2201_08436.KirschenOzturkParams.IsFeasible`,
  `Papers.arxiv_2201_08436.KirschenOzturkParams.exists_feasible_witness`.

## Source correspondence

- `slcp.tex` (`arXiv:2201.08436v1`):
  - Sec. 5, Eqs. `\ref{exampleProblem}`, `\ref{exampleProblemTransformed}`:
    `simpleExampleObj`, `simpleExampleCon`, `simpleExampleGP`, `simpleExampleSLCP`,
    `simpleExampleObj_log_coordExp`, `simpleExampleCon_log_coordExp`,
    `convexOn_simpleExample_logObj`, `convex_simpleExample_logFeasibleSet`,
    `simpleExample_feasible_witness`, `simpleExampleGP_feasible_witness`,
    `simpleExampleSLCP_initial_guess_feasible`, `simpleExample_lsqp_overshoot_witness`.
  - Sec. 6.2, Eq. `\ref{floudas}`: `floudasPosyCon`, `floudasSLCP`,
    `floudasSLCP_subFeasible_convex`, `floudasSLCP_feasible_witness`.
  - Sec. 6.3, Eq. `\ref{kirschenozturk}`: `KirschenOzturkParams`, `KirschenOzturkVars`,
    `KirschenOzturkParams.IsFeasible`, `KirschenOzturkParams.exists_feasible_witness`.
-/

@[expose] public section

open Matrix Set BigOperators Optimization

namespace Papers.arxiv_2201_08436

/-! ### 1. Simple 2-Variable Test Case (Section 5) -/

section SimpleExample

/-- Objective posynomial of the Section 5 simple test case (Equation `\ref{exampleProblem}`):
$f(x, y) = x^{-0.1} + 15 x^{0.01} + y^{-0.1} + 15 y^{0.01}$. -/
noncomputable def simpleExampleObj : Posynomial (Fin 2) (Fin 4) :=
  ⟨![⟨1, zero_lt_one, ![-1 / 10, 0]⟩,
     ⟨15, by norm_num, ![1 / 100, 0]⟩,
     ⟨1, zero_lt_one, ![0, -1 / 10]⟩,
     ⟨15, by norm_num, ![0, 1 / 100]⟩]⟩

/-- Constraint posynomial of the Section 5 simple test case (Equation `\ref{exampleProblem}`):
$p(x, y) = 0.01 x^{-1.1} + x^{0.1} + y$. -/
noncomputable def simpleExampleCon : Posynomial (Fin 2) (Fin 3) :=
  ⟨![⟨1 / 100, by norm_num, ![-11 / 10, 0]⟩,
     ⟨1, zero_lt_one, ![1 / 10, 0]⟩,
     ⟨1, zero_lt_one, ![0, 1]⟩]⟩

/-- Term index family for `simpleExampleGP` constraints (`3` terms for constraint `0`, `1` term
for constraints `1` and `2`). -/
def simpleExampleKappa : Fin 3 → Type
  | ⟨0, _⟩ => Fin 3
  | ⟨1, _⟩ => Fin 1
  | ⟨2, _⟩ => Fin 1

/-- Fintype instance for the constraint term index family `simpleExampleKappa`. -/
instance instFintypeSimpleExampleKappa : (j : Fin 3) → Fintype (simpleExampleKappa j)
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin 3))
  | ⟨1, _⟩ => inferInstanceAs (Fintype (Fin 1))
  | ⟨2, _⟩ => inferInstanceAs (Fintype (Fin 1))

/-- Standard-form Geometric Program for Equation `\ref{exampleProblem}` (with positivity
`x > 0, y > 0` encoded by `positiveOrthant (Fin 2)` and lower bounds `ε ≤ x`, `ε ≤ y` via
monomial posynomials `ε x⁻¹ ≤ 1`, `ε y⁻¹ ≤ 1`). -/
noncomputable def simpleExampleGP (ε : ℝ) (hε : 0 < ε) :
    GeometricProgram (Fin 2) (Fin 4) Empty (Fin 3) simpleExampleKappa where
  obj := simpleExampleObj
  eqCon := Empty.elim
  ineqCon := fun j ↦
    match j with
    | ⟨0, _⟩ => simpleExampleCon
    | ⟨1, _⟩ => ⟨fun _ ↦ ⟨ε, hε, ![-1, 0]⟩⟩
    | ⟨2, _⟩ => ⟨fun _ ↦ ⟨ε, hε, ![0, -1]⟩⟩

/-- `SLCPProblem` representation of the Section 5 simple test case (with no black-box constraints
and the exact posynomial constraint `simpleExampleCon ≤ 1`). -/
noncomputable def simpleExampleSLCP :
    SLCPProblem (Fin 2) (Fin 1) Empty Empty Empty (fun _ ↦ Fin 3) where
  obj := simpleExampleObj.eval
  posyCon := fun _ ↦ simpleExampleCon
  monoCon := Empty.elim
  ineqCon := Empty.elim
  eqCon := Empty.elim

/-- Exact evaluation of the log-transformed objective (Equation `\ref{exampleProblemTransformed}`):
$\log(e^{-0.1 u} + 15 e^{0.01 u} + e^{-0.1 v} + 15 e^{0.01 v})$. -/
theorem simpleExampleObj_log_coordExp (u v : ℝ) :
    Real.log (simpleExampleObj.eval (coordExp ![u, v])) =
      Real.log (Real.exp (-(1 / 10) * u) + 15 * Real.exp ((1 / 100) * u) +
        Real.exp (-(1 / 10) * v) + 15 * Real.exp ((1 / 100) * v)) := by
  rw [Posynomial.eval_coordExp]
  simp only [simpleExampleObj, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, dotProduct, Fin.sum_univ_two, Real.log_one,
    zero_mul, add_zero, zero_add]
  have h15 : Real.exp ((1 / 100 : ℝ) * u + Real.log 15) = 15 * Real.exp ((1 / 100 : ℝ) * u) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 15), mul_comm]
  have h15v : Real.exp ((1 / 100 : ℝ) * v + Real.log 15) = 15 * Real.exp ((1 / 100 : ℝ) * v) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 15), mul_comm]
  congr 1
  rw [show (-1 / 10 : ℝ) * u = -(1 / 10 : ℝ) * u by ring,
    show (-1 / 10 : ℝ) * v = -(1 / 10 : ℝ) * v by ring, h15, h15v]

/-- Exact evaluation of the log-transformed constraint (Equation `\ref{exampleProblemTransformed}`):
$\log(0.01 e^{-1.1 u} + e^{0.1 u} + e^v)$. -/
theorem simpleExampleCon_log_coordExp (u v : ℝ) :
    Real.log (simpleExampleCon.eval (coordExp ![u, v])) =
      Real.log ((1 / 100 : ℝ) * Real.exp (-(11 / 10) * u) +
        Real.exp ((1 / 10) * u) + Real.exp v) := by
  rw [Posynomial.eval_coordExp]
  simp only [simpleExampleCon, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, dotProduct, Fin.sum_univ_two, Real.log_one,
    zero_mul, one_mul, add_zero, zero_add]
  have h01 : Real.exp ((-11 / 10 : ℝ) * u + Real.log (1 / 100)) =
      (1 / 100 : ℝ) * Real.exp (-(11 / 10) * u) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 100), mul_comm]
    congr 2; ring
  congr 1
  rw [h01]

/-- Convexity of the log-transformed objective of Equation `\ref{exampleProblemTransformed}`. -/
theorem convexOn_simpleExample_logObj :
    ConvexOn ℝ Set.univ (fun y : Fin 2 → ℝ ↦ Real.log (simpleExampleObj.eval (coordExp y))) :=
  simpleExampleObj.convexOn_univ_log_eval_coordExp

/-- Convexity of the log-transformed constraint function of
Equation `\ref{exampleProblemTransformed}`. -/
theorem convexOn_simpleExample_logCon :
    ConvexOn ℝ Set.univ (fun y : Fin 2 → ℝ ↦ Real.log (simpleExampleCon.eval (coordExp y))) :=
  simpleExampleCon.convexOn_univ_log_eval_coordExp

/-- Convexity of the log-transformed feasible set of Equation `\ref{exampleProblemTransformed}`. -/
theorem convex_simpleExample_logFeasibleSet :
    Convex ℝ {y : Fin 2 → ℝ | Real.log (simpleExampleCon.eval (coordExp y)) ≤ 0} :=
  simpleExampleCon.convex_sublevel_log_eval_coordExp 0

/-- Convexity of the SLCP subproblem feasible set for `simpleExampleSLCP` at every iterate `yₖ`. -/
theorem simpleExample_slcp_subproblem_convex (yₖ : Fin 2 → ℝ) :
    Convex ℝ (simpleExampleSLCP.slcpSubFeasibleSet yₖ) :=
  simpleExampleSLCP.convex_slcpSubFeasibleSet yₖ

/-- Source erratum witness (Section 5, footnote 4, line 427): the transformed constraint function
$g(u, v) = \log(0.01 e^{-1.1 u} + e^{0.1 u} + e^v)$ is convex and **not concave** on `Set.univ`.
Evaluating at $y_1 = (0, -2)$, $y_2 = (0, 2)$ and their midpoint $y_m = (0, 0)$ gives
$g(y_1) = \log(1.01 + e^{-2})$, $g(y_2) = \log(1.01 + e^2)$, $g(y_m) = \log(2.01)$, where
$(2.01)^2 = 4.0401 < 1.01^2 + 1.01(e^2 + e^{-2}) + 1$, contradicting concavity
$\tfrac{1}{2} g(y_1) + \tfrac{1}{2} g(y_2) \le g(y_m)$. -/
theorem not_concaveOn_simpleExample_logCon :
    ¬ ConcaveOn ℝ Set.univ (fun y : Fin 2 → ℝ ↦ Real.log (simpleExampleCon.eval (coordExp y))) := by
  intro hconc
  let y₁ : Fin 2 → ℝ := ![0, -2]
  let y₂ : Fin 2 → ℝ := ![0, 2]
  have hmid := hconc.2 (Set.mem_univ y₁) (Set.mem_univ y₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have havg : (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂ = ![0, 0] := by
    ext i; fin_cases i <;> norm_num [y₁, y₂]
  rw [havg] at hmid
  change (1 / 2 : ℝ) * Real.log (simpleExampleCon.eval (coordExp ![0, -2])) +
      (1 / 2 : ℝ) * Real.log (simpleExampleCon.eval (coordExp ![0, 2])) ≤
    Real.log (simpleExampleCon.eval (coordExp ![0, 0])) at hmid
  rw [simpleExampleCon_log_coordExp, simpleExampleCon_log_coordExp,
    simpleExampleCon_log_coordExp] at hmid
  simp only [mul_zero, Real.exp_zero] at hmid
  have h1 : (0 : ℝ) < (1 / 100 : ℝ) * 1 + 1 + Real.exp (-2) := by positivity
  have h2 : (0 : ℝ) < (1 / 100 : ℝ) * 1 + 1 + Real.exp 2 := by positivity
  have h0 : (0 : ℝ) < (1 / 100 : ℝ) * 1 + 1 + 1 := by norm_num
  have hlog : Real.log (((1 / 100 : ℝ) * 1 + 1 + Real.exp (-2)) *
      ((1 / 100 : ℝ) * 1 + 1 + Real.exp 2)) ≤ Real.log (((1 / 100 : ℝ) * 1 + 1 + 1) ^ 2) := by
    rw [Real.log_mul h1.ne' h2.ne', Real.log_pow]
    push_cast
    linarith
  have hmul : ((1 / 100 : ℝ) * 1 + 1 + Real.exp (-2)) *
      ((1 / 100 : ℝ) * 1 + 1 + Real.exp 2) ≤ ((1 / 100 : ℝ) * 1 + 1 + 1) ^ 2 :=
    (Real.log_le_log_iff (mul_pos h1 h2) (sq_pos_of_pos h0)).mp hlog
  have hprod : Real.exp (-2) * Real.exp 2 = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have he2 : (3 : ℝ) ≤ Real.exp 2 := by
    have h1lt : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hsq : (4 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith
    have heq : (Real.exp 1) ^ 2 = Real.exp 2 := by
      rw [sq, ← Real.exp_add]; norm_num
    linarith
  have hem2 : (0 : ℝ) < Real.exp (-2) := Real.exp_pos (-2)
  have hexpand : ((1 / 100 : ℝ) * 1 + 1 + Real.exp (-2)) *
      ((1 / 100 : ℝ) * 1 + 1 + Real.exp 2) =
      (101 / 100 : ℝ) ^ 2 + (101 / 100 : ℝ) * (Real.exp (-2) + Real.exp 2) + 1 := by
    calc
      ((1 / 100 : ℝ) * 1 + 1 + Real.exp (-2)) * ((1 / 100 : ℝ) * 1 + 1 + Real.exp 2)
        = (101 / 100 : ℝ) ^ 2 + (101 / 100 : ℝ) * (Real.exp (-2) + Real.exp 2) +
            Real.exp (-2) * Real.exp 2 := by ring
      _ = _ := by rw [hprod]
  rw [hexpand] at hmul
  nlinarith

private lemma simpleExampleCon_witness_le_one :
    simpleExampleCon.eval (coordExp ![-1, -5]) ≤ 1 := by
  rw [simpleExampleCon.eval_coordExp_le_one_iff, simpleExampleCon_log_coordExp]
  have hpos : 0 ≤ (1 / 100 : ℝ) * Real.exp (-(11 / 10) * (-1)) +
      Real.exp ((1 / 10) * (-1)) + Real.exp (-5) := by positivity
  rw [Real.log_nonpos_iff hpos]
  -- `exp (11/10) ≤ 5`: since `exp (-11/20) ≥ 9/20`, `exp (11/20) ≤ 20/9`, `(20/9)^2 = 400/81 < 5`.
  have h1 : Real.exp (-(11 / 10 : ℝ) * (-1)) ≤ 5 := by
    have hstep : Real.exp (11 / 20 : ℝ) ≤ 20 / 9 := by
      have ha : (9 / 20 : ℝ) ≤ Real.exp (-(11 / 20 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(11 / 20 : ℝ))]
      have hinv : Real.exp (11 / 20 : ℝ) * Real.exp (-(11 / 20 : ℝ)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hp : 0 < Real.exp (11 / 20 : ℝ) := Real.exp_pos _
      nlinarith
    have hsq : Real.exp (-(11 / 10 : ℝ) * (-1)) = (Real.exp (11 / 20 : ℝ)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; norm_num
    rw [hsq]
    have hnn : 0 ≤ Real.exp (11 / 20 : ℝ) := (Real.exp_pos _).le
    nlinarith
  -- `exp (-1/10) ≤ 10/11`: since `exp (1/10) ≥ 11/10`.
  have h2 : Real.exp ((1 / 10 : ℝ) * (-1)) ≤ 10 / 11 := by
    have ha : (11 / 10 : ℝ) ≤ Real.exp (1 / 10 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 10 : ℝ)]
    have hinv : Real.exp ((1 / 10 : ℝ) * (-1)) * Real.exp (1 / 10 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hp : 0 < Real.exp ((1 / 10 : ℝ) * (-1)) := Real.exp_pos _
    nlinarith
  -- `exp (-5) ≤ 1/32`: since `exp 1 ≥ 2`, `exp 5 = (exp 1)^5 ≥ 32`.
  have h3 : Real.exp (-5 : ℝ) ≤ 1 / 32 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he5 : (32 : ℝ) ≤ Real.exp 5 := by
      have hpow : Real.exp 5 = (Real.exp 1) ^ 5 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      have h2' : (4 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith
      have h4' : (16 : ℝ) ≤ (Real.exp 1) ^ 4 := by nlinarith
      have h5' : (Real.exp 1) ^ 5 = (Real.exp 1) ^ 4 * Real.exp 1 := by ring
      nlinarith
    have hinv : Real.exp (-5 : ℝ) * Real.exp 5 = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hp : 0 < Real.exp (-5 : ℝ) := Real.exp_pos _
    nlinarith
  -- `0.01 * 5 + 10/11 + 1/32 = 0.05 + 0.90909... + 0.03125 = 0.99034... ≤ 1`!
  linarith

/-- Concrete non-vacuity witness for `simpleExampleSLCP`: at $y = (-1, -5)$,
$0.01 e^{1.1} + e^{-0.1} + e^{-5} < 1$, since $e^{1.1} < 4$, $e^{-0.1} \le 10/11$, and
$e^{-5} \le 1/6$ (in fact $e^{-5} < 1/60$). -/
theorem simpleExample_feasible_witness :
    ∃ y : Fin 2 → ℝ, simpleExampleSLCP.IsFeasible (coordExp y) := by
  refine ⟨![-1, -5], ?_⟩
  rw [simpleExampleSLCP.isFeasible_coordExp_iff isEmptyElim isEmptyElim]
  refine ⟨fun r ↦ ?_, isEmptyElim, isEmptyElim, isEmptyElim⟩
  fin_cases r
  exact (simpleExampleCon.eval_coordExp_le_one_iff _).mp simpleExampleCon_witness_le_one

/-- Concrete non-vacuity witness for `simpleExampleGP` at the paper's lower bound
$\varepsilon = 10^{-9}$ (Section 5, Equation `\ref{exampleProblem}`): `coordExp ![-1, -5]` satisfies
$x, y \ge 10^{-9}$ as well as the posynomial constraint. -/
theorem simpleExampleGP_feasible_witness :
    ∃ x : Fin 2 → ℝ, (simpleExampleGP (1e-9) (by norm_num)).IsFeasible x := by
  refine ⟨coordExp ![-1, -5], coordExp_mem_positiveOrthant _, isEmptyElim, fun j ↦ ?_⟩
  have h5_ub : Real.exp (5 : ℝ) ≤ 1024 := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hinv : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hhalf_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hhalf_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith
    have h1_le : Real.exp (1 : ℝ) ≤ 4 := by
      rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
      nlinarith
    have hpow : Real.exp (5 : ℝ) = (Real.exp (1 : ℝ)) ^ 5 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have h1_nn : 0 ≤ Real.exp (1 : ℝ) := (Real.exp_pos _).le
    have h2 : (Real.exp (1 : ℝ)) ^ 2 ≤ 16 := by nlinarith
    have h4 : (Real.exp (1 : ℝ)) ^ 4 ≤ 256 := by nlinarith
    nlinarith
  have h1_ub : Real.exp (1 : ℝ) ≤ 1024 :=
    (Real.exp_le_exp.mpr (by norm_num)).trans h5_ub
  fin_cases j
  · exact simpleExampleCon_witness_le_one
  · change (∑ k : Fin 1, (⟨1e-9, by norm_num, ![-1, 0]⟩ : Monomial (Fin 2)).eval
        (coordExp ![-1, -5])) ≤ 1
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Monomial.eval_coordExp, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct,
      Fin.sum_univ_two, neg_mul, one_mul, zero_mul, add_zero]
    rw [Real.exp_add, Real.exp_log (by norm_num)]
    nlinarith
  · change (∑ k : Fin 1, (⟨1e-9, by norm_num, ![0, -1]⟩ : Monomial (Fin 2)).eval
        (coordExp ![-1, -5])) ≤ 1
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Monomial.eval_coordExp, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct,
      Fin.sum_univ_two, neg_mul, one_mul, zero_mul, zero_add]
    rw [Real.exp_add, Real.exp_log (by norm_num)]
    nlinarith

/-- Feasibility of the Section 5 initial guess `(x₀, y₀) = (0.3, 0.05)` (line 429) for
`simpleExampleSLCP`. -/
theorem simpleExampleSLCP_initial_guess_feasible :
    simpleExampleSLCP.IsFeasible ![3 / 10, 1 / 20] := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun r ↦ ?_, isEmptyElim, isEmptyElim, isEmptyElim⟩
  fin_cases r
  change simpleExampleCon.eval ![3 / 10, 1 / 20] ≤ 1
  simp only [simpleExampleCon, Posynomial.eval_def, Monomial.eval_def, Fin.sum_univ_three,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.prod_univ_two,
    Real.rpow_zero, mul_one, one_mul, Real.rpow_one]
  have hp1 : (3 / 10 : ℝ) ^ (-(11 / 10) : ℝ) ≤ 4 := by
    rw [show (-(11 / 10) : ℝ) = -(11 / 10 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      ← Real.inv_rpow (by norm_num), show (3 / 10 : ℝ)⁻¹ = 10 / 3 by norm_num]
    have hpow : (10 / 3 : ℝ) ^ (11 : ℕ) ≤ (4 : ℝ) ^ (10 : ℕ) := by norm_num
    have h1 : (10 / 3 : ℝ) ^ (11 / 10 : ℝ) = ((10 / 3 : ℝ) ^ (11 : ℕ)) ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h2 : (4 : ℝ) = ((4 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h1, h2]
    exact Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  have hp2 : (3 / 10 : ℝ) ^ (1 / 10 : ℝ) ≤ 9 / 10 := by
    have hpow : (3 / 10 : ℝ) ≤ (9 / 10 : ℝ) ^ (10 : ℕ) := by norm_num
    have h2 : (9 / 10 : ℝ) = ((9 / 10 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2]
    exact Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  linarith

/-- Concrete LSQP linearization overshoot witness on `simpleExampleSLCP`: starting from the
strictly feasible iterate $y_0 = (-1, -10)$ (`simpleExampleSLCP.IsFeasible (coordExp y₀)`), choosing
the step $d = (0, t)$ with $\mathrm{Lin}(y_0, d) = 0$ is feasible for the LSQP linearized
subproblem (`IsLSQPSubFeasible y₀ d`), yet strictly violates the exact posynomial constraint
(`¬ IsSLCPSubFeasible y₀ d`). -/
theorem simpleExample_lsqp_overshoot_witness :
    ∃ (y₀ d : Fin 2 → ℝ),
      simpleExampleSLCP.IsFeasible (coordExp y₀) ∧
      simpleExampleSLCP.IsLSQPSubFeasible y₀ d ∧
      ¬ simpleExampleSLCP.IsSLCPSubFeasible y₀ d := by
  let y₀ : Fin 2 → ℝ := ![-1, -10]
  have hexp_11_ub : Real.exp (11 / 10 : ℝ) ≤ 5 := by
    have ha : (9 / 20 : ℝ) ≤ Real.exp (-(11 / 20 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(11 / 20 : ℝ))]
    have hinv : Real.exp (11 / 20 : ℝ) * Real.exp (-(11 / 20 : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hp : 0 < Real.exp (11 / 20 : ℝ) := Real.exp_pos _
    have hhalf : Real.exp (11 / 20 : ℝ) ≤ 20 / 9 := by nlinarith
    have hsq : Real.exp (11 / 10 : ℝ) = (Real.exp (11 / 20 : ℝ)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; norm_num
    have hnn : 0 ≤ Real.exp (11 / 20 : ℝ) := hp.le
    rw [hsq]
    nlinarith
  have hexp_m10_ub : Real.exp (-(1 / 10 : ℝ)) ≤ 10 / 11 := by
    have ha : (11 / 10 : ℝ) ≤ Real.exp (1 / 10 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 10 : ℝ)]
    have hinv : Real.exp (-(1 / 10 : ℝ)) * Real.exp (1 / 10 : ℝ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hp : 0 < Real.exp (-(1 / 10 : ℝ)) := Real.exp_pos _
    nlinarith
  have hexp_m5_ub : Real.exp (-5 : ℝ) ≤ 1 / 32 := by
    have he1 : (2 : ℝ) ≤ Real.exp (1 : ℝ) := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he5 : (32 : ℝ) ≤ Real.exp (5 : ℝ) := by
      have hp : Real.exp (5 : ℝ) = (Real.exp (1 : ℝ)) ^ 5 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hp]
      have h2 : (4 : ℝ) ≤ (Real.exp (1 : ℝ)) ^ 2 := by nlinarith
      have h4 : (16 : ℝ) ≤ (Real.exp (1 : ℝ)) ^ 4 := by nlinarith
      have h5 : (Real.exp (1 : ℝ)) ^ 5 = (Real.exp (1 : ℝ)) ^ 4 * Real.exp (1 : ℝ) := by ring
      nlinarith
    have hinv : Real.exp (-5 : ℝ) * Real.exp (5 : ℝ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hp : 0 < Real.exp (-5 : ℝ) := Real.exp_pos _
    nlinarith
  have hexp_m10_neg_ub : Real.exp (-10 : ℝ) ≤ 1 / 1024 := by
    have hsq : Real.exp (-10 : ℝ) = (Real.exp (-5 : ℝ)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; norm_num
    have hnn : 0 ≤ Real.exp (-5 : ℝ) := (Real.exp_pos _).le
    rw [hsq]
    nlinarith
  let c : ℝ := simpleExampleCon.eval (coordExp y₀)
  have hc_pos : 0 < c := simpleExampleCon.eval_pos (coordExp_mem_positiveOrthant y₀)
  have hc_eq :
      c = (1 / 100 : ℝ) * Real.exp (11 / 10) + Real.exp (-(1 / 10)) + Real.exp (-10) := by
    dsimp only [c, y₀]
    rw [Posynomial.eval_coordExp]
    simp only [simpleExampleCon, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, dotProduct, Fin.sum_univ_two, Real.log_one, add_zero,
      zero_add, zero_mul]
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 100), mul_comm]
    congr 2 <;> norm_num
  have hc_le : c ≤ 97 / 100 := by rw [hc_eq]; linarith
  have hfeas₀ : simpleExampleSLCP.IsFeasible (coordExp y₀) := by
    rw [simpleExampleSLCP.isFeasible_coordExp_iff isEmptyElim isEmptyElim]
    refine ⟨fun r ↦ ?_, isEmptyElim, isEmptyElim, isEmptyElim⟩
    fin_cases r
    change Real.log c ≤ 0
    exact Real.log_nonpos hc_pos.le (by linarith)
  let g₁ : ℝ := fderiv ℝ (logTransform simpleExampleCon.eval) y₀ ![0, 1]
  have hg₁_eq : g₁ = Real.exp (-10) / c := by
    dsimp only [g₁, c]
    rw [simpleExampleCon.fderiv_log_eval_coordExp]
    simp only [simpleExampleCon, y₀, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Monomial.eval_coordExp, dotProduct, Fin.sum_univ_two,
      mul_zero, add_zero, zero_add, Real.log_one, mul_one]
    ring
  have hg₁_pos : 0 < g₁ := by rw [hg₁_eq]; exact div_pos (Real.exp_pos _) hc_pos
  have hg₁_le : g₁ ≤ (1 / 1024 : ℝ) / c := by
    rw [hg₁_eq]
    exact div_le_div_of_nonneg_right hexp_m10_neg_ub hc_pos.le
  let t : ℝ := -Real.log c / g₁
  let d : Fin 2 → ℝ := ![0, t]
  have ht_ge : 10 ≤ t := by
    have hlog_lb : 3 / 100 ≤ -Real.log c := by
      have h1 : Real.log c ≤ c - 1 := Real.log_le_sub_one_of_pos hc_pos
      linarith
    have hc_ub1 : c ≤ 1 := by linarith
    have hmul_le : g₁ * 10 ≤ (10 / 1024 : ℝ) / c := by
      calc
        g₁ * 10 ≤ ((1 / 1024 : ℝ) / c) * 10 := mul_le_mul_of_nonneg_right hg₁_le (by norm_num)
        _ = (10 / 1024 : ℝ) / c := by ring
    have hinv_le : (10 / 1024 : ℝ) / c ≤ 3 / 100 := by
      -- Since `c ≥ Real.exp (-10)`? Wait: `c ≥ exp(-1/10) ≥ 9/10`!
      have hc_lb : 9 / 10 ≤ c := by
        have hlexp : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
        have hpos1 : 0 ≤ (1 / 100 : ℝ) * Real.exp (11 / 10) := by positivity
        have hpos2 : 0 ≤ Real.exp (-10 : ℝ) := (Real.exp_pos _).le
        rw [hc_eq]; linarith
      rw [div_le_iff₀ hc_pos]
      linarith
    rw [le_div_iff₀ hg₁_pos]
    linarith
  refine ⟨y₀, d, hfeas₀, ?_, ?_⟩
  · refine ⟨fun r ↦ ?_, isEmptyElim, isEmptyElim, isEmptyElim⟩
    fin_cases r
    change logLinearization simpleExampleCon.eval y₀ d ≤ 0
    rw [logLinearization_def, logTransform_apply]
    have hd_smul : d = t • (![0, 1] : Fin 2 → ℝ) := by
      ext i; fin_cases i <;> simp [d]
    rw [hd_smul, map_smul, smul_eq_mul]
    have hzero : Real.log c + t * g₁ = 0 := by
      dsimp only [t]
      field_simp [hg₁_pos.ne']
      ring
    change Real.log c + t * g₁ ≤ 0
    linarith
  · intro h
    have hcon := h.1 0
    change Real.log (simpleExampleCon.eval (coordExp (y₀ + d))) ≤ 0 at hcon
    have hy : y₀ + d = ![-1, -10 + t] := by
      ext i; fin_cases i <;> simp [y₀, d]
    rw [hy, simpleExampleCon_log_coordExp] at hcon
    have hterm1_nn : 0 ≤ (1 / 100 : ℝ) * Real.exp (-(11 / 10) * (-1)) := by positivity
    have hterm2_pos : 0 < Real.exp ((1 / 10 : ℝ) * (-1)) := Real.exp_pos _
    have hterm3_ge1 : 1 ≤ Real.exp (-10 + t) := Real.one_le_exp (by linarith)
    have hgt1 : 1 < (1 / 100 : ℝ) * Real.exp (-(11 / 10) * (-1)) +
        Real.exp ((1 / 10 : ℝ) * (-1)) + Real.exp (-10 + t) := by
      linarith
    have hlogpos : 0 < Real.log ((1 / 100 : ℝ) * Real.exp (-(11 / 10) * (-1)) +
        Real.exp ((1 / 10 : ℝ) * (-1)) + Real.exp (-10 + t)) :=
      Real.log_pos hgt1
    linarith

end SimpleExample

/-! ### 2. Floudas Heat Exchanger Problem (Section 6.2, Equation `\ref{floudas}`) -/

section FloudasProblem

/-- The single posynomial inequality constraint of the Floudas heat exchanger problem
(Equation `\ref{floudas}`, constraint 4): $0.0025 x_4 + 0.0025 x_6 \le 1$. -/
noncomputable def floudasPosyCon : Posynomial (Fin 8) (Fin 2) :=
  ⟨![⟨25 / 10000, by norm_num, fun i ↦ if i = 3 then 1 else 0⟩,
     ⟨25 / 10000, by norm_num, fun i ↦ if i = 5 then 1 else 0⟩]⟩

/-- The 5 non-posynomial (signomial) inequality constraints of the Floudas heat exchanger problem
(Equation `\ref{floudas}`, constraints 1, 2, 3, 5, 6), indexed by `Fin 5`. -/
noncomputable def floudasSignomialCon (i : Fin 5) (x : Fin 8 → ℝ) : ℝ :=
  match i with
  | ⟨0, _⟩ => (833.33252 * x 3) / (x 1 * x 5) + 100 / x 5 - 83333.333 / (x 0 * x 5)
  | ⟨1, _⟩ => (1250 * x 4) / (x 1 * x 6) + x 3 / x 6 - (1250 * x 3) / (x 1 * x 6)
  | ⟨2, _⟩ => 1250000 / (x 2 * x 7) + x 4 / x 7 - (2500 * x 4) / (x 2 * x 7)
  | ⟨3, _⟩ => -0.0025 * x 3 + 0.0025 * x 4 + 0.0025 * x 6
  | ⟨4, _⟩ => -0.01 * x 4 + 0.01 * x 7

/-- Full `SLCPProblem` model of the 8-variable, 6-constraint Floudas heat exchanger problem
(Equation `\ref{floudas}`): minimizes $x_1 + x_2 + x_3$ with 1 posynomial constraint and 5
general (signomial) inequality constraints. -/
noncomputable def floudasSLCP :
    SLCPProblem (Fin 8) (Fin 1) Empty (Fin 5) Empty (fun _ ↦ Fin 2) where
  obj := fun x ↦ x 0 + x 1 + x 2
  posyCon := fun _ ↦ floudasPosyCon
  monoCon := Empty.elim
  ineqCon := floudasSignomialCon
  eqCon := Empty.elim

/-- Convexity of the SLCP subproblem feasible set for the Floudas problem at every iterate `yₖ`. -/
theorem floudasSLCP_subFeasible_convex (yₖ : Fin 8 → ℝ) :
    Convex ℝ (floudasSLCP.slcpSubFeasibleSet yₖ) :=
  floudasSLCP.convex_slcpSubFeasibleSet yₖ

/-- Joint primal feasibility witness for `floudasSLCP` on `positiveOrthant (Fin 8)`:
taking $x = (600, 1400, 6000, 180, 295, 220, 285, 395)$ satisfies positivity and all 6
constraints of Equation `\ref{floudas}` simultaneously. -/
theorem floudasSLCP_feasible_witness :
    floudasSLCP.IsFeasible ![600, 1400, 6000, 180, 295, 220, 285, 395] := by
  let x : Fin 8 → ℝ := ![600, 1400, 6000, 180, 295, 220, 285, 395]
  refine ⟨fun i ↦ ?_, fun r ↦ ?_, isEmptyElim, fun i ↦ ?_, isEmptyElim⟩
  · fin_cases i <;> norm_num [x]
  · fin_cases r
    change floudasPosyCon.eval x ≤ 1
    simp only [floudasPosyCon, Posynomial.eval_def, Monomial.eval_def, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.prod_univ_eight]
    norm_num [x]
  · fin_cases i <;> simp [floudasSLCP, floudasSignomialCon] <;> norm_num

end FloudasProblem

/-! ### 3. Kirschen–Ozturk Aircraft Sizing Problem (Section 6.3, Equation `\ref{kirschenozturk}`) -/

section KirschenOzturkProblem

/-- Strictly positive physical parameters of the Kirschen–Ozturk aircraft sizing problem
(Equation `\ref{kirschenozturk}`). -/
@[ext]
structure KirschenOzturkParams where
  /-- Specific fuel consumption $c_T > 0$. -/
  cT : ℝ
  /-- Range $R > 0$. -/
  R : ℝ
  /-- Air density $\rho > 0$. -/
  ρ : ℝ
  /-- Zero-lift drag area $A_{C_{D_0}} > 0$. -/
  aCD0 : ℝ
  /-- Form factor $k > 0$. -/
  k : ℝ
  /-- Wetted area $S_{\mathrm{wet}} > 0$. -/
  sWet : ℝ
  /-- Oswald efficiency factor $e > 0$. -/
  e : ℝ
  /-- Dynamic viscosity $\mu > 0$. -/
  μ : ℝ
  /-- Fixed aircraft weight $W_0 > 0$. -/
  W0 : ℝ
  /-- Minimum (stall) airspeed $V_{\min} > 0$. -/
  vMin : ℝ
  /-- Maximum lift coefficient $C_{L_{\max}} > 0$. -/
  cLMax : ℝ
  /-- Wing surface weight coefficient $C_{W_{w,1}} > 0$. -/
  cWw1 : ℝ
  /-- Wing structural weight coefficient $C_{W_{w,2}} > 0$. -/
  cWw2 : ℝ
  /-- Ultimate load factor $N_{\mathrm{ult}} > 0$. -/
  nUlt : ℝ
  /-- Gravitational acceleration $g > 0$. -/
  g : ℝ
  /-- Fuel density $\rho_f > 0$. -/
  ρf : ℝ
  /-- Positivity of all physical parameters. -/
  hPos : 0 < cT ∧ 0 < R ∧ 0 < ρ ∧ 0 < aCD0 ∧ 0 < k ∧ 0 < sWet ∧ 0 < e ∧ 0 < μ ∧
    0 < W0 ∧ 0 < vMin ∧ 0 < cLMax ∧ 0 < cWw1 ∧ 0 < cWw2 ∧ 0 < nUlt ∧ 0 < g ∧ 0 < ρf

/-- Strictly positive design variables of the Kirschen–Ozturk aircraft sizing problem
(Equation `\ref{kirschenozturk}`). -/
@[ext]
structure KirschenOzturkVars where
  /-- Fuel weight $W_f$. -/
  Wf : ℝ
  /-- Flight time $t$. -/
  t : ℝ
  /-- Cruise velocity $V$. -/
  V : ℝ
  /-- Drag $D$. -/
  D : ℝ
  /-- Wing area $S$. -/
  S : ℝ
  /-- Drag coefficient $C_D$. -/
  CD : ℝ
  /-- Skin friction coefficient $C_f$. -/
  Cf : ℝ
  /-- Lift coefficient $C_L$. -/
  CL : ℝ
  /-- Aspect ratio $A$. -/
  A : ℝ
  /-- Reynolds number $Re$. -/
  Re : ℝ
  /-- Total aircraft weight $W$. -/
  W : ℝ
  /-- Wing weight $W_w$. -/
  Ww : ℝ
  /-- Wing surface weight $W_{w,\mathrm{surf}}$. -/
  WwSurf : ℝ
  /-- Wing structural weight $W_{w,\mathrm{strc}}$. -/
  WwStrc : ℝ
  /-- Airfoil thickness-to-chord ratio $\tau$. -/
  τ : ℝ
  /-- Required fuel volume $V_f$. -/
  Vf : ℝ
  /-- Available fuel volume $V_{f,\mathrm{avail}}$. -/
  VfAvail : ℝ
  /-- Wing fuel volume $V_{f,\mathrm{wing}}$. -/
  VfWing : ℝ
  /-- Fuselage fuel volume $V_{f,\mathrm{fuse}}$. -/
  VfFuse : ℝ

/-- All 17 constraints of the Kirschen–Ozturk aircraft sizing signomial program
(Equation `\ref{kirschenozturk}`), together with strict positivity of all 19 design variables. -/
def KirschenOzturkParams.IsFeasible (P : KirschenOzturkParams) (v : KirschenOzturkVars) : Prop :=
  (0 < v.Wf ∧ 0 < v.t ∧ 0 < v.V ∧ 0 < v.D ∧ 0 < v.S ∧ 0 < v.CD ∧ 0 < v.Cf ∧ 0 < v.CL ∧
    0 < v.A ∧ 0 < v.Re ∧ 0 < v.W ∧ 0 < v.Ww ∧ 0 < v.WwSurf ∧ 0 < v.WwStrc ∧ 0 < v.τ ∧
    0 < v.Vf ∧ 0 < v.VfAvail ∧ 0 < v.VfWing ∧ 0 < v.VfFuse) ∧
  (P.cT * v.t * v.D ≤ v.Wf) ∧
  (P.R / v.V ≤ v.t) ∧
  ((1 / 2 : ℝ) * P.ρ * v.V ^ 2 * v.S * v.CD ≤ v.D) ∧
  (P.aCD0 / v.S + P.k * v.Cf * (P.sWet / v.S) + v.CL ^ 2 / (Real.pi * v.A * P.e) ≤ v.CD) ∧
  (0.074 * v.Re ^ (-0.02 : ℝ) ≤ v.Cf) ∧
  (v.Re ≤ P.ρ * v.V * Real.sqrt (v.S / v.A) / P.μ) ∧
  (P.W0 + v.Ww + (1 / 2 : ℝ) * v.Wf ≤ (1 / 2 : ℝ) * P.ρ * v.V ^ 2 * v.S * v.CL) ∧
  (v.W ≤ (1 / 2 : ℝ) * P.ρ * P.vMin ^ 2 * v.S * P.cLMax) ∧
  (P.W0 + v.Ww + v.Wf ≤ v.W) ∧
  (v.WwSurf + v.WwStrc ≤ v.Ww) ∧
  (P.cWw1 * v.S ≤ v.WwSurf) ∧
  (P.cWw2 * (P.nUlt * v.A ^ (3 / 2 : ℝ) *
    Real.sqrt ((P.W0 + v.VfFuse * P.g * P.ρf) * v.W * v.S)) / v.τ ≤ v.WwStrc) ∧
  (v.Vf ≤ v.VfAvail) ∧
  (v.Vf = v.Wf / (P.g * P.ρf)) ∧
  (v.VfAvail ≤ v.VfWing + v.VfFuse) ∧
  (v.VfWing ^ 2 ≤ 0.0009 * (v.S ^ 3 / v.A) * v.τ ^ 2) ∧
  (v.VfFuse ≤ P.aCD0 * 10)

/-- Non-vacuity witness for `KirschenOzturkParams.IsFeasible`: there exists a concrete positive
parameter set and design vector satisfying all 17 aircraft sizing constraints simultaneously. -/
theorem KirschenOzturkParams.exists_feasible_witness :
    ∃ (P : KirschenOzturkParams) (v : KirschenOzturkVars), P.IsFeasible v := by
  let P : KirschenOzturkParams :=
    { cT := 1 / 1000, R := 10, ρ := 1, aCD0 := 1, k := 1, sWet := 1, e := 1, μ := 1,
      W0 := 1, vMin := 2, cLMax := 2, cWw1 := 1 / 100, cWw2 := 1 / 2000, nUlt := 1,
      g := 10, ρf := 100,
      hPos := by norm_num }
  let v : KirschenOzturkVars :=
    { Wf := 10, t := 1, V := 10, D := 1000, S := 16, CD := 1, Cf := 1, CL := 1,
      A := 4, Re := 1, W := 16, Ww := 4, WwSurf := 1, WwStrc := 3, τ := 1,
      Vf := 1 / 100, VfAvail := 1, VfWing := 1 / 2, VfFuse := 1 }
  refine ⟨P, v, ?_⟩
  refine ⟨by norm_num [v], by norm_num [P, v], by norm_num [P, v], by norm_num [P, v], ?_, ?_,
    ?_, by norm_num [P, v], by norm_num [P, v], by norm_num [P, v], by norm_num [P, v],
    by norm_num [P, v], ?_, by norm_num [P, v], by norm_num [P, v], by norm_num [P, v],
    by norm_num [P, v], by norm_num [P, v]⟩
  · -- `1/16 + 1/16 + 1/(4π) ≤ 1` since `π > 3`
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hdiv : (1 : ℝ) / (Real.pi * 4 * 1) < 1 / 12 := by
      apply one_div_lt_one_div_of_lt (by norm_num)
      linarith
    dsimp only [P, v]
    linarith
  · -- `0.074 * 1^(-0.02) = 0.074 ≤ 1`
    dsimp only [v]
    rw [Real.one_rpow]
    norm_num
  · -- `1 ≤ 1 * 10 * sqrt(16 / 4) / 1 = 20`
    dsimp only [P, v]
    have h4 : Real.sqrt (16 / 4 : ℝ) = 2 := by
      rw [show (16 / 4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    norm_num
  · -- `(1/2000) * (1 * 4^(3/2) * sqrt((1 + 1000) * 16 * 16)) / 1 ≤ 3`
    dsimp only [P, v]
    have h4pow : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hsq : Real.sqrt ((1 + 1 * 10 * 100) * 16 * 16) ≤ 32 * 16 := by
      rw [Real.sqrt_le_iff]
      norm_num [mul_nonneg]
    rw [h4pow]
    have hmul : (1 / 2000 : ℝ) * (1 * 8 * Real.sqrt ((1 + 1 * 10 * 100) * 16 * 16)) / 1 ≤
        (1 / 2000 : ℝ) * (1 * 8 * (32 * 16)) / 1 := by gcongr
    linarith

end KirschenOzturkProblem

end Papers.arxiv_2201_08436
