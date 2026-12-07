module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Mirzaee, Hamed Samarghandi, Keith
   Willoughby, "A robust optimization model for green supplier selection and order allocation in
   a closed-loop supply chain considering cap-and-trade mechanism", arXiv:2208.02926,
   https://arxiv.org/abs/2208.02926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.StochasticProgramming.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Optimization Foundations and Yu–Li Linearization

Formalization of the finite-scenario robust optimization framework from Section 3.1 of Mirzaee,
Samarghandi, and Willoughby (`arXiv:2208.02926`), verified under standard Lean axioms inside
`namespace Papers.arxiv_2208_02926`:

1. **Deterministic structural and control linear program**: linear cost objective `detLinearObj`
   with additivity, scaling, and nonnegativity laws; feasibility predicate `IsDetLinearFeasible`
   separating structural constraints from control constraints; and convexity of the feasible set.
2. **Mulvey–Vanderbei–Zenios scenario-based robust feasibility**: scenario feasibility predicate
   `IsScenarioRobustFeasible` with per-scenario control slack variables, convexity of the extended
   feasible set, universal slack completion, and zero-slack reduction to deterministic feasibility.
3. **Quadratic and modulus solution robustness**: scenario mean `scenarioMean` bridged to
   `Optimization.recourseObjective` and `Optimization.scenarioExpectation` from
   `PaperLib.Optimization.StochasticProgramming.Basic`, quadratic variance robustness
   `quadSolRobust`, mean-absolute-deviation robustness `absSolRobust`, translation equivariance,
   monotonicity in the variance penalty, Jensen's variance-versus-MAD inequality, and global
   convexity on `Set.univ`.
4. **Yu–Li absolute-deviation linearization and comparative statics**: linearized deviation
   functional `linDeviation`, auxiliary constraint predicate `IsYuLiAux`, optimal downside
   auxiliary variable `yuLiOptTheta`, linearized robust objective `linSolRobust`, general robust
   objective `generalRobustObj` with infeasibility penalty, exact Yu–Li optimality
   characterization, downside semideviation identity, and general penalized comparative-statics
   monotonicity laws.
5. **Three-scenario numerical benchmark**: explicit `0.2, 0.6, 0.2` scenario weights
   `threeScenarioWeights` satisfying `Optimization.IsProbWeights`, Yu–Li exactness, strict slack
   gap for non-optimal auxiliary variables, strict positivity of MAD and variance, and a feasible
   scenario-slack witness.

## Main declarations

- **Deterministic LP**: `detLinearObj`, `detLinearObj_def`, `detLinearObj_zero`, `detLinearObj_add`,
  `detLinearObj_smul`, `IsDetLinearFeasible`, `isDetLinearFeasible_def`, `isDetLinearFeasible_iff`,
  `convex_detLinearFeasibleSet`.
- **Scenario robust feasibility**: `IsScenarioRobustFeasible`, `isScenarioRobustFeasible_def`,
  `isScenarioRobustFeasible_iff`, `convex_scenarioRobustFeasibleSet`,
  `isScenarioRobustFeasible_canonicalSlack`, `isDetLinearFeasible_of_zero_slack`.
- **Solution robustness**: `scenarioMean`, `scenarioMean_def`, `scenarioMean_eq_recourseObjective`,
  `scenarioMean_const`, `scenarioMean_add`, `scenarioMean_smul`,
  `sum_prob_mul_sub_scenarioMean_eq_zero`, `quadSolRobust`, `quadSolRobust_zero_lam`,
  `quadSolRobust_const`, `quadSolRobust_add_const`, `scenarioMean_le_quadSolRobust`,
  `quadSolRobust_mono_lam`, `convexOn_quadSolRobust`, `absSolRobust`, `absSolRobust_zero_lam`,
  `absSolRobust_const`, `absSolRobust_add_const`, `scenarioMean_le_absSolRobust`,
  `absSolRobust_mono_lam`, `sq_mad_le_variance`, `convexOn_absSolRobust`.
- **Yu–Li linearization & comparative statics**: `linDeviation`, `linSolRobust`, `IsYuLiAux`,
  `yuLiOptTheta`, `generalRobustObj`, `abs_le_add_two_mul_of_nonneg`,
  `add_two_mul_max_neg_eq_abs`, `add_two_mul_eq_abs_iff`, `isYuLiAux_yuLiOptTheta`,
  `abs_mad_le_linDeviation`, `linDeviation_nonneg`, `linDeviation_yuLiOptTheta`,
  `absSolRobust_le_linSolRobust`, `linSolRobust_yuLiOptTheta`, `linSolRobust_eq_absSolRobust_iff`,
  `absSolRobust_eq_mean_add_two_downside`, `penalized_opt_mono`, `penalized_penalty_antitone`,
  `penalized_base_mono`.
- **Three-scenario benchmark**: `threeScenarioWeights`, `isProbWeights_threeScenarioWeights`,
  `threeScenarioCosts`, `threeScenario_yuLi_exact`, `threeScenario_strict_slack_gap`,
  `threeScenario_mad_variance_pos`, `exists_nontrivial_scenarioRobustFeasible`.

## Source correspondence

Corresponds to `main.tex`, Section 3.1: Equations (1)–(4) (`main.tex:228-232`),
Equations (5)–(8) (`main.tex:235-239`), Equations (9)–(10) (`main.tex:242-247`),
Equations (11)–(14) (`main.tex:251-260`), and the three-scenario weights from Section 4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_02926

/-! ### 1. Deterministic structural and control linear program -/

section DeterministicLP

/-- Deterministic objective `cᵀ x + dᵀ y` combining linear design-variable costs and linear
control-variable costs. -/
def detLinearObj {n₁ n₂ : ℕ} (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) : ℝ :=
  dotProduct c x + dotProduct d y

lemma detLinearObj_def {n₁ n₂ : ℕ} (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) :
    detLinearObj c d x y = dotProduct c x + dotProduct d y := by rfl

lemma detLinearObj_apply {n₁ n₂ : ℕ} (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) :
    detLinearObj c d x y = (∑ i, c i * x i) + ∑ j, d j * y j := by rfl

/-- Zero design and control vectors yield zero deterministic linear objective. -/
@[simp, grind =] theorem detLinearObj_zero {n₁ n₂ : ℕ} (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) :
    detLinearObj c d 0 0 = 0 := by
  simp [detLinearObj_def]

/-- Setting design variables `x = 0` reduces `detLinearObj` to `dotProduct d y`. -/
theorem detLinearObj_zero_left {n₁ n₂ : ℕ} (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (y : Fin n₂ → ℝ) :
    detLinearObj c d 0 y = dotProduct d y := by
  simp [detLinearObj_def]

/-- Setting control variables `y = 0` reduces `detLinearObj` to `dotProduct c x`. -/
theorem detLinearObj_zero_right {n₁ n₂ : ℕ} (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (x : Fin n₁ → ℝ) :
    detLinearObj c d x 0 = dotProduct c x := by
  simp [detLinearObj_def]

/-- Additivity of `detLinearObj` in both the design vector `x` and the control vector `y`. -/
theorem detLinearObj_add {n₁ n₂ : ℕ} (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (x₁ x₂ : Fin n₁ → ℝ) (y₁ y₂ : Fin n₂ → ℝ) :
    detLinearObj c d (x₁ + x₂) (y₁ + y₂) =
      detLinearObj c d x₁ y₁ + detLinearObj c d x₂ y₂ := by
  simp only [detLinearObj_def, dotProduct_add]
  ring

/-- Scalar homogeneity of `detLinearObj` in both `x` and `y`. -/
theorem detLinearObj_smul {n₁ n₂ : ℕ} (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (a : ℝ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) :
    detLinearObj c d (a • x) (a • y) = a * detLinearObj c d x y := by
  simp only [detLinearObj_def, dotProduct_smul, smul_eq_mul]
  ring

/-- Nonnegativity of `detLinearObj` when cost vectors and decision variables are nonnegative. -/
theorem detLinearObj_nonneg {n₁ n₂ : ℕ} {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ}
    {x : Fin n₁ → ℝ} {y : Fin n₂ → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ j, 0 ≤ d j) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) :
    0 ≤ detLinearObj c d x y := by
  rw [detLinearObj_apply]
  exact add_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hx i))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hd j) (hy j))

/-- Feasibility predicate for the deterministic linear program with structural constraints
`A *ᵥ x = b`, control constraints `B *ᵥ x + C *ᵥ y = e`, and nonnegativity `x ≥ 0, y ≥ 0`. -/
def IsDetLinearFeasible {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (b : Fin m₁ → ℝ)
    (B : Matrix (Fin m₂) (Fin n₁) ℝ) (C : Matrix (Fin m₂) (Fin n₂) ℝ) (e : Fin m₂ → ℝ)
    (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) : Prop :=
  A.mulVec x = b ∧ B.mulVec x + C.mulVec y = e ∧ (∀ i, 0 ≤ x i) ∧ (∀ j, 0 ≤ y j)

lemma isDetLinearFeasible_def {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (b : Fin m₁ → ℝ)
    (B : Matrix (Fin m₂) (Fin n₁) ℝ) (C : Matrix (Fin m₂) (Fin n₂) ℝ) (e : Fin m₂ → ℝ)
    (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) :
    IsDetLinearFeasible A b B C e x y =
      (A.mulVec x = b ∧ B.mulVec x + C.mulVec y = e ∧ (∀ i, 0 ≤ x i) ∧ (∀ j, 0 ≤ y j)) := by rfl

@[grind =] lemma isDetLinearFeasible_iff {m₁ m₂ n₁ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℝ} {b : Fin m₁ → ℝ}
    {B : Matrix (Fin m₂) (Fin n₁) ℝ} {C : Matrix (Fin m₂) (Fin n₂) ℝ} {e : Fin m₂ → ℝ}
    {x : Fin n₁ → ℝ} {y : Fin n₂ → ℝ} :
    IsDetLinearFeasible A b B C e x y ↔
      A.mulVec x = b ∧ B.mulVec x + C.mulVec y = e ∧ (∀ i, 0 ≤ x i) ∧ (∀ j, 0 ≤ y j) :=
  Iff.rfl

/-- Structural equality constraint `A *ᵥ x = b` extracted from `IsDetLinearFeasible`. -/
theorem IsDetLinearFeasible.mulVec_eq {m₁ m₂ n₁ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℝ} {b : Fin m₁ → ℝ}
    {B : Matrix (Fin m₂) (Fin n₁) ℝ} {C : Matrix (Fin m₂) (Fin n₂) ℝ} {e : Fin m₂ → ℝ}
    {x : Fin n₁ → ℝ} {y : Fin n₂ → ℝ} (h : IsDetLinearFeasible A b B C e x y) :
    A.mulVec x = b :=
  h.1

/-- Control equality constraint `B *ᵥ x + C *ᵥ y = e` extracted from `IsDetLinearFeasible`. -/
theorem IsDetLinearFeasible.control_eq {m₁ m₂ n₁ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℝ} {b : Fin m₁ → ℝ}
    {B : Matrix (Fin m₂) (Fin n₁) ℝ} {C : Matrix (Fin m₂) (Fin n₂) ℝ} {e : Fin m₂ → ℝ}
    {x : Fin n₁ → ℝ} {y : Fin n₂ → ℝ} (h : IsDetLinearFeasible A b B C e x y) :
    B.mulVec x + C.mulVec y = e :=
  h.2.1

/-- Design-variable nonnegativity extracted from `IsDetLinearFeasible`. -/
theorem IsDetLinearFeasible.x_nonneg {m₁ m₂ n₁ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℝ} {b : Fin m₁ → ℝ}
    {B : Matrix (Fin m₂) (Fin n₁) ℝ} {C : Matrix (Fin m₂) (Fin n₂) ℝ} {e : Fin m₂ → ℝ}
    {x : Fin n₁ → ℝ} {y : Fin n₂ → ℝ} (h : IsDetLinearFeasible A b B C e x y) (i : Fin n₁) :
    0 ≤ x i :=
  h.2.2.1 i

/-- Control-variable nonnegativity extracted from `IsDetLinearFeasible`. -/
theorem IsDetLinearFeasible.y_nonneg {m₁ m₂ n₁ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℝ} {b : Fin m₁ → ℝ}
    {B : Matrix (Fin m₂) (Fin n₁) ℝ} {C : Matrix (Fin m₂) (Fin n₂) ℝ} {e : Fin m₂ → ℝ}
    {x : Fin n₁ → ℝ} {y : Fin n₂ → ℝ} (h : IsDetLinearFeasible A b B C e x y) (j : Fin n₂) :
    0 ≤ y j :=
  h.2.2.2 j

/-- Convexity of the deterministic linear program feasible set in `(Fin n₁ → ℝ) × (Fin n₂ → ℝ)`. -/
theorem convex_detLinearFeasibleSet {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (b : Fin m₁ → ℝ)
    (B : Matrix (Fin m₂) (Fin n₁) ℝ) (C : Matrix (Fin m₂) (Fin n₂) ℝ) (e : Fin m₂ → ℝ) :
    Convex ℝ {p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) | IsDetLinearFeasible A b B C e p.1 p.2} := by
  rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ α β hα hβ hαβ
  simp only [Set.mem_ofPred_eq, isDetLinearFeasible_iff, Prod.smul_mk, Prod.mk_add_mk] at hp₁ hp₂ ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hp₁.1, hp₂.1,
      ← add_smul, hαβ, one_smul]
  · rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
    calc
      (α • B.mulVec x₁ + β • B.mulVec x₂) + (α • C.mulVec y₁ + β • C.mulVec y₂)
          = α • (B.mulVec x₁ + C.mulVec y₁) + β • (B.mulVec x₂ + C.mulVec y₂) := by
            ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      _ = α • e + β • e := by rw [hp₁.2.1, hp₂.2.1]
      _ = e := by rw [← add_smul, hαβ, one_smul]
  · intro i
    exact add_nonneg (mul_nonneg hα (hp₁.2.2.1 i)) (mul_nonneg hβ (hp₂.2.2.1 i))
  · intro j
    exact add_nonneg (mul_nonneg hα (hp₁.2.2.2 j)) (mul_nonneg hβ (hp₂.2.2.2 j))

end DeterministicLP

/-! ### 2. Mulvey–Vanderbei–Zenios scenario-based robust feasibility -/

section ScenarioRobustFeasible

/-- Mulvey–Vanderbei–Zenios scenario-based robust feasibility predicate with deterministic
structural constraint `A *ᵥ x = b`, scenario-indexed control constraints
`(B s) *ᵥ x + (C s) *ᵥ (y s) + δ s = e s`, and nonnegativity `x ≥ 0, y s ≥ 0`. -/
def IsScenarioRobustFeasible {S m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (b : Fin m₁ → ℝ)
    (B : Fin S → Matrix (Fin m₂) (Fin n₁) ℝ) (C : Fin S → Matrix (Fin m₂) (Fin n₂) ℝ)
    (e : Fin S → Fin m₂ → ℝ)
    (x : Fin n₁ → ℝ) (y : Fin S → Fin n₂ → ℝ) (δ : Fin S → Fin m₂ → ℝ) : Prop :=
  A.mulVec x = b ∧ (∀ s, (B s).mulVec x + (C s).mulVec (y s) + δ s = e s) ∧
    (∀ i, 0 ≤ x i) ∧ (∀ s j, 0 ≤ y s j)

lemma isScenarioRobustFeasible_def {S m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (b : Fin m₁ → ℝ)
    (B : Fin S → Matrix (Fin m₂) (Fin n₁) ℝ) (C : Fin S → Matrix (Fin m₂) (Fin n₂) ℝ)
    (e : Fin S → Fin m₂ → ℝ)
    (x : Fin n₁ → ℝ) (y : Fin S → Fin n₂ → ℝ) (δ : Fin S → Fin m₂ → ℝ) :
    IsScenarioRobustFeasible A b B C e x y δ =
      (A.mulVec x = b ∧ (∀ s, (B s).mulVec x + (C s).mulVec (y s) + δ s = e s) ∧
        (∀ i, 0 ≤ x i) ∧ (∀ s j, 0 ≤ y s j)) := by rfl

@[grind =] lemma isScenarioRobustFeasible_iff {S m₁ m₂ n₁ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℝ} {b : Fin m₁ → ℝ}
    {B : Fin S → Matrix (Fin m₂) (Fin n₁) ℝ} {C : Fin S → Matrix (Fin m₂) (Fin n₂) ℝ}
    {e : Fin S → Fin m₂ → ℝ}
    {x : Fin n₁ → ℝ} {y : Fin S → Fin n₂ → ℝ} {δ : Fin S → Fin m₂ → ℝ} :
    IsScenarioRobustFeasible A b B C e x y δ ↔
      A.mulVec x = b ∧ (∀ s, (B s).mulVec x + (C s).mulVec (y s) + δ s = e s) ∧
        (∀ i, 0 ≤ x i) ∧ (∀ s j, 0 ≤ y s j) :=
  Iff.rfl

/-- Structural equality constraint extracted from `IsScenarioRobustFeasible`. -/
theorem IsScenarioRobustFeasible.mulVec_eq {S m₁ m₂ n₁ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℝ} {b : Fin m₁ → ℝ}
    {B : Fin S → Matrix (Fin m₂) (Fin n₁) ℝ} {C : Fin S → Matrix (Fin m₂) (Fin n₂) ℝ}
    {e : Fin S → Fin m₂ → ℝ}
    {x : Fin n₁ → ℝ} {y : Fin S → Fin n₂ → ℝ} {δ : Fin S → Fin m₂ → ℝ}
    (h : IsScenarioRobustFeasible A b B C e x y δ) :
    A.mulVec x = b :=
  h.1

/-- Scenario control equality constraint extracted from `IsScenarioRobustFeasible`. -/
theorem IsScenarioRobustFeasible.control_eq {S m₁ m₂ n₁ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℝ} {b : Fin m₁ → ℝ}
    {B : Fin S → Matrix (Fin m₂) (Fin n₁) ℝ} {C : Fin S → Matrix (Fin m₂) (Fin n₂) ℝ}
    {e : Fin S → Fin m₂ → ℝ}
    {x : Fin n₁ → ℝ} {y : Fin S → Fin n₂ → ℝ} {δ : Fin S → Fin m₂ → ℝ}
    (h : IsScenarioRobustFeasible A b B C e x y δ) (s : Fin S) :
    (B s).mulVec x + (C s).mulVec (y s) + δ s = e s :=
  h.2.1 s

/-- Design-variable nonnegativity extracted from `IsScenarioRobustFeasible`. -/
theorem IsScenarioRobustFeasible.x_nonneg {S m₁ m₂ n₁ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℝ} {b : Fin m₁ → ℝ}
    {B : Fin S → Matrix (Fin m₂) (Fin n₁) ℝ} {C : Fin S → Matrix (Fin m₂) (Fin n₂) ℝ}
    {e : Fin S → Fin m₂ → ℝ}
    {x : Fin n₁ → ℝ} {y : Fin S → Fin n₂ → ℝ} {δ : Fin S → Fin m₂ → ℝ}
    (h : IsScenarioRobustFeasible A b B C e x y δ) (i : Fin n₁) :
    0 ≤ x i :=
  h.2.2.1 i

/-- Scenario control-variable nonnegativity extracted from `IsScenarioRobustFeasible`. -/
theorem IsScenarioRobustFeasible.y_nonneg {S m₁ m₂ n₁ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℝ} {b : Fin m₁ → ℝ}
    {B : Fin S → Matrix (Fin m₂) (Fin n₁) ℝ} {C : Fin S → Matrix (Fin m₂) (Fin n₂) ℝ}
    {e : Fin S → Fin m₂ → ℝ}
    {x : Fin n₁ → ℝ} {y : Fin S → Fin n₂ → ℝ} {δ : Fin S → Fin m₂ → ℝ}
    (h : IsScenarioRobustFeasible A b B C e x y δ) (s : Fin S) (j : Fin n₂) :
    0 ≤ y s j :=
  h.2.2.2 s j

/-- Convexity of the Mulvey–Vanderbei–Zenios scenario-based robust feasible set in
`(Fin n₁ → ℝ) × (Fin S → Fin n₂ → ℝ) × (Fin S → Fin m₂ → ℝ)`. -/
theorem convex_scenarioRobustFeasibleSet {S m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (b : Fin m₁ → ℝ)
    (B : Fin S → Matrix (Fin m₂) (Fin n₁) ℝ) (C : Fin S → Matrix (Fin m₂) (Fin n₂) ℝ)
    (e : Fin S → Fin m₂ → ℝ) :
    Convex ℝ {p : (Fin n₁ → ℝ) × (Fin S → Fin n₂ → ℝ) × (Fin S → Fin m₂ → ℝ) |
      IsScenarioRobustFeasible A b B C e p.1 p.2.1 p.2.2} := by
  rintro ⟨x₁, y₁, δ₁⟩ hp₁ ⟨x₂, y₂, δ₂⟩ hp₂ α β hα hβ hαβ
  simp only [Set.mem_ofPred_eq, isScenarioRobustFeasible_iff, Prod.smul_mk, Prod.mk_add_mk]
    at hp₁ hp₂ ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hp₁.1, hp₂.1,
      ← add_smul, hαβ, one_smul]
  · intro s
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
    calc
      (α • (B s).mulVec x₁ + β • (B s).mulVec x₂) +
          (α • (C s).mulVec (y₁ s) + β • (C s).mulVec (y₂ s)) +
          (α • δ₁ s + β • δ₂ s)
          = α • ((B s).mulVec x₁ + (C s).mulVec (y₁ s) + δ₁ s) +
              β • ((B s).mulVec x₂ + (C s).mulVec (y₂ s) + δ₂ s) := by
            ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      _ = α • e s + β • e s := by rw [hp₁.2.1 s, hp₂.2.1 s]
      _ = e s := by rw [← add_smul, hαβ, one_smul]
  · intro i
    exact add_nonneg (mul_nonneg hα (hp₁.2.2.1 i)) (mul_nonneg hβ (hp₂.2.2.1 i))
  · intro s j
    exact add_nonneg (mul_nonneg hα (hp₁.2.2.2 s j)) (mul_nonneg hβ (hp₂.2.2.2 s j))

/-- Universal slack completion: any nonnegative design vector `x` satisfying `A *ᵥ x = b` and any
nonnegative control schedule `y` are scenario-robustly feasible with the canonical residual slack
`δ s = e s - ((B s) *ᵥ x + (C s) *ᵥ (y s))`. -/
theorem isScenarioRobustFeasible_canonicalSlack {S m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (b : Fin m₁ → ℝ)
    (B : Fin S → Matrix (Fin m₂) (Fin n₁) ℝ) (C : Fin S → Matrix (Fin m₂) (Fin n₂) ℝ)
    (e : Fin S → Fin m₂ → ℝ) (x : Fin n₁ → ℝ) (y : Fin S → Fin n₂ → ℝ)
    (hAx : A.mulVec x = b) (hx : ∀ i, 0 ≤ x i) (hy : ∀ s j, 0 ≤ y s j) :
    IsScenarioRobustFeasible A b B C e x y
      (fun s ↦ e s - ((B s).mulVec x + (C s).mulVec (y s))) :=
  ⟨hAx, fun _ ↦ add_sub_cancel _ _, hx, hy⟩

/-- Zero-slack reduction: if a scenario-robustly feasible triple `(x, y, δ)` has zero control
slack `δ s = 0` in scenario `s`, then `(x, y s)` is deterministically feasible in scenario `s`. -/
theorem isDetLinearFeasible_of_zero_slack {S m₁ m₂ n₁ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℝ} {b : Fin m₁ → ℝ}
    {B : Fin S → Matrix (Fin m₂) (Fin n₁) ℝ} {C : Fin S → Matrix (Fin m₂) (Fin n₂) ℝ}
    {e : Fin S → Fin m₂ → ℝ} {x : Fin n₁ → ℝ} {y : Fin S → Fin n₂ → ℝ}
    {δ : Fin S → Fin m₂ → ℝ}
    (hFeas : IsScenarioRobustFeasible A b B C e x y δ) (s : Fin S) (hZero : δ s = 0) :
    IsDetLinearFeasible A b (B s) (C s) (e s) x (y s) := by
  refine ⟨hFeas.mulVec_eq, ?_, hFeas.x_nonneg, hFeas.y_nonneg s⟩
  have hCtrl := hFeas.control_eq s
  rwa [hZero, add_zero] at hCtrl

/-- When every scenario `(x, y s)` is deterministically feasible, `(x, y, 0)` is scenario-robustly
feasible (assuming `NeZero S` so structural feasibility is witnessed). -/
theorem isScenarioRobustFeasible_zero_iff {S m₁ m₂ n₁ n₂ : ℕ} [NeZero S]
    {A : Matrix (Fin m₁) (Fin n₁) ℝ} {b : Fin m₁ → ℝ}
    {B : Fin S → Matrix (Fin m₂) (Fin n₁) ℝ} {C : Fin S → Matrix (Fin m₂) (Fin n₂) ℝ}
    {e : Fin S → Fin m₂ → ℝ} {x : Fin n₁ → ℝ} {y : Fin S → Fin n₂ → ℝ} :
    IsScenarioRobustFeasible A b B C e x y 0 ↔
      ∀ s, IsDetLinearFeasible A b (B s) (C s) (e s) x (y s) := by
  refine ⟨fun h s ↦ isDetLinearFeasible_of_zero_slack h s rfl, fun h ↦ ?_⟩
  have h0 := h 0
  refine ⟨h0.mulVec_eq, fun s ↦ ?_, h0.x_nonneg, fun s ↦ (h s).y_nonneg⟩
  simpa using (h s).control_eq

end ScenarioRobustFeasible

/-! ### 3. Scenario mean, quadratic solution robustness, and modulus solution robustness -/

section SolutionRobustness

/-- Weighted scenario mean `∑ s, Pr s * ξ s` over finite scenario index `Fin S`. -/
def scenarioMean {S : ℕ} (Pr ξ : Fin S → ℝ) : ℝ :=
  ∑ s, Pr s * ξ s

lemma scenarioMean_def {S : ℕ} (Pr ξ : Fin S → ℝ) :
    scenarioMean Pr ξ = ∑ s, Pr s * ξ s := by rfl

/-- Exact agreement between `scenarioMean` and `Optimization.recourseObjective` with a singleton
decision type. -/
theorem scenarioMean_eq_recourseObjective {S : ℕ} (Pr ξ : Fin S → ℝ) :
    scenarioMean Pr ξ = Optimization.recourseObjective Pr (fun s (_ : Unit) ↦ ξ s) () := by
  rfl

/-- Exact agreement between `scenarioMean` applied to `s ↦ q s x` and
`Optimization.recourseObjective Pr q x`. -/
theorem scenarioMean_comp_eq_recourseObjective {S : ℕ} {X : Type*}
    (Pr : Fin S → ℝ) (q : Fin S → X → ℝ) (x : X) :
    scenarioMean Pr (fun s ↦ q s x) = Optimization.recourseObjective Pr q x := by
  rfl

/-- Exact agreement between `scenarioMean` and `Optimization.scenarioExpectation`. -/
theorem scenarioMean_eq_scenarioExpectation {S : ℕ} (Pr ξ : Fin S → ℝ) :
    scenarioMean Pr ξ = Optimization.scenarioExpectation Pr ξ := by
  simp [scenarioMean_def, Optimization.scenarioExpectation_apply, smul_eq_mul]

/-- The scenario mean of the zero scenario vector is `0`. -/
@[simp, grind =] theorem scenarioMean_zero {S : ℕ} (Pr : Fin S → ℝ) :
    scenarioMean Pr 0 = 0 := by
  simp [scenarioMean_def]

/-- Under probability weights `Optimization.IsProbWeights Pr`, the scenario mean of a constant `c`
equals `c`. -/
theorem scenarioMean_const {S : ℕ} {Pr : Fin S → ℝ} (hPr : Optimization.IsProbWeights Pr) (c : ℝ) :
    scenarioMean Pr (fun _ ↦ c) = c := by
  rw [scenarioMean_def, ← Finset.sum_mul, hPr.sum_eq_one, one_mul]

/-- Additivity of `scenarioMean` in the scenario cost vector. -/
theorem scenarioMean_add {S : ℕ} (Pr ξ₁ ξ₂ : Fin S → ℝ) :
    scenarioMean Pr (ξ₁ + ξ₂) = scenarioMean Pr ξ₁ + scenarioMean Pr ξ₂ := by
  simp only [scenarioMean_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Pointwise additivity of `scenarioMean`. -/
theorem scenarioMean_add_fun {S : ℕ} (Pr ξ₁ ξ₂ : Fin S → ℝ) :
    scenarioMean Pr (fun s ↦ ξ₁ s + ξ₂ s) = scenarioMean Pr ξ₁ + scenarioMean Pr ξ₂ :=
  scenarioMean_add Pr ξ₁ ξ₂

/-- Homogeneity of `scenarioMean` under scalar multiplication of the scenario cost vector. -/
theorem scenarioMean_smul {S : ℕ} (Pr : Fin S → ℝ) (a : ℝ) (ξ : Fin S → ℝ) :
    scenarioMean Pr (a • ξ) = a * scenarioMean Pr ξ := by
  simp only [scenarioMean_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- Pointwise scalar homogeneity of `scenarioMean`. -/
theorem scenarioMean_const_mul {S : ℕ} (Pr : Fin S → ℝ) (a : ℝ) (ξ : Fin S → ℝ) :
    scenarioMean Pr (fun s ↦ a * ξ s) = a * scenarioMean Pr ξ :=
  scenarioMean_smul Pr a ξ

/-- Translation equivariance of `scenarioMean` under probability weights. -/
theorem scenarioMean_add_const {S : ℕ} {Pr : Fin S → ℝ} (hPr : Optimization.IsProbWeights Pr)
    (ξ : Fin S → ℝ) (c : ℝ) :
    scenarioMean Pr (fun s ↦ ξ s + c) = scenarioMean Pr ξ + c := by
  rw [scenarioMean_add_fun, scenarioMean_const hPr]

/-- Monotonicity of `scenarioMean` under nonnegative weights and scenario-wise ordering. -/
theorem scenarioMean_mono {S : ℕ} {Pr ξ₁ ξ₂ : Fin S → ℝ}
    (hPr : ∀ s, 0 ≤ Pr s) (hLe : ∀ s, ξ₁ s ≤ ξ₂ s) :
    scenarioMean Pr ξ₁ ≤ scenarioMean Pr ξ₂ :=
  Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hLe s) (hPr s)

/-- Centered first-moment identity: under probability weights `Optimization.IsProbWeights Pr`,
the weighted sum of signed deviations `ξ s - scenarioMean Pr ξ` vanishes. -/
theorem sum_prob_mul_sub_scenarioMean_eq_zero {S : ℕ} {Pr : Fin S → ℝ}
    (hPr : Optimization.IsProbWeights Pr) (ξ : Fin S → ℝ) :
    ∑ s, Pr s * (ξ s - scenarioMean Pr ξ) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hPr.sum_eq_one, one_mul,
    scenarioMean_def, sub_self]

/-- Quadratic solution-robustness objective combining expected cost and `lam`-weighted variance
around the scenario mean. -/
def quadSolRobust {S : ℕ} (Pr : Fin S → ℝ) (lam : ℝ) (ξ : Fin S → ℝ) : ℝ :=
  ∑ s, Pr s * ξ s + lam * ∑ s, Pr s * (ξ s - ∑ s', Pr s' * ξ s') ^ 2

lemma quadSolRobust_def {S : ℕ} (Pr : Fin S → ℝ) (lam : ℝ) (ξ : Fin S → ℝ) :
    quadSolRobust Pr lam ξ =
      ∑ s, Pr s * ξ s + lam * ∑ s, Pr s * (ξ s - ∑ s', Pr s' * ξ s') ^ 2 := by rfl

lemma quadSolRobust_eq_scenarioMean {S : ℕ} (Pr : Fin S → ℝ) (lam : ℝ) (ξ : Fin S → ℝ) :
    quadSolRobust Pr lam ξ =
      scenarioMean Pr ξ + lam * ∑ s, Pr s * (ξ s - scenarioMean Pr ξ) ^ 2 := by rfl

/-- At `lam = 0`, `quadSolRobust` collapses to the weighted scenario mean. -/
@[simp, grind =] theorem quadSolRobust_zero_lam {S : ℕ} (Pr ξ : Fin S → ℝ) :
    quadSolRobust Pr 0 ξ = scenarioMean Pr ξ := by
  simp [quadSolRobust_eq_scenarioMean]

/-- Under probability weights, `quadSolRobust` of a constant scenario vector `fun _ ↦ c` equals
`c`. -/
theorem quadSolRobust_const {S : ℕ} {Pr : Fin S → ℝ} (hPr : Optimization.IsProbWeights Pr)
    (lam c : ℝ) :
    quadSolRobust Pr lam (fun _ ↦ c) = c := by
  rw [quadSolRobust_eq_scenarioMean, scenarioMean_const hPr]
  simp

/-- Translation equivariance of `quadSolRobust` under probability weights. -/
theorem quadSolRobust_add_const {S : ℕ} {Pr : Fin S → ℝ} (hPr : Optimization.IsProbWeights Pr)
    (lam : ℝ) (ξ : Fin S → ℝ) (c : ℝ) :
    quadSolRobust Pr lam (fun s ↦ ξ s + c) = quadSolRobust Pr lam ξ + c := by
  rw [quadSolRobust_eq_scenarioMean, quadSolRobust_eq_scenarioMean, scenarioMean_add_const hPr]
  have hDev : ∀ s, (ξ s + c - (scenarioMean Pr ξ + c)) ^ 2 = (ξ s - scenarioMean Pr ξ) ^ 2 := by
    intro s; ring
  simp only [hDev]
  ring

/-- For nonnegative weights and `0 ≤ lam`, `quadSolRobust` bounds `scenarioMean` from above. -/
theorem scenarioMean_le_quadSolRobust {S : ℕ} {Pr : Fin S → ℝ} {lam : ℝ} (ξ : Fin S → ℝ)
    (hPr : ∀ s, 0 ≤ Pr s) (hLam : 0 ≤ lam) :
    scenarioMean Pr ξ ≤ quadSolRobust Pr lam ξ := by
  rw [quadSolRobust_eq_scenarioMean]
  have hVar : 0 ≤ ∑ s, Pr s * (ξ s - scenarioMean Pr ξ) ^ 2 :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (hPr s) (sq_nonneg _)
  linarith [mul_nonneg hLam hVar]

/-- Monotonicity of `quadSolRobust` in the variance penalty `lam` when `Pr` is nonnegative. -/
theorem quadSolRobust_mono_lam {S : ℕ} {Pr : Fin S → ℝ} {lam₁ lam₂ : ℝ} (ξ : Fin S → ℝ)
    (hPr : ∀ s, 0 ≤ Pr s) (hLam : lam₁ ≤ lam₂) :
    quadSolRobust Pr lam₁ ξ ≤ quadSolRobust Pr lam₂ ξ := by
  rw [quadSolRobust_eq_scenarioMean, quadSolRobust_eq_scenarioMean]
  have hVar : 0 ≤ ∑ s, Pr s * (ξ s - scenarioMean Pr ξ) ^ 2 :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (hPr s) (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_right hLam hVar]

/-- Global convexity of `quadSolRobust Pr lam` on `Set.univ` when `Pr` and `lam` are
nonnegative. -/
theorem convexOn_quadSolRobust {S : ℕ} {Pr : Fin S → ℝ} {lam : ℝ}
    (hPr : ∀ s, 0 ≤ Pr s) (hLam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (quadSolRobust Pr lam) := by
  refine ⟨convex_univ, fun ξ₁ _ ξ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, quadSolRobust_eq_scenarioMean]
  have hMean : scenarioMean Pr (a • ξ₁ + b • ξ₂) =
      a * scenarioMean Pr ξ₁ + b * scenarioMean Pr ξ₂ := by
    rw [scenarioMean_add, scenarioMean_smul, scenarioMean_smul]
  have hTerm : ∀ s, ((a • ξ₁ + b • ξ₂) s - scenarioMean Pr (a • ξ₁ + b • ξ₂)) ^ 2 ≤
      a * (ξ₁ s - scenarioMean Pr ξ₁) ^ 2 + b * (ξ₂ s - scenarioMean Pr ξ₂) ^ 2 := by
    intro s
    rw [hMean, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    set u := ξ₁ s - scenarioMean Pr ξ₁
    set v := ξ₂ s - scenarioMean Pr ξ₂
    have hLin : a * ξ₁ s + b * ξ₂ s - (a * scenarioMean Pr ξ₁ + b * scenarioMean Pr ξ₂) =
        a * u + b * v := by
      dsimp [u, v]; ring
    rw [hLin]
    have hDiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
      rw [← one_mul (a * u ^ 2 + b * v ^ 2), ← hab]
      ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (u - v)]
  have hVar : ∑ s, Pr s * ((a • ξ₁ + b • ξ₂) s - scenarioMean Pr (a • ξ₁ + b • ξ₂)) ^ 2 ≤
      a * ∑ s, Pr s * (ξ₁ s - scenarioMean Pr ξ₁) ^ 2 +
        b * ∑ s, Pr s * (ξ₂ s - scenarioMean Pr ξ₂) ^ 2 := by
    calc
      ∑ s, Pr s * ((a • ξ₁ + b • ξ₂) s - scenarioMean Pr (a • ξ₁ + b • ξ₂)) ^ 2
          ≤ ∑ s, Pr s * (a * (ξ₁ s - scenarioMean Pr ξ₁) ^ 2 +
              b * (ξ₂ s - scenarioMean Pr ξ₂) ^ 2) :=
            Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hTerm s) (hPr s)
      _ = a * ∑ s, Pr s * (ξ₁ s - scenarioMean Pr ξ₁) ^ 2 +
            b * ∑ s, Pr s * (ξ₂ s - scenarioMean Pr ξ₂) ^ 2 := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          refine congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun s _ ↦ by ring)
            (Finset.sum_congr rfl fun s _ ↦ by ring)
  rw [hMean] at hVar ⊢
  linarith [mul_le_mul_of_nonneg_left hVar hLam]

/-- Modulus (mean absolute deviation) solution-robustness objective combining expected cost and
`lam`-weighted expected absolute deviation from the scenario mean. -/
def absSolRobust {S : ℕ} (Pr : Fin S → ℝ) (lam : ℝ) (ξ : Fin S → ℝ) : ℝ :=
  ∑ s, Pr s * ξ s + lam * ∑ s, Pr s * |ξ s - ∑ s', Pr s' * ξ s'|

lemma absSolRobust_def {S : ℕ} (Pr : Fin S → ℝ) (lam : ℝ) (ξ : Fin S → ℝ) :
    absSolRobust Pr lam ξ =
      ∑ s, Pr s * ξ s + lam * ∑ s, Pr s * |ξ s - ∑ s', Pr s' * ξ s'| := by rfl

lemma absSolRobust_eq_scenarioMean {S : ℕ} (Pr : Fin S → ℝ) (lam : ℝ) (ξ : Fin S → ℝ) :
    absSolRobust Pr lam ξ =
      scenarioMean Pr ξ + lam * ∑ s, Pr s * |ξ s - scenarioMean Pr ξ| := by rfl

/-- At `lam = 0`, `absSolRobust` collapses to the weighted scenario mean. -/
@[simp, grind =] theorem absSolRobust_zero_lam {S : ℕ} (Pr ξ : Fin S → ℝ) :
    absSolRobust Pr 0 ξ = scenarioMean Pr ξ := by
  simp [absSolRobust_eq_scenarioMean]

/-- Under probability weights, `absSolRobust` of a constant scenario vector `fun _ ↦ c` equals
`c`. -/
theorem absSolRobust_const {S : ℕ} {Pr : Fin S → ℝ} (hPr : Optimization.IsProbWeights Pr)
    (lam c : ℝ) :
    absSolRobust Pr lam (fun _ ↦ c) = c := by
  rw [absSolRobust_eq_scenarioMean, scenarioMean_const hPr]
  simp

/-- Translation equivariance of `absSolRobust` under probability weights. -/
theorem absSolRobust_add_const {S : ℕ} {Pr : Fin S → ℝ} (hPr : Optimization.IsProbWeights Pr)
    (lam : ℝ) (ξ : Fin S → ℝ) (c : ℝ) :
    absSolRobust Pr lam (fun s ↦ ξ s + c) = absSolRobust Pr lam ξ + c := by
  rw [absSolRobust_eq_scenarioMean, absSolRobust_eq_scenarioMean, scenarioMean_add_const hPr]
  have hDev : ∀ s, |ξ s + c - (scenarioMean Pr ξ + c)| = |ξ s - scenarioMean Pr ξ| := by
    intro s; ring_nf
  simp only [hDev]
  ring

/-- For nonnegative weights and `0 ≤ lam`, `absSolRobust` bounds `scenarioMean` from above. -/
theorem scenarioMean_le_absSolRobust {S : ℕ} {Pr : Fin S → ℝ} {lam : ℝ} (ξ : Fin S → ℝ)
    (hPr : ∀ s, 0 ≤ Pr s) (hLam : 0 ≤ lam) :
    scenarioMean Pr ξ ≤ absSolRobust Pr lam ξ := by
  rw [absSolRobust_eq_scenarioMean]
  have hMad : 0 ≤ ∑ s, Pr s * |ξ s - scenarioMean Pr ξ| :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (hPr s) (abs_nonneg _)
  linarith [mul_nonneg hLam hMad]

/-- Monotonicity of `absSolRobust` in the deviation penalty `lam` when `Pr` is nonnegative. -/
theorem absSolRobust_mono_lam {S : ℕ} {Pr : Fin S → ℝ} {lam₁ lam₂ : ℝ} (ξ : Fin S → ℝ)
    (hPr : ∀ s, 0 ≤ Pr s) (hLam : lam₁ ≤ lam₂) :
    absSolRobust Pr lam₁ ξ ≤ absSolRobust Pr lam₂ ξ := by
  rw [absSolRobust_eq_scenarioMean, absSolRobust_eq_scenarioMean]
  have hMad : 0 ≤ ∑ s, Pr s * |ξ s - scenarioMean Pr ξ| :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (hPr s) (abs_nonneg _)
  linarith [mul_le_mul_of_nonneg_right hLam hMad]

/-- Jensen variance-versus-MAD inequality: under probability weights, the squared weighted mean
absolute deviation is at most the weighted variance. -/
theorem sq_mad_le_variance {S : ℕ} {Pr : Fin S → ℝ} (hPr : Optimization.IsProbWeights Pr)
    (ξ : Fin S → ℝ) :
    (∑ s, Pr s * |ξ s - scenarioMean Pr ξ|) ^ 2 ≤
      ∑ s, Pr s * (ξ s - scenarioMean Pr ξ) ^ 2 := by
  have hSqConv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hDiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
      rw [← one_mul (a * u ^ 2 + b * v ^ 2), ← hab]
      ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (u - v)]
  have hJensen := Optimization.finite_jensen_scenarioExpectation hSqConv hPr
    (ξ := fun s ↦ |ξ s - scenarioMean Pr ξ|) (fun _ ↦ trivial)
  simp only [Optimization.scenarioExpectation_apply, smul_eq_mul, sq_abs] at hJensen
  exact hJensen

/-- Global convexity of `absSolRobust Pr lam` on `Set.univ` when `Pr` and `lam` are
nonnegative. -/
theorem convexOn_absSolRobust {S : ℕ} {Pr : Fin S → ℝ} {lam : ℝ}
    (hPr : ∀ s, 0 ≤ Pr s) (hLam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (absSolRobust Pr lam) := by
  refine ⟨convex_univ, fun ξ₁ _ ξ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, absSolRobust_eq_scenarioMean]
  have hMean : scenarioMean Pr (a • ξ₁ + b • ξ₂) =
      a * scenarioMean Pr ξ₁ + b * scenarioMean Pr ξ₂ := by
    rw [scenarioMean_add, scenarioMean_smul, scenarioMean_smul]
  have hTerm : ∀ s, |(a • ξ₁ + b • ξ₂) s - scenarioMean Pr (a • ξ₁ + b • ξ₂)| ≤
      a * |ξ₁ s - scenarioMean Pr ξ₁| + b * |ξ₂ s - scenarioMean Pr ξ₂| := by
    intro s
    rw [hMean, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hLin : a * ξ₁ s + b * ξ₂ s - (a * scenarioMean Pr ξ₁ + b * scenarioMean Pr ξ₂) =
        a * (ξ₁ s - scenarioMean Pr ξ₁) + b * (ξ₂ s - scenarioMean Pr ξ₂) := by
      ring
    rw [hLin]
    calc
      |a * (ξ₁ s - scenarioMean Pr ξ₁) + b * (ξ₂ s - scenarioMean Pr ξ₂)|
          ≤ |a * (ξ₁ s - scenarioMean Pr ξ₁)| + |b * (ξ₂ s - scenarioMean Pr ξ₂)| :=
            abs_add_le _ _
      _ = a * |ξ₁ s - scenarioMean Pr ξ₁| + b * |ξ₂ s - scenarioMean Pr ξ₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hMad : ∑ s, Pr s * |(a • ξ₁ + b • ξ₂) s - scenarioMean Pr (a • ξ₁ + b • ξ₂)| ≤
      a * ∑ s, Pr s * |ξ₁ s - scenarioMean Pr ξ₁| +
        b * ∑ s, Pr s * |ξ₂ s - scenarioMean Pr ξ₂| := by
    calc
      ∑ s, Pr s * |(a • ξ₁ + b • ξ₂) s - scenarioMean Pr (a • ξ₁ + b • ξ₂)|
          ≤ ∑ s, Pr s * (a * |ξ₁ s - scenarioMean Pr ξ₁| +
              b * |ξ₂ s - scenarioMean Pr ξ₂|) :=
            Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hTerm s) (hPr s)
      _ = a * ∑ s, Pr s * |ξ₁ s - scenarioMean Pr ξ₁| +
            b * ∑ s, Pr s * |ξ₂ s - scenarioMean Pr ξ₂| := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          refine congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun s _ ↦ by ring)
            (Finset.sum_congr rfl fun s _ ↦ by ring)
  rw [hMean] at hMad ⊢
  linarith [mul_le_mul_of_nonneg_left hMad hLam]

end SolutionRobustness

/-! ### 4. Yu–Li linearization, general robust objective, and comparative statics -/

section YuLiLinearization

/-- Yu–Li linearized expected deviation functional
`∑ s, Pr s * ((ξ s - ∑ s', Pr s' * ξ s') + 2 * θ s)`. -/
def linDeviation {S : ℕ} (Pr ξ θ : Fin S → ℝ) : ℝ :=
  ∑ s, Pr s * ((ξ s - ∑ s', Pr s' * ξ s') + 2 * θ s)

lemma linDeviation_def {S : ℕ} (Pr ξ θ : Fin S → ℝ) :
    linDeviation Pr ξ θ = ∑ s, Pr s * ((ξ s - ∑ s', Pr s' * ξ s') + 2 * θ s) := by rfl

lemma linDeviation_eq_scenarioMean {S : ℕ} (Pr ξ θ : Fin S → ℝ) :
    linDeviation Pr ξ θ = ∑ s, Pr s * ((ξ s - scenarioMean Pr ξ) + 2 * θ s) := by rfl

/-- Yu–Li linearized solution-robustness objective `∑ s, Pr s * ξ s + lam * linDeviation Pr ξ θ`. -/
def linSolRobust {S : ℕ} (Pr : Fin S → ℝ) (lam : ℝ) (ξ θ : Fin S → ℝ) : ℝ :=
  ∑ s, Pr s * ξ s + lam * linDeviation Pr ξ θ

lemma linSolRobust_def {S : ℕ} (Pr : Fin S → ℝ) (lam : ℝ) (ξ θ : Fin S → ℝ) :
    linSolRobust Pr lam ξ θ = ∑ s, Pr s * ξ s + lam * linDeviation Pr ξ θ := by rfl

lemma linSolRobust_eq_scenarioMean {S : ℕ} (Pr : Fin S → ℝ) (lam : ℝ) (ξ θ : Fin S → ℝ) :
    linSolRobust Pr lam ξ θ = scenarioMean Pr ξ + lam * linDeviation Pr ξ θ := by rfl

/-- At `lam = 0`, `linSolRobust` collapses to the weighted scenario mean. -/
@[simp, grind =] theorem linSolRobust_zero_lam {S : ℕ} (Pr ξ θ : Fin S → ℝ) :
    linSolRobust Pr 0 ξ θ = scenarioMean Pr ξ := by
  simp [linSolRobust_eq_scenarioMean]

/-- Auxiliary feasibility predicate for the Yu–Li deviation linearization:
`(ξ s - ∑ s', Pr s' * ξ s') + θ s ≥ 0` and `θ s ≥ 0` for every scenario `s`. -/
def IsYuLiAux {S : ℕ} (Pr ξ θ : Fin S → ℝ) : Prop :=
  (∀ s, 0 ≤ (ξ s - ∑ s', Pr s' * ξ s') + θ s) ∧ (∀ s, 0 ≤ θ s)

lemma isYuLiAux_def {S : ℕ} (Pr ξ θ : Fin S → ℝ) :
    IsYuLiAux Pr ξ θ =
      ((∀ s, 0 ≤ (ξ s - ∑ s', Pr s' * ξ s') + θ s) ∧ (∀ s, 0 ≤ θ s)) := by rfl

@[grind =] lemma isYuLiAux_iff {S : ℕ} {Pr ξ θ : Fin S → ℝ} :
    IsYuLiAux Pr ξ θ ↔
      (∀ s, 0 ≤ (ξ s - ∑ s', Pr s' * ξ s') + θ s) ∧ (∀ s, 0 ≤ θ s) :=
  Iff.rfl

/-- Lower bound on `(ξ s - scenarioMean Pr ξ) + θ s` extracted from `IsYuLiAux`. -/
theorem IsYuLiAux.dev_add_nonneg {S : ℕ} {Pr ξ θ : Fin S → ℝ}
    (h : IsYuLiAux Pr ξ θ) (s : Fin S) :
    0 ≤ (ξ s - scenarioMean Pr ξ) + θ s :=
  h.1 s

/-- Nonnegativity of `θ s` extracted from `IsYuLiAux`. -/
theorem IsYuLiAux.theta_nonneg {S : ℕ} {Pr ξ θ : Fin S → ℝ}
    (h : IsYuLiAux Pr ξ θ) (s : Fin S) :
    0 ≤ θ s :=
  h.2 s

/-- Optimal Yu–Li auxiliary variable `max 0 ((∑ s', Pr s' * ξ s') - ξ s)` capturing the
downside shortfall below the scenario mean. -/
def yuLiOptTheta {S : ℕ} (Pr ξ : Fin S → ℝ) (s : Fin S) : ℝ :=
  max 0 ((∑ s', Pr s' * ξ s') - ξ s)

lemma yuLiOptTheta_def {S : ℕ} (Pr ξ : Fin S → ℝ) (s : Fin S) :
    yuLiOptTheta Pr ξ s = max 0 ((∑ s', Pr s' * ξ s') - ξ s) := by rfl

lemma yuLiOptTheta_eq_scenarioMean {S : ℕ} (Pr ξ : Fin S → ℝ) (s : Fin S) :
    yuLiOptTheta Pr ξ s = max 0 (scenarioMean Pr ξ - ξ s) := by rfl

/-- The optimal Yu–Li auxiliary variable `yuLiOptTheta Pr ξ s` is nonnegative. -/
theorem yuLiOptTheta_nonneg {S : ℕ} (Pr ξ : Fin S → ℝ) (s : Fin S) :
    0 ≤ yuLiOptTheta Pr ξ s :=
  le_max_left 0 _

/-- General linearized robust objective combining `linSolRobust Pr lam ξ θ` with the
`omega`-weighted expected scenario infeasibility penalty `omega * ∑ s, Pr s * δ s`. -/
def generalRobustObj {S : ℕ} (Pr : Fin S → ℝ) (lam omega : ℝ)
    (ξ θ δ : Fin S → ℝ) : ℝ :=
  linSolRobust Pr lam ξ θ + omega * ∑ s, Pr s * δ s

lemma generalRobustObj_def {S : ℕ} (Pr : Fin S → ℝ) (lam omega : ℝ) (ξ θ δ : Fin S → ℝ) :
    generalRobustObj Pr lam omega ξ θ δ =
      linSolRobust Pr lam ξ θ + omega * ∑ s, Pr s * δ s := by rfl

/-- At `omega = 0`, `generalRobustObj` collapses to `linSolRobust`. -/
@[simp, grind =] theorem generalRobustObj_zero_omega {S : ℕ} (Pr : Fin S → ℝ) (lam : ℝ)
    (ξ θ δ : Fin S → ℝ) :
    generalRobustObj Pr lam 0 ξ θ δ = linSolRobust Pr lam ξ θ := by
  simp [generalRobustObj_def]

/-- Pointwise Yu–Li inequality: if `0 ≤ u + θ` and `0 ≤ θ`, then `|u| ≤ u + 2 * θ`. -/
theorem abs_le_add_two_mul_of_nonneg {u θ : ℝ} (h1 : 0 ≤ u + θ) (h2 : 0 ≤ θ) :
    |u| ≤ u + 2 * θ :=
  abs_le.mpr ⟨by linarith, by linarith⟩

/-- Exact pointwise representation of `|u|` by `u + 2 * max 0 (-u)`. -/
theorem add_two_mul_max_neg_eq_abs (u : ℝ) :
    u + 2 * max 0 (-u) = |u| := by
  rcases le_total u 0 with hu | hu
  · rw [abs_of_nonpos hu, max_eq_right (neg_nonneg.mpr hu)]
    ring
  · rw [abs_of_nonneg hu, max_eq_left (neg_nonpos.mpr hu)]
    ring

/-- Pointwise equality characterization for the Yu–Li linearization: under `0 ≤ u + θ` and
`0 ≤ θ`, equality `u + 2 * θ = |u|` holds if and only if `θ = max 0 (-u)`. -/
theorem add_two_mul_eq_abs_iff {u θ : ℝ} (h1 : 0 ≤ u + θ) (h2 : 0 ≤ θ) :
    u + 2 * θ = |u| ↔ θ = max 0 (-u) := by
  constructor
  · intro hEq
    refine le_antisymm ?_ (max_le h2 (by linarith))
    rcases le_total u 0 with hu | hu
    · rw [abs_of_nonpos hu] at hEq
      exact le_max_of_le_right (by linarith)
    · rw [abs_of_nonneg hu] at hEq
      exact le_max_of_le_left (by linarith)
  · rintro rfl
    exact add_two_mul_max_neg_eq_abs u

/-- The downside auxiliary choice `yuLiOptTheta Pr ξ` always satisfies `IsYuLiAux Pr ξ`. -/
theorem isYuLiAux_yuLiOptTheta {S : ℕ} (Pr ξ : Fin S → ℝ) :
    IsYuLiAux Pr ξ (yuLiOptTheta Pr ξ) := by
  refine ⟨fun s ↦ ?_, fun s ↦ yuLiOptTheta_nonneg Pr ξ s⟩
  have hLe := le_max_right (0 : ℝ) ((∑ s', Pr s' * ξ s') - ξ s)
  rw [yuLiOptTheta_def]
  linarith

/-- Weighted mean absolute deviation is bounded above by `linDeviation` for every feasible
`IsYuLiAux Pr ξ θ` when weights `Pr` are nonnegative. -/
theorem abs_mad_le_linDeviation {S : ℕ} {Pr ξ θ : Fin S → ℝ}
    (hPr : ∀ s, 0 ≤ Pr s) (hAux : IsYuLiAux Pr ξ θ) :
    ∑ s, Pr s * |ξ s - scenarioMean Pr ξ| ≤ linDeviation Pr ξ θ := by
  rw [linDeviation_eq_scenarioMean]
  refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hPr s)
  exact abs_le_add_two_mul_of_nonneg (hAux.dev_add_nonneg s) (hAux.theta_nonneg s)

/-- Nonnegativity of `linDeviation Pr ξ θ` when `Pr` is nonnegative and `IsYuLiAux Pr ξ θ`. -/
theorem linDeviation_nonneg {S : ℕ} {Pr ξ θ : Fin S → ℝ}
    (hPr : ∀ s, 0 ≤ Pr s) (hAux : IsYuLiAux Pr ξ θ) :
    0 ≤ linDeviation Pr ξ θ := by
  have hMad : 0 ≤ ∑ s, Pr s * |ξ s - scenarioMean Pr ξ| :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (hPr s) (abs_nonneg _)
  exact le_trans hMad (abs_mad_le_linDeviation hPr hAux)

/-- Exactness of `linDeviation` at `yuLiOptTheta`: it equals the weighted mean absolute
deviation. -/
theorem linDeviation_yuLiOptTheta {S : ℕ} (Pr ξ : Fin S → ℝ) :
    linDeviation Pr ξ (yuLiOptTheta Pr ξ) = ∑ s, Pr s * |ξ s - scenarioMean Pr ξ| := by
  rw [linDeviation_eq_scenarioMean]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hSub : scenarioMean Pr ξ - ξ s = -(ξ s - scenarioMean Pr ξ) := by ring
  rw [yuLiOptTheta_eq_scenarioMean, hSub, add_two_mul_max_neg_eq_abs]

/-- Linearized Yu–Li objective upper-bounds `absSolRobust` for every feasible `IsYuLiAux` when
`Pr` and `lam` are nonnegative. -/
theorem absSolRobust_le_linSolRobust {S : ℕ} {Pr : Fin S → ℝ} {lam : ℝ} {ξ θ : Fin S → ℝ}
    (hPr : ∀ s, 0 ≤ Pr s) (hLam : 0 ≤ lam) (hAux : IsYuLiAux Pr ξ θ) :
    absSolRobust Pr lam ξ ≤ linSolRobust Pr lam ξ θ := by
  rw [absSolRobust_eq_scenarioMean, linSolRobust_eq_scenarioMean]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (abs_mad_le_linDeviation hPr hAux) hLam) _

/-- Exactness of `linSolRobust` at `yuLiOptTheta`: it equals `absSolRobust Pr lam ξ`. -/
theorem linSolRobust_yuLiOptTheta {S : ℕ} (Pr : Fin S → ℝ) (lam : ℝ) (ξ : Fin S → ℝ) :
    linSolRobust Pr lam ξ (yuLiOptTheta Pr ξ) = absSolRobust Pr lam ξ := by
  rw [linSolRobust_eq_scenarioMean, absSolRobust_eq_scenarioMean, linDeviation_yuLiOptTheta]

/-- Exact characterization of Yu–Li optimality: for nonnegative `Pr`, positive `lam`, and
feasible `IsYuLiAux Pr ξ θ`, `linSolRobust Pr lam ξ θ = absSolRobust Pr lam ξ` holds if and only
if `θ s = yuLiOptTheta Pr ξ s` for every scenario `s` with positive weight `0 < Pr s`. -/
theorem linSolRobust_eq_absSolRobust_iff {S : ℕ} {Pr : Fin S → ℝ} {lam : ℝ} {ξ θ : Fin S → ℝ}
    (hPr : ∀ s, 0 ≤ Pr s) (hLam : 0 < lam) (hAux : IsYuLiAux Pr ξ θ) :
    linSolRobust Pr lam ξ θ = absSolRobust Pr lam ξ ↔
      ∀ s, 0 < Pr s → θ s = yuLiOptTheta Pr ξ s := by
  rw [linSolRobust_eq_scenarioMean, absSolRobust_eq_scenarioMean, add_left_cancel_iff,
    mul_left_cancel_iff_of_pos hLam, linDeviation_eq_scenarioMean, ← sub_eq_zero,
    ← Finset.sum_sub_distrib]
  have hDiff : (∑ s : Fin S,
      (Pr s * ((ξ s - scenarioMean Pr ξ) + 2 * θ s) - Pr s * |ξ s - scenarioMean Pr ξ|)) =
      ∑ s : Fin S, Pr s * (((ξ s - scenarioMean Pr ξ) + 2 * θ s) - |ξ s - scenarioMean Pr ξ|) :=
    Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hDiff, Finset.sum_eq_zero_iff_of_nonneg]
  · simp only [Finset.mem_univ, forall_true_left, mul_eq_zero, sub_eq_zero]
    constructor
    · intro h s hPos
      rcases h s with hZero | hEq
      · exact absurd hZero hPos.ne'
      · have hSub : -(ξ s - scenarioMean Pr ξ) = scenarioMean Pr ξ - ξ s := by ring
        rw [yuLiOptTheta_eq_scenarioMean, ← hSub]
        exact (add_two_mul_eq_abs_iff (hAux.dev_add_nonneg s) (hAux.theta_nonneg s)).mp hEq
    · intro h s
      rcases lt_or_eq_of_le (hPr s) with hPos | hZero
      · right
        have hSub : -(ξ s - scenarioMean Pr ξ) = scenarioMean Pr ξ - ξ s := by ring
        have hEq := h s hPos
        rw [yuLiOptTheta_eq_scenarioMean, ← hSub] at hEq
        exact (add_two_mul_eq_abs_iff (hAux.dev_add_nonneg s) (hAux.theta_nonneg s)).mpr hEq
      · exact Or.inl hZero.symm
  · intro s _
    exact mul_nonneg (hPr s) (sub_nonneg.mpr
      (abs_le_add_two_mul_of_nonneg (hAux.dev_add_nonneg s) (hAux.theta_nonneg s)))

/-- Downside semideviation identity: under probability weights `Optimization.IsProbWeights Pr`,
`absSolRobust Pr lam ξ` equals `scenarioMean Pr ξ + 2 * lam * ∑ s, Pr s * yuLiOptTheta Pr ξ s`. -/
theorem absSolRobust_eq_mean_add_two_downside {S : ℕ} {Pr : Fin S → ℝ}
    (hPr : Optimization.IsProbWeights Pr) (lam : ℝ) (ξ : Fin S → ℝ) :
    absSolRobust Pr lam ξ =
      scenarioMean Pr ξ + 2 * lam * ∑ s, Pr s * yuLiOptTheta Pr ξ s := by
  rw [← linSolRobust_yuLiOptTheta, linSolRobust_eq_scenarioMean, linDeviation_eq_scenarioMean]
  have hSplit : ∑ s, Pr s * ((ξ s - scenarioMean Pr ξ) + 2 * yuLiOptTheta Pr ξ s) =
      (∑ s, Pr s * (ξ s - scenarioMean Pr ξ)) + 2 * ∑ s, Pr s * yuLiOptTheta Pr ξ s := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hSplit, sum_prob_mul_sub_scenarioMean_eq_zero hPr, zero_add]
  ring

/-- At `yuLiOptTheta`, `generalRobustObj` equals `absSolRobust` plus the `omega`-weighted
expected infeasibility slack. -/
theorem generalRobustObj_yuLiOptTheta {S : ℕ} (Pr : Fin S → ℝ) (lam omega : ℝ)
    (ξ δ : Fin S → ℝ) :
    generalRobustObj Pr lam omega ξ (yuLiOptTheta Pr ξ) δ =
      absSolRobust Pr lam ξ + omega * ∑ s, Pr s * δ s := by
  rw [generalRobustObj_def, linSolRobust_yuLiOptTheta]

/-- General robust objective lower bound for every feasible `IsYuLiAux Pr ξ θ` when `Pr` and
`lam` are nonnegative. -/
theorem absSolRobust_add_slack_le_generalRobustObj {S : ℕ} {Pr : Fin S → ℝ} {lam omega : ℝ}
    {ξ θ δ : Fin S → ℝ} (hPr : ∀ s, 0 ≤ Pr s) (hLam : 0 ≤ lam) (hAux : IsYuLiAux Pr ξ θ) :
    absSolRobust Pr lam ξ + omega * ∑ s, Pr s * δ s ≤
      generalRobustObj Pr lam omega ξ θ δ :=
  add_le_add (absSolRobust_le_linSolRobust hPr hLam hAux) le_rfl

/-- Monotonicity of `generalRobustObj` in `lam` for nonnegative `Pr` and `IsYuLiAux Pr ξ θ`. -/
theorem generalRobustObj_mono_lam {S : ℕ} {Pr : Fin S → ℝ} {lam₁ lam₂ omega : ℝ}
    {ξ θ δ : Fin S → ℝ} (hPr : ∀ s, 0 ≤ Pr s) (hAux : IsYuLiAux Pr ξ θ)
    (hLam : lam₁ ≤ lam₂) :
    generalRobustObj Pr lam₁ omega ξ θ δ ≤ generalRobustObj Pr lam₂ omega ξ θ δ := by
  rw [generalRobustObj_def, generalRobustObj_def, linSolRobust_eq_scenarioMean,
    linSolRobust_eq_scenarioMean]
  have hDev := linDeviation_nonneg hPr hAux
  linarith [mul_le_mul_of_nonneg_right hLam hDev]

/-- Monotonicity of `generalRobustObj` in `omega` when `Pr` and `δ` are nonnegative. -/
theorem generalRobustObj_mono_omega {S : ℕ} {Pr : Fin S → ℝ} {lam omega₁ omega₂ : ℝ}
    {ξ θ δ : Fin S → ℝ} (hPr : ∀ s, 0 ≤ Pr s) (hDelta : ∀ s, 0 ≤ δ s)
    (hOmega : omega₁ ≤ omega₂) :
    generalRobustObj Pr lam omega₁ ξ θ δ ≤ generalRobustObj Pr lam omega₂ ξ θ δ := by
  rw [generalRobustObj_def, generalRobustObj_def]
  have hSlack : 0 ≤ ∑ s, Pr s * δ s :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (hPr s) (hDelta s)
  linarith [mul_le_mul_of_nonneg_right hOmega hSlack]

/-- General comparative statics: increasing a penalty weight `w₁ ≤ w₂` cannot decrease the
optimal penalized objective value when the penalty `g u₂` is nonnegative on `F`. -/
theorem penalized_opt_mono {U : Type*} {f g : U → ℝ} {F : Set U} {u₁ u₂ : U} {w₁ w₂ : ℝ}
    (hMin₁ : IsMinOn (fun u ↦ f u + w₁ * g u) F u₁)
    (hu₂ : u₂ ∈ F) (hg₂ : 0 ≤ g u₂) (hw : w₁ ≤ w₂) :
    f u₁ + w₁ * g u₁ ≤ f u₂ + w₂ * g u₂ := by
  have h1 := isMinOn_iff.mp hMin₁ u₂ hu₂
  have h2 : w₁ * g u₂ ≤ w₂ * g u₂ := mul_le_mul_of_nonneg_right hw hg₂
  linarith

/-- General comparative statics: strictly increasing the penalty weight `w₁ < w₂` makes the
optimal penalty term `g` antitone (`g u₂ ≤ g u₁`). -/
theorem penalized_penalty_antitone {U : Type*} {f g : U → ℝ} {F : Set U} {u₁ u₂ : U}
    {w₁ w₂ : ℝ} (hMin₁ : IsMinOn (fun u ↦ f u + w₁ * g u) F u₁) (hu₁ : u₁ ∈ F)
    (hMin₂ : IsMinOn (fun u ↦ f u + w₂ * g u) F u₂) (hu₂ : u₂ ∈ F) (hw : w₁ < w₂) :
    g u₂ ≤ g u₁ := by
  have h1 := isMinOn_iff.mp hMin₁ u₂ hu₂
  have h2 := isMinOn_iff.mp hMin₂ u₁ hu₁
  have hDiff : (w₂ - w₁) * g u₂ ≤ (w₂ - w₁) * g u₁ := by linarith
  exact le_of_mul_le_mul_left hDiff (sub_pos.mpr hw)

/-- General comparative statics: under nonnegative initial penalty `0 ≤ w₁` and strict penalty
increase `w₁ < w₂`, the base objective `f` is monotone (`f u₁ ≤ f u₂`). -/
theorem penalized_base_mono {U : Type*} {f g : U → ℝ} {F : Set U} {u₁ u₂ : U}
    {w₁ w₂ : ℝ} (hMin₁ : IsMinOn (fun u ↦ f u + w₁ * g u) F u₁) (hu₁ : u₁ ∈ F)
    (hMin₂ : IsMinOn (fun u ↦ f u + w₂ * g u) F u₂) (hu₂ : u₂ ∈ F)
    (hw : w₁ < w₂) (hw₁ : 0 ≤ w₁) :
    f u₁ ≤ f u₂ := by
  have hg := penalized_penalty_antitone hMin₁ hu₁ hMin₂ hu₂ hw
  have h1 := isMinOn_iff.mp hMin₁ u₂ hu₂
  have hMul : w₁ * g u₂ ≤ w₁ * g u₁ := mul_le_mul_of_nonneg_left hg hw₁
  linarith

end YuLiLinearization

/-! ### 5. Three-scenario benchmark and non-vacuity witnesses -/

section ThreeScenarioBenchmark

/-- Three-scenario probability weights `(0.2, 0.6, 0.2)` representing pessimistic, realistic, and
optimistic scenarios. -/
noncomputable def threeScenarioWeights : Fin 3 → ℝ :=
  ![1 / 5, 3 / 5, 1 / 5]

lemma threeScenarioWeights_def :
    threeScenarioWeights = ![1 / 5, 3 / 5, 1 / 5] := by rfl

/-- The three-scenario weights `(1 / 5, 3 / 5, 1 / 5)` satisfy `Optimization.IsProbWeights`. -/
theorem isProbWeights_threeScenarioWeights :
    Optimization.IsProbWeights threeScenarioWeights := by
  refine ⟨fun s ↦ ?_, ?_⟩
  · fin_cases s <;> norm_num [threeScenarioWeights_def]
  · rw [Fin.sum_univ_three]
    simp [threeScenarioWeights_def]
    norm_num

/-- Concrete non-constant three-scenario costs `![10, 15, 25]` for benchmark verification. -/
noncomputable def threeScenarioCosts : Fin 3 → ℝ :=
  ![10, 15, 25]

lemma threeScenarioCosts_mean :
    scenarioMean threeScenarioWeights threeScenarioCosts = 16 := by
  rw [scenarioMean_def, Fin.sum_univ_three]
  simp [threeScenarioWeights, threeScenarioCosts]
  norm_num

/-- Yu–Li exactness on the three-scenario benchmark with `lam = 15`: the optimal auxiliary choice
`yuLiOptTheta` equals `![6, 1, 0]`, satisfies `IsYuLiAux`, and achieves exact equality
`linSolRobust = absSolRobust = 70`. -/
theorem threeScenario_yuLi_exact :
    let θOpt : Fin 3 → ℝ := ![6, 1, 0]
    yuLiOptTheta threeScenarioWeights threeScenarioCosts = θOpt ∧
      IsYuLiAux threeScenarioWeights threeScenarioCosts θOpt ∧
      linSolRobust threeScenarioWeights 15 threeScenarioCosts θOpt =
        absSolRobust threeScenarioWeights 15 threeScenarioCosts ∧
      absSolRobust threeScenarioWeights 15 threeScenarioCosts = 70 := by
  intro θOpt
  have hOpt : yuLiOptTheta threeScenarioWeights threeScenarioCosts = θOpt := by
    ext s
    rw [yuLiOptTheta_eq_scenarioMean, threeScenarioCosts_mean]
    fin_cases s <;> norm_num [threeScenarioCosts, θOpt]
  have hAux : IsYuLiAux threeScenarioWeights threeScenarioCosts θOpt := by
    rw [← hOpt]
    exact isYuLiAux_yuLiOptTheta threeScenarioWeights threeScenarioCosts
  have hExact : linSolRobust threeScenarioWeights 15 threeScenarioCosts θOpt =
      absSolRobust threeScenarioWeights 15 threeScenarioCosts := by
    rw [← hOpt]
    exact linSolRobust_yuLiOptTheta threeScenarioWeights 15 threeScenarioCosts
  have hVal : absSolRobust threeScenarioWeights 15 threeScenarioCosts = 70 := by
    rw [absSolRobust_eq_scenarioMean, threeScenarioCosts_mean, Fin.sum_univ_three]
    simp [threeScenarioWeights, threeScenarioCosts]
    norm_num
  exact ⟨hOpt, hAux, hExact, hVal⟩

/-- Strict slack gap on the three-scenario benchmark for a suboptimal feasible auxiliary vector
`θSlack := ![7, 1, 0]` at `lam = 15` (`70 < 76`), and positive penalty increase for
`generalRobustObj` at `omega = 50` with nonzero infeasibility slack (`76 < 106`). -/
theorem threeScenario_strict_slack_gap :
    let θSlack : Fin 3 → ℝ := ![7, 1, 0]
    let δ : Fin 3 → ℝ := ![1, 0, 2]
    IsYuLiAux threeScenarioWeights threeScenarioCosts θSlack ∧
      absSolRobust threeScenarioWeights 15 threeScenarioCosts <
        linSolRobust threeScenarioWeights 15 threeScenarioCosts θSlack ∧
      linSolRobust threeScenarioWeights 15 threeScenarioCosts θSlack = 76 ∧
      linSolRobust threeScenarioWeights 15 threeScenarioCosts θSlack <
        generalRobustObj threeScenarioWeights 15 50 threeScenarioCosts θSlack δ := by
  intro θSlack δ
  have hAux : IsYuLiAux threeScenarioWeights threeScenarioCosts θSlack := by
    refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
    · change 0 ≤ (threeScenarioCosts s - scenarioMean threeScenarioWeights threeScenarioCosts) +
        θSlack s
      rw [threeScenarioCosts_mean]
      fin_cases s <;> norm_num [threeScenarioCosts, θSlack]
    · fin_cases s <;> norm_num [θSlack]
  have hLin : linSolRobust threeScenarioWeights 15 threeScenarioCosts θSlack = 76 := by
    rw [linSolRobust_eq_scenarioMean, linDeviation_eq_scenarioMean, threeScenarioCosts_mean,
      Fin.sum_univ_three]
    simp [threeScenarioWeights, threeScenarioCosts, θSlack]
    norm_num
  have hAbs : absSolRobust threeScenarioWeights 15 threeScenarioCosts = 70 :=
    threeScenario_yuLi_exact.2.2.2
  have hGen : generalRobustObj threeScenarioWeights 15 50 threeScenarioCosts θSlack δ = 106 := by
    rw [generalRobustObj_def, hLin, Fin.sum_univ_three]
    simp [threeScenarioWeights, δ]
    norm_num
  refine ⟨hAux, ?_, hLin, ?_⟩ <;> linarith

/-- Strict positivity of both weighted MAD (`18 / 5`) and weighted variance (`24`), together with
the strict Jensen inequality `(18 / 5) ^ 2 < 24` and `scenarioMean < absSolRobust < quadSolRobust`
on `threeScenarioCosts` at `lam = 15`. -/
theorem threeScenario_mad_variance_pos :
    let mad := ∑ s, threeScenarioWeights s *
      |threeScenarioCosts s - scenarioMean threeScenarioWeights threeScenarioCosts|
    let variance := ∑ s, threeScenarioWeights s *
      (threeScenarioCosts s - scenarioMean threeScenarioWeights threeScenarioCosts) ^ 2
    0 < mad ∧
      0 < variance ∧
      mad ^ 2 < variance ∧
      scenarioMean threeScenarioWeights threeScenarioCosts <
        absSolRobust threeScenarioWeights 15 threeScenarioCosts ∧
      absSolRobust threeScenarioWeights 15 threeScenarioCosts <
        quadSolRobust threeScenarioWeights 15 threeScenarioCosts := by
  intro mad variance
  have hMad : mad = 18 / 5 := by
    dsimp [mad]
    rw [threeScenarioCosts_mean, Fin.sum_univ_three]
    simp [threeScenarioWeights, threeScenarioCosts]
    norm_num
  have hVar : variance = 24 := by
    dsimp [variance]
    rw [threeScenarioCosts_mean, Fin.sum_univ_three]
    simp [threeScenarioWeights, threeScenarioCosts]
    norm_num
  have hMean : scenarioMean threeScenarioWeights threeScenarioCosts = 16 :=
    threeScenarioCosts_mean
  have hAbs : absSolRobust threeScenarioWeights 15 threeScenarioCosts = 70 :=
    threeScenario_yuLi_exact.2.2.2
  have hQuad : quadSolRobust threeScenarioWeights 15 threeScenarioCosts = 376 := by
    rw [quadSolRobust_eq_scenarioMean, hMean, Fin.sum_univ_three]
    simp [threeScenarioWeights, threeScenarioCosts]
    norm_num
  refine ⟨by linarith, by linarith, ?_, by linarith, by linarith⟩
  rw [hMad, hVar]
  norm_num

/-- Non-vacuity witness for `IsScenarioRobustFeasible` and `IsDetLinearFeasible` across three
scenarios: a strictly positive `(x, y)` satisfies the structural constraint and scenario control
constraints with canonical slack, and scenario `1` has zero slack and satisfies deterministic
feasibility. -/
theorem exists_nontrivial_scenarioRobustFeasible :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let b : Fin 1 → ℝ := ![4]
    let B : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ :=
      ![Matrix.of ![![1]], Matrix.of ![![2]], Matrix.of ![![3]]]
    let C : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of ![![1]]
    let e : Fin 3 → Fin 1 → ℝ := ![ ![7], ![10], ![16] ]
    let x : Fin 1 → ℝ := ![4]
    let y : Fin 3 → Fin 1 → ℝ := ![ ![2], ![2], ![3] ]
    let δ : Fin 3 → Fin 1 → ℝ := fun s ↦ e s - ((B s).mulVec x + (C s).mulVec (y s))
    IsScenarioRobustFeasible A b B C e x y δ ∧
      δ 1 = 0 ∧
      IsDetLinearFeasible A b (B 1) (C 1) (e 1) x (y 1) := by
  intro A b B C e x y δ
  have hAx : A.mulVec x = b := by
    ext i
    fin_cases i
    simp [A, b, x, Matrix.mulVec, dotProduct]
  have hx : ∀ i, 0 ≤ x i := fun i ↦ by fin_cases i; norm_num [x]
  have hy : ∀ s j, 0 ≤ y s j := fun s j ↦ by
    fin_cases s <;> fin_cases j <;> norm_num [y]
  have hFeas : IsScenarioRobustFeasible A b B C e x y δ :=
    isScenarioRobustFeasible_canonicalSlack A b B C e x y hAx hx hy
  have hZero : δ 1 = 0 := by
    ext i
    fin_cases i
    simp [δ, e, B, C, x, y, Matrix.mulVec, dotProduct]
    norm_num
  exact ⟨hFeas, hZero, isDetLinearFeasible_of_zero_slack hFeas 1 hZero⟩

end ThreeScenarioBenchmark

end Papers.arxiv_2208_02926
