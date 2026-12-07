module

/- Source paper attribution (adapted work):
Manuel Berkemeier, Sebastian Peitz, "Multi-Objective Trust-Region Filter Method for Nonlinear
Constraints using Inexact Gradients", arXiv:2208.12094 (v2, 2023-04-19),
https://arxiv.org/abs/2208.12094. Copyright © 2022 Manuel Berkemeier, Sebastian Peitz.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. -/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.Calculus.TangentCone.Basic

/-!
# Optimality Conditions for Multi-Objective Nonlinear Programs

Formalization of first-order optimality conditions for constrained multi-objective nonlinear
programs from Manuel Berkemeier and Sebastian Peitz (*Multi-Objective Trust-Region Filter Method
for Nonlinear Constraints using Inexact Gradients*, `arXiv:2208.12094v2`):

1. **Multi-objective program carrier `(MOP)`**: `MultiobjectiveProblem n K M P` over
   `EuclideanSpace ℝ (Fin n)`, feasibility (`IsFeasible`, `feasibleSet`, `activeSet`), maximum
   scalarization (`maxScalar`, `MultiobjectiveProblem.maxScalar`), clamped constraint violation
   (`infeasibility`), and bridge to `Multiobjective` and `Optimization.NonlinearProgram`.
2. **Smoothness, linearized cones, MFCQ, and KKT conditions**: `AssSmoothOn`,
   `linearizedTangentSet`, `linearizedFeasibleSet`, `HasMFCQ`, `IsMultiobjectiveKKT`, Abadie
   tangent-cone equality under MFCQ, and equivalence between KKT and Pareto criticality under MFCQ.
3. **First-order optimality theorems**: Fermat's theorem (`fermats_theorem`), tangent-cone
   criticality subproblem (`tangentSubproblemValue`), and linearized subproblem optimality implying
   KKT (`subproblems_implies_kkt`, proved via `Matrix.farkas_affine` without requiring MFCQ).

## Main declarations

- `Papers.arxiv_2208_12094.MultiobjectiveProblem`, `IsFeasible`, `feasibleSet`,
  `activeSet`, `maxScalar`, `MultiobjectiveProblem.maxScalar`, `finMaxZero`, `infeasibility`,
  `rawInfeasibility`.
- `Papers.arxiv_2208_12094.toNonlinearProgram`, `IsGlobalParetoOptimal`,
  `IsLocallyParetoOptimal`, `IsParetoCritical`, `linearizedTangentSet`, `linearizedFeasibleSet`,
  `HasMFCQ`, `IsMultiobjectiveKKT`, `AssSmoothOn`.
- `Papers.arxiv_2208_12094.fermats_theorem`,
  `Papers.arxiv_2208_12094.tangentSubproblemValue`,
  `Papers.arxiv_2208_12094.isParetoCritical_iff_tangentSubproblemValue_eq_zero`.
- `Papers.arxiv_2208_12094.normInfSeminorm`,
  `Papers.arxiv_2208_12094.exactLinSubproblemValue`,
  `Papers.arxiv_2208_12094.isMultiobjectiveKKT_of_exactLinSubproblemValue_eq_zero`,
  `Papers.arxiv_2208_12094.subproblems_implies_kkt`,
  `Papers.arxiv_2208_12094.exactLinSubproblemValue_eq_zero_iff_isMultiobjectiveKKT`.

## Source correspondence

Anchored to (`arXiv:2208.12094v2`):
`multiobjective_trust_region_filter_method_for_nonlinear_constraints_using_inexact_gradients.tex`

- Eq. `(MOP)` (`.tex:450-469`): `MultiobjectiveProblem`, `IsFeasible`, `feasibleSet`, `activeSet`,
  `IsGlobalParetoOptimal`, `IsLocallyParetoOptimal`.
- Assumption 1 (`.tex:597-604`): `AssSmoothOn`.
- Theorem 1 (`.tex:607-617`): `IsLocallyParetoOptimal.isParetoCritical_of_differentiableAt`,
  `fermats_theorem`, `IsParetoCritical`.
- Eq. `(1.1)` (`.tex:623`): `tangentSubproblemValue`,
  `isParetoCritical_iff_tangentSubproblemValue_eq_zero`.
- Eq. `(1.2)` (`.tex:679`): `linearizedTangentSet`, `linearizedFeasibleSet`, `HasMFCQ`,
  `normInfSeminorm`, `exactLinSubproblemValue`.
- Theorem 2 and Eq. `(D)` (`.tex:669-786`): `isMultiobjectiveKKT_of_forall_linearized_nonneg`,
  `isMultiobjectiveKKT_of_exactLinSubproblemValue_eq_zero`, `subproblems_implies_kkt`.

## Formalization Notes

- **Unclamped constraint violation**: The paper writes
  `θ(x) = max { max_l |h_l(x)|, max_l g_l(x) }` without clamping at `0` (Section 2.2). When
  `M = 0`, `P > 0`, and every inequality constraint is strictly satisfied (`g_j(x) < 0`), the
  unclamped expression `rawInfeasibility` is strictly negative (see `Examples.lean` for Section 6.1
  constrained two-parabolas problem, `.tex:4271-4404`), contradicting `θ(x) ≥ 0` and normal-step
  bounds `‖n‖ ≤ c_ubn θ(x)`. We define `infeasibility` clamped at `0` via `finMaxZero`.
- **Redundant MFCQ hypothesis in Theorem 2 (`.tex:669-698`)**: Because `x` is feasible,
  `(d, β^-) = (0, 0)` is already primal feasible for the linear subproblem `(P)` (`.tex:704`).
  LP strong duality therefore yields KKT multipliers without assuming `HasMFCQ`. We omit the unused
  `HasMFCQ` hypothesis in `subproblems_implies_kkt` and isolate the MFCQ-dependent equivalence
  between `IsParetoCritical` and `IsMultiobjectiveKKT` in
  `isParetoCritical_iff_isMultiobjectiveKKT_of_hasMFCQ`.
-/

public section

open Filter Set
open Optimization (NonlinearProgram)
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff NNReal Matrix

namespace Papers.arxiv_2208_12094

/-! ### 1. Multi-Objective Problem Carrier, Scalarization, and Infeasibility -/

/-- A nonlinearly constrained multi-objective optimization problem over `ℝⁿ` with `K` objective
functions `obj l`, `M` equality constraints `eqCon i = 0`, and `P` inequality constraints
`ineqCon j ≤ 0`. -/
@[ext]
structure MultiobjectiveProblem (n K M P : ℕ) where
  /-- Objective functions `f_l : ℝⁿ → ℝ` (`l : Fin K`). -/
  obj : Fin K → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Equality constraint functions `h_i : ℝⁿ → ℝ` (`i : Fin M`). -/
  eqCon : Fin M → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Inequality constraint functions `g_j : ℝⁿ → ℝ` (`j : Fin P`). -/
  ineqCon : Fin P → EuclideanSpace ℝ (Fin n) → ℝ

section BasicDefs

variable {n K M P : ℕ}

/-- Nonnegative maximum of `0` and the entries of `v : Fin m → ℝ`, handling `m = 0` safely. -/
def finMaxZero {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (Option.elim · 0 v)

theorem finMaxZero_def {m : ℕ} (v : Fin m → ℝ) :
    finMaxZero v = Finset.univ.sup' Finset.univ_nonempty (Option.elim · 0 v) := by rfl

@[simp]
theorem zero_le_finMaxZero {m : ℕ} (v : Fin m → ℝ) : 0 ≤ finMaxZero v :=
  Finset.le_sup' (Option.elim · 0 v) (Finset.mem_univ none)

/-- Every coordinate `v i` is bounded above by `finMaxZero v`. -/
theorem le_finMaxZero {m : ℕ} (v : Fin m → ℝ) (i : Fin m) : v i ≤ finMaxZero v :=
  Finset.le_sup' (Option.elim · 0 v) (Finset.mem_univ (some i))

@[grind =] theorem finMaxZero_le_iff {m : ℕ} {v : Fin m → ℝ} {c : ℝ} :
    finMaxZero v ≤ c ↔ 0 ≤ c ∧ ∀ i, v i ≤ c := by
  simp only [finMaxZero_def, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left,
    Option.forall, Option.elim_none, Option.elim_some]

/-- Maximum scalarization `Φ[f](x) := max_{l = 1, …, K} f_l(x)` over a nonempty finite objective
index type `Fin K`. -/
def maxScalar [NeZero K] (f : Fin K → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun l ↦ f l x)

lemma maxScalar_def [NeZero K] (f : Fin K → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    maxScalar f x = Finset.univ.sup' Finset.univ_nonempty (fun l ↦ f l x) := by rfl

lemma le_maxScalar [NeZero K] (f : Fin K → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (l : Fin K) : f l x ≤ maxScalar f x :=
  Finset.le_sup' (fun j ↦ f j x) (Finset.mem_univ l)

lemma maxScalar_le_iff [NeZero K] {f : Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    maxScalar f x ≤ r ↔ ∀ l : Fin K, f l x ≤ r := by simp [maxScalar_def]

lemma maxScalar_lt_iff [NeZero K] {f : Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    maxScalar f x < r ↔ ∀ l : Fin K, f l x < r := by simp [maxScalar_def]

/-- Maximum scalarization `Φ[f](x) = max_l f_l(x)` of the objectives of `prob` at `x`. -/
def MultiobjectiveProblem.maxScalar (prob : MultiobjectiveProblem n K M P) [NeZero K]
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  arxiv_2208_12094.maxScalar prob.obj x

namespace MultiobjectiveProblem

/-- Feasibility predicate for `prob`: every equality constraint vanishes and every inequality
constraint is nonpositive. -/
def IsFeasible (prob : MultiobjectiveProblem n K M P) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i, prob.eqCon i x = 0) ∧ (∀ j, prob.ineqCon j x ≤ 0)

theorem isFeasible_def (prob : MultiobjectiveProblem n K M P) (x : EuclideanSpace ℝ (Fin n)) :
    prob.IsFeasible x = ((∀ i, prob.eqCon i x = 0) ∧ (∀ j, prob.ineqCon j x ≤ 0)) := by rfl

@[grind =] theorem isFeasible_iff (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) :
    prob.IsFeasible x ↔ (∀ i, prob.eqCon i x = 0) ∧ (∀ j, prob.ineqCon j x ≤ 0) := Iff.rfl

/-- Equality constraint vanishing projection for `IsFeasible`. -/
theorem IsFeasible.eqCon_eq_zero {prob : MultiobjectiveProblem n K M P}
    {x : EuclideanSpace ℝ (Fin n)} (hx : prob.IsFeasible x) (i : Fin M) : prob.eqCon i x = 0 :=
  hx.1 i

/-- Inequality constraint nonpositivity projection for `IsFeasible`. -/
theorem IsFeasible.ineqCon_nonpos {prob : MultiobjectiveProblem n K M P}
    {x : EuclideanSpace ℝ (Fin n)} (hx : prob.IsFeasible x) (j : Fin P) : prob.ineqCon j x ≤ 0 :=
  hx.2 j

/-- The feasible set `{x | prob.IsFeasible x}` of `prob`. -/
def feasibleSet (prob : MultiobjectiveProblem n K M P) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | prob.IsFeasible x}

theorem feasibleSet_def (prob : MultiobjectiveProblem n K M P) :
    prob.feasibleSet = {x | prob.IsFeasible x} := by rfl

@[simp, grind =] theorem mem_feasibleSet_iff (prob : MultiobjectiveProblem n K M P)
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ prob.feasibleSet ↔ prob.IsFeasible x := Iff.rfl

/-- The set of active inequality constraint indices `{j | prob.ineqCon j x = 0}` at `x`. -/
def activeSet (prob : MultiobjectiveProblem n K M P) (x : EuclideanSpace ℝ (Fin n)) : Set (Fin P) :=
  {j | prob.ineqCon j x = 0}

theorem activeSet_def (prob : MultiobjectiveProblem n K M P) (x : EuclideanSpace ℝ (Fin n)) :
    prob.activeSet x = {j | prob.ineqCon j x = 0} := by rfl

@[simp, grind =] theorem mem_activeSet_iff (prob : MultiobjectiveProblem n K M P)
    {x : EuclideanSpace ℝ (Fin n)} {j : Fin P} :
    j ∈ prob.activeSet x ↔ prob.ineqCon j x = 0 := Iff.rfl

/-- At a feasible point `x`, every inactive inequality constraint is strictly negative. -/
theorem IsFeasible.ineqCon_neg_of_not_mem_activeSet {prob : MultiobjectiveProblem n K M P}
    {x : EuclideanSpace ℝ (Fin n)} (hx : prob.IsFeasible x) {j : Fin P}
    (hj : j ∉ prob.activeSet x) : prob.ineqCon j x < 0 := lt_of_le_of_ne (hx.2 j) hj

theorem maxScalar_def (prob : MultiobjectiveProblem n K M P) [NeZero K]
    (x : EuclideanSpace ℝ (Fin n)) :
    prob.maxScalar x = Finset.univ.sup' Finset.univ_nonempty (fun l ↦ prob.obj l x) := by rfl

@[simp, grind =] theorem maxScalar_apply (prob : MultiobjectiveProblem n K M P) [NeZero K]
    (x : EuclideanSpace ℝ (Fin n)) :
    prob.maxScalar x = Finset.univ.sup' Finset.univ_nonempty (fun l ↦ prob.obj l x) := by rfl

/-- Each objective component is bounded above by `prob.maxScalar x`. -/
theorem le_maxScalar (prob : MultiobjectiveProblem n K M P) [NeZero K]
    (x : EuclideanSpace ℝ (Fin n)) (l : Fin K) : prob.obj l x ≤ prob.maxScalar x :=
  Finset.le_sup' (fun k ↦ prob.obj k x) (Finset.mem_univ l)

@[grind =] theorem maxScalar_le_iff (prob : MultiobjectiveProblem n K M P) [NeZero K]
    {x : EuclideanSpace ℝ (Fin n)} {c : ℝ} : prob.maxScalar x ≤ c ↔ ∀ l, prob.obj l x ≤ c := by
  simp

@[grind =] theorem maxScalar_lt_iff (prob : MultiobjectiveProblem n K M P) [NeZero K]
    {x : EuclideanSpace ℝ (Fin n)} {c : ℝ} : prob.maxScalar x < c ↔ ∀ l, prob.obj l x < c := by
  simp

/-- Nonnegative constraint violation function `θ(x) = max(0, max_i |h_i(x)|, max_j g_j(x))`. -/
def infeasibility (prob : MultiobjectiveProblem n K M P) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max (finMaxZero fun i ↦ |prob.eqCon i x|) (finMaxZero fun j ↦ prob.ineqCon j x)

theorem infeasibility_def (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) : prob.infeasibility x =
      max (finMaxZero fun i ↦ |prob.eqCon i x|) (finMaxZero fun j ↦ prob.ineqCon j x) := by rfl

/-- Constraint violation `prob.infeasibility x` is always nonnegative. -/
theorem infeasibility_nonneg (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ prob.infeasibility x := by
  rw [prob.infeasibility_def x]
  exact le_max_of_le_left (zero_le_finMaxZero _)

/-- Every equality residual `|prob.eqCon i x|` is bounded above by `prob.infeasibility x`. -/
theorem abs_eqCon_le_infeasibility (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin M) : |prob.eqCon i x| ≤ prob.infeasibility x :=
  le_max_of_le_left (le_finMaxZero (fun k ↦ |prob.eqCon k x|) i)

/-- Every inequality value `prob.ineqCon j x` is bounded above by `prob.infeasibility x`. -/
theorem ineqCon_le_infeasibility (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin P) : prob.ineqCon j x ≤ prob.infeasibility x :=
  le_max_of_le_right (le_finMaxZero (fun k ↦ prob.ineqCon k x) j)

@[grind =] theorem infeasibility_le_iff (prob : MultiobjectiveProblem n K M P)
    {x : EuclideanSpace ℝ (Fin n)} {c : ℝ} : prob.infeasibility x ≤ c ↔
      0 ≤ c ∧ (∀ i, |prob.eqCon i x| ≤ c) ∧ (∀ j, prob.ineqCon j x ≤ c) := by
  simp only [infeasibility_def, max_le_iff, finMaxZero_le_iff]; tauto

/-- Vanishing of `prob.infeasibility x` characterizes feasibility `prob.IsFeasible x`. -/
@[simp, grind =] theorem infeasibility_eq_zero_iff (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) : prob.infeasibility x = 0 ↔ prob.IsFeasible x := by
  rw [le_antisymm_iff, and_iff_left (prob.infeasibility_nonneg x), infeasibility_le_iff,
    isFeasible_iff]
  simp

/-- Literal unclamped infeasibility expression `max(max_i |h_i(x)|, max_j g_j(x))` when
`M + P > 0`, which can be strictly negative when `M = 0` and all inequalities are strict. -/
def rawInfeasibility (prob : MultiobjectiveProblem n K M P) [NeZero (M + P)]
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.sup' (α := ℝ) (β := Fin M ⊕ Fin P) Finset.univ (by
    by_cases hM : M = 0
    · exact ⟨Sum.inr ⟨0, Nat.pos_of_ne_zero (by simpa [hM] using NeZero.ne (M + P))⟩,
        Finset.mem_univ _⟩
    · exact ⟨Sum.inl ⟨0, Nat.pos_of_ne_zero hM⟩, Finset.mem_univ _⟩)
    (Sum.elim (fun i ↦ |prob.eqCon i x|) (fun j ↦ prob.ineqCon j x))

theorem rawInfeasibility_def (prob : MultiobjectiveProblem n K M P) [NeZero (M + P)]
    (x : EuclideanSpace ℝ (Fin n)) : prob.rawInfeasibility x =
      Finset.sup' (α := ℝ) (β := Fin M ⊕ Fin P) Finset.univ (by
        by_cases hM : M = 0
        · exact ⟨Sum.inr ⟨0, Nat.pos_of_ne_zero (by simpa [hM] using NeZero.ne (M + P))⟩,
            Finset.mem_univ _⟩
        · exact ⟨Sum.inl ⟨0, Nat.pos_of_ne_zero hM⟩, Finset.mem_univ _⟩)
        (Sum.elim (fun i ↦ |prob.eqCon i x|) (fun j ↦ prob.ineqCon j x)) := by rfl

/-- When `M = 0`, `rawInfeasibility` equals the maximum of `prob.ineqCon j x`. -/
theorem rawInfeasibility_eq_sup'_ineq {n K P : ℕ} [NeZero P]
    (prob : MultiobjectiveProblem n K 0 P) (x : EuclideanSpace ℝ (Fin n)) :
    prob.rawInfeasibility x = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ prob.ineqCon j x) := by
  refine le_antisymm ?_ ?_
  · rw [rawInfeasibility_def, Finset.sup'_le_iff]
    rintro (i | j) _
    · exact Fin.elim0 i
    · exact Finset.le_sup' (fun k ↦ prob.ineqCon k x) (Finset.mem_univ j)
  · rw [Finset.sup'_le_iff]; intro j _
    exact Finset.le_sup' (α := ℝ) (β := Fin 0 ⊕ Fin P)
      (Sum.elim (fun i ↦ |prob.eqCon i x|) (fun k ↦ prob.ineqCon k x))
      (Finset.mem_univ (Sum.inr j))

end MultiobjectiveProblem

end BasicDefs

/-! ### 2. Bridge to `Multiobjective`, `NonlinearProgram`, Cones, MFCQ, and KKT -/

namespace MultiobjectiveProblem

section BridgeAndCones

variable {n K M P : ℕ}

/-- Scalar nonlinear program associated with objective index `l : Fin K`, negating inequalities
so that `prob.ineqCon j x ≤ 0` corresponds to `0 ≤ (-prob.ineqCon j) x`. -/
def toNonlinearProgram (prob : MultiobjectiveProblem n K M P) (l : Fin K) :
    NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin M) (Fin P) where
  obj := prob.obj l
  eqCon := prob.eqCon
  ineqCon := fun j y ↦ -prob.ineqCon j y

theorem toNonlinearProgram_def (prob : MultiobjectiveProblem n K M P) (l : Fin K) :
    prob.toNonlinearProgram l = ⟨prob.obj l, prob.eqCon, fun j y ↦ -prob.ineqCon j y⟩ := by rfl

private def constraintNLP (prob : MultiobjectiveProblem n K M P) :
    NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin M) (Fin P) where
  obj := fun _ ↦ 0
  eqCon := prob.eqCon
  ineqCon := fun j y ↦ -prob.ineqCon j y

@[grind =] theorem toNonlinearProgram_isFeasible_iff (prob : MultiobjectiveProblem n K M P)
    (l : Fin K) (x : EuclideanSpace ℝ (Fin n)) :
    (prob.toNonlinearProgram l).IsFeasible x ↔ prob.IsFeasible x := by
  rw [NonlinearProgram.isFeasible_iff, isFeasible_iff]; simp [toNonlinearProgram]

@[simp, grind =] theorem toNonlinearProgram_feasibleSet (prob : MultiobjectiveProblem n K M P)
    (l : Fin K) : (prob.toNonlinearProgram l).feasibleSet = prob.feasibleSet := by
  ext x; rw [NonlinearProgram.mem_feasibleSet_iff, mem_feasibleSet_iff,
    prob.toNonlinearProgram_isFeasible_iff l x]

@[simp, grind =] theorem toNonlinearProgram_activeSet (prob : MultiobjectiveProblem n K M P)
    (l : Fin K) (x : EuclideanSpace ℝ (Fin n)) :
    (prob.toNonlinearProgram l).activeSet x = prob.activeSet x := by
  ext j; rw [NonlinearProgram.mem_activeSet_iff, mem_activeSet_iff]; simp [toNonlinearProgram]

private lemma constraintNLP_feasibleSet (prob : MultiobjectiveProblem n K M P) :
    prob.constraintNLP.feasibleSet = prob.feasibleSet := by
  ext x; rw [NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff,
    mem_feasibleSet_iff, isFeasible_iff]; simp [constraintNLP]

private lemma constraintNLP_activeSet (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) : prob.constraintNLP.activeSet x = prob.activeSet x := by
  ext j; rw [NonlinearProgram.mem_activeSet_iff, mem_activeSet_iff]; simp [constraintNLP]

/-- Global Pareto optimality of `x` for `prob` via `Multiobjective.IsEfficient`. -/
def IsGlobalParetoOptimal (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  Multiobjective.IsEfficient prob.feasibleSet (fun y l ↦ prob.obj l y) x

theorem isGlobalParetoOptimal_def (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) : prob.IsGlobalParetoOptimal x =
      Multiobjective.IsEfficient prob.feasibleSet (fun y l ↦ prob.obj l y) x := by rfl

@[grind =] theorem isGlobalParetoOptimal_iff (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) :
    prob.IsGlobalParetoOptimal x ↔ prob.IsFeasible x ∧
      ∀ y, prob.IsFeasible y → ¬ (fun l ↦ prob.obj l y) < (fun l ↦ prob.obj l x) := by
  rw [isGlobalParetoOptimal_def, Multiobjective.isEfficient_iff, mem_feasibleSet_iff]; rfl

/-- Feasibility projection for `IsGlobalParetoOptimal`. -/
theorem IsGlobalParetoOptimal.isFeasible {prob : MultiobjectiveProblem n K M P}
    {x : EuclideanSpace ℝ (Fin n)} (h : prob.IsGlobalParetoOptimal x) : prob.IsFeasible x := h.mem

/-- Local Pareto optimality of `x` for `prob` via `Multiobjective.IsLocallyEfficient`. -/
def IsLocallyParetoOptimal (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  Multiobjective.IsLocallyEfficient prob.feasibleSet (fun y l ↦ prob.obj l y) x

theorem isLocallyParetoOptimal_def (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) : prob.IsLocallyParetoOptimal x =
      Multiobjective.IsLocallyEfficient prob.feasibleSet (fun y l ↦ prob.obj l y) x := by rfl

@[grind =] theorem isLocallyParetoOptimal_iff (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) :
    prob.IsLocallyParetoOptimal x ↔ prob.IsFeasible x ∧ ∃ N ∈ 𝓝 x,
      Multiobjective.IsEfficient (prob.feasibleSet ∩ N) (fun y l ↦ prob.obj l y) x := by
  rw [isLocallyParetoOptimal_def, Multiobjective.isLocallyEfficient_iff, mem_feasibleSet_iff]

/-- Feasibility projection for `IsLocallyParetoOptimal`. -/
theorem IsLocallyParetoOptimal.isFeasible {prob : MultiobjectiveProblem n K M P}
    {x : EuclideanSpace ℝ (Fin n)} (h : prob.IsLocallyParetoOptimal x) : prob.IsFeasible x := h.mem

/-- Every globally Pareto-optimal point is locally Pareto-optimal. -/
theorem IsGlobalParetoOptimal.isLocallyParetoOptimal {prob : MultiobjectiveProblem n K M P}
    {x : EuclideanSpace ℝ (Fin n)} (h : prob.IsGlobalParetoOptimal x) :
    prob.IsLocallyParetoOptimal x := Multiobjective.IsEfficient.isLocallyEfficient h

/-- Constrained Pareto criticality at `x`: `x` is feasible, all objective functions are Fréchet
differentiable at `x`, and no tangent vector `d ∈ tangentConeAt ℝ≥0 prob.feasibleSet x` strictly
decreases all objectives linearly. -/
def IsParetoCritical (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  prob.IsFeasible x ∧ (∀ l, DifferentiableAt ℝ (prob.obj l) x) ∧
    ∀ d ∈ tangentConeAt ℝ≥0 prob.feasibleSet x,
      ¬ ∀ l : Fin K, ⟪gradient (prob.obj l) x, d⟫_ℝ < 0

theorem isParetoCritical_def (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) : prob.IsParetoCritical x = (prob.IsFeasible x ∧
      (∀ l, DifferentiableAt ℝ (prob.obj l) x) ∧
      ∀ d ∈ tangentConeAt ℝ≥0 prob.feasibleSet x,
        ¬ ∀ l : Fin K, ⟪gradient (prob.obj l) x, d⟫_ℝ < 0) := by rfl

@[grind =] theorem isParetoCritical_iff (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) : prob.IsParetoCritical x ↔ prob.IsFeasible x ∧
      (∀ l, DifferentiableAt ℝ (prob.obj l) x) ∧
      ∀ d ∈ tangentConeAt ℝ≥0 prob.feasibleSet x,
        ¬ ∀ l : Fin K, ⟪gradient (prob.obj l) x, d⟫_ℝ < 0 := Iff.rfl

/-- Feasibility projection for `IsParetoCritical`. -/
theorem IsParetoCritical.isFeasible {prob : MultiobjectiveProblem n K M P}
    {x : EuclideanSpace ℝ (Fin n)} (h : prob.IsParetoCritical x) : prob.IsFeasible x := h.1

/-- Objective differentiability projection for `IsParetoCritical`. -/
theorem IsParetoCritical.differentiableAt_obj {prob : MultiobjectiveProblem n K M P}
    {x : EuclideanSpace ℝ (Fin n)} (h : prob.IsParetoCritical x) (l : Fin K) :
    DifferentiableAt ℝ (prob.obj l) x := h.2.1 l

/-- The linearized tangent direction set `L(x)` of `prob` at `x`: directions `d` satisfying
`⟪∇ h_i(x), d⟫ = 0` and `⟪∇ g_j(x), d⟫ ≤ 0` for all active `j ∈ prob.activeSet x`. -/
def linearizedTangentSet (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {d | (∀ i, ⟪gradient (prob.eqCon i) x, d⟫_ℝ = 0) ∧
    (∀ j ∈ prob.activeSet x, ⟪gradient (prob.ineqCon j) x, d⟫_ℝ ≤ 0)}

theorem linearizedTangentSet_def (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) : prob.linearizedTangentSet x =
      {d | (∀ i, ⟪gradient (prob.eqCon i) x, d⟫_ℝ = 0) ∧
        (∀ j ∈ prob.activeSet x, ⟪gradient (prob.ineqCon j) x, d⟫_ℝ ≤ 0)} := by rfl

@[grind =] theorem mem_linearizedTangentSet_iff (prob : MultiobjectiveProblem n K M P)
    {x d : EuclideanSpace ℝ (Fin n)} : d ∈ prob.linearizedTangentSet x ↔
      (∀ i, ⟪gradient (prob.eqCon i) x, d⟫_ℝ = 0) ∧
        (∀ j ∈ prob.activeSet x, ⟪gradient (prob.ineqCon j) x, d⟫_ℝ ≤ 0) := Iff.rfl

private lemma inner_gradient_eq_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (φ : E → ℝ) (x d : E) :
    ⟪gradient φ x, d⟫_ℝ = fderiv ℝ φ x d := by
  rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]

private lemma fderiv_neg_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (x d : E) :
    fderiv ℝ (fun y ↦ -φ y) x d = -(fderiv ℝ φ x d) := by
  change fderiv ℝ (-φ) x d = -(fderiv ℝ φ x d)
  rw [fderiv_neg]; rfl

/-- `prob.linearizedTangentSet x` agrees with the `NonlinearProgram.linearizedFeasibleCone`
of `prob.toNonlinearProgram l`. -/
theorem linearizedTangentSet_eq_nonlinearProgram (prob : MultiobjectiveProblem n K M P)
    (l : Fin K) (x : EuclideanSpace ℝ (Fin n)) :
    prob.linearizedTangentSet x = (prob.toNonlinearProgram l).linearizedFeasibleCone x := by
  ext d
  rw [mem_linearizedTangentSet_iff, NonlinearProgram.mem_linearizedFeasibleCone_iff,
    prob.toNonlinearProgram_activeSet l x]
  refine and_congr (forall_congr' fun i ↦ ?_) (forall₂_congr fun j _ ↦ ?_)
  · simp [toNonlinearProgram]
  · change ⟪gradient (prob.ineqCon j) x, d⟫_ℝ ≤ 0 ↔
      0 ≤ fderiv ℝ (fun y ↦ -prob.ineqCon j y) x d
    rw [inner_gradient_eq_fderiv, fderiv_neg_eq, neg_nonneg]

private lemma constraintNLP_linearizedFeasibleCone (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) :
    prob.linearizedTangentSet x = prob.constraintNLP.linearizedFeasibleCone x := by
  ext d
  rw [mem_linearizedTangentSet_iff, NonlinearProgram.mem_linearizedFeasibleCone_iff,
    prob.constraintNLP_activeSet x]
  refine and_congr (forall_congr' fun i ↦ ?_) (forall₂_congr fun j _ ↦ ?_)
  · simp [constraintNLP]
  · change ⟪gradient (prob.ineqCon j) x, d⟫_ℝ ≤ 0 ↔
      0 ≤ fderiv ℝ (fun y ↦ -prob.ineqCon j y) x d
    rw [inner_gradient_eq_fderiv, fderiv_neg_eq, neg_nonneg]

/-- The linearized feasible set `ℒ(x)` of `prob` at `x`: points `y` satisfying the full affine
linearizations `h_i(x) + ⟪∇ h_i(x), y - x⟫ = 0` and `g_j(x) + ⟪∇ g_j(x), y - x⟫ ≤ 0`. -/
def linearizedFeasibleSet (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | (∀ i, prob.eqCon i x + ⟪gradient (prob.eqCon i) x, y - x⟫_ℝ = 0) ∧
    (∀ j, prob.ineqCon j x + ⟪gradient (prob.ineqCon j) x, y - x⟫_ℝ ≤ 0)}

theorem linearizedFeasibleSet_def (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) : prob.linearizedFeasibleSet x =
      {y | (∀ i, prob.eqCon i x + ⟪gradient (prob.eqCon i) x, y - x⟫_ℝ = 0) ∧
        (∀ j, prob.ineqCon j x + ⟪gradient (prob.ineqCon j) x, y - x⟫_ℝ ≤ 0)} := by rfl

@[grind =] theorem mem_linearizedFeasibleSet_iff (prob : MultiobjectiveProblem n K M P)
    {x y : EuclideanSpace ℝ (Fin n)} : y ∈ prob.linearizedFeasibleSet x ↔
      (∀ i, prob.eqCon i x + ⟪gradient (prob.eqCon i) x, y - x⟫_ℝ = 0) ∧
        (∀ j, prob.ineqCon j x + ⟪gradient (prob.ineqCon j) x, y - x⟫_ℝ ≤ 0) := Iff.rfl

/-- At a feasible point `x`, `x` belongs to `prob.linearizedFeasibleSet x`. -/
theorem mem_linearizedFeasibleSet_self {prob : MultiobjectiveProblem n K M P}
    {x : EuclideanSpace ℝ (Fin n)} (hx : prob.IsFeasible x) : x ∈ prob.linearizedFeasibleSet x :=
  ⟨fun i ↦ by simp [hx.1], fun j ↦ by simp [hx.2]⟩

/-- If `x` is feasible and `x + d ∈ prob.linearizedFeasibleSet x`, then `d` belongs to
`prob.linearizedTangentSet x`. -/
theorem sub_mem_linearizedTangentSet_of_add_mem_linearizedFeasibleSet
    {prob : MultiobjectiveProblem n K M P} {x d : EuclideanSpace ℝ (Fin n)}
    (hx : prob.IsFeasible x) (hd : x + d ∈ prob.linearizedFeasibleSet x) :
    d ∈ prob.linearizedTangentSet x := by
  rw [mem_linearizedFeasibleSet_iff] at hd
  refine ⟨fun i ↦ ?_, fun j hj ↦ ?_⟩
  · have hi := hd.1 i; rwa [add_sub_cancel_left, hx.1 i, zero_add] at hi
  · have hj' := hd.2 j; rwa [add_sub_cancel_left, (mem_activeSet_iff prob).mp hj, zero_add] at hj'

/-- The linearized feasible set `prob.linearizedFeasibleSet x` is convex. -/
theorem convex_linearizedFeasibleSet (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) : Convex ℝ (prob.linearizedFeasibleSet x) := by
  intro y hy z hz a b ha hb hab
  rw [mem_linearizedFeasibleSet_iff] at hy hz ⊢
  have hcomb : a • y + b • z - x = a • (y - x) + b • (z - x) := by
    calc a • y + b • z - x = a • y + b • z - (a + b) • x := by rw [hab, one_smul]
      _ = a • (y - x) + b • (z - x) := by simp only [add_smul, smul_sub]; abel
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [hcomb, inner_add_right, inner_smul_right, inner_smul_right]
    have hlin : prob.eqCon i x + (a * ⟪gradient (prob.eqCon i) x, y - x⟫_ℝ +
          b * ⟪gradient (prob.eqCon i) x, z - x⟫_ℝ) =
        a * (prob.eqCon i x + ⟪gradient (prob.eqCon i) x, y - x⟫_ℝ) +
          b * (prob.eqCon i x + ⟪gradient (prob.eqCon i) x, z - x⟫_ℝ) := by
      conv_lhs => rw [← one_mul (prob.eqCon i x), ← hab]
      ring
    rw [hlin, hy.1 i, hz.1 i]; ring
  · rw [hcomb, inner_add_right, inner_smul_right, inner_smul_right]
    have hlin : prob.ineqCon j x + (a * ⟪gradient (prob.ineqCon j) x, y - x⟫_ℝ +
          b * ⟪gradient (prob.ineqCon j) x, z - x⟫_ℝ) =
        a * (prob.ineqCon j x + ⟪gradient (prob.ineqCon j) x, y - x⟫_ℝ) +
          b * (prob.ineqCon j x + ⟪gradient (prob.ineqCon j) x, z - x⟫_ℝ) := by
      conv_lhs => rw [← one_mul (prob.ineqCon j x), ← hab]
      ring
    rw [hlin]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hy.2 j))
      (mul_nonpos_of_nonneg_of_nonpos hb (hz.2 j))

/-- Mangasarian–Fromovitz Constraint Qualification (MFCQ) for `prob` at `x`: the equality
constraint gradients are linearly independent and there exists a direction `d` orthogonal to all
equality gradients and strictly negative against every active inequality gradient. -/
def HasMFCQ (prob : MultiobjectiveProblem n K M P) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  LinearIndependent ℝ (fun i ↦ gradient (prob.eqCon i) x) ∧
    ∃ d : EuclideanSpace ℝ (Fin n), (∀ i, ⟪gradient (prob.eqCon i) x, d⟫_ℝ = 0) ∧
      (∀ j ∈ prob.activeSet x, ⟪gradient (prob.ineqCon j) x, d⟫_ℝ < 0)

theorem hasMFCQ_def (prob : MultiobjectiveProblem n K M P) (x : EuclideanSpace ℝ (Fin n)) :
    prob.HasMFCQ x = (LinearIndependent ℝ (fun i ↦ gradient (prob.eqCon i) x) ∧
      ∃ d : EuclideanSpace ℝ (Fin n), (∀ i, ⟪gradient (prob.eqCon i) x, d⟫_ℝ = 0) ∧
        (∀ j ∈ prob.activeSet x, ⟪gradient (prob.ineqCon j) x, d⟫_ℝ < 0)) := by rfl

@[grind =] theorem hasMFCQ_iff (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) :
    prob.HasMFCQ x ↔ LinearIndependent ℝ (fun i ↦ gradient (prob.eqCon i) x) ∧
      ∃ d : EuclideanSpace ℝ (Fin n), (∀ i, ⟪gradient (prob.eqCon i) x, d⟫_ℝ = 0) ∧
        (∀ j ∈ prob.activeSet x, ⟪gradient (prob.ineqCon j) x, d⟫_ℝ < 0) := Iff.rfl

private lemma gradient_neg_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : E → ℝ) (x : E) : gradient (fun y ↦ -φ y) x = -gradient φ x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [map_neg, toDual_gradient, toDual_gradient]; change fderiv ℝ (-φ) x = -fderiv ℝ φ x
  exact fderiv_neg

/-- Equivalence between `MultiobjectiveProblem.HasMFCQ` and `NonlinearProgram.HasMFCQ`
for `prob.toNonlinearProgram l`. -/
theorem hasMFCQ_iff_nonlinearProgram (prob : MultiobjectiveProblem n K M P) (l : Fin K)
    (x : EuclideanSpace ℝ (Fin n)) : prob.HasMFCQ x ↔ (prob.toNonlinearProgram l).HasMFCQ x := by
  rw [hasMFCQ_iff, NonlinearProgram.hasMFCQ_iff_gradient, prob.toNonlinearProgram_activeSet l x]
  refine and_congr Iff.rfl (exists_congr fun d ↦ and_congr Iff.rfl (forall₂_congr fun j _ ↦ ?_))
  change ⟪gradient (prob.ineqCon j) x, d⟫_ℝ < 0 ↔
    0 < ⟪gradient (fun y ↦ -prob.ineqCon j y) x, d⟫_ℝ
  rw [gradient_neg_eq, inner_neg_left, neg_pos]

private lemma hasMFCQ_iff_constraintNLP (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) : prob.HasMFCQ x ↔ prob.constraintNLP.HasMFCQ x := by
  rw [hasMFCQ_iff, NonlinearProgram.hasMFCQ_iff_gradient, prob.constraintNLP_activeSet x]
  refine and_congr Iff.rfl (exists_congr fun d ↦ and_congr Iff.rfl (forall₂_congr fun j _ ↦ ?_))
  change ⟪gradient (prob.ineqCon j) x, d⟫_ℝ < 0 ↔
    0 < ⟪gradient (fun y ↦ -prob.ineqCon j y) x, d⟫_ℝ
  rw [gradient_neg_eq, inner_neg_left, neg_pos]

/-- Multi-objective Karush–Kuhn–Tucker stationarity at `x`: `x` is feasible, all objective and
constraint functions are Fréchet differentiable at `x`, and there exist convex objective weights
`w ≥ 0` (`∑ w_l = 1`), equality multipliers `μ`, and complementary nonnegative inequality
multipliers `lam ≥ 0` such that the weighted gradient sum vanishes. -/
def IsMultiobjectiveKKT (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  prob.IsFeasible x ∧
    (∀ l, DifferentiableAt ℝ (prob.obj l) x) ∧
    (∀ i, DifferentiableAt ℝ (prob.eqCon i) x) ∧
    (∀ j, DifferentiableAt ℝ (prob.ineqCon j) x) ∧
    ∃ (w : Fin K → ℝ) (μ : Fin M → ℝ) (lam : Fin P → ℝ),
      (∀ l, 0 ≤ w l) ∧ (∑ l, w l = 1) ∧ (∀ j, 0 ≤ lam j) ∧
      (∀ j, lam j * prob.ineqCon j x = 0) ∧
      (∑ l, w l • gradient (prob.obj l) x + ∑ i, μ i • gradient (prob.eqCon i) x +
        ∑ j, lam j • gradient (prob.ineqCon j) x = 0)

theorem isMultiobjectiveKKT_def (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) : prob.IsMultiobjectiveKKT x = (prob.IsFeasible x ∧
      (∀ l, DifferentiableAt ℝ (prob.obj l) x) ∧
      (∀ i, DifferentiableAt ℝ (prob.eqCon i) x) ∧
      (∀ j, DifferentiableAt ℝ (prob.ineqCon j) x) ∧
      ∃ (w : Fin K → ℝ) (μ : Fin M → ℝ) (lam : Fin P → ℝ), (∀ l, 0 ≤ w l) ∧
        (∑ l, w l = 1) ∧ (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * prob.ineqCon j x = 0) ∧
        (∑ l, w l • gradient (prob.obj l) x + ∑ i, μ i • gradient (prob.eqCon i) x +
          ∑ j, lam j • gradient (prob.ineqCon j) x = 0)) := by rfl

@[grind =] theorem isMultiobjectiveKKT_iff (prob : MultiobjectiveProblem n K M P)
    (x : EuclideanSpace ℝ (Fin n)) : prob.IsMultiobjectiveKKT x ↔ prob.IsFeasible x ∧
      (∀ l, DifferentiableAt ℝ (prob.obj l) x) ∧
      (∀ i, DifferentiableAt ℝ (prob.eqCon i) x) ∧
      (∀ j, DifferentiableAt ℝ (prob.ineqCon j) x) ∧
      ∃ (w : Fin K → ℝ) (μ : Fin M → ℝ) (lam : Fin P → ℝ), (∀ l, 0 ≤ w l) ∧
        (∑ l, w l = 1) ∧ (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * prob.ineqCon j x = 0) ∧
        (∑ l, w l • gradient (prob.obj l) x + ∑ i, μ i • gradient (prob.eqCon i) x +
          ∑ j, lam j • gradient (prob.ineqCon j) x = 0) := Iff.rfl

/-- Feasibility projection for `IsMultiobjectiveKKT`. -/
theorem IsMultiobjectiveKKT.isFeasible {prob : MultiobjectiveProblem n K M P}
    {x : EuclideanSpace ℝ (Fin n)} (h : prob.IsMultiobjectiveKKT x) : prob.IsFeasible x := h.1

/-- Objective differentiability projection for `IsMultiobjectiveKKT`. -/
theorem IsMultiobjectiveKKT.differentiableAt_obj {prob : MultiobjectiveProblem n K M P}
    {x : EuclideanSpace ℝ (Fin n)} (h : prob.IsMultiobjectiveKKT x) (l : Fin K) :
    DifferentiableAt ℝ (prob.obj l) x := h.2.1 l

/-- Equality constraint differentiability projection for `IsMultiobjectiveKKT`. -/
theorem IsMultiobjectiveKKT.differentiableAt_eqCon {prob : MultiobjectiveProblem n K M P}
    {x : EuclideanSpace ℝ (Fin n)} (h : prob.IsMultiobjectiveKKT x) (i : Fin M) :
    DifferentiableAt ℝ (prob.eqCon i) x := h.2.2.1 i

/-- Inequality constraint differentiability projection for `IsMultiobjectiveKKT`. -/
theorem IsMultiobjectiveKKT.differentiableAt_ineqCon {prob : MultiobjectiveProblem n K M P}
    {x : EuclideanSpace ℝ (Fin n)} (h : prob.IsMultiobjectiveKKT x) (j : Fin P) :
    DifferentiableAt ℝ (prob.ineqCon j) x := h.2.2.2.1 j

/-- Smoothness and Lipschitz-gradient regularity assumption on a set `S`: there exists an open
neighborhood `U ⊇ S` on which all objective and constraint functions are `C^2`, and each gradient
is Lipschitz continuous on `S`. -/
def AssSmoothOn (prob : MultiobjectiveProblem n K M P)
    (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ S ⊆ U ∧
    (∀ l, ContDiffOn ℝ 2 (prob.obj l) U) ∧ (∀ i, ContDiffOn ℝ 2 (prob.eqCon i) U) ∧
    (∀ j, ContDiffOn ℝ 2 (prob.ineqCon j) U) ∧
    (∀ l, ∃ L, LipschitzOnWith L (gradient (prob.obj l)) S) ∧
    (∀ i, ∃ L, LipschitzOnWith L (gradient (prob.eqCon i)) S) ∧
    (∀ j, ∃ L, LipschitzOnWith L (gradient (prob.ineqCon j)) S)

theorem assSmoothOn_def (prob : MultiobjectiveProblem n K M P)
    (S : Set (EuclideanSpace ℝ (Fin n))) : prob.AssSmoothOn S =
      (∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ S ⊆ U ∧
        (∀ l, ContDiffOn ℝ 2 (prob.obj l) U) ∧ (∀ i, ContDiffOn ℝ 2 (prob.eqCon i) U) ∧
        (∀ j, ContDiffOn ℝ 2 (prob.ineqCon j) U) ∧
        (∀ l, ∃ L, LipschitzOnWith L (gradient (prob.obj l)) S) ∧
        (∀ i, ∃ L, LipschitzOnWith L (gradient (prob.eqCon i)) S) ∧
        (∀ j, ∃ L, LipschitzOnWith L (gradient (prob.ineqCon j)) S)) := by rfl

@[grind =] theorem assSmoothOn_iff (prob : MultiobjectiveProblem n K M P)
    (S : Set (EuclideanSpace ℝ (Fin n))) : prob.AssSmoothOn S ↔
      ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ S ⊆ U ∧
        (∀ l, ContDiffOn ℝ 2 (prob.obj l) U) ∧ (∀ i, ContDiffOn ℝ 2 (prob.eqCon i) U) ∧
        (∀ j, ContDiffOn ℝ 2 (prob.ineqCon j) U) ∧
        (∀ l, ∃ L, LipschitzOnWith L (gradient (prob.obj l)) S) ∧
        (∀ i, ∃ L, LipschitzOnWith L (gradient (prob.eqCon i)) S) ∧
        (∀ j, ∃ L, LipschitzOnWith L (gradient (prob.ineqCon j)) S) := Iff.rfl

/-- Objective `C^2` regularity at `x ∈ S` extracted from `AssSmoothOn`. -/
theorem AssSmoothOn.contDiffAt_obj {prob : MultiobjectiveProblem n K M P}
    {S : Set (EuclideanSpace ℝ (Fin n))} (h : prob.AssSmoothOn S)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (l : Fin K) : ContDiffAt ℝ 2 (prob.obj l) x := by
  obtain ⟨U, hU, hSU, hf, -⟩ := h; exact (hf l).contDiffAt (hU.mem_nhds (hSU hx))

/-- Equality constraint `C^2` regularity at `x ∈ S` extracted from `AssSmoothOn`. -/
theorem AssSmoothOn.contDiffAt_eqCon {prob : MultiobjectiveProblem n K M P}
    {S : Set (EuclideanSpace ℝ (Fin n))} (h : prob.AssSmoothOn S)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (i : Fin M) : ContDiffAt ℝ 2 (prob.eqCon i) x := by
  obtain ⟨U, hU, hSU, _, hh, -⟩ := h; exact (hh i).contDiffAt (hU.mem_nhds (hSU hx))

/-- Inequality constraint `C^2` regularity at `x ∈ S` extracted from `AssSmoothOn`. -/
theorem AssSmoothOn.contDiffAt_ineqCon {prob : MultiobjectiveProblem n K M P}
    {S : Set (EuclideanSpace ℝ (Fin n))} (h : prob.AssSmoothOn S)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (j : Fin P) :
    ContDiffAt ℝ 2 (prob.ineqCon j) x := by
  obtain ⟨U, hU, hSU, _, _, hg, -⟩ := h; exact (hg j).contDiffAt (hU.mem_nhds (hSU hx))

/-- Objective differentiability at `x ∈ S` extracted from `AssSmoothOn`. -/
theorem AssSmoothOn.differentiableAt_obj {prob : MultiobjectiveProblem n K M P}
    {S : Set (EuclideanSpace ℝ (Fin n))} (h : prob.AssSmoothOn S)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (l : Fin K) :
    DifferentiableAt ℝ (prob.obj l) x := (h.contDiffAt_obj hx l).differentiableAt (by norm_num)

/-- Equality constraint differentiability at `x ∈ S` extracted from `AssSmoothOn`. -/
theorem AssSmoothOn.differentiableAt_eqCon {prob : MultiobjectiveProblem n K M P}
    {S : Set (EuclideanSpace ℝ (Fin n))} (h : prob.AssSmoothOn S)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (i : Fin M) :
    DifferentiableAt ℝ (prob.eqCon i) x := (h.contDiffAt_eqCon hx i).differentiableAt (by norm_num)

/-- Inequality constraint differentiability at `x ∈ S` extracted from `AssSmoothOn`. -/
theorem AssSmoothOn.differentiableAt_ineqCon {prob : MultiobjectiveProblem n K M P}
    {S : Set (EuclideanSpace ℝ (Fin n))} (h : prob.AssSmoothOn S)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (j : Fin P) :
    DifferentiableAt ℝ (prob.ineqCon j) x :=
  (h.contDiffAt_ineqCon hx j).differentiableAt (by norm_num)

private lemma kkt_weighted_inner_nonneg {prob : MultiobjectiveProblem n K M P}
    {x d : EuclideanSpace ℝ (Fin n)} {w : Fin K → ℝ} {μ : Fin M → ℝ} {lam : Fin P → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j) (hcomp : ∀ j, lam j * prob.ineqCon j x = 0)
    (hstat : ∑ l, w l • gradient (prob.obj l) x + ∑ i, μ i • gradient (prob.eqCon i) x +
      ∑ j, lam j • gradient (prob.ineqCon j) x = 0)
    (hdEq : ∀ i, ⟪gradient (prob.eqCon i) x, d⟫_ℝ = 0)
    (hdIneq : ∀ j ∈ prob.activeSet x, ⟪gradient (prob.ineqCon j) x, d⟫_ℝ ≤ 0) :
    0 ≤ ∑ l, w l * ⟪gradient (prob.obj l) x, d⟫_ℝ := by
  have hinner := congrArg (fun v ↦ ⟪v, d⟫_ℝ) hstat
  rw [inner_zero_left, inner_add_left, inner_add_left] at hinner
  simp only [sum_inner, real_inner_smul_left] at hinner
  have hEq0 : ∑ i, μ i * ⟪gradient (prob.eqCon i) x, d⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hdEq i, mul_zero]
  have hIneq0 : ∑ j, lam j * ⟪gradient (prob.ineqCon j) x, d⟫_ℝ ≤ 0 := by
    refine Finset.sum_nonpos fun j _ ↦ ?_
    by_cases hj : j ∈ prob.activeSet x
    · exact mul_nonpos_of_nonneg_of_nonpos (hlam_nn j) (hdIneq j hj)
    · rw [(mul_eq_zero.1 (hcomp j)).resolve_right hj, zero_mul]
  linarith

/-- Any multi-objective KKT point is Pareto critical. -/
theorem IsMultiobjectiveKKT.isParetoCritical [NeZero K]
    {prob : MultiobjectiveProblem n K M P} {x : EuclideanSpace ℝ (Fin n)}
    (hkkt : prob.IsMultiobjectiveKKT x) : prob.IsParetoCritical x := by
  obtain ⟨hx, hObj, hEq, hIneq, w, μ, lam, hw_nn, hw_sum, hlam_nn, hcomp, hstat⟩ := hkkt
  refine ⟨hx, hObj, fun d hd hlt ↦ ?_⟩
  have hd_tan : d ∈ prob.linearizedTangentSet x := by
    rw [prob.constraintNLP_linearizedFeasibleCone x]
    apply NonlinearProgram.tangentConeAt_feasibleSet_subset_linearizedFeasibleCone
      prob.constraintNLP
    · rw [NonlinearProgram.isFeasible_iff]; simpa [constraintNLP, isFeasible_iff] using hx
    · exact hEq
    · exact fun j ↦ (hIneq j).neg
    · rwa [prob.constraintNLP_feasibleSet]
  have hsum_nonneg := kkt_weighted_inner_nonneg hlam_nn hcomp hstat hd_tan.1 hd_tan.2
  let Mval : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun l ↦ ⟪gradient (prob.obj l) x, d⟫_ℝ)
  have hM_neg : Mval < 0 := (Finset.sup'_lt_iff Finset.univ_nonempty).2 fun l _ ↦ hlt l
  have hsum_neg : ∑ l, w l * ⟪gradient (prob.obj l) x, d⟫_ℝ < 0 := calc
    ∑ l, w l * ⟪gradient (prob.obj l) x, d⟫_ℝ ≤ ∑ l, w l * Mval := Finset.sum_le_sum fun l _ ↦
      mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ ⟪gradient (prob.obj k) x, d⟫_ℝ)
        (Finset.mem_univ l)) (hw_nn l)
    _ = (∑ l, w l) * Mval := by rw [← Finset.sum_mul]
    _ = Mval := by rw [hw_sum, one_mul]
    _ < 0 := hM_neg
  linarith

/-- Under `HasMFCQ` and strict differentiability of equality constraints (with differentiable
inequalities) at a feasible point `x`, the Bouligand tangent cone equals
`prob.linearizedTangentSet x`. -/
theorem tangentConeAt_feasibleSet_eq_linearizedTangentSet_of_hasMFCQ
    {prob : MultiobjectiveProblem n K M P} {x : EuclideanSpace ℝ (Fin n)}
    (hx : prob.IsFeasible x)
    (hEq : ∀ i, HasStrictFDerivAt (prob.eqCon i) (fderiv ℝ (prob.eqCon i) x) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (prob.ineqCon j) x) (hmfcq : prob.HasMFCQ x) :
    tangentConeAt ℝ≥0 prob.feasibleSet x = prob.linearizedTangentSet x := by
  rw [← prob.constraintNLP_feasibleSet, prob.constraintNLP_linearizedFeasibleCone x]
  refine NonlinearProgram.tangentConeAt_feasibleSet_eq_linearizedFeasibleCone_of_hasMFCQ
    prob.constraintNLP ?_ hEq (fun j ↦ (hIneq j).neg) ((prob.hasMFCQ_iff_constraintNLP x).mp hmfcq)
  rw [NonlinearProgram.isFeasible_iff]
  simpa [constraintNLP, isFeasible_iff] using hx

end BridgeAndCones

end MultiobjectiveProblem

/-! ### 3. Fermat's Theorem and Tangent-Cone Criticality Subproblem -/

section FermatsTheorem

variable {n K M P : ℕ}

private lemma tendsto_smul_sub_of_differentiableAt {E α : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {l : Filter α} {c : α → ℝ≥0} {y : α → E} {d : E}
    (hy₀ : Tendsto y l (𝓝 0)) (hcy : Tendsto (fun k ↦ (c k : ℝ≥0) • y k) l (𝓝 d))
    {x : E} {φ : E → ℝ} (hφ : DifferentiableAt ℝ φ x) :
    Tendsto (fun k ↦ (c k : ℝ) * (φ (x + y k) - φ x)) l (𝓝 (fderiv ℝ φ x d)) := by
  have hxy : Tendsto (fun k ↦ x + y k) l (𝓝 x) := by simpa using tendsto_const_nhds.add hy₀
  have ho := (hφ.hasFDerivAt.isLittleO).comp_tendsto hxy
  have h1 : Tendsto (fun k ↦ (c k : ℝ) * fderiv ℝ φ x (y k)) l (𝓝 (fderiv ℝ φ x d)) :=
    (((fderiv ℝ φ x).continuous.tendsto d).comp hcy).congr fun k ↦ by
      change fderiv ℝ φ x ((c k : ℝ) • y k) = _; rw [map_smul, smul_eq_mul]
  have hrem : Tendsto (fun k ↦ (c k : ℝ) * (φ (x + y k) - φ x - fderiv ℝ φ x (y k))) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hbound_c : ∀ᶠ k in l, ‖(c k : ℝ) • y k‖ ≤ ‖d‖ + 1 :=
      (((continuous_norm.tendsto d).comp hcy).eventually
        (Iio_mem_nhds (lt_add_one ‖d‖))).mono fun _ h ↦ h.le
    let δ : ℝ := ε / (‖d‖ + 2)
    filter_upwards [hbound_c, ho.bound (div_pos hε (by positivity) : 0 < δ)] with k hck hyk
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg (c k).coe_nonneg]
    have hnorm_ck : (c k : ℝ) * ‖y k‖ ≤ ‖d‖ + 1 := by
      simpa [norm_smul, Real.norm_of_nonneg (c k).coe_nonneg] using hck
    have hyk' : |φ (x + y k) - φ x - fderiv ℝ φ x (y k)| ≤ δ * ‖y k‖ := by
      simpa [Real.norm_eq_abs, add_sub_cancel_left] using hyk
    calc (c k : ℝ) * |φ (x + y k) - φ x - fderiv ℝ φ x (y k)|
        ≤ δ * ((c k : ℝ) * ‖y k‖) := by
          linarith [mul_le_mul_of_nonneg_left hyk' (c k).coe_nonneg]
      _ ≤ δ * (‖d‖ + 1) := mul_le_mul_of_nonneg_left hnorm_ck (div_pos hε (by positivity)).le
      _ < ε := by
          dsimp only [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg d]
  have hsum := h1.add hrem
  rw [add_zero] at hsum
  exact hsum.congr fun k ↦ by ring

private lemma bddBelow_maxInner_of_bounded {n K : ℕ} [NeZero K]
    (g : Fin K → EuclideanSpace ℝ (Fin n)) {D : Set (EuclideanSpace ℝ (Fin n))}
    {C : ℝ} (hC : ∀ d ∈ D, ‖d‖ ≤ C) :
    BddBelow {val : ℝ | ∃ d ∈ D,
      val = Finset.univ.sup' Finset.univ_nonempty (fun l ↦ ⟪g l, d⟫_ℝ)} := by
  refine ⟨-(‖g 0‖ * max 0 C), ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  have h0 := Finset.le_sup' (fun l ↦ ⟪g l, d⟫_ℝ) (Finset.mem_univ (0 : Fin K))
  have hcs : |⟪g 0, d⟫_ℝ| ≤ ‖g 0‖ * ‖d‖ := abs_real_inner_le_norm _ _
  have hdC : ‖d‖ ≤ max 0 C := (hC d hd).trans (le_max_right 0 C)
  have hmul : ‖g 0‖ * ‖d‖ ≤ ‖g 0‖ * max 0 C := mul_le_mul_of_nonneg_left hdC (norm_nonneg _)
  have h1 : -(‖g 0‖ * max 0 C) ≤ ⟪g 0, d⟫_ℝ := by
    have := neg_abs_le ⟪g 0, d⟫_ℝ
    linarith
  exact h1.trans h0

/-- **Fermat's Theorem for constrained multi-objective optimization (differentiable form)**:
if `K > 0`, `xStar` is locally Pareto-optimal for `prob`, and every objective is Fréchet
differentiable at `xStar`, then `xStar` is Pareto-critical (`prob.IsParetoCritical xStar`). -/
theorem MultiobjectiveProblem.IsLocallyParetoOptimal.isParetoCritical_of_differentiableAt
    [NeZero K] {prob : MultiobjectiveProblem n K M P} {xStar : EuclideanSpace ℝ (Fin n)}
    (hloc : prob.IsLocallyParetoOptimal xStar)
    (hdiff : ∀ l, DifferentiableAt ℝ (prob.obj l) xStar) :
    prob.IsParetoCritical xStar := by
  obtain ⟨hx, N, hN, hEff⟩ := (prob.isLocallyParetoOptimal_iff xStar).mp hloc
  refine ⟨hx, hdiff, fun d hd_tan hd_lt ↦ ?_⟩
  have hd_ne : d ≠ 0 := by
    intro h0
    have hlt0 := hd_lt 0
    rw [h0, inner_zero_right] at hlt0
    exact lt_irrefl 0 hlt0
  rcases exists_fun_of_mem_tangentConeAt hd_tan with ⟨α, l, hl, c, y, hy₀, hys, hcy⟩
  have hc_pos : ∀ᶠ k in l, (0 : ℝ) < c k := by
    have hne0 : ∀ᶠ k in l, (c k : ℝ≥0) • y k ≠ 0 := hcy.eventually (isOpen_ne.mem_nhds hd_ne)
    refine hne0.mono fun k hk ↦ ?_
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr fun h0 ↦ hk (by simp [h0]))
  have hxy_N : ∀ᶠ k in l, xStar + y k ∈ N := by
    have hxy : Tendsto (fun k ↦ xStar + y k) l (𝓝 xStar) := by
      simpa using tendsto_const_nhds.add hy₀
    exact hxy.eventually hN
  have hev_obj : ∀ lIdx : Fin K, ∀ᶠ k in l, prob.obj lIdx (xStar + y k) < prob.obj lIdx xStar :=
    fun lIdx ↦ by
      have hlim := tendsto_smul_sub_of_differentiableAt hy₀ hcy (hdiff lIdx)
      rw [← MultiobjectiveProblem.inner_gradient_eq_fderiv] at hlim
      have hprod_neg : ∀ᶠ k in l, (c k : ℝ) * (prob.obj lIdx (xStar + y k) -
          prob.obj lIdx xStar) < 0 := hlim.eventually (Iio_mem_nhds (hd_lt lIdx))
      filter_upwards [hc_pos, hprod_neg] with k hck hpk
      have hsub : prob.obj lIdx (xStar + y k) - prob.obj lIdx xStar < 0 := by
        nlinarith [inv_pos.mpr hck, mul_inv_cancel₀ hck.ne']
      linarith
  have hev_all : ∀ᶠ k in l, ∀ lIdx : Fin K,
      prob.obj lIdx (xStar + y k) < prob.obj lIdx xStar := Filter.eventually_all.mpr hev_obj
  obtain ⟨k, hfeas_k, hN_k, hlt_k⟩ := (hys.and (hxy_N.and hev_all)).exists
  have hlt_pi : (fun lIdx ↦ prob.obj lIdx (xStar + y k)) < (fun lIdx ↦ prob.obj lIdx xStar) :=
    Pi.lt_def.mpr ⟨fun lIdx ↦ (hlt_k lIdx).le, 0, hlt_k 0⟩
  exact hEff.not_lt ⟨hfeas_k, hN_k⟩ hlt_pi

/-- **Fermat's Theorem (Theorem 1, `.tex:607-617`)**: under the smoothness assumption
`AssSmoothOn` on `prob.feasibleSet`, every locally Pareto-optimal point is Pareto-critical. -/
theorem fermats_theorem [NeZero K] {prob : MultiobjectiveProblem n K M P}
    (hSmooth : prob.AssSmoothOn prob.feasibleSet) {xStar : EuclideanSpace ℝ (Fin n)}
    (hloc : prob.IsLocallyParetoOptimal xStar) :
    prob.IsParetoCritical xStar :=
  hloc.isParetoCritical_of_differentiableAt fun l ↦
    hSmooth.differentiableAt_obj hloc.isFeasible l

private lemma smul_mem_posTangentConeAt_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {x d : E} (hd : d ∈ tangentConeAt ℝ≥0 S x) (t : ℝ≥0) :
    t • d ∈ tangentConeAt ℝ≥0 S x := by
  rcases exists_fun_of_mem_tangentConeAt hd with ⟨_, l, hl, c, y, hy₀, hys, hcy⟩
  refine mem_tangentConeAt_of_seq l (fun k ↦ t * c k) y hy₀ hys ?_
  simpa only [Function.comp_def, mul_smul] using ((continuous_const_smul t).tendsto d).comp hcy

/-- Optimal value `- min { max_l ⟪∇ f_l(x), d⟫ | d ∈ T_X(x), ‖d‖ ≤ 1 }` of the unit-ball
tangent-cone descent subproblem at `x`. -/
noncomputable def MultiobjectiveProblem.tangentSubproblemValue
    (prob : MultiobjectiveProblem n K M P) [NeZero K] (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  - sInf {val : ℝ | ∃ d ∈ tangentConeAt ℝ≥0 prob.feasibleSet x ∩ Metric.closedBall 0 1,
    val = Finset.univ.sup' Finset.univ_nonempty (fun l ↦ ⟪gradient (prob.obj l) x, d⟫_ℝ)}

theorem MultiobjectiveProblem.tangentSubproblemValue_def
    (prob : MultiobjectiveProblem n K M P) [NeZero K] (x : EuclideanSpace ℝ (Fin n)) :
    prob.tangentSubproblemValue x =
      - sInf {val : ℝ | ∃ d ∈ tangentConeAt ℝ≥0 prob.feasibleSet x ∩ Metric.closedBall 0 1,
        val = Finset.univ.sup' Finset.univ_nonempty
          (fun l ↦ ⟪gradient (prob.obj l) x, d⟫_ℝ)} := by rfl

/-- At a feasible point `x`, `prob.tangentSubproblemValue x` is nonnegative. -/
theorem MultiobjectiveProblem.tangentSubproblemValue_nonneg
    (prob : MultiobjectiveProblem n K M P) [NeZero K]
    {x : EuclideanSpace ℝ (Fin n)} (hx : prob.IsFeasible x) :
    0 ≤ prob.tangentSubproblemValue x := by
  let D : Set (EuclideanSpace ℝ (Fin n)) :=
    tangentConeAt ℝ≥0 prob.feasibleSet x ∩ Metric.closedBall 0 1
  have h0S : (0 : ℝ) ∈ {val : ℝ | ∃ d ∈ D,
      val = Finset.univ.sup' Finset.univ_nonempty (fun l ↦ ⟪gradient (prob.obj l) x, d⟫_ℝ)} :=
    ⟨0, ⟨zero_mem_tangentConeAt (subset_closure hx), Metric.mem_closedBall_self zero_le_one⟩,
      by simp⟩
  have hbdd := bddBelow_maxInner_of_bounded (D := D) (fun l ↦ gradient (prob.obj l) x)
    (C := 1) fun d hd ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hd.2
  change 0 ≤ -sInf {val : ℝ | ∃ d ∈ D,
    val = Finset.univ.sup' Finset.univ_nonempty (fun l ↦ ⟪gradient (prob.obj l) x, d⟫_ℝ)}
  exact neg_nonneg.mpr (csInf_le hbdd h0S)

/-- When all objectives are Fréchet differentiable at `x`, `x` is Pareto-critical iff it is
feasible and `tangentSubproblemValue x = 0`. -/
theorem MultiobjectiveProblem.isParetoCritical_iff_tangentSubproblemValue_eq_zero
    (prob : MultiobjectiveProblem n K M P) [NeZero K] (x : EuclideanSpace ℝ (Fin n))
    (hObj : ∀ l, DifferentiableAt ℝ (prob.obj l) x) :
    prob.IsParetoCritical x ↔ prob.IsFeasible x ∧ prob.tangentSubproblemValue x = 0 := by
  rw [prob.isParetoCritical_iff x]
  refine ⟨fun ⟨hx, _, hcrit⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hval⟩ ↦ ⟨hx, hObj, ?_⟩⟩
  · let D : Set (EuclideanSpace ℝ (Fin n)) :=
      tangentConeAt ℝ≥0 prob.feasibleSet x ∩ Metric.closedBall 0 1
    let S : Set ℝ := {val : ℝ | ∃ d ∈ D,
      val = Finset.univ.sup' Finset.univ_nonempty (fun l ↦ ⟪gradient (prob.obj l) x, d⟫_ℝ)}
    have h0S : (0 : ℝ) ∈ S :=
      ⟨0, ⟨zero_mem_tangentConeAt (subset_closure hx), Metric.mem_closedBall_self zero_le_one⟩,
        by simp⟩
    have hbdd : BddBelow S :=
      bddBelow_maxInner_of_bounded (D := D) (fun l ↦ gradient (prob.obj l) x)
        (C := 1) fun d hd ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hd.2
    have hsInf : 0 ≤ sInf S := by
      refine le_csInf ⟨0, h0S⟩ ?_
      rintro _ ⟨d, hd, rfl⟩
      by_contra hlt
      push Not at hlt
      rw [Finset.sup'_lt_iff] at hlt
      exact hcrit d hd.1 fun l ↦ hlt l (Finset.mem_univ l)
    have hle0 : sInf S ≤ 0 := csInf_le hbdd h0S
    change -sInf S = 0
    linarith
  · intro d hd hlt
    let D : Set (EuclideanSpace ℝ (Fin n)) :=
      tangentConeAt ℝ≥0 prob.feasibleSet x ∩ Metric.closedBall 0 1
    let S : Set ℝ := {val : ℝ | ∃ d ∈ D,
      val = Finset.univ.sup' Finset.univ_nonempty (fun l ↦ ⟪gradient (prob.obj l) x, d⟫_ℝ)}
    have hbdd : BddBelow S :=
      bddBelow_maxInner_of_bounded (D := D) (fun l ↦ gradient (prob.obj l) x)
        (C := 1) fun d hd ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hd.2
    change -sInf S = 0 at hval
    have hsInf0 : sInf S = 0 := by linarith
    by_cases hd0 : d = 0
    · have h0 := hlt 0
      rw [hd0, inner_zero_right] at h0
      exact lt_irrefl 0 h0
    · have hnorm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
      let t : ℝ≥0 := ⟨‖d‖⁻¹, inv_nonneg.mpr hnorm_pos.le⟩
      have htd_norm : t • d ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        change ‖(‖d‖⁻¹ : ℝ) • d‖ ≤ 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      let val : ℝ := Finset.univ.sup' Finset.univ_nonempty
        (fun l ↦ ⟪gradient (prob.obj l) x, t • d⟫_ℝ)
      have hval_S : val ∈ S := ⟨t • d, ⟨smul_mem_posTangentConeAt_local hd t, htd_norm⟩, rfl⟩
      have hval_nonneg : 0 ≤ val := hsInf0 ▸ csInf_le hbdd hval_S
      have hval_neg : val < 0 := by
        rw [Finset.sup'_lt_iff]
        intro l _
        change ⟪gradient (prob.obj l) x, (‖d‖⁻¹ : ℝ) • d⟫_ℝ < 0
        rw [inner_smul_right]
        exact mul_neg_of_pos_of_neg (inv_pos.mpr hnorm_pos) (hlt l)
      linarith

end FermatsTheorem

/-! ### 4. Linearized Subproblem Optimality Implies KKT (Theorem 2, `.tex:669-786`) -/

section LinearSubproblemKKT

variable {n K M P : ℕ}

/-- The supremum `ℓ_∞` norm on `EuclideanSpace ℝ (Fin n)` packaged as a `Seminorm`. -/
noncomputable def normInfSeminorm (n : ℕ) : Seminorm ℝ (EuclideanSpace ℝ (Fin n)) :=
  Seminorm.of (fun d ↦ ‖WithLp.ofLp d‖)
    (fun x y ↦ norm_add_le (WithLp.ofLp x) (WithLp.ofLp y))
    (fun a x ↦ by rw [WithLp.ofLp_smul, norm_smul, Real.norm_eq_abs])

lemma normInfSeminorm_def (n : ℕ) :
    ⇑(normInfSeminorm n) = fun x : EuclideanSpace ℝ (Fin n) ↦ ‖WithLp.ofLp x‖ := by rfl

@[simp, grind =]
theorem normInfSeminorm_apply (n : ℕ) (d : EuclideanSpace ℝ (Fin n)) :
    normInfSeminorm n d = ‖WithLp.ofLp d‖ := by rfl

/-- Coordinatewise bound `|d i| ≤ normInfSeminorm n d`. -/
theorem abs_le_normInfSeminorm (d : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |d i| ≤ normInfSeminorm n d :=
  norm_le_pi_norm (WithLp.ofLp d) i

@[grind =]
theorem normInfSeminorm_le_iff {d : EuclideanSpace ℝ (Fin n)} {c : ℝ} (hc : 0 ≤ c) :
    normInfSeminorm n d ≤ c ↔ ∀ i, |d i| ≤ c := by
  rw [normInfSeminorm_apply, pi_norm_le_iff_of_nonneg hc]
  rfl

/-- Euclidean norm bound in terms of `normInfSeminorm`: `‖d‖ ≤ √n * normInfSeminorm n d`. -/
theorem norm_le_sqrt_mul_normInfSeminorm (d : EuclideanSpace ℝ (Fin n)) :
    ‖d‖ ≤ Real.sqrt n * normInfSeminorm n d := by
  rw [← sq_le_sq₀ (norm_nonneg d) (mul_nonneg (Real.sqrt_nonneg n) (apply_nonneg _ _))]
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc ∑ i : Fin n, ‖d i‖ ^ 2
      ≤ ∑ _i : Fin n, (normInfSeminorm n d) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_normInfSeminorm d i) 2
    _ = (n : ℝ) * (normInfSeminorm n d) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Optimal value `- min { max_l ⟪∇ f_l(x), d⟫ | x + d ∈ ℒ(x), ν d ≤ 1 }` of the exact
linearized subproblem at `x` with respect to a seminorm `ν`. -/
noncomputable def MultiobjectiveProblem.exactLinSubproblemValue
    (prob : MultiobjectiveProblem n K M P) [NeZero K]
    (x : EuclideanSpace ℝ (Fin n)) (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  - sInf {val : ℝ | ∃ d ∈ {d | x + d ∈ prob.linearizedFeasibleSet x} ∩ {d | ν d ≤ 1},
    val = Finset.univ.sup' Finset.univ_nonempty (fun l ↦ ⟪gradient (prob.obj l) x, d⟫_ℝ)}

theorem MultiobjectiveProblem.exactLinSubproblemValue_def
    (prob : MultiobjectiveProblem n K M P) [NeZero K]
    (x : EuclideanSpace ℝ (Fin n)) (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) :
    prob.exactLinSubproblemValue x ν =
      - sInf {val : ℝ | ∃ d ∈ {d | x + d ∈ prob.linearizedFeasibleSet x} ∩ {d | ν d ≤ 1},
        val = Finset.univ.sup' Finset.univ_nonempty
          (fun l ↦ ⟪gradient (prob.obj l) x, d⟫_ℝ)} := by rfl

/-- At a feasible point `x`, `prob.exactLinSubproblemValue x ν` is nonnegative whenever the
`ν`-unit ball `{d | ν d ≤ 1}` is norm-bounded. -/
theorem MultiobjectiveProblem.exactLinSubproblemValue_nonneg
    (prob : MultiobjectiveProblem n K M P) [NeZero K]
    {x : EuclideanSpace ℝ (Fin n)} (hx : prob.IsFeasible x)
    {ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))} (hν : ∃ C : ℝ, ∀ d, ν d ≤ 1 → ‖d‖ ≤ C) :
    0 ≤ prob.exactLinSubproblemValue x ν := by
  obtain ⟨C, hC⟩ := hν
  let D : Set (EuclideanSpace ℝ (Fin n)) :=
    {d | x + d ∈ prob.linearizedFeasibleSet x} ∩ {d | ν d ≤ 1}
  let S : Set ℝ := {val : ℝ | ∃ d ∈ D,
    val = Finset.univ.sup' Finset.univ_nonempty (fun l ↦ ⟪gradient (prob.obj l) x, d⟫_ℝ)}
  have h0S : (0 : ℝ) ∈ S :=
    ⟨0, ⟨by simpa using prob.mem_linearizedFeasibleSet_self hx, by simp⟩, by simp⟩
  have hbdd : BddBelow S :=
    bddBelow_maxInner_of_bounded (D := D) (fun l ↦ gradient (prob.obj l) x) (fun d hd ↦ hC d hd.2)
  change 0 ≤ -sInf S
  exact neg_nonneg.mpr (csInf_le hbdd h0S)

private abbrev LinRow (n K M P : ℕ) :=
  Fin n ⊕ Fin n ⊕ Fin K ⊕ Fin M ⊕ Fin M ⊕ Fin P ⊕ Unit

private lemma euclidean_sum_mul_eq_inner (u v : EuclideanSpace ℝ (Fin n)) :
    (∑ k : Fin n, u k * v k) = ⟪u, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

/-- **LP duality core for linearized multi-objective subproblems**: if `K > 0`, `x` is feasible,
all objective and constraint functions are Fréchet differentiable at `x`, and every direction `d`
with `x + d ∈ prob.linearizedFeasibleSet x` and `normInfSeminorm n d ≤ 1` satisfies
`0 ≤ max_l ⟪∇ f_l(x), d⟫`, then `prob.IsMultiobjectiveKKT x` holds. -/
theorem isMultiobjectiveKKT_of_forall_linearized_nonneg [NeZero K]
    {prob : MultiobjectiveProblem n K M P} {x : EuclideanSpace ℝ (Fin n)}
    (hx : prob.IsFeasible x)
    (hObj : ∀ l, DifferentiableAt ℝ (prob.obj l) x)
    (hEq : ∀ i, DifferentiableAt ℝ (prob.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (prob.ineqCon j) x)
    (hsub : ∀ d, x + d ∈ prob.linearizedFeasibleSet x → normInfSeminorm n d ≤ 1 →
      0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun l ↦ ⟪gradient (prob.obj l) x, d⟫_ℝ)) :
    prob.IsMultiobjectiveKKT x := by
  classical
  let A : Matrix (LinRow n K M P) (Fin n ⊕ Unit) ℝ := Matrix.of fun r c ↦
    match r, c with
    | .inl k, .inl j => if k = j then (-1 : ℝ) else 0
    | .inl _, .inr () => 0
    | .inr (.inl k), .inl j => if k = j then (1 : ℝ) else 0
    | .inr (.inl _), .inr () => 0
    | .inr (.inr (.inl l)), .inl j => gradient (prob.obj l) x j
    | .inr (.inr (.inl _)), .inr () => 1
    | .inr (.inr (.inr (.inl i))), .inl j => gradient (prob.eqCon i) x j
    | .inr (.inr (.inr (.inl _))), .inr () => 0
    | .inr (.inr (.inr (.inr (.inl i)))), .inl j => -(gradient (prob.eqCon i) x j)
    | .inr (.inr (.inr (.inr (.inl _)))), .inr () => 0
    | .inr (.inr (.inr (.inr (.inr (.inl j'))))), .inl j => gradient (prob.ineqCon j') x j
    | .inr (.inr (.inr (.inr (.inr (.inl _))))), .inr () => 0
    | .inr (.inr (.inr (.inr (.inr (.inr ()))))), .inl _ => 0
    | .inr (.inr (.inr (.inr (.inr (.inr ()))))), .inr () => -1
  let b : LinRow n K M P → ℝ := fun r ↦
    match r with
    | .inl _ => 1
    | .inr (.inl _) => 1
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr (.inl _))) => 0
    | .inr (.inr (.inr (.inr (.inl _)))) => 0
    | .inr (.inr (.inr (.inr (.inr (.inl j))))) => -prob.ineqCon j x
    | .inr (.inr (.inr (.inr (.inr (.inr ()))))) => 0
  let objVec : Fin n ⊕ Unit → ℝ := Sum.elim 0 (fun _ ↦ 1)
  have hne : ∃ z : Fin n ⊕ Unit → ℝ, A *ᵥ z ≤ b := by
    refine ⟨0, fun r ↦ ?_⟩
    rw [Matrix.mulVec_zero]
    rcases r with k | k | l | i | i | j | _ <;> simp [b, hx.2]
  have hbound : ∀ z : Fin n ⊕ Unit → ℝ, A *ᵥ z ≤ b → objVec ⬝ᵥ z ≤ 0 := by
    intro z hz
    let d : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k ↦ z (Sum.inl k))
    let β : ℝ := z (Sum.inr ())
    have hobj_eq : objVec ⬝ᵥ z = β := by simp [objVec, β, dotProduct, Fintype.sum_sum_type]
    rw [hobj_eq]
    have hd_norm : normInfSeminorm n d ≤ 1 := by
      rw [normInfSeminorm_le_iff zero_le_one]
      intro k
      have hk1 : (A *ᵥ z) (Sum.inl k) ≤ 1 := hz (Sum.inl k)
      have hk2 : (A *ᵥ z) (Sum.inr (Sum.inl k)) ≤ 1 := hz (Sum.inr (Sum.inl k))
      simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        Fintype.sum_unique, zero_mul, add_zero, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte] at hk1 hk2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hd_lin : x + d ∈ prob.linearizedFeasibleSet x := by
      rw [MultiobjectiveProblem.mem_linearizedFeasibleSet_iff]
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have hi1 : (A *ᵥ z) (.inr (.inr (.inr (.inl i)))) ≤ 0 := hz (.inr (.inr (.inr (.inl i))))
        have hi2 : (A *ᵥ z) (.inr (.inr (.inr (.inr (.inl i))))) ≤ 0 :=
          hz (.inr (.inr (.inr (.inr (.inl i)))))
        simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
          Fintype.sum_unique, zero_mul, add_zero, neg_mul, Finset.sum_neg_distrib] at hi1 hi2
        have hdot := euclidean_sum_mul_eq_inner (gradient (prob.eqCon i) x) d
        change (∑ k : Fin n, (gradient (prob.eqCon i) x).ofLp k * z (Sum.inl k)) =
          ⟪gradient (prob.eqCon i) x, d⟫_ℝ at hdot
        rw [add_sub_cancel_left, hx.1 i, zero_add]
        linarith
      · have hj1 : (A *ᵥ z) (.inr (.inr (.inr (.inr (.inr (.inl j)))))) ≤ -prob.ineqCon j x :=
          hz (.inr (.inr (.inr (.inr (.inr (.inl j))))))
        simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
          Fintype.sum_unique, zero_mul, add_zero] at hj1
        have hdot := euclidean_sum_mul_eq_inner (gradient (prob.ineqCon j) x) d
        change (∑ k : Fin n, (gradient (prob.ineqCon j) x).ofLp k * z (Sum.inl k)) =
          ⟪gradient (prob.ineqCon j) x, d⟫_ℝ at hdot
        rw [add_sub_cancel_left]
        linarith
    obtain ⟨l, -, hl⟩ := (Finset.le_sup'_iff Finset.univ_nonempty).mp (hsub d hd_lin hd_norm)
    have hfl : (A *ᵥ z) (.inr (.inr (.inl l))) ≤ 0 := hz (.inr (.inr (.inl l)))
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      Fintype.sum_unique, one_mul] at hfl
    have hdot := euclidean_sum_mul_eq_inner (gradient (prob.obj l) x) d
    change (∑ k : Fin n, (gradient (prob.obj l) x).ofLp k * z (Sum.inl k)) =
      ⟪gradient (prob.obj l) x, d⟫_ℝ at hdot
    linarith
  obtain ⟨u, hu0, hAu, hub⟩ := (A.farkas_affine hne objVec 0).mp hbound
  let y1 : Fin n → ℝ := fun k ↦ u (.inl k)
  let y2 : Fin n → ℝ := fun k ↦ u (.inr (.inl k))
  let y3 : Fin K → ℝ := fun l ↦ u (.inr (.inr (.inl l)))
  let y4 : Fin M → ℝ := fun i ↦ u (.inr (.inr (.inr (.inl i)))) -
    u (.inr (.inr (.inr (.inr (.inl i)))))
  let y5 : Fin P → ℝ := fun j ↦ u (.inr (.inr (.inr (.inr (.inr (.inl j))))))
  let uβ : ℝ := u (.inr (.inr (.inr (.inr (.inr (.inr ()))))))
  have hS_eq : ∑ l, y3 l = 1 + uβ := by
    have hunit := congrFun hAu (.inr ())
    simp only [A, objVec, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, zero_mul, Finset.sum_const_zero, zero_add,
      one_mul, neg_mul, Sum.elim_inr] at hunit
    linarith
  have hS_pos : 0 < ∑ l, y3 l := by have huβ : 0 ≤ uβ := hu0 _; linarith
  have hub_exp : (∑ k, y1 k) + (∑ k, y2 k) + ∑ j, y5 j * (-prob.ineqCon j x) ≤ 0 := by
    simpa [b, y1, y2, y5, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, add_assoc] using hub
  have hy1_nonneg : 0 ≤ ∑ k, y1 k := Finset.sum_nonneg fun k _ ↦ hu0 _
  have hy2_nonneg : 0 ≤ ∑ k, y2 k := Finset.sum_nonneg fun k _ ↦ hu0 _
  have hy5_nonneg : 0 ≤ ∑ j, y5 j * (-prob.ineqCon j x) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hu0 _) (neg_nonneg.mpr (hx.2 j))
  have hy1_sum0 : ∑ k, y1 k = 0 := by linarith
  have hy2_sum0 : ∑ k, y2 k = 0 := by linarith
  have hy5_sum0 : ∑ j, y5 j * (-prob.ineqCon j x) = 0 := by linarith
  have hy1_zero : ∀ k, y1 k = 0 := fun k ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ hu0 (.inl m)).mp hy1_sum0 k (Finset.mem_univ k)
  have hy2_zero : ∀ k, y2 k = 0 := fun k ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ hu0 (.inr (.inl m))).mp hy2_sum0
      k (Finset.mem_univ k)
  have hy5_comp : ∀ j, y5 j * prob.ineqCon j x = 0 := fun j ↦ by
    have hmem : ∀ m ∈ (Finset.univ : Finset (Fin P)), 0 ≤ y5 m * (-prob.ineqCon m x) :=
      fun m _ ↦ mul_nonneg (hu0 _) (neg_nonneg.mpr (hx.2 m))
    have hj := (Finset.sum_eq_zero_iff_of_nonneg hmem).mp hy5_sum0 j (Finset.mem_univ j)
    linarith
  let S : ℝ := ∑ l, y3 l
  refine ⟨hx, hObj, hEq, hIneq, fun l ↦ y3 l / S, fun i ↦ y4 i / S, fun j ↦ y5 j / S,
    fun l ↦ div_nonneg (hu0 _) hS_pos.le, by rw [← Finset.sum_div, div_self hS_pos.ne'],
    fun j ↦ div_nonneg (hu0 _) hS_pos.le,
    fun j ↦ by rw [div_mul_eq_mul_div, hy5_comp j, zero_div], ?_⟩
  ext k
  have hk := congrFun hAu (.inl k)
  simp only [A, objVec, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    Fintype.sum_sum_type, Fintype.sum_unique, zero_mul, add_zero, ite_mul, neg_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib, Sum.elim_inl,
    Pi.zero_apply] at hk
  have hgrad_sum : (∑ l, y3 l * (gradient (prob.obj l) x).ofLp k) +
      (∑ i, y4 i * (gradient (prob.eqCon i) x).ofLp k) +
      (∑ j, y5 j * (gradient (prob.ineqCon j) x).ofLp k) = 0 := by
    have hy4_eq : (∑ i, y4 i * (gradient (prob.eqCon i) x).ofLp k) =
        (∑ i, (gradient (prob.eqCon i) x).ofLp k * u (.inr (.inr (.inr (.inl i))))) -
        (∑ i, (gradient (prob.eqCon i) x).ofLp k * u (.inr (.inr (.inr (.inr (.inl i)))))) := by
      simp [y4, sub_mul, Finset.sum_sub_distrib, mul_comm]
    have hy1k := hy1_zero k; have hy2k := hy2_zero k
    have hk' : -(u (.inl k)) + u (.inr (.inl k)) +
        (∑ l, (gradient (prob.obj l) x).ofLp k * u (.inr (.inr (.inl l)))) +
        (∑ i, (gradient (prob.eqCon i) x).ofLp k * u (.inr (.inr (.inr (.inl i))))) -
        (∑ i, (gradient (prob.eqCon i) x).ofLp k * u (.inr (.inr (.inr (.inr (.inl i)))))) +
        (∑ j, (gradient (prob.ineqCon j) x).ofLp k *
          u (.inr (.inr (.inr (.inr (.inr (.inl j))))))) = 0 := by linarith
    have hcomm1 : (∑ l, y3 l * (gradient (prob.obj l) x).ofLp k) =
        ∑ l, (gradient (prob.obj l) x).ofLp k * u (.inr (.inr (.inl l))) :=
      Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    have hcomm2 : (∑ j, y5 j * (gradient (prob.ineqCon j) x).ofLp k) =
        ∑ j, (gradient (prob.ineqCon j) x).ofLp k *
          u (.inr (.inr (.inr (.inr (.inr (.inl j)))))) :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    linarith
  simp only [WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [show (∑ l, (y3 l / S) * (gradient (prob.obj l) x).ofLp k) +
      (∑ i, (y4 i / S) * (gradient (prob.eqCon i) x).ofLp k) +
      (∑ j, (y5 j / S) * (gradient (prob.ineqCon j) x).ofLp k) =
      ((∑ l, y3 l * (gradient (prob.obj l) x).ofLp k) +
        (∑ i, y4 i * (gradient (prob.eqCon i) x).ofLp k) +
        (∑ j, y5 j * (gradient (prob.ineqCon j) x).ofLp k)) / S by
      simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← add_div],
    hgrad_sum, zero_div]

/-- **General linearized subproblem optimality implies KKT**: for any seminorm `ν` whose unit
ball `{d | ν d ≤ 1}` is norm-bounded (`∃ C, ∀ d, ν d ≤ 1 → ‖d‖ ≤ C`), if `K > 0`, `x` is
feasible, all objective and constraint functions are Fréchet differentiable at `x`, and
`prob.exactLinSubproblemValue x ν = 0`, then `prob.IsMultiobjectiveKKT x`. -/
theorem isMultiobjectiveKKT_of_exactLinSubproblemValue_eq_zero [NeZero K]
    {prob : MultiobjectiveProblem n K M P} {x : EuclideanSpace ℝ (Fin n)}
    {ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))} (hν : ∃ C : ℝ, ∀ d, ν d ≤ 1 → ‖d‖ ≤ C)
    (hx : prob.IsFeasible x)
    (hObj : ∀ l, DifferentiableAt ℝ (prob.obj l) x)
    (hEq : ∀ i, DifferentiableAt ℝ (prob.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (prob.ineqCon j) x)
    (hval : prob.exactLinSubproblemValue x ν = 0) :
    prob.IsMultiobjectiveKKT x := by
  obtain ⟨C, hC⟩ := hν
  let D : Set (EuclideanSpace ℝ (Fin n)) :=
    {d | x + d ∈ prob.linearizedFeasibleSet x} ∩ {d | ν d ≤ 1}
  let S : Set ℝ := {val : ℝ | ∃ d ∈ D,
    val = Finset.univ.sup' Finset.univ_nonempty (fun l ↦ ⟪gradient (prob.obj l) x, d⟫_ℝ)}
  have hbdd : BddBelow S :=
    bddBelow_maxInner_of_bounded (D := D) (fun l ↦ gradient (prob.obj l) x) (fun d hd ↦ hC d hd.2)
  have hsInf0 : sInf S = 0 := by change -sInf S = 0 at hval; linarith
  refine isMultiobjectiveKKT_of_forall_linearized_nonneg hx hObj hEq hIneq fun d hd _ ↦ ?_
  let t : ℝ := (max 1 (ν d))⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 (ν d)))
  have ht_le1 : t ≤ 1 := inv_le_one_of_one_le₀ (le_max_left 1 (ν d))
  have htd_lin : x + t • d ∈ prob.linearizedFeasibleSet x := by
    have hcomb : (1 - t) • x + t • (x + d) = x + t • d := by
      simp only [sub_smul, one_smul, smul_add]; abel
    rw [← hcomb]
    exact (prob.convex_linearizedFeasibleSet x) (prob.mem_linearizedFeasibleSet_self hx)
      hd (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
  have htd_ν : ν (t • d) ≤ 1 := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg ht_pos.le]
    calc t * ν d ≤ t * max 1 (ν d) := mul_le_mul_of_nonneg_left (le_max_right 1 _) ht_pos.le
      _ = 1 := inv_mul_cancel₀ (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).ne'
  have htd_nonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun l ↦ ⟪gradient (prob.obj l) x, t • d⟫_ℝ) :=
    hsInf0 ▸ csInf_le hbdd ⟨t • d, ⟨htd_lin, htd_ν⟩, rfl⟩
  obtain ⟨l, -, hl⟩ := (Finset.le_sup'_iff Finset.univ_nonempty).mp htd_nonneg
  rw [inner_smul_right] at hl
  exact (nonneg_of_mul_nonneg_right hl ht_pos).trans
    (Finset.le_sup' (fun k ↦ ⟪gradient (prob.obj k) x, d⟫_ℝ) (Finset.mem_univ l))

/-- **Theorem 2 (`.tex:669-786`)**: if `K > 0`, `x` is feasible, all objective and constraint
functions are Fréchet differentiable at `x`, and the exact linearized `ℓ∞` subproblem value
vanishes at `x`, then `x` is a multi-objective KKT point. This generalizes the source statement by
omitting the redundant MFCQ hypothesis. -/
theorem subproblems_implies_kkt [NeZero K]
    {prob : MultiobjectiveProblem n K M P} {x : EuclideanSpace ℝ (Fin n)}
    (hx : prob.IsFeasible x)
    (hObj : ∀ l, DifferentiableAt ℝ (prob.obj l) x)
    (hEq : ∀ i, DifferentiableAt ℝ (prob.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (prob.ineqCon j) x)
    (hval : prob.exactLinSubproblemValue x (normInfSeminorm n) = 0) :
    prob.IsMultiobjectiveKKT x :=
  isMultiobjectiveKKT_of_exactLinSubproblemValue_eq_zero
    ⟨Real.sqrt n, fun d hd ↦ by
      simpa using (norm_le_sqrt_mul_normInfSeminorm d).trans
        (mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg n))⟩
    hx hObj hEq hIneq hval

/-- Converse of `isMultiobjectiveKKT_of_exactLinSubproblemValue_eq_zero`: at any multi-objective
KKT point `x`, `prob.exactLinSubproblemValue x ν = 0` for every seminorm `ν`. -/
theorem exactLinSubproblemValue_eq_zero_of_isMultiobjectiveKKT [NeZero K]
    {prob : MultiobjectiveProblem n K M P} {x : EuclideanSpace ℝ (Fin n)}
    (hkkt : prob.IsMultiobjectiveKKT x) (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) :
    prob.exactLinSubproblemValue x ν = 0 := by
  obtain ⟨hx, -, -, -, w, μ, lam, hw_nn, hw_sum, hlam_nn, hcomp, hstat⟩ := hkkt
  let S : Set ℝ := {val : ℝ | ∃ d ∈ {d | x + d ∈ prob.linearizedFeasibleSet x} ∩ {d | ν d ≤ 1},
    val = Finset.univ.sup' Finset.univ_nonempty (fun l ↦ ⟪gradient (prob.obj l) x, d⟫_ℝ)}
  have h0S : (0 : ℝ) ∈ S :=
    ⟨0, ⟨by simpa using prob.mem_linearizedFeasibleSet_self hx, by simp⟩, by simp⟩
  have hnonneg : ∀ val ∈ S, 0 ≤ val := by
    rintro _ ⟨d, hd, rfl⟩
    have hd' := (MultiobjectiveProblem.mem_linearizedFeasibleSet_iff prob).mp hd.1
    have hw_nonneg : 0 ≤ ∑ l, w l * ⟪gradient (prob.obj l) x, d⟫_ℝ :=
      MultiobjectiveProblem.kkt_weighted_inner_nonneg hlam_nn hcomp hstat
        (fun i ↦ by have hi := hd'.1 i; rw [add_sub_cancel_left, hx.1 i, zero_add] at hi; exact hi)
        (fun j hj ↦ by
          have hj' := hd'.2 j
          rwa [add_sub_cancel_left, (MultiobjectiveProblem.mem_activeSet_iff prob).mp hj,
            zero_add] at hj')
    calc (0 : ℝ) ≤ ∑ l, w l * ⟪gradient (prob.obj l) x, d⟫_ℝ := hw_nonneg
      _ ≤ ∑ l, w l * Finset.univ.sup' Finset.univ_nonempty
            (fun k ↦ ⟪gradient (prob.obj k) x, d⟫_ℝ) := Finset.sum_le_sum fun l _ ↦
          mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun k ↦ ⟪gradient (prob.obj k) x, d⟫_ℝ) (Finset.mem_univ l))
            (hw_nn l)
      _ = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ⟪gradient (prob.obj k) x, d⟫_ℝ) := by
          rw [← Finset.sum_mul, hw_sum, one_mul]
  have hsInf0 : sInf S = 0 := le_antisymm (csInf_le ⟨0, hnonneg⟩ h0S) (le_csInf ⟨0, h0S⟩ hnonneg)
  change -sInf S = 0; rw [hsInf0, neg_zero]

/-- Characterization of multi-objective KKT points by vanishing of the `ℓ∞` linearized
subproblem value when all objective and constraint functions are differentiable at `x`. -/
theorem exactLinSubproblemValue_eq_zero_iff_isMultiobjectiveKKT [NeZero K]
    {prob : MultiobjectiveProblem n K M P} {x : EuclideanSpace ℝ (Fin n)} (hx : prob.IsFeasible x)
    (hObj : ∀ l, DifferentiableAt ℝ (prob.obj l) x)
    (hEq : ∀ i, DifferentiableAt ℝ (prob.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (prob.ineqCon j) x) :
    prob.exactLinSubproblemValue x (normInfSeminorm n) = 0 ↔ prob.IsMultiobjectiveKKT x :=
  ⟨subproblems_implies_kkt hx hObj hEq hIneq,
    fun h ↦ exactLinSubproblemValue_eq_zero_of_isMultiobjectiveKKT h _⟩

/-- Under `HasMFCQ`, differentiability of objectives and inequalities, and strict differentiability
of equalities, Pareto criticality is equivalent to `IsMultiobjectiveKKT`. -/
theorem isParetoCritical_iff_isMultiobjectiveKKT_of_hasMFCQ [NeZero K]
    {prob : MultiobjectiveProblem n K M P} {x : EuclideanSpace ℝ (Fin n)}
    (hObj : ∀ l, DifferentiableAt ℝ (prob.obj l) x)
    (hEq : ∀ i, HasStrictFDerivAt (prob.eqCon i) (fderiv ℝ (prob.eqCon i) x) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (prob.ineqCon j) x) (hmfcq : prob.HasMFCQ x) :
    prob.IsParetoCritical x ↔ prob.IsMultiobjectiveKKT x := by
  refine ⟨fun hcrit ↦ ?_, fun hkkt ↦ hkkt.isParetoCritical⟩
  refine isMultiobjectiveKKT_of_forall_linearized_nonneg hcrit.isFeasible hObj
    (fun i ↦ (hEq i).differentiableAt) hIneq fun d hd _ ↦ ?_
  have hd_tan : d ∈ tangentConeAt ℝ≥0 prob.feasibleSet x := by
    rw [prob.tangentConeAt_feasibleSet_eq_linearizedTangentSet_of_hasMFCQ
      hcrit.isFeasible hEq hIneq hmfcq]
    exact prob.sub_mem_linearizedTangentSet_of_add_mem_linearizedFeasibleSet hcrit.isFeasible hd
  by_contra hlt; push Not at hlt; rw [Finset.sup'_lt_iff] at hlt
  exact hcrit.2.2 d hd_tan fun l ↦ hlt l (Finset.mem_univ l)

end LinearSubproblemKKT

end Papers.arxiv_2208_12094
