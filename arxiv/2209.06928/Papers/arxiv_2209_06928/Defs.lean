module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor Snedeker, "Limit Cycles of AdaBoost",
   arXiv:2209.06928 (v1), https://arxiv.org/abs/2209.06928. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import TauCeti.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Preliminaries for AdaBoost Weight and Mistake-Lattice Dynamics

Formalizes Section 2 of Conor Snedeker, "Limit Cycles of AdaBoost" (`arXiv:2209.06928v1`):

1. **Mistake dichotomies and edge (`eq:mistake`, `eq:edgeformula`, `eq:edgealt`)**:
   binary classification signs `η : ι → ℤ` in `{1, -1}`, partitions `Iset η` and `Jset η`,
   the edge `edge w η = ∑ i ∈ Iset η, w i - ∑ j ∈ Jset η, w j`, inner-product form
   `∑ i, w i * (η i : ℝ)`, and the simplex identity `edge w η = 1 - 2 * ∑ j ∈ Jset η, w j`.
2. **Optimal AdaBoost and algebraic weight update (`alg:adaboost`, `eq:wgtformula`)**:
   exponential step size `expAlpha`, normalizer `expNormalizer`, exponential weight update
   `expWeightUpdate`, algebraic weight update `weightUpdate w η r i = w i / (1 + (η i : ℝ) * r)`,
   proof of exact equivalence `expWeightUpdate w η = weightUpdate w η (edge w η)` for
   `|edge w η| < 1`, simplex invariance, positivity preservation, and `IsOptimalAdaBoostRun`.
3. **Mistake lattices, periodic learning condition $\nabla$, and four-index partition**:
   `NablaStep`, `HasPeriodicLearningConditionFrom`, `HasPeriodicLearningCondition`, and the
   four partition sets `IPlus`, `IMinus`, `JPlus`, `JMinus` with characterization
   `NablaStep η t ↔ JMinus (η t) (η (t + 1)) = ∅`.

## Main declarations

- `IsMistakeDichotomy`, `Iset`, `Jset`, `edge`, `edge_eq_sum_mul`,
  `edge_eq_one_sub_two_mul_sum_Jset`.
- `expAlpha`, `expNormalizer`, `expWeightUpdate`, `weightUpdate`,
  `expNormalizer_eq_sqrt`, `expWeightUpdate_eq_weightUpdate`, `weightUpdate_mem_probSimplex`,
  `weightUpdate_pos`, `IsAdaBoostTrajectoryFrom`, `IsOptimalAdaBoostTrajectoryFrom`,
  `IsOptimalAdaBoostRun`.
- `NablaStep`, `HasPeriodicLearningConditionFrom`, `HasPeriodicLearningCondition`,
  `IPlus`, `IMinus`, `JPlus`, `JMinus`, `nablaStep_iff_JMinus_eq_empty`.

## Source correspondence

- `main.tex`:
  - `eq:edgeformula` (L112–117): `edge`, `edge_def`.
  - `eq:mistake` (L123–129): `IsMistakeDichotomy`, `isMistakeDichotomy_mul`.
  - `alg:adaboost` (L131–164): `expAlpha`, `expNormalizer`, `expWeightUpdate`,
    `combinedClassifier`, `IsOptimalAdaBoostTrajectoryFrom`, `IsOptimalAdaBoostRun`.
  - `eq:wgtformula` (L166–172): `weightUpdate`, `expWeightUpdate_eq_weightUpdate`.
  - `eq:edgealt` (L176–180): `edge_eq_one_sub_two_mul_sum_Jset`,
    `sum_Iset_eq_of_mem_probSimplex`, `sum_Jset_eq_of_mem_probSimplex`.
  - `def:mistake lattice` and $\nabla$ (L182–202): `NablaStep`,
    `HasPeriodicLearningConditionFrom`, `HasPeriodicLearningCondition`.
  - Four-index partition (L332–333): `IPlus`, `IMinus`, `JPlus`, `JMinus`.

## Formalization notes

None in this module (see `Papers/arxiv-2209.06928/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2209_06928

open Finset Set

/-- Canonical probability simplex in `ι → ℝ` defined as the range of `Convexity.StdSimplex ℝ ι`.
-/
def ProbSimplex (ι : Type*) : Set (ι → ℝ) :=
  Set.range fun s : Convexity.StdSimplex ℝ ι ↦ ⇑s.weights

/-- Characterization of `ProbSimplex ι` in coordinates. -/
@[simp]
theorem mem_probSimplex_iff {ι : Type*} [Fintype ι] {w : ι → ℝ} :
    w ∈ ProbSimplex ι ↔ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 := by
  rw [ProbSimplex]
  exact Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

/-! ### Mistake Dichotomies and Edge -/

section MistakeDichotomy

variable {ι : Type*}

/-- A vector `η : ι → ℤ` is a **mistake dichotomy** if every entry belongs to `{1, -1}`
(`+1` for a correctly classified data point and `-1` for a misclassified point). -/
def IsMistakeDichotomy (η : ι → ℤ) : Prop :=
  ∀ i, η i = 1 ∨ η i = -1

/-- Definitional characterization of `IsMistakeDichotomy`. -/
@[simp]
theorem isMistakeDichotomy_iff {η : ι → ℤ} :
    IsMistakeDichotomy η ↔ ∀ i, η i = 1 ∨ η i = -1 := by
  rfl

/-- Componentwise product of binary labels `y : ι → ℤ` and binary weak predictions
`i ↦ h (x i)` yields a mistake dichotomy (`main.tex` L128). -/
theorem isMistakeDichotomy_mul {X : Type*} {y : ι → ℤ} {h : X → ℤ} {x : ι → X}
    (hy : IsMistakeDichotomy y) (hh : ∀ z, h z = 1 ∨ h z = -1) :
    IsMistakeDichotomy (fun i ↦ y i * h (x i)) := by
  intro i
  rcases hy i with hy1 | hy1 <;> rcases hh (x i) with hh1 | hh1 <;>
    simp [hy1, hh1]

/-- For a mistake dichotomy `η`, `(η i : ℝ) ^ 2 = 1`. -/
theorem cast_sq_eq_one {η : ι → ℤ} (hη : IsMistakeDichotomy η) (i : ι) :
    ((η i : ℝ) ^ 2) = 1 := by
  rcases hη i with h1 | h1 <;> simp [h1]

/-- For a mistake dichotomy `η`, `η i ≠ 1 ↔ η i = -1`. -/
theorem ne_one_iff_eq_neg_one {η : ι → ℤ} (hη : IsMistakeDichotomy η) (i : ι) :
    η i ≠ 1 ↔ η i = -1 := by
  rcases hη i with h1 | h1 <;> simp [h1]

/-- For a mistake dichotomy `η`, `η i ≠ -1 ↔ η i = 1`. -/
theorem ne_neg_one_iff_eq_one {η : ι → ℤ} (hη : IsMistakeDichotomy η) (i : ι) :
    η i ≠ -1 ↔ η i = 1 := by
  rcases hη i with h1 | h1 <;> simp [h1]

end MistakeDichotomy

section Edge

variable {ι : Type*} [Fintype ι]

/-- Index set `I` of correctly classified points (`η i = 1`). -/
def Iset (η : ι → ℤ) : Finset ι :=
  Finset.univ.filter fun i ↦ η i = 1

/-- Index set `J` of misclassified points (`η j = -1`). -/
def Jset (η : ι → ℤ) : Finset ι :=
  Finset.univ.filter fun j ↦ η j = -1

/-- Membership characterization for `Iset`. -/
@[simp]
theorem mem_Iset {η : ι → ℤ} {i : ι} : i ∈ Iset η ↔ η i = 1 := by
  simp [Iset]

/-- Membership characterization for `Jset`. -/
@[simp]
theorem mem_Jset {η : ι → ℤ} {j : ι} : j ∈ Jset η ↔ η j = -1 := by
  simp [Jset]

/-- `Iset η` and `Jset η` are disjoint. -/
theorem disjoint_Iset_Jset (η : ι → ℤ) : Disjoint (Iset η) (Jset η) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  rw [mem_Iset] at hi
  rw [mem_Jset] at hj
  omega

/-- For any mistake dichotomy `η`, `Iset η ∪ Jset η = Finset.univ`. -/
theorem Iset_union_Jset [DecidableEq ι] {η : ι → ℤ} (hη : IsMistakeDichotomy η) :
    Iset η ∪ Jset η = Finset.univ := by
  ext i
  simp [mem_Iset, mem_Jset, hη i]

/-- Splitting a sum over `univ` along `Iset η` and `Jset η`. -/
theorem sum_Iset_add_sum_Jset {η : ι → ℤ} (hη : IsMistakeDichotomy η) (f : ι → ℝ) :
    ∑ i ∈ Iset η, f i + ∑ j ∈ Jset η, f j = ∑ i, f i := by
  classical
  rw [← Finset.sum_union (disjoint_Iset_Jset η)]
  have hunion : Iset η ∪ Jset η = Finset.univ := by
    ext i; simp [mem_Iset, mem_Jset, hη i]
  rw [hunion]

/-- The **edge** of AdaBoost for weight vector `w` and mistake dichotomy `η` (`eq:edgeformula`):
`∑ i ∈ Iset η, w i - ∑ j ∈ Jset η, w j`. -/
def edge (w : ι → ℝ) (η : ι → ℤ) : ℝ :=
  ∑ i ∈ Iset η, w i - ∑ j ∈ Jset η, w j

/-- Definitional unfolding of `edge`. -/
theorem edge_def (w : ι → ℝ) (η : ι → ℤ) :
    edge w η = ∑ i ∈ Iset η, w i - ∑ j ∈ Jset η, w j := by
  rfl

/-- Inner-product expression for the edge (`alg:adaboost` line 146):
`edge w η = ∑ i, w i * (η i : ℝ)`. -/
theorem edge_eq_sum_mul (w : ι → ℝ) {η : ι → ℤ} (hη : IsMistakeDichotomy η) :
    edge w η = ∑ i, w i * (η i : ℝ) := by
  rw [edge_def, ← sum_Iset_add_sum_Jset hη (fun i ↦ w i * (η i : ℝ))]
  have hI : ∑ i ∈ Iset η, w i * (η i : ℝ) = ∑ i ∈ Iset η, w i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mem_Iset.mp hi]
    norm_num
  have hJ : ∑ j ∈ Jset η, w j * (η j : ℝ) = -∑ j ∈ Jset η, w j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mem_Jset.mp hj]
    norm_num
  rw [hI, hJ, sub_eq_add_neg]

/-- Alternative edge formula (`eq:edgealt`): on `ProbSimplex ι`,
`edge w η = 1 - 2 * ∑ j ∈ Jset η, w j`. -/
theorem edge_eq_one_sub_two_mul_sum_Jset {w : ι → ℝ} (hw : w ∈ ProbSimplex ι)
    {η : ι → ℤ} (hη : IsMistakeDichotomy η) :
    edge w η = 1 - 2 * ∑ j ∈ Jset η, w j := by
  have hsum : ∑ i ∈ Iset η, w i + ∑ j ∈ Jset η, w j = 1 := by
    rw [sum_Iset_add_sum_Jset hη]
    exact (mem_probSimplex_iff.mp hw).2
  rw [edge_def]
  linarith

/-- On `ProbSimplex ι`, the misclassified weight sum equals `(1 - edge w η) / 2`. -/
theorem sum_Jset_eq_of_mem_probSimplex {w : ι → ℝ} (hw : w ∈ ProbSimplex ι)
    {η : ι → ℤ} (hη : IsMistakeDichotomy η) :
    ∑ j ∈ Jset η, w j = (1 - edge w η) / 2 := by
  linarith [edge_eq_one_sub_two_mul_sum_Jset hw hη]

/-- On `ProbSimplex ι`, the correctly classified weight sum equals `(1 + edge w η) / 2`. -/
theorem sum_Iset_eq_of_mem_probSimplex {w : ι → ℝ} (hw : w ∈ ProbSimplex ι)
    {η : ι → ℤ} (hη : IsMistakeDichotomy η) :
    ∑ i ∈ Iset η, w i = (1 + edge w η) / 2 := by
  have hJ := sum_Jset_eq_of_mem_probSimplex hw hη
  have hsum : ∑ i ∈ Iset η, w i + ∑ j ∈ Jset η, w j = 1 := by
    rw [sum_Iset_add_sum_Jset hη]
    exact (mem_probSimplex_iff.mp hw).2
  linarith

/-- On `ProbSimplex ι`, the edge satisfies `|edge w η| ≤ 1`. -/
theorem abs_edge_le_one {w : ι → ℝ} (hw : w ∈ ProbSimplex ι)
    {η : ι → ℤ} (hη : IsMistakeDichotomy η) : |edge w η| ≤ 1 := by
  have hnn := (mem_probSimplex_iff.mp hw).1
  have hI : 0 ≤ ∑ i ∈ Iset η, w i := Finset.sum_nonneg fun i _hi ↦ hnn i
  have hJ : 0 ≤ ∑ j ∈ Jset η, w j := Finset.sum_nonneg fun j _hj ↦ hnn j
  rw [sum_Iset_eq_of_mem_probSimplex hw hη] at hI
  rw [sum_Jset_eq_of_mem_probSimplex hw hη] at hJ
  rw [abs_le]
  constructor <;> linarith

/-- When all weights are positive and both `Iset η` and `Jset η` are nonempty,
`|edge w η| < 1`. -/
theorem abs_edge_lt_one_of_pos {w : ι → ℝ} (hw : w ∈ ProbSimplex ι)
    (hw_pos : ∀ i, 0 < w i) {η : ι → ℤ} (hη : IsMistakeDichotomy η)
    (hI : (Iset η).Nonempty) (hJ : (Jset η).Nonempty) : |edge w η| < 1 := by
  have hI_pos : 0 < ∑ i ∈ Iset η, w i :=
    Finset.sum_pos (fun i _hi ↦ hw_pos i) hI
  have hJ_pos : 0 < ∑ j ∈ Jset η, w j :=
    Finset.sum_pos (fun j _hj ↦ hw_pos j) hJ
  rw [sum_Iset_eq_of_mem_probSimplex hw hη] at hI_pos
  rw [sum_Jset_eq_of_mem_probSimplex hw hη] at hJ_pos
  rw [abs_lt]
  constructor <;> linarith

end Edge

/-! ### Exponential and Algebraic Weight Updates -/

section WeightUpdateBasic

variable {ι : Type*}

/-- Algebraic weight update (`eq:wgtformula`): `w_{i,t+1} = w_{i,t} / (1 + η_{i,t} * r_t)`. -/
noncomputable def weightUpdate (w : ι → ℝ) (η : ι → ℤ) (r : ℝ) : ι → ℝ :=
  fun i ↦ w i / (1 + (η i : ℝ) * r)

/-- Definitional evaluation of `weightUpdate`. -/
@[simp]
theorem weightUpdate_apply (w : ι → ℝ) (η : ι → ℤ) (r : ℝ) (i : ι) :
    weightUpdate w η r i = w i / (1 + (η i : ℝ) * r) := by
  rfl

/-- The algebraic weight update preserves strict positivity of weights when `|r| < 1`. -/
theorem weightUpdate_pos {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i)
    {η : ι → ℤ} (hη : IsMistakeDichotomy η) {r : ℝ} (hr : |r| < 1) (i : ι) :
    0 < weightUpdate w η r i := by
  have h1mr : 0 < 1 - r := sub_pos.mpr (abs_lt.mp hr).2
  have h1pr : 0 < 1 + r := by linarith [(abs_lt.mp hr).1]
  rw [weightUpdate_apply]
  refine div_pos (hw_pos i) ?_
  rcases hη i with hi | hi <;> simp [hi] <;> linarith

/-- Backward reconstruction of `w` from `weightUpdate w η r` whenever `|r| < 1`. -/
theorem eq_mul_weightUpdate {w : ι → ℝ} {η : ι → ℤ} (hη : IsMistakeDichotomy η)
    {r : ℝ} (hr : |r| < 1) (i : ι) :
    w i = (1 + (η i : ℝ) * r) * weightUpdate w η r i := by
  have hden : 1 + (η i : ℝ) * r ≠ 0 := by
    have h1mr : 0 < 1 - r := sub_pos.mpr (abs_lt.mp hr).2
    have h1pr : 0 < 1 + r := by linarith [(abs_lt.mp hr).1]
    rcases hη i with hi | hi <;> simp [hi] <;> linarith
  rw [weightUpdate_apply, mul_div_cancel₀ _ hden]

end WeightUpdateBasic

section WeightUpdateFintype

variable {ι : Type*} [Fintype ι]

/-- Classifier step size `α_t = (1 / 2) * log ((1 + r) / (1 - r))` in Algorithm 1
(`alg:adaboost`). -/
noncomputable def expAlpha (r : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 + r) / (1 - r))

/-- Definitional unfolding of `expAlpha`. -/
theorem expAlpha_def (r : ℝ) :
    expAlpha r = (1 / 2) * Real.log ((1 + r) / (1 - r)) := by
  rfl

/-- Exponential normalization factor `Z_t = ∑ i, w i * exp (-(η i) * α)` in Algorithm 1
(`alg:adaboost`). -/
noncomputable def expNormalizer (w : ι → ℝ) (η : ι → ℤ) (α : ℝ) : ℝ :=
  ∑ i, w i * Real.exp (-(η i : ℝ) * α)

/-- Definitional unfolding of `expNormalizer`. -/
theorem expNormalizer_def (w : ι → ℝ) (η : ι → ℤ) (α : ℝ) :
    expNormalizer w η α = ∑ i, w i * Real.exp (-(η i : ℝ) * α) := by
  rfl

/-- Exponential weight update from Algorithm 1 (`alg:adaboost`):
`w_{i,t+1} = w_{i,t} * exp (-η_{i,t} * α_t) / Z_t`. -/
noncomputable def expWeightUpdate (w : ι → ℝ) (η : ι → ℤ) : ι → ℝ :=
  fun i ↦ w i * Real.exp (-(η i : ℝ) * expAlpha (edge w η)) /
    expNormalizer w η (expAlpha (edge w η))

/-- Definitional evaluation of `expWeightUpdate`. -/
theorem expWeightUpdate_apply (w : ι → ℝ) (η : ι → ℤ) (i : ι) :
    expWeightUpdate w η i =
      w i * Real.exp (-(η i : ℝ) * expAlpha (edge w η)) /
        expNormalizer w η (expAlpha (edge w η)) := by
  rfl

private lemma exp_neg_expAlpha {r : ℝ} (hr : |r| < 1) :
    Real.exp (-expAlpha r) = √((1 - r) / (1 + r)) := by
  have h1mr : 0 < 1 - r := sub_pos.mpr (abs_lt.mp hr).2
  have h1pr : 0 < 1 + r := by linarith [(abs_lt.mp hr).1]
  rw [expAlpha_def]
  have hhalf : -((1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r))) =
      Real.log (((1 + r) / (1 - r)) ^ (-(1 / 2 : ℝ))) := by
    rw [Real.log_rpow (div_pos h1pr h1mr)]
    ring
  rw [hhalf, Real.exp_log (Real.rpow_pos_of_pos (div_pos h1pr h1mr) _),
    Real.rpow_neg (div_pos h1pr h1mr).le, ← Real.inv_rpow (div_pos h1pr h1mr).le,
    inv_div, Real.sqrt_eq_rpow]

private lemma exp_pos_expAlpha {r : ℝ} (hr : |r| < 1) :
    Real.exp (expAlpha r) = √((1 + r) / (1 - r)) := by
  have h1mr : 0 < 1 - r := sub_pos.mpr (abs_lt.mp hr).2
  have h1pr : 0 < 1 + r := by linarith [(abs_lt.mp hr).1]
  rw [expAlpha_def]
  have hhalf : (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) =
      Real.log (((1 + r) / (1 - r)) ^ (1 / 2 : ℝ)) := by
    rw [Real.log_rpow (div_pos h1pr h1mr)]
  rw [hhalf, Real.exp_log (Real.rpow_pos_of_pos (div_pos h1pr h1mr) _), Real.sqrt_eq_rpow]

/-- Closed-form identity for the Algorithm 1 normalizer when `|edge w η| < 1`:
`expNormalizer w η (expAlpha (edge w η)) = √(1 - edge w η ^ 2)`. -/
theorem expNormalizer_eq_sqrt {w : ι → ℝ} (hw : w ∈ ProbSimplex ι)
    {η : ι → ℤ} (hη : IsMistakeDichotomy η) (hr : |edge w η| < 1) :
    expNormalizer w η (expAlpha (edge w η)) = √(1 - edge w η ^ 2) := by
  set r := edge w η
  have h1mr : 0 < 1 - r := sub_pos.mpr (abs_lt.mp hr).2
  have h1pr : 0 < 1 + r := by linarith [(abs_lt.mp hr).1]
  rw [expNormalizer_def, ← sum_Iset_add_sum_Jset hη]
  have hI : ∑ i ∈ Iset η, w i * Real.exp (-(η i : ℝ) * expAlpha r) =
      ((1 + r) / 2) * √((1 - r) / (1 + r)) := by
    have hcongr : ∑ i ∈ Iset η, w i * Real.exp (-(η i : ℝ) * expAlpha r) =
        ∑ i ∈ Iset η, w i * √((1 - r) / (1 + r)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [mem_Iset.mp hi]
      simp [exp_neg_expAlpha hr]
    rw [hcongr, ← Finset.sum_mul, sum_Iset_eq_of_mem_probSimplex hw hη]
  have hJ : ∑ j ∈ Jset η, w j * Real.exp (-(η j : ℝ) * expAlpha r) =
      ((1 - r) / 2) * √((1 + r) / (1 - r)) := by
    have hcongr : ∑ j ∈ Jset η, w j * Real.exp (-(η j : ℝ) * expAlpha r) =
        ∑ j ∈ Jset η, w j * √((1 + r) / (1 - r)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [mem_Jset.mp hj]
      simp [exp_pos_expAlpha hr]
    rw [hcongr, ← Finset.sum_mul, sum_Jset_eq_of_mem_probSimplex hw hη]
  rw [hI, hJ]
  have hsq1 : ((1 + r) / 2) * √((1 - r) / (1 + r)) = √((1 + r) * (1 - r)) / 2 := by
    rw [Real.sqrt_div h1mr.le]
    have hs : √(1 + r) * √(1 + r) = 1 + r := Real.mul_self_sqrt h1pr.le
    rw [Real.sqrt_mul h1pr.le]
    field_simp [Real.sqrt_pos.mpr h1pr |>.ne']
    nlinarith [hs]
  have hsq2 : ((1 - r) / 2) * √((1 + r) / (1 - r)) = √((1 + r) * (1 - r)) / 2 := by
    rw [Real.sqrt_div h1pr.le]
    have hs : √(1 - r) * √(1 - r) = 1 - r := Real.mul_self_sqrt h1mr.le
    rw [Real.sqrt_mul h1pr.le]
    field_simp [Real.sqrt_pos.mpr h1mr |>.ne']
    nlinarith [hs]
  rw [hsq1, hsq2, add_halves, show (1 + r) * (1 - r) = 1 - r ^ 2 by ring]

/-- Equivalence between Algorithm 1's exponential update (`alg:adaboost`) and the algebraic
weight update (`eq:wgtformula`) whenever `w ∈ ProbSimplex ι` and `|edge w η| < 1`. -/
theorem expWeightUpdate_eq_weightUpdate {w : ι → ℝ} (hw : w ∈ ProbSimplex ι)
    {η : ι → ℤ} (hη : IsMistakeDichotomy η) (hr : |edge w η| < 1) :
    expWeightUpdate w η = weightUpdate w η (edge w η) := by
  ext i
  set r := edge w η
  have h1mr : 0 < 1 - r := sub_pos.mpr (abs_lt.mp hr).2
  have h1pr : 0 < 1 + r := by linarith [(abs_lt.mp hr).1]
  rw [expWeightUpdate_apply, expNormalizer_eq_sqrt hw hη hr, weightUpdate_apply]
  rcases hη i with hi | hi
  · rw [hi]
    simp only [Int.cast_one, one_mul]
    rw [show -1 * expAlpha r = -expAlpha r by ring, exp_neg_expAlpha hr,
      Real.sqrt_div h1mr.le, show 1 - r ^ 2 = (1 + r) * (1 - r) by ring, Real.sqrt_mul h1pr.le]
    have hsp : √(1 + r) ≠ 0 := (Real.sqrt_pos.mpr h1pr).ne'
    have hsm : √(1 - r) ≠ 0 := (Real.sqrt_pos.mpr h1mr).ne'
    field_simp [hsp, hsm, h1pr.ne']
    rw [Real.sq_sqrt h1pr.le]
  · rw [hi]
    simp only [Int.cast_neg, Int.cast_one, one_mul, neg_mul]
    rw [show -(-expAlpha r) = expAlpha r by ring, exp_pos_expAlpha hr,
      Real.sqrt_div h1pr.le, show 1 - r ^ 2 = (1 + r) * (1 - r) by ring, Real.sqrt_mul h1pr.le]
    have hsp : √(1 + r) ≠ 0 := (Real.sqrt_pos.mpr h1pr).ne'
    have hsm : √(1 - r) ≠ 0 := (Real.sqrt_pos.mpr h1mr).ne'
    have h1mr' : 1 + -r = 1 - r := by ring
    rw [h1mr']
    field_simp [hsp, hsm, h1mr.ne']
    rw [Real.sq_sqrt h1mr.le]

/-- The algebraic weight update preserves `ProbSimplex ι` when `|edge w η| < 1`. -/
theorem weightUpdate_mem_probSimplex {w : ι → ℝ} (hw : w ∈ ProbSimplex ι)
    {η : ι → ℤ} (hη : IsMistakeDichotomy η) (hr : |edge w η| < 1) :
    weightUpdate w η (edge w η) ∈ ProbSimplex ι := by
  set r := edge w η
  have h1mr : 0 < 1 - r := sub_pos.mpr (abs_lt.mp hr).2
  have h1pr : 0 < 1 + r := by linarith [(abs_lt.mp hr).1]
  have hnn := (mem_probSimplex_iff.mp hw).1
  rw [mem_probSimplex_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [weightUpdate_apply]
    refine div_nonneg (hnn i) ?_
    rcases hη i with hi | hi <;> simp [hi] <;> linarith
  · rw [← sum_Iset_add_sum_Jset hη]
    have hI : ∑ i ∈ Iset η, weightUpdate w η r i =
        (∑ i ∈ Iset η, w i) / (1 + r) := by
      have hcongr : ∑ i ∈ Iset η, weightUpdate w η r i =
          ∑ i ∈ Iset η, w i * (1 + r)⁻¹ := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [weightUpdate_apply, mem_Iset.mp hi]
        simp [div_eq_mul_inv]
      rw [hcongr, ← Finset.sum_mul, ← div_eq_mul_inv]
    have hJ : ∑ j ∈ Jset η, weightUpdate w η r j =
        (∑ j ∈ Jset η, w j) / (1 - r) := by
      have hcongr : ∑ j ∈ Jset η, weightUpdate w η r j =
          ∑ j ∈ Jset η, w j * (1 - r)⁻¹ := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [weightUpdate_apply, mem_Jset.mp hj]
        simp [div_eq_mul_inv, sub_eq_add_neg]
      rw [hcongr, ← Finset.sum_mul, ← div_eq_mul_inv]
    rw [hI, hJ, sum_Iset_eq_of_mem_probSimplex hw hη, sum_Jset_eq_of_mem_probSimplex hw hη]
    field_simp [h1pr.ne', h1mr.ne']
    ring

end WeightUpdateFintype

/-! ### AdaBoost Trajectories and Optimal AdaBoost Runs -/

section Trajectories

variable {ι : Type*} [Fintype ι]

/-- An **AdaBoost trajectory** `(w, η, r)` over index type `ι` starting from iteration `l`:
for all `t ≥ l`, `w t ∈ ProbSimplex ι`, `η t` is a mistake dichotomy, `r t = edge (w t) (η t)`
satisfies `|r t| < 1`, and `w (t + 1) = weightUpdate (w t) (η t) (r t)`. -/
def IsAdaBoostTrajectoryFrom (w : ℕ → ι → ℝ) (η : ℕ → ι → ℤ) (r : ℕ → ℝ) (l : ℕ) : Prop :=
  ∀ t, l ≤ t →
    w t ∈ ProbSimplex ι ∧
      IsMistakeDichotomy (η t) ∧
        r t = edge (w t) (η t) ∧
          |r t| < 1 ∧
            w (t + 1) = weightUpdate (w t) (η t) (r t)

/-- Definitional characterization of `IsAdaBoostTrajectoryFrom`. -/
theorem isAdaBoostTrajectoryFrom_iff {w : ℕ → ι → ℝ} {η : ℕ → ι → ℤ} {r : ℕ → ℝ} {l : ℕ} :
    IsAdaBoostTrajectoryFrom w η r l ↔
      ∀ t, l ≤ t →
        w t ∈ ProbSimplex ι ∧ IsMistakeDichotomy (η t) ∧ r t = edge (w t) (η t) ∧
          |r t| < 1 ∧ w (t + 1) = weightUpdate (w t) (η t) (r t) := by
  rfl

/-- Combined strong classifier `H_{t}(z) = ∑_{s < t} α_s h_s(z)` in Algorithm 1
(`alg:adaboost` line 150). -/
noncomputable def combinedClassifier {X : Type*} (r : ℕ → ℝ) (hseq : ℕ → X → ℤ)
    (t : ℕ) (z : X) : ℝ :=
  ∑ s ∈ Finset.range t, expAlpha (r s) * (hseq s z : ℝ)

/-- Stepwise recurrence for `combinedClassifier` (`alg:adaboost` line 150). -/
theorem combinedClassifier_succ {X : Type*} (r : ℕ → ℝ) (hseq : ℕ → X → ℤ)
    (t : ℕ) (z : X) :
    combinedClassifier r hseq (t + 1) z =
      combinedClassifier r hseq t z + expAlpha (r t) * (hseq t z : ℝ) :=
  Finset.sum_range_succ _ t

/-- An **Optimal AdaBoost run** (`alg:adaboost`) on binary-labeled dataset `(x, y)` and
hypothesis space `H`: uniform initialization `w 0 i = (card ι)⁻¹`, edge-maximizing
weak hypothesis selection `hseq t ∈ H` inducing `η t i = y i * hseq t (x i)`, positive bounded
edges `0 < r t < 1`, and exponential weight updates `w (t + 1) = expWeightUpdate (w t) (η t)`. -/
def IsOptimalAdaBoostRun {X : Type*} (x : ι → X) (y : ι → ℤ) (H : Set (X → ℤ))
    (hseq : ℕ → X → ℤ) (w : ℕ → ι → ℝ) (η : ℕ → ι → ℤ) (r : ℕ → ℝ) : Prop :=
  IsMistakeDichotomy y ∧
    (∀ h ∈ H, ∀ z, h z = 1 ∨ h z = -1) ∧
    (∀ i, w 0 i = (Fintype.card ι : ℝ)⁻¹) ∧
    w 0 ∈ ProbSimplex ι ∧
    ∀ t,
      hseq t ∈ H ∧
        η t = (fun i ↦ y i * hseq t (x i)) ∧
        r t = edge (w t) (η t) ∧
        0 < r t ∧ r t < 1 ∧
        (∀ h' ∈ H, edge (w t) (fun i ↦ y i * h' (x i)) ≤ r t) ∧
        w (t + 1) = expWeightUpdate (w t) (η t)

/-- Definitional characterization of `IsOptimalAdaBoostRun`. -/
theorem isOptimalAdaBoostRun_iff {X : Type*} {x : ι → X} {y : ι → ℤ} {H : Set (X → ℤ)}
    {hseq : ℕ → X → ℤ} {w : ℕ → ι → ℝ} {η : ℕ → ι → ℤ} {r : ℕ → ℝ} :
    IsOptimalAdaBoostRun x y H hseq w η r ↔
      IsMistakeDichotomy y ∧
        (∀ h ∈ H, ∀ z, h z = 1 ∨ h z = -1) ∧
        (∀ i, w 0 i = (Fintype.card ι : ℝ)⁻¹) ∧
        w 0 ∈ ProbSimplex ι ∧
        ∀ t,
          hseq t ∈ H ∧
            η t = (fun i ↦ y i * hseq t (x i)) ∧
            r t = edge (w t) (η t) ∧
            0 < r t ∧ r t < 1 ∧
            (∀ h' ∈ H, edge (w t) (fun i ↦ y i * h' (x i)) ≤ r t) ∧
            w (t + 1) = expWeightUpdate (w t) (η t) := by
  rfl

/-- Every `IsOptimalAdaBoostRun` induces an `IsAdaBoostTrajectoryFrom` from `0`, with strictly
positive weights at all iterations. -/
theorem IsOptimalAdaBoostRun.toTrajectory {X : Type*} {x : ι → X} {y : ι → ℤ}
    {H : Set (X → ℤ)} {hseq : ℕ → X → ℤ} {w : ℕ → ι → ℝ} {η : ℕ → ι → ℤ} {r : ℕ → ℝ}
    (hrun : IsOptimalAdaBoostRun x y H hseq w η r) :
    IsAdaBoostTrajectoryFrom w η r 0 ∧ ∀ t i, 0 < w t i := by
  obtain ⟨hy, hH, hw0_eq, hw0, hstep⟩ := hrun
  have hη_dich : ∀ t, IsMistakeDichotomy (η t) := by
    intro t
    have ht := hstep t
    rw [ht.2.1]
    exact isMistakeDichotomy_mul hy (hH (hseq t) ht.1)
  have hr_abs : ∀ t, |r t| < 1 := by
    intro t
    have ht := hstep t
    exact abs_lt.mpr ⟨by linarith [ht.2.2.2.1], ht.2.2.2.2.1⟩
  have hw_mem_and_pos : ∀ t, w t ∈ ProbSimplex ι ∧ ∀ i, 0 < w t i := by
    intro t
    induction t with
    | zero =>
      refine ⟨hw0, fun i ↦ ?_⟩
      rw [hw0_eq i]
      have hnonempty : Nonempty ι := ⟨i⟩
      positivity
    | succ t ih =>
      have ht := hstep t
      have hupd : w (t + 1) = weightUpdate (w t) (η t) (r t) := by
        rw [ht.2.2.2.2.2.2, expWeightUpdate_eq_weightUpdate ih.1 (hη_dich t)
          (by rw [← ht.2.2.1]; exact hr_abs t), ← ht.2.2.1]
      refine ⟨?_, ?_⟩
      · rw [hupd, ht.2.2.1]
        exact weightUpdate_mem_probSimplex ih.1 (hη_dich t)
          (by rw [← ht.2.2.1]; exact hr_abs t)
      · intro i
        rw [hupd]
        exact weightUpdate_pos ih.2 (hη_dich t) (hr_abs t) i
  refine ⟨fun t _ht ↦ ?_, fun t i ↦ (hw_mem_and_pos t).2 i⟩
  have ht := hstep t
  refine ⟨(hw_mem_and_pos t).1, hη_dich t, ht.2.2.1, hr_abs t, ?_⟩
  rw [ht.2.2.2.2.2.2, expWeightUpdate_eq_weightUpdate (hw_mem_and_pos t).1 (hη_dich t)
    (by rw [← ht.2.2.1]; exact hr_abs t), ← ht.2.2.1]

/-- An **Optimal AdaBoost trajectory** (`alg:adaboost`) starting from iteration `l` on
binary-labeled dataset `(x, y)` and hypothesis space `H`: strictly positive simplex state
`w l ∈ ProbSimplex ι` with `∀ i, 0 < w l i`, edge-maximizing weak hypothesis selection
`hseq t ∈ H` inducing `η t i = y i * hseq t (x i)`, positive bounded edges `0 < r t < 1`,
and exponential weight updates `w (t + 1) = expWeightUpdate (w t) (η t)` for all `t ≥ l`. -/
def IsOptimalAdaBoostTrajectoryFrom {X : Type*} (x : ι → X) (y : ι → ℤ) (H : Set (X → ℤ))
    (hseq : ℕ → X → ℤ) (w : ℕ → ι → ℝ) (η : ℕ → ι → ℤ) (r : ℕ → ℝ) (l : ℕ) : Prop :=
  IsMistakeDichotomy y ∧
    (∀ h ∈ H, ∀ z, h z = 1 ∨ h z = -1) ∧
    w l ∈ ProbSimplex ι ∧
    (∀ i, 0 < w l i) ∧
    ∀ t, l ≤ t →
      hseq t ∈ H ∧
        η t = (fun i ↦ y i * hseq t (x i)) ∧
        r t = edge (w t) (η t) ∧
        0 < r t ∧ r t < 1 ∧
        (∀ h' ∈ H, edge (w t) (fun i ↦ y i * h' (x i)) ≤ r t) ∧
        w (t + 1) = expWeightUpdate (w t) (η t)

/-- Definitional characterization of `IsOptimalAdaBoostTrajectoryFrom`. -/
theorem isOptimalAdaBoostTrajectoryFrom_iff {X : Type*} {x : ι → X} {y : ι → ℤ}
    {H : Set (X → ℤ)} {hseq : ℕ → X → ℤ} {w : ℕ → ι → ℝ} {η : ℕ → ι → ℤ}
    {r : ℕ → ℝ} {l : ℕ} :
    IsOptimalAdaBoostTrajectoryFrom x y H hseq w η r l ↔
      IsMistakeDichotomy y ∧
        (∀ h ∈ H, ∀ z, h z = 1 ∨ h z = -1) ∧
        w l ∈ ProbSimplex ι ∧
        (∀ i, 0 < w l i) ∧
        ∀ t, l ≤ t →
          hseq t ∈ H ∧
            η t = (fun i ↦ y i * hseq t (x i)) ∧
            r t = edge (w t) (η t) ∧
            0 < r t ∧ r t < 1 ∧
            (∀ h' ∈ H, edge (w t) (fun i ↦ y i * h' (x i)) ≤ r t) ∧
            w (t + 1) = expWeightUpdate (w t) (η t) := by
  rfl

/-- Every `IsOptimalAdaBoostTrajectoryFrom` induces an `IsAdaBoostTrajectoryFrom` from `l`,
with strictly positive weights at all iterations `t ≥ l`. -/
theorem IsOptimalAdaBoostTrajectoryFrom.toTrajectory {X : Type*} {x : ι → X} {y : ι → ℤ}
    {H : Set (X → ℤ)} {hseq : ℕ → X → ℤ} {w : ℕ → ι → ℝ} {η : ℕ → ι → ℤ}
    {r : ℕ → ℝ} {l : ℕ}
    (htraj : IsOptimalAdaBoostTrajectoryFrom x y H hseq w η r l) :
    IsAdaBoostTrajectoryFrom w η r l ∧ ∀ t, l ≤ t → ∀ i, 0 < w t i := by
  obtain ⟨hy, hH, hwl, hwl_pos, hstep⟩ := htraj
  have hη_dich : ∀ t, l ≤ t → IsMistakeDichotomy (η t) := by
    intro t hlt
    have ht := hstep t hlt
    rw [ht.2.1]
    exact isMistakeDichotomy_mul hy (hH (hseq t) ht.1)
  have hr_abs : ∀ t, l ≤ t → |r t| < 1 := by
    intro t hlt
    have ht := hstep t hlt
    exact abs_lt.mpr ⟨by linarith [ht.2.2.2.1], ht.2.2.2.2.1⟩
  have hw_mem_and_pos : ∀ k, w (l + k) ∈ ProbSimplex ι ∧ ∀ i, 0 < w (l + k) i := by
    intro k
    induction k with
    | zero => exact ⟨hwl, hwl_pos⟩
    | succ k ih =>
      have hlt : l ≤ l + k := Nat.le_add_right l k
      have ht := hstep (l + k) hlt
      have hupd : w (l + (k + 1)) = weightUpdate (w (l + k)) (η (l + k)) (r (l + k)) := by
        rw [← Nat.add_assoc, ht.2.2.2.2.2.2,
          expWeightUpdate_eq_weightUpdate ih.1 (hη_dich (l + k) hlt)
            (by rw [← ht.2.2.1]; exact hr_abs (l + k) hlt),
          ← ht.2.2.1]
      refine ⟨?_, ?_⟩
      · rw [hupd, ht.2.2.1]
        exact weightUpdate_mem_probSimplex ih.1 (hη_dich (l + k) hlt)
          (by rw [← ht.2.2.1]; exact hr_abs (l + k) hlt)
      · intro i
        rw [hupd]
        exact weightUpdate_pos ih.2 (hη_dich (l + k) hlt) (hr_abs (l + k) hlt) i
  refine ⟨fun t hlt ↦ ?_, fun t hlt i ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlt
    have hlt' : l ≤ l + k := Nat.le_add_right l k
    have ht := hstep (l + k) hlt'
    refine ⟨(hw_mem_and_pos k).1, hη_dich (l + k) hlt', ht.2.2.1, hr_abs (l + k) hlt', ?_⟩
    rw [ht.2.2.2.2.2.2,
      expWeightUpdate_eq_weightUpdate (hw_mem_and_pos k).1 (hη_dich (l + k) hlt')
        (by rw [← ht.2.2.1]; exact hr_abs (l + k) hlt'),
      ← ht.2.2.1]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlt
    exact (hw_mem_and_pos k).2 i

/-- Every `IsOptimalAdaBoostRun` restricts to an `IsOptimalAdaBoostTrajectoryFrom` from any
starting iteration `l`. -/
theorem IsOptimalAdaBoostRun.toOptimalTrajectoryFrom {X : Type*} {x : ι → X} {y : ι → ℤ}
    {H : Set (X → ℤ)} {hseq : ℕ → X → ℤ} {w : ℕ → ι → ℝ} {η : ℕ → ι → ℤ} {r : ℕ → ℝ}
    (hrun : IsOptimalAdaBoostRun x y H hseq w η r) (l : ℕ) :
    IsOptimalAdaBoostTrajectoryFrom x y H hseq w η r l :=
  ⟨hrun.1, hrun.2.1, (hrun.toTrajectory.1 l (Nat.zero_le l)).1, hrun.toTrajectory.2 l,
    fun t _hlt ↦ hrun.2.2.2.2 t⟩

end Trajectories

/-! ### Mistake Lattices, Periodic Learning Condition, and Four-Index Partition -/

section MistakeLattice

variable {ι : Type*}

/-- The **mistake lattice** (`def:mistake lattice`, `main.tex` L182–194) from iteration `t` onward:
an `ι × ℕ` matrix whose `(i, s)` entry is the classification outcome `η (t + s) i ∈ {1, -1}` of
data point `i` at iteration `t + s`. -/
def mistakeLattice (η : ℕ → ι → ℤ) (t : ℕ) : ι → ℕ → ℤ :=
  fun i s ↦ η (t + s) i

/-- Definitional evaluation of `mistakeLattice`. -/
@[simp]
theorem mistakeLattice_apply (η : ℕ → ι → ℤ) (t : ℕ) (i : ι) (s : ℕ) :
    mistakeLattice η t i s = η (t + s) i := by
  rfl

/-- One-step **periodic learning condition** ($\nabla$) from iteration `t` to `t + 1`:
no component is misclassified at both `t` and `t + 1` (`η t i = -1 → η (t + 1) i = 1`). -/
def NablaStep (η : ℕ → ι → ℤ) (t : ℕ) : Prop :=
  ∀ i, η t i = -1 → η (t + 1) i = 1

/-- Definitional characterization of `NablaStep`. -/
@[simp]
theorem nablaStep_iff {η : ℕ → ι → ℤ} {t : ℕ} :
    NablaStep η t ↔ ∀ i, η t i = -1 → η (t + 1) i = 1 := by
  rfl

/-- **Periodic learning condition** ($\nabla$) starting from iteration `t₀`:
for every `t ≥ t₀` and every coordinate `i`, `η t i = -1 → η (t + 1) i = 1`
(`main.tex` L200–202). -/
def HasPeriodicLearningConditionFrom (η : ℕ → ι → ℤ) (t₀ : ℕ) : Prop :=
  ∀ t, t₀ ≤ t → NablaStep η t

/-- Definitional characterization of `HasPeriodicLearningConditionFrom`. -/
@[simp]
theorem hasPeriodicLearningConditionFrom_iff {η : ℕ → ι → ℤ} {t₀ : ℕ} :
    HasPeriodicLearningConditionFrom η t₀ ↔ ∀ t, t₀ ≤ t → NablaStep η t := by
  rfl

/-- Global **periodic learning condition** ($\nabla$) holding for all iterations `t ∈ ℕ`. -/
def HasPeriodicLearningCondition (η : ℕ → ι → ℤ) : Prop :=
  HasPeriodicLearningConditionFrom η 0

/-- Definitional characterization of `HasPeriodicLearningCondition`. -/
@[simp]
theorem hasPeriodicLearningCondition_iff {η : ℕ → ι → ℤ} :
    HasPeriodicLearningCondition η ↔ ∀ t, NablaStep η t := by
  simp [HasPeriodicLearningCondition, HasPeriodicLearningConditionFrom]

end MistakeLattice

section FourPartition

variable {ι : Type*} [Fintype ι]

/-- Index set `I⁺`: correctly classified now (`η_curr i = 1`) and previously (`η_prev i = 1`). -/
def IPlus (η_prev η_curr : ι → ℤ) : Finset ι :=
  Finset.univ.filter fun i ↦ η_curr i = 1 ∧ η_prev i = 1

/-- Index set `I⁻`: correctly classified now (`η_curr i = 1`), misclassified previously
(`η_prev i = -1`). -/
def IMinus (η_prev η_curr : ι → ℤ) : Finset ι :=
  Finset.univ.filter fun i ↦ η_curr i = 1 ∧ η_prev i = -1

/-- Index set `J⁺`: misclassified now (`η_curr j = -1`), correctly classified previously
(`η_prev j = 1`). -/
def JPlus (η_prev η_curr : ι → ℤ) : Finset ι :=
  Finset.univ.filter fun j ↦ η_curr j = -1 ∧ η_prev j = 1

/-- Index set `J⁻`: misclassified both now (`η_curr j = -1`) and previously
(`η_prev j = -1`). -/
def JMinus (η_prev η_curr : ι → ℤ) : Finset ι :=
  Finset.univ.filter fun j ↦ η_curr j = -1 ∧ η_prev j = -1

/-- Membership characterization for `IPlus`. -/
@[simp]
theorem mem_IPlus {η_prev η_curr : ι → ℤ} {i : ι} :
    i ∈ IPlus η_prev η_curr ↔ η_curr i = 1 ∧ η_prev i = 1 := by
  simp [IPlus]

/-- Membership characterization for `IMinus`. -/
@[simp]
theorem mem_IMinus {η_prev η_curr : ι → ℤ} {i : ι} :
    i ∈ IMinus η_prev η_curr ↔ η_curr i = 1 ∧ η_prev i = -1 := by
  simp [IMinus]

/-- Membership characterization for `JPlus`. -/
@[simp]
theorem mem_JPlus {η_prev η_curr : ι → ℤ} {j : ι} :
    j ∈ JPlus η_prev η_curr ↔ η_curr j = -1 ∧ η_prev j = 1 := by
  simp [JPlus]

/-- Membership characterization for `JMinus`. -/
@[simp]
theorem mem_JMinus {η_prev η_curr : ι → ℤ} {j : ι} :
    j ∈ JMinus η_prev η_curr ↔ η_curr j = -1 ∧ η_prev j = -1 := by
  simp [JMinus]

/-- `IPlus` and `IMinus` are disjoint. -/
theorem disjoint_IPlus_IMinus (η_prev η_curr : ι → ℤ) :
    Disjoint (IPlus η_prev η_curr) (IMinus η_prev η_curr) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  rw [mem_IPlus] at hi1
  rw [mem_IMinus] at hi2
  omega

/-- `JPlus` and `JMinus` are disjoint. -/
theorem disjoint_JPlus_JMinus (η_prev η_curr : ι → ℤ) :
    Disjoint (JPlus η_prev η_curr) (JMinus η_prev η_curr) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  rw [mem_JPlus] at hj1
  rw [mem_JMinus] at hj2
  omega

/-- `IPlus ∪ IMinus = Iset η_curr` when `η_prev` is a mistake dichotomy. -/
theorem IPlus_union_IMinus [DecidableEq ι] {η_prev η_curr : ι → ℤ}
    (h_prev : IsMistakeDichotomy η_prev) :
    IPlus η_prev η_curr ∪ IMinus η_prev η_curr = Iset η_curr := by
  ext i
  simp only [Finset.mem_union, mem_IPlus, mem_IMinus, mem_Iset]
  rcases h_prev i with h1 | h1 <;> simp [h1]

/-- `JPlus ∪ JMinus = Jset η_curr` when `η_prev` is a mistake dichotomy. -/
theorem JPlus_union_JMinus [DecidableEq ι] {η_prev η_curr : ι → ℤ}
    (h_prev : IsMistakeDichotomy η_prev) :
    JPlus η_prev η_curr ∪ JMinus η_prev η_curr = Jset η_curr := by
  ext j
  simp only [Finset.mem_union, mem_JPlus, mem_JMinus, mem_Jset]
  rcases h_prev j with h1 | h1 <;> simp [h1]

/-- Splitting a sum over `Iset η_curr` along `IPlus` and `IMinus`. -/
theorem sum_IPlus_add_sum_IMinus {η_prev η_curr : ι → ℤ}
    (h_prev : IsMistakeDichotomy η_prev) (f : ι → ℝ) :
    ∑ i ∈ IPlus η_prev η_curr, f i + ∑ i ∈ IMinus η_prev η_curr, f i =
      ∑ i ∈ Iset η_curr, f i := by
  classical
  rw [← Finset.sum_union (disjoint_IPlus_IMinus η_prev η_curr)]
  have hunion : IPlus η_prev η_curr ∪ IMinus η_prev η_curr = Iset η_curr := by
    ext i
    simp only [Finset.mem_union, mem_IPlus, mem_IMinus, mem_Iset]
    rcases h_prev i with h1 | h1 <;> simp [h1]
  rw [hunion]

/-- Splitting a sum over `Jset η_curr` along `JPlus` and `JMinus`. -/
theorem sum_JPlus_add_sum_JMinus {η_prev η_curr : ι → ℤ}
    (h_prev : IsMistakeDichotomy η_prev) (f : ι → ℝ) :
    ∑ j ∈ JPlus η_prev η_curr, f j + ∑ j ∈ JMinus η_prev η_curr, f j =
      ∑ j ∈ Jset η_curr, f j := by
  classical
  rw [← Finset.sum_union (disjoint_JPlus_JMinus η_prev η_curr)]
  have hunion : JPlus η_prev η_curr ∪ JMinus η_prev η_curr = Jset η_curr := by
    ext j
    simp only [Finset.mem_union, mem_JPlus, mem_JMinus, mem_Jset]
    rcases h_prev j with h1 | h1 <;> simp [h1]
  rw [hunion]

/-- `NablaStep η t` holds if and only if `JMinus (η t) (η (t + 1)) = ∅`. -/
theorem nablaStep_iff_JMinus_eq_empty (η : ℕ → ι → ℤ) (t : ℕ)
    (h_curr : IsMistakeDichotomy (η (t + 1))) :
    NablaStep η t ↔ JMinus (η t) (η (t + 1)) = ∅ := by
  constructor
  · intro hnabla
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    rw [mem_JMinus] at hj
    have h1 := hnabla j hj.2
    omega
  · intro hempty i hi
    rw [Finset.eq_empty_iff_forall_notMem] at hempty
    have hnot : i ∉ JMinus (η t) (η (t + 1)) := hempty i
    rw [mem_JMinus] at hnot
    rcases h_curr i with h1 | h1
    · exact h1
    · exact absurd ⟨h1, hi⟩ hnot

/-- When `JMinus η_prev η_curr = ∅`, `Jset η_curr = JPlus η_prev η_curr`. -/
theorem Jset_eq_JPlus_of_JMinus_eq_empty {η_prev η_curr : ι → ℤ}
    (h_prev : IsMistakeDichotomy η_prev) (hempty : JMinus η_prev η_curr = ∅) :
    Jset η_curr = JPlus η_prev η_curr := by
  ext j
  rw [Finset.eq_empty_iff_forall_notMem] at hempty
  simp only [mem_Jset, mem_JPlus]
  constructor
  · intro hj
    refine ⟨hj, ?_⟩
    rcases h_prev j with h1 | h1
    · exact h1
    · exact absurd (mem_JMinus.mpr ⟨hj, h1⟩) (hempty j)
  · exact And.left

/-- When `JMinus η_prev η_curr = ∅`, `IMinus η_prev η_curr = Jset η_prev`. -/
theorem IMinus_eq_Jset_of_JMinus_eq_empty {η_prev η_curr : ι → ℤ}
    (h_curr : IsMistakeDichotomy η_curr) (hempty : JMinus η_prev η_curr = ∅) :
    IMinus η_prev η_curr = Jset η_prev := by
  ext i
  rw [Finset.eq_empty_iff_forall_notMem] at hempty
  simp only [mem_IMinus, mem_Jset]
  constructor
  · exact And.right
  · intro hi
    refine ⟨?_, hi⟩
    rcases h_curr i with h1 | h1
    · exact h1
    · exact absurd (mem_JMinus.mpr ⟨h1, hi⟩) (hempty i)

/-- Under `JMinus η_prev η_curr = ∅`, `IPlus`, `IMinus`, `JPlus` partition `univ` pairwise
disjointly. -/
theorem IPlus_IMinus_JPlus_partition {η_prev η_curr : ι → ℤ}
    (h_prev : IsMistakeDichotomy η_prev) (h_curr : IsMistakeDichotomy η_curr)
    (hempty : JMinus η_prev η_curr = ∅) (f : ι → ℝ) :
    ∑ i ∈ IPlus η_prev η_curr, f i + ∑ i ∈ IMinus η_prev η_curr, f i +
      ∑ j ∈ JPlus η_prev η_curr, f j = ∑ i, f i := by
  rw [sum_IPlus_add_sum_IMinus h_prev, ← Jset_eq_JPlus_of_JMinus_eq_empty h_prev hempty,
    sum_Iset_add_sum_Jset h_curr]

end FourPartition

end Papers.arxiv_2209_06928
