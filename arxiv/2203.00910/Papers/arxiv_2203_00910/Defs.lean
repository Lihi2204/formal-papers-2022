module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raoul Müller, Anita Schöbel, Dominic
   Schuhmacher, "Location problems with cutoff", arXiv:2203.00910 (v1),
   https://arxiv.org/abs/2203.00910. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Barycenter Location Problems with Cutoff and Empty Barycenter: Core Definitions

This module introduces the foundational carriers, objective functionals, optimal value and
minimizer sets, upper bounds, and active/constant point decompositions for `arXiv:2203.00910v1`
(Sections 2 and 3.1).

## Main declarations

* `Papers.arxiv_2203_00910.barycenterObj`, `optVal`, `optSol`: the classical generalized Weber
  / barycenter objective $f(x, \mathcal{A}) = \sum_{a \in \mathcal{A}} d(x, a)^q$, its optimal
  value $\mathcal{Z}^*$, and its minimizer set $\mathcal{X}^*$.
* `Papers.arxiv_2203_00910.cutoffDistPow`, `cutoffObj`, `cutoffOptVal`, `cutoffOptSol`: the
  cutoff distance power $d_C^q(x, y) = \min\{d(x, y)^q, C\}$, objective $f_C(x, \mathcal{A})$,
  optimal value $\mathcal{Z}_C^*$, and minimizer set $\mathcal{X}_C^*$.
* `Papers.arxiv_2203_00910.emptyDistPow`, `emptyObj`, `emptyOptVal`, `emptyOptSol`: the
  extended problem on `Option X` (`none` representing the empty barycenter $\emptyset$ at cost
  $\alpha C$ per demand point), optimal value $\mathcal{Z}_{C,\alpha}^*$, and minimizer set
  $\mathcal{X}_{C,\alpha}^*$.
* `Papers.arxiv_2203_00910.emptyOptVal_le_cutoffOptVal`, `cutoffOptVal_le_optVal`,
  `cutoffOptVal_le_pred_card_mul`, `emptyOptVal_le_mul_min`: comparison and upper bounds between
  $\mathcal{Z}^*$, $\mathcal{Z}_C^*$, and $\mathcal{Z}_{C,\alpha}^*$.
* `Papers.arxiv_2203_00910.activePts`, `constPts`,
  `cutoffObj_eq_barycenterObj_activePts_add`,
  `mem_optSol_activePts_of_mem_cutoffOptSol`,
  `optSol_activePts_subset_cutoffOptSol`: active/constant partition and local-structure
  reduction from $\mathrm{Bar}_C(\mathcal{A})$ to $\mathrm{Bar}(\mathrm{active}_C(\xi^*))$.

## Source correspondence

Corresponds to `MSS_Location_problems.tex` (`arXiv:2203.00910v1`):

* Section 2, diameter definition (lines 158–160): `dist_le_diam_coe`,
  `exists_dist_eq_diam_coe`.
* Section 2, $(\mathrm{Bar}(\mathcal{A}))$ (lines 168–178): `barycenterObj`, `optVal`, `optSol`.
* Section 2, $(\mathrm{Bar}_C(\mathcal{A}))$ (lines 190–203): `cutoffDistPow`, `cutoffObj`,
  `cutoffOptVal`, `cutoffOptSol`.
* Section 2, $(\mathrm{Bar}_{C,\alpha}(\mathcal{A}))$ (lines 230–252): `emptyDistPow`, `emptyObj`,
  `emptyOptVal`, `emptyOptSol`.
* Section 2, Lemma 3 (lines 307–332): `emptyOptVal_le_cutoffOptVal`,
  `cutoffOptVal_le_optVal`, `cutoffOptVal_le_pred_card_mul`, `emptyOptVal_le_mul_min`.
* Section 3, Definition 4, Equation (5), and Lemma 5 (lines 339–387):
  `activePts`, `constPts`, `cutoffObj_eq_barycenterObj_activePts_add`,
  `mem_optSol_activePts_of_mem_cutoffOptSol`, `optSol_activePts_subset_cutoffOptSol`.
-/

@[expose] public section

open Filter Finset Metric Set Topology

namespace Papers.arxiv_2203_00910

/-! ### 1. Classical, Cutoff, and Empty-Option Objectives and Solution Sets -/

section Objectives

variable {X : Type*} [MetricSpace X]

/-- Classical generalized Weber / barycenter objective
$f(x, \mathcal{A}) = \sum_{a \in \mathcal{A}} d(x, a)^q$. -/
noncomputable def barycenterObj (q : ℝ) (A : Finset X) (x : X) : ℝ :=
  ∑ a ∈ A, dist x a ^ q

lemma barycenterObj_def (q : ℝ) (A : Finset X) (x : X) :
    barycenterObj q A x = ∑ a ∈ A, dist x a ^ q := by
  rfl

@[simp]
lemma barycenterObj_empty (q : ℝ) (x : X) :
    barycenterObj q (∅ : Finset X) x = 0 := by
  simp [barycenterObj]

@[simp]
lemma barycenterObj_singleton (q : ℝ) (a x : X) :
    barycenterObj q {a} x = dist x a ^ q := by
  simp [barycenterObj]

lemma barycenterObj_nonneg (q : ℝ) (A : Finset X) (x : X) :
    0 ≤ barycenterObj q A x :=
  Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg q

/-- Optimal objective value $\mathcal{Z}^*(\mathcal{A}) = \inf_{x \in X} f(x, \mathcal{A})$ of
the classical barycenter problem. -/
noncomputable def optVal (q : ℝ) (A : Finset X) : ℝ :=
  ⨅ x : X, barycenterObj q A x

lemma optVal_def (q : ℝ) (A : Finset X) :
    optVal q A = ⨅ x : X, barycenterObj q A x := by
  rfl

/-- Optimal solution set $\mathcal{X}^*(\mathcal{A})$ of the classical barycenter problem. -/
def optSol (q : ℝ) (A : Finset X) : Set X :=
  {x : X | ∀ y : X, barycenterObj q A x ≤ barycenterObj q A y}

@[simp]
lemma mem_optSol_iff (q : ℝ) (A : Finset X) (x : X) :
    x ∈ optSol q A ↔ ∀ y : X, barycenterObj q A x ≤ barycenterObj q A y := by
  rfl

/-- Cutoff distance power $d_C^q(x, y) = \min\{d(x, y)^q, C\}$. -/
noncomputable def cutoffDistPow (q C : ℝ) (x y : X) : ℝ :=
  min (dist x y ^ q) C

lemma cutoffDistPow_def (q C : ℝ) (x y : X) :
    cutoffDistPow q C x y = min (dist x y ^ q) C := by
  rfl

@[simp]
lemma cutoffDistPow_apply (q C : ℝ) (x y : X) :
    cutoffDistPow q C x y = min (dist x y ^ q) C := by
  rfl

lemma cutoffDistPow_comm (q C : ℝ) (x y : X) :
    cutoffDistPow q C x y = cutoffDistPow q C y x := by
  simp [dist_comm]

lemma cutoffDistPow_self {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C) (x : X) :
    cutoffDistPow q C x x = 0 := by
  simp [Real.zero_rpow hq.ne', hC]

lemma cutoffDistPow_nonneg {C : ℝ} (hC : 0 ≤ C) (q : ℝ) (x y : X) :
    0 ≤ cutoffDistPow q C x y :=
  le_min (Real.rpow_nonneg dist_nonneg q) hC

lemma cutoffDistPow_le_cutoff (q C : ℝ) (x y : X) :
    cutoffDistPow q C x y ≤ C :=
  min_le_right _ _

lemma cutoffDistPow_le_rpow (q C : ℝ) (x y : X) :
    cutoffDistPow q C x y ≤ dist x y ^ q :=
  min_le_left _ _

/-- Cutoff barycenter objective
$f_C(x, \mathcal{A}) = \sum_{a \in \mathcal{A}} \min\{d(x, a)^q, C\}$. -/
noncomputable def cutoffObj (q C : ℝ) (A : Finset X) (x : X) : ℝ :=
  ∑ a ∈ A, min (dist x a ^ q) C

lemma cutoffObj_def (q C : ℝ) (A : Finset X) (x : X) :
    cutoffObj q C A x = ∑ a ∈ A, min (dist x a ^ q) C := by
  rfl

lemma cutoffObj_eq_sum_cutoffDistPow (q C : ℝ) (A : Finset X) (x : X) :
    cutoffObj q C A x = ∑ a ∈ A, cutoffDistPow q C x a := by
  rfl

@[simp]
lemma cutoffObj_empty (q C : ℝ) (x : X) :
    cutoffObj q C (∅ : Finset X) x = 0 := by
  simp [cutoffObj]

@[simp]
lemma cutoffObj_singleton (q C : ℝ) (a x : X) :
    cutoffObj q C {a} x = min (dist x a ^ q) C := by
  simp [cutoffObj]

lemma cutoffObj_nonneg {C : ℝ} (hC : 0 ≤ C) (q : ℝ) (A : Finset X) (x : X) :
    0 ≤ cutoffObj q C A x :=
  Finset.sum_nonneg fun _ _ ↦ le_min (Real.rpow_nonneg dist_nonneg q) hC

lemma cutoffObj_le_barycenterObj (q C : ℝ) (A : Finset X) (x : X) :
    cutoffObj q C A x ≤ barycenterObj q A x :=
  Finset.sum_le_sum fun _ _ ↦ min_le_left _ _

lemma cutoffObj_le_card_mul (q C : ℝ) (A : Finset X) (x : X) :
    cutoffObj q C A x ≤ A.card * C := by
  calc
    cutoffObj q C A x ≤ ∑ _a ∈ A, C := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
    _ = A.card * C := by simp

/-- Optimal objective value $\mathcal{Z}_C^*(\mathcal{A}) = \inf_{x \in X} f_C(x, \mathcal{A})$
of the barycenter problem with cutoff. -/
noncomputable def cutoffOptVal (q C : ℝ) (A : Finset X) : ℝ :=
  ⨅ x : X, cutoffObj q C A x

lemma cutoffOptVal_def (q C : ℝ) (A : Finset X) :
    cutoffOptVal q C A = ⨅ x : X, cutoffObj q C A x := by
  rfl

/-- Optimal solution set $\mathcal{X}_C^*(\mathcal{A})$ of the barycenter problem with cutoff. -/
def cutoffOptSol (q C : ℝ) (A : Finset X) : Set X :=
  {x : X | ∀ y : X, cutoffObj q C A x ≤ cutoffObj q C A y}

@[simp]
lemma mem_cutoffOptSol_iff (q C : ℝ) (A : Finset X) (x : X) :
    x ∈ cutoffOptSol q C A ↔ ∀ y : X, cutoffObj q C A x ≤ cutoffObj q C A y := by
  rfl

/-- Extended distance power $d_{C,\alpha}^q$ on `Option X`, where `none` represents the empty
barycenter $\emptyset$ at cost $\alpha C$ to every point of $X$. -/
noncomputable def emptyDistPow (q C α : ℝ) : Option X → Option X → ℝ
  | none, none => 0
  | none, some _ => α * C
  | some _, none => α * C
  | some x, some y => min (dist x y ^ q) C

@[simp]
lemma emptyDistPow_none_none (q C α : ℝ) :
    emptyDistPow q C α (none : Option X) none = 0 := by
  rfl

@[simp]
lemma emptyDistPow_none_some (q C α : ℝ) (y : X) :
    emptyDistPow q C α none (some y) = α * C := by
  rfl

@[simp]
lemma emptyDistPow_some_none (q C α : ℝ) (x : X) :
    emptyDistPow q C α (some x) none = α * C := by
  rfl

@[simp]
lemma emptyDistPow_some_some (q C α : ℝ) (x y : X) :
    emptyDistPow q C α (some x) (some y) = min (dist x y ^ q) C := by
  rfl

/-- Objective $f_{C,\alpha}(x, \mathcal{A}) = \sum_{a \in \mathcal{A}} d_{C,\alpha}^q(x, a)$
of the barycenter problem with cutoff and empty barycenter option (`none`). -/
noncomputable def emptyObj (q C α : ℝ) (A : Finset X) (x : Option X) : ℝ :=
  ∑ a ∈ A, emptyDistPow q C α x (some a)

lemma emptyObj_def (q C α : ℝ) (A : Finset X) (x : Option X) :
    emptyObj q C α A x = ∑ a ∈ A, emptyDistPow q C α x (some a) := by
  rfl

@[simp]
lemma emptyObj_none (q C α : ℝ) (A : Finset X) :
    emptyObj q C α A none = A.card * (α * C) := by
  simp [emptyObj]

@[simp]
lemma emptyObj_some (q C α : ℝ) (A : Finset X) (x : X) :
    emptyObj q C α A (some x) = cutoffObj q C A x := by
  simp [emptyObj, cutoffObj]

lemma emptyObj_nonneg {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α) (q : ℝ) (A : Finset X)
    (x : Option X) :
    0 ≤ emptyObj q C α A x := by
  cases x with
  | none =>
    rw [emptyObj_none]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hα hC)
  | some x =>
    rw [emptyObj_some]
    exact cutoffObj_nonneg hC q A x

/-- Optimal objective value $\mathcal{Z}_{C,\alpha}^*(\mathcal{A})$ of the barycenter problem
with cutoff and empty barycenter option. -/
noncomputable def emptyOptVal (q C α : ℝ) (A : Finset X) : ℝ :=
  ⨅ x : Option X, emptyObj q C α A x

lemma emptyOptVal_def (q C α : ℝ) (A : Finset X) :
    emptyOptVal q C α A = ⨅ x : Option X, emptyObj q C α A x := by
  rfl

/-- Optimal solution set $\mathcal{X}_{C,\alpha}^*(\mathcal{A})$ on `Option X`. -/
def emptyOptSol (q C α : ℝ) (A : Finset X) : Set (Option X) :=
  {x : Option X | ∀ y : Option X, emptyObj q C α A x ≤ emptyObj q C α A y}

@[simp]
lemma mem_emptyOptSol_iff (q C α : ℝ) (A : Finset X) (x : Option X) :
    x ∈ emptyOptSol q C α A ↔
      ∀ y : Option X, emptyObj q C α A x ≤ emptyObj q C α A y := by
  rfl

/-! ### 2. Infimum Bounds, Continuity, and Attainment on Proper Metric Spaces -/

private lemma bddBelow_barycenterObj (q : ℝ) (A : Finset X) :
    BddBelow (range (barycenterObj q A)) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact barycenterObj_nonneg q A x⟩

private lemma bddBelow_cutoffObj {C : ℝ} (hC : 0 ≤ C) (q : ℝ) (A : Finset X) :
    BddBelow (range (cutoffObj q C A)) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact cutoffObj_nonneg hC q A x⟩

private lemma bddBelow_emptyObj {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α) (q : ℝ) (A : Finset X) :
    BddBelow (range (emptyObj q C α A)) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact emptyObj_nonneg hC hα q A x⟩

/-- Every evaluation $f(x, \mathcal{A})$ bounds the optimal value $\mathcal{Z}^*(\mathcal{A})$
from above. -/
lemma optVal_le_barycenterObj (q : ℝ) (A : Finset X) (x : X) :
    optVal q A ≤ barycenterObj q A x :=
  ciInf_le (bddBelow_barycenterObj q A) x

/-- Every evaluation $f_C(x, \mathcal{A})$ bounds $\mathcal{Z}_C^*(\mathcal{A})$ from above
for $C \ge 0$. -/
lemma cutoffOptVal_le_cutoffObj {C : ℝ} (hC : 0 ≤ C) (q : ℝ) (A : Finset X) (x : X) :
    cutoffOptVal q C A ≤ cutoffObj q C A x :=
  ciInf_le (bddBelow_cutoffObj hC q A) x

/-- Every evaluation $f_{C,\alpha}(x, \mathcal{A})$ bounds
$\mathcal{Z}_{C,\alpha}^*(\mathcal{A})$ from above for $C, \alpha \ge 0$. -/
lemma emptyOptVal_le_emptyObj {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α) (q : ℝ) (A : Finset X)
    (x : Option X) :
    emptyOptVal q C α A ≤ emptyObj q C α A x :=
  ciInf_le (bddBelow_emptyObj hC hα q A) x

/-- Greatest-lower-bound criterion for $\mathcal{Z}^*(\mathcal{A})$ on nonempty spaces. -/
lemma le_optVal_iff [Nonempty X] {c : ℝ} (q : ℝ) (A : Finset X) :
    c ≤ optVal q A ↔ ∀ x : X, c ≤ barycenterObj q A x :=
  ⟨fun h x ↦ h.trans (optVal_le_barycenterObj q A x), le_ciInf⟩

/-- Greatest-lower-bound criterion for $\mathcal{Z}_C^*(\mathcal{A})$ on nonempty spaces. -/
lemma le_cutoffOptVal_iff [Nonempty X] {c C : ℝ} (hC : 0 ≤ C) (q : ℝ) (A : Finset X) :
    c ≤ cutoffOptVal q C A ↔ ∀ x : X, c ≤ cutoffObj q C A x :=
  ⟨fun h x ↦ h.trans (cutoffOptVal_le_cutoffObj hC q A x), le_ciInf⟩

/-- Greatest-lower-bound criterion for $\mathcal{Z}_{C,\alpha}^*(\mathcal{A})$. -/
lemma le_emptyOptVal_iff {c C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α) (q : ℝ) (A : Finset X) :
    c ≤ emptyOptVal q C α A ↔ ∀ x : Option X, c ≤ emptyObj q C α A x :=
  ⟨fun h x ↦ h.trans (emptyOptVal_le_emptyObj hC hα q A x), le_ciInf⟩

/-- A point $x$ is optimal for $\mathrm{Bar}(\mathcal{A})$ iff
$f(x, \mathcal{A}) = \mathcal{Z}^*$. -/
lemma mem_optSol_iff_eq_optVal (q : ℝ) (A : Finset X) (x : X) :
    x ∈ optSol q A ↔ barycenterObj q A x = optVal q A := by
  have _ : Nonempty X := ⟨x⟩
  constructor
  · intro hx
    exact le_antisymm (le_ciInf hx) (optVal_le_barycenterObj q A x)
  · intro hx y
    rw [hx]
    exact optVal_le_barycenterObj q A y

/-- A point $x$ is optimal for $\mathrm{Bar}_C(\mathcal{A})$ ($C \ge 0$) iff
$f_C(x, \mathcal{A}) = \mathcal{Z}_C^*$. -/
lemma mem_cutoffOptSol_iff_eq_cutoffOptVal {C : ℝ} (hC : 0 ≤ C) (q : ℝ) (A : Finset X) (x : X) :
    x ∈ cutoffOptSol q C A ↔ cutoffObj q C A x = cutoffOptVal q C A := by
  have _ : Nonempty X := ⟨x⟩
  constructor
  · intro hx
    exact le_antisymm (le_ciInf hx) (cutoffOptVal_le_cutoffObj hC q A x)
  · intro hx y
    rw [hx]
    exact cutoffOptVal_le_cutoffObj hC q A y

/-- An extended point $x \in X \cup \{\emptyset\}$ is optimal for
$\mathrm{Bar}_{C,\alpha}(\mathcal{A})$ ($C, \alpha \ge 0$) iff
$f_{C,\alpha}(x, \mathcal{A}) = \mathcal{Z}_{C,\alpha}^*$. -/
lemma mem_emptyOptSol_iff_eq_emptyOptVal {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α) (q : ℝ)
    (A : Finset X) (x : Option X) :
    x ∈ emptyOptSol q C α A ↔ emptyObj q C α A x = emptyOptVal q C α A := by
  constructor
  · intro hx
    exact le_antisymm (le_ciInf hx) (emptyOptVal_le_emptyObj hC hα q A x)
  · intro hx y
    rw [hx]
    exact emptyOptVal_le_emptyObj hC hα q A y

/-- Continuity of the classical objective $x \mapsto f(x, \mathcal{A})$ for $q > 0$. -/
lemma continuous_barycenterObj {q : ℝ} (hq : 0 < q) (A : Finset X) :
    Continuous (barycenterObj q A) := by
  classical
  unfold barycenterObj
  induction A using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hterm : Continuous (fun x : X ↦ dist x a ^ q) :=
      (Real.continuous_rpow_const hq.le).comp (continuous_id.dist continuous_const)
    have hsum : Continuous (fun x : X ↦ dist x a ^ q + ∑ b ∈ s, dist x b ^ q) :=
      hterm.add ih
    refine hsum.congr fun x ↦ ?_
    rw [Finset.sum_insert ha]

/-- Continuity of the cutoff objective $x \mapsto f_C(x, \mathcal{A})$ for $q > 0$. -/
lemma continuous_cutoffObj {q : ℝ} (hq : 0 < q) (C : ℝ) (A : Finset X) :
    Continuous (cutoffObj q C A) := by
  classical
  unfold cutoffObj
  induction A using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hterm : Continuous (fun x : X ↦ min (dist x a ^ q) C) :=
      ((Real.continuous_rpow_const hq.le).comp (continuous_id.dist continuous_const)).min
        continuous_const
    have hsum : Continuous (fun x : X ↦ min (dist x a ^ q) C + ∑ b ∈ s, min (dist x b ^ q) C) :=
      hterm.add ih
    refine hsum.congr fun x ↦ ?_
    rw [Finset.sum_insert ha]

/-- Existence of a classical barycenter $\xi^* \in \mathcal{X}^*(\mathcal{A})$ on any nonempty
proper metric space (including $\mathbb{R}^k$ under any norm) for $q > 0$. -/
theorem optSol_nonempty [ProperSpace X] [Nonempty X] {q : ℝ} (hq : 0 < q) (A : Finset X) :
    (optSol q A).Nonempty := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    exact ⟨x₀, fun y ↦ by simp⟩
  · let R : ℝ := (barycenterObj q A a₀) ^ (1 / q)
    have hR : 0 ≤ R := Real.rpow_nonneg (barycenterObj_nonneg q A a₀) _
    have hne : (closedBall a₀ R).Nonempty := ⟨a₀, mem_closedBall_self hR⟩
    obtain ⟨ξ, _, hξmin⟩ :=
      (isCompact_closedBall a₀ R).exists_isMinOn hne (continuous_barycenterObj hq A).continuousOn
    refine ⟨ξ, fun y ↦ ?_⟩
    by_cases hy : y ∈ closedBall a₀ R
    · exact hξmin hy
    · rw [mem_closedBall, not_le] at hy
      have hle_a₀ : barycenterObj q A ξ ≤ barycenterObj q A a₀ :=
        hξmin (mem_closedBall_self hR)
      have ha₀_lt : barycenterObj q A a₀ < dist y a₀ ^ q := by
        have h2 : R ^ q < dist y a₀ ^ q := Real.rpow_lt_rpow hR hy hq
        have hRq : R ^ q = barycenterObj q A a₀ := by
          dsimp [R]
          rw [← Real.rpow_mul (barycenterObj_nonneg q A a₀), one_div_mul_cancel hq.ne',
            Real.rpow_one]
        rwa [hRq] at h2
      have hterm : dist y a₀ ^ q ≤ barycenterObj q A y := by
        rw [barycenterObj_def]
        exact Finset.single_le_sum (f := fun b ↦ dist y b ^ q)
          (fun _ _ ↦ Real.rpow_nonneg dist_nonneg q) ha₀
      linarith

/-- Existence of an optimal solution $\xi^* \in \mathcal{X}_C^*(\mathcal{A})$ to the cutoff
barycenter problem on any nonempty proper metric space for $q > 0$ and $C > 0$. -/
theorem cutoffOptSol_nonempty [ProperSpace X] [Nonempty X] {q C : ℝ} (hq : 0 < q) (hC : 0 < C)
    (A : Finset X) :
    (cutoffOptSol q C A).Nonempty := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    exact ⟨x₀, fun y ↦ by simp⟩
  · let r : ℝ := C ^ (1 / q)
    have hr : 0 < r := Real.rpow_pos_of_pos hC (1 / q)
    let K : Set X := ⋃ a ∈ A, closedBall a r
    have hK_ne : K.Nonempty := ⟨a₀, mem_biUnion ha₀ (mem_closedBall_self hr.le)⟩
    have hK_comp : IsCompact K := A.isCompact_biUnion fun a _ ↦ isCompact_closedBall a r
    obtain ⟨ξ, _, hξmin⟩ :=
      hK_comp.exists_isMinOn hK_ne (continuous_cutoffObj hq C A).continuousOn
    refine ⟨ξ, fun y ↦ ?_⟩
    by_cases hy : y ∈ K
    · exact hξmin hy
    · have hy_out : ∀ a ∈ A, C ≤ dist y a ^ q := by
        intro a ha
        have hya : r < dist y a := by
          by_contra hle
          push Not at hle
          exact hy (mem_biUnion ha (by rwa [mem_closedBall]))
        have hpow : r ^ q < dist y a ^ q := Real.rpow_lt_rpow hr.le hya hq
        have hrq : r ^ q = C := by
          dsimp [r]
          rw [← Real.rpow_mul hC.le, one_div_mul_cancel hq.ne', Real.rpow_one]
        linarith
      have hy_val : cutoffObj q C A y = A.card * C := by
        unfold cutoffObj
        calc
          ∑ a ∈ A, min (dist y a ^ q) C = ∑ _a ∈ A, C :=
            Finset.sum_congr rfl fun a ha ↦ min_eq_right (hy_out a ha)
          _ = A.card * C := by simp
      rw [hy_val]
      exact cutoffObj_le_card_mul q C A ξ

/-- Existence of an optimal solution $\xi^* \in \mathcal{X}_{C,\alpha}^*(\mathcal{A})$ to the
cutoff barycenter problem with empty option on any nonempty proper metric space. -/
theorem emptyOptSol_nonempty [ProperSpace X] [Nonempty X] {q C : ℝ} (hq : 0 < q) (hC : 0 < C)
    (α : ℝ) (A : Finset X) :
    (emptyOptSol q C α A).Nonempty := by
  obtain ⟨ξ, hξ⟩ := cutoffOptSol_nonempty hq hC A
  by_cases hcmp : emptyObj q C α A none ≤ cutoffObj q C A ξ
  · refine ⟨none, fun y ↦ ?_⟩
    cases y with
    | none => exact le_rfl
    | some z =>
      rw [emptyObj_some]
      exact hcmp.trans (hξ z)
  · push Not at hcmp
    refine ⟨some ξ, fun y ↦ ?_⟩
    cases y with
    | none =>
      rw [emptyObj_some]
      exact hcmp.le
    | some z =>
      simpa using hξ z

/-- Finite-set diameter bound: for every pair $a_1, a_2 \in \mathcal{A}$,
$d(a_1, a_2) \le \mathrm{diam}(\mathcal{A})$. -/
lemma dist_le_diam_coe {A : Finset X} {a₁ a₂ : X} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) :
    dist a₁ a₂ ≤ Metric.diam (A : Set X) :=
  Metric.dist_le_diam_of_mem A.finite_toSet.isBounded ha₁ ha₂

/-- On a nonempty finite set $\mathcal{A}$, $\mathrm{diam}(\mathcal{A})$ is attained by two points
$a_1, a_2 \in \mathcal{A}$. -/
lemma exists_dist_eq_diam_coe {A : Finset X} (hA : A.Nonempty) :
    ∃ a₁ ∈ A, ∃ a₂ ∈ A, dist a₁ a₂ = Metric.diam (A : Set X) := by
  classical
  let P := A ×ˢ A
  have hP : P.Nonempty := hA.product hA
  obtain ⟨⟨a₁, a₂⟩, hmem, hmax⟩ := P.exists_max_image (fun p : X × X ↦ dist p.1 p.2) hP
  rcases Finset.mem_product.mp hmem with ⟨ha₁, ha₂⟩
  refine ⟨a₁, ha₁, a₂, ha₂, le_antisymm (dist_le_diam_coe ha₁ ha₂) ?_⟩
  refine Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy ↦ ?_
  exact hmax (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)

/-- Singleton classical barycenter characterization for $q > 0$: $\mathcal{X}^*(\{a\}) = \{a\}$. -/
lemma optSol_singleton {q : ℝ} (hq : 0 < q) (a : X) :
    optSol q ({a} : Finset X) = {a} := by
  ext x
  simp only [mem_optSol_iff, barycenterObj_singleton, mem_singleton_iff]
  constructor
  · intro hx
    have h0 : dist x a ^ q ≤ 0 := by
      simpa [Real.zero_rpow hq.ne'] using hx a
    have h_eq : dist x a ^ q = 0 :=
      le_antisymm h0 (Real.rpow_nonneg dist_nonneg q)
    have hd0 : dist x a = 0 := by
      by_contra hne
      have hpos : 0 < dist x a := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos q).ne' h_eq
    exact dist_eq_zero.mp hd0
  · rintro rfl y
    rw [dist_self, Real.zero_rpow hq.ne']
    exact Real.rpow_nonneg dist_nonneg q

end Objectives

/-! ### 3. Relations and Upper Bounds Between the Three Problems -/

section UpperBounds

variable {X : Type*} [MetricSpace X]

/-- Lemma 3(i), first inequality:
$\mathcal{Z}_{C,\alpha}^*(\mathcal{A}) \le \mathcal{Z}_C^*(\mathcal{A})$. -/
theorem emptyOptVal_le_cutoffOptVal [Nonempty X] {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α)
    (q : ℝ) (A : Finset X) :
    emptyOptVal q C α A ≤ cutoffOptVal q C A := by
  refine le_ciInf fun x ↦ ?_
  calc
    emptyOptVal q C α A ≤ emptyObj q C α A (some x) :=
      emptyOptVal_le_emptyObj hC hα q A (some x)
    _ = cutoffObj q C A x := emptyObj_some q C α A x

/-- Lemma 3(i), second inequality:
$\mathcal{Z}_C^*(\mathcal{A}) \le \mathcal{Z}^*(\mathcal{A})$. -/
theorem cutoffOptVal_le_optVal [Nonempty X] {C : ℝ} (hC : 0 ≤ C) (q : ℝ) (A : Finset X) :
    cutoffOptVal q C A ≤ optVal q A := by
  refine le_ciInf fun x ↦ ?_
  exact (cutoffOptVal_le_cutoffObj hC q A x).trans (cutoffObj_le_barycenterObj q C A x)

/-- Pointwise bound $f_C(a, \mathcal{A}) \le (|\mathcal{A}| - 1) C$ at any facility
$a \in \mathcal{A}$ for $q > 0$ and $C \ge 0$. -/
lemma cutoffObj_mem_le_pred_card_mul {C q : ℝ} (hq : 0 < q) (hC : 0 ≤ C) {A : Finset X}
    {a : X} (ha : a ∈ A) :
    cutoffObj q C A a ≤ ((A.card : ℝ) - 1) * C := by
  classical
  rw [cutoffObj, ← Finset.add_sum_erase A _ ha]
  have hself : min (dist a a ^ q) C = 0 := by
    simp [Real.zero_rpow hq.ne', hC]
  have herase : ∑ b ∈ A.erase a, min (dist a b ^ q) C ≤ ((A.erase a).card : ℝ) * C := by
    calc
      ∑ b ∈ A.erase a, min (dist a b ^ q) C ≤ ∑ _b ∈ A.erase a, C :=
        Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
      _ = ((A.erase a).card : ℝ) * C := by simp
  have hcard : ((A.erase a).card : ℝ) = (A.card : ℝ) - 1 := by
    have h1 : (A.erase a).card + 1 = A.card := Finset.card_erase_add_one ha
    exact eq_sub_of_add_eq (by exact_mod_cast h1)
  rw [hcard] at herase
  linarith

/-- Lemma 3(ii): for any nonempty finite set $\mathcal{A}$ with
$n = |\mathcal{A}|$, $\mathcal{Z}_C^*(\mathcal{A}) \le (n - 1) C$. -/
theorem cutoffOptVal_le_pred_card_mul {C q : ℝ} (hq : 0 < q) (hC : 0 ≤ C) {A : Finset X}
    (hA : A.Nonempty) :
    cutoffOptVal q C A ≤ ((A.card : ℝ) - 1) * C := by
  obtain ⟨a, ha⟩ := hA
  exact (cutoffOptVal_le_cutoffObj hC q A a).trans (cutoffObj_mem_le_pred_card_mul hq hC ha)

/-- Lemma 3(iii): for any nonempty finite set $\mathcal{A}$ with
$n = |\mathcal{A}|$, $\mathcal{Z}_{C,\alpha}^*(\mathcal{A}) \le C \cdot \min\{n - 1, n \alpha\}$. -/
theorem emptyOptVal_le_mul_min {C α q : ℝ} (hq : 0 < q) (hC : 0 ≤ C) (hα : 0 ≤ α)
    {A : Finset X} (hA : A.Nonempty) :
    emptyOptVal q C α A ≤ C * min ((A.card : ℝ) - 1) ((A.card : ℝ) * α) := by
  have _ : Nonempty X := ⟨hA.choose⟩
  rw [mul_min_of_nonneg _ _ hC]
  refine le_min ?_ ?_
  · calc
      emptyOptVal q C α A ≤ cutoffOptVal q C A := emptyOptVal_le_cutoffOptVal hC hα q A
      _ ≤ ((A.card : ℝ) - 1) * C := cutoffOptVal_le_pred_card_mul hq hC hA
      _ = C * ((A.card : ℝ) - 1) := mul_comm _ _
  · calc
      emptyOptVal q C α A ≤ emptyObj q C α A none := emptyOptVal_le_emptyObj hC hα q A none
      _ = (A.card : ℝ) * (α * C) := emptyObj_none q C α A
      _ = C * ((A.card : ℝ) * α) := by ring

end UpperBounds

/-! ### 4. Active/Constant Partition and Local Structure -/

section ActiveStructure

variable {X : Type*} [MetricSpace X]

/-- Definition 4 (`MSS_Location_problems.tex:L339`): active demand points
$\mathrm{active}_C(x) = \{a \in \mathcal{A} : d(x, a)^q \le C\}$. -/
noncomputable def activePts (q C : ℝ) (A : Finset X) (x : X) : Finset X :=
  by classical exact A.filter (fun a ↦ dist x a ^ q ≤ C)

/-- Definition 4 (`MSS_Location_problems.tex:L339`): constant (cut-off) demand points
$\mathrm{const}_C(x) = \mathcal{A} \setminus \mathrm{active}_C(x)$. -/
noncomputable def constPts (q C : ℝ) (A : Finset X) (x : X) : Finset X :=
  by classical exact A \ activePts q C A x

@[simp]
lemma mem_activePts_iff {q C : ℝ} {A : Finset X} {x a : X} :
    a ∈ activePts q C A x ↔ a ∈ A ∧ dist x a ^ q ≤ C := by
  classical
  simp [activePts]

@[simp]
lemma mem_constPts_iff {q C : ℝ} {A : Finset X} {x a : X} :
    a ∈ constPts q C A x ↔ a ∈ A ∧ C < dist x a ^ q := by
  classical
  simp only [constPts, Finset.mem_sdiff, mem_activePts_iff, not_and, not_le]
  exact ⟨fun ⟨ha, h⟩ ↦ ⟨ha, h ha⟩, fun ⟨ha, h⟩ ↦ ⟨ha, fun _ ↦ h⟩⟩

lemma activePts_subset (q C : ℝ) (A : Finset X) (x : X) :
    activePts q C A x ⊆ A := by
  intro a ha
  exact (mem_activePts_iff.mp ha).1

lemma constPts_subset (q C : ℝ) (A : Finset X) (x : X) :
    constPts q C A x ⊆ A := by
  intro a ha
  exact (mem_constPts_iff.mp ha).1

lemma disjoint_activePts_constPts (q C : ℝ) (A : Finset X) (x : X) :
    Disjoint (activePts q C A x) (constPts q C A x) := by
  classical
  rw [Finset.disjoint_left]
  intro a ha hc
  exact not_lt_of_ge (mem_activePts_iff.mp ha).2 (mem_constPts_iff.mp hc).2

lemma union_activePts_constPts [DecidableEq X] (q C : ℝ) (A : Finset X) (x : X) :
    activePts q C A x ∪ constPts q C A x = A := by
  ext a
  simp only [Finset.mem_union, mem_activePts_iff, mem_constPts_iff]
  constructor
  · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
  · intro ha
    rcases le_or_gt (dist x a ^ q) C with h | h
    · exact Or.inl ⟨ha, h⟩
    · exact Or.inr ⟨ha, h⟩

lemma card_activePts_add_card_constPts (q C : ℝ) (A : Finset X) (x : X) :
    (activePts q C A x).card + (constPts q C A x).card = A.card := by
  classical
  rw [← Finset.card_union_of_disjoint (disjoint_activePts_constPts q C A x),
    union_activePts_constPts]

/-- Equation (3): decomposition of $f_C(x, \mathcal{A})$ into its active
classical sum and its constant cut-off count:
$f_C(x, \mathcal{A}) = f(x, \mathrm{active}_C(x)) + C \cdot |\mathrm{const}_C(x)|$. -/
theorem cutoffObj_eq_barycenterObj_activePts_add (q C : ℝ) (A : Finset X) (x : X) :
    cutoffObj q C A x =
      barycenterObj q (activePts q C A x) x + C * (constPts q C A x).card := by
  classical
  have hunion := union_activePts_constPts q C A x
  have hdisj := disjoint_activePts_constPts q C A x
  unfold cutoffObj barycenterObj
  conv_lhs => rw [← hunion]
  rw [Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    exact min_eq_left (mem_activePts_iff.mp ha).2
  · calc
      ∑ a ∈ constPts q C A x, min (dist x a ^ q) C = ∑ _a ∈ constPts q C A x, C :=
        Finset.sum_congr rfl fun a ha ↦ min_eq_right (mem_constPts_iff.mp ha).2.le
      _ = C * (constPts q C A x).card := by simp [mul_comm]

/-- For any fixed subset $S \subseteq \mathcal{A}$ and any $y \in X$,
$f_C(y, \mathcal{A}) \le f(y, S) + C \cdot |\mathcal{A} \setminus S|$. -/
lemma cutoffObj_le_barycenterObj_add_sdiff [DecidableEq X] (q C : ℝ) {A S : Finset X}
    (hS : S ⊆ A) (y : X) :
    cutoffObj q C A y ≤ barycenterObj q S y + C * (A \ S).card := by
  have hunion : S ∪ (A \ S) = A := Finset.union_sdiff_of_subset hS
  have hdisj : Disjoint S (A \ S) := disjoint_sdiff_self_right
  unfold cutoffObj barycenterObj
  conv_lhs => rw [← hunion]
  rw [Finset.sum_union hdisj]
  refine add_le_add ?_ ?_
  · exact Finset.sum_le_sum fun a _ ↦ min_le_left (dist y a ^ q) C
  · calc
      ∑ a ∈ A \ S, min (dist y a ^ q) C ≤ ∑ _a ∈ A \ S, C :=
        Finset.sum_le_sum fun a _ ↦ min_le_right (dist y a ^ q) C
      _ = C * (A \ S).card := by simp [mul_comm]

/-- Lower bound $C \cdot |\mathrm{const}_C(x)| \le f_C(x, \mathcal{A})$ from equation (3). -/
lemma mul_card_constPts_le_cutoffObj (q C : ℝ) (A : Finset X) (x : X) :
    C * (constPts q C A x).card ≤ cutoffObj q C A x := by
  rw [cutoffObj_eq_barycenterObj_activePts_add]
  linarith [barycenterObj_nonneg q (activePts q C A x) x]

/-- Lemma 5(i): every optimal solution $\xi^* \in \mathcal{X}_C^*(\mathcal{A})$
is an optimal solution of the classical problem $\mathrm{Bar}(\mathrm{active}_C(\xi^*))$. -/
theorem mem_optSol_activePts_of_mem_cutoffOptSol {q C : ℝ} {A : Finset X} {ξ : X}
    (hξ : ξ ∈ cutoffOptSol q C A) :
    ξ ∈ optSol q (activePts q C A ξ) := by
  classical
  rw [mem_optSol_iff]
  intro y
  by_contra hlt
  push Not at hlt
  have hconst : A \ activePts q C A ξ = constPts q C A ξ := by
    ext a
    simp only [Finset.mem_sdiff, mem_activePts_iff, mem_constPts_iff, not_and, not_le]
    exact ⟨fun ⟨ha, h⟩ ↦ ⟨ha, h ha⟩, fun ⟨ha, h⟩ ↦ ⟨ha, fun _ ↦ h⟩⟩
  have hy_ub :
      cutoffObj q C A y ≤
        barycenterObj q (activePts q C A ξ) y + C * (constPts q C A ξ).card := by
    rw [← hconst]
    exact cutoffObj_le_barycenterObj_add_sdiff q C (activePts_subset q C A ξ) y
  have hξ_eq := cutoffObj_eq_barycenterObj_activePts_add q C A ξ
  have hopt := hξ y
  linarith

/-- Lemma 5(ii): every optimal solution of
$\mathrm{Bar}(\mathrm{active}_C(\xi^*))$ is also an optimal solution of
$\mathrm{Bar}_C(\mathcal{A})$, i.e.,
$\mathcal{X}^*(\mathrm{active}_C(\xi^*)) \subseteq \mathcal{X}_C^*(\mathcal{A})$. -/
theorem optSol_activePts_subset_cutoffOptSol {q C : ℝ} {A : Finset X} {ξ : X}
    (hξ : ξ ∈ cutoffOptSol q C A) :
    optSol q (activePts q C A ξ) ⊆ cutoffOptSol q C A := by
  classical
  intro η hη
  have hξ_act : ξ ∈ optSol q (activePts q C A ξ) :=
    mem_optSol_activePts_of_mem_cutoffOptSol hξ
  have h_eq :
      barycenterObj q (activePts q C A ξ) η = barycenterObj q (activePts q C A ξ) ξ :=
    le_antisymm (hη ξ) (hξ_act η)
  have hconst : A \ activePts q C A ξ = constPts q C A ξ := by
    ext a
    simp only [Finset.mem_sdiff, mem_activePts_iff, mem_constPts_iff, not_and, not_le]
    exact ⟨fun ⟨ha, h⟩ ↦ ⟨ha, h ha⟩, fun ⟨ha, h⟩ ↦ ⟨ha, fun _ ↦ h⟩⟩
  have hη_le : cutoffObj q C A η ≤ cutoffObj q C A ξ := by
    calc
      cutoffObj q C A η ≤
          barycenterObj q (activePts q C A ξ) η + C * (A \ activePts q C A ξ).card :=
        cutoffObj_le_barycenterObj_add_sdiff q C (activePts_subset q C A ξ) η
      _ = barycenterObj q (activePts q C A ξ) ξ + C * (constPts q C A ξ).card := by
        rw [h_eq, hconst]
      _ = cutoffObj q C A ξ := (cutoffObj_eq_barycenterObj_activePts_add q C A ξ).symm
  intro y
  exact hη_le.trans (hξ y)

/-- For $q > 0$, $C > 0$, and $\mathcal{A}$ nonempty, every optimal solution
$\xi^* \in \mathcal{X}_C^*(\mathcal{A})$ has at least one active point. -/
lemma activePts_nonempty_of_mem_cutoffOptSol {q C : ℝ} (hq : 0 < q) (hC : 0 < C) {A : Finset X}
    (hA : A.Nonempty) {ξ : X} (hξ : ξ ∈ cutoffOptSol q C A) :
    (activePts q C A ξ).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hcard : (constPts q C A ξ).card = A.card := by
    have h := card_activePts_add_card_constPts q C A ξ
    simpa [hemp] using h
  have hval : cutoffObj q C A ξ = A.card * C := by
    rw [cutoffObj_eq_barycenterObj_activePts_add, hemp, barycenterObj_empty, zero_add, hcard,
      mul_comm]
  obtain ⟨a₀, ha₀⟩ := hA
  have hub : cutoffObj q C A a₀ ≤ ((A.card : ℝ) - 1) * C :=
    cutoffObj_mem_le_pred_card_mul hq hC.le ha₀
  have hopt : cutoffObj q C A ξ ≤ cutoffObj q C A a₀ := hξ a₀
  linarith

/-- Equivalence $d(x, y)^q \le C \iff d(x, y) \le C^{1/q}$ for $q > 0$ and $C \ge 0$. -/
lemma dist_rpow_le_iff {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C) (x y : X) :
    dist x y ^ q ≤ C ↔ dist x y ≤ C ^ (1 / q) := by
  have hqinv : 0 < 1 / q := one_div_pos.mpr hq
  constructor
  · intro h
    calc
      dist x y = (dist x y ^ q) ^ (1 / q) := by
        rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hq.ne', Real.rpow_one]
      _ ≤ C ^ (1 / q) := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg q) h hqinv.le
  · intro h
    calc
      dist x y ^ q ≤ (C ^ (1 / q)) ^ q := Real.rpow_le_rpow dist_nonneg h hq.le
      _ = C := by
        rw [← Real.rpow_mul hC, one_div_mul_cancel hq.ne', Real.rpow_one]

end ActiveStructure

end Papers.arxiv_2203_00910
