/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Obmann, Markus Haltmeier,
   "Convergence analysis of critical point regularization with non-convex regularizers",
   arXiv:2207.14480 (v2), https://arxiv.org/abs/2207.14480, DOI:
   https://doi.org/10.1088/1361-6420/acdd8d. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.DirectMethod
public import PaperLib.Optimization.VariationalAnalysis.NormalCone

import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Definitions and Canonical Carriers for Critical Point Regularization (`arxiv-2207.14480`)

Canonical definitions, `Prop`-valued condition predicates, neural network carriers, double-well and
quartic-well potentials, and forward operators for Obmann–Haltmeier, *Convergence analysis of
critical point regularization with non-convex regularizers* (`arXiv:2207.14480`).

## Main declarations

* Relative subdifferentials and critical points (Definition 2.1, Definition 2.3, Algorithm 1):
  `Papers.arxiv_2207_14480.relSubdiff`, `Papers.arxiv_2207_14480.IsRelSubdiff`,
  `Papers.arxiv_2207_14480.IsRelCritPoint`, `Papers.arxiv_2207_14480.relCritPoints`,
  `Papers.arxiv_2207_14480.relSubgradientIterate`,
  `Papers.arxiv_2207_14480.IsRelSubgradientDescent`.
* Regularization condition and limiting objects (Condition 3.1, Equation (3.1)):
  `Papers.arxiv_2207_14480.CriticalPointRegCond`, `Papers.arxiv_2207_14480.tikhonovObj`,
  `Papers.arxiv_2207_14480.solSet`, `Papers.arxiv_2207_14480.convexNormalCone`,
  `Papers.arxiv_2207_14480.frechetNormalCone_eq_convexNormalCone_of_convex`.
* Quasi-homogeneity and neural network architectures (Section 4.4, Theorem 4.4):
  `Papers.arxiv_2207_14480.HasQuasiDeriv`, `Papers.arxiv_2207_14480.IsQuasiHomogeneous`,
  `Papers.arxiv_2207_14480.QuasiNet`, `Papers.arxiv_2207_14480.QuasiNet.eval`,
  `Papers.arxiv_2207_14480.QuasiNet.AllQuasiHomogeneous`.
* Diagonal `lp` multipliers, double-well potentials, and simulation forward operators:
  `Papers.arxiv_2207_14480.memℓp_smul_of_bdd`, `Papers.arxiv_2207_14480.diagMulLpCLM`,
  `Papers.arxiv_2207_14480.doubleWellAtom`, `Papers.arxiv_2207_14480.doubleWellDeriv`,
  `Papers.arxiv_2207_14480.doubleWellConvexEnvelope`,
  `Papers.arxiv_2207_14480.doubleWellConvexEnvelopeSource`,
  `Papers.arxiv_2207_14480.quarticDoubleWell`, `Papers.arxiv_2207_14480.cumsumOp`,
  `Papers.arxiv_2207_14480.inpaintingOp`.

## Source correspondence

* `main.tex`: Definition 2.1, Definition 2.3, Algorithm 1, Condition 3.1, Equation (3.1),
  Section 4.4, Theorem 4.4, Section 4, Section 5. See `README.md#formalization-notes` for
  formalization notes.
-/

public section

namespace Papers.arxiv_2207_14480

open Filter Set VariationalAnalysis
open scoped ENNReal Topology

/-! ### Relative subdifferentials, critical points, and subgradient descent -/

section RelSubdiff

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- The `φ`-relative subdifferential `∂_φ F(x)` of `F : X → ℝ` at `x : X`, consisting of all
continuous linear functionals `r : StrongDual ℝ X` satisfying
`F x + r (u - x) ≤ F u + φ u` for every `u : X`. -/
def relSubdiff (F φ : X → ℝ) (x : X) : Set (StrongDual ℝ X) :=
  {r | ∀ u : X, F x + r (u - x) ≤ F u + φ u}

/-- Definitional unfolding of `Papers.arxiv_2207_14480.relSubdiff`. -/
theorem relSubdiff_def (F φ : X → ℝ) (x : X) :
    relSubdiff F φ x = {r : StrongDual ℝ X | ∀ u : X, F x + r (u - x) ≤ F u + φ u} := by
  rw [relSubdiff]

/-- Membership characterization for `Papers.arxiv_2207_14480.relSubdiff`. -/
@[grind =]
theorem mem_relSubdiff_iff {F φ : X → ℝ} {x : X} {r : StrongDual ℝ X} :
    r ∈ relSubdiff F φ x ↔ ∀ u : X, F x + r (u - x) ≤ F u + φ u := by
  rw [relSubdiff_def]; rfl

/-- Bregman-distance characterization of `Papers.arxiv_2207_14480.relSubdiff`. -/
theorem relSubdiff_bregman_iff {F φ : X → ℝ} {x : X} {r : StrongDual ℝ X} :
    r ∈ relSubdiff F φ x ↔ ∀ u : X, -φ u ≤ F u - F x - r (u - x) := by
  simp only [mem_relSubdiff_iff]
  exact forall_congr' fun u ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- A functional `F : X → ℝ` is `φ`-relatively subdifferentiable if `∂_φ F(x)` is nonempty at
every point `x : X`. -/
def IsRelSubdiff (F φ : X → ℝ) : Prop :=
  ∀ x : X, (relSubdiff F φ x).Nonempty

/-- Definitional unfolding of `Papers.arxiv_2207_14480.IsRelSubdiff`. -/
theorem isRelSubdiff_def (F φ : X → ℝ) :
    IsRelSubdiff F φ ↔ ∀ x : X, (relSubdiff F φ x).Nonempty := Iff.rfl

/-- Logical characterization of `Papers.arxiv_2207_14480.IsRelSubdiff`. -/
@[grind =]
theorem isRelSubdiff_iff {F φ : X → ℝ} :
    IsRelSubdiff F φ ↔ ∀ x : X, (relSubdiff F φ x).Nonempty := Iff.rfl

/-- A point `x : X` is a `φ`-critical point of `F : X → ℝ` if `0 ∈ ∂_φ F(x)`. -/
def IsRelCritPoint (F φ : X → ℝ) (x : X) : Prop :=
  (0 : StrongDual ℝ X) ∈ relSubdiff F φ x

/-- Definitional unfolding of `Papers.arxiv_2207_14480.IsRelCritPoint`. -/
theorem isRelCritPoint_def (F φ : X → ℝ) (x : X) :
    IsRelCritPoint F φ x ↔ (0 : StrongDual ℝ X) ∈ relSubdiff F φ x := Iff.rfl

/-- Membership of zero in `relSubdiff` characterization of `IsRelCritPoint`. -/
theorem isRelCritPoint_iff_zero_mem {F φ : X → ℝ} {x : X} :
    IsRelCritPoint F φ x ↔ (0 : StrongDual ℝ X) ∈ relSubdiff F φ x := Iff.rfl

/-- Pointwise inequality characterization of `Papers.arxiv_2207_14480.IsRelCritPoint`. -/
@[grind =]
theorem isRelCritPoint_iff {F φ : X → ℝ} {x : X} :
    IsRelCritPoint F φ x ↔ ∀ u : X, F x ≤ F u + φ u := by
  simp [isRelCritPoint_def, mem_relSubdiff_iff]

/-- The set `crit_φ F` of all `φ`-critical points of `F : X → ℝ`. -/
def relCritPoints (F φ : X → ℝ) : Set X :=
  {x | IsRelCritPoint F φ x}

/-- Definitional unfolding of `Papers.arxiv_2207_14480.relCritPoints`. -/
theorem relCritPoints_def (F φ : X → ℝ) :
    relCritPoints F φ = {x : X | IsRelCritPoint F φ x} := by
  rw [relCritPoints]

/-- Membership characterization for `Papers.arxiv_2207_14480.relCritPoints`. -/
@[simp, grind =]
theorem mem_relCritPoints_iff {F φ : X → ℝ} {x : X} :
    x ∈ relCritPoints F φ ↔ IsRelCritPoint F φ x := by
  rw [relCritPoints_def]; rfl

end RelSubdiff

section Descent

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Canonical iterate sequence `x_{n+1} = x_n - η_n • g_n` for relative subgradient descent. -/
def relSubgradientIterate (x₀ : X) (g : ℕ → X) (η : ℕ → ℝ) : ℕ → X
  | 0 => x₀
  | n + 1 => relSubgradientIterate x₀ g η n - η n • g n

/-- Initial iterate of `relSubgradientIterate`. -/
@[simp, grind =]
theorem relSubgradientIterate_zero (x₀ : X) (g : ℕ → X) (η : ℕ → ℝ) :
    relSubgradientIterate x₀ g η 0 = x₀ := by
  rw [relSubgradientIterate]

/-- Recursive step of `relSubgradientIterate`. -/
@[simp, grind =]
theorem relSubgradientIterate_succ (x₀ : X) (g : ℕ → X) (η : ℕ → ℝ) (n : ℕ) :
    relSubgradientIterate x₀ g η (n + 1) =
      relSubgradientIterate x₀ g η n - η n • g n := by
  rw [relSubgradientIterate]

/-- Predicate expressing that `x` follows update rule `x (n + 1) = x n - η n • g n`. -/
def IsRelSubgradientDescent (x g : ℕ → X) (η : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, x (n + 1) = x n - η n • g n

/-- Definitional unfolding of `Papers.arxiv_2207_14480.IsRelSubgradientDescent`. -/
theorem isRelSubgradientDescent_def (x g : ℕ → X) (η : ℕ → ℝ) :
    IsRelSubgradientDescent x g η ↔ ∀ n : ℕ, x (n + 1) = x n - η n • g n := Iff.rfl

/-- Logical characterization of `Papers.arxiv_2207_14480.IsRelSubgradientDescent`. -/
@[grind =]
theorem isRelSubgradientDescent_iff {x g : ℕ → X} {η : ℕ → ℝ} :
    IsRelSubgradientDescent x g η ↔ ∀ n : ℕ, x (n + 1) = x n - η n • g n := Iff.rfl

/-- `relSubgradientIterate` satisfies `IsRelSubgradientDescent`. -/
theorem isRelSubgradientDescent_relSubgradientIterate (x₀ : X) (g : ℕ → X) (η : ℕ → ℝ) :
    IsRelSubgradientDescent (relSubgradientIterate x₀ g η) g η := fun _ ↦ rfl

end Descent

/-! ### Condition 3.1, Tikhonov functional, solution sets, and normal cones -/

section ConditionA

/-- Condition 3.1 (`main.tex:509-519`) for critical point regularization of `S x y + α * R x` over a
reflexive real normed space `X` and metric space `Y`, with nonnegative regularizer `R`, nonnegative
bound `φ`, nonnegative similarity `S`, and data-fidelity growth exponent `p ≥ 1`. -/
def CriticalPointRegCond (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [MetricSpace Y]
    (S : X → Y → ℝ) (R φ : X → ℝ) (p : ℝ) : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) ∧
    (∀ x : X, 0 ≤ R x) ∧
    (∀ x : X, 0 ≤ φ x) ∧
    (∀ (x : X) (y : Y), 0 ≤ S x y) ∧
    TauCeti.IsWeakSeqLowerSemicontinuous (fun x ↦ (R x : EReal)) ∧
    IsRelSubdiff R φ ∧
    (∀ ⦃x : X⦄ ⦃y : Y⦄ ⦃xseq : ℕ → X⦄ ⦃yseq : ℕ → Y⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ X (xseq n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
      Tendsto yseq atTop (𝓝 y) →
      (S x y : EReal) ≤ liminf (fun n ↦ (S (xseq n) (yseq n) : EReal)) atTop) ∧
    (∀ y : Y, ConvexOn ℝ Set.univ (fun x ↦ S x y)) ∧
    (∀ x : X, Continuous (fun y ↦ S x y)) ∧
    1 ≤ p ∧
    (∃ C > (0 : ℝ), ∀ (z : X) (y yδ : Y), S z y ≤ C * (S z yδ + dist y yδ ^ p)) ∧
    (∀ (α : ℝ), 0 < α → ∀ yδ : Y,
      TauCeti.IsNormCoercive (fun x ↦ ((S x yδ + α * R x : ℝ) : EReal)))

/-- Definitional unfolding of `Papers.arxiv_2207_14480.CriticalPointRegCond`. -/
theorem criticalPointRegCond_def (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MetricSpace Y] (S : X → Y → ℝ) (R φ : X → ℝ) (p : ℝ) :
    CriticalPointRegCond X Y S R φ p ↔
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) ∧
        (∀ x : X, 0 ≤ R x) ∧
        (∀ x : X, 0 ≤ φ x) ∧
        (∀ (x : X) (y : Y), 0 ≤ S x y) ∧
        TauCeti.IsWeakSeqLowerSemicontinuous (fun x ↦ (R x : EReal)) ∧
        IsRelSubdiff R φ ∧
        (∀ ⦃x : X⦄ ⦃y : Y⦄ ⦃xseq : ℕ → X⦄ ⦃yseq : ℕ → Y⦄,
          Tendsto (fun n ↦ toWeakSpace ℝ X (xseq n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
          Tendsto yseq atTop (𝓝 y) →
          (S x y : EReal) ≤ liminf (fun n ↦ (S (xseq n) (yseq n) : EReal)) atTop) ∧
        (∀ y : Y, ConvexOn ℝ Set.univ (fun x ↦ S x y)) ∧
        (∀ x : X, Continuous (fun y ↦ S x y)) ∧
        1 ≤ p ∧
        (∃ C > (0 : ℝ), ∀ (z : X) (y yδ : Y), S z y ≤ C * (S z yδ + dist y yδ ^ p)) ∧
        (∀ (α : ℝ), 0 < α → ∀ yδ : Y,
          TauCeti.IsNormCoercive (fun x ↦ ((S x yδ + α * R x : ℝ) : EReal))) := Iff.rfl

section Projections

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MetricSpace Y]
  {S : X → Y → ℝ} {R φ : X → ℝ} {p : ℝ}

/-- Constructor helper for `Papers.arxiv_2207_14480.CriticalPointRegCond`. -/
theorem CriticalPointRegCond.intro
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hR_nonneg : ∀ x : X, 0 ≤ R x)
    (hφ_nonneg : ∀ x : X, 0 ≤ φ x)
    (hS_nonneg : ∀ (x : X) (y : Y), 0 ≤ S x y)
    (hR_wlsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun x ↦ (R x : EReal)))
    (hR_sub : IsRelSubdiff R φ)
    (hS_wlsc : ∀ ⦃x : X⦄ ⦃y : Y⦄ ⦃xseq : ℕ → X⦄ ⦃yseq : ℕ → Y⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ X (xseq n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
      Tendsto yseq atTop (𝓝 y) →
      (S x y : EReal) ≤ liminf (fun n ↦ (S (xseq n) (yseq n) : EReal)) atTop)
    (hS_conv : ∀ y : Y, ConvexOn ℝ Set.univ (fun x ↦ S x y))
    (hS_cont : ∀ x : X, Continuous (fun y ↦ S x y))
    (hp : 1 ≤ p)
    (hC5 : ∃ C > (0 : ℝ), ∀ (z : X) (y yδ : Y), S z y ≤ C * (S z yδ + dist y yδ ^ p))
    (hcoerc : ∀ (α : ℝ), 0 < α → ∀ yδ : Y,
      TauCeti.IsNormCoercive (fun x ↦ ((S x yδ + α * R x : ℝ) : EReal))) :
    CriticalPointRegCond X Y S R φ p :=
  ⟨hrefl, hR_nonneg, hφ_nonneg, hS_nonneg, hR_wlsc, hR_sub, hS_wlsc, hS_conv, hS_cont, hp,
    hC5, hcoerc⟩

/-- Reflexivity of `X` from `CriticalPointRegCond`. -/
theorem CriticalPointRegCond.reflexive (h : CriticalPointRegCond X Y S R φ p) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) := h.1

/-- Nonnegativity of `R` from `CriticalPointRegCond`. -/
theorem CriticalPointRegCond.reg_nonneg (h : CriticalPointRegCond X Y S R φ p) (x : X) :
    0 ≤ R x := h.2.1 x

/-- Nonnegativity of `φ` from `CriticalPointRegCond`. -/
theorem CriticalPointRegCond.bound_nonneg (h : CriticalPointRegCond X Y S R φ p) (x : X) :
    0 ≤ φ x := h.2.2.1 x

/-- Nonnegativity of `S` from `CriticalPointRegCond`. -/
theorem CriticalPointRegCond.sim_nonneg (h : CriticalPointRegCond X Y S R φ p) (x : X) (y : Y) :
    0 ≤ S x y := h.2.2.2.1 x y

/-- Weak sequential lower semicontinuity of `R` from `CriticalPointRegCond`. -/
theorem CriticalPointRegCond.reg_weakSeqLsc (h : CriticalPointRegCond X Y S R φ p) :
    TauCeti.IsWeakSeqLowerSemicontinuous (fun x ↦ (R x : EReal)) := h.2.2.2.2.1

/-- Relative subdifferentiability of `R` with bound `φ` from `CriticalPointRegCond`. -/
theorem CriticalPointRegCond.reg_isRelSubdiff (h : CriticalPointRegCond X Y S R φ p) :
    IsRelSubdiff R φ := h.2.2.2.2.2.1

/-- Joint weak-metric sequential lower semicontinuity of `S` from `CriticalPointRegCond`. -/
theorem CriticalPointRegCond.sim_weakSeqLsc (h : CriticalPointRegCond X Y S R φ p)
    {x : X} {y : Y} {xseq : ℕ → X} {yseq : ℕ → Y}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ X (xseq n)) atTop (𝓝 (toWeakSpace ℝ X x)))
    (hy : Tendsto yseq atTop (𝓝 y)) :
    (S x y : EReal) ≤ liminf (fun n ↦ (S (xseq n) (yseq n) : EReal)) atTop :=
  h.2.2.2.2.2.2.1 hx hy

/-- First-argument weak sequential lower semicontinuity of `S · y` from `CriticalPointRegCond`. -/
theorem CriticalPointRegCond.sim_weakSeqLsc_fst (h : CriticalPointRegCond X Y S R φ p) (y : Y) :
    TauCeti.IsWeakSeqLowerSemicontinuous (fun x ↦ (S x y : EReal)) :=
  TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun _ _ hx ↦
    h.sim_weakSeqLsc hx tendsto_const_nhds

/-- Convexity in the first argument of `S` from `CriticalPointRegCond`. -/
theorem CriticalPointRegCond.sim_convex (h : CriticalPointRegCond X Y S R φ p) (y : Y) :
    ConvexOn ℝ Set.univ (fun x ↦ S x y) := h.2.2.2.2.2.2.2.1 y

/-- Continuity in the second argument of `S` from `CriticalPointRegCond`. -/
theorem CriticalPointRegCond.sim_continuous_snd (h : CriticalPointRegCond X Y S R φ p) (x : X) :
    Continuous (fun y ↦ S x y) := h.2.2.2.2.2.2.2.2.1 x

/-- Exponent lower bound `1 ≤ p` from `CriticalPointRegCond`. -/
theorem CriticalPointRegCond.one_le_p (h : CriticalPointRegCond X Y S R φ p) :
    1 ≤ p := h.2.2.2.2.2.2.2.2.2.1

/-- Data-perturbation bound (C5) from `CriticalPointRegCond`. -/
theorem CriticalPointRegCond.sim_growth (h : CriticalPointRegCond X Y S R φ p) :
    ∃ C > (0 : ℝ), ∀ (z : X) (y yδ : Y), S z y ≤ C * (S z yδ + dist y yδ ^ p) :=
  h.2.2.2.2.2.2.2.2.2.2.1

/-- Norm coercivity of `S · yδ + α * R ·` for every `α > 0` and `yδ` from `CriticalPointRegCond`. -/
theorem CriticalPointRegCond.coercive (h : CriticalPointRegCond X Y S R φ p)
    {α : ℝ} (hα : 0 < α) (yδ : Y) :
    TauCeti.IsNormCoercive (fun x ↦ ((S x yδ + α * R x : ℝ) : EReal)) :=
  h.2.2.2.2.2.2.2.2.2.2.2 α hα yδ

end Projections

/-- The Tikhonov-type functional `T_{α, y}(x) = S x y + α * R x`. -/
def tikhonovObj {X Y : Type*} (S : X → Y → ℝ) (R : X → ℝ) (α : ℝ) (y : Y) (x : X) : ℝ :=
  S x y + α * R x

/-- Definitional unfolding of `Papers.arxiv_2207_14480.tikhonovObj`. -/
theorem tikhonovObj_def {X Y : Type*} (S : X → Y → ℝ) (R : X → ℝ) (α : ℝ) (y : Y) (x : X) :
    tikhonovObj S R α y x = S x y + α * R x := by
  rw [tikhonovObj]

/-- Pointwise evaluation of `Papers.arxiv_2207_14480.tikhonovObj`. -/
@[simp, grind =]
theorem tikhonovObj_apply {X Y : Type*} (S : X → Y → ℝ) (R : X → ℝ) (α : ℝ) (y : Y) (x : X) :
    tikhonovObj S R α y x = S x y + α * R x := by
  rw [tikhonovObj_def]

/-- The set `L(y) = {z | S z y = 0}` of `S`-solutions for `y : Y`. -/
def solSet {X Y : Type*} (S : X → Y → ℝ) (y : Y) : Set X :=
  {z | S z y = 0}

/-- Definitional unfolding of `Papers.arxiv_2207_14480.solSet`. -/
theorem solSet_def {X Y : Type*} (S : X → Y → ℝ) (y : Y) :
    solSet S y = {z : X | S z y = 0} := by
  rw [solSet]

/-- Membership characterization for `Papers.arxiv_2207_14480.solSet`. -/
@[simp, grind =]
theorem mem_solSet_iff {X Y : Type*} {S : X → Y → ℝ} {y : Y} {z : X} :
    z ∈ solSet S y ↔ S z y = 0 := by
  rw [solSet_def]; rfl

/-- Global convex normal cone `N_C(x) = {r | x ∈ C ∧ ∀ z ∈ C, r (z - x) ≤ 0}` at `x` to `C`. -/
def convexNormalCone {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (C : Set X) (x : X) : Set (StrongDual ℝ X) :=
  {r | x ∈ C ∧ ∀ z ∈ C, r (z - x) ≤ 0}

/-- Definitional unfolding of `Papers.arxiv_2207_14480.convexNormalCone`. -/
theorem convexNormalCone_def {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (C : Set X) (x : X) :
    convexNormalCone C x = {r : StrongDual ℝ X | x ∈ C ∧ ∀ z ∈ C, r (z - x) ≤ 0} := by
  rw [convexNormalCone]

/-- Membership characterization for `Papers.arxiv_2207_14480.convexNormalCone`. -/
theorem mem_convexNormalCone_iff {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set X} {x : X} {r : StrongDual ℝ X} :
    r ∈ convexNormalCone C x ↔ x ∈ C ∧ ∀ z ∈ C, r (z - x) ≤ 0 := by
  rw [convexNormalCone_def]; rfl

/-- For a convex set `C`, the Fréchet normal cone `frechetNormalCone C x` coincides with
`convexNormalCone C x` at every point `x` (both equal `∅` outside `C`). -/
theorem frechetNormalCone_eq_convexNormalCone_of_convex {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {C : Set X} (hC : Convex ℝ C) (x : X) :
    frechetNormalCone C x = convexNormalCone C x := by
  ext r
  by_cases hx : x ∈ C
  · rw [mem_frechetNormalCone_iff_of_convex hC hx, mem_convexNormalCone_iff]
    exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
  · simp [frechetNormalCone_of_notMem hx, mem_convexNormalCone_iff, hx]

end ConditionA

/-! ### Quasi-homogeneity and neural networks -/

section QuasiHomogeneous

/-- `Lf : X → X →L[ℝ] V` is a quasi-derivative of `f : X → V` if `‖Lf x‖` and `‖f x - Lf x x‖`
are uniformly bounded over `x : X`. -/
def HasQuasiDeriv {X V : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] (f : X → V) (Lf : X → X →L[ℝ] V) : Prop :=
  (∃ C : ℝ, ∀ x : X, ‖Lf x‖ ≤ C) ∧ (∃ D : ℝ, ∀ x : X, ‖f x - Lf x x‖ ≤ D)

/-- Definitional unfolding of `Papers.arxiv_2207_14480.HasQuasiDeriv`. -/
theorem hasQuasiDeriv_def {X V : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] (f : X → V) (Lf : X → X →L[ℝ] V) :
    HasQuasiDeriv f Lf ↔
      (∃ C : ℝ, ∀ x : X, ‖Lf x‖ ≤ C) ∧ (∃ D : ℝ, ∀ x : X, ‖f x - Lf x x‖ ≤ D) := Iff.rfl

/-- Logical characterization of `Papers.arxiv_2207_14480.HasQuasiDeriv`. -/
@[grind =]
theorem hasQuasiDeriv_iff {X V : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] {f : X → V} {Lf : X → X →L[ℝ] V} :
    HasQuasiDeriv f Lf ↔
      (∃ C : ℝ, ∀ x : X, ‖Lf x‖ ≤ C) ∧ (∃ D : ℝ, ∀ x : X, ‖f x - Lf x x‖ ≤ D) := Iff.rfl

/-- Extracts nonnegative uniform bounds `(C ≥ 0, D ≥ 0)` from `HasQuasiDeriv f Lf`. -/
theorem HasQuasiDeriv.exists_nonneg_bounds {X V : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} {Lf : X → X →L[ℝ] V} (hf : HasQuasiDeriv f Lf) :
    (∃ C ≥ (0 : ℝ), ∀ x : X, ‖Lf x‖ ≤ C) ∧
      (∃ D ≥ (0 : ℝ), ∀ x : X, ‖f x - Lf x x‖ ≤ D) := by
  obtain ⟨⟨C, hC⟩, ⟨D, hD⟩⟩ := hf
  exact ⟨⟨C, (norm_nonneg (Lf 0)).trans (hC 0), hC⟩,
    ⟨D, (norm_nonneg (f 0 - Lf 0 0)).trans (hD 0), hD⟩⟩

/-- `f : X → V` is quasi-homogeneous if it admits a quasi-derivative `Lf`. -/
def IsQuasiHomogeneous {X V : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] (f : X → V) : Prop :=
  ∃ Lf : X → X →L[ℝ] V, HasQuasiDeriv f Lf

/-- Definitional unfolding of `Papers.arxiv_2207_14480.IsQuasiHomogeneous`. -/
theorem isQuasiHomogeneous_def {X V : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] (f : X → V) :
    IsQuasiHomogeneous f ↔ ∃ Lf : X → X →L[ℝ] V, HasQuasiDeriv f Lf := Iff.rfl

/-- Logical characterization of `Papers.arxiv_2207_14480.IsQuasiHomogeneous`. -/
@[grind =]
theorem isQuasiHomogeneous_iff {X V : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] {f : X → V} :
    IsQuasiHomogeneous f ↔ ∃ Lf : X → X →L[ℝ] V, HasQuasiDeriv f Lf := Iff.rfl

/-- A quasi-derivative certificate implies quasi-homogeneity. -/
theorem HasQuasiDeriv.isQuasiHomogeneous {X V : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} {Lf : X → X →L[ℝ] V} (h : HasQuasiDeriv f Lf) : IsQuasiHomogeneous f :=
  ⟨Lf, h⟩

universe u

/-- Multi-layer feedforward affine-activation neural network `σ_L ∘ A_L ∘ ... ∘ σ_1 ∘ A_1`
(`L ≥ 1`) with continuous linear weights `W`, biases `b`, and activations `σ`. -/
inductive QuasiNet (X : Type u) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    Type u → Type (u + 1)
  /-- Single affine-activation layer `σ ∘ (W · + b)`. -/
  | base {U' V : Type u} [SeminormedAddCommGroup U'] [NormedSpace ℝ U']
      (W : X →L[ℝ] U') (b : U') (σ : U' → V) : QuasiNet X V
  /-- Composition of a network `rest` with another affine-activation layer `σ ∘ (W · + b)`. -/
  | step {U U' V : Type u} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
      [SeminormedAddCommGroup U'] [NormedSpace ℝ U']
      (rest : QuasiNet X U) (W : U →L[ℝ] U') (b : U') (σ : U' → V) : QuasiNet X V

/-- Evaluates a `QuasiNet X V` as a map `X → V`. -/
def QuasiNet.eval {X : Type u} [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    {V : Type u} → QuasiNet X V → (X → V)
  | _, @QuasiNet.base _ _ _ _ _ _ _ W b σ => fun x ↦ σ (W x + b)
  | _, @QuasiNet.step _ _ _ _ _ _ _ _ _ _ rest W b σ => fun x ↦ σ (W (rest.eval x) + b)

/-- Evaluates a single-layer `QuasiNet`. -/
@[simp, grind =]
theorem QuasiNet.eval_base {X U' V : Type u}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup U'] [NormedSpace ℝ U']
    (W : X →L[ℝ] U') (b : U') (σ : U' → V) (x : X) :
    (QuasiNet.base W b σ).eval x = σ (W x + b) := by
  rw [QuasiNet.eval]

/-- Evaluates a stepped `QuasiNet`. -/
@[simp, grind =]
theorem QuasiNet.eval_step {X U U' V : Type u}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    [SeminormedAddCommGroup U'] [NormedSpace ℝ U']
    (rest : QuasiNet X U) (W : U →L[ℝ] U') (b : U') (σ : U' → V) (x : X) :
    (QuasiNet.step rest W b σ).eval x = σ (W (rest.eval x) + b) := by
  rw [QuasiNet.eval]

/-- Predicate requiring every activation map `σ_ℓ` of a `QuasiNet` to be quasi-homogeneous. -/
def QuasiNet.AllQuasiHomogeneous {X : Type u} [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    {V : Type u} → [SeminormedAddCommGroup V] → [NormedSpace ℝ V] → QuasiNet X V → Prop
  | _, _, _, @QuasiNet.base _ _ _ _ _ _ _ _ _ σ => IsQuasiHomogeneous σ
  | _, _, _, @QuasiNet.step _ _ _ _ _ _ _ _ _ _ rest _ _ σ =>
      rest.AllQuasiHomogeneous ∧ IsQuasiHomogeneous σ

/-- Single-layer simplification for `QuasiNet.AllQuasiHomogeneous`. -/
@[simp, grind =]
theorem QuasiNet.allQuasiHomogeneous_base {X U' V : Type u}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup U'] [NormedSpace ℝ U']
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (W : X →L[ℝ] U') (b : U') (σ : U' → V) :
    (QuasiNet.base W b σ).AllQuasiHomogeneous ↔ IsQuasiHomogeneous σ := Iff.rfl

/-- Inductive-step simplification for `QuasiNet.AllQuasiHomogeneous`. -/
@[grind =]
theorem QuasiNet.allQuasiHomogeneous_step {X U U' V : Type u}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    [SeminormedAddCommGroup U'] [NormedSpace ℝ U']
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (rest : QuasiNet X U) (W : U →L[ℝ] U') (b : U') (σ : U' → V) :
    (QuasiNet.step rest W b σ).AllQuasiHomogeneous ↔
      rest.AllQuasiHomogeneous ∧ IsQuasiHomogeneous σ := Iff.rfl

end QuasiHomogeneous

/-! ### Bounded diagonal `lp` multipliers, double-well potentials, and forward operators -/

section ConcreteOperators

/-- Pointwise multiplication by a uniformly bounded real sequence preserves `Memℓp`. -/
theorem memℓp_smul_of_bdd {α : Type*} {E : α → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {p : ℝ≥0∞} {k : α → ℝ} {C : ℝ} (hk : ∀ i, |k i| ≤ C) {x : lp E p} :
    Memℓp (fun i ↦ k i • x i) p := by
  by_cases hp0 : p = 0
  · subst hp0
    rw [memℓp_zero_iff]
    refine (memℓp_zero_iff.mp (lp.memℓp x)).subset fun i (hi : k i • x i ≠ 0) (hx0 : x i = 0) ↦ ?_
    exact hi (by simp [hx0])
  · by_cases hptop : p = ⊤
    · subst hptop
      rw [memℓp_infty_iff]
      obtain ⟨M, hM⟩ := memℓp_infty_iff.mp (lp.memℓp x)
      refine ⟨max C 0 * max M 0, fun _ ⟨i, hi⟩ ↦ ?_⟩
      dsimp only at hi
      rw [← hi, norm_smul, Real.norm_eq_abs]
      have hxi : ‖x i‖ ≤ max M 0 := (hM ⟨i, rfl⟩).trans (le_max_left M 0)
      exact mul_le_mul ((hk i).trans (le_max_left C 0)) hxi (norm_nonneg _)
        (le_max_right C 0)
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
      have hx_sum : Summable fun i ↦ ‖x i‖ ^ p.toReal :=
        (memℓp_gen_iff hp_pos).mp (lp.memℓp x)
      have hC_nn : 0 ≤ max C 0 := le_max_right C 0
      refine memℓp_gen ((hx_sum.mul_left ((max C 0) ^ p.toReal)).of_nonneg_of_le
        (fun i ↦ Real.rpow_nonneg (norm_nonneg _) _) fun i ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, ← Real.mul_rpow hC_nn (norm_nonneg _)]
      exact Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right ((hk i).trans (le_max_left C 0)) (norm_nonneg _))
        hp_pos.le

/-- Bounded diagonal coordinatewise scaling operator `x ↦ (k_i • x_i)` on `lp E p` when
`‖k‖_∞ ≤ C`. -/
noncomputable def diagMulLpCLM {α : Type*} {E : α → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : α → ℝ) (hk : ∃ C : ℝ, ∀ i, |k i| ≤ C) :
    lp E p →L[ℝ] lp E p := by
  classical
  let C : ℝ := max (Classical.choose hk) 0
  have hC : 0 ≤ C := le_max_right _ _
  have hkC : ∀ i, |k i| ≤ C := fun i ↦ (Classical.choose_spec hk i).trans (le_max_left _ _)
  refine LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun i ↦ k i • x i, memℓp_smul_of_bdd hkC⟩
      map_add' := fun x y ↦ by
        ext i
        change k i • ((x + y : lp E p) i) = ((⟨fun j ↦ k j • x j, memℓp_smul_of_bdd hkC⟩ +
          ⟨fun j ↦ k j • y j, memℓp_smul_of_bdd hkC⟩ : lp E p) i)
        simp only [lp.coeFn_add, Pi.add_apply, smul_add]
      map_smul' := fun c x ↦ by
        ext i
        change k i • ((c • x : lp E p) i) = ((c • (⟨fun j ↦ k j • x j, memℓp_smul_of_bdd hkC⟩ :
          lp E p)) i)
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_comm c (k i)] }
    C fun x ↦ ?_
  by_cases hp0 : p = 0
  · exact absurd (Fact.out : 1 ≤ p) (by simp [hp0])
  · by_cases hptop : p = ⊤
    · subst hptop
      rw [lp.norm_eq_ciSup]
      refine Real.iSup_le (fun i ↦ ?_) (mul_nonneg hC (norm_nonneg x))
      change ‖k i • x i‖ ≤ C * ‖x‖
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hkC i) (lp.norm_apply_le_norm (by simp) x i) (norm_nonneg _) hC
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
      have htsum : ∑' i, ‖k i • x i‖ ^ p.toReal ≤ C ^ p.toReal * ∑' i, ‖x i‖ ^ p.toReal := by
        rw [← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun i ↦ ?_)
          ((memℓp_gen_iff hp_pos).mp (memℓp_smul_of_bdd hkC))
          (((memℓp_gen_iff hp_pos).mp (lp.memℓp x)).mul_left _)
        rw [norm_smul, Real.norm_eq_abs, ← Real.mul_rpow hC (norm_nonneg _)]
        exact Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_right (hkC i) (norm_nonneg _)) hp_pos.le
      rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hC (norm_nonneg x)) hp_pos,
        lp.norm_rpow_eq_tsum hp_pos, Real.mul_rpow hC (norm_nonneg x),
        lp.norm_rpow_eq_tsum hp_pos]
      exact htsum

/-- Definitional characterization of `Papers.arxiv_2207_14480.diagMulLpCLM` at coordinate `i`. -/
@[simp, grind =]
theorem diagMulLpCLM_apply {α : Type*} {E : α → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : α → ℝ) (hk : ∃ C : ℝ, ∀ i, |k i| ≤ C)
    (x : lp E p) (i : α) :
    diagMulLpCLM p k hk x i = k i • x i := by
  unfold diagMulLpCLM; rfl

/-- Operator norm bound for `Papers.arxiv_2207_14480.diagMulLpCLM`. -/
theorem norm_diagMulLpCLM_le {α : Type*} {E : α → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : α → ℝ) (hk' : ∃ C', ∀ i, |k i| ≤ C')
    {C : ℝ} (hC : 0 ≤ C) (hk : ∀ i, |k i| ≤ C) :
    ‖diagMulLpCLM (E := E) p k hk'‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  by_cases hp0 : p = 0
  · exact absurd (Fact.out : 1 ≤ p) (by simp [hp0])
  · by_cases hptop : p = ⊤
    · subst hptop
      rw [lp.norm_eq_ciSup]
      refine Real.iSup_le (fun i ↦ ?_) (mul_nonneg hC (norm_nonneg x))
      rw [diagMulLpCLM_apply, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hk i) (lp.norm_apply_le_norm (by simp) x i) (norm_nonneg _) hC
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
      have htsum : ∑' i, ‖diagMulLpCLM (E := E) p k hk' x i‖ ^ p.toReal ≤
          C ^ p.toReal * ∑' i, ‖x i‖ ^ p.toReal := by
        rw [← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun i ↦ ?_)
          ((memℓp_gen_iff hp_pos).mp (lp.memℓp (diagMulLpCLM (E := E) p k hk' x)))
          (((memℓp_gen_iff hp_pos).mp (lp.memℓp x)).mul_left _)
        rw [diagMulLpCLM_apply, norm_smul, Real.norm_eq_abs,
          ← Real.mul_rpow hC (norm_nonneg _)]
        exact Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_right (hk i) (norm_nonneg _)) hp_pos.le
      rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hC (norm_nonneg x)) hp_pos,
        lp.norm_rpow_eq_tsum hp_pos, Real.mul_rpow hC (norm_nonneg x),
        lp.norm_rpow_eq_tsum hp_pos]
      exact htsum

/-- Perturbed double-well atom `r_i(t)` with bias parameter `q` and second-well center `w`. -/
noncomputable def doubleWellAtom (q w t : ℝ) : ℝ :=
  if t ≤ q * w then t ^ 2 / 2 else (t - w) ^ 2 / 2 + (q - 1 / 2) * w ^ 2

/-- Definitional unfolding of `Papers.arxiv_2207_14480.doubleWellAtom`. -/
theorem doubleWellAtom_def (q w t : ℝ) :
    doubleWellAtom q w t =
      if t ≤ q * w then t ^ 2 / 2 else (t - w) ^ 2 / 2 + (q - 1 / 2) * w ^ 2 := by
  rw [doubleWellAtom]

/-- Left branch of `Papers.arxiv_2207_14480.doubleWellAtom`. -/
@[simp, grind =]
theorem doubleWellAtom_of_le {q w t : ℝ} (h : t ≤ q * w) :
    doubleWellAtom q w t = t ^ 2 / 2 := by
  rw [doubleWellAtom_def]
  exact ite_eq_left h

/-- Right branch of `Papers.arxiv_2207_14480.doubleWellAtom`. -/
@[simp, grind =]
theorem doubleWellAtom_of_gt {q w t : ℝ} (h : q * w < t) :
    doubleWellAtom q w t = (t - w) ^ 2 / 2 + (q - 1 / 2) * w ^ 2 := by
  rw [doubleWellAtom_def]
  exact ite_eq_right (not_le_of_gt h)

/-- Nonnegativity of `doubleWellAtom q w t` when `1 / 2 ≤ q`. -/
theorem doubleWellAtom_nonneg {q w t : ℝ} (hq : 1 / 2 ≤ q) :
    0 ≤ doubleWellAtom q w t := by
  rw [doubleWellAtom_def]
  split_ifs
  · positivity
  · have hq0 : 0 ≤ q - 1 / 2 := sub_nonneg.mpr hq
    positivity

/-- Generalized derivative convention `r_i'(t)` of `doubleWellAtom q w`, equal to `q * w` at
`t = q * w`. -/
noncomputable def doubleWellDeriv (q w t : ℝ) : ℝ :=
  if t ≤ q * w then t else t - w

/-- Definitional unfolding of `Papers.arxiv_2207_14480.doubleWellDeriv`. -/
theorem doubleWellDeriv_def (q w t : ℝ) :
    doubleWellDeriv q w t = if t ≤ q * w then t else t - w := by
  rw [doubleWellDeriv]

/-- Left branch of `Papers.arxiv_2207_14480.doubleWellDeriv`. -/
@[simp, grind =]
theorem doubleWellDeriv_of_le {q w t : ℝ} (h : t ≤ q * w) :
    doubleWellDeriv q w t = t := by
  rw [doubleWellDeriv_def]
  exact ite_eq_left h

/-- Right branch of `Papers.arxiv_2207_14480.doubleWellDeriv`. -/
@[simp, grind =]
theorem doubleWellDeriv_of_gt {q w t : ℝ} (h : q * w < t) :
    doubleWellDeriv q w t = t - w := by
  rw [doubleWellDeriv_def]
  exact ite_eq_right (not_le_of_gt h)

/-- Repaired exact convex envelope `r_i^{conv}(t)` of `doubleWellAtom q w` (`w > 0, q ∈ [1/2, 1)`),
correcting the missing factor `w` in the middle affine branch (`t * (q - 1/2) * w - ...`). -/
noncomputable def doubleWellConvexEnvelope (q w t : ℝ) : ℝ :=
  if t ≤ (q - 1 / 2) * w then t ^ 2 / 2
  else if (q + 1 / 2) * w ≤ t then (t - w) ^ 2 / 2 + (q - 1 / 2) * w ^ 2
  else t * (q - 1 / 2) * w - (q - 1 / 2) ^ 2 * w ^ 2 / 2

/-- Definitional unfolding of `Papers.arxiv_2207_14480.doubleWellConvexEnvelope`. -/
theorem doubleWellConvexEnvelope_def (q w t : ℝ) :
    doubleWellConvexEnvelope q w t =
      if t ≤ (q - 1 / 2) * w then t ^ 2 / 2
      else if (q + 1 / 2) * w ≤ t then (t - w) ^ 2 / 2 + (q - 1 / 2) * w ^ 2
      else t * (q - 1 / 2) * w - (q - 1 / 2) ^ 2 * w ^ 2 / 2 := by
  rw [doubleWellConvexEnvelope]

/-- Left quadratic branch of `Papers.arxiv_2207_14480.doubleWellConvexEnvelope`. -/
theorem doubleWellConvexEnvelope_of_le {q w t : ℝ} (h : t ≤ (q - 1 / 2) * w) :
    doubleWellConvexEnvelope q w t = t ^ 2 / 2 := by
  rw [doubleWellConvexEnvelope_def]
  exact ite_eq_left h

/-- Right quadratic branch of `Papers.arxiv_2207_14480.doubleWellConvexEnvelope`. -/
theorem doubleWellConvexEnvelope_of_ge {q w t : ℝ} (hw : 0 < w)
    (h : (q + 1 / 2) * w ≤ t) :
    doubleWellConvexEnvelope q w t = (t - w) ^ 2 / 2 + (q - 1 / 2) * w ^ 2 := by
  have hnot : ¬ t ≤ (q - 1 / 2) * w := not_le_of_gt (lt_of_lt_of_le (by nlinarith) h)
  rw [doubleWellConvexEnvelope_def, ite_eq_right hnot, ite_eq_left h]

/-- Middle affine branch of `Papers.arxiv_2207_14480.doubleWellConvexEnvelope`. -/
theorem doubleWellConvexEnvelope_mid {q w t : ℝ}
    (h1 : (q - 1 / 2) * w < t) (h2 : t < (q + 1 / 2) * w) :
    doubleWellConvexEnvelope q w t = t * (q - 1 / 2) * w - (q - 1 / 2) ^ 2 * w ^ 2 / 2 := by
  rw [doubleWellConvexEnvelope_def, ite_eq_right (not_le_of_gt h1), ite_eq_right (not_le_of_gt h2)]

/-- Unrepaired source formula for `r_i^{conv}(t)` from `main.tex` line 791 (missing `* w` on
`t * (q - 1/2)`), kept strictly for the errata disproof in `Errata.lean`. -/
noncomputable def doubleWellConvexEnvelopeSource (q w t : ℝ) : ℝ :=
  if t ≤ (q - 1 / 2) * w then t ^ 2 / 2
  else if (q + 1 / 2) * w ≤ t then (t - w) ^ 2 / 2 + (q - 1 / 2) * w ^ 2
  else t * (q - 1 / 2) - (q - 1 / 2) ^ 2 * w ^ 2 / 2

/-- Definitional unfolding of `Papers.arxiv_2207_14480.doubleWellConvexEnvelopeSource`. -/
theorem doubleWellConvexEnvelopeSource_def (q w t : ℝ) :
    doubleWellConvexEnvelopeSource q w t =
      if t ≤ (q - 1 / 2) * w then t ^ 2 / 2
      else if (q + 1 / 2) * w ≤ t then (t - w) ^ 2 / 2 + (q - 1 / 2) * w ^ 2
      else t * (q - 1 / 2) - (q - 1 / 2) ^ 2 * w ^ 2 / 2 := by
  rw [doubleWellConvexEnvelopeSource]

/-- Middle affine branch of `Papers.arxiv_2207_14480.doubleWellConvexEnvelopeSource`. -/
theorem doubleWellConvexEnvelopeSource_mid {q w t : ℝ}
    (h1 : (q - 1 / 2) * w < t) (h2 : t < (q + 1 / 2) * w) :
    doubleWellConvexEnvelopeSource q w t =
      t * (q - 1 / 2) - (q - 1 / 2) ^ 2 * w ^ 2 / 2 := by
  rw [doubleWellConvexEnvelopeSource_def, ite_eq_right (not_le_of_gt h1),
    ite_eq_right (not_le_of_gt h2)]

/-- Quartic double-well scalar potential `ψ_{ρ, β}(t) = (t - ρ)^2 (t + ρ / 2)^2 + (β / 2) t^2`. -/
noncomputable def quarticDoubleWell (ρ β t : ℝ) : ℝ :=
  (t - ρ) ^ 2 * (t + ρ / 2) ^ 2 + (β / 2) * t ^ 2

/-- Definitional unfolding of `Papers.arxiv_2207_14480.quarticDoubleWell`. -/
theorem quarticDoubleWell_def (ρ β t : ℝ) :
    quarticDoubleWell ρ β t = (t - ρ) ^ 2 * (t + ρ / 2) ^ 2 + (β / 2) * t ^ 2 := by
  rw [quarticDoubleWell]

/-- Nonnegativity of `quarticDoubleWell ρ β t` when `0 ≤ β`. -/
theorem quarticDoubleWell_nonneg {ρ β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    0 ≤ quarticDoubleWell ρ β t := by
  rw [quarticDoubleWell_def]
  positivity

/-- Discrete cumulative-sum operator on `EuclideanSpace ℝ (Fin N)`, mapping `x` to
`i ↦ ∑ j ≤ i, x j`. -/
noncomputable def cumsumOp (N : ℕ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin N ↦ ∑ j : Fin N, if j ≤ i then x j else 0
      map_add' := fun x y ↦ by
        ext i
        simp only [PiLp.add_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext i
        simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring }
    (N : ℝ) fun x ↦ by
      have hcomp (i : Fin N) : |∑ j : Fin N, if j ≤ i then x j else 0| ^ 2 ≤
          (N : ℝ) * ‖x‖ ^ 2 := by
        have habs : |∑ j : Fin N, if j ≤ i then x j else 0| ≤
            ∑ j : Fin N, |x j| * 1 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          split_ifs <;> simp
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
          (fun j ↦ |x j|) (fun _ ↦ (1 : ℝ))
        have hx_sq : ∑ j : Fin N, |x j| ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [Real.norm_eq_abs]
        have hones : ∑ _j : Fin N, (1 : ℝ) ^ 2 = N := by simp
        rw [hx_sq, hones] at hcs
        exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans (by nlinarith)
      rw [← Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg N) (norm_nonneg x)),
        EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      calc ∑ i : Fin N, ‖(∑ j : Fin N, if j ≤ i then x j else 0)‖ ^ 2
          = ∑ i : Fin N, |∑ j : Fin N, if j ≤ i then x j else 0| ^ 2 := by simp [Real.norm_eq_abs]
        _ ≤ ∑ _i : Fin N, (N : ℝ) * ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcomp i
        _ = (N * ‖x‖) ^ 2 := by simp; ring)

/-- Coordinate formula for `Papers.arxiv_2207_14480.cumsumOp`. -/
@[simp, grind =]
theorem cumsumOp_apply (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    cumsumOp N x i = ∑ j : Fin N, if j ≤ i then x j else 0 := by
  unfold cumsumOp; rfl

/-- Inpainting coordinatewise masking operator on `EuclideanSpace ℝ (Fin N)`, mapping `x` to
`i ↦ if mask i then x i else 0`. -/
noncomputable def inpaintingOp {N : ℕ} (mask : Fin N → Bool) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin N ↦ if mask i then x i else 0
      map_add' := fun x y ↦ by
        ext i; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext i; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> ring }
    1 fun x ↦ by
      rw [one_mul, ← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.norm_eq,
        EuclideanSpace.norm_sq_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
      change ‖(if mask i then x i else 0 : ℝ)‖ ^ 2 ≤ ‖x i‖ ^ 2
      simp only [Real.norm_eq_abs, sq_abs]
      split_ifs
      · exact le_rfl
      · simpa using sq_nonneg (x i)

/-- Coordinate formula for `Papers.arxiv_2207_14480.inpaintingOp`. -/
@[simp, grind =]
theorem inpaintingOp_apply {N : ℕ} (mask : Fin N → Bool) (x : EuclideanSpace ℝ (Fin N))
    (i : Fin N) :
    inpaintingOp mask x i = if mask i then x i else 0 := by
  unfold inpaintingOp; rfl

end ConcreteOperators

end Papers.arxiv_2207_14480

end
