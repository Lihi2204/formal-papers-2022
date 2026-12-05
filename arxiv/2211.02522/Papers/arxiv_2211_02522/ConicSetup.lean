module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Dimou, "Duality theory and
   characterizations of optimal solutions for a class of conic linear problems",
   arXiv:2211.02522 (v1), https://arxiv.org/abs/2211.02522. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.BanachDuality
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Conic Linear Programming Setup, Dual Cones, and Structural Assumptions

This module formalizes the Section 2 framework of `arXiv:2211.02522v1` (Nick Dimou, *Duality
theory and characterizations of optimal solutions for a class of conic linear problems*) under
standard Lean axioms, bridging directly to `PaperLib.Optimization.Conic.BanachDuality`.

## Main declarations

- `Papers.arxiv_2211_02522.posDualCone`, `Papers.arxiv_2211_02522.coneImageShift`: positive
  dual cone $S^*$ and shifted cone image $C_A - b = \{Ax - b : x \in S\}$, with `_def`/`_iff` APIs
  and identification with `PointedCone.dual`.
- `Papers.arxiv_2211_02522.primalFeasible`, `Papers.arxiv_2211_02522.dualFeasible`,
  `Papers.arxiv_2211_02522.primalVal`, `Papers.arxiv_2211_02522.dualVal`,
  `Papers.arxiv_2211_02522.primalOptimalSet`, `Papers.arxiv_2211_02522.dualOptimalSet`,
  `Papers.arxiv_2211_02522.finitePrimalFeasible`,
  `Papers.arxiv_2211_02522.finiteDualFeasible`,
  `Papers.arxiv_2211_02522.strictRecessionPrimalSet`,
  `Papers.arxiv_2211_02522.strictRecessionDualSet`: feasible sets, `EReal` optimal values,
  optimal solution sets, finite-value feasible subsets, and strict interior recession subsets.
- `Papers.arxiv_2211_02522.weak_duality`, `Papers.arxiv_2211_02522.weak_duality_of_mem`,
  `Papers.arxiv_2211_02522.mem_optimalSet_and_val_eq_of_eq`: weak duality and zero-gap optimality
  from linear system solutions.
- `Papers.arxiv_2211_02522.IsSolidConePair`, `Papers.arxiv_2211_02522.IsBilinPosDefOn`,
  `Papers.arxiv_2211_02522.AttainsMinBilinOn`, `Papers.arxiv_2211_02522.IsComplementCone`,
  `Papers.arxiv_2211_02522.openQuadrantPointedCone`,
  `Papers.arxiv_2211_02522.exists_joint_witness_F1_F2_F3`: structural conic assumptions and a
  concrete joint witness on a non-closed solid cone in $\mathbb{R}^2$.

## Source correspondence

- Section 2 (`arXiv:2211.02522v1`, `main.tex` lines 148–202): primal–dual pair `(P)` and `(D)`,
  positive dual cones $S^*, T^*$, weak duality `(1.3)`, subsets $\mathcal{S}(P)$, $\mathcal{S}(D)$,
  $\tilde{\mathcal{S}}(P)$, $\tilde{\mathcal{S}}(D)$, $\mathcal{S}^*(P)$, $\mathcal{S}^*(D)$,
  $\hat{\mathcal{S}}(P)$, $\hat{\mathcal{S}}(D)$, and hypotheses `(F1)`–`(F4)`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped Pointwise

namespace Papers.arxiv_2211_02522

section DualConesAndShifts

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Positive dual cone `S^* = {x^* ∈ X | ∀ x ∈ S, 0 ≤ B x^* x}` of a set `S : Set X` with
respect to a bilinear form `B : LinearMap.BilinForm ℝ X`. -/
def posDualCone (B : LinearMap.BilinForm ℝ X) (S : Set X) : PointedCone ℝ X where
  carrier := {xStar : X | ∀ x ∈ S, 0 ≤ B xStar x}
  zero_mem' x _ := by simp
  add_mem' {u v} hu hv x hx := by
    rw [LinearMap.BilinForm.add_left]
    exact add_nonneg (hu x hx) (hv x hx)
  smul_mem' c {u} hu x hx := by
    change 0 ≤ B (c.1 • u) x
    rw [LinearMap.BilinForm.smul_left]
    exact mul_nonneg c.2 (hu x hx)

/-- Defining formula for `posDualCone`. -/
lemma posDualCone_def (B : LinearMap.BilinForm ℝ X) (S : Set X) :
    (posDualCone B S : Set X) = {xStar : X | ∀ x ∈ S, 0 ≤ B xStar x} := rfl

/-- Membership characterization for `posDualCone`. -/
@[simp, grind =]
lemma mem_posDualCone_iff {B : LinearMap.BilinForm ℝ X} {S : Set X} {xStar : X} :
    xStar ∈ posDualCone B S ↔ ∀ x ∈ S, 0 ≤ B xStar x := .rfl

/-- When `B` is symmetric, `posDualCone B S` coincides with `PointedCone.dual B S`. -/
lemma posDualCone_eq_pointedCone_dual {B : LinearMap.BilinForm ℝ X} (hB : B.IsSymm) (S : Set X) :
    posDualCone B S = PointedCone.dual B S := by
  ext xStar
  simp only [mem_posDualCone_iff, PointedCone.mem_dual]
  exact forall₂_congr fun x _ ↦ ⟨fun h ↦ hB.eq x xStar ▸ h, fun h ↦ hB.eq xStar x ▸ h⟩

/-- When `B` is symmetric, `posDualCone B S` coincides with `PointedCone.dual B.flip S`. -/
lemma posDualCone_eq_pointedCone_dual_flip {B : LinearMap.BilinForm ℝ X} (hB : B.IsSymm)
    (S : Set X) : posDualCone B S = PointedCone.dual B.flip S := by
  ext xStar
  simp only [mem_posDualCone_iff, PointedCone.mem_dual]
  exact forall₂_congr fun x _ ↦ ⟨fun h ↦ hB.eq x xStar ▸ h, fun h ↦ hB.eq xStar x ▸ h⟩

/-- Every element of `posDualCone B S` pairs nonnegatively with every element of `interior S`. -/
lemma nonneg_of_mem_posDualCone_of_mem_interior [TopologicalSpace X]
    {B : LinearMap.BilinForm ℝ X} {S : Set X} {xStar x : X}
    (hxStar : xStar ∈ posDualCone B S) (hx : x ∈ interior S) :
    0 ≤ B xStar x :=
  (mem_posDualCone_iff.mp hxStar) x (interior_subset hx)

/-- Shifted cone image `C_A - b = {A x - b | x ∈ S}` in `Y`. -/
def coneImageShift (A : X →ₗ[ℝ] Y) (S : Set X) (b : Y) : Set Y :=
  (fun x ↦ A x - b) '' S

/-- Defining formula for `coneImageShift`. -/
lemma coneImageShift_def (A : X →ₗ[ℝ] Y) (S : Set X) (b : Y) :
    coneImageShift A S b = (fun x ↦ A x - b) '' S := rfl

/-- Membership characterization for `coneImageShift`. -/
@[simp, grind =]
lemma mem_coneImageShift_iff {A : X →ₗ[ℝ] Y} {S : Set X} {b z : Y} :
    z ∈ coneImageShift A S b ↔ ∃ x ∈ S, A x - b = z := .rfl

/-- `coneImageShift A S b` is convex whenever `S` is convex. -/
lemma convex_coneImageShift (A : X →ₗ[ℝ] Y) {S : Set X} (hS : Convex ℝ S) (b : Y) :
    Convex ℝ (coneImageShift A S b) := by
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ u v hu hv huv
  refine ⟨u • x₁ + v • x₂, hS hx₁ hx₂ hu hv huv, ?_⟩
  dsimp only
  rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
  have hb : (u + v) • b = b := by rw [huv, one_smul]
  conv_lhs => rw [← hb, add_smul]
  abel

end DualConesAndShifts

section PrimalDualDefinitions

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Primal feasible set `S(P) = {x ∈ S | A x - b ∈ T^*}` for problem `(P)`. -/
def primalFeasible (S : PointedCone ℝ X) (T : PointedCone ℝ Y)
    (B_Y : LinearMap.BilinForm ℝ Y) (A : X →ₗ[ℝ] Y) (b : Y) : Set X :=
  {x : X | x ∈ S ∧ A x - b ∈ posDualCone B_Y (T : Set Y)}

/-- Defining formula for `primalFeasible`. -/
lemma primalFeasible_def (S : PointedCone ℝ X) (T : PointedCone ℝ Y)
    (B_Y : LinearMap.BilinForm ℝ Y) (A : X →ₗ[ℝ] Y) (b : Y) :
    primalFeasible S T B_Y A b = {x : X | x ∈ S ∧ A x - b ∈ posDualCone B_Y (T : Set Y)} := rfl

/-- Membership characterization for `primalFeasible`. -/
@[simp, grind =]
lemma mem_primalFeasible_iff {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_Y : LinearMap.BilinForm ℝ Y} {A : X →ₗ[ℝ] Y} {b : Y} {x : X} :
    x ∈ primalFeasible S T B_Y A b ↔ x ∈ S ∧ A x - b ∈ posDualCone B_Y (T : Set Y) := .rfl

/-- Bridge identifying `primalFeasible` with `ProperCone.ineqPrimalFeasible` when `B_Y` is
symmetric. -/
lemma primalFeasible_eq_ineqPrimalFeasible (S : PointedCone ℝ X) (T : PointedCone ℝ Y)
    {B_Y : LinearMap.BilinForm ℝ Y} (hBY : B_Y.IsSymm) (A : X →ₗ[ℝ] Y) (b : Y) :
    primalFeasible S T B_Y A b =
      ProperCone.ineqPrimalFeasible (S : Set X) (T : Set Y) B_Y A b := by
  ext x
  simp [ProperCone.mem_ineqPrimalFeasible, posDualCone_eq_pointedCone_dual_flip hBY]

/-- Dual feasible set `S(D) = {y ∈ T | -A_adj y + c ∈ S^*}` for problem `(D)`. -/
def dualFeasible (S : PointedCone ℝ X) (T : PointedCone ℝ Y)
    (B_X : LinearMap.BilinForm ℝ X) (A_adj : Y →ₗ[ℝ] X) (c : X) : Set Y :=
  {y : Y | y ∈ T ∧ -A_adj y + c ∈ posDualCone B_X (S : Set X)}

/-- Defining formula for `dualFeasible`. -/
lemma dualFeasible_def (S : PointedCone ℝ X) (T : PointedCone ℝ Y)
    (B_X : LinearMap.BilinForm ℝ X) (A_adj : Y →ₗ[ℝ] X) (c : X) :
    dualFeasible S T B_X A_adj c =
      {y : Y | y ∈ T ∧ -A_adj y + c ∈ posDualCone B_X (S : Set X)} := rfl

/-- Membership characterization for `dualFeasible`. -/
@[simp, grind =]
lemma mem_dualFeasible_iff {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {A_adj : Y →ₗ[ℝ] X} {c : X} {y : Y} :
    y ∈ dualFeasible S T B_X A_adj c ↔
      y ∈ T ∧ -A_adj y + c ∈ posDualCone B_X (S : Set X) := .rfl

/-- Bridge identifying `dualFeasible` with `ProperCone.ineqDualFeasible` when `B_X` is symmetric. -/
lemma dualFeasible_eq_ineqDualFeasible (S : PointedCone ℝ X) (T : PointedCone ℝ Y)
    {B_X : LinearMap.BilinForm ℝ X} (hBX : B_X.IsSymm) (A_adj : Y →ₗ[ℝ] X) (c : X) :
    dualFeasible S T B_X A_adj c =
      ProperCone.ineqDualFeasible (S : Set X) (T : Set Y) B_X A_adj c := by
  ext y
  simp [ProperCone.mem_ineqDualFeasible, posDualCone_eq_pointedCone_dual hBX, neg_add_eq_sub]

/-- Primal optimal value `v(P) = inf {B_X c x | x ∈ S(P)}` in `EReal` (`⊤` if infeasible). -/
noncomputable def primalVal (S : PointedCone ℝ X) (T : PointedCone ℝ Y)
    (B_X : LinearMap.BilinForm ℝ X) (B_Y : LinearMap.BilinForm ℝ Y)
    (A : X →ₗ[ℝ] Y) (b : Y) (c : X) : EReal :=
  sInf ((fun x : X ↦ (B_X c x : EReal)) '' primalFeasible S T B_Y A b)

/-- Defining formula for `primalVal`. -/
lemma primalVal_def (S : PointedCone ℝ X) (T : PointedCone ℝ Y)
    (B_X : LinearMap.BilinForm ℝ X) (B_Y : LinearMap.BilinForm ℝ Y)
    (A : X →ₗ[ℝ] Y) (b : Y) (c : X) :
    primalVal S T B_X B_Y A b c =
      sInf ((fun x : X ↦ (B_X c x : EReal)) '' primalFeasible S T B_Y A b) := rfl

/-- Bridge identifying `primalVal` with `ProperCone.ineqPrimalOptVal`. -/
lemma primalVal_eq_ineqPrimalOptVal (S : PointedCone ℝ X) (T : PointedCone ℝ Y)
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm) (A : X →ₗ[ℝ] Y) (b : Y) (c : X) :
    primalVal S T B_X B_Y A b c =
      ProperCone.ineqPrimalOptVal (S : Set X) (T : Set Y) B_X B_Y A b c := by
  rw [primalVal_def, ProperCone.ineqPrimalOptVal_def,
    primalFeasible_eq_ineqPrimalFeasible S T hBY A b]
  congr 1; ext v; simp [hBX.eq c]

/-- Dual optimal value `v(D) = sup {B_Y y b | y ∈ S(D)}` in `EReal` (`⊥` if infeasible). -/
noncomputable def dualVal (S : PointedCone ℝ X) (T : PointedCone ℝ Y)
    (B_X : LinearMap.BilinForm ℝ X) (B_Y : LinearMap.BilinForm ℝ Y)
    (A_adj : Y →ₗ[ℝ] X) (b : Y) (c : X) : EReal :=
  sSup ((fun y : Y ↦ (B_Y y b : EReal)) '' dualFeasible S T B_X A_adj c)

/-- Defining formula for `dualVal`. -/
lemma dualVal_def (S : PointedCone ℝ X) (T : PointedCone ℝ Y)
    (B_X : LinearMap.BilinForm ℝ X) (B_Y : LinearMap.BilinForm ℝ Y)
    (A_adj : Y →ₗ[ℝ] X) (b : Y) (c : X) :
    dualVal S T B_X B_Y A_adj b c =
      sSup ((fun y : Y ↦ (B_Y y b : EReal)) '' dualFeasible S T B_X A_adj c) := rfl

/-- Bridge identifying `dualVal` with `ProperCone.ineqDualOptVal`. -/
lemma dualVal_eq_ineqDualOptVal (S : PointedCone ℝ X) (T : PointedCone ℝ Y)
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm) (A_adj : Y →ₗ[ℝ] X) (b : Y) (c : X) :
    dualVal S T B_X B_Y A_adj b c =
      ProperCone.ineqDualOptVal (S : Set X) (T : Set Y) B_X B_Y A_adj b c := by
  rw [dualVal_def, ProperCone.ineqDualOptVal_def,
    dualFeasible_eq_ineqDualFeasible S T hBX A_adj c]
  congr 1; ext v; simp [hBY.eq b]

/-- Set of optimal feasible solutions `S^*(P)` of problem `(P)`. -/
def primalOptimalSet (S : PointedCone ℝ X) (T : PointedCone ℝ Y)
    (B_X : LinearMap.BilinForm ℝ X) (B_Y : LinearMap.BilinForm ℝ Y)
    (A : X →ₗ[ℝ] Y) (b : Y) (c : X) : Set X :=
  {x : X | x ∈ primalFeasible S T B_Y A b ∧
    ∀ x' ∈ primalFeasible S T B_Y A b, B_X c x ≤ B_X c x'}

/-- Defining formula for `primalOptimalSet`. -/
lemma primalOptimalSet_def (S : PointedCone ℝ X) (T : PointedCone ℝ Y)
    (B_X : LinearMap.BilinForm ℝ X) (B_Y : LinearMap.BilinForm ℝ Y)
    (A : X →ₗ[ℝ] Y) (b : Y) (c : X) :
    primalOptimalSet S T B_X B_Y A b c =
      {x : X | x ∈ primalFeasible S T B_Y A b ∧
        ∀ x' ∈ primalFeasible S T B_Y A b, B_X c x ≤ B_X c x'} := rfl

/-- Membership characterization for `primalOptimalSet`. -/
@[simp, grind =]
lemma mem_primalOptimalSet_iff {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    {A : X →ₗ[ℝ] Y} {b : Y} {c x : X} :
    x ∈ primalOptimalSet S T B_X B_Y A b c ↔
      x ∈ primalFeasible S T B_Y A b ∧
        ∀ x' ∈ primalFeasible S T B_Y A b, B_X c x ≤ B_X c x' := .rfl

/-- Bridge identifying `primalOptimalSet` with `{x | ProperCone.IsIneqPrimalOptimal ... x}`. -/
lemma mem_primalOptimalSet_iff_isIneqPrimalOptimal {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm) {A : X →ₗ[ℝ] Y} {b : Y} {c x : X} :
    x ∈ primalOptimalSet S T B_X B_Y A b c ↔
      ProperCone.IsIneqPrimalOptimal (S : Set X) (T : Set Y) B_X B_Y A b c x := by
  rw [mem_primalOptimalSet_iff, ProperCone.isIneqPrimalOptimal_iff,
    primalFeasible_eq_ineqPrimalFeasible S T hBY A b]
  simp only [hBX.eq c]

/-- Set of optimal feasible solutions `S^*(D)` of problem `(D)`. -/
def dualOptimalSet (S : PointedCone ℝ X) (T : PointedCone ℝ Y)
    (B_X : LinearMap.BilinForm ℝ X) (B_Y : LinearMap.BilinForm ℝ Y)
    (A_adj : Y →ₗ[ℝ] X) (b : Y) (c : X) : Set Y :=
  {y : Y | y ∈ dualFeasible S T B_X A_adj c ∧
    ∀ y' ∈ dualFeasible S T B_X A_adj c, B_Y y' b ≤ B_Y y b}

/-- Defining formula for `dualOptimalSet`. -/
lemma dualOptimalSet_def (S : PointedCone ℝ X) (T : PointedCone ℝ Y)
    (B_X : LinearMap.BilinForm ℝ X) (B_Y : LinearMap.BilinForm ℝ Y)
    (A_adj : Y →ₗ[ℝ] X) (b : Y) (c : X) :
    dualOptimalSet S T B_X B_Y A_adj b c =
      {y : Y | y ∈ dualFeasible S T B_X A_adj c ∧
        ∀ y' ∈ dualFeasible S T B_X A_adj c, B_Y y' b ≤ B_Y y b} := rfl

/-- Membership characterization for `dualOptimalSet`. -/
@[simp, grind =]
lemma mem_dualOptimalSet_iff {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    {A_adj : Y →ₗ[ℝ] X} {b : Y} {c : X} {y : Y} :
    y ∈ dualOptimalSet S T B_X B_Y A_adj b c ↔
      y ∈ dualFeasible S T B_X A_adj c ∧
        ∀ y' ∈ dualFeasible S T B_X A_adj c, B_Y y' b ≤ B_Y y b := .rfl

/-- Bridge identifying `dualOptimalSet` with `{y | ProperCone.IsIneqDualOptimal ... y}`. -/
lemma mem_dualOptimalSet_iff_isIneqDualOptimal {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm) {A_adj : Y →ₗ[ℝ] X} {b y : Y} {c : X} :
    y ∈ dualOptimalSet S T B_X B_Y A_adj b c ↔
      ProperCone.IsIneqDualOptimal (S : Set X) (T : Set Y) B_X B_Y A_adj b c y := by
  rw [mem_dualOptimalSet_iff, ProperCone.isIneqDualOptimal_iff,
    dualFeasible_eq_ineqDualFeasible S T hBX A_adj c]
  simp only [hBY.eq b]

/-- Every primal optimal point attains `primalVal` as a finite real number. -/
lemma primalVal_eq_of_mem_primalOptimalSet {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm) {A : X →ₗ[ℝ] Y} {b : Y} {c x : X}
    (hx : x ∈ primalOptimalSet S T B_X B_Y A b c) :
    primalVal S T B_X B_Y A b c = (B_X c x : EReal) := by
  rw [primalVal_eq_ineqPrimalOptVal S T hBX hBY A b c, hBX.eq c x]
  exact ((ProperCone.isIneqPrimalOptimal_iff_ineqPrimalOptVal_eq).mp
    ((mem_primalOptimalSet_iff_isIneqPrimalOptimal hBX hBY).mp hx)).2

/-- Every dual optimal point attains `dualVal` as a finite real number. -/
lemma dualVal_eq_of_mem_dualOptimalSet {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm) {A_adj : Y →ₗ[ℝ] X} {b y : Y} {c : X}
    (hy : y ∈ dualOptimalSet S T B_X B_Y A_adj b c) :
    dualVal S T B_X B_Y A_adj b c = (B_Y y b : EReal) := by
  rw [dualVal_eq_ineqDualOptVal S T hBX hBY A_adj b c, hBY.eq y b]
  exact ((ProperCone.isIneqDualOptimal_iff_ineqDualOptVal_eq).mp
    ((mem_dualOptimalSet_iff_isIneqDualOptimal hBX hBY).mp hy)).2

/-- Weak duality: `dualVal ≤ primalVal` in `EReal` whenever `B_X` and `B_Y` are symmetric
and `∀ x y, B_Y (A x) y = B_X x (A_adj y)`. -/
theorem weak_duality (S : PointedCone ℝ X) (T : PointedCone ℝ Y)
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm)
    {A : X →ₗ[ℝ] Y} {A_adj : Y →ₗ[ℝ] X}
    (hadj : ∀ x y, B_Y (A x) y = B_X x (A_adj y)) (b : Y) (c : X) :
    dualVal S T B_X B_Y A_adj b c ≤ primalVal S T B_X B_Y A b c := by
  rw [dualVal_eq_ineqDualOptVal S T hBX hBY A_adj b c,
    primalVal_eq_ineqPrimalOptVal S T hBX hBY A b c]
  exact ProperCone.ineqDualOptVal_le_ineqPrimalOptVal (S : Set X) (T : Set Y) hadj b c

/-- Pointwise weak duality: `B_Y y b ≤ B_X c x` for any `x ∈ S(P)` and `y ∈ S(D)`. -/
theorem weak_duality_of_mem {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm)
    {A : X →ₗ[ℝ] Y} {A_adj : Y →ₗ[ℝ] X}
    (hadj : ∀ x y, B_Y (A x) y = B_X x (A_adj y)) {b : Y} {c : X} {x : X} {y : Y}
    (hx : x ∈ primalFeasible S T B_Y A b) (hy : y ∈ dualFeasible S T B_X A_adj c) :
    B_Y y b ≤ B_X c x := by
  rw [primalFeasible_eq_ineqPrimalFeasible S T hBY A b] at hx
  rw [dualFeasible_eq_ineqDualFeasible S T hBX A_adj c] at hy
  rw [hBY.eq y b, hBX.eq c x]
  exact ProperCone.ineq_weak_duality_of_mem hadj hx hy

/-- Zero-duality-gap optimality criterion from `A x = b` and `A_adj y = c`. -/
theorem mem_optimalSet_and_val_eq_of_eq {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm)
    {A : X →ₗ[ℝ] Y} {A_adj : Y →ₗ[ℝ] X}
    (hadj : ∀ x y, B_Y (A x) y = B_X x (A_adj y)) {b : Y} {c x : X} {y : Y}
    (hxS : x ∈ S) (hyT : y ∈ T) (hAx : A x = b) (hAy : A_adj y = c) :
    x ∈ primalOptimalSet S T B_X B_Y A b c ∧
      y ∈ dualOptimalSet S T B_X B_Y A_adj b c ∧
      primalVal S T B_X B_Y A b c = dualVal S T B_X B_Y A_adj b c := by
  have hxP : x ∈ primalFeasible S T B_Y A b := ⟨hxS, by simp [hAx]⟩
  have hyD : y ∈ dualFeasible S T B_X A_adj c := ⟨hyT, by simp [hAy]⟩
  have hobj : B_X c x = B_Y y b := by
    rw [hBX.eq c x, ← hAy, ← hadj x y, hAx, hBY.eq b y]
  have hxOpt : x ∈ primalOptimalSet S T B_X B_Y A b c :=
    ⟨hxP, fun x' hx' ↦ hobj ▸ weak_duality_of_mem hBX hBY hadj hx' hyD⟩
  have hyOpt : y ∈ dualOptimalSet S T B_X B_Y A_adj b c :=
    ⟨hyD, fun y' hy' ↦ hobj ▸ weak_duality_of_mem hBX hBY hadj hxP hy'⟩
  refine ⟨hxOpt, hyOpt, ?_⟩
  rw [primalVal_eq_of_mem_primalOptimalSet hBX hBY hxOpt,
    dualVal_eq_of_mem_dualOptimalSet hBX hBY hyOpt, hobj]

/-- Finite-objective primal feasible subset `\tilde{\mathcal{S}}(P)`. -/
def finitePrimalFeasible (S : PointedCone ℝ X) (T : PointedCone ℝ Y)
    (B_X : LinearMap.BilinForm ℝ X) (B_Y : LinearMap.BilinForm ℝ Y)
    (A : X →ₗ[ℝ] Y) (b : Y) (c : X) : Set X :=
  {x ∈ primalFeasible S T B_Y A b | (B_X c x : EReal) < ⊤}

/-- Defining formula for `finitePrimalFeasible`. -/
lemma finitePrimalFeasible_def (S : PointedCone ℝ X) (T : PointedCone ℝ Y)
    (B_X : LinearMap.BilinForm ℝ X) (B_Y : LinearMap.BilinForm ℝ Y)
    (A : X →ₗ[ℝ] Y) (b : Y) (c : X) :
    finitePrimalFeasible S T B_X B_Y A b c =
      {x ∈ primalFeasible S T B_Y A b | (B_X c x : EReal) < ⊤} := rfl

/-- Membership characterization for `finitePrimalFeasible`. -/
@[simp, grind =]
lemma mem_finitePrimalFeasible_iff {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    {A : X →ₗ[ℝ] Y} {b : Y} {c x : X} :
    x ∈ finitePrimalFeasible S T B_X B_Y A b c ↔ x ∈ primalFeasible S T B_Y A b := by
  simp [finitePrimalFeasible, EReal.coe_lt_top]

/-- Finite-objective dual feasible subset `\tilde{\mathcal{S}}(D)`. -/
def finiteDualFeasible (S : PointedCone ℝ X) (T : PointedCone ℝ Y)
    (B_X : LinearMap.BilinForm ℝ X) (B_Y : LinearMap.BilinForm ℝ Y)
    (A_adj : Y →ₗ[ℝ] X) (b : Y) (c : X) : Set Y :=
  {y ∈ dualFeasible S T B_X A_adj c | (⊥ : EReal) < (B_Y y b : EReal)}

/-- Defining formula for `finiteDualFeasible`. -/
lemma finiteDualFeasible_def (S : PointedCone ℝ X) (T : PointedCone ℝ Y)
    (B_X : LinearMap.BilinForm ℝ X) (B_Y : LinearMap.BilinForm ℝ Y)
    (A_adj : Y →ₗ[ℝ] X) (b : Y) (c : X) :
    finiteDualFeasible S T B_X B_Y A_adj b c =
      {y ∈ dualFeasible S T B_X A_adj c | (⊥ : EReal) < (B_Y y b : EReal)} := rfl

/-- Membership characterization for `finiteDualFeasible`. -/
@[simp, grind =]
lemma mem_finiteDualFeasible_iff {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    {A_adj : Y →ₗ[ℝ] X} {b y : Y} {c : X} :
    y ∈ finiteDualFeasible S T B_X B_Y A_adj b c ↔ y ∈ dualFeasible S T B_X A_adj c := by
  simp [finiteDualFeasible, EReal.bot_lt_coe]

/-- Strict interior primal recession subset
`\hat{\mathcal{S}}(P) = {x ∈ int S | A x - b ∈ T^*, A x ∈ T^*, B_X c x < ⊤}`. -/
def strictRecessionPrimalSet [TopologicalSpace X]
    (S : PointedCone ℝ X) (T : PointedCone ℝ Y)
    (B_X : LinearMap.BilinForm ℝ X) (B_Y : LinearMap.BilinForm ℝ Y)
    (A : X →ₗ[ℝ] Y) (b : Y) (c : X) : Set X :=
  {x : X | x ∈ interior (S : Set X) ∧
    A x - b ∈ posDualCone B_Y (T : Set Y) ∧
    A x ∈ posDualCone B_Y (T : Set Y) ∧
    (B_X c x : EReal) < ⊤}

/-- Defining formula for `strictRecessionPrimalSet`. -/
lemma strictRecessionPrimalSet_def [TopologicalSpace X]
    (S : PointedCone ℝ X) (T : PointedCone ℝ Y)
    (B_X : LinearMap.BilinForm ℝ X) (B_Y : LinearMap.BilinForm ℝ Y)
    (A : X →ₗ[ℝ] Y) (b : Y) (c : X) :
    strictRecessionPrimalSet S T B_X B_Y A b c =
      {x : X | x ∈ interior (S : Set X) ∧
        A x - b ∈ posDualCone B_Y (T : Set Y) ∧
        A x ∈ posDualCone B_Y (T : Set Y) ∧
        (B_X c x : EReal) < ⊤} := rfl

/-- Membership characterization for `strictRecessionPrimalSet`. -/
@[simp, grind =]
lemma mem_strictRecessionPrimalSet_iff [TopologicalSpace X]
    {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    {A : X →ₗ[ℝ] Y} {b : Y} {c x : X} :
    x ∈ strictRecessionPrimalSet S T B_X B_Y A b c ↔
      x ∈ interior (S : Set X) ∧
        A x - b ∈ posDualCone B_Y (T : Set Y) ∧
        A x ∈ posDualCone B_Y (T : Set Y) := by
  simp only [strictRecessionPrimalSet, mem_ofPred_eq, EReal.coe_lt_top, and_true]

/-- Strict interior dual recession subset
`\hat{\mathcal{S}}(D) = {y ∈ int T | -A_adj y + c ∈ S^*, -A_adj y ∈ S^*, ⊥ < B_Y y b}`. -/
def strictRecessionDualSet [TopologicalSpace Y]
    (S : PointedCone ℝ X) (T : PointedCone ℝ Y)
    (B_X : LinearMap.BilinForm ℝ X) (B_Y : LinearMap.BilinForm ℝ Y)
    (A_adj : Y →ₗ[ℝ] X) (b : Y) (c : X) : Set Y :=
  {y : Y | y ∈ interior (T : Set Y) ∧
    -A_adj y + c ∈ posDualCone B_X (S : Set X) ∧
    -A_adj y ∈ posDualCone B_X (S : Set X) ∧
    (⊥ : EReal) < (B_Y y b : EReal)}

/-- Defining formula for `strictRecessionDualSet`. -/
lemma strictRecessionDualSet_def [TopologicalSpace Y]
    (S : PointedCone ℝ X) (T : PointedCone ℝ Y)
    (B_X : LinearMap.BilinForm ℝ X) (B_Y : LinearMap.BilinForm ℝ Y)
    (A_adj : Y →ₗ[ℝ] X) (b : Y) (c : X) :
    strictRecessionDualSet S T B_X B_Y A_adj b c =
      {y : Y | y ∈ interior (T : Set Y) ∧
        -A_adj y + c ∈ posDualCone B_X (S : Set X) ∧
        -A_adj y ∈ posDualCone B_X (S : Set X) ∧
        (⊥ : EReal) < (B_Y y b : EReal)} := rfl

/-- Membership characterization for `strictRecessionDualSet`. -/
@[simp, grind =]
lemma mem_strictRecessionDualSet_iff [TopologicalSpace Y]
    {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    {A_adj : Y →ₗ[ℝ] X} {b y : Y} {c : X} :
    y ∈ strictRecessionDualSet S T B_X B_Y A_adj b c ↔
      y ∈ interior (T : Set Y) ∧
        -A_adj y + c ∈ posDualCone B_X (S : Set X) ∧
        -A_adj y ∈ posDualCone B_X (S : Set X) := by
  simp only [strictRecessionDualSet, mem_ofPred_eq, EReal.bot_lt_coe, and_true]

end PrimalDualDefinitions

section StructuralHypotheses

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Solid-cone pair predicate: both pointed cones `S` and `T` have nonempty topological
interiors. -/
def IsSolidConePair [TopologicalSpace X] [TopologicalSpace Y]
    (S : PointedCone ℝ X) (T : PointedCone ℝ Y) : Prop :=
  (interior (S : Set X)).Nonempty ∧ (interior (T : Set Y)).Nonempty

/-- Defining formula for `IsSolidConePair`. -/
lemma isSolidConePair_def [TopologicalSpace X] [TopologicalSpace Y]
    (S : PointedCone ℝ X) (T : PointedCone ℝ Y) :
    IsSolidConePair S T =
      ((interior (S : Set X)).Nonempty ∧ (interior (T : Set Y)).Nonempty) := rfl

/-- Characterization of `IsSolidConePair`. -/
@[simp, grind =]
lemma isSolidConePair_iff [TopologicalSpace X] [TopologicalSpace Y]
    {S : PointedCone ℝ X} {T : PointedCone ℝ Y} :
    IsSolidConePair S T ↔
      (interior (S : Set X)).Nonempty ∧ (interior (T : Set Y)).Nonempty := .rfl

/-- Restricted positive-definiteness predicate: `B z z > 0` for every nonzero `z ∈ K`. -/
def IsBilinPosDefOn (B : LinearMap.BilinForm ℝ X) (K : Set X) : Prop :=
  ∀ z ∈ K, z ≠ 0 → 0 < B z z

/-- Defining formula for `IsBilinPosDefOn`. -/
lemma isBilinPosDefOn_def (B : LinearMap.BilinForm ℝ X) (K : Set X) :
    IsBilinPosDefOn B K = (∀ z ∈ K, z ≠ 0 → 0 < B z z) := rfl

/-- Characterization of `IsBilinPosDefOn`. -/
@[simp, grind =]
lemma isBilinPosDefOn_iff {B : LinearMap.BilinForm ℝ X} {K : Set X} :
    IsBilinPosDefOn B K ↔ ∀ z ∈ K, z ≠ 0 → 0 < B z z := .rfl

/-- Minimum-attainment predicate: the quadratic functional `z ↦ B z z` attains a minimum on `K`. -/
def AttainsMinBilinOn (B : LinearMap.BilinForm ℝ X) (K : Set X) : Prop :=
  ∃ z₀ ∈ K, ∀ z ∈ K, B z₀ z₀ ≤ B z z

/-- Defining formula for `AttainsMinBilinOn`. -/
lemma attainsMinBilinOn_def (B : LinearMap.BilinForm ℝ X) (K : Set X) :
    AttainsMinBilinOn B K = (∃ z₀ ∈ K, ∀ z ∈ K, B z₀ z₀ ≤ B z z) := rfl

/-- Characterization of `AttainsMinBilinOn`. -/
@[simp, grind =]
lemma attainsMinBilinOn_iff {B : LinearMap.BilinForm ℝ X} {K : Set X} :
    AttainsMinBilinOn B K ↔ ∃ z₀ ∈ K, ∀ z ∈ K, B z₀ z₀ ≤ B z z := .rfl

/-- Complement-cone predicate: the complement `(interior S)ᶜ` is closed under nonnegative scalar
multiplication. -/
def IsComplementCone [TopologicalSpace X] (S : Set X) : Prop :=
  ∀ ⦃x : X⦄, x ∈ (interior S)ᶜ → ∀ ⦃r : ℝ⦄, 0 ≤ r → r • x ∈ (interior S)ᶜ

/-- Defining formula for `IsComplementCone`. -/
lemma isComplementCone_def [TopologicalSpace X] (S : Set X) :
    IsComplementCone S =
      (∀ ⦃x : X⦄, x ∈ (interior S)ᶜ → ∀ ⦃r : ℝ⦄, 0 ≤ r → r • x ∈ (interior S)ᶜ) := rfl

/-- Characterization of `IsComplementCone`. -/
@[simp, grind =]
lemma isComplementCone_iff [TopologicalSpace X] {S : Set X} :
    IsComplementCone S ↔
      ∀ ⦃x : X⦄, x ∈ (interior S)ᶜ → ∀ ⦃r : ℝ⦄, 0 ≤ r → r • x ∈ (interior S)ᶜ := .rfl

end StructuralHypotheses

section NonVacuityWitness

/-- Non-closed solid pointed cone `{(x₁, x₂) ∈ ℝ² | (0 < x₁ ∧ 0 < x₂) ∨ (x₁ = 0 ∧ x₂ = 0)}`
used to witness joint satisfiability of the conic structural assumptions on a non-closed cone. -/
def openQuadrantPointedCone : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x : EuclideanSpace ℝ (Fin 2) | (0 < x 0 ∧ 0 < x 1) ∨ (x 0 = 0 ∧ x 1 = 0)}
  zero_mem' := Or.inr ⟨by simp, by simp⟩
  add_mem' {x y} hx hy := by
    rcases hx with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ <;> rcases hy with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩
    · exact Or.inl ⟨by simp [hx0, hy0, add_pos], by simp [hx1, hy1, add_pos]⟩
    · exact Or.inl ⟨by simp [hx0, hy0], by simp [hx1, hy1]⟩
    · exact Or.inl ⟨by simp [hx0, hy0], by simp [hx1, hy1]⟩
    · exact Or.inr ⟨by simp [hx0, hy0], by simp [hx1, hy1]⟩
  smul_mem' c {x} hx := by
    change (0 < (c.1 • x) 0 ∧ 0 < (c.1 • x) 1) ∨ ((c.1 • x) 0 = 0 ∧ (c.1 • x) 1 = 0)
    simp only [PiLp.smul_apply, smul_eq_mul]
    rcases c.2.eq_or_lt with hc0 | hc_pos
    · exact Or.inr ⟨by simp [← hc0], by simp [← hc0]⟩
    · rcases hx with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
      · exact Or.inl ⟨mul_pos hc_pos hx0, mul_pos hc_pos hx1⟩
      · exact Or.inr ⟨by simp [hx0], by simp [hx1]⟩

private noncomputable def euclidBilin (d : ℕ) :
    LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d)) where
  toFun x :=
    { toFun := fun y ↦ @inner ℝ (EuclideanSpace ℝ (Fin d)) _ x y
      map_add' := fun y z ↦ inner_add_right x y z
      map_smul' := fun r y ↦ by simp [inner_smul_right] }
  map_add' x y := by
    ext z; simp [inner_add_left]
  map_smul' r x := by
    ext z; simp [inner_smul_left]

/-- Joint non-vacuity witness: `IsSolidConePair`, `IsBilinPosDefOn`, and `AttainsMinBilinOn` are
simultaneously satisfied by `openQuadrantPointedCone` in `ℝ²` and
`ProperCone.nonnegOrthant (Fin 1)` in `ℝ¹` with `A (x₀, x₁) = x₀ + x₁`, `b = 2`, `c = (1, 1)`. -/
theorem exists_joint_witness_F1_F2_F3 :
    ∃ (S : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)))
      (T : PointedCone ℝ (EuclideanSpace ℝ (Fin 1)))
      (B_X : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 2)))
      (B_Y : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 1)))
      (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
      (A_adj : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (b : EuclideanSpace ℝ (Fin 1)) (c : EuclideanSpace ℝ (Fin 2)),
      B_X.IsSymm ∧ B_Y.IsSymm ∧
      (∀ x y, B_Y (A x) y = B_X x (A_adj y)) ∧
      IsSolidConePair S T ∧
      IsBilinPosDefOn B_Y (coneImageShift A (S : Set _) b) ∧
      IsBilinPosDefOn B_X (coneImageShift A_adj (T : Set _) c) ∧
      AttainsMinBilinOn B_Y (coneImageShift A (S : Set _) b) ∧
      AttainsMinBilinOn B_X (coneImageShift A_adj (T : Set _) c) := by
  let S := openQuadrantPointedCone
  let T : PointedCone ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (ProperCone.nonnegOrthant (Fin 1)).toPointedCone
  let B_X := euclidBilin 2
  let B_Y := euclidBilin 1
  let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0 + x 1)
      map_add' := fun x y ↦ by ext i; simp [add_add_add_comm]
      map_smul' := fun r x ↦ by ext i; simp [mul_add] }
  let A_adj : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun y ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ y 0)
      map_add' := fun y z ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r y ↦ by ext i; fin_cases i <;> rfl }
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  refine ⟨S, T, B_X, B_Y, A, A_adj, b, c, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun x y ↦ (real_inner_comm x y).symm⟩
  · exact ⟨fun x y ↦ (real_inner_comm x y).symm⟩
  · intro x y
    simp only [B_X, B_Y, euclidBilin, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply,
      Fin.sum_univ_one, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, A, A_adj]
    ring
  · refine ⟨?_, ?_⟩
    · let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0 ∧ 0 < x 1}
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
          (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1))
      have hU_sub : U ⊆ (S : Set (EuclideanSpace ℝ (Fin 2))) := fun x hx ↦ Or.inl hx
      exact ⟨WithLp.toLp 2 (fun _ : Fin 2 ↦ 1),
        interior_maximal hU_sub hU_open ⟨by norm_num, by norm_num⟩⟩
    · let V : Set (EuclideanSpace ℝ (Fin 1)) := {y | 0 < y 0}
      have hV_open : IsOpen V := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
      have hV_sub : V ⊆ (T : Set (EuclideanSpace ℝ (Fin 1))) := fun y hy i ↦ by
        fin_cases i; exact le_of_lt hy
      exact ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ 1),
        interior_maximal hV_sub hV_open (by simp [V])⟩
  · intro z _ hz
    simp only [B_Y, euclidBilin, LinearMap.coe_mk, AddHom.coe_mk, real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)
  · intro w _ hw
    simp only [B_X, euclidBilin, LinearMap.coe_mk, AddHom.coe_mk, real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw)
  · refine ⟨0, ⟨WithLp.toLp 2 (fun _ : Fin 2 ↦ 1), Or.inl ⟨by norm_num, by norm_num⟩, ?_⟩,
      fun z _ ↦ ?_⟩
    · ext i; simp [A, b]; norm_num
    · simp only [B_Y, euclidBilin, LinearMap.coe_mk, AddHom.coe_mk, real_inner_self_eq_norm_sq,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact sq_nonneg ‖z‖
  · refine ⟨0, ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ 1), fun i ↦ by simp, ?_⟩, fun w _ ↦ ?_⟩
    · ext i; fin_cases i <;> simp [A_adj, c]
    · simp only [B_X, euclidBilin, LinearMap.coe_mk, AddHom.coe_mk, real_inner_self_eq_norm_sq,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact sq_nonneg ‖w‖

end NonVacuityWitness

end Papers.arxiv_2211_02522

