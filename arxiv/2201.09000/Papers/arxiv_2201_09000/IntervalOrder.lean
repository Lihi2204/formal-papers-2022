/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nguyen Huy Hung, Hoang Ngoc Tuan, and Nguyen Van Tuyen, "On approximate quasi Pareto solutions in
nonsmooth semi-infinite interval-valued vector optimization problems", arXiv:2201.09000 (v1;
Applicable Analysis, 2022, DOI: 10.1080/00036811.2022.2027385), https://arxiv.org/abs/2201.09000.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 /
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
examples, and proofs translated and formalized in Lean 4 with counterexamples and amended
statements; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Geometry.Euclidean.FedererReach
public import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
public import Mathlib.Algebra.Order.Interval.Basic

import PaperLib.Optimization.VariationalAnalysis.NormalCone
import Mathlib.Analysis.Convex.StrictConvexBetween
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Interval Arithmetic, LU Interval Orders, Solution Concepts, and Generalized Convexity

Foundational definitions and structural properties for nonsmooth semi-infinite interval-valued
vector optimization problems (Hung–Tuan–Tuyen, `arXiv:2201.09000v1`, Sections 2–3):

1. **Interval scaling and lower-upper (LU) order relations**: scalar multiplication `intervalSMul`
   on `NonemptyInterval ℝ`, constructors `mkIntervalFun`, and Ishibuchi–Tanaka LU orders
   `IntervalLE` ($\le_{LU}$), `IntervalLt` ($<_{LU}$), `IntervalStrictLt` ($<^s_{LU}$),
   `VectorIntervalPreceq` ($\preceq_{LU}$), and `VectorIntervalStrict` ($\prec^s_{LU}$).
2. **Feasible sets, active multipliers, and four approximate quasi Pareto solution concepts**:
   `feasibleSet`, `activeMultipliers`, `IsType1QuasiPareto`, `IsType2QuasiPareto`,
   `IsType1QuasiWeakPareto`, `IsType2QuasiWeakPareto`, their inclusion hierarchy, and exact
   ($\mathcal{E} = 0$) Pareto equivalence.
3. **Limiting constraint qualification and approximate KKT optimality**: `subdiffConicSum`,
   `IsLimitingCQAt` (`(LCQ)`), `IsKKTMultiplierAt`, and expansion into limiting subgradients and
   normal cones.
4. **Approximate generalized convexity**: `IsGeneralizedConvexAt`, `IsStrictlyGeneralizedConvexAt`,
   `IsEpsPseudoQuasiGenConvexAt`, `IsStrictlyEpsPseudoQuasiGenConvexAt`,
   `IsStrongEpsPseudoQuasiGenConvexAt`, convexity implications, and hierarchy lemmas.

## Main declarations

- `Papers.arxiv_2201_09000.mkIntervalFun`, `Papers.arxiv_2201_09000.intervalSMul`,
  `Papers.arxiv_2201_09000.IntervalLE`, `Papers.arxiv_2201_09000.IntervalLt`,
  `Papers.arxiv_2201_09000.IntervalStrictLt`, `Papers.arxiv_2201_09000.VectorIntervalPreceq`,
  `Papers.arxiv_2201_09000.VectorIntervalStrict`.
- `Papers.arxiv_2201_09000.feasibleSet`, `Papers.arxiv_2201_09000.isClosed_feasibleSet`,
  `Papers.arxiv_2201_09000.activeMultipliers`,
  `Papers.arxiv_2201_09000.IsType1QuasiPareto`, `Papers.arxiv_2201_09000.IsType2QuasiPareto`,
  `Papers.arxiv_2201_09000.IsType1QuasiWeakPareto`,
  `Papers.arxiv_2201_09000.IsType2QuasiWeakPareto`.
- `Papers.arxiv_2201_09000.subdiffConicSum`, `Papers.arxiv_2201_09000.IsLimitingCQAt`,
  `Papers.arxiv_2201_09000.IsKKTMultiplierAt`,
  `Papers.arxiv_2201_09000.isKKTMultiplierAt_iff_exists`.
- `Papers.arxiv_2201_09000.IsGeneralizedConvexAt`,
  `Papers.arxiv_2201_09000.IsStrictlyGeneralizedConvexAt`,
  `Papers.arxiv_2201_09000.IsEpsPseudoQuasiGenConvexAt`,
  `Papers.arxiv_2201_09000.IsStrictlyEpsPseudoQuasiGenConvexAt`,
  `Papers.arxiv_2201_09000.IsStrongEpsPseudoQuasiGenConvexAt`,
  `Papers.arxiv_2201_09000.isGeneralizedConvexAt_of_convex`,
  `Papers.arxiv_2201_09000.isStrictlyGeneralizedConvexAt_of_strictConvex`.

## Source correspondence

Anchored to `arXiv:2201.09000v1` (Sections 1–4):

- Section 1 (Problem `(SIVP)`): `mkIntervalFun`, `feasibleSet`.
- Section 2 (Preliminaries, Definition 2.6): `intervalSMul`, `IntervalLE`, `IntervalLt`,
  `IntervalStrictLt`, `intervalLt_iff_cases`.
- Section 3 (Optimality conditions): `activeMultipliers`, Definition 3.1
  (`IsType1QuasiPareto`, `IsType2QuasiPareto`, `IsType1QuasiWeakPareto`,
  `IsType2QuasiWeakPareto`), exact Pareto remarks, Remark 3.2, Definition 3.3 `(LCQ)`
  (`IsLimitingCQAt`), KKT condition (`IsKKTMultiplierAt`), generalized convexity definitions 3.6
  and 3.8, and Remarks 3.7 and 3.9.
- Section 4 (Duality relations): `VectorIntervalPreceq`, `VectorIntervalStrict`.
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace Papers.arxiv_2201_09000

/-! ### Interval Constructors and Arithmetic -/

/-- Construct an interval-valued map `α → NonemptyInterval ℝ` from lower and upper endpoint maps
`fL fU : α → ℝ` satisfying `∀ x, fL x ≤ fU x`. -/
@[expose, nolint defsWithUnderscore]
def mkIntervalFun {α : Type*} (fL fU : α → ℝ) (hLU : ∀ x, fL x ≤ fU x) :
    α → NonemptyInterval ℝ :=
  fun x ↦ ⟨(fL x, fU x), hLU x⟩

/-- Definitional unfolding of `Papers.arxiv_2201_09000.mkIntervalFun`. -/
theorem mkIntervalFun_def {α : Type*} (fL fU : α → ℝ) (hLU : ∀ x, fL x ≤ fU x) :
    mkIntervalFun fL fU hLU = fun x ↦ ⟨(fL x, fU x), hLU x⟩ := rfl

@[simp, grind =]
theorem fst_mkIntervalFun {α : Type*} (fL fU : α → ℝ) (hLU : ∀ x, fL x ≤ fU x) (x : α) :
    (mkIntervalFun fL fU hLU x).fst = fL x := rfl

@[simp, grind =]
theorem snd_mkIntervalFun {α : Type*} (fL fU : α → ℝ) (hLU : ∀ x, fL x ≤ fU x) (x : α) :
    (mkIntervalFun fL fU hLU x).snd = fU x := rfl

/-- Scalar multiplication `k • A` on closed bounded real intervals `NonemptyInterval ℝ`:
`[k * A.fst, k * A.snd]` for `k ≥ 0` and `[k * A.snd, k * A.fst]` for `k < 0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def intervalSMul (k : ℝ) (A : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  ⟨if 0 ≤ k then (k * A.fst, k * A.snd) else (k * A.snd, k * A.fst), by
    split_ifs with hk
    · exact mul_le_mul_of_nonneg_left A.fst_le_snd hk
    · exact mul_le_mul_of_nonpos_left A.fst_le_snd (not_le.1 hk).le⟩

/-- Definitional unfolding of `Papers.arxiv_2201_09000.intervalSMul`. -/
theorem intervalSMul_def (k : ℝ) (A : NonemptyInterval ℝ) :
    intervalSMul k A =
      ⟨if 0 ≤ k then (k * A.fst, k * A.snd) else (k * A.snd, k * A.fst), by
        split_ifs with hk
        · exact mul_le_mul_of_nonneg_left A.fst_le_snd hk
        · exact mul_le_mul_of_nonpos_left A.fst_le_snd (not_le.1 hk).le⟩ := rfl

@[simp]
theorem fst_intervalSMul_of_nonneg {k : ℝ} (hk : 0 ≤ k) (A : NonemptyInterval ℝ) :
    (intervalSMul k A).fst = k * A.fst := by
  simp [intervalSMul_def, hk]

@[simp]
theorem snd_intervalSMul_of_nonneg {k : ℝ} (hk : 0 ≤ k) (A : NonemptyInterval ℝ) :
    (intervalSMul k A).snd = k * A.snd := by
  simp [intervalSMul_def, hk]

@[simp]
theorem fst_intervalSMul_of_neg {k : ℝ} (hk : k < 0) (A : NonemptyInterval ℝ) :
    (intervalSMul k A).fst = k * A.snd := by
  simp [intervalSMul_def, not_le.2 hk]

@[simp]
theorem snd_intervalSMul_of_neg {k : ℝ} (hk : k < 0) (A : NonemptyInterval ℝ) :
    (intervalSMul k A).snd = k * A.fst := by
  simp [intervalSMul_def, not_le.2 hk]

@[simp]
theorem zero_intervalSMul (A : NonemptyInterval ℝ) : intervalSMul 0 A = 0 := by
  ext <;> simp

@[simp]
theorem one_intervalSMul (A : NonemptyInterval ℝ) : intervalSMul 1 A = A := by
  ext <;> simp

@[simp]
theorem intervalSMul_zero (k : ℝ) : intervalSMul k (0 : NonemptyInterval ℝ) = 0 := by
  by_cases hk : 0 ≤ k
  · ext <;> simp [hk]
  · have hlt : k < 0 := lt_of_not_ge hk
    ext <;> simp [hlt]

@[simp]
theorem fst_add_nonemptyInterval (A B : NonemptyInterval ℝ) :
    (A + B).fst = A.fst + B.fst := rfl

@[simp]
theorem snd_add_nonemptyInterval (A B : NonemptyInterval ℝ) :
    (A + B).snd = A.snd + B.snd := rfl

/-! ### Lower-Upper (LU) Interval Orders -/

/-- Weak lower-upper interval order `A ≤_{LU} B`: `A.fst ≤ B.fst` and `A.snd ≤ B.snd`. -/
@[nolint defsWithUnderscore]
def IntervalLE (A B : NonemptyInterval ℝ) : Prop :=
  A.fst ≤ B.fst ∧ A.snd ≤ B.snd

/-- Definitional unfolding of `Papers.arxiv_2201_09000.IntervalLE`. -/
theorem intervalLE_def (A B : NonemptyInterval ℝ) :
    IntervalLE A B ↔ A.fst ≤ B.fst ∧ A.snd ≤ B.snd := Iff.rfl

@[simp, grind =]
theorem intervalLE_iff {A B : NonemptyInterval ℝ} :
    IntervalLE A B ↔ A.fst ≤ B.fst ∧ A.snd ≤ B.snd := Iff.rfl

/-- Reflexivity of `IntervalLE`. -/
theorem intervalLE_refl (A : NonemptyInterval ℝ) : IntervalLE A A :=
  ⟨le_rfl, le_rfl⟩

/-- Transitivity of `IntervalLE`. -/
theorem intervalLE_trans {A B C : NonemptyInterval ℝ}
    (hab : IntervalLE A B) (hbc : IntervalLE B C) : IntervalLE A C :=
  ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

/-- Antisymmetry of `IntervalLE`. -/
theorem intervalLE_antisymm {A B : NonemptyInterval ℝ}
    (hab : IntervalLE A B) (hba : IntervalLE B A) : A = B :=
  NonemptyInterval.ext (Prod.ext (le_antisymm hab.1 hba.1) (le_antisymm hab.2 hba.2))

/-- Non-strict-endpoints lower-upper interval order `A <_{LU} B`: `A ≤_{LU} B` and `A ≠ B`. -/
@[nolint defsWithUnderscore]
def IntervalLt (A B : NonemptyInterval ℝ) : Prop :=
  IntervalLE A B ∧ A ≠ B

/-- Definitional unfolding of `Papers.arxiv_2201_09000.IntervalLt`. -/
theorem intervalLt_def (A B : NonemptyInterval ℝ) :
    IntervalLt A B ↔ IntervalLE A B ∧ A ≠ B := Iff.rfl

@[simp, grind =]
theorem intervalLt_iff {A B : NonemptyInterval ℝ} :
    IntervalLt A B ↔ A.fst ≤ B.fst ∧ A.snd ≤ B.snd ∧ (A.fst < B.fst ∨ A.snd < B.snd) := by
  rw [intervalLt_def, intervalLE_iff, ne_eq, NonemptyInterval.ext_iff, Prod.ext_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, hne⟩
    refine ⟨h1, h2, ?_⟩
    by_contra! hle
    exact hne ⟨le_antisymm h1 hle.1, le_antisymm h2 hle.2⟩
  · rintro ⟨h1, h2, hlt⟩
    refine ⟨⟨h1, h2⟩, fun ⟨e1, e2⟩ ↦ ?_⟩
    rcases hlt with h1lt | h2lt
    · exact h1lt.ne e1
    · exact h2lt.ne e2

/-- Explicit three-case characterization of `IntervalLt` matching the interval-order definition. -/
theorem intervalLt_iff_cases {A B : NonemptyInterval ℝ} :
    IntervalLt A B ↔
      (A.fst < B.fst ∧ A.snd ≤ B.snd) ∨
      (A.fst ≤ B.fst ∧ A.snd < B.snd) ∨
      (A.fst < B.fst ∧ A.snd < B.snd) := by
  rw [intervalLt_iff]
  constructor
  · rintro ⟨h1, h2, hlt | hlt⟩
    · exact Or.inl ⟨hlt, h2⟩
    · exact Or.inr (Or.inl ⟨h1, hlt⟩)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1.le, h2, Or.inl h1⟩
    · exact ⟨h1, h2.le, Or.inr h2⟩
    · exact ⟨h1.le, h2.le, Or.inl h1⟩

/-- Irreflexivity of `IntervalLt`. -/
theorem intervalLt_irrefl (A : NonemptyInterval ℝ) : ¬ IntervalLt A A := by
  simp

/-- Strict lower-upper interval order `A <^s_{LU} B`: `A.fst < B.fst` and `A.snd < B.snd`. -/
@[nolint defsWithUnderscore]
def IntervalStrictLt (A B : NonemptyInterval ℝ) : Prop :=
  A.fst < B.fst ∧ A.snd < B.snd

/-- Definitional unfolding of `Papers.arxiv_2201_09000.IntervalStrictLt`. -/
theorem intervalStrictLt_def (A B : NonemptyInterval ℝ) :
    IntervalStrictLt A B ↔ A.fst < B.fst ∧ A.snd < B.snd := Iff.rfl

@[simp, grind =]
theorem intervalStrictLt_iff {A B : NonemptyInterval ℝ} :
    IntervalStrictLt A B ↔ A.fst < B.fst ∧ A.snd < B.snd := Iff.rfl

/-- Irreflexivity of `IntervalStrictLt`. -/
theorem intervalStrictLt_irrefl (A : NonemptyInterval ℝ) : ¬ IntervalStrictLt A A := by
  simp

/-- Every strict LU inequality implies the non-strict LU inequality. -/
theorem IntervalStrictLt.intervalLt {A B : NonemptyInterval ℝ} (h : IntervalStrictLt A B) :
    IntervalLt A B :=
  intervalLt_iff.2 ⟨h.1.le, h.2.le, Or.inl h.1⟩

/-- Every non-strict LU inequality implies `IntervalLE`. -/
theorem IntervalLt.intervalLE {A B : NonemptyInterval ℝ} (h : IntervalLt A B) :
    IntervalLE A B :=
  (intervalLt_def A B).1 h |>.1

/-- Componentwise weak-with-one-strict vector LU order `A ⪯_{LU} B`. -/
@[expose, nolint defsWithUnderscore]
def VectorIntervalPreceq {ι : Type*} (A B : ι → NonemptyInterval ℝ) : Prop :=
  (∀ i, IntervalLE (A i) (B i)) ∧ ∃ k, IntervalLt (A k) (B k)

/-- Definitional unfolding of `Papers.arxiv_2201_09000.VectorIntervalPreceq`. -/
theorem vectorIntervalPreceq_def {ι : Type*} (A B : ι → NonemptyInterval ℝ) :
    VectorIntervalPreceq A B ↔ (∀ i, IntervalLE (A i) (B i)) ∧ ∃ k, IntervalLt (A k) (B k) :=
  Iff.rfl

@[simp, grind =]
theorem vectorIntervalPreceq_iff {ι : Type*} {A B : ι → NonemptyInterval ℝ} :
    VectorIntervalPreceq A B ↔ (∀ i, IntervalLE (A i) (B i)) ∧ ∃ k, IntervalLt (A k) (B k) :=
  Iff.rfl

/-- Componentwise strict vector LU order `A ≺^s_{LU} B`. -/
@[expose, nolint defsWithUnderscore]
def VectorIntervalStrict {ι : Type*} (A B : ι → NonemptyInterval ℝ) : Prop :=
  ∀ i, IntervalStrictLt (A i) (B i)

/-- Definitional unfolding of `Papers.arxiv_2201_09000.VectorIntervalStrict`. -/
theorem vectorIntervalStrict_def {ι : Type*} (A B : ι → NonemptyInterval ℝ) :
    VectorIntervalStrict A B ↔ ∀ i, IntervalStrictLt (A i) (B i) := Iff.rfl

@[simp, grind =]
theorem vectorIntervalStrict_iff {ι : Type*} {A B : ι → NonemptyInterval ℝ} :
    VectorIntervalStrict A B ↔ ∀ i, IntervalStrictLt (A i) (B i) := Iff.rfl

/-- Strict vector LU domination implies `VectorIntervalPreceq` when `ι` is nonempty. -/
theorem VectorIntervalStrict.vectorIntervalPreceq {ι : Type*} [Nonempty ι]
    {A B : ι → NonemptyInterval ℝ} (h : VectorIntervalStrict A B) :
    VectorIntervalPreceq A B :=
  ⟨fun i ↦ (h i).intervalLt.intervalLE,
    Classical.arbitrary ι, (h (Classical.arbitrary ι)).intervalLt⟩

/-! ### Feasible Set, Active Multipliers, and Approximate Quasi Pareto Solutions -/

section ProblemAndSolutions

/-- Feasible set `F = {x ∈ Ω | ∀ t, g t x ≤ 0}` of the semi-infinite problem. -/
@[expose, nolint defsWithUnderscore]
def feasibleSet {H T : Type*} (Ω : Set H) (g : T → H → ℝ) : Set H :=
  {x ∈ Ω | ∀ t : T, g t x ≤ 0}

/-- Definitional unfolding of `Papers.arxiv_2201_09000.feasibleSet`. -/
theorem feasibleSet_def {H T : Type*} (Ω : Set H) (g : T → H → ℝ) :
    feasibleSet Ω g = {x ∈ Ω | ∀ t : T, g t x ≤ 0} := rfl

@[simp, grind =]
theorem mem_feasibleSet_iff {H T : Type*} {Ω : Set H} {g : T → H → ℝ} {x : H} :
    x ∈ feasibleSet Ω g ↔ x ∈ Ω ∧ ∀ t : T, g t x ≤ 0 := Iff.rfl

/-- The feasible set `feasibleSet Ω g` is closed whenever `Ω` is closed and each `g t` is
continuous. -/
theorem isClosed_feasibleSet {H T : Type*} [TopologicalSpace H] {Ω : Set H} {g : T → H → ℝ}
    (hΩ : IsClosed Ω) (hg : ∀ t, Continuous (g t)) : IsClosed (feasibleSet Ω g) := by
  have heq : feasibleSet Ω g = Ω ∩ ⋂ t : T, (g t) ⁻¹' Set.Iic 0 := by
    ext x; simp [mem_feasibleSet_iff]
  rw [heq]
  exact hΩ.inter (isClosed_iInter fun t ↦ isClosed_Iic.preimage (hg t))

/-- Active constraint multiplier cone `A(xBar) = {μ : T →₀ ℝ≥0 | ∀ t, μ t * g t xBar = 0}`. -/
@[expose, nolint defsWithUnderscore]
def activeMultipliers {H T : Type*} (g : T → H → ℝ) (xBar : H) : Set (T →₀ ℝ≥0) :=
  {μ | ∀ t : T, (μ t : ℝ) * g t xBar = 0}

/-- Definitional unfolding of `Papers.arxiv_2201_09000.activeMultipliers`. -/
theorem activeMultipliers_def {H T : Type*} (g : T → H → ℝ) (xBar : H) :
    activeMultipliers g xBar = {μ | ∀ t : T, (μ t : ℝ) * g t xBar = 0} := rfl

@[simp, grind =]
theorem mem_activeMultipliers_iff {H T : Type*} {g : T → H → ℝ} {xBar : H} {μ : T →₀ ℝ≥0} :
    μ ∈ activeMultipliers g xBar ↔ ∀ t : T, (μ t : ℝ) * g t xBar = 0 := Iff.rfl

/-- The zero multiplier belongs to `activeMultipliers g xBar`. -/
theorem zero_mem_activeMultipliers {H T : Type*} (g : T → H → ℝ) (xBar : H) :
    (0 : T →₀ ℝ≥0) ∈ activeMultipliers g xBar := by
  simp [activeMultipliers_def]

variable {H ι T : Type*} [NormedAddCommGroup H]

/-- Type-1 `ε`-quasi Pareto solution (`ε-S_1^q`): `xBar ∈ F` and there is no `x ∈ F` with
`f(x) ⪯_{LU} f(xBar) - ε * ‖x - xBar‖`. -/
@[nolint defsWithUnderscore]
def IsType1QuasiPareto (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ) (Ω : Set H)
    (ε : ι → NonemptyInterval ℝ) (xBar : H) : Prop :=
  xBar ∈ feasibleSet Ω g ∧ ¬ ∃ x ∈ feasibleSet Ω g,
    VectorIntervalPreceq (fun i ↦ f i x) (fun i ↦ f i xBar - intervalSMul ‖x - xBar‖ (ε i))

/-- Definitional unfolding of `Papers.arxiv_2201_09000.IsType1QuasiPareto`. -/
theorem isType1QuasiPareto_def (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ) (Ω : Set H)
    (ε : ι → NonemptyInterval ℝ) (xBar : H) :
    IsType1QuasiPareto f g Ω ε xBar ↔ xBar ∈ feasibleSet Ω g ∧ ¬ ∃ x ∈ feasibleSet Ω g,
      VectorIntervalPreceq (fun i ↦ f i x) (fun i ↦ f i xBar - intervalSMul ‖x - xBar‖ (ε i)) :=
  Iff.rfl

/-- Type-2 `ε`-quasi Pareto solution (`ε-S_2^q`): `xBar ∈ F` and there is no `x ∈ F` with
`∀ i, f_i(x) ≤_{LU} f_i(xBar) - ε_i * ‖x - xBar‖` and `∃ k, f_k(x) <^s_{LU} f_k(xBar) - ...`. -/
@[nolint defsWithUnderscore]
def IsType2QuasiPareto (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ) (Ω : Set H)
    (ε : ι → NonemptyInterval ℝ) (xBar : H) : Prop :=
  xBar ∈ feasibleSet Ω g ∧ ¬ ∃ x ∈ feasibleSet Ω g,
    (∀ i, IntervalLE (f i x) (f i xBar - intervalSMul ‖x - xBar‖ (ε i))) ∧
      ∃ k, IntervalStrictLt (f k x) (f k xBar - intervalSMul ‖x - xBar‖ (ε k))

/-- Definitional unfolding of `Papers.arxiv_2201_09000.IsType2QuasiPareto`. -/
theorem isType2QuasiPareto_def (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ) (Ω : Set H)
    (ε : ι → NonemptyInterval ℝ) (xBar : H) :
    IsType2QuasiPareto f g Ω ε xBar ↔ xBar ∈ feasibleSet Ω g ∧ ¬ ∃ x ∈ feasibleSet Ω g,
      (∀ i, IntervalLE (f i x) (f i xBar - intervalSMul ‖x - xBar‖ (ε i))) ∧
        ∃ k, IntervalStrictLt (f k x) (f k xBar - intervalSMul ‖x - xBar‖ (ε k)) :=
  Iff.rfl

/-- Type-1 `ε`-quasi-weakly Pareto solution (`ε-S_1^{qw}`): `xBar ∈ F` and there is no `x ∈ F`
with `∀ i, f_i(x) <_{LU} f_i(xBar) - ε_i * ‖x - xBar‖`. -/
@[nolint defsWithUnderscore]
def IsType1QuasiWeakPareto (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ) (Ω : Set H)
    (ε : ι → NonemptyInterval ℝ) (xBar : H) : Prop :=
  xBar ∈ feasibleSet Ω g ∧ ¬ ∃ x ∈ feasibleSet Ω g,
    ∀ i, IntervalLt (f i x) (f i xBar - intervalSMul ‖x - xBar‖ (ε i))

/-- Definitional unfolding of `Papers.arxiv_2201_09000.IsType1QuasiWeakPareto`. -/
theorem isType1QuasiWeakPareto_def (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ) (Ω : Set H)
    (ε : ι → NonemptyInterval ℝ) (xBar : H) :
    IsType1QuasiWeakPareto f g Ω ε xBar ↔ xBar ∈ feasibleSet Ω g ∧ ¬ ∃ x ∈ feasibleSet Ω g,
      ∀ i, IntervalLt (f i x) (f i xBar - intervalSMul ‖x - xBar‖ (ε i)) :=
  Iff.rfl

/-- Type-2 `ε`-quasi-weakly Pareto solution (`ε-S_2^{qw}`): `xBar ∈ F` and there is no `x ∈ F`
with `f(x) ≺^s_{LU} f(xBar) - ε * ‖x - xBar‖`. -/
@[nolint defsWithUnderscore]
def IsType2QuasiWeakPareto (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ) (Ω : Set H)
    (ε : ι → NonemptyInterval ℝ) (xBar : H) : Prop :=
  xBar ∈ feasibleSet Ω g ∧ ¬ ∃ x ∈ feasibleSet Ω g,
    VectorIntervalStrict (fun i ↦ f i x) (fun i ↦ f i xBar - intervalSMul ‖x - xBar‖ (ε i))

/-- Definitional unfolding of `Papers.arxiv_2201_09000.IsType2QuasiWeakPareto`. -/
theorem isType2QuasiWeakPareto_def (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ) (Ω : Set H)
    (ε : ι → NonemptyInterval ℝ) (xBar : H) :
    IsType2QuasiWeakPareto f g Ω ε xBar ↔ xBar ∈ feasibleSet Ω g ∧ ¬ ∃ x ∈ feasibleSet Ω g,
      VectorIntervalStrict (fun i ↦ f i x) (fun i ↦ f i xBar - intervalSMul ‖x - xBar‖ (ε i)) :=
  Iff.rfl

/-- Inclusion `ε-S_1^q ⊆ ε-S_2^q`. -/
theorem IsType1QuasiPareto.isType2QuasiPareto {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ}
    {Ω : Set H} {ε : ι → NonemptyInterval ℝ} {xBar : H}
    (h : IsType1QuasiPareto f g Ω ε xBar) : IsType2QuasiPareto f g Ω ε xBar :=
  ⟨h.1, fun ⟨x, hx, hle, k, hk⟩ ↦ h.2 ⟨x, hx, hle, k, hk.intervalLt⟩⟩

/-- Inclusion `ε-S_2^q ⊆ ε-S_2^{qw}` when `ι` is nonempty. -/
theorem IsType2QuasiPareto.isType2QuasiWeakPareto [Nonempty ι] {f : ι → H → NonemptyInterval ℝ}
    {g : T → H → ℝ} {Ω : Set H} {ε : ι → NonemptyInterval ℝ} {xBar : H}
    (h : IsType2QuasiPareto f g Ω ε xBar) : IsType2QuasiWeakPareto f g Ω ε xBar :=
  ⟨h.1, fun ⟨x, hx, hlt⟩ ↦
    h.2 ⟨x, hx, fun i ↦ (hlt i).intervalLt.intervalLE, Classical.arbitrary ι,
      hlt (Classical.arbitrary ι)⟩⟩

/-- Inclusion `ε-S_1^q ⊆ ε-S_1^{qw}` when `ι` is nonempty. -/
theorem IsType1QuasiPareto.isType1QuasiWeakPareto [Nonempty ι] {f : ι → H → NonemptyInterval ℝ}
    {g : T → H → ℝ} {Ω : Set H} {ε : ι → NonemptyInterval ℝ} {xBar : H}
    (h : IsType1QuasiPareto f g Ω ε xBar) : IsType1QuasiWeakPareto f g Ω ε xBar :=
  ⟨h.1, fun ⟨x, hx, hlt⟩ ↦
    h.2 ⟨x, hx, fun i ↦ (hlt i).intervalLE, Classical.arbitrary ι, hlt (Classical.arbitrary ι)⟩⟩

/-- Inclusion `ε-S_1^{qw} ⊆ ε-S_2^{qw}`. -/
theorem IsType1QuasiWeakPareto.isType2QuasiWeakPareto {f : ι → H → NonemptyInterval ℝ}
    {g : T → H → ℝ} {Ω : Set H} {ε : ι → NonemptyInterval ℝ} {xBar : H}
    (h : IsType1QuasiWeakPareto f g Ω ε xBar) : IsType2QuasiWeakPareto f g Ω ε xBar :=
  ⟨h.1, fun ⟨x, hx, hlt⟩ ↦ h.2 ⟨x, hx, fun i ↦ (hlt i).intervalLt⟩⟩

/-- Exact (`ε = 0`) specialization for type-1 quasi Pareto optimality. -/
theorem isType1QuasiPareto_zero_iff {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ}
    {Ω : Set H} {xBar : H} :
    IsType1QuasiPareto f g Ω (fun _ ↦ 0) xBar ↔
      xBar ∈ feasibleSet Ω g ∧ ¬ ∃ x ∈ feasibleSet Ω g,
        VectorIntervalPreceq (fun i ↦ f i x) (fun i ↦ f i xBar) := by
  simp [isType1QuasiPareto_def]

/-- Exact (`ε = 0`) specialization for type-2 quasi-weakly Pareto optimality. -/
theorem isType2QuasiWeakPareto_zero_iff {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ}
    {Ω : Set H} {xBar : H} :
    IsType2QuasiWeakPareto f g Ω (fun _ ↦ 0) xBar ↔
      xBar ∈ feasibleSet Ω g ∧ ¬ ∃ x ∈ feasibleSet Ω g,
        VectorIntervalStrict (fun i ↦ f i x) (fun i ↦ f i xBar) := by
  simp [isType2QuasiWeakPareto_def]

end ProblemAndSolutions

/-! ### Limiting Constraint Qualification and KKT Optimality Condition -/

section KKTAndLCQ

variable {H ι T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Conic limiting subdifferential sum `∑_{t ∈ supp(μ)} μ_t • ∂g_t(xBar)` for finitely supported
nonnegative multipliers `μ : T →₀ ℝ≥0`. -/
@[expose, nolint defsWithUnderscore]
def subdiffConicSum (g : T → H → ℝ) (xBar : H) (μ : T →₀ ℝ≥0) : Set H :=
  ∑ t ∈ μ.support,
    (μ t : ℝ) • VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g t z : EReal)) xBar

/-- Definitional unfolding of `Papers.arxiv_2201_09000.subdiffConicSum`. -/
theorem subdiffConicSum_def (g : T → H → ℝ) (xBar : H) (μ : T →₀ ℝ≥0) :
    subdiffConicSum g xBar μ =
      ∑ t ∈ μ.support,
        (μ t : ℝ) • VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g t z : EReal)) xBar := rfl

private lemma mem_finset_sum_set {α E : Type*} [AddCommMonoid E] (s : Finset α)
    (A : α → Set E) (w : E) :
    w ∈ ∑ a ∈ s, A a ↔ ∃ d : α → E, (∀ a ∈ s, d a ∈ A a) ∧ w = ∑ a ∈ s, d a := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty =>
    rw [Finset.sum_empty, Set.mem_zero]
    simp only [Finset.sum_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
      true_and, exists_const]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Set.mem_add]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨d, hd, rfl⟩ := (ih y).1 hy
      refine ⟨fun b ↦ if b = a then x else d b, fun b hb ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.1 hb with rfl | hb'
        · simpa using hx
        · have hba : b ≠ a := fun h ↦ ha (h ▸ hb')
          simp [hba, hd b hb']
      · rw [Finset.sum_insert ha]
        simp only [↓reduceIte]
        congr 1
        exact Finset.sum_congr rfl fun b hb ↦ by
          have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
          simp [hba]
    · rintro ⟨d, hd, rfl⟩
      refine ⟨d a, hd a (Finset.mem_insert_self a s), ∑ b ∈ s, d b,
        (ih _).2 ⟨d, fun b hb ↦ hd b (Finset.mem_insert_of_mem hb), rfl⟩,
        (Finset.sum_insert ha).symm⟩

/-- Elementwise characterization of `subdiffConicSum` over `μ.support`. -/
theorem mem_subdiffConicSum_iff {g : T → H → ℝ} {xBar : H} {μ : T →₀ ℝ≥0} {w : H} :
    w ∈ subdiffConicSum g xBar μ ↔
      ∃ d : T → H,
        (∀ t ∈ μ.support,
          d t ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g t z : EReal)) xBar) ∧
        w = ∑ t ∈ μ.support, (μ t : ℝ) • d t := by
  classical
  rw [subdiffConicSum_def, mem_finset_sum_set]
  constructor
  · rintro ⟨v, hv, rfl⟩
    choose d hd hveq using fun t : μ.support ↦ Set.mem_smul_set.1 (hv t.1 t.2)
    refine ⟨fun t ↦ if ht : t ∈ μ.support then d ⟨t, ht⟩ else 0, fun t ht ↦ ?_, ?_⟩
    · dsimp only
      split_ifs
      exact hd ⟨t, ht⟩
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      dsimp only
      split_ifs
      exact (hveq ⟨t, ht⟩).symm
  · rintro ⟨d, hd, rfl⟩
    exact ⟨fun t ↦ (μ t : ℝ) • d t, fun t ht ↦ Set.smul_mem_smul_set (hd t ht), rfl⟩

/-- Limiting constraint qualification `(LCQ)` at `xBar`:
`N(xBar; F) ⊆ ⋃_{μ ∈ A(xBar)} ∑_{t ∈ supp(μ)} μ_t ∂g_t(xBar) + N(xBar; Ω)`. -/
@[nolint defsWithUnderscore]
def IsLimitingCQAt (g : T → H → ℝ) (Ω : Set H) (xBar : H) : Prop :=
  VariationalAnalysis.innerLimitingNormalCone (feasibleSet Ω g) xBar ⊆
    (⋃ μ ∈ activeMultipliers g xBar, subdiffConicSum g xBar μ) +
      VariationalAnalysis.innerLimitingNormalCone Ω xBar

/-- Definitional unfolding of `Papers.arxiv_2201_09000.IsLimitingCQAt`. -/
theorem isLimitingCQAt_def (g : T → H → ℝ) (Ω : Set H) (xBar : H) :
    IsLimitingCQAt g Ω xBar ↔
      VariationalAnalysis.innerLimitingNormalCone (feasibleSet Ω g) xBar ⊆
        (⋃ μ ∈ activeMultipliers g xBar, subdiffConicSum g xBar μ) +
          VariationalAnalysis.innerLimitingNormalCone Ω xBar := Iff.rfl

/-- Approximate KKT optimality multiplier condition at `xBar` for objective `f`, constraints `g`,
constraint set `Ω`, tolerance intervals `ε`, weights `(lamL, lamU)`, and multiplier `μ`. -/
@[nolint defsWithUnderscore]
def IsKKTMultiplierAt [Fintype ι] (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ)
    (Ω : Set H) (ε : ι → NonemptyInterval ℝ) (xBar : H)
    (lamL lamU : ι → ℝ) (μ : T →₀ ℝ≥0) : Prop :=
  (∀ i, 0 ≤ lamL i) ∧ (∀ i, 0 ≤ lamU i) ∧ (∑ i, (lamL i + lamU i) = 1) ∧
    μ ∈ activeMultipliers g xBar ∧
    (0 : H) ∈
      (∑ i,
        (lamL i • VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).fst : EReal)) xBar +
         lamU i • VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).snd : EReal)) xBar)) +
      subdiffConicSum g xBar μ +
      (∑ i, (lamL i * (ε i).snd + lamU i * (ε i).fst)) • Metric.closedBall (0 : H) 1 +
      VariationalAnalysis.innerLimitingNormalCone Ω xBar

/-- Definitional unfolding of `Papers.arxiv_2201_09000.IsKKTMultiplierAt`. -/
theorem isKKTMultiplierAt_def [Fintype ι] (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ)
    (Ω : Set H) (ε : ι → NonemptyInterval ℝ) (xBar : H)
    (lamL lamU : ι → ℝ) (μ : T →₀ ℝ≥0) :
    IsKKTMultiplierAt f g Ω ε xBar lamL lamU μ ↔
      (∀ i, 0 ≤ lamL i) ∧ (∀ i, 0 ≤ lamU i) ∧ (∑ i, (lamL i + lamU i) = 1) ∧
      μ ∈ activeMultipliers g xBar ∧
      (0 : H) ∈
        (∑ i,
          (lamL i •
            VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).fst : EReal)) xBar +
           lamU i •
            VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).snd : EReal)) xBar)) +
        subdiffConicSum g xBar μ +
        (∑ i, (lamL i * (ε i).snd + lamU i * (ε i).fst)) • Metric.closedBall (0 : H) 1 +
        VariationalAnalysis.innerLimitingNormalCone Ω xBar := Iff.rfl

/-- Elementwise subgradient expansion of `IsKKTMultiplierAt` when every constraint `g t` is locally
Lipschitz at `xBar` (so every `∂g_t(xBar)` is nonempty even for inactive constraints). -/
theorem isKKTMultiplierAt_iff_exists [FiniteDimensional ℝ H] [Fintype ι]
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H} {ε : ι → NonemptyInterval ℝ}
    {xBar : H} {lamL lamU : ι → ℝ} {μ : T →₀ ℝ≥0}
    (hg : ∀ t, VariationalAnalysis.IsLocallyLipschitzAt (g t) xBar) :
    IsKKTMultiplierAt f g Ω ε xBar lamL lamU μ ↔
      (∀ i, 0 ≤ lamL i) ∧ (∀ i, 0 ≤ lamU i) ∧ (∑ i, (lamL i + lamU i) = 1) ∧
      μ ∈ activeMultipliers g xBar ∧
      ∃ (zL zU : ι → H) (xStar : T → H) (bStar ωStar : H),
        (∀ i, zL i ∈
          VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).fst : EReal)) xBar) ∧
        (∀ i, zU i ∈
          VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).snd : EReal)) xBar) ∧
        (∀ t, xStar t ∈
          VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g t z : EReal)) xBar) ∧
        bStar ∈ Metric.closedBall (0 : H) 1 ∧
        ωStar ∈ VariationalAnalysis.innerLimitingNormalCone Ω xBar ∧
        (∑ i, (lamL i • zL i + lamU i • zU i)) + (∑ t ∈ μ.support, (μ t : ℝ) • xStar t) +
          (∑ i, (lamL i * (ε i).snd + lamU i * (ε i).fst)) • bStar + ωStar = 0 := by
  classical
  rw [isKKTMultiplierAt_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  constructor
  · intro h0
    rcases Set.mem_add.1 h0 with ⟨v₁₂₃, hv₁₂₃, ωStar, hω, hsum0⟩
    rcases Set.mem_add.1 hv₁₂₃ with ⟨v₁₂, hv₁₂, v₃, hv₃, rfl⟩
    rcases Set.mem_add.1 hv₁₂ with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    obtain ⟨dsum, hdsum, rfl⟩ := (mem_finset_sum_set Finset.univ _ v₁).1 hv₁
    have hex_i : ∀ i : ι, ∃ zLi zUi : H,
        zLi ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).fst : EReal)) xBar ∧
        zUi ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).snd : EReal)) xBar ∧
        dsum i = lamL i • zLi + lamU i • zUi := fun i ↦ by
      rcases Set.mem_add.1 (hdsum i (Finset.mem_univ i)) with ⟨pL, hpL, pU, hpU, hpEq⟩
      obtain ⟨zLi, hzLi, rfl⟩ := Set.mem_smul_set.1 hpL
      obtain ⟨zUi, hzUi, rfl⟩ := Set.mem_smul_set.1 hpU
      exact ⟨zLi, zUi, hzLi, hzUi, hpEq.symm⟩
    choose zL zU hzL hzU hd_eq using hex_i
    obtain ⟨xStar₀, hxStar₀, rfl⟩ := mem_subdiffConicSum_iff.1 hv₂
    have hex_t : ∀ t : T, ∃ xt : H,
        xt ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g t z : EReal)) xBar := fun t ↦
      VariationalAnalysis.nonempty_innerLimitingSubdiff_of_isLocallyLipschitzAt (hg t)
    let xStar : T → H := fun t ↦ if t ∈ μ.support then xStar₀ t else (hex_t t).choose
    have hxStar : ∀ t, xStar t ∈
        VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g t z : EReal)) xBar := fun t ↦ by
      dsimp [xStar]
      split_ifs with ht
      · exact hxStar₀ t ht
      · exact (hex_t t).choose_spec
    obtain ⟨bStar, hbStar, rfl⟩ := Set.mem_smul_set.1 hv₃
    refine ⟨zL, zU, xStar, bStar, ωStar, hzL, hzU, hxStar, hbStar, hω, ?_⟩
    rw [Finset.sum_congr rfl fun i _ ↦ hd_eq i] at hsum0
    have hx_sum : ∑ t ∈ μ.support, (μ t : ℝ) • xStar t =
        ∑ t ∈ μ.support, (μ t : ℝ) • xStar₀ t :=
      Finset.sum_congr rfl fun t ht ↦ by dsimp [xStar]; split_ifs; rfl
    rw [hx_sum]; exact hsum0
  · rintro ⟨zL, zU, xStar, bStar, ωStar, hzL, hzU, hxStar, hbStar, hω, hsum0⟩
    refine Set.mem_add.2 ⟨(∑ i, (lamL i • zL i + lamU i • zU i)) +
        (∑ t ∈ μ.support, (μ t : ℝ) • xStar t) +
        (∑ i, (lamL i * (ε i).snd + lamU i * (ε i).fst)) • bStar,
      Set.add_mem_add (Set.add_mem_add ?_ ?_) (Set.smul_mem_smul_set hbStar), ωStar, hω,
      hsum0⟩
    · refine (mem_finset_sum_set Finset.univ _ _).2 ⟨fun i ↦ lamL i • zL i + lamU i • zU i,
        fun i _ ↦ Set.add_mem_add (Set.smul_mem_smul_set (hzL i))
          (Set.smul_mem_smul_set (hzU i)), rfl⟩
    · exact mem_subdiffConicSum_iff.2 ⟨xStar, fun t _ ↦ hxStar t, rfl⟩

end KKTAndLCQ

/-! ### Generalized Convexity and Approximate Pseudo-Quasi Generalized Convexity -/

section GeneralizedConvexity

variable {H ι T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Generalized convexity of `(f, g)` on `Ω` at `xBar`: for every `x ∈ Ω` and any limiting
subgradients `zL_i ∈ ∂f_i^L(xBar)`, `zU_i ∈ ∂f_i^U(xBar)`, `xStar_t ∈ ∂g_t(xBar)`, there exists
`ν ∈ [N(xBar; Ω)]^∘` bounding function increments from below and satisfying `‖ν‖ ≤ ‖x - xBar‖` via
`∀ bStar ∈ closedBall 0 1, ⟪bStar, ν⟫_ℝ ≤ ‖x - xBar‖`. -/
@[nolint defsWithUnderscore]
def IsGeneralizedConvexAt (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ) (Ω : Set H)
    (xBar : H) : Prop :=
  ∀ x ∈ Ω, ∀ (zL zU : ι → H) (xStar : T → H),
    (∀ i, zL i ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).fst : EReal)) xBar) →
    (∀ i, zU i ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).snd : EReal)) xBar) →
    (∀ t, xStar t ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g t z : EReal)) xBar) →
    ∃ ν ∈ Metric.polarCone (VariationalAnalysis.innerLimitingNormalCone Ω xBar),
      (∀ i, (⟪zL i, ν⟫_ℝ) ≤ (f i x).fst - (f i xBar).fst) ∧
      (∀ i, (⟪zU i, ν⟫_ℝ) ≤ (f i x).snd - (f i xBar).snd) ∧
      (∀ t, (⟪xStar t, ν⟫_ℝ) ≤ g t x - g t xBar) ∧
      (∀ bStar ∈ Metric.closedBall (0 : H) 1, (⟪bStar, ν⟫_ℝ) ≤ ‖x - xBar‖)

/-- Definitional unfolding of `Papers.arxiv_2201_09000.IsGeneralizedConvexAt`. -/
theorem isGeneralizedConvexAt_def (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ) (Ω : Set H)
    (xBar : H) :
    IsGeneralizedConvexAt f g Ω xBar ↔
      ∀ x ∈ Ω, ∀ (zL zU : ι → H) (xStar : T → H),
        (∀ i, zL i ∈
          VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).fst : EReal)) xBar) →
        (∀ i, zU i ∈
          VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).snd : EReal)) xBar) →
        (∀ t, xStar t ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g t z : EReal)) xBar) →
        ∃ ν ∈ Metric.polarCone (VariationalAnalysis.innerLimitingNormalCone Ω xBar),
          (∀ i, (⟪zL i, ν⟫_ℝ) ≤ (f i x).fst - (f i xBar).fst) ∧
          (∀ i, (⟪zU i, ν⟫_ℝ) ≤ (f i x).snd - (f i xBar).snd) ∧
          (∀ t, (⟪xStar t, ν⟫_ℝ) ≤ g t x - g t xBar) ∧
          (∀ bStar ∈ Metric.closedBall (0 : H) 1, (⟪bStar, ν⟫_ℝ) ≤ ‖x - xBar‖) := Iff.rfl

/-- Strict generalized convexity of `(f, g)` on `Ω` at `xBar`. -/
@[nolint defsWithUnderscore]
def IsStrictlyGeneralizedConvexAt (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ) (Ω : Set H)
    (xBar : H) : Prop :=
  ∀ x ∈ Ω \ {xBar}, ∀ (zL zU : ι → H) (xStar : T → H),
    (∀ i, zL i ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).fst : EReal)) xBar) →
    (∀ i, zU i ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).snd : EReal)) xBar) →
    (∀ t, xStar t ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g t z : EReal)) xBar) →
    ∃ ν ∈ Metric.polarCone (VariationalAnalysis.innerLimitingNormalCone Ω xBar),
      (∀ i, (⟪zL i, ν⟫_ℝ) < (f i x).fst - (f i xBar).fst) ∧
      (∀ i, (⟪zU i, ν⟫_ℝ) < (f i x).snd - (f i xBar).snd) ∧
      (∀ t, (⟪xStar t, ν⟫_ℝ) ≤ g t x - g t xBar) ∧
      (∀ bStar ∈ Metric.closedBall (0 : H) 1, (⟪bStar, ν⟫_ℝ) ≤ ‖x - xBar‖)

/-- Definitional unfolding of `Papers.arxiv_2201_09000.IsStrictlyGeneralizedConvexAt`. -/
theorem isStrictlyGeneralizedConvexAt_def (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ)
    (Ω : Set H) (xBar : H) :
    IsStrictlyGeneralizedConvexAt f g Ω xBar ↔
      ∀ x ∈ Ω \ {xBar}, ∀ (zL zU : ι → H) (xStar : T → H),
        (∀ i, zL i ∈
          VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).fst : EReal)) xBar) →
        (∀ i, zU i ∈
          VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).snd : EReal)) xBar) →
        (∀ t, xStar t ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g t z : EReal)) xBar) →
        ∃ ν ∈ Metric.polarCone (VariationalAnalysis.innerLimitingNormalCone Ω xBar),
          (∀ i, (⟪zL i, ν⟫_ℝ) < (f i x).fst - (f i xBar).fst) ∧
          (∀ i, (⟪zU i, ν⟫_ℝ) < (f i x).snd - (f i xBar).snd) ∧
          (∀ t, (⟪xStar t, ν⟫_ℝ) ≤ g t x - g t xBar) ∧
          (∀ bStar ∈ Metric.closedBall (0 : H) 1, (⟪bStar, ν⟫_ℝ) ≤ ‖x - xBar‖) := Iff.rfl

/-- `ε`-pseudo-quasi generalized convexity of `(f, g)` on `Ω` at `xBar`. -/
@[nolint defsWithUnderscore]
def IsEpsPseudoQuasiGenConvexAt (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ) (Ω : Set H)
    (ε : ι → NonemptyInterval ℝ) (xBar : H) : Prop :=
  ∀ x ∈ Ω, ∀ (zL zU : ι → H) (xStar : T → H),
    (∀ i, zL i ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).fst : EReal)) xBar) →
    (∀ i, zU i ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).snd : EReal)) xBar) →
    (∀ t, xStar t ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g t z : EReal)) xBar) →
    ∃ ν ∈ Metric.polarCone (VariationalAnalysis.innerLimitingNormalCone Ω xBar),
      (∀ i, 0 ≤ (⟪zL i, ν⟫_ℝ) + (ε i).snd * ‖x - xBar‖ →
        (f i xBar).fst - (ε i).snd * ‖x - xBar‖ ≤ (f i x).fst) ∧
      (∀ i, 0 ≤ (⟪zU i, ν⟫_ℝ) + (ε i).fst * ‖x - xBar‖ →
        (f i xBar).snd - (ε i).fst * ‖x - xBar‖ ≤ (f i x).snd) ∧
      (∀ t, g t x ≤ g t xBar → (⟪xStar t, ν⟫_ℝ) ≤ 0) ∧
      (∀ bStar ∈ Metric.closedBall (0 : H) 1, (⟪bStar, ν⟫_ℝ) ≤ ‖x - xBar‖)

/-- Definitional unfolding of `Papers.arxiv_2201_09000.IsEpsPseudoQuasiGenConvexAt`. -/
theorem isEpsPseudoQuasiGenConvexAt_def (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ)
    (Ω : Set H) (ε : ι → NonemptyInterval ℝ) (xBar : H) :
    IsEpsPseudoQuasiGenConvexAt f g Ω ε xBar ↔
      ∀ x ∈ Ω, ∀ (zL zU : ι → H) (xStar : T → H),
        (∀ i, zL i ∈
          VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).fst : EReal)) xBar) →
        (∀ i, zU i ∈
          VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).snd : EReal)) xBar) →
        (∀ t, xStar t ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g t z : EReal)) xBar) →
        ∃ ν ∈ Metric.polarCone (VariationalAnalysis.innerLimitingNormalCone Ω xBar),
          (∀ i, 0 ≤ (⟪zL i, ν⟫_ℝ) + (ε i).snd * ‖x - xBar‖ →
            (f i xBar).fst - (ε i).snd * ‖x - xBar‖ ≤ (f i x).fst) ∧
          (∀ i, 0 ≤ (⟪zU i, ν⟫_ℝ) + (ε i).fst * ‖x - xBar‖ →
            (f i xBar).snd - (ε i).fst * ‖x - xBar‖ ≤ (f i x).snd) ∧
          (∀ t, g t x ≤ g t xBar → (⟪xStar t, ν⟫_ℝ) ≤ 0) ∧
          (∀ bStar ∈ Metric.closedBall (0 : H) 1, (⟪bStar, ν⟫_ℝ) ≤ ‖x - xBar‖) := Iff.rfl

/-- Strict `ε`-pseudo-quasi generalized convexity of `(f, g)` on `Ω` at `xBar`. -/
@[nolint defsWithUnderscore]
def IsStrictlyEpsPseudoQuasiGenConvexAt (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ)
    (Ω : Set H) (ε : ι → NonemptyInterval ℝ) (xBar : H) : Prop :=
  ∀ x ∈ Ω \ {xBar}, ∀ (zL zU : ι → H) (xStar : T → H),
    (∀ i, zL i ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).fst : EReal)) xBar) →
    (∀ i, zU i ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).snd : EReal)) xBar) →
    (∀ t, xStar t ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g t z : EReal)) xBar) →
    ∃ ν ∈ Metric.polarCone (VariationalAnalysis.innerLimitingNormalCone Ω xBar),
      (∀ i, 0 ≤ (⟪zL i, ν⟫_ℝ) + (ε i).snd * ‖x - xBar‖ →
        (f i xBar).fst - (ε i).snd * ‖x - xBar‖ < (f i x).fst) ∧
      (∀ i, 0 ≤ (⟪zU i, ν⟫_ℝ) + (ε i).fst * ‖x - xBar‖ →
        (f i xBar).snd - (ε i).fst * ‖x - xBar‖ < (f i x).snd) ∧
      (∀ t, g t x ≤ g t xBar → (⟪xStar t, ν⟫_ℝ) ≤ 0) ∧
      (∀ bStar ∈ Metric.closedBall (0 : H) 1, (⟪bStar, ν⟫_ℝ) ≤ ‖x - xBar‖)

/-- Definitional unfolding of `Papers.arxiv_2201_09000.IsStrictlyEpsPseudoQuasiGenConvexAt`. -/
theorem isStrictlyEpsPseudoQuasiGenConvexAt_def (f : ι → H → NonemptyInterval ℝ)
    (g : T → H → ℝ) (Ω : Set H) (ε : ι → NonemptyInterval ℝ) (xBar : H) :
    IsStrictlyEpsPseudoQuasiGenConvexAt f g Ω ε xBar ↔
      ∀ x ∈ Ω \ {xBar}, ∀ (zL zU : ι → H) (xStar : T → H),
        (∀ i, zL i ∈
          VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).fst : EReal)) xBar) →
        (∀ i, zU i ∈
          VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).snd : EReal)) xBar) →
        (∀ t, xStar t ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g t z : EReal)) xBar) →
        ∃ ν ∈ Metric.polarCone (VariationalAnalysis.innerLimitingNormalCone Ω xBar),
          (∀ i, 0 ≤ (⟪zL i, ν⟫_ℝ) + (ε i).snd * ‖x - xBar‖ →
            (f i xBar).fst - (ε i).snd * ‖x - xBar‖ < (f i x).fst) ∧
          (∀ i, 0 ≤ (⟪zU i, ν⟫_ℝ) + (ε i).fst * ‖x - xBar‖ →
            (f i xBar).snd - (ε i).fst * ‖x - xBar‖ < (f i x).snd) ∧
          (∀ t, g t x ≤ g t xBar → (⟪xStar t, ν⟫_ℝ) ≤ 0) ∧
          (∀ bStar ∈ Metric.closedBall (0 : H) 1, (⟪bStar, ν⟫_ℝ) ≤ ‖x - xBar‖) := Iff.rfl

/-- Strong `ε`-pseudo-quasi generalized convexity of `(f, g)` on `Ω` at `xBar`: strengthens
`IsEpsPseudoQuasiGenConvexAt` by also requiring strict positivity `0 < ⟪z, ν⟫_ℝ + ε * ‖x - xBar‖`
to imply strict function improvement `(f i xBar) - ε * ‖x - xBar‖ < f i x`. This is the exact
hypothesis needed to guarantee type-1 `ε`-quasi Pareto optimality from KKT with strictly positive
multipliers. -/
@[nolint defsWithUnderscore]
def IsStrongEpsPseudoQuasiGenConvexAt (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ)
    (Ω : Set H) (ε : ι → NonemptyInterval ℝ) (xBar : H) : Prop :=
  ∀ x ∈ Ω, ∀ (zL zU : ι → H) (xStar : T → H),
    (∀ i, zL i ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).fst : EReal)) xBar) →
    (∀ i, zU i ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).snd : EReal)) xBar) →
    (∀ t, xStar t ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g t z : EReal)) xBar) →
    ∃ ν ∈ Metric.polarCone (VariationalAnalysis.innerLimitingNormalCone Ω xBar),
      (∀ i, 0 ≤ (⟪zL i, ν⟫_ℝ) + (ε i).snd * ‖x - xBar‖ →
        (f i xBar).fst - (ε i).snd * ‖x - xBar‖ ≤ (f i x).fst) ∧
      (∀ i, 0 < (⟪zL i, ν⟫_ℝ) + (ε i).snd * ‖x - xBar‖ →
        (f i xBar).fst - (ε i).snd * ‖x - xBar‖ < (f i x).fst) ∧
      (∀ i, 0 ≤ (⟪zU i, ν⟫_ℝ) + (ε i).fst * ‖x - xBar‖ →
        (f i xBar).snd - (ε i).fst * ‖x - xBar‖ ≤ (f i x).snd) ∧
      (∀ i, 0 < (⟪zU i, ν⟫_ℝ) + (ε i).fst * ‖x - xBar‖ →
        (f i xBar).snd - (ε i).fst * ‖x - xBar‖ < (f i x).snd) ∧
      (∀ t, g t x ≤ g t xBar → (⟪xStar t, ν⟫_ℝ) ≤ 0) ∧
      (∀ bStar ∈ Metric.closedBall (0 : H) 1, (⟪bStar, ν⟫_ℝ) ≤ ‖x - xBar‖)

/-- Definitional unfolding of `Papers.arxiv_2201_09000.IsStrongEpsPseudoQuasiGenConvexAt`. -/
theorem isStrongEpsPseudoQuasiGenConvexAt_def (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ)
    (Ω : Set H) (ε : ι → NonemptyInterval ℝ) (xBar : H) :
    IsStrongEpsPseudoQuasiGenConvexAt f g Ω ε xBar ↔
      ∀ x ∈ Ω, ∀ (zL zU : ι → H) (xStar : T → H),
        (∀ i, zL i ∈
          VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).fst : EReal)) xBar) →
        (∀ i, zU i ∈
          VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((f i z).snd : EReal)) xBar) →
        (∀ t, xStar t ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g t z : EReal)) xBar) →
        ∃ ν ∈ Metric.polarCone (VariationalAnalysis.innerLimitingNormalCone Ω xBar),
          (∀ i, 0 ≤ (⟪zL i, ν⟫_ℝ) + (ε i).snd * ‖x - xBar‖ →
            (f i xBar).fst - (ε i).snd * ‖x - xBar‖ ≤ (f i x).fst) ∧
          (∀ i, 0 < (⟪zL i, ν⟫_ℝ) + (ε i).snd * ‖x - xBar‖ →
            (f i xBar).fst - (ε i).snd * ‖x - xBar‖ < (f i x).fst) ∧
          (∀ i, 0 ≤ (⟪zU i, ν⟫_ℝ) + (ε i).fst * ‖x - xBar‖ →
            (f i xBar).snd - (ε i).fst * ‖x - xBar‖ ≤ (f i x).snd) ∧
          (∀ i, 0 < (⟪zU i, ν⟫_ℝ) + (ε i).fst * ‖x - xBar‖ →
            (f i xBar).snd - (ε i).fst * ‖x - xBar‖ < (f i x).snd) ∧
          (∀ t, g t x ≤ g t xBar → (⟪xStar t, ν⟫_ℝ) ≤ 0) ∧
          (∀ bStar ∈ Metric.closedBall (0 : H) 1, (⟪bStar, ν⟫_ℝ) ≤ ‖x - xBar‖) := Iff.rfl

/-- Generalized convexity implies `ε`-pseudo-quasi generalized convexity for every `ε`. -/
theorem IsGeneralizedConvexAt.isEpsPseudoQuasiGenConvexAt {f : ι → H → NonemptyInterval ℝ}
    {g : T → H → ℝ} {Ω : Set H} {xBar : H}
    (h : IsGeneralizedConvexAt f g Ω xBar) (ε : ι → NonemptyInterval ℝ) :
    IsEpsPseudoQuasiGenConvexAt f g Ω ε xBar := fun x hx zL zU xStar hzL hzU hxStar ↦ by
  obtain ⟨ν, hν, hL, hU, hg, hball⟩ := h x hx zL zU xStar hzL hzU hxStar
  exact ⟨ν, hν, fun i hi ↦ by linarith [hL i], fun i hi ↦ by linarith [hU i],
    fun t ht ↦ by linarith [hg t], hball⟩

/-- Generalized convexity implies strong `ε`-pseudo-quasi generalized convexity for every `ε`. -/
theorem IsGeneralizedConvexAt.isStrongEpsPseudoQuasiGenConvexAt
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H} {xBar : H}
    (h : IsGeneralizedConvexAt f g Ω xBar) (ε : ι → NonemptyInterval ℝ) :
    IsStrongEpsPseudoQuasiGenConvexAt f g Ω ε xBar := fun x hx zL zU xStar hzL hzU hxStar ↦ by
  obtain ⟨ν, hν, hL, hU, hg, hball⟩ := h x hx zL zU xStar hzL hzU hxStar
  exact ⟨ν, hν, fun i hi ↦ by linarith [hL i], fun i hi ↦ by linarith [hL i],
    fun i hi ↦ by linarith [hU i], fun i hi ↦ by linarith [hU i],
    fun t ht ↦ by linarith [hg t], hball⟩

/-- Strict generalized convexity implies strict `ε`-pseudo-quasi generalized convexity for
every `ε`. -/
theorem IsStrictlyGeneralizedConvexAt.isStrictlyEpsPseudoQuasiGenConvexAt
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H} {xBar : H}
    (h : IsStrictlyGeneralizedConvexAt f g Ω xBar) (ε : ι → NonemptyInterval ℝ) :
    IsStrictlyEpsPseudoQuasiGenConvexAt f g Ω ε xBar :=
  fun x hx zL zU xStar hzL hzU hxStar ↦ by
    obtain ⟨ν, hν, hL, hU, hg, hball⟩ := h x hx zL zU xStar hzL hzU hxStar
    exact ⟨ν, hν, fun i hi ↦ by linarith [hL i], fun i hi ↦ by linarith [hU i],
      fun t ht ↦ by linarith [hg t], hball⟩

/-- Strong `ε`-pseudo-quasi generalized convexity implies `ε`-pseudo-quasi generalized
convexity. -/
theorem IsStrongEpsPseudoQuasiGenConvexAt.isEpsPseudoQuasiGenConvexAt
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H} {ε : ι → NonemptyInterval ℝ}
    {xBar : H} (h : IsStrongEpsPseudoQuasiGenConvexAt f g Ω ε xBar) :
    IsEpsPseudoQuasiGenConvexAt f g Ω ε xBar := fun x hx zL zU xStar hzL hzU hxStar ↦ by
  obtain ⟨ν, hν, hL, _, hU, _, hg, hball⟩ := h x hx zL zU xStar hzL hzU hxStar
  exact ⟨ν, hν, hL, hU, hg, hball⟩

private lemma inner_sub_le_of_convexOn_mem_subdiff [FiniteDimensional ℝ H]
    {φ : H → ℝ} {xBar z x : H} (hconv : ConvexOn ℝ Set.univ φ)
    (hz : z ∈ VariationalAnalysis.innerLimitingSubdiff (fun y ↦ (φ y : EReal)) xBar) :
    ⟪z, x - xBar⟫_ℝ ≤ φ x - φ xBar := by
  rw [VariationalAnalysis.innerLimitingSubdiff_coe_eq_subdifferential_of_convexOn hconv,
    TauCeti.mem_subdifferential_iff] at hz
  have h1 := hz.2.2 x
  simp only [innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
  rw [real_inner_comm] at h1
  linarith

private lemma inner_sub_lt_of_strictConvexOn_mem_subdiff [FiniteDimensional ℝ H] {φ : H → ℝ}
    {xBar z x : H} (hne : x ≠ xBar) (hconv : StrictConvexOn ℝ Set.univ φ)
    (hz : z ∈ VariationalAnalysis.innerLimitingSubdiff (fun y ↦ (φ y : EReal)) xBar) :
    ⟪z, x - xBar⟫_ℝ < φ x - φ xBar := by
  have hmid :
      φ ((1 / 2 : ℝ) • xBar + (1 / 2 : ℝ) • x) < (1 / 2 : ℝ) * φ xBar + (1 / 2 : ℝ) * φ x :=
    hconv.2 (Set.mem_univ xBar) (Set.mem_univ x) hne.symm (by positivity) (by positivity)
      (by norm_num)
  have hlin := inner_sub_le_of_convexOn_mem_subdiff (x := (1 / 2 : ℝ) • xBar + (1 / 2 : ℝ) • x)
    hconv.convexOn hz
  have hdiff : (1 / 2 : ℝ) • xBar + (1 / 2 : ℝ) • x - xBar = (1 / 2 : ℝ) • (x - xBar) := by
    rw [smul_sub, sub_eq_add_neg, add_assoc]
    module
  rw [hdiff, real_inner_smul_right] at hlin
  linarith

private lemma sub_mem_polarCone_innerLimitingNormalCone_of_convex {Ω : Set H} {xBar x : H}
    (hΩ : Convex ℝ Ω) (hxBar : xBar ∈ Ω) (hx : x ∈ Ω) :
    x - xBar ∈ Metric.polarCone (VariationalAnalysis.innerLimitingNormalCone Ω xBar) := by
  rw [Metric.mem_polarCone_iff]
  intro ω hω
  rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff,
    VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex hΩ hxBar,
    VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hΩ hxBar] at hω
  have h1 := hω x hx
  simp only [innerSL_apply_apply] at h1
  rwa [real_inner_comm]

/-- Convexity yields generalized convexity on convex constraint sets `Ω` with `ν = x - xBar`. -/
theorem isGeneralizedConvexAt_of_convex [FiniteDimensional ℝ H]
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H} {xBar : H}
    (hΩ : Convex ℝ Ω) (hxBar : xBar ∈ Ω)
    (hfL : ∀ i, ConvexOn ℝ Set.univ fun x ↦ (f i x).fst)
    (hfU : ∀ i, ConvexOn ℝ Set.univ fun x ↦ (f i x).snd)
    (hg : ∀ t, ConvexOn ℝ Set.univ (g t)) :
    IsGeneralizedConvexAt f g Ω xBar := fun x hx zL zU xStar hzL hzU hxStar ↦
  ⟨x - xBar, sub_mem_polarCone_innerLimitingNormalCone_of_convex hΩ hxBar hx,
    fun i ↦ inner_sub_le_of_convexOn_mem_subdiff (hfL i) (hzL i),
    fun i ↦ inner_sub_le_of_convexOn_mem_subdiff (hfU i) (hzU i),
    fun t ↦ inner_sub_le_of_convexOn_mem_subdiff (hg t) (hxStar t),
    fun bStar hbStar ↦ (real_inner_le_norm bStar (x - xBar)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (by simpa [Metric.mem_closedBall] using hbStar))⟩

/-- Strict convexity of the interval objective components and convexity of the constraints yield
strict generalized convexity on convex constraint sets `Ω` with `ν = x - xBar`. -/
theorem isStrictlyGeneralizedConvexAt_of_strictConvex [FiniteDimensional ℝ H]
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H} {xBar : H}
    (hΩ : Convex ℝ Ω) (hxBar : xBar ∈ Ω)
    (hfL : ∀ i, StrictConvexOn ℝ Set.univ fun x ↦ (f i x).fst)
    (hfU : ∀ i, StrictConvexOn ℝ Set.univ fun x ↦ (f i x).snd)
    (hg : ∀ t, ConvexOn ℝ Set.univ (g t)) :
    IsStrictlyGeneralizedConvexAt f g Ω xBar := fun x hx zL zU xStar hzL hzU hxStar ↦
  ⟨x - xBar, sub_mem_polarCone_innerLimitingNormalCone_of_convex hΩ hxBar hx.1,
    fun i ↦ inner_sub_lt_of_strictConvexOn_mem_subdiff hx.2 (hfL i) (hzL i),
    fun i ↦ inner_sub_lt_of_strictConvexOn_mem_subdiff hx.2 (hfU i) (hzU i),
    fun t ↦ inner_sub_le_of_convexOn_mem_subdiff (hg t) (hxStar t),
    fun bStar hbStar ↦ (real_inner_le_norm bStar (x - xBar)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (by simpa [Metric.mem_closedBall] using hbStar))⟩

end GeneralizedConvexity

end Papers.arxiv_2201_09000
