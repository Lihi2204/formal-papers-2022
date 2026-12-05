module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Porras, Concepción Domínguez, Juan
   M. Morales, Salvador Pineda, "Tight and Compact Sample Average Approximation for Joint
   Chance-constrained Problems with Applications to Optimal Power Flow", arXiv:2205.03370,
   https://arxiv.org/abs/2205.03370. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Order.Lattice

import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-!
# Core Formulations, Sample Average Approximation MIPs, and Envelope Definitions

This module formalizes the foundational optimization formulations, scenario feasibility sets,
equivalence bridges, and geometric and functional $k$-envelopes for joint chance-constrained
programs studied in Porras, Domínguez, Morales, and Pineda (`arXiv:2205.03370`).

## Source correspondence

- General joint chance-constrained problem `\eqref{GenCC}` and single chance-constrained problem
  (`arXiv.tex`, lines 143–156): `violationBudget`, `IsJCCPFeasible`, `IsSCCPFeasible`,
  `IsJCCPFeasible.isSCCPFeasible`, `isJCCPFeasible_iff_measureReal`.
- Sample Average Approximation discrete reformulation and Big-$M$ mixed-integer program
  `\eqref{MIP1GenCC}` (`arXiv.tex`, lines 180–189): `SAAMIPProblem`, `SAAMIPProblem.scenarioSet`,
  `SAAMIPProblem.feasibleRegion`, `SAAMIPProblem.IsMIPFeasible`, `SAAMIPProblem.mipProjX`,
  `SAAMIPProblem.IsValidBigM`, `SAAMIPProblem.mipProjX_eq_feasibleRegion`, and uniform discrete
  probability equivalence `SAAMIPProblem.isJCCPFeasible_iff_mem_feasibleRegion`.
- Rank-one joint chance-constrained formulation `\eqref{MIPGenCC}`, single-row relaxation
  `\eqref{MIPGenCCj}` and `\eqref{GenCCSingle}`, scenario sets $\mathcal{X}_s$ and
  $\mathcal{X}_{js}$, and induced scalar bounds $z_j^d, z_j^u$ (`arXiv.tex`, lines 237–251,
  353–361, 780–823): `RankOneJCCPProblem`, `RankOneJCCPProblem.rowVec`,
  `RankOneJCCPProblem.toSAAMIPProblem`, `RankOneJCCPProblem.rowScenarioSet`,
  `RankOneJCCPProblem.scenarioSet`, `RankOneJCCPProblem.feasibleRegion`,
  `RankOneJCCPProblem.rowFeasibleRegion`, `RankOneJCCPProblem.zLower`,
  `RankOneJCCPProblem.zUpper`.
- Point–line incidence predicates, line scores, geometric $k$-envelopes, and order-statistic
  envelope functions (`arXiv.tex`, Definitions 2.1–2.2, lines 250–260): `affineLineEval`,
  `PointLiesBelowLine`, `PointLiesOnLine`, `PointLiesAboveLine`, `LineLiesAbovePoint`,
  `LineContainsPoint`, `LineLiesBelowPoint`, `PointBelongsToLineFamily`, `lowerLineScore`,
  `upperLineScore`, `kLowerEnvelopeSet`, `kUpperEnvelopeSet`, `kUpperEnvelopeFun`,
  `kLowerEnvelopeFun`.

All results in this module rely only on the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_03370

open scoped ENNReal

/-! ### Private set-cardinality and continuity helpers -/

private lemma continuous_dotProduct_const_left {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Continuous (fun x : ι → ℝ ↦ v ⬝ᵥ x) := by
  simp only [dotProduct]
  fun_prop

private lemma continuous_dotProduct_const_right {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Continuous (fun x : ι → ℝ ↦ x ⬝ᵥ v) := by
  simp only [dotProduct]
  fun_prop

private lemma ncard_setOf_eq_card_filter {S : Type*} [Fintype S]
    (p : S → Prop) [DecidablePred p] :
    Set.ncard {s : S | p s} = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset (Finset.univ.filter p)]
  congr 1
  ext s
  simp

private lemma ncard_add_ncard_compl_pred {S : Type*} [Fintype S] (Q : S → Prop) :
    Set.ncard {s : S | Q s} + Set.ncard {s : S | ¬ Q s} = Fintype.card S := by
  have hcompl : {s : S | ¬ Q s} = {s : S | Q s}ᶜ := rfl
  rw [hcompl, Set.ncard_add_ncard_compl]
  exact Nat.card_eq_fintype_card

/-! ### General joint and single chance-constrained feasibility -/

/-- Scenario violation budget `⌊ε * N⌋₊` for risk tolerance `ε` and sample size `N`. -/
noncomputable def violationBudget (ε : ℝ) (N : ℕ) : ℕ := ⌊ε * (N : ℝ)⌋₊

theorem violationBudget_def : violationBudget = fun (ε : ℝ) (N : ℕ) ↦ ⌊ε * (N : ℝ)⌋₊ := by rfl

@[simp, grind =]
theorem violationBudget_apply (ε : ℝ) (N : ℕ) : violationBudget ε N = ⌊ε * (N : ℝ)⌋₊ := by rfl

theorem violationBudget_zero_left (N : ℕ) : violationBudget 0 N = 0 := by simp

theorem violationBudget_zero_right (ε : ℝ) : violationBudget ε 0 = 0 := by simp

theorem violationBudget_le_of_le_one {ε : ℝ} (hε : ε ≤ 1) (N : ℕ) :
    violationBudget ε N ≤ N := by
  rw [violationBudget_apply]
  apply Nat.floor_le_of_le
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

theorem violationBudget_le_card_of_le_one {S : Type*} [Fintype S] {ε : ℝ} (hε : ε ≤ 1) :
    violationBudget ε (Fintype.card S) ≤ Fintype.card S :=
  violationBudget_le_of_le_one hε (Fintype.card S)

theorem violationBudget_lt_of_lt_one {ε : ℝ} {N : ℕ} (hε : ε < 1) (hN : 0 < N) :
    violationBudget ε N < N := by
  rw [violationBudget_apply]
  rcases lt_or_ge (ε * (N : ℝ)) 0 with hneg | hnonneg
  · rw [Nat.floor_of_nonpos hneg.le]
    exact hN
  · rw [Nat.floor_lt hnonneg]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    nlinarith

/-- Feasibility of a decision vector `x` for a joint linear chance-constrained problem with
deterministic set `X`, random constraint rows `a`, random right-hand sides `b`, and risk level
`ε` under measure `μ`. -/
def IsJCCPFeasible {ι J Ω₀ : Type*} [Fintype ι] [MeasurableSpace Ω₀]
    (μ : MeasureTheory.Measure Ω₀) (X : Set (ι → ℝ))
    (a : J → Ω₀ → (ι → ℝ)) (b : J → Ω₀ → ℝ) (ε : ℝ) (x : ι → ℝ) : Prop :=
  x ∈ X ∧ ENNReal.ofReal (1 - ε) ≤ μ {ω : Ω₀ | ∀ j : J, a j ω ⬝ᵥ x ≤ b j ω}

theorem isJCCPFeasible_def {ι J Ω₀ : Type*} [Fintype ι] [MeasurableSpace Ω₀]
    (μ : MeasureTheory.Measure Ω₀) (X : Set (ι → ℝ))
    (a : J → Ω₀ → (ι → ℝ)) (b : J → Ω₀ → ℝ) (ε : ℝ) :
    IsJCCPFeasible μ X a b ε =
      fun x ↦ x ∈ X ∧ ENNReal.ofReal (1 - ε) ≤ μ {ω : Ω₀ | ∀ j : J, a j ω ⬝ᵥ x ≤ b j ω} := by rfl

@[simp, grind =]
theorem isJCCPFeasible_iff {ι J Ω₀ : Type*} [Fintype ι] [MeasurableSpace Ω₀]
    (μ : MeasureTheory.Measure Ω₀) (X : Set (ι → ℝ))
    (a : J → Ω₀ → (ι → ℝ)) (b : J → Ω₀ → ℝ) (ε : ℝ) (x : ι → ℝ) :
    IsJCCPFeasible μ X a b ε x ↔
      x ∈ X ∧ ENNReal.ofReal (1 - ε) ≤ μ {ω : Ω₀ | ∀ j : J, a j ω ⬝ᵥ x ≤ b j ω} := by rfl

/-- Feasibility of a decision vector `x` for a single (individual) linear chance-constrained
problem with row-wise risk tolerances `εJ`. -/
def IsSCCPFeasible {ι J Ω₀ : Type*} [Fintype ι] [MeasurableSpace Ω₀]
    (μ : MeasureTheory.Measure Ω₀) (X : Set (ι → ℝ))
    (a : J → Ω₀ → (ι → ℝ)) (b : J → Ω₀ → ℝ) (εJ : J → ℝ) (x : ι → ℝ) : Prop :=
  x ∈ X ∧ ∀ j : J, ENNReal.ofReal (1 - εJ j) ≤ μ {ω : Ω₀ | a j ω ⬝ᵥ x ≤ b j ω}

theorem isSCCPFeasible_def {ι J Ω₀ : Type*} [Fintype ι] [MeasurableSpace Ω₀]
    (μ : MeasureTheory.Measure Ω₀) (X : Set (ι → ℝ))
    (a : J → Ω₀ → (ι → ℝ)) (b : J → Ω₀ → ℝ) (εJ : J → ℝ) :
    IsSCCPFeasible μ X a b εJ = fun x ↦
      x ∈ X ∧ ∀ j : J, ENNReal.ofReal (1 - εJ j) ≤ μ {ω : Ω₀ | a j ω ⬝ᵥ x ≤ b j ω} := by rfl

@[simp, grind =]
theorem isSCCPFeasible_iff {ι J Ω₀ : Type*} [Fintype ι] [MeasurableSpace Ω₀]
    (μ : MeasureTheory.Measure Ω₀) (X : Set (ι → ℝ))
    (a : J → Ω₀ → (ι → ℝ)) (b : J → Ω₀ → ℝ) (εJ : J → ℝ) (x : ι → ℝ) :
    IsSCCPFeasible μ X a b εJ x ↔
      x ∈ X ∧ ∀ j : J, ENNReal.ofReal (1 - εJ j) ≤ μ {ω : Ω₀ | a j ω ⬝ᵥ x ≤ b j ω} := by rfl

/-- Joint chance-constraint feasibility implies individual chance-constraint feasibility whenever
each individual risk tolerance `εJ j` is at least `ε`. -/
theorem IsJCCPFeasible.isSCCPFeasible {ι J Ω₀ : Type*} [Fintype ι] [MeasurableSpace Ω₀]
    {μ : MeasureTheory.Measure Ω₀} {X : Set (ι → ℝ)}
    {a : J → Ω₀ → (ι → ℝ)} {b : J → Ω₀ → ℝ} {ε : ℝ} {εJ : J → ℝ} {x : ι → ℝ}
    (h : IsJCCPFeasible μ X a b ε x) (hε : ∀ j : J, ε ≤ εJ j) :
    IsSCCPFeasible μ X a b εJ x := by
  rw [isJCCPFeasible_iff] at h
  rw [isSCCPFeasible_iff]
  refine ⟨h.1, fun j ↦ ?_⟩
  have h1 : ENNReal.ofReal (1 - εJ j) ≤ ENNReal.ofReal (1 - ε) :=
    ENNReal.ofReal_le_ofReal (by linarith [hε j])
  exact h1.trans (h.2.trans (MeasureTheory.measure_mono fun _ hω ↦ hω j))

theorem isJCCPFeasible_iff_isSCCPFeasible_unique {ι J Ω₀ : Type*} [Fintype ι] [Unique J]
    [MeasurableSpace Ω₀] (μ : MeasureTheory.Measure Ω₀) (X : Set (ι → ℝ))
    (a : J → Ω₀ → (ι → ℝ)) (b : J → Ω₀ → ℝ) (ε : ℝ) (x : ι → ℝ) :
    IsJCCPFeasible μ X a b ε x ↔ IsSCCPFeasible μ X a b (fun _ ↦ ε) x := by
  simp [Unique.forall_iff]

private lemma ofReal_le_measure_iff_le_real {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (μ : MeasureTheory.Measure Ω₀) [MeasureTheory.IsFiniteMeasure μ] (S : Set Ω₀) (r : ℝ) :
    ENNReal.ofReal r ≤ μ S ↔ r ≤ μ.real S := by
  rw [MeasureTheory.measureReal_def]
  rcases le_or_gt r 0 with hr | hr
  · simp [ENNReal.ofReal_of_nonpos hr, hr.trans ENNReal.toReal_nonneg]
  · exact ENNReal.ofReal_le_iff_le_toReal (MeasureTheory.measure_ne_top μ S)

/-- Real-valued probability characterization of joint chance-constraint feasibility. -/
theorem isJCCPFeasible_iff_measureReal {ι J Ω₀ : Type*} [Fintype ι] [MeasurableSpace Ω₀]
    (μ : MeasureTheory.Measure Ω₀) [MeasureTheory.IsProbabilityMeasure μ]
    (X : Set (ι → ℝ)) (a : J → Ω₀ → (ι → ℝ)) (b : J → Ω₀ → ℝ) (ε : ℝ) (x : ι → ℝ) :
    IsJCCPFeasible μ X a b ε x ↔
      x ∈ X ∧ 1 - ε ≤ μ.real {ω : Ω₀ | ∀ j : J, a j ω ⬝ᵥ x ≤ b j ω} := by
  rw [isJCCPFeasible_iff, ofReal_le_measure_iff_le_real]

/-- Real-valued violation-probability characterization of joint chance-constraint feasibility when
the satisfaction event is measurable. -/
theorem isJCCPFeasible_iff_compl_measureReal {ι J Ω₀ : Type*} [Fintype ι] [MeasurableSpace Ω₀]
    (μ : MeasureTheory.Measure Ω₀) [MeasureTheory.IsProbabilityMeasure μ]
    (X : Set (ι → ℝ)) (a : J → Ω₀ → (ι → ℝ)) (b : J → Ω₀ → ℝ) (ε : ℝ) (x : ι → ℝ)
    (hm : MeasurableSet {ω : Ω₀ | ∀ j : J, a j ω ⬝ᵥ x ≤ b j ω}) :
    IsJCCPFeasible μ X a b ε x ↔
      x ∈ X ∧ μ.real {ω : Ω₀ | ¬ ∀ j : J, a j ω ⬝ᵥ x ≤ b j ω} ≤ ε := by
  rw [isJCCPFeasible_iff_measureReal]
  have hcompl :
      μ.real {ω : Ω₀ | ¬ ∀ j : J, a j ω ⬝ᵥ x ≤ b j ω} =
        1 - μ.real {ω : Ω₀ | ∀ j : J, a j ω ⬝ᵥ x ≤ b j ω} := by
    change μ.real ({ω : Ω₀ | ∀ j : J, a j ω ⬝ᵥ x ≤ b j ω}ᶜ) = _
    rw [MeasureTheory.probReal_compl_eq_one_sub hm]
  constructor <;> rintro ⟨hx, h⟩ <;> refine ⟨hx, ?_⟩ <;> linarith

/-- Real-valued probability characterization of single chance-constraint feasibility. -/
theorem isSCCPFeasible_iff_measureReal {ι J Ω₀ : Type*} [Fintype ι] [MeasurableSpace Ω₀]
    (μ : MeasureTheory.Measure Ω₀) [MeasureTheory.IsProbabilityMeasure μ]
    (X : Set (ι → ℝ)) (a : J → Ω₀ → (ι → ℝ)) (b : J → Ω₀ → ℝ) (εJ : J → ℝ) (x : ι → ℝ) :
    IsSCCPFeasible μ X a b εJ x ↔
      x ∈ X ∧ ∀ j : J, 1 - εJ j ≤ μ.real {ω : Ω₀ | a j ω ⬝ᵥ x ≤ b j ω} := by
  simp_rw [isSCCPFeasible_iff, ofReal_le_measure_iff_le_real]

/-! ### Sample Average Approximation discrete reformulation and Big-M MIP -/

/-- Sample Average Approximation problem data for a joint linear chance-constrained program over
continuous decision index type `ι`, row index type `J`, and scenario index type `S`. -/
@[ext]
structure SAAMIPProblem (ι J S : Type*) where
  /-- Objective function `f(x)` to be minimized. -/
  f : (ι → ℝ) → ℝ
  /-- Deterministic constraint set `X`. -/
  X : Set (ι → ℝ)
  /-- Scenario constraint row vectors `a j s`. -/
  a : J → S → (ι → ℝ)
  /-- Scenario right-hand side scalars `b j s`. -/
  b : J → S → ℝ
  /-- Maximum allowed number `p` of violated scenarios. -/
  p : ℕ

namespace SAAMIPProblem

section ScenarioAndBigM
variable {ι J S : Type*} [Fintype ι]

/-- Set of decision vectors satisfying all linear inequalities of scenario `s`. -/
def scenarioSet (P : SAAMIPProblem ι J S) (s : S) : Set (ι → ℝ) :=
  {x : ι → ℝ | ∀ j : J, P.a j s ⬝ᵥ x ≤ P.b j s}

theorem scenarioSet_def (P : SAAMIPProblem ι J S) :
    P.scenarioSet = fun s ↦ {x : ι → ℝ | ∀ j : J, P.a j s ⬝ᵥ x ≤ P.b j s} := by rfl

@[simp, grind =]
theorem mem_scenarioSet_iff (P : SAAMIPProblem ι J S) (s : S) (x : ι → ℝ) :
    x ∈ P.scenarioSet s ↔ ∀ j : J, P.a j s ⬝ᵥ x ≤ P.b j s := by rfl

theorem isClosed_scenarioSet (P : SAAMIPProblem ι J S) (s : S) : IsClosed (P.scenarioSet s) := by
  have h : P.scenarioSet s = ⋂ j : J, {x : ι → ℝ | P.a j s ⬝ᵥ x ≤ P.b j s} := by ext x; simp
  rw [h]
  exact isClosed_iInter fun j ↦
    isClosed_le (continuous_dotProduct_const_left (P.a j s)) continuous_const

theorem convex_scenarioSet (P : SAAMIPProblem ι J S) (s : S) : Convex ℝ (P.scenarioSet s) := by
  intro x hx y hy u v hu hv huv
  rw [mem_scenarioSet_iff] at hx hy ⊢
  intro j
  calc
    P.a j s ⬝ᵥ (u • x + v • y)
      = u * (P.a j s ⬝ᵥ x) + v * (P.a j s ⬝ᵥ y) := by
          rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    _ ≤ u * P.b j s + v * P.b j s :=
          add_le_add (mul_le_mul_of_nonneg_left (hx j) hu) (mul_le_mul_of_nonneg_left (hy j) hv)
    _ = (u + v) * P.b j s := (add_mul u v (P.b j s)).symm
    _ = P.b j s := by rw [huv, one_mul]

/-- Validity condition ensuring that Big-$M$ constants `M j s` upper-bound `a j s ⬝ᵥ x - b j s`
across all deterministic solutions `x ∈ P.X`. -/
def IsValidBigM (P : SAAMIPProblem ι J S) (M : J → S → ℝ) : Prop :=
  ∀ x ∈ P.X, ∀ j s, P.a j s ⬝ᵥ x - P.b j s ≤ M j s

theorem isValidBigM_def (P : SAAMIPProblem ι J S) :
    P.IsValidBigM = fun M ↦ ∀ x ∈ P.X, ∀ j s, P.a j s ⬝ᵥ x - P.b j s ≤ M j s := by rfl

@[simp, grind =]
theorem isValidBigM_iff (P : SAAMIPProblem ι J S) (M : J → S → ℝ) :
    P.IsValidBigM M ↔ ∀ x ∈ P.X, ∀ j s, P.a j s ⬝ᵥ x - P.b j s ≤ M j s := by rfl

/-- Deterministic feasible region of the Sample Average Approximation problem: points in `P.X`
violating at most `P.p` scenarios. -/
def feasibleRegion (P : SAAMIPProblem ι J S) : Set (ι → ℝ) :=
  {x : ι → ℝ | x ∈ P.X ∧ Set.ncard {s : S | x ∉ P.scenarioSet s} ≤ P.p}

theorem feasibleRegion_def (P : SAAMIPProblem ι J S) :
    P.feasibleRegion = {x : ι → ℝ | x ∈ P.X ∧ Set.ncard {s : S | x ∉ P.scenarioSet s} ≤ P.p} := by
  rfl

@[simp, grind =]
theorem mem_feasibleRegion_iff (P : SAAMIPProblem ι J S) (x : ι → ℝ) :
    x ∈ P.feasibleRegion ↔ x ∈ P.X ∧ Set.ncard {s : S | x ∉ P.scenarioSet s} ≤ P.p := by rfl

theorem feasibleRegion_subset_X (P : SAAMIPProblem ι J S) : P.feasibleRegion ⊆ P.X :=
  fun _ hx ↦ (mem_feasibleRegion_iff P _).mp hx |>.1

end ScenarioAndBigM

section FiniteSample
variable {ι J S : Type*} [Fintype ι] [Fintype S]

theorem mem_feasibleRegion_iff_card_satisfied (P : SAAMIPProblem ι J S) (x : ι → ℝ) :
    x ∈ P.feasibleRegion ↔
      x ∈ P.X ∧ Fintype.card S - P.p ≤ Set.ncard {s : S | x ∈ P.scenarioSet s} := by
  rw [mem_feasibleRegion_iff]
  have hsum := ncard_add_ncard_compl_pred (fun s : S ↦ x ∈ P.scenarioSet s)
  constructor <;> rintro ⟨hx, h⟩ <;> refine ⟨hx, ?_⟩ <;> omega

theorem feasibleRegion_eq_biUnion (P : SAAMIPProblem ι J S) :
    P.feasibleRegion =
      ⋃ (T : Set S) (_ : Fintype.card S - P.p ≤ T.ncard),
        (P.X ∩ ⋂ s ∈ T, P.scenarioSet s) := by
  ext x
  rw [mem_feasibleRegion_iff_card_satisfied, Set.mem_iUnion₂]
  constructor
  · rintro ⟨hx, hcard⟩
    refine ⟨{s : S | x ∈ P.scenarioSet s}, hcard, hx, ?_⟩
    simp
  · rintro ⟨T, hT, hx, hxT⟩
    exact ⟨hx, hT.trans (Set.ncard_le_ncard fun s hs ↦ Set.mem_iInter₂.mp hxT s hs)⟩

/-- Joint `(x, y)` feasibility for the Big-$M$ MIP reformulation of `P` with constants `M`. -/
def IsMIPFeasible (P : SAAMIPProblem ι J S) (M : J → S → ℝ) (x : ι → ℝ) (y : S → ℝ) : Prop :=
  x ∈ P.X ∧ (∀ j s, P.a j s ⬝ᵥ x ≤ P.b j s + M j s * y s) ∧
    (∑ s : S, y s ≤ (P.p : ℝ)) ∧ (∀ s : S, Optimization.IsBinary (y s))

theorem isMIPFeasible_def (P : SAAMIPProblem ι J S) (M : J → S → ℝ) :
    P.IsMIPFeasible M = fun x y ↦
      x ∈ P.X ∧ (∀ j s, P.a j s ⬝ᵥ x ≤ P.b j s + M j s * y s) ∧
        (∑ s : S, y s ≤ (P.p : ℝ)) ∧ (∀ s : S, Optimization.IsBinary (y s)) := by rfl

@[simp, grind =]
theorem isMIPFeasible_iff (P : SAAMIPProblem ι J S) (M : J → S → ℝ) (x : ι → ℝ) (y : S → ℝ) :
    P.IsMIPFeasible M x y ↔
      x ∈ P.X ∧ (∀ j s, P.a j s ⬝ᵥ x ≤ P.b j s + M j s * y s) ∧
        (∑ s : S, y s ≤ (P.p : ℝ)) ∧ (∀ s : S, Optimization.IsBinary (y s)) := by rfl

/-- Projection onto `x` of the Big-$M$ MIP feasible set. -/
def mipProjX (P : SAAMIPProblem ι J S) (M : J → S → ℝ) : Set (ι → ℝ) :=
  {x : ι → ℝ | ∃ y : S → ℝ, P.IsMIPFeasible M x y}

theorem mipProjX_def (P : SAAMIPProblem ι J S) :
    P.mipProjX = fun M ↦ {x : ι → ℝ | ∃ y : S → ℝ, P.IsMIPFeasible M x y} := by rfl

@[simp, grind =]
theorem mem_mipProjX_iff (P : SAAMIPProblem ι J S) (M : J → S → ℝ) (x : ι → ℝ) :
    x ∈ P.mipProjX M ↔ ∃ y : S → ℝ, P.IsMIPFeasible M x y := by rfl

/-- For any choice of constants `M`, every projected MIP solution lies in `P.feasibleRegion`. -/
theorem mipProjX_subset_feasibleRegion (P : SAAMIPProblem ι J S) (M : J → S → ℝ) :
    P.mipProjX M ⊆ P.feasibleRegion := by
  classical
  intro x hxP
  rcases (mem_mipProjX_iff P M x).mp hxP with ⟨y, hyP⟩
  rcases (isMIPFeasible_iff P M x y).mp hyP with ⟨hx, hM, hsum, hbin⟩
  rw [mem_feasibleRegion_iff]
  refine ⟨hx, ?_⟩
  rw [ncard_setOf_eq_card_filter]
  let V : Finset S := Finset.univ.filter (fun s ↦ x ∉ P.scenarioSet s)
  have hy_one : ∀ s ∈ V, y s = 1 := by
    intro s hs
    have hnot : x ∉ P.scenarioSet s := (Finset.mem_filter.mp hs).2
    refine (hbin s).eq_one_of_ne_zero fun hy0 ↦ hnot <| (mem_scenarioSet_iff P s x).mpr fun j ↦ ?_
    have hineq := hM j s
    rw [hy0, mul_zero, add_zero] at hineq
    exact hineq
  have hcard_le : (V.card : ℝ) ≤ (P.p : ℝ) := by
    calc
      (V.card : ℝ) = ∑ s ∈ V, (1 : ℝ) := by simp
      _ = ∑ s ∈ V, y s := Finset.sum_congr rfl fun s hs ↦ (hy_one s hs).symm
      _ ≤ ∑ s : S, y s := Finset.sum_le_univ_sum_of_nonneg fun s ↦ (hbin s).nonneg
      _ ≤ (P.p : ℝ) := hsum
  exact Nat.cast_le.mp hcard_le

/-- When `M` satisfies `P.IsValidBigM M`, the `x`-projection of the Big-$M$ MIP equals
`P.feasibleRegion`. -/
theorem mipProjX_eq_feasibleRegion (P : SAAMIPProblem ι J S)
    {M : J → S → ℝ} (hM : P.IsValidBigM M) :
    P.mipProjX M = P.feasibleRegion := by
  classical
  apply Set.Subset.antisymm (P.mipProjX_subset_feasibleRegion M)
  intro x hxF
  rcases (mem_feasibleRegion_iff P x).mp hxF with ⟨hx, hcard⟩
  rw [mem_mipProjX_iff]
  refine ⟨fun s ↦ if x ∉ P.scenarioSet s then 1 else 0, (isMIPFeasible_iff P M x _).mpr
    ⟨hx, ?_, ?_, ?_⟩⟩
  · intro j s
    split_ifs with hs
    · simpa using (mem_scenarioSet_iff P s x).mp hs j
    · have hvalid := (isValidBigM_iff P M).mp hM x hx j s
      linarith
  · have hsum : (∑ s : S, if x ∉ P.scenarioSet s then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun s ↦ x ∉ P.scenarioSet s)).card : ℝ) := by
      simp
    rw [hsum, ← ncard_setOf_eq_card_filter]
    exact Nat.cast_le.mpr hcard
  · intro s
    exact Optimization.isBinary_ite (x ∉ P.scenarioSet s)

/-- Equivalence between probabilistic JCCP feasibility under a uniform discrete distribution on a
nonempty finite sample space `S` and membership in the deterministic SAA feasible region when
`P.p = violationBudget ε (Fintype.card S)` and `0 ≤ ε`. -/
theorem isJCCPFeasible_iff_mem_feasibleRegion [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : SAAMIPProblem ι J S) (μ : MeasureTheory.Measure S)
    (hμ : ∀ s : S, μ {s} = (Fintype.card S : ℝ≥0∞)⁻¹)
    {ε : ℝ} (hε : 0 ≤ ε) (hp : P.p = violationBudget ε (Fintype.card S)) (x : ι → ℝ) :
    IsJCCPFeasible μ P.X P.a P.b ε x ↔ x ∈ P.feasibleRegion := by
  classical
  set N : ℕ := Fintype.card S
  have hNpos : 0 < N := Fintype.card_pos
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  let A : Set S := {s : S | x ∈ P.scenarioSet s}
  let FA : Finset S := Finset.univ.filter (fun s ↦ x ∈ P.scenarioSet s)
  have hA_eq : A = (FA : Set S) := by ext s; simp [A, FA]
  have hμA : μ A = (A.ncard : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
    rw [hA_eq, Set.ncard_coe_finset, ← MeasureTheory.sum_measure_singleton]
    simp [hμ, N]
  have hsum : A.ncard + Set.ncard {s : S | x ∉ P.scenarioSet s} = N :=
    ncard_add_ncard_compl_pred (fun s : S ↦ x ∈ P.scenarioSet s)
  rw [isJCCPFeasible_iff, mem_feasibleRegion_iff]
  have hset : {ω : S | ∀ j : J, P.a j ω ⬝ᵥ x ≤ P.b j ω} = A := by ext s; simp [A]
  rw [hset, hμA, hp, violationBudget_apply]
  refine and_congr_right fun _ ↦ ?_
  set G : ℕ := A.ncard
  set V : ℕ := Set.ncard {s : S | x ∉ P.scenarioSet s}
  have hGV_real : (G : ℝ) + (V : ℝ) = (N : ℝ) := by exact_mod_cast hsum
  rcases le_or_gt 1 ε with hε1 | hε1
  · have h1 : ENNReal.ofReal (1 - ε) = 0 := ENNReal.ofReal_of_nonpos (by linarith)
    have hfloor : N ≤ ⌊ε * (N : ℝ)⌋₊ := by
      rw [Nat.le_floor_iff (mul_nonneg hε (Nat.cast_nonneg N))]
      have hNN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    have hV : V ≤ ⌊ε * (N : ℝ)⌋₊ := (by omega : V ≤ N).trans hfloor
    simp only [h1, zero_le, true_iff]
    exact hV
  · have hlhs :
        ENNReal.ofReal (1 - ε) ≤ (G : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ ↔ (1 - ε) * (N : ℝ) ≤ (G : ℝ) := by
      rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hN0) (Or.inl hNtop),
        ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_natCast G,
        ← ENNReal.ofReal_mul (by linarith)]
      exact ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg G)
    rw [hlhs, Nat.le_floor_iff (mul_nonneg hε (Nat.cast_nonneg N))]
    constructor <;> intro h <;> linarith

end FiniteSample

end SAAMIPProblem

/-! ### Rank-one joint chance-constrained formulation and single-row relaxations -/

/-- Rank-one joint linear chance-constrained problem data where each constraint row has the affine
form `aZero j + Ω j s • aHat j`. -/
@[ext]
structure RankOneJCCPProblem (ι J S : Type*) where
  /-- Objective function `f(x)` to be minimized. -/
  f : (ι → ℝ) → ℝ
  /-- Deterministic constraint set `X`. -/
  X : Set (ι → ℝ)
  /-- Deterministic baseline row vector `a_j^0`. -/
  aZero : J → (ι → ℝ)
  /-- Direction vector `â_j` multiplied by the scalar scenario realization `Ω j s`. -/
  aHat : J → (ι → ℝ)
  /-- Scalar scenario matrix `Ω j s`. -/
  Ω : J → S → ℝ
  /-- Scenario right-hand side scalars `b j s`. -/
  b : J → S → ℝ
  /-- Maximum allowed number `p` of violated scenarios. -/
  p : ℕ

namespace RankOneJCCPProblem

section Basic
variable {ι J S : Type*}

/-- Realized constraint row vector `aZero j + Ω j s • aHat j` for row `j` and scenario `s`. -/
def rowVec (P : RankOneJCCPProblem ι J S) (j : J) (s : S) : ι → ℝ :=
  P.aZero j + P.Ω j s • P.aHat j

theorem rowVec_def (P : RankOneJCCPProblem ι J S) :
    P.rowVec = fun j s ↦ P.aZero j + P.Ω j s • P.aHat j := by rfl

@[simp, grind =]
theorem rowVec_apply (P : RankOneJCCPProblem ι J S) (j : J) (s : S) (i : ι) :
    P.rowVec j s i = P.aZero j i + P.Ω j s * P.aHat j i := by rfl

theorem rowVec_eq (P : RankOneJCCPProblem ι J S) (j : J) (s : S) :
    P.rowVec j s = P.aZero j + P.Ω j s • P.aHat j := by rfl

/-- Embedding of a rank-one JCCP instance into a general `SAAMIPProblem`. -/
def toSAAMIPProblem (P : RankOneJCCPProblem ι J S) : SAAMIPProblem ι J S where
  f := P.f
  X := P.X
  a := P.rowVec
  b := P.b
  p := P.p

theorem toSAAMIPProblem_def (P : RankOneJCCPProblem ι J S) :
    P.toSAAMIPProblem = ⟨P.f, P.X, P.rowVec, P.b, P.p⟩ := by rfl

@[simp, grind =]
theorem toSAAMIPProblem_f (P : RankOneJCCPProblem ι J S) : P.toSAAMIPProblem.f = P.f := by rfl

@[simp, grind =]
theorem toSAAMIPProblem_X (P : RankOneJCCPProblem ι J S) : P.toSAAMIPProblem.X = P.X := by rfl

@[simp, grind =]
theorem toSAAMIPProblem_a (P : RankOneJCCPProblem ι J S) :
    P.toSAAMIPProblem.a = P.rowVec := by rfl

@[simp, grind =]
theorem toSAAMIPProblem_b (P : RankOneJCCPProblem ι J S) : P.toSAAMIPProblem.b = P.b := by rfl

@[simp, grind =]
theorem toSAAMIPProblem_p (P : RankOneJCCPProblem ι J S) : P.toSAAMIPProblem.p = P.p := by rfl

private def singleRowProblem (P : RankOneJCCPProblem ι J S) (j : J) :
    RankOneJCCPProblem ι Unit S where
  f := P.f
  X := P.X
  aZero := fun _ ↦ P.aZero j
  aHat := fun _ ↦ P.aHat j
  Ω := fun _ ↦ P.Ω j
  b := fun _ ↦ P.b j
  p := P.p

end Basic

section FiniteDim
variable {ι J S : Type*} [Fintype ι]

@[simp, grind =]
theorem rowVec_dotProduct (P : RankOneJCCPProblem ι J S) (j : J) (s : S) (x : ι → ℝ) :
    P.rowVec j s ⬝ᵥ x = P.aZero j ⬝ᵥ x + P.Ω j s * (P.aHat j ⬝ᵥ x) := by
  rw [rowVec_eq, add_dotProduct, smul_dotProduct, smul_eq_mul]

/-- Valid Big-$M$ condition for a rank-one JCCP instance. -/
def IsValidBigM (P : RankOneJCCPProblem ι J S) (M : J → S → ℝ) : Prop :=
  ∀ x ∈ P.X, ∀ j s, P.Ω j s * (P.aHat j ⬝ᵥ x) - P.b j s + (x ⬝ᵥ P.aZero j) ≤ M j s

theorem isValidBigM_def (P : RankOneJCCPProblem ι J S) :
    P.IsValidBigM = fun M ↦
      ∀ x ∈ P.X, ∀ j s, P.Ω j s * (P.aHat j ⬝ᵥ x) - P.b j s + (x ⬝ᵥ P.aZero j) ≤ M j s := by rfl

@[simp, grind =]
theorem isValidBigM_iff (P : RankOneJCCPProblem ι J S) (M : J → S → ℝ) :
    P.IsValidBigM M ↔
      ∀ x ∈ P.X, ∀ j s, P.Ω j s * (P.aHat j ⬝ᵥ x) - P.b j s + (x ⬝ᵥ P.aZero j) ≤ M j s := by rfl

theorem isValidBigM_iff_toSAAMIPProblem (P : RankOneJCCPProblem ι J S) (M : J → S → ℝ) :
    P.IsValidBigM M ↔ P.toSAAMIPProblem.IsValidBigM M := by
  simp only [isValidBigM_iff, SAAMIPProblem.isValidBigM_iff, toSAAMIPProblem_X,
    toSAAMIPProblem_a, toSAAMIPProblem_b, rowVec_dotProduct]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun j s ↦ ?_
  rw [dotProduct_comm x (P.aZero j)]
  constructor <;> intro h <;> linarith

/-- Valid Big-$M$ condition for the single-row relaxation at row `j`. -/
def IsValidRowBigM (P : RankOneJCCPProblem ι J S) (j : J) (Mj : S → ℝ) : Prop :=
  ∀ x ∈ P.X, ∀ s : S, P.Ω j s * (P.aHat j ⬝ᵥ x) - P.b j s + (x ⬝ᵥ P.aZero j) ≤ Mj s

theorem isValidRowBigM_def (P : RankOneJCCPProblem ι J S) (j : J) :
    P.IsValidRowBigM j = fun Mj ↦
      ∀ x ∈ P.X, ∀ s : S, P.Ω j s * (P.aHat j ⬝ᵥ x) - P.b j s + (x ⬝ᵥ P.aZero j) ≤ Mj s := by rfl

@[simp, grind =]
theorem isValidRowBigM_iff (P : RankOneJCCPProblem ι J S) (j : J) (Mj : S → ℝ) :
    P.IsValidRowBigM j Mj ↔
      ∀ x ∈ P.X, ∀ s : S, P.Ω j s * (P.aHat j ⬝ᵥ x) - P.b j s + (x ⬝ᵥ P.aZero j) ≤ Mj s := by rfl

theorem IsValidBigM.isValidRowBigM {P : RankOneJCCPProblem ι J S} {M : J → S → ℝ}
    (hM : P.IsValidBigM M) (j : J) : P.IsValidRowBigM j (M j) :=
  fun x hx s ↦ (isValidRowBigM_iff P j (M j)).mpr
    (fun x' hx' s' ↦ (isValidBigM_iff P M).mp hM x' hx' j s') x hx s

/-- Half-space `𝒳_{js}` of points satisfying row `j` in scenario `s`. -/
def rowScenarioSet (P : RankOneJCCPProblem ι J S) (j : J) (s : S) : Set (ι → ℝ) :=
  {x : ι → ℝ | P.Ω j s * (P.aHat j ⬝ᵥ x) ≤ P.b j s - (x ⬝ᵥ P.aZero j)}

theorem rowScenarioSet_def (P : RankOneJCCPProblem ι J S) :
    P.rowScenarioSet = fun j s ↦
      {x : ι → ℝ | P.Ω j s * (P.aHat j ⬝ᵥ x) ≤ P.b j s - (x ⬝ᵥ P.aZero j)} := by rfl

@[simp, grind =]
theorem mem_rowScenarioSet_iff (P : RankOneJCCPProblem ι J S) (j : J) (s : S) (x : ι → ℝ) :
    x ∈ P.rowScenarioSet j s ↔ P.Ω j s * (P.aHat j ⬝ᵥ x) ≤ P.b j s - (x ⬝ᵥ P.aZero j) := by rfl

theorem isClosed_rowScenarioSet (P : RankOneJCCPProblem ι J S) (j : J) (s : S) :
    IsClosed (P.rowScenarioSet j s) := by
  rw [rowScenarioSet_def]
  exact isClosed_le (continuous_const.mul (continuous_dotProduct_const_left (P.aHat j)))
    (continuous_const.sub (continuous_dotProduct_const_right (P.aZero j)))

theorem convex_rowScenarioSet (P : RankOneJCCPProblem ι J S) (j : J) (s : S) :
    Convex ℝ (P.rowScenarioSet j s) := by
  intro x hx y hy u v hu hv huv
  rw [mem_rowScenarioSet_iff] at hx hy ⊢
  have h1 : P.aHat j ⬝ᵥ (u • x + v • y) = u * (P.aHat j ⬝ᵥ x) + v * (P.aHat j ⬝ᵥ y) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h2 : (u • x + v • y) ⬝ᵥ P.aZero j = u * (x ⬝ᵥ P.aZero j) + v * (y ⬝ᵥ P.aZero j) := by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  rw [h1, h2]
  have hu' := mul_le_mul_of_nonneg_left hx hu
  have hv' := mul_le_mul_of_nonneg_left hy hv
  have hb : (u + v) * P.b j s = P.b j s := by rw [huv, one_mul]
  nlinarith

/-- Scenario satisfaction polyhedron `𝒳_s` of a rank-one JCCP instance. -/
def scenarioSet (P : RankOneJCCPProblem ι J S) (s : S) : Set (ι → ℝ) :=
  {x : ι → ℝ | ∀ j : J, P.Ω j s * (P.aHat j ⬝ᵥ x) ≤ P.b j s - (x ⬝ᵥ P.aZero j)}

theorem scenarioSet_def (P : RankOneJCCPProblem ι J S) :
    P.scenarioSet = fun s ↦
      {x : ι → ℝ | ∀ j : J, P.Ω j s * (P.aHat j ⬝ᵥ x) ≤ P.b j s - (x ⬝ᵥ P.aZero j)} := by rfl

@[simp, grind =]
theorem mem_scenarioSet_iff (P : RankOneJCCPProblem ι J S) (s : S) (x : ι → ℝ) :
    x ∈ P.scenarioSet s ↔
      ∀ j : J, P.Ω j s * (P.aHat j ⬝ᵥ x) ≤ P.b j s - (x ⬝ᵥ P.aZero j) := by rfl

theorem scenarioSet_eq_iInter_rowScenarioSet (P : RankOneJCCPProblem ι J S) (s : S) :
    P.scenarioSet s = ⋂ j : J, P.rowScenarioSet j s := by ext x; simp

@[simp]
theorem toSAAMIPProblem_scenarioSet (P : RankOneJCCPProblem ι J S) (s : S) :
    P.toSAAMIPProblem.scenarioSet s = P.scenarioSet s := by
  ext x
  simp only [SAAMIPProblem.mem_scenarioSet_iff, mem_scenarioSet_iff, toSAAMIPProblem_a,
    toSAAMIPProblem_b, rowVec_dotProduct]
  refine forall_congr' fun j ↦ ?_
  rw [dotProduct_comm x (P.aZero j)]
  constructor <;> intro h <;> linarith

theorem scenarioSet_eq_toSAAMIPProblem (P : RankOneJCCPProblem ι J S) (s : S) :
    P.scenarioSet s = P.toSAAMIPProblem.scenarioSet s :=
  (P.toSAAMIPProblem_scenarioSet s).symm

theorem isClosed_scenarioSet (P : RankOneJCCPProblem ι J S) (s : S) :
    IsClosed (P.scenarioSet s) := by
  rw [P.scenarioSet_eq_iInter_rowScenarioSet s]
  exact isClosed_iInter fun j ↦ P.isClosed_rowScenarioSet j s

theorem convex_scenarioSet (P : RankOneJCCPProblem ι J S) (s : S) :
    Convex ℝ (P.scenarioSet s) := by
  rw [P.scenarioSet_eq_iInter_rowScenarioSet s]
  exact convex_iInter fun j ↦ P.convex_rowScenarioSet j s

/-- Induced lower scalar bound `z_j^d = inf_{x ∈ X} â_j ⬝ᵥ x`. -/
noncomputable def zLower (P : RankOneJCCPProblem ι J S) (j : J) : ℝ :=
  sInf ((fun x ↦ P.aHat j ⬝ᵥ x) '' P.X)

theorem zLower_def (P : RankOneJCCPProblem ι J S) :
    P.zLower = fun j ↦ sInf ((fun x ↦ P.aHat j ⬝ᵥ x) '' P.X) := by rfl

theorem zLower_apply (P : RankOneJCCPProblem ι J S) (j : J) :
    P.zLower j = sInf ((fun x ↦ P.aHat j ⬝ᵥ x) '' P.X) := by rfl

/-- Induced upper scalar bound `z_j^u = sup_{x ∈ X} â_j ⬝ᵥ x`. -/
noncomputable def zUpper (P : RankOneJCCPProblem ι J S) (j : J) : ℝ :=
  sSup ((fun x ↦ P.aHat j ⬝ᵥ x) '' P.X)

theorem zUpper_def (P : RankOneJCCPProblem ι J S) :
    P.zUpper = fun j ↦ sSup ((fun x ↦ P.aHat j ⬝ᵥ x) '' P.X) := by rfl

theorem zUpper_apply (P : RankOneJCCPProblem ι J S) (j : J) :
    P.zUpper j = sSup ((fun x ↦ P.aHat j ⬝ᵥ x) '' P.X) := by rfl

theorem zLower_le_dotProduct_of_bddBelow (P : RankOneJCCPProblem ι J S) {j : J}
    (hbdd : BddBelow ((fun x ↦ P.aHat j ⬝ᵥ x) '' P.X)) {x : ι → ℝ} (hx : x ∈ P.X) :
    P.zLower j ≤ P.aHat j ⬝ᵥ x := by
  rw [zLower_apply]
  exact csInf_le hbdd ⟨x, hx, rfl⟩

theorem dotProduct_le_zUpper_of_bddAbove (P : RankOneJCCPProblem ι J S) {j : J}
    (hbdd : BddAbove ((fun x ↦ P.aHat j ⬝ᵥ x) '' P.X)) {x : ι → ℝ} (hx : x ∈ P.X) :
    P.aHat j ⬝ᵥ x ≤ P.zUpper j := by
  rw [zUpper_apply]
  exact le_csSup hbdd ⟨x, hx, rfl⟩

theorem zLower_le_dotProduct (P : RankOneJCCPProblem ι J S) (hX : IsCompact P.X)
    {x : ι → ℝ} (hx : x ∈ P.X) (j : J) :
    P.zLower j ≤ P.aHat j ⬝ᵥ x :=
  P.zLower_le_dotProduct_of_bddBelow
    (hX.image (continuous_dotProduct_const_left (P.aHat j))).bddBelow hx

theorem dotProduct_le_zUpper (P : RankOneJCCPProblem ι J S) (hX : IsCompact P.X)
    {x : ι → ℝ} (hx : x ∈ P.X) (j : J) :
    P.aHat j ⬝ᵥ x ≤ P.zUpper j :=
  P.dotProduct_le_zUpper_of_bddAbove
    (hX.image (continuous_dotProduct_const_left (P.aHat j))).bddAbove hx

theorem dotProduct_mem_Icc (P : RankOneJCCPProblem ι J S) (hX : IsCompact P.X)
    {x : ι → ℝ} (hx : x ∈ P.X) (j : J) :
    P.aHat j ⬝ᵥ x ∈ Set.Icc (P.zLower j) (P.zUpper j) :=
  ⟨P.zLower_le_dotProduct hX hx j, P.dotProduct_le_zUpper hX hx j⟩

theorem zLower_le_zUpper (P : RankOneJCCPProblem ι J S)
    (hX : IsCompact P.X) (hne : P.X.Nonempty) (j : J) :
    P.zLower j ≤ P.zUpper j := by
  rcases hne with ⟨x, hx⟩
  exact (P.zLower_le_dotProduct hX hx j).trans (P.dotProduct_le_zUpper hX hx j)

theorem exists_mem_eq_zLower (P : RankOneJCCPProblem ι J S)
    (hX : IsCompact P.X) (hne : P.X.Nonempty) (j : J) :
    ∃ x ∈ P.X, P.aHat j ⬝ᵥ x = P.zLower j := by
  rw [zLower_apply]
  exact (hX.image (continuous_dotProduct_const_left (P.aHat j))).sInf_mem (hne.image _)

theorem exists_mem_eq_zUpper (P : RankOneJCCPProblem ι J S)
    (hX : IsCompact P.X) (hne : P.X.Nonempty) (j : J) :
    ∃ x ∈ P.X, P.aHat j ⬝ᵥ x = P.zUpper j := by
  rw [zUpper_apply]
  exact (hX.image (continuous_dotProduct_const_left (P.aHat j))).sSup_mem (hne.image _)

end FiniteDim

section FiniteSample
variable {ι J S : Type*} [Fintype ι] [Fintype S]

/-- Joint `(x, y)` feasibility for the rank-one Big-$M$ MIP formulation. -/
def IsMIPFeasible (P : RankOneJCCPProblem ι J S) (M : J → S → ℝ) (x : ι → ℝ) (y : S → ℝ) : Prop :=
  x ∈ P.X ∧
    (∀ j s, P.Ω j s * (P.aHat j ⬝ᵥ x) - P.b j s + (x ⬝ᵥ P.aZero j) ≤ M j s * y s) ∧
    (∑ s : S, y s ≤ (P.p : ℝ)) ∧ (∀ s : S, Optimization.IsBinary (y s))

theorem isMIPFeasible_def (P : RankOneJCCPProblem ι J S) (M : J → S → ℝ) :
    P.IsMIPFeasible M = fun x y ↦
      x ∈ P.X ∧
        (∀ j s, P.Ω j s * (P.aHat j ⬝ᵥ x) - P.b j s + (x ⬝ᵥ P.aZero j) ≤ M j s * y s) ∧
        (∑ s : S, y s ≤ (P.p : ℝ)) ∧ (∀ s : S, Optimization.IsBinary (y s)) := by rfl

@[simp, grind =]
theorem isMIPFeasible_iff (P : RankOneJCCPProblem ι J S) (M : J → S → ℝ) (x : ι → ℝ) (y : S → ℝ) :
    P.IsMIPFeasible M x y ↔
      x ∈ P.X ∧
        (∀ j s, P.Ω j s * (P.aHat j ⬝ᵥ x) - P.b j s + (x ⬝ᵥ P.aZero j) ≤ M j s * y s) ∧
        (∑ s : S, y s ≤ (P.p : ℝ)) ∧ (∀ s : S, Optimization.IsBinary (y s)) := by rfl

theorem isMIPFeasible_iff_toSAAMIPProblem (P : RankOneJCCPProblem ι J S)
    (M : J → S → ℝ) (x : ι → ℝ) (y : S → ℝ) :
    P.IsMIPFeasible M x y ↔ P.toSAAMIPProblem.IsMIPFeasible M x y := by
  simp only [isMIPFeasible_iff, SAAMIPProblem.isMIPFeasible_iff, toSAAMIPProblem_X,
    toSAAMIPProblem_a, toSAAMIPProblem_b, toSAAMIPProblem_p, rowVec_dotProduct]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall₂_congr fun j s ↦ ?_
  rw [dotProduct_comm x (P.aZero j)]
  constructor <;> intro h <;> linarith

/-- Projection onto `x` of the rank-one Big-$M$ MIP feasible set. -/
def mipProjX (P : RankOneJCCPProblem ι J S) (M : J → S → ℝ) : Set (ι → ℝ) :=
  {x : ι → ℝ | ∃ y : S → ℝ, P.IsMIPFeasible M x y}

theorem mipProjX_def (P : RankOneJCCPProblem ι J S) :
    P.mipProjX = fun M ↦ {x : ι → ℝ | ∃ y : S → ℝ, P.IsMIPFeasible M x y} := by rfl

@[simp, grind =]
theorem mem_mipProjX_iff (P : RankOneJCCPProblem ι J S) (M : J → S → ℝ) (x : ι → ℝ) :
    x ∈ P.mipProjX M ↔ ∃ y : S → ℝ, P.IsMIPFeasible M x y := by rfl

@[simp]
theorem toSAAMIPProblem_mipProjX (P : RankOneJCCPProblem ι J S) (M : J → S → ℝ) :
    P.toSAAMIPProblem.mipProjX M = P.mipProjX M := by
  ext x
  simp only [SAAMIPProblem.mem_mipProjX_iff, mem_mipProjX_iff, isMIPFeasible_iff_toSAAMIPProblem]

end FiniteSample

section FeasibleRegions
variable {ι J S : Type*} [Fintype ι]

/-- Joint feasible region `ℱℛ` of a rank-one JCCP instance. -/
def feasibleRegion (P : RankOneJCCPProblem ι J S) : Set (ι → ℝ) :=
  {x : ι → ℝ | x ∈ P.X ∧ Set.ncard {s : S | x ∉ P.scenarioSet s} ≤ P.p}

theorem feasibleRegion_def (P : RankOneJCCPProblem ι J S) :
    P.feasibleRegion = {x : ι → ℝ | x ∈ P.X ∧ Set.ncard {s : S | x ∉ P.scenarioSet s} ≤ P.p} := by
  rfl

@[simp, grind =]
theorem mem_feasibleRegion_iff (P : RankOneJCCPProblem ι J S) (x : ι → ℝ) :
    x ∈ P.feasibleRegion ↔ x ∈ P.X ∧ Set.ncard {s : S | x ∉ P.scenarioSet s} ≤ P.p := by rfl

@[simp]
theorem toSAAMIPProblem_feasibleRegion (P : RankOneJCCPProblem ι J S) :
    P.toSAAMIPProblem.feasibleRegion = P.feasibleRegion := by ext x; simp

/-- Single-row relaxed feasible region `ℱℛ_j` associated with row `j`. -/
def rowFeasibleRegion (P : RankOneJCCPProblem ι J S) (j : J) : Set (ι → ℝ) :=
  {x : ι → ℝ | x ∈ P.X ∧ Set.ncard {s : S | x ∉ P.rowScenarioSet j s} ≤ P.p}

theorem rowFeasibleRegion_def (P : RankOneJCCPProblem ι J S) :
    P.rowFeasibleRegion = fun j ↦
      {x : ι → ℝ | x ∈ P.X ∧ Set.ncard {s : S | x ∉ P.rowScenarioSet j s} ≤ P.p} := by rfl

@[simp, grind =]
theorem mem_rowFeasibleRegion_iff (P : RankOneJCCPProblem ι J S) (j : J) (x : ι → ℝ) :
    x ∈ P.rowFeasibleRegion j ↔ x ∈ P.X ∧ Set.ncard {s : S | x ∉ P.rowScenarioSet j s} ≤ P.p := by
  rfl

theorem feasibleRegion_subset_iInter_rowFeasibleRegion [Finite S]
    (P : RankOneJCCPProblem ι J S) :
    P.feasibleRegion ⊆ ⋂ j : J, P.rowFeasibleRegion j := by
  intro x hxF
  rcases (mem_feasibleRegion_iff P x).mp hxF with ⟨hx, hcard⟩
  rw [Set.mem_iInter]
  intro j
  rw [mem_rowFeasibleRegion_iff]
  refine ⟨hx, (Set.ncard_le_ncard ?_).trans hcard⟩
  intro s hs hxs
  exact hs ((mem_rowScenarioSet_iff P j s x).mpr ((mem_scenarioSet_iff P s x).mp hxs j))

theorem feasibleRegion_eq_rowFeasibleRegion_of_unique [Unique J]
    (P : RankOneJCCPProblem ι J S) (j : J) :
    P.feasibleRegion = P.rowFeasibleRegion j := by
  have hscen : ∀ s : S, P.scenarioSet s = P.rowScenarioSet j s := by
    intro s
    ext x
    simp only [mem_scenarioSet_iff, mem_rowScenarioSet_iff]
    exact ⟨fun h ↦ h j, fun h j' ↦ Subsingleton.elim j' j ▸ h⟩
  ext x
  simp [hscen]

end FeasibleRegions

section FiniteSampleProjections
variable {ι J S : Type*} [Fintype ι] [Fintype S]

theorem mem_feasibleRegion_iff_card_satisfied (P : RankOneJCCPProblem ι J S) (x : ι → ℝ) :
    x ∈ P.feasibleRegion ↔
      x ∈ P.X ∧ Fintype.card S - P.p ≤ Set.ncard {s : S | x ∈ P.scenarioSet s} := by
  rw [← P.toSAAMIPProblem_feasibleRegion, P.toSAAMIPProblem.mem_feasibleRegion_iff_card_satisfied]
  simp

theorem mipProjX_subset_feasibleRegion (P : RankOneJCCPProblem ι J S) (M : J → S → ℝ) :
    P.mipProjX M ⊆ P.feasibleRegion := by
  rw [← P.toSAAMIPProblem_mipProjX, ← P.toSAAMIPProblem_feasibleRegion]
  exact P.toSAAMIPProblem.mipProjX_subset_feasibleRegion M

theorem mipProjX_eq_feasibleRegion (P : RankOneJCCPProblem ι J S)
    {M : J → S → ℝ} (hM : P.IsValidBigM M) :
    P.mipProjX M = P.feasibleRegion := by
  rw [← P.toSAAMIPProblem_mipProjX, ← P.toSAAMIPProblem_feasibleRegion]
  exact P.toSAAMIPProblem.mipProjX_eq_feasibleRegion
    ((P.isValidBigM_iff_toSAAMIPProblem M).mp hM)

theorem mem_rowFeasibleRegion_iff_card_satisfied (P : RankOneJCCPProblem ι J S) (j : J)
    (x : ι → ℝ) :
    x ∈ P.rowFeasibleRegion j ↔
      x ∈ P.X ∧ Fintype.card S - P.p ≤ Set.ncard {s : S | x ∈ P.rowScenarioSet j s} := by
  rw [mem_rowFeasibleRegion_iff]
  have hsum := ncard_add_ncard_compl_pred (fun s : S ↦ x ∈ P.rowScenarioSet j s)
  constructor <;> rintro ⟨hx, h⟩ <;> refine ⟨hx, ?_⟩ <;> omega

/-- Single-row MIP `(x, y)` feasibility for row `j` with scenario constants `Mj : S → ℝ`. -/
def IsRowMIPFeasible (P : RankOneJCCPProblem ι J S) (j : J) (Mj : S → ℝ)
    (x : ι → ℝ) (y : S → ℝ) : Prop :=
  x ∈ P.X ∧
    (∀ s : S, P.Ω j s * (P.aHat j ⬝ᵥ x) - P.b j s + (x ⬝ᵥ P.aZero j) ≤ Mj s * y s) ∧
    (∑ s : S, y s ≤ (P.p : ℝ)) ∧ (∀ s : S, Optimization.IsBinary (y s))

theorem isRowMIPFeasible_def (P : RankOneJCCPProblem ι J S) (j : J) (Mj : S → ℝ) :
    P.IsRowMIPFeasible j Mj = fun x y ↦
      x ∈ P.X ∧
        (∀ s : S, P.Ω j s * (P.aHat j ⬝ᵥ x) - P.b j s + (x ⬝ᵥ P.aZero j) ≤ Mj s * y s) ∧
        (∑ s : S, y s ≤ (P.p : ℝ)) ∧ (∀ s : S, Optimization.IsBinary (y s)) := by rfl

@[simp, grind =]
theorem isRowMIPFeasible_iff (P : RankOneJCCPProblem ι J S) (j : J) (Mj : S → ℝ)
    (x : ι → ℝ) (y : S → ℝ) :
    P.IsRowMIPFeasible j Mj x y ↔
      x ∈ P.X ∧
        (∀ s : S, P.Ω j s * (P.aHat j ⬝ᵥ x) - P.b j s + (x ⬝ᵥ P.aZero j) ≤ Mj s * y s) ∧
        (∑ s : S, y s ≤ (P.p : ℝ)) ∧ (∀ s : S, Optimization.IsBinary (y s)) := by rfl

/-- Projection onto `x` of the single-row Big-$M$ MIP feasible set for row `j`. -/
def rowMIPProjX (P : RankOneJCCPProblem ι J S) (j : J) (Mj : S → ℝ) : Set (ι → ℝ) :=
  {x : ι → ℝ | ∃ y : S → ℝ, P.IsRowMIPFeasible j Mj x y}

theorem rowMIPProjX_def (P : RankOneJCCPProblem ι J S) :
    P.rowMIPProjX = fun j Mj ↦ {x : ι → ℝ | ∃ y : S → ℝ, P.IsRowMIPFeasible j Mj x y} := by rfl

@[simp, grind =]
theorem mem_rowMIPProjX_iff (P : RankOneJCCPProblem ι J S) (j : J) (Mj : S → ℝ) (x : ι → ℝ) :
    x ∈ P.rowMIPProjX j Mj ↔ ∃ y : S → ℝ, P.IsRowMIPFeasible j Mj x y := by rfl

theorem rowMIPProjX_subset_rowFeasibleRegion (P : RankOneJCCPProblem ι J S) (j : J)
    (Mj : S → ℝ) : P.rowMIPProjX j Mj ⊆ P.rowFeasibleRegion j := by
  have hproj : P.rowMIPProjX j Mj = (P.singleRowProblem j).mipProjX (fun _ ↦ Mj) := by
    ext x; simp [singleRowProblem]
  have hfeas : P.rowFeasibleRegion j = (P.singleRowProblem j).feasibleRegion := by
    ext x; simp [singleRowProblem]
  rw [hproj, hfeas]
  exact (P.singleRowProblem j).mipProjX_subset_feasibleRegion (fun _ ↦ Mj)

theorem rowMIPProjX_eq_rowFeasibleRegion (P : RankOneJCCPProblem ι J S) (j : J)
    {Mj : S → ℝ} (hM : P.IsValidRowBigM j Mj) :
    P.rowMIPProjX j Mj = P.rowFeasibleRegion j := by
  have hproj : P.rowMIPProjX j Mj = (P.singleRowProblem j).mipProjX (fun _ ↦ Mj) := by
    ext x; simp [singleRowProblem]
  have hfeas : P.rowFeasibleRegion j = (P.singleRowProblem j).feasibleRegion := by
    ext x; simp [singleRowProblem]
  rw [hproj, hfeas]
  apply (P.singleRowProblem j).mipProjX_eq_feasibleRegion
  rw [isValidBigM_iff]
  intro x hx _ s
  exact (isValidRowBigM_iff P j Mj).mp hM x hx s

end FiniteSampleProjections

end RankOneJCCPProblem

/-! ### Affine lines, incidence predicates, scores, and geometric and functional k-envelopes -/

/-- Evaluation `ω * z - b` of a scenario affine line with slope `ω` and intercept shift `b`. -/
def affineLineEval (ω b z : ℝ) : ℝ := ω * z - b

theorem affineLineEval_def : affineLineEval = fun ω b z ↦ ω * z - b := by rfl

@[simp, grind =]
theorem affineLineEval_apply (ω b z : ℝ) : affineLineEval ω b z = ω * z - b := by rfl

theorem continuous_affineLineEval (ω b : ℝ) : Continuous (affineLineEval ω b) := by
  rw [affineLineEval_def]
  fun_prop

/-- Point `pt = (z, t)` lies strictly below the line `t = ω * z - b`. -/
def PointLiesBelowLine (ω b : ℝ) (pt : ℝ × ℝ) : Prop := pt.2 < affineLineEval ω b pt.1

theorem pointLiesBelowLine_def (ω b : ℝ) :
    PointLiesBelowLine ω b = fun pt ↦ pt.2 < affineLineEval ω b pt.1 := by rfl

@[simp, grind =]
theorem pointLiesBelowLine_iff (ω b : ℝ) (pt : ℝ × ℝ) :
    PointLiesBelowLine ω b pt ↔ pt.2 < affineLineEval ω b pt.1 := by rfl

/-- Point `pt = (z, t)` lies on the line `t = ω * z - b`. -/
def PointLiesOnLine (ω b : ℝ) (pt : ℝ × ℝ) : Prop := pt.2 = affineLineEval ω b pt.1

theorem pointLiesOnLine_def (ω b : ℝ) :
    PointLiesOnLine ω b = fun pt ↦ pt.2 = affineLineEval ω b pt.1 := by rfl

@[simp, grind =]
theorem pointLiesOnLine_iff (ω b : ℝ) (pt : ℝ × ℝ) :
    PointLiesOnLine ω b pt ↔ pt.2 = affineLineEval ω b pt.1 := by rfl

/-- Point `pt = (z, t)` lies strictly above the line `t = ω * z - b`. -/
def PointLiesAboveLine (ω b : ℝ) (pt : ℝ × ℝ) : Prop := affineLineEval ω b pt.1 < pt.2

theorem pointLiesAboveLine_def (ω b : ℝ) :
    PointLiesAboveLine ω b = fun pt ↦ affineLineEval ω b pt.1 < pt.2 := by rfl

@[simp, grind =]
theorem pointLiesAboveLine_iff (ω b : ℝ) (pt : ℝ × ℝ) :
    PointLiesAboveLine ω b pt ↔ affineLineEval ω b pt.1 < pt.2 := by rfl

/-- Line `t = ω * z - b` lies strictly above `pt = (z, t)`. -/
def LineLiesAbovePoint (ω b : ℝ) (pt : ℝ × ℝ) : Prop := pt.2 < affineLineEval ω b pt.1

theorem lineLiesAbovePoint_def (ω b : ℝ) :
    LineLiesAbovePoint ω b = fun pt ↦ pt.2 < affineLineEval ω b pt.1 := by rfl

@[simp, grind =]
theorem lineLiesAbovePoint_iff (ω b : ℝ) (pt : ℝ × ℝ) :
    LineLiesAbovePoint ω b pt ↔ pt.2 < affineLineEval ω b pt.1 := by rfl

theorem lineLiesAbovePoint_iff_pointLiesBelowLine (ω b : ℝ) (pt : ℝ × ℝ) :
    LineLiesAbovePoint ω b pt ↔ PointLiesBelowLine ω b pt := by rfl

/-- Line `t = ω * z - b` contains `pt = (z, t)`. -/
def LineContainsPoint (ω b : ℝ) (pt : ℝ × ℝ) : Prop := pt.2 = affineLineEval ω b pt.1

theorem lineContainsPoint_def (ω b : ℝ) :
    LineContainsPoint ω b = fun pt ↦ pt.2 = affineLineEval ω b pt.1 := by rfl

@[simp, grind =]
theorem lineContainsPoint_iff (ω b : ℝ) (pt : ℝ × ℝ) :
    LineContainsPoint ω b pt ↔ pt.2 = affineLineEval ω b pt.1 := by rfl

theorem lineContainsPoint_iff_pointLiesOnLine (ω b : ℝ) (pt : ℝ × ℝ) :
    LineContainsPoint ω b pt ↔ PointLiesOnLine ω b pt := by rfl

/-- Line `t = ω * z - b` lies strictly below `pt = (z, t)`. -/
def LineLiesBelowPoint (ω b : ℝ) (pt : ℝ × ℝ) : Prop := affineLineEval ω b pt.1 < pt.2

theorem lineLiesBelowPoint_def (ω b : ℝ) :
    LineLiesBelowPoint ω b = fun pt ↦ affineLineEval ω b pt.1 < pt.2 := by rfl

@[simp, grind =]
theorem lineLiesBelowPoint_iff (ω b : ℝ) (pt : ℝ × ℝ) :
    LineLiesBelowPoint ω b pt ↔ affineLineEval ω b pt.1 < pt.2 := by rfl

theorem lineLiesBelowPoint_iff_pointLiesAboveLine (ω b : ℝ) (pt : ℝ × ℝ) :
    LineLiesBelowPoint ω b pt ↔ PointLiesAboveLine ω b pt := by rfl

/-- Point `pt` belongs to the line family `(Ω, b)` if at least one line in the family contains
`pt`. -/
def PointBelongsToLineFamily {S : Type*} (Ω b : S → ℝ) (pt : ℝ × ℝ) : Prop :=
  ∃ s : S, PointLiesOnLine (Ω s) (b s) pt

theorem pointBelongsToLineFamily_def {S : Type*} (Ω b : S → ℝ) :
    PointBelongsToLineFamily Ω b = fun pt ↦ ∃ s : S, PointLiesOnLine (Ω s) (b s) pt := by rfl

@[simp, grind =]
theorem pointBelongsToLineFamily_iff {S : Type*} (Ω b : S → ℝ) (pt : ℝ × ℝ) :
    PointBelongsToLineFamily Ω b pt ↔ ∃ s : S, pt.2 = affineLineEval (Ω s) (b s) pt.1 := by
  simp only [PointBelongsToLineFamily, pointLiesOnLine_iff]

section LineEnvelopeDefs
variable {S : Type*}

/-- Lower score of a planar point `pt`: number of lines in the family `(Ω, b)` lying strictly
below `pt`. -/
noncomputable def lowerLineScore (Ω b : S → ℝ) (pt : ℝ × ℝ) : ℕ :=
  Set.ncard {s : S | LineLiesBelowPoint (Ω s) (b s) pt}

theorem lowerLineScore_def (Ω b : S → ℝ) :
    lowerLineScore Ω b = fun pt ↦ Set.ncard {s : S | LineLiesBelowPoint (Ω s) (b s) pt} := by rfl

@[simp, grind =]
theorem lowerLineScore_apply (Ω b : S → ℝ) (pt : ℝ × ℝ) :
    lowerLineScore Ω b pt = Set.ncard {s : S | affineLineEval (Ω s) (b s) pt.1 < pt.2} := by rfl

/-- Upper score of a planar point `pt`: number of lines in the family `(Ω, b)` lying strictly
above `pt`. -/
noncomputable def upperLineScore (Ω b : S → ℝ) (pt : ℝ × ℝ) : ℕ :=
  Set.ncard {s : S | LineLiesAbovePoint (Ω s) (b s) pt}

theorem upperLineScore_def (Ω b : S → ℝ) :
    upperLineScore Ω b = fun pt ↦ Set.ncard {s : S | LineLiesAbovePoint (Ω s) (b s) pt} := by rfl

@[simp, grind =]
theorem upperLineScore_apply (Ω b : S → ℝ) (pt : ℝ × ℝ) :
    upperLineScore Ω b pt = Set.ncard {s : S | pt.2 < affineLineEval (Ω s) (b s) pt.1} := by rfl

/-- Geometric `k`-lower envelope (also called `k`-level) of the line family `(Ω, b)`: closure of
the set of points belonging to the line family whose lower score satisfies `score + 1 = k`. -/
def kLowerEnvelopeSet (Ω b : S → ℝ) (k : ℕ) : Set (ℝ × ℝ) :=
  closure {pt : ℝ × ℝ | PointBelongsToLineFamily Ω b pt ∧ lowerLineScore Ω b pt + 1 = k}

theorem kLowerEnvelopeSet_def (Ω b : S → ℝ) :
    kLowerEnvelopeSet Ω b = fun k ↦
      closure {pt : ℝ × ℝ | PointBelongsToLineFamily Ω b pt ∧ lowerLineScore Ω b pt + 1 = k} := by
  rfl

@[simp, grind =]
theorem mem_kLowerEnvelopeSet_iff (Ω b : S → ℝ) (k : ℕ) (pt : ℝ × ℝ) :
    pt ∈ kLowerEnvelopeSet Ω b k ↔
      pt ∈ closure {q : ℝ × ℝ |
        PointBelongsToLineFamily Ω b q ∧ lowerLineScore Ω b q + 1 = k} := by
  rfl

theorem isClosed_kLowerEnvelopeSet (Ω b : S → ℝ) (k : ℕ) :
    IsClosed (kLowerEnvelopeSet Ω b k) := by
  rw [kLowerEnvelopeSet_def]
  exact isClosed_closure

@[simp]
theorem kLowerEnvelopeSet_zero (Ω b : S → ℝ) : kLowerEnvelopeSet Ω b 0 = ∅ := by
  simp [kLowerEnvelopeSet_def]

/-- Geometric `k`-upper envelope of the line family `(Ω, b)`: closure of the set of points
belonging to the line family whose upper score satisfies `score + 1 = k`. -/
def kUpperEnvelopeSet (Ω b : S → ℝ) (k : ℕ) : Set (ℝ × ℝ) :=
  closure {pt : ℝ × ℝ | PointBelongsToLineFamily Ω b pt ∧ upperLineScore Ω b pt + 1 = k}

theorem kUpperEnvelopeSet_def (Ω b : S → ℝ) :
    kUpperEnvelopeSet Ω b = fun k ↦
      closure {pt : ℝ × ℝ | PointBelongsToLineFamily Ω b pt ∧ upperLineScore Ω b pt + 1 = k} := by
  rfl

@[simp, grind =]
theorem mem_kUpperEnvelopeSet_iff (Ω b : S → ℝ) (k : ℕ) (pt : ℝ × ℝ) :
    pt ∈ kUpperEnvelopeSet Ω b k ↔
      pt ∈ closure {q : ℝ × ℝ |
        PointBelongsToLineFamily Ω b q ∧ upperLineScore Ω b q + 1 = k} := by
  rfl

theorem isClosed_kUpperEnvelopeSet (Ω b : S → ℝ) (k : ℕ) :
    IsClosed (kUpperEnvelopeSet Ω b k) := by
  rw [kUpperEnvelopeSet_def]
  exact isClosed_closure

@[simp]
theorem kUpperEnvelopeSet_zero (Ω b : S → ℝ) : kUpperEnvelopeSet Ω b 0 = ∅ := by
  simp [kUpperEnvelopeSet_def]

/-- Functional `k`-upper envelope `U^k(z)`: for `1 ≤ k ≤ Fintype.card S`, the `k`-th largest
value among `affineLineEval (Ω s) (b s) z` across `s : S`. -/
noncomputable def kUpperEnvelopeFun (Ω b : S → ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  sSup {t : ℝ | k ≤ Set.ncard {s : S | t ≤ affineLineEval (Ω s) (b s) z}}

theorem kUpperEnvelopeFun_def (Ω b : S → ℝ) :
    kUpperEnvelopeFun Ω b = fun k z ↦
      sSup {t : ℝ | k ≤ Set.ncard {s : S | t ≤ affineLineEval (Ω s) (b s) z}} := by rfl

theorem kUpperEnvelopeFun_apply (Ω b : S → ℝ) (k : ℕ) (z : ℝ) :
    kUpperEnvelopeFun Ω b k z =
      sSup {t : ℝ | k ≤ Set.ncard {s : S | t ≤ affineLineEval (Ω s) (b s) z}} := by rfl

@[simp]
theorem kUpperEnvelopeFun_zero (Ω b : S → ℝ) (z : ℝ) :
    kUpperEnvelopeFun Ω b 0 z = 0 := by
  simp [kUpperEnvelopeFun_apply]

/-- Functional `k`-lower envelope: for `1 ≤ k ≤ Fintype.card S`, the `k`-th smallest value among
`affineLineEval (Ω s) (b s) z` across `s : S`. -/
noncomputable def kLowerEnvelopeFun (Ω b : S → ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  sInf {t : ℝ | k ≤ Set.ncard {s : S | affineLineEval (Ω s) (b s) z ≤ t}}

theorem kLowerEnvelopeFun_def (Ω b : S → ℝ) :
    kLowerEnvelopeFun Ω b = fun k z ↦
      sInf {t : ℝ | k ≤ Set.ncard {s : S | affineLineEval (Ω s) (b s) z ≤ t}} := by rfl

theorem kLowerEnvelopeFun_apply (Ω b : S → ℝ) (k : ℕ) (z : ℝ) :
    kLowerEnvelopeFun Ω b k z =
      sInf {t : ℝ | k ≤ Set.ncard {s : S | affineLineEval (Ω s) (b s) z ≤ t}} := by rfl

@[simp]
theorem kLowerEnvelopeFun_zero (Ω b : S → ℝ) (z : ℝ) :
    kLowerEnvelopeFun Ω b 0 z = 0 := by
  simp [kLowerEnvelopeFun_apply]

end LineEnvelopeDefs

section LineEnvelopesFintype
variable {S : Type*} [Fintype S]

/-- For every point `pt`, the numbers of lines strictly below `pt`, containing `pt`, and strictly
above `pt` sum to `Fintype.card S`. -/
theorem lowerLineScore_add_onLine_add_upperLineScore (Ω b : S → ℝ) (pt : ℝ × ℝ) :
    lowerLineScore Ω b pt + Set.ncard {s : S | PointLiesOnLine (Ω s) (b s) pt} +
        upperLineScore Ω b pt = Fintype.card S := by
  let A : Set S := {s : S | affineLineEval (Ω s) (b s) pt.1 < pt.2}
  let B : Set S := {s : S | pt.2 = affineLineEval (Ω s) (b s) pt.1}
  let C : Set S := {s : S | pt.2 < affineLineEval (Ω s) (b s) pt.1}
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun s (ha : _ < _) (hb : _ = _) ↦ by linarith
  have hABC : Disjoint (A ∪ B) C := Set.disjoint_left.mpr fun s hab (hc : _ < _) ↦ by
    rcases hab with (ha : _ < _) | (hb : _ = _) <;> linarith
  have huniv : (A ∪ B) ∪ C = Set.univ := by
    ext s
    simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, C, Set.mem_ofPred]
    rcases lt_trichotomy (affineLineEval (Ω s) (b s) pt.1) pt.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h.symm)
    · exact Or.inr h
  rw [lowerLineScore_apply, upperLineScore_apply]
  have hB : {s : S | PointLiesOnLine (Ω s) (b s) pt} = B := by ext s; simp [B]
  rw [hB]
  change A.ncard + B.ncard + C.ncard = Fintype.card S
  rw [← Set.ncard_union_eq hAB (Set.toFinite A) (Set.toFinite B),
    ← Set.ncard_union_eq hABC (Set.toFinite (A ∪ B)) (Set.toFinite C), huniv, Set.ncard_univ]
  exact Nat.card_eq_fintype_card

@[simp]
theorem kUpperEnvelopeFun_of_card_lt (Ω b : S → ℝ) {k : ℕ} (hk : Fintype.card S < k) (z : ℝ) :
    kUpperEnvelopeFun Ω b k z = 0 := by
  have hempty : {t : ℝ | k ≤ Set.ncard {s : S | t ≤ affineLineEval (Ω s) (b s) z}} = ∅ := by
    ext t
    simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_le]
    have hle : Set.ncard {s : S | t ≤ affineLineEval (Ω s) (b s) z} ≤ Fintype.card S := by
      simpa [Nat.card_eq_fintype_card] using
        Set.ncard_le_ncard (Set.subset_univ {s : S | t ≤ affineLineEval (Ω s) (b s) z})
    exact hle.trans_lt hk
  rw [kUpperEnvelopeFun_apply, hempty, Real.sSup_empty]

private noncomputable def kthLargestMinimax (v : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) : ℝ :=
  let F := (Finset.univ : Finset S).powersetCard k
  have hF : F.attach.Nonempty :=
    Finset.attach_nonempty_iff.mpr (Finset.powersetCard_nonempty.mpr (by simpa using hk2))
  F.attach.sup' hF fun T ↦
    have hT : T.1.Nonempty := Finset.card_pos.mp (by
      have hc := (Finset.mem_powersetCard.mp T.2).2
      omega)
    T.1.inf' hT v

private lemma le_kthLargestMinimax_iff (v : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) (t : ℝ) :
    t ≤ kthLargestMinimax v hk1 hk2 ↔ k ≤ Set.ncard {s : S | t ≤ v s} := by
  classical
  dsimp [kthLargestMinimax]
  rw [Finset.le_sup'_iff, ncard_setOf_eq_card_filter]
  let U : Finset S := Finset.univ.filter (fun s ↦ t ≤ v s)
  constructor
  · rintro ⟨⟨T, hTF⟩, _, hTle⟩
    rw [Finset.le_inf'_iff] at hTle
    have hTU : T ⊆ U := fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ s, hTle s hs⟩
    have hc : T.card = k := (Finset.mem_powersetCard.mp hTF).2
    exact hc ▸ Finset.card_le_card hTU
  · intro hkU
    obtain ⟨T, hTU, hc⟩ := Finset.exists_subset_card_eq hkU
    have hTF : T ∈ (Finset.univ : Finset S).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hc⟩
    refine ⟨⟨T, hTF⟩, Finset.mem_attach _ _, ?_⟩
    rw [Finset.le_inf'_iff]
    exact fun s hs ↦ (Finset.mem_filter.mp (hTU hs)).2

private lemma kUpperEnvelopeFun_eq_minimax (Ω b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) (z : ℝ) :
    kUpperEnvelopeFun Ω b k z =
      kthLargestMinimax (fun s ↦ affineLineEval (Ω s) (b s) z) hk1 hk2 := by
  rw [kUpperEnvelopeFun_apply]
  exact IsGreatest.csSup_eq
    ⟨(le_kthLargestMinimax_iff _ hk1 hk2 _).mp le_rfl,
      fun t ht ↦ (le_kthLargestMinimax_iff _ hk1 hk2 t).mpr ht⟩

/-- Lower-bound threshold characterization of `kUpperEnvelopeFun`: `t ≤ U^k(z)` if and only if at
least `k` lines satisfy `t ≤ affineLineEval (Ω s) (b s) z`. -/
theorem le_kUpperEnvelopeFun_iff (Ω b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) (z t : ℝ) :
    t ≤ kUpperEnvelopeFun Ω b k z ↔
      k ≤ Set.ncard {s : S | t ≤ affineLineEval (Ω s) (b s) z} := by
  rw [kUpperEnvelopeFun_eq_minimax Ω b hk1 hk2 z]
  exact le_kthLargestMinimax_iff _ hk1 hk2 t

/-- Upper-bound threshold characterization of `kUpperEnvelopeFun`: `U^k(z) ≤ t` if and only if
fewer than `k` lines satisfy `t < affineLineEval (Ω s) (b s) z`. -/
theorem kUpperEnvelopeFun_le_iff (Ω b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) (z t : ℝ) :
    kUpperEnvelopeFun Ω b k z ≤ t ↔
      Set.ncard {s : S | t < affineLineEval (Ω s) (b s) z} < k := by
  classical
  rw [kUpperEnvelopeFun_eq_minimax Ω b hk1 hk2 z]
  dsimp [kthLargestMinimax]
  rw [Finset.sup'_le_iff, ncard_setOf_eq_card_filter, ← not_le]
  let U : Finset S := Finset.univ.filter (fun s ↦ t < affineLineEval (Ω s) (b s) z)
  constructor
  · intro h hkU
    obtain ⟨T, hTU, hc⟩ := Finset.exists_subset_card_eq hkU
    have hTF : T ∈ (Finset.univ : Finset S).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hc⟩
    have hle := h ⟨T, hTF⟩ (Finset.mem_attach _ _)
    have hlt : t < T.inf' (Finset.card_pos.mp (by omega))
        (fun s ↦ affineLineEval (Ω s) (b s) z) := by
      rw [Finset.lt_inf'_iff]
      exact fun s hs ↦ (Finset.mem_filter.mp (hTU hs)).2
    exact (hle.trans_lt hlt).false
  · rintro hnot ⟨T, hTF⟩ _
    by_contra! hlt
    rw [Finset.lt_inf'_iff] at hlt
    have hTU : T ⊆ U := fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ s, hlt s hs⟩
    have hc : T.card = k := (Finset.mem_powersetCard.mp hTF).2
    exact hnot (hc ▸ Finset.card_le_card hTU)

/-- At every `z`, the `k`-upper envelope value `U^k(z)` is attained by some line `s : S`. -/
theorem exists_eq_kUpperEnvelopeFun (Ω b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) (z : ℝ) :
    ∃ s : S, kUpperEnvelopeFun Ω b k z = affineLineEval (Ω s) (b s) z := by
  rw [kUpperEnvelopeFun_eq_minimax Ω b hk1 hk2 z]
  dsimp [kthLargestMinimax]
  obtain ⟨⟨T, hTF⟩, _, hsup⟩ := Finset.exists_mem_eq_sup'
    (Finset.attach_nonempty_iff.mpr (Finset.powersetCard_nonempty.mpr (by simpa using hk2)))
    (fun T : {T // T ∈ (Finset.univ : Finset S).powersetCard k} ↦
      T.1.inf' (Finset.card_pos.mp (by have hc := (Finset.mem_powersetCard.mp T.2).2; omega))
        (fun s ↦ affineLineEval (Ω s) (b s) z))
  have hT : T.Nonempty :=
    Finset.card_pos.mp (by have hc := (Finset.mem_powersetCard.mp hTF).2; omega)
  obtain ⟨s, _, hinf⟩ := Finset.exists_mem_eq_inf' hT (fun s ↦ affineLineEval (Ω s) (b s) z)
  exact ⟨s, hsup.trans hinf⟩

theorem pointBelongsToLineFamily_kUpperEnvelopeFun (Ω b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) (z : ℝ) :
    PointBelongsToLineFamily Ω b (z, kUpperEnvelopeFun Ω b k z) := by
  rw [pointBelongsToLineFamily_iff]
  exact exists_eq_kUpperEnvelopeFun Ω b hk1 hk2 z

theorem upperLineScore_kUpperEnvelopeFun_lt (Ω b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) (z : ℝ) :
    upperLineScore Ω b (z, kUpperEnvelopeFun Ω b k z) < k := by
  rw [upperLineScore_apply]
  exact (kUpperEnvelopeFun_le_iff Ω b hk1 hk2 z (kUpperEnvelopeFun Ω b k z)).mp le_rfl

@[simp]
theorem kLowerEnvelopeFun_of_card_lt (Ω b : S → ℝ) {k : ℕ} (hk : Fintype.card S < k) (z : ℝ) :
    kLowerEnvelopeFun Ω b k z = 0 := by
  have hempty : {t : ℝ | k ≤ Set.ncard {s : S | affineLineEval (Ω s) (b s) z ≤ t}} = ∅ := by
    ext t
    simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_le]
    have hle : Set.ncard {s : S | affineLineEval (Ω s) (b s) z ≤ t} ≤ Fintype.card S := by
      simpa [Nat.card_eq_fintype_card] using
        Set.ncard_le_ncard (Set.subset_univ {s : S | affineLineEval (Ω s) (b s) z ≤ t})
    exact hle.trans_lt hk
  rw [kLowerEnvelopeFun_apply, hempty, Real.sInf_empty]

private lemma ncard_gt_lt_sub_iff_le_ncard_le (v : S → ℝ) {k : ℕ}
    (hk2 : k ≤ Fintype.card S) (t : ℝ) :
    Set.ncard {s : S | t < v s} < Fintype.card S + 1 - k ↔
      k ≤ Set.ncard {s : S | v s ≤ t} := by
  have hsum := ncard_add_ncard_compl_pred (fun s : S ↦ v s ≤ t)
  have hlt_eq : {s : S | t < v s} = {s : S | ¬ v s ≤ t} := by
    ext s
    simp only [Set.mem_ofPred, not_le]
  rw [hlt_eq]
  omega

/-- Order-statistic duality between `kLowerEnvelopeFun` and `kUpperEnvelopeFun`: the `k`-th
smallest line value equals the `(Fintype.card S + 1 - k)`-th largest line value. -/
theorem kLowerEnvelopeFun_eq_kUpperEnvelopeFun (Ω b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) (z : ℝ) :
    kLowerEnvelopeFun Ω b k z = kUpperEnvelopeFun Ω b (Fintype.card S + 1 - k) z := by
  have hk1' : 1 ≤ Fintype.card S + 1 - k := by omega
  have hk2' : Fintype.card S + 1 - k ≤ Fintype.card S := by omega
  set u := kUpperEnvelopeFun Ω b (Fintype.card S + 1 - k) z
  have hiff : ∀ t : ℝ, u ≤ t ↔ k ≤ Set.ncard {s : S | affineLineEval (Ω s) (b s) z ≤ t} := by
    intro t
    rw [kUpperEnvelopeFun_le_iff Ω b hk1' hk2' z t]
    exact ncard_gt_lt_sub_iff_le_ncard_le (fun s ↦ affineLineEval (Ω s) (b s) z) hk2 t
  rw [kLowerEnvelopeFun_apply]
  exact IsLeast.csInf_eq ⟨(hiff u).mp le_rfl, fun t ht ↦ (hiff t).mpr ht⟩

theorem kLowerEnvelopeFun_le_iff (Ω b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) (z t : ℝ) :
    kLowerEnvelopeFun Ω b k z ≤ t ↔
      k ≤ Set.ncard {s : S | affineLineEval (Ω s) (b s) z ≤ t} := by
  rw [kLowerEnvelopeFun_eq_kUpperEnvelopeFun Ω b hk1 hk2 z,
    kUpperEnvelopeFun_le_iff Ω b (by omega) (by omega) z t]
  exact ncard_gt_lt_sub_iff_le_ncard_le (fun s ↦ affineLineEval (Ω s) (b s) z) hk2 t

theorem le_kLowerEnvelopeFun_iff (Ω b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) (z t : ℝ) :
    t ≤ kLowerEnvelopeFun Ω b k z ↔
      Set.ncard {s : S | affineLineEval (Ω s) (b s) z < t} < k := by
  rw [kLowerEnvelopeFun_eq_kUpperEnvelopeFun Ω b hk1 hk2 z,
    le_kUpperEnvelopeFun_iff Ω b (by omega) (by omega) z t]
  have hsum := ncard_add_ncard_compl_pred (fun s : S ↦ affineLineEval (Ω s) (b s) z < t)
  have hle_eq :
      {s : S | t ≤ affineLineEval (Ω s) (b s) z} =
        {s : S | ¬ affineLineEval (Ω s) (b s) z < t} := by
    ext s
    simp only [Set.mem_ofPred, not_lt]
  rw [hle_eq]
  omega

theorem exists_eq_kLowerEnvelopeFun (Ω b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) (z : ℝ) :
    ∃ s : S, kLowerEnvelopeFun Ω b k z = affineLineEval (Ω s) (b s) z := by
  rw [kLowerEnvelopeFun_eq_kUpperEnvelopeFun Ω b hk1 hk2 z]
  exact exists_eq_kUpperEnvelopeFun Ω b (by omega) (by omega) z

theorem pointBelongsToLineFamily_kLowerEnvelopeFun (Ω b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) (z : ℝ) :
    PointBelongsToLineFamily Ω b (z, kLowerEnvelopeFun Ω b k z) := by
  rw [pointBelongsToLineFamily_iff]
  exact exists_eq_kLowerEnvelopeFun Ω b hk1 hk2 z

theorem lowerLineScore_kLowerEnvelopeFun_lt (Ω b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) (z : ℝ) :
    lowerLineScore Ω b (z, kLowerEnvelopeFun Ω b k z) < k := by
  rw [lowerLineScore_apply]
  exact (le_kLowerEnvelopeFun_iff Ω b hk1 hk2 z (kLowerEnvelopeFun Ω b k z)).mp le_rfl

end LineEnvelopesFintype

section LineEnvelopesFinite
variable {S : Type*} [Finite S]

/-- The `k`-upper envelope function `z ↦ kUpperEnvelopeFun Ω b k z` is continuous on `ℝ`. -/
theorem continuous_kUpperEnvelopeFun (Ω b : S → ℝ) (k : ℕ) :
    Continuous (kUpperEnvelopeFun Ω b k) := by
  let _ : Fintype S := Fintype.ofFinite S
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [show kUpperEnvelopeFun Ω b 0 = fun _ ↦ 0 from funext (kUpperEnvelopeFun_zero Ω b)]
    exact continuous_const
  · rcases lt_or_ge (Fintype.card S) k with hk | hk2
    · rw [show kUpperEnvelopeFun Ω b k = fun _ ↦ 0 from
          funext (kUpperEnvelopeFun_of_card_lt Ω b hk)]
      exact continuous_const
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      rw [show kUpperEnvelopeFun Ω b k = fun z ↦
          kthLargestMinimax (fun s ↦ affineLineEval (Ω s) (b s) z) hk1 hk2 from
        funext (kUpperEnvelopeFun_eq_minimax Ω b hk1 hk2)]
      dsimp [kthLargestMinimax]
      exact Continuous.finset_sup'_apply _ fun T _ ↦
        Continuous.finset_inf'_apply _ fun s _ ↦ continuous_affineLineEval (Ω s) (b s)

/-- The `k`-lower envelope function `z ↦ kLowerEnvelopeFun Ω b k z` is continuous on `ℝ`. -/
theorem continuous_kLowerEnvelopeFun (Ω b : S → ℝ) (k : ℕ) :
    Continuous (kLowerEnvelopeFun Ω b k) := by
  let _ : Fintype S := Fintype.ofFinite S
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [show kLowerEnvelopeFun Ω b 0 = fun _ ↦ 0 from funext (kLowerEnvelopeFun_zero Ω b)]
    exact continuous_const
  · rcases lt_or_ge (Fintype.card S) k with hk | hk2
    · rw [show kLowerEnvelopeFun Ω b k = fun _ ↦ 0 from
          funext (kLowerEnvelopeFun_of_card_lt Ω b hk)]
      exact continuous_const
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      rw [show kLowerEnvelopeFun Ω b k =
          kUpperEnvelopeFun Ω b (Fintype.card S + 1 - k) from
        funext (kLowerEnvelopeFun_eq_kUpperEnvelopeFun Ω b hk1 hk2)]
      exact continuous_kUpperEnvelopeFun Ω b (Fintype.card S + 1 - k)

end LineEnvelopesFinite

end Papers.arxiv_2205_03370
