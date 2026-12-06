module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Jessica Lazarus, Alexandre
   Bayen, Marco Pavone, "Credit-Based Congestion Pricing: Equilibrium Properties and Optimal
   Scheme Design", arXiv:2210.15907 (v1), https://arxiv.org/abs/2210.15907v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.ParametricVariationalInequality
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Algebra.Monoid

/-!
# Credit-Based Congestion Pricing Model and Individual Optimization Problems

This module defines the mixed-economy non-atomic congestion game model from Section 3 of
Jalota, Lazarus, Bayen, and Pavone (`arXiv:2210.15907v1`), stated on `EuclideanSpace ℝ` carriers
compatible with `PaperLib.Optimization.GameTheory.ParametricVariationalInequality`:

- Two-edge Pigou network (`Fin 2`, with `0` denoting the tolled express lane and `1` denoting the
  untolled general-purpose lanes) over `T : ℕ` periods (`Fin T`).
- Finite eligible (`GE`) and ineligible (`GI`) user groups combined via `GE ⊕ GI`.
- Feasible user flows `UserFlow T`, group-indexed flow vectors `Flow GE GI T`, and aggregate
  edge flows `EdgeFlow T`, with `feasibleFlows` built via `GameTheory.blockProductSet`.
- Individual optimization problems for ineligible and eligible user groups, the travel
  bang-per-buck ratio (`travelBangPerBuck`), and both the repaired CBCP equilibrium predicate
  (`IsCBCPEquilibrium`) and the literal compiled support predicate (`IsLiteralCBCPEquilibrium`).
- The BPR latency function (`bprLatency`) and its nonnegativity, differentiability, strict
  monotonicity, and strict convexity on `Set.Ici (0 : ℝ)`.

## Main declarations

- `Papers.arxiv_2210_15907.UserFlow`, `Papers.arxiv_2210_15907.Flow`,
  `Papers.arxiv_2210_15907.EdgeFlow`, `Papers.arxiv_2210_15907.CBCPParams`.
- `Papers.arxiv_2210_15907.edgeFlow`, `Papers.arxiv_2210_15907.edgeFlow_def`,
  `Papers.arxiv_2210_15907.edgeFlow_apply`, `Papers.arxiv_2210_15907.continuous_edgeFlow`.
- `Papers.arxiv_2210_15907.ineligibleGroupSet`, `Papers.arxiv_2210_15907.eligibleGroupSet`,
  `Papers.arxiv_2210_15907.groupFeasibleSet`, `Papers.arxiv_2210_15907.feasibleFlows`,
  `Papers.arxiv_2210_15907.zeroExpressUserFlow`,
  `Papers.arxiv_2210_15907.nonempty_feasibleFlows`,
  `Papers.arxiv_2210_15907.convex_feasibleFlows`,
  `Papers.arxiv_2210_15907.isClosed_feasibleFlows`,
  `Papers.arxiv_2210_15907.isCompact_feasibleFlows`.
- `Papers.arxiv_2210_15907.ineligibleEdgeCost`, `Papers.arxiv_2210_15907.ineligibleCost`,
  `Papers.arxiv_2210_15907.IsOptimalIneligible`,
  `Papers.arxiv_2210_15907.isOptimalIneligible_iff_edge_min`.
- `Papers.arxiv_2210_15907.eligibleCost`, `Papers.arxiv_2210_15907.IsOptimalEligible`,
  `Papers.arxiv_2210_15907.travelBangPerBuck`.
- `Papers.arxiv_2210_15907.IsCBCPEquilibrium`,
  `Papers.arxiv_2210_15907.IsLiteralCBCPEquilibrium`,
  `Papers.arxiv_2210_15907.isCBCPEquilibrium_iff_optimal`.
- `Papers.arxiv_2210_15907.bprLatency`, `Papers.arxiv_2210_15907.bprLatency_nonneg`,
  `Papers.arxiv_2210_15907.differentiable_bprLatency`,
  `Papers.arxiv_2210_15907.strictMonoOn_bprLatency`,
  `Papers.arxiv_2210_15907.strictConvexOn_bprLatency`.

## Source correspondence

Corresponds to `Jalota.ea.Arxiv_Oct27_2022.tex` (`\arxivtrue`):

- Section 3.1: `UserFlow`, `Flow`, `EdgeFlow`, `edgeFlow`.
- Section 3.2: `CBCPParams`, `ineligibleEdgeCost`, `ineligibleCost`,
  `IsOptimalIneligible` (Problem `(1a)-(1b)`), `eligibleCost`, `IsOptimalEligible` (Problem
  `(2a)-(2c)`), Definition 1 (`travelBangPerBuck`).
- Section 3.3, Definition 2:
  `IsCBCPEquilibrium` (repaired with feasibility and optimal eligible group flow) and
  `IsLiteralCBCPEquilibrium` (literal compiled statement).
- Section 7.1: `bprLatency` and its regularity theorems.

## Formalization Notes

Definition 2 literally omits feasibility (`y ∈ feasibleFlows`) and only
requires `y_{e,t}^g > 0 → z_{e,t}^{g*} > 0` for some optimal `z*` rather than optimality of `y^g`
itself; `IsCBCPEquilibrium` incorporates the repair matching Appendix A and Lemma 2.
-/

public section

namespace Papers.arxiv_2210_15907

open Filter Set

/-! ### Carriers and Aggregate Edge Flows -/

section Carriers

/-- Flow vector of a single user group across `T` periods and `2` edges (`0` = express lane,
`1` = general-purpose lanes). -/
abbrev UserFlow (T : ℕ) : Type := EuclideanSpace ℝ (Fin T × Fin 2)

/-- Joint flow vector across eligible (`GE`), ineligible (`GI`), periods (`Fin T`), and edges
(`Fin 2`). -/
abbrev Flow (GE GI : Type*) (T : ℕ) : Type _ :=
  EuclideanSpace ℝ ((GE ⊕ GI) × (Fin T × Fin 2))

/-- Aggregate edge flow vector across edges (`Fin 2`) and periods (`Fin T`). -/
abbrev EdgeFlow (T : ℕ) : Type := EuclideanSpace ℝ (Fin 2 × Fin T)

/-- Credit-based congestion pricing scheme `(τ, B)` consisting of express-lane tolls `τ` over `T`
periods and an eligible-user travel credit budget `B`. -/
abbrev CBCPParams (T : ℕ) : Type := (Fin T → ℝ) × ℝ

section EligibleOnly
variable {GE GI : Type*} [Fintype GE] {T : ℕ}

/-- Eligible-group aggregate flow on edge `e` at period `t`. -/
def eligibleEdgeFlow (y : Flow GE GI T) (e : Fin 2) (t : Fin T) : ℝ :=
  ∑ g : GE, y (.inl g, t, e)

/-- Definitional equality for `eligibleEdgeFlow`. -/
theorem eligibleEdgeFlow_def (y : Flow GE GI T) (e : Fin 2) (t : Fin T) :
    eligibleEdgeFlow y e t = ∑ g : GE, y (.inl g, t, e) := by rfl

end EligibleOnly

section IneligibleOnly
variable {GE GI : Type*} [Fintype GI] {T : ℕ}

/-- Ineligible-group aggregate flow on edge `e` at period `t`. -/
def ineligibleEdgeFlow (y : Flow GE GI T) (e : Fin 2) (t : Fin T) : ℝ :=
  ∑ g : GI, y (.inr g, t, e)

/-- Definitional equality for `ineligibleEdgeFlow`. -/
theorem ineligibleEdgeFlow_def (y : Flow GE GI T) (e : Fin 2) (t : Fin T) :
    ineligibleEdgeFlow y e t = ∑ g : GI, y (.inr g, t, e) := by rfl

end IneligibleOnly

section AllGroups
variable {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}

/-- Aggregate edge flow vector `x(y)` obtained by summing group flows `y` across `GE ⊕ GI`. -/
def edgeFlow (y : Flow GE GI T) : EdgeFlow T :=
  WithLp.toLp 2 (fun p : Fin 2 × Fin T ↦ ∑ g : GE ⊕ GI, y (g, p.2, p.1))

/-- Definitional equality for `edgeFlow`. -/
theorem edgeFlow_def (y : Flow GE GI T) :
    edgeFlow y = WithLp.toLp 2 (fun p : Fin 2 × Fin T ↦ ∑ g : GE ⊕ GI, y (g, p.2, p.1)) := by rfl

/-- Coordinate evaluation of `edgeFlow`. -/
@[simp, grind =]
theorem edgeFlow_apply (y : Flow GE GI T) (e : Fin 2) (t : Fin T) :
    edgeFlow y (e, t) = ∑ g : GE ⊕ GI, y (g, t, e) := by rfl

/-- Linearity of `edgeFlow` on convex combinations of flows. -/
theorem edgeFlow_convex_comb (y₁ y₂ : Flow GE GI T) (a b : ℝ) (e : Fin 2) (t : Fin T) :
    edgeFlow (a • y₁ + b • y₂) (e, t) = a * edgeFlow y₁ (e, t) + b * edgeFlow y₂ (e, t) := by
  simp only [edgeFlow_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]

/-- Continuity of the aggregate edge-flow map `edgeFlow`. -/
theorem continuous_edgeFlow : Continuous (edgeFlow (GE := GE) (GI := GI) (T := T)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 × Fin T ↦ ℝ)).comp (continuous_pi fun p ↦ ?_)
  exact continuous_finsetSum Finset.univ fun g _ ↦
    PiLp.continuous_apply 2 (fun _ ↦ ℝ) (g, p.2, p.1)

/-- Decomposition of `edgeFlow` into eligible and ineligible sums. -/
theorem edgeFlow_eq_eligible_add_ineligible (y : Flow GE GI T) (e : Fin 2) (t : Fin T) :
    edgeFlow y (e, t) = eligibleEdgeFlow y e t + ineligibleEdgeFlow y e t := by
  rw [edgeFlow_apply, eligibleEdgeFlow_def, ineligibleEdgeFlow_def, Fintype.sum_sum_type]

end AllGroups

end Carriers

/-! ### Feasible Flow Sets -/

section FeasibleSets

/-- Feasible allocation set for an ineligible user group over `T` periods: nonnegative flows
summing to unit demand at every period `t : Fin T`. -/
def ineligibleGroupSet (T : ℕ) : Set (UserFlow T) :=
  {z : UserFlow T | (∀ p, 0 ≤ z p) ∧ ∀ t, z (t, 0) + z (t, 1) = 1}

/-- Definitional equality for `ineligibleGroupSet`. -/
theorem ineligibleGroupSet_def (T : ℕ) :
    ineligibleGroupSet T = {z : UserFlow T | (∀ p, 0 ≤ z p) ∧ ∀ t, z (t, 0) + z (t, 1) = 1} :=
  by rfl

/-- Membership characterization for `ineligibleGroupSet`. -/
@[grind =]
theorem mem_ineligibleGroupSet_iff {T : ℕ} {z : UserFlow T} :
    z ∈ ineligibleGroupSet T ↔ (∀ p, 0 ≤ z p) ∧ ∀ t, z (t, 0) + z (t, 1) = 1 := by exact Iff.rfl

/-- Feasible allocation set for an eligible user group over `T` periods under tolls `τ` and credit
budget `B`. -/
def eligibleGroupSet {T : ℕ} (τ : Fin T → ℝ) (B : ℝ) : Set (UserFlow T) :=
  {z : UserFlow T | z ∈ ineligibleGroupSet T ∧ ∑ t, τ t * z (t, 0) ≤ B}

/-- Definitional equality for `eligibleGroupSet`. -/
theorem eligibleGroupSet_def {T : ℕ} (τ : Fin T → ℝ) (B : ℝ) :
    eligibleGroupSet τ B =
      {z : UserFlow T | z ∈ ineligibleGroupSet T ∧ ∑ t, τ t * z (t, 0) ≤ B} := by rfl

/-- Membership characterization for `eligibleGroupSet`. -/
@[grind =]
theorem mem_eligibleGroupSet_iff {T : ℕ} {τ : Fin T → ℝ} {B : ℝ} {z : UserFlow T} :
    z ∈ eligibleGroupSet τ B ↔
      ((∀ p, 0 ≤ z p) ∧ ∀ t, z (t, 0) + z (t, 1) = 1) ∧ ∑ t, τ t * z (t, 0) ≤ B := by exact Iff.rfl

/-- Baseline group flow assigning all demand to the untolled general-purpose lanes (`e = 1`). -/
def zeroExpressUserFlow (T : ℕ) : UserFlow T :=
  WithLp.toLp 2 (fun p : Fin T × Fin 2 ↦ if p.2 = 0 then 0 else 1)

/-- Definitional equality for `zeroExpressUserFlow`. -/
theorem zeroExpressUserFlow_def (T : ℕ) :
    zeroExpressUserFlow T = WithLp.toLp 2 (fun p : Fin T × Fin 2 ↦ if p.2 = 0 then 0 else 1) :=
  by rfl

/-- Evaluation of `zeroExpressUserFlow` on the express lane (`e = 0`). -/
@[simp, grind =]
theorem zeroExpressUserFlow_zero (T : ℕ) (t : Fin T) :
    zeroExpressUserFlow T (t, 0) = 0 := by rfl

/-- Evaluation of `zeroExpressUserFlow` on the general-purpose lanes (`e = 1`). -/
@[simp, grind =]
theorem zeroExpressUserFlow_one (T : ℕ) (t : Fin T) :
    zeroExpressUserFlow T (t, 1) = 1 := by rfl

/-- The baseline untolled-lane allocation `zeroExpressUserFlow T` belongs to `ineligibleGroupSet`.
-/
theorem zeroExpressUserFlow_mem_ineligibleGroupSet (T : ℕ) :
    zeroExpressUserFlow T ∈ ineligibleGroupSet T := by
  refine ⟨fun ⟨t, e⟩ ↦ ?_, fun t ↦ by simp⟩
  fin_cases e <;> simp

/-- Under any nonnegative budget `0 ≤ B`, `zeroExpressUserFlow T` belongs to `eligibleGroupSet`.
-/
theorem zeroExpressUserFlow_mem_eligibleGroupSet {T : ℕ} (τ : Fin T → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    zeroExpressUserFlow T ∈ eligibleGroupSet τ B :=
  ⟨zeroExpressUserFlow_mem_ineligibleGroupSet T, by simpa using hB⟩

/-- Every coordinate of `z ∈ ineligibleGroupSet T` lies in `[0, 1]`. -/
theorem mem_Icc_of_mem_ineligibleGroupSet {T : ℕ} {z : UserFlow T}
    (hz : z ∈ ineligibleGroupSet T) (p : Fin T × Fin 2) : z p ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨hz.1 p, ?_⟩
  rcases p with ⟨t, e⟩
  have hsum := hz.2 t
  rcases e with ⟨_ | _ | n, hn⟩
  · exact le_trans (le_add_of_nonneg_right (hz.1 (t, 1))) hsum.le
  · exact le_trans (le_add_of_nonneg_left (hz.1 (t, 0))) hsum.le
  · omega

/-- Coordinate evaluation of a `Fin 2` sum over `ineligibleGroupSet T`. -/
theorem sum_fin2_eq_one_of_mem_ineligibleGroupSet {T : ℕ} {z : UserFlow T}
    (hz : z ∈ ineligibleGroupSet T) (t : Fin T) : ∑ e : Fin 2, z (t, e) = 1 := by
  rw [Fin.sum_univ_two]
  exact hz.2 t

/-- `ineligibleGroupSet T` is always nonempty. -/
theorem nonempty_ineligibleGroupSet (T : ℕ) : (ineligibleGroupSet T).Nonempty :=
  ⟨zeroExpressUserFlow T, zeroExpressUserFlow_mem_ineligibleGroupSet T⟩

/-- `eligibleGroupSet τ B` is nonempty whenever `0 ≤ B`. -/
theorem nonempty_eligibleGroupSet {T : ℕ} (τ : Fin T → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    (eligibleGroupSet τ B).Nonempty :=
  ⟨zeroExpressUserFlow T, zeroExpressUserFlow_mem_eligibleGroupSet τ hB⟩

/-- `ineligibleGroupSet T` is convex over `ℝ`. -/
theorem convex_ineligibleGroupSet (T : ℕ) : Convex ℝ (ineligibleGroupSet T) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  refine ⟨fun p ↦ add_nonneg (mul_nonneg ha (hz₁.1 p)) (mul_nonneg hb (hz₂.1 p)), fun t ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc a * z₁ (t, 0) + b * z₂ (t, 0) + (a * z₁ (t, 1) + b * z₂ (t, 1))
      = a * (z₁ (t, 0) + z₁ (t, 1)) + b * (z₂ (t, 0) + z₂ (t, 1)) := by ring
    _ = a * 1 + b * 1 := by rw [hz₁.2 t, hz₂.2 t]
    _ = 1 := by linarith

/-- `eligibleGroupSet τ B` is convex over `ℝ`. -/
theorem convex_eligibleGroupSet {T : ℕ} (τ : Fin T → ℝ) (B : ℝ) :
    Convex ℝ (eligibleGroupSet τ B) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  refine ⟨convex_ineligibleGroupSet T hz₁.1 hz₂.1 ha hb hab, ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  have h1 : ∑ t, τ t * (a * z₁ (t, 0)) = a * ∑ t, τ t * z₁ (t, 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
  have h2 : ∑ t, τ t * (b * z₂ (t, 0)) = b * ∑ t, τ t * z₂ (t, 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
  have hmul1 : a * ∑ t, τ t * z₁ (t, 0) ≤ a * B := mul_le_mul_of_nonneg_left hz₁.2 ha
  have hmul2 : b * ∑ t, τ t * z₂ (t, 0) ≤ b * B := mul_le_mul_of_nonneg_left hz₂.2 hb
  rw [h1, h2]
  calc a * ∑ t, τ t * z₁ (t, 0) + b * ∑ t, τ t * z₂ (t, 0)
      ≤ a * B + b * B := add_le_add hmul1 hmul2
    _ = B := by linear_combination B * hab

/-- `ineligibleGroupSet T` is closed in `UserFlow T`. -/
theorem isClosed_ineligibleGroupSet (T : ℕ) : IsClosed (ineligibleGroupSet T) := by
  have heq : ineligibleGroupSet T =
      (⋂ p : Fin T × Fin 2, (fun z : UserFlow T ↦ z p) ⁻¹' Set.Ici 0) ∩
      (⋂ t : Fin T, (fun z : UserFlow T ↦ z (t, 0) + z (t, 1)) ⁻¹' {1}) := by
    ext z
    simp [mem_ineligibleGroupSet_iff]
  rw [heq]
  refine (isClosed_iInter fun p ↦ isClosed_Ici.preimage (PiLp.continuous_apply 2 _ p)).inter
    (isClosed_iInter fun t ↦ isClosed_singleton.preimage ?_)
  exact (PiLp.continuous_apply 2 _ (t, 0)).add (PiLp.continuous_apply 2 _ (t, 1))

/-- `eligibleGroupSet τ B` is closed in `UserFlow T`. -/
theorem isClosed_eligibleGroupSet {T : ℕ} (τ : Fin T → ℝ) (B : ℝ) :
    IsClosed (eligibleGroupSet τ B) := by
  have heq : eligibleGroupSet τ B =
      ineligibleGroupSet T ∩ (fun z : UserFlow T ↦ ∑ t, τ t * z (t, 0)) ⁻¹' Set.Iic B := by
    ext z
    simp [mem_eligibleGroupSet_iff, mem_ineligibleGroupSet_iff]
  rw [heq]
  refine (isClosed_ineligibleGroupSet T).inter (isClosed_Iic.preimage ?_)
  exact continuous_finsetSum Finset.univ fun t _ ↦
    continuous_const.mul (PiLp.continuous_apply 2 _ (t, 0))

/-- `ineligibleGroupSet T` is compact in `UserFlow T`. -/
theorem isCompact_ineligibleGroupSet (T : ℕ) : IsCompact (ineligibleGroupSet T) := by
  have hbox : IsCompact
      (WithLp.toLp 2 '' Set.pi Set.univ fun _ : Fin T × Fin 2 ↦ Set.Icc (0 : ℝ) 1) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  refine hbox.of_isClosed_subset (isClosed_ineligibleGroupSet T) fun z hz ↦ ?_
  refine ⟨WithLp.ofLp z, fun p _ ↦ mem_Icc_of_mem_ineligibleGroupSet hz p, rfl⟩

/-- `eligibleGroupSet τ B` is compact in `UserFlow T`. -/
theorem isCompact_eligibleGroupSet {T : ℕ} (τ : Fin T → ℝ) (B : ℝ) :
    IsCompact (eligibleGroupSet τ B) :=
  (isCompact_ineligibleGroupSet T).of_isClosed_subset (isClosed_eligibleGroupSet τ B)
    fun _ hz ↦ hz.1

/-- Group-wise feasible constraint set indexed by `GE ⊕ GI`. -/
def groupFeasibleSet (GE GI : Type*) {T : ℕ} (τ : Fin T → ℝ) (B : ℝ) :
    GE ⊕ GI → Set (UserFlow T)
  | .inl _ => eligibleGroupSet τ B
  | .inr _ => ineligibleGroupSet T

/-- Definitional equality for `groupFeasibleSet`. -/
theorem groupFeasibleSet_def (GE GI : Type*) {T : ℕ} (τ : Fin T → ℝ) (B : ℝ) :
    groupFeasibleSet GE GI τ B = Sum.elim (fun _ : GE ↦ eligibleGroupSet τ B)
      (fun _ : GI ↦ ineligibleGroupSet T) := by
  ext g z; cases g <;> rfl

@[simp, grind =]
theorem groupFeasibleSet_inl (GE GI : Type*) {T : ℕ} (τ : Fin T → ℝ) (B : ℝ) (g : GE) :
    groupFeasibleSet GE GI τ B (.inl g) = eligibleGroupSet τ B := by rfl

@[simp, grind =]
theorem groupFeasibleSet_inr (GE GI : Type*) {T : ℕ} (τ : Fin T → ℝ) (B : ℝ) (g : GI) :
    groupFeasibleSet GE GI τ B (.inr g) = ineligibleGroupSet T := by rfl

/-- Joint feasible flow set `Ω(τ, B)` in `Flow GE GI T`, built via `GameTheory.blockProductSet`. -/
def feasibleFlows (GE GI : Type*) {T : ℕ} (τ : Fin T → ℝ) (B : ℝ) : Set (Flow GE GI T) :=
  GameTheory.blockProductSet (groupFeasibleSet GE GI τ B)

/-- Definitional equality for `feasibleFlows`. -/
theorem feasibleFlows_def (GE GI : Type*) {T : ℕ} (τ : Fin T → ℝ) (B : ℝ) :
    feasibleFlows GE GI τ B = GameTheory.blockProductSet (groupFeasibleSet GE GI τ B) := by rfl

/-- Membership characterization for `feasibleFlows`. -/
@[grind =]
theorem mem_feasibleFlows_iff {GE GI : Type*} {T : ℕ} {τ : Fin T → ℝ} {B : ℝ}
    {y : Flow GE GI T} :
    y ∈ feasibleFlows GE GI τ B ↔
      (∀ p, 0 ≤ y p) ∧ (∀ g t, y (g, t, 0) + y (g, t, 1) = 1) ∧
        ∀ g : GE, ∑ t, τ t * y (.inl g, t, 0) ≤ B := by
  rw [feasibleFlows_def, GameTheory.mem_blockProductSet_iff]
  constructor
  · intro hy
    refine ⟨fun ⟨g, t, e⟩ ↦ ?_, fun g t ↦ ?_, fun g ↦ (hy (.inl g)).2⟩
    · cases g with
      | inl g => exact (hy (.inl g)).1.1 (t, e)
      | inr g => exact (hy (.inr g)).1 (t, e)
    · cases g with
      | inl g => exact (hy (.inl g)).1.2 t
      | inr g => exact (hy (.inr g)).2 t
  · rintro ⟨hnonneg, hsum, hbud⟩ g
    cases g with
    | inl g => exact ⟨⟨fun p ↦ hnonneg (.inl g, p), fun t ↦ hsum (.inl g) t⟩, hbud g⟩
    | inr g => exact ⟨fun p ↦ hnonneg (.inr g, p), fun t ↦ hsum (.inr g) t⟩

/-- Coordinate bounds `[0, 1]` on all entries of a feasible flow. -/
theorem mem_Icc_of_mem_feasibleFlows {GE GI : Type*} {T : ℕ} {τ : Fin T → ℝ} {B : ℝ}
    {y : Flow GE GI T} (hy : y ∈ feasibleFlows GE GI τ B)
    (p : (GE ⊕ GI) × (Fin T × Fin 2)) : y p ∈ Set.Icc (0 : ℝ) 1 := by
  rw [feasibleFlows_def, GameTheory.mem_blockProductSet_iff] at hy
  rcases p with ⟨g, q⟩
  cases g with
  | inl g => exact mem_Icc_of_mem_ineligibleGroupSet (hy (.inl g)).1 q
  | inr g => exact mem_Icc_of_mem_ineligibleGroupSet (hy (.inr g)) q

/-- Every entry of the aggregate edge flow `edgeFlow y` for `y ∈ feasibleFlows` is nonnegative. -/
theorem edgeFlow_nonneg {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ} {τ : Fin T → ℝ}
    {B : ℝ} {y : Flow GE GI T} (hy : y ∈ feasibleFlows GE GI τ B) (e : Fin 2) (t : Fin T) :
    0 ≤ edgeFlow y (e, t) := by
  rw [edgeFlow_apply]
  exact Finset.sum_nonneg fun g _ ↦ (mem_Icc_of_mem_feasibleFlows hy (g, t, e)).1

/-- Conservation of total aggregate flow across both edges at each period `t`. -/
theorem edgeFlow_add_eq {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ} {τ : Fin T → ℝ}
    {B : ℝ} {y : Flow GE GI T} (hy : y ∈ feasibleFlows GE GI τ B) (t : Fin T) :
    edgeFlow y (0, t) + edgeFlow y (1, t) = (Fintype.card (GE ⊕ GI) : ℝ) := by
  rw [edgeFlow_apply, edgeFlow_apply, ← Finset.sum_add_distrib]
  have hsum : ∀ g, y (g, t, 0) + y (g, t, 1) = 1 := fun g ↦ (mem_feasibleFlows_iff.mp hy).2.1 g t
  simp [hsum]

/-- `feasibleFlows GE GI τ B` is nonempty whenever `0 ≤ B`. -/
theorem nonempty_feasibleFlows (GE GI : Type*) {T : ℕ} (τ : Fin T → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    (feasibleFlows GE GI τ B).Nonempty := by
  refine GameTheory.nonempty_blockProductSet fun g ↦ ?_
  cases g with
  | inl _ => exact nonempty_eligibleGroupSet τ hB
  | inr _ => exact nonempty_ineligibleGroupSet T

/-- `feasibleFlows GE GI τ B` is convex over `ℝ`. -/
theorem convex_feasibleFlows (GE GI : Type*) {T : ℕ} (τ : Fin T → ℝ) (B : ℝ) :
    Convex ℝ (feasibleFlows GE GI τ B) := by
  refine GameTheory.convex_blockProductSet fun g ↦ ?_
  cases g with
  | inl _ => exact convex_eligibleGroupSet τ B
  | inr _ => exact convex_ineligibleGroupSet T

/-- `feasibleFlows GE GI τ B` is closed in `Flow GE GI T`. -/
theorem isClosed_feasibleFlows (GE GI : Type*) {T : ℕ} (τ : Fin T → ℝ) (B : ℝ) :
    IsClosed (feasibleFlows GE GI τ B) := by
  refine GameTheory.isClosed_blockProductSet fun g ↦ ?_
  cases g with
  | inl _ => exact isClosed_eligibleGroupSet τ B
  | inr _ => exact isClosed_ineligibleGroupSet T

/-- `feasibleFlows GE GI τ B` is compact in `Flow GE GI T`. -/
theorem isCompact_feasibleFlows (GE GI : Type*) {T : ℕ} (τ : Fin T → ℝ) (B : ℝ) :
    IsCompact (feasibleFlows GE GI τ B) := by
  refine GameTheory.isCompact_blockProductSet fun g ↦ ?_
  cases g with
  | inl _ => exact isCompact_eligibleGroupSet τ B
  | inr _ => exact isCompact_ineligibleGroupSet T

end FeasibleSets

/-! ### Individual Optimization Problems and CBCP Equilibria -/

section IndividualAndEquilibrium

variable {GE GI : Type*} {T : ℕ}

/-- Marginal travel cost `μ_{e,t}^g` on edge `e` at period `t` for ineligible group `g : GI`. -/
def ineligibleEdgeCost (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (τ : Fin T → ℝ)
    (x : EdgeFlow T) (g : GI) (e : Fin 2) (t : Fin T) : ℝ :=
  v t (.inr g) * l e (x (e, t)) + (if e = 0 then τ t else 0)

/-- Definitional equality for `ineligibleEdgeCost`. -/
theorem ineligibleEdgeCost_def (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (τ : Fin T → ℝ)
    (x : EdgeFlow T) (g : GI) (e : Fin 2) (t : Fin T) :
    ineligibleEdgeCost v l τ x g e t =
      v t (.inr g) * l e (x (e, t)) + (if e = 0 then τ t else 0) := by rfl

/-- Cumulative travel cost `μ_{z^g}(x, τ, B)` for an ineligible user group `g : GI`. -/
def ineligibleCost (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (τ : Fin T → ℝ)
    (x : EdgeFlow T) (g : GI) (z : UserFlow T) : ℝ :=
  ∑ t : Fin T, ∑ e : Fin 2, ineligibleEdgeCost v l τ x g e t * z (t, e)

/-- Definitional equality for `ineligibleCost`. -/
theorem ineligibleCost_def (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (τ : Fin T → ℝ)
    (x : EdgeFlow T) (g : GI) (z : UserFlow T) :
    ineligibleCost v l τ x g z =
      ∑ t : Fin T, ∑ e : Fin 2, ineligibleEdgeCost v l τ x g e t * z (t, e) := by rfl

/-- Optimality of `z` for the individual linear program of ineligible user group `g : GI`. -/
def IsOptimalIneligible (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (τ : Fin T → ℝ)
    (x : EdgeFlow T) (g : GI) (z : UserFlow T) : Prop :=
  z ∈ ineligibleGroupSet T ∧ IsMinOn (ineligibleCost v l τ x g) (ineligibleGroupSet T) z

/-- Definitional equality for `IsOptimalIneligible`. -/
theorem isOptimalIneligible_def (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (τ : Fin T → ℝ)
    (x : EdgeFlow T) (g : GI) (z : UserFlow T) :
    IsOptimalIneligible v l τ x g z =
      (z ∈ ineligibleGroupSet T ∧ IsMinOn (ineligibleCost v l τ x g) (ineligibleGroupSet T) z) :=
  by rfl

/-- Logical equivalence unfolding `IsOptimalIneligible`. -/
@[grind =]
theorem isOptimalIneligible_iff {v : Fin T → GE ⊕ GI → ℝ} {l : Fin 2 → ℝ → ℝ} {τ : Fin T → ℝ}
    {x : EdgeFlow T} {g : GI} {z : UserFlow T} :
    IsOptimalIneligible v l τ x g z ↔
      z ∈ ineligibleGroupSet T ∧ IsMinOn (ineligibleCost v l τ x g) (ineligibleGroupSet T) z :=
  by exact Iff.rfl

/-- Characterization of optimality for the ineligible linear program: a feasible ineligible group
flow `z` is optimal if and only if every positively used edge minimizes `ineligibleEdgeCost` at each
period. -/
theorem isOptimalIneligible_iff_edge_min {v : Fin T → GE ⊕ GI → ℝ} {l : Fin 2 → ℝ → ℝ}
    {τ : Fin T → ℝ} {x : EdgeFlow T} {g : GI} {z : UserFlow T} :
    IsOptimalIneligible v l τ x g z ↔
      z ∈ ineligibleGroupSet T ∧
        ∀ t : Fin T, ∀ e : Fin 2, 0 < z (t, e) →
          ∀ e' : Fin 2, ineligibleEdgeCost v l τ x g e t ≤ ineligibleEdgeCost v l τ x g e' t := by
  classical
  rw [isOptimalIneligible_iff]
  refine and_congr_right fun hz ↦ ?_
  constructor
  · intro hmin t e hpos e'
    by_cases hee' : e' = e
    · subst hee'; exact le_rfl
    · let z' : UserFlow T :=
        WithLp.toLp 2 (fun p : Fin T × Fin 2 ↦
          if p.1 = t then (if p.2 = e' then 1 else 0) else z p)
      have hz' : z' ∈ ineligibleGroupSet T := by
        refine ⟨fun ⟨s, f⟩ ↦ ?_, fun s ↦ ?_⟩
        · dsimp [z']
          split_ifs with h1 h2
          · exact zero_le_one
          · exact le_rfl
          · exact hz.1 (s, f)
        · by_cases hst : s = t
          · subst hst
            have huniv : ({e, e'} : Finset (Fin 2)) = Finset.univ :=
              Finset.eq_univ_of_card _ (by simp [Finset.card_pair (Ne.symm hee')])
            change z' (s, 0) + z' (s, 1) = 1
            rw [← Fin.sum_univ_two (f := fun f ↦ z' (s, f)), ← huniv,
              Finset.sum_pair (Ne.symm hee')]
            simp [z', Ne.symm hee']
          · simp [z', hst, hz.2 s]
      have hcost := isMinOn_iff.mp hmin z' hz'
      rw [ineligibleCost_def, ineligibleCost_def] at hcost
      have hdiff : ∀ s, s ≠ t →
          ∑ f : Fin 2, ineligibleEdgeCost v l τ x g f s * z' (s, f) =
            ∑ f : Fin 2, ineligibleEdgeCost v l τ x g f s * z (s, f) := fun s hs ↦
        Finset.sum_congr rfl fun f _ ↦ by simp [z', hs]
      have hle_t : ∑ f : Fin 2, ineligibleEdgeCost v l τ x g f t * z (t, f) ≤
          ∑ f : Fin 2, ineligibleEdgeCost v l τ x g f t * z' (t, f) := by
        by_contra hlt
        push Not at hlt
        have hbad : ∑ s : Fin T, ∑ f : Fin 2, ineligibleEdgeCost v l τ x g f s * z' (s, f) <
            ∑ s : Fin T, ∑ f : Fin 2, ineligibleEdgeCost v l τ x g f s * z (s, f) := by
          refine Finset.sum_lt_sum (fun s _ ↦ ?_) ⟨t, Finset.mem_univ t, hlt⟩
          by_cases hst : s = t
          · subst hst; exact hlt.le
          · rw [hdiff s hst]
        linarith
      have huniv : ({e, e'} : Finset (Fin 2)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simp [Finset.card_pair (Ne.symm hee')])
      have h_lhs : ∑ f : Fin 2, ineligibleEdgeCost v l τ x g f t * z (t, f) =
          ineligibleEdgeCost v l τ x g e t * z (t, e) +
            ineligibleEdgeCost v l τ x g e' t * z (t, e') := by
        rw [← huniv, Finset.sum_pair (Ne.symm hee')]
      have h_rhs : ∑ f : Fin 2, ineligibleEdgeCost v l τ x g f t * z' (t, f) =
          ineligibleEdgeCost v l τ x g e' t := by
        rw [← huniv, Finset.sum_pair (Ne.symm hee')]
        simp [z', Ne.symm hee']
      have hz_sum : z (t, e) + z (t, e') = 1 := by
        calc z (t, e) + z (t, e') = ∑ f : Fin 2, z (t, f) := by
              rw [← huniv, Finset.sum_pair (Ne.symm hee')]
          _ = 1 := sum_fin2_eq_one_of_mem_ineligibleGroupSet hz t
      have hz_e' : z (t, e') = 1 - z (t, e) := by linarith
      have hm : 0 ≤ z (t, e) *
          (ineligibleEdgeCost v l τ x g e' t - ineligibleEdgeCost v l τ x g e t) := by
        calc (0 : ℝ) ≤ ∑ f : Fin 2, ineligibleEdgeCost v l τ x g f t * z' (t, f) -
              ∑ f : Fin 2, ineligibleEdgeCost v l τ x g f t * z (t, f) := sub_nonneg.mpr hle_t
          _ = z (t, e) * (ineligibleEdgeCost v l τ x g e' t -
              ineligibleEdgeCost v l τ x g e t) := by
            rw [h_lhs, h_rhs, hz_e']; ring
      linarith [nonneg_of_mul_nonneg_right hm hpos]
  · intro hsup z' hz'
    change ineligibleCost v l τ x g z ≤ ineligibleCost v l τ x g z'
    rw [ineligibleCost_def, ineligibleCost_def]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    simp only [Fin.sum_univ_two]
    set c0 := ineligibleEdgeCost v l τ x g 0 t
    set c1 := ineligibleEdgeCost v l τ x g 1 t
    have ht0 : 0 ≤ z (t, 0) * z' (t, 1) * (c1 - c0) := by
      rcases eq_or_lt_of_le (hz.1 (t, 0)) with h0 | h0
      · simp [← h0]
      · exact mul_nonneg (mul_nonneg h0.le (hz'.1 (t, 1))) (sub_nonneg.mpr (hsup t 0 h0 1))
    have ht1 : 0 ≤ z (t, 1) * z' (t, 0) * (c0 - c1) := by
      rcases eq_or_lt_of_le (hz.1 (t, 1)) with h1 | h1
      · simp [← h1]
      · exact mul_nonneg (mul_nonneg h1.le (hz'.1 (t, 0))) (sub_nonneg.mpr (hsup t 1 h1 0))
    have hdiff : c0 * z' (t, 0) + c1 * z' (t, 1) - (c0 * z (t, 0) + c1 * z (t, 1)) =
        z (t, 0) * z' (t, 1) * (c1 - c0) + z (t, 1) * z' (t, 0) * (c0 - c1) := by
      calc _ = (c0 * z' (t, 0) + c1 * z' (t, 1)) * (z (t, 0) + z (t, 1)) -
              (c0 * z (t, 0) + c1 * z (t, 1)) * (z' (t, 0) + z' (t, 1)) := by
            rw [hz.2 t, hz'.2 t, mul_one, mul_one]
        _ = _ := by ring
    linarith

/-- Cumulative travel time cost `μ_{z^g}(x, τ, B)` for an eligible user group `g : GE`. -/
def eligibleCost (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (x : EdgeFlow T) (g : GE)
    (z : UserFlow T) : ℝ :=
  ∑ t : Fin T, ∑ e : Fin 2, v t (.inl g) * l e (x (e, t)) * z (t, e)

/-- Definitional equality for `eligibleCost`. -/
theorem eligibleCost_def (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (x : EdgeFlow T)
    (g : GE) (z : UserFlow T) :
    eligibleCost v l x g z =
      ∑ t : Fin T, ∑ e : Fin 2, v t (.inl g) * l e (x (e, t)) * z (t, e) := by rfl

/-- Optimality of `z` for the individual linear program of eligible user group `g : GE`. -/
def IsOptimalEligible (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (τ : Fin T → ℝ) (B : ℝ)
    (x : EdgeFlow T) (g : GE) (z : UserFlow T) : Prop :=
  z ∈ eligibleGroupSet τ B ∧ IsMinOn (eligibleCost v l x g) (eligibleGroupSet τ B) z

/-- Definitional equality for `IsOptimalEligible`. -/
theorem isOptimalEligible_def (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (τ : Fin T → ℝ)
    (B : ℝ) (x : EdgeFlow T) (g : GE) (z : UserFlow T) :
    IsOptimalEligible v l τ B x g z =
      (z ∈ eligibleGroupSet τ B ∧ IsMinOn (eligibleCost v l x g) (eligibleGroupSet τ B) z) := by rfl

/-- Logical equivalence unfolding `IsOptimalEligible`. -/
@[grind =]
theorem isOptimalEligible_iff {v : Fin T → GE ⊕ GI → ℝ} {l : Fin 2 → ℝ → ℝ} {τ : Fin T → ℝ}
    {B : ℝ} {x : EdgeFlow T} {g : GE} {z : UserFlow T} :
    IsOptimalEligible v l τ B x g z ↔
      z ∈ eligibleGroupSet τ B ∧ IsMinOn (eligibleCost v l x g) (eligibleGroupSet τ B) z :=
  by exact Iff.rfl

/-- Travel bang-per-buck ratio at period `t` for eligible user group `g : GE`: travel time
savings per unit of express-lane toll. -/
noncomputable def travelBangPerBuck (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (τ : Fin T → ℝ)
    (x : EdgeFlow T) (t : Fin T) (g : GE) : ℝ :=
  v t (.inl g) * (l 1 (x (1, t)) - l 0 (x (0, t))) / τ t

/-- Definitional equality for `travelBangPerBuck`. -/
theorem travelBangPerBuck_def (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (τ : Fin T → ℝ)
    (x : EdgeFlow T) (t : Fin T) (g : GE) :
    travelBangPerBuck v l τ x t g = v t (.inl g) * (l 1 (x (1, t)) - l 0 (x (0, t))) / τ t := by rfl

/-- CBCP `(τ, B)`-equilibrium predicate, requiring joint feasibility `y ∈ feasibleFlows`,
minimum-cost edge usage for ineligible groups, and individual optimality of
`blockSlice y (.inl g)` for every eligible group. -/
def IsCBCPEquilibrium [Fintype GE] [Fintype GI] (v : Fin T → GE ⊕ GI → ℝ)
    (l : Fin 2 → ℝ → ℝ) (τ : Fin T → ℝ) (B : ℝ) (y : Flow GE GI T) : Prop :=
  y ∈ feasibleFlows GE GI τ B ∧
    (∀ g : GI, ∀ t : Fin T, ∀ e : Fin 2, 0 < y (.inr g, t, e) →
      ∀ e' : Fin 2,
        ineligibleEdgeCost v l τ (edgeFlow y) g e t ≤
          ineligibleEdgeCost v l τ (edgeFlow y) g e' t) ∧
    (∀ g : GE, IsOptimalEligible v l τ B (edgeFlow y) g (GameTheory.blockSlice y (.inl g)))

/-- Definitional equality for `IsCBCPEquilibrium`. -/
theorem isCBCPEquilibrium_def [Fintype GE] [Fintype GI] (v : Fin T → GE ⊕ GI → ℝ)
    (l : Fin 2 → ℝ → ℝ) (τ : Fin T → ℝ) (B : ℝ) (y : Flow GE GI T) :
    IsCBCPEquilibrium v l τ B y =
      (y ∈ feasibleFlows GE GI τ B ∧
        (∀ g : GI, ∀ t : Fin T, ∀ e : Fin 2, 0 < y (.inr g, t, e) →
          ∀ e' : Fin 2,
            ineligibleEdgeCost v l τ (edgeFlow y) g e t ≤
              ineligibleEdgeCost v l τ (edgeFlow y) g e' t) ∧
        (∀ g : GE,
          IsOptimalEligible v l τ B (edgeFlow y) g (GameTheory.blockSlice y (.inl g)))) :=
  by rfl

/-- Equivalence between `IsCBCPEquilibrium` and individual optimality for both eligible and
ineligible groups. -/
theorem isCBCPEquilibrium_iff_optimal [Fintype GE] [Fintype GI] {v : Fin T → GE ⊕ GI → ℝ}
    {l : Fin 2 → ℝ → ℝ} {τ : Fin T → ℝ} {B : ℝ} {y : Flow GE GI T} :
    IsCBCPEquilibrium v l τ B y ↔
      y ∈ feasibleFlows GE GI τ B ∧
        (∀ g : GI,
          IsOptimalIneligible v l τ (edgeFlow y) g (GameTheory.blockSlice y (.inr g))) ∧
        (∀ g : GE,
          IsOptimalEligible v l τ B (edgeFlow y) g (GameTheory.blockSlice y (.inl g))) := by
  rw [isCBCPEquilibrium_def]
  constructor
  · rintro ⟨hy, hI, hE⟩
    refine ⟨hy, fun g ↦ isOptimalIneligible_iff_edge_min.mpr ?_, hE⟩
    have hmem : GameTheory.blockSlice y (.inr g) ∈ groupFeasibleSet GE GI τ B (.inr g) := by
      rw [feasibleFlows_def, GameTheory.mem_blockProductSet_iff] at hy
      exact hy (.inr g)
    rw [groupFeasibleSet_inr] at hmem
    exact ⟨hmem, fun t e he e' ↦ hI g t e he e'⟩
  · rintro ⟨hy, hI, hE⟩
    refine ⟨hy, fun g t e he e' ↦ ?_, hE⟩
    exact (isOptimalIneligible_iff_edge_min.mp (hI g)).2 t e he e'

/-- Literal support-overlap equilibrium predicate requiring only that every positively used
eligible edge coordinate lies in the support of some optimal eligible allocation `z*`. -/
def IsLiteralCBCPEquilibrium [Fintype GE] [Fintype GI] (v : Fin T → GE ⊕ GI → ℝ)
    (l : Fin 2 → ℝ → ℝ) (τ : Fin T → ℝ) (B : ℝ) (y : Flow GE GI T) : Prop :=
  y ∈ feasibleFlows GE GI τ B ∧
    (∀ g : GI, ∀ t : Fin T, ∀ e : Fin 2, 0 < y (.inr g, t, e) →
      ∀ e' : Fin 2,
        ineligibleEdgeCost v l τ (edgeFlow y) g e t ≤
          ineligibleEdgeCost v l τ (edgeFlow y) g e' t) ∧
    (∀ g : GE, ∀ t : Fin T, ∀ e : Fin 2, 0 < y (.inl g, t, e) →
      ∃ z : UserFlow T, IsOptimalEligible v l τ B (edgeFlow y) g z ∧ 0 < z (t, e))

/-- Definitional equality for `IsLiteralCBCPEquilibrium`. -/
theorem isLiteralCBCPEquilibrium_def [Fintype GE] [Fintype GI] (v : Fin T → GE ⊕ GI → ℝ)
    (l : Fin 2 → ℝ → ℝ) (τ : Fin T → ℝ) (B : ℝ) (y : Flow GE GI T) :
    IsLiteralCBCPEquilibrium v l τ B y =
      (y ∈ feasibleFlows GE GI τ B ∧
        (∀ g : GI, ∀ t : Fin T, ∀ e : Fin 2, 0 < y (.inr g, t, e) →
          ∀ e' : Fin 2,
            ineligibleEdgeCost v l τ (edgeFlow y) g e t ≤
              ineligibleEdgeCost v l τ (edgeFlow y) g e' t) ∧
        (∀ g : GE, ∀ t : Fin T, ∀ e : Fin 2, 0 < y (.inl g, t, e) →
          ∃ z : UserFlow T, IsOptimalEligible v l τ B (edgeFlow y) g z ∧ 0 < z (t, e))) := by rfl

/-- Every repaired `IsCBCPEquilibrium` satisfies `IsLiteralCBCPEquilibrium`. -/
theorem IsCBCPEquilibrium.isLiteral [Fintype GE] [Fintype GI] {v : Fin T → GE ⊕ GI → ℝ}
    {l : Fin 2 → ℝ → ℝ} {τ : Fin T → ℝ} {B : ℝ} {y : Flow GE GI T}
    (h : IsCBCPEquilibrium v l τ B y) : IsLiteralCBCPEquilibrium v l τ B y := by
  rcases (isCBCPEquilibrium_def v l τ B y ▸ h) with ⟨hy, hI, hE⟩
  exact ⟨hy, hI, fun g t e he ↦ ⟨GameTheory.blockSlice y (.inl g), hE g, he⟩⟩

end IndividualAndEquilibrium

/-! ### Bureau of Public Roads (BPR) Travel Time Function -/

section BPRLatency

/-- Bureau of Public Roads (BPR) latency function `x ↦ ξ * (1 + a * (x / κ) ^ b)`. -/
noncomputable def bprLatency (ξ a κ : ℝ) (b : ℕ) (x : ℝ) : ℝ :=
  ξ * (1 + a * (x / κ) ^ b)

/-- Definitional equality for `bprLatency`. -/
theorem bprLatency_def (ξ a κ : ℝ) (b : ℕ) (x : ℝ) :
    bprLatency ξ a κ b x = ξ * (1 + a * (x / κ) ^ b) := by rfl

/-- Nonnegativity of `bprLatency` on `Set.Ici (0 : ℝ)` under nonnegative parameters. -/
theorem bprLatency_nonneg {ξ a κ : ℝ} (hξ : 0 ≤ ξ) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (b : ℕ)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ bprLatency ξ a κ b x := by
  rw [bprLatency_def]
  positivity

/-- Global differentiability of `bprLatency` on `ℝ`. -/
theorem differentiable_bprLatency (ξ a κ : ℝ) (b : ℕ) :
    Differentiable ℝ (bprLatency ξ a κ b) := by
  change Differentiable ℝ (fun x ↦ ξ * (1 + a * (x / κ) ^ b))
  fun_prop

/-- Derivative of `bprLatency` for any exponent `b : ℕ`. -/
theorem hasDerivAt_bprLatency (ξ a κ : ℝ) (b : ℕ) (x : ℝ) :
    HasDerivAt (bprLatency ξ a κ b)
      (ξ * a * (b : ℝ) / κ * (x / κ) ^ (b - 1)) x := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / κ) (1 / κ) x := (hasDerivAt_id x).div_const κ
  have hpow : HasDerivAt (fun t : ℝ ↦ (t / κ) ^ b) ((b : ℝ) * (x / κ) ^ (b - 1) * (1 / κ)) x :=
    hdiv.pow b
  have hmul : HasDerivAt (fun t : ℝ ↦ ξ * (1 + a * (t / κ) ^ b))
      (ξ * (a * ((b : ℝ) * (x / κ) ^ (b - 1) * (1 / κ)))) x :=
    ((hpow.const_mul a).const_add 1).const_mul ξ
  have heq : ξ * (a * ((b : ℝ) * (x / κ) ^ (b - 1) * (1 / κ))) =
      ξ * a * (b : ℝ) / κ * (x / κ) ^ (b - 1) := by ring
  rw [← heq]
  exact hmul

/-- Strict monotonicity of `bprLatency` on `Set.Ici (0 : ℝ)` for positive parameters and `1 ≤ b`. -/
theorem strictMonoOn_bprLatency {ξ a κ : ℝ} (hξ : 0 < ξ) (ha : 0 < a) (hκ : 0 < κ)
    {b : ℕ} (hb : 1 ≤ b) : StrictMonoOn (bprLatency ξ a κ b) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [bprLatency_def, bprLatency_def]
  have hpow : (x / κ) ^ b < (y / κ) ^ b := by
    have hlt : x / κ < y / κ := div_lt_div_of_pos_right hxy hκ
    have hx_nonneg : 0 ≤ x / κ := div_nonneg hx hκ.le
    exact pow_lt_pow_left₀ hlt hx_nonneg (by omega)
  exact mul_lt_mul_of_pos_left (by linarith [mul_lt_mul_of_pos_left hpow ha]) hξ

/-- Weak monotonicity of `bprLatency` on `Set.Ici (0 : ℝ)`. -/
theorem monotoneOn_bprLatency {ξ a κ : ℝ} (hξ : 0 < ξ) (ha : 0 < a) (hκ : 0 < κ)
    {b : ℕ} (hb : 1 ≤ b) : MonotoneOn (bprLatency ξ a κ b) (Set.Ici 0) :=
  (strictMonoOn_bprLatency hξ ha hκ hb).monotoneOn

/-- Strict convexity of `bprLatency` on `Set.Ici (0 : ℝ)` for positive parameters and `2 ≤ b`. -/
theorem strictConvexOn_bprLatency {ξ a κ : ℝ} (hξ : 0 < ξ) (ha : 0 < a) (hκ : 0 < κ)
    {b : ℕ} (hb : 2 ≤ b) : StrictConvexOn ℝ (Set.Ici 0) (bprLatency ξ a κ b) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0)
    (differentiable_bprLatency ξ a κ b).continuous.continuousOn ?_
  rw [interior_Ici]
  intro x hx y hy hxy
  have hdx : deriv (bprLatency ξ a κ b) x = ξ * a * (b : ℝ) / κ * (x / κ) ^ (b - 1) :=
    (hasDerivAt_bprLatency ξ a κ b x).deriv
  have hdy : deriv (bprLatency ξ a κ b) y = ξ * a * (b : ℝ) / κ * (y / κ) ^ (b - 1) :=
    (hasDerivAt_bprLatency ξ a κ b y).deriv
  rw [hdx, hdy]
  have hcoef : 0 < ξ * a * (b : ℝ) / κ := by positivity
  have hpow : (x / κ) ^ (b - 1) < (y / κ) ^ (b - 1) :=
    pow_lt_pow_left₀ (div_lt_div_of_pos_right hxy hκ) (div_nonneg hx.le hκ.le) (by omega)
  exact mul_lt_mul_of_pos_left hpow hcoef

end BPRLatency

end Papers.arxiv_2210_15907
