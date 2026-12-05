module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongkuk Jeong, Gianpiero Canessa, Erik
   Flores-García, Tarun Kumar Agrawal, Magnus Wiktorsson, "An optimization model with stochastic
   variables for flexible production logistics planning", arXiv:2203.17033,
   https://arxiv.org/abs/2203.17033. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ChanceConstrained.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Papers.arxiv_2203_17033.DeterministicModel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Stochastic Modified PDPTW Model (`SPM(d)`) and Chance-Constrained Reformulation

Formalization of the stochastic modified Pickup and Delivery Problem with Time Windows from
Section 4.2 (`Stochastic modified PDPTW`, lines 169–208 of
`main.tex`, `arXiv:2203.17033v1`) by Jeong, Canessa, Flores-García,
Agrawal, and Wiktorsson.

Given random arc travel-and-service durations `dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ`
over a probability space `(Ω, ℙ)` and reliability parameter `α` (`0 ≤ α < 1`), the two-stage
chance-constrained formulation requires fixed binary routing `x` across scenarios while allowing
scenario-dependent node service times `w k i ω` satisfying the deterministic timing, precedence,
and `[a i, b i]` time-window constraints with probability at least `1 - α`. Over a finite
scenario space `Ω` with scenario probabilities `p : Ω → ℝ`, the repaired Big-$M$ mixed-integer
linear reformulation `SPM(d)` introduces binary scenario-exclusion variables `z : Ω → ℝ` with
budget `∑ ω, p ω * z ω ≤ α`.

## Main declarations

- **Chance-constrained modified PDPTW**: `Papers.arxiv_2203_17033.ccTimingEvent`,
  `Papers.arxiv_2203_17033.measurableSet_ccTimingEvent`,
  `Papers.arxiv_2203_17033.ccConstraintRes`,
  `Papers.arxiv_2203_17033.IsCCPDPTWFeasible`,
  `Papers.arxiv_2203_17033.isCCPDPTWFeasible_iff_isMeasureJCCFeasible`,
  `Papers.arxiv_2203_17033.IsStaticCCPDPTWFeasible`,
  `Papers.arxiv_2203_17033.ccOptVal`, `Papers.arxiv_2203_17033.IsCCPDPTWOptimal`.
- **Finite-scenario Big-$M$ MILP `SPM(d)`**:
  `Papers.arxiv_2203_17033.IsSPMTimingFeasible`,
  `Papers.arxiv_2203_17033.IsSPMFeasible`,
  `Papers.arxiv_2203_17033.IsSPMZeroLowerFeasible`,
  `Papers.arxiv_2203_17033.spmOptVal`, `Papers.arxiv_2203_17033.IsSPMOptimal`,
  `Papers.arxiv_2203_17033.exists_isSPMOptimal_of_nonempty`.
- **Chance-constraint to `SPM(d)` Big-$M$ equivalence**:
  `Papers.arxiv_2203_17033.scenarioProbMeasure`,
  `Papers.arxiv_2203_17033.isProbabilityMeasure_scenarioProbMeasure`,
  `Papers.arxiv_2203_17033.IsSPMFeasible.toCCPDPTWFeasible`,
  `Papers.arxiv_2203_17033.exists_wz_isSPMFeasible_of_isCCPDPTWFeasible`,
  `Papers.arxiv_2203_17033.exists_wz_isSPMFeasible_iff_exists_isCCPDPTWFeasible`,
  `Papers.arxiv_2203_17033.spmOptVal_eq_ccOptVal`.
- **Robust `α = 0` specialization, monotonicity, and three-scenario witness**:
  `Papers.arxiv_2203_17033.isSPMFeasible_zero_alpha_iff`,
  `Papers.arxiv_2203_17033.IsDMFeasible.toSPMFeasible_zero_alpha_of_le`,
  `Papers.arxiv_2203_17033.spmOptVal_zero_alpha_le_dmOptVal`,
  `Papers.arxiv_2203_17033.IsSPMFeasible.mono_alpha`,
  `Papers.arxiv_2203_17033.IsSPMFeasible.mono_M`,
  `Papers.arxiv_2203_17033.IsSPMFeasible.antitone_d`,
  `Papers.arxiv_2203_17033.exists_nontrivial_spm_three_scenario_witness`.

## Source correspondence

Corresponds to Section 4.2 (`Stochastic modified PDPTW`) of
`main.tex` (`arXiv:2203.17033v1`, lines 169–208):

- Eq. (11) (lines 170–188, chance-constrained model): `ccTimingEvent`, `ccConstraintRes`,
  `IsCCPDPTWFeasible`, `isCCPDPTWFeasible_iff_isMeasureJCCFeasible`, `IsStaticCCPDPTWFeasible`,
  `ccOptVal`, `IsCCPDPTWOptimal`.
- Eqs. (12)–(23) (`SPM(d)`, lines 188–208): `IsSPMTimingFeasible`, `IsSPMFeasible`,
  `IsSPMZeroLowerFeasible`, `spmOptVal`, `IsSPMOptimal`, `exists_isSPMOptimal_of_nonempty`,
  `IsSPMFeasible.toCCPDPTWFeasible`, `exists_wz_isSPMFeasible_iff_exists_isCCPDPTWFeasible`,
  `spmOptVal_eq_ccOptVal`, `isSPMFeasible_zero_alpha_iff`,
  `IsDMFeasible.toSPMFeasible_zero_alpha_of_le`, `exists_nontrivial_spm_three_scenario_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2203_17033

open MeasureTheory Optimization
open scoped ENNReal NNReal

/-! ### Chance-constrained modified PDPTW -/

section ChanceConstrainedModel

section TimingEvent

variable {n : ℕ} {K Ω : Type*}

/-- Scenario event where `(x, w · · ω)` satisfies all deterministic timing, precedence, and
time-window constraints of `DM(dTil ω)`. -/
def ccTimingEvent (dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (a b : Fin (2 * n + 2) → ℝ) (M : ℝ)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w : K → Fin (2 * n + 2) → Ω → ℝ) : Set Ω :=
  {ω | IsDMTimingFeasible (dTil ω) a b M x (fun k i ↦ w k i ω)}

lemma ccTimingEvent_def (dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (a b : Fin (2 * n + 2) → ℝ) (M : ℝ)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w : K → Fin (2 * n + 2) → Ω → ℝ) :
    ccTimingEvent dTil a b M x w =
      {ω | IsDMTimingFeasible (dTil ω) a b M x (fun k i ↦ w k i ω)} := rfl

@[simp, grind =] lemma mem_ccTimingEvent_iff
    {dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ} {ω : Ω} :
    ω ∈ ccTimingEvent dTil a b M x w ↔
      IsDMTimingFeasible (dTil ω) a b M x (fun k i ↦ w k i ω) := Iff.rfl

/-- Measurability of `ccTimingEvent` when the random travel times `dTil` and recourse service times
`w` are measurable in `ω` (`K` finite). -/
theorem measurableSet_ccTimingEvent [Finite K] [MeasurableSpace Ω]
    {dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M : ℝ}
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    {w : K → Fin (2 * n + 2) → Ω → ℝ}
    (hd : ∀ u v, Measurable (fun ω ↦ dTil ω u v))
    (hw : ∀ k i, Measurable (fun ω ↦ w k i ω)) :
    MeasurableSet (ccTimingEvent dTil a b M x w) := by
  have heq : ccTimingEvent dTil a b M x w =
      ⋂ k : K, (⋂ i : Fin (2 * n + 2), {ω | 0 ≤ w k i ω}) ∩
        (⋂ i ∈ serviceNodes n, ⋂ j : Fin (2 * n + 2),
          {ω | w k i ω + dTil ω i j - M * (1 - x k i j) ≤ w k j ω}) ∩
        (⋂ i : Fin n,
          {ω | w k (pickupIdx i) ω + dTil ω (pickupIdx i) (deliveryIdx i) ≤
            w k (deliveryIdx i) ω}) ∩
        (⋂ i : Fin (2 * n + 2), {ω | a i ≤ w k i ω} ∩ {ω | w k i ω ≤ b i}) := by
    ext ω
    simp only [mem_ccTimingEvent_iff, isDMTimingFeasible_iff, isDMTimingFeasibleForVehicle_iff,
      Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun h k ↦ ⟨⟨⟨(h k).1, (h k).2.1⟩, (h k).2.2.1⟩, (h k).2.2.2⟩,
      fun h k ↦ ⟨(h k).1.1.1, (h k).1.1.2, (h k).1.2, (h k).2⟩⟩
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ (((MeasurableSet.iInter fun i ↦
    measurableSet_le measurable_const (hw k i)).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun j ↦
      measurableSet_le (((hw k i).add (hd i j)).sub_const _) (hw k j))).inter
    (MeasurableSet.iInter fun i ↦ measurableSet_le
      ((hw k (pickupIdx i)).add (hd (pickupIdx i) (deliveryIdx i))) (hw k (deliveryIdx i)))).inter
    (MeasurableSet.iInter fun i ↦ (measurableSet_le measurable_const (hw k i)).inter
      (measurableSet_le (hw k i) measurable_const))

/-- Residual representation of the four timing-constraint groups for bridging to
`ChanceConstrained.IsMeasureJCCFeasible` over `Fin 4`. -/
noncomputable def ccConstraintRes [Fintype K]
    (dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (a b : Fin (2 * n + 2) → ℝ) (M : ℝ) (r : Fin 4)
    (xw : (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) × (K → Fin (2 * n + 2) → Ω → ℝ))
    (ω : Ω) : ℝ :=
  match r with
  | 0 => ((Finset.univ.sup fun k : K ↦ Finset.univ.sup fun i : Fin (2 * n + 2) ↦
      (-xw.2 k i ω).toNNReal : ℝ≥0) : ℝ)
  | 1 => ((Finset.univ.sup fun k : K ↦ (serviceNodes n).sup fun i ↦
      Finset.univ.sup fun j : Fin (2 * n + 2) ↦
        (xw.2 k i ω + dTil ω i j - M * (1 - xw.1 k i j) - xw.2 k j ω).toNNReal : ℝ≥0) : ℝ)
  | 2 => ((Finset.univ.sup fun k : K ↦ Finset.univ.sup fun i : Fin n ↦
      (xw.2 k (pickupIdx i) ω + dTil ω (pickupIdx i) (deliveryIdx i) -
        xw.2 k (deliveryIdx i) ω).toNNReal : ℝ≥0) : ℝ)
  | 3 => ((Finset.univ.sup fun k : K ↦ Finset.univ.sup fun i : Fin (2 * n + 2) ↦
      (max (a i - xw.2 k i ω) (xw.2 k i ω - b i)).toNNReal : ℝ≥0) : ℝ)

private lemma nnreal_coe_sup_le_zero_iff {α : Type*} (s : Finset α) (f : α → ℝ≥0) :
    ((s.sup f : ℝ≥0) : ℝ) ≤ 0 ↔ ∀ a ∈ s, f a = 0 := by
  rw [← NNReal.coe_zero, NNReal.coe_le_coe, show (0 : ℝ≥0) = ⊥ from rfl, Finset.sup_le_iff]
  simp

private lemma sup_eq_zero_iff_forall {α : Type*} (s : Finset α) (f : α → ℝ≥0) :
    s.sup f = 0 ↔ ∀ a ∈ s, f a = 0 := by
  rw [show (0 : ℝ≥0) = ⊥ from rfl, Finset.sup_eq_bot_iff]

/-- Pointwise joint satisfaction of `ccConstraintRes dTil a b M` coincides with
`IsDMTimingFeasible (dTil ω) a b M x (fun k i ↦ w k i ω)`. -/
theorem jointSatisfied_ccConstraintRes_iff [Fintype K]
    {dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ} {ω : Ω} :
    ChanceConstrained.JointSatisfied (ccConstraintRes dTil a b M) (x, w) ω ↔
      IsDMTimingFeasible (dTil ω) a b M x (fun k i ↦ w k i ω) := by
  rw [ChanceConstrained.jointSatisfied_iff, isDMTimingFeasible_iff]
  constructor
  · intro h k
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    dsimp only [ccConstraintRes] at h0 h1 h2 h3
    rw [nnreal_coe_sup_le_zero_iff] at h0 h1 h2 h3
    have h0k := h0 k (Finset.mem_univ k)
    have h1k := h1 k (Finset.mem_univ k)
    have h2k := h2 k (Finset.mem_univ k)
    have h3k := h3 k (Finset.mem_univ k)
    simp only [sup_eq_zero_iff_forall, Finset.mem_univ, forall_const, Real.toNNReal_eq_zero,
      neg_nonpos, sub_nonpos, max_le_iff] at h0k h1k h2k h3k
    exact ⟨h0k, h1k, h2k, h3k⟩
  · intro h r
    fin_cases r <;>
      dsimp only [ccConstraintRes] <;>
      rw [nnreal_coe_sup_le_zero_iff] <;>
      intro k _
    · simp only [sup_eq_zero_iff_forall, Finset.mem_univ, forall_const, Real.toNNReal_eq_zero,
        neg_nonpos]
      exact (h k).1
    · simp only [sup_eq_zero_iff_forall, Finset.mem_univ, forall_const, Real.toNNReal_eq_zero,
        sub_nonpos]
      exact (h k).2.1
    · simp only [sup_eq_zero_iff_forall, Finset.mem_univ, forall_const, Real.toNNReal_eq_zero,
        sub_nonpos]
      exact (h k).2.2.1
    · simp only [sup_eq_zero_iff_forall, Finset.mem_univ, forall_const, Real.toNNReal_eq_zero,
        max_le_iff, sub_nonpos]
      exact (h k).2.2.2

/-- `ChanceConstrained.jointSatisfiedEvent` for `ccConstraintRes` equals `ccTimingEvent`. -/
theorem jointSatisfiedEvent_ccConstraintRes_eq [Fintype K]
    (dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (a b : Fin (2 * n + 2) → ℝ) (M : ℝ)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w : K → Fin (2 * n + 2) → Ω → ℝ) :
    ChanceConstrained.jointSatisfiedEvent (ccConstraintRes dTil a b M) (x, w) =
      ccTimingEvent dTil a b M x w := by
  ext ω
  exact jointSatisfied_ccConstraintRes_iff

end TimingEvent

private lemma finite_binary_routing_cc {n : ℕ} {K : Type*} [Finite K] :
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ | ∀ k i j, IsBinary (x k i j)}.Finite := by
  have h2 : ∀ i : Fin (2 * n + 2), {xi : Fin (2 * n + 2) → ℝ | ∀ j, IsBinary (xi j)}.Finite :=
    fun _ ↦ by
      rw [show {xi : Fin (2 * n + 2) → ℝ | ∀ j, IsBinary (xi j)} =
          {xi | ∀ j : Fin (2 * n + 2), xi j ∈ ({0, 1} : Set ℝ)} by
        ext xi; simp [Optimization.isBinary_iff]]
      exact Set.Finite.pi' fun _ ↦ (Set.finite_singleton (1 : ℝ)).insert 0
  exact Set.Finite.pi' fun _ ↦ Set.Finite.pi' h2

section CCFeasibility

variable {n : ℕ} {K Ω : Type*} [Fintype K] [MeasurableSpace Ω]

/-- Two-stage chance-constrained modified PDPTW feasibility (Eq. (11), Section 4.2): fixed binary
routing `x` (`IsDMRoutingFeasible x`), measurable joint-timing event `ccTimingEvent dTil a b M x w`,
and probability bound `1 - α ≤ ℙ.real (ccTimingEvent dTil a b M x w)`. -/
def IsCCPDPTWFeasible (ℙ : Measure Ω)
    (dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (a b : Fin (2 * n + 2) → ℝ) (M α : ℝ)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w : K → Fin (2 * n + 2) → Ω → ℝ) : Prop :=
  IsDMRoutingFeasible x ∧ MeasurableSet (ccTimingEvent dTil a b M x w) ∧
    1 - α ≤ ℙ.real (ccTimingEvent dTil a b M x w)

lemma isCCPDPTWFeasible_def (ℙ : Measure Ω)
    (dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (a b : Fin (2 * n + 2) → ℝ) (M α : ℝ)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w : K → Fin (2 * n + 2) → Ω → ℝ) :
    IsCCPDPTWFeasible ℙ dTil a b M α x w =
      (IsDMRoutingFeasible x ∧ MeasurableSet (ccTimingEvent dTil a b M x w) ∧
        1 - α ≤ ℙ.real (ccTimingEvent dTil a b M x w)) := rfl

@[simp, grind =] lemma isCCPDPTWFeasible_iff {ℙ : Measure Ω}
    {dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M α : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ} :
    IsCCPDPTWFeasible ℙ dTil a b M α x w ↔
      IsDMRoutingFeasible x ∧ MeasurableSet (ccTimingEvent dTil a b M x w) ∧
        1 - α ≤ ℙ.real (ccTimingEvent dTil a b M x w) := Iff.rfl

/-- Bridge connecting `IsCCPDPTWFeasible` to `ChanceConstrained.IsMeasureJCCFeasible` from
`PaperLib.Optimization.ChanceConstrained.Basic`. -/
theorem isCCPDPTWFeasible_iff_isMeasureJCCFeasible {ℙ : Measure Ω}
    {dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M α : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ} :
    IsCCPDPTWFeasible ℙ dTil a b M α x w ↔
      IsDMRoutingFeasible x ∧ MeasurableSet (ccTimingEvent dTil a b M x w) ∧
        ChanceConstrained.IsMeasureJCCFeasible ℙ (ccConstraintRes dTil a b M) α (x, w) := by
  simp only [isCCPDPTWFeasible_iff, ChanceConstrained.isMeasureJCCFeasible_iff,
    jointSatisfiedEvent_ccConstraintRes_eq]

/-- Non-anticipative (static-timing) specialization of the chance-constrained modified PDPTW
matching the literal unindexed `w_{k,i}` display in Eq. (11). -/
def IsStaticCCPDPTWFeasible (ℙ : Measure Ω)
    (dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (a b : Fin (2 * n + 2) → ℝ) (M α : ℝ)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w₀ : K → Fin (2 * n + 2) → ℝ) : Prop :=
  IsCCPDPTWFeasible ℙ dTil a b M α x (fun k i _ ↦ w₀ k i)

lemma isStaticCCPDPTWFeasible_def (ℙ : Measure Ω)
    (dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (a b : Fin (2 * n + 2) → ℝ) (M α : ℝ)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w₀ : K → Fin (2 * n + 2) → ℝ) :
    IsStaticCCPDPTWFeasible ℙ dTil a b M α x w₀ =
      IsCCPDPTWFeasible ℙ dTil a b M α x (fun k i _ ↦ w₀ k i) := rfl

@[simp, grind =] lemma isStaticCCPDPTWFeasible_iff {ℙ : Measure Ω}
    {dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M α : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w₀ : K → Fin (2 * n + 2) → ℝ} :
    IsStaticCCPDPTWFeasible ℙ dTil a b M α x w₀ ↔
      IsCCPDPTWFeasible ℙ dTil a b M α x (fun k i _ ↦ w₀ k i) := Iff.rfl

/-- Every static chance-constrained feasible pair `(x, w₀)` yields an adaptive recourse feasible
pair `(x, fun k i _ ↦ w₀ k i)`. -/
theorem IsStaticCCPDPTWFeasible.toCCPDPTWFeasible {ℙ : Measure Ω}
    {dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M α : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {w₀ : K → Fin (2 * n + 2) → ℝ}
    (h : IsStaticCCPDPTWFeasible ℙ dTil a b M α x w₀) :
    IsCCPDPTWFeasible ℙ dTil a b M α x (fun k i _ ↦ w₀ k i) := h

/-- Monotonicity of `IsCCPDPTWFeasible` in the risk allowance `α`: enlarging `α ≤ α'` preserves
chance-constrained feasibility. -/
theorem IsCCPDPTWFeasible.mono_alpha {ℙ : Measure Ω}
    {dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M α α' : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ}
    (h : IsCCPDPTWFeasible ℙ dTil a b M α x w) (hα : α ≤ α') :
    IsCCPDPTWFeasible ℙ dTil a b M α' x w :=
  ⟨h.1, h.2.1, (sub_le_sub_left hα 1).trans h.2.2⟩

/-- Monotonicity of `IsCCPDPTWFeasible` in the Big-$M$ constant `M ≤ M'` when the enlarged
timing event remains measurable (in particular whenever `dTil` and `w` are measurable). -/
theorem IsCCPDPTWFeasible.mono_M {ℙ : Measure Ω} [IsFiniteMeasure ℙ]
    {dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M M' α : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ}
    (h : IsCCPDPTWFeasible ℙ dTil a b M α x w) (hM : M ≤ M')
    (hm : MeasurableSet (ccTimingEvent dTil a b M' x w)) :
    IsCCPDPTWFeasible ℙ dTil a b M' α x w := by
  refine ⟨h.1, hm, h.2.2.trans (measureReal_mono fun ω hω ↦ ?_)⟩
  exact (IsDMFeasible.mono_M ⟨h.1, hω⟩ hM).2

/-- Antitonicity of `IsCCPDPTWFeasible` in the random travel-time matrix `dTil ≤ dTil'` when the
relaxed timing event remains measurable. -/
theorem IsCCPDPTWFeasible.antitone_d {ℙ : Measure Ω} [IsFiniteMeasure ℙ]
    {dTil dTil' : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M α : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ}
    (h : IsCCPDPTWFeasible ℙ dTil' a b M α x w) (hd : ∀ ω u v, dTil ω u v ≤ dTil' ω u v)
    (hm : MeasurableSet (ccTimingEvent dTil a b M x w)) :
    IsCCPDPTWFeasible ℙ dTil a b M α x w := by
  refine ⟨h.1, hm, h.2.2.trans (measureReal_mono fun ω hω ↦ ?_)⟩
  exact (IsDMFeasible.antitone_d ⟨h.1, hω⟩ (hd ω)).2

section CCObjective

variable (f : (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) → ℝ) (ℙ : Measure Ω)
  (dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
  (a b : Fin (2 * n + 2) → ℝ) (M α : ℝ)

/-- Optimal objective value `inf {f x | ∃ w, IsCCPDPTWFeasible ℙ dTil a b M α x w}` (remember
`sInf ∅ = 0` in `ℝ`; guard comparisons with feasibility nonemptiness). -/
noncomputable def ccOptVal : ℝ :=
  sInf (f '' {x | ∃ w, IsCCPDPTWFeasible ℙ dTil a b M α x w})

lemma ccOptVal_def :
    ccOptVal f ℙ dTil a b M α = sInf (f '' {x | ∃ w, IsCCPDPTWFeasible ℙ dTil a b M α x w}) :=
  rfl

@[simp, grind =] lemma ccOptVal_apply :
    ccOptVal f ℙ dTil a b M α = sInf (f '' {x | ∃ w, IsCCPDPTWFeasible ℙ dTil a b M α x w}) :=
  rfl

/-- Optimality of `(x, w)` for the two-stage chance-constrained modified PDPTW. -/
def IsCCPDPTWOptimal (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w : K → Fin (2 * n + 2) → Ω → ℝ) : Prop :=
  IsCCPDPTWFeasible ℙ dTil a b M α x w ∧
    ∀ x' w', IsCCPDPTWFeasible ℙ dTil a b M α x' w' → f x ≤ f x'

lemma isCCPDPTWOptimal_def (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w : K → Fin (2 * n + 2) → Ω → ℝ) :
    IsCCPDPTWOptimal f ℙ dTil a b M α x w =
      (IsCCPDPTWFeasible ℙ dTil a b M α x w ∧
        ∀ x' w', IsCCPDPTWFeasible ℙ dTil a b M α x' w' → f x ≤ f x') := rfl

@[simp, grind =] lemma isCCPDPTWOptimal_iff
    {f : (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) → ℝ} {ℙ : Measure Ω}
    {dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M α : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ} :
    IsCCPDPTWOptimal f ℙ dTil a b M α x w ↔
      IsCCPDPTWFeasible ℙ dTil a b M α x w ∧
        ∀ x' w', IsCCPDPTWFeasible ℙ dTil a b M α x' w' → f x ≤ f x' := Iff.rfl

private lemma cc_feasible_obj_bddBelow :
    BddBelow (f '' {x | ∃ w, IsCCPDPTWFeasible ℙ dTil a b M α x w}) := by
  by_cases hne :
      {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ |
        ∃ w, IsCCPDPTWFeasible ℙ dTil a b M α x w}.Nonempty
  · have hSfin : {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ |
        ∃ w, IsCCPDPTWFeasible ℙ dTil a b M α x w}.Finite :=
      finite_binary_routing_cc.subset fun _ ⟨_, hw⟩ ↦ hw.1.1
    obtain ⟨x₀, _, hxMin⟩ := hSfin.toFinset.exists_min_image f
      (let ⟨x₁, hx₁⟩ := hne; ⟨x₁, hSfin.mem_toFinset.mpr hx₁⟩)
    exact ⟨f x₀, fun _ ⟨x', hx', hEq⟩ ↦ hEq ▸ hxMin x' (hSfin.mem_toFinset.mpr hx')⟩
  · rw [show f '' {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ |
        ∃ w, IsCCPDPTWFeasible ℙ dTil a b M α x w} = ∅ from
      Set.image_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)]
    exact bddBelow_empty

/-- Any chance-constrained feasible pair `(x, w)` upper-bounds `ccOptVal`. -/
theorem ccOptVal_le_of_feasible {f : (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) → ℝ}
    {ℙ : Measure Ω} {dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M α : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ}
    (hfeas : IsCCPDPTWFeasible ℙ dTil a b M α x w) :
    ccOptVal f ℙ dTil a b M α ≤ f x :=
  csInf_le (cc_feasible_obj_bddBelow f ℙ dTil a b M α) ⟨x, ⟨w, hfeas⟩, rfl⟩

/-- Any optimal pair `(x, w)` achieves `f x = ccOptVal f ℙ dTil a b M α`. -/
theorem IsCCPDPTWOptimal.eq_ccOptVal {f : (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) → ℝ}
    {ℙ : Measure Ω} {dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M α : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ}
    (hopt : IsCCPDPTWOptimal f ℙ dTil a b M α x w) :
    f x = ccOptVal f ℙ dTil a b M α := by
  refine le_antisymm ?_ (ccOptVal_le_of_feasible hopt.1)
  refine le_csInf ⟨f x, ⟨x, ⟨w, hopt.1⟩, rfl⟩⟩ ?_
  rintro _ ⟨x', ⟨w', hfeas'⟩, rfl⟩
  exact hopt.2 x' w' hfeas'

/-- Characterization of `IsCCPDPTWOptimal` in terms of `IsCCPDPTWFeasible` and `ccOptVal`. -/
theorem isCCPDPTWOptimal_iff_eq_ccOptVal {f : (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) → ℝ}
    {ℙ : Measure Ω} {dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M α : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ} :
    IsCCPDPTWOptimal f ℙ dTil a b M α x w ↔
      IsCCPDPTWFeasible ℙ dTil a b M α x w ∧ f x = ccOptVal f ℙ dTil a b M α :=
  ⟨fun h ↦ ⟨h.1, h.eq_ccOptVal⟩, fun ⟨hfeas, heq⟩ ↦
    ⟨hfeas, fun _ _ hfeas' ↦ heq ▸ ccOptVal_le_of_feasible hfeas'⟩⟩

end CCObjective

end CCFeasibility

end ChanceConstrainedModel

/-! ### Finite-scenario Big-$M$ MILP reformulation `SPM(d)` -/

section SPMModel

variable {n : ℕ} {K Ω : Type*}

section SPMTiming

variable [Fintype Ω]

/-- Repaired finite-scenario Big-$M$ timing and scenario-exclusion feasibility for `SPM(d)`:
binary exclusion indicators `z ω ∈ {0, 1}`, nonnegative service times `w k i ω ≥ 0`, Big-$M$
arc timing with `(M₁, M₂)`, pickup-before-delivery precedence with `M₃`, repaired time windows
`a i - M₅ * z ω ≤ w k i ω ≤ b i + M₄ * z ω`, and weighted violation budget
`∑ ω, p ω * z ω ≤ α`. -/
def IsSPMTimingFeasible (d : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) (p : Ω → ℝ)
    (a b : Fin (2 * n + 2) → ℝ) (M₁ M₂ M₃ M₄ M₅ α : ℝ)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w : K → Fin (2 * n + 2) → Ω → ℝ) (z : Ω → ℝ) : Prop :=
  (∀ ω, IsBinary (z ω)) ∧
  (∀ k i ω, 0 ≤ w k i ω) ∧
  (∀ i ∈ serviceNodes n, ∀ j k ω,
    w k i ω + d ω i j - M₁ * (1 - x k i j) - M₂ * z ω ≤ w k j ω) ∧
  (∀ i : Fin n, ∀ k ω,
    w k (pickupIdx i) ω + d ω (pickupIdx i) (deliveryIdx i) ≤ w k (deliveryIdx i) ω + M₃ * z ω) ∧
  (∀ i k ω, a i - M₅ * z ω ≤ w k i ω ∧ w k i ω ≤ b i + M₄ * z ω) ∧
  ∑ ω : Ω, p ω * z ω ≤ α

lemma isSPMTimingFeasible_def (d : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) (p : Ω → ℝ)
    (a b : Fin (2 * n + 2) → ℝ) (M₁ M₂ M₃ M₄ M₅ α : ℝ)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w : K → Fin (2 * n + 2) → Ω → ℝ) (z : Ω → ℝ) :
    IsSPMTimingFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z =
      ((∀ ω, IsBinary (z ω)) ∧ (∀ k i ω, 0 ≤ w k i ω) ∧
      (∀ i ∈ serviceNodes n, ∀ j k ω,
        w k i ω + d ω i j - M₁ * (1 - x k i j) - M₂ * z ω ≤ w k j ω) ∧
      (∀ i : Fin n, ∀ k ω,
        w k (pickupIdx i) ω + d ω (pickupIdx i) (deliveryIdx i) ≤
          w k (deliveryIdx i) ω + M₃ * z ω) ∧
      (∀ i k ω, a i - M₅ * z ω ≤ w k i ω ∧ w k i ω ≤ b i + M₄ * z ω) ∧
      ∑ ω : Ω, p ω * z ω ≤ α) := rfl

@[simp, grind =] lemma isSPMTimingFeasible_iff
    {d : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {p : Ω → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M₁ M₂ M₃ M₄ M₅ α : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ} {z : Ω → ℝ} :
    IsSPMTimingFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z ↔
      (∀ ω, IsBinary (z ω)) ∧ (∀ k i ω, 0 ≤ w k i ω) ∧
      (∀ i ∈ serviceNodes n, ∀ j k ω,
        w k i ω + d ω i j - M₁ * (1 - x k i j) - M₂ * z ω ≤ w k j ω) ∧
      (∀ i : Fin n, ∀ k ω,
        w k (pickupIdx i) ω + d ω (pickupIdx i) (deliveryIdx i) ≤
          w k (deliveryIdx i) ω + M₃ * z ω) ∧
      (∀ i k ω, a i - M₅ * z ω ≤ w k i ω ∧ w k i ω ≤ b i + M₄ * z ω) ∧
      ∑ ω : Ω, p ω * z ω ≤ α := Iff.rfl

end SPMTiming

section SPMFeasibleAndOpt

variable [Fintype K] [Fintype Ω]

/-- Full feasibility of `(x, w, z)` for the repaired stochastic modified PDPTW model `SPM(d)`. -/
def IsSPMFeasible (d : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) (p : Ω → ℝ)
    (a b : Fin (2 * n + 2) → ℝ) (M₁ M₂ M₃ M₄ M₅ α : ℝ)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w : K → Fin (2 * n + 2) → Ω → ℝ) (z : Ω → ℝ) : Prop :=
  IsDMRoutingFeasible x ∧ IsSPMTimingFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z

lemma isSPMFeasible_def (d : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) (p : Ω → ℝ)
    (a b : Fin (2 * n + 2) → ℝ) (M₁ M₂ M₃ M₄ M₅ α : ℝ)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w : K → Fin (2 * n + 2) → Ω → ℝ) (z : Ω → ℝ) :
    IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z =
      (IsDMRoutingFeasible x ∧ IsSPMTimingFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z) := rfl

@[simp, grind =] lemma isSPMFeasible_iff
    {d : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {p : Ω → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M₁ M₂ M₃ M₄ M₅ α : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ} {z : Ω → ℝ} :
    IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z ↔
      IsDMRoutingFeasible x ∧ IsSPMTimingFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z := Iff.rfl

/-- Parameter-free lower-window variant `a_i (1 - z_ω) ≤ w_{k,i,ω}` of `SPM(d)` for nonnegative
lower time windows `0 ≤ a_i`, eliminating `M₅`. -/
def IsSPMZeroLowerFeasible (d : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) (p : Ω → ℝ)
    (a b : Fin (2 * n + 2) → ℝ) (M₁ M₂ M₃ M₄ α : ℝ)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w : K → Fin (2 * n + 2) → Ω → ℝ) (z : Ω → ℝ) : Prop :=
  IsDMRoutingFeasible x ∧
  (∀ ω, IsBinary (z ω)) ∧
  (∀ k i ω, 0 ≤ w k i ω) ∧
  (∀ i ∈ serviceNodes n, ∀ j k ω,
    w k i ω + d ω i j - M₁ * (1 - x k i j) - M₂ * z ω ≤ w k j ω) ∧
  (∀ i : Fin n, ∀ k ω,
    w k (pickupIdx i) ω + d ω (pickupIdx i) (deliveryIdx i) ≤ w k (deliveryIdx i) ω + M₃ * z ω) ∧
  (∀ i k ω, a i * (1 - z ω) ≤ w k i ω ∧ w k i ω ≤ b i + M₄ * z ω) ∧
  ∑ ω : Ω, p ω * z ω ≤ α

lemma isSPMZeroLowerFeasible_def (d : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) (p : Ω → ℝ)
    (a b : Fin (2 * n + 2) → ℝ) (M₁ M₂ M₃ M₄ α : ℝ)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w : K → Fin (2 * n + 2) → Ω → ℝ) (z : Ω → ℝ) :
    IsSPMZeroLowerFeasible d p a b M₁ M₂ M₃ M₄ α x w z =
      (IsDMRoutingFeasible x ∧ (∀ ω, IsBinary (z ω)) ∧ (∀ k i ω, 0 ≤ w k i ω) ∧
      (∀ i ∈ serviceNodes n, ∀ j k ω,
        w k i ω + d ω i j - M₁ * (1 - x k i j) - M₂ * z ω ≤ w k j ω) ∧
      (∀ i : Fin n, ∀ k ω,
        w k (pickupIdx i) ω + d ω (pickupIdx i) (deliveryIdx i) ≤
          w k (deliveryIdx i) ω + M₃ * z ω) ∧
      (∀ i k ω, a i * (1 - z ω) ≤ w k i ω ∧ w k i ω ≤ b i + M₄ * z ω) ∧
      ∑ ω : Ω, p ω * z ω ≤ α) := rfl

@[simp, grind =] lemma isSPMZeroLowerFeasible_iff
    {d : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {p : Ω → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M₁ M₂ M₃ M₄ α : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ} {z : Ω → ℝ} :
    IsSPMZeroLowerFeasible d p a b M₁ M₂ M₃ M₄ α x w z ↔
      IsDMRoutingFeasible x ∧ (∀ ω, IsBinary (z ω)) ∧ (∀ k i ω, 0 ≤ w k i ω) ∧
      (∀ i ∈ serviceNodes n, ∀ j k ω,
        w k i ω + d ω i j - M₁ * (1 - x k i j) - M₂ * z ω ≤ w k j ω) ∧
      (∀ i : Fin n, ∀ k ω,
        w k (pickupIdx i) ω + d ω (pickupIdx i) (deliveryIdx i) ≤
          w k (deliveryIdx i) ω + M₃ * z ω) ∧
      (∀ i k ω, a i * (1 - z ω) ≤ w k i ω ∧ w k i ω ≤ b i + M₄ * z ω) ∧
      ∑ ω : Ω, p ω * z ω ≤ α := Iff.rfl

/-- Any `IsSPMZeroLowerFeasible` solution satisfies `IsSPMFeasible` whenever `a i ≤ M₅`. -/
theorem IsSPMZeroLowerFeasible.toIsSPMFeasible
    {d : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {p : Ω → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M₁ M₂ M₃ M₄ M₅ α : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ} {z : Ω → ℝ}
    (h : IsSPMZeroLowerFeasible d p a b M₁ M₂ M₃ M₄ α x w z) (hM₅ : ∀ i, a i ≤ M₅) :
    IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun i k ω ↦ ⟨?_, (h.2.2.2.2.2.1 i k ω).2⟩,
    h.2.2.2.2.2.2⟩
  have hmul := mul_le_mul_of_nonneg_right (hM₅ i) (h.2.1 ω).nonneg
  linarith [(h.2.2.2.2.2.1 i k ω).1]

section SPMObjective

variable (f : (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) → ℝ)
  (d : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) (p : Ω → ℝ)
  (a b : Fin (2 * n + 2) → ℝ) (M₁ M₂ M₃ M₄ M₅ α : ℝ)

/-- Optimal objective value `SPM(d) = inf {f x | ∃ w z, IsSPMFeasible ...}` (remember
`sInf ∅ = 0` in `ℝ`; guard comparisons with feasibility nonemptiness). -/
noncomputable def spmOptVal : ℝ :=
  sInf (f '' {x | ∃ w z, IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z})

lemma spmOptVal_def :
    spmOptVal f d p a b M₁ M₂ M₃ M₄ M₅ α =
      sInf (f '' {x | ∃ w z, IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z}) := rfl

@[simp, grind =] lemma spmOptVal_apply :
    spmOptVal f d p a b M₁ M₂ M₃ M₄ M₅ α =
      sInf (f '' {x | ∃ w z, IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z}) := rfl

/-- Optimality of `(x, w, z)` for `SPM(d)` with objective `f`. -/
def IsSPMOptimal (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w : K → Fin (2 * n + 2) → Ω → ℝ) (z : Ω → ℝ) : Prop :=
  IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z ∧
    ∀ x' w' z', IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x' w' z' → f x ≤ f x'

lemma isSPMOptimal_def (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w : K → Fin (2 * n + 2) → Ω → ℝ) (z : Ω → ℝ) :
    IsSPMOptimal f d p a b M₁ M₂ M₃ M₄ M₅ α x w z =
      (IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z ∧
        ∀ x' w' z', IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x' w' z' → f x ≤ f x') := rfl

@[simp, grind =] lemma isSPMOptimal_iff
    {f : (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) → ℝ}
    {d : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {p : Ω → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M₁ M₂ M₃ M₄ M₅ α : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ} {z : Ω → ℝ} :
    IsSPMOptimal f d p a b M₁ M₂ M₃ M₄ M₅ α x w z ↔
      IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z ∧
        ∀ x' w' z', IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x' w' z' → f x ≤ f x' := Iff.rfl

private lemma spm_feasible_obj_bddBelow :
    BddBelow (f '' {x | ∃ w z, IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z}) := by
  by_cases hne :
      {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ |
        ∃ w z, IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z}.Nonempty
  · have hSfin : {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ |
        ∃ w z, IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z}.Finite :=
      finite_binary_routing_cc.subset fun _ ⟨_, _, hz⟩ ↦ hz.1.1
    obtain ⟨x₀, _, hxMin⟩ := hSfin.toFinset.exists_min_image f
      (let ⟨x₁, hx₁⟩ := hne; ⟨x₁, hSfin.mem_toFinset.mpr hx₁⟩)
    exact ⟨f x₀, fun _ ⟨x', hx', hEq⟩ ↦ hEq ▸ hxMin x' (hSfin.mem_toFinset.mpr hx')⟩
  · rw [show f '' {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ |
        ∃ w z, IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z} = ∅ from
      Set.image_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)]
    exact bddBelow_empty

/-- Any `SPM(d)`-feasible `(x, w, z)` upper-bounds `spmOptVal`. -/
theorem spmOptVal_le_of_feasible
    {f : (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) → ℝ}
    {d : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {p : Ω → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M₁ M₂ M₃ M₄ M₅ α : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ} {z : Ω → ℝ}
    (hfeas : IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z) :
    spmOptVal f d p a b M₁ M₂ M₃ M₄ M₅ α ≤ f x :=
  csInf_le (spm_feasible_obj_bddBelow f d p a b M₁ M₂ M₃ M₄ M₅ α) ⟨x, ⟨w, z, hfeas⟩, rfl⟩

/-- Any optimal `(x, w, z)` for `SPM(d)` achieves `f x = spmOptVal`. -/
theorem IsSPMOptimal.eq_spmOptVal
    {f : (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) → ℝ}
    {d : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {p : Ω → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M₁ M₂ M₃ M₄ M₅ α : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ} {z : Ω → ℝ}
    (hopt : IsSPMOptimal f d p a b M₁ M₂ M₃ M₄ M₅ α x w z) :
    f x = spmOptVal f d p a b M₁ M₂ M₃ M₄ M₅ α := by
  refine le_antisymm ?_ (spmOptVal_le_of_feasible hopt.1)
  refine le_csInf ⟨f x, ⟨x, ⟨w, z, hopt.1⟩, rfl⟩⟩ ?_
  rintro _ ⟨x', ⟨w', z', hfeas'⟩, rfl⟩
  exact hopt.2 x' w' z' hfeas'

/-- Characterization of `IsSPMOptimal` in terms of `IsSPMFeasible` and `spmOptVal`. -/
theorem isSPMOptimal_iff_eq_spmOptVal
    {f : (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) → ℝ}
    {d : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {p : Ω → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M₁ M₂ M₃ M₄ M₅ α : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ} {z : Ω → ℝ} :
    IsSPMOptimal f d p a b M₁ M₂ M₃ M₄ M₅ α x w z ↔
      IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z ∧
        f x = spmOptVal f d p a b M₁ M₂ M₃ M₄ M₅ α :=
  ⟨fun h ↦ ⟨h.1, h.eq_spmOptVal⟩, fun ⟨hfeas, heq⟩ ↦
    ⟨hfeas, fun _ _ _ hfeas' ↦ heq ▸ spmOptVal_le_of_feasible hfeas'⟩⟩

/-- Attainment of `spmOptVal`: whenever `SPM(d)` has a feasible solution, there exists an optimal
tuple `(x, w, z)` attaining `f x = spmOptVal`. -/
theorem exists_isSPMOptimal_of_nonempty
    (hne : {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ |
      ∃ w z, IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z}.Nonempty) :
    ∃ x w z, IsSPMOptimal f d p a b M₁ M₂ M₃ M₄ M₅ α x w z ∧
      f x = spmOptVal f d p a b M₁ M₂ M₃ M₄ M₅ α := by
  have hSfin : {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ |
      ∃ w z, IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z}.Finite :=
    finite_binary_routing_cc.subset fun _ ⟨_, _, hfeas⟩ ↦ hfeas.1.1
  obtain ⟨x, hxF, hxMin⟩ := hSfin.toFinset.exists_min_image f
    (let ⟨x₀, hx₀⟩ := hne; ⟨x₀, hSfin.mem_toFinset.mpr hx₀⟩)
  obtain ⟨w, z, hfeas⟩ := hSfin.mem_toFinset.mp hxF
  have hopt : IsSPMOptimal f d p a b M₁ M₂ M₃ M₄ M₅ α x w z :=
    ⟨hfeas, fun x' w' z' hfeas' ↦ hxMin x' (hSfin.mem_toFinset.mpr ⟨w', z', hfeas'⟩)⟩
  exact ⟨x, w, z, hopt, hopt.eq_spmOptVal⟩

end SPMObjective

end SPMFeasibleAndOpt

end SPMModel

/-! ### Exact equivalence between chance-constrained PDPTW and `SPM(d)` -/

section Equivalence

section ScenarioMeasure

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]

/-- Finite discrete scenario measure `∑ ω, ENNReal.ofReal (p ω) • Measure.dirac ω`. -/
noncomputable def scenarioProbMeasure (p : Ω → ℝ) : Measure Ω :=
  ∑ ω : Ω, ENNReal.ofReal (p ω) • Measure.dirac ω

lemma scenarioProbMeasure_def (p : Ω → ℝ) :
    scenarioProbMeasure p = ∑ ω : Ω, ENNReal.ofReal (p ω) • Measure.dirac ω := rfl

/-- When `0 ≤ p ω` and `∑ ω, p ω = 1`, `scenarioProbMeasure p` is a probability measure. -/
theorem isProbabilityMeasure_scenarioProbMeasure {p : Ω → ℝ}
    (hp0 : ∀ ω, 0 ≤ p ω) (hpsum : ∑ ω : Ω, p ω = 1) :
    IsProbabilityMeasure (scenarioProbMeasure p) := by
  refine ⟨?_⟩
  rw [scenarioProbMeasure_def]
  simp only [sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ hp0 ω), hpsum, ENNReal.ofReal_one]

/-- Evaluation of `(scenarioProbMeasure p).real s` as a weighted sum over `s` (for any set `s`
when singletons are measurable and `0 ≤ p`). -/
theorem scenarioProbMeasure_real_eq_sum [MeasurableSingletonClass Ω] {p : Ω → ℝ}
    (hp0 : ∀ ω, 0 ≤ p ω) (s : Set Ω) :
    (scenarioProbMeasure p).real s =
      ∑ ω : Ω, @ite ℝ (ω ∈ s) (Classical.propDecidable _) (p ω) 0 := by
  classical
  have hs : MeasurableSet s := Set.Finite.measurableSet (Set.toFinite s)
  rw [Measure.real, scenarioProbMeasure_def]
  simp only [sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs, Set.indicator_apply, Pi.one_apply]
  have hterm : ∀ ω : Ω, ENNReal.ofReal (p ω) * (if ω ∈ s then (1 : ℝ≥0∞) else 0) =
      ENNReal.ofReal (if ω ∈ s then p ω else 0) := fun ω ↦ by
    by_cases hmem : ω ∈ s <;> simp [hmem]
  simp_rw [hterm, ENNReal.toReal_sum (fun ω _ ↦ ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun ω _ ↦ ENNReal.toReal_ofReal ?_
  split_ifs
  · exact hp0 ω
  · exact le_rfl

/-- Weighted binary sum `∑ ω, p ω * z ω` equals `(scenarioProbMeasure p).real {ω | z ω = 1}`. -/
theorem sum_mul_binary_eq_scenarioProbMeasure_real [MeasurableSingletonClass Ω] {p z : Ω → ℝ}
    (hp0 : ∀ ω, 0 ≤ p ω) (hz : ∀ ω, IsBinary (z ω)) :
    ∑ ω : Ω, p ω * z ω = (scenarioProbMeasure p).real {ω | z ω = 1} := by
  classical
  rw [scenarioProbMeasure_real_eq_sum hp0]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rcases hz ω with h0 | h1
  · simp [h0]
  · simp [h1]

end ScenarioMeasure

section EquivalenceTheorems

variable {n : ℕ} {K Ω : Type*} [Fintype K] [Fintype Ω] [MeasurableSpace Ω]
  [MeasurableSingletonClass Ω]

omit [Fintype K] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
private lemma isDMTimingFeasible_of_spm_zero {d : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {p : Ω → ℝ} {a b : Fin (2 * n + 2) → ℝ} {M₁ M₂ M₃ M₄ M₅ α : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ} {z : Ω → ℝ}
    (h : IsSPMTimingFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z) {ω : Ω} (hz0 : z ω = 0) :
    IsDMTimingFeasible (d ω) a b M₁ x (fun k i ↦ w k i ω) := fun k ↦ by
  refine ⟨fun i ↦ h.2.1 k i ω, fun i hi j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · simpa [hz0] using h.2.2.1 i hi j k ω
  · simpa [hz0] using h.2.2.2.1 i k ω
  · simpa [hz0] using h.2.2.2.2.1 i k ω

/-- Unconditional soundness of `SPM(d)`: every `SPM(d)`-feasible `(x, w, z)` yields a
chance-constrained feasible `(x, w)` under `scenarioProbMeasure p` for arbitrary `M₂..M₅`. -/
theorem IsSPMFeasible.toCCPDPTWFeasible
    {d : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {p : Ω → ℝ}
    (hp0 : ∀ ω, 0 ≤ p ω) (hpsum : ∑ ω : Ω, p ω = 1)
    {a b : Fin (2 * n + 2) → ℝ} {M₁ M₂ M₃ M₄ M₅ α : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ} {z : Ω → ℝ}
    (h : IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z) :
    IsCCPDPTWFeasible (scenarioProbMeasure p) d a b M₁ α x w := by
  have hprob : IsProbabilityMeasure (scenarioProbMeasure p) :=
    isProbabilityMeasure_scenarioProbMeasure hp0 hpsum
  let E := ccTimingEvent d a b M₁ x w
  have hmE : MeasurableSet E := Set.Finite.measurableSet (Set.toFinite E)
  have hsub : Eᶜ ⊆ {ω | z ω = 1} := fun ω hω ↦ by
    change ω ∉ E at hω
    exact (h.2.1 ω).eq_one_of_ne_zero fun hz0 ↦ hω (isDMTimingFeasible_of_spm_zero h.2 hz0)
  have hcompl : (scenarioProbMeasure p).real Eᶜ ≤ α := by
    calc (scenarioProbMeasure p).real Eᶜ
        ≤ (scenarioProbMeasure p).real {ω | z ω = 1} := measureReal_mono hsub
      _ = ∑ ω : Ω, p ω * z ω := (sum_mul_binary_eq_scenarioProbMeasure_real hp0 h.2.1).symm
      _ ≤ α := h.2.2.2.2.2.2
  have hmeas_sum : (scenarioProbMeasure p).real E = 1 - (scenarioProbMeasure p).real Eᶜ := by
    rw [measureReal_compl hmE, probReal_univ]; ring
  exact ⟨h.1, hmE, by linarith⟩

/-- Exact converse reformulation: under Big-$M$ constants dominating the scenario travel times and
time-window bounds, any finite-space chance-constrained feasible `(x, w)` admits a scenario-recourse
tuple `(w', z)` feasible for `SPM(d)`. -/
theorem exists_wz_isSPMFeasible_of_isCCPDPTWFeasible
    {d : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {p : Ω → ℝ}
    (hp0 : ∀ ω, 0 ≤ p ω) (hpsum : ∑ ω : Ω, p ω = 1)
    {a b : Fin (2 * n + 2) → ℝ} {M₁ M₂ M₃ M₄ M₅ α : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ}
    (h : IsCCPDPTWFeasible (scenarioProbMeasure p) d a b M₁ α x w)
    (hM₂ : ∀ ω, ∀ i ∈ serviceNodes n, ∀ j, d ω i j - min M₁ 0 ≤ M₂)
    (hM₃ : ∀ ω (i : Fin n), d ω (pickupIdx i) (deliveryIdx i) ≤ M₃)
    (hM₄ : ∀ i, -b i ≤ M₄) (hM₅ : ∀ i, a i ≤ M₅) :
    ∃ w' z, IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w' z := by
  classical
  have hprob : IsProbabilityMeasure (scenarioProbMeasure p) :=
    isProbabilityMeasure_scenarioProbMeasure hp0 hpsum
  let E := ccTimingEvent d a b M₁ x w
  let z : Ω → ℝ := fun ω ↦ if ω ∈ E then 0 else 1
  let w' : K → Fin (2 * n + 2) → Ω → ℝ := fun k i ω ↦ if ω ∈ E then w k i ω else 0
  have hzBin : ∀ ω, IsBinary (z ω) := fun ω ↦ by
    dsimp only [z]; split_ifs <;> [exact isBinary_zero; exact isBinary_one]
  refine ⟨w', z, h.1, hzBin, fun k i ω ↦ ?_, fun i hi j k ω ↦ ?_, fun i k ω ↦ ?_,
    fun i k ω ↦ ?_, ?_⟩
  · dsimp only [w']; split_ifs with hω
    · exact ((mem_ccTimingEvent_iff.mp hω) k).1 i
    · exact le_rfl
  · dsimp only [w', z]; split_ifs with hω
    · simpa using ((mem_ccTimingEvent_iff.mp hω) k).2.1 i hi j
    · have hmin : min M₁ 0 ≤ M₁ * (1 - x k i j) := by
        rcases h.1.1 k i j with h0 | h1
        · rw [h0, sub_zero, mul_one]; exact min_le_left _ _
        · rw [h1, sub_self, mul_zero]; exact min_le_right _ _
      linarith [hM₂ ω i hi j]
  · dsimp only [w', z]; split_ifs with hω
    · simpa using ((mem_ccTimingEvent_iff.mp hω) k).2.2.1 i
    · simpa using hM₃ ω i
  · dsimp only [w', z]; split_ifs with hω
    · simpa using ((mem_ccTimingEvent_iff.mp hω) k).2.2.2 i
    · constructor <;> linarith [hM₅ i, hM₄ i]
  · have hset : {ω | z ω = 1} = Eᶜ := by
      ext ω; change z ω = 1 ↔ ω ∉ E
      dsimp only [z]; by_cases hω : ω ∈ E <;> simp [hω]
    rw [sum_mul_binary_eq_scenarioProbMeasure_real hp0 hzBin, hset,
      measureReal_compl h.2.1, probReal_univ]
    linarith [h.2.2]

/-- Specialized converse when `0 ≤ M₁` and `M₂` dominates `d ω i j` on service nodes. -/
theorem exists_wz_isSPMFeasible_of_isCCPDPTWFeasible_of_nonneg
    {d : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {p : Ω → ℝ}
    (hp0 : ∀ ω, 0 ≤ p ω) (hpsum : ∑ ω : Ω, p ω = 1)
    {a b : Fin (2 * n + 2) → ℝ} {M₁ M₂ M₃ M₄ M₅ α : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ}
    (h : IsCCPDPTWFeasible (scenarioProbMeasure p) d a b M₁ α x w)
    (hM₁ : 0 ≤ M₁) (hM₂ : ∀ ω, ∀ i ∈ serviceNodes n, ∀ j, d ω i j ≤ M₂)
    (hM₃ : ∀ ω (i : Fin n), d ω (pickupIdx i) (deliveryIdx i) ≤ M₃)
    (hM₄ : ∀ i, -b i ≤ M₄) (hM₅ : ∀ i, a i ≤ M₅) :
    ∃ w' z, IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w' z :=
  exists_wz_isSPMFeasible_of_isCCPDPTWFeasible hp0 hpsum h
    (fun ω i hi j ↦ by rw [min_eq_right hM₁, sub_zero]; exact hM₂ ω i hi j) hM₃ hM₄ hM₅

/-- Exact Big-$M$ reformulation equivalence between `SPM(d)` and the finite-space chance-constrained
modified PDPTW for fixed routing `x`. -/
theorem exists_wz_isSPMFeasible_iff_exists_isCCPDPTWFeasible
    {d : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {p : Ω → ℝ}
    (hp0 : ∀ ω, 0 ≤ p ω) (hpsum : ∑ ω : Ω, p ω = 1)
    {a b : Fin (2 * n + 2) → ℝ} {M₁ M₂ M₃ M₄ M₅ α : ℝ}
    (hM₂ : ∀ ω, ∀ i ∈ serviceNodes n, ∀ j, d ω i j - min M₁ 0 ≤ M₂)
    (hM₃ : ∀ ω (i : Fin n), d ω (pickupIdx i) (deliveryIdx i) ≤ M₃)
    (hM₄ : ∀ i, -b i ≤ M₄) (hM₅ : ∀ i, a i ≤ M₅)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) :
    (∃ w z, IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z) ↔
      ∃ w, IsCCPDPTWFeasible (scenarioProbMeasure p) d a b M₁ α x w :=
  ⟨fun ⟨w, _, h⟩ ↦ ⟨w, h.toCCPDPTWFeasible hp0 hpsum⟩,
    fun ⟨_, h⟩ ↦ exists_wz_isSPMFeasible_of_isCCPDPTWFeasible hp0 hpsum h hM₂ hM₃ hM₄ hM₅⟩

/-- Exact equality of optimal objective values between `SPM(d)` and the finite-space
chance-constrained modified PDPTW under sufficient Big-$M$ constants. -/
theorem spmOptVal_eq_ccOptVal
    (f : (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) → ℝ)
    {d : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {p : Ω → ℝ}
    (hp0 : ∀ ω, 0 ≤ p ω) (hpsum : ∑ ω : Ω, p ω = 1)
    {a b : Fin (2 * n + 2) → ℝ} {M₁ M₂ M₃ M₄ M₅ α : ℝ}
    (hM₂ : ∀ ω, ∀ i ∈ serviceNodes n, ∀ j, d ω i j - min M₁ 0 ≤ M₂)
    (hM₃ : ∀ ω (i : Fin n), d ω (pickupIdx i) (deliveryIdx i) ≤ M₃)
    (hM₄ : ∀ i, -b i ≤ M₄) (hM₅ : ∀ i, a i ≤ M₅) :
    spmOptVal f d p a b M₁ M₂ M₃ M₄ M₅ α =
      ccOptVal f (scenarioProbMeasure p) d a b M₁ α := by
  simp only [spmOptVal_def, ccOptVal_def]
  congr 1; ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, (exists_wz_isSPMFeasible_iff_exists_isCCPDPTWFeasible
      hp0 hpsum hM₂ hM₃ hM₄ hM₅ x).mp hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, (exists_wz_isSPMFeasible_iff_exists_isCCPDPTWFeasible
      hp0 hpsum hM₂ hM₃ hM₄ hM₅ x).mpr hx, rfl⟩

end EquivalenceTheorems

end Equivalence

/-! ### Robust `α = 0` specialization, monotonicity, and three-scenario witness -/

section RobustAndMonotonicity

variable {n : ℕ} {K Ω : Type*} [Fintype K] [Fintype Ω]

/-- Robust `α = 0` characterization (lines 188, 244): when every scenario carries strictly positive
probability `0 < p ω`, feasibility of `SPM(d)` at `α = 0` holds if and only if `z ≡ 0`, `x` is
routing-feasible, and `(x, w · · ω)` is deterministically timing-feasible in every scenario `ω`. -/
theorem isSPMFeasible_zero_alpha_iff
    {d : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {p : Ω → ℝ} (hpPos : ∀ ω, 0 < p ω)
    {a b : Fin (2 * n + 2) → ℝ} {M₁ M₂ M₃ M₄ M₅ : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ} {z : Ω → ℝ} :
    IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ 0 x w z ↔
      IsDMRoutingFeasible x ∧ (∀ ω, z ω = 0) ∧
        ∀ ω, IsDMTimingFeasible (d ω) a b M₁ x (fun k i ↦ w k i ω) := by
  constructor
  · intro h
    have hz0 : ∀ ω, z ω = 0 := fun ω ↦ by
      have hle : ∑ ω' : Ω, p ω' * z ω' ≤ 0 := h.2.2.2.2.2.2
      have hnonneg : ∀ ω' : Ω, 0 ≤ p ω' * z ω' := fun ω' ↦
        mul_nonneg (hpPos ω').le (h.2.1 ω').nonneg
      have hsum0 : ∑ ω' : Ω, p ω' * z ω' = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun ω' _ ↦ hnonneg ω')
      have hterm0 : p ω * z ω = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun ω' _ ↦ hnonneg ω').mp hsum0 ω (Finset.mem_univ ω)
      exact (mul_eq_zero.mp hterm0).resolve_left (hpPos ω).ne'
    refine ⟨h.1, hz0, fun ω k ↦ ⟨fun i ↦ h.2.2.1 k i ω, fun i hi j ↦ ?_,
      fun i ↦ ?_, fun i ↦ ?_⟩⟩
    · simpa [hz0 ω] using h.2.2.2.1 i hi j k ω
    · simpa [hz0 ω] using h.2.2.2.2.1 i k ω
    · simpa [hz0 ω] using h.2.2.2.2.2.1 i k ω
  · rintro ⟨hx, hz0, htime⟩
    refine ⟨hx, fun ω ↦ by rw [hz0 ω]; exact isBinary_zero, fun k i ω ↦ (htime ω k).1 i,
      fun i hi j k ω ↦ by simpa [hz0 ω] using (htime ω k).2.1 i hi j,
      fun i k ω ↦ by simpa [hz0 ω] using (htime ω k).2.2.1 i,
      fun i k ω ↦ by simpa [hz0 ω] using (htime ω k).2.2.2 i,
      by simp [hz0]⟩

/-- Worst-case supremum lifting (line 244): any deterministic solution `(x, w₀)` feasible for the
pointwise upper-bounding travel times `dMax` yields an `α = 0` `SPM(d)`-feasible solution
`(x, fun k i _ ↦ w₀ k i, 0)` whenever `d ω u v ≤ dMax u v`. -/
theorem IsDMFeasible.toSPMFeasible_zero_alpha_of_le
    {d : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {dMax : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M₁ M₂ M₃ M₄ M₅ : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {w₀ : K → Fin (2 * n + 2) → ℝ}
    (h : IsDMFeasible dMax a b M₁ x w₀) (hd : ∀ ω u v, d ω u v ≤ dMax u v) (p : Ω → ℝ) :
    IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ 0 x (fun k i _ ↦ w₀ k i) (fun _ ↦ 0) := by
  refine ⟨h.1, fun _ ↦ isBinary_zero, fun k i _ ↦ (h.2 k).1 i, fun i hi j k ω ↦ ?_,
    fun i k ω ↦ ?_, fun i k _ ↦ ?_, by simp⟩
  · simpa using (IsDMFeasible.antitone_d h (hd ω)).2 k |>.2.1 i hi j
  · simpa using (IsDMFeasible.antitone_d h (hd ω)).2 k |>.2.2.1 i
  · simpa using (h.2 k).2.2.2 i

/-- Optimal-value bound at `α = 0`: when `DM(dMax)` is nonempty and `d ω u v ≤ dMax u v` for all
`ω`, `spmOptVal (α = 0)` is at most `dmOptVal dMax`. -/
theorem spmOptVal_zero_alpha_le_dmOptVal
    (f : (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) → ℝ)
    {d : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {dMax : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M₁ M₂ M₃ M₄ M₅ : ℝ}
    (hd : ∀ ω u v, d ω u v ≤ dMax u v) (p : Ω → ℝ)
    (hne : {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ |
      IsDMRoutingFeasible x ∧ ∃ w, IsDMTimingFeasible dMax a b M₁ x w}.Nonempty) :
    spmOptVal f d p a b M₁ M₂ M₃ M₄ M₅ 0 ≤ dmOptVal f dMax a b M₁ := by
  obtain ⟨x, w, hopt, hval⟩ := exists_isDMOptimal_of_nonempty f hne
  rw [← hval]
  exact spmOptVal_le_of_feasible (hopt.1.toSPMFeasible_zero_alpha_of_le hd p)

/-- Monotonicity of `IsSPMFeasible` in the risk allowance `α ≤ α'`. -/
theorem IsSPMFeasible.mono_alpha
    {d : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {p : Ω → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M₁ M₂ M₃ M₄ M₅ α α' : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ} {z : Ω → ℝ}
    (h : IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z) (hα : α ≤ α') :
    IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α' x w z :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.trans hα⟩

/-- Monotonicity of `IsSPMFeasible` in all five Big-$M$ constants `M₁..M₅`. -/
theorem IsSPMFeasible.mono_M
    {d : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {p : Ω → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M₁ M₂ M₃ M₄ M₅ M₁' M₂' M₃' M₄' M₅' α : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ} {z : Ω → ℝ}
    (h : IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z)
    (h1 : M₁ ≤ M₁') (h2 : M₂ ≤ M₂') (h3 : M₃ ≤ M₃') (h4 : M₄ ≤ M₄') (h5 : M₅ ≤ M₅') :
    IsSPMFeasible d p a b M₁' M₂' M₃' M₄' M₅' α x w z := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun i hi j k ω ↦ ?_, fun i k ω ↦ ?_, fun i k ω ↦ ⟨?_, ?_⟩,
    h.2.2.2.2.2.2⟩
  · have hm1 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr (h.1.1 k i j).le_one)
    have hm2 := mul_le_mul_of_nonneg_right h2 (h.2.1 ω).nonneg
    linarith [h.2.2.2.1 i hi j k ω]
  · have hm3 := mul_le_mul_of_nonneg_right h3 (h.2.1 ω).nonneg
    linarith [h.2.2.2.2.1 i k ω]
  · have hm5 := mul_le_mul_of_nonneg_right h5 (h.2.1 ω).nonneg
    linarith [(h.2.2.2.2.2.1 i k ω).1]
  · have hm4 := mul_le_mul_of_nonneg_right h4 (h.2.1 ω).nonneg
    linarith [(h.2.2.2.2.2.1 i k ω).2]

/-- Antitonicity of `IsSPMFeasible` in the scenario travel-time matrices `d ≤ d'`. -/
theorem IsSPMFeasible.antitone_d
    {d d' : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {p : Ω → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M₁ M₂ M₃ M₄ M₅ α : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Ω → ℝ} {z : Ω → ℝ}
    (h : IsSPMFeasible d' p a b M₁ M₂ M₃ M₄ M₅ α x w z) (hd : ∀ ω u v, d ω u v ≤ d' ω u v) :
    IsSPMFeasible d p a b M₁ M₂ M₃ M₄ M₅ α x w z :=
  ⟨h.1, h.2.1, h.2.2.1,
    fun i hi j k ω ↦ by linarith [h.2.2.2.1 i hi j k ω, hd ω i j],
    fun i k ω ↦ by linarith [h.2.2.2.2.1 i k ω, hd ω (pickupIdx i) (deliveryIdx i)],
    h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

end RobustAndMonotonicity

section Witness

private lemma isChainArc_pair_iff_stoch {J : Type*} {a b : J} {u v : Bool ⊕ J} :
    Scheduling.IsChainArc [a, b] u v ↔
      (u = Scheduling.sourceNode ∧ v = Sum.inr a) ∨
      (u = Sum.inr a ∧ v = Sum.inr b) ∨
      (u = Sum.inr b ∧ v = Scheduling.sinkNode) := by
  rcases Scheduling.eq_sourceNode_or_sinkNode_or_inr u with rfl | rfl | ⟨j, rfl⟩ <;>
    rcases Scheduling.eq_sourceNode_or_sinkNode_or_inr v with rfl | rfl | ⟨j', rfl⟩
  all_goals try (simp only [Scheduling.not_isChainArc_sourceNode_right,
    Scheduling.not_isChainArc_sinkNode_left, Scheduling.isChainArc_sourceNode_cons_iff]; simp; done)
  · simp only [Scheduling.isChainArc_sinkNode_iff_of_ne_nil (by simp : ([a, b] : List J) ≠ [])]
    simp
  · rw [Scheduling.isChainArc_inr_inr_iff]
    simp only [Scheduling.inr_ne_sourceNode, false_and, Scheduling.inr_ne_sinkNode, and_false,
      or_false, Sum.inr.injEq, false_or]
    refine ⟨?_, fun ⟨rfl, rfl⟩ ↦ ⟨[], [], rfl⟩⟩
    rintro ⟨l₁, l₂, h⟩
    cases l₁ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact ⟨h.1.symm, h.2.1.symm⟩
    | cons _ l₁' => have hlen := congrArg List.length h; simp at hlen; omega

/-- Concrete `n = 2`, `K = Fin 2`, `Ω = Fin 3` witness proving joint intended-domain non-vacuity
of `IsSPMFeasible` and `HasValidDepotArcs` with distinct two-vehicle routes (`x 0 ≠ x 1`) and
scenario probabilities `p = ![1 / 2, 1 / 4, 1 / 4]`: feasible at `α = 1 / 4` by excluding
the outlier scenario `ω = 2` (`z = ![0, 0, 1]`), yet strictly infeasible at `α = 0` for any
`(x', w', z')`. -/
theorem exists_nontrivial_spm_three_scenario_witness :
    ∃ (d : Fin 3 → Fin 6 → Fin 6 → ℝ) (p : Fin 3 → ℝ) (a b : Fin 6 → ℝ)
      (M₁ M₂ M₃ M₄ M₅ : ℝ) (x : Fin 2 → Fin 6 → Fin 6 → ℝ)
      (w : Fin 2 → Fin 6 → Fin 3 → ℝ) (z : Fin 3 → ℝ),
      (∀ ω, 0 < p ω) ∧ (∑ ω, p ω = 1) ∧
      IsSPMFeasible (n := 2) d p a b M₁ M₂ M₃ M₄ M₅ (1 / 4) x w z ∧
      HasValidDepotArcs (n := 2) x ∧ x 0 ≠ x 1 ∧ z 2 = 1 ∧
      ∀ (x' : Fin 2 → Fin 6 → Fin 6 → ℝ) (w' : Fin 2 → Fin 6 → Fin 3 → ℝ) (z' : Fin 3 → ℝ),
        ¬ IsSPMFeasible (n := 2) d p a b M₁ M₂ M₃ M₄ M₅ 0 x' w' z' := by
  let d : Fin 3 → Fin 6 → Fin 6 → ℝ := fun ω u v ↦
    if u = v then 0 else if ω = 2 then 20 else 1
  let p : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  let a : Fin 6 → ℝ := fun _ ↦ 0
  let b : Fin 6 → ℝ := fun _ ↦ 10
  let L : Fin 2 → List (Fin 4) := fun k ↦
    if k = 0 then [pickupService (0 : Fin 2), deliveryService (0 : Fin 2)]
    else [pickupService (1 : Fin 2), deliveryService (1 : Fin 2)]
  let x := chainFlow (n := 2) L
  let w : Fin 2 → Fin 6 → Fin 3 → ℝ := fun _ u ω ↦ if ω = 2 then 0 else (u.val : ℝ)
  let z : Fin 3 → ℝ := ![0, 0, 1]
  have hpPos : ∀ ω : Fin 3, 0 < p ω := fun ω ↦ by fin_cases ω <;> dsimp [p] <;> norm_num
  have hpSum : ∑ ω : Fin 3, p ω = 1 := by simp [p, Fin.sum_univ_three]; norm_num
  have hNodup : ∀ k : Fin 2, (L k).Nodup := fun k ↦ by
    fin_cases k
    · change (L 0).Nodup
      rw [show L 0 = [pickupService (0 : Fin 2), deliveryService (0 : Fin 2)] from rfl,
        List.nodup_cons, List.mem_singleton]
      exact ⟨pickupService_ne_deliveryService 0 0, List.nodup_singleton _⟩
    · change (L 1).Nodup
      rw [show L 1 = [pickupService (1 : Fin 2), deliveryService (1 : Fin 2)] from rfl,
        List.nodup_cons, List.mem_singleton]
      exact ⟨pickupService_ne_deliveryService 1 1, List.nodup_singleton _⟩
  have hAssign : ∀ i : Fin 2, ∃! k : Fin 2, pickupService i ∈ L k := fun i ↦ by
    fin_cases i
    · change ∃! k : Fin 2, pickupService (0 : Fin 2) ∈ L k
      refine ⟨0, by simp [L], fun k hk ↦ ?_⟩
      fin_cases k
      · rfl
      · change pickupService (0 : Fin 2) ∈ L 1 at hk
        rw [show L 1 = [pickupService (1 : Fin 2), deliveryService (1 : Fin 2)] from rfl,
          List.mem_cons, List.mem_singleton] at hk
        rcases hk with h | h
        · exact absurd (pickupService_injective 2 h) (by decide)
        · exact absurd h (pickupService_ne_deliveryService 0 1)
    · change ∃! k : Fin 2, pickupService (1 : Fin 2) ∈ L k
      refine ⟨1, by simp [L], fun k hk ↦ ?_⟩
      fin_cases k
      · change pickupService (1 : Fin 2) ∈ L 0 at hk
        rw [show L 0 = [pickupService (0 : Fin 2), deliveryService (0 : Fin 2)] from rfl,
          List.mem_cons, List.mem_singleton] at hk
        rcases hk with h | h
        · exact absurd (pickupService_injective 2 h) (by decide)
        · exact absurd h (pickupService_ne_deliveryService 1 0)
      · rfl
  have hPair : ∀ i : Fin 2, ∀ k : Fin 2, pickupService i ∈ L k ↔ deliveryService i ∈ L k :=
    fun i k ↦ by
      fin_cases i <;> fin_cases k
      · change pickupService (0 : Fin 2) ∈ L 0 ↔ deliveryService (0 : Fin 2) ∈ L 0; simp [L]
      · change pickupService (0 : Fin 2) ∈ L 1 ↔ deliveryService (0 : Fin 2) ∈ L 1
        rw [show L 1 = [pickupService (1 : Fin 2), deliveryService (1 : Fin 2)] from rfl]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd (pickupService_injective 2 h1) (by decide))
            (fun h2 ↦ absurd h2 (pickupService_ne_deliveryService 0 1)),
          fun h ↦ h.elim (fun h1 ↦ absurd h1 (deliveryService_ne_pickupService 1 0))
            (fun h2 ↦ absurd (deliveryService_injective 2 h2) (by decide))⟩
      · change pickupService (1 : Fin 2) ∈ L 0 ↔ deliveryService (1 : Fin 2) ∈ L 0
        rw [show L 0 = [pickupService (0 : Fin 2), deliveryService (0 : Fin 2)] from rfl]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd (pickupService_injective 2 h1) (by decide))
            (fun h2 ↦ absurd h2 (pickupService_ne_deliveryService 1 0)),
          fun h ↦ h.elim (fun h1 ↦ absurd h1 (deliveryService_ne_pickupService 0 1))
            (fun h2 ↦ absurd (deliveryService_injective 2 h2) (by decide))⟩
      · change pickupService (1 : Fin 2) ∈ L 1 ↔ deliveryService (1 : Fin 2) ∈ L 1; simp [L]
  have hRout : IsDMRoutingFeasible x := isDMRoutingFeasible_chainFlow hNodup hAssign hPair
  have hDep : HasValidDepotArcs x := hasValidDepotArcs_chainFlow hNodup
  have h001 : x 0 0 1 = 1 := by
    change chainFlow (n := 2) L 0 0 1 = 1
    rw [chainFlow_apply, show L 0 = [pickupService (0 : Fin 2), deliveryService (0 : Fin 2)] from
        by simp [L], Scheduling.yOfChain_eq_one_iff, isChainArc_pair_iff_stoch]
    exact Or.inl ⟨nodeToAug_sourceIdx 2, nodeToAug_pickupIdx (0 : Fin 2)⟩
  have h101 : x 1 0 1 = 0 := by
    change chainFlow (n := 2) L 1 0 1 = 0
    rw [chainFlow_apply, show L 1 = [pickupService (1 : Fin 2), deliveryService (1 : Fin 2)] from
        by simp [L], Scheduling.yOfChain_eq_zero_iff, isChainArc_pair_iff_stoch]
    rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;>
      [have hEq := (nodeToAug 2).injective (h.trans (nodeToAug_pickupIdx (1 : Fin 2)).symm);
       have hEq := (nodeToAug 2).injective (h.trans (nodeToAug_pickupIdx (1 : Fin 2)).symm);
       have hEq := (nodeToAug 2).injective (h.trans (nodeToAug_deliveryIdx (1 : Fin 2)).symm)] <;>
      exact absurd (congrArg Fin.val hEq) (by simp)
  have hL0 : L 0 = [pickupService (0 : Fin 2), deliveryService (0 : Fin 2)] := by simp [L]
  have hL1 : L 1 = [pickupService (1 : Fin 2), deliveryService (1 : Fin 2)] := by simp [L]
  have hDM01 : ∀ ω : Fin 3, ω ≠ 2 → IsDMFeasible (n := 2) (d ω) a b 10 x (fun k u ↦ w k u ω) := by
    intro ω hne2
    refine isDMFeasible_chainFlow (n := 2) hNodup hAssign hPair (fun _ u ↦ ?_) ?_ ?_ ?_ ?_
    · dsimp only [w]; simp [hne2, Nat.cast_nonneg]
    · intro k u _ v harc
      have hstep : ∀ p q : Fin 6, u = p → v = q → p.val + 1 ≤ q.val →
          w k u ω + d ω u v ≤ w k v ω := by
        rintro p q rfl rfl hpq
        have hne : u ≠ v := fun h ↦ by subst h; omega
        have hpqR : (u.val : ℝ) + 1 ≤ (v.val : ℝ) := by exact_mod_cast hpq
        dsimp only [w, d]; simp [hne, hne2, hpqR]
      have inj := (nodeToAug 2).injective
      fin_cases k
      · change Scheduling.IsChainArc (L 0) _ _ at harc
        rw [hL0, isChainArc_pair_iff_stoch] at harc
        rcases harc with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact hstep 0 1 (inj (hu.trans (nodeToAug_sourceIdx 2).symm))
            (inj (hv.trans (nodeToAug_pickupIdx (0 : Fin 2)).symm)) (by decide)
        · exact hstep 1 3 (inj (hu.trans (nodeToAug_pickupIdx (0 : Fin 2)).symm))
            (inj (hv.trans (nodeToAug_deliveryIdx (0 : Fin 2)).symm)) (by decide)
        · exact hstep 3 5 (inj (hu.trans (nodeToAug_deliveryIdx (0 : Fin 2)).symm))
            (inj (hv.trans (nodeToAug_terminalIdx 2).symm)) (by decide)
      · change Scheduling.IsChainArc (L 1) _ _ at harc
        rw [hL1, isChainArc_pair_iff_stoch] at harc
        rcases harc with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact hstep 0 2 (inj (hu.trans (nodeToAug_sourceIdx 2).symm))
            (inj (hv.trans (nodeToAug_pickupIdx (1 : Fin 2)).symm)) (by decide)
        · exact hstep 2 4 (inj (hu.trans (nodeToAug_pickupIdx (1 : Fin 2)).symm))
            (inj (hv.trans (nodeToAug_deliveryIdx (1 : Fin 2)).symm)) (by decide)
        · exact hstep 4 5 (inj (hu.trans (nodeToAug_deliveryIdx (1 : Fin 2)).symm))
            (inj (hv.trans (nodeToAug_terminalIdx 2).symm)) (by decide)
    · intro k i
      have hd1 : d ω (pickupIdx i) (deliveryIdx i) ≤ 1 := by
        dsimp only [d]; rw [ite_eq_right hne2]; split_ifs <;> norm_num
      have hval : ((pickupIdx i).val : ℝ) + 1 ≤ ((deliveryIdx i).val : ℝ) := by
        simp only [pickupIdx_val, deliveryIdx_val]
        exact_mod_cast (by omega : i.val + 1 + 1 ≤ i.val + 2 + 1)
      dsimp only [w]; simp only [hne2, ↓reduceIte]; linarith
    · intro k u
      dsimp only [a, b, w]; simp only [hne2, ↓reduceIte]
      exact ⟨Nat.cast_nonneg u.val, by exact_mod_cast (by omega : u.val ≤ 10)⟩
    · intro k u _ v
      have hu : (u.val : ℝ) ≤ 5 := by exact_mod_cast (by omega : u.val ≤ 5)
      have hv : (0 : ℝ) ≤ v.val := Nat.cast_nonneg v.val
      have hd1 : d ω u v ≤ 1 := by
        dsimp only [d]; rw [ite_eq_right hne2]; split_ifs <;> norm_num
      dsimp only [w]; simp only [hne2, ↓reduceIte]; linarith
  have hz2 : z 2 = 1 := rfl
  refine ⟨d, p, a, b, 10, 20, 20, 0, 0, x, w, z, hpPos, hpSum,
    ⟨hRout, fun ω ↦ by fin_cases ω <;> [exact isBinary_zero; exact isBinary_zero;
        exact isBinary_one],
      fun k i ω ↦ by dsimp only [w]; split_ifs <;> [exact le_rfl; exact Nat.cast_nonneg _],
      fun i hi j k ω ↦ ?_, fun i k ω ↦ ?_, fun i k ω ↦ ?_, ?_⟩,
    hDep, fun hEq ↦ by linarith [congrFun (congrFun hEq 0) 1, h001, h101], hz2, ?_⟩
  · fin_cases ω
    · simpa [z] using ((hDM01 0 (by decide)).2 k).2.1 i hi j
    · simpa [z] using ((hDM01 1 (by decide)).2 k).2.1 i hi j
    · change w k i 2 + d 2 i j - 10 * (1 - x k i j) - 20 * z 2 ≤ w k j 2
      have hd20 : d 2 i j ≤ 20 := by dsimp only [d]; split_ifs <;> norm_num
      have hsub : 0 ≤ 10 * (1 - x k i j) :=
        mul_nonneg (by norm_num) (sub_nonneg.mpr (hRout.1 k i j).le_one)
      have hw0 : ∀ u, w k u 2 = 0 := fun _ ↦ rfl
      rw [hw0 i, hw0 j, hz2, mul_one]; linarith
  · fin_cases ω
    · simpa [z] using ((hDM01 0 (by decide)).2 k).2.2.1 i
    · simpa [z] using ((hDM01 1 (by decide)).2 k).2.2.1 i
    · change w k (pickupIdx i) 2 + d 2 (pickupIdx i) (deliveryIdx i) ≤
        w k (deliveryIdx i) 2 + 20 * z 2
      have hd20 : d 2 (pickupIdx i) (deliveryIdx i) ≤ 20 := by
        dsimp only [d]; split_ifs <;> norm_num
      have hw0 : ∀ u, w k u 2 = 0 := fun _ ↦ rfl
      rw [hw0 (pickupIdx i), hw0 (deliveryIdx i), hz2, mul_one]; linarith
  · fin_cases ω
    · simpa [z] using ((hDM01 0 (by decide)).2 k).2.2.2 i
    · simpa [z] using ((hDM01 1 (by decide)).2 k).2.2.2 i
    · dsimp only [a, b, w, z]; norm_num
  · simp [p, z, Fin.sum_univ_three]
  · intro x' w' z' h0
    rw [isSPMFeasible_zero_alpha_iff hpPos] at h0
    have htime2 := h0.2.2 2
    obtain ⟨k, _, _⟩ := h0.1.existsUnique_vehicle_pickup 0
    have hprec := (htime2 k).2.2.1 0
    have hwin1 := (htime2 k).2.2.2 (pickupIdx (0 : Fin 2))
    have hwin2 := (htime2 k).2.2.2 (deliveryIdx (0 : Fin 2))
    have hne : pickupIdx (0 : Fin 2) ≠ deliveryIdx (0 : Fin 2) := pickupIdx_ne_deliveryIdx 0 0
    have hd20 : d 2 (pickupIdx (0 : Fin 2)) (deliveryIdx (0 : Fin 2)) = 20 := by
      dsimp only [d]; simp [hne]
    dsimp only [a, b] at hwin1 hwin2
    linarith

end Witness

end Papers.arxiv_2203_17033
