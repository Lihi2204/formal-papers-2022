module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaotong Guo, Ao Qu, Hongmou Zhang, Peyman
   Noursalehi, Jinhua Zhao, "Dissolving the Segmentation of a Shared Mobility Market: A
   Framework and Four Market Structure Designs", arXiv:2204.03616 (arXiv:2204.03616v3),
   https://arxiv.org/abs/2204.03616v3, DOI: https://doi.org/10.1016/j.trc.2023.104397. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03616.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Request-Trip-Vehicle Assignment Optimization, Profit--VMT Equivalence, and Segmentation Loss

This module formalizes the integer request-trip-vehicle (RTV) optimization objectives (total and
penalized vehicle miles traveled, total and maximum assignment profit, and net platform profit),
market-hierarchy monotonicity bounds, multi-platform additive decoupling, profit--VMT equivalence
under fixed customer fares, and a concrete two-platform strict segmentation loss witness under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_03616.assignmentVMT`, `Papers.arxiv_2204_03616.penalizedVMT`,
  `Papers.arxiv_2204_03616.feasibleAssignments`, `Papers.arxiv_2204_03616.minPenalizedVMT`,
  `Papers.arxiv_2204_03616.minPenalizedVMT_antitone`,
  `Papers.arxiv_2204_03616.IsOptimalFullAssignment`,
  `Papers.arxiv_2204_03616.fullAssignment_vmt_antitone`,
  `Papers.arxiv_2204_03616.platformAssignmentSlice`,
  `Papers.arxiv_2204_03616.multiPlatform_assignment_decompose`.
* `Papers.arxiv_2204_03616.assignmentProfit`, `Papers.arxiv_2204_03616.maxAssignmentProfit`,
  `Papers.arxiv_2204_03616.maxAssignmentProfit_alliancePoolSubgraph_superadditive`,
  `Papers.arxiv_2204_03616.maxAssignmentProfit_multiPlatformSubgraph_eq_sum`,
  `Papers.arxiv_2204_03616.assignmentCustomerRevenue`,
  `Papers.arxiv_2204_03616.PlatformPricing.tripNetProfit`,
  `Papers.arxiv_2204_03616.assignmentNetProfit`,
  `Papers.arxiv_2204_03616.assignmentNetProfit_le_iff_vmt_ge`,
  `Papers.arxiv_2204_03616.nycSimulationPricing_assignmentNetProfit_le_iff_vmt_ge`.
* `Papers.arxiv_2204_03616.twoPlatformTripSet`, `Papers.arxiv_2204_03616.twoPlatformFeasTV`,
  `Papers.arxiv_2204_03616.twoPlatform_strict_segmentation_loss`.

## Source correspondence

`main.tex` (Guo, Qu, Zhang, Noursalehi, and Zhao,
`arXiv:2204.03616v3`): Sections 3.2--3.8 (Definition 1, Assumptions 2--4) and Sections 5.1.2--5.1.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_03616

/-! ### 1. Penalized VMT objective, market-hierarchy monotonicity, and multi-platform decoupling -/

/-- Total vehicle miles traveled (VMT) across all assigned trip-vehicle pairs in `m`. -/
def assignmentVMT {Req Veh : Type*} (vmt : Finset Req → Veh → ℝ)
    (m : Finset (Finset Req × Veh)) : ℝ := ∑ p ∈ m, vmt p.1 p.2

/-- Penalized VMT objective adding `penalty` per unsatisfied customer request to the total VMT. -/
noncomputable def penalizedVMT {Req Veh : Type*} [Fintype Req]
    (vmt : Finset Req → Veh → ℝ) (penalty : ℝ) (m : Finset (Finset Req × Veh)) : ℝ :=
  assignmentVMT vmt m + penalty * (unsatisfiedRequests m).card

section VMTAPI
variable {Req Veh : Type*} (vmt : Finset Req → Veh → ℝ)

theorem assignmentVMT_def (m : Finset (Finset Req × Veh)) :
    assignmentVMT vmt m = ∑ p ∈ m, vmt p.1 p.2 := by unfold assignmentVMT; rfl
@[simp] theorem assignmentVMT_empty : assignmentVMT vmt ∅ = 0 := Finset.sum_empty
@[simp] theorem assignmentVMT_singleton (p : Finset Req × Veh) :
    assignmentVMT vmt {p} = vmt p.1 p.2 := Finset.sum_singleton _ _
/-- Additivity of `assignmentVMT` over `Finset.disjUnion`. -/
theorem assignmentVMT_disjUnion {m₁ m₂ : Finset (Finset Req × Veh)} (hdisj : Disjoint m₁ m₂) :
    assignmentVMT vmt (m₁.disjUnion m₂ hdisj) = assignmentVMT vmt m₁ + assignmentVMT vmt m₂ :=
  Finset.sum_disjUnion hdisj
/-- Additivity of `assignmentVMT` over a disjoint union `m₁ ∪ m₂`. -/
theorem assignmentVMT_union [DecidableEq Req] [DecidableEq Veh]
    {m₁ m₂ : Finset (Finset Req × Veh)} (hdisj : Disjoint m₁ m₂) :
    assignmentVMT vmt (m₁ ∪ m₂) = assignmentVMT vmt m₁ + assignmentVMT vmt m₂ :=
  Finset.sum_union hdisj
theorem penalizedVMT_def [Fintype Req] (penalty : ℝ) (m : Finset (Finset Req × Veh)) :
    penalizedVMT vmt penalty m = assignmentVMT vmt m + penalty * (unsatisfiedRequests m).card := by
  unfold penalizedVMT; rfl
@[simp] theorem penalizedVMT_empty [Fintype Req] (penalty : ℝ) :
    penalizedVMT vmt penalty (∅ : Finset (Finset Req × Veh)) = penalty * Fintype.card Req := by
  simp [penalizedVMT]
/-- On any full-service assignment, `penalizedVMT` equals pure `assignmentVMT`. -/
theorem IsFullAssignment.penalizedVMT_eq_assignmentVMT [Fintype Req]
    {G : SimpleGraph (RTVVertex Req Veh)} {H : G.Subgraph} {m : Finset (Finset Req × Veh)}
    (hm : IsFullAssignment H m) (penalty : ℝ) :
    penalizedVMT vmt penalty m = assignmentVMT vmt m := by
  have hempty : unsatisfiedRequests m = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun r h ↦ by
      obtain ⟨p, hp, hr⟩ := hm.exists_mem r
      exact mem_unsatisfiedRequests_iff.mp h p hp hr
  simp [penalizedVMT, hempty]
end VMTAPI

/-- Finite collection of all binary assignments feasible in an RTV subgraph `H`. -/
noncomputable def feasibleAssignments {Req Veh : Type*} [Fintype Req] [Fintype Veh]
    {G : SimpleGraph (RTVVertex Req Veh)} (H : G.Subgraph) :
    Finset (Finset (Finset Req × Veh)) := by
  classical exact Finset.univ.filter (IsFeasibleAssignment H)

section OptimizationAPI
variable {Req Veh : Type*} [Fintype Req] [Fintype Veh] {G : SimpleGraph (RTVVertex Req Veh)}

@[simp, grind =] theorem mem_feasibleAssignments_iff {H : G.Subgraph}
    {m : Finset (Finset Req × Veh)} :
    m ∈ feasibleAssignments H ↔ IsFeasibleAssignment H m := by classical simp [feasibleAssignments]
/-- `feasibleAssignments H` is nonempty because `∅` is feasible. -/
theorem feasibleAssignments_nonempty (H : G.Subgraph) :
    (feasibleAssignments H).Nonempty := ⟨∅, by simp⟩
/-- Minimum penalized VMT over all feasible binary assignments in `H`. -/
noncomputable def minPenalizedVMT (H : G.Subgraph) (vmt : Finset Req → Veh → ℝ)
    (penalty : ℝ) : ℝ :=
  (feasibleAssignments H).inf' (feasibleAssignments_nonempty H) (penalizedVMT vmt penalty)
theorem minPenalizedVMT_def (H : G.Subgraph) (vmt : Finset Req → Veh → ℝ) (penalty : ℝ) :
    minPenalizedVMT H vmt penalty = (feasibleAssignments H).inf' (feasibleAssignments_nonempty H)
      (penalizedVMT vmt penalty) := by unfold minPenalizedVMT; rfl
/-- Every feasible assignment in `H` has penalized VMT at least `minPenalizedVMT H vmt penalty`. -/
theorem minPenalizedVMT_le_of_isFeasibleAssignment {H : G.Subgraph}
    {m : Finset (Finset Req × Veh)} (hm : IsFeasibleAssignment H m)
    (vmt : Finset Req → Veh → ℝ) (penalty : ℝ) :
    minPenalizedVMT H vmt penalty ≤ penalizedVMT vmt penalty m :=
  Finset.inf'_le _ (mem_feasibleAssignments_iff.mpr hm)
theorem le_minPenalizedVMT_iff {H : G.Subgraph} {vmt : Finset Req → Veh → ℝ} {penalty c : ℝ} :
    c ≤ minPenalizedVMT H vmt penalty ↔
      ∀ m, IsFeasibleAssignment H m → c ≤ penalizedVMT vmt penalty m := by simp [minPenalizedVMT]
/-- Existence of a binary RTV assignment in `H` attaining `minPenalizedVMT H vmt penalty`. -/
theorem exists_optimal_penalizedAssignment (H : G.Subgraph) (vmt : Finset Req → Veh → ℝ)
    (penalty : ℝ) : ∃ m, IsFeasibleAssignment H m ∧
      penalizedVMT vmt penalty m = minPenalizedVMT H vmt penalty ∧
      ∀ m', IsFeasibleAssignment H m' →
        penalizedVMT vmt penalty m ≤ penalizedVMT vmt penalty m' := by
  obtain ⟨m, hm, heq⟩ :=
    Finset.exists_mem_eq_inf' (feasibleAssignments_nonempty H) (penalizedVMT vmt penalty)
  exact ⟨m, mem_feasibleAssignments_iff.mp hm, heq.symm, fun _ hm' ↦
    heq ▸ minPenalizedVMT_le_of_isFeasibleAssignment hm' vmt penalty⟩
/-- Relaxing market constraints (`H₁ ≤ H₂`) reduces or preserves `minPenalizedVMT`. -/
theorem minPenalizedVMT_antitone {H₁ H₂ : G.Subgraph} (h : H₁ ≤ H₂)
    (vmt : Finset Req → Veh → ℝ) (penalty : ℝ) :
    minPenalizedVMT H₂ vmt penalty ≤ minPenalizedVMT H₁ vmt penalty :=
  le_minPenalizedVMT_iff.mpr fun _ hm ↦
    minPenalizedVMT_le_of_isFeasibleAssignment (hm.mono h) vmt penalty
end OptimizationAPI

section MarketHierarchyVMT
variable {Req Veh Plat : Type*} [Fintype Req] [Fintype Veh]
  (TSet : Set (Finset Req)) (feasTV : Finset Req → Veh → Prop)
  (reqPlat : Req → Plat) (vehPlat : Veh → Plat) (vmt : Finset Req → Veh → ℝ) (penalty : ℝ)

/-- Optimal penalized VMT in a single-platform market is at most that of any cooperative market. -/
theorem minPenalizedVMT_single_le_cooperative (alliance : Set Plat) :
    minPenalizedVMT (singlePlatformSubgraph TSet feasTV) vmt penalty ≤
      minPenalizedVMT (cooperativeSubgraph TSet feasTV reqPlat vehPlat alliance) vmt penalty :=
  minPenalizedVMT_antitone (cooperativeSubgraph_le_singlePlatformSubgraph alliance) vmt penalty
/-- Optimal penalized VMT in a cooperative market is at most that of the multi-platform market. -/
theorem minPenalizedVMT_cooperative_le_multi (alliance : Set Plat) :
    minPenalizedVMT (cooperativeSubgraph TSet feasTV reqPlat vehPlat alliance) vmt penalty ≤
      minPenalizedVMT (multiPlatformSubgraph TSet feasTV reqPlat vehPlat) vmt penalty :=
  minPenalizedVMT_antitone (multiPlatformSubgraph_le_cooperativeSubgraph alliance) vmt penalty
/-- Optimal penalized VMT in a single-platform market is at most that of the multi-platform
market. -/
theorem minPenalizedVMT_single_le_multi :
    minPenalizedVMT (singlePlatformSubgraph TSet feasTV) vmt penalty ≤
      minPenalizedVMT (multiPlatformSubgraph TSet feasTV reqPlat vehPlat) vmt penalty :=
  minPenalizedVMT_antitone multiPlatformSubgraph_le_singlePlatformSubgraph vmt penalty
/-- Optimal penalized VMT in any trading market lies between the single-platform and segmented
multi-platform bounds. -/
theorem minPenalizedVMT_trading_bounds (canTrade : Plat → Plat → Prop) :
    minPenalizedVMT (singlePlatformSubgraph TSet feasTV) vmt penalty ≤
      minPenalizedVMT (tradingSubgraph TSet feasTV reqPlat vehPlat canTrade) vmt penalty ∧
    minPenalizedVMT (tradingSubgraph TSet feasTV reqPlat vehPlat canTrade) vmt penalty ≤
      minPenalizedVMT (multiPlatformSubgraph TSet feasTV reqPlat vehPlat) vmt penalty :=
  ⟨minPenalizedVMT_antitone (tradingSubgraph_le_singlePlatformSubgraph canTrade) vmt penalty,
   minPenalizedVMT_antitone (multiPlatformSubgraph_le_tradingSubgraph canTrade) vmt penalty⟩
/-- Optimal penalized VMT in a single-platform market is at most that of a shared mobility
marketplace. -/
theorem minPenalizedVMT_single_le_marketplace (allocPlat : Req → Plat) :
    minPenalizedVMT (singlePlatformSubgraph TSet feasTV) vmt penalty ≤
      minPenalizedVMT (marketplaceSubgraph TSet feasTV vehPlat allocPlat) vmt penalty :=
  minPenalizedVMT_antitone (marketplaceSubgraph_le_singlePlatformSubgraph allocPlat) vmt penalty
end MarketHierarchyVMT

/-- A full-service assignment `m` in `H` is VMT-optimal when it minimizes `assignmentVMT vmt`
among all full-service assignments in `H`. -/
def IsOptimalFullAssignment {Req Veh : Type*} {G : SimpleGraph (RTVVertex Req Veh)}
    (H : G.Subgraph) (vmt : Finset Req → Veh → ℝ) (m : Finset (Finset Req × Veh)) : Prop :=
  IsFullAssignment H m ∧ ∀ m', IsFullAssignment H m' → assignmentVMT vmt m ≤ assignmentVMT vmt m'
theorem isOptimalFullAssignment_def {Req Veh : Type*} {G : SimpleGraph (RTVVertex Req Veh)}
    (H : G.Subgraph) (vmt : Finset Req → Veh → ℝ) (m : Finset (Finset Req × Veh)) :
    IsOptimalFullAssignment H vmt m = (IsFullAssignment H m ∧
      ∀ m', IsFullAssignment H m' → assignmentVMT vmt m ≤ assignmentVMT vmt m') := by
  unfold IsOptimalFullAssignment; rfl
@[simp, grind =] theorem isOptimalFullAssignment_iff {Req Veh : Type*}
    {G : SimpleGraph (RTVVertex Req Veh)} {H : G.Subgraph}
    {vmt : Finset Req → Veh → ℝ} {m : Finset (Finset Req × Veh)} :
    IsOptimalFullAssignment H vmt m ↔ IsFullAssignment H m ∧
      ∀ m', IsFullAssignment H m' → assignmentVMT vmt m ≤ assignmentVMT vmt m' := Iff.rfl
/-- Whenever `H` admits a full-service assignment over finite request and vehicle types, it admits
a VMT-optimal full-service assignment. -/
theorem exists_optimal_fullAssignment {Req Veh : Type*} [Finite Req] [Finite Veh]
    {G : SimpleGraph (RTVVertex Req Veh)} (H : G.Subgraph) (vmt : Finset Req → Veh → ℝ)
    (hex : ∃ m, IsFullAssignment H m) : ∃ m, IsOptimalFullAssignment H vmt m := by
  classical
  cases nonempty_fintype Req; cases nonempty_fintype Veh
  let fullSet : Finset (Finset (Finset Req × Veh)) := Finset.univ.filter (IsFullAssignment H)
  obtain ⟨m₀, hm₀⟩ := hex
  have hne : fullSet.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm₀⟩⟩
  obtain ⟨m, hm, hmin⟩ := Finset.exists_mem_eq_inf' hne (assignmentVMT vmt)
  exact ⟨m, (Finset.mem_filter.mp hm).2, fun _ hm' ↦
    hmin ▸ Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩)⟩
/-- Full-service VMT antitone comparison: if `H₁ ≤ H₂`, `m₁` is full on `H₁`, and `m₂` is optimal
full on `H₂`, then `assignmentVMT vmt m₂ ≤ assignmentVMT vmt m₁`. -/
theorem fullAssignment_vmt_antitone {Req Veh : Type*} {G : SimpleGraph (RTVVertex Req Veh)}
    {H₁ H₂ : G.Subgraph} (vmt : Finset Req → Veh → ℝ)
    {m₁ m₂ : Finset (Finset Req × Veh)} (hH : H₁ ≤ H₂)
    (hm₁ : IsFullAssignment H₁ m₁) (hm₂ : IsOptimalFullAssignment H₂ vmt m₂) :
    assignmentVMT vmt m₂ ≤ assignmentVMT vmt m₁ := hm₂.2 m₁ (hm₁.mono hH)
/-- Slice of an assignment `m` consisting of trip-vehicle pairs operated by platform `p`. -/
noncomputable def platformAssignmentSlice {Req Veh Plat : Type*} (vehPlat : Veh → Plat) (p : Plat)
    (m : Finset (Finset Req × Veh)) : Finset (Finset Req × Veh) := by
  classical exact m.filter fun tv ↦ vehPlat tv.2 = p

section MultiPlatformDecompose
variable {Req Veh Plat : Type*}

@[simp, grind =] theorem mem_platformAssignmentSlice_iff {vehPlat : Veh → Plat} {p : Plat}
    {m : Finset (Finset Req × Veh)} {tv : Finset Req × Veh} :
    tv ∈ platformAssignmentSlice vehPlat p m ↔ tv ∈ m ∧ vehPlat tv.2 = p := by
  classical simp [platformAssignmentSlice]
/-- Slices corresponding to distinct platforms are disjoint. -/
theorem disjoint_platformAssignmentSlice {vehPlat : Veh → Plat} {p₁ p₂ : Plat} (hne : p₁ ≠ p₂)
    (m : Finset (Finset Req × Veh)) :
    Disjoint (platformAssignmentSlice vehPlat p₁ m) (platformAssignmentSlice vehPlat p₂ m) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_platformAssignmentSlice_iff.mp h₁).2.symm.trans
      (mem_platformAssignmentSlice_iff.mp h₂).2)
/-- Every platform slice of an assignment feasible in `multiPlatformSubgraph` is feasible in
`alliancePoolSubgraph ... {p}`. -/
theorem IsFeasibleAssignment.platformAssignmentSlice
    {TSet : Set (Finset Req)} {feasTV : Finset Req → Veh → Prop}
    {reqPlat : Req → Plat} {vehPlat : Veh → Plat} {m : Finset (Finset Req × Veh)}
    (hm : IsFeasibleAssignment (multiPlatformSubgraph TSet feasTV reqPlat vehPlat) m) (p : Plat) :
    IsFeasibleAssignment (alliancePoolSubgraph TSet feasTV reqPlat vehPlat {p})
      (Papers.arxiv_2204_03616.platformAssignmentSlice vehPlat p m) := by
  have hsub : Papers.arxiv_2204_03616.platformAssignmentSlice vehPlat p m ⊆ m :=
    fun _ htv ↦ (mem_platformAssignmentSlice_iff.mp htv).1
  rw [isFeasibleAssignment_def]
  refine ⟨fun tv htv ↦ ?_, fun tv htv r hr ↦ ?_,
    fun p₁ hp₁ p₂ hp₂ ↦ hm.eq_of_veh_eq (hsub hp₁) (hsub hp₂),
    fun p₁ hp₁ p₂ hp₂ r hr₁ hr₂ ↦ hm.eq_of_mem_req (hsub hp₁) (hsub hp₂) hr₁ hr₂⟩
  · obtain ⟨htvm, hp⟩ := mem_platformAssignmentSlice_iff.mp htv
    have hadj := multiPlatformSubgraph_adj_trip_veh.mp (hm.adj_trip_veh htvm)
    exact alliancePoolSubgraph_adj_trip_veh.mpr
      ⟨hadj.1, hadj.2.1, fun r hr ↦ (hadj.2.2.2 r hr).trans hp, hp⟩
  · obtain ⟨htvm, hp⟩ := mem_platformAssignmentSlice_iff.mp htv
    have hadj := multiPlatformSubgraph_adj_trip_veh.mp (hm.adj_trip_veh htvm)
    exact alliancePoolSubgraph_adj_req_trip.mpr
      ⟨hadj.1, hr, fun r' hr' ↦ (hadj.2.2.2 r' hr').trans hp⟩
/-- Multi-platform additive decoupling: any assignment `m` feasible in `multiPlatformSubgraph`
partitions into pairwise-disjoint per-platform assignments feasible in `alliancePoolSubgraph ...
{p}`, and its total VMT equals the sum of the per-platform VMTs. -/
theorem multiPlatform_assignment_decompose [Fintype Plat]
    {TSet : Set (Finset Req)} {feasTV : Finset Req → Veh → Prop}
    {reqPlat : Req → Plat} {vehPlat : Veh → Plat}
    (vmt : Finset Req → Veh → ℝ) {m : Finset (Finset Req × Veh)}
    (hm : IsFeasibleAssignment (multiPlatformSubgraph TSet feasTV reqPlat vehPlat) m) :
    (∀ p : Plat,
      IsFeasibleAssignment (alliancePoolSubgraph TSet feasTV reqPlat vehPlat {p})
        (platformAssignmentSlice vehPlat p m)) ∧
    (∀ p₁ p₂ : Plat, p₁ ≠ p₂ →
      Disjoint (platformAssignmentSlice vehPlat p₁ m) (platformAssignmentSlice vehPlat p₂ m)) ∧
    (∀ tv, tv ∈ m ↔ ∃ p : Plat, tv ∈ platformAssignmentSlice vehPlat p m) ∧
    assignmentVMT vmt m =
      ∑ p : Plat, assignmentVMT vmt (platformAssignmentSlice vehPlat p m) := by
  refine ⟨hm.platformAssignmentSlice, fun _ _ hne ↦ disjoint_platformAssignmentSlice hne m,
    fun tv ↦ ⟨fun h ↦ ⟨vehPlat tv.2, mem_platformAssignmentSlice_iff.mpr ⟨h, rfl⟩⟩,
      fun ⟨_, h⟩ ↦ (mem_platformAssignmentSlice_iff.mp h).1⟩, ?_⟩
  classical
  simp only [assignmentVMT, platformAssignmentSlice]
  exact (Finset.sum_fiberwise m (fun tv ↦ vehPlat tv.2) (fun tv ↦ vmt tv.1 tv.2)).symm
end MultiPlatformDecompose

/-! ### 2. Assignment profit, coalition superadditivity, and profit--VMT equivalence -/

/-- Total profit of an assignment `m` under a general trip-vehicle profit function `tripProfit`. -/
def assignmentProfit {Req Veh : Type*} (tripProfit : Finset Req → Veh → ℝ)
    (m : Finset (Finset Req × Veh)) : ℝ := ∑ p ∈ m, tripProfit p.1 p.2

/-- Maximum total assignment profit achievable over all feasible binary assignments in `H`. -/
noncomputable def maxAssignmentProfit {Req Veh : Type*} [Fintype Req] [Fintype Veh]
    {G : SimpleGraph (RTVVertex Req Veh)} (H : G.Subgraph)
    (tripProfit : Finset Req → Veh → ℝ) : ℝ :=
  (feasibleAssignments H).sup' (feasibleAssignments_nonempty H) (assignmentProfit tripProfit)

section AssignmentProfitAPI
variable {Req Veh : Type*} (tripProfit : Finset Req → Veh → ℝ)

theorem assignmentProfit_def (m : Finset (Finset Req × Veh)) :
    assignmentProfit tripProfit m = ∑ p ∈ m, tripProfit p.1 p.2 := by unfold assignmentProfit; rfl
@[simp] theorem assignmentProfit_empty : assignmentProfit tripProfit ∅ = 0 := Finset.sum_empty
@[simp] theorem assignmentProfit_singleton (p : Finset Req × Veh) :
    assignmentProfit tripProfit {p} = tripProfit p.1 p.2 := Finset.sum_singleton _ _
/-- Additivity of `assignmentProfit` over `Finset.disjUnion`. -/
theorem assignmentProfit_disjUnion {m₁ m₂ : Finset (Finset Req × Veh)} (hdisj : Disjoint m₁ m₂) :
    assignmentProfit tripProfit (m₁.disjUnion m₂ hdisj) =
      assignmentProfit tripProfit m₁ + assignmentProfit tripProfit m₂ := Finset.sum_disjUnion hdisj
/-- Additivity of `assignmentProfit` over a disjoint union `m₁ ∪ m₂`. -/
theorem assignmentProfit_union [DecidableEq Req] [DecidableEq Veh]
    {m₁ m₂ : Finset (Finset Req × Veh)} (hdisj : Disjoint m₁ m₂) :
    assignmentProfit tripProfit (m₁ ∪ m₂) =
      assignmentProfit tripProfit m₁ + assignmentProfit tripProfit m₂ := Finset.sum_union hdisj
end AssignmentProfitAPI

section ProfitOptimizationAPI
variable {Req Veh : Type*} [Fintype Req] [Fintype Veh] {G : SimpleGraph (RTVVertex Req Veh)}

theorem maxAssignmentProfit_def (H : G.Subgraph) (tripProfit : Finset Req → Veh → ℝ) :
    maxAssignmentProfit H tripProfit = (feasibleAssignments H).sup' (feasibleAssignments_nonempty H)
      (assignmentProfit tripProfit) := by unfold maxAssignmentProfit; rfl
/-- Every feasible assignment in `H` achieves profit at most `maxAssignmentProfit H tripProfit`. -/
theorem le_maxAssignmentProfit_of_isFeasibleAssignment {H : G.Subgraph}
    {m : Finset (Finset Req × Veh)} (hm : IsFeasibleAssignment H m)
    (tripProfit : Finset Req → Veh → ℝ) :
    assignmentProfit tripProfit m ≤ maxAssignmentProfit H tripProfit :=
  Finset.le_sup' (assignmentProfit tripProfit) (mem_feasibleAssignments_iff.mpr hm)
theorem maxAssignmentProfit_le_iff {H : G.Subgraph} {tripProfit : Finset Req → Veh → ℝ} {c : ℝ} :
    maxAssignmentProfit H tripProfit ≤ c ↔
      ∀ m, IsFeasibleAssignment H m → assignmentProfit tripProfit m ≤ c := by
  simp [maxAssignmentProfit]
/-- `maxAssignmentProfit` is nonnegative because `∅` is feasible with zero profit. -/
theorem maxAssignmentProfit_nonneg (H : G.Subgraph) (tripProfit : Finset Req → Veh → ℝ) :
    0 ≤ maxAssignmentProfit H tripProfit :=
  assignmentProfit_empty tripProfit ▸
    le_maxAssignmentProfit_of_isFeasibleAssignment (isFeasibleAssignment_empty H) tripProfit
/-- Existence of a feasible assignment in `H` attaining `maxAssignmentProfit H tripProfit`. -/
theorem exists_optimal_profitAssignment (H : G.Subgraph) (tripProfit : Finset Req → Veh → ℝ) :
    ∃ m, IsFeasibleAssignment H m ∧
      assignmentProfit tripProfit m = maxAssignmentProfit H tripProfit ∧
      ∀ m', IsFeasibleAssignment H m' →
        assignmentProfit tripProfit m' ≤ assignmentProfit tripProfit m := by
  obtain ⟨m, hm, heq⟩ :=
    Finset.exists_mem_eq_sup' (feasibleAssignments_nonempty H) (assignmentProfit tripProfit)
  exact ⟨m, mem_feasibleAssignments_iff.mp hm, heq.symm, fun _ hm' ↦
    heq ▸ le_maxAssignmentProfit_of_isFeasibleAssignment hm' tripProfit⟩
/-- Enlarging the RTV subgraph (`H₁ ≤ H₂`) increases or preserves `maxAssignmentProfit`. -/
theorem maxAssignmentProfit_mono {H₁ H₂ : G.Subgraph} (h : H₁ ≤ H₂)
    (tripProfit : Finset Req → Veh → ℝ) :
    maxAssignmentProfit H₁ tripProfit ≤ maxAssignmentProfit H₂ tripProfit :=
  maxAssignmentProfit_le_iff.mpr fun _ hm ↦
    le_maxAssignmentProfit_of_isFeasibleAssignment (hm.mono h) tripProfit
end ProfitOptimizationAPI

section CoalitionProfitAPI
variable {Req Veh Plat : Type*} [Fintype Req] [Fintype Veh]
  {TSet : Set (Finset Req)} {feasTV : Finset Req → Veh → Prop}
  {reqPlat : Req → Plat} {vehPlat : Veh → Plat}

@[simp] theorem maxAssignmentProfit_alliancePoolSubgraph_empty (tripProfit : Finset Req → Veh → ℝ) :
    maxAssignmentProfit (alliancePoolSubgraph TSet feasTV reqPlat vehPlat ∅) tripProfit = 0 := by
  refine le_antisymm (maxAssignmentProfit_le_iff.mpr fun m hm ↦ ?_) (maxAssignmentProfit_nonneg _ _)
  rw [isFeasibleAssignment_alliancePoolSubgraph_empty_iff.mp hm, assignmentProfit_empty]
/-- Disjoint coalitions `S₁` and `S₂` satisfy superadditivity of `maxAssignmentProfit` on
`alliancePoolSubgraph`. -/
theorem maxAssignmentProfit_alliancePoolSubgraph_superadditive {S₁ S₂ : Set Plat}
    (hdisj : Disjoint S₁ S₂) (tripProfit : Finset Req → Veh → ℝ) :
    maxAssignmentProfit (alliancePoolSubgraph TSet feasTV reqPlat vehPlat S₁) tripProfit +
      maxAssignmentProfit (alliancePoolSubgraph TSet feasTV reqPlat vehPlat S₂) tripProfit ≤
      maxAssignmentProfit
        (alliancePoolSubgraph TSet feasTV reqPlat vehPlat (S₁ ∪ S₂)) tripProfit := by
  obtain ⟨m₁, hm₁, heq₁, _⟩ := exists_optimal_profitAssignment
    (alliancePoolSubgraph TSet feasTV reqPlat vehPlat S₁) tripProfit
  obtain ⟨m₂, hm₂, heq₂, _⟩ := exists_optimal_profitAssignment
    (alliancePoolSubgraph TSet feasTV reqPlat vehPlat S₂) tripProfit
  have hveh : ∀ p₁ ∈ m₁, ∀ p₂ ∈ m₂, p₁.2 ≠ p₂.2 := fun p₁ hp₁ p₂ hp₂ heq ↦
    Set.disjoint_left.mp hdisj
      (alliancePoolSubgraph_adj_trip_veh.mp (hm₁.adj_trip_veh hp₁)).2.2.2
      (heq ▸ (alliancePoolSubgraph_adj_trip_veh.mp (hm₂.adj_trip_veh hp₂)).2.2.2)
  have hreq : ∀ p₁ ∈ m₁, ∀ p₂ ∈ m₂, Disjoint p₁.1 p₂.1 := fun p₁ hp₁ p₂ hp₂ ↦
    Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦
      Set.disjoint_left.mp hdisj
        ((alliancePoolSubgraph_adj_trip_veh.mp (hm₁.adj_trip_veh hp₁)).2.2.1 r hr₁)
        ((alliancePoolSubgraph_adj_trip_veh.mp (hm₂.adj_trip_veh hp₂)).2.2.1 r hr₂)
  rw [← heq₁, ← heq₂, ← assignmentProfit_disjUnion tripProfit (disjoint_of_veh_ne hveh)]
  exact le_maxAssignmentProfit_of_isFeasibleAssignment
    (hm₁.disjUnion hm₂ (alliancePoolSubgraph_mono Set.subset_union_left)
      (alliancePoolSubgraph_mono Set.subset_union_right) hveh hreq) tripProfit
/-- Maximum assignment profit in the segmented multi-platform market equals the sum of the
standalone maximum profits of the individual platforms. -/
theorem maxAssignmentProfit_multiPlatformSubgraph_eq_sum [Fintype Plat]
    (tripProfit : Finset Req → Veh → ℝ) :
    maxAssignmentProfit (multiPlatformSubgraph TSet feasTV reqPlat vehPlat) tripProfit =
      ∑ p : Plat,
        maxAssignmentProfit (alliancePoolSubgraph TSet feasTV reqPlat vehPlat {p}) tripProfit := by
  classical
  apply le_antisymm
  · obtain ⟨m, hm, heq, _⟩ := exists_optimal_profitAssignment
      (multiPlatformSubgraph TSet feasTV reqPlat vehPlat) tripProfit
    rw [← heq, show assignmentProfit tripProfit m =
        ∑ p : Plat, assignmentProfit tripProfit (platformAssignmentSlice vehPlat p m) from
      (Finset.sum_fiberwise m (fun tv ↦ vehPlat tv.2) (fun tv ↦ tripProfit tv.1 tv.2)).symm]
    exact Finset.sum_le_sum fun p _ ↦
      le_maxAssignmentProfit_of_isFeasibleAssignment (hm.platformAssignmentSlice p) tripProfit
  · choose m hm heq _ using fun p : Plat ↦ exists_optimal_profitAssignment
      (alliancePoolSubgraph TSet feasTV reqPlat vehPlat {p}) tripProfit
    have hv : ∀ p tv, tv ∈ m p → vehPlat tv.2 = p := fun p tv h ↦
      (alliancePoolSubgraph_adj_trip_veh.mp ((hm p).adj_trip_veh h)).2.2.2
    have hrp : ∀ p tv, tv ∈ m p → ∀ r ∈ tv.1, reqPlat r = p := fun p tv h r hr ↦
      (alliancePoolSubgraph_adj_trip_veh.mp ((hm p).adj_trip_veh h)).2.2.1 r hr
    have hdisj : ∀ p₁ ∈ (Finset.univ : Finset Plat), ∀ p₂ ∈ (Finset.univ : Finset Plat),
        p₁ ≠ p₂ → Disjoint (m p₁) (m p₂) := fun p₁ _ p₂ _ hne ↦
      disjoint_of_veh_ne fun tv₁ h₁ tv₂ h₂ hveq ↦
        hne ((hv p₁ tv₁ h₁).symm.trans ((congrArg vehPlat hveq).trans (hv p₂ tv₂ h₂)))
    have hMfeas : IsFeasibleAssignment (multiPlatformSubgraph TSet feasTV reqPlat vehPlat)
        (Finset.univ.biUnion m) := by
      rw [isFeasibleAssignment_def]
      refine ⟨fun tv htv ↦ ?_, fun tv htv r hr ↦ ?_, fun tv₁ h₁ tv₂ h₂ hveq ↦ ?_,
        fun tv₁ h₁ tv₂ h₂ r hr₁ hr₂ ↦ ?_⟩
      · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp htv
        exact ((hm p).mono
          (alliancePoolSubgraph_singleton_le_multiPlatformSubgraph p)).adj_trip_veh hp
      · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp htv
        exact ((hm p).mono
          (alliancePoolSubgraph_singleton_le_multiPlatformSubgraph p)).adj_req_trip hp hr
      · obtain ⟨p₁, -, hp₁⟩ := Finset.mem_biUnion.mp h₁
        obtain ⟨p₂, -, hp₂⟩ := Finset.mem_biUnion.mp h₂
        have hp : p₁ = p₂ :=
          (hv p₁ tv₁ hp₁).symm.trans ((congrArg vehPlat hveq).trans (hv p₂ tv₂ hp₂))
        subst hp; exact (hm p₁).eq_of_veh_eq hp₁ hp₂ hveq
      · obtain ⟨p₁, -, hp₁⟩ := Finset.mem_biUnion.mp h₁
        obtain ⟨p₂, -, hp₂⟩ := Finset.mem_biUnion.mp h₂
        have hp : p₁ = p₂ := (hrp p₁ tv₁ hp₁ r hr₁).symm.trans (hrp p₂ tv₂ hp₂ r hr₂)
        subst hp; exact (hm p₁).eq_of_mem_req hp₁ hp₂ hr₁ hr₂
    simp_rw [← heq]; simp only [assignmentProfit]; rw [← Finset.sum_biUnion hdisj]
    exact le_maxAssignmentProfit_of_isFeasibleAssignment hMfeas tripProfit
end CoalitionProfitAPI

/-- Gross customer fare revenue collected across all trips in an assignment `m`. -/
noncomputable def assignmentCustomerRevenue {Req Veh : Type*} (P : PlatformPricing)
    (reqDist : Req → ℝ) (vBar : ℝ) (m : Finset (Finset Req × Veh)) : ℝ :=
  ∑ p ∈ m, P.tripCustomerRevenue reqDist vBar p.1
/-- Net platform profit on a single assigned trip `(T, v)` at constant speed `vBar`. -/
noncomputable def PlatformPricing.tripNetProfit {Req Veh : Type*} (P : PlatformPricing)
    (reqDist : Req → ℝ) (vmt : Finset Req → Veh → ℝ) (vBar : ℝ) (T : Finset Req) (v : Veh) : ℝ :=
  P.tripCustomerRevenue reqDist vBar T - P.driverPayout (vmt T v) (constSpeedTime vBar (vmt T v))
/-- Total net platform profit of an assignment `m`, bridged via `assignmentProfit`. -/
noncomputable def assignmentNetProfit {Req Veh : Type*} (P : PlatformPricing)
    (reqDist : Req → ℝ) (vmt : Finset Req → Veh → ℝ) (vBar : ℝ)
    (m : Finset (Finset Req × Veh)) : ℝ :=
  assignmentProfit (P.tripNetProfit reqDist vmt vBar) m

section NetProfitAPI
variable {Req Veh : Type*} (P : PlatformPricing) (reqDist : Req → ℝ) (vmt : Finset Req → Veh → ℝ)

theorem assignmentCustomerRevenue_def (vBar : ℝ) (m : Finset (Finset Req × Veh)) :
    assignmentCustomerRevenue P reqDist vBar m =
      ∑ p ∈ m, P.tripCustomerRevenue reqDist vBar p.1 := by unfold assignmentCustomerRevenue; rfl
@[simp] theorem assignmentCustomerRevenue_empty (vBar : ℝ) :
    assignmentCustomerRevenue P reqDist vBar (∅ : Finset (Finset Req × Veh)) = 0 := Finset.sum_empty
theorem PlatformPricing.tripNetProfit_def (vBar : ℝ) (T : Finset Req) (v : Veh) :
    P.tripNetProfit reqDist vmt vBar T v = P.tripCustomerRevenue reqDist vBar T -
      P.driverPayout (vmt T v) (constSpeedTime vBar (vmt T v)) := by
  unfold PlatformPricing.tripNetProfit; rfl
theorem assignmentNetProfit_def (vBar : ℝ) (m : Finset (Finset Req × Veh)) :
    assignmentNetProfit P reqDist vmt vBar m =
      assignmentProfit (P.tripNetProfit reqDist vmt vBar) m := by unfold assignmentNetProfit; rfl
@[simp] theorem assignmentNetProfit_empty (vBar : ℝ) :
    assignmentNetProfit P reqDist vmt vBar ∅ = 0 := assignmentProfit_empty _
/-- Decomposition of `assignmentNetProfit` into gross fare revenue minus effective per-mile driver
cost times `assignmentVMT`. -/
theorem assignmentNetProfit_eq_revenue_sub_vmt (vBar : ℝ) (m : Finset (Finset Req × Veh)) :
    assignmentNetProfit P reqDist vmt vBar m = assignmentCustomerRevenue P reqDist vBar m -
      (P.driverDistRate + P.driverTimeRate / vBar) * assignmentVMT vmt m := by
  simp only [assignmentNetProfit, assignmentProfit, PlatformPricing.tripNetProfit,
    driverPayout_constSpeed, Finset.sum_sub_distrib, ← Finset.mul_sum,
    assignmentCustomerRevenue, assignmentVMT]
/-- Profit--VMT equivalence: when `0 < vBar`, `0 < P.driverDistRate + P.driverTimeRate / vBar`,
and two assignments collect equal gross customer fare revenue, higher net profit is strictly
equivalent to lower total VMT. -/
theorem assignmentNetProfit_le_iff_vmt_ge {vBar : ℝ} {m₁ m₂ : Finset (Finset Req × Veh)}
    (hvBar : 0 < vBar) (hRate : 0 < P.driverDistRate + P.driverTimeRate / vBar)
    (hRev : assignmentCustomerRevenue P reqDist vBar m₁ =
      assignmentCustomerRevenue P reqDist vBar m₂) :
    assignmentNetProfit P reqDist vmt vBar m₁ ≤ assignmentNetProfit P reqDist vmt vBar m₂ ↔
      assignmentVMT vmt m₂ ≤ assignmentVMT vmt m₁ := by
  have hScaled : 0 < P.driverDistRate * vBar + P.driverTimeRate := by
    have hmul := mul_pos hRate hvBar
    rwa [add_mul, div_mul_cancel₀ _ hvBar.ne'] at hmul
  have hRate' : 0 < P.driverDistRate + P.driverTimeRate / vBar := by
    have hdiv := div_pos hScaled hvBar
    rwa [add_div, mul_div_cancel_right₀ _ hvBar.ne'] at hdiv
  rw [assignmentNetProfit_eq_revenue_sub_vmt, assignmentNetProfit_eq_revenue_sub_vmt, hRev]
  exact ⟨fun h ↦ le_of_mul_le_mul_left (by linarith) hRate',
    fun h ↦ by linarith [mul_le_mul_of_nonneg_left h hRate'.le]⟩
end NetProfitAPI

/-- Specialization of `assignmentNetProfit_le_iff_vmt_ge` to `nycSimulationPricing`. -/
theorem nycSimulationPricing_assignmentNetProfit_le_iff_vmt_ge {Req Veh : Type*}
    (reqDist : Req → ℝ) (vmt : Finset Req → Veh → ℝ) {vBar : ℝ}
    {m₁ m₂ : Finset (Finset Req × Veh)} (hvBar : 0 < vBar)
    (hRev : assignmentCustomerRevenue nycSimulationPricing reqDist vBar m₁ =
      assignmentCustomerRevenue nycSimulationPricing reqDist vBar m₂) :
    assignmentNetProfit nycSimulationPricing reqDist vmt vBar m₁ ≤
      assignmentNetProfit nycSimulationPricing reqDist vmt vBar m₂ ↔
      assignmentVMT vmt m₂ ≤ assignmentVMT vmt m₁ :=
  assignmentNetProfit_le_iff_vmt_ge nycSimulationPricing reqDist vmt hvBar
    (nycSimulationPricing_driverRate_pos hvBar) hRev

/-! ### 3. Concrete 2-platform strict segmentation VMT-loss and profit-loss witness -/

/-- Complete capacity-4 candidate trip set on two customer requests `Fin 2`. -/
def twoPlatformTripSet : Set (Finset (Fin 2)) :=
  {T | IsCapacityFeasibleTrip defaultVehicleCapacity T}
theorem twoPlatformTripSet_def :
    twoPlatformTripSet = {T | IsCapacityFeasibleTrip defaultVehicleCapacity T} := by
  unfold twoPlatformTripSet; rfl
@[simp] theorem mem_twoPlatformTripSet_iff {T : Finset (Fin 2)} :
    T ∈ twoPlatformTripSet ↔ T.Nonempty := by
  have hle : T.card ≤ 4 := T.card_le_univ.trans (by decide)
  simp [twoPlatformTripSet, hle]
/-- Compatibility relation on `Fin 2` in which both capacity-4 vehicles serve any nonempty trip. -/
def twoPlatformFeasTV (T : Finset (Fin 2)) (_ : Fin 2) : Prop := T ∈ twoPlatformTripSet
theorem twoPlatformFeasTV_def (T : Finset (Fin 2)) (v : Fin 2) :
    twoPlatformFeasTV T v = (T ∈ twoPlatformTripSet) := by unfold twoPlatformFeasTV; rfl
@[simp] theorem twoPlatformFeasTV_iff {T : Finset (Fin 2)} {v : Fin 2} :
    twoPlatformFeasTV T v ↔ T.Nonempty := mem_twoPlatformTripSet_iff
/-- Segmented 2-platform RTV subgraph on 2 requests (`Fin 2`) and 2 vehicles (`Fin 2`). -/
def twoPlatformMultiSubgraph : (rtvGraph twoPlatformTripSet twoPlatformFeasTV).Subgraph :=
  multiPlatformSubgraph twoPlatformTripSet twoPlatformFeasTV id id
/-- Unsegmented single-platform RTV subgraph on the same 2-request, 2-vehicle market. -/
def twoPlatformSingleSubgraph : (rtvGraph twoPlatformTripSet twoPlatformFeasTV).Subgraph :=
  singlePlatformSubgraph twoPlatformTripSet twoPlatformFeasTV
/-- Direct OD travel distance of 2 miles for each request in the 2-platform witness. -/
def twoPlatformReqDist : Fin 2 → ℝ := fun _ ↦ 2
/-- Trip VMT (`3` miles for any nonempty trip, `0` for `∅`) in the 2-platform witness. -/
noncomputable def twoPlatformVMT (T : Finset (Fin 2)) (_ : Fin 2) : ℝ :=
  if T.Nonempty then 3 else 0
/-- Constant vehicle speed of `1 / 2` mile per minute (30 mph) in the 2-platform witness. -/
noncomputable def twoPlatformSpeed : ℝ := 1 / 2
/-- Full-service segmented assignment serving `{0}` with vehicle `0` and `{1}` with vehicle `1`. -/
def twoPlatformSegmentedFull : Finset (Finset (Fin 2) × Fin 2) := {({0}, 0), ({1}, 1)}
/-- Full-service pooled assignment serving `{0, 1}` together in vehicle `0`. -/
def twoPlatformPooledFull : Finset (Finset (Fin 2) × Fin 2) := {(Finset.univ, 0)}

/-- `twoPlatformSegmentedFull` is a full-service assignment on `twoPlatformMultiSubgraph`. -/
theorem isFullAssignment_twoPlatformSegmentedFull :
    IsFullAssignment twoPlatformMultiSubgraph twoPlatformSegmentedFull := by
  rw [isFullAssignment_iff, isFeasibleAssignment_def]
  refine ⟨⟨fun p hp ↦ ?_, fun p hp r hr ↦ ?_, fun p₁ hp₁ p₂ hp₂ hveh ↦ ?_,
    fun p₁ hp₁ p₂ hp₂ r hr₁ hr₂ ↦ ?_⟩, fun r ↦ ?_⟩
  · simp only [twoPlatformSegmentedFull, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [twoPlatformMultiSubgraph, Finset.singleton_nonempty]
  · simp only [twoPlatformSegmentedFull, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> (rw [Finset.mem_singleton] at hr; subst hr) <;>
      simp [twoPlatformMultiSubgraph]
  · simp only [twoPlatformSegmentedFull, Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;> simp at hveh ⊢
  · simp only [twoPlatformSegmentedFull, Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
    · rfl
    · rw [Finset.mem_singleton] at hr₁ hr₂; exact (Fin.zero_ne_one (hr₁.symm.trans hr₂)).elim
    · rw [Finset.mem_singleton] at hr₁ hr₂; exact (Fin.zero_ne_one (hr₂.symm.trans hr₁)).elim
    · rfl
  · fin_cases r
    · exact ⟨({0}, 0), by simp [twoPlatformSegmentedFull]⟩
    · exact ⟨({1}, 1), by simp [twoPlatformSegmentedFull]⟩

/-- Every full-service assignment on `twoPlatformMultiSubgraph` incurs VMT at least `6`. -/
theorem six_le_assignmentVMT_of_isFullAssignment_twoPlatformMulti
    {m : Finset (Finset (Fin 2) × Fin 2)} (hm : IsFullAssignment twoPlatformMultiSubgraph m) :
    6 ≤ assignmentVMT twoPlatformVMT m := by
  obtain ⟨p₀, hp₀, hr₀⟩ := hm.exists_mem 0; obtain ⟨p₁, hp₁, hr₁⟩ := hm.exists_mem 1
  have hfeas : IsFeasibleAssignment
      (multiPlatformSubgraph twoPlatformTripSet twoPlatformFeasTV id id) m :=
    hm.isFeasibleAssignment
  have hadj₀ := multiPlatformSubgraph_adj_trip_veh.mp (hfeas.adj_trip_veh hp₀)
  have hadj₁ := multiPlatformSubgraph_adj_trip_veh.mp (hfeas.adj_trip_veh hp₁)
  have hv₀ : p₀.2 = 0 := (hadj₀.2.2.2 0 hr₀).symm
  have hv₁ : p₁.2 = 1 := (hadj₁.2.2.2 1 hr₁).symm
  have hne : p₀ ≠ p₁ := fun h ↦ Fin.zero_ne_one (hv₀.symm.trans ((congrArg Prod.snd h).trans hv₁))
  have hsub : ({p₀, p₁} : Finset (Finset (Fin 2) × Fin 2)) ⊆ m := fun p hp ↦
    (Finset.mem_insert.mp hp).elim (· ▸ hp₀) fun hp' ↦ Finset.mem_singleton.mp hp' ▸ hp₁
  have hpair : assignmentVMT twoPlatformVMT {p₀, p₁} = 6 := by
    rw [assignmentVMT, Finset.sum_pair hne]
    simp only [twoPlatformVMT, mem_twoPlatformTripSet_iff.mp hadj₀.1,
      mem_twoPlatformTripSet_iff.mp hadj₁.1, ↓reduceIte]; norm_num
  rw [← hpair]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by
    simp only [twoPlatformVMT]; split_ifs <;> norm_num

/-- `twoPlatformPooledFull` is a VMT-optimal full-service assignment on `twoPlatformSingleSubgraph`
with total VMT equal to `3`. -/
theorem isOptimalFullAssignment_twoPlatformPooledFull :
    IsOptimalFullAssignment twoPlatformSingleSubgraph twoPlatformVMT twoPlatformPooledFull ∧
      assignmentVMT twoPlatformVMT twoPlatformPooledFull = 3 := by
  have hfull : IsFullAssignment twoPlatformSingleSubgraph twoPlatformPooledFull := by
    rw [isFullAssignment_iff, isFeasibleAssignment_def]
    refine ⟨⟨fun p hp ↦ ?_, fun p hp r hr ↦ ?_, fun p₁ hp₁ p₂ hp₂ _ ↦ ?_,
      fun p₁ hp₁ p₂ hp₂ _ _ _ ↦ ?_⟩, fun _ ↦ ⟨(Finset.univ, 0), by simp [twoPlatformPooledFull]⟩⟩
    · rw [twoPlatformPooledFull, Finset.mem_singleton] at hp; subst hp
      simp [twoPlatformSingleSubgraph]
    · rw [twoPlatformPooledFull, Finset.mem_singleton] at hp; subst hp
      simp [twoPlatformSingleSubgraph, hr]
    · rw [twoPlatformPooledFull, Finset.mem_singleton] at hp₁ hp₂; exact hp₁.trans hp₂.symm
    · rw [twoPlatformPooledFull, Finset.mem_singleton] at hp₁ hp₂; exact hp₁.trans hp₂.symm
  have hvmt : assignmentVMT twoPlatformVMT twoPlatformPooledFull = 3 := by
    simp [twoPlatformPooledFull, assignmentVMT, twoPlatformVMT]
  refine ⟨⟨hfull, fun m' hm' ↦ ?_⟩, hvmt⟩
  obtain ⟨p, hp, hr⟩ := hm'.exists_mem 0
  have hne : p.1.Nonempty := ⟨0, hr⟩
  rw [hvmt, show (3 : ℝ) = assignmentVMT twoPlatformVMT {p} by
    simp [assignmentVMT, twoPlatformVMT, hne]]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr hp) fun _ _ _ ↦ by
    simp only [twoPlatformVMT]; split_ifs <;> norm_num

private lemma nyc_dedicatedFare_two :
    nycSimulationPricing.dedicatedFare 2 (constSpeedTime twoPlatformSpeed 2) = 8 := by
  rw [PlatformPricing.dedicatedFare_def, constSpeedTime_def]
  simp only [twoPlatformSpeed, nycSimulationPricing_dedicatedMinFare,
    nycSimulationPricing_dedicatedBase, nycSimulationPricing_dedicatedDistRate,
    nycSimulationPricing_dedicatedTimeRate]
  norm_num

private lemma nyc_sharedFare_two :
    nycSimulationPricing.sharedFare 2 (constSpeedTime twoPlatformSpeed 2) = 784 / 100 := by
  rw [PlatformPricing.sharedFare_def, constSpeedTime_def]
  simp only [twoPlatformSpeed, nycSimulationPricing_sharedMinFare, nycSimulationPricing_sharedBase,
    nycSimulationPricing_sharedDistRate, nycSimulationPricing_sharedTimeRate]
  norm_num

private lemma nyc_driverPayout_three :
    nycSimulationPricing.driverPayout 3 (constSpeedTime twoPlatformSpeed 3) = 7299 / 1000 := by
  rw [driverPayout_constSpeed]
  simp only [twoPlatformSpeed, nycSimulationPricing_driverDistRate,
    nycSimulationPricing_driverTimeRate]
  norm_num

/-- Exact maximum net profit (`701 / 500`) on `twoPlatformMultiSubgraph` under
`nycSimulationPricing`. -/
theorem maxAssignmentProfit_twoPlatformMulti_eq :
    maxAssignmentProfit twoPlatformMultiSubgraph
      (nycSimulationPricing.tripNetProfit twoPlatformReqDist twoPlatformVMT twoPlatformSpeed) =
      701 / 500 := by
  let prof :=
    nycSimulationPricing.tripNetProfit twoPlatformReqDist twoPlatformVMT twoPlatformSpeed
  apply le_antisymm
  · rw [maxAssignmentProfit_le_iff]; intro m hm
    have hfeas : IsFeasibleAssignment
        (multiPlatformSubgraph twoPlatformTripSet twoPlatformFeasTV id id) m := hm
    have hterm : ∀ p ∈ m, prof p.1 p.2 = 701 / 1000 := fun p hp ↦ by
      have hadj := multiPlatformSubgraph_adj_trip_veh.mp (hfeas.adj_trip_veh hp)
      have hsing : p.1 = {p.2} := by
        ext r; simp only [Finset.mem_singleton]
        refine ⟨fun hr ↦ hadj.2.2.2 r hr, ?_⟩
        rintro rfl
        obtain ⟨r₀, hr₀⟩ := mem_twoPlatformTripSet_iff.mp hadj.1
        have heq : r₀ = p.2 := hadj.2.2.2 r₀ hr₀
        rwa [← heq]
      simp only [prof, PlatformPricing.tripNetProfit, hsing,
        PlatformPricing.tripCustomerRevenue_singleton, twoPlatformReqDist, nyc_dedicatedFare_two,
        twoPlatformVMT, Finset.singleton_nonempty, ↓reduceIte, nyc_driverPayout_three]
      norm_num
    have hcard : (m.card : ℝ) ≤ 2 := by
      exact_mod_cast (hm.card_matchedVehicles ▸ (matchedVehicles m).card_le_univ : m.card ≤ 2)
    rw [assignmentProfit, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; linarith
  · have hseg : assignmentProfit prof twoPlatformSegmentedFull = 701 / 500 := by
      have hne : (({0}, (0 : Fin 2)) : Finset (Fin 2) × Fin 2) ≠ ({1}, 1) := by decide
      rw [twoPlatformSegmentedFull, assignmentProfit, Finset.sum_pair hne]
      simp only [prof, PlatformPricing.tripNetProfit,
        PlatformPricing.tripCustomerRevenue_singleton, twoPlatformReqDist, nyc_dedicatedFare_two,
        twoPlatformVMT, Finset.singleton_nonempty, ↓reduceIte, nyc_driverPayout_three]
      norm_num
    rw [← hseg]
    exact le_maxAssignmentProfit_of_isFeasibleAssignment
      isFullAssignment_twoPlatformSegmentedFull.isFeasibleAssignment prof

/-- Lower bound (`8381 / 1000`) on maximum net profit on `twoPlatformSingleSubgraph` under
`nycSimulationPricing`, attained by `twoPlatformPooledFull`. -/
theorem pooled_profit_le_maxAssignmentProfit_twoPlatformSingle :
    8381 / 1000 ≤ maxAssignmentProfit twoPlatformSingleSubgraph
      (nycSimulationPricing.tripNetProfit twoPlatformReqDist twoPlatformVMT twoPlatformSpeed) := by
  let prof :=
    nycSimulationPricing.tripNetProfit twoPlatformReqDist twoPlatformVMT twoPlatformSpeed
  have hcard : (1 : ℕ) < (Finset.univ : Finset (Fin 2)).card := by simp
  have hpool : assignmentProfit prof twoPlatformPooledFull = 8381 / 1000 := by
    simp only [twoPlatformPooledFull, assignmentProfit_singleton, prof,
      PlatformPricing.tripNetProfit, PlatformPricing.tripCustomerRevenue_of_one_lt_card _ _ _ hcard,
      twoPlatformReqDist, nyc_sharedFare_two, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, twoPlatformVMT, Finset.univ_nonempty, ↓reduceIte, nyc_driverPayout_three]
    norm_num
  rw [← hpool]
  exact le_maxAssignmentProfit_of_isFeasibleAssignment
    isOptimalFullAssignment_twoPlatformPooledFull.1.1.isFeasibleAssignment prof

/-- Concrete 2-platform strict market-segmentation efficiency loss witness under
`nycSimulationPricing`: both subgraphs admit full assignments, optimal full-service VMT on
`twoPlatformSingleSubgraph` is strictly smaller than every full-service VMT on
`twoPlatformMultiSubgraph`, and maximum net profit is strictly larger on
`twoPlatformSingleSubgraph` than on `twoPlatformMultiSubgraph`. -/
theorem twoPlatform_strict_segmentation_loss :
    (∃ m, IsFullAssignment twoPlatformMultiSubgraph m) ∧
    (∃ m, IsFullAssignment twoPlatformSingleSubgraph m) ∧
    (∃ mOpt, IsOptimalFullAssignment twoPlatformSingleSubgraph twoPlatformVMT mOpt ∧
      ∀ mMulti, IsFullAssignment twoPlatformMultiSubgraph mMulti →
        assignmentVMT twoPlatformVMT mOpt < assignmentVMT twoPlatformVMT mMulti) ∧
    maxAssignmentProfit twoPlatformMultiSubgraph
      (nycSimulationPricing.tripNetProfit twoPlatformReqDist twoPlatformVMT twoPlatformSpeed) <
      maxAssignmentProfit twoPlatformSingleSubgraph
        (nycSimulationPricing.tripNetProfit
          twoPlatformReqDist twoPlatformVMT twoPlatformSpeed) :=
  ⟨⟨twoPlatformSegmentedFull, isFullAssignment_twoPlatformSegmentedFull⟩,
   ⟨twoPlatformPooledFull, isOptimalFullAssignment_twoPlatformPooledFull.1.1⟩,
   ⟨twoPlatformPooledFull, isOptimalFullAssignment_twoPlatformPooledFull.1, fun _ hmMulti ↦
     by linarith [six_le_assignmentVMT_of_isFullAssignment_twoPlatformMulti hmMulti,
       isOptimalFullAssignment_twoPlatformPooledFull.2]⟩,
   by linarith [maxAssignmentProfit_twoPlatformMulti_eq,
     pooled_profit_le_maxAssignmentProfit_twoPlatformSingle]⟩

end Papers.arxiv_2204_03616
