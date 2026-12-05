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

public import PaperLib.Optimization.GameTheory.CooperativeCore
public import PaperLib.Optimization.GameTheory.EquitableAllocation
public import PaperLib.Optimization.GameTheory.ShapleyValue
public import PaperLib.Optimization.GameTheory.ShapleyUniqueness
public import Papers.arxiv_2204_03616.RTVOptimization

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Cooperative Shared Mobility Market Game and Profit Allocation Mechanisms

This module formalizes the cooperative market mechanism and alliance profit-allocation theory for
multi-platform shared mobility markets under standard Lean axioms, connecting the
request-trip-vehicle (RTV) optimization framework to transferable-utility cooperative games,
Gillies' core, the Shapley value, the Frisk et al. Equal Profit Method (EPM) linear program, and
the Dai--Chen Contribution-Based Allocation (CBA) linear program.

## Main declarations

* `Papers.arxiv_2204_03616.allianceProfitGame`, `Papers.arxiv_2204_03616.allianceNetProfitGame`,
  `Papers.arxiv_2204_03616.isGrounded_allianceProfitGame`,
  `Papers.arxiv_2204_03616.allianceProfitGame_nonneg`,
  `Papers.arxiv_2204_03616.allianceProfitGame_mono`,
  `Papers.arxiv_2204_03616.allianceProfitGame_univ`,
  `Papers.arxiv_2204_03616.sum_singleton_allianceProfitGame_eq_multiPlatform`,
  `Papers.arxiv_2204_03616.isSuperadditive_allianceProfitGame`.
* `Papers.arxiv_2204_03616.isIndividuallyRational_of_isInCore_allianceProfitGame`,
  `Papers.arxiv_2204_03616.nonneg_of_isInCore_allianceProfitGame`,
  `Papers.arxiv_2204_03616.multiPlatform_le_sum_of_isInCore_allianceProfitGame`.
* `Papers.arxiv_2204_03616.allianceShapleyAllocation`,
  `Papers.arxiv_2204_03616.sum_allianceShapleyAllocation_eq_singlePlatform`,
  `Papers.arxiv_2204_03616.isEfficient_allianceShapleyAllocation`,
  `Papers.arxiv_2204_03616.existsUnique_alliance_shapley_operator`.
* `Papers.arxiv_2204_03616.relProfitGain_allianceProfitGame_sub_eq`,
  `Papers.arxiv_2204_03616.mem_coreSet_and_nonneg_of_isEPMFeasible_allianceProfitGame`,
  `Papers.arxiv_2204_03616.coreSet_allianceProfitGame_inter_nonneg_eq`,
  `Papers.arxiv_2204_03616.exists_alliance_epm_feasible_iff`,
  `Papers.arxiv_2204_03616.not_exists_alliance_epm_feasible_of_coreSet_eq_empty`,
  `Papers.arxiv_2204_03616.exists_alliance_epm_optimal`.
* `Papers.arxiv_2204_03616.platformAllianceCost`,
  `Papers.arxiv_2204_03616.platformTripCustomerRevenue`,
  `Papers.arxiv_2204_03616.platformAllianceRevenue`,
  `Papers.arxiv_2204_03616.sum_platformAllianceRevenue_sub_cost_eq_assignmentNetProfit`,
  `Papers.arxiv_2204_03616.profitMarginOnCost`, `Papers.arxiv_2204_03616.grossProfitMargin`,
  `Papers.arxiv_2204_03616.allianceContribWeight`,
  `Papers.arxiv_2204_03616.allianceContribWeight_pos`,
  `Papers.arxiv_2204_03616.sum_allianceContribWeight_eq_one`,
  `Papers.arxiv_2204_03616.exists_alliance_cba_feasible_iff`,
  `Papers.arxiv_2204_03616.exists_alliance_cba_optimal`.

## Source correspondence

`main.tex` and `appendix.tex`
(Guo, Qu, Zhang, Noursalehi, and Zhao, `arXiv:2204.03616v3`):
- Section 3.6 and Section 4.1.1:
  `Papers.arxiv_2204_03616.allianceProfitGame`, `Papers.arxiv_2204_03616.allianceNetProfitGame`,
  `Papers.arxiv_2204_03616.isGrounded_allianceProfitGame`,
  `Papers.arxiv_2204_03616.allianceProfitGame_univ`,
  `Papers.arxiv_2204_03616.sum_singleton_allianceProfitGame_eq_multiPlatform`,
  `Papers.arxiv_2204_03616.isSuperadditive_allianceProfitGame`,
  `Papers.arxiv_2204_03616.isIndividuallyRational_of_isInCore_allianceProfitGame`,
  `Papers.arxiv_2204_03616.nonneg_of_isInCore_allianceProfitGame`,
  `Papers.arxiv_2204_03616.multiPlatform_le_sum_of_isInCore_allianceProfitGame`.
- Section 4.1.2 and Appendix A:
  `Papers.arxiv_2204_03616.allianceShapleyAllocation`,
  `Papers.arxiv_2204_03616.sum_allianceShapleyAllocation_eq_singlePlatform`,
  `Papers.arxiv_2204_03616.existsUnique_alliance_shapley_operator`,
  `Papers.arxiv_2204_03616.relProfitGain_allianceProfitGame_sub_eq`,
  `Papers.arxiv_2204_03616.exists_alliance_epm_feasible_iff`,
  `Papers.arxiv_2204_03616.not_exists_alliance_epm_feasible_of_coreSet_eq_empty`,
  `Papers.arxiv_2204_03616.exists_alliance_epm_optimal`,
  `Papers.arxiv_2204_03616.platformAllianceCost`,
  `Papers.arxiv_2204_03616.platformTripCustomerRevenue`,
  `Papers.arxiv_2204_03616.platformAllianceRevenue`,
  `Papers.arxiv_2204_03616.sum_platformAllianceRevenue_sub_cost_eq_assignmentNetProfit`,
  `Papers.arxiv_2204_03616.profitMarginOnCost`, `Papers.arxiv_2204_03616.grossProfitMargin`,
  `Papers.arxiv_2204_03616.allianceContribWeight`,
  `Papers.arxiv_2204_03616.allianceContribWeight_pos`,
  `Papers.arxiv_2204_03616.sum_allianceContribWeight_eq_one`,
  `Papers.arxiv_2204_03616.exists_alliance_cba_feasible_iff`,
  `Papers.arxiv_2204_03616.exists_alliance_cba_optimal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_03616

open CooperativeGame

/-! ### 1. Induced shared mobility coalition profit game -/

section AllianceProfitGame
variable {Req Veh Plat : Type*} [Fintype Req] [Fintype Veh]

/-- Characteristic function `v(S)` of a cooperative shared mobility market: maximum assignment
profit achievable on the pooled RTV subgraph `alliancePoolSubgraph` of platform coalition `S`. -/
noncomputable def allianceProfitGame (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) (reqPlat : Req → Plat) (vehPlat : Veh → Plat)
    (tripProfit : Finset Req → Veh → ℝ) (S : Finset Plat) : ℝ :=
  maxAssignmentProfit (alliancePoolSubgraph TSet feasTV reqPlat vehPlat (S : Set Plat)) tripProfit

theorem allianceProfitGame_def (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) (reqPlat : Req → Plat) (vehPlat : Veh → Plat)
    (tripProfit : Finset Req → Veh → ℝ) (S : Finset Plat) :
    allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit S =
      maxAssignmentProfit
        (alliancePoolSubgraph TSet feasTV reqPlat vehPlat (S : Set Plat)) tripProfit := by
  unfold allianceProfitGame; rfl

/-- Characteristic function of a cooperative shared mobility market under a common alliance pricing
scheme `P : PlatformPricing`, request distances `reqDist`, trip VMT `vmt`, and speed `vBar`. -/
noncomputable def allianceNetProfitGame (P : PlatformPricing) (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) (reqPlat : Req → Plat) (vehPlat : Veh → Plat)
    (reqDist : Req → ℝ) (vmt : Finset Req → Veh → ℝ) (vBar : ℝ) (S : Finset Plat) : ℝ :=
  allianceProfitGame TSet feasTV reqPlat vehPlat (P.tripNetProfit reqDist vmt vBar) S

theorem allianceNetProfitGame_def (P : PlatformPricing) (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) (reqPlat : Req → Plat) (vehPlat : Veh → Plat)
    (reqDist : Req → ℝ) (vmt : Finset Req → Veh → ℝ) (vBar : ℝ) (S : Finset Plat) :
    allianceNetProfitGame P TSet feasTV reqPlat vehPlat reqDist vmt vBar S =
      allianceProfitGame TSet feasTV reqPlat vehPlat (P.tripNetProfit reqDist vmt vBar) S := by
  unfold allianceNetProfitGame; rfl

/-- Unapplied identity expressing `allianceNetProfitGame` as `allianceProfitGame` under
`P.tripNetProfit`. -/
theorem allianceNetProfitGame_eq (P : PlatformPricing) (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) (reqPlat : Req → Plat) (vehPlat : Veh → Plat)
    (reqDist : Req → ℝ) (vmt : Finset Req → Veh → ℝ) (vBar : ℝ) :
    allianceNetProfitGame P TSet feasTV reqPlat vehPlat reqDist vmt vBar =
      allianceProfitGame TSet feasTV reqPlat vehPlat (P.tripNetProfit reqDist vmt vBar) := by
  unfold allianceNetProfitGame; rfl

@[simp, grind =] theorem allianceProfitGame_empty (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) (reqPlat : Req → Plat) (vehPlat : Veh → Plat)
    (tripProfit : Finset Req → Veh → ℝ) :
    allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit ∅ = 0 := by
  rw [allianceProfitGame_def, Finset.coe_empty, maxAssignmentProfit_alliancePoolSubgraph_empty]

@[simp, grind =] theorem allianceNetProfitGame_empty (P : PlatformPricing) (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) (reqPlat : Req → Plat) (vehPlat : Veh → Plat)
    (reqDist : Req → ℝ) (vmt : Finset Req → Veh → ℝ) (vBar : ℝ) :
    allianceNetProfitGame P TSet feasTV reqPlat vehPlat reqDist vmt vBar ∅ = 0 := by
  rw [allianceNetProfitGame_def, allianceProfitGame_empty]

/-- Every induced shared mobility coalition profit game is grounded (`v ∅ = 0`). -/
theorem isGrounded_allianceProfitGame (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) (reqPlat : Req → Plat) (vehPlat : Veh → Plat)
    (tripProfit : Finset Req → Veh → ℝ) :
    IsGrounded (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) := by
  rw [isGrounded_iff, allianceProfitGame_empty]

/-- Every induced shared mobility net-profit game under `PlatformPricing` is grounded. -/
theorem isGrounded_allianceNetProfitGame (P : PlatformPricing) (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) (reqPlat : Req → Plat) (vehPlat : Veh → Plat)
    (reqDist : Req → ℝ) (vmt : Finset Req → Veh → ℝ) (vBar : ℝ) :
    IsGrounded (allianceNetProfitGame P TSet feasTV reqPlat vehPlat reqDist vmt vBar) := by
  rw [isGrounded_iff, allianceNetProfitGame_empty]

/-- Coalition worth in `allianceProfitGame` is nonnegative because the empty assignment is always
feasible with zero profit. -/
theorem allianceProfitGame_nonneg (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) (reqPlat : Req → Plat) (vehPlat : Veh → Plat)
    (tripProfit : Finset Req → Veh → ℝ) (S : Finset Plat) :
    0 ≤ allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit S := by
  rw [allianceProfitGame_def]; exact maxAssignmentProfit_nonneg _ tripProfit

/-- Enlarging a platform coalition weakly increases maximum pooled assignment profit. -/
theorem allianceProfitGame_mono {TSet : Set (Finset Req)}
    {feasTV : Finset Req → Veh → Prop} {reqPlat : Req → Plat} {vehPlat : Veh → Plat}
    {tripProfit : Finset Req → Veh → ℝ} {S₁ S₂ : Finset Plat} (hS : S₁ ⊆ S₂) :
    allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit S₁ ≤
      allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit S₂ := by
  rw [allianceProfitGame_def, allianceProfitGame_def]
  exact maxAssignmentProfit_mono (alliancePoolSubgraph_mono (Finset.coe_subset.mpr hS)) tripProfit

/-- Over a finite platform set, the grand coalition achieves the exact unsegmented single-platform
maximum assignment profit. -/
@[simp] theorem allianceProfitGame_univ [Fintype Plat] (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) (reqPlat : Req → Plat) (vehPlat : Veh → Plat)
    (tripProfit : Finset Req → Veh → ℝ) :
    allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit Finset.univ =
      maxAssignmentProfit (singlePlatformSubgraph TSet feasTV) tripProfit := by
  rw [allianceProfitGame_def, Finset.coe_univ, alliancePoolSubgraph_univ]

/-- The sum of standalone platform values `v {p}` across all platforms equals the maximum
assignment profit of the segmented status-quo multi-platform market. -/
theorem sum_singleton_allianceProfitGame_eq_multiPlatform [Fintype Plat] (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) (reqPlat : Req → Plat) (vehPlat : Veh → Plat)
    (tripProfit : Finset Req → Veh → ℝ) :
    ∑ p : Plat, allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit {p} =
      maxAssignmentProfit (multiPlatformSubgraph TSet feasTV reqPlat vehPlat) tripProfit := by
  rw [maxAssignmentProfit_multiPlatformSubgraph_eq_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [allianceProfitGame_def, Finset.coe_singleton]

/-- Every induced shared mobility coalition profit game is superadditive: disjoint platform
alliances achieve at least the sum of their separate maximum profits upon pooling their fleets and
requests. -/
theorem isSuperadditive_allianceProfitGame [DecidableEq Plat] (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) (reqPlat : Req → Plat) (vehPlat : Veh → Plat)
    (tripProfit : Finset Req → Veh → ℝ) :
    IsSuperadditive (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) := by
  rw [isSuperadditive_iff]; intro S₁ S₂ hdisj
  rw [allianceProfitGame_def, allianceProfitGame_def, allianceProfitGame_def, Finset.coe_union]
  exact maxAssignmentProfit_alliancePoolSubgraph_superadditive
    (Finset.disjoint_coe.mpr hdisj) tripProfit

/-- Superadditivity of the induced shared mobility net-profit game under `PlatformPricing`. -/
theorem isSuperadditive_allianceNetProfitGame [DecidableEq Plat] (P : PlatformPricing)
    (TSet : Set (Finset Req)) (feasTV : Finset Req → Veh → Prop)
    (reqPlat : Req → Plat) (vehPlat : Veh → Plat)
    (reqDist : Req → ℝ) (vmt : Finset Req → Veh → ℝ) (vBar : ℝ) :
    IsSuperadditive (allianceNetProfitGame P TSet feasTV reqPlat vehPlat reqDist vmt vBar) := by
  rw [allianceNetProfitGame_eq]
  exact isSuperadditive_allianceProfitGame TSet feasTV reqPlat vehPlat
    (P.tripNetProfit reqDist vmt vBar)

section CoreConsequences
variable [Fintype Plat] {TSet : Set (Finset Req)} {feasTV : Finset Req → Veh → Prop}
  {reqPlat : Req → Plat} {vehPlat : Veh → Plat} {tripProfit : Finset Req → Veh → ℝ} {x : Plat → ℝ}

/-- Every core profit allocation of `allianceProfitGame` is individually rational: each platform
receives at least its standalone profit `v {i}`. -/
theorem isIndividuallyRational_of_isInCore_allianceProfitGame
    (hx : IsInCore (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) x) :
    IsIndividuallyRational (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) x :=
  hx.isIndividuallyRational

/-- Every core profit allocation of `allianceProfitGame` assigns a nonnegative payoff `0 ≤ x i` to
each platform without any positivity assumption on `tripProfit`. -/
theorem nonneg_of_isInCore_allianceProfitGame
    (hx : IsInCore (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) x) (i : Plat) :
    0 ≤ x i :=
  (allianceProfitGame_nonneg TSet feasTV reqPlat vehPlat tripProfit {i}).trans (hx.singleton_le i)

/-- Every core profit allocation of `allianceProfitGame` distributes total alliance profit at least
as large as the segmented multi-platform status-quo market profit. -/
theorem multiPlatform_le_sum_of_isInCore_allianceProfitGame
    (hx : IsInCore (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) x) :
    maxAssignmentProfit (multiPlatformSubgraph TSet feasTV reqPlat vehPlat) tripProfit ≤
      ∑ i : Plat, x i := by
  rw [← sum_singleton_allianceProfitGame_eq_multiPlatform]
  exact Finset.sum_le_sum fun i _ ↦ hx.singleton_le i
end CoreConsequences
end AllianceProfitGame

/-! ### 2. Three profit allocation mechanisms in shared mobility -/

section ShapleyMechanism
variable {Req Veh Plat : Type*} [Fintype Req] [Fintype Veh] [Fintype Plat] [DecidableEq Plat]

/-- Shapley value profit allocation assigned to platform `i` in the cooperative shared mobility
market. -/
noncomputable def allianceShapleyAllocation (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) (reqPlat : Req → Plat) (vehPlat : Veh → Plat)
    (tripProfit : Finset Req → Veh → ℝ) (i : Plat) : ℝ :=
  shapleyValue (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) i

theorem allianceShapleyAllocation_def (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) (reqPlat : Req → Plat) (vehPlat : Veh → Plat)
    (tripProfit : Finset Req → Veh → ℝ) (i : Plat) :
    allianceShapleyAllocation TSet feasTV reqPlat vehPlat tripProfit i =
      shapleyValue (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) i := by
  unfold allianceShapleyAllocation; rfl

/-- Unapplied identity expressing `allianceShapleyAllocation` as `shapleyValue` of
`allianceProfitGame`. -/
theorem allianceShapleyAllocation_eq (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) (reqPlat : Req → Plat) (vehPlat : Veh → Plat)
    (tripProfit : Finset Req → Veh → ℝ) :
    allianceShapleyAllocation TSet feasTV reqPlat vehPlat tripProfit =
      shapleyValue (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) := by
  unfold allianceShapleyAllocation; rfl

/-- Efficiency of `allianceShapleyAllocation`: the Shapley payoffs across all platforms sum to the
unsegmented single-platform maximum profit. -/
theorem sum_allianceShapleyAllocation_eq_singlePlatform (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) (reqPlat : Req → Plat) (vehPlat : Veh → Plat)
    (tripProfit : Finset Req → Veh → ℝ) :
    ∑ i : Plat, allianceShapleyAllocation TSet feasTV reqPlat vehPlat tripProfit i =
      maxAssignmentProfit (singlePlatformSubgraph TSet feasTV) tripProfit := by
  simp_rw [allianceShapleyAllocation_def]
  rw [isEfficient_iff.mp (isEfficient_shapleyValue
    (isGrounded_allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit)),
    allianceProfitGame_univ]

/-- `allianceShapleyAllocation` satisfies `CooperativeGame.IsEfficient` for `allianceProfitGame`. -/
theorem isEfficient_allianceShapleyAllocation (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) (reqPlat : Req → Plat) (vehPlat : Veh → Plat)
    (tripProfit : Finset Req → Veh → ℝ) :
    IsEfficient (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit)
      (allianceShapleyAllocation TSet feasTV reqPlat vehPlat tripProfit) := by
  rw [allianceShapleyAllocation_eq]
  exact isEfficient_shapleyValue
    (isGrounded_allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit)

/-- Equal treatment of symmetric platforms under `allianceShapleyAllocation`. -/
theorem allianceShapleyAllocation_eq_of_symmetric {TSet : Set (Finset Req)}
    {feasTV : Finset Req → Veh → Prop} {reqPlat : Req → Plat} {vehPlat : Veh → Plat}
    {tripProfit : Finset Req → Veh → ℝ} {i j : Plat}
    (hsym : ∀ S : Finset Plat, i ∉ S → j ∉ S →
      allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit (insert i S) =
        allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit (insert j S)) :
    allianceShapleyAllocation TSet feasTV reqPlat vehPlat tripProfit i =
      allianceShapleyAllocation TSet feasTV reqPlat vehPlat tripProfit j := by
  rw [allianceShapleyAllocation_def, allianceShapleyAllocation_def]
  exact shapleyValue_eq_of_symmetric hsym

/-- Null-platform property: a platform adding zero marginal profit to every coalition receives zero
Shapley allocation. -/
theorem allianceShapleyAllocation_eq_zero_of_nullPlatform {TSet : Set (Finset Req)}
    {feasTV : Finset Req → Veh → Prop} {reqPlat : Req → Plat} {vehPlat : Veh → Plat}
    {tripProfit : Finset Req → Veh → ℝ} {i : Plat}
    (hnull : ∀ S : Finset Plat, i ∉ S →
      allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit (insert i S) =
        allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit S) :
    allianceShapleyAllocation TSet feasTV reqPlat vehPlat tripProfit i = 0 := by
  rw [allianceShapleyAllocation_def]; exact shapleyValue_eq_zero_of_nullPlayer hnull

/-- Uniqueness of the Shapley allocation rule on grounded platform games: there is a unique value
operator `Φ` on grounded games over `Plat` satisfying efficiency, symmetry, the null-player
property, and additivity, and its evaluation on `allianceProfitGame` equals
`allianceShapleyAllocation`. -/
theorem existsUnique_alliance_shapley_operator :
    ∃! Φ : {v : Finset Plat → ℝ // IsGrounded v} → (Plat → ℝ),
      (∀ v, IsEfficient v.1 (Φ v)) ∧
      (∀ v (i j : Plat),
        (∀ S : Finset Plat, i ∉ S → j ∉ S → v.1 (insert i S) = v.1 (insert j S)) →
          Φ v i = Φ v j) ∧
      (∀ v (i : Plat),
        (∀ S : Finset Plat, i ∉ S → v.1 (insert i S) = v.1 S) → Φ v i = 0) ∧
      (∀ u w, Φ ⟨u.1 + w.1, u.2.add w.2⟩ = Φ u + Φ w) ∧
      ∀ (TSet : Set (Finset Req)) (feasTV : Finset Req → Veh → Prop)
        (reqPlat : Req → Plat) (vehPlat : Veh → Plat) (tripProfit : Finset Req → Veh → ℝ),
        Φ ⟨allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit,
            isGrounded_allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit⟩ =
          allianceShapleyAllocation TSet feasTV reqPlat vehPlat tripProfit := by
  obtain ⟨Φ₀, ⟨heff, hsym, hnull, hadd⟩, huniq⟩ := existsUnique_shapley_axioms (ι := Plat)
  have hΦ₀ : (fun v : {v : Finset Plat → ℝ // IsGrounded v} ↦ shapleyValue v.1) = Φ₀ :=
    huniq (fun v ↦ shapleyValue v.1)
      ⟨fun v ↦ isEfficient_shapleyValue v.2, fun _ _ _ h ↦ shapleyValue_eq_of_symmetric h,
       fun _ _ h ↦ shapleyValue_eq_zero_of_nullPlayer h, fun u w ↦ shapleyValue_add u.1 w.1⟩
  subst hΦ₀
  refine ⟨fun v ↦ shapleyValue v.1, ⟨heff, hsym, hnull, hadd, fun _ _ _ _ _ ↦ ?_⟩, ?_⟩
  · ext i; rw [allianceShapleyAllocation_def]
  · rintro Φ ⟨heff', hsym', hnull', hadd', _⟩; exact huniq Φ ⟨heff', hsym', hnull', hadd'⟩
end ShapleyMechanism

/-- Pairwise differences of relative profit gains `(x i - v {i}) / v {i}` equal `relProfitDiff`
whenever standalone platform profits are strictly positive. -/
theorem relProfitGain_allianceProfitGame_sub_eq
    {Req Veh Plat : Type*} [Fintype Req] [Fintype Veh]
    {TSet : Set (Finset Req)} {feasTV : Finset Req → Veh → Prop}
    {reqPlat : Req → Plat} {vehPlat : Veh → Plat} {tripProfit : Finset Req → Veh → ℝ}
    (hv : ∀ k : Plat, 0 < allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit {k})
    (x : Plat → ℝ) (i j : Plat) :
    relProfitGain (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) x i -
        relProfitGain (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) x j =
      relProfitDiff (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) x i j :=
  relProfitGain_sub_eq_relProfitDiff (hv i).ne' (hv j).ne'

section EqualProfitMechanism
variable {Req Veh Plat : Type*} [Fintype Req] [Fintype Veh] [Fintype Plat]

/-- Every EPM-feasible allocation for `allianceProfitGame` belongs to Gillies' core and is
coordinatewise nonnegative. -/
theorem mem_coreSet_and_nonneg_of_isEPMFeasible_allianceProfitGame
    {TSet : Set (Finset Req)} {feasTV : Finset Req → Veh → Prop}
    {reqPlat : Req → Plat} {vehPlat : Veh → Plat} {tripProfit : Finset Req → Veh → ℝ}
    {α : ℝ} {x : Plat → ℝ}
    (h : IsEPMFeasible (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) α x) :
    x ∈ coreSet (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) ∧
      ∀ i : Plat, 0 ≤ x i :=
  ⟨isInCore_iff.mp h.isInCore, h.nonneg⟩

/-- Because standalone worths in `allianceProfitGame` are nonnegative, Gillies' core of
`allianceProfitGame` lies inside the nonnegative orthant `{x | ∀ i, 0 ≤ x i}`. -/
theorem coreSet_allianceProfitGame_inter_nonneg_eq
    (TSet : Set (Finset Req)) (feasTV : Finset Req → Veh → Prop)
    (reqPlat : Req → Plat) (vehPlat : Veh → Plat) (tripProfit : Finset Req → Veh → ℝ) :
    coreSet (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) ∩
        {x : Plat → ℝ | ∀ i : Plat, 0 ≤ x i} =
      coreSet (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) :=
  Set.inter_eq_left.mpr fun _ hx ↦ nonneg_of_isInCore_allianceProfitGame (isInCore_iff.mpr hx)

/-- When every platform has strictly positive standalone profit `0 < v {i}`, the EPM linear program
is feasible if and only if Gillies' core of `allianceProfitGame` is nonempty. -/
theorem exists_alliance_epm_feasible_iff
    {TSet : Set (Finset Req)} {feasTV : Finset Req → Veh → Prop}
    {reqPlat : Req → Plat} {vehPlat : Veh → Plat} {tripProfit : Finset Req → Veh → ℝ}
    (hv : ∀ i : Plat, 0 < allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit {i}) :
    (∃ α x, IsEPMFeasible (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) α x) ↔
      (coreSet (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit)).Nonempty :=
  exists_isEPMFeasible_iff_coreSet_nonempty hv

/-- If Gillies' core of `allianceProfitGame` is empty, the EPM linear program has no feasible
solution. -/
theorem not_exists_alliance_epm_feasible_of_coreSet_eq_empty
    {TSet : Set (Finset Req)} {feasTV : Finset Req → Veh → Prop}
    {reqPlat : Req → Plat} {vehPlat : Veh → Plat} {tripProfit : Finset Req → Veh → ℝ}
    (hempty : coreSet (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) = ∅) :
    ¬ ∃ α x, IsEPMFeasible (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) α x :=
  not_exists_isEPMFeasible_of_coreSet_eq_empty hempty

/-- Over a nonempty platform set with positive standalone profits and nonempty core, an optimal EPM
core allocation `(α*, x*)` minimizing the maximum pairwise relative-profit difference exists. -/
theorem exists_alliance_epm_optimal [Nonempty Plat]
    {TSet : Set (Finset Req)} {feasTV : Finset Req → Veh → Prop}
    {reqPlat : Req → Plat} {vehPlat : Veh → Plat} {tripProfit : Finset Req → Veh → ℝ}
    (hv : ∀ i : Plat, 0 < allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit {i})
    (hne : (coreSet (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit)).Nonempty) :
    ∃ α x, IsEPMOptimal (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) α x :=
  exists_isEPMOptimal hv hne
end EqualProfitMechanism

/-! ### 3. Contribution-Based Allocation (CBA) and Dai--Chen margin weights -/

section ContributionBasedMechanism

/-- Driver compensation cost `c_i` incurred by platform `i` in grand-alliance assignment `m`: total
driver payout across all assigned trips operated by vehicles contracting with platform `i`. -/
noncomputable def platformAllianceCost {Req Veh Plat : Type*} (P : PlatformPricing)
    (vehPlat : Veh → Plat) (vmt : Finset Req → Veh → ℝ) (vBar : ℝ)
    (m : Finset (Finset Req × Veh)) (i : Plat) : ℝ :=
  ∑ p ∈ platformAssignmentSlice vehPlat i m,
    P.driverPayout (vmt p.1 p.2) (constSpeedTime vBar (vmt p.1 p.2))

theorem platformAllianceCost_def {Req Veh Plat : Type*} (P : PlatformPricing)
    (vehPlat : Veh → Plat) (vmt : Finset Req → Veh → ℝ) (vBar : ℝ)
    (m : Finset (Finset Req × Veh)) (i : Plat) :
    platformAllianceCost P vehPlat vmt vBar m i =
      ∑ p ∈ platformAssignmentSlice vehPlat i m,
        P.driverPayout (vmt p.1 p.2) (constSpeedTime vBar (vmt p.1 p.2)) := by
  unfold platformAllianceCost; rfl

@[simp] theorem platformAllianceCost_empty {Req Veh Plat : Type*} (P : PlatformPricing)
    (vehPlat : Veh → Plat) (vmt : Finset Req → Veh → ℝ) (vBar : ℝ) (i : Plat) :
    platformAllianceCost P vehPlat vmt vBar (∅ : Finset (Finset Req × Veh)) i = 0 := by
  have hempty : platformAssignmentSlice vehPlat i (∅ : Finset (Finset Req × Veh)) = ∅ := by
    ext tv; simp
  rw [platformAllianceCost_def, hempty, Finset.sum_empty]

/-- Customer fare revenue `R_i` collected via platform `i` on a single candidate trip `T`: fares
paid by riders `r ∈ T` whose requests originated on platform `i` (`reqPlat r = i`). -/
noncomputable def platformTripCustomerRevenue {Req Plat : Type*} (P : PlatformPricing)
    (reqPlat : Req → Plat) (reqDist : Req → ℝ) (vBar : ℝ) (T : Finset Req) (i : Plat) : ℝ := by
  classical
  exact if T.card ≤ 1 then
    ∑ r ∈ T.filter (fun r ↦ reqPlat r = i),
      P.dedicatedFare (reqDist r) (constSpeedTime vBar (reqDist r))
  else
    ∑ r ∈ T.filter (fun r ↦ reqPlat r = i),
      P.sharedFare (reqDist r) (constSpeedTime vBar (reqDist r))

theorem platformTripCustomerRevenue_def {Req Plat : Type*} [DecidableEq Plat]
    (P : PlatformPricing) (reqPlat : Req → Plat) (reqDist : Req → ℝ) (vBar : ℝ)
    (T : Finset Req) (i : Plat) :
    platformTripCustomerRevenue P reqPlat reqDist vBar T i =
      if T.card ≤ 1 then
        ∑ r ∈ T.filter (fun r ↦ reqPlat r = i),
          P.dedicatedFare (reqDist r) (constSpeedTime vBar (reqDist r))
      else
        ∑ r ∈ T.filter (fun r ↦ reqPlat r = i),
          P.sharedFare (reqDist r) (constSpeedTime vBar (reqDist r)) := by
  unfold platformTripCustomerRevenue; convert rfl

/-- Customer fare revenue `R_i` contributed by platform `i` in grand-alliance assignment `m`: total
fares paid by served customers who requested rides via platform `i`. -/
noncomputable def platformAllianceRevenue {Req Veh Plat : Type*} (P : PlatformPricing)
    (reqPlat : Req → Plat) (reqDist : Req → ℝ) (vBar : ℝ)
    (m : Finset (Finset Req × Veh)) (i : Plat) : ℝ :=
  ∑ p ∈ m, platformTripCustomerRevenue P reqPlat reqDist vBar p.1 i

theorem platformAllianceRevenue_def {Req Veh Plat : Type*} (P : PlatformPricing)
    (reqPlat : Req → Plat) (reqDist : Req → ℝ) (vBar : ℝ)
    (m : Finset (Finset Req × Veh)) (i : Plat) :
    platformAllianceRevenue P reqPlat reqDist vBar m i =
      ∑ p ∈ m, platformTripCustomerRevenue P reqPlat reqDist vBar p.1 i := by
  unfold platformAllianceRevenue; rfl

@[simp] theorem platformAllianceRevenue_empty {Req Veh Plat : Type*} (P : PlatformPricing)
    (reqPlat : Req → Plat) (reqDist : Req → ℝ) (vBar : ℝ) (i : Plat) :
    platformAllianceRevenue P reqPlat reqDist vBar (∅ : Finset (Finset Req × Veh)) i = 0 := by
  rw [platformAllianceRevenue_def, Finset.sum_empty]

/-- Summing `platformTripCustomerRevenue` across all platforms recovers `P.tripCustomerRevenue`,
even on cross-platform shared trips. -/
theorem sum_platformTripCustomerRevenue_eq {Req Plat : Type*} [Fintype Plat]
    (P : PlatformPricing) (reqPlat : Req → Plat) (reqDist : Req → ℝ) (vBar : ℝ)
    (T : Finset Req) :
    ∑ i : Plat, platformTripCustomerRevenue P reqPlat reqDist vBar T i =
      P.tripCustomerRevenue reqDist vBar T := by
  classical
  simp_rw [platformTripCustomerRevenue_def]; rw [PlatformPricing.tripCustomerRevenue_def]
  split_ifs <;> exact Finset.sum_fiberwise T reqPlat _

/-- Summing `platformAllianceRevenue` across all platforms recovers gross customer fare revenue
`assignmentCustomerRevenue P reqDist vBar m` for every assignment `m`. -/
theorem sum_platformAllianceRevenue_eq {Req Veh Plat : Type*} [Fintype Plat]
    (P : PlatformPricing) (reqPlat : Req → Plat) (reqDist : Req → ℝ) (vBar : ℝ)
    (m : Finset (Finset Req × Veh)) :
    ∑ i : Plat, platformAllianceRevenue P reqPlat reqDist vBar m i =
      assignmentCustomerRevenue P reqDist vBar m := by
  simp_rw [platformAllianceRevenue_def]; rw [Finset.sum_comm, assignmentCustomerRevenue_def]
  exact Finset.sum_congr rfl fun p _ ↦
    sum_platformTripCustomerRevenue_eq P reqPlat reqDist vBar p.1

/-- Summing `platformAllianceCost` across all platforms recovers total alliance driver compensation
`(P.driverDistRate + P.driverTimeRate / vBar) * assignmentVMT vmt m` for every assignment `m`. -/
theorem sum_platformAllianceCost_eq {Req Veh Plat : Type*} [Fintype Plat]
    (P : PlatformPricing) (vehPlat : Veh → Plat) (vmt : Finset Req → Veh → ℝ) (vBar : ℝ)
    (m : Finset (Finset Req × Veh)) :
    ∑ i : Plat, platformAllianceCost P vehPlat vmt vBar m i =
      (P.driverDistRate + P.driverTimeRate / vBar) * assignmentVMT vmt m := by
  classical
  simp_rw [platformAllianceCost_def, driverPayout_constSpeed]
  have hslice : ∀ i : Plat,
      platformAssignmentSlice vehPlat i m = m.filter (fun tv ↦ vehPlat tv.2 = i) :=
    fun _ ↦ by ext tv; simp
  simp_rw [hslice]
  rw [Finset.sum_fiberwise m (fun tv ↦ vehPlat tv.2)
    (fun p ↦ (P.driverDistRate + P.driverTimeRate / vBar) * vmt p.1 p.2),
    ← Finset.mul_sum, ← assignmentVMT_def]

/-- Cross-platform revenue--cost accounting identity: for every assignment `m` (including
cross-platform pooled trips where customers from platforms `j, k` share a vehicle from platform
`i`), summing `platformAllianceRevenue ... i - platformAllianceCost ... i` across all platforms `i`
identically equals total alliance net profit `assignmentNetProfit P reqDist vmt vBar m`. -/
theorem sum_platformAllianceRevenue_sub_cost_eq_assignmentNetProfit
    {Req Veh Plat : Type*} [Fintype Plat] (P : PlatformPricing)
    (reqPlat : Req → Plat) (vehPlat : Veh → Plat)
    (reqDist : Req → ℝ) (vmt : Finset Req → Veh → ℝ) (vBar : ℝ)
    (m : Finset (Finset Req × Veh)) :
    ∑ i : Plat,
        (platformAllianceRevenue P reqPlat reqDist vBar m i -
          platformAllianceCost P vehPlat vmt vBar m i) =
      assignmentNetProfit P reqDist vmt vBar m := by
  rw [Finset.sum_sub_distrib, sum_platformAllianceRevenue_eq, sum_platformAllianceCost_eq,
    assignmentNetProfit_eq_revenue_sub_vmt]

/-- Dai and Chen (2012) *Profit Margin on Cost* parameter `θ₁ = netProfit / totalCost`: total
alliance net profit divided by total alliance driver cost after collaboration. -/
noncomputable def profitMarginOnCost (netProfit totalCost : ℝ) : ℝ := netProfit / totalCost

theorem profitMarginOnCost_def (netProfit totalCost : ℝ) :
    profitMarginOnCost netProfit totalCost = netProfit / totalCost := by
  unfold profitMarginOnCost; rfl

/-- Dai and Chen (2012) *Gross Profit Margin* parameter `θ₂ = netProfit / totalRev`: total alliance
net profit `∑ i, (R_i - c_i)` divided by total alliance gross customer fare revenue `∑ i, R_i`
after collaboration (described in the prose of Dai and Chen 2012 and the cooperative market
specification as total net revenue divided by total gross revenue/profit before driver-cost
deduction, complementing `profitMarginOnCost`). -/
noncomputable def grossProfitMargin (netProfit totalRev : ℝ) : ℝ := netProfit / totalRev

theorem grossProfitMargin_def (netProfit totalRev : ℝ) :
    grossProfitMargin netProfit totalRev = netProfit / totalRev := by
  unfold grossProfitMargin; rfl

/-- Positivity of `profitMarginOnCost` when alliance net profit and total driver cost are strictly
positive. -/
theorem profitMarginOnCost_pos {netProfit totalCost : ℝ}
    (hNet : 0 < netProfit) (hCost : 0 < totalCost) :
    0 < profitMarginOnCost netProfit totalCost := by
  rw [profitMarginOnCost_def]; exact div_pos hNet hCost

/-- Positivity of `grossProfitMargin` when alliance net profit and total customer revenue are
strictly positive. -/
theorem grossProfitMargin_pos {netProfit totalRev : ℝ}
    (hNet : 0 < netProfit) (hRev : 0 < totalRev) :
    0 < grossProfitMargin netProfit totalRev := by
  rw [grossProfitMargin_def]; exact div_pos hNet hRev

/-- Dai--Chen normalized contribution weight `w_i` for platform `i` in grand-alliance assignment
`m`, weighting `platformAllianceCost` by `profitMarginOnCost` (`θ₁`) and `platformAllianceRevenue`
by `grossProfitMargin` (`θ₂`). -/
noncomputable def allianceContribWeight {Req Veh Plat : Type*} [Fintype Plat]
    (P : PlatformPricing) (reqPlat : Req → Plat) (vehPlat : Veh → Plat)
    (reqDist : Req → ℝ) (vmt : Finset Req → Veh → ℝ) (vBar : ℝ)
    (m : Finset (Finset Req × Veh)) (i : Plat) : ℝ :=
  let c := platformAllianceCost P vehPlat vmt vBar m
  let R := platformAllianceRevenue P reqPlat reqDist vBar m
  let net := assignmentNetProfit P reqDist vmt vBar m
  contribWeight (profitMarginOnCost net (∑ k : Plat, c k))
    (grossProfitMargin net (∑ k : Plat, R k)) c R i

theorem allianceContribWeight_def {Req Veh Plat : Type*} [Fintype Plat]
    (P : PlatformPricing) (reqPlat : Req → Plat) (vehPlat : Veh → Plat)
    (reqDist : Req → ℝ) (vmt : Finset Req → Veh → ℝ) (vBar : ℝ)
    (m : Finset (Finset Req × Veh)) (i : Plat) :
    allianceContribWeight P reqPlat vehPlat reqDist vmt vBar m i =
      contribWeight
        (profitMarginOnCost (assignmentNetProfit P reqDist vmt vBar m)
          (∑ k : Plat, platformAllianceCost P vehPlat vmt vBar m k))
        (grossProfitMargin (assignmentNetProfit P reqDist vmt vBar m)
          (∑ k : Plat, platformAllianceRevenue P reqPlat reqDist vBar m k))
        (platformAllianceCost P vehPlat vmt vBar m)
        (platformAllianceRevenue P reqPlat reqDist vBar m) i := by
  unfold allianceContribWeight; rfl

/-- Under positive alliance net profit, positive total cost and revenue, nonnegative platform costs
and revenues, and positive total activity `0 < c_i + R_i`, platform `i`'s contribution weight
`allianceContribWeight ... i` is strictly positive. -/
theorem allianceContribWeight_pos {Req Veh Plat : Type*} [Fintype Plat]
    {P : PlatformPricing} {reqPlat : Req → Plat} {vehPlat : Veh → Plat}
    {reqDist : Req → ℝ} {vmt : Finset Req → Veh → ℝ} {vBar : ℝ}
    {m : Finset (Finset Req × Veh)} {i : Plat}
    (hNet : 0 < assignmentNetProfit P reqDist vmt vBar m)
    (hTotCost : 0 < ∑ k : Plat, platformAllianceCost P vehPlat vmt vBar m k)
    (hTotRev : 0 < ∑ k : Plat, platformAllianceRevenue P reqPlat reqDist vBar m k)
    (hc : 0 ≤ platformAllianceCost P vehPlat vmt vBar m i)
    (hR : 0 ≤ platformAllianceRevenue P reqPlat reqDist vBar m i)
    (hact : 0 < platformAllianceCost P vehPlat vmt vBar m i +
      platformAllianceRevenue P reqPlat reqDist vBar m i) :
    0 < allianceContribWeight P reqPlat vehPlat reqDist vmt vBar m i := by
  rw [allianceContribWeight_def]
  have hθ₁ := profitMarginOnCost_pos hNet hTotCost
  have hθ₂ := grossProfitMargin_pos hNet hTotRev
  have hnum : 0 < profitMarginOnCost (assignmentNetProfit P reqDist vmt vBar m)
        (∑ k : Plat, platformAllianceCost P vehPlat vmt vBar m k) *
        platformAllianceCost P vehPlat vmt vBar m i +
      grossProfitMargin (assignmentNetProfit P reqDist vmt vBar m)
        (∑ k : Plat, platformAllianceRevenue P reqPlat reqDist vBar m k) *
        platformAllianceRevenue P reqPlat reqDist vBar m i := by
    rcases lt_or_eq_of_le hc with hci | hci
    · exact add_pos_of_pos_of_nonneg (mul_pos hθ₁ hci) (mul_nonneg hθ₂.le hR)
    · have hRi : 0 < platformAllianceRevenue P reqPlat reqDist vBar m i := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg hθ₁.le hc) (mul_pos hθ₂ hRi)
  exact contribWeight_pos hnum (add_pos (mul_pos hθ₁ hTotCost) (mul_pos hθ₂ hTotRev))

/-- Whenever alliance net profit, total driver cost, and total customer revenue are nonzero, the
Dai--Chen contribution weights `allianceContribWeight` sum to `1` across all platforms. -/
theorem sum_allianceContribWeight_eq_one {Req Veh Plat : Type*} [Fintype Plat]
    {P : PlatformPricing} {reqPlat : Req → Plat} {vehPlat : Veh → Plat}
    {reqDist : Req → ℝ} {vmt : Finset Req → Veh → ℝ} {vBar : ℝ}
    {m : Finset (Finset Req × Veh)}
    (hNet : assignmentNetProfit P reqDist vmt vBar m ≠ 0)
    (hTotCost : ∑ k : Plat, platformAllianceCost P vehPlat vmt vBar m k ≠ 0)
    (hTotRev : ∑ k : Plat, platformAllianceRevenue P reqPlat reqDist vBar m k ≠ 0) :
    ∑ i : Plat, allianceContribWeight P reqPlat vehPlat reqDist vmt vBar m i = 1 := by
  simp_rw [allianceContribWeight_def]
  refine sum_contribWeight_eq_one ?_
  rw [profitMarginOnCost_def, grossProfitMargin_def,
    div_mul_cancel₀ _ hTotCost, div_mul_cancel₀ _ hTotRev, ← two_mul]
  exact mul_ne_zero two_ne_zero hNet

section CBAGameTheorems
variable {Req Veh Plat : Type*} [Fintype Req] [Fintype Veh] [Fintype Plat]

/-- Every CBA-feasible allocation for `allianceProfitGame` belongs to Gillies' core and is
coordinatewise nonnegative. -/
theorem mem_coreSet_and_nonneg_of_isCBAFeasible_allianceProfitGame
    {TSet : Set (Finset Req)} {feasTV : Finset Req → Veh → Prop}
    {reqPlat : Req → Plat} {vehPlat : Veh → Plat} {tripProfit : Finset Req → Veh → ℝ}
    {w : Plat → ℝ} {β : ℝ} {x : Plat → ℝ}
    (h : IsCBAFeasible (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) w β x) :
    x ∈ coreSet (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) ∧
      ∀ i : Plat, 0 ≤ x i :=
  ⟨isInCore_iff.mp h.isInCore, h.nonneg⟩

/-- CBA feasibility characterization for shared mobility markets: under strictly positive
contribution weights `∀ i, 0 < w i`, because `0 ≤ allianceProfitGame ... {i}` holds, the CBA
linear program has a feasible pair `(β, x)` if and only if Gillies' core of `allianceProfitGame`
is nonempty. -/
theorem exists_alliance_cba_feasible_iff
    (TSet : Set (Finset Req)) (feasTV : Finset Req → Veh → Prop)
    (reqPlat : Req → Plat) (vehPlat : Veh → Plat) (tripProfit : Finset Req → Veh → ℝ)
    {w : Plat → ℝ} (hw : ∀ i : Plat, 0 < w i) :
    (∃ β x, IsCBAFeasible (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) w β x) ↔
      (coreSet (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit)).Nonempty :=
  exists_isCBAFeasible_iff_coreSet_nonempty hw fun i ↦
    allianceProfitGame_nonneg TSet feasTV reqPlat vehPlat tripProfit {i}

/-- If Gillies' core of `allianceProfitGame` is empty, the CBA linear program has no feasible
solution. -/
theorem not_exists_alliance_cba_feasible_of_coreSet_eq_empty
    {TSet : Set (Finset Req)} {feasTV : Finset Req → Veh → Prop}
    {reqPlat : Req → Plat} {vehPlat : Veh → Plat} {tripProfit : Finset Req → Veh → ℝ}
    {w : Plat → ℝ}
    (hempty : coreSet (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) = ∅) :
    ¬ ∃ β x, IsCBAFeasible (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) w β x :=
  not_exists_isCBAFeasible_of_coreSet_eq_empty hempty

/-- Over a nonempty platform set with strictly positive contribution weights `∀ i, 0 < w i`,
whenever Gillies' core of `allianceProfitGame` is nonempty, an optimal CBA core allocation
`(β*, x*)` minimizing the maximum pairwise weighted-surplus difference exists. -/
theorem exists_alliance_cba_optimal [Nonempty Plat]
    {TSet : Set (Finset Req)} {feasTV : Finset Req → Veh → Prop}
    {reqPlat : Req → Plat} {vehPlat : Veh → Plat} {tripProfit : Finset Req → Veh → ℝ}
    {w : Plat → ℝ} (hw : ∀ i : Plat, 0 < w i)
    (hne : (coreSet (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit)).Nonempty) :
    ∃ β x, IsCBAOptimal (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) w β x :=
  exists_isCBAOptimal_of_singleton_nonneg hw
    (fun i ↦ allianceProfitGame_nonneg TSet feasTV reqPlat vehPlat tripProfit {i}) hne
end CBAGameTheorems
end ContributionBasedMechanism

end Papers.arxiv_2204_03616
