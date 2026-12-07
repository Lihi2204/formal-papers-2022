module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaotong Guo, Ao Qu, Hongmou Zhang, Peyman
   Noursalehi, Jinhua Zhao, "Dissolving the Segmentation of a Shared Mobility Market: A
   Framework and Four Market Structure Designs", arXiv:2204.03616 (arXiv:2204.03616v2),
   https://arxiv.org/abs/2204.03616v2, DOI: https://doi.org/10.1016/j.trc.2023.104397. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2204_03616.CentralTrading

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bilateral Information-Trading Market Mechanism and Full-Fleet Ride-Pooling Advantage

This module formalizes the bilateral trading market mechanism for multi-platform shared mobility
systems, its strict Pareto improvement guarantees, its comparison against unmatched-only residual
evaluation, and a concrete capacity-4 New York City ride-pooling separation witness under standard
Lean axioms.

In a shared mobility market with `N` platforms, unordered platform pairs trade unsatisfied customer
demand directly while evaluating candidate trades against the buyer platform's entire vehicle fleet
(including already-matched vehicles capable of ride-pooling). Full-fleet re-optimization dominates
unmatched-only single-rider evaluation everywhere and achieves strictly higher net profit and
request satisfaction on capacity-4 shared rides when no unmatched vehicles remain.

## Main declarations

* `Papers.arxiv_2204_03616.bilateralPlatformPairs`,
  `Papers.arxiv_2204_03616.card_bilateralPlatformPairs`.
* `Papers.arxiv_2204_03616.buyerFullFleetSubgraph`,
  `Papers.arxiv_2204_03616.buyerFullFleetSubgraph_eq_alliancePoolSubgraph`,
  `Papers.arxiv_2204_03616.bilateralMarginalProfit`,
  `Papers.arxiv_2204_03616.IsBilateralTradeBeneficial`,
  `Papers.arxiv_2204_03616.bilateralTradeTransfer`,
  `Papers.arxiv_2204_03616.bilateral_trade_strict_pareto`.
* `Papers.arxiv_2204_03616.buyerUnmatchedSubgraph`,
  `Papers.arxiv_2204_03616.unmatchedOnlyMarginalProfit`,
  `Papers.arxiv_2204_03616.unmatchedOnlyMarginalProfit_le_maxCentralResidualProfit`,
  `Papers.arxiv_2204_03616.unmatchedOnlyMarginalProfit_le_bilateralMarginalProfit`,
  `Papers.arxiv_2204_03616.strict_fullFleet_bilateral_advantage_witness`.

## Source correspondence

`main.tex` (Guo, Qu, Zhang, Noursalehi, and Zhao,
`arXiv:2204.03616v2`): Sections 3.5 & 3.9, Section 4.4 (Bilateral Trading Market Mechanism), and
Sections
5.1.3, 5.2.1 & 5.2.4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_03616

/-! ### 1. Unordered bilateral platform trading pairs -/

/-- Finite set of unordered distinct platform pairs `{i, j}` (`i ≠ j`) available for bilateral
demand trading in a market over `Plat`. -/
noncomputable def bilateralPlatformPairs (Plat : Type*) [Fintype Plat] : Finset (Sym2 Plat) := by
  classical exact Finset.univ.filter fun z ↦ ¬ z.IsDiag

section BilateralPairsAPI
variable {Plat : Type*} [Fintype Plat]

@[simp, grind =] theorem mem_bilateralPlatformPairs_iff {z : Sym2 Plat} :
    z ∈ bilateralPlatformPairs Plat ↔ ¬ z.IsDiag := by
  classical simp [bilateralPlatformPairs]

/-- Two platforms `p` and `q` form a bilateral trading pair iff `p ≠ q`. -/
@[grind =] theorem mk_mem_bilateralPlatformPairs_iff {p q : Plat} :
    s(p, q) ∈ bilateralPlatformPairs Plat ↔ p ≠ q := by simp

end BilateralPairsAPI

/-- In a shared mobility market with `N = Fintype.card Plat` platforms, there are exactly
`N.choose 2` unordered bilateral platform trading pairs. -/
theorem card_bilateralPlatformPairs (Plat : Type*) [Fintype Plat] :
    (bilateralPlatformPairs Plat).card = (Fintype.card Plat).choose 2 := by
  classical
  unfold bilateralPlatformPairs
  rw [← Fintype.card_subtype, Sym2.card_subtype_not_diag]

/-! ### 2. Full-fleet buyer RTV subgraph and bilateral Pareto improvement -/

/-- Buyer platform `j`'s full-fleet RTV subgraph when serving customer request pool `R_j : Set Req`
using all vehicles owned by platform `j` (`{v | vehPlat v = j}`). -/
def buyerFullFleetSubgraph {Req Veh Plat : Type*} (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) (vehPlat : Veh → Plat) (j : Plat) (R_j : Set Req) :
    (rtvGraph TSet feasTV).Subgraph where
  verts := {x | match x with
    | .req r => r ∈ R_j
    | .veh v => vehPlat v = j
    | .trip T => T ∈ TSet ∧ ∀ r ∈ T, r ∈ R_j}
  Adj u w := match u, w with
    | .req r, .trip T | .trip T, .req r => T ∈ TSet ∧ r ∈ T ∧ ∀ r' ∈ T, r' ∈ R_j
    | .trip T, .veh v | .veh v, .trip T =>
      T ∈ TSet ∧ feasTV T v ∧ (∀ r' ∈ T, r' ∈ R_j) ∧ vehPlat v = j
    | _, _ => False
  adj_sub := by
    rintro (_ | _ | _) (_ | _ | _) h <;> first
      | exact h.elim | exact rtvGraph_adj_req_trip.mpr ⟨h.1, h.2.1⟩
      | exact rtvGraph_adj_trip_req.mpr ⟨h.1, h.2.1⟩
      | exact rtvGraph_adj_trip_veh.mpr ⟨h.1, h.2.1⟩
      | exact rtvGraph_adj_veh_trip.mpr ⟨h.1, h.2.1⟩
  edge_vert := by
    rintro (_ | _ | _) (_ | _ | _) h <;> first
      | exact h.elim | exact h.2.2 _ h.2.1 | exact ⟨h.1, h.2.2⟩
      | exact ⟨h.1, h.2.2.1⟩ | exact h.2.2.2
  symm := ⟨by intro u w h; cases u <;> cases w <;> exact h⟩

section BuyerFullFleetAPI
variable {Req Veh Plat : Type*} {TSet : Set (Finset Req)} {feasTV : Finset Req → Veh → Prop}
  {vehPlat : Veh → Plat}

@[simp, grind =] theorem req_mem_buyerFullFleetSubgraph_verts {j : Plat} {R_j : Set Req} {r : Req} :
    RTVVertex.req r ∈ (buyerFullFleetSubgraph TSet feasTV vehPlat j R_j).verts ↔ r ∈ R_j := Iff.rfl
@[simp, grind =] theorem veh_mem_buyerFullFleetSubgraph_verts {j : Plat} {R_j : Set Req} {v : Veh} :
    RTVVertex.veh v ∈ (buyerFullFleetSubgraph TSet feasTV vehPlat j R_j).verts ↔
      vehPlat v = j := Iff.rfl
@[simp, grind =] theorem trip_mem_buyerFullFleetSubgraph_verts {j : Plat} {R_j : Set Req}
    {T : Finset Req} :
    RTVVertex.trip T ∈ (buyerFullFleetSubgraph TSet feasTV vehPlat j R_j).verts ↔
      T ∈ TSet ∧ ∀ r ∈ T, r ∈ R_j := Iff.rfl
@[simp, grind =] theorem buyerFullFleetSubgraph_adj_req_trip {j : Plat} {R_j : Set Req} {r : Req}
    {T : Finset Req} :
    (buyerFullFleetSubgraph TSet feasTV vehPlat j R_j).Adj (.req r) (.trip T) ↔
      T ∈ TSet ∧ r ∈ T ∧ ∀ r' ∈ T, r' ∈ R_j := Iff.rfl
@[simp, grind =] theorem buyerFullFleetSubgraph_adj_trip_req {j : Plat} {R_j : Set Req}
    {T : Finset Req} {r : Req} :
    (buyerFullFleetSubgraph TSet feasTV vehPlat j R_j).Adj (.trip T) (.req r) ↔
      T ∈ TSet ∧ r ∈ T ∧ ∀ r' ∈ T, r' ∈ R_j := Iff.rfl
@[simp, grind =] theorem buyerFullFleetSubgraph_adj_trip_veh {j : Plat} {R_j : Set Req}
    {T : Finset Req} {v : Veh} :
    (buyerFullFleetSubgraph TSet feasTV vehPlat j R_j).Adj (.trip T) (.veh v) ↔
      T ∈ TSet ∧ feasTV T v ∧ (∀ r' ∈ T, r' ∈ R_j) ∧ vehPlat v = j := Iff.rfl
@[simp, grind =] theorem buyerFullFleetSubgraph_adj_veh_trip {j : Plat} {R_j : Set Req} {v : Veh}
    {T : Finset Req} :
    (buyerFullFleetSubgraph TSet feasTV vehPlat j R_j).Adj (.veh v) (.trip T) ↔
      T ∈ TSet ∧ feasTV T v ∧ (∀ r' ∈ T, r' ∈ R_j) ∧ vehPlat v = j := Iff.rfl

/-- Enlarging buyer `j`'s request pool enlarges `buyerFullFleetSubgraph`. -/
theorem buyerFullFleetSubgraph_mono {j : Plat} {R₁ R₂ : Set Req} (h : R₁ ⊆ R₂) :
    buyerFullFleetSubgraph TSet feasTV vehPlat j R₁ ≤
      buyerFullFleetSubgraph TSet feasTV vehPlat j R₂ := by
  refine ⟨fun x hx ↦ ?_, fun u w ha ↦ ?_⟩
  · cases x with
    | req _ => exact h hx | veh _ => exact hx | trip _ => exact ⟨hx.1, fun r hr ↦ h (hx.2 r hr)⟩
  · cases u <;> cases w <;> first
      | exact ha.elim
      | exact ⟨ha.1, ha.2.1, fun r' hr' ↦ h (ha.2.2 r' hr')⟩
      | exact ⟨ha.1, ha.2.1, fun r' hr' ↦ h (ha.2.2.1 r' hr'), ha.2.2.2⟩

/-- Every `buyerFullFleetSubgraph` is contained in `singlePlatformSubgraph`. -/
theorem buyerFullFleetSubgraph_le_singlePlatformSubgraph (j : Plat) (R_j : Set Req) :
    buyerFullFleetSubgraph TSet feasTV vehPlat j R_j ≤ singlePlatformSubgraph TSet feasTV := by
  refine ⟨fun x hx ↦ ?_, fun _ _ ha ↦
    singlePlatformSubgraph_adj.mpr ((buyerFullFleetSubgraph TSet feasTV vehPlat j R_j).adj_sub ha)⟩
  cases x with
  | req _ => exact req_mem_singlePlatformSubgraph_verts
  | veh _ => exact veh_mem_singlePlatformSubgraph_verts
  | trip _ => exact trip_mem_singlePlatformSubgraph_verts.mpr hx.1

/-- On platform `j`'s native request pool `{r | reqPlat r = j}`, `buyerFullFleetSubgraph` coincides
with `alliancePoolSubgraph ... {j}`. -/
theorem buyerFullFleetSubgraph_eq_alliancePoolSubgraph (reqPlat : Req → Plat) (j : Plat) :
    buyerFullFleetSubgraph TSet feasTV vehPlat j {r | reqPlat r = j} =
      alliancePoolSubgraph TSet feasTV reqPlat vehPlat {j} := by
  have h₁ : buyerFullFleetSubgraph TSet feasTV vehPlat j {r | reqPlat r = j} ≤
      alliancePoolSubgraph TSet feasTV reqPlat vehPlat {j} :=
    ⟨by rintro (_ | _ | _) hx <;> simp_all,
     by rintro (_ | _ | _) (_ | _ | _) ha <;> first | exact ha.elim | simp_all⟩
  have h₂ : alliancePoolSubgraph TSet feasTV reqPlat vehPlat {j} ≤
      buyerFullFleetSubgraph TSet feasTV vehPlat j {r | reqPlat r = j} :=
    ⟨by rintro (_ | _ | _) hx <;> simp_all, fun u w ha ↦ by
      cases u <;> cases w <;> first
        | exact (not_subgraph_rtvGraph_adj_req_req _ ha).elim
        | exact (not_subgraph_rtvGraph_adj_req_veh _ ha).elim
        | exact (not_subgraph_rtvGraph_adj_veh_req _ ha).elim
        | exact (not_subgraph_rtvGraph_adj_trip_trip _ ha).elim
        | exact (not_subgraph_rtvGraph_adj_veh_veh _ ha).elim
        | simp_all⟩
  exact le_antisymm h₁ h₂

/-- Any request outside `R_j` cannot be served by an assignment feasible in
`buyerFullFleetSubgraph TSet feasTV vehPlat j R_j`. -/
theorem notMem_servedRequests_of_notMem_buyerFullFleet {j : Plat} {R_j : Set Req}
    {m_j : Finset (Finset Req × Veh)}
    (hm_j : IsFeasibleAssignment (buyerFullFleetSubgraph TSet feasTV vehPlat j R_j) m_j)
    {r : Req} (hr : r ∉ R_j) : r ∉ servedRequests m_j := fun hmem ↦ by
  obtain ⟨p, hp, hrp⟩ := mem_servedRequests_iff.mp hmem
  exact hr ((buyerFullFleetSubgraph_adj_trip_veh.mp (hm_j.adj_trip_veh hp)).2.2.1 r hrp)
end BuyerFullFleetAPI

/-- Buyer platform `j`'s full-fleet marginal trade profit from adding request `r` to its current
request pool `R_j` while re-optimizing over its entire vehicle fleet `{v | vehPlat v = j}`. -/
noncomputable def bilateralMarginalProfit {Req Veh Plat : Type*} [Fintype Req] [Fintype Veh]
    (TSet : Set (Finset Req)) (feasTV : Finset Req → Veh → Prop) (vehPlat : Veh → Plat)
    (tripProfit : Finset Req → Veh → ℝ) (R_j : Set Req) (j : Plat) (r : Req) : ℝ :=
  maxAssignmentProfit (buyerFullFleetSubgraph TSet feasTV vehPlat j (insert r R_j)) tripProfit -
    maxAssignmentProfit (buyerFullFleetSubgraph TSet feasTV vehPlat j R_j) tripProfit

/-- Predicate characterizing when a bilateral demand trade of request `r` to buyer platform `j`
yields strictly positive marginal profit. -/
def IsBilateralTradeBeneficial {Req Veh Plat : Type*} [Fintype Req] [Fintype Veh]
    (TSet : Set (Finset Req)) (feasTV : Finset Req → Veh → Prop) (vehPlat : Veh → Plat)
    (tripProfit : Finset Req → Veh → ℝ) (R_j : Set Req) (j : Plat) (r : Req) : Prop :=
  0 < bilateralMarginalProfit TSet feasTV vehPlat tripProfit R_j j r

/-- Information-price payment `γ * p` transferred from buyer platform `j` to seller platform `i`
upon trading request `r` with marginal profit `p = bilateralMarginalProfit ...`. -/
noncomputable def bilateralTradeTransfer {Req Veh Plat : Type*} [Fintype Req] [Fintype Veh]
    (TSet : Set (Finset Req)) (feasTV : Finset Req → Veh → Prop) (vehPlat : Veh → Plat)
    (tripProfit : Finset Req → Veh → ℝ) (γ : ℝ) (R_j : Set Req) (j : Plat) (r : Req) : ℝ :=
  γ * bilateralMarginalProfit TSet feasTV vehPlat tripProfit R_j j r

section BilateralTradeAPI
variable {Req Veh Plat : Type*} [Fintype Req] [Fintype Veh]
  (TSet : Set (Finset Req)) (feasTV : Finset Req → Veh → Prop) (vehPlat : Veh → Plat)
  (tripProfit : Finset Req → Veh → ℝ)

theorem bilateralMarginalProfit_def (R_j : Set Req) (j : Plat) (r : Req) :
    bilateralMarginalProfit TSet feasTV vehPlat tripProfit R_j j r =
      maxAssignmentProfit (buyerFullFleetSubgraph TSet feasTV vehPlat j (insert r R_j)) tripProfit -
        maxAssignmentProfit (buyerFullFleetSubgraph TSet feasTV vehPlat j R_j) tripProfit := by
  unfold bilateralMarginalProfit; rfl
/-- Full-fleet bilateral marginal trade profit is always nonnegative. -/
theorem bilateralMarginalProfit_nonneg (R_j : Set Req) (j : Plat) (r : Req) :
    0 ≤ bilateralMarginalProfit TSet feasTV vehPlat tripProfit R_j j r :=
  sub_nonneg.mpr <|
    maxAssignmentProfit_mono (buyerFullFleetSubgraph_mono (Set.subset_insert r R_j)) tripProfit
/-- Adding a request `r` already present in `R_j` yields zero marginal profit. -/
theorem bilateralMarginalProfit_of_mem {R_j : Set Req} (j : Plat) {r : Req} (hr : r ∈ R_j) :
    bilateralMarginalProfit TSet feasTV vehPlat tripProfit R_j j r = 0 := by
  rw [bilateralMarginalProfit_def, Set.insert_eq_of_mem hr, sub_self]
theorem isBilateralTradeBeneficial_def (R_j : Set Req) (j : Plat) (r : Req) :
    IsBilateralTradeBeneficial TSet feasTV vehPlat tripProfit R_j j r =
      (0 < bilateralMarginalProfit TSet feasTV vehPlat tripProfit R_j j r) := by
  unfold IsBilateralTradeBeneficial; rfl
@[simp, grind =] theorem isBilateralTradeBeneficial_iff {R_j : Set Req} {j : Plat} {r : Req} :
    IsBilateralTradeBeneficial TSet feasTV vehPlat tripProfit R_j j r ↔
      0 < bilateralMarginalProfit TSet feasTV vehPlat tripProfit R_j j r := Iff.rfl
theorem bilateralTradeTransfer_def (γ : ℝ) (R_j : Set Req) (j : Plat) (r : Req) :
    bilateralTradeTransfer TSet feasTV vehPlat tripProfit γ R_j j r =
      γ * bilateralMarginalProfit TSet feasTV vehPlat tripProfit R_j j r := by
  unfold bilateralTradeTransfer; rfl

/-- Strict bilateral Pareto improvement: whenever a trade of request `r` to buyer platform `j`
occurs (`IsBilateralTradeBeneficial`) under information-price rate `0 < γ < 1`, seller platform `i`
receives strictly positive payment `γ * p > 0`, buyer platform `j`'s net profit after paying the
information fee increases strictly by `(1 - γ) * p > 0`, and the combined profit of the two
platforms increases strictly by `p > 0`. -/
theorem bilateral_trade_strict_pareto {γ : ℝ} {R_j : Set Req} {j : Plat} {r : Req}
    (htrade : IsBilateralTradeBeneficial TSet feasTV vehPlat tripProfit R_j j r)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    0 < bilateralTradeTransfer TSet feasTV vehPlat tripProfit γ R_j j r ∧
    maxAssignmentProfit (buyerFullFleetSubgraph TSet feasTV vehPlat j (insert r R_j)) tripProfit -
      bilateralTradeTransfer TSet feasTV vehPlat tripProfit γ R_j j r -
      maxAssignmentProfit (buyerFullFleetSubgraph TSet feasTV vehPlat j R_j) tripProfit =
        (1 - γ) * bilateralMarginalProfit TSet feasTV vehPlat tripProfit R_j j r ∧
    0 < (1 - γ) * bilateralMarginalProfit TSet feasTV vehPlat tripProfit R_j j r ∧
    bilateralTradeTransfer TSet feasTV vehPlat tripProfit γ R_j j r +
      (1 - γ) * bilateralMarginalProfit TSet feasTV vehPlat tripProfit R_j j r =
        bilateralMarginalProfit TSet feasTV vehPlat tripProfit R_j j r ∧
    0 < bilateralMarginalProfit TSet feasTV vehPlat tripProfit R_j j r := by
  have hp : 0 < bilateralMarginalProfit TSet feasTV vehPlat tripProfit R_j j r := htrade
  refine ⟨?_, ?_, mul_pos (sub_pos.mpr hγ₁) hp, ?_, hp⟩
  · rw [bilateralTradeTransfer_def]; exact mul_pos hγ₀ hp
  · rw [bilateralTradeTransfer_def, bilateralMarginalProfit_def]; ring
  · rw [bilateralTradeTransfer_def]; ring

end BilateralTradeAPI

/-! ### 3. Full-fleet bilateral evaluation versus unmatched-only evaluation -/

/-- Unmatched-only residual RTV subgraph for buyer platform `j` evaluating external request `r`
while keeping its existing assignment `m_j` fixed and matching `{r}` exclusively to unmatched
vehicles `v ∈ platformUnmatchedVehicles vehPlat m_j j`. -/
noncomputable def buyerUnmatchedSubgraph {Req Veh Plat : Type*} [Fintype Veh]
    (TSet : Set (Finset Req)) (feasTV : Finset Req → Veh → Prop) (vehPlat : Veh → Plat)
    (m_j : Finset (Finset Req × Veh)) (j : Plat) (r : Req) :
    (rtvGraph TSet feasTV).Subgraph where
  verts := {x | match x with
    | .req r' => r' = r
    | .veh v => v ∈ platformUnmatchedVehicles vehPlat m_j j
    | .trip T => T ∈ TSet ∧ T = {r}}
  Adj u w := match u, w with
    | .req r', .trip T | .trip T, .req r' => T ∈ TSet ∧ r' ∈ T ∧ T = {r}
    | .trip T, .veh v | .veh v, .trip T =>
      T ∈ TSet ∧ feasTV T v ∧ T = {r} ∧ v ∈ platformUnmatchedVehicles vehPlat m_j j
    | _, _ => False
  adj_sub := by
    rintro (_ | _ | _) (_ | _ | _) h <;> first
      | exact h.elim | exact rtvGraph_adj_req_trip.mpr ⟨h.1, h.2.1⟩
      | exact rtvGraph_adj_trip_req.mpr ⟨h.1, h.2.1⟩
      | exact rtvGraph_adj_trip_veh.mpr ⟨h.1, h.2.1⟩
      | exact rtvGraph_adj_veh_trip.mpr ⟨h.1, h.2.1⟩
  edge_vert := by
    rintro (_ | _ | _) (_ | _ | _) h <;> first
      | exact h.elim | exact Finset.mem_singleton.mp (h.2.2 ▸ h.2.1)
      | exact ⟨h.1, h.2.2⟩ | exact ⟨h.1, h.2.2.1⟩ | exact h.2.2.2
  symm := ⟨by intro u w h; cases u <;> cases w <;> exact h⟩

/-- Buyer platform `j`'s marginal trade profit for external request `r` when restricted to matching
`{r}` solely to its unmatched vehicles from `m_j`. -/
noncomputable def unmatchedOnlyMarginalProfit {Req Veh Plat : Type*} [Fintype Req] [Fintype Veh]
    (TSet : Set (Finset Req)) (feasTV : Finset Req → Veh → Prop) (vehPlat : Veh → Plat)
    (tripProfit : Finset Req → Veh → ℝ) (m_j : Finset (Finset Req × Veh))
    (j : Plat) (r : Req) : ℝ :=
  maxAssignmentProfit (buyerUnmatchedSubgraph TSet feasTV vehPlat m_j j r) tripProfit

section BuyerUnmatchedSubgraphAPI
variable {Req Veh Plat : Type*} [Fintype Veh]
  {TSet : Set (Finset Req)} {feasTV : Finset Req → Veh → Prop} {vehPlat : Veh → Plat}

@[simp, grind =] theorem req_mem_buyerUnmatchedSubgraph_verts {m_j : Finset (Finset Req × Veh)}
    {j : Plat} {r r' : Req} :
    RTVVertex.req r' ∈ (buyerUnmatchedSubgraph TSet feasTV vehPlat m_j j r).verts ↔
      r' = r := Iff.rfl
@[simp, grind =] theorem veh_mem_buyerUnmatchedSubgraph_verts {m_j : Finset (Finset Req × Veh)}
    {j : Plat} {r : Req} {v : Veh} :
    RTVVertex.veh v ∈ (buyerUnmatchedSubgraph TSet feasTV vehPlat m_j j r).verts ↔
      v ∈ platformUnmatchedVehicles vehPlat m_j j := Iff.rfl
@[simp, grind =] theorem trip_mem_buyerUnmatchedSubgraph_verts {m_j : Finset (Finset Req × Veh)}
    {j : Plat} {r : Req} {T : Finset Req} :
    RTVVertex.trip T ∈ (buyerUnmatchedSubgraph TSet feasTV vehPlat m_j j r).verts ↔
      T ∈ TSet ∧ T = {r} := Iff.rfl
@[simp, grind =] theorem buyerUnmatchedSubgraph_adj_req_trip {m_j : Finset (Finset Req × Veh)}
    {j : Plat} {r r' : Req} {T : Finset Req} :
    (buyerUnmatchedSubgraph TSet feasTV vehPlat m_j j r).Adj (.req r') (.trip T) ↔
      T ∈ TSet ∧ r' ∈ T ∧ T = {r} := Iff.rfl
@[simp, grind =] theorem buyerUnmatchedSubgraph_adj_trip_req {m_j : Finset (Finset Req × Veh)}
    {j : Plat} {r r' : Req} {T : Finset Req} :
    (buyerUnmatchedSubgraph TSet feasTV vehPlat m_j j r).Adj (.trip T) (.req r') ↔
      T ∈ TSet ∧ r' ∈ T ∧ T = {r} := Iff.rfl
@[simp, grind =] theorem buyerUnmatchedSubgraph_adj_trip_veh {m_j : Finset (Finset Req × Veh)}
    {j : Plat} {r : Req} {T : Finset Req} {v : Veh} :
    (buyerUnmatchedSubgraph TSet feasTV vehPlat m_j j r).Adj (.trip T) (.veh v) ↔
      T ∈ TSet ∧ feasTV T v ∧ T = {r} ∧ v ∈ platformUnmatchedVehicles vehPlat m_j j := Iff.rfl
@[simp, grind =] theorem buyerUnmatchedSubgraph_adj_veh_trip {m_j : Finset (Finset Req × Veh)}
    {j : Plat} {r : Req} {v : Veh} {T : Finset Req} :
    (buyerUnmatchedSubgraph TSet feasTV vehPlat m_j j r).Adj (.veh v) (.trip T) ↔
      T ∈ TSet ∧ feasTV T v ∧ T = {r} ∧ v ∈ platformUnmatchedVehicles vehPlat m_j j := Iff.rfl

/-- `buyerUnmatchedSubgraph` for request `r` is contained in `buyerFullFleetSubgraph` on
`insert r R_j`. -/
theorem buyerUnmatchedSubgraph_le_buyerFullFleetSubgraph (m_j : Finset (Finset Req × Veh))
    (j : Plat) (R_j : Set Req) (r : Req) :
    buyerUnmatchedSubgraph TSet feasTV vehPlat m_j j r ≤
      buyerFullFleetSubgraph TSet feasTV vehPlat j (insert r R_j) := by
  refine ⟨fun x hx ↦ ?_, fun u w ha ↦ ?_⟩
  · cases x with
    | req _ => exact hx ▸ Set.mem_insert r R_j
    | veh _ => exact (mem_platformUnmatchedVehicles_iff.mp hx).2
    | trip _ =>
      exact ⟨hx.1, fun r' hr' ↦ (Finset.mem_singleton.mp (hx.2 ▸ hr')) ▸ Set.mem_insert r R_j⟩
  · cases u <;> cases w <;> first
      | exact ha.elim
      | exact ⟨ha.1, ha.2.1, fun r' hr' ↦
          (Finset.mem_singleton.mp (ha.2.2 ▸ hr')) ▸ Set.mem_insert r R_j⟩
      | exact ⟨ha.1, ha.2.1, fun r' hr' ↦
          (Finset.mem_singleton.mp (ha.2.2.1 ▸ hr')) ▸ Set.mem_insert r R_j,
          (mem_platformUnmatchedVehicles_iff.mp ha.2.2.2).2⟩
end BuyerUnmatchedSubgraphAPI

section FullFleetAdvantageAPI
variable {Req Veh Plat : Type*} [Fintype Req] [Fintype Veh]
  {TSet : Set (Finset Req)} {feasTV : Finset Req → Veh → Prop} {vehPlat : Veh → Plat}

/-- For any unsatisfied request `r ∈ unsatisfiedRequests m₀`, `buyerUnmatchedSubgraph` on `m₀` is
contained in `centralResidualSubgraph TSet feasTV m₀`. -/
theorem buyerUnmatchedSubgraph_le_centralResidualSubgraph {m₀ : Finset (Finset Req × Veh)}
    (j : Plat) {r : Req} (hr : r ∈ unsatisfiedRequests m₀) :
    buyerUnmatchedSubgraph TSet feasTV vehPlat m₀ j r ≤
      centralResidualSubgraph TSet feasTV m₀ := by
  refine ⟨fun x hx ↦ ?_, fun u w ha ↦ ?_⟩
  · cases x with
    | req _ => exact req_mem_centralResidualSubgraph_verts.mpr (hx ▸ hr)
    | veh _ =>
      exact veh_mem_centralResidualSubgraph_verts.mpr (mem_platformUnmatchedVehicles_iff.mp hx).1
    | trip _ =>
      exact trip_mem_centralResidualSubgraph_verts.mpr
        ⟨hx.1, fun r' hr' ↦ (Finset.mem_singleton.mp (hx.2 ▸ hr')) ▸ hr⟩
  · cases u <;> cases w <;> first
      | exact ha.elim
      | exact centralResidualSubgraph_adj_req_trip.mpr
          ⟨ha.1, ha.2.1, fun r' hr' ↦ (Finset.mem_singleton.mp (ha.2.2 ▸ hr')) ▸ hr⟩
      | exact centralResidualSubgraph_adj_trip_req.mpr
          ⟨ha.1, ha.2.1, fun r' hr' ↦ (Finset.mem_singleton.mp (ha.2.2 ▸ hr')) ▸ hr⟩
      | exact centralResidualSubgraph_adj_trip_veh.mpr
          ⟨ha.1, ha.2.1, fun r' hr' ↦ (Finset.mem_singleton.mp (ha.2.2.1 ▸ hr')) ▸ hr,
            (mem_platformUnmatchedVehicles_iff.mp ha.2.2.2).1⟩
      | exact centralResidualSubgraph_adj_veh_trip.mpr
          ⟨ha.1, ha.2.1, fun r' hr' ↦ (Finset.mem_singleton.mp (ha.2.2.1 ▸ hr')) ▸ hr,
            (mem_platformUnmatchedVehicles_iff.mp ha.2.2.2).1⟩

theorem unmatchedOnlyMarginalProfit_def (tripProfit : Finset Req → Veh → ℝ)
    (m_j : Finset (Finset Req × Veh)) (j : Plat) (r : Req) :
    unmatchedOnlyMarginalProfit TSet feasTV vehPlat tripProfit m_j j r =
      maxAssignmentProfit (buyerUnmatchedSubgraph TSet feasTV vehPlat m_j j r) tripProfit := by
  unfold unmatchedOnlyMarginalProfit; rfl
/-- Unmatched-only marginal trade profit is always nonnegative. -/
theorem unmatchedOnlyMarginalProfit_nonneg (tripProfit : Finset Req → Veh → ℝ)
    (m_j : Finset (Finset Req × Veh)) (j : Plat) (r : Req) :
    0 ≤ unmatchedOnlyMarginalProfit TSet feasTV vehPlat tripProfit m_j j r :=
  maxAssignmentProfit_nonneg _ _
/-- When buyer platform `j` has no unmatched vehicles in `m_j`, `unmatchedOnlyMarginalProfit` is
zero. -/
theorem unmatchedOnlyMarginalProfit_eq_zero_of_unmatched_empty
    (tripProfit : Finset Req → Veh → ℝ) {m_j : Finset (Finset Req × Veh)} {j : Plat} (r : Req)
    (hun : platformUnmatchedVehicles vehPlat m_j j = ∅) :
    unmatchedOnlyMarginalProfit TSet feasTV vehPlat tripProfit m_j j r = 0 := by
  rw [unmatchedOnlyMarginalProfit_def]
  refine le_antisymm (maxAssignmentProfit_le_iff.mpr fun m hm ↦ ?_) (maxAssignmentProfit_nonneg _ _)
  have hempty : m = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
    have hv := (buyerUnmatchedSubgraph_adj_trip_veh.mp (hm.adj_trip_veh hp)).2.2.2
    rw [hun] at hv; exact Finset.notMem_empty _ hv
  rw [hempty, assignmentProfit_empty]
/-- For any `r ∈ unsatisfiedRequests m₀`, `unmatchedOnlyMarginalProfit` on `m₀` is bounded above by
`maxCentralResidualProfit`. -/
theorem unmatchedOnlyMarginalProfit_le_maxCentralResidualProfit
    (tripProfit : Finset Req → Veh → ℝ) {m₀ : Finset (Finset Req × Veh)} (j : Plat)
    {r : Req} (hr : r ∈ unsatisfiedRequests m₀) :
    unmatchedOnlyMarginalProfit TSet feasTV vehPlat tripProfit m₀ j r ≤
      maxCentralResidualProfit TSet feasTV m₀ tripProfit := by
  rw [unmatchedOnlyMarginalProfit_def, maxCentralResidualProfit_def]
  exact maxAssignmentProfit_mono (buyerUnmatchedSubgraph_le_centralResidualSubgraph j hr) tripProfit

/-- Full-fleet advantage inequality: for any initial assignment `m_j` attaining buyer platform `j`'s
maximum profit on `(R_j, V_j)` and any external request `r ∉ servedRequests m_j`, full-fleet
bilateral re-optimization achieves at least as much marginal profit as unmatched-only single-rider
matching. -/
theorem unmatchedOnlyMarginalProfit_le_bilateralMarginalProfit
    {tripProfit : Finset Req → Veh → ℝ} {R_j : Set Req} {j : Plat}
    {m_j : Finset (Finset Req × Veh)} {r : Req}
    (hm_j : IsFeasibleAssignment (buyerFullFleetSubgraph TSet feasTV vehPlat j R_j) m_j)
    (hopt_j : assignmentProfit tripProfit m_j =
      maxAssignmentProfit (buyerFullFleetSubgraph TSet feasTV vehPlat j R_j) tripProfit)
    (hr : r ∉ servedRequests m_j) :
    unmatchedOnlyMarginalProfit TSet feasTV vehPlat tripProfit m_j j r ≤
      bilateralMarginalProfit TSet feasTV vehPlat tripProfit R_j j r := by
  obtain ⟨m_u, hm_u, hopt_u, _⟩ :=
    exists_optimal_profitAssignment (buyerUnmatchedSubgraph TSet feasTV vehPlat m_j j r) tripProfit
  have hveh : ∀ p₁ ∈ m_j, ∀ p₂ ∈ m_u, p₁.2 ≠ p₂.2 := fun p₁ hp₁ _ hp₂ ↦
    mem_unmatchedVehicles_iff.mp
      (mem_platformUnmatchedVehicles_iff.mp
        (buyerUnmatchedSubgraph_adj_trip_veh.mp (hm_u.adj_trip_veh hp₂)).2.2.2).1 p₁ hp₁
  have hreq : ∀ p₁ ∈ m_j, ∀ p₂ ∈ m_u, Disjoint p₁.1 p₂.1 := fun p₁ hp₁ p₂ hp₂ ↦ by
    have hT : p₂.1 = {r} := (buyerUnmatchedSubgraph_adj_trip_veh.mp (hm_u.adj_trip_veh hp₂)).2.2.1
    rw [hT, Finset.disjoint_singleton_right]
    exact fun hr₁ ↦ hr (mem_servedRequests_iff.mpr ⟨p₁, hp₁, hr₁⟩)
  have hcomb : IsFeasibleAssignment (buyerFullFleetSubgraph TSet feasTV vehPlat j (insert r R_j))
      (m_j.disjUnion m_u (disjoint_of_veh_ne hveh)) :=
    hm_j.disjUnion hm_u (buyerFullFleetSubgraph_mono (Set.subset_insert r R_j))
      (buyerUnmatchedSubgraph_le_buyerFullFleetSubgraph m_j j R_j r) hveh hreq
  have hle := le_maxAssignmentProfit_of_isFeasibleAssignment hcomb tripProfit
  rw [assignmentProfit_disjUnion tripProfit (disjoint_of_veh_ne hveh), hopt_j, hopt_u] at hle
  rw [unmatchedOnlyMarginalProfit_def, bilateralMarginalProfit_def]; linarith

/-- Corollary of `unmatchedOnlyMarginalProfit_le_bilateralMarginalProfit` when `r ∉ R_j`. -/
theorem unmatchedOnlyMarginalProfit_le_bilateralMarginalProfit_of_notMem
    {tripProfit : Finset Req → Veh → ℝ} {R_j : Set Req} {j : Plat}
    {m_j : Finset (Finset Req × Veh)} {r : Req}
    (hm_j : IsFeasibleAssignment (buyerFullFleetSubgraph TSet feasTV vehPlat j R_j) m_j)
    (hopt_j : assignmentProfit tripProfit m_j =
      maxAssignmentProfit (buyerFullFleetSubgraph TSet feasTV vehPlat j R_j) tripProfit)
    (hr : r ∉ R_j) :
    unmatchedOnlyMarginalProfit TSet feasTV vehPlat tripProfit m_j j r ≤
      bilateralMarginalProfit TSet feasTV vehPlat tripProfit R_j j r :=
  unmatchedOnlyMarginalProfit_le_bilateralMarginalProfit hm_j hopt_j
    (notMem_servedRequests_of_notMem_buyerFullFleet hm_j hr)
end FullFleetAdvantageAPI

/-! ### 4. Concrete capacity-4 NYC-priced strict bilateral ride-pooling separation witness -/

private lemma isFeasibleAssignment_singleton {Req Veh : Type*}
    {G : SimpleGraph (RTVVertex Req Veh)} {H : G.Subgraph} {T : Finset Req} {v : Veh}
    (htv : H.Adj (.trip T) (.veh v)) (hrt : ∀ r ∈ T, H.Adj (.req r) (.trip T)) :
    IsFeasibleAssignment H {(T, v)} := by
  refine (isFeasibleAssignment_def _ _).mpr ⟨fun p hp ↦ ?_, fun p hp r hr ↦ ?_,
    fun _ hp₁ _ hp₂ _ ↦ (Finset.mem_singleton.mp hp₁).trans (Finset.mem_singleton.mp hp₂).symm,
    fun _ hp₁ _ hp₂ _ _ _ ↦
      (Finset.mem_singleton.mp hp₁).trans (Finset.mem_singleton.mp hp₂).symm⟩
  · exact (Finset.mem_singleton.mp hp) ▸ htv
  · rw [Finset.mem_singleton] at hp; subst hp; exact hrt r hr

/-- Candidate trip set on two customer requests `Fin 2` consisting of all capacity-4 feasible
trips. -/
def poolingWitnessTripSet : Set (Finset (Fin 2)) :=
  {T | IsCapacityFeasibleTrip defaultVehicleCapacity T}
theorem poolingWitnessTripSet_def :
    poolingWitnessTripSet = {T | IsCapacityFeasibleTrip defaultVehicleCapacity T} := by
  unfold poolingWitnessTripSet; rfl
@[simp, grind =] theorem mem_poolingWitnessTripSet_iff {T : Finset (Fin 2)} :
    T ∈ poolingWitnessTripSet ↔ T.Nonempty := by
  have hle : T.card ≤ 4 := T.card_le_univ.trans (by decide)
  rw [poolingWitnessTripSet_def, Set.mem_ofPred_eq, isCapacityFeasibleTrip_iff,
    defaultVehicleCapacity_def]
  exact and_iff_left hle

/-- Trip-vehicle compatibility on `Fin 2` requests and a single capacity-4 vehicle `Fin 1`. -/
def poolingWitnessFeasTV (T : Finset (Fin 2)) (_ : Fin 1) : Prop :=
  IsCapacityFeasibleTrip defaultVehicleCapacity T
theorem poolingWitnessFeasTV_def (T : Finset (Fin 2)) (v : Fin 1) :
    poolingWitnessFeasTV T v = IsCapacityFeasibleTrip defaultVehicleCapacity T := by
  unfold poolingWitnessFeasTV; rfl
@[simp, grind =] theorem poolingWitnessFeasTV_iff {T : Finset (Fin 2)} {v : Fin 1} :
    poolingWitnessFeasTV T v ↔ T.Nonempty := by
  have hle : T.card ≤ 4 := T.card_le_univ.trans (by decide)
  rw [poolingWitnessFeasTV_def, isCapacityFeasibleTrip_iff, defaultVehicleCapacity_def]
  exact and_iff_left hle

/-- Request platform map assigning request `0` to seller platform `0` and request `1` to buyer
platform `1`. -/
def poolingWitnessReqPlat : Fin 2 → Fin 2 := id
@[simp] theorem poolingWitnessReqPlat_apply (r : Fin 2) : poolingWitnessReqPlat r = r := by
  unfold poolingWitnessReqPlat; rfl

/-- Vehicle platform map assigning the unique vehicle `0 : Fin 1` to buyer platform `1` (leaving
seller platform `0` with zero vehicles). -/
def poolingWitnessVehPlat : Fin 1 → Fin 2 := fun _ ↦ 1
@[simp] theorem poolingWitnessVehPlat_apply (v : Fin 1) : poolingWitnessVehPlat v = 1 := by
  unfold poolingWitnessVehPlat; rfl

/-- Direct origin-destination travel distance of `2` miles per request in the ride-pooling
separation witness. -/
def poolingWitnessReqDist : Fin 2 → ℝ := fun _ ↦ 2
@[simp] theorem poolingWitnessReqDist_apply (r : Fin 2) : poolingWitnessReqDist r = 2 := by
  unfold poolingWitnessReqDist; rfl

/-- Vehicle miles traveled (`3` miles for any nonempty trip, `0` for `∅`) on `Fin 1`. -/
noncomputable def poolingWitnessVMT (T : Finset (Fin 2)) (_ : Fin 1) : ℝ :=
  if T.Nonempty then 3 else 0
theorem poolingWitnessVMT_def (T : Finset (Fin 2)) (v : Fin 1) :
    poolingWitnessVMT T v = if T.Nonempty then 3 else 0 := by unfold poolingWitnessVMT; rfl

/-- Constant vehicle travel speed of `1 / 2` mile per minute (`30` mph). -/
noncomputable def poolingWitnessSpeed : ℝ := 1 / 2
theorem poolingWitnessSpeed_def : poolingWitnessSpeed = 1 / 2 := by unfold poolingWitnessSpeed; rfl

/-- Information-price rate `γ = 1 / 10` used in the NYC trading simulations. -/
noncomputable def poolingWitnessInfoRate : ℝ := 1 / 10
theorem poolingWitnessInfoRate_def : poolingWitnessInfoRate = 1 / 10 := by
  unfold poolingWitnessInfoRate; rfl

/-- Initial status-quo multi-platform assignment matching buyer platform `1`'s request `1` to its
vehicle `0`, leaving seller platform `0`'s request `0` unsatisfied and zero vehicles unmatched. -/
def poolingWitnessInitAssignment : Finset (Finset (Fin 2) × Fin 1) := {({1}, 0)}
theorem poolingWitnessInitAssignment_def : poolingWitnessInitAssignment = {({1}, 0)} := by
  unfold poolingWitnessInitAssignment; rfl

/-- Post-trade pooled assignment serving both requests `{0, 1}` together in buyer platform `1`'s
capacity-4 vehicle `0`. -/
def poolingWitnessPooledAssignment : Finset (Finset (Fin 2) × Fin 1) := {(Finset.univ, 0)}
theorem poolingWitnessPooledAssignment_def :
    poolingWitnessPooledAssignment = {(Finset.univ, 0)} := by
  unfold poolingWitnessPooledAssignment; rfl

private lemma nycWitness_dedicated_profit :
    nycSimulationPricing.tripNetProfit
      poolingWitnessReqDist poolingWitnessVMT poolingWitnessSpeed {1} 0 = 701 / 1000 := by
  rw [PlatformPricing.tripNetProfit_def, PlatformPricing.tripCustomerRevenue_singleton,
    PlatformPricing.dedicatedFare_def, driverPayout_constSpeed, constSpeedTime_def]
  simp only [nycSimulationPricing_dedicatedMinFare, nycSimulationPricing_dedicatedBase,
    nycSimulationPricing_dedicatedDistRate, nycSimulationPricing_dedicatedTimeRate,
    nycSimulationPricing_driverDistRate, nycSimulationPricing_driverTimeRate,
    poolingWitnessReqDist_apply, poolingWitnessVMT_def, poolingWitnessSpeed_def,
    Finset.singleton_nonempty, ↓reduceIte]
  norm_num

private lemma nycWitness_pooled_profit :
    nycSimulationPricing.tripNetProfit
      poolingWitnessReqDist poolingWitnessVMT poolingWitnessSpeed Finset.univ 0 =
      8381 / 1000 := by
  have hcard : (1 : ℕ) < (Finset.univ : Finset (Fin 2)).card := by simp
  rw [PlatformPricing.tripNetProfit_def,
    PlatformPricing.tripCustomerRevenue_of_one_lt_card _ _ _ hcard, driverPayout_constSpeed]
  simp only [PlatformPricing.sharedFare_def, constSpeedTime_def,
    nycSimulationPricing_sharedMinFare, nycSimulationPricing_sharedBase,
    nycSimulationPricing_sharedDistRate, nycSimulationPricing_sharedTimeRate,
    nycSimulationPricing_driverDistRate, nycSimulationPricing_driverTimeRate,
    poolingWitnessReqDist_apply, poolingWitnessVMT_def, poolingWitnessSpeed_def,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.univ_nonempty, ↓reduceIte]
  norm_num

/-- `poolingWitnessInitAssignment` is feasible in the segmented multi-platform market, leaves
request `0` as the unique unsatisfied request, and leaves zero unmatched vehicles. -/
theorem isFeasibleAssignment_poolingWitnessInit :
    IsFeasibleAssignment
      (multiPlatformSubgraph poolingWitnessTripSet poolingWitnessFeasTV
        poolingWitnessReqPlat poolingWitnessVehPlat)
      poolingWitnessInitAssignment ∧
    unsatisfiedRequests poolingWitnessInitAssignment = {0} ∧
    unmatchedVehicles poolingWitnessInitAssignment = ∅ := by
  refine ⟨poolingWitnessInitAssignment_def ▸ isFeasibleAssignment_singleton (by simp)
    (fun r hr ↦ by rw [Finset.mem_singleton] at hr; subst hr; simp), ?_, ?_⟩
  · ext r; fin_cases r <;> simp [poolingWitnessInitAssignment_def]
  · ext v; fin_cases v; simp [poolingWitnessInitAssignment_def]

/-- Exact pre-trade maximum profit (`701 / 1000`) for buyer platform `1` on its native request pool
`{1 : Fin 2}` under `nycSimulationPricing`, attained by `poolingWitnessInitAssignment`. -/
theorem maxAssignmentProfit_poolingWitnessBuyerInit :
    IsFeasibleAssignment (buyerFullFleetSubgraph poolingWitnessTripSet poolingWitnessFeasTV
      poolingWitnessVehPlat 1 {(1 : Fin 2)}) poolingWitnessInitAssignment ∧
    assignmentProfit (nycSimulationPricing.tripNetProfit poolingWitnessReqDist poolingWitnessVMT
      poolingWitnessSpeed) poolingWitnessInitAssignment = 701 / 1000 ∧
    maxAssignmentProfit (buyerFullFleetSubgraph poolingWitnessTripSet poolingWitnessFeasTV
      poolingWitnessVehPlat 1 {(1 : Fin 2)}) (nycSimulationPricing.tripNetProfit
      poolingWitnessReqDist poolingWitnessVMT poolingWitnessSpeed) = 701 / 1000 := by
  let H := buyerFullFleetSubgraph poolingWitnessTripSet poolingWitnessFeasTV
    poolingWitnessVehPlat 1 {(1 : Fin 2)}
  let prof := nycSimulationPricing.tripNetProfit
    poolingWitnessReqDist poolingWitnessVMT poolingWitnessSpeed
  have hfeas : IsFeasibleAssignment H poolingWitnessInitAssignment :=
    poolingWitnessInitAssignment_def ▸ isFeasibleAssignment_singleton (by simp [H])
      (fun r hr ↦ by rw [Finset.mem_singleton] at hr; subst hr; simp [H])
  have hval : assignmentProfit prof poolingWitnessInitAssignment = 701 / 1000 := by
    rw [poolingWitnessInitAssignment_def, assignmentProfit_singleton]
    exact nycWitness_dedicated_profit
  refine ⟨hfeas, hval, le_antisymm (maxAssignmentProfit_le_iff.mpr fun m hm ↦ ?_)
    (hval ▸ le_maxAssignmentProfit_of_isFeasibleAssignment hfeas _)⟩
  have hsub : m ⊆ poolingWitnessInitAssignment := fun p hp ↦ by
    have hadj := buyerFullFleetSubgraph_adj_trip_veh.mp (hm.adj_trip_veh hp)
    obtain ⟨r₀, hr₀⟩ := mem_poolingWitnessTripSet_iff.mp hadj.1
    have hT : p.1 = {1} := by
      ext r; simp only [Finset.mem_singleton]
      refine ⟨fun hr ↦ Set.mem_singleton_iff.mp (hadj.2.2.1 r hr), fun h ↦ ?_⟩
      subst h; exact (Set.mem_singleton_iff.mp (hadj.2.2.1 r₀ hr₀)) ▸ hr₀
    rw [poolingWitnessInitAssignment_def, Finset.mem_singleton]
    exact Prod.ext hT (Subsingleton.elim _ _)
  rw [poolingWitnessInitAssignment_def] at hsub
  rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
  · rw [assignmentProfit_empty]; norm_num
  · rw [← poolingWitnessInitAssignment_def, hval]

/-- `poolingWitnessPooledAssignment` is a full-service capacity-4 pooled assignment in buyer
platform `1`'s post-trade full-fleet subgraph achieving profit `8381 / 1000`. -/
theorem isFeasibleAssignment_poolingWitnessPooled :
    IsFullAssignment (buyerFullFleetSubgraph poolingWitnessTripSet poolingWitnessFeasTV
      poolingWitnessVehPlat 1 (insert (0 : Fin 2) {(1 : Fin 2)})) poolingWitnessPooledAssignment ∧
    8381 / 1000 ≤ maxAssignmentProfit (buyerFullFleetSubgraph poolingWitnessTripSet
      poolingWitnessFeasTV poolingWitnessVehPlat 1 (insert (0 : Fin 2) {(1 : Fin 2)}))
      (nycSimulationPricing.tripNetProfit poolingWitnessReqDist poolingWitnessVMT
        poolingWitnessSpeed) := by
  let H := buyerFullFleetSubgraph poolingWitnessTripSet poolingWitnessFeasTV
    poolingWitnessVehPlat 1 (insert (0 : Fin 2) {(1 : Fin 2)})
  let prof := nycSimulationPricing.tripNetProfit
    poolingWitnessReqDist poolingWitnessVMT poolingWitnessSpeed
  have hmem : ∀ r : Fin 2, r ∈ (insert (0 : Fin 2) {(1 : Fin 2)} : Set (Fin 2)) := by
    intro r; fin_cases r <;> simp
  have hfeas : IsFeasibleAssignment H poolingWitnessPooledAssignment :=
    poolingWitnessPooledAssignment_def ▸ isFeasibleAssignment_singleton (by simp [H, hmem])
      (fun r _ ↦ by simp [H, hmem])
  have hfull : IsFullAssignment H poolingWitnessPooledAssignment :=
    isFullAssignment_iff.mpr
      ⟨hfeas, fun _ ↦ ⟨(Finset.univ, 0), by simp [poolingWitnessPooledAssignment_def]⟩⟩
  have hval : assignmentProfit prof poolingWitnessPooledAssignment = 8381 / 1000 := by
    rw [poolingWitnessPooledAssignment_def, assignmentProfit_singleton]
    exact nycWitness_pooled_profit
  exact ⟨hfull, hval ▸ le_maxAssignmentProfit_of_isFeasibleAssignment hfeas _⟩

/-- Concrete 2-platform, 2-request, 1-vehicle separation witness on a capacity-4 shared mobility
market under `nycSimulationPricing` and `γ = 1 / 10`:
1. In the status-quo initial assignment `poolingWitnessInitAssignment`, seller platform `0` has
   unsatisfied request `0` and zero unmatched vehicles remain in the entire market;
2. Under central trading (`centralResidualSubgraph`) and unmatched-only evaluation, optimal
   residual profit is `0` (`unmatchedOnlyMarginalProfit = 0`) and request `0` cannot be traded;
3. Under bilateral trading (`buyerFullFleetSubgraph`), buyer platform `1` pools request `0` with
   its existing request `1` into a capacity-4 shared ride on vehicle `0`, yielding strictly positive
   marginal profit (`0 < bilateralMarginalProfit`), strictly increasing both platforms' net profits,
   and serving all customer requests (`unsatisfiedRequests = ∅`). -/
theorem strict_fullFleet_bilateral_advantage_witness :
    IsFeasibleAssignment (multiPlatformSubgraph poolingWitnessTripSet poolingWitnessFeasTV
      poolingWitnessReqPlat poolingWitnessVehPlat) poolingWitnessInitAssignment ∧
    unsatisfiedRequests poolingWitnessInitAssignment = {0} ∧
    unmatchedVehicles poolingWitnessInitAssignment = ∅ ∧
    maxCentralResidualProfit poolingWitnessTripSet poolingWitnessFeasTV poolingWitnessInitAssignment
      (nycSimulationPricing.tripNetProfit poolingWitnessReqDist poolingWitnessVMT
        poolingWitnessSpeed) = 0 ∧
    unmatchedOnlyMarginalProfit poolingWitnessTripSet poolingWitnessFeasTV poolingWitnessVehPlat
      (nycSimulationPricing.tripNetProfit poolingWitnessReqDist poolingWitnessVMT
        poolingWitnessSpeed) poolingWitnessInitAssignment 1 0 = 0 ∧
    0 < bilateralMarginalProfit poolingWitnessTripSet poolingWitnessFeasTV poolingWitnessVehPlat
      (nycSimulationPricing.tripNetProfit poolingWitnessReqDist poolingWitnessVMT
        poolingWitnessSpeed) {(1 : Fin 2)} 1 0 ∧
    0 < bilateralTradeTransfer poolingWitnessTripSet poolingWitnessFeasTV poolingWitnessVehPlat
      (nycSimulationPricing.tripNetProfit poolingWitnessReqDist poolingWitnessVMT
        poolingWitnessSpeed) poolingWitnessInfoRate {(1 : Fin 2)} 1 0 ∧
    0 < (1 - poolingWitnessInfoRate) * bilateralMarginalProfit poolingWitnessTripSet
      poolingWitnessFeasTV poolingWitnessVehPlat (nycSimulationPricing.tripNetProfit
        poolingWitnessReqDist poolingWitnessVMT poolingWitnessSpeed) {(1 : Fin 2)} 1 0 ∧
    unsatisfiedRequests poolingWitnessPooledAssignment = ∅ := by
  let prof := nycSimulationPricing.tripNetProfit
    poolingWitnessReqDist poolingWitnessVMT poolingWitnessSpeed
  obtain ⟨hfeas₀, hunsat₀, hunmatch₀⟩ := isFeasibleAssignment_poolingWitnessInit
  obtain ⟨_, _, hmaxInit⟩ := maxAssignmentProfit_poolingWitnessBuyerInit
  obtain ⟨hfullPool, hlePool⟩ := isFeasibleAssignment_poolingWitnessPooled
  have hplatUn : platformUnmatchedVehicles poolingWitnessVehPlat
      poolingWitnessInitAssignment 1 = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
      have h := (mem_platformUnmatchedVehicles_iff.mp hv).1
      rw [hunmatch₀] at h; exact Finset.notMem_empty _ h
  have hbm : (768 / 100 : ℝ) ≤ bilateralMarginalProfit poolingWitnessTripSet poolingWitnessFeasTV
      poolingWitnessVehPlat prof {(1 : Fin 2)} 1 0 := by
    rw [bilateralMarginalProfit_def, hmaxInit]; linarith
  have hpos : 0 < bilateralMarginalProfit poolingWitnessTripSet poolingWitnessFeasTV
      poolingWitnessVehPlat prof {(1 : Fin 2)} 1 0 := by linarith
  have hγ₀ : (0 : ℝ) < poolingWitnessInfoRate := by rw [poolingWitnessInfoRate_def]; norm_num
  have hγ₁ : poolingWitnessInfoRate < 1 := by rw [poolingWitnessInfoRate_def]; norm_num
  have hpareto := bilateral_trade_strict_pareto poolingWitnessTripSet poolingWitnessFeasTV
    poolingWitnessVehPlat prof hpos hγ₀ hγ₁
  have hunsatPool : unsatisfiedRequests poolingWitnessPooledAssignment = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun r hr ↦ by
      obtain ⟨p, hp, hrp⟩ := (isFullAssignment_iff.mp hfullPool).2 r
      exact mem_unsatisfiedRequests_iff.mp hr p hp hrp
  exact ⟨hfeas₀, hunsat₀, hunmatch₀,
    maxCentralResidualProfit_eq_zero_of_unmatched_empty _ _ _ _ hunmatch₀,
    unmatchedOnlyMarginalProfit_eq_zero_of_unmatched_empty prof 0 hplatUn,
    hpos, hpareto.1, hpareto.2.2.1, hunsatPool⟩

end Papers.arxiv_2204_03616
