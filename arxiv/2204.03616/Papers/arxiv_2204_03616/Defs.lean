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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Request-Trip-Vehicle Market Graphs, Feasible Assignments, and Platform Pricing

This module defines the request-trip-vehicle (RTV) shareability network, market-structure
subgraphs, integer trip-vehicle assignment feasibility, request/vehicle partitions, and platform
pricing and driver compensation schemes for multi-platform shared mobility markets under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2204_03616.RTVVertex`, `Papers.arxiv_2204_03616.defaultVehicleCapacity`,
  `Papers.arxiv_2204_03616.IsCapacityFeasibleTrip`, `Papers.arxiv_2204_03616.rtvGraph`.
* `Papers.arxiv_2204_03616.singlePlatformSubgraph`,
  `Papers.arxiv_2204_03616.multiPlatformSubgraph`,
  `Papers.arxiv_2204_03616.cooperativeSubgraph`,
  `Papers.arxiv_2204_03616.alliancePoolSubgraph`,
  `Papers.arxiv_2204_03616.tradingSubgraph`, `Papers.arxiv_2204_03616.marketplaceSubgraph`.
* `Papers.arxiv_2204_03616.IsFeasibleAssignment`, `Papers.arxiv_2204_03616.IsFullAssignment`,
  `Papers.arxiv_2204_03616.servedRequests`, `Papers.arxiv_2204_03616.unsatisfiedRequests`,
  `Papers.arxiv_2204_03616.matchedVehicles`, `Papers.arxiv_2204_03616.unmatchedVehicles`.
* `Papers.arxiv_2204_03616.PlatformPricing`, `Papers.arxiv_2204_03616.constSpeedTime`,
  `Papers.arxiv_2204_03616.nycSimulationPricing`.

## Source correspondence

`main.tex` (Guo, Qu, Zhang, Noursalehi, and Zhao,
`arXiv:2204.03616v2`): Sections 3.1--3.8 (Definition 1, Assumptions 2--4) and Section 5.1.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_03616

/-! ### 1. RTV vertices, capacity feasibility, and base RTV-graph -/

/-- Vertices of a request-trip-vehicle (RTV) shareability network: individual customer ride
requests, candidate trips (finite sets of requests), and available driver vehicles. -/
inductive RTVVertex (Req Veh : Type*)
  | /-- A customer ride request vertex. -/ req (r : Req)
  | /-- A candidate trip vertex representing a pooled or dedicated group of requests. -/
    trip (T : Finset Req)
  | /-- An available driver vehicle vertex. -/ veh (v : Veh)

/-- Standard homogeneous fleet passenger capacity of four riders per vehicle. -/
def defaultVehicleCapacity : ℕ := 4

theorem defaultVehicleCapacity_def : defaultVehicleCapacity = 4 := by
  unfold defaultVehicleCapacity; rfl
@[simp] theorem defaultVehicleCapacity_eq : defaultVehicleCapacity = 4 := by
  unfold defaultVehicleCapacity; rfl

/-- A candidate trip `T` is capacity-feasible for vehicle capacity `cap` when it serves at least
one customer request and at most `cap` customer requests. -/
def IsCapacityFeasibleTrip {Req : Type*} (cap : ℕ) (T : Finset Req) : Prop :=
  T.Nonempty ∧ T.card ≤ cap

theorem isCapacityFeasibleTrip_def {Req : Type*} (cap : ℕ) (T : Finset Req) :
    IsCapacityFeasibleTrip cap T = (T.Nonempty ∧ T.card ≤ cap) := by
  unfold IsCapacityFeasibleTrip; rfl
@[simp, grind =] theorem isCapacityFeasibleTrip_iff {Req : Type*} {cap : ℕ} {T : Finset Req} :
    IsCapacityFeasibleTrip cap T ↔ T.Nonempty ∧ T.card ≤ cap := Iff.rfl
/-- Monotonicity of `IsCapacityFeasibleTrip` in the vehicle capacity bound. -/
theorem IsCapacityFeasibleTrip.mono {Req : Type*} {cap₁ cap₂ : ℕ} {T : Finset Req}
    (h : IsCapacityFeasibleTrip cap₁ T) (hle : cap₁ ≤ cap₂) : IsCapacityFeasibleTrip cap₂ T :=
  ⟨h.1, h.2.trans hle⟩

/-- Base request-trip-vehicle simple graph `G_Q` for candidate trip collection `TSet` and
trip-vehicle compatibility relation `feasTV`. -/
def rtvGraph {Req Veh : Type*} (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) : SimpleGraph (RTVVertex Req Veh) where
  Adj u w := match u, w with
    | .req r, .trip T | .trip T, .req r => T ∈ TSet ∧ r ∈ T
    | .trip T, .veh v | .veh v, .trip T => T ∈ TSet ∧ feasTV T v
    | _, _ => False
  symm := ⟨by intro u w h; cases u <;> cases w <;> exact h⟩
  loopless := ⟨by intro u h; cases u <;> exact h⟩

section BaseGraphAPI
variable {Req Veh : Type*} {TSet : Set (Finset Req)} {feasTV : Finset Req → Veh → Prop}

@[simp, grind =] theorem rtvGraph_adj_req_trip {r : Req} {T : Finset Req} :
    (rtvGraph TSet feasTV).Adj (.req r) (.trip T) ↔ T ∈ TSet ∧ r ∈ T := Iff.rfl
@[simp, grind =] theorem rtvGraph_adj_trip_req {T : Finset Req} {r : Req} :
    (rtvGraph TSet feasTV).Adj (.trip T) (.req r) ↔ T ∈ TSet ∧ r ∈ T := Iff.rfl
@[simp, grind =] theorem rtvGraph_adj_trip_veh {T : Finset Req} {v : Veh} :
    (rtvGraph TSet feasTV).Adj (.trip T) (.veh v) ↔ T ∈ TSet ∧ feasTV T v := Iff.rfl
@[simp, grind =] theorem rtvGraph_adj_veh_trip {v : Veh} {T : Finset Req} :
    (rtvGraph TSet feasTV).Adj (.veh v) (.trip T) ↔ T ∈ TSet ∧ feasTV T v := Iff.rfl
@[simp] theorem not_rtvGraph_adj_req_req {r₁ r₂ : Req} :
    ¬ (rtvGraph TSet feasTV).Adj (.req r₁) (.req r₂) := not_false
@[simp] theorem not_rtvGraph_adj_req_veh {r : Req} {v : Veh} :
    ¬ (rtvGraph TSet feasTV).Adj (.req r) (.veh v) := not_false
@[simp] theorem not_rtvGraph_adj_veh_req {v : Veh} {r : Req} :
    ¬ (rtvGraph TSet feasTV).Adj (.veh v) (.req r) := not_false
@[simp] theorem not_rtvGraph_adj_trip_trip {T₁ T₂ : Finset Req} :
    ¬ (rtvGraph TSet feasTV).Adj (.trip T₁) (.trip T₂) := not_false
@[simp] theorem not_rtvGraph_adj_veh_veh {v₁ v₂ : Veh} :
    ¬ (rtvGraph TSet feasTV).Adj (.veh v₁) (.veh v₂) := not_false
@[simp] theorem not_subgraph_rtvGraph_adj_req_req (H : (rtvGraph TSet feasTV).Subgraph)
    {r₁ r₂ : Req} : ¬ H.Adj (.req r₁) (.req r₂) := fun h ↦ not_rtvGraph_adj_req_req (H.adj_sub h)
@[simp] theorem not_subgraph_rtvGraph_adj_req_veh (H : (rtvGraph TSet feasTV).Subgraph) {r : Req}
    {v : Veh} : ¬ H.Adj (.req r) (.veh v) := fun h ↦ not_rtvGraph_adj_req_veh (H.adj_sub h)
@[simp] theorem not_subgraph_rtvGraph_adj_veh_req (H : (rtvGraph TSet feasTV).Subgraph) {v : Veh}
    {r : Req} : ¬ H.Adj (.veh v) (.req r) := fun h ↦ not_rtvGraph_adj_veh_req (H.adj_sub h)
@[simp] theorem not_subgraph_rtvGraph_adj_trip_trip (H : (rtvGraph TSet feasTV).Subgraph)
    {T₁ T₂ : Finset Req} : ¬ H.Adj (.trip T₁) (.trip T₂) :=
  fun h ↦ not_rtvGraph_adj_trip_trip (H.adj_sub h)
@[simp] theorem not_subgraph_rtvGraph_adj_veh_veh (H : (rtvGraph TSet feasTV).Subgraph)
    {v₁ v₂ : Veh} : ¬ H.Adj (.veh v₁) (.veh v₂) := fun h ↦ not_rtvGraph_adj_veh_veh (H.adj_sub h)

private def mkRTVSubgraph (TSet : Set (Finset Req)) (feasTV : Finset Req → Veh → Prop)
    (reqPred : Req → Prop) (vehPred : Veh → Prop) (tripPred : Finset Req → Prop)
    (tvPred : Finset Req → Veh → Prop) (hReq : ∀ {r T}, r ∈ T → tripPred T → reqPred r)
    (hTV : ∀ {T v}, tvPred T v → tripPred T ∧ vehPred v) : (rtvGraph TSet feasTV).Subgraph where
  verts := {x | match x with
    | .req r => reqPred r | .veh v => vehPred v | .trip T => T ∈ TSet ∧ tripPred T}
  Adj u w := match u, w with
    | .req r, .trip T | .trip T, .req r => T ∈ TSet ∧ r ∈ T ∧ tripPred T
    | .trip T, .veh v | .veh v, .trip T => T ∈ TSet ∧ feasTV T v ∧ tvPred T v
    | _, _ => False
  adj_sub := by rintro (_ | _ | _) (_ | _ | _) h <;> first | exact h.elim | exact ⟨h.1, h.2.1⟩
  edge_vert := by
    rintro (_ | _ | _) (_ | _ | _) h <;> first
      | exact h.elim | exact hReq h.2.1 h.2.2 | exact ⟨h.1, h.2.2⟩
      | exact ⟨h.1, (hTV h.2.2).1⟩ | exact (hTV h.2.2).2
  symm := ⟨by intro u w h; cases u <;> cases w <;> exact h⟩

private lemma rtvSubgraph_le_iff {H₁ H₂ : (rtvGraph TSet feasTV).Subgraph} :
    H₁ ≤ H₂ ↔
      (∀ T, RTVVertex.trip T ∈ H₁.verts → RTVVertex.trip T ∈ H₂.verts) ∧
      (∀ r, RTVVertex.req r ∈ H₁.verts → RTVVertex.req r ∈ H₂.verts) ∧
      (∀ v, RTVVertex.veh v ∈ H₁.verts → RTVVertex.veh v ∈ H₂.verts) ∧
      (∀ r T, H₁.Adj (.req r) (.trip T) → H₂.Adj (.req r) (.trip T)) ∧
      (∀ T v, H₁.Adj (.trip T) (.veh v) → H₂.Adj (.trip T) (.veh v)) := by
  refine ⟨fun h ↦ ⟨fun _ ↦ (h.1 ·), fun _ ↦ (h.1 ·), fun _ ↦ (h.1 ·),
    fun _ _ ↦ (h.2 ·), fun _ _ ↦ (h.2 ·)⟩, fun ⟨hTrip, hReq, hVeh, hRT, hTV⟩ ↦ ⟨fun x hx ↦ ?_, ?_⟩⟩
  · cases x with | req r => exact hReq r hx | trip T => exact hTrip T hx | veh v => exact hVeh v hx
  · intro u w ha; cases u <;> cases w <;> first
      | exact (H₁.adj_sub ha).elim | exact hRT _ _ ha | exact H₂.adj_symm (hRT _ _ (H₁.adj_symm ha))
      | exact hTV _ _ ha | exact H₂.adj_symm (hTV _ _ (H₁.adj_symm ha))

private lemma rtvSubgraph_ext {H₁ H₂ : (rtvGraph TSet feasTV).Subgraph}
    (hTrip : ∀ T, RTVVertex.trip T ∈ H₁.verts ↔ RTVVertex.trip T ∈ H₂.verts)
    (hReq : ∀ r, RTVVertex.req r ∈ H₁.verts ↔ RTVVertex.req r ∈ H₂.verts)
    (hVeh : ∀ v, RTVVertex.veh v ∈ H₁.verts ↔ RTVVertex.veh v ∈ H₂.verts)
    (hRT : ∀ r T, H₁.Adj (.req r) (.trip T) ↔ H₂.Adj (.req r) (.trip T))
    (hTV : ∀ T v, H₁.Adj (.trip T) (.veh v) ↔ H₂.Adj (.trip T) (.veh v)) : H₁ = H₂ :=
  le_antisymm
    (rtvSubgraph_le_iff.mpr ⟨fun T ↦ (hTrip T).mp, fun r ↦ (hReq r).mp, fun v ↦ (hVeh v).mp,
      fun r T ↦ (hRT r T).mp, fun T v ↦ (hTV T v).mp⟩)
    (rtvSubgraph_le_iff.mpr ⟨fun T ↦ (hTrip T).mpr, fun r ↦ (hReq r).mpr, fun v ↦ (hVeh v).mpr,
      fun r T ↦ (hRT r T).mpr, fun T v ↦ (hTV T v).mpr⟩)
end BaseGraphAPI

/-! ### 2. Market-structure subgraphs -/

/-- Unsegmented single-platform RTV subgraph retaining all requests, all vehicles, all candidate
trips `T ∈ TSet`, and every edge of `rtvGraph TSet feasTV`. -/
def singlePlatformSubgraph {Req Veh : Type*} (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) : (rtvGraph TSet feasTV).Subgraph where
  verts := {x | match x with | .trip T => T ∈ TSet | _ => True}
  Adj := (rtvGraph TSet feasTV).Adj
  adj_sub := id
  edge_vert := by rintro (_ | _ | _) (_ | _ | _) h <;> first | trivial | exact h.1
  symm := (rtvGraph TSet feasTV).symm

section SinglePlatformAPI
variable {Req Veh : Type*} {TSet : Set (Finset Req)} {feasTV : Finset Req → Veh → Prop}

@[simp] theorem req_mem_singlePlatformSubgraph_verts {r : Req} :
    RTVVertex.req r ∈ (singlePlatformSubgraph TSet feasTV).verts := trivial
@[simp] theorem veh_mem_singlePlatformSubgraph_verts {v : Veh} :
    RTVVertex.veh v ∈ (singlePlatformSubgraph TSet feasTV).verts := trivial
@[simp, grind =] theorem trip_mem_singlePlatformSubgraph_verts {T : Finset Req} :
    RTVVertex.trip T ∈ (singlePlatformSubgraph TSet feasTV).verts ↔ T ∈ TSet := Iff.rfl
@[simp, grind =] theorem singlePlatformSubgraph_adj {u w : RTVVertex Req Veh} :
    (singlePlatformSubgraph TSet feasTV).Adj u w ↔ (rtvGraph TSet feasTV).Adj u w := Iff.rfl
/-- The adjacency relation of `singlePlatformSubgraph` equals `(rtvGraph TSet feasTV).Adj`. -/
theorem singlePlatformSubgraph_adj_eq :
    (singlePlatformSubgraph TSet feasTV).Adj = (rtvGraph TSet feasTV).Adj := by
  unfold singlePlatformSubgraph; rfl
/-- Every `singlePlatformSubgraph` is bounded above by `⊤`. -/
theorem singlePlatformSubgraph_le_top : singlePlatformSubgraph TSet feasTV ≤ ⊤ := le_top
end SinglePlatformAPI

/-- Segmented multi-platform RTV subgraph retaining only single-platform candidate trips and
intra-platform trip-vehicle matchings. -/
def multiPlatformSubgraph {Req Veh Plat : Type*} (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) (reqPlat : Req → Plat) (vehPlat : Veh → Plat) :
    (rtvGraph TSet feasTV).Subgraph :=
  mkRTVSubgraph TSet feasTV (fun _ ↦ True) (fun _ ↦ True)
    (fun T ↦ ∃ p : Plat, ∀ r ∈ T, reqPlat r = p)
    (fun T v ↦ (∃ p : Plat, ∀ r' ∈ T, reqPlat r' = p) ∧ ∀ r' ∈ T, reqPlat r' = vehPlat v)
    (fun _ _ ↦ trivial) (fun h ↦ ⟨h.1, trivial⟩)

/-- Cooperative RTV subgraph in which platforms in `alliance` pool their requests and vehicles into
a common shared pool while platforms outside `alliance` operate within their individual pools. -/
def cooperativeSubgraph {Req Veh Plat : Type*} (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) (reqPlat : Req → Plat) (vehPlat : Veh → Plat)
    (alliance : Set Plat) : (rtvGraph TSet feasTV).Subgraph :=
  mkRTVSubgraph TSet feasTV (fun _ ↦ True) (fun _ ↦ True)
    (fun T ↦ (∀ r ∈ T, reqPlat r ∈ alliance) ∨ ∃ p : Plat, ∀ r ∈ T, reqPlat r = p)
    (fun T v ↦ ((∀ r' ∈ T, reqPlat r' ∈ alliance) ∧ vehPlat v ∈ alliance) ∨
      ((∃ p : Plat, ∀ r' ∈ T, reqPlat r' = p) ∧ ∀ r' ∈ T, reqPlat r' = vehPlat v))
    (fun _ _ ↦ trivial) (fun h ↦ ⟨h.imp And.left And.left, trivial⟩)

/-- Restricted RTV subgraph induced on the shared pool of a coalition `S : Set Plat` alone. -/
def alliancePoolSubgraph {Req Veh Plat : Type*} (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) (reqPlat : Req → Plat) (vehPlat : Veh → Plat)
    (S : Set Plat) : (rtvGraph TSet feasTV).Subgraph :=
  mkRTVSubgraph TSet feasTV (fun r ↦ reqPlat r ∈ S) (fun v ↦ vehPlat v ∈ S)
    (fun T ↦ ∀ r ∈ T, reqPlat r ∈ S) (fun T v ↦ (∀ r' ∈ T, reqPlat r' ∈ S) ∧ vehPlat v ∈ S)
    (fun hr hT ↦ hT _ hr) id

/-- Trading RTV subgraph permitting customer requests from platform `p` to ride on platform `q`'s
trip and vehicle whenever `p = q ∨ canTrade p q`. -/
def tradingSubgraph {Req Veh Plat : Type*} (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) (reqPlat : Req → Plat) (vehPlat : Veh → Plat)
    (canTrade : Plat → Plat → Prop) : (rtvGraph TSet feasTV).Subgraph :=
  mkRTVSubgraph TSet feasTV (fun _ ↦ True) (fun _ ↦ True)
    (fun T ↦ ∃ q : Plat, ∀ r ∈ T, reqPlat r = q ∨ canTrade (reqPlat r) q)
    (fun T v ↦ ∀ r' ∈ T, reqPlat r' = vehPlat v ∨ canTrade (reqPlat r') (vehPlat v))
    (fun _ _ ↦ trivial) (fun h ↦ ⟨⟨_, h⟩, trivial⟩)

/-- Shared mobility marketplace RTV subgraph induced after a central auctioneer allocates customer
requests to winning platforms via `allocPlat : Req → Plat`. -/
def marketplaceSubgraph {Req Veh Plat : Type*} (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) (vehPlat : Veh → Plat) (allocPlat : Req → Plat) :
    (rtvGraph TSet feasTV).Subgraph :=
  multiPlatformSubgraph TSet feasTV allocPlat vehPlat

section MarketSubgraphAPI
variable {Req Veh Plat : Type*} {TSet : Set (Finset Req)} {feasTV : Finset Req → Veh → Prop}
  {reqPlat : Req → Plat} {vehPlat : Veh → Plat}

@[simp] theorem req_mem_multiPlatformSubgraph_verts {r : Req} :
    RTVVertex.req r ∈ (multiPlatformSubgraph TSet feasTV reqPlat vehPlat).verts := trivial
@[simp] theorem veh_mem_multiPlatformSubgraph_verts {v : Veh} :
    RTVVertex.veh v ∈ (multiPlatformSubgraph TSet feasTV reqPlat vehPlat).verts := trivial
@[simp, grind =] theorem trip_mem_multiPlatformSubgraph_verts {T : Finset Req} :
    RTVVertex.trip T ∈ (multiPlatformSubgraph TSet feasTV reqPlat vehPlat).verts ↔
      T ∈ TSet ∧ ∃ p : Plat, ∀ r ∈ T, reqPlat r = p := Iff.rfl
@[simp, grind =] theorem multiPlatformSubgraph_adj_req_trip {r : Req} {T : Finset Req} :
    (multiPlatformSubgraph TSet feasTV reqPlat vehPlat).Adj (.req r) (.trip T) ↔
      T ∈ TSet ∧ r ∈ T ∧ ∃ p : Plat, ∀ r' ∈ T, reqPlat r' = p := Iff.rfl
@[simp, grind =] theorem multiPlatformSubgraph_adj_trip_req {T : Finset Req} {r : Req} :
    (multiPlatformSubgraph TSet feasTV reqPlat vehPlat).Adj (.trip T) (.req r) ↔
      T ∈ TSet ∧ r ∈ T ∧ ∃ p : Plat, ∀ r' ∈ T, reqPlat r' = p := Iff.rfl
@[simp, grind =] theorem multiPlatformSubgraph_adj_trip_veh {T : Finset Req} {v : Veh} :
    (multiPlatformSubgraph TSet feasTV reqPlat vehPlat).Adj (.trip T) (.veh v) ↔
      T ∈ TSet ∧ feasTV T v ∧ (∃ p : Plat, ∀ r' ∈ T, reqPlat r' = p) ∧
        ∀ r' ∈ T, reqPlat r' = vehPlat v := Iff.rfl
@[simp, grind =] theorem multiPlatformSubgraph_adj_veh_trip {v : Veh} {T : Finset Req} :
    (multiPlatformSubgraph TSet feasTV reqPlat vehPlat).Adj (.veh v) (.trip T) ↔
      T ∈ TSet ∧ feasTV T v ∧ (∃ p : Plat, ∀ r' ∈ T, reqPlat r' = p) ∧
        ∀ r' ∈ T, reqPlat r' = vehPlat v := Iff.rfl
@[simp] theorem req_mem_cooperativeSubgraph_verts {alliance : Set Plat} {r : Req} :
    RTVVertex.req r ∈ (cooperativeSubgraph TSet feasTV reqPlat vehPlat alliance).verts := trivial
@[simp] theorem veh_mem_cooperativeSubgraph_verts {alliance : Set Plat} {v : Veh} :
    RTVVertex.veh v ∈ (cooperativeSubgraph TSet feasTV reqPlat vehPlat alliance).verts := trivial
@[simp, grind =] theorem trip_mem_cooperativeSubgraph_verts {alliance : Set Plat} {T : Finset Req} :
    RTVVertex.trip T ∈ (cooperativeSubgraph TSet feasTV reqPlat vehPlat alliance).verts ↔
      T ∈ TSet ∧ ((∀ r ∈ T, reqPlat r ∈ alliance) ∨ ∃ p : Plat, ∀ r ∈ T, reqPlat r = p) := Iff.rfl
@[simp, grind =] theorem cooperativeSubgraph_adj_req_trip {alliance : Set Plat} {r} {T} :
    (cooperativeSubgraph TSet feasTV reqPlat vehPlat alliance).Adj (.req r) (.trip T) ↔
      T ∈ TSet ∧ r ∈ T ∧
        ((∀ r' ∈ T, reqPlat r' ∈ alliance) ∨ ∃ p : Plat, ∀ r' ∈ T, reqPlat r' = p) := Iff.rfl
@[simp, grind =] theorem cooperativeSubgraph_adj_trip_req {alliance : Set Plat} {T} {r} :
    (cooperativeSubgraph TSet feasTV reqPlat vehPlat alliance).Adj (.trip T) (.req r) ↔
      T ∈ TSet ∧ r ∈ T ∧
        ((∀ r' ∈ T, reqPlat r' ∈ alliance) ∨ ∃ p : Plat, ∀ r' ∈ T, reqPlat r' = p) := Iff.rfl
@[simp, grind =] theorem cooperativeSubgraph_adj_trip_veh {alliance : Set Plat} {T} {v} :
    (cooperativeSubgraph TSet feasTV reqPlat vehPlat alliance).Adj (.trip T) (.veh v) ↔
      T ∈ TSet ∧ feasTV T v ∧
        (((∀ r' ∈ T, reqPlat r' ∈ alliance) ∧ vehPlat v ∈ alliance) ∨
          ((∃ p : Plat, ∀ r' ∈ T, reqPlat r' = p) ∧ ∀ r' ∈ T, reqPlat r' = vehPlat v)) := Iff.rfl
@[simp, grind =] theorem cooperativeSubgraph_adj_veh_trip {alliance : Set Plat} {v} {T} :
    (cooperativeSubgraph TSet feasTV reqPlat vehPlat alliance).Adj (.veh v) (.trip T) ↔
      T ∈ TSet ∧ feasTV T v ∧
        (((∀ r' ∈ T, reqPlat r' ∈ alliance) ∧ vehPlat v ∈ alliance) ∨
          ((∃ p : Plat, ∀ r' ∈ T, reqPlat r' = p) ∧ ∀ r' ∈ T, reqPlat r' = vehPlat v)) := Iff.rfl
/-- Every segmented multi-platform RTV subgraph is contained in any cooperative RTV subgraph. -/
theorem multiPlatformSubgraph_le_cooperativeSubgraph (alliance : Set Plat) :
    multiPlatformSubgraph TSet feasTV reqPlat vehPlat ≤
      cooperativeSubgraph TSet feasTV reqPlat vehPlat alliance :=
  rtvSubgraph_le_iff.mpr ⟨fun _ h ↦ ⟨h.1, Or.inr h.2⟩, fun _ _ ↦ trivial, fun _ _ ↦ trivial,
    fun _ _ h ↦ ⟨h.1, h.2.1, Or.inr h.2.2⟩, fun _ _ h ↦ ⟨h.1, h.2.1, Or.inr h.2.2⟩⟩
/-- Every cooperative RTV subgraph is contained in `singlePlatformSubgraph`. -/
theorem cooperativeSubgraph_le_singlePlatformSubgraph (alliance : Set Plat) :
    cooperativeSubgraph TSet feasTV reqPlat vehPlat alliance ≤ singlePlatformSubgraph TSet feasTV :=
  rtvSubgraph_le_iff.mpr ⟨fun _ h ↦ h.1, fun _ _ ↦ trivial, fun _ _ ↦ trivial,
    fun _ _ h ↦ ⟨h.1, h.2.1⟩, fun _ _ h ↦ ⟨h.1, h.2.1⟩⟩
/-- Segmented multi-platform RTV subgraph inclusion in `singlePlatformSubgraph`. -/
theorem multiPlatformSubgraph_le_singlePlatformSubgraph :
    multiPlatformSubgraph TSet feasTV reqPlat vehPlat ≤ singlePlatformSubgraph TSet feasTV :=
  (multiPlatformSubgraph_le_cooperativeSubgraph ∅).trans
    (cooperativeSubgraph_le_singlePlatformSubgraph ∅)
/-- Enlarging the cooperating platform alliance enlarges `cooperativeSubgraph`. -/
theorem cooperativeSubgraph_mono {alliance₁ alliance₂ : Set Plat} (h : alliance₁ ⊆ alliance₂) :
    cooperativeSubgraph TSet feasTV reqPlat vehPlat alliance₁ ≤
      cooperativeSubgraph TSet feasTV reqPlat vehPlat alliance₂ :=
  rtvSubgraph_le_iff.mpr
    ⟨fun _ hx ↦ ⟨hx.1, hx.2.imp_left fun hA r hr ↦ h (hA r hr)⟩,
     fun _ _ ↦ trivial, fun _ _ ↦ trivial,
     fun _ _ ha ↦ ⟨ha.1, ha.2.1, ha.2.2.imp_left fun hA r hr ↦ h (hA r hr)⟩,
     fun _ _ ha ↦ ⟨ha.1, ha.2.1, ha.2.2.imp_left fun ⟨hA, hv⟩ ↦ ⟨fun r hr ↦ h (hA r hr), h hv⟩⟩⟩
/-- Over a nonempty platform set, an empty alliance coincides with `multiPlatformSubgraph`. -/
@[simp] theorem cooperativeSubgraph_empty [Nonempty Plat] :
    cooperativeSubgraph TSet feasTV reqPlat vehPlat ∅ =
      multiPlatformSubgraph TSet feasTV reqPlat vehPlat := by
  obtain ⟨p₀⟩ := ‹Nonempty Plat›
  refine rtvSubgraph_ext (fun T ↦ ?_) (by simp) (by simp) (fun r T ↦ ?_) (by simp)
  · simp only [trip_mem_cooperativeSubgraph_verts, Set.mem_empty_iff_false,
      trip_mem_multiPlatformSubgraph_verts]
    exact ⟨fun ⟨hT, h⟩ ↦ ⟨hT, h.elim (fun hE ↦ ⟨p₀, fun r hr ↦ (hE r hr).elim⟩) id⟩,
      fun ⟨hT, hp⟩ ↦ ⟨hT, Or.inr hp⟩⟩
  · simp only [cooperativeSubgraph_adj_req_trip, Set.mem_empty_iff_false,
      multiPlatformSubgraph_adj_req_trip]
    exact ⟨fun ⟨hT, hr, h⟩ ↦ ⟨hT, hr, h.elim (fun hE ↦ (hE r hr).elim) id⟩,
      fun ⟨hT, hr, hp⟩ ↦ ⟨hT, hr, Or.inr hp⟩⟩
/-- For the grand coalition `Set.univ`, `cooperativeSubgraph` equals `singlePlatformSubgraph`. -/
@[simp] theorem cooperativeSubgraph_univ :
    cooperativeSubgraph TSet feasTV reqPlat vehPlat Set.univ = singlePlatformSubgraph TSet feasTV :=
  rtvSubgraph_ext (by simp) (by simp) (by simp) (by simp) (by simp)
@[simp, grind =] theorem req_mem_alliancePoolSubgraph_verts {S : Set Plat} {r : Req} :
    RTVVertex.req r ∈ (alliancePoolSubgraph TSet feasTV reqPlat vehPlat S).verts ↔
      reqPlat r ∈ S := Iff.rfl
@[simp, grind =] theorem veh_mem_alliancePoolSubgraph_verts {S : Set Plat} {v : Veh} :
    RTVVertex.veh v ∈ (alliancePoolSubgraph TSet feasTV reqPlat vehPlat S).verts ↔
      vehPlat v ∈ S := Iff.rfl
@[simp, grind =] theorem trip_mem_alliancePoolSubgraph_verts {S : Set Plat} {T : Finset Req} :
    RTVVertex.trip T ∈ (alliancePoolSubgraph TSet feasTV reqPlat vehPlat S).verts ↔
      T ∈ TSet ∧ ∀ r ∈ T, reqPlat r ∈ S := Iff.rfl
@[simp, grind =] theorem alliancePoolSubgraph_adj_req_trip {S : Set Plat} {r} {T} :
    (alliancePoolSubgraph TSet feasTV reqPlat vehPlat S).Adj (.req r) (.trip T) ↔
      T ∈ TSet ∧ r ∈ T ∧ ∀ r' ∈ T, reqPlat r' ∈ S := Iff.rfl
@[simp, grind =] theorem alliancePoolSubgraph_adj_trip_req {S : Set Plat} {T} {r} :
    (alliancePoolSubgraph TSet feasTV reqPlat vehPlat S).Adj (.trip T) (.req r) ↔
      T ∈ TSet ∧ r ∈ T ∧ ∀ r' ∈ T, reqPlat r' ∈ S := Iff.rfl
@[simp, grind =] theorem alliancePoolSubgraph_adj_trip_veh {S : Set Plat} {T} {v} :
    (alliancePoolSubgraph TSet feasTV reqPlat vehPlat S).Adj (.trip T) (.veh v) ↔
      T ∈ TSet ∧ feasTV T v ∧ (∀ r' ∈ T, reqPlat r' ∈ S) ∧ vehPlat v ∈ S := Iff.rfl
@[simp, grind =] theorem alliancePoolSubgraph_adj_veh_trip {S : Set Plat} {v} {T} :
    (alliancePoolSubgraph TSet feasTV reqPlat vehPlat S).Adj (.veh v) (.trip T) ↔
      T ∈ TSet ∧ feasTV T v ∧ (∀ r' ∈ T, reqPlat r' ∈ S) ∧ vehPlat v ∈ S := Iff.rfl
/-- Monotonicity of `alliancePoolSubgraph` with respect to coalition inclusion. -/
theorem alliancePoolSubgraph_mono {S₁ S₂ : Set Plat} (h : S₁ ⊆ S₂) :
    alliancePoolSubgraph TSet feasTV reqPlat vehPlat S₁ ≤
      alliancePoolSubgraph TSet feasTV reqPlat vehPlat S₂ :=
  rtvSubgraph_le_iff.mpr
    ⟨fun _ hx ↦ ⟨hx.1, fun r hr ↦ h (hx.2 r hr)⟩, fun _ hx ↦ h hx, fun _ hx ↦ h hx,
     fun _ _ ha ↦ ⟨ha.1, ha.2.1, fun r hr ↦ h (ha.2.2 r hr)⟩,
     fun _ _ ha ↦ ⟨ha.1, ha.2.1, fun r hr ↦ h (ha.2.2.1 r hr), h ha.2.2.2⟩⟩
/-- The coalition pool subgraph of `S` is contained in `cooperativeSubgraph ... S`. -/
theorem alliancePoolSubgraph_le_cooperativeSubgraph (S : Set Plat) :
    alliancePoolSubgraph TSet feasTV reqPlat vehPlat S ≤
      cooperativeSubgraph TSet feasTV reqPlat vehPlat S :=
  rtvSubgraph_le_iff.mpr ⟨fun _ hx ↦ ⟨hx.1, Or.inl hx.2⟩, fun _ _ ↦ trivial, fun _ _ ↦ trivial,
    fun _ _ ha ↦ ⟨ha.1, ha.2.1, Or.inl ha.2.2⟩, fun _ _ ha ↦ ⟨ha.1, ha.2.1, Or.inl ha.2.2⟩⟩
/-- Every coalition pool subgraph is contained in `singlePlatformSubgraph`. -/
theorem alliancePoolSubgraph_le_singlePlatformSubgraph (S : Set Plat) :
    alliancePoolSubgraph TSet feasTV reqPlat vehPlat S ≤ singlePlatformSubgraph TSet feasTV :=
  (alliancePoolSubgraph_le_cooperativeSubgraph S).trans
    (cooperativeSubgraph_le_singlePlatformSubgraph S)
/-- A singleton platform pool subgraph `{p}` is contained in `multiPlatformSubgraph`. -/
theorem alliancePoolSubgraph_singleton_le_multiPlatformSubgraph (p : Plat) :
    alliancePoolSubgraph TSet feasTV reqPlat vehPlat {p} ≤
      multiPlatformSubgraph TSet feasTV reqPlat vehPlat :=
  rtvSubgraph_le_iff.mpr ⟨fun _ hx ↦ ⟨hx.1, p, hx.2⟩, fun _ _ ↦ trivial, fun _ _ ↦ trivial,
    fun _ _ ha ↦ ⟨ha.1, ha.2.1, p, ha.2.2⟩,
    fun _ _ ha ↦ ⟨ha.1, ha.2.1, ⟨p, ha.2.2.1⟩, fun r hr ↦ (ha.2.2.1 r hr).trans ha.2.2.2.symm⟩⟩
/-- For `Set.univ`, `alliancePoolSubgraph` equals `singlePlatformSubgraph`. -/
@[simp] theorem alliancePoolSubgraph_univ :
    alliancePoolSubgraph TSet feasTV reqPlat vehPlat Set.univ =
      singlePlatformSubgraph TSet feasTV :=
  rtvSubgraph_ext (by simp) (by simp) (by simp) (by simp) (by simp)
@[simp] theorem req_mem_tradingSubgraph_verts {canTrade : Plat → Plat → Prop} {r : Req} :
    RTVVertex.req r ∈ (tradingSubgraph TSet feasTV reqPlat vehPlat canTrade).verts := trivial
@[simp] theorem veh_mem_tradingSubgraph_verts {canTrade : Plat → Plat → Prop} {v : Veh} :
    RTVVertex.veh v ∈ (tradingSubgraph TSet feasTV reqPlat vehPlat canTrade).verts := trivial
@[simp, grind =] theorem trip_mem_tradingSubgraph_verts {canTrade : Plat → Plat → Prop} {T} :
    RTVVertex.trip T ∈ (tradingSubgraph TSet feasTV reqPlat vehPlat canTrade).verts ↔
      T ∈ TSet ∧ ∃ q : Plat, ∀ r ∈ T, reqPlat r = q ∨ canTrade (reqPlat r) q := Iff.rfl
@[simp, grind =] theorem tradingSubgraph_adj_req_trip {canTrade : Plat → Plat → Prop} {r} {T} :
    (tradingSubgraph TSet feasTV reqPlat vehPlat canTrade).Adj (.req r) (.trip T) ↔
      T ∈ TSet ∧ r ∈ T ∧ ∃ q : Plat, ∀ r' ∈ T, reqPlat r' = q ∨ canTrade (reqPlat r') q := Iff.rfl
@[simp, grind =] theorem tradingSubgraph_adj_trip_req {canTrade : Plat → Plat → Prop} {T} {r} :
    (tradingSubgraph TSet feasTV reqPlat vehPlat canTrade).Adj (.trip T) (.req r) ↔
      T ∈ TSet ∧ r ∈ T ∧ ∃ q : Plat, ∀ r' ∈ T, reqPlat r' = q ∨ canTrade (reqPlat r') q := Iff.rfl
@[simp, grind =] theorem tradingSubgraph_adj_trip_veh {canTrade : Plat → Plat → Prop} {T} {v} :
    (tradingSubgraph TSet feasTV reqPlat vehPlat canTrade).Adj (.trip T) (.veh v) ↔
      T ∈ TSet ∧ feasTV T v ∧
        ∀ r' ∈ T, reqPlat r' = vehPlat v ∨ canTrade (reqPlat r') (vehPlat v) := Iff.rfl
@[simp, grind =] theorem tradingSubgraph_adj_veh_trip {canTrade : Plat → Plat → Prop} {v} {T} :
    (tradingSubgraph TSet feasTV reqPlat vehPlat canTrade).Adj (.veh v) (.trip T) ↔
      T ∈ TSet ∧ feasTV T v ∧
        ∀ r' ∈ T, reqPlat r' = vehPlat v ∨ canTrade (reqPlat r') (vehPlat v) := Iff.rfl
/-- Allowing cross-platform trading relaxes `multiPlatformSubgraph`. -/
theorem multiPlatformSubgraph_le_tradingSubgraph (canTrade : Plat → Plat → Prop) :
    multiPlatformSubgraph TSet feasTV reqPlat vehPlat ≤
      tradingSubgraph TSet feasTV reqPlat vehPlat canTrade :=
  rtvSubgraph_le_iff.mpr
    ⟨fun _ hx ↦ ⟨hx.1, hx.2.imp fun _ hp r hr ↦ Or.inl (hp r hr)⟩,
     fun _ _ ↦ trivial, fun _ _ ↦ trivial,
     fun _ _ ha ↦ ⟨ha.1, ha.2.1, ha.2.2.imp fun _ hp r hr ↦ Or.inl (hp r hr)⟩,
     fun _ _ ha ↦ ⟨ha.1, ha.2.1, fun r hr ↦ Or.inl (ha.2.2.2 r hr)⟩⟩
/-- Every trading RTV subgraph is contained in `singlePlatformSubgraph`. -/
theorem tradingSubgraph_le_singlePlatformSubgraph (canTrade : Plat → Plat → Prop) :
    tradingSubgraph TSet feasTV reqPlat vehPlat canTrade ≤ singlePlatformSubgraph TSet feasTV :=
  rtvSubgraph_le_iff.mpr ⟨fun _ hx ↦ hx.1, fun _ _ ↦ trivial, fun _ _ ↦ trivial,
    fun _ _ ha ↦ ⟨ha.1, ha.2.1⟩, fun _ _ ha ↦ ⟨ha.1, ha.2.1⟩⟩
/-- Monotonicity of `tradingSubgraph` with respect to the platform trading relation. -/
theorem tradingSubgraph_mono {canTrade₁ canTrade₂ : Plat → Plat → Prop}
    (h : ∀ p q, canTrade₁ p q → canTrade₂ p q) :
    tradingSubgraph TSet feasTV reqPlat vehPlat canTrade₁ ≤
      tradingSubgraph TSet feasTV reqPlat vehPlat canTrade₂ :=
  rtvSubgraph_le_iff.mpr
    ⟨fun _ hx ↦ ⟨hx.1, hx.2.imp fun _ hq r hr ↦ (hq r hr).imp_right (h _ _)⟩,
     fun _ _ ↦ trivial, fun _ _ ↦ trivial,
     fun _ _ ha ↦ ⟨ha.1, ha.2.1, ha.2.2.imp fun _ hq r hr ↦ (hq r hr).imp_right (h _ _)⟩,
     fun _ _ ha ↦ ⟨ha.1, ha.2.1, fun r hr ↦ (ha.2.2 r hr).imp_right (h _ _)⟩⟩
/-- With zero trading permitted, `tradingSubgraph` reduces to `multiPlatformSubgraph`. -/
@[simp] theorem tradingSubgraph_bot :
    tradingSubgraph TSet feasTV reqPlat vehPlat (fun _ _ ↦ False) =
      multiPlatformSubgraph TSet feasTV reqPlat vehPlat := by
  refine rtvSubgraph_ext (by simp) (by simp) (by simp) (by simp) fun T v ↦ ?_
  simp only [tradingSubgraph_adj_trip_veh, or_false, multiPlatformSubgraph_adj_trip_veh]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, ⟨vehPlat v, h3⟩, h3⟩, fun ⟨h1, h2, _, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
/-- With unrestricted trading over nonempty `Plat`, `tradingSubgraph` equals
`singlePlatformSubgraph`. -/
@[simp] theorem tradingSubgraph_top [Nonempty Plat] :
    tradingSubgraph TSet feasTV reqPlat vehPlat (fun _ _ ↦ True) =
      singlePlatformSubgraph TSet feasTV := by
  have hex : ∃ _ : Plat, True := ⟨Classical.arbitrary Plat, trivial⟩
  exact rtvSubgraph_ext (by simp [hex]) (by simp) (by simp) (by simp [hex]) (by simp)
theorem marketplaceSubgraph_def (allocPlat : Req → Plat) :
    marketplaceSubgraph TSet feasTV vehPlat allocPlat =
      multiPlatformSubgraph TSet feasTV allocPlat vehPlat := by unfold marketplaceSubgraph; rfl
/-- Every post-auction `marketplaceSubgraph` is contained in `singlePlatformSubgraph`. -/
theorem marketplaceSubgraph_le_singlePlatformSubgraph (allocPlat : Req → Plat) :
    marketplaceSubgraph TSet feasTV vehPlat allocPlat ≤ singlePlatformSubgraph TSet feasTV :=
  multiPlatformSubgraph_le_singlePlatformSubgraph
end MarketSubgraphAPI

/-! ### 3. Integer RTV assignments and request/vehicle partitions -/

/-- A binary trip-vehicle assignment `m : Finset (Finset Req × Veh)` is feasible in an RTV
subgraph `H` when every assigned `(T, v) ∈ m` has its trip-vehicle edge and all request-trip edges
present in `H`, each vehicle serves at most one assigned trip, and each customer request belongs to
at most one assigned trip. -/
def IsFeasibleAssignment {Req Veh : Type*} {G : SimpleGraph (RTVVertex Req Veh)}
    (H : G.Subgraph) (m : Finset (Finset Req × Veh)) : Prop :=
  (∀ p ∈ m, H.Adj (.trip p.1) (.veh p.2)) ∧ (∀ p ∈ m, ∀ r ∈ p.1, H.Adj (.req r) (.trip p.1)) ∧
  (∀ p₁ ∈ m, ∀ p₂ ∈ m, p₁.2 = p₂.2 → p₁ = p₂) ∧
  (∀ p₁ ∈ m, ∀ p₂ ∈ m, ∀ r, r ∈ p₁.1 → r ∈ p₂.1 → p₁ = p₂)
/-- A full-service assignment in `H` is a feasible assignment that serves every customer request. -/
def IsFullAssignment {Req Veh : Type*} {G : SimpleGraph (RTVVertex Req Veh)}
    (H : G.Subgraph) (m : Finset (Finset Req × Veh)) : Prop :=
  IsFeasibleAssignment H m ∧ ∀ r : Req, ∃ p ∈ m, r ∈ p.1

section FeasibleAssignmentAPI
variable {Req Veh : Type*} {G : SimpleGraph (RTVVertex Req Veh)}

theorem isFeasibleAssignment_def (H : G.Subgraph) (m : Finset (Finset Req × Veh)) :
    IsFeasibleAssignment H m ↔
      (∀ p ∈ m, H.Adj (.trip p.1) (.veh p.2)) ∧ (∀ p ∈ m, ∀ r ∈ p.1, H.Adj (.req r) (.trip p.1)) ∧
      (∀ p₁ ∈ m, ∀ p₂ ∈ m, p₁.2 = p₂.2 → p₁ = p₂) ∧
      (∀ p₁ ∈ m, ∀ p₂ ∈ m, ∀ r, r ∈ p₁.1 → r ∈ p₂.1 → p₁ = p₂) := Iff.rfl
/-- Trip-vehicle adjacency projection for a feasible assignment. -/
theorem IsFeasibleAssignment.adj_trip_veh {H : G.Subgraph} {m : Finset (Finset Req × Veh)}
    (hm : IsFeasibleAssignment H m) {p : Finset Req × Veh} (hp : p ∈ m) :
    H.Adj (.trip p.1) (.veh p.2) := hm.1 p hp
/-- Request-trip adjacency projection for a feasible assignment. -/
theorem IsFeasibleAssignment.adj_req_trip {H : G.Subgraph} {m : Finset (Finset Req × Veh)}
    (hm : IsFeasibleAssignment H m) {p : Finset Req × Veh} (hp : p ∈ m) {r : Req} (hr : r ∈ p.1) :
    H.Adj (.req r) (.trip p.1) := hm.2.1 p hp r hr
/-- At-most-one-trip-per-vehicle uniqueness for a feasible assignment. -/
theorem IsFeasibleAssignment.eq_of_veh_eq {H : G.Subgraph} {m : Finset (Finset Req × Veh)}
    (hm : IsFeasibleAssignment H m) {p₁ p₂ : Finset Req × Veh} (hp₁ : p₁ ∈ m) (hp₂ : p₂ ∈ m)
    (hveh : p₁.2 = p₂.2) : p₁ = p₂ := hm.2.2.1 p₁ hp₁ p₂ hp₂ hveh
/-- At-most-one-trip-per-request uniqueness for a feasible assignment. -/
theorem IsFeasibleAssignment.eq_of_mem_req {H : G.Subgraph} {m : Finset (Finset Req × Veh)}
    (hm : IsFeasibleAssignment H m) {p₁ p₂ : Finset Req × Veh} (hp₁ : p₁ ∈ m) (hp₂ : p₂ ∈ m)
    {r : Req} (hr₁ : r ∈ p₁.1) (hr₂ : r ∈ p₂.1) : p₁ = p₂ := hm.2.2.2 p₁ hp₁ p₂ hp₂ r hr₁ hr₂
@[simp] theorem isFeasibleAssignment_empty (H : G.Subgraph) :
    IsFeasibleAssignment H (∅ : Finset (Finset Req × Veh)) := ⟨by simp, by simp, by simp, by simp⟩
/-- Enlarging the RTV subgraph preserves assignment feasibility. -/
theorem IsFeasibleAssignment.mono {H₁ H₂ : G.Subgraph} {m : Finset (Finset Req × Veh)}
    (hH : H₁ ≤ H₂) (hm : IsFeasibleAssignment H₁ m) : IsFeasibleAssignment H₂ m :=
  ⟨fun p hp ↦ hH.2 (hm.1 p hp), fun p hp r hr ↦ hH.2 (hm.2.1 p hp r hr), hm.2.2.1, hm.2.2.2⟩
/-- Two assignments using disjoint vehicles are disjoint as finite sets of trip-vehicle pairs. -/
theorem disjoint_of_veh_ne {m₁ m₂ : Finset (Finset Req × Veh)}
    (hveh : ∀ p₁ ∈ m₁, ∀ p₂ ∈ m₂, p₁.2 ≠ p₂.2) : Disjoint m₁ m₂ :=
  Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hveh p hp₁ p hp₂ rfl
/-- Disjoint union (`Finset.disjUnion`) of two assignments feasible in subgraphs `H₁, H₂ ≤ H` that
use disjoint vehicles and cover disjoint requests is feasible in `H`. -/
theorem IsFeasibleAssignment.disjUnion {H₁ H₂ H : G.Subgraph} {m₁ m₂ : Finset (Finset Req × Veh)}
    (hm₁ : IsFeasibleAssignment H₁ m₁) (hm₂ : IsFeasibleAssignment H₂ m₂)
    (hH₁ : H₁ ≤ H) (hH₂ : H₂ ≤ H) (hveh : ∀ p₁ ∈ m₁, ∀ p₂ ∈ m₂, p₁.2 ≠ p₂.2)
    (hreq : ∀ p₁ ∈ m₁, ∀ p₂ ∈ m₂, Disjoint p₁.1 p₂.1)
    (hdisj : Disjoint m₁ m₂ := disjoint_of_veh_ne hveh) :
    IsFeasibleAssignment H (m₁.disjUnion m₂ hdisj) := by
  have hm₁' := hm₁.mono hH₁; have hm₂' := hm₂.mono hH₂
  refine ⟨fun p hp ↦ (Finset.mem_disjUnion.mp hp).elim (hm₁'.1 p) (hm₂'.1 p),
    fun p hp r hr ↦ (Finset.mem_disjUnion.mp hp).elim (hm₁'.2.1 p · r hr) (hm₂'.2.1 p · r hr),
    fun p₁ hp₁ p₂ hp₂ heq ↦ ?_, fun p₁ hp₁ p₂ hp₂ r hr₁ hr₂ ↦ ?_⟩
  · rcases Finset.mem_disjUnion.mp hp₁ with h₁ | h₁ <;>
      rcases Finset.mem_disjUnion.mp hp₂ with h₂ | h₂ <;> first
      | exact hm₁'.2.2.1 p₁ h₁ p₂ h₂ heq | exact hm₂'.2.2.1 p₁ h₁ p₂ h₂ heq
      | exact (hveh p₁ h₁ p₂ h₂ heq).elim | exact (hveh p₂ h₂ p₁ h₁ heq.symm).elim
  · rcases Finset.mem_disjUnion.mp hp₁ with h₁ | h₁ <;>
      rcases Finset.mem_disjUnion.mp hp₂ with h₂ | h₂ <;> first
      | exact hm₁'.2.2.2 p₁ h₁ p₂ h₂ r hr₁ hr₂ | exact hm₂'.2.2.2 p₁ h₁ p₂ h₂ r hr₁ hr₂
      | exact (Finset.disjoint_left.mp (hreq p₁ h₁ p₂ h₂) hr₁ hr₂).elim
      | exact (Finset.disjoint_left.mp (hreq p₂ h₂ p₁ h₁) hr₂ hr₁).elim
/-- Union `m₁ ∪ m₂` of two assignments feasible in subgraphs `H₁, H₂ ≤ H` that use disjoint
vehicles and cover disjoint requests is feasible in `H`. -/
theorem IsFeasibleAssignment.union [DecidableEq Req] [DecidableEq Veh]
    {H₁ H₂ H : G.Subgraph} {m₁ m₂ : Finset (Finset Req × Veh)}
    (hm₁ : IsFeasibleAssignment H₁ m₁) (hm₂ : IsFeasibleAssignment H₂ m₂)
    (hH₁ : H₁ ≤ H) (hH₂ : H₂ ≤ H) (hveh : ∀ p₁ ∈ m₁, ∀ p₂ ∈ m₂, p₁.2 ≠ p₂.2)
    (hreq : ∀ p₁ ∈ m₁, ∀ p₂ ∈ m₂, Disjoint p₁.1 p₂.1) :
    IsFeasibleAssignment H (m₁ ∪ m₂) :=
  Finset.disjUnion_eq_union m₁ m₂ (disjoint_of_veh_ne hveh) ▸
    hm₁.disjUnion hm₂ hH₁ hH₂ hveh hreq
theorem isFullAssignment_def (H : G.Subgraph) (m : Finset (Finset Req × Veh)) :
    IsFullAssignment H m = (IsFeasibleAssignment H m ∧ ∀ r : Req, ∃ p ∈ m, r ∈ p.1) := by
  unfold IsFullAssignment; rfl
@[simp, grind =] theorem isFullAssignment_iff {H : G.Subgraph} {m : Finset (Finset Req × Veh)} :
    IsFullAssignment H m ↔ IsFeasibleAssignment H m ∧ ∀ r : Req, ∃ p ∈ m, r ∈ p.1 := Iff.rfl
/-- Feasibility projection for a full-service assignment. -/
theorem IsFullAssignment.isFeasibleAssignment {H : G.Subgraph} {m : Finset (Finset Req × Veh)}
    (hm : IsFullAssignment H m) : IsFeasibleAssignment H m := hm.1
/-- Request-coverage projection for a full-service assignment. -/
theorem IsFullAssignment.exists_mem {H : G.Subgraph} {m : Finset (Finset Req × Veh)}
    (hm : IsFullAssignment H m) (r : Req) : ∃ p ∈ m, r ∈ p.1 := hm.2 r
/-- Enlarging the RTV subgraph preserves full-service assignment feasibility. -/
theorem IsFullAssignment.mono {H₁ H₂ : G.Subgraph} {m : Finset (Finset Req × Veh)}
    (hH : H₁ ≤ H₂) (hm : IsFullAssignment H₁ m) : IsFullAssignment H₂ m := ⟨hm.1.mono hH, hm.2⟩
end FeasibleAssignmentAPI

@[simp] theorem isFeasibleAssignment_alliancePoolSubgraph_empty_iff {Req Veh Plat : Type*}
    {TSet : Set (Finset Req)} {feasTV : Finset Req → Veh → Prop}
    {reqPlat : Req → Plat} {vehPlat : Veh → Plat} {m : Finset (Finset Req × Veh)} :
    IsFeasibleAssignment (alliancePoolSubgraph TSet feasTV reqPlat vehPlat ∅) m ↔ m = ∅ :=
  ⟨fun hm ↦ Finset.eq_empty_iff_forall_notMem.mpr fun _ hp ↦
    (alliancePoolSubgraph_adj_trip_veh.mp (hm.adj_trip_veh hp)).2.2.2,
   fun h ↦ h ▸ isFeasibleAssignment_empty _⟩

/-- Finite set of customer requests served by at least one trip in assignment `m`. -/
noncomputable def servedRequests {Req Veh : Type*}
    (m : Finset (Finset Req × Veh)) : Finset Req := by classical exact m.biUnion Prod.fst
/-- Finite set of unsatisfied customer requests not covered by any trip in assignment `m`. -/
noncomputable def unsatisfiedRequests {Req Veh : Type*} [Fintype Req]
    (m : Finset (Finset Req × Veh)) : Finset Req := by
  classical exact Finset.univ \ servedRequests m
/-- Finite set of vehicles matched to a trip in assignment `m`. -/
noncomputable def matchedVehicles {Req Veh : Type*}
    (m : Finset (Finset Req × Veh)) : Finset Veh := by classical exact m.image Prod.snd
/-- Finite set of available vehicles left unmatched by assignment `m`. -/
noncomputable def unmatchedVehicles {Req Veh : Type*} [Fintype Veh]
    (m : Finset (Finset Req × Veh)) : Finset Veh := by
  classical exact Finset.univ \ matchedVehicles m

section PartitionAPI
variable {Req Veh : Type*}

@[simp, grind =] theorem mem_servedRequests_iff {m : Finset (Finset Req × Veh)} {r : Req} :
    r ∈ servedRequests m ↔ ∃ p ∈ m, r ∈ p.1 := by classical simp [servedRequests]
theorem servedRequests_def [DecidableEq Req] (m : Finset (Finset Req × Veh)) :
    servedRequests m = m.biUnion Prod.fst := by ext r; simp
@[simp] theorem servedRequests_empty :
    servedRequests (∅ : Finset (Finset Req × Veh)) = ∅ := by ext r; simp
@[simp, grind =] theorem mem_unsatisfiedRequests_iff [Fintype Req]
    {m : Finset (Finset Req × Veh)} {r : Req} :
    r ∈ unsatisfiedRequests m ↔ ∀ p ∈ m, r ∉ p.1 := by
  classical simp only [unsatisfiedRequests, Finset.mem_sdiff, Finset.mem_univ,
    mem_servedRequests_iff, true_and, not_exists, not_and]
theorem unsatisfiedRequests_def [Fintype Req] [DecidableEq Req] (m : Finset (Finset Req × Veh)) :
    unsatisfiedRequests m = Finset.univ \ servedRequests m := by ext r; simp
@[simp] theorem unsatisfiedRequests_empty [Fintype Req] :
    unsatisfiedRequests (∅ : Finset (Finset Req × Veh)) = Finset.univ := by ext r; simp
private lemma mem_unsatisfied_iff_notMem [Fintype Req] {m : Finset (Finset Req × Veh)} {r : Req} :
    r ∈ unsatisfiedRequests m ↔ r ∉ servedRequests m := by
  classical simp only [unsatisfiedRequests, Finset.mem_sdiff, Finset.mem_univ, true_and]
/-- `servedRequests m` and `unsatisfiedRequests m` are disjoint. -/
theorem disjoint_servedRequests_unsatisfiedRequests [Fintype Req]
    (m : Finset (Finset Req × Veh)) : Disjoint (servedRequests m) (unsatisfiedRequests m) :=
  Finset.disjoint_left.mpr fun _ hr hun ↦ (mem_unsatisfied_iff_notMem.mp hun) hr
/-- `servedRequests m` and `unsatisfiedRequests m` partition `Finset.univ`. -/
theorem servedRequests_union_unsatisfiedRequests [Fintype Req] [DecidableEq Req]
    (m : Finset (Finset Req × Veh)) : servedRequests m ∪ unsatisfiedRequests m = Finset.univ := by
  ext r; simp only [Finset.mem_union, mem_unsatisfied_iff_notMem, Finset.mem_univ, iff_true]
  exact em _
@[simp, grind =] theorem mem_matchedVehicles_iff {m : Finset (Finset Req × Veh)} {v : Veh} :
    v ∈ matchedVehicles m ↔ ∃ p ∈ m, p.2 = v := by classical simp [matchedVehicles]
theorem matchedVehicles_def [DecidableEq Veh] (m : Finset (Finset Req × Veh)) :
    matchedVehicles m = m.image Prod.snd := by ext v; simp
@[simp] theorem matchedVehicles_empty :
    matchedVehicles (∅ : Finset (Finset Req × Veh)) = ∅ := by ext v; simp
/-- For any feasible assignment `m`, `(matchedVehicles m).card = m.card`. -/
theorem IsFeasibleAssignment.card_matchedVehicles {G : SimpleGraph (RTVVertex Req Veh)}
    {H : G.Subgraph} {m : Finset (Finset Req × Veh)} (hm : IsFeasibleAssignment H m) :
    (matchedVehicles m).card = m.card := by
  classical exact matchedVehicles_def m ▸
    Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ h ↦ hm.eq_of_veh_eq hp₁ hp₂ h
@[simp, grind =] theorem mem_unmatchedVehicles_iff [Fintype Veh]
    {m : Finset (Finset Req × Veh)} {v : Veh} :
    v ∈ unmatchedVehicles m ↔ ∀ p ∈ m, p.2 ≠ v := by
  classical simp only [unmatchedVehicles, Finset.mem_sdiff, Finset.mem_univ,
    mem_matchedVehicles_iff, true_and, not_exists, not_and]
theorem unmatchedVehicles_def [Fintype Veh] [DecidableEq Veh] (m : Finset (Finset Req × Veh)) :
    unmatchedVehicles m = Finset.univ \ matchedVehicles m := by ext v; grind
@[simp] theorem unmatchedVehicles_empty [Fintype Veh] :
    unmatchedVehicles (∅ : Finset (Finset Req × Veh)) = Finset.univ := by ext v; simp
private lemma mem_unmatched_iff_notMem [Fintype Veh] {m : Finset (Finset Req × Veh)} {v : Veh} :
    v ∈ unmatchedVehicles m ↔ v ∉ matchedVehicles m := by
  classical simp only [unmatchedVehicles, Finset.mem_sdiff, Finset.mem_univ, true_and]
/-- `matchedVehicles m` and `unmatchedVehicles m` are disjoint. -/
theorem disjoint_matchedVehicles_unmatchedVehicles [Fintype Veh]
    (m : Finset (Finset Req × Veh)) : Disjoint (matchedVehicles m) (unmatchedVehicles m) :=
  Finset.disjoint_left.mpr fun _ hv hun ↦ (mem_unmatched_iff_notMem.mp hun) hv
/-- `matchedVehicles m` and `unmatchedVehicles m` partition `Finset.univ`. -/
theorem matchedVehicles_union_unmatchedVehicles [Fintype Veh] [DecidableEq Veh]
    (m : Finset (Finset Req × Veh)) : matchedVehicles m ∪ unmatchedVehicles m = Finset.univ := by
  ext v; simp only [Finset.mem_union, mem_unmatched_iff_notMem, Finset.mem_univ, iff_true]
  exact em _
end PartitionAPI

/-! ### 4. Platform pricing scheme, driver compensation, and NYC parameters -/

/-- Fixed platform pricing and driver compensation parameters for dedicated and shared trips. -/
@[ext]
structure PlatformPricing where
  /-- Base customer fare charged for a dedicated (single-rider) trip. -/
  dedicatedBase : ℝ
  /-- Per-mile customer fare rate for a dedicated trip. -/
  dedicatedDistRate : ℝ
  /-- Per-minute customer fare rate for a dedicated trip. -/
  dedicatedTimeRate : ℝ
  /-- Minimum total customer fare charged for a dedicated trip. -/
  dedicatedMinFare : ℝ
  /-- Base customer fare charged per rider on a shared (multi-rider) trip. -/
  sharedBase : ℝ
  /-- Per-mile customer fare rate on a shared trip. -/
  sharedDistRate : ℝ
  /-- Per-minute customer fare rate on a shared trip. -/
  sharedTimeRate : ℝ
  /-- Minimum total customer fare charged per rider on a shared trip. -/
  sharedMinFare : ℝ
  /-- Driver compensation rate per vehicle mile traveled (occupied and pick-up). -/
  driverDistRate : ℝ
  /-- Driver compensation rate per minute of vehicle travel time (occupied and pick-up). -/
  driverTimeRate : ℝ

/-- Travel time `d / vBar` required to traverse distance `d` at constant vehicle speed `vBar`. -/
noncomputable def constSpeedTime (vBar d : ℝ) : ℝ := d / vBar
/-- Customer fare charged by `P` for a dedicated trip of OD distance `d` and travel time `τ`. -/
noncomputable def PlatformPricing.dedicatedFare (P : PlatformPricing) (d τ : ℝ) : ℝ :=
  max P.dedicatedMinFare (P.dedicatedBase + P.dedicatedDistRate * d + P.dedicatedTimeRate * τ)
/-- Customer fare charged per rider by `P` on a shared trip for OD distance `d` and travel
time `τ`. -/
noncomputable def PlatformPricing.sharedFare (P : PlatformPricing) (d τ : ℝ) : ℝ :=
  max P.sharedMinFare (P.sharedBase + P.sharedDistRate * d + P.sharedTimeRate * τ)
/-- Gross customer fare revenue collected on candidate trip `T`: dedicated fare when `T.card ≤ 1`
and shared fare summed across riders in `T` when `1 < T.card`. -/
noncomputable def PlatformPricing.tripCustomerRevenue {Req : Type*} (P : PlatformPricing)
    (reqDist : Req → ℝ) (vBar : ℝ) (T : Finset Req) : ℝ :=
  if T.card ≤ 1 then ∑ r ∈ T, P.dedicatedFare (reqDist r) (constSpeedTime vBar (reqDist r))
  else ∑ r ∈ T, P.sharedFare (reqDist r) (constSpeedTime vBar (reqDist r))
/-- Driver compensation paid by `P` for total trip distance `dHat` and duration `τHat`. -/
def PlatformPricing.driverPayout (P : PlatformPricing) (dHat τHat : ℝ) : ℝ :=
  P.driverDistRate * dHat + P.driverTimeRate * τHat

section PricingBasicAPI
variable {Req : Type*} (P : PlatformPricing) (reqDist : Req → ℝ) (vBar : ℝ)

theorem constSpeedTime_def (d : ℝ) : constSpeedTime vBar d = d / vBar := by
  unfold constSpeedTime; rfl
theorem PlatformPricing.dedicatedFare_def (d τ : ℝ) :
    P.dedicatedFare d τ = max P.dedicatedMinFare
      (P.dedicatedBase + P.dedicatedDistRate * d + P.dedicatedTimeRate * τ) := by
  unfold PlatformPricing.dedicatedFare; rfl
theorem PlatformPricing.sharedFare_def (d τ : ℝ) :
    P.sharedFare d τ = max P.sharedMinFare
      (P.sharedBase + P.sharedDistRate * d + P.sharedTimeRate * τ) := by
  unfold PlatformPricing.sharedFare; rfl
theorem PlatformPricing.tripCustomerRevenue_def (T : Finset Req) :
    P.tripCustomerRevenue reqDist vBar T =
      if T.card ≤ 1 then ∑ r ∈ T, P.dedicatedFare (reqDist r) (constSpeedTime vBar (reqDist r))
      else ∑ r ∈ T, P.sharedFare (reqDist r) (constSpeedTime vBar (reqDist r)) := by
  unfold PlatformPricing.tripCustomerRevenue; rfl
@[simp] theorem PlatformPricing.tripCustomerRevenue_empty :
    P.tripCustomerRevenue reqDist vBar (∅ : Finset Req) = 0 := by
  simp [PlatformPricing.tripCustomerRevenue]
@[simp] theorem PlatformPricing.tripCustomerRevenue_singleton (r : Req) :
    P.tripCustomerRevenue reqDist vBar {r} =
      P.dedicatedFare (reqDist r) (constSpeedTime vBar (reqDist r)) := by
  simp [PlatformPricing.tripCustomerRevenue]
/-- On a multi-rider shared trip (`1 < T.card`), `tripCustomerRevenue` sums `sharedFare`. -/
theorem PlatformPricing.tripCustomerRevenue_of_one_lt_card {T : Finset Req} (h : 1 < T.card) :
    P.tripCustomerRevenue reqDist vBar T =
      ∑ r ∈ T, P.sharedFare (reqDist r) (constSpeedTime vBar (reqDist r)) := by
  simp [PlatformPricing.tripCustomerRevenue, not_le.mpr h]
theorem PlatformPricing.driverPayout_def (dHat τHat : ℝ) :
    P.driverPayout dHat τHat = P.driverDistRate * dHat + P.driverTimeRate * τHat := by
  unfold PlatformPricing.driverPayout; rfl
/-- Under constant speed `vBar`, driver payout is linear in total vehicle distance `dHat`. -/
@[simp] theorem driverPayout_constSpeed (dHat : ℝ) :
    P.driverPayout dHat (constSpeedTime vBar dHat) =
      (P.driverDistRate + P.driverTimeRate / vBar) * dHat := by
  simp only [PlatformPricing.driverPayout, constSpeedTime]; ring
end PricingBasicAPI

/-- New York City simulation pricing parameters (in US dollars, miles, and minutes). -/
@[expose, simps] noncomputable def nycSimulationPricing : PlatformPricing :=
  { dedicatedBase := 255 / 100, dedicatedDistRate := 175 / 100, dedicatedTimeRate := 35 / 100,
    dedicatedMinFare := 8, sharedBase := 122 / 100, sharedDistRate := 81 / 100,
    sharedTimeRate := 26 / 100, sharedMinFare := 784 / 100, driverDistRate := 1429 / 1000,
    driverTimeRate := 502 / 1000 }

/-- For `0 < vBar`, the effective per-mile driver payout rate under `nycSimulationPricing` is
strictly positive. -/
theorem nycSimulationPricing_driverRate_pos {vBar : ℝ} (hvBar : 0 < vBar) :
    0 < nycSimulationPricing.driverDistRate + nycSimulationPricing.driverTimeRate / vBar := by
  have h1 : (0 : ℝ) < nycSimulationPricing.driverDistRate := by norm_num [nycSimulationPricing]
  have h2 : (0 : ℝ) < nycSimulationPricing.driverTimeRate / vBar :=
    div_pos (by norm_num [nycSimulationPricing]) hvBar
  linarith

end Papers.arxiv_2204_03616
