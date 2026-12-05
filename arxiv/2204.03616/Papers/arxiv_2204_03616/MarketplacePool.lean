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

public import PaperLib.Optimization.GameTheory.SingleItemAuction
public import Papers.arxiv_2204_03616.RTVOptimization

import Mathlib.Tactic.Linarith

/-!
# Platform Request-Pool Valuations and Free Marketplace Auction Non-Truthfulness

This module formalizes each competing platform's local request-trip-vehicle (RTV) request-pool
subgraph, optimal pool profit, marginal request-pool valuation, and the non-truthfulness of
zero-payment highest-bid marketplace request auctions under standard Lean axioms.

In a shared mobility marketplace, each platform `p : Plat` contracts with its own driver fleet
`{v : Veh | vehPlat v = p}` and maintains an active customer request pool `pool p : Set Req`.
When a central auctioneer offers a customer request `r` for sale, platform `p`'s valuation is its
marginal RTV optimization profit `marginalPoolValuation` from inserting `r` into `pool p`, which is
unconditionally nonnegative because leaving `r` unassigned preserves every previously feasible
assignment on `pool p`. When the auctioneer assigns `r` for free to the highest-bidding platform,
platforms with positive valuation have no finite weakly dominant bid and strictly gain by
overbidding whenever outbid truthfully, refuting dominant-strategy incentive compatibility.

## Main declarations

* `Papers.arxiv_2204_03616.platformPoolSubgraph`,
  `Papers.arxiv_2204_03616.platformPoolSubgraph_mono`,
  `Papers.arxiv_2204_03616.platformPoolSubgraph_eq_alliancePoolSubgraph`.
* `Papers.arxiv_2204_03616.platformPoolProfit`,
  `Papers.arxiv_2204_03616.platformPoolProfit_nonneg`,
  `Papers.arxiv_2204_03616.platformPoolProfit_mono`,
  `Papers.arxiv_2204_03616.maxAssignmentProfit_marketplaceSubgraph_eq_sum`.
* `Papers.arxiv_2204_03616.marginalPoolValuation`,
  `Papers.arxiv_2204_03616.marginalPoolValuation_nonneg`,
  `Papers.arxiv_2204_03616.marginalPoolValuation_mem_Ici`.
* `Papers.arxiv_2204_03616.freeMarketplacePay`, `Papers.arxiv_2204_03616.marketplaceWinner`,
  `Papers.arxiv_2204_03616.overbid_strictly_beats_truthful_freeMarketplace`,
  `Papers.arxiv_2204_03616.not_exists_dominantBid_freeMarketplace`,
  `Papers.arxiv_2204_03616.not_truthful_freeMarketplaceAuction`,
  `Papers.arxiv_2204_03616.marginalPoolValuation_overbid_beats_truthful_freeMarketplace`.

## Source correspondence

`main.tex` (Guo, Qu, Zhang, Noursalehi, and Zhao,
`arXiv:2204.03616v3`):
- Section 3.8 (`\label{fig:shared_mobility_marketplace}`, `main.tex` lines 408--438):
  `Papers.arxiv_2204_03616.maxAssignmentProfit_marketplaceSubgraph_eq_sum`.
- Section 4.2 & Section 4.2.1 (`\label{prop:1}`, `main.tex` lines 527--546, 558):
  `Papers.arxiv_2204_03616.platformPoolSubgraph`, `Papers.arxiv_2204_03616.platformPoolProfit`,
  `Papers.arxiv_2204_03616.marginalPoolValuation`,
  `Papers.arxiv_2204_03616.marginalPoolValuation_nonneg`,
  `Papers.arxiv_2204_03616.freeMarketplacePay`, `Papers.arxiv_2204_03616.marketplaceWinner`,
  `Papers.arxiv_2204_03616.overbid_strictly_beats_truthful_freeMarketplace`,
  `Papers.arxiv_2204_03616.not_exists_dominantBid_freeMarketplace`,
  `Papers.arxiv_2204_03616.not_truthful_freeMarketplaceAuction`,
  `Papers.arxiv_2204_03616.marginalPoolValuation_overbid_beats_truthful_freeMarketplace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_03616

open MechanismDesign

/-! ### 1. Platform request-pool RTV subgraphs, pool profits, and marginal valuations -/

/-- Local RTV subgraph of platform `p` induced by its contracted vehicle fleet
`{v | vehPlat v = p}` and active customer request pool `pool`, retaining candidate trips
`T ∈ TSet` whose requests all belong to `pool` together with all compatible RTV edges. -/
def platformPoolSubgraph {Req Veh Plat : Type*} (TSet : Set (Finset Req))
    (feasTV : Finset Req → Veh → Prop) (vehPlat : Veh → Plat) (p : Plat)
    (pool : Set Req) : (rtvGraph TSet feasTV).Subgraph where
  verts := {x | match x with
    | .req r => r ∈ pool
    | .veh v => vehPlat v = p
    | .trip T => T ∈ TSet ∧ ∀ r ∈ T, r ∈ pool}
  Adj u w := match u, w with
    | .req r, .trip T | .trip T, .req r => T ∈ TSet ∧ r ∈ T ∧ ∀ r' ∈ T, r' ∈ pool
    | .trip T, .veh v | .veh v, .trip T =>
        T ∈ TSet ∧ feasTV T v ∧ (∀ r' ∈ T, r' ∈ pool) ∧ vehPlat v = p
    | _, _ => False
  adj_sub := by
    rintro (_ | _ | _) (_ | _ | _) h <;> try exact h.elim
    · exact rtvGraph_adj_req_trip.mpr ⟨h.1, h.2.1⟩
    · exact rtvGraph_adj_trip_req.mpr ⟨h.1, h.2.1⟩
    · exact rtvGraph_adj_trip_veh.mpr ⟨h.1, h.2.1⟩
    · exact rtvGraph_adj_veh_trip.mpr ⟨h.1, h.2.1⟩
  edge_vert := by
    rintro (_ | _ | _) (_ | _ | _) h <;> try exact h.elim
    · exact h.2.2 _ h.2.1
    · exact ⟨h.1, h.2.2⟩
    · exact ⟨h.1, h.2.2.1⟩
    · exact h.2.2.2
  symm := ⟨by intro u w h; cases u <;> cases w <;> exact h⟩

section PlatformPoolSubgraphAPI

variable {Req Veh Plat : Type*} {TSet : Set (Finset Req)} {feasTV : Finset Req → Veh → Prop}
  {vehPlat : Veh → Plat} {p : Plat} {pool : Set Req}

@[simp, grind =] theorem req_mem_platformPoolSubgraph_verts {r : Req} :
    RTVVertex.req r ∈ (platformPoolSubgraph TSet feasTV vehPlat p pool).verts ↔ r ∈ pool :=
  Iff.rfl

@[simp, grind =] theorem veh_mem_platformPoolSubgraph_verts {v : Veh} :
    RTVVertex.veh v ∈ (platformPoolSubgraph TSet feasTV vehPlat p pool).verts ↔ vehPlat v = p :=
  Iff.rfl

@[simp, grind =] theorem trip_mem_platformPoolSubgraph_verts {T : Finset Req} :
    RTVVertex.trip T ∈ (platformPoolSubgraph TSet feasTV vehPlat p pool).verts ↔
      T ∈ TSet ∧ ∀ r ∈ T, r ∈ pool :=
  Iff.rfl

@[simp, grind =] theorem platformPoolSubgraph_adj_req_trip {r : Req} {T : Finset Req} :
    (platformPoolSubgraph TSet feasTV vehPlat p pool).Adj (.req r) (.trip T) ↔
      T ∈ TSet ∧ r ∈ T ∧ ∀ r' ∈ T, r' ∈ pool :=
  Iff.rfl

@[simp, grind =] theorem platformPoolSubgraph_adj_trip_req {T : Finset Req} {r : Req} :
    (platformPoolSubgraph TSet feasTV vehPlat p pool).Adj (.trip T) (.req r) ↔
      T ∈ TSet ∧ r ∈ T ∧ ∀ r' ∈ T, r' ∈ pool :=
  Iff.rfl

@[simp, grind =] theorem platformPoolSubgraph_adj_trip_veh {T : Finset Req} {v : Veh} :
    (platformPoolSubgraph TSet feasTV vehPlat p pool).Adj (.trip T) (.veh v) ↔
      T ∈ TSet ∧ feasTV T v ∧ (∀ r' ∈ T, r' ∈ pool) ∧ vehPlat v = p :=
  Iff.rfl

@[simp, grind =] theorem platformPoolSubgraph_adj_veh_trip {v : Veh} {T : Finset Req} :
    (platformPoolSubgraph TSet feasTV vehPlat p pool).Adj (.veh v) (.trip T) ↔
      T ∈ TSet ∧ feasTV T v ∧ (∀ r' ∈ T, r' ∈ pool) ∧ vehPlat v = p :=
  Iff.rfl

/-- Enlarging platform `p`'s customer request pool enlarges its local RTV pool subgraph. -/
theorem platformPoolSubgraph_mono {pool₁ pool₂ : Set Req} (h : pool₁ ⊆ pool₂) :
    platformPoolSubgraph TSet feasTV vehPlat p pool₁ ≤
      platformPoolSubgraph TSet feasTV vehPlat p pool₂ := by
  refine ⟨fun x hx ↦ ?_, fun u w ha ↦ ?_⟩
  · cases x with
    | req r => exact h hx
    | trip T => exact ⟨hx.1, fun r hr ↦ h (hx.2 r hr)⟩
    | veh _ => exact hx
  · cases u <;> cases w <;> try exact ha.elim
    · exact ⟨ha.1, ha.2.1, fun r hr ↦ h (ha.2.2 r hr)⟩
    · exact ⟨ha.1, ha.2.1, fun r hr ↦ h (ha.2.2 r hr)⟩
    · exact ⟨ha.1, ha.2.1, fun r hr ↦ h (ha.2.2.1 r hr), ha.2.2.2⟩
    · exact ⟨ha.1, ha.2.1, fun r hr ↦ h (ha.2.2.1 r hr), ha.2.2.2⟩

/-- Every platform pool subgraph is contained in `singlePlatformSubgraph`. -/
theorem platformPoolSubgraph_le_singlePlatformSubgraph :
    platformPoolSubgraph TSet feasTV vehPlat p pool ≤ singlePlatformSubgraph TSet feasTV := by
  refine ⟨fun x hx ↦ ?_, fun u w ha ↦ ?_⟩
  · cases x with
    | req _ => exact req_mem_singlePlatformSubgraph_verts
    | trip T => exact trip_mem_singlePlatformSubgraph_verts.mpr hx.1
    | veh _ => exact veh_mem_singlePlatformSubgraph_verts
  · exact singlePlatformSubgraph_adj.mpr
      ((platformPoolSubgraph TSet feasTV vehPlat p pool).adj_sub ha)

/-- Platform `p`'s pool subgraph on the request fiber `{r | allocPlat r = p}` coincides with the
singleton coalition subgraph `alliancePoolSubgraph TSet feasTV allocPlat vehPlat {p}`. -/
theorem platformPoolSubgraph_eq_alliancePoolSubgraph
    (TSet : Set (Finset Req)) (feasTV : Finset Req → Veh → Prop)
    (allocPlat : Req → Plat) (vehPlat : Veh → Plat) (p : Plat) :
    platformPoolSubgraph TSet feasTV vehPlat p {r | allocPlat r = p} =
      alliancePoolSubgraph TSet feasTV allocPlat vehPlat {p} := by
  apply le_antisymm
  · refine ⟨fun x hx ↦ ?_, fun u w ha ↦ ?_⟩
    · cases x with
      | req r => exact req_mem_alliancePoolSubgraph_verts.mpr (Set.mem_singleton_iff.mpr hx)
      | trip T =>
        exact trip_mem_alliancePoolSubgraph_verts.mpr
          ⟨hx.1, fun r hr ↦ Set.mem_singleton_iff.mpr (hx.2 r hr)⟩
      | veh v => exact veh_mem_alliancePoolSubgraph_verts.mpr (Set.mem_singleton_iff.mpr hx)
    · cases u <;> cases w <;> try exact ha.elim
      · exact alliancePoolSubgraph_adj_req_trip.mpr
          ⟨ha.1, ha.2.1, fun r hr ↦ Set.mem_singleton_iff.mpr (ha.2.2 r hr)⟩
      · exact alliancePoolSubgraph_adj_trip_req.mpr
          ⟨ha.1, ha.2.1, fun r hr ↦ Set.mem_singleton_iff.mpr (ha.2.2 r hr)⟩
      · exact alliancePoolSubgraph_adj_trip_veh.mpr
          ⟨ha.1, ha.2.1, fun r hr ↦ Set.mem_singleton_iff.mpr (ha.2.2.1 r hr),
            Set.mem_singleton_iff.mpr ha.2.2.2⟩
      · exact alliancePoolSubgraph_adj_veh_trip.mpr
          ⟨ha.1, ha.2.1, fun r hr ↦ Set.mem_singleton_iff.mpr (ha.2.2.1 r hr),
            Set.mem_singleton_iff.mpr ha.2.2.2⟩
  · refine ⟨fun x hx ↦ ?_, fun u w ha ↦ ?_⟩
    · cases x with
      | req r => exact Set.mem_singleton_iff.mp (req_mem_alliancePoolSubgraph_verts.mp hx)
      | trip T =>
        obtain ⟨hT, hsub⟩ := trip_mem_alliancePoolSubgraph_verts.mp hx
        exact ⟨hT, fun r hr ↦ Set.mem_singleton_iff.mp (hsub r hr)⟩
      | veh v => exact Set.mem_singleton_iff.mp (veh_mem_alliancePoolSubgraph_verts.mp hx)
    · cases u <;> cases w <;> first
      | exact (not_subgraph_rtvGraph_adj_req_req _ ha).elim
      | exact (not_subgraph_rtvGraph_adj_req_veh _ ha).elim
      | exact (not_subgraph_rtvGraph_adj_trip_trip _ ha).elim
      | exact (not_subgraph_rtvGraph_adj_veh_req _ ha).elim
      | exact (not_subgraph_rtvGraph_adj_veh_veh _ ha).elim
      | (obtain ⟨hT, hr, hsub⟩ := alliancePoolSubgraph_adj_req_trip.mp ha;
         exact ⟨hT, hr, fun r' hr' ↦ Set.mem_singleton_iff.mp (hsub r' hr')⟩)
      | (obtain ⟨hT, hr, hsub⟩ := alliancePoolSubgraph_adj_trip_req.mp ha;
         exact ⟨hT, hr, fun r' hr' ↦ Set.mem_singleton_iff.mp (hsub r' hr')⟩)
      | (obtain ⟨hT, hf, hsub, hv⟩ := alliancePoolSubgraph_adj_trip_veh.mp ha;
         exact ⟨hT, hf, fun r' hr' ↦ Set.mem_singleton_iff.mp (hsub r' hr'),
           Set.mem_singleton_iff.mp hv⟩)
      | (obtain ⟨hT, hf, hsub, hv⟩ := alliancePoolSubgraph_adj_veh_trip.mp ha;
         exact ⟨hT, hf, fun r' hr' ↦ Set.mem_singleton_iff.mp (hsub r' hr'),
           Set.mem_singleton_iff.mp hv⟩)

/-- When all candidate trips in `TSet` are nonempty, the empty assignment is the unique feasible
assignment on an empty customer request pool. -/
theorem isFeasibleAssignment_platformPoolSubgraph_empty_iff
    (hTSet : ∀ T ∈ TSet, T.Nonempty) {m : Finset (Finset Req × Veh)} :
    IsFeasibleAssignment (platformPoolSubgraph TSet feasTV vehPlat p ∅) m ↔ m = ∅ := by
  refine ⟨fun hm ↦ Finset.eq_empty_iff_forall_notMem.mpr fun tv htv ↦ ?_,
    fun h ↦ h ▸ isFeasibleAssignment_empty _⟩
  have hadj := platformPoolSubgraph_adj_trip_veh.mp (hm.adj_trip_veh htv)
  obtain ⟨r, hr⟩ := hTSet tv.1 hadj.1
  exact hadj.2.2.1 r hr

/-- On a singleton request pool `{r}` when all candidate trips in `TSet` are nonempty, a binary
assignment is feasible in `platformPoolSubgraph` if and only if it is either empty or assigns
`{r}` to a single compatible vehicle belonging to platform `p`. -/
theorem isFeasibleAssignment_platformPoolSubgraph_singleton_iff
    (hTSet : ∀ T ∈ TSet, T.Nonempty) {r : Req} {m : Finset (Finset Req × Veh)} :
    IsFeasibleAssignment (platformPoolSubgraph TSet feasTV vehPlat p {r}) m ↔
      m = ∅ ∨ ∃ v : Veh, vehPlat v = p ∧ {r} ∈ TSet ∧ feasTV {r} v ∧ m = {({r}, v)} := by
  refine ⟨fun hm ↦ ?_, fun h ↦ ?_⟩
  · by_cases hempty : m = ∅
    · exact Or.inl hempty
    · obtain ⟨tv, htv⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hsing : ∀ tv' ∈ m, tv'.1 = {r} := fun tv' htv' ↦ by
        have hadj := platformPoolSubgraph_adj_trip_veh.mp (hm.adj_trip_veh htv')
        obtain ⟨r₀, hr₀⟩ := hTSet tv'.1 hadj.1
        ext x
        simp only [Finset.mem_singleton]
        refine ⟨fun hx ↦ Set.mem_singleton_iff.mp (hadj.2.2.1 x hx), fun hx ↦ ?_⟩
        rw [hx, ← Set.mem_singleton_iff.mp (hadj.2.2.1 r₀ hr₀)]
        exact hr₀
      have htr : tv.1 = {r} := hsing tv htv
      have hadj := platformPoolSubgraph_adj_trip_veh.mp (hm.adj_trip_veh htv)
      have hm_eq : m = {({r}, tv.2)} := by
        ext tv'
        simp only [Finset.mem_singleton]
        refine ⟨fun htv' ↦ ?_, fun h ↦ ?_⟩
        · have hr₁ : r ∈ tv'.1 := by rw [hsing tv' htv']; exact Finset.mem_singleton_self r
          have hr₂ : r ∈ tv.1 := by rw [htr]; exact Finset.mem_singleton_self r
          have heq := hm.eq_of_mem_req htv' htv hr₁ hr₂
          rw [heq, Prod.ext_iff, htr]
          exact ⟨rfl, rfl⟩
        · rw [h, ← Prod.eta tv, ← htr]
          exact htv
      refine Or.inr ⟨tv.2, hadj.2.2.2, ?_, ?_, hm_eq⟩
      · rw [← htr]; exact hadj.1
      · rw [← htr]; exact hadj.2.1
  · rcases h with rfl | ⟨v, hvp, hrT, hfeas, rfl⟩
    · exact isFeasibleAssignment_empty _
    · rw [isFeasibleAssignment_def]
      refine ⟨fun tv htv ↦ ?_, fun tv htv r' hr' ↦ ?_,
        fun _ hp₁ _ hp₂ _ ↦ (Finset.mem_singleton.mp hp₁).trans (Finset.mem_singleton.mp hp₂).symm,
        fun _ hp₁ _ hp₂ _ _ _ ↦
          (Finset.mem_singleton.mp hp₁).trans (Finset.mem_singleton.mp hp₂).symm⟩
      · rw [Finset.mem_singleton] at htv
        subst htv
        exact platformPoolSubgraph_adj_trip_veh.mpr
          ⟨hrT, hfeas, fun _ hx ↦ Set.mem_singleton_iff.mpr (Finset.mem_singleton.mp hx), hvp⟩
      · rw [Finset.mem_singleton] at htv
        subst htv
        exact platformPoolSubgraph_adj_req_trip.mpr
          ⟨hrT, hr', fun _ hx ↦ Set.mem_singleton_iff.mpr (Finset.mem_singleton.mp hx)⟩

end PlatformPoolSubgraphAPI

/-- Maximum RTV assignment profit attainable by platform `p` on its local driver fleet and customer
request pool `pool`. -/
noncomputable def platformPoolProfit {Req Veh Plat : Type*} [Fintype Req] [Fintype Veh]
    (TSet : Set (Finset Req)) (feasTV : Finset Req → Veh → Prop) (vehPlat : Veh → Plat)
    (tripProfit : Finset Req → Veh → ℝ) (p : Plat) (pool : Set Req) : ℝ :=
  maxAssignmentProfit (platformPoolSubgraph TSet feasTV vehPlat p pool) tripProfit

/-- Marginal RTV-pool valuation of platform `p` for inserting customer request `r` into its active
request pool `pool p`, defined as the resulting increase in `platformPoolProfit`. -/
noncomputable def marginalPoolValuation {Req Veh Plat : Type*} [Fintype Req] [Fintype Veh]
    (TSet : Set (Finset Req)) (feasTV : Finset Req → Veh → Prop) (vehPlat : Veh → Plat)
    (tripProfit : Finset Req → Veh → ℝ) (pool : Plat → Set Req) (r : Req) (p : Plat) : ℝ :=
  platformPoolProfit TSet feasTV vehPlat tripProfit p (insert r (pool p)) -
    platformPoolProfit TSet feasTV vehPlat tripProfit p (pool p)

section PlatformPoolProfitAPI

variable {Req Veh Plat : Type*} [Fintype Req] [Fintype Veh]
  (TSet : Set (Finset Req)) (feasTV : Finset Req → Veh → Prop) (vehPlat : Veh → Plat)
  (tripProfit : Finset Req → Veh → ℝ)

theorem platformPoolProfit_def (p : Plat) (pool : Set Req) :
    platformPoolProfit TSet feasTV vehPlat tripProfit p pool =
      maxAssignmentProfit (platformPoolSubgraph TSet feasTV vehPlat p pool) tripProfit := by
  unfold platformPoolProfit; rfl

/-- Platform `p`'s optimal request-pool profit is always nonnegative because the empty assignment
is feasible with zero profit. -/
theorem platformPoolProfit_nonneg (p : Plat) (pool : Set Req) :
    0 ≤ platformPoolProfit TSet feasTV vehPlat tripProfit p pool :=
  maxAssignmentProfit_nonneg _ _

/-- Adding requests to platform `p`'s customer pool never decreases its optimal pool profit. -/
theorem platformPoolProfit_mono (p : Plat) {pool₁ pool₂ : Set Req} (h : pool₁ ⊆ pool₂) :
    platformPoolProfit TSet feasTV vehPlat tripProfit p pool₁ ≤
      platformPoolProfit TSet feasTV vehPlat tripProfit p pool₂ :=
  maxAssignmentProfit_mono (platformPoolSubgraph_mono h) tripProfit

/-- When all candidate trips in `TSet` are nonempty, an empty customer request pool yields zero
optimal pool profit. -/
theorem platformPoolProfit_empty_of_nonempty_trips
    (hTSet : ∀ T ∈ TSet, T.Nonempty) (p : Plat) :
    platformPoolProfit TSet feasTV vehPlat tripProfit p ∅ = 0 := by
  rw [platformPoolProfit_def]
  refine le_antisymm (maxAssignmentProfit_le_iff.mpr fun m hm ↦ ?_) (maxAssignmentProfit_nonneg _ _)
  rw [(isFeasibleAssignment_platformPoolSubgraph_empty_iff hTSet).mp hm, assignmentProfit_empty]

/-- Platform `p`'s pool profit on `{r | allocPlat r = p}` coincides with the singleton coalition
pool profit on `alliancePoolSubgraph TSet feasTV allocPlat vehPlat {p}`. -/
theorem platformPoolProfit_eq_alliancePool (allocPlat : Req → Plat) (p : Plat) :
    platformPoolProfit TSet feasTV vehPlat tripProfit p {r | allocPlat r = p} =
      maxAssignmentProfit (alliancePoolSubgraph TSet feasTV allocPlat vehPlat {p}) tripProfit := by
  rw [platformPoolProfit_def, platformPoolSubgraph_eq_alliancePoolSubgraph]

/-- Total maximum assignment profit on `marketplaceSubgraph` decomposes additively as the sum of
the individual platforms' request-pool profits. -/
theorem maxAssignmentProfit_marketplaceSubgraph_eq_sum [Fintype Plat] (allocPlat : Req → Plat) :
    maxAssignmentProfit (marketplaceSubgraph TSet feasTV vehPlat allocPlat) tripProfit =
      ∑ p : Plat, platformPoolProfit TSet feasTV vehPlat tripProfit p {r | allocPlat r = p} := by
  rw [marketplaceSubgraph_def, maxAssignmentProfit_multiPlatformSubgraph_eq_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact (platformPoolProfit_eq_alliancePool TSet feasTV vehPlat tripProfit allocPlat p).symm

theorem marginalPoolValuation_def (pool : Plat → Set Req) (r : Req) (p : Plat) :
    marginalPoolValuation TSet feasTV vehPlat tripProfit pool r p =
      platformPoolProfit TSet feasTV vehPlat tripProfit p (insert r (pool p)) -
        platformPoolProfit TSet feasTV vehPlat tripProfit p (pool p) := by
  unfold marginalPoolValuation; rfl

@[simp] theorem marginalPoolValuation_of_mem {pool : Plat → Set Req} {r : Req} {p : Plat}
    (hr : r ∈ pool p) :
    marginalPoolValuation TSet feasTV vehPlat tripProfit pool r p = 0 := by
  rw [marginalPoolValuation_def, Set.insert_eq_of_mem hr, sub_self]

/-- Every platform's marginal request-pool valuation is unconditionally nonnegative: keeping `r`
unassigned preserves feasibility of every assignment on `pool p` inside `insert r (pool p)`. -/
theorem marginalPoolValuation_nonneg (pool : Plat → Set Req) (r : Req) (p : Plat) :
    0 ≤ marginalPoolValuation TSet feasTV vehPlat tripProfit pool r p :=
  sub_nonneg.mpr
    (platformPoolProfit_mono TSet feasTV vehPlat tripProfit p (Set.subset_insert r (pool p)))

/-- Every platform's marginal request-pool valuation belongs to `Set.Ici (0 : ℝ)`. -/
theorem marginalPoolValuation_mem_Ici (pool : Plat → Set Req) (r : Req) (p : Plat) :
    marginalPoolValuation TSet feasTV vehPlat tripProfit pool r p ∈ Set.Ici (0 : ℝ) :=
  Set.mem_Ici.mpr (marginalPoolValuation_nonneg TSet feasTV vehPlat tripProfit pool r p)

/-- When `pool p = ∅` and all candidate trips in `TSet` are nonempty, `marginalPoolValuation`
reduces directly to `platformPoolProfit` on `{r}`. -/
theorem marginalPoolValuation_eq_singleton_of_pool_empty
    (hTSet : ∀ T ∈ TSet, T.Nonempty) {pool : Plat → Set Req} {p : Plat} (hpool : pool p = ∅)
    (r : Req) :
    marginalPoolValuation TSet feasTV vehPlat tripProfit pool r p =
      platformPoolProfit TSet feasTV vehPlat tripProfit p {r} := by
  rw [marginalPoolValuation_def, hpool,
    platformPoolProfit_empty_of_nonempty_trips TSet feasTV vehPlat tripProfit hTSet p, sub_zero]
  congr 1
  ext x
  simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false, Set.mem_singleton_iff]

end PlatformPoolProfitAPI

/-! ### 2. Marketplace winner rule and non-truthfulness of free highest-bid request auctions -/

/-- Zero-payment single-item marketplace fee rule assigning customer requests for free to the
winning platform. -/
def freeMarketplacePay {Plat : Type*} : (Plat → ℝ) → Plat → ℝ :=
  fun _ _ ↦ 0

theorem freeMarketplacePay_def {Plat : Type*} :
    freeMarketplacePay (Plat := Plat) = fun _ _ ↦ 0 := by
  unfold freeMarketplacePay; rfl

@[simp, grind =] theorem freeMarketplacePay_apply {Plat : Type*} (b : Plat → ℝ) (i : Plat) :
    freeMarketplacePay b i = 0 := by
  unfold freeMarketplacePay; rfl

section FreeMarketplaceAuction

variable {Plat : Type*} [Fintype Plat] [Nonempty Plat] [LinearOrder Plat]

/-- Deterministic tie-broken single-item marketplace winner rule assigning the auctioned customer
request to the platform submitting the highest bid. -/
noncomputable def marketplaceWinner (b : Plat → ℝ) : Plat :=
  highestBidder b

theorem marketplaceWinner_def :
    marketplaceWinner (Plat := Plat) = highestBidder := by
  unfold marketplaceWinner; rfl

@[grind =] theorem marketplaceWinner_apply (b : Plat → ℝ) :
    marketplaceWinner b = highestBidder b := by
  unfold marketplaceWinner; rfl

/-- The winning platform `marketplaceWinner b` attains `maxBid b`. -/
theorem bid_marketplaceWinner_eq_maxBid (b : Plat → ℝ) :
    b (marketplaceWinner b) = maxBid b := by
  rw [marketplaceWinner_apply, bid_highestBidder_eq_maxBid b]

/-- Every platform's bid is bounded above by the winning bid `b (marketplaceWinner b)`. -/
theorem le_bid_marketplaceWinner (b : Plat → ℝ) (i : Plat) :
    b i ≤ b (marketplaceWinner b) := by
  rw [marketplaceWinner_apply]; exact le_bid_highestBidder b i

/-- If platform `i` strictly outbids every rival `j ≠ i`, then `marketplaceWinner b = i`. -/
theorem marketplaceWinner_eq_of_gt {b : Plat → ℝ} {i : Plat} (h : ∀ j ≠ i, b j < b i) :
    marketplaceWinner b = i := by
  rw [marketplaceWinner_apply]; exact highestBidder_eq_of_gt h

/-- If platform `i`'s bid strictly exceeds `maxOtherBid b i` and `1 < Fintype.card Plat`, then
platform `i` wins (`marketplaceWinner b = i`). -/
theorem marketplaceWinner_eq_self_of_gt_maxOtherBid (hcard : 1 < Fintype.card Plat)
    {b : Plat → ℝ} {i : Plat} (hgt : maxOtherBid b i < b i) :
    marketplaceWinner b = i := by
  rw [marketplaceWinner_apply]; exact highestBidder_eq_self_of_gt_maxOtherBid hcard hgt

/-- If platform `i`'s bid is strictly below `maxOtherBid b i` and `1 < Fintype.card Plat`, then
platform `i` does not win (`marketplaceWinner b ≠ i`). -/
theorem marketplaceWinner_ne_self_of_lt_maxOtherBid (hcard : 1 < Fintype.card Plat)
    {b : Plat → ℝ} {i : Plat} (hlt : b i < maxOtherBid b i) :
    marketplaceWinner b ≠ i := by
  rw [marketplaceWinner_apply]; exact highestBidder_ne_self_of_lt_maxOtherBid hcard hlt

/-- If platform `i` wins (`marketplaceWinner b = i`) and `1 < Fintype.card Plat`, then
`maxOtherBid b i ≤ b i`. -/
theorem maxOtherBid_le_of_marketplaceWinner (hcard : 1 < Fintype.card Plat)
    {b : Plat → ℝ} {i : Plat} (hwin : marketplaceWinner b = i) :
    maxOtherBid b i ≤ b i := by
  rw [marketplaceWinner_apply] at hwin; exact maxOtherBid_le_of_highestBidder hcard hwin

/-- If platform `i` does not win (`marketplaceWinner b ≠ i`) and `1 < Fintype.card Plat`, then
`b i ≤ maxOtherBid b i`. -/
theorem le_maxOtherBid_of_marketplaceWinner_ne (hcard : 1 < Fintype.card Plat)
    {b : Plat → ℝ} {i : Plat} (hne : marketplaceWinner b ≠ i) :
    b i ≤ maxOtherBid b i := by
  rw [marketplaceWinner_apply] at hne; exact le_maxOtherBid_of_highestBidder_ne hcard hne

/-- Positive bid rescaling preserves `marketplaceWinner`. -/
theorem marketplaceWinner_div_gamma {γ : ℝ} (hγ : 0 < γ) (v : Plat → ℝ) :
    marketplaceWinner (fun j ↦ v j / γ) = marketplaceWinner v := by
  rw [marketplaceWinner_apply, marketplaceWinner_apply, highestBidder_div_gamma hγ]

/-- Under the free highest-bid marketplace auction with at least two competing platforms, if
platform `i` has positive valuation `0 < v_i` strictly below the highest rival bid
`maxOtherBid b i`, truthful bidding loses with zero utility whereas overbidding
`b' > maxOtherBid b i` wins for free and yields strictly higher utility `v_i`. -/
theorem overbid_strictly_beats_truthful_freeMarketplace (hcard : 1 < Fintype.card Plat)
    {b : Plat → ℝ} {i : Plat} {v_i b' : ℝ} (hv : 0 < v_i)
    (hlose_bid : v_i < maxOtherBid b i) (hwin_bid : maxOtherBid b i < b') :
    singleItemUtility marketplaceWinner freeMarketplacePay v_i
        (Function.update b i v_i) i = 0 ∧
      singleItemUtility marketplaceWinner freeMarketplacePay v_i
        (Function.update b i b') i = v_i ∧
      singleItemUtility marketplaceWinner freeMarketplacePay v_i
        (Function.update b i v_i) i <
        singleItemUtility marketplaceWinner freeMarketplacePay v_i
          (Function.update b i b') i := by
  have hlose : marketplaceWinner (Function.update b i v_i) ≠ i := by
    apply marketplaceWinner_ne_self_of_lt_maxOtherBid hcard
    simpa only [Function.update_self, maxOtherBid_update_self] using hlose_bid
  have hwin : marketplaceWinner (Function.update b i b') = i := by
    apply marketplaceWinner_eq_self_of_gt_maxOtherBid hcard
    simpa only [Function.update_self, maxOtherBid_update_self] using hwin_bid
  have hu₀ : singleItemUtility marketplaceWinner freeMarketplacePay v_i
      (Function.update b i v_i) i = 0 := by
    rw [singleItemUtility_of_ne hlose, freeMarketplacePay_apply, neg_zero]
  have hu₁ : singleItemUtility marketplaceWinner freeMarketplacePay v_i
      (Function.update b i b') i = v_i := by
    rw [singleItemUtility_of_eq hwin, freeMarketplacePay_apply, sub_zero]
  exact ⟨hu₀, hu₁, by linarith⟩

/-- With at least two competing platforms, any platform `i` with strictly positive valuation
`0 < v_i` admits no finite weakly dominant bid on `Set.Ici 0` or on `ℝ` under the free highest-bid
marketplace auction `(marketplaceWinner, freeMarketplacePay)`. -/
theorem not_exists_dominantBid_freeMarketplace (hcard : 1 < Fintype.card Plat) (i : Plat)
    {v_i : ℝ} (hv : 0 < v_i) :
    (¬ ∃ b_star, IsDominantBidOn (ι := Plat) marketplaceWinner freeMarketplacePay
        (Set.Ici 0) i v_i b_star) ∧
      ¬ ∃ b_star, IsDominantBid (ι := Plat) marketplaceWinner freeMarketplacePay
        i v_i b_star := by
  have hstep : ∀ b_star : ℝ,
      singleItemUtility marketplaceWinner freeMarketplacePay v_i
          (Function.update (fun _ : Plat ↦ max b_star 0 + 1) i b_star) i <
        singleItemUtility marketplaceWinner freeMarketplacePay v_i
          (Function.update (fun _ : Plat ↦ max b_star 0 + 1) i (max b_star 0 + 2)) i := by
    intro b_star
    have hb_le : b_star ≤ max b_star 0 := le_max_left b_star 0
    have hlose : marketplaceWinner
        (Function.update (fun _ : Plat ↦ max b_star 0 + 1) i b_star) ≠ i := by
      apply marketplaceWinner_ne_self_of_lt_maxOtherBid hcard
      simp only [Function.update_self, maxOtherBid_update_self, maxOtherBid_const hcard]
      linarith
    have hwin : marketplaceWinner
        (Function.update (fun _ : Plat ↦ max b_star 0 + 1) i (max b_star 0 + 2)) = i := by
      apply marketplaceWinner_eq_self_of_gt_maxOtherBid hcard
      simp only [Function.update_self, maxOtherBid_update_self, maxOtherBid_const hcard]
      linarith
    rw [singleItemUtility_of_ne hlose, singleItemUtility_of_eq hwin,
      freeMarketplacePay_apply, freeMarketplacePay_apply, neg_zero, sub_zero]
    exact hv
  refine ⟨?_, ?_⟩
  · rintro ⟨b_star, hdom⟩
    have hnonneg : 0 ≤ max b_star 0 := le_max_right b_star 0
    have hle := (isDominantBidOn_iff.mp hdom).2
      (fun _ ↦ max b_star 0 + 1) (fun _ ↦ Set.mem_Ici.mpr (by linarith))
      (max b_star 0 + 2) (Set.mem_Ici.mpr (by linarith))
    exact not_lt_of_ge hle (hstep b_star)
  · rintro ⟨b_star, hdom⟩
    have hle := (isDominantBid_iff.mp hdom) (fun _ ↦ max b_star 0 + 1) (max b_star 0 + 2)
    exact not_lt_of_ge hle (hstep b_star)

/-- With at least two competing platforms, the free highest-bid marketplace auction
`(marketplaceWinner, freeMarketplacePay)` fails dominant-strategy incentive compatibility both on
nonnegative valuations `Set.Ici 0` and on `ℝ`. -/
theorem not_truthful_freeMarketplaceAuction (hcard : 1 < Fintype.card Plat) :
    ¬ IsSingleItemDSICOn (ι := Plat) marketplaceWinner freeMarketplacePay (Set.Ici 0) ∧
      ¬ IsSingleItemDSIC (ι := Plat) marketplaceWinner freeMarketplacePay := by
  obtain ⟨i⟩ := ‹Nonempty Plat›
  have hdev :
      singleItemUtility marketplaceWinner freeMarketplacePay 1
          (Function.update (fun _ : Plat ↦ (2 : ℝ)) i 1) i <
        singleItemUtility marketplaceWinner freeMarketplacePay 1
          (Function.update (fun _ : Plat ↦ (2 : ℝ)) i 3) i := by
    refine (overbid_strictly_beats_truthful_freeMarketplace hcard zero_lt_one ?_ ?_).2.2
    · simp only [maxOtherBid_const hcard]; norm_num
    · simp only [maxOtherBid_const hcard]; norm_num
  have hnot_ici :
      ¬ IsSingleItemDSICOn (ι := Plat) marketplaceWinner freeMarketplacePay (Set.Ici 0) := by
    intro hdsic
    have hle := (isSingleItemDSICOn_iff.mp hdsic) i 1 (Set.mem_Ici.mpr zero_le_one)
      (fun _ ↦ 2) (fun _ ↦ Set.mem_Ici.mpr (by norm_num)) 3 (Set.mem_Ici.mpr (by norm_num))
    exact not_lt_of_ge hle hdev
  exact ⟨hnot_ici, fun h ↦ hnot_ici (h.isSingleItemDSICOn (Set.Ici 0))⟩

/-- RTV request-pool specialization of free-marketplace overbidding: if platform `i` has strictly
positive `marginalPoolValuation` for customer request `r` that is strictly exceeded by the highest
rival bid `maxOtherBid b i`, truthful bidding yields zero marketplace utility whereas overbidding
`b' > maxOtherBid b i` wins `r` for free and yields strictly positive utility equal to
`marginalPoolValuation`. -/
theorem marginalPoolValuation_overbid_beats_truthful_freeMarketplace
    {Req Veh : Type*} [Fintype Req] [Fintype Veh] (hcard : 1 < Fintype.card Plat)
    (TSet : Set (Finset Req)) (feasTV : Finset Req → Veh → Prop) (vehPlat : Veh → Plat)
    (tripProfit : Finset Req → Veh → ℝ) (pool : Plat → Set Req) (r : Req)
    {b : Plat → ℝ} {i : Plat} {b' : ℝ}
    (hpos : 0 < marginalPoolValuation TSet feasTV vehPlat tripProfit pool r i)
    (hlose_bid : marginalPoolValuation TSet feasTV vehPlat tripProfit pool r i < maxOtherBid b i)
    (hwin_bid : maxOtherBid b i < b') :
    let v_i := marginalPoolValuation TSet feasTV vehPlat tripProfit pool r i
    singleItemUtility marketplaceWinner freeMarketplacePay v_i
        (Function.update b i v_i) i = 0 ∧
      singleItemUtility marketplaceWinner freeMarketplacePay v_i
        (Function.update b i b') i = v_i ∧
      singleItemUtility marketplaceWinner freeMarketplacePay v_i
        (Function.update b i v_i) i <
        singleItemUtility marketplaceWinner freeMarketplacePay v_i
          (Function.update b i b') i :=
  overbid_strictly_beats_truthful_freeMarketplace hcard hpos hlose_bid hwin_bid

end FreeMarketplaceAuction

end Papers.arxiv_2204_03616
