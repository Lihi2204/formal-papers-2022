module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Nazir and Mads Almassalkhi,
   "Market mechanism to enable grid-aware dispatch of Aggregators in radial distribution networks",
   arXiv:2207.04528 (v1, 2022-07-10), https://arxiv.org/abs/2207.04528.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04528.MarketMechanism

/-!
# Robust Grid-Aware Aggregator Market Dispatch

Formalization of the robust two-step market-clearing formulations `(ROB-P1)` and `(ROB-P2)` under
bounded background demand uncertainty $D_i^+$ from Section V-A (`bare_conf.tex:931–963`) of Nazir
and Almassalkhi, *"Market mechanism to enable grid-aware dispatch of Aggregators in radial
distribution networks"* (`arXiv:2207.04528v1`, `bare_conf.tex`).

## Main declarations

- `Papers.arxiv_2207_04528.AggregatorMarket.withDisturbance`, `withDisturbance_zero`,
  `withDisturbance_totalBidAtNode`, `withDisturbance_p2Objective`: Background-demand shift
  `P_L ↦ P_L - dist` and bid/objective invariance.
- `Papers.arxiv_2207_04528.AggregatorMarket.IsRobP1Feasible`, `IsRobP1SoundFeasible`,
  `IsRobP2Feasible`, `IsRobP2NonnegFeasible`, `IsRobP2SoundFeasible`,
  `IsRobP2SoundNonnegFeasible`, `isRobP1Feasible_iff_withDisturbance`,
  `isRobP2NonnegFeasible_iff_withDisturbance`, `isRobP2SoundNonnegFeasible_iff_withDisturbance`:
  Robust `(ROB-P1)` / `(ROB-P2)` feasibility predicates, `_iff` lemmas, and deterministic
  disturbance-shift reductions.
- `Papers.arxiv_2207_04528.AggregatorMarket.IsRobP2Feasible.distFlow_admissible`,
  `Papers.arxiv_2207_04528.AggregatorMarket.IsRobP2SoundFeasible.distFlow_admissible`,
  `Papers.arxiv_2207_04528.AggregatorMarket.IsRobP1SoundFeasible.exists_isNLPFeasible`,
  `Papers.arxiv_2207_04528.AggregatorMarket.IsRobP2SoundFeasible.exists_distFlow_admissible`:
  Exact *DistFlow* voltage and branch-current admissibility and existence under realized
  disturbance `D⁺`.
- `Papers.arxiv_2207_04528.AggregatorMarket.convex_isRobP1Feasible`,
  `convex_isRobP1SoundFeasible`, `convex_isRobP2Feasible`, `convex_isRobP2NonnegFeasible`,
  `convex_isRobP2SoundFeasible`, `convex_isRobP2SoundNonnegFeasible`, `robP2_ray_admissible`,
  `robP2Nonneg_ray_admissible`, `robP2Sound_ray_admissible`, `robP2SoundNonneg_ray_admissible`,
  `robP2SoundNonneg_ray_exists_distFlow_admissible`,
  `robP2_feasible_yields_det_P2_with_reserve`, `robP2Nonneg_feasible_yields_det_P2_with_reserve`,
  `robP2Sound_feasible_yields_det_P2_with_reserve`,
  `robP2SoundNonneg_feasible_yields_det_P2_with_reserve`: Convexity, ray admissibility on
  `[0, 1]`, and capacity-reserve comparisons against deterministic `(P2)`.

## Formalization notes

See `README.md` (`## Formalization Notes`, Items 1–3) for compiled-TeX discrepancies in
`(ROB-P1)` and `(ROB-P2)`.
-/

namespace Papers.arxiv_2207_04528

open scoped Matrix BigOperators

public section

namespace AggregatorMarket

variable {N M : ℕ} (mkt : AggregatorMarket N M)

/-! ### Background Demand Disturbance Shift -/

/-- Market instance obtained by shifting background demand `P_L` by an additive disturbance
`dist : Fin N → ℝ` (replacing `P_L` with `P_L - dist`, so `p_i = ... - P_{L,i} + dist_i`). -/
def withDisturbance (dist : Fin N → ℝ) : AggregatorMarket N M where
  pBid := mkt.pBid
  pBid_nonneg := mkt.pBid_nonneg
  priceBid := mkt.priceBid
  pLoad := mkt.pLoad - dist
  q := mkt.q

@[simp] theorem withDisturbance_pBid (dist : Fin N → ℝ) :
    (mkt.withDisturbance dist).pBid = mkt.pBid := by rfl

@[simp] theorem withDisturbance_priceBid (dist : Fin N → ℝ) :
    (mkt.withDisturbance dist).priceBid = mkt.priceBid := by rfl

@[simp] theorem withDisturbance_pLoad (dist : Fin N → ℝ) :
    (mkt.withDisturbance dist).pLoad = mkt.pLoad - dist := by rfl

@[simp] theorem withDisturbance_q (dist : Fin N → ℝ) :
    (mkt.withDisturbance dist).q = mkt.q := by rfl

@[simp] theorem withDisturbance_zero : mkt.withDisturbance 0 = mkt := by ext m i <;> simp

@[simp] theorem withDisturbance_totalBidAtNode (dist : Fin N → ℝ) :
    (mkt.withDisturbance dist).totalBidAtNode = mkt.totalBidAtNode := by
  ext i; simp only [totalBidAtNode_def, withDisturbance_pBid]

@[simp] theorem withDisturbance_p2Objective (dist : Fin N → ℝ) (alloc : Fin M → Fin N → ℝ) :
    (mkt.withDisturbance dist).p2Objective alloc = mkt.p2Objective alloc := by
  simp only [p2Objective_def, withDisturbance_priceBid]

private theorem p1NetInjection_withDisturbance (dPlus s : Fin N → ℝ) :
    (mkt.withDisturbance dPlus).p1NetInjection s =
      mkt.totalBidAtNode - mkt.pLoad - s + dPlus := by
  ext i; simp only [p1NetInjection_def, withDisturbance_totalBidAtNode, withDisturbance_pLoad,
    Pi.sub_apply, Pi.add_apply]; ring

private theorem p2NetInjection_withDisturbance (dPlus : Fin N → ℝ)
    (alloc : Fin M → Fin N → ℝ) :
    (mkt.withDisturbance dPlus).p2NetInjection alloc =
      nodalAllocation alloc - mkt.pLoad + dPlus := by
  ext i; simp only [p2NetInjection_def, withDisturbance_pLoad, Pi.sub_apply, Pi.add_apply]; ring

/-! ### Robust Step 1 `(ROB-P1)` and Robust Step 2 `(ROB-P2)` Feasibility -/

section MarketDefs

variable (net : RadialNetwork N) (lim : RadialNetwork.NetworkLimits N)
  (x0 : Fin N → NominalBranchPoint)

/-- Robust Step 1 feasibility `(ROB-P1)`: Step 1 with disturbed net nodal injection
`p_i = p_{g,i}^+ - P_{L,i} - s_i^+ + D_i^+`. -/
def IsRobP1Feasible (dPlus s lLb lUb : Fin N → ℝ) : Prop :=
  let p := mkt.totalBidAtNode - mkt.pLoad - s + dPlus
  net.IsCIAFeasible x0 p mkt.q lLb lUb ∧
  (∀ i : Fin N, lim.vMin i ≤ net.ciaLowerV p mkt.q lLb lUb i ∧
    net.ciaUpperV p mkt.q lLb lUb i ≤ lim.vMax i) ∧
  (∀ j : Fin N, lUb j ≤ lim.lMax j) ∧ (∀ i : Fin N, 0 ≤ s i)

/-- Sound robust Step 1 feasibility using `IsCIASoundFeasible`. -/
def IsRobP1SoundFeasible (dPlus s lLb lUb : Fin N → ℝ) : Prop :=
  let p := mkt.totalBidAtNode - mkt.pLoad - s + dPlus
  net.IsCIASoundFeasible x0 p mkt.q lLb lUb ∧
  (∀ i : Fin N, lim.vMin i ≤ net.ciaLowerV p mkt.q lLb lUb i ∧
    net.ciaUpperV p mkt.q lLb lUb i ≤ lim.vMax i) ∧
  (∀ j : Fin N, lUb j ≤ lim.lMax j) ∧ (∀ i : Fin N, 0 ≤ s i)

/-- Robust Step 2 feasibility `(ROB-P2)`: Step 2 with disturbed net nodal injection
`p_i = ∑_m p_{m,i} - P_{L,i} + D_i^+`. -/
def IsRobP2Feasible (dPlus : Fin N → ℝ) (alloc : Fin M → Fin N → ℝ)
    (lLb lUb : Fin N → ℝ) : Prop :=
  let p := nodalAllocation alloc - mkt.pLoad + dPlus
  (∀ m i, alloc m i ≤ mkt.pBid m i) ∧ net.IsCIAFeasible x0 p mkt.q lLb lUb ∧
  (∀ i : Fin N, lim.vMin i ≤ net.ciaLowerV p mkt.q lLb lUb i ∧
    net.ciaUpperV p mkt.q lLb lUb i ≤ lim.vMax i) ∧ (∀ j : Fin N, lUb j ≤ lim.lMax j)

/-- Repaired robust Step 2 feasibility with `0 ≤ p_{m,i} ≤ p^{bid}_{m,i}`. -/
def IsRobP2NonnegFeasible (dPlus : Fin N → ℝ) (alloc : Fin M → Fin N → ℝ)
    (lLb lUb : Fin N → ℝ) : Prop :=
  mkt.IsRobP2Feasible net lim x0 dPlus alloc lLb lUb ∧ ∀ m i, 0 ≤ alloc m i

/-- Sound robust Step 2 feasibility using `IsCIASoundFeasible`. -/
def IsRobP2SoundFeasible (dPlus : Fin N → ℝ) (alloc : Fin M → Fin N → ℝ)
    (lLb lUb : Fin N → ℝ) : Prop :=
  let p := nodalAllocation alloc - mkt.pLoad + dPlus
  (∀ m i, alloc m i ≤ mkt.pBid m i) ∧ net.IsCIASoundFeasible x0 p mkt.q lLb lUb ∧
  (∀ i : Fin N, lim.vMin i ≤ net.ciaLowerV p mkt.q lLb lUb i ∧
    net.ciaUpperV p mkt.q lLb lUb i ≤ lim.vMax i) ∧ (∀ j : Fin N, lUb j ≤ lim.lMax j)

/-- Sound nonnegative robust Step 2 feasibility combining `IsCIASoundFeasible` and
`0 ≤ p_{m,i} ≤ p^{bid}_{m,i}`. -/
def IsRobP2SoundNonnegFeasible (dPlus : Fin N → ℝ) (alloc : Fin M → Fin N → ℝ)
    (lLb lUb : Fin N → ℝ) : Prop :=
  mkt.IsRobP2SoundFeasible net lim x0 dPlus alloc lLb lUb ∧ ∀ m i, 0 ≤ alloc m i

theorem isRobP1Feasible_iff (dPlus s lLb lUb : Fin N → ℝ) :
    mkt.IsRobP1Feasible net lim x0 dPlus s lLb lUb ↔
      let p := mkt.totalBidAtNode - mkt.pLoad - s + dPlus
      net.IsCIAFeasible x0 p mkt.q lLb lUb ∧
      (∀ i : Fin N, lim.vMin i ≤ net.ciaLowerV p mkt.q lLb lUb i ∧
        net.ciaUpperV p mkt.q lLb lUb i ≤ lim.vMax i) ∧
      (∀ j : Fin N, lUb j ≤ lim.lMax j) ∧ (∀ i : Fin N, 0 ≤ s i) := by rfl

theorem isRobP1SoundFeasible_iff (dPlus s lLb lUb : Fin N → ℝ) :
    mkt.IsRobP1SoundFeasible net lim x0 dPlus s lLb lUb ↔
      let p := mkt.totalBidAtNode - mkt.pLoad - s + dPlus
      net.IsCIASoundFeasible x0 p mkt.q lLb lUb ∧
      (∀ i : Fin N, lim.vMin i ≤ net.ciaLowerV p mkt.q lLb lUb i ∧
        net.ciaUpperV p mkt.q lLb lUb i ≤ lim.vMax i) ∧
      (∀ j : Fin N, lUb j ≤ lim.lMax j) ∧ (∀ i : Fin N, 0 ≤ s i) := by rfl

theorem isRobP2Feasible_iff (dPlus : Fin N → ℝ) (alloc : Fin M → Fin N → ℝ)
    (lLb lUb : Fin N → ℝ) :
    mkt.IsRobP2Feasible net lim x0 dPlus alloc lLb lUb ↔
      let p := nodalAllocation alloc - mkt.pLoad + dPlus
      (∀ m i, alloc m i ≤ mkt.pBid m i) ∧ net.IsCIAFeasible x0 p mkt.q lLb lUb ∧
      (∀ i : Fin N, lim.vMin i ≤ net.ciaLowerV p mkt.q lLb lUb i ∧
        net.ciaUpperV p mkt.q lLb lUb i ≤ lim.vMax i) ∧
      (∀ j : Fin N, lUb j ≤ lim.lMax j) := by rfl

theorem isRobP2NonnegFeasible_iff (dPlus : Fin N → ℝ) (alloc : Fin M → Fin N → ℝ)
    (lLb lUb : Fin N → ℝ) :
    mkt.IsRobP2NonnegFeasible net lim x0 dPlus alloc lLb lUb ↔
      mkt.IsRobP2Feasible net lim x0 dPlus alloc lLb lUb ∧ ∀ m i, 0 ≤ alloc m i := by rfl

theorem isRobP2SoundFeasible_iff (dPlus : Fin N → ℝ) (alloc : Fin M → Fin N → ℝ)
    (lLb lUb : Fin N → ℝ) :
    mkt.IsRobP2SoundFeasible net lim x0 dPlus alloc lLb lUb ↔
      let p := nodalAllocation alloc - mkt.pLoad + dPlus
      (∀ m i, alloc m i ≤ mkt.pBid m i) ∧ net.IsCIASoundFeasible x0 p mkt.q lLb lUb ∧
      (∀ i : Fin N, lim.vMin i ≤ net.ciaLowerV p mkt.q lLb lUb i ∧
        net.ciaUpperV p mkt.q lLb lUb i ≤ lim.vMax i) ∧
      (∀ j : Fin N, lUb j ≤ lim.lMax j) := by rfl

theorem isRobP2SoundNonnegFeasible_iff (dPlus : Fin N → ℝ) (alloc : Fin M → Fin N → ℝ)
    (lLb lUb : Fin N → ℝ) :
    mkt.IsRobP2SoundNonnegFeasible net lim x0 dPlus alloc lLb lUb ↔
      mkt.IsRobP2SoundFeasible net lim x0 dPlus alloc lLb lUb ∧ ∀ m i, 0 ≤ alloc m i := by rfl

/-- Disturbance-shift equivalence between `IsRobP1Feasible` and deterministic `IsP1Feasible`. -/
theorem isRobP1Feasible_iff_withDisturbance (dPlus s lLb lUb : Fin N → ℝ) :
    mkt.IsRobP1Feasible net lim x0 dPlus s lLb lUb ↔
      (mkt.withDisturbance dPlus).IsP1Feasible net lim x0 s lLb lUb := by
  rw [isRobP1Feasible_iff, isP1Feasible_iff, mkt.p1NetInjection_withDisturbance dPlus s,
    withDisturbance_q]

/-- Disturbance-shift equivalence between `IsRobP1SoundFeasible` and `IsP1SoundFeasible`. -/
theorem isRobP1SoundFeasible_iff_withDisturbance (dPlus s lLb lUb : Fin N → ℝ) :
    mkt.IsRobP1SoundFeasible net lim x0 dPlus s lLb lUb ↔
      (mkt.withDisturbance dPlus).IsP1SoundFeasible net lim x0 s lLb lUb := by
  rw [isRobP1SoundFeasible_iff, isP1SoundFeasible_iff, mkt.p1NetInjection_withDisturbance dPlus s,
    withDisturbance_q]

/-- Disturbance-shift equivalence between `IsRobP2Feasible` and deterministic `IsP2Feasible`. -/
theorem isRobP2Feasible_iff_withDisturbance (dPlus : Fin N → ℝ) (alloc : Fin M → Fin N → ℝ)
    (lLb lUb : Fin N → ℝ) :
    mkt.IsRobP2Feasible net lim x0 dPlus alloc lLb lUb ↔
      (mkt.withDisturbance dPlus).IsP2Feasible net lim x0 alloc lLb lUb := by
  rw [isRobP2Feasible_iff, isP2Feasible_iff, mkt.p2NetInjection_withDisturbance dPlus alloc,
    withDisturbance_pBid, withDisturbance_q]

/-- Disturbance-shift equivalence between `IsRobP2NonnegFeasible` and `IsP2NonnegFeasible`. -/
theorem isRobP2NonnegFeasible_iff_withDisturbance (dPlus : Fin N → ℝ)
    (alloc : Fin M → Fin N → ℝ) (lLb lUb : Fin N → ℝ) :
    mkt.IsRobP2NonnegFeasible net lim x0 dPlus alloc lLb lUb ↔
      (mkt.withDisturbance dPlus).IsP2NonnegFeasible net lim x0 alloc lLb lUb := by
  rw [isRobP2NonnegFeasible_iff, isP2NonnegFeasible_iff, isRobP2Feasible_iff_withDisturbance]

/-- Disturbance-shift equivalence between `IsRobP2SoundFeasible` and `IsP2SoundFeasible`. -/
theorem isRobP2SoundFeasible_iff_withDisturbance (dPlus : Fin N → ℝ) (alloc : Fin M → Fin N → ℝ)
    (lLb lUb : Fin N → ℝ) :
    mkt.IsRobP2SoundFeasible net lim x0 dPlus alloc lLb lUb ↔
      (mkt.withDisturbance dPlus).IsP2SoundFeasible net lim x0 alloc lLb lUb := by
  rw [isRobP2SoundFeasible_iff, isP2SoundFeasible_iff,
    mkt.p2NetInjection_withDisturbance dPlus alloc, withDisturbance_pBid, withDisturbance_q]

/-- Disturbance-shift equivalence between `IsRobP2SoundNonnegFeasible` and
`IsP2SoundNonnegFeasible`. -/
theorem isRobP2SoundNonnegFeasible_iff_withDisturbance (dPlus : Fin N → ℝ)
    (alloc : Fin M → Fin N → ℝ) (lLb lUb : Fin N → ℝ) :
    mkt.IsRobP2SoundNonnegFeasible net lim x0 dPlus alloc lLb lUb ↔
      (mkt.withDisturbance dPlus).IsP2SoundNonnegFeasible net lim x0 alloc lLb lUb := by
  rw [isRobP2SoundNonnegFeasible_iff, isP2SoundNonnegFeasible_iff,
    isRobP2SoundFeasible_iff_withDisturbance]

end MarketDefs

/-- Every `IsRobP1SoundFeasible` certificate is also `IsRobP1Feasible`. -/
theorem IsRobP1SoundFeasible.toIsRobP1Feasible {net : RadialNetwork N}
    {lim : RadialNetwork.NetworkLimits N} {x0 : Fin N → NominalBranchPoint}
    {dPlus s lLb lUb : Fin N → ℝ} (h : mkt.IsRobP1SoundFeasible net lim x0 dPlus s lLb lUb) :
    mkt.IsRobP1Feasible net lim x0 dPlus s lLb lUb :=
  ⟨h.1.toIsCIAFeasible, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Every `IsRobP2SoundFeasible` tuple is also `IsRobP2Feasible`. -/
theorem IsRobP2SoundFeasible.toIsRobP2Feasible {net : RadialNetwork N}
    {lim : RadialNetwork.NetworkLimits N} {x0 : Fin N → NominalBranchPoint}
    {dPlus : Fin N → ℝ} {alloc : Fin M → Fin N → ℝ} {lLb lUb : Fin N → ℝ}
    (h : mkt.IsRobP2SoundFeasible net lim x0 dPlus alloc lLb lUb) :
    mkt.IsRobP2Feasible net lim x0 dPlus alloc lLb lUb :=
  ⟨h.1, h.2.1.toIsCIAFeasible, h.2.2.1, h.2.2.2⟩

/-- Every `IsRobP2SoundNonnegFeasible` tuple is also `IsRobP2NonnegFeasible`. -/
theorem IsRobP2SoundNonnegFeasible.toIsRobP2NonnegFeasible {net : RadialNetwork N}
    {lim : RadialNetwork.NetworkLimits N} {x0 : Fin N → NominalBranchPoint}
    {dPlus : Fin N → ℝ} {alloc : Fin M → Fin N → ℝ} {lLb lUb : Fin N → ℝ}
    (h : mkt.IsRobP2SoundNonnegFeasible net lim x0 dPlus alloc lLb lUb) :
    mkt.IsRobP2NonnegFeasible net lim x0 dPlus alloc lLb lUb :=
  ⟨h.1.toIsRobP2Feasible mkt, h.2⟩

/-- Exact *DistFlow* voltage/current admissibility of any `IsRobP2Feasible` allocation under
realized disturbance `dPlus` when `lim.lMin = 0` and `lLb ≤ l ≤ lUb`. -/
theorem IsRobP2Feasible.distFlow_admissible {net : RadialNetwork N}
    {lim : RadialNetwork.NetworkLimits N} {x0 : Fin N → NominalBranchPoint}
    {dPlus : Fin N → ℝ} {alloc : Fin M → Fin N → ℝ} {lLb lUb v P Q l : Fin N → ℝ}
    (hrob : mkt.IsRobP2Feasible net lim x0 dPlus alloc lLb lUb) (hlMin : ∀ j, lim.lMin j = 0)
    (hsol : net.IsDistFlowSolution (nodalAllocation alloc - mkt.pLoad + dPlus) mkt.q v P Q l)
    (hlo : ∀ j, lLb j ≤ l j) (hhi : ∀ j, l j ≤ lUb j) :
    (∀ i : Fin N, lim.vMin i ≤ v i ∧ v i ≤ lim.vMax i) ∧
    (∀ j : Fin N, lim.lMin j ≤ l j ∧ l j ≤ lim.lMax j) := by
  have hp2 := (mkt.isRobP2Feasible_iff_withDisturbance net lim x0 dPlus alloc lLb lUb).mp hrob
  have hsol' : net.IsDistFlowSolution ((mkt.withDisturbance dPlus).p2NetInjection alloc)
      (mkt.withDisturbance dPlus).q v P Q l := by
    simpa only [mkt.p2NetInjection_withDisturbance dPlus alloc, withDisturbance_q] using hsol
  exact hp2.distFlow_admissible (mkt.withDisturbance dPlus) hlMin hsol' hlo hhi

/-- Exact *DistFlow* voltage/current admissibility of any `IsRobP2SoundFeasible` allocation under
realized disturbance `dPlus` when `lim.lMin = 0` and `lLb ≤ l ≤ lUb`. -/
theorem IsRobP2SoundFeasible.distFlow_admissible {net : RadialNetwork N}
    {lim : RadialNetwork.NetworkLimits N} {x0 : Fin N → NominalBranchPoint}
    {dPlus : Fin N → ℝ} {alloc : Fin M → Fin N → ℝ} {lLb lUb v P Q l : Fin N → ℝ}
    (hrob : mkt.IsRobP2SoundFeasible net lim x0 dPlus alloc lLb lUb)
    (hlMin : ∀ j, lim.lMin j = 0)
    (hsol : net.IsDistFlowSolution (nodalAllocation alloc - mkt.pLoad + dPlus) mkt.q v P Q l)
    (hlo : ∀ j, lLb j ≤ l j) (hhi : ∀ j, l j ≤ lUb j) :
    (∀ i : Fin N, lim.vMin i ≤ v i ∧ v i ≤ lim.vMax i) ∧
    (∀ j : Fin N, lim.lMin j ≤ l j ∧ l j ≤ lim.lMax j) :=
  (hrob.toIsRobP2Feasible mkt).distFlow_admissible mkt hlMin hsol hlo hhi

/-- Exact nonlinear `(NLP)` existence bridge from `IsRobP1SoundFeasible` under realized
disturbance `dPlus` when `lim.lMin = 0` and `(x0 j).v0 ≤ V⁻`. -/
theorem IsRobP1SoundFeasible.exists_isNLPFeasible {net : RadialNetwork N}
    {lim : RadialNetwork.NetworkLimits N} {x0 : Fin N → NominalBranchPoint}
    {dPlus s lLb lUb : Fin N → ℝ}
    (hrob : mkt.IsRobP1SoundFeasible net lim x0 dPlus s lLb lUb)
    (hlMin : ∀ j, lim.lMin j = 0)
    (hv0 : ∀ j, (x0 j).v0 ≤
      net.ciaLowerV (mkt.totalBidAtNode - mkt.pLoad - s + dPlus) mkt.q lLb lUb j) :
    ∃ v P Q l : Fin N → ℝ,
      net.IsNLPFeasible lim mkt.totalBidAtNode (mkt.pLoad - dPlus) mkt.q s v P Q l := by
  have hp1 := (mkt.isRobP1SoundFeasible_iff_withDisturbance net lim x0 dPlus s lLb lUb).mp hrob
  have hv0' : ∀ j, (x0 j).v0 ≤
      net.ciaLowerV ((mkt.withDisturbance dPlus).p1NetInjection s)
        (mkt.withDisturbance dPlus).q lLb lUb j := by
    simpa only [mkt.p1NetInjection_withDisturbance dPlus s, withDisturbance_q] using hv0
  simpa only [withDisturbance_totalBidAtNode, withDisturbance_pLoad, withDisturbance_q] using
    hp1.exists_isNLPFeasible (mkt.withDisturbance dPlus) hlMin hv0'

/-- Exact nonlinear *DistFlow* existence and admissibility of any `IsRobP2SoundFeasible`
allocation under realized disturbance `dPlus` when `lim.lMin = 0` and `(x0 j).v0 ≤ V⁻`. -/
theorem IsRobP2SoundFeasible.exists_distFlow_admissible {net : RadialNetwork N}
    {lim : RadialNetwork.NetworkLimits N} {x0 : Fin N → NominalBranchPoint}
    {dPlus : Fin N → ℝ} {alloc : Fin M → Fin N → ℝ} {lLb lUb : Fin N → ℝ}
    (hrob : mkt.IsRobP2SoundFeasible net lim x0 dPlus alloc lLb lUb)
    (hlMin : ∀ j, lim.lMin j = 0)
    (hv0 : ∀ j, (x0 j).v0 ≤
      net.ciaLowerV (nodalAllocation alloc - mkt.pLoad + dPlus) mkt.q lLb lUb j) :
    ∃ v P Q l : Fin N → ℝ,
      net.IsDistFlowSolution (nodalAllocation alloc - mkt.pLoad + dPlus) mkt.q v P Q l ∧
      (∀ i : Fin N, lim.vMin i ≤ v i ∧ v i ≤ lim.vMax i) ∧
      (∀ j : Fin N, lim.lMin j ≤ l j ∧ l j ≤ lim.lMax j) := by
  have hp2 :=
    (mkt.isRobP2SoundFeasible_iff_withDisturbance net lim x0 dPlus alloc lLb lUb).mp hrob
  have hv0' : ∀ j, (x0 j).v0 ≤
      net.ciaLowerV ((mkt.withDisturbance dPlus).p2NetInjection alloc)
        (mkt.withDisturbance dPlus).q lLb lUb j := by
    simpa only [mkt.p2NetInjection_withDisturbance dPlus alloc, withDisturbance_q] using hv0
  simpa only [mkt.p2NetInjection_withDisturbance dPlus alloc, withDisturbance_q] using
    hp2.exists_distFlow_admissible (mkt.withDisturbance dPlus) hlMin hv0'

/-! ### Convexity, Ray Admissibility, and Capacity-Reserve Comparisons -/

private theorem convex_of_pred_iff {α : Type*} [AddCommMonoid α] [Module ℝ α]
    {P Q : α → Prop} (hiff : ∀ x, P x ↔ Q x) (hQ : Convex ℝ {x : α | Q x}) :
    Convex ℝ {x : α | P x} := by
  have hEq : {x : α | P x} = {x : α | Q x} := Set.ext hiff
  rw [hEq]; exact hQ

private theorem ciaLowerV_combo_fixedQ (net : RadialNetwork N) {a b : ℝ} (hab : a + b = 1)
    (p₁ p₂ q lb₁ lb₂ ub₁ ub₂ : Fin N → ℝ) (i : Fin N) :
    net.ciaLowerV (a • p₁ + b • p₂) q (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) i =
      a * net.ciaLowerV p₁ q lb₁ ub₁ i + b * net.ciaLowerV p₂ q lb₂ ub₂ i := by
  simp only [RadialNetwork.ciaLowerV_def, Matrix.mulVec_add, Matrix.mulVec_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(net.v0 + (net.matrixMq *ᵥ q) i) * hab

private theorem ciaUpperV_combo_fixedQ (net : RadialNetwork N) {a b : ℝ} (hab : a + b = 1)
    (p₁ p₂ q lb₁ lb₂ ub₁ ub₂ : Fin N → ℝ) (i : Fin N) :
    net.ciaUpperV (a • p₁ + b • p₂) q (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) i =
      a * net.ciaUpperV p₁ q lb₁ ub₁ i + b * net.ciaUpperV p₂ q lb₂ ub₂ i := by
  simp only [RadialNetwork.ciaUpperV_def, Matrix.mulVec_add, Matrix.mulVec_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(net.v0 + (net.matrixMq *ᵥ q) i) * hab

private theorem affine_le_combo {x₁ x₂ c a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx₁ : x₁ ≤ c) (hx₂ : x₂ ≤ c) : a * x₁ + b * x₂ ≤ c := by
  have hc : c = a * c + b * c := by linear_combination -c * hab
  linarith [mul_le_mul_of_nonneg_left hx₁ ha, mul_le_mul_of_nonneg_left hx₂ hb]

private theorem affine_ge_combo {x₁ x₂ c a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx₁ : c ≤ x₁) (hx₂ : c ≤ x₂) : c ≤ a * x₁ + b * x₂ := by
  linarith [affine_le_combo ha hb hab (neg_le_neg hx₁) (neg_le_neg hx₂)]

private theorem envelope_limits_combo (net : RadialNetwork N) (lim : RadialNetwork.NetworkLimits N)
    {p₁ p₂ q lb₁ ub₁ lb₂ ub₂ : Fin N → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hv₁ : ∀ i, lim.vMin i ≤ net.ciaLowerV p₁ q lb₁ ub₁ i ∧
      net.ciaUpperV p₁ q lb₁ ub₁ i ≤ lim.vMax i)
    (hv₂ : ∀ i, lim.vMin i ≤ net.ciaLowerV p₂ q lb₂ ub₂ i ∧
      net.ciaUpperV p₂ q lb₂ ub₂ i ≤ lim.vMax i)
    (hl₁ : ∀ j, ub₁ j ≤ lim.lMax j) (hl₂ : ∀ j, ub₂ j ≤ lim.lMax j) :
    (∀ i, lim.vMin i ≤ net.ciaLowerV (a • p₁ + b • p₂) q (a • lb₁ + b • lb₂)
        (a • ub₁ + b • ub₂) i ∧
      net.ciaUpperV (a • p₁ + b • p₂) q (a • lb₁ + b • lb₂)
        (a • ub₁ + b • ub₂) i ≤ lim.vMax i) ∧
    (∀ j, (a • ub₁ + b • ub₂) j ≤ lim.lMax j) :=
  ⟨fun i ↦
    ⟨by rw [ciaLowerV_combo_fixedQ net hab]; exact affine_ge_combo ha hb hab (hv₁ i).1 (hv₂ i).1,
     by rw [ciaUpperV_combo_fixedQ net hab]; exact affine_le_combo ha hb hab (hv₁ i).2 (hv₂ i).2⟩,
   fun j ↦ affine_le_combo ha hb hab (hl₁ j) (hl₂ j)⟩

private theorem ray_injection_combo (dPlus : Fin N → ℝ) (alloc : Fin M → Fin N → ℝ) (t : ℝ) :
    nodalAllocation (t • alloc) - mkt.pLoad + t • dPlus =
      (1 - t) • (nodalAllocation (0 : Fin M → Fin N → ℝ) - mkt.pLoad + 0) +
      t • (nodalAllocation alloc - mkt.pLoad + dPlus) := by
  ext i; simp only [nodalAllocation_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul, Finset.sum_const_zero, ← Finset.mul_sum]; ring

private theorem ray_bid_le {alloc : Fin M → Fin N → ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h0 : ∀ m i, (0 : Fin M → Fin N → ℝ) m i ≤ mkt.pBid m i)
    (h1 : ∀ m i, alloc m i ≤ mkt.pBid m i) (m : Fin M) (i : Fin N) :
    (t • alloc) m i ≤ mkt.pBid m i := by
  simp only [Pi.smul_apply, smul_eq_mul]
  have h0' := h0 m i; simp only [Pi.zero_apply] at h0'
  linarith [affine_le_combo (sub_nonneg.mpr ht1) ht0 (by ring) h0' (h1 m i)]

private theorem fixed_vec_combo (v : Fin N → ℝ) {a b : ℝ} (hab : a + b = 1) :
    v = a • v + b • v := by
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination -v i * hab

private theorem p2NetInjection_add_reserve {dPlus : Fin N → ℝ}
    (alloc reserve : Fin M → Fin N → ℝ) (hres_sum : ∀ i, nodalAllocation reserve i = dPlus i) :
    mkt.p2NetInjection (alloc + reserve) = nodalAllocation alloc - mkt.pLoad + dPlus := by
  ext i; simp only [p2NetInjection_def, nodalAllocation_def, Pi.add_apply, Pi.sub_apply,
    Finset.sum_add_distrib]
  have hr : ∑ m : Fin M, reserve m i = dPlus i := by
    simpa only [nodalAllocation_def] using hres_sum i
  rw [hr]; ring

private theorem p2Objective_add (alloc reserve : Fin M → Fin N → ℝ) :
    mkt.p2Objective (alloc + reserve) = mkt.p2Objective alloc + mkt.p2Objective reserve := by
  simp only [p2Objective_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

section MarketProperties

variable (net : RadialNetwork N) (lim : RadialNetwork.NetworkLimits N)
  (x0 : Fin N → NominalBranchPoint)

/-- Convexity of the robust Step 1 feasible set. -/
theorem convex_isRobP1Feasible (dPlus : Fin N → ℝ) :
    Convex ℝ {t : P1Tuple N | mkt.IsRobP1Feasible net lim x0 dPlus t.1 t.2.1 t.2.2} :=
  convex_of_pred_iff
    (fun t ↦ mkt.isRobP1Feasible_iff_withDisturbance net lim x0 dPlus t.1 t.2.1 t.2.2)
    ((mkt.withDisturbance dPlus).convex_isP1Feasible net lim x0)

/-- Convexity of the sound robust Step 1 feasible set. -/
theorem convex_isRobP1SoundFeasible (dPlus : Fin N → ℝ) :
    Convex ℝ {t : P1Tuple N | mkt.IsRobP1SoundFeasible net lim x0 dPlus t.1 t.2.1 t.2.2} :=
  convex_of_pred_iff
    (fun t ↦ mkt.isRobP1SoundFeasible_iff_withDisturbance net lim x0 dPlus t.1 t.2.1 t.2.2)
    ((mkt.withDisturbance dPlus).convex_isP1SoundFeasible net lim x0)

/-- Convexity of the robust Step 2 feasible set. -/
theorem convex_isRobP2Feasible (dPlus : Fin N → ℝ) :
    Convex ℝ {t : P2Tuple N M | mkt.IsRobP2Feasible net lim x0 dPlus t.1 t.2.1 t.2.2} :=
  convex_of_pred_iff
    (fun t ↦ mkt.isRobP2Feasible_iff_withDisturbance net lim x0 dPlus t.1 t.2.1 t.2.2)
    ((mkt.withDisturbance dPlus).convex_isP2Feasible net lim x0)

/-- Convexity of the repaired nonnegative robust Step 2 feasible set. -/
theorem convex_isRobP2NonnegFeasible (dPlus : Fin N → ℝ) :
    Convex ℝ {t : P2Tuple N M | mkt.IsRobP2NonnegFeasible net lim x0 dPlus t.1 t.2.1 t.2.2} :=
  convex_of_pred_iff
    (fun t ↦ mkt.isRobP2NonnegFeasible_iff_withDisturbance net lim x0 dPlus t.1 t.2.1 t.2.2)
    ((mkt.withDisturbance dPlus).convex_isP2NonnegFeasible net lim x0)

/-- Convexity of the sound robust Step 2 feasible set. -/
theorem convex_isRobP2SoundFeasible (dPlus : Fin N → ℝ) :
    Convex ℝ {t : P2Tuple N M | mkt.IsRobP2SoundFeasible net lim x0 dPlus t.1 t.2.1 t.2.2} :=
  convex_of_pred_iff
    (fun t ↦ mkt.isRobP2SoundFeasible_iff_withDisturbance net lim x0 dPlus t.1 t.2.1 t.2.2)
    ((mkt.withDisturbance dPlus).convex_isP2SoundFeasible net lim x0)

/-- Convexity of the sound nonnegative robust Step 2 feasible set. -/
theorem convex_isRobP2SoundNonnegFeasible (dPlus : Fin N → ℝ) :
    Convex ℝ
      {t : P2Tuple N M | mkt.IsRobP2SoundNonnegFeasible net lim x0 dPlus t.1 t.2.1 t.2.2} :=
  convex_of_pred_iff
    (fun t ↦ mkt.isRobP2SoundNonnegFeasible_iff_withDisturbance net lim x0 dPlus t.1 t.2.1 t.2.2)
    ((mkt.withDisturbance dPlus).convex_isP2SoundNonnegFeasible net lim x0)

/-- **Robustness-envelope admissibility theorem**: Convex ray interpolation `(t • alloc)` along
`(t • D⁺)` for `t ∈ [0, 1]` preserves `IsRobP2Feasible`. -/
theorem robP2_ray_admissible {dPlus : Fin N → ℝ} {alloc : Fin M → Fin N → ℝ}
    {lLb₀ lUb₀ lLb₁ lUb₁ : Fin N → ℝ} (hbase : mkt.IsRobP2Feasible net lim x0 0 0 lLb₀ lUb₀)
    (hrob : mkt.IsRobP2Feasible net lim x0 dPlus alloc lLb₁ lUb₁)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    mkt.IsRobP2Feasible net lim x0 (t • dPlus) (t • alloc)
      ((1 - t) • lLb₀ + t • lLb₁) ((1 - t) • lUb₀ + t • lUb₁) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hab : (1 - t) + t = 1 := by ring
  have hp := mkt.ray_injection_combo dPlus alloc t
  have hcia := RadialNetwork.IsCIAFeasible.convex_combo net hbase.2.1 hrob.2.1 h1t ht0 hab
  rw [← hp, ← fixed_vec_combo mkt.q hab] at hcia
  have henv := envelope_limits_combo net lim h1t ht0 hab
    hbase.2.2.1 hrob.2.2.1 hbase.2.2.2 hrob.2.2.2
  rw [← hp] at henv
  exact ⟨mkt.ray_bid_le ht0 ht1 hbase.1 hrob.1, hcia, henv.1, henv.2⟩

/-- **Repaired robustness-envelope admissibility theorem**: Convex ray interpolation `(t • alloc)`
along `(t • dPlus)` for `t ∈ [0, 1]` preserves `IsRobP2NonnegFeasible`. -/
theorem robP2Nonneg_ray_admissible {dPlus : Fin N → ℝ} {alloc : Fin M → Fin N → ℝ}
    {lLb₀ lUb₀ lLb₁ lUb₁ : Fin N → ℝ}
    (hbase : mkt.IsRobP2NonnegFeasible net lim x0 0 0 lLb₀ lUb₀)
    (hrob : mkt.IsRobP2NonnegFeasible net lim x0 dPlus alloc lLb₁ lUb₁)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    mkt.IsRobP2NonnegFeasible net lim x0 (t • dPlus) (t • alloc)
      ((1 - t) • lLb₀ + t • lLb₁) ((1 - t) • lUb₀ + t • lUb₁) :=
  ⟨mkt.robP2_ray_admissible net lim x0 hbase.1 hrob.1 ht0 ht1,
   fun m i ↦ mul_nonneg ht0 (hrob.2 m i)⟩

/-- **Sound robustness-envelope admissibility theorem**: Convex ray interpolation `(t • alloc)`
along `(t • dPlus)` for `t ∈ [0, 1]` preserves `IsRobP2SoundFeasible`. -/
theorem robP2Sound_ray_admissible {dPlus : Fin N → ℝ} {alloc : Fin M → Fin N → ℝ}
    {lLb₀ lUb₀ lLb₁ lUb₁ : Fin N → ℝ}
    (hbase : mkt.IsRobP2SoundFeasible net lim x0 0 0 lLb₀ lUb₀)
    (hrob : mkt.IsRobP2SoundFeasible net lim x0 dPlus alloc lLb₁ lUb₁)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    mkt.IsRobP2SoundFeasible net lim x0 (t • dPlus) (t • alloc)
      ((1 - t) • lLb₀ + t • lLb₁) ((1 - t) • lUb₀ + t • lUb₁) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hab : (1 - t) + t = 1 := by ring
  have hp := mkt.ray_injection_combo dPlus alloc t
  have hcia := RadialNetwork.IsCIASoundFeasible.convex_combo net hbase.2.1 hrob.2.1 h1t ht0 hab
  rw [← hp, ← fixed_vec_combo mkt.q hab] at hcia
  have henv := envelope_limits_combo net lim h1t ht0 hab
    hbase.2.2.1 hrob.2.2.1 hbase.2.2.2 hrob.2.2.2
  rw [← hp] at henv
  exact ⟨mkt.ray_bid_le ht0 ht1 hbase.1 hrob.1, hcia, henv.1, henv.2⟩

/-- **Sound nonnegative robustness-envelope admissibility theorem**: Convex ray interpolation
`(t • alloc)` along `(t • dPlus)` for `t ∈ [0, 1]` preserves `IsRobP2SoundNonnegFeasible`. -/
theorem robP2SoundNonneg_ray_admissible {dPlus : Fin N → ℝ} {alloc : Fin M → Fin N → ℝ}
    {lLb₀ lUb₀ lLb₁ lUb₁ : Fin N → ℝ}
    (hbase : mkt.IsRobP2SoundNonnegFeasible net lim x0 0 0 lLb₀ lUb₀)
    (hrob : mkt.IsRobP2SoundNonnegFeasible net lim x0 dPlus alloc lLb₁ lUb₁)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    mkt.IsRobP2SoundNonnegFeasible net lim x0 (t • dPlus) (t • alloc)
      ((1 - t) • lLb₀ + t • lLb₁) ((1 - t) • lUb₀ + t • lUb₁) :=
  ⟨mkt.robP2Sound_ray_admissible net lim x0 hbase.1 hrob.1 ht0 ht1,
   fun m i ↦ mul_nonneg ht0 (hrob.2 m i)⟩

/-- **Exact nonlinear ray-admissibility theorem**: if both the zero-disturbance base point and
the full-disturbance robust allocation satisfy `IsRobP2SoundNonnegFeasible` and the overvoltage
condition `(x0 j).v0 ≤ V⁻`, then for every scaling `t ∈ [0, 1]` the scaled allocation
`t • alloc` under realized disturbance `t • dPlus` admits an **exact nonlinear AC *DistFlow*
solution** `(v, P, Q, l)` within all operational limits. -/
theorem robP2SoundNonneg_ray_exists_distFlow_admissible {dPlus : Fin N → ℝ}
    {alloc : Fin M → Fin N → ℝ} {lLb₀ lUb₀ lLb₁ lUb₁ : Fin N → ℝ}
    (hbase : mkt.IsRobP2SoundNonnegFeasible net lim x0 0 0 lLb₀ lUb₀)
    (hrob : mkt.IsRobP2SoundNonnegFeasible net lim x0 dPlus alloc lLb₁ lUb₁)
    (hlMin : ∀ j, lim.lMin j = 0)
    (hv0_base : ∀ j, (x0 j).v0 ≤
      net.ciaLowerV (nodalAllocation (0 : Fin M → Fin N → ℝ) - mkt.pLoad + 0)
        mkt.q lLb₀ lUb₀ j)
    (hv0_rob : ∀ j, (x0 j).v0 ≤
      net.ciaLowerV (nodalAllocation alloc - mkt.pLoad + dPlus) mkt.q lLb₁ lUb₁ j)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ v P Q l : Fin N → ℝ,
      net.IsDistFlowSolution
        (nodalAllocation (t • alloc) - mkt.pLoad + t • dPlus) mkt.q v P Q l ∧
      (∀ i : Fin N, lim.vMin i ≤ v i ∧ v i ≤ lim.vMax i) ∧
      (∀ j : Fin N, lim.lMin j ≤ l j ∧ l j ≤ lim.lMax j) := by
  have hray := mkt.robP2SoundNonneg_ray_admissible net lim x0 hbase hrob ht0 ht1
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hab : (1 - t) + t = 1 := by ring
  have hv0_ray : ∀ j, (x0 j).v0 ≤
      net.ciaLowerV (nodalAllocation (t • alloc) - mkt.pLoad + t • dPlus) mkt.q
        ((1 - t) • lLb₀ + t • lLb₁) ((1 - t) • lUb₀ + t • lUb₁) j := by
    intro j
    rw [mkt.ray_injection_combo dPlus alloc t, ciaLowerV_combo_fixedQ net hab]
    exact affine_ge_combo h1t ht0 hab (hv0_base j) (hv0_rob j)
  exact hray.1.exists_distFlow_admissible mkt hlMin hv0_ray

/-- **Capacity-reserve comparison between robust Step 2 and deterministic Step 2**:
Absorbing `D⁺` into unused bid headroom `reserve` yields an `IsP2Feasible` allocation
`alloc + reserve` with additive objective `p2Objective alloc + p2Objective reserve`. -/
theorem robP2_feasible_yields_det_P2_with_reserve {dPlus : Fin N → ℝ}
    {alloc reserve : Fin M → Fin N → ℝ} {lLb lUb : Fin N → ℝ}
    (hrob : mkt.IsRobP2Feasible net lim x0 dPlus alloc lLb lUb)
    (hres_sum : ∀ i, nodalAllocation reserve i = dPlus i)
    (hres_bid : ∀ m i, alloc m i + reserve m i ≤ mkt.pBid m i) :
    mkt.IsP2Feasible net lim x0 (alloc + reserve) lLb lUb ∧
    mkt.p2Objective (alloc + reserve) = mkt.p2Objective alloc + mkt.p2Objective reserve := by
  have hp := mkt.p2NetInjection_add_reserve alloc reserve hres_sum
  rw [isP2Feasible_iff]
  exact ⟨⟨hres_bid, hp ▸ hrob.2.1, hp ▸ hrob.2.2.1, hrob.2.2.2⟩,
    mkt.p2Objective_add alloc reserve⟩

/-- **Repaired capacity-reserve comparison between `IsRobP2NonnegFeasible` and
`IsP2NonnegFeasible`**: When `reserve ≥ 0` absorbs `D⁺` within bid headroom, `alloc + reserve` is
`IsP2NonnegFeasible` with additive objective `p2Objective alloc + p2Objective reserve`. -/
theorem robP2Nonneg_feasible_yields_det_P2_with_reserve {dPlus : Fin N → ℝ}
    {alloc reserve : Fin M → Fin N → ℝ} {lLb lUb : Fin N → ℝ}
    (hrob : mkt.IsRobP2NonnegFeasible net lim x0 dPlus alloc lLb lUb)
    (hres_nonneg : ∀ m i, 0 ≤ reserve m i)
    (hres_sum : ∀ i, nodalAllocation reserve i = dPlus i)
    (hres_bid : ∀ m i, alloc m i + reserve m i ≤ mkt.pBid m i) :
    mkt.IsP2NonnegFeasible net lim x0 (alloc + reserve) lLb lUb ∧
    mkt.p2Objective (alloc + reserve) = mkt.p2Objective alloc + mkt.p2Objective reserve := by
  have hbase := mkt.robP2_feasible_yields_det_P2_with_reserve net lim x0 hrob.1 hres_sum hres_bid
  rw [isP2NonnegFeasible_iff]
  exact ⟨⟨hbase.1, fun m i ↦ add_nonneg (hrob.2 m i) (hres_nonneg m i)⟩, hbase.2⟩

/-- **Sound capacity-reserve comparison between `IsRobP2SoundFeasible` and
`IsP2SoundFeasible`**: Absorbing `D⁺` into unused bid headroom `reserve` yields an
`IsP2SoundFeasible` allocation `alloc + reserve` with additive objective. -/
theorem robP2Sound_feasible_yields_det_P2_with_reserve {dPlus : Fin N → ℝ}
    {alloc reserve : Fin M → Fin N → ℝ} {lLb lUb : Fin N → ℝ}
    (hrob : mkt.IsRobP2SoundFeasible net lim x0 dPlus alloc lLb lUb)
    (hres_sum : ∀ i, nodalAllocation reserve i = dPlus i)
    (hres_bid : ∀ m i, alloc m i + reserve m i ≤ mkt.pBid m i) :
    mkt.IsP2SoundFeasible net lim x0 (alloc + reserve) lLb lUb ∧
    mkt.p2Objective (alloc + reserve) = mkt.p2Objective alloc + mkt.p2Objective reserve := by
  have hp := mkt.p2NetInjection_add_reserve alloc reserve hres_sum
  rw [isP2SoundFeasible_iff]
  exact ⟨⟨hres_bid, hp ▸ hrob.2.1, hp ▸ hrob.2.2.1, hrob.2.2.2⟩,
    mkt.p2Objective_add alloc reserve⟩

/-- **Sound nonnegative capacity-reserve comparison between `IsRobP2SoundNonnegFeasible` and
`IsP2SoundNonnegFeasible`**: When `reserve ≥ 0` absorbs `D⁺` within bid headroom, `alloc + reserve`
is `IsP2SoundNonnegFeasible` with additive objective `p2Objective alloc + p2Objective reserve`. -/
theorem robP2SoundNonneg_feasible_yields_det_P2_with_reserve {dPlus : Fin N → ℝ}
    {alloc reserve : Fin M → Fin N → ℝ} {lLb lUb : Fin N → ℝ}
    (hrob : mkt.IsRobP2SoundNonnegFeasible net lim x0 dPlus alloc lLb lUb)
    (hres_nonneg : ∀ m i, 0 ≤ reserve m i)
    (hres_sum : ∀ i, nodalAllocation reserve i = dPlus i)
    (hres_bid : ∀ m i, alloc m i + reserve m i ≤ mkt.pBid m i) :
    mkt.IsP2SoundNonnegFeasible net lim x0 (alloc + reserve) lLb lUb ∧
    mkt.p2Objective (alloc + reserve) = mkt.p2Objective alloc + mkt.p2Objective reserve := by
  have hbase :=
    mkt.robP2Sound_feasible_yields_det_P2_with_reserve net lim x0 hrob.1 hres_sum hres_bid
  rw [isP2SoundNonnegFeasible_iff]
  exact ⟨⟨hbase.1, fun m i ↦ add_nonneg (hrob.2 m i) (hres_nonneg m i)⟩, hbase.2⟩

end MarketProperties

end AggregatorMarket

end

end Papers.arxiv_2207_04528
