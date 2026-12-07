module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Letif Mones, Sean Lovett, "A General
   Stochastic Optimization Framework for Convergence Bidding", arXiv:2210.06543,
   https://arxiv.org/abs/2210.06543. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Bid Curves, Cleared Revenue, and Constraint Sets for Convergence Bidding

Formalization of the foundational bid-curve representations, clearing mechanics, nodal position
classifications, financial revenue functional, convex volume and price constraint sets, and
daily-to-hourly multi-node reduction from Mones and Lovett,
"A General Stochastic Optimization Framework for Convergence Bidding" (`arXiv:2210.06543v4`).

## Main declarations

- **Bid structure and sign validity**: `ConvergenceBid`, `IsValidBid`, `isValidBid_def`,
  `isValidBid_iff`, `IsValidBid.supplyVol_nonneg`, `IsValidBid.demandVol_nonpos`.
- **Nodal position types**: `BidPositionKind`, `HasNodePositionKind`, `classifyNodeBid`,
  `hasNodePositionKind_classifyNodeBid`, `exists_hasNodePositionKind`,
  `hasNodePositionKind_exhaustive`, `hasNodePositionKind_unique`, `hasNodePositionKind_disjoint`,
  `classifyNodeBid_eq_of_hasNodePositionKind`.
- **Block vs. tiered bid curves**: `blockClearedSupply`, `blockClearedDemand`, `blockToTieredVol`,
  `monotone_blockToTieredVol`, `antitone_blockToTieredVol`, `tieredClearedSupply`,
  `tieredClearedDemand`, `tieredClearedSupply_blockToTieredVol_eq`,
  `tieredClearedDemand_blockToTieredVol_eq`.
- **Cleared financial revenue**: `clearedRevenue`, `clearedRevenue_def`, `clearedRevenue_apply`,
  `clearedRevenue_eq_sum_nodes_segments`, `clearedRevenue_eq_sum_segments_nodes`,
  `clearedRevenue_zero_vol`.
- **Convex volume constraint set**: `VolumeBounds`, `entryL1Diff`, `entryL1Norm`,
  `feasibleVolumeSet`, `entryL1Diff_eq_sum_sub_of_sign`, `netVol_eq_sum_add_of_sign`,
  `netVol_eq_sum_neg_of_sign`, `convex_feasibleVolumeSet`, `netZeroVolumeSet`,
  `mem_netZeroVolumeSet_iff`, `feasibleVolumeSet_netZero_iff`, `convex_netZeroVolumeSet`.
- **Convex ordered price constraint set**: `PriceBounds`, `orderedPriceSet`,
  `convex_orderedPriceSet`, `abs_sub_ge_of_orderedPriceSet`,
  `abs_sub_demand_ge_of_orderedPriceSet`, `strictMono_supplyPrice_of_orderedPriceSet`,
  `strictAnti_demandPrice_of_orderedPriceSet`, `unorderedPriceSet`,
  `orderedPriceSet_subset_unorderedPriceSet`, `not_convex_unorderedPriceSet_fin2`.
- **Daily-to-hourly equivalence**: `flattenHourlyVec`, `flattenHourlyBid`,
  `isValidBid_flattenHourlyBid_iff`, `dailyClearedRevenue_eq_flattened`.
- **Non-degenerate 2-segment, 2-node benchmark**: `sampleBid2x2`, `sampleBid2x2_supplyVol`,
  `sampleBid2x2_supplyPrice`, `sampleBid2x2_demandVol`, `sampleBid2x2_demandPrice`,
  `sampleVolumeBounds2x2`, `samplePriceBounds2x2`, `isValidBid_sampleBid2x2`,
  `classifyNodeBid_sampleBid2x2_zero`, `classifyNodeBid_sampleBid2x2_one`,
  `sampleBid2x2_mem_feasibleVolumeSet`, `sampleBid2x2_mem_netZeroVolumeSet`,
  `sampleBid2x2_mem_orderedPriceSet`, `clearedRevenue_sampleBid2x2`, and the unordered
  price-gap non-convexity witness `not_convex_unorderedPriceGapSet`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.06543v4`), Section II:

- Section II-A (`Setup`, `main.tex:161-180`): `ConvergenceBid`, `IsValidBid`, `BidPositionKind`,
  `HasNodePositionKind`, `classifyNodeBid`, `blockClearedSupply`, `blockClearedDemand`,
  `blockToTieredVol`, `tieredClearedSupply`, `tieredClearedDemand`, and the block-to-tiered
  clearing equivalences `tieredClearedSupply_blockToTieredVol_eq` and
  `tieredClearedDemand_blockToTieredVol_eq`.
- Section II-B (`main.tex:182-284`): `clearedRevenue` (Eq. (3)), `VolumeBounds`,
  `entryL1Diff`, `entryL1Norm`, `feasibleVolumeSet`, `netZeroVolumeSet`,
  `convex_feasibleVolumeSet`, `PriceBounds`, `orderedPriceSet`, `convex_orderedPriceSet`,
  `abs_sub_ge_of_orderedPriceSet`, `unorderedPriceSet`,
  `orderedPriceSet_subset_unorderedPriceSet`, `not_convex_unorderedPriceGapSet`, and the
  daily-to-hourly reduction `flattenHourlyBid` and `dailyClearedRevenue_eq_flattened`.

## Formalization Notes

Section II-B states that `P` is convex and writes the minimum segment-separation condition
without an explicit segment-ordering inequality (`|\bar{p}_s^n - \bar{p}_{s'}^n| \ge \bar{d}^n`
for `s ≠ s'`). For `S ≥ 2` and `\bar{d}^n > 0`, the unordered pairwise gap set is non-convex
(`not_convex_unorderedPriceGapSet`); `orderedPriceSet` formalizes the ordered convex
bid-curve formulation matching Section II-A (`convex_orderedPriceSet`).
-/

public section

namespace Papers.arxiv_2210_06543

/-! ### Convergence Bid Structure and Sign Validity -/

/-- A convergence (virtual) bid across `S` segments and `N` biddable nodes, consisting of
non-negative supply (increment) volumes, supply bid prices, non-positive demand (decrement)
volumes, and demand bid prices. -/
@[ext]
structure ConvergenceBid (S N : ℕ) where
  /-- Supply (increment) bid volumes per segment and node (in MWh). -/
  supplyVol : Fin S → Fin N → ℝ
  /-- Supply (increment) bid prices per segment and node (in $/MWh). -/
  supplyPrice : Fin S → Fin N → ℝ
  /-- Demand (decrement) bid volumes per segment and node (in MWh). -/
  demandVol : Fin S → Fin N → ℝ
  /-- Demand (decrement) bid prices per segment and node (in $/MWh). -/
  demandPrice : Fin S → Fin N → ℝ

/-- Sign validity of a convergence bid: supply volumes are non-negative and demand volumes are
non-positive across all segments and nodes. -/
def IsValidBid {S N : ℕ} (b : ConvergenceBid S N) : Prop :=
  (∀ s n, 0 ≤ b.supplyVol s n) ∧ (∀ s n, b.demandVol s n ≤ 0)

theorem isValidBid_def {S N : ℕ} (b : ConvergenceBid S N) :
    IsValidBid b ↔ (∀ s n, 0 ≤ b.supplyVol s n) ∧ (∀ s n, b.demandVol s n ≤ 0) :=
  by rfl

@[grind =]
theorem isValidBid_iff {S N : ℕ} (b : ConvergenceBid S N) :
    IsValidBid b ↔ (∀ s n, 0 ≤ b.supplyVol s n) ∧ (∀ s n, b.demandVol s n ≤ 0) :=
  by rfl

/-- Every supply volume component of a valid convergence bid is non-negative. -/
theorem IsValidBid.supplyVol_nonneg {S N : ℕ} {b : ConvergenceBid S N} (hb : IsValidBid b)
    (s : Fin S) (n : Fin N) : 0 ≤ b.supplyVol s n :=
  hb.1 s n

/-- Every demand volume component of a valid convergence bid is non-positive. -/
theorem IsValidBid.demandVol_nonpos {S N : ℕ} {b : ConvergenceBid S N} (hb : IsValidBid b)
    (s : Fin S) (n : Fin N) : b.demandVol s n ≤ 0 :=
  hb.2 s n

/-! ### Nodal Bid Position Types -/

/-- The four possible nodal bid position configurations at a target hour: no position, supply
only, demand only, or both supply and demand positions. -/
inductive BidPositionKind
  | noPosition
  | supplyOnly
  | demandOnly
  | bothPositions
  deriving DecidableEq, Repr

/-- Predicate asserting that convergence bid `b` has position configuration `k` at node `n`. -/
def HasNodePositionKind {S N : ℕ} (b : ConvergenceBid S N) (n : Fin N) :
    BidPositionKind → Prop
  | .noPosition => (∀ s : Fin S, b.supplyVol s n = 0) ∧ (∀ s : Fin S, b.demandVol s n = 0)
  | .supplyOnly => (∃ s : Fin S, 0 < b.supplyVol s n) ∧ (∀ s : Fin S, b.demandVol s n = 0)
  | .demandOnly => (∀ s : Fin S, b.supplyVol s n = 0) ∧ (∃ s : Fin S, b.demandVol s n < 0)
  | .bothPositions =>
      (∃ s : Fin S, 0 < b.supplyVol s n) ∧ (∃ s : Fin S, b.demandVol s n < 0)

@[grind =]
theorem hasNodePositionKind_noPosition {S N : ℕ} (b : ConvergenceBid S N) (n : Fin N) :
    HasNodePositionKind b n .noPosition ↔
      (∀ s : Fin S, b.supplyVol s n = 0) ∧ (∀ s : Fin S, b.demandVol s n = 0) :=
  by rfl

@[grind =]
theorem hasNodePositionKind_supplyOnly {S N : ℕ} (b : ConvergenceBid S N) (n : Fin N) :
    HasNodePositionKind b n .supplyOnly ↔
      (∃ s : Fin S, 0 < b.supplyVol s n) ∧ (∀ s : Fin S, b.demandVol s n = 0) :=
  by rfl

@[grind =]
theorem hasNodePositionKind_demandOnly {S N : ℕ} (b : ConvergenceBid S N) (n : Fin N) :
    HasNodePositionKind b n .demandOnly ↔
      (∀ s : Fin S, b.supplyVol s n = 0) ∧ (∃ s : Fin S, b.demandVol s n < 0) :=
  by rfl

@[grind =]
theorem hasNodePositionKind_bothPositions {S N : ℕ} (b : ConvergenceBid S N) (n : Fin N) :
    HasNodePositionKind b n .bothPositions ↔
      (∃ s : Fin S, 0 < b.supplyVol s n) ∧ (∃ s : Fin S, b.demandVol s n < 0) :=
  by rfl

/-- Canonical classifier assigning one of the four `BidPositionKind` values to node `n` of
convergence bid `b`. -/
noncomputable def classifyNodeBid {S N : ℕ} (b : ConvergenceBid S N) (n : Fin N) :
    BidPositionKind := by
  classical
  exact if ∃ s : Fin S, 0 < b.supplyVol s n then
    if ∃ s : Fin S, b.demandVol s n < 0 then .bothPositions else .supplyOnly
  else
    if ∃ s : Fin S, b.demandVol s n < 0 then .demandOnly else .noPosition

/-- For any valid convergence bid and node, `classifyNodeBid` satisfies `HasNodePositionKind`. -/
theorem hasNodePositionKind_classifyNodeBid {S N : ℕ} {b : ConvergenceBid S N}
    (hb : IsValidBid b) (n : Fin N) : HasNodePositionKind b n (classifyNodeBid b n) := by
  classical
  have hSupZero : ¬ (∃ s : Fin S, 0 < b.supplyVol s n) → ∀ s : Fin S, b.supplyVol s n = 0 := by
    intro hNot s
    exact le_antisymm (not_lt.mp fun hPos ↦ hNot ⟨s, hPos⟩) (hb.supplyVol_nonneg s n)
  have hDemZero : ¬ (∃ s : Fin S, b.demandVol s n < 0) → ∀ s : Fin S, b.demandVol s n = 0 := by
    intro hNot s
    exact le_antisymm (hb.demandVol_nonpos s n) (not_lt.mp fun hNeg ↦ hNot ⟨s, hNeg⟩)
  by_cases hSup : ∃ s : Fin S, 0 < b.supplyVol s n <;>
    by_cases hDem : ∃ s : Fin S, b.demandVol s n < 0
  · simp [classifyNodeBid, hasNodePositionKind_bothPositions, hSup, hDem]
  · simp [classifyNodeBid, hasNodePositionKind_supplyOnly, hSup, hDemZero hDem]
  · simp [classifyNodeBid, hasNodePositionKind_demandOnly, hDem, hSupZero hSup]
  · simp [classifyNodeBid, hasNodePositionKind_noPosition, hSupZero hSup, hDemZero hDem]

/-- Every node of a valid convergence bid admits at least one `BidPositionKind`. -/
theorem exists_hasNodePositionKind {S N : ℕ} {b : ConvergenceBid S N}
    (hb : IsValidBid b) (n : Fin N) : ∃ k : BidPositionKind, HasNodePositionKind b n k :=
  ⟨classifyNodeBid b n, hasNodePositionKind_classifyNodeBid hb n⟩

/-- The four nodal bid position kinds are exhaustive for every valid convergence bid. -/
theorem hasNodePositionKind_exhaustive {S N : ℕ} {b : ConvergenceBid S N}
    (hb : IsValidBid b) (n : Fin N) :
    HasNodePositionKind b n .noPosition ∨
      HasNodePositionKind b n .supplyOnly ∨
      HasNodePositionKind b n .demandOnly ∨
      HasNodePositionKind b n .bothPositions := by
  rcases exists_hasNodePositionKind hb n with ⟨k, hk⟩
  cases k
  · exact Or.inl hk
  · exact Or.inr (Or.inl hk)
  · exact Or.inr (Or.inr (Or.inl hk))
  · exact Or.inr (Or.inr (Or.inr hk))

/-- A node cannot simultaneously satisfy two distinct `BidPositionKind` predicates. -/
theorem hasNodePositionKind_unique {S N : ℕ} {b : ConvergenceBid S N} {n : Fin N}
    {k₁ k₂ : BidPositionKind} (h₁ : HasNodePositionKind b n k₁)
    (h₂ : HasNodePositionKind b n k₂) : k₁ = k₂ := by
  cases k₁ <;> cases k₂
  · rfl
  · obtain ⟨s, hs⟩ := h₂.1; linarith [h₁.1 s]
  · obtain ⟨s, hs⟩ := h₂.2; linarith [h₁.2 s]
  · obtain ⟨s, hs⟩ := h₂.1; linarith [h₁.1 s]
  · obtain ⟨s, hs⟩ := h₁.1; linarith [h₂.1 s]
  · rfl
  · obtain ⟨s, hs⟩ := h₁.1; linarith [h₂.1 s]
  · obtain ⟨s, hs⟩ := h₂.2; linarith [h₁.2 s]
  · obtain ⟨s, hs⟩ := h₁.2; linarith [h₂.2 s]
  · obtain ⟨s, hs⟩ := h₂.1; linarith [h₁.1 s]
  · rfl
  · obtain ⟨s, hs⟩ := h₂.1; linarith [h₁.1 s]
  · obtain ⟨s, hs⟩ := h₁.1; linarith [h₂.1 s]
  · obtain ⟨s, hs⟩ := h₁.2; linarith [h₂.2 s]
  · obtain ⟨s, hs⟩ := h₁.1; linarith [h₂.1 s]
  · rfl

/-- Distinct `BidPositionKind` cases at a node are mutually exclusive. -/
theorem hasNodePositionKind_disjoint {S N : ℕ} {b : ConvergenceBid S N} {n : Fin N}
    {k₁ k₂ : BidPositionKind} (hne : k₁ ≠ k₂) :
    ¬ (HasNodePositionKind b n k₁ ∧ HasNodePositionKind b n k₂) :=
  fun ⟨h₁, h₂⟩ ↦ hne (hasNodePositionKind_unique h₁ h₂)

/-- For a valid convergence bid, `classifyNodeBid` equals any `BidPositionKind` satisfied at
that node. -/
theorem classifyNodeBid_eq_of_hasNodePositionKind {S N : ℕ} {b : ConvergenceBid S N}
    (hb : IsValidBid b) {n : Fin N} {k : BidPositionKind} (hk : HasNodePositionKind b n k) :
    classifyNodeBid b n = k :=
  hasNodePositionKind_unique (hasNodePositionKind_classifyNodeBid hb n) hk

/-! ### Block and Tiered Bid Curves -/

/-- Cleared supply volume under the block interpretation: sum of segment volumes `w s` whose
supply bid price `p s` is at or below the day-ahead LMP `lam`. -/
noncomputable def blockClearedSupply {S : ℕ} (w p : Fin S → ℝ) (lam : ℝ) : ℝ :=
  ∑ s : Fin S, if p s ≤ lam then w s else 0

theorem blockClearedSupply_def {S : ℕ} (w p : Fin S → ℝ) (lam : ℝ) :
    blockClearedSupply w p lam = ∑ s : Fin S, if p s ≤ lam then w s else 0 := by
  rfl

@[simp, grind =]
theorem blockClearedSupply_apply {S : ℕ} (w p : Fin S → ℝ) (lam : ℝ) :
    blockClearedSupply w p lam = ∑ s : Fin S, if p s ≤ lam then w s else 0 := by
  rfl

/-- Cleared demand volume under the block interpretation: sum of segment volumes `w s` whose
demand bid price `p s` is at or above the day-ahead LMP `lam`. -/
noncomputable def blockClearedDemand {S : ℕ} (w p : Fin S → ℝ) (lam : ℝ) : ℝ :=
  ∑ s : Fin S, if lam ≤ p s then w s else 0

theorem blockClearedDemand_def {S : ℕ} (w p : Fin S → ℝ) (lam : ℝ) :
    blockClearedDemand w p lam = ∑ s : Fin S, if lam ≤ p s then w s else 0 := by
  rfl

@[simp, grind =]
theorem blockClearedDemand_apply {S : ℕ} (w p : Fin S → ℝ) (lam : ℝ) :
    blockClearedDemand w p lam = ∑ s : Fin S, if lam ≤ p s then w s else 0 := by
  rfl

/-- Conversion from block segment volumes `w` to cumulative tiered volumes, summing `w j` over
all segments `j ≤ s`. -/
def blockToTieredVol {S : ℕ} (w : Fin S → ℝ) (s : Fin S) : ℝ :=
  ∑ j : Fin S, if j.1 ≤ s.1 then w j else 0

theorem blockToTieredVol_def {S : ℕ} (w : Fin S → ℝ) (s : Fin S) :
    blockToTieredVol w s = ∑ j : Fin S, if j.1 ≤ s.1 then w j else 0 := by
  rfl

@[simp, grind =]
theorem blockToTieredVol_apply {S : ℕ} (w : Fin S → ℝ) (s : Fin S) :
    blockToTieredVol w s = ∑ j : Fin S, if j.1 ≤ s.1 then w j else 0 := by
  rfl

/-- Cumulative tiered volumes derived from non-negative block supply volumes are monotone in the
segment index. -/
theorem monotone_blockToTieredVol {S : ℕ} {w : Fin S → ℝ} (hw : ∀ s, 0 ≤ w s) :
    Monotone (blockToTieredVol w) := by
  intro s₁ s₂ hs
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exact False.elim (h₂ (le_trans h₁ hs))
  · exact hw j
  · exact le_rfl

/-- Cumulative tiered volumes derived from non-positive block demand volumes are antitone in the
segment index. -/
theorem antitone_blockToTieredVol {S : ℕ} {w : Fin S → ℝ} (hw : ∀ s, w s ≤ 0) :
    Antitone (blockToTieredVol w) := by
  intro s₁ s₂ hs
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with h₂ h₁ h₁
  · exact le_rfl
  · exact hw j
  · exact False.elim (h₂ (le_trans h₁ hs))
  · exact le_rfl

/-- For any valid convergence bid, the cumulative tiered supply curve at node `n` is monotone. -/
theorem IsValidBid.monotone_blockToTieredVol_supply {S N : ℕ} {b : ConvergenceBid S N}
    (hb : IsValidBid b) (n : Fin N) : Monotone (blockToTieredVol fun s ↦ b.supplyVol s n) :=
  monotone_blockToTieredVol fun s ↦ hb.supplyVol_nonneg s n

/-- For any valid convergence bid, the cumulative tiered demand curve at node `n` is antitone. -/
theorem IsValidBid.antitone_blockToTieredVol_demand {S N : ℕ} {b : ConvergenceBid S N}
    (hb : IsValidBid b) (n : Fin N) : Antitone (blockToTieredVol fun s ↦ b.demandVol s n) :=
  antitone_blockToTieredVol fun s ↦ hb.demandVol_nonpos s n

/-- Cleared supply volume under the tiered interpretation: cumulative volume `cumW s` of the
largest segment `s` satisfying `p s ≤ lam`, or `0` if no segment clears. -/
noncomputable def tieredClearedSupply {S : ℕ} (cumW p : Fin S → ℝ) (lam : ℝ) : ℝ := by
  classical
  exact if h : ∃ s : Fin S, p s ≤ lam then
    cumW (Finset.sup' (Finset.univ.filter (fun s ↦ p s ≤ lam))
      (by obtain ⟨s, hs⟩ := h; exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩) id)
  else 0

theorem tieredClearedSupply_def {S : ℕ} (cumW p : Fin S → ℝ) (lam : ℝ) :
    tieredClearedSupply cumW p lam =
      if h : ∃ s : Fin S, p s ≤ lam then
        cumW (Finset.sup' (Finset.univ.filter (fun s ↦ p s ≤ lam))
          (by obtain ⟨s, hs⟩ := h; exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩) id)
      else 0 := by
  rfl

/-- Cleared demand volume under the tiered interpretation: cumulative volume `cumW s` of the
largest segment `s` satisfying `lam ≤ p s`, or `0` if no segment clears. -/
noncomputable def tieredClearedDemand {S : ℕ} (cumW p : Fin S → ℝ) (lam : ℝ) : ℝ := by
  classical
  exact if h : ∃ s : Fin S, lam ≤ p s then
    cumW (Finset.sup' (Finset.univ.filter (fun s ↦ lam ≤ p s))
      (by obtain ⟨s, hs⟩ := h; exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩) id)
  else 0

theorem tieredClearedDemand_def {S : ℕ} (cumW p : Fin S → ℝ) (lam : ℝ) :
    tieredClearedDemand cumW p lam =
      if h : ∃ s : Fin S, lam ≤ p s then
        cumW (Finset.sup' (Finset.univ.filter (fun s ↦ lam ≤ p s))
          (by obtain ⟨s, hs⟩ := h; exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩) id)
      else 0 := by
  rfl

private lemma finset_sup'_id_mem {α : Type*} [LinearOrder α] (F : Finset α)
    (hF : F.Nonempty) : F.sup' hF id ∈ F := by
  obtain ⟨m, hm, hmMax⟩ := Finset.exists_max_image F id hF
  have hEq : F.sup' hF id = m :=
    le_antisymm (Finset.sup'_le hF id fun x hx ↦ hmMax x hx) (Finset.le_sup' id hm)
  exact hEq ▸ hm

/-- Equivalence between block and tiered cleared supply volumes when supply segment prices are
strictly increasing (`StrictMono p`). -/
theorem tieredClearedSupply_blockToTieredVol_eq {S : ℕ} (w p : Fin S → ℝ)
    (hp : StrictMono p) (lam : ℝ) :
    tieredClearedSupply (blockToTieredVol w) p lam = blockClearedSupply w p lam := by
  classical
  rw [tieredClearedSupply_def, blockClearedSupply_def]
  split_ifs with h
  · let F : Finset (Fin S) := Finset.univ.filter (fun s ↦ p s ≤ lam)
    have hF : F.Nonempty := by
      obtain ⟨s, hs⟩ := h
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
    set s₀ : Fin S := F.sup' hF id
    have hs₀Mem : s₀ ∈ F := finset_sup'_id_mem F hF
    have hs₀Price : p s₀ ≤ lam := (Finset.mem_filter.mp hs₀Mem).2
    have hIff : ∀ j : Fin S, j.1 ≤ s₀.1 ↔ p j ≤ lam := by
      intro j
      constructor
      · intro hj
        exact le_trans (hp.monotone hj) hs₀Price
      · intro hj
        exact Finset.le_sup' id (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    rw [blockToTieredVol_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hIff j]
  · symm
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    exact ite_eq_right_iff.mpr fun hs ↦ False.elim (h ⟨s, hs⟩)

/-- Equivalence between block and tiered cleared demand volumes when demand segment prices are
strictly decreasing (`StrictAnti p`). -/
theorem tieredClearedDemand_blockToTieredVol_eq {S : ℕ} (w p : Fin S → ℝ)
    (hp : StrictAnti p) (lam : ℝ) :
    tieredClearedDemand (blockToTieredVol w) p lam = blockClearedDemand w p lam := by
  classical
  rw [tieredClearedDemand_def, blockClearedDemand_def]
  split_ifs with h
  · let F : Finset (Fin S) := Finset.univ.filter (fun s ↦ lam ≤ p s)
    have hF : F.Nonempty := by
      obtain ⟨s, hs⟩ := h
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
    set s₀ : Fin S := F.sup' hF id
    have hs₀Mem : s₀ ∈ F := finset_sup'_id_mem F hF
    have hs₀Price : lam ≤ p s₀ := (Finset.mem_filter.mp hs₀Mem).2
    have hIff : ∀ j : Fin S, j.1 ≤ s₀.1 ↔ lam ≤ p j := by
      intro j
      constructor
      · intro hj
        exact le_trans hs₀Price (hp.antitone hj)
      · intro hj
        exact Finset.le_sup' id (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    rw [blockToTieredVol_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hIff j]
  · symm
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    exact ite_eq_right_iff.mpr fun hs ↦ False.elim (h ⟨s, hs⟩)

/-! ### Cleared Financial Revenue -/

/-- Cleared financial revenue of convergence bid `b` under nodal spread prices `delta` and
day-ahead LMPs `lam`:
`∑ n, (blockClearedSupply (b.supplyVol · n) (b.supplyPrice · n) (lam n) +`
`      blockClearedDemand (b.demandVol · n) (b.demandPrice · n) (lam n)) * delta n`. -/
noncomputable def clearedRevenue {S N : ℕ} (b : ConvergenceBid S N) (delta lam : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N,
    (blockClearedSupply (fun s ↦ b.supplyVol s n) (fun s ↦ b.supplyPrice s n) (lam n) +
      blockClearedDemand (fun s ↦ b.demandVol s n) (fun s ↦ b.demandPrice s n) (lam n)) *
      delta n

theorem clearedRevenue_def {S N : ℕ} (b : ConvergenceBid S N) (delta lam : Fin N → ℝ) :
    clearedRevenue b delta lam =
      ∑ n : Fin N,
        (blockClearedSupply (fun s ↦ b.supplyVol s n) (fun s ↦ b.supplyPrice s n) (lam n) +
          blockClearedDemand (fun s ↦ b.demandVol s n) (fun s ↦ b.demandPrice s n) (lam n)) *
          delta n :=
  by rfl

@[simp, grind =]
theorem clearedRevenue_apply {S N : ℕ} (b : ConvergenceBid S N) (delta lam : Fin N → ℝ) :
    clearedRevenue b delta lam =
      ∑ n : Fin N,
        (blockClearedSupply (fun s ↦ b.supplyVol s n) (fun s ↦ b.supplyPrice s n) (lam n) +
          blockClearedDemand (fun s ↦ b.demandVol s n) (fun s ↦ b.demandPrice s n) (lam n)) *
          delta n :=
  by rfl

/-- Expansion of `clearedRevenue` as a double sum over nodes and bid segments. -/
theorem clearedRevenue_eq_sum_nodes_segments {S N : ℕ} (b : ConvergenceBid S N)
    (delta lam : Fin N → ℝ) :
    clearedRevenue b delta lam =
      ∑ n : Fin N, ∑ s : Fin S,
        ((if b.supplyPrice s n ≤ lam n then b.supplyVol s n else 0) +
          (if lam n ≤ b.demandPrice s n then b.demandVol s n else 0)) * delta n := by
  rw [clearedRevenue_def b]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [blockClearedSupply_def, blockClearedDemand_def, ← Finset.sum_add_distrib, Finset.sum_mul]

/-- Expansion of `clearedRevenue` as a double sum over bid segments and nodes (Hadamard-product
form). -/
theorem clearedRevenue_eq_sum_segments_nodes {S N : ℕ} (b : ConvergenceBid S N)
    (delta lam : Fin N → ℝ) :
    clearedRevenue b delta lam =
      ∑ s : Fin S, ∑ n : Fin N,
        ((if b.supplyPrice s n ≤ lam n then b.supplyVol s n else 0) +
          (if lam n ≤ b.demandPrice s n then b.demandVol s n else 0)) * delta n := by
  rw [clearedRevenue_eq_sum_nodes_segments b, Finset.sum_comm]

/-- A bid with zero supply and demand volumes yields zero cleared revenue. -/
theorem clearedRevenue_zero_vol {S N : ℕ} {b : ConvergenceBid S N}
    (hSup : ∀ s n, b.supplyVol s n = 0) (hDem : ∀ s n, b.demandVol s n = 0)
    (delta lam : Fin N → ℝ) :
    clearedRevenue b delta lam = 0 := by
  rw [clearedRevenue_eq_sum_nodes_segments]
  refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
  simp [hSup s n, hDem s n]

/-! ### Convex Volume Constraint Set -/

/-- Bounds defining the feasible convergence bid volume set: componentwise supply and demand
box limits, a total attempted volume cap, and lower/upper bounds on net volume. -/
@[ext]
structure VolumeBounds (S N : ℕ) where
  /-- Componentwise lower bounds on supply volumes. -/
  supplyMin : Fin S → Fin N → ℝ
  /-- Componentwise upper bounds on supply volumes. -/
  supplyMax : Fin S → Fin N → ℝ
  /-- Componentwise lower bounds on demand volumes. -/
  demandMin : Fin S → Fin N → ℝ
  /-- Componentwise upper bounds on demand volumes. -/
  demandMax : Fin S → Fin N → ℝ
  /-- Upper bound on total attempted volume `‖wSup - wDem‖_{1,1}`. -/
  totalVolCap : ℝ
  /-- Lower bound on net volume `‖wSup‖_{1,1} - ‖wDem‖_{1,1}`. -/
  netVolMin : ℝ
  /-- Upper bound on net volume `‖wSup‖_{1,1} - ‖wDem‖_{1,1}`. -/
  netVolMax : ℝ

/-- Entrywise `L¹` norm of the difference `wSup - wDem`, representing total attempted trading
volume across all segments and nodes. -/
def entryL1Diff {S N : ℕ} (wSup wDem : Fin S → Fin N → ℝ) : ℝ :=
  ∑ s : Fin S, ∑ n : Fin N, |wSup s n - wDem s n|

theorem entryL1Diff_def {S N : ℕ} (wSup wDem : Fin S → Fin N → ℝ) :
    entryL1Diff wSup wDem = ∑ s : Fin S, ∑ n : Fin N, |wSup s n - wDem s n| := by
  rfl

@[simp, grind =]
theorem entryL1Diff_apply {S N : ℕ} (wSup wDem : Fin S → Fin N → ℝ) :
    entryL1Diff wSup wDem = ∑ s : Fin S, ∑ n : Fin N, |wSup s n - wDem s n| := by
  rfl

/-- The entrywise `L¹` difference is non-negative. -/
theorem entryL1Diff_nonneg {S N : ℕ} (wSup wDem : Fin S → Fin N → ℝ) :
    0 ≤ entryL1Diff wSup wDem :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Entrywise `L¹` norm of a segment-by-node matrix `w`. -/
def entryL1Norm {S N : ℕ} (w : Fin S → Fin N → ℝ) : ℝ :=
  ∑ s : Fin S, ∑ n : Fin N, |w s n|

theorem entryL1Norm_def {S N : ℕ} (w : Fin S → Fin N → ℝ) :
    entryL1Norm w = ∑ s : Fin S, ∑ n : Fin N, |w s n| := by
  rfl

@[simp, grind =]
theorem entryL1Norm_apply {S N : ℕ} (w : Fin S → Fin N → ℝ) :
    entryL1Norm w = ∑ s : Fin S, ∑ n : Fin N, |w s n| := by
  rfl

/-- The entrywise `L¹` norm is non-negative. -/
theorem entryL1Norm_nonneg {S N : ℕ} (w : Fin S → Fin N → ℝ) :
    0 ≤ entryL1Norm w :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Feasible volume constraint set determined by `V : VolumeBounds S N`, enforcing sign
validity (`0 ≤ wSup` and `wDem ≤ 0`), componentwise box bounds, total attempted volume cap,
and net volume bounds. -/
def feasibleVolumeSet {S N : ℕ} (V : VolumeBounds S N) :
    Set ((Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ)) :=
  {w |
    (∀ s n, 0 ≤ w.1 s n) ∧
    (∀ s n, w.2 s n ≤ 0) ∧
    (∀ s n, V.supplyMin s n ≤ w.1 s n ∧ w.1 s n ≤ V.supplyMax s n) ∧
    (∀ s n, V.demandMin s n ≤ w.2 s n ∧ w.2 s n ≤ V.demandMax s n) ∧
    entryL1Diff w.1 w.2 ≤ V.totalVolCap ∧
    V.netVolMin ≤ entryL1Norm w.1 - entryL1Norm w.2 ∧
    entryL1Norm w.1 - entryL1Norm w.2 ≤ V.netVolMax}

theorem feasibleVolumeSet_def {S N : ℕ} (V : VolumeBounds S N) :
    feasibleVolumeSet V =
      {w |
        (∀ s n, 0 ≤ w.1 s n) ∧
        (∀ s n, w.2 s n ≤ 0) ∧
        (∀ s n, V.supplyMin s n ≤ w.1 s n ∧ w.1 s n ≤ V.supplyMax s n) ∧
        (∀ s n, V.demandMin s n ≤ w.2 s n ∧ w.2 s n ≤ V.demandMax s n) ∧
        entryL1Diff w.1 w.2 ≤ V.totalVolCap ∧
        V.netVolMin ≤ entryL1Norm w.1 - entryL1Norm w.2 ∧
        entryL1Norm w.1 - entryL1Norm w.2 ≤ V.netVolMax} :=
  by rfl

@[grind =]
theorem mem_feasibleVolumeSet_iff {S N : ℕ} (V : VolumeBounds S N)
    (w : (Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ)) :
    w ∈ feasibleVolumeSet V ↔
      (∀ s n, 0 ≤ w.1 s n) ∧
      (∀ s n, w.2 s n ≤ 0) ∧
      (∀ s n, V.supplyMin s n ≤ w.1 s n ∧ w.1 s n ≤ V.supplyMax s n) ∧
      (∀ s n, V.demandMin s n ≤ w.2 s n ∧ w.2 s n ≤ V.demandMax s n) ∧
      entryL1Diff w.1 w.2 ≤ V.totalVolCap ∧
      V.netVolMin ≤ entryL1Norm w.1 - entryL1Norm w.2 ∧
      entryL1Norm w.1 - entryL1Norm w.2 ≤ V.netVolMax :=
  by rfl

/-- Any convergence bid whose volume pair belongs to `feasibleVolumeSet V` is sign-valid. -/
theorem isValidBid_of_mem_feasibleVolumeSet {S N : ℕ} {V : VolumeBounds S N}
    {b : ConvergenceBid S N} (hb : (b.supplyVol, b.demandVol) ∈ feasibleVolumeSet V) :
    IsValidBid b :=
  ⟨hb.1, hb.2.1⟩

/-- Under sign constraints (`0 ≤ wSup` and `wDem ≤ 0`), `entryL1Diff wSup wDem` equals the
double sum `∑ s, ∑ n, (wSup s n - wDem s n)`. -/
theorem entryL1Diff_eq_sum_sub_of_sign {S N : ℕ} {wSup wDem : Fin S → Fin N → ℝ}
    (hSup : ∀ s n, 0 ≤ wSup s n) (hDem : ∀ s n, wDem s n ≤ 0) :
    entryL1Diff wSup wDem = ∑ s : Fin S, ∑ n : Fin N, (wSup s n - wDem s n) := by
  rw [entryL1Diff_def]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  exact abs_of_nonneg (sub_nonneg.mpr (le_trans (hDem s n) (hSup s n)))

/-- Under sign constraints (`0 ≤ wSup` and `wDem ≤ 0`), the net volume `‖wSup‖_{1,1} - ‖wDem‖_{1,1}`
equals `∑ s, ∑ n, (wSup s n + wDem s n)`. -/
theorem netVol_eq_sum_add_of_sign {S N : ℕ} {wSup wDem : Fin S → Fin N → ℝ}
    (hSup : ∀ s n, 0 ≤ wSup s n) (hDem : ∀ s n, wDem s n ≤ 0) :
    entryL1Norm wSup - entryL1Norm wDem = ∑ s : Fin S, ∑ n : Fin N, (wSup s n + wDem s n) := by
  rw [entryL1Norm_def, entryL1Norm_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [abs_of_nonneg (hSup s n), abs_of_nonpos (hDem s n), sub_neg_eq_add]

/-- Under sign constraints (`0 ≤ wSup` and `wDem ≤ 0`), the net volume `‖wSup‖_{1,1} - ‖wDem‖_{1,1}`
equals `(∑ s, ∑ n, wSup s n) - (∑ s, ∑ n, (-wDem s n))`. -/
theorem netVol_eq_sum_neg_of_sign {S N : ℕ} {wSup wDem : Fin S → Fin N → ℝ}
    (hSup : ∀ s n, 0 ≤ wSup s n) (hDem : ∀ s n, wDem s n ≤ 0) :
    entryL1Norm wSup - entryL1Norm wDem =
      (∑ s : Fin S, ∑ n : Fin N, wSup s n) - (∑ s : Fin S, ∑ n : Fin N, (-wDem s n)) := by
  rw [netVol_eq_sum_add_of_sign hSup hDem]
  simp_rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, sub_eq_add_neg, neg_neg]

private lemma convex_combo_box {a b x₁ x₂ lo hi : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : lo ≤ x₁ ∧ x₁ ≤ hi) (h₂ : lo ≤ x₂ ∧ x₂ ≤ hi) :
    lo ≤ a * x₁ + b * x₂ ∧ a * x₁ + b * x₂ ≤ hi := by
  constructor
  · calc
      lo = a * lo + b * lo := by linear_combination -lo * hab
      _ ≤ a * x₁ + b * x₂ :=
        add_le_add (mul_le_mul_of_nonneg_left h₁.1 ha) (mul_le_mul_of_nonneg_left h₂.1 hb)
  · calc
      a * x₁ + b * x₂ ≤ a * hi + b * hi :=
        add_le_add (mul_le_mul_of_nonneg_left h₁.2 ha) (mul_le_mul_of_nonneg_left h₂.2 hb)
      _ = hi := by linear_combination hi * hab

private lemma sum_double_convex_combo {S N : ℕ} (a b : ℝ) (f₁ f₂ : Fin S → Fin N → ℝ) :
    (∑ s : Fin S, ∑ n : Fin N, (a * f₁ s n + b * f₂ s n)) =
      a * (∑ s : Fin S, ∑ n : Fin N, f₁ s n) + b * (∑ s : Fin S, ∑ n : Fin N, f₂ s n) := by
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma netVol_convex_combo {S N : ℕ} {wSup₁ wDem₁ wSup₂ wDem₂ : Fin S → Fin N → ℝ}
    (hSup₁ : ∀ s n, 0 ≤ wSup₁ s n) (hDem₁ : ∀ s n, wDem₁ s n ≤ 0)
    (hSup₂ : ∀ s n, 0 ≤ wSup₂ s n) (hDem₂ : ∀ s n, wDem₂ s n ≤ 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    entryL1Norm (a • wSup₁ + b • wSup₂) - entryL1Norm (a • wDem₁ + b • wDem₂) =
      a * (entryL1Norm wSup₁ - entryL1Norm wDem₁) +
        b * (entryL1Norm wSup₂ - entryL1Norm wDem₂) := by
  have hSupC : ∀ s n, 0 ≤ (a • wSup₁ + b • wSup₂) s n := fun s n ↦
    add_nonneg (mul_nonneg ha (hSup₁ s n)) (mul_nonneg hb (hSup₂ s n))
  have hDemC : ∀ s n, (a • wDem₁ + b • wDem₂) s n ≤ 0 := fun s n ↦
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hDem₁ s n))
      (mul_nonpos_of_nonneg_of_nonpos hb (hDem₂ s n))
  rw [netVol_eq_sum_add_of_sign hSupC hDemC]
  have hAdd : ∀ s n, (a • wSup₁ + b • wSup₂) s n + (a • wDem₁ + b • wDem₂) s n =
      a * (wSup₁ s n + wDem₁ s n) + b * (wSup₂ s n + wDem₂ s n) := by
    intro s n
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hAdd, sum_double_convex_combo, ← netVol_eq_sum_add_of_sign hSup₁ hDem₁,
    ← netVol_eq_sum_add_of_sign hSup₂ hDem₂]

/-- The feasible volume constraint set `feasibleVolumeSet V` is convex over `ℝ`. -/
theorem convex_feasibleVolumeSet {S N : ℕ} (V : VolumeBounds S N) :
    Convex ℝ (feasibleVolumeSet V) := by
  rw [convex_iff_add_mem]
  rintro ⟨wSup₁, wDem₁⟩ h₁ ⟨wSup₂, wDem₂⟩ h₂ a b ha hb hab
  rcases h₁ with ⟨hSup₁, hDem₁, hBoxSup₁, hBoxDem₁, hCap₁, hNetMin₁, hNetMax₁⟩
  rcases h₂ with ⟨hSup₂, hDem₂, hBoxSup₂, hBoxDem₂, hCap₂, hNetMin₂, hNetMax₂⟩
  have hSupCombo : ∀ s n, 0 ≤ (a • wSup₁ + b • wSup₂) s n := fun s n ↦
    add_nonneg (mul_nonneg ha (hSup₁ s n)) (mul_nonneg hb (hSup₂ s n))
  have hDemCombo : ∀ s n, (a • wDem₁ + b • wDem₂) s n ≤ 0 := fun s n ↦
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hDem₁ s n))
      (mul_nonpos_of_nonneg_of_nonpos hb (hDem₂ s n))
  have hNetEq := netVol_convex_combo hSup₁ hDem₁ hSup₂ hDem₂ ha hb
  refine ⟨hSupCombo, hDemCombo, ?_, ?_, ?_, ?_, ?_⟩
  · intro s n
    exact convex_combo_box ha hb hab (hBoxSup₁ s n) (hBoxSup₂ s n)
  · intro s n
    exact convex_combo_box ha hb hab (hBoxDem₁ s n) (hBoxDem₂ s n)
  · dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
    rw [entryL1Diff_eq_sum_sub_of_sign hSupCombo hDemCombo]
    have hSub : ∀ s n, (a • wSup₁ + b • wSup₂) s n - (a • wDem₁ + b • wDem₂) s n =
        a * (wSup₁ s n - wDem₁ s n) + b * (wSup₂ s n - wDem₂ s n) := by
      intro s n
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp_rw [hSub, sum_double_convex_combo, ← entryL1Diff_eq_sum_sub_of_sign hSup₁ hDem₁,
      ← entryL1Diff_eq_sum_sub_of_sign hSup₂ hDem₂]
    calc
      a * entryL1Diff wSup₁ wDem₁ + b * entryL1Diff wSup₂ wDem₂
          ≤ a * V.totalVolCap + b * V.totalVolCap :=
            add_le_add (mul_le_mul_of_nonneg_left hCap₁ ha) (mul_le_mul_of_nonneg_left hCap₂ hb)
      _ = V.totalVolCap := by linear_combination V.totalVolCap * hab
  · dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
    rw [hNetEq]
    calc
      V.netVolMin = a * V.netVolMin + b * V.netVolMin := by linear_combination -V.netVolMin * hab
      _ ≤ a * (entryL1Norm wSup₁ - entryL1Norm wDem₁) +
            b * (entryL1Norm wSup₂ - entryL1Norm wDem₂) :=
          add_le_add (mul_le_mul_of_nonneg_left hNetMin₁ ha)
            (mul_le_mul_of_nonneg_left hNetMin₂ hb)
  · dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
    rw [hNetEq]
    calc
      a * (entryL1Norm wSup₁ - entryL1Norm wDem₁) +
          b * (entryL1Norm wSup₂ - entryL1Norm wDem₂)
          ≤ a * V.netVolMax + b * V.netVolMax :=
            add_le_add (mul_le_mul_of_nonneg_left hNetMax₁ ha)
              (mul_le_mul_of_nonneg_left hNetMax₂ hb)
      _ = V.netVolMax := by linear_combination V.netVolMax * hab

/-- Net-zero convergence bidding subset of `feasibleVolumeSet V`, where total supply volume
matches total absolute demand volume (`entryL1Norm w.1 - entryL1Norm w.2 = 0`). -/
def netZeroVolumeSet {S N : ℕ} (V : VolumeBounds S N) :
    Set ((Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ)) :=
  {w ∈ feasibleVolumeSet V | entryL1Norm w.1 - entryL1Norm w.2 = 0}

theorem netZeroVolumeSet_def {S N : ℕ} (V : VolumeBounds S N) :
    netZeroVolumeSet V = {w ∈ feasibleVolumeSet V | entryL1Norm w.1 - entryL1Norm w.2 = 0} :=
  by rfl

/-- Characterization of `netZeroVolumeSet V`: a pair `(wSup, wDem)` belongs to `netZeroVolumeSet V`
if and only if it belongs to `feasibleVolumeSet V` and total supply volume equals total negated
demand volume. -/
theorem mem_netZeroVolumeSet_iff {S N : ℕ} (V : VolumeBounds S N)
    (wSup wDem : Fin S → Fin N → ℝ) :
    (wSup, wDem) ∈ netZeroVolumeSet V ↔
      (wSup, wDem) ∈ feasibleVolumeSet V ∧
        ∑ s : Fin S, ∑ n : Fin N, wSup s n = ∑ s : Fin S, ∑ n : Fin N, (-wDem s n) := by
  rw [netZeroVolumeSet_def]
  constructor
  · rintro ⟨hFeas, hZero⟩
    refine ⟨hFeas, ?_⟩
    rw [netVol_eq_sum_neg_of_sign hFeas.1 hFeas.2.1, sub_eq_zero] at hZero
    exact hZero
  · rintro ⟨hFeas, hEq⟩
    refine ⟨hFeas, ?_⟩
    rw [netVol_eq_sum_neg_of_sign hFeas.1 hFeas.2.1, sub_eq_zero]
    exact hEq

/-- When `V.netVolMin = 0` and `V.netVolMax = 0`, `feasibleVolumeSet V` coincides with
`netZeroVolumeSet V`. -/
theorem feasibleVolumeSet_netZero_iff {S N : ℕ} {V : VolumeBounds S N}
    (hMin : V.netVolMin = 0) (hMax : V.netVolMax = 0) (wSup wDem : Fin S → Fin N → ℝ) :
    (wSup, wDem) ∈ feasibleVolumeSet V ↔ (wSup, wDem) ∈ netZeroVolumeSet V := by
  rw [netZeroVolumeSet_def]
  constructor
  · intro hFeas
    refine ⟨hFeas, le_antisymm ?_ ?_⟩
    · exact hMax ▸ hFeas.2.2.2.2.2.2
    · exact hMin ▸ hFeas.2.2.2.2.2.1
  · exact fun h ↦ h.1

/-- The net-zero volume constraint set `netZeroVolumeSet V` is convex over `ℝ`. -/
theorem convex_netZeroVolumeSet {S N : ℕ} (V : VolumeBounds S N) :
    Convex ℝ (netZeroVolumeSet V) := by
  rw [convex_iff_add_mem]
  rintro ⟨wSup₁, wDem₁⟩ h₁ ⟨wSup₂, wDem₂⟩ h₂ a b ha hb hab
  rw [mem_netZeroVolumeSet_iff] at h₁ h₂ ⊢
  refine ⟨convex_feasibleVolumeSet V h₁.1 h₂.1 ha hb hab, ?_⟩
  dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
  have hL : (∑ s : Fin S, ∑ n : Fin N, (a • wSup₁ + b • wSup₂) s n) =
      a * (∑ s : Fin S, ∑ n : Fin N, wSup₁ s n) +
        b * (∑ s : Fin S, ∑ n : Fin N, wSup₂ s n) := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      sum_double_convex_combo a b wSup₁ wSup₂
  have hR : (∑ s : Fin S, ∑ n : Fin N, -(a • wDem₁ + b • wDem₂) s n) =
      a * (∑ s : Fin S, ∑ n : Fin N, (-wDem₁ s n)) +
        b * (∑ s : Fin S, ∑ n : Fin N, (-wDem₂ s n)) := by
    have hNeg : ∀ s n, -(a • wDem₁ + b • wDem₂) s n = a * (-wDem₁ s n) + b * (-wDem₂ s n) := by
      intro s n
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp_rw [hNeg, sum_double_convex_combo]
  rw [hL, hR, h₁.2, h₂.2]

/-! ### Convex Ordered Price Constraint Set -/

/-- Bounds defining the ordered convergence bid price set: componentwise box limits and
adjacent segment price separation parameters per node. -/
@[ext]
structure PriceBounds (S N : ℕ) where
  /-- Componentwise lower bounds on supply bid prices. -/
  supplyMin : Fin S → Fin N → ℝ
  /-- Componentwise upper bounds on supply bid prices. -/
  supplyMax : Fin S → Fin N → ℝ
  /-- Componentwise lower bounds on demand bid prices. -/
  demandMin : Fin S → Fin N → ℝ
  /-- Componentwise upper bounds on demand bid prices. -/
  demandMax : Fin S → Fin N → ℝ
  /-- Minimum price gap between consecutive supply bid segments at each node. -/
  supplyMinGap : Fin N → ℝ
  /-- Minimum price gap between consecutive demand bid segments at each node. -/
  demandMinGap : Fin N → ℝ

/-- Ordered price constraint set determined by `P : PriceBounds S N`, enforcing componentwise box
bounds together with adjacent segment ordering and minimum gap inequalities. -/
def orderedPriceSet {S N : ℕ} (P : PriceBounds S N) :
    Set ((Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ)) :=
  {p |
    (∀ s n, P.supplyMin s n ≤ p.1 s n ∧ p.1 s n ≤ P.supplyMax s n) ∧
    (∀ s n, P.demandMin s n ≤ p.2 s n ∧ p.2 s n ≤ P.demandMax s n) ∧
    (∀ (s : Fin S) (h : s.1 + 1 < S) (n : Fin N),
      P.supplyMinGap n ≤ p.1 ⟨s.1 + 1, h⟩ n - p.1 s n) ∧
    (∀ (s : Fin S) (h : s.1 + 1 < S) (n : Fin N),
      P.demandMinGap n ≤ p.2 s n - p.2 ⟨s.1 + 1, h⟩ n)}

theorem orderedPriceSet_def {S N : ℕ} (P : PriceBounds S N) :
    orderedPriceSet P =
      {p |
        (∀ s n, P.supplyMin s n ≤ p.1 s n ∧ p.1 s n ≤ P.supplyMax s n) ∧
        (∀ s n, P.demandMin s n ≤ p.2 s n ∧ p.2 s n ≤ P.demandMax s n) ∧
        (∀ (s : Fin S) (h : s.1 + 1 < S) (n : Fin N),
          P.supplyMinGap n ≤ p.1 ⟨s.1 + 1, h⟩ n - p.1 s n) ∧
        (∀ (s : Fin S) (h : s.1 + 1 < S) (n : Fin N),
          P.demandMinGap n ≤ p.2 s n - p.2 ⟨s.1 + 1, h⟩ n)} :=
  by rfl

@[grind =]
theorem mem_orderedPriceSet_iff {S N : ℕ} (P : PriceBounds S N)
    (p : (Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ)) :
    p ∈ orderedPriceSet P ↔
      (∀ s n, P.supplyMin s n ≤ p.1 s n ∧ p.1 s n ≤ P.supplyMax s n) ∧
      (∀ s n, P.demandMin s n ≤ p.2 s n ∧ p.2 s n ≤ P.demandMax s n) ∧
      (∀ (s : Fin S) (h : s.1 + 1 < S) (n : Fin N),
        P.supplyMinGap n ≤ p.1 ⟨s.1 + 1, h⟩ n - p.1 s n) ∧
      (∀ (s : Fin S) (h : s.1 + 1 < S) (n : Fin N),
        P.demandMinGap n ≤ p.2 s n - p.2 ⟨s.1 + 1, h⟩ n) :=
  by rfl

/-- The ordered price constraint set `orderedPriceSet P` is convex over `ℝ`. -/
theorem convex_orderedPriceSet {S N : ℕ} (P : PriceBounds S N) :
    Convex ℝ (orderedPriceSet P) := by
  rw [convex_iff_add_mem]
  rintro ⟨pSup₁, pDem₁⟩ h₁ ⟨pSup₂, pDem₂⟩ h₂ a b ha hb hab
  rcases h₁ with ⟨hBoxSup₁, hBoxDem₁, hGapSup₁, hGapDem₁⟩
  rcases h₂ with ⟨hBoxSup₂, hBoxDem₂, hGapSup₂, hGapDem₂⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s n
    exact convex_combo_box ha hb hab (hBoxSup₁ s n) (hBoxSup₂ s n)
  · intro s n
    exact convex_combo_box ha hb hab (hBoxDem₁ s n) (hBoxDem₂ s n)
  · intro s h n
    dsimp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      P.supplyMinGap n
          = a * P.supplyMinGap n + b * P.supplyMinGap n := by
            linear_combination -P.supplyMinGap n * hab
      _ ≤ a * (pSup₁ ⟨s.1 + 1, h⟩ n - pSup₁ s n) +
            b * (pSup₂ ⟨s.1 + 1, h⟩ n - pSup₂ s n) :=
          add_le_add (mul_le_mul_of_nonneg_left (hGapSup₁ s h n) ha)
            (mul_le_mul_of_nonneg_left (hGapSup₂ s h n) hb)
      _ = (a * pSup₁ ⟨s.1 + 1, h⟩ n + b * pSup₂ ⟨s.1 + 1, h⟩ n) -
            (a * pSup₁ s n + b * pSup₂ s n) := by ring
  · intro s h n
    dsimp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      P.demandMinGap n
          = a * P.demandMinGap n + b * P.demandMinGap n := by
            linear_combination -P.demandMinGap n * hab
      _ ≤ a * (pDem₁ s n - pDem₁ ⟨s.1 + 1, h⟩ n) +
            b * (pDem₂ s n - pDem₂ ⟨s.1 + 1, h⟩ n) :=
          add_le_add (mul_le_mul_of_nonneg_left (hGapDem₁ s h n) ha)
            (mul_le_mul_of_nonneg_left (hGapDem₂ s h n) hb)
      _ = (a * pDem₁ s n + b * pDem₂ s n) -
            (a * pDem₁ ⟨s.1 + 1, h⟩ n + b * pDem₂ ⟨s.1 + 1, h⟩ n) := by ring

private lemma gap_step_induction {S : ℕ} (f : Fin S → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hAdj : ∀ (s : Fin S) (h : s.1 + 1 < S), d ≤ f ⟨s.1 + 1, h⟩ - f s) :
    ∀ (k : ℕ) (i j : Fin S), i.1 + k + 1 = j.1 → d ≤ f j - f i := by
  intro k
  induction k with
  | zero =>
    intro i j hij
    have hjLt : i.1 + 1 < S := hij ▸ j.isLt
    have hjEq : (⟨i.1 + 1, hjLt⟩ : Fin S) = j := Fin.ext hij
    rw [← hjEq]
    exact hAdj i hjLt
  | succ k ih =>
    intro i j hij
    have hmLt : i.1 + k + 1 < S := by omega
    let m : Fin S := ⟨i.1 + k + 1, hmLt⟩
    have hmStep : d ≤ f m - f i := ih i m rfl
    have hjLt : m.1 + 1 < S := by simp [m]; omega
    have hjEq : (⟨m.1 + 1, hjLt⟩ : Fin S) = j := Fin.ext (by simp [m]; omega)
    have hjStep : d ≤ f j - f m := by
      rw [← hjEq]
      exact hAdj m hjLt
    linarith

private lemma abs_sub_ge_of_adj_gap {S : ℕ} (f : Fin S → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hAdj : ∀ (s : Fin S) (h : s.1 + 1 < S), d ≤ f ⟨s.1 + 1, h⟩ - f s)
    {s s' : Fin S} (hne : s ≠ s') : d ≤ |f s - f s'| := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hDiff : d ≤ f s' - f s :=
      gap_step_induction f d hd hAdj (s'.1 - s.1 - 1) s s' (by omega)
    rw [abs_sub_comm, abs_of_nonneg (le_trans hd hDiff)]
    exact hDiff
  · have hDiff : d ≤ f s - f s' :=
      gap_step_induction f d hd hAdj (s.1 - s'.1 - 1) s' s (by omega)
    rw [abs_of_nonneg (le_trans hd hDiff)]
    exact hDiff

/-- Any two distinct segments of a price vector in `orderedPriceSet P` have supply prices separated
by at least `P.supplyMinGap n` whenever `0 ≤ P.supplyMinGap n`. -/
theorem abs_sub_ge_of_orderedPriceSet {S N : ℕ} {P : PriceBounds S N}
    {pSup pDem : Fin S → Fin N → ℝ} (hp : (pSup, pDem) ∈ orderedPriceSet P)
    {n : Fin N} (hn : 0 ≤ P.supplyMinGap n) {s s' : Fin S} (hne : s ≠ s') :
    P.supplyMinGap n ≤ |pSup s n - pSup s' n| :=
  abs_sub_ge_of_adj_gap (fun s ↦ pSup s n) (P.supplyMinGap n) hn
    (fun s h ↦ hp.2.2.1 s h n) hne

/-- Any two distinct segments of a price vector in `orderedPriceSet P` have demand prices separated
by at least `P.demandMinGap n` whenever `0 ≤ P.demandMinGap n`. -/
theorem abs_sub_demand_ge_of_orderedPriceSet {S N : ℕ} {P : PriceBounds S N}
    {pSup pDem : Fin S → Fin N → ℝ} (hp : (pSup, pDem) ∈ orderedPriceSet P)
    {n : Fin N} (hn : 0 ≤ P.demandMinGap n) {s s' : Fin S} (hne : s ≠ s') :
    P.demandMinGap n ≤ |pDem s n - pDem s' n| := by
  have hAdj : ∀ (s : Fin S) (h : s.1 + 1 < S),
      P.demandMinGap n ≤ (-pDem ⟨s.1 + 1, h⟩ n) - (-pDem s n) := by
    intro s h
    linarith [hp.2.2.2 s h n]
  have hGap : P.demandMinGap n ≤ |-pDem s n - -pDem s' n| :=
    abs_sub_ge_of_adj_gap (fun s ↦ -pDem s n) (P.demandMinGap n) hn hAdj hne
  have hEq : |-pDem s n - -pDem s' n| = |pDem s n - pDem s' n| := by
    rw [← abs_neg (-pDem s n - -pDem s' n)]
    ring_nf
  exact hEq ▸ hGap

/-- When `0 < P.supplyMinGap n`, the supply price curve at node `n` of any element in
`orderedPriceSet P` is strictly increasing (`StrictMono`). -/
theorem strictMono_supplyPrice_of_orderedPriceSet {S N : ℕ} {P : PriceBounds S N}
    {pSup pDem : Fin S → Fin N → ℝ} (hp : (pSup, pDem) ∈ orderedPriceSet P)
    {n : Fin N} (hn : 0 < P.supplyMinGap n) :
    StrictMono (fun s ↦ pSup s n) := by
  intro s s' hlt
  have hDiff : P.supplyMinGap n ≤ pSup s' n - pSup s n :=
    gap_step_induction (fun s ↦ pSup s n) (P.supplyMinGap n) (le_of_lt hn)
      (fun s h ↦ hp.2.2.1 s h n) (s'.1 - s.1 - 1) s s' (by omega)
  linarith

/-- When `0 < P.demandMinGap n`, the demand price curve at node `n` of any element in
`orderedPriceSet P` is strictly decreasing (`StrictAnti`). -/
theorem strictAnti_demandPrice_of_orderedPriceSet {S N : ℕ} {P : PriceBounds S N}
    {pSup pDem : Fin S → Fin N → ℝ} (hp : (pSup, pDem) ∈ orderedPriceSet P)
    {n : Fin N} (hn : 0 < P.demandMinGap n) :
    StrictAnti (fun s ↦ pDem s n) := by
  intro s s' hlt
  have hAdj : ∀ (s : Fin S) (h : s.1 + 1 < S),
      P.demandMinGap n ≤ (-pDem ⟨s.1 + 1, h⟩ n) - (-pDem s n) := by
    intro s h
    linarith [hp.2.2.2 s h n]
  have hDiff : P.demandMinGap n ≤ (-pDem s' n) - (-pDem s n) :=
    gap_step_induction (fun s ↦ -pDem s n) (P.demandMinGap n) (le_of_lt hn)
      hAdj (s'.1 - s.1 - 1) s s' (by omega)
  linarith

/-- Literal unordered pairwise price-gap constraint set (`main.tex:278-279`): componentwise box
bounds together with unordered pairwise separation `|p_s - p_{s'}| ≥ d` for `s ≠ s'`. -/
def unorderedPriceSet {S N : ℕ} (P : PriceBounds S N) :
    Set ((Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ)) :=
  {p |
    (∀ s n, P.supplyMin s n ≤ p.1 s n ∧ p.1 s n ≤ P.supplyMax s n) ∧
    (∀ s n, P.demandMin s n ≤ p.2 s n ∧ p.2 s n ≤ P.demandMax s n) ∧
    (∀ (s s' : Fin S), s ≠ s' → ∀ (n : Fin N),
      P.supplyMinGap n ≤ |p.1 s n - p.1 s' n|) ∧
    (∀ (s s' : Fin S), s ≠ s' → ∀ (n : Fin N),
      P.demandMinGap n ≤ |p.2 s n - p.2 s' n|)}

@[grind =]
theorem mem_unorderedPriceSet_iff {S N : ℕ} (P : PriceBounds S N)
    (p : (Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ)) :
    p ∈ unorderedPriceSet P ↔
      (∀ s n, P.supplyMin s n ≤ p.1 s n ∧ p.1 s n ≤ P.supplyMax s n) ∧
      (∀ s n, P.demandMin s n ≤ p.2 s n ∧ p.2 s n ≤ P.demandMax s n) ∧
      (∀ (s s' : Fin S), s ≠ s' → ∀ (n : Fin N),
        P.supplyMinGap n ≤ |p.1 s n - p.1 s' n|) ∧
      (∀ (s s' : Fin S), s ≠ s' → ∀ (n : Fin N),
        P.demandMinGap n ≤ |p.2 s n - p.2 s' n|) :=
  by rfl

/-- Every ordered price vector in `orderedPriceSet P` belongs to the literal unordered
pairwise-separation set `unorderedPriceSet P` whenever the minimum gaps are nonnegative. -/
theorem orderedPriceSet_subset_unorderedPriceSet {S N : ℕ} {P : PriceBounds S N}
    (hSupGap : ∀ n, 0 ≤ P.supplyMinGap n) (hDemGap : ∀ n, 0 ≤ P.demandMinGap n) :
    orderedPriceSet P ⊆ unorderedPriceSet P := by
  rintro ⟨pSup, pDem⟩ hp
  exact ⟨hp.1, hp.2.1,
    fun _ _ hne n ↦ abs_sub_ge_of_orderedPriceSet hp (hSupGap n) hne,
    fun _ _ hne n ↦ abs_sub_demand_ge_of_orderedPriceSet hp (hDemGap n) hne⟩

/-- Counterexample showing `unorderedPriceSet P` itself fails convexity (`S = 2`, `N = 1`,
`supplyMinGap = 2`, box `[0, 4]` on supply and `{0}` on demand). -/
theorem not_convex_unorderedPriceSet_fin2 :
    let P : PriceBounds 2 1 :=
      { supplyMin := fun _ _ ↦ 0, supplyMax := fun _ _ ↦ 4
        demandMin := fun _ _ ↦ 0, demandMax := fun _ _ ↦ 0
        supplyMinGap := fun _ ↦ 2, demandMinGap := fun _ ↦ 0 }
    ¬ Convex ℝ (unorderedPriceSet P) := by
  intro P hConv
  have h1 : (fun s _ ↦ (![0, 2] : Fin 2 → ℝ) s, fun _ _ ↦ (0 : ℝ)) ∈ unorderedPriceSet P := by
    refine ⟨fun s _ ↦ by fin_cases s <;> norm_num [P], fun _ _ ↦ ⟨le_rfl, le_rfl⟩,
      fun s s' hne _ ↦ ?_, fun _ _ _ _ ↦ by simp [P]⟩
    fin_cases s <;> fin_cases s' <;> simp [P] at hne ⊢
  have h2 : (fun s _ ↦ (![2, 0] : Fin 2 → ℝ) s, fun _ _ ↦ (0 : ℝ)) ∈ unorderedPriceSet P := by
    refine ⟨fun s _ ↦ by fin_cases s <;> norm_num [P], fun _ _ ↦ ⟨le_rfl, le_rfl⟩,
      fun s s' hne _ ↦ ?_, fun _ _ _ _ ↦ by simp [P]⟩
    fin_cases s <;> fin_cases s' <;> simp [P] at hne ⊢
  have hMid := hConv h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hGap := hMid.2.2.1 0 1 (by decide) 0
  simp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, P] at hGap
  norm_num at hGap

/-! ### Daily-to-Hourly Multi-Node Equivalence -/

/-- Flatten an `H`-hour by `N`-node price or parameter vector into a single `(H * N)`-node vector
via `finProdFinEquiv`. -/
def flattenHourlyVec {H N : ℕ} (x : Fin H → Fin N → ℝ) : Fin (H * N) → ℝ :=
  fun hn ↦ x (finProdFinEquiv.symm hn).1 (finProdFinEquiv.symm hn).2

theorem flattenHourlyVec_def {H N : ℕ} (x : Fin H → Fin N → ℝ) :
    flattenHourlyVec x =
      fun hn ↦ x (finProdFinEquiv.symm hn).1 (finProdFinEquiv.symm hn).2 := by
  rfl

@[simp, grind =]
theorem flattenHourlyVec_apply {H N : ℕ} (x : Fin H → Fin N → ℝ) (hn : Fin (H * N)) :
    flattenHourlyVec x hn = x (finProdFinEquiv.symm hn).1 (finProdFinEquiv.symm hn).2 := by
  rfl

theorem flattenHourlyVec_finProdFinEquiv {H N : ℕ} (x : Fin H → Fin N → ℝ)
    (h : Fin H) (n : Fin N) :
    flattenHourlyVec x (finProdFinEquiv (h, n)) = x h n := by
  simp [flattenHourlyVec]

/-- Flatten a family of `H` hourly `N`-node convergence bids into a single multi-node convergence
bid with `H * N` effective nodes via `finProdFinEquiv`. -/
def flattenHourlyBid {H S N : ℕ} (b : Fin H → ConvergenceBid S N) :
    ConvergenceBid S (H * N) where
  supplyVol s hn := (b (finProdFinEquiv.symm hn).1).supplyVol s (finProdFinEquiv.symm hn).2
  supplyPrice s hn := (b (finProdFinEquiv.symm hn).1).supplyPrice s (finProdFinEquiv.symm hn).2
  demandVol s hn := (b (finProdFinEquiv.symm hn).1).demandVol s (finProdFinEquiv.symm hn).2
  demandPrice s hn := (b (finProdFinEquiv.symm hn).1).demandPrice s (finProdFinEquiv.symm hn).2

@[simp, grind =]
theorem flattenHourlyBid_supplyVol {H S N : ℕ} (b : Fin H → ConvergenceBid S N)
    (s : Fin S) (hn : Fin (H * N)) :
    (flattenHourlyBid b).supplyVol s hn =
      (b (finProdFinEquiv.symm hn).1).supplyVol s (finProdFinEquiv.symm hn).2 := by
  rfl

@[simp, grind =]
theorem flattenHourlyBid_supplyPrice {H S N : ℕ} (b : Fin H → ConvergenceBid S N)
    (s : Fin S) (hn : Fin (H * N)) :
    (flattenHourlyBid b).supplyPrice s hn =
      (b (finProdFinEquiv.symm hn).1).supplyPrice s (finProdFinEquiv.symm hn).2 := by
  rfl

@[simp, grind =]
theorem flattenHourlyBid_demandVol {H S N : ℕ} (b : Fin H → ConvergenceBid S N)
    (s : Fin S) (hn : Fin (H * N)) :
    (flattenHourlyBid b).demandVol s hn =
      (b (finProdFinEquiv.symm hn).1).demandVol s (finProdFinEquiv.symm hn).2 := by
  rfl

@[simp, grind =]
theorem flattenHourlyBid_demandPrice {H S N : ℕ} (b : Fin H → ConvergenceBid S N)
    (s : Fin S) (hn : Fin (H * N)) :
    (flattenHourlyBid b).demandPrice s hn =
      (b (finProdFinEquiv.symm hn).1).demandPrice s (finProdFinEquiv.symm hn).2 := by
  rfl

/-- Flattening `H` hourly convergence bids preserves sign validity if and only if every hourly
bid is sign-valid. -/
theorem isValidBid_flattenHourlyBid_iff {H S N : ℕ} (b : Fin H → ConvergenceBid S N) :
    IsValidBid (flattenHourlyBid b) ↔ ∀ h, IsValidBid (b h) := by
  constructor
  · intro hValid h
    refine ⟨fun s n ↦ ?_, fun s n ↦ ?_⟩
    · simpa using hValid.supplyVol_nonneg s (finProdFinEquiv (h, n))
    · simpa using hValid.demandVol_nonpos s (finProdFinEquiv (h, n))
  · intro hValid
    refine ⟨fun s hn ↦ ?_, fun s hn ↦ ?_⟩
    · exact (hValid (finProdFinEquiv.symm hn).1).supplyVol_nonneg s (finProdFinEquiv.symm hn).2
    · exact (hValid (finProdFinEquiv.symm hn).1).demandVol_nonpos s (finProdFinEquiv.symm hn).2

/-- Equivalence between daily total cleared revenue summed over `H` hours and the single-period
cleared revenue of the flattened `(H * N)`-node convergence bid. -/
theorem dailyClearedRevenue_eq_flattened {H S N : ℕ} (b : Fin H → ConvergenceBid S N)
    (delta lam : Fin H → Fin N → ℝ) :
    ∑ h : Fin H, clearedRevenue (b h) (delta h) (lam h) =
      clearedRevenue (flattenHourlyBid b) (flattenHourlyVec delta) (flattenHourlyVec lam) := by
  rw [clearedRevenue_def]
  symm
  calc
    ∑ hn : Fin (H * N),
        (blockClearedSupply (fun s ↦ (flattenHourlyBid b).supplyVol s hn)
            (fun s ↦ (flattenHourlyBid b).supplyPrice s hn) (flattenHourlyVec lam hn) +
          blockClearedDemand (fun s ↦ (flattenHourlyBid b).demandVol s hn)
            (fun s ↦ (flattenHourlyBid b).demandPrice s hn) (flattenHourlyVec lam hn)) *
          flattenHourlyVec delta hn
        = ∑ p : Fin H × Fin N,
            (blockClearedSupply (fun s ↦ (b p.1).supplyVol s p.2)
                (fun s ↦ (b p.1).supplyPrice s p.2) (lam p.1 p.2) +
              blockClearedDemand (fun s ↦ (b p.1).demandVol s p.2)
                (fun s ↦ (b p.1).demandPrice s p.2) (lam p.1 p.2)) *
              delta p.1 p.2 :=
          Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ ↦ rfl
    _ = ∑ h : Fin H, ∑ n : Fin N,
            (blockClearedSupply (fun s ↦ (b h).supplyVol s n)
                (fun s ↦ (b h).supplyPrice s n) (lam h n) +
              blockClearedDemand (fun s ↦ (b h).demandVol s n)
                (fun s ↦ (b h).demandPrice s n) (lam h n)) *
              delta h n :=
          Fintype.sum_prod_type _
    _ = ∑ h : Fin H, clearedRevenue (b h) (delta h) (lam h) := rfl

/-! ### Concrete 2-Segment, 2-Node Benchmark -/

/-- Non-degenerate 2-segment, 2-node convergence bid with supply-only position at node 0
(`10` MWh at `$25`, `15` MWh at `$35`) and both supply and demand positions at node 1
(`5` MWh supply at `$28`, `-12` MWh demand at `$32`, `-18` MWh demand at `$22`). -/
def sampleBid2x2 : ConvergenceBid 2 2 where
  supplyVol s n := if s.1 = 0 then (if n.1 = 0 then 10 else 5) else (if n.1 = 0 then 15 else 0)
  supplyPrice s n := if s.1 = 0 then (if n.1 = 0 then 25 else 28) else (if n.1 = 0 then 35 else 40)
  demandVol s n := if s.1 = 0 then (if n.1 = 0 then 0 else -12) else (if n.1 = 0 then 0 else -18)
  demandPrice s n := if s.1 = 0 then (if n.1 = 0 then 30 else 32) else (if n.1 = 0 then 20 else 22)

/-- Supply volume evaluation lemma for `sampleBid2x2`. -/
theorem sampleBid2x2_supplyVol (s n : Fin 2) :
    sampleBid2x2.supplyVol s n =
      if s.1 = 0 then (if n.1 = 0 then 10 else 5) else (if n.1 = 0 then 15 else 0) := by rfl

/-- Supply price evaluation lemma for `sampleBid2x2`. -/
theorem sampleBid2x2_supplyPrice (s n : Fin 2) :
    sampleBid2x2.supplyPrice s n =
      if s.1 = 0 then (if n.1 = 0 then 25 else 28) else (if n.1 = 0 then 35 else 40) := by rfl

/-- Demand volume evaluation lemma for `sampleBid2x2`. -/
theorem sampleBid2x2_demandVol (s n : Fin 2) :
    sampleBid2x2.demandVol s n =
      if s.1 = 0 then (if n.1 = 0 then 0 else -12) else (if n.1 = 0 then 0 else -18) := by rfl

/-- Demand price evaluation lemma for `sampleBid2x2`. -/
theorem sampleBid2x2_demandPrice (s n : Fin 2) :
    sampleBid2x2.demandPrice s n =
      if s.1 = 0 then (if n.1 = 0 then 30 else 32) else (if n.1 = 0 then 20 else 22) := by rfl

/-- Non-degenerate volume bounds on `2` segments and `2` nodes. -/
def sampleVolumeBounds2x2 : VolumeBounds 2 2 where
  supplyMin _ _ := 0
  supplyMax _ _ := 20
  demandMin _ _ := -20
  demandMax _ _ := 0
  totalVolCap := 100
  netVolMin := -10
  netVolMax := 10

/-- Non-degenerate price bounds on `2` segments and `2` nodes with positive adjacent segment
gaps (`5` and `8` for supply; `5` and `6` for demand). -/
def samplePriceBounds2x2 : PriceBounds 2 2 where
  supplyMin _ _ := 10
  supplyMax _ _ := 60
  demandMin _ _ := 10
  demandMax _ _ := 60
  supplyMinGap n := if n.1 = 0 then 5 else 8
  demandMinGap n := if n.1 = 0 then 5 else 6

/-- The 2-segment, 2-node benchmark bid `sampleBid2x2` is sign-valid. -/
theorem isValidBid_sampleBid2x2 : IsValidBid sampleBid2x2 := by
  rw [isValidBid_iff]
  simp only [Fin.forall_fin_two, sampleBid2x2_supplyVol, sampleBid2x2_demandVol]
  norm_num

/-- Node 0 of `sampleBid2x2` carries a supply-only position. -/
theorem classifyNodeBid_sampleBid2x2_zero : classifyNodeBid sampleBid2x2 0 = .supplyOnly := by
  refine classifyNodeBid_eq_of_hasNodePositionKind isValidBid_sampleBid2x2 ?_
  rw [hasNodePositionKind_supplyOnly]
  refine ⟨⟨0, by simp [sampleBid2x2_supplyVol]⟩, ?_⟩
  simp [sampleBid2x2_demandVol]

/-- Node 1 of `sampleBid2x2` carries both supply and demand positions. -/
theorem classifyNodeBid_sampleBid2x2_one : classifyNodeBid sampleBid2x2 1 = .bothPositions := by
  refine classifyNodeBid_eq_of_hasNodePositionKind isValidBid_sampleBid2x2 ?_
  rw [hasNodePositionKind_bothPositions]
  exact ⟨⟨0, by simp [sampleBid2x2_supplyVol]⟩, ⟨0, by simp [sampleBid2x2_demandVol]⟩⟩

/-- The volume pair of `sampleBid2x2` belongs to `feasibleVolumeSet sampleVolumeBounds2x2`. -/
theorem sampleBid2x2_mem_feasibleVolumeSet :
    (sampleBid2x2.supplyVol, sampleBid2x2.demandVol) ∈ feasibleVolumeSet sampleVolumeBounds2x2 := by
  rw [mem_feasibleVolumeSet_iff]
  refine ⟨isValidBid_sampleBid2x2.1, isValidBid_sampleBid2x2.2, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fin.forall_fin_two, sampleBid2x2_supplyVol, sampleVolumeBounds2x2]
    norm_num
  · simp only [Fin.forall_fin_two, sampleBid2x2_demandVol, sampleVolumeBounds2x2]
    norm_num
  · simp only [entryL1Diff_def, Fin.sum_univ_two, sampleBid2x2_supplyVol,
      sampleBid2x2_demandVol, sampleVolumeBounds2x2]
    norm_num
  · simp only [entryL1Norm_def, Fin.sum_univ_two, sampleBid2x2_supplyVol,
      sampleBid2x2_demandVol, sampleVolumeBounds2x2]
    norm_num
  · simp only [entryL1Norm_def, Fin.sum_univ_two, sampleBid2x2_supplyVol,
      sampleBid2x2_demandVol, sampleVolumeBounds2x2]
    norm_num

/-- The volume pair of `sampleBid2x2` is net-zero (`30` MWh supply vs. `30` MWh demand) and
hence belongs to `netZeroVolumeSet sampleVolumeBounds2x2`. -/
theorem sampleBid2x2_mem_netZeroVolumeSet :
    (sampleBid2x2.supplyVol, sampleBid2x2.demandVol) ∈ netZeroVolumeSet sampleVolumeBounds2x2 := by
  rw [mem_netZeroVolumeSet_iff]
  refine ⟨sampleBid2x2_mem_feasibleVolumeSet, ?_⟩
  simp only [Fin.sum_univ_two, sampleBid2x2_supplyVol, sampleBid2x2_demandVol]
  norm_num

/-- The price pair of `sampleBid2x2` satisfies all box and adjacent-gap bounds in
`orderedPriceSet samplePriceBounds2x2`. -/
theorem sampleBid2x2_mem_orderedPriceSet :
    (sampleBid2x2.supplyPrice, sampleBid2x2.demandPrice) ∈
      orderedPriceSet samplePriceBounds2x2 := by
  rw [mem_orderedPriceSet_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Fin.forall_fin_two, sampleBid2x2_supplyPrice, samplePriceBounds2x2]
    norm_num
  · simp only [Fin.forall_fin_two, sampleBid2x2_demandPrice, samplePriceBounds2x2]
    norm_num
  · intro s h n
    fin_cases s <;> fin_cases n <;> dsimp at h <;>
      first | omega | (simp [sampleBid2x2_supplyPrice, samplePriceBounds2x2]; norm_num)
  · intro s h n
    fin_cases s <;> fin_cases n <;> dsimp at h <;>
      first | omega | (simp [sampleBid2x2_demandPrice, samplePriceBounds2x2]; norm_num)

/-- Concrete cleared financial revenue evaluation on `sampleBid2x2` for spread prices
`delta = ![4, -3]` and day-ahead LMPs `lam = ![30, 25]`: node 0 clears segment 0 supply
(`10 * 4 = 40`) and node 1 clears segment 0 demand (`(-12) * (-3) = 36`), totaling `76`. -/
theorem clearedRevenue_sampleBid2x2 :
    clearedRevenue sampleBid2x2 ![4, -3] ![30, 25] = 76 := by
  simp only [clearedRevenue_def, blockClearedSupply_def, blockClearedDemand_def,
    Fin.sum_univ_two, sampleBid2x2_supplyVol, sampleBid2x2_supplyPrice,
    sampleBid2x2_demandVol, sampleBid2x2_demandPrice]
  norm_num

/-- Counterexample showing that without segment ordering, the pairwise price-separation constraint
`|p s - p s'| ≥ d` for `s ≠ s'` defines a non-convex set even for `S = 2` and `d = 2`. -/
theorem not_convex_unorderedPriceGapSet :
    ¬ Convex ℝ {p : Fin 2 → ℝ | (∀ s, (0 : ℝ) ≤ p s ∧ p s ≤ 4) ∧
      ∀ s s' : Fin 2, s ≠ s' → (2 : ℝ) ≤ |p s - p s'|} := by
  intro hConv
  have h1 : (![0, 2] : Fin 2 → ℝ) ∈ {p : Fin 2 → ℝ |
      (∀ s, (0 : ℝ) ≤ p s ∧ p s ≤ 4) ∧ ∀ s s' : Fin 2, s ≠ s' → (2 : ℝ) ≤ |p s - p s'|} := by
    refine ⟨fun s ↦ by fin_cases s <;> norm_num, fun s s' hne ↦ ?_⟩
    fin_cases s <;> fin_cases s' <;> simp at hne ⊢
  have h2 : (![2, 0] : Fin 2 → ℝ) ∈ {p : Fin 2 → ℝ |
      (∀ s, (0 : ℝ) ≤ p s ∧ p s ≤ 4) ∧ ∀ s s' : Fin 2, s ≠ s' → (2 : ℝ) ≤ |p s - p s'|} := by
    refine ⟨fun s ↦ by fin_cases s <;> norm_num, fun s s' hne ↦ ?_⟩
    fin_cases s <;> fin_cases s' <;> simp at hne ⊢
  have hMid := hConv h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hGap := hMid.2 0 1 (by decide)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hGap
  norm_num at hGap

end Papers.arxiv_2210_06543
