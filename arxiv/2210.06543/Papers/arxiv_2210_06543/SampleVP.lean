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

public import Papers.arxiv_2210_06543.BidCurves
public import Papers.arxiv_2210_06543.SampleCVaR
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Tactic

/-!
# Sample-Based Volume-Price (sample-VP) MILP and Exact LP Grid Equivalence

Formalization of the sample-based mean-Expected Shortfall volume-price convergence bidding MILP
(Eq. (6)), precomputed cleared-rejected delta price matrices (Eq. (7)), nodal-aggregate volume and
box price constraints, the exact `sample-VP` linear program (Eq. (8)), canonical `(T + 1)`-point
grid reductions, exact MILP-to-LP equivalence theorems (`T + 1 ≤ S` and the day-ahead `T ≤ S`
boundary case), and finite-sample counterexamples for omitted box endpoints and `S < T + 1` from
Mones and Lovett, "A General Stochastic Optimization Framework for Convergence Bidding"
(`arXiv:2210.06543v4`).

## Main declarations

- **Sample-VP MILP (Eq. (6))**: `vpSampleMILPObj`, `IsFeasibleVPSampleMILP`, `vpSampleMILPVal`.
- **Cleared-rejected matrices (Eq. (7))**: `clearedSupplyDelta`, `clearedDemandDelta`.
- **Nodal and box bounds**: `NodalVolumeBounds`, `NodalVolumeBounds.toSegmentBounds`,
  `IsFeasibleGridVolumes`, `nodalVolumeSet`, `mem_feasibleVolumeSet_toSegmentBounds_one_iff`,
  `convex_isFeasibleGridVolumes`, `BoxPriceBounds`, `BoxPriceBounds.toPriceBounds`.
- **Sample-VP LP (Eq. (8))**: `sampleVPLPRevenue`, `IsFeasibleSampleVPLP`, `sampleVPLPObj`,
  `sampleVPLPVal`, `bddAbove_sampleVPLP`, `convex_sampleVPLP_feasible`.
- **Canonical grids and exact reduction**: `exists_grid_supply_indicator_eq`,
  `exists_grid_demand_indicator_eq`, `canonicalSupplyGrid`, `canonicalDemandGrid`,
  `vpSampleMILP_feasible_to_sampleVPLP`, `vpSampleMILP_val_le_sampleVPLP_val`,
  `vpSampleMILP_val_eq_sampleVPLP_val_one`, `sampleVPLP_feasible_to_vpSampleMILP`,
  `vpSampleMILP_val_eq_sampleVPLP_val`, `vpSampleMILP_val_eq_sampleVPLP_val_dayAhead`.
- **Necessity counterexamples**: `vpSampleMILP_feasible_but_dayAheadGrid_infeasible`,
  `vpSampleMILP_oneSeg_lt_sampleVPLP`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.06543v4`), Section II-D
(Eqs. (6)–(8)).

## Formalization Notes

Section II-D states without qualification that optimal bid prices can be selected from the training
day-ahead prices `λ_t^n` (so `\overline{P}, \underline{P} ≤ T`) and that the resulting LP (Eq. (8))
is an exact reformulation of the `S`-segment MILP (Eq. (6)). Two boundary conditions are required:
(1) when `nodeSupplyMin n > 0` (or `nodeDemandMax n < 0`) and `pSupMax n` (respectively `pDemMin n`)
is not attained in `M.dayAhead`, restricting to `M.dayAhead` excludes non-clearing bids inside
`[pSupMin n, pSupMax n]` (`vpSampleMILP_feasible_but_dayAheadGrid_infeasible`), requiring a
`(T + 1)`-point grid (`canonicalSupplyGrid` / `canonicalDemandGrid`); (2) multi-segment capacity
`T + 1 ≤ S` (or `T ≤ S` when endpoints are attained) is needed for the LP-to-MILP embedding, and
`S = 1 < T + 1` can yield a strictly lower MILP optimum (`vpSampleMILP_oneSeg_lt_sampleVPLP`).
-/

public section

namespace Papers.arxiv_2210_06543

open scoped BigOperators

/-! ### `sample-VP` MILP (Eq. 6) and Cleared-Rejected Spread Matrices (Eq. 7) -/

section SampleMILPDefs
variable {T N : ℕ} (M : MarketSample T N)

/-- Sample-average cleared revenue objective of convergence bid `b` on market dataset `M`. -/
noncomputable def vpSampleMILPObj {S : ℕ} (b : ConvergenceBid S N) : ℝ :=
  (∑ t, clearedRevenue b (spread M t) (M.dayAhead t)) / T

theorem vpSampleMILPObj_def {S : ℕ} (b : ConvergenceBid S N) :
    vpSampleMILPObj M b = (∑ t, clearedRevenue b (spread M t) (M.dayAhead t)) / T := by rfl

@[simp, grind =]
theorem vpSampleMILPObj_apply {S : ℕ} (b : ConvergenceBid S N) :
    vpSampleMILPObj M b = (∑ t, clearedRevenue b (spread M t) (M.dayAhead t)) / T := by rfl

section
variable {S : ℕ} (Wset Pset : Set ((Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ))) (K rho : ℝ)

/-- Feasibility predicate for the `sample-VP` mixed-integer linear program (Eq. (6)). -/
def IsFeasibleVPSampleMILP (b : ConvergenceBid S N) : Prop :=
  (b.supplyVol, b.demandVol) ∈ Wset ∧ (b.supplyPrice, b.demandPrice) ∈ Pset ∧
    IsSampleCVaRFeasible T K rho (fun t ↦ clearedRevenue b (spread M t) (M.dayAhead t))

theorem isFeasibleVPSampleMILP_def (b : ConvergenceBid S N) :
    IsFeasibleVPSampleMILP M Wset Pset K rho b ↔
      (b.supplyVol, b.demandVol) ∈ Wset ∧ (b.supplyPrice, b.demandPrice) ∈ Pset ∧
        IsSampleCVaRFeasible T K rho (fun t ↦ clearedRevenue b (spread M t) (M.dayAhead t)) :=
  by rfl

@[grind =]
theorem isFeasibleVPSampleMILP_iff (b : ConvergenceBid S N) :
    IsFeasibleVPSampleMILP M Wset Pset K rho b ↔
      (b.supplyVol, b.demandVol) ∈ Wset ∧ (b.supplyPrice, b.demandPrice) ∈ Pset ∧
        IsSampleCVaRFeasible T K rho (fun t ↦ clearedRevenue b (spread M t) (M.dayAhead t)) :=
  by rfl

/-- Optimal objective value of the `sample-VP` MILP (Eq. (6)). -/
noncomputable def vpSampleMILPVal : ℝ :=
  sSup (vpSampleMILPObj M '' {b | IsFeasibleVPSampleMILP M Wset Pset K rho b})

theorem vpSampleMILPVal_def :
    vpSampleMILPVal M Wset Pset K rho =
      sSup (vpSampleMILPObj M '' {b | IsFeasibleVPSampleMILP M Wset Pset K rho b}) := by rfl

end

variable {P : ℕ} (pGrid : Fin P → Fin N → ℝ) (t : Fin T) (q : Fin P) (n : Fin N)

/-- Precomputed cleared-rejected supply spread matrix entry (Eq. (7)). -/
noncomputable def clearedSupplyDelta : ℝ :=
  if pGrid q n ≤ M.dayAhead t n then spread M t n else 0

theorem clearedSupplyDelta_def : clearedSupplyDelta M pGrid t q n =
    if pGrid q n ≤ M.dayAhead t n then spread M t n else 0 := by rfl

@[simp, grind =]
theorem clearedSupplyDelta_apply : clearedSupplyDelta M pGrid t q n =
    if pGrid q n ≤ M.dayAhead t n then spread M t n else 0 := by rfl

/-- Precomputed cleared-rejected demand spread matrix entry (Eq. (7)). -/
noncomputable def clearedDemandDelta : ℝ :=
  if M.dayAhead t n ≤ pGrid q n then spread M t n else 0

theorem clearedDemandDelta_def : clearedDemandDelta M pGrid t q n =
    if M.dayAhead t n ≤ pGrid q n then spread M t n else 0 := by rfl

@[simp, grind =]
theorem clearedDemandDelta_apply : clearedDemandDelta M pGrid t q n =
    if M.dayAhead t n ≤ pGrid q n then spread M t n else 0 := by rfl

end SampleMILPDefs

/-! ### Nodal Volume Bounds and Box Price Bounds -/

/-- Nodal-aggregate volume bounds across `N` biddable nodes. -/
@[ext]
structure NodalVolumeBounds (N : ℕ) where
  /-- Lower bounds on total nodal supply volume. -/
  nodeSupplyMin : Fin N → ℝ
  /-- Upper bounds on total nodal supply volume. -/
  nodeSupplyMax : Fin N → ℝ
  /-- Lower bounds on total nodal demand volume. -/
  nodeDemandMin : Fin N → ℝ
  /-- Upper bounds on total nodal demand volume. -/
  nodeDemandMax : Fin N → ℝ
  /-- Upper bound on total attempted volume across all nodes. -/
  totalVolCap : ℝ
  /-- Lower bound on net volume across all nodes. -/
  netVolMin : ℝ
  /-- Upper bound on net volume across all nodes. -/
  netVolMax : ℝ

/-- Segment-level `VolumeBounds S N` induced by nodal-aggregate bounds `B`. -/
def NodalVolumeBounds.toSegmentBounds {N : ℕ} (B : NodalVolumeBounds N) (S : ℕ) :
    VolumeBounds S N where
  supplyMin _ n := B.nodeSupplyMin n
  supplyMax _ n := B.nodeSupplyMax n
  demandMin _ n := B.nodeDemandMin n
  demandMax _ n := B.nodeDemandMax n
  totalVolCap := B.totalVolCap
  netVolMin := B.netVolMin
  netVolMax := B.netVolMax

section SampleGridVolDefs
variable {Psup Pdem N : ℕ} (B : NodalVolumeBounds N)
  (wSup : Fin Psup → Fin N → ℝ) (wDem : Fin Pdem → Fin N → ℝ)

/-- Nodal-aggregate feasible volume predicate on grid weights `wSup` and `wDem`. -/
def IsFeasibleGridVolumes : Prop :=
  (∀ q n, 0 ≤ wSup q n) ∧ (∀ q n, wDem q n ≤ 0) ∧
  (∀ n, B.nodeSupplyMin n ≤ ∑ q, wSup q n ∧ ∑ q, wSup q n ≤ B.nodeSupplyMax n) ∧
  (∀ n, B.nodeDemandMin n ≤ ∑ q, wDem q n ∧ ∑ q, wDem q n ≤ B.nodeDemandMax n) ∧
  (∑ n, ((∑ q, wSup q n) - (∑ q, wDem q n))) ≤ B.totalVolCap ∧
  B.netVolMin ≤ (∑ n, ((∑ q, wSup q n) + (∑ q, wDem q n))) ∧
  (∑ n, ((∑ q, wSup q n) + (∑ q, wDem q n))) ≤ B.netVolMax

theorem isFeasibleGridVolumes_def :
    IsFeasibleGridVolumes B wSup wDem ↔ (∀ q n, 0 ≤ wSup q n) ∧ (∀ q n, wDem q n ≤ 0) ∧
      (∀ n, B.nodeSupplyMin n ≤ ∑ q, wSup q n ∧ ∑ q, wSup q n ≤ B.nodeSupplyMax n) ∧
      (∀ n, B.nodeDemandMin n ≤ ∑ q, wDem q n ∧ ∑ q, wDem q n ≤ B.nodeDemandMax n) ∧
      (∑ n, ((∑ q, wSup q n) - (∑ q, wDem q n))) ≤ B.totalVolCap ∧
      B.netVolMin ≤ (∑ n, ((∑ q, wSup q n) + (∑ q, wDem q n))) ∧
      (∑ n, ((∑ q, wSup q n) + (∑ q, wDem q n))) ≤ B.netVolMax := Iff.rfl

@[grind =]
theorem isFeasibleGridVolumes_iff :
    IsFeasibleGridVolumes B wSup wDem ↔ (∀ q n, 0 ≤ wSup q n) ∧ (∀ q n, wDem q n ≤ 0) ∧
      (∀ n, B.nodeSupplyMin n ≤ ∑ q, wSup q n ∧ ∑ q, wSup q n ≤ B.nodeSupplyMax n) ∧
      (∀ n, B.nodeDemandMin n ≤ ∑ q, wDem q n ∧ ∑ q, wDem q n ≤ B.nodeDemandMax n) ∧
      (∑ n, ((∑ q, wSup q n) - (∑ q, wDem q n))) ≤ B.totalVolCap ∧
      B.netVolMin ≤ (∑ n, ((∑ q, wSup q n) + (∑ q, wDem q n))) ∧
      (∑ n, ((∑ q, wSup q n) + (∑ q, wDem q n))) ≤ B.netVolMax := Iff.rfl

end SampleGridVolDefs

/-- Nodal-aggregate feasible volume constraint set on `S`-segment bids induced by `B`. -/
def nodalVolumeSet {N : ℕ} (B : NodalVolumeBounds N) (S : ℕ) :
    Set ((Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ)) :=
  {w | IsFeasibleGridVolumes B w.1 w.2}

theorem mem_nodalVolumeSet_iff {N : ℕ} (B : NodalVolumeBounds N) (S : ℕ)
    (w : (Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ)) :
    w ∈ nodalVolumeSet B S ↔ IsFeasibleGridVolumes B w.1 w.2 := by rfl

/-- For `S = 1`, `feasibleVolumeSet (B.toSegmentBounds 1)` coincides with `nodalVolumeSet B 1`. -/
theorem mem_feasibleVolumeSet_toSegmentBounds_one_iff {N : ℕ} (B : NodalVolumeBounds N)
    (wSup wDem : Fin 1 → Fin N → ℝ) :
    (wSup, wDem) ∈ feasibleVolumeSet (B.toSegmentBounds 1) ↔
      IsFeasibleGridVolumes B wSup wDem := by
  have hL1 : (∀ n, 0 ≤ wSup 0 n) → (∀ n, wDem 0 n ≤ 0) →
      entryL1Diff wSup wDem = ∑ n, (wSup 0 n - wDem 0 n) := fun hS hD ↦ by
    rw [entryL1Diff_def, Fin.sum_univ_one]
    exact Finset.sum_congr rfl fun n _ ↦ abs_of_nonneg (sub_nonneg.mpr ((hD n).trans (hS n)))
  have hNet : (∀ n, 0 ≤ wSup 0 n) → (∀ n, wDem 0 n ≤ 0) →
      entryL1Norm wSup - entryL1Norm wDem = ∑ n, (wSup 0 n + wDem 0 n) := fun hS hD ↦ by
    rw [entryL1Norm_def, entryL1Norm_def, Fin.sum_univ_one, Fin.sum_univ_one,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [abs_of_nonneg (hS n), abs_of_nonpos (hD n)]
      ring
  rw [mem_feasibleVolumeSet_iff, isFeasibleGridVolumes_iff]
  simp only [Fin.forall_fin_one, Fin.sum_univ_one, NodalVolumeBounds.toSegmentBounds]
  constructor <;> rintro ⟨hS, hD, hBS, hBD, hCap, hNMin, hNMax⟩
  · rw [hL1 hS hD] at hCap
    rw [hNet hS hD] at hNMin hNMax
    exact ⟨hS, hD, hBS, hBD, hCap, hNMin, hNMax⟩
  · rw [hL1 hS hD, hNet hS hD]
    exact ⟨hS, hD, hBS, hBD, hCap, hNMin, hNMax⟩

/-- Nodal-aggregate `NodalVolumeBounds N` induced by segment-level `V : VolumeBounds S N` via
segment summation per node. -/
def VolumeBounds.toNodalBounds {S N : ℕ} (V : VolumeBounds S N) : NodalVolumeBounds N where
  nodeSupplyMin n := ∑ s : Fin S, V.supplyMin s n
  nodeSupplyMax n := ∑ s : Fin S, V.supplyMax s n
  nodeDemandMin n := ∑ s : Fin S, V.demandMin s n
  nodeDemandMax n := ∑ s : Fin S, V.demandMax s n
  totalVolCap := V.totalVolCap
  netVolMin := V.netVolMin
  netVolMax := V.netVolMax

/-- Every bid volume pair in the per-segment set `feasibleVolumeSet V` belongs to the
nodal-aggregate set `nodalVolumeSet V.toNodalBounds S`. -/
theorem mem_nodalVolumeSet_of_mem_feasibleVolumeSet {S N : ℕ} (V : VolumeBounds S N)
    {wSup wDem : Fin S → Fin N → ℝ} (hw : (wSup, wDem) ∈ feasibleVolumeSet V) :
    (wSup, wDem) ∈ nodalVolumeSet V.toNodalBounds S := by
  rw [mem_feasibleVolumeSet_iff] at hw
  rcases hw with ⟨hSup, hDem, hBoxSup, hBoxDem, hCap, hNetMin, hNetMax⟩
  dsimp only at hSup hDem hBoxSup hBoxDem hCap hNetMin hNetMax
  change IsFeasibleGridVolumes V.toNodalBounds wSup wDem
  rw [isFeasibleGridVolumes_iff]
  dsimp only [VolumeBounds.toNodalBounds]
  refine ⟨hSup, hDem, fun n ↦ ⟨Finset.sum_le_sum fun s _ ↦ (hBoxSup s n).1,
      Finset.sum_le_sum fun s _ ↦ (hBoxSup s n).2⟩,
    fun n ↦ ⟨Finset.sum_le_sum fun s _ ↦ (hBoxDem s n).1,
      Finset.sum_le_sum fun s _ ↦ (hBoxDem s n).2⟩, ?_, ?_, ?_⟩
  · rw [entryL1Diff_eq_sum_sub_of_sign hSup hDem, Finset.sum_comm] at hCap
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ ↦ ?_)) hCap
    rw [Finset.sum_sub_distrib]
  · rw [netVol_eq_sum_add_of_sign hSup hDem, Finset.sum_comm] at hNetMin
    refine hNetMin.trans (le_of_eq (Finset.sum_congr rfl fun n _ ↦ ?_))
    rw [Finset.sum_add_distrib]
  · rw [netVol_eq_sum_add_of_sign hSup hDem, Finset.sum_comm] at hNetMax
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ ↦ ?_)) hNetMax
    rw [Finset.sum_add_distrib]

/-- When nodal lower supply bounds satisfy `nodeSupplyMin n ≤ 0` and nodal upper demand bounds
satisfy `0 ≤ nodeDemandMax n`, any element of `nodalVolumeSet B S` satisfies the per-segment bounds
`feasibleVolumeSet (B.toSegmentBounds S)`. -/
theorem mem_feasibleVolumeSet_toSegmentBounds_of_nodalVolumeSet {S N : ℕ} {B : NodalVolumeBounds N}
    (hSupMin : ∀ n, B.nodeSupplyMin n ≤ 0) (hDemMax : ∀ n, 0 ≤ B.nodeDemandMax n)
    {wSup wDem : Fin S → Fin N → ℝ} (hw : (wSup, wDem) ∈ nodalVolumeSet B S) :
    (wSup, wDem) ∈ feasibleVolumeSet (B.toSegmentBounds S) := by
  change IsFeasibleGridVolumes B wSup wDem at hw
  rcases hw with ⟨hSup, hDem, hBoxSup, hBoxDem, hCap, hNetMin, hNetMax⟩
  rw [mem_feasibleVolumeSet_iff]
  dsimp only [NodalVolumeBounds.toSegmentBounds]
  refine ⟨hSup, hDem, fun s n ↦ ⟨(hSupMin n).trans (hSup s n), ?_⟩,
    fun s n ↦ ⟨?_, (hDem s n).trans (hDemMax n)⟩, ?_, ?_, ?_⟩
  · exact (Finset.single_le_sum (fun j _ ↦ hSup j n) (Finset.mem_univ s)).trans (hBoxSup n).2
  · have hNeg := Finset.single_le_sum (fun j _ ↦ neg_nonneg.mpr (hDem j n)) (Finset.mem_univ s)
    rw [Finset.sum_neg_distrib] at hNeg
    linarith [(hBoxDem n).1]
  · rw [entryL1Diff_eq_sum_sub_of_sign hSup hDem, Finset.sum_comm]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ ↦ ?_)) hCap
    rw [Finset.sum_sub_distrib]
  · rw [netVol_eq_sum_add_of_sign hSup hDem, Finset.sum_comm]
    refine hNetMin.trans (le_of_eq (Finset.sum_congr rfl fun n _ ↦ ?_))
    rw [Finset.sum_add_distrib]
  · rw [netVol_eq_sum_add_of_sign hSup hDem, Finset.sum_comm]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ ↦ ?_)) hNetMax
    rw [Finset.sum_add_distrib]

private lemma convex_combo_interval {a b x₁ x₂ lo hi : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : lo ≤ x₁ ∧ x₁ ≤ hi) (h₂ : lo ≤ x₂ ∧ x₂ ≤ hi) :
    lo ≤ a * x₁ + b * x₂ ∧ a * x₁ + b * x₂ ≤ hi :=
  ⟨by calc
      lo = a * lo + b * lo := by linear_combination -lo * hab
      _ ≤ a * x₁ + b * x₂ :=
        add_le_add (mul_le_mul_of_nonneg_left h₁.1 ha) (mul_le_mul_of_nonneg_left h₂.1 hb),
   by calc
      a * x₁ + b * x₂ ≤ a * hi + b * hi :=
        add_le_add (mul_le_mul_of_nonneg_left h₁.2 ha) (mul_le_mul_of_nonneg_left h₂.2 hb)
      _ = hi := by linear_combination hi * hab⟩

/-- The nodal-aggregate grid volume set `{w | IsFeasibleGridVolumes B w.1 w.2}` is convex. -/
theorem convex_isFeasibleGridVolumes {Psup Pdem N : ℕ} (B : NodalVolumeBounds N) :
    Convex ℝ {w : (Fin Psup → Fin N → ℝ) × (Fin Pdem → Fin N → ℝ) |
      IsFeasibleGridVolumes B w.1 w.2} := by
  rw [convex_iff_add_mem]
  rintro ⟨wSup₁, wDem₁⟩ hw₁ ⟨wSup₂, wDem₂⟩ hw₂ a b ha hb hab
  change IsFeasibleGridVolumes B wSup₁ wDem₁ at hw₁
  change IsFeasibleGridVolumes B wSup₂ wDem₂ at hw₂
  rcases hw₁ with ⟨hSup₁, hDem₁, hBoxSup₁, hBoxDem₁, hCap₁, hNetMin₁, hNetMax₁⟩
  rcases hw₂ with ⟨hSup₂, hDem₂, hBoxSup₂, hBoxDem₂, hCap₂, hNetMin₂, hNetMax₂⟩
  have hSum : ∀ {P : ℕ} (u₁ u₂ : Fin P → Fin N → ℝ) (n : Fin N),
      ∑ q, (a • u₁ + b • u₂) q n = a * (∑ q, u₁ q n) + b * (∑ q, u₂ q n) :=
    fun u₁ u₂ n ↦ by simp [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hAgg : ∀ s : ℝ,
      (∑ n, ((a * ∑ q, wSup₁ q n + b * ∑ q, wSup₂ q n) +
        s * (a * ∑ q, wDem₁ q n + b * ∑ q, wDem₂ q n))) =
      a * (∑ n, ((∑ q, wSup₁ q n) + s * (∑ q, wDem₁ q n))) +
        b * (∑ n, ((∑ q, wSup₂ q n) + s * (∑ q, wDem₂ q n))) := fun s ↦ by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  change IsFeasibleGridVolumes B (a • wSup₁ + b • wSup₂) (a • wDem₁ + b • wDem₂)
  rw [isFeasibleGridVolumes_iff]
  refine ⟨fun q n ↦ add_nonneg (mul_nonneg ha (hSup₁ q n)) (mul_nonneg hb (hSup₂ q n)),
    fun q n ↦ add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hDem₁ q n))
      (mul_nonpos_of_nonneg_of_nonpos hb (hDem₂ q n)),
    fun n ↦ hSum wSup₁ wSup₂ n ▸ convex_combo_interval ha hb hab (hBoxSup₁ n) (hBoxSup₂ n),
    fun n ↦ hSum wDem₁ wDem₂ n ▸ convex_combo_interval ha hb hab (hBoxDem₁ n) (hBoxDem₂ n),
    ?_, ?_, ?_⟩
  · simp_rw [hSum wSup₁ wSup₂, hSum wDem₁ wDem₂]
    have hm1 := hAgg (-1)
    simp only [neg_one_mul, ← sub_eq_add_neg] at hm1
    rw [hm1]
    calc
      a * ∑ n, (∑ q, wSup₁ q n - ∑ q, wDem₁ q n) +
          b * ∑ n, (∑ q, wSup₂ q n - ∑ q, wDem₂ q n)
          ≤ a * B.totalVolCap + b * B.totalVolCap :=
            add_le_add (mul_le_mul_of_nonneg_left hCap₁ ha) (mul_le_mul_of_nonneg_left hCap₂ hb)
      _ = B.totalVolCap := by linear_combination B.totalVolCap * hab
  · simp_rw [hSum wSup₁ wSup₂, hSum wDem₁ wDem₂]
    have h1 := hAgg 1
    simp only [one_mul] at h1
    rw [h1]
    calc
      B.netVolMin = a * B.netVolMin + b * B.netVolMin := by linear_combination -B.netVolMin * hab
      _ ≤ a * ∑ n, (∑ q, wSup₁ q n + ∑ q, wDem₁ q n) +
            b * ∑ n, (∑ q, wSup₂ q n + ∑ q, wDem₂ q n) :=
          add_le_add (mul_le_mul_of_nonneg_left hNetMin₁ ha) (mul_le_mul_of_nonneg_left hNetMin₂ hb)
  · simp_rw [hSum wSup₁ wSup₂, hSum wDem₁ wDem₂]
    have h1 := hAgg 1
    simp only [one_mul] at h1
    rw [h1]
    calc
      a * ∑ n, (∑ q, wSup₁ q n + ∑ q, wDem₁ q n) +
          b * ∑ n, (∑ q, wSup₂ q n + ∑ q, wDem₂ q n)
          ≤ a * B.netVolMax + b * B.netVolMax :=
            add_le_add (mul_le_mul_of_nonneg_left hNetMax₁ ha)
              (mul_le_mul_of_nonneg_left hNetMax₂ hb)
      _ = B.netVolMax := by linear_combination B.netVolMax * hab

/-- Box price bounds per node for supply and demand convergence bids. -/
@[ext]
structure BoxPriceBounds (N : ℕ) where
  /-- Lower bounds on supply bid prices at each node. -/
  pSupMin : Fin N → ℝ
  /-- Upper bounds on supply bid prices at each node. -/
  pSupMax : Fin N → ℝ
  /-- Lower bounds on demand bid prices at each node. -/
  pDemMin : Fin N → ℝ
  /-- Upper bounds on demand bid prices at each node. -/
  pDemMax : Fin N → ℝ

/-- Segment-level `PriceBounds S N` induced by box price bounds `P` with zero adjacent gap. -/
def BoxPriceBounds.toPriceBounds {N : ℕ} (P : BoxPriceBounds N) (S : ℕ) : PriceBounds S N where
  supplyMin _ n := P.pSupMin n
  supplyMax _ n := P.pSupMax n
  demandMin _ n := P.pDemMin n
  demandMax _ n := P.pDemMax n
  supplyMinGap _ := 0
  demandMinGap _ := 0

@[simp]
theorem BoxPriceBounds.toPriceBounds_supplyMin {N : ℕ} (P : BoxPriceBounds N) (S : ℕ)
    (s : Fin S) (n : Fin N) : (P.toPriceBounds S).supplyMin s n = P.pSupMin n := by rfl

@[simp]
theorem BoxPriceBounds.toPriceBounds_supplyMax {N : ℕ} (P : BoxPriceBounds N) (S : ℕ)
    (s : Fin S) (n : Fin N) : (P.toPriceBounds S).supplyMax s n = P.pSupMax n := by rfl

@[simp]
theorem BoxPriceBounds.toPriceBounds_demandMin {N : ℕ} (P : BoxPriceBounds N) (S : ℕ)
    (s : Fin S) (n : Fin N) : (P.toPriceBounds S).demandMin s n = P.pDemMin n := by rfl

@[simp]
theorem BoxPriceBounds.toPriceBounds_demandMax {N : ℕ} (P : BoxPriceBounds N) (S : ℕ)
    (s : Fin S) (n : Fin N) : (P.toPriceBounds S).demandMax s n = P.pDemMax n := by rfl

@[simp]
theorem BoxPriceBounds.toPriceBounds_supplyMinGap {N : ℕ} (P : BoxPriceBounds N) (S : ℕ)
    (n : Fin N) : (P.toPriceBounds S).supplyMinGap n = 0 := by rfl

@[simp]
theorem BoxPriceBounds.toPriceBounds_demandMinGap {N : ℕ} (P : BoxPriceBounds N) (S : ℕ)
    (n : Fin N) : (P.toPriceBounds S).demandMinGap n = 0 := by rfl

/-! ### `sample-VP` Linear Program (Eq. 8) -/

section SampleVPLPDefs
variable {T Psup Pdem N : ℕ} (M : MarketSample T N)
  (pSupGrid : Fin Psup → Fin N → ℝ) (pDemGrid : Fin Pdem → Fin N → ℝ)

/-- Sample revenue at period `t` in the `sample-VP` LP (Eq. (8)). -/
noncomputable def sampleVPLPRevenue (wSup : Fin Psup → Fin N → ℝ) (wDem : Fin Pdem → Fin N → ℝ)
    (t : Fin T) : ℝ :=
  ∑ n, ((∑ q, clearedSupplyDelta M pSupGrid t q n * wSup q n) +
    (∑ q, clearedDemandDelta M pDemGrid t q n * wDem q n))

theorem sampleVPLPRevenue_def (wSup : Fin Psup → Fin N → ℝ) (wDem : Fin Pdem → Fin N → ℝ)
    (t : Fin T) :
    sampleVPLPRevenue M pSupGrid pDemGrid wSup wDem t = ∑ n,
      ((∑ q, clearedSupplyDelta M pSupGrid t q n * wSup q n) +
        (∑ q, clearedDemandDelta M pDemGrid t q n * wDem q n)) := by rfl

@[simp, grind =]
theorem sampleVPLPRevenue_apply (wSup : Fin Psup → Fin N → ℝ) (wDem : Fin Pdem → Fin N → ℝ)
    (t : Fin T) :
    sampleVPLPRevenue M pSupGrid pDemGrid wSup wDem t = ∑ n,
      ((∑ q, clearedSupplyDelta M pSupGrid t q n * wSup q n) +
        (∑ q, clearedDemandDelta M pDemGrid t q n * wDem q n)) := by rfl

/-- Feasibility predicate for the `sample-VP` linear program (Eq. (8)). -/
def IsFeasibleSampleVPLP (Wgrid : Set ((Fin Psup → Fin N → ℝ) × (Fin Pdem → Fin N → ℝ)))
    (K rho : ℝ) (wSup : Fin Psup → Fin N → ℝ) (wDem : Fin Pdem → Fin N → ℝ) : Prop :=
  (wSup, wDem) ∈ Wgrid ∧
    IsSampleCVaRFeasible T K rho (sampleVPLPRevenue M pSupGrid pDemGrid wSup wDem)

theorem isFeasibleSampleVPLP_def (Wgrid : Set ((Fin Psup → Fin N → ℝ) × (Fin Pdem → Fin N → ℝ)))
    (K rho : ℝ) (wSup : Fin Psup → Fin N → ℝ) (wDem : Fin Pdem → Fin N → ℝ) :
    IsFeasibleSampleVPLP M pSupGrid pDemGrid Wgrid K rho wSup wDem ↔ (wSup, wDem) ∈ Wgrid ∧
      IsSampleCVaRFeasible T K rho (sampleVPLPRevenue M pSupGrid pDemGrid wSup wDem) := Iff.rfl

@[grind =]
theorem isFeasibleSampleVPLP_iff
    (Wgrid : Set ((Fin Psup → Fin N → ℝ) × (Fin Pdem → Fin N → ℝ))) (K rho : ℝ)
    (wSup : Fin Psup → Fin N → ℝ) (wDem : Fin Pdem → Fin N → ℝ) :
    IsFeasibleSampleVPLP M pSupGrid pDemGrid Wgrid K rho wSup wDem ↔ (wSup, wDem) ∈ Wgrid ∧
      IsSampleCVaRFeasible T K rho (sampleVPLPRevenue M pSupGrid pDemGrid wSup wDem) := Iff.rfl

/-- Sample-average revenue objective of the `sample-VP` LP (Eq. (8)). -/
noncomputable def sampleVPLPObj (wSup : Fin Psup → Fin N → ℝ) (wDem : Fin Pdem → Fin N → ℝ) :
    ℝ :=
  (∑ t, sampleVPLPRevenue M pSupGrid pDemGrid wSup wDem t) / T

theorem sampleVPLPObj_def (wSup : Fin Psup → Fin N → ℝ) (wDem : Fin Pdem → Fin N → ℝ) :
    sampleVPLPObj M pSupGrid pDemGrid wSup wDem =
      (∑ t, sampleVPLPRevenue M pSupGrid pDemGrid wSup wDem t) / T := by rfl

@[simp, grind =]
theorem sampleVPLPObj_apply (wSup : Fin Psup → Fin N → ℝ) (wDem : Fin Pdem → Fin N → ℝ) :
    sampleVPLPObj M pSupGrid pDemGrid wSup wDem =
      (∑ t, sampleVPLPRevenue M pSupGrid pDemGrid wSup wDem t) / T := by rfl

end SampleVPLPDefs

/-- Optimal objective value of the `sample-VP` LP (Eq. (8)). -/
noncomputable def sampleVPLPVal {T Psup Pdem N : ℕ} (M : MarketSample T N)
    (pSupGrid : Fin Psup → Fin N → ℝ) (pDemGrid : Fin Pdem → Fin N → ℝ)
    (Wgrid : Set ((Fin Psup → Fin N → ℝ) × (Fin Pdem → Fin N → ℝ))) (K rho : ℝ) : ℝ :=
  sSup ((fun w : (Fin Psup → Fin N → ℝ) × (Fin Pdem → Fin N → ℝ) ↦
    sampleVPLPObj M pSupGrid pDemGrid w.1 w.2) ''
      {w | IsFeasibleSampleVPLP M pSupGrid pDemGrid Wgrid K rho w.1 w.2})

theorem sampleVPLPVal_def {T Psup Pdem N : ℕ} (M : MarketSample T N)
    (pSupGrid : Fin Psup → Fin N → ℝ) (pDemGrid : Fin Pdem → Fin N → ℝ)
    (Wgrid : Set ((Fin Psup → Fin N → ℝ) × (Fin Pdem → Fin N → ℝ))) (K rho : ℝ) :
    sampleVPLPVal M pSupGrid pDemGrid Wgrid K rho =
      sSup ((fun w : (Fin Psup → Fin N → ℝ) × (Fin Pdem → Fin N → ℝ) ↦
        sampleVPLPObj M pSupGrid pDemGrid w.1 w.2) ''
          {w | IsFeasibleSampleVPLP M pSupGrid pDemGrid Wgrid K rho w.1 w.2}) := by rfl

private lemma sum_nonneg_mul_le {P : ℕ} (d w : Fin P → ℝ) {B M : ℝ}
    (hw : ∀ q, 0 ≤ w q) (hd : ∀ q, d q ≤ B) (hsum : ∑ q, w q ≤ M) (hB : 0 ≤ B) :
    ∑ q, d q * w q ≤ B * M := by
  calc ∑ q, d q * w q ≤ ∑ q, B * w q :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right (hd q) (hw q)
    _ = B * ∑ q, w q := (Finset.mul_sum _ _ _).symm
    _ ≤ B * M := mul_le_mul_of_nonneg_left hsum hB

/-- Upper bound on `sampleVPLPObj` over `{w | IsFeasibleGridVolumes B w.1 w.2}`. -/
theorem bddAbove_sampleVPLP {T Psup Pdem N : ℕ} (M : MarketSample T N)
    (pSupGrid : Fin Psup → Fin N → ℝ) (pDemGrid : Fin Pdem → Fin N → ℝ)
    (B : NodalVolumeBounds N) (K rho : ℝ) :
    BddAbove ((fun w : (Fin Psup → Fin N → ℝ) × (Fin Pdem → Fin N → ℝ) ↦
      sampleVPLPObj M pSupGrid pDemGrid w.1 w.2) ''
        {w | IsFeasibleSampleVPLP M pSupGrid pDemGrid
          {w | IsFeasibleGridVolumes B w.1 w.2} K rho w.1 w.2}) := by
  refine ⟨(∑ t, ∑ n, |spread M t n| * (B.nodeSupplyMax n + (-B.nodeDemandMin n))) / T, ?_⟩
  rintro _ ⟨⟨wSup, wDem⟩, ⟨hwGrid, _⟩, rfl⟩
  change IsFeasibleGridVolumes B wSup wDem at hwGrid
  rcases hwGrid with ⟨hSup, hDem, hBoxSup, hBoxDem, _, _, _⟩
  dsimp only
  rw [sampleVPLPObj_apply]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ ↦ ?_) (Nat.cast_nonneg T)
  rw [sampleVPLPRevenue_apply]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hS : ∑ q, clearedSupplyDelta M pSupGrid t q n * wSup q n ≤
      |spread M t n| * B.nodeSupplyMax n :=
    sum_nonneg_mul_le (fun q ↦ clearedSupplyDelta M pSupGrid t q n) (fun q ↦ wSup q n)
      (fun q ↦ hSup q n)
      (fun q ↦ by
        rw [clearedSupplyDelta_apply]
        split_ifs
        · exact le_abs_self _
        · exact abs_nonneg _)
      (hBoxSup n).2 (abs_nonneg (spread M t n))
  have hD : ∑ q, (-clearedDemandDelta M pDemGrid t q n) * (-wDem q n) ≤
      |spread M t n| * (-B.nodeDemandMin n) :=
    sum_nonneg_mul_le (fun q ↦ -clearedDemandDelta M pDemGrid t q n) (fun q ↦ -wDem q n)
      (fun q ↦ neg_nonneg.mpr (hDem q n))
      (fun q ↦ by
        rw [clearedDemandDelta_apply]
        split_ifs
        · exact neg_le_abs _
        · simp)
      (by rw [Finset.sum_neg_distrib]; exact neg_le_neg (hBoxDem n).1)
      (abs_nonneg (spread M t n))
  rw [(Finset.sum_congr rfl fun q _ ↦ by ring :
    ∑ q, clearedDemandDelta M pDemGrid t q n * wDem q n =
      ∑ q, (-clearedDemandDelta M pDemGrid t q n) * (-wDem q n))]
  linarith

private lemma sampleVPLPRevenue_convex_comb {T Psup Pdem N : ℕ} (M : MarketSample T N)
    (pSupGrid : Fin Psup → Fin N → ℝ) (pDemGrid : Fin Pdem → Fin N → ℝ)
    (wSup₁ wSup₂ : Fin Psup → Fin N → ℝ) (wDem₁ wDem₂ : Fin Pdem → Fin N → ℝ)
    (a b : ℝ) (t : Fin T) :
    sampleVPLPRevenue M pSupGrid pDemGrid (a • wSup₁ + b • wSup₂) (a • wDem₁ + b • wDem₂) t =
      a * sampleVPLPRevenue M pSupGrid pDemGrid wSup₁ wDem₁ t +
        b * sampleVPLPRevenue M pSupGrid pDemGrid wSup₂ wDem₂ t := by
  have hSide : ∀ {P : ℕ} (d v₁ v₂ : Fin P → ℝ),
      (∑ q, d q * (a * v₁ q + b * v₂ q)) = a * (∑ q, d q * v₁ q) + b * (∑ q, d q * v₂ q) :=
    fun d v₁ v₂ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
  simp only [sampleVPLPRevenue_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [hSide (fun q ↦ clearedSupplyDelta M pSupGrid t q n) (fun q ↦ wSup₁ q n)
        (fun q ↦ wSup₂ q n),
      hSide (fun q ↦ clearedDemandDelta M pDemGrid t q n) (fun q ↦ wDem₁ q n)
        (fun q ↦ wDem₂ q n)]
    ring

/-- **Convexity of `sample-VP` LP (Eq. (8))**: the feasible weight set of `sample-VP` is convex
over `ℝ` whenever `Wgrid` is convex. -/
theorem convex_sampleVPLP_feasible {T Psup Pdem N : ℕ} (M : MarketSample T N)
    (pSupGrid : Fin Psup → Fin N → ℝ) (pDemGrid : Fin Pdem → Fin N → ℝ)
    {Wgrid : Set ((Fin Psup → Fin N → ℝ) × (Fin Pdem → Fin N → ℝ))}
    (hW : Convex ℝ Wgrid) (K rho : ℝ) :
    Convex ℝ {w : (Fin Psup → Fin N → ℝ) × (Fin Pdem → Fin N → ℝ) |
      IsFeasibleSampleVPLP M pSupGrid pDemGrid Wgrid K rho w.1 w.2} := by
  rw [convex_iff_add_mem]
  rintro ⟨wSup₁, wDem₁⟩ ⟨hw₁, hcvar₁⟩ ⟨wSup₂, wDem₂⟩ ⟨hw₂, hcvar₂⟩ a b ha hb hab
  dsimp only at hw₁ hcvar₁ hw₂ hcvar₂
  refine ⟨hW hw₁ hw₂ ha hb hab, ?_⟩
  change IsSampleCVaRFeasible T K rho
    (sampleVPLPRevenue M pSupGrid pDemGrid (a • wSup₁ + b • wSup₂) (a • wDem₁ + b • wDem₂))
  rw [(funext fun t ↦ sampleVPLPRevenue_convex_comb M pSupGrid pDemGrid wSup₁ wSup₂ wDem₁ wDem₂
    a b t : sampleVPLPRevenue M pSupGrid pDemGrid (a • wSup₁ + b • wSup₂)
      (a • wDem₁ + b • wDem₂) = _)]
  have hcomb := isSampleCVaRFeasible_add_mul hcvar₁ hcvar₂ ha hb
  rwa [(by linear_combination rho * hab : a * rho + b * rho = rho)] at hcomb

/-! ### Canonical `(T + 1)`-Point Grids and Exact MILP-to-LP Equivalence -/

/-- **Supply Grid Reduction Lemma**: for any sample vector `lam : Fin T → ℝ` and supply price
`p ∈ [pMin, pMax]`, there exists `q ∈ Set.range lam ∪ {pMax}` inside `[pMin, pMax]` that
induces the exact same clearing indicators `∀ t, (q ≤ lam t ↔ p ≤ lam t)`. -/
theorem exists_grid_supply_indicator_eq {T : ℕ} (lam : Fin T → ℝ) {pMin pMax p : ℝ}
    (hpMin : pMin ≤ p) (hpMax : p ≤ pMax) :
    ∃ q ∈ Set.range lam ∪ {pMax}, (pMin ≤ q ∧ q ≤ pMax) ∧
      ∀ t : Fin T, (q ≤ lam t ↔ p ≤ lam t) := by
  classical
  let F : Finset (Fin T) := Finset.univ.filter (fun t ↦ p ≤ lam t)
  by_cases hF : F.Nonempty
  · obtain ⟨t0, ht0_mem, ht0_min⟩ := F.exists_min_image lam hF
    have ht0_p : p ≤ lam t0 := (Finset.mem_filter.mp ht0_mem).2
    by_cases hle : lam t0 ≤ pMax
    · exact ⟨lam t0, Or.inl ⟨t0, rfl⟩, ⟨hpMin.trans ht0_p, hle⟩, fun t ↦ ⟨fun h ↦ ht0_p.trans h,
        fun h ↦ ht0_min t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)⟩⟩
    · exact ⟨pMax, Or.inr rfl, ⟨hpMin.trans hpMax, le_rfl⟩, fun t ↦ ⟨fun h ↦ hpMax.trans h,
        fun h ↦ (not_le.mp hle).le.trans
          (ht0_min t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩))⟩⟩
  · have hlt : ∀ t : Fin T, lam t < p := fun t ↦ by
      by_contra hge
      exact hF ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, not_lt.mp hge⟩⟩
    exact ⟨pMax, Or.inr rfl, ⟨hpMin.trans hpMax, le_rfl⟩, fun t ↦
      ⟨fun h ↦ False.elim ((lt_of_lt_of_le (hlt t) hpMax).not_ge h),
       fun h ↦ False.elim ((hlt t).not_ge h)⟩⟩

/-- **Demand Grid Reduction Lemma**: for any sample vector `lam : Fin T → ℝ` and demand price
`p ∈ [pMin, pMax]`, there exists `q ∈ Set.range lam ∪ {pMin}` inside `[pMin, pMax]` that
induces the exact same clearing indicators `∀ t, (lam t ≤ q ↔ lam t ≤ p)`. -/
theorem exists_grid_demand_indicator_eq {T : ℕ} (lam : Fin T → ℝ) {pMin pMax p : ℝ}
    (hpMin : pMin ≤ p) (hpMax : p ≤ pMax) :
    ∃ q ∈ Set.range lam ∪ {pMin}, (pMin ≤ q ∧ q ≤ pMax) ∧
      ∀ t : Fin T, (lam t ≤ q ↔ lam t ≤ p) := by
  obtain ⟨q', hq'_mem, ⟨hq'_min, hq'_max⟩, hiff⟩ :=
    exists_grid_supply_indicator_eq (fun t ↦ -lam t) (neg_le_neg hpMax) (neg_le_neg hpMin)
  refine ⟨-q', ?_, ⟨by linarith, by linarith⟩,
    fun t ↦ ⟨fun h ↦ by linarith [(hiff t).mp (by linarith)],
      fun h ↦ by linarith [(hiff t).mpr (by linarith)]⟩⟩
  rcases hq'_mem with ⟨t, ht⟩ | hEq
  · exact Or.inl ⟨t, by linarith⟩
  · rw [Set.mem_singleton_iff] at hEq
    exact Or.inr (by rw [Set.mem_singleton_iff]; linarith)

section CanonicalGrids
variable {T N : ℕ} (M : MarketSample T N) (pMin pMax : Fin N → ℝ)

/-- Canonical `(T + 1)`-point supply price grid clamped into `[pMin n, pMax n]`. -/
def canonicalSupplyGrid : Fin (T + 1) → Fin N → ℝ :=
  Fin.snoc (fun t n ↦ max (pMin n) (min (pMax n) (M.dayAhead t n))) pMax

theorem canonicalSupplyGrid_def :
    canonicalSupplyGrid M pMin pMax =
      Fin.snoc (fun t n ↦ max (pMin n) (min (pMax n) (M.dayAhead t n))) pMax := by
  rfl

@[simp]
theorem canonicalSupplyGrid_castSucc (t : Fin T) (n : Fin N) :
    canonicalSupplyGrid M pMin pMax t.castSucc n =
      max (pMin n) (min (pMax n) (M.dayAhead t n)) := by
  simp [canonicalSupplyGrid]

@[simp]
theorem canonicalSupplyGrid_last (n : Fin N) :
    canonicalSupplyGrid M pMin pMax (Fin.last T) n = pMax n := by
  simp [canonicalSupplyGrid]

/-- Canonical `(T + 1)`-point demand price grid clamped into `[pMin n, pMax n]`. -/
def canonicalDemandGrid : Fin (T + 1) → Fin N → ℝ :=
  Fin.snoc (fun t n ↦ max (pMin n) (min (pMax n) (M.dayAhead t n))) pMin

theorem canonicalDemandGrid_def :
    canonicalDemandGrid M pMin pMax =
      Fin.snoc (fun t n ↦ max (pMin n) (min (pMax n) (M.dayAhead t n))) pMin := by
  rfl

@[simp]
theorem canonicalDemandGrid_castSucc (t : Fin T) (n : Fin N) :
    canonicalDemandGrid M pMin pMax t.castSucc n =
      max (pMin n) (min (pMax n) (M.dayAhead t n)) := by
  simp [canonicalDemandGrid]

@[simp]
theorem canonicalDemandGrid_last (n : Fin N) :
    canonicalDemandGrid M pMin pMax (Fin.last T) n = pMin n := by
  simp [canonicalDemandGrid]

private lemma clamp_eq_self {lo hi x : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    max lo (min hi x) = x := by
  rw [min_eq_right hhi, max_eq_right hlo]

private lemma clamp_mem_Icc {lo hi x : ℝ} (hle : lo ≤ hi) :
    lo ≤ max lo (min hi x) ∧ max lo (min hi x) ≤ hi :=
  ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩

/-- Every entry of `canonicalSupplyGrid` lies in `[pMin n, pMax n]` when `pMin n ≤ pMax n`. -/
theorem canonicalSupplyGrid_mem_Icc {pMin pMax : Fin N → ℝ}
    (hle : ∀ n, pMin n ≤ pMax n) (q : Fin (T + 1)) (n : Fin N) :
    pMin n ≤ canonicalSupplyGrid M pMin pMax q n ∧
      canonicalSupplyGrid M pMin pMax q n ≤ pMax n := by
  induction q using Fin.lastCases with
  | cast t =>
    simp only [canonicalSupplyGrid, Fin.snoc_castSucc]
    exact clamp_mem_Icc (hle n)
  | last =>
    simp only [canonicalSupplyGrid, Fin.snoc_last]
    exact ⟨hle n, le_rfl⟩

/-- Every entry of `canonicalDemandGrid` lies in `[pMin n, pMax n]` when `pMin n ≤ pMax n`. -/
theorem canonicalDemandGrid_mem_Icc {pMin pMax : Fin N → ℝ}
    (hle : ∀ n, pMin n ≤ pMax n) (q : Fin (T + 1)) (n : Fin N) :
    pMin n ≤ canonicalDemandGrid M pMin pMax q n ∧
      canonicalDemandGrid M pMin pMax q n ≤ pMax n := by
  induction q using Fin.lastCases with
  | cast t =>
    simp only [canonicalDemandGrid, Fin.snoc_castSucc]
    exact clamp_mem_Icc (hle n)
  | last =>
    simp only [canonicalDemandGrid, Fin.snoc_last]
    exact ⟨le_rfl, hle n⟩

/-- Every supply price `p ∈ [pMin n, pMax n]` has an indicator-equivalent point on
`canonicalSupplyGrid M pMin pMax · n`. -/
theorem exists_canonicalSupplyGrid_idx (n : Fin N) {p : ℝ}
    (hpMin : pMin n ≤ p) (hpMax : p ≤ pMax n) :
    ∃ q : Fin (T + 1), ∀ t : Fin T,
      (canonicalSupplyGrid M pMin pMax q n ≤ M.dayAhead t n ↔ p ≤ M.dayAhead t n) := by
  obtain ⟨qVal, hqMem, ⟨hqMin, hqMax⟩, hiff⟩ :=
    exists_grid_supply_indicator_eq (fun t ↦ M.dayAhead t n) hpMin hpMax
  rcases hqMem with ⟨t0, ht0⟩ | hEq
  · exact ⟨Fin.castSucc t0, fun t ↦ by
      simp only [canonicalSupplyGrid, Fin.snoc_castSucc, ht0, clamp_eq_self hqMin hqMax]
      exact hiff t⟩
  · rw [Set.mem_singleton_iff] at hEq
    exact ⟨Fin.last T, fun t ↦ by
      simp only [canonicalSupplyGrid, Fin.snoc_last, ← hEq]
      exact hiff t⟩

/-- Every demand price `p ∈ [pMin n, pMax n]` has an indicator-equivalent point on
`canonicalDemandGrid M pMin pMax · n`. -/
theorem exists_canonicalDemandGrid_idx (n : Fin N) {p : ℝ}
    (hpMin : pMin n ≤ p) (hpMax : p ≤ pMax n) :
    ∃ q : Fin (T + 1), ∀ t : Fin T,
      (M.dayAhead t n ≤ canonicalDemandGrid M pMin pMax q n ↔ M.dayAhead t n ≤ p) := by
  obtain ⟨qVal, hqMem, ⟨hqMin, hqMax⟩, hiff⟩ :=
    exists_grid_demand_indicator_eq (fun t ↦ M.dayAhead t n) hpMin hpMax
  rcases hqMem with ⟨t0, ht0⟩ | hEq
  · exact ⟨Fin.castSucc t0, fun t ↦ by
      simp only [canonicalDemandGrid, Fin.snoc_castSucc, ht0, clamp_eq_self hqMin hqMax]
      exact hiff t⟩
  · rw [Set.mem_singleton_iff] at hEq
    exact ⟨Fin.last T, fun t ↦ by
      simp only [canonicalDemandGrid, Fin.snoc_last, ← hEq]
      exact hiff t⟩

end CanonicalGrids

private lemma collapse_side_sum {S P : ℕ} (idx : Fin S → Fin P) (v : Fin S → ℝ) (d : Fin P → ℝ) :
    (∑ q, d q * ∑ s, if idx s = q then v s else 0) = ∑ s, d (idx s) * v s := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hite : ∀ q : Fin P, d q * (if idx s = q then v s else 0) =
      if q = idx s then d (idx s) * v s else 0 := fun q ↦ by
    by_cases hq : q = idx s
    · subst hq
      simp
    · simp [hq, Ne.symm hq]
  simp [hite]

private lemma collapse_grid_revenue {T S P N : ℕ} (M : MarketSample T N)
    (pSupGrid pDemGrid : Fin P → Fin N → ℝ) (b : ConvergenceBid S N)
    (idxSup idxDem : Fin S → Fin N → Fin P)
    (hSupIff : ∀ s n t,
      (pSupGrid (idxSup s n) n ≤ M.dayAhead t n ↔ b.supplyPrice s n ≤ M.dayAhead t n))
    (hDemIff : ∀ s n t,
      (M.dayAhead t n ≤ pDemGrid (idxDem s n) n ↔ M.dayAhead t n ≤ b.demandPrice s n))
    (t : Fin T) :
    sampleVPLPRevenue M pSupGrid pDemGrid
      (fun q n ↦ ∑ s, if idxSup s n = q then b.supplyVol s n else 0)
      (fun q n ↦ ∑ s, if idxDem s n = q then b.demandVol s n else 0) t =
      clearedRevenue b (spread M t) (M.dayAhead t) := by
  rw [sampleVPLPRevenue_apply, clearedRevenue_eq_sum_nodes_segments]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [collapse_side_sum (fun s ↦ idxSup s n) (fun s ↦ b.supplyVol s n)
      (fun q ↦ clearedSupplyDelta M pSupGrid t q n),
    collapse_side_sum (fun s ↦ idxDem s n) (fun s ↦ b.demandVol s n)
      (fun q ↦ clearedDemandDelta M pDemGrid t q n), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [clearedSupplyDelta_apply, clearedDemandDelta_apply, hSupIff s n t, hDemIff s n t]
  split_ifs <;> ring

private lemma collapse_isFeasibleGridVolumes {S P N : ℕ} {B : NodalVolumeBounds N}
    {wSupS wDemS : Fin S → Fin N → ℝ} (hbW : IsFeasibleGridVolumes B wSupS wDemS)
    (idxSup idxDem : Fin S → Fin N → Fin P) :
    IsFeasibleGridVolumes B
      (fun q n ↦ ∑ s, if idxSup s n = q then wSupS s n else 0)
      (fun q n ↦ ∑ s, if idxDem s n = q then wDemS s n else 0) := by
  classical
  rcases hbW with ⟨hbSup, hbDem, hbBoxSup, hbBoxDem, hbCap, hbNetMin, hbNetMax⟩
  rw [isFeasibleGridVolumes_iff]
  simp_rw [(fun n ↦ by rw [Finset.sum_comm]; simp :
      ∀ n, (∑ q, ∑ s, if idxSup s n = q then wSupS s n else 0) = ∑ s, wSupS s n),
    (fun n ↦ by rw [Finset.sum_comm]; simp :
      ∀ n, (∑ q, ∑ s, if idxDem s n = q then wDemS s n else 0) = ∑ s, wDemS s n)]
  exact ⟨fun q n ↦ Finset.sum_nonneg fun s _ ↦ by
      split_ifs
      · exact hbSup s n
      · exact le_rfl,
    fun q n ↦ Finset.sum_nonpos fun s _ ↦ by
      split_ifs
      · exact hbDem s n
      · exact le_rfl,
    hbBoxSup, hbBoxDem, hbCap, hbNetMin, hbNetMax⟩

private lemma pad_fin_sum {P S : ℕ} (hPS : P ≤ S) (f : Fin P → ℝ) :
    (∑ s : Fin S, if h : s.1 < P then f ⟨s.1, h⟩ else 0) = ∑ q, f q := by
  let e : Fin P ⊕ Fin (S - P) ≃ Fin S := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hPS))
  have hR : (∑ j : Fin (S - P),
      if h : (e (Sum.inr j)).1 < P then f ⟨(e (Sum.inr j)).1, h⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h
    · simp [e] at h
    · rfl
  rw [← (Fintype.sum_equiv e (fun x ↦ if h : (e x).1 < P then f ⟨(e x).1, h⟩ else 0)
    (fun s ↦ if h : s.1 < P then f ⟨s.1, h⟩ else 0) fun _ ↦ rfl), Fintype.sum_sum_type, hR,
    add_zero]
  exact Finset.sum_congr rfl fun q _ ↦ by
    split_ifs with h
    · exact congrArg f (Fin.ext (by simp [e]))
    · exact False.elim (h (by simp [e]))

private lemma expand_perm_sum {P S : ℕ} (hPS : P ≤ S) (σ : Equiv.Perm (Fin P)) (g : Fin P → ℝ) :
    (∑ s : Fin S, if h : s.1 < P then g (σ ⟨s.1, h⟩) else 0) = ∑ q, g q := by
  rw [pad_fin_sum hPS (fun q ↦ g (σ q))]
  exact Fintype.sum_equiv σ (fun q ↦ g (σ q)) g fun _ ↦ rfl

private lemma expand_perm_ite_mul {P S : ℕ} (hPS : P ≤ S) (σ : Equiv.Perm (Fin P))
    (p : Fin S → Prop) [DecidablePred p] (v : Fin P → ℝ) (sp : ℝ) (d : Fin P → ℝ)
    (hTerm : ∀ (s : Fin S) (h : s.1 < P),
      (if p s then v (σ ⟨s.1, h⟩) else 0) * sp = d (σ ⟨s.1, h⟩) * v (σ ⟨s.1, h⟩)) :
    (∑ s : Fin S, (if p s then (if h : s.1 < P then v (σ ⟨s.1, h⟩) else 0) else 0) * sp) =
      ∑ q, d q * v q := by
  have hpt : ∀ s : Fin S,
      (if p s then (if h : s.1 < P then v (σ ⟨s.1, h⟩) else 0) else 0) * sp =
        if h : s.1 < P then d (σ ⟨s.1, h⟩) * v (σ ⟨s.1, h⟩) else 0 := fun s ↦ by
    by_cases hs : s.1 < P
    · simp only [hs, ↓reduceDIte]
      exact hTerm s hs
    · simp [hs]
  simp_rw [hpt]
  exact expand_perm_sum hPS σ (fun q ↦ d q * v q)

section SampleVPBridge
variable {T N : ℕ} (M : MarketSample T N) (B : NodalVolumeBounds N) (Pbox : BoxPriceBounds N)

private lemma vpSampleMILP_feasible_to_sampleVPLP_of_grids {S P : ℕ}
    (pSupGrid pDemGrid : Fin P → Fin N → ℝ) (K rho : ℝ) {b : ConvergenceBid S N}
    (hSupR : ∀ s n, Pbox.pSupMin n ≤ b.supplyPrice s n ∧ b.supplyPrice s n ≤ Pbox.pSupMax n →
      ∃ q : Fin P, ∀ t, (pSupGrid q n ≤ M.dayAhead t n ↔ b.supplyPrice s n ≤ M.dayAhead t n))
    (hDemR : ∀ s n, Pbox.pDemMin n ≤ b.demandPrice s n ∧ b.demandPrice s n ≤ Pbox.pDemMax n →
      ∃ q : Fin P, ∀ t, (M.dayAhead t n ≤ pDemGrid q n ↔ M.dayAhead t n ≤ b.demandPrice s n))
    (hb : IsFeasibleVPSampleMILP M (nodalVolumeSet B S)
      (orderedPriceSet (Pbox.toPriceBounds S)) K rho b) :
    ∃ (wSup wDem : Fin P → Fin N → ℝ),
      IsFeasibleSampleVPLP M pSupGrid pDemGrid
        {w | IsFeasibleGridVolumes B w.1 w.2} K rho wSup wDem ∧
      (∀ t : Fin T,
        sampleVPLPRevenue M pSupGrid pDemGrid wSup wDem t =
          clearedRevenue b (spread M t) (M.dayAhead t)) := by
  classical
  rcases hb with ⟨hbW, hbP, hbCVaR⟩
  rw [mem_orderedPriceSet_iff] at hbP
  let idxSup : Fin S → Fin N → Fin P := fun s n ↦ (hSupR s n (hbP.1 s n)).choose
  let idxDem : Fin S → Fin N → Fin P := fun s n ↦ (hDemR s n (hbP.2.1 s n)).choose
  let wSup : Fin P → Fin N → ℝ := fun q n ↦ ∑ s, if idxSup s n = q then b.supplyVol s n else 0
  let wDem : Fin P → Fin N → ℝ := fun q n ↦ ∑ s, if idxDem s n = q then b.demandVol s n else 0
  have hRev := collapse_grid_revenue M pSupGrid pDemGrid b idxSup idxDem
    (fun s n ↦ (hSupR s n (hbP.1 s n)).choose_spec)
    (fun s n ↦ (hDemR s n (hbP.2.1 s n)).choose_spec)
  refine ⟨wSup, wDem, ⟨collapse_isFeasibleGridVolumes hbW idxSup idxDem, ?_⟩, hRev⟩
  rwa [(funext hRev : sampleVPLPRevenue M pSupGrid pDemGrid wSup wDem = _)]

/-- **LP Relaxation Theorem (feasibility & exact revenue preservation)**: for any `S : ℕ`, every
feasible solution `b` of the `sample-VP` MILP (Eq. (6)) maps to a feasible solution `(wSup, wDem)`
of the `sample-VP` LP (Eq. (8)) on the canonical `(T + 1)`-point grids with the exact same sample
revenue vector. -/
theorem vpSampleMILP_feasible_to_sampleVPLP {S : ℕ} (K rho : ℝ) {b : ConvergenceBid S N}
    (hb : IsFeasibleVPSampleMILP M (nodalVolumeSet B S)
      (orderedPriceSet (Pbox.toPriceBounds S)) K rho b) :
    ∃ (wSup : Fin (T + 1) → Fin N → ℝ) (wDem : Fin (T + 1) → Fin N → ℝ),
      IsFeasibleSampleVPLP M (canonicalSupplyGrid M Pbox.pSupMin Pbox.pSupMax)
        (canonicalDemandGrid M Pbox.pDemMin Pbox.pDemMax)
        {w | IsFeasibleGridVolumes B w.1 w.2} K rho wSup wDem ∧
      (∀ t : Fin T,
        sampleVPLPRevenue M (canonicalSupplyGrid M Pbox.pSupMin Pbox.pSupMax)
          (canonicalDemandGrid M Pbox.pDemMin Pbox.pDemMax) wSup wDem t =
          clearedRevenue b (spread M t) (M.dayAhead t)) :=
  vpSampleMILP_feasible_to_sampleVPLP_of_grids M B Pbox
    (canonicalSupplyGrid M Pbox.pSupMin Pbox.pSupMax)
    (canonicalDemandGrid M Pbox.pDemMin Pbox.pDemMax) K rho
    (fun _ n ⟨h1, h2⟩ ↦ exists_canonicalSupplyGrid_idx M Pbox.pSupMin Pbox.pSupMax n h1 h2)
    (fun _ n ⟨h1, h2⟩ ↦ exists_canonicalDemandGrid_idx M Pbox.pDemMin Pbox.pDemMax n h1 h2) hb

/-- **LP Relaxation Value Inequality**: when the `sample-VP` MILP (Eq. (6)) is feasible, its
optimal objective value is at most that of the `sample-VP` LP (Eq. (8)) on the canonical
`(T + 1)`-point grids. -/
theorem vpSampleMILP_val_le_sampleVPLP_val {S : ℕ} (K rho : ℝ)
    (hFeas : ∃ b : ConvergenceBid S N,
      IsFeasibleVPSampleMILP M (nodalVolumeSet B S)
        (orderedPriceSet (Pbox.toPriceBounds S)) K rho b) :
    vpSampleMILPVal M (nodalVolumeSet B S) (orderedPriceSet (Pbox.toPriceBounds S)) K rho ≤
      sampleVPLPVal M (canonicalSupplyGrid M Pbox.pSupMin Pbox.pSupMax)
        (canonicalDemandGrid M Pbox.pDemMin Pbox.pDemMax)
        {w | IsFeasibleGridVolumes B w.1 w.2} K rho := by
  obtain ⟨b0, hb0⟩ := hFeas
  refine csSup_le_csSup (bddAbove_sampleVPLP M _ _ B K rho) ⟨vpSampleMILPObj M b0, b0, hb0, rfl⟩ ?_
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨wSup, wDem, hwFeas, hRev⟩ := vpSampleMILP_feasible_to_sampleVPLP M B Pbox K rho hb
  exact ⟨(wSup, wDem), hwFeas, by simp only [sampleVPLPObj_apply, vpSampleMILPObj_apply, hRev]⟩

/-- Single-segment (`S = 1`) specialization of `vpSampleMILP_val_le_sampleVPLP_val`. -/
theorem vpSampleMILP_val_le_sampleVPLP_val_one (K rho : ℝ)
    (hFeas : ∃ b : ConvergenceBid 1 N,
      IsFeasibleVPSampleMILP M (feasibleVolumeSet (B.toSegmentBounds 1))
        (orderedPriceSet (Pbox.toPriceBounds 1)) K rho b) :
    vpSampleMILPVal M (feasibleVolumeSet (B.toSegmentBounds 1))
        (orderedPriceSet (Pbox.toPriceBounds 1)) K rho ≤
      sampleVPLPVal M (canonicalSupplyGrid M Pbox.pSupMin Pbox.pSupMax)
        (canonicalDemandGrid M Pbox.pDemMin Pbox.pDemMax)
        {w | IsFeasibleGridVolumes B w.1 w.2} K rho := by
  have hSet : feasibleVolumeSet (B.toSegmentBounds 1) = nodalVolumeSet B 1 := by
    ext ⟨wSup, wDem⟩
    exact mem_feasibleVolumeSet_toSegmentBounds_one_iff B wSup wDem
  rw [hSet]
  exact vpSampleMILP_val_le_sampleVPLP_val M B Pbox K rho (hSet ▸ hFeas)

/-- **Segment-Box MILP vs. LP Relaxation Inequality (`feasibleVolumeSet V`)**: for any segment
bounds `V : VolumeBounds S N` (arbitrary `S : ℕ`, including `S < T + 1`), if the segment-constrained
`sample-VP` MILP is feasible, its optimal value is at most that of the `sample-VP` LP over
`V.toNodalBounds` on the canonical `(T + 1)`-point grids. -/
theorem vpSampleMILP_feasibleVolumeSet_val_le_sampleVPLP_val {S : ℕ} (V : VolumeBounds S N)
    (K rho : ℝ)
    (hFeas : ∃ b : ConvergenceBid S N,
      IsFeasibleVPSampleMILP M (feasibleVolumeSet V)
        (orderedPriceSet (Pbox.toPriceBounds S)) K rho b) :
    vpSampleMILPVal M (feasibleVolumeSet V) (orderedPriceSet (Pbox.toPriceBounds S)) K rho ≤
      sampleVPLPVal M (canonicalSupplyGrid M Pbox.pSupMin Pbox.pSupMax)
        (canonicalDemandGrid M Pbox.pDemMin Pbox.pDemMax)
        {w | IsFeasibleGridVolumes V.toNodalBounds w.1 w.2} K rho := by
  obtain ⟨b0, hb0⟩ := hFeas
  have hb0' : IsFeasibleVPSampleMILP M (nodalVolumeSet V.toNodalBounds S)
      (orderedPriceSet (Pbox.toPriceBounds S)) K rho b0 :=
    ⟨mem_nodalVolumeSet_of_mem_feasibleVolumeSet V hb0.1, hb0.2⟩
  refine csSup_le_csSup (bddAbove_sampleVPLP M _ _ V.toNodalBounds K rho)
    ⟨vpSampleMILPObj M b0, b0, hb0, rfl⟩ ?_
  rintro _ ⟨b, hb, rfl⟩
  have hb' : IsFeasibleVPSampleMILP M (nodalVolumeSet V.toNodalBounds S)
      (orderedPriceSet (Pbox.toPriceBounds S)) K rho b :=
    ⟨mem_nodalVolumeSet_of_mem_feasibleVolumeSet V hb.1, hb.2⟩
  obtain ⟨wSup, wDem, hwFeas, hRev⟩ :=
    vpSampleMILP_feasible_to_sampleVPLP M V.toNodalBounds Pbox K rho hb'
  exact ⟨(wSup, wDem), hwFeas, by simp only [sampleVPLPObj_apply, vpSampleMILPObj_apply, hRev]⟩

/-- **Exact Equivalence Theorem (LP-to-MILP embedding)**: for any price grids inside the box
`[P.pSupMin n, P.pSupMax n] × [P.pDemMin n, P.pDemMax n]`, when `Psup ≤ S` and `Pdem ≤ S`, every
feasible solution of the `sample-VP` LP (Eq. (8)) maps to a feasible `S`-segment convergence bid
`b` of the `sample-VP` MILP (Eq. (6)) with the exact same sample revenue vector. -/
theorem sampleVPLP_feasible_to_vpSampleMILP {Psup Pdem S : ℕ}
    (hPBox : ∀ n, Pbox.pSupMin n ≤ Pbox.pSupMax n ∧ Pbox.pDemMin n ≤ Pbox.pDemMax n)
    (pSupGrid : Fin Psup → Fin N → ℝ) (pDemGrid : Fin Pdem → Fin N → ℝ)
    (hpSup : ∀ q n, Pbox.pSupMin n ≤ pSupGrid q n ∧ pSupGrid q n ≤ Pbox.pSupMax n)
    (hpDem : ∀ q n, Pbox.pDemMin n ≤ pDemGrid q n ∧ pDemGrid q n ≤ Pbox.pDemMax n)
    (hPsup : Psup ≤ S) (hPdem : Pdem ≤ S) (K rho : ℝ)
    {wSup : Fin Psup → Fin N → ℝ} {wDem : Fin Pdem → Fin N → ℝ}
    (hw : IsFeasibleSampleVPLP M pSupGrid pDemGrid
      {w | IsFeasibleGridVolumes B w.1 w.2} K rho wSup wDem) :
    ∃ b : ConvergenceBid S N,
      IsFeasibleVPSampleMILP M (nodalVolumeSet B S)
        (orderedPriceSet (Pbox.toPriceBounds S)) K rho b ∧
      (∀ t : Fin T,
        clearedRevenue b (spread M t) (M.dayAhead t) =
          sampleVPLPRevenue M pSupGrid pDemGrid wSup wDem t) := by
  rcases hw with ⟨hwGrid, hwCVaR⟩
  let σSup : Fin N → Equiv.Perm (Fin Psup) := fun n ↦ Tuple.sort (fun q ↦ pSupGrid q n)
  let σDem : Fin N → Equiv.Perm (Fin Pdem) := fun n ↦ Tuple.sortDesc (fun q ↦ pDemGrid q n)
  let b : ConvergenceBid S N :=
    { supplyVol := fun s n ↦ if h : s.1 < Psup then wSup (σSup n ⟨s.1, h⟩) n else 0
      supplyPrice :=
        fun s n ↦ if h : s.1 < Psup then pSupGrid (σSup n ⟨s.1, h⟩) n else Pbox.pSupMax n
      demandVol := fun s n ↦ if h : s.1 < Pdem then wDem (σDem n ⟨s.1, h⟩) n else 0
      demandPrice :=
        fun s n ↦ if h : s.1 < Pdem then pDemGrid (σDem n ⟨s.1, h⟩) n else Pbox.pDemMin n }
  have hRev : ∀ t : Fin T, clearedRevenue b (spread M t) (M.dayAhead t) =
      sampleVPLPRevenue M pSupGrid pDemGrid wSup wDem t := fun t ↦ by
    rw [clearedRevenue_eq_sum_nodes_segments, sampleVPLPRevenue_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hSupSum := expand_perm_ite_mul hPsup (σSup n)
      (fun s ↦ b.supplyPrice s n ≤ M.dayAhead t n)
      (fun q ↦ wSup q n) (spread M t n) (fun q ↦ clearedSupplyDelta M pSupGrid t q n)
      fun s hs ↦ by
        dsimp only [b]
        simp only [hs, ↓reduceDIte, clearedSupplyDelta_apply]
        split_ifs <;> ring
    have hDemSum := expand_perm_ite_mul hPdem (σDem n)
      (fun s ↦ M.dayAhead t n ≤ b.demandPrice s n)
      (fun q ↦ wDem q n) (spread M t n) (fun q ↦ clearedDemandDelta M pDemGrid t q n)
      fun s hs ↦ by
        dsimp only [b]
        simp only [hs, ↓reduceDIte, clearedDemandDelta_apply]
        split_ifs <;> ring
    have hSplit :
        (∑ s : Fin S,
          ((if b.supplyPrice s n ≤ M.dayAhead t n then b.supplyVol s n else 0) +
            (if M.dayAhead t n ≤ b.demandPrice s n then b.demandVol s n else 0)) *
              spread M t n) =
          (∑ s : Fin S,
            (if b.supplyPrice s n ≤ M.dayAhead t n then b.supplyVol s n else 0) * spread M t n) +
          (∑ s : Fin S,
            (if M.dayAhead t n ≤ b.demandPrice s n then b.demandVol s n else 0) *
              spread M t n) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ add_mul _ _ _
    rw [hSplit, hSupSum, hDemSum]
  refine ⟨b, ⟨?_, ?_, ?_⟩, hRev⟩
  · change IsFeasibleGridVolumes B b.supplyVol b.demandVol
    rcases hwGrid with ⟨hSup, hDem, hBoxSup, hBoxDem, hCap, hNetMin, hNetMax⟩
    rw [isFeasibleGridVolumes_iff]
    have hSumSup : ∀ n, ∑ s, b.supplyVol s n = ∑ q, wSup q n := fun n ↦
      expand_perm_sum hPsup (σSup n) (fun q ↦ wSup q n)
    have hSumDem : ∀ n, ∑ s, b.demandVol s n = ∑ q, wDem q n := fun n ↦
      expand_perm_sum hPdem (σDem n) (fun q ↦ wDem q n)
    refine ⟨fun s n ↦ by dsimp only [b]; split_ifs; exacts [hSup _ n, le_rfl],
      fun s n ↦ by dsimp only [b]; split_ifs; exacts [hDem _ n, le_rfl],
      fun n ↦ hSumSup n ▸ hBoxSup n,
      fun n ↦ hSumDem n ▸ hBoxDem n, ?_, ?_, ?_⟩
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ ↦ ?_)) hCap
      rw [hSumSup n, hSumDem n]
    · refine le_trans hNetMin (le_of_eq (Finset.sum_congr rfl fun n _ ↦ ?_))
      rw [hSumSup n, hSumDem n]
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ ↦ ?_)) hNetMax
      rw [hSumSup n, hSumDem n]
  · rw [mem_orderedPriceSet_iff]
    refine ⟨fun s n ↦ ?_, fun s n ↦ ?_, fun s hs n ↦ ?_, fun s hs n ↦ ?_⟩
    · dsimp only [b, BoxPriceBounds.toPriceBounds]
      split_ifs
      · exact hpSup _ n
      · exact ⟨(hPBox n).1, le_rfl⟩
    · dsimp only [b, BoxPriceBounds.toPriceBounds]
      split_ifs
      · exact hpDem _ n
      · exact ⟨le_rfl, (hPBox n).2⟩
    · dsimp only [b, BoxPriceBounds.toPriceBounds]
      rw [sub_nonneg]
      by_cases h1 : s.1 + 1 < Psup
      · simp only [h1, Nat.lt_of_succ_lt h1, ↓reduceDIte]
        exact Tuple.monotone_sort (fun q ↦ pSupGrid q n) (Fin.mk_le_mk.mpr (Nat.le_succ s.1))
      · simp only [h1, ↓reduceDIte]
        split_ifs
        · exact (hpSup _ n).2
        · exact le_rfl
    · dsimp only [b, BoxPriceBounds.toPriceBounds]
      rw [sub_nonneg]
      by_cases h1 : s.1 + 1 < Pdem
      · simp only [h1, Nat.lt_of_succ_lt h1, ↓reduceDIte]
        exact Tuple.antitone_sortDesc (fun q ↦ pDemGrid q n) (Fin.mk_le_mk.mpr (Nat.le_succ s.1))
      · simp only [h1, ↓reduceDIte]
        split_ifs
        · exact (hpDem _ n).1
        · exact le_rfl
  · rwa [(funext hRev : (fun t ↦ clearedRevenue b (spread M t) (M.dayAhead t)) = _)]

/-- **Exact MILP-to-LP Equivalence Value Theorem**: when `T + 1 ≤ S` and nodal box price
intervals are nonempty (`pSupMin n ≤ pSupMax n` and `pDemMin n ≤ pDemMax n`), the `sample-VP`
MILP (Eq. (6)) and the `sample-VP` LP (Eq. (8)) on the canonical `(T + 1)`-point grids have the
exact same optimal objective value. -/
theorem vpSampleMILP_val_eq_sampleVPLP_val {S : ℕ}
    (hPBox : ∀ n, Pbox.pSupMin n ≤ Pbox.pSupMax n ∧ Pbox.pDemMin n ≤ Pbox.pDemMax n)
    (hS : T + 1 ≤ S) (K rho : ℝ) :
    vpSampleMILPVal M (nodalVolumeSet B S) (orderedPriceSet (Pbox.toPriceBounds S)) K rho =
      sampleVPLPVal M (canonicalSupplyGrid M Pbox.pSupMin Pbox.pSupMax)
        (canonicalDemandGrid M Pbox.pDemMin Pbox.pDemMax)
        {w | IsFeasibleGridVolumes B w.1 w.2} K rho := by
  rw [vpSampleMILPVal, sampleVPLPVal]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨wSup, wDem, hw, hRev⟩ := vpSampleMILP_feasible_to_sampleVPLP M B Pbox K rho hb
    exact ⟨wSup, wDem, hw, by simp only [sampleVPLPObj_apply, vpSampleMILPObj_apply, hRev]⟩
  · rintro ⟨wSup, wDem, hw, rfl⟩
    obtain ⟨b, hb, hRev⟩ := sampleVPLP_feasible_to_vpSampleMILP M B Pbox hPBox
      (canonicalSupplyGrid M Pbox.pSupMin Pbox.pSupMax)
      (canonicalDemandGrid M Pbox.pDemMin Pbox.pDemMax)
      (canonicalSupplyGrid_mem_Icc M fun n ↦ (hPBox n).1)
      (canonicalDemandGrid_mem_Icc M fun n ↦ (hPBox n).2) hS hS K rho hw
    exact ⟨b, hb, by simp only [vpSampleMILPObj_apply, sampleVPLPObj_apply, hRev]⟩

private lemma dayAhead_supply_idx (n : Fin N) {pMin pMax p : ℝ}
    (hAtt : ∃ t : Fin T, pMax ≤ M.dayAhead t n)
    (hLe : ∀ t, M.dayAhead t n ≤ pMax) (hp : pMin ≤ p ∧ p ≤ pMax) :
    ∃ q : Fin T, ∀ t, (M.dayAhead q n ≤ M.dayAhead t n ↔ p ≤ M.dayAhead t n) := by
  obtain ⟨qVal, hqMem, _, hiff⟩ :=
    exists_grid_supply_indicator_eq (fun t ↦ M.dayAhead t n) hp.1 hp.2
  rcases hqMem with ⟨q0, hq0⟩ | hEq
  · dsimp only at hq0
    exact ⟨q0, fun t ↦ hq0.symm ▸ hiff t⟩
  · rw [Set.mem_singleton_iff] at hEq
    obtain ⟨qMax, hqMax⟩ := hAtt
    exact ⟨qMax, fun t ↦ ((le_antisymm (hLe qMax) hqMax).trans hEq.symm) ▸ hiff t⟩

private lemma dayAhead_demand_idx (n : Fin N) {pMin pMax p : ℝ}
    (hAtt : ∃ t : Fin T, M.dayAhead t n ≤ pMin)
    (hGe : ∀ t, pMin ≤ M.dayAhead t n) (hp : pMin ≤ p ∧ p ≤ pMax) :
    ∃ q : Fin T, ∀ t, (M.dayAhead t n ≤ M.dayAhead q n ↔ M.dayAhead t n ≤ p) := by
  obtain ⟨qVal, hqMem, _, hiff⟩ :=
    exists_grid_demand_indicator_eq (fun t ↦ M.dayAhead t n) hp.1 hp.2
  rcases hqMem with ⟨q0, hq0⟩ | hEq
  · dsimp only at hq0
    exact ⟨q0, fun t ↦ hq0.symm ▸ hiff t⟩
  · rw [Set.mem_singleton_iff] at hEq
    obtain ⟨qMin, hqMin⟩ := hAtt
    exact ⟨qMin, fun t ↦ ((le_antisymm hqMin (hGe qMin)).trans hEq.symm) ▸ hiff t⟩

/-- **Exact `T`-Point Day-Ahead Grid Equivalence**: when all historical day-ahead prices lie
inside `[P.pSupMin n, P.pSupMax n] ∩ [P.pDemMin n, P.pDemMax n]` and the box endpoints
`P.pSupMax n` and `P.pDemMin n` are attained in the sample, `T ≤ S` suffices for exact
equivalence between MILP (6) and LP (8) directly on `M.dayAhead`. -/
theorem vpSampleMILP_val_eq_sampleVPLP_val_dayAhead {S : ℕ}
    (hInSup : ∀ t n, Pbox.pSupMin n ≤ M.dayAhead t n ∧ M.dayAhead t n ≤ Pbox.pSupMax n)
    (hInDem : ∀ t n, Pbox.pDemMin n ≤ M.dayAhead t n ∧ M.dayAhead t n ≤ Pbox.pDemMax n)
    (hAttSup : ∀ n, ∃ t : Fin T, Pbox.pSupMax n ≤ M.dayAhead t n)
    (hAttDem : ∀ n, ∃ t : Fin T, M.dayAhead t n ≤ Pbox.pDemMin n)
    (hS : T ≤ S) (K rho : ℝ) :
    vpSampleMILPVal M (nodalVolumeSet B S) (orderedPriceSet (Pbox.toPriceBounds S)) K rho =
      sampleVPLPVal M M.dayAhead M.dayAhead {w | IsFeasibleGridVolumes B w.1 w.2} K rho := by
  have hPBox : ∀ n, Pbox.pSupMin n ≤ Pbox.pSupMax n ∧ Pbox.pDemMin n ≤ Pbox.pDemMax n := fun n ↦
    let ⟨t1, _⟩ := hAttSup n
    ⟨(hInSup t1 n).1.trans (hInSup t1 n).2, (hInDem t1 n).1.trans (hInDem t1 n).2⟩
  rw [vpSampleMILPVal, sampleVPLPVal]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨wSup, wDem, hw, hRev⟩ := vpSampleMILP_feasible_to_sampleVPLP_of_grids M B Pbox
      M.dayAhead M.dayAhead K rho
      (fun _ n hp ↦ dayAhead_supply_idx M n (hAttSup n) (fun t ↦ (hInSup t n).2) hp)
      (fun _ n hp ↦ dayAhead_demand_idx M n (hAttDem n) (fun t ↦ (hInDem t n).1) hp) hb
    exact ⟨wSup, wDem, hw, by simp only [sampleVPLPObj_apply, vpSampleMILPObj_apply, hRev]⟩
  · rintro ⟨wSup, wDem, hw, rfl⟩
    obtain ⟨b, hb, hRev⟩ := sampleVPLP_feasible_to_vpSampleMILP M B Pbox hPBox
      M.dayAhead M.dayAhead hInSup hInDem hS hS K rho hw
    exact ⟨b, hb, by simp only [vpSampleMILPObj_apply, sampleVPLPObj_apply, hRev]⟩

end SampleVPBridge

/-! ### Necessity Counterexamples (`pSupMax` Boundary and `S < T + 1`) -/

/-- Counterexample showing that when `nodeSupplyMin > 0` and `pSupMax` is strictly above all
historical day-ahead LMPs, the `sample-VP` MILP (Eq. (6)) can be feasible with zero risk and zero
revenue (`p = pSupMax = 50 > 10`), whereas the `T`-point day-ahead grid LP on `M.dayAhead` is
infeasible (`T = 1, N = 1, S = 1`). -/
theorem vpSampleMILP_feasible_but_dayAheadGrid_infeasible :
    let M : MarketSample 1 1 := { dayAhead := fun _ _ ↦ 10, realTime := fun _ _ ↦ 20 }
    let B : NodalVolumeBounds 1 :=
      { nodeSupplyMin := fun _ ↦ 1
        nodeSupplyMax := fun _ ↦ 1
        nodeDemandMin := fun _ ↦ 0
        nodeDemandMax := fun _ ↦ 0
        totalVolCap := 1
        netVolMin := 1
        netVolMax := 1 }
    let Pbox : BoxPriceBounds 1 :=
      { pSupMin := fun _ ↦ 0
        pSupMax := fun _ ↦ 50
        pDemMin := fun _ ↦ 0
        pDemMax := fun _ ↦ 50 }
    (∃ b : ConvergenceBid 1 1,
      IsFeasibleVPSampleMILP M (nodalVolumeSet B 1)
        (orderedPriceSet (Pbox.toPriceBounds 1)) 1 0 b ∧ vpSampleMILPObj M b = 0) ∧
    (¬ ∃ wSup wDem : Fin 1 → Fin 1 → ℝ,
      IsFeasibleSampleVPLP M M.dayAhead M.dayAhead
        {w | IsFeasibleGridVolumes B w.1 w.2} 1 0 wSup wDem) := by
  intro M B Pbox
  refine ⟨?_, ?_⟩
  · let b : ConvergenceBid 1 1 :=
      { supplyVol := fun _ _ ↦ 1
        supplyPrice := fun _ _ ↦ 50
        demandVol := fun _ _ ↦ 0
        demandPrice := fun _ _ ↦ 0 }
    refine ⟨b, ⟨?_, ?_, ?_⟩, ?_⟩
    · change IsFeasibleGridVolumes B b.supplyVol b.demandVol
      rw [isFeasibleGridVolumes_iff]
      simp only [Fin.forall_fin_one, Fin.sum_univ_one, b, B]
      norm_num
    · rw [mem_orderedPriceSet_iff]
      refine ⟨fun s n ↦ ?_, fun s n ↦ ?_, fun s h _ ↦ ?_, fun s h _ ↦ ?_⟩
      · fin_cases s; fin_cases n
        simp [b, Pbox, BoxPriceBounds.toPriceBounds]
      · fin_cases s; fin_cases n
        simp [b, Pbox, BoxPriceBounds.toPriceBounds]
      · fin_cases s; omega
      · fin_cases s; omega
    · rw [isSampleCVaRFeasible_iff]
      refine ⟨by norm_num, fun _ ↦ 0, 0, by simp, fun _ ↦ le_rfl, fun t ↦ ?_⟩
      fin_cases t
      simp [b, M]
      norm_num
    · simp only [vpSampleMILPObj_apply, clearedRevenue_def, blockClearedSupply_def,
        blockClearedDemand_def, Fin.sum_univ_one, b, M, spread_apply]
      norm_num
  · rintro ⟨wSup, wDem, hwGrid, hwCVaR⟩
    rcases hwGrid with ⟨_, hDem, hBoxSup, hBoxDem, _, _, _⟩
    simp only [Fin.sum_univ_one, B] at hBoxSup hBoxDem
    have hwSup1 : 1 ≤ wSup 0 0 := (hBoxSup 0).1
    have hwDem0 : wDem 0 0 = 0 := le_antisymm (hDem 0 0) (hBoxDem 0).1
    rw [isSampleCVaRFeasible_iff] at hwCVaR
    rcases hwCVaR with ⟨_, z, tau, hObj, _, hzr⟩
    simp only [Fin.sum_univ_one, div_one] at hObj
    have hzr0 := hzr 0
    have hrev : sampleVPLPRevenue M M.dayAhead M.dayAhead wSup wDem 0 = -10 * wSup 0 0 := by
      simp [sampleVPLPRevenue_apply, clearedSupplyDelta_apply, clearedDemandDelta_apply,
        spread_apply, M, hwDem0]
      ring
    rw [hrev] at hzr0
    linarith

private lemma nonneg_of_isSampleCVaRFeasible_one_zero {T : ℕ} {r : Fin T → ℝ}
    (h : IsSampleCVaRFeasible T 1 0 r) (t : Fin T) : 0 ≤ r t := by
  rw [isSampleCVaRFeasible_iff] at h
  rcases h with ⟨_, z, tau, hObj, hz0, hzr⟩
  rw [div_one] at hObj
  have hle : z t ≤ ∑ s : Fin T, z s :=
    Finset.single_le_sum (fun s _ ↦ hz0 s) (Finset.mem_univ t)
  linarith [hzr t]

/-- Counterexample showing that when `S < T + 1`, the `sample-VP` LP (Eq. (8)) can achieve a
strictly higher optimal value than the `S`-segment `sample-VP` MILP (Eq. (6))
(`T = 3, N = 2, S = 1`): single-segment MILP value is at most `1`, while the `sample-VP` LP on
`canonicalSupplyGrid` achieves at least `4 / 3`. -/
theorem vpSampleMILP_oneSeg_lt_sampleVPLP :
    let M : MarketSample 3 2 :=
      { dayAhead := fun t n ↦ if n.1 = 0 then (if t.1 < 2 then 10 else 20) else 10
        realTime := fun t n ↦
          if n.1 = 0 then (if t.1 = 0 then 14 else if t.1 = 1 then 4 else 19)
          else (if t.1 = 0 then 6 else if t.1 = 1 then 14 else 10) }
    let B : NodalVolumeBounds 2 :=
      { nodeSupplyMin := fun _ ↦ 0
        nodeSupplyMax := fun n ↦ if n.1 = 0 then 2 else 1
        nodeDemandMin := fun _ ↦ 0
        nodeDemandMax := fun _ ↦ 0
        totalVolCap := 3
        netVolMin := 0
        netVolMax := 3 }
    let Pbox : BoxPriceBounds 2 :=
      { pSupMin := fun _ ↦ 0
        pSupMax := fun _ ↦ 50
        pDemMin := fun _ ↦ 0
        pDemMax := fun _ ↦ 50 }
    vpSampleMILPVal M (nodalVolumeSet B 1) (orderedPriceSet (Pbox.toPriceBounds 1)) 1 0 ≤ 1 ∧
    (4 / 3 : ℝ) ≤ sampleVPLPVal M (canonicalSupplyGrid M Pbox.pSupMin Pbox.pSupMax)
      (canonicalDemandGrid M Pbox.pDemMin Pbox.pDemMax)
      {w | IsFeasibleGridVolumes B w.1 w.2} 1 0 := by
  intro M B Pbox
  constructor
  · rw [vpSampleMILPVal]
    let b0 : ConvergenceBid 1 2 :=
      { supplyVol := fun _ _ ↦ 0
        supplyPrice := fun _ _ ↦ 10
        demandVol := fun _ _ ↦ 0
        demandPrice := fun _ _ ↦ 10 }
    refine csSup_le ?_ ?_
    · refine ⟨vpSampleMILPObj M b0, b0, ⟨?_, ?_, ?_⟩, rfl⟩
      · change IsFeasibleGridVolumes B b0.supplyVol b0.demandVol
        rw [isFeasibleGridVolumes_iff]
        simp [b0, B]
      · rw [mem_orderedPriceSet_iff]
        refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun s h _ ↦ ?_, fun s h _ ↦ ?_⟩
        · simp [b0, Pbox, BoxPriceBounds.toPriceBounds]; norm_num
        · simp [b0, Pbox, BoxPriceBounds.toPriceBounds]; norm_num
        · fin_cases s; simp at h
        · fin_cases s; simp at h
      · rw [isSampleCVaRFeasible_iff]
        exact ⟨by norm_num, fun _ ↦ 0, 0, by simp, fun _ ↦ le_rfl, fun t ↦ by simp [b0]⟩
    · rintro _ ⟨b, ⟨hbW, _, hbCVaR⟩, rfl⟩
      rcases hbW with ⟨hSup0, hDem0, hBoxSup, hBoxDem, _, _, _⟩
      simp only [Fin.forall_fin_two, Fin.sum_univ_one] at hSup0 hDem0 hBoxSup hBoxDem
      have hd0 : b.demandVol 0 0 = 0 :=
        le_antisymm (hDem0 0).1 (by simpa [B] using hBoxDem.1.1)
      have hd1 : b.demandVol 0 1 = 0 :=
        le_antisymm (hDem0 0).2 (by simpa [B] using hBoxDem.2.1)
      have hw0_le : b.supplyVol 0 0 ≤ 2 := by simpa [B] using hBoxSup.1.2
      have hw1_nonneg : 0 ≤ b.supplyVol 0 1 := (hSup0 0).2
      have hw1_le : b.supplyVol 0 1 ≤ 1 := by simpa [B] using hBoxSup.2.2
      have hr0 := nonneg_of_isSampleCVaRFeasible_one_zero hbCVaR 0
      have hr1 := nonneg_of_isSampleCVaRFeasible_one_zero hbCVaR 1
      have hr2 := nonneg_of_isSampleCVaRFeasible_one_zero hbCVaR 2
      have hSpread : ∀ t : Fin 3,
          clearedRevenue b (spread M t) (M.dayAhead t) =
            (if b.supplyPrice 0 0 ≤ M.dayAhead t 0 then b.supplyVol 0 0 else 0) * spread M t 0 +
            (if b.supplyPrice 0 1 ≤ M.dayAhead t 1 then b.supplyVol 0 1 else 0) *
              spread M t 1 := fun t ↦ by
        simp [Fin.sum_univ_two, hd0, hd1]
      rw [vpSampleMILPObj_apply, Fin.sum_univ_three]
      have h10 : M.dayAhead 0 1 = 10 ∧ M.dayAhead 1 1 = 10 ∧ M.dayAhead 2 1 = 10 := by
        simp [M]
      rw [hSpread 0] at hr0 ⊢
      rw [hSpread 1] at hr1 ⊢
      rw [hSpread 2] at hr2 ⊢
      simp only [h10.1, h10.2.1, h10.2.2] at hr0 hr1 hr2 ⊢
      have hM : spread M 0 0 = -4 ∧ spread M 1 0 = 6 ∧ spread M 2 0 = 1 ∧
          spread M 0 1 = 4 ∧ spread M 1 1 = -4 ∧ spread M 2 1 = 0 ∧
          M.dayAhead 0 0 = 10 ∧ M.dayAhead 1 0 = 10 ∧ M.dayAhead 2 0 = 20 := by
        simp [M, spread_apply]
        norm_num
      simp only [hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2.1,
        hM.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2] at hr0 hr1 hr2 ⊢
      set c1 : ℝ := if b.supplyPrice 0 1 ≤ 10 then b.supplyVol 0 1 else 0
      have hc1_bd : 0 ≤ c1 ∧ c1 ≤ 1 := by
        dsimp only [c1]
        split_ifs
        · exact ⟨hw1_nonneg, hw1_le⟩
        · exact ⟨le_rfl, zero_le_one⟩
      change 0 ≤ _ at hr0 hr1 hr2
      change _ ≤ (1 : ℝ)
      by_cases hp10 : b.supplyPrice 0 0 ≤ 10
      · have hp20 : b.supplyPrice 0 0 ≤ 20 := hp10.trans (by norm_num)
        simp only [hp10, hp20, ↓reduceIte] at hr0 hr1 hr2 ⊢
        change _ ≤ (1 : ℝ)
        linarith [hc1_bd.2]
      · by_cases hp20 : b.supplyPrice 0 0 ≤ 20
        · simp only [hp10, hp20, ↓reduceIte] at hr0 hr1 hr2 ⊢
          have hc1_0 : c1 = 0 := by linarith [hc1_bd.1]
          rw [hc1_0]
          linarith
        · simp only [hp10, hp20, ↓reduceIte] at hr0 hr1 hr2 ⊢
          have hc1_0 : c1 = 0 := by linarith [hc1_bd.1]
          rw [hc1_0]
          norm_num
  · let wSup : Fin 4 → Fin 2 → ℝ := fun q n ↦
      if n.1 = 0 then (if q.1 = 0 then 1 else if q.1 = 2 then 1 else 0)
      else (if q.1 = 0 then 1 else 0)
    let wDem : Fin 4 → Fin 2 → ℝ := fun _ _ ↦ 0
    have hSum4 : ∀ f : Fin 4 → ℝ, ∑ q : Fin 4, f q = f 0 + f 1 + f 2 + f 3 := fun f ↦ by
      simp [Fin.sum_univ_succ, add_assoc]
    have hRev : ∀ t : Fin 3, sampleVPLPRevenue M
        (canonicalSupplyGrid M Pbox.pSupMin Pbox.pSupMax)
        (canonicalDemandGrid M Pbox.pDemMin Pbox.pDemMax) wSup wDem t =
        if t.1 = 0 then 0 else 2 := fun t ↦ by
      fin_cases t <;>
      · simp only [sampleVPLPRevenue_apply, Fin.sum_univ_two, hSum4]
        simp [canonicalSupplyGrid, spread_apply, M, Pbox, wSup, wDem, Fin.snoc]
        norm_num
    have hwFeas : IsFeasibleSampleVPLP M (canonicalSupplyGrid M Pbox.pSupMin Pbox.pSupMax)
        (canonicalDemandGrid M Pbox.pDemMin Pbox.pDemMax)
        {w | IsFeasibleGridVolumes B w.1 w.2} 1 0 wSup wDem := by
      refine ⟨?_, ?_⟩
      · change IsFeasibleGridVolumes B wSup wDem
        rw [isFeasibleGridVolumes_iff]
        refine ⟨fun q n ↦ ?_, fun _ _ ↦ le_rfl, fun n ↦ ?_, fun n ↦ ?_, ?_, ?_, ?_⟩
        · fin_cases q <;> fin_cases n <;> simp [wSup]
        · fin_cases n <;> simp only [hSum4, wSup, B] <;> norm_num
        · fin_cases n <;> simp [wDem, B]
        · simp only [Fin.sum_univ_two, hSum4, wSup, wDem, B]
          norm_num
        · simp only [Fin.sum_univ_two, hSum4, wSup, wDem, B]
          norm_num
        · simp only [Fin.sum_univ_two, hSum4, wSup, wDem, B]
          norm_num
      · rw [isSampleCVaRFeasible_iff]
        refine ⟨by norm_num, fun _ ↦ 0, 0, by simp, fun _ ↦ le_rfl, fun t ↦ ?_⟩
        rw [hRev t]
        split_ifs <;> norm_num
    have hObj : sampleVPLPObj M (canonicalSupplyGrid M Pbox.pSupMin Pbox.pSupMax)
        (canonicalDemandGrid M Pbox.pDemMin Pbox.pDemMax) wSup wDem = 4 / 3 := by
      rw [sampleVPLPObj_apply, Fin.sum_univ_three, hRev 0, hRev 1, hRev 2]
      norm_num
    rw [← hObj]
    exact le_csSup (bddAbove_sampleVPLP M _ _ B 1 0) ⟨(wSup, wDem), hwFeas, rfl⟩

/-- Separation witness (`S = 2, N = 1`): segment-box constraint
`feasibleVolumeSet (B.toSegmentBounds 2)` allows total nodal supply `2 > B.nodeSupplyMax 0 = 1`,
hence is not contained in `nodalVolumeSet B 2`. -/
theorem not_subset_feasibleVolumeSet_toSegmentBounds_nodalVolumeSet_fin2 :
    ∃ B : NodalVolumeBounds 1,
      ¬ (feasibleVolumeSet (B.toSegmentBounds 2) ⊆ nodalVolumeSet B 2) := by
  let B : NodalVolumeBounds 1 :=
    { nodeSupplyMin := fun _ ↦ 0, nodeSupplyMax := fun _ ↦ 1
      nodeDemandMin := fun _ ↦ 0, nodeDemandMax := fun _ ↦ 0
      totalVolCap := 2, netVolMin := 0, netVolMax := 2 }
  refine ⟨B, fun hSub ↦ ?_⟩
  let w : (Fin 2 → Fin 1 → ℝ) × (Fin 2 → Fin 1 → ℝ) := (fun _ _ ↦ 1, fun _ _ ↦ 0)
  have hwFeas : w ∈ feasibleVolumeSet (B.toSegmentBounds 2) := by
    rw [mem_feasibleVolumeSet_iff]
    refine ⟨fun _ _ ↦ zero_le_one, fun _ _ ↦ le_rfl,
      fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ _ ↦ ⟨le_rfl, le_rfl⟩, ?_, ?_, ?_⟩ <;>
    · simp [NodalVolumeBounds.toSegmentBounds, w, B]
  have hwNodal := hSub hwFeas
  change IsFeasibleGridVolumes B w.1 w.2 at hwNodal
  have hBad := (hwNodal.2.2.1 0).2
  simp [w, B] at hBad

/-- Separation witness (`S = 2, N = 1`): when `nodeSupplyMin > 0`, `nodalVolumeSet B 2` permits
concentrating all volume on segment 0 (`![2, 0]`), violating segment-wise lower bounds in
`feasibleVolumeSet (B.toSegmentBounds 2)`. -/
theorem not_subset_nodalVolumeSet_toSegmentBounds_fin2 :
    ∃ B : NodalVolumeBounds 1,
      ¬ (nodalVolumeSet B 2 ⊆ feasibleVolumeSet (B.toSegmentBounds 2)) := by
  let B : NodalVolumeBounds 1 :=
    { nodeSupplyMin := fun _ ↦ 2, nodeSupplyMax := fun _ ↦ 4
      nodeDemandMin := fun _ ↦ 0, nodeDemandMax := fun _ ↦ 0
      totalVolCap := 4, netVolMin := 2, netVolMax := 4 }
  refine ⟨B, fun hSub ↦ ?_⟩
  let w : (Fin 2 → Fin 1 → ℝ) × (Fin 2 → Fin 1 → ℝ) :=
    (fun s _ ↦ if s.1 = 0 then 2 else 0, fun _ _ ↦ 0)
  have hwNodal : w ∈ nodalVolumeSet B 2 := by
    change IsFeasibleGridVolumes B w.1 w.2
    rw [isFeasibleGridVolumes_iff]
    refine ⟨fun s _ ↦ by fin_cases s <;> norm_num [w], fun _ _ ↦ le_rfl,
      fun _ ↦ by simp [w, B]; norm_num,
      fun _ ↦ by simp [w, B], by simp [w, B]; norm_num, by simp [w, B], by simp [w, B]; norm_num⟩
  have hwFeas := hSub hwNodal
  rw [mem_feasibleVolumeSet_iff] at hwFeas
  have hBad := (hwFeas.2.2.1 1 0).1
  simp [NodalVolumeBounds.toSegmentBounds, w, B] at hBad
  norm_num at hBad

end Papers.arxiv_2210_06543
