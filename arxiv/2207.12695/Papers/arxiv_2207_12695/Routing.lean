module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Engels, Ivo Adan, Onno Boxma, Jacques
   Resing, "Exact results for the order picking time distribution under return routing",
   arXiv:2207.12695, https://arxiv.org/abs/2207.12695, DOI:
   https://doi.org/10.1016/j.orl.2023.02.003. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12695.Model

/-!
# Return Routing Order Picking Time Random Variables

This module formalizes the sub-aisle pick counts, furthest fractional pick locations, rightmost
active aisle $k^+$, and return-routing aisle and total order picking time random variables for
single-block and 2-block warehouses from Section 2.1 of Engels, Adan, Boxma, and Resing,
*Exact results for the order picking time distribution under return routing*.

## Main declarations

* `Papers.arxiv_2207_12695.pickIndices`, `Papers.arxiv_2207_12695.subAisleCount`,
  `Papers.arxiv_2207_12695.furthestPickLoc`,
  `Papers.arxiv_2207_12695.subAislePickTimeSum`: sub-aisle item index sets, pick counts
  $N_i$ (or $N_{i,j}$), furthest fractional pick depths $A_i$ (or $A_{i,j}$), and pick-time sums.
* `Papers.arxiv_2207_12695.furthestAisle`: rightmost non-empty aisle
  $k^+ \in \mathrm{WithBot}(\mathrm{Fin}\, k)$.
* `Papers.arxiv_2207_12695.singleBlockAisleTime`,
  `Papers.arxiv_2207_12695.singleBlockTotalTime`: aisle contribution $T_i$ and total order
  picking time $T$ in a single-block warehouse under return routing.
* `Papers.arxiv_2207_12695.twoBlockAisleCount`,
  `Papers.arxiv_2207_12695.twoBlockAisleTime`,
  `Papers.arxiv_2207_12695.twoBlockTotalTime`: full-aisle pick counts, aisle contribution
  $T_i$, and total order picking time $T$ in a 2-block warehouse under return routing.

## Source correspondence

* Single-block return routing aisle time $T_i$: .
* Total order picking time $T$: .
* 2-block return routing aisle time $T_i$: .

## Formalization Notes

None.
-/

public section

open MeasureTheory Measure Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2207_12695

/-! ### Sub-aisle order picking random variables -/

section SubAisleVariables

section DecidableIndex

variable {ι Ω : Type*} [DecidableEq ι]

/-- Set of item indices `m < M ω` in order `ω` assigned to sub-aisle `i`. -/
def pickIndices (M : Ω → ℕ) (subAisle : ℕ → Ω → ι) (i : ι) (ω : Ω) : Finset ℕ :=
  (Finset.range (M ω)).filter (fun m ↦ subAisle m ω = i)

theorem pickIndices_def (M : Ω → ℕ) (subAisle : ℕ → Ω → ι) (i : ι) (ω : Ω) :
    pickIndices M subAisle i ω = (Finset.range (M ω)).filter (fun m ↦ subAisle m ω = i) := by rfl

@[simp, grind =]
theorem mem_pickIndices_iff {M : Ω → ℕ} {subAisle : ℕ → Ω → ι} {i : ι} {ω : Ω} {m : ℕ} :
    m ∈ pickIndices M subAisle i ω ↔ m < M ω ∧ subAisle m ω = i := by simp [pickIndices_def]

@[simp, grind =]
theorem pickIndices_of_orderSize_eq_zero {M : Ω → ℕ} {subAisle : ℕ → Ω → ι} {i : ι} {ω : Ω}
    (h : M ω = 0) : pickIndices M subAisle i ω = ∅ := by simp [pickIndices_def, h]

/-- Number of items $N_i$ (or $N_{i,j}$) in order `ω` to be picked in sub-aisle `i`. -/
def subAisleCount (M : Ω → ℕ) (subAisle : ℕ → Ω → ι) (i : ι) (ω : Ω) : ℕ :=
  (pickIndices M subAisle i ω).card

theorem subAisleCount_def (M : Ω → ℕ) (subAisle : ℕ → Ω → ι) (i : ι) (ω : Ω) :
    subAisleCount M subAisle i ω = (pickIndices M subAisle i ω).card := by rfl

/-- `pickIndices M subAisle i ω` is empty if and only if `subAisleCount M subAisle i ω = 0`. -/
@[simp, grind =]
theorem pickIndices_eq_empty_iff {M : Ω → ℕ} {subAisle : ℕ → Ω → ι} {i : ι} {ω : Ω} :
    pickIndices M subAisle i ω = ∅ ↔ subAisleCount M subAisle i ω = 0 := by
  rw [subAisleCount_def, Finset.card_eq_zero]

theorem pickIndices_nonempty_iff {M : Ω → ℕ} {subAisle : ℕ → Ω → ι} {i : ι} {ω : Ω} :
    (pickIndices M subAisle i ω).Nonempty ↔ 0 < subAisleCount M subAisle i ω := by
  rw [subAisleCount_def, Finset.card_pos]

@[simp, grind =]
theorem subAisleCount_of_orderSize_eq_zero {M : Ω → ℕ} {subAisle : ℕ → Ω → ι} {i : ι} {ω : Ω}
    (h : M ω = 0) : subAisleCount M subAisle i ω = 0 := by
  rw [subAisleCount_def, pickIndices_of_orderSize_eq_zero h, Finset.card_empty]

/-- Furthest fractional pick location $A_i$ (or $A_{i,j}$) in sub-aisle `i`, equal to `0` when
no items are picked in `i` (assuming nonnegative depths). -/
def furthestPickLoc (M : Ω → ℕ) (subAisle : ℕ → Ω → ι) (depth : ℕ → Ω → ℝ)
    (i : ι) (ω : Ω) : ℝ :=
  (pickIndices M subAisle i ω).fold max 0 (fun m ↦ depth m ω)

theorem furthestPickLoc_def (M : Ω → ℕ) (subAisle : ℕ → Ω → ι) (depth : ℕ → Ω → ℝ)
    (i : ι) (ω : Ω) :
    furthestPickLoc M subAisle depth i ω =
      (pickIndices M subAisle i ω).fold max 0 (fun m ↦ depth m ω) := by rfl

/-- Total item pick time in sub-aisle `i`, $\sum_{m \in \mathrm{pickIndices}} P_m$. -/
def subAislePickTimeSum (M : Ω → ℕ) (subAisle : ℕ → Ω → ι) (pickTime : ℕ → Ω → ℝ)
    (i : ι) (ω : Ω) : ℝ :=
  ∑ m ∈ pickIndices M subAisle i ω, pickTime m ω

theorem subAislePickTimeSum_def (M : Ω → ℕ) (subAisle : ℕ → Ω → ι) (pickTime : ℕ → Ω → ℝ)
    (i : ι) (ω : Ω) :
    subAislePickTimeSum M subAisle pickTime i ω =
      ∑ m ∈ pickIndices M subAisle i ω, pickTime m ω := by rfl

/-- When `subAisleCount M subAisle i ω = 0`, `furthestPickLoc M subAisle depth i ω = 0`. -/
theorem furthestPickLoc_of_subAisleCount_eq_zero {M : Ω → ℕ} {subAisle : ℕ → Ω → ι}
    {depth : ℕ → Ω → ℝ} {i : ι} {ω : Ω} (h : subAisleCount M subAisle i ω = 0) :
    furthestPickLoc M subAisle depth i ω = 0 := by
  rw [furthestPickLoc_def, pickIndices_eq_empty_iff.mpr h, Finset.fold_empty]

/-- When `subAisleCount M subAisle i ω = 0`, `subAislePickTimeSum M subAisle pickTime i ω = 0`. -/
theorem subAislePickTimeSum_of_subAisleCount_eq_zero {M : Ω → ℕ} {subAisle : ℕ → Ω → ι}
    {pickTime : ℕ → Ω → ℝ} {i : ι} {ω : Ω} (h : subAisleCount M subAisle i ω = 0) :
    subAislePickTimeSum M subAisle pickTime i ω = 0 := by
  rw [subAislePickTimeSum_def, pickIndices_eq_empty_iff.mpr h, Finset.sum_empty]

/-- `furthestPickLoc` is always nonnegative. -/
theorem furthestPickLoc_nonneg (M : Ω → ℕ) (subAisle : ℕ → Ω → ι) (depth : ℕ → Ω → ℝ)
    (i : ι) (ω : Ω) : 0 ≤ furthestPickLoc M subAisle depth i ω := by
  rw [furthestPickLoc_def, Finset.le_fold_max]; exact Or.inl le_rfl

/-- For `0 ≤ x`, `furthestPickLoc M subAisle depth i ω ≤ x` iff all picks in sub-aisle `i` have
depth at most `x`. -/
theorem furthestPickLoc_le_iff {M : Ω → ℕ} {subAisle : ℕ → Ω → ι} {depth : ℕ → Ω → ℝ}
    {i : ι} {ω : Ω} {x : ℝ} (hx : 0 ≤ x) :
    furthestPickLoc M subAisle depth i ω ≤ x ↔
      ∀ m ∈ pickIndices M subAisle i ω, depth m ω ≤ x := by
  rw [furthestPickLoc_def, Finset.fold_max_le]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩

/-- Every picked item in sub-aisle `i` has depth at most `furthestPickLoc M subAisle depth i ω`. -/
theorem depth_le_furthestPickLoc {M : Ω → ℕ} {subAisle : ℕ → Ω → ι} {depth : ℕ → Ω → ℝ}
    {i : ι} {ω : Ω} {m : ℕ} (hm : m ∈ pickIndices M subAisle i ω) :
    depth m ω ≤ furthestPickLoc M subAisle depth i ω :=
  (furthestPickLoc_le_iff (furthestPickLoc_nonneg M subAisle depth i ω)).mp le_rfl m hm

/-- If every item `m < M ω` has depth at most `1`, then
`furthestPickLoc M subAisle depth i ω ≤ 1`. -/
theorem furthestPickLoc_le_one {M : Ω → ℕ} {subAisle : ℕ → Ω → ι} {depth : ℕ → Ω → ℝ}
    {i : ι} {ω : Ω} (h : ∀ m < M ω, depth m ω ≤ 1) :
    furthestPickLoc M subAisle depth i ω ≤ 1 :=
  (furthestPickLoc_le_iff zero_le_one).mpr fun m hm ↦ h m (mem_pickIndices_iff.mp hm).1

/-- If all item pick times for `m < M ω` are nonnegative, `subAislePickTimeSum` is nonnegative. -/
theorem subAislePickTimeSum_nonneg {M : Ω → ℕ} {subAisle : ℕ → Ω → ι} {pickTime : ℕ → Ω → ℝ}
    {i : ι} {ω : Ω} (h : ∀ m < M ω, 0 ≤ pickTime m ω) :
    0 ≤ subAislePickTimeSum M subAisle pickTime i ω := by
  rw [subAislePickTimeSum_def]
  exact Finset.sum_nonneg fun m hm ↦ h m (mem_pickIndices_iff.mp hm).1

/-- Summing `subAisleCount` across all sub-aisles recovers the total order size `M ω`. -/
@[simp]
theorem sum_subAisleCount [Fintype ι] (M : Ω → ℕ) (subAisle : ℕ → Ω → ι) (ω : Ω) :
    ∑ i : ι, subAisleCount M subAisle i ω = M ω := by
  simp only [subAisleCount_def, pickIndices_def]
  rw [Finset.sum_card_fiberwise_eq_card_filter]; simp

/-- Summing `subAislePickTimeSum` across all sub-aisles recovers the sum of pick times over
`range (M ω)`. -/
theorem sum_subAislePickTimeSum [Fintype ι] (M : Ω → ℕ) (subAisle : ℕ → Ω → ι)
    (pickTime : ℕ → Ω → ℝ) (ω : Ω) :
    ∑ i : ι, subAislePickTimeSum M subAisle pickTime i ω =
      ∑ m ∈ Finset.range (M ω), pickTime m ω := by
  simp only [subAislePickTimeSum_def, pickIndices_def]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) (fun m ↦ pickTime m ω)

end DecidableIndex

/-! ### Rightmost non-empty aisle $k^+$ -/

section FurthestAisle

variable {Ω : Type*} {k : ℕ}

/-- Rightmost aisle $k^+ \in \mathrm{WithBot}(\mathrm{Fin}\, k)$ containing at least one pick,
equal to `⊥` when all aisles are empty. -/
def furthestAisle (N : Fin k → Ω → ℕ) (ω : Ω) : WithBot (Fin k) :=
  (Finset.univ.filter (fun i : Fin k ↦ 0 < N i ω)).max

theorem furthestAisle_def (N : Fin k → Ω → ℕ) (ω : Ω) :
    furthestAisle N ω = (Finset.univ.filter (fun i : Fin k ↦ 0 < N i ω)).max := by rfl

/-- `furthestAisle N ω = ⊥` if and only if every aisle `i` has zero picks (`N i ω = 0`). -/
@[simp, grind =]
theorem furthestAisle_eq_bot_iff {N : Fin k → Ω → ℕ} {ω : Ω} :
    furthestAisle N ω = ⊥ ↔ ∀ i : Fin k, N i ω = 0 := by
  rw [furthestAisle_def, Finset.max_eq_bot, Finset.filter_eq_empty_iff]; simp

/-- `furthestAisle N ω = j` if and only if `0 < N j ω` and `N m ω = 0` for all `j < m`. -/
@[simp, grind =]
theorem furthestAisle_eq_coe_iff {N : Fin k → Ω → ℕ} {ω : Ω} (j : Fin k) :
    furthestAisle N ω = j ↔ 0 < N j ω ∧ ∀ m : Fin k, j < m → N m ω = 0 := by
  rw [furthestAisle_def]
  constructor
  · intro h
    refine ⟨(Finset.mem_filter.mp (Finset.mem_of_max h)).2, fun m hjm ↦ ?_⟩
    simpa using Finset.notMem_of_max_lt hjm h
  · rintro ⟨hjpos, hgt⟩
    refine le_antisymm ?_ (Finset.le_max (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjpos⟩))
    rw [Finset.max_le_iff]
    intro m hm
    rw [WithBot.coe_le_coe]
    by_contra! hlt
    exact (Nat.ne_of_gt (Finset.mem_filter.mp hm).2) (hgt m hlt)

/-- `(i : WithBot (Fin k)) < furthestAisle N ω` iff some aisle `m > i` has `0 < N m ω`. -/
@[simp, grind =]
theorem coe_lt_furthestAisle_iff {N : Fin k → Ω → ℕ} {ω : Ω} (i : Fin k) :
    (i : WithBot (Fin k)) < furthestAisle N ω ↔ ∃ m : Fin k, i < m ∧ 0 < N m ω := by
  cases hmax : furthestAisle N ω with
  | bot => simp [furthestAisle_eq_bot_iff.mp hmax]
  | coe j =>
    rw [WithBot.coe_lt_coe]
    have ⟨hjpos, hgt⟩ := (furthestAisle_eq_coe_iff j).mp hmax
    refine ⟨fun hij ↦ ⟨j, hij, hjpos⟩, ?_⟩
    rintro ⟨m, him, hmpos⟩
    by_contra! hji
    exact (Nat.ne_of_gt hmpos) (hgt m (lt_of_le_of_lt hji him))

/-- Any aisle `i` strictly to the right of `furthestAisle N ω` has `N i ω = 0`. -/
theorem eq_zero_of_furthestAisle_lt {N : Fin k → Ω → ℕ} {ω : Ω} {i : Fin k}
    (h : furthestAisle N ω < i) : N i ω = 0 := by
  rw [furthestAisle_def] at h
  simpa using Finset.notMem_of_max_lt_coe h

/-- If `0 < N i ω`, then `(i : WithBot (Fin k)) ≤ furthestAisle N ω`. -/
theorem coe_le_furthestAisle_of_pos {N : Fin k → Ω → ℕ} {ω : Ω} {i : Fin k} (h : 0 < N i ω) :
    (i : WithBot (Fin k)) ≤ furthestAisle N ω := by
  rw [furthestAisle_def]
  exact Finset.le_max (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)

end FurthestAisle

/-! ### Single-block return routing (`ι = Fin k`) -/

section SingleBlockRouting

variable {Ω : Type*} {k : ℕ}

/-- Picking time contribution $T_i$ of aisle `i` in a single-block warehouse of aisle length `l`,
aisle width `w_a`, and walking speed `v` under return routing. -/
noncomputable def singleBlockAisleTime (l w_a v : ℝ) (M : Ω → ℕ)
    (aisle : ℕ → Ω → Fin k) (depth pickTime : ℕ → Ω → ℝ) (i : Fin k) (ω : Ω) : ℝ :=
  subAislePickTimeSum M aisle pickTime i ω +
    (2 * l / v) * furthestPickLoc M aisle depth i ω +
    if (i : WithBot (Fin k)) < furthestAisle (subAisleCount M aisle) ω then 2 * w_a / v else 0

theorem singleBlockAisleTime_def (l w_a v : ℝ) (M : Ω → ℕ)
    (aisle : ℕ → Ω → Fin k) (depth pickTime : ℕ → Ω → ℝ) (i : Fin k) (ω : Ω) :
    singleBlockAisleTime l w_a v M aisle depth pickTime i ω =
      subAislePickTimeSum M aisle pickTime i ω +
        (2 * l / v) * furthestPickLoc M aisle depth i ω +
        if (i : WithBot (Fin k)) < furthestAisle (subAisleCount M aisle) ω then
          2 * w_a / v
        else 0 := by rfl

/-- Total order picking time $T$ in a single-block warehouse under return routing. -/
noncomputable def singleBlockTotalTime (l w_a v : ℝ) (M : Ω → ℕ)
    (aisle : ℕ → Ω → Fin k) (depth pickTime : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  match furthestAisle (subAisleCount M aisle) ω with
  | ⊥ => 0
  | (j : Fin k) =>
    (∑ i ∈ Finset.Iio j, singleBlockAisleTime l w_a v M aisle depth pickTime i ω) +
      singleBlockAisleTime l w_a v M aisle depth pickTime j ω

theorem singleBlockTotalTime_def (l w_a v : ℝ) (M : Ω → ℕ)
    (aisle : ℕ → Ω → Fin k) (depth pickTime : ℕ → Ω → ℝ) (ω : Ω) :
    singleBlockTotalTime l w_a v M aisle depth pickTime ω =
      match furthestAisle (subAisleCount M aisle) ω with
      | ⊥ => 0
      | (j : Fin k) =>
        (∑ i ∈ Finset.Iio j, singleBlockAisleTime l w_a v M aisle depth pickTime i ω) +
          singleBlockAisleTime l w_a v M aisle depth pickTime j ω := by rfl

theorem furthestAisle_subAisleCount_eq_bot_iff (M : Ω → ℕ) (aisle : ℕ → Ω → Fin k) (ω : Ω) :
    furthestAisle (subAisleCount M aisle) ω = ⊥ ↔ M ω = 0 := by
  rw [furthestAisle_eq_bot_iff]
  refine ⟨fun hall ↦ ?_, fun h0 i ↦ subAisleCount_of_orderSize_eq_zero h0⟩
  rw [← sum_subAisleCount M aisle ω]; simp [hall]

@[simp]
theorem singleBlockTotalTime_of_furthestAisle_eq_bot {l w_a v : ℝ} {M : Ω → ℕ}
    {aisle : ℕ → Ω → Fin k} {depth pickTime : ℕ → Ω → ℝ} {ω : Ω}
    (h : furthestAisle (subAisleCount M aisle) ω = ⊥) :
    singleBlockTotalTime l w_a v M aisle depth pickTime ω = 0 := by
  rw [singleBlockTotalTime_def, h]

/-- When `M ω = 0`, `singleBlockTotalTime` vanishes. -/
theorem singleBlockTotalTime_of_orderSize_eq_zero {l w_a v : ℝ} {M : Ω → ℕ}
    {aisle : ℕ → Ω → Fin k} {depth pickTime : ℕ → Ω → ℝ} {ω : Ω} (h : M ω = 0) :
    singleBlockTotalTime l w_a v M aisle depth pickTime ω = 0 :=
  singleBlockTotalTime_of_furthestAisle_eq_bot
    ((furthestAisle_subAisleCount_eq_bot_iff M aisle ω).mpr h)

/-- When `furthestAisle (subAisleCount M aisle) ω = j`, `singleBlockTotalTime` splits into the sum
over `i < j` plus the contribution at `j`. -/
theorem singleBlockTotalTime_of_furthestAisle_eq_coe {l w_a v : ℝ} {M : Ω → ℕ}
    {aisle : ℕ → Ω → Fin k} {depth pickTime : ℕ → Ω → ℝ} {ω : Ω} {j : Fin k}
    (hj : furthestAisle (subAisleCount M aisle) ω = j) :
    singleBlockTotalTime l w_a v M aisle depth pickTime ω =
      (∑ i ∈ Finset.Iio j, singleBlockAisleTime l w_a v M aisle depth pickTime i ω) +
        singleBlockAisleTime l w_a v M aisle depth pickTime j ω := by
  rw [singleBlockTotalTime_def, hj]

/-- Equivalence of `singleBlockTotalTime` with the explicit `if 0 < M ω then ... else 0` piecewise
formula. -/
theorem singleBlockTotalTime_eq_ite_orderSize_pos (l w_a v : ℝ) (M : Ω → ℕ)
    (aisle : ℕ → Ω → Fin k) (depth pickTime : ℕ → Ω → ℝ) (ω : Ω) :
    singleBlockTotalTime l w_a v M aisle depth pickTime ω =
      if hM : 0 < M ω then
        let j := (furthestAisle (subAisleCount M aisle) ω).unbot
          (mt (furthestAisle_subAisleCount_eq_bot_iff M aisle ω).mp hM.ne')
        (∑ i ∈ Finset.Iio j, singleBlockAisleTime l w_a v M aisle depth pickTime i ω) +
          singleBlockAisleTime l w_a v M aisle depth pickTime j ω
      else 0 := by
  split_ifs with hM
  · have hne : furthestAisle (subAisleCount M aisle) ω ≠ ⊥ :=
      mt (furthestAisle_subAisleCount_eq_bot_iff M aisle ω).mp hM.ne'
    exact singleBlockTotalTime_of_furthestAisle_eq_coe (WithBot.coe_unbot _ hne).symm
  · exact singleBlockTotalTime_of_orderSize_eq_zero (Nat.eq_zero_of_not_pos hM)

/-- For any aisle `i` strictly beyond $k^+$, `singleBlockAisleTime` equals `0`. -/
theorem singleBlockAisleTime_eq_zero_of_gt {l w_a v : ℝ} {M : Ω → ℕ}
    {aisle : ℕ → Ω → Fin k} {depth pickTime : ℕ → Ω → ℝ} {i : Fin k} {ω : Ω}
    (h : furthestAisle (subAisleCount M aisle) ω < i) :
    singleBlockAisleTime l w_a v M aisle depth pickTime i ω = 0 := by
  have hN : subAisleCount M aisle i ω = 0 := eq_zero_of_furthestAisle_lt h
  rw [singleBlockAisleTime_def, subAislePickTimeSum_of_subAisleCount_eq_zero hN,
    furthestPickLoc_of_subAisleCount_eq_zero hN]
  simp [not_lt_of_gt h]

/-- `singleBlockTotalTime` equals the sum of `singleBlockAisleTime` across all `i : Fin k`. -/
theorem singleBlockTotalTime_eq_sum (l w_a v : ℝ) (M : Ω → ℕ)
    (aisle : ℕ → Ω → Fin k) (depth pickTime : ℕ → Ω → ℝ) (ω : Ω) :
    singleBlockTotalTime l w_a v M aisle depth pickTime ω =
      ∑ i : Fin k, singleBlockAisleTime l w_a v M aisle depth pickTime i ω := by
  cases hmax : furthestAisle (subAisleCount M aisle) ω with
  | bot =>
    rw [singleBlockTotalTime_of_furthestAisle_eq_bot hmax]
    exact (Finset.sum_eq_zero fun i _ ↦
      singleBlockAisleTime_eq_zero_of_gt (hmax ▸ WithBot.bot_lt_coe i)).symm
  | coe j =>
    rw [singleBlockTotalTime_of_furthestAisle_eq_coe hmax]
    have hIic : (∑ i ∈ Finset.Iio j, singleBlockAisleTime l w_a v M aisle depth pickTime i ω) +
        singleBlockAisleTime l w_a v M aisle depth pickTime j ω =
        ∑ i ∈ Finset.Iic j, singleBlockAisleTime l w_a v M aisle depth pickTime i ω := by
      rw [← Finset.insert_Iio, Finset.sum_insert Finset.notMem_Iio_self, add_comm]
    rw [hIic]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    rw [Finset.mem_Iic, not_le] at hi
    exact singleBlockAisleTime_eq_zero_of_gt (hmax ▸ WithBot.coe_lt_coe.mpr hi)

/-- Pointwise nonnegativity of `singleBlockAisleTime` when item pick times and geometric parameters
are nonnegative. -/
theorem singleBlockAisleTime_nonneg {l w_a v : ℝ} {M : Ω → ℕ}
    {aisle : ℕ → Ω → Fin k} {depth pickTime : ℕ → Ω → ℝ} {ω : Ω}
    (hω : ∀ m < M ω, 0 ≤ pickTime m ω) (hl : 0 ≤ l) (hw : 0 ≤ w_a) (hv : 0 ≤ v) (i : Fin k) :
    0 ≤ singleBlockAisleTime l w_a v M aisle depth pickTime i ω := by
  rw [singleBlockAisleTime_def]
  have h1 : 0 ≤ subAislePickTimeSum M aisle pickTime i ω := subAislePickTimeSum_nonneg hω
  have h2 : 0 ≤ (2 * l / v) * furthestPickLoc M aisle depth i ω :=
    mul_nonneg (div_nonneg (by positivity) hv) (furthestPickLoc_nonneg M aisle depth i ω)
  have h3 : 0 ≤ if (i : WithBot (Fin k)) < furthestAisle (subAisleCount M aisle) ω then
      2 * w_a / v else 0 := by split_ifs; exacts [div_nonneg (by positivity) hv, le_rfl]
  linarith

end SingleBlockRouting

/-! ### 2-block return routing (`ι = Fin k × Fin 2`) -/

section TwoBlockRouting

variable {Ω : Type*} {k : ℕ}

/-- Total number of items $N_{i,1} + N_{i,2}$ to pick in full aisle `i` across both blocks of a
2-block warehouse. -/
def twoBlockAisleCount (M : Ω → ℕ) (subAisle : ℕ → Ω → Fin k × Fin 2) (i : Fin k) (ω : Ω) : ℕ :=
  subAisleCount M subAisle (i, 0) ω + subAisleCount M subAisle (i, 1) ω

theorem twoBlockAisleCount_def (M : Ω → ℕ) (subAisle : ℕ → Ω → Fin k × Fin 2)
    (i : Fin k) (ω : Ω) :
    twoBlockAisleCount M subAisle i ω =
      subAisleCount M subAisle (i, 0) ω + subAisleCount M subAisle (i, 1) ω := by rfl

@[simp]
theorem sum_twoBlockAisleCount (M : Ω → ℕ) (subAisle : ℕ → Ω → Fin k × Fin 2) (ω : Ω) :
    ∑ i : Fin k, twoBlockAisleCount M subAisle i ω = M ω := by
  calc
    ∑ i : Fin k, twoBlockAisleCount M subAisle i ω
      = ∑ i : Fin k, ∑ b : Fin 2, subAisleCount M subAisle (i, b) ω :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Fin.sum_univ_two, twoBlockAisleCount_def]
    _ = ∑ z : Fin k × Fin 2, subAisleCount M subAisle z ω :=
        (Fintype.sum_prod_type (fun z : Fin k × Fin 2 ↦ subAisleCount M subAisle z ω)).symm
    _ = M ω := sum_subAisleCount M subAisle ω

/-- Picking time contribution $T_i$ of full aisle `i` in a 2-block warehouse under return
routing. -/
noncomputable def twoBlockAisleTime (l w_a v : ℝ) (M : Ω → ℕ)
    (subAisle : ℕ → Ω → Fin k × Fin 2) (depth pickTime : ℕ → Ω → ℝ)
    (i : Fin k) (ω : Ω) : ℝ :=
  (subAislePickTimeSum M subAisle pickTime (i, 0) ω +
      subAislePickTimeSum M subAisle pickTime (i, 1) ω) +
    (l / v) * (furthestPickLoc M subAisle depth (i, 0) ω +
      furthestPickLoc M subAisle depth (i, 1) ω) +
    if (i : WithBot (Fin k)) < furthestAisle (twoBlockAisleCount M subAisle) ω then
      2 * w_a / v
    else 0

theorem twoBlockAisleTime_def (l w_a v : ℝ) (M : Ω → ℕ)
    (subAisle : ℕ → Ω → Fin k × Fin 2) (depth pickTime : ℕ → Ω → ℝ)
    (i : Fin k) (ω : Ω) :
    twoBlockAisleTime l w_a v M subAisle depth pickTime i ω =
      (subAislePickTimeSum M subAisle pickTime (i, 0) ω +
          subAislePickTimeSum M subAisle pickTime (i, 1) ω) +
        (l / v) * (furthestPickLoc M subAisle depth (i, 0) ω +
          furthestPickLoc M subAisle depth (i, 1) ω) +
        if (i : WithBot (Fin k)) < furthestAisle (twoBlockAisleCount M subAisle) ω then
          2 * w_a / v
        else 0 := by rfl

/-- Total order picking time $T$ in a 2-block warehouse under return routing. -/
noncomputable def twoBlockTotalTime (l w_a v : ℝ) (M : Ω → ℕ)
    (subAisle : ℕ → Ω → Fin k × Fin 2) (depth pickTime : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  match furthestAisle (twoBlockAisleCount M subAisle) ω with
  | ⊥ => 0
  | (j : Fin k) =>
    (∑ i ∈ Finset.Iio j, twoBlockAisleTime l w_a v M subAisle depth pickTime i ω) +
      twoBlockAisleTime l w_a v M subAisle depth pickTime j ω

theorem twoBlockTotalTime_def (l w_a v : ℝ) (M : Ω → ℕ)
    (subAisle : ℕ → Ω → Fin k × Fin 2) (depth pickTime : ℕ → Ω → ℝ) (ω : Ω) :
    twoBlockTotalTime l w_a v M subAisle depth pickTime ω =
      match furthestAisle (twoBlockAisleCount M subAisle) ω with
      | ⊥ => 0
      | (j : Fin k) =>
        (∑ i ∈ Finset.Iio j, twoBlockAisleTime l w_a v M subAisle depth pickTime i ω) +
          twoBlockAisleTime l w_a v M subAisle depth pickTime j ω := by rfl

theorem furthestAisle_twoBlockAisleCount_eq_bot_iff (M : Ω → ℕ)
    (subAisle : ℕ → Ω → Fin k × Fin 2) (ω : Ω) :
    furthestAisle (twoBlockAisleCount M subAisle) ω = ⊥ ↔ M ω = 0 := by
  rw [furthestAisle_eq_bot_iff]
  refine ⟨fun hall ↦ ?_, fun h0 i ↦ ?_⟩
  · rw [← sum_twoBlockAisleCount M subAisle ω]; simp [hall]
  · rw [twoBlockAisleCount_def, subAisleCount_of_orderSize_eq_zero h0,
      subAisleCount_of_orderSize_eq_zero h0]

@[simp]
theorem twoBlockTotalTime_of_furthestAisle_eq_bot {l w_a v : ℝ} {M : Ω → ℕ}
    {subAisle : ℕ → Ω → Fin k × Fin 2} {depth pickTime : ℕ → Ω → ℝ} {ω : Ω}
    (h : furthestAisle (twoBlockAisleCount M subAisle) ω = ⊥) :
    twoBlockTotalTime l w_a v M subAisle depth pickTime ω = 0 := by
  rw [twoBlockTotalTime_def, h]

/-- When `M ω = 0`, `twoBlockTotalTime` vanishes. -/
theorem twoBlockTotalTime_of_orderSize_eq_zero {l w_a v : ℝ} {M : Ω → ℕ}
    {subAisle : ℕ → Ω → Fin k × Fin 2} {depth pickTime : ℕ → Ω → ℝ} {ω : Ω} (h : M ω = 0) :
    twoBlockTotalTime l w_a v M subAisle depth pickTime ω = 0 :=
  twoBlockTotalTime_of_furthestAisle_eq_bot
    ((furthestAisle_twoBlockAisleCount_eq_bot_iff M subAisle ω).mpr h)

/-- When `furthestAisle (twoBlockAisleCount M subAisle) ω = j`, `twoBlockTotalTime` splits into
the sum over `i < j` plus the contribution at `j`. -/
theorem twoBlockTotalTime_of_furthestAisle_eq_coe {l w_a v : ℝ} {M : Ω → ℕ}
    {subAisle : ℕ → Ω → Fin k × Fin 2} {depth pickTime : ℕ → Ω → ℝ} {ω : Ω} {j : Fin k}
    (hj : furthestAisle (twoBlockAisleCount M subAisle) ω = j) :
    twoBlockTotalTime l w_a v M subAisle depth pickTime ω =
      (∑ i ∈ Finset.Iio j, twoBlockAisleTime l w_a v M subAisle depth pickTime i ω) +
        twoBlockAisleTime l w_a v M subAisle depth pickTime j ω := by
  rw [twoBlockTotalTime_def, hj]

/-- Equivalence of `twoBlockTotalTime` with the explicit `if 0 < M ω then ... else 0` piecewise
formula in `\eqref{eq:Ret_T_1}`. -/
theorem twoBlockTotalTime_eq_ite_orderSize_pos (l w_a v : ℝ) (M : Ω → ℕ)
    (subAisle : ℕ → Ω → Fin k × Fin 2) (depth pickTime : ℕ → Ω → ℝ) (ω : Ω) :
    twoBlockTotalTime l w_a v M subAisle depth pickTime ω =
      if hM : 0 < M ω then
        let j := (furthestAisle (twoBlockAisleCount M subAisle) ω).unbot
          (mt (furthestAisle_twoBlockAisleCount_eq_bot_iff M subAisle ω).mp hM.ne')
        (∑ i ∈ Finset.Iio j, twoBlockAisleTime l w_a v M subAisle depth pickTime i ω) +
          twoBlockAisleTime l w_a v M subAisle depth pickTime j ω
      else 0 := by
  split_ifs with hM
  · have hne : furthestAisle (twoBlockAisleCount M subAisle) ω ≠ ⊥ :=
      mt (furthestAisle_twoBlockAisleCount_eq_bot_iff M subAisle ω).mp hM.ne'
    exact twoBlockTotalTime_of_furthestAisle_eq_coe (WithBot.coe_unbot _ hne).symm
  · exact twoBlockTotalTime_of_orderSize_eq_zero (Nat.eq_zero_of_not_pos hM)

/-- For any aisle `i` strictly beyond $k^+$, `twoBlockAisleTime` equals `0`. -/
theorem twoBlockAisleTime_eq_zero_of_gt {l w_a v : ℝ} {M : Ω → ℕ}
    {subAisle : ℕ → Ω → Fin k × Fin 2} {depth pickTime : ℕ → Ω → ℝ} {i : Fin k} {ω : Ω}
    (h : furthestAisle (twoBlockAisleCount M subAisle) ω < i) :
    twoBlockAisleTime l w_a v M subAisle depth pickTime i ω = 0 := by
  have hN : twoBlockAisleCount M subAisle i ω = 0 := eq_zero_of_furthestAisle_lt h
  rw [twoBlockAisleCount_def, Nat.add_eq_zero_iff] at hN
  rw [twoBlockAisleTime_def, subAislePickTimeSum_of_subAisleCount_eq_zero hN.1,
    subAislePickTimeSum_of_subAisleCount_eq_zero hN.2,
    furthestPickLoc_of_subAisleCount_eq_zero hN.1,
    furthestPickLoc_of_subAisleCount_eq_zero hN.2]
  simp [not_lt_of_gt h]

/-- `twoBlockTotalTime` equals the sum of `twoBlockAisleTime` across all `i : Fin k`. -/
theorem twoBlockTotalTime_eq_sum (l w_a v : ℝ) (M : Ω → ℕ)
    (subAisle : ℕ → Ω → Fin k × Fin 2) (depth pickTime : ℕ → Ω → ℝ) (ω : Ω) :
    twoBlockTotalTime l w_a v M subAisle depth pickTime ω =
      ∑ i : Fin k, twoBlockAisleTime l w_a v M subAisle depth pickTime i ω := by
  cases hmax : furthestAisle (twoBlockAisleCount M subAisle) ω with
  | bot =>
    rw [twoBlockTotalTime_of_furthestAisle_eq_bot hmax]
    exact (Finset.sum_eq_zero fun i _ ↦
      twoBlockAisleTime_eq_zero_of_gt (hmax ▸ WithBot.bot_lt_coe i)).symm
  | coe j =>
    rw [twoBlockTotalTime_of_furthestAisle_eq_coe hmax]
    have hIic : (∑ i ∈ Finset.Iio j, twoBlockAisleTime l w_a v M subAisle depth pickTime i ω) +
        twoBlockAisleTime l w_a v M subAisle depth pickTime j ω =
        ∑ i ∈ Finset.Iic j, twoBlockAisleTime l w_a v M subAisle depth pickTime i ω := by
      rw [← Finset.insert_Iio, Finset.sum_insert Finset.notMem_Iio_self, add_comm]
    rw [hIic]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    rw [Finset.mem_Iic, not_le] at hi
    exact twoBlockAisleTime_eq_zero_of_gt (hmax ▸ WithBot.coe_lt_coe.mpr hi)

/-- Pointwise nonnegativity of `twoBlockAisleTime` when item pick times and geometric parameters
are nonnegative. -/
theorem twoBlockAisleTime_nonneg {l w_a v : ℝ} {M : Ω → ℕ}
    {subAisle : ℕ → Ω → Fin k × Fin 2} {depth pickTime : ℕ → Ω → ℝ} {ω : Ω}
    (hω : ∀ m < M ω, 0 ≤ pickTime m ω) (hl : 0 ≤ l) (hw : 0 ≤ w_a) (hv : 0 ≤ v) (i : Fin k) :
    0 ≤ twoBlockAisleTime l w_a v M subAisle depth pickTime i ω := by
  rw [twoBlockAisleTime_def]
  have hp0 : 0 ≤ subAislePickTimeSum M subAisle pickTime (i, 0) ω := subAislePickTimeSum_nonneg hω
  have hp1 : 0 ≤ subAislePickTimeSum M subAisle pickTime (i, 1) ω := subAislePickTimeSum_nonneg hω
  have hd : 0 ≤ (l / v) * (furthestPickLoc M subAisle depth (i, 0) ω +
      furthestPickLoc M subAisle depth (i, 1) ω) :=
    mul_nonneg (div_nonneg hl hv) (add_nonneg (furthestPickLoc_nonneg M subAisle depth (i, 0) ω)
      (furthestPickLoc_nonneg M subAisle depth (i, 1) ω))
  have h3 : 0 ≤ if (i : WithBot (Fin k)) < furthestAisle (twoBlockAisleCount M subAisle) ω then
      2 * w_a / v else 0 := by split_ifs; exacts [div_nonneg (by positivity) hv, le_rfl]
  linarith

end TwoBlockRouting

/-! ### Measurability and almost-everywhere nonnegativity -/

section MeasurabilityAndNonneg

private lemma aemeasurable_of_nat_index {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {M : Ω → ℕ} (hM : AEMeasurable M P) {F : ℕ → Ω → α}
    (hF : ∀ n, AEMeasurable (F n) P) : AEMeasurable (fun ω ↦ F (M ω) ω) P := by
  have hseq : AEMeasurable (fun ω n ↦ F n ω) P := aemeasurable_pi_iff.mpr hF
  have heval : Measurable (fun p : ℕ × (ℕ → α) ↦ p.2 p.1) :=
    measurable_from_prod_countable_right fun n ↦ measurable_pi_apply n
  exact heval.comp_aemeasurable (hM.prodMk hseq)

private lemma aemeasurable_finset_sum_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℕ} (n : ℕ) (hf : ∀ m, AEMeasurable (f m) P) :
    AEMeasurable (fun ω ↦ ∑ m ∈ Finset.range n, f m ω) P := by
  induction n with
  | zero => simp [aemeasurable_const]
  | succ n ih =>
    have heq : (fun ω ↦ ∑ m ∈ Finset.range (n + 1), f m ω) =
        fun ω ↦ ∑ m ∈ Finset.range n, f m ω + f n ω := by
      ext ω; exact Finset.sum_range_succ (fun m ↦ f m ω) n
    rw [heq]
    exact ih.add (hf n)

private lemma aemeasurable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aemeasurable_const]
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section GenericAisleMeasurability

variable {ι Ω : Type*} [Countable ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [MeasurableSpace Ω] {P : Measure Ω}

/-- `subAisleCount M subAisle i` is `P`-a.e. measurable when `M` and each `subAisle m` are `P`-a.e.
measurable. -/
theorem aemeasurable_subAisleCount_of_aemeasurable {M : Ω → ℕ} {subAisle : ℕ → Ω → ι}
    (hM : AEMeasurable M P) (hsub : ∀ m, AEMeasurable (subAisle m) P) (i : ι) :
    AEMeasurable (subAisleCount M subAisle i) P := by
  have hterm : ∀ m, AEMeasurable (fun ω ↦ if subAisle m ω = i then (1 : ℕ) else 0) P := fun m ↦
    (measurable_of_countable (fun j : ι ↦ if j = i then (1 : ℕ) else 0)).comp_aemeasurable (hsub m)
  have heq : subAisleCount M subAisle i =
      fun ω ↦ ∑ m ∈ Finset.range (M ω), if subAisle m ω = i then (1 : ℕ) else 0 := by
    ext ω; rw [subAisleCount_def, pickIndices_def, Finset.card_filter]
  rw [heq]
  exact aemeasurable_of_nat_index hM fun n ↦ aemeasurable_finset_sum_nat n hterm

/-- `furthestPickLoc M subAisle depth i` is `P`-a.e. measurable when `M`, `subAisle m`, and
`depth m` are `P`-a.e. measurable. -/
theorem aemeasurable_furthestPickLoc_of_aemeasurable {M : Ω → ℕ} {subAisle : ℕ → Ω → ι}
    {depth : ℕ → Ω → ℝ} (hM : AEMeasurable M P) (hsub : ∀ m, AEMeasurable (subAisle m) P)
    (hdepth : ∀ m, AEMeasurable (depth m) P) (i : ι) :
    AEMeasurable (furthestPickLoc M subAisle depth i) P := by
  let step (m : ℕ) (ω : Ω) : ℝ := if subAisle m ω = i then max 0 (depth m ω) else 0
  have hstep : ∀ m, AEMeasurable (step m) P := by
    intro m
    have hpred : Measurable (fun j : ι ↦ decide (j = i)) := measurable_of_countable _
    have hcond : Measurable (fun p : Bool × ℝ ↦ if p.1 then max 0 p.2 else (0 : ℝ)) :=
      measurable_from_prod_countable_right fun b ↦ by
        cases b; exacts [measurable_const, measurable_const.max measurable_id]
    have hcomp : step m = fun ω ↦ (fun p : Bool × ℝ ↦ if p.1 then max 0 p.2 else 0)
        (decide (subAisle m ω = i), depth m ω) := by ext ω; simp [step]
    rw [hcomp]
    exact hcond.comp_aemeasurable ((hpred.comp_aemeasurable (hsub m)).prodMk (hdepth m))
  have hFn : ∀ n, AEMeasurable (fun ω ↦ (Finset.range n).fold max 0 (fun m ↦ step m ω)) P := by
    intro n
    induction n with
    | zero => simp [aemeasurable_const]
    | succ n ih =>
      have hfold : (fun ω ↦ (Finset.range (n + 1)).fold max 0 (fun m ↦ step m ω)) =
          fun ω ↦ max (step n ω) ((Finset.range n).fold max 0 (fun m ↦ step m ω)) := by
        ext ω; rw [Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self]
      rw [hfold]; exact (hstep n).max ih
  have heq : furthestPickLoc M subAisle depth i =
      fun ω ↦ (Finset.range (M ω)).fold max 0 (fun m ↦ step m ω) := by
    ext ω; apply le_antisymm
    · rw [furthestPickLoc_le_iff (by rw [Finset.le_fold_max]; exact Or.inl le_rfl)]
      intro m hm
      have ⟨hmlt, hmi⟩ := mem_pickIndices_iff.mp hm
      rw [Finset.le_fold_max]
      exact Or.inr ⟨m, Finset.mem_range.mpr hmlt, by simp [step, hmi]⟩
    · rw [Finset.fold_max_le]
      refine ⟨furthestPickLoc_nonneg M subAisle depth i ω, fun m hm ↦ ?_⟩
      by_cases hmi : subAisle m ω = i
      · simp [step, hmi, furthestPickLoc_nonneg M subAisle depth i ω,
          depth_le_furthestPickLoc (mem_pickIndices_iff.mpr ⟨Finset.mem_range.mp hm, hmi⟩)]
      · simp [step, hmi, furthestPickLoc_nonneg M subAisle depth i ω]
  rw [heq]; exact aemeasurable_of_nat_index hM hFn

/-- `subAislePickTimeSum M subAisle pickTime i` is `P`-a.e. measurable when `M`, `subAisle m`, and
`pickTime m` are `P`-a.e. measurable. -/
theorem aemeasurable_subAislePickTimeSum_of_aemeasurable {M : Ω → ℕ} {subAisle : ℕ → Ω → ι}
    {pickTime : ℕ → Ω → ℝ} (hM : AEMeasurable M P) (hsub : ∀ m, AEMeasurable (subAisle m) P)
    (hpick : ∀ m, AEMeasurable (pickTime m) P) (i : ι) :
    AEMeasurable (subAislePickTimeSum M subAisle pickTime i) P := by
  let term (m : ℕ) (ω : Ω) : ℝ := if subAisle m ω = i then pickTime m ω else 0
  have hterm : ∀ m, AEMeasurable (term m) P := by
    intro m
    have hpred : Measurable (fun j : ι ↦ decide (j = i)) := measurable_of_countable _
    have hcond : Measurable (fun p : Bool × ℝ ↦ if p.1 then p.2 else (0 : ℝ)) :=
      measurable_from_prod_countable_right fun b ↦ by
        cases b; exacts [measurable_const, measurable_id]
    have hcomp : term m = fun ω ↦ (fun p : Bool × ℝ ↦ if p.1 then p.2 else 0)
        (decide (subAisle m ω = i), pickTime m ω) := by ext ω; simp [term]
    rw [hcomp]
    exact hcond.comp_aemeasurable ((hpred.comp_aemeasurable (hsub m)).prodMk (hpick m))
  have heq : subAislePickTimeSum M subAisle pickTime i =
      fun ω ↦ ∑ m ∈ Finset.range (M ω), term m ω := by
    ext ω; rw [subAislePickTimeSum_def, pickIndices_def, Finset.sum_filter]
  rw [heq]
  exact aemeasurable_of_nat_index hM fun n ↦
    aemeasurable_finset_sum_real (Finset.range n) fun m _ ↦ hterm m

end GenericAisleMeasurability

section ProcessMeasurability

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [MeasurableSpace Ω] {lam : ℝ} {S : StoragePolicy ι} {μP : Measure ℝ}
  {M : Ω → ℕ} {subAisle : ℕ → Ω → ι} {depth pickTime : ℕ → Ω → ℝ} {P : Measure Ω}

/-- Under `IsOrderArrivalProcess`, `subAisleCount M subAisle i` is `P`-a.e. measurable. -/
theorem aemeasurable_subAisleCount
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (i : ι) :
    AEMeasurable (subAisleCount M subAisle i) P :=
  aemeasurable_subAisleCount_of_aemeasurable (aemeasurable_orderSize h)
    (fun m ↦ aemeasurable_subAisle h m) i

/-- Under `IsOrderArrivalProcess`, `furthestPickLoc M subAisle depth i` is `P`-a.e. measurable. -/
theorem aemeasurable_furthestPickLoc
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (i : ι) :
    AEMeasurable (furthestPickLoc M subAisle depth i) P :=
  aemeasurable_furthestPickLoc_of_aemeasurable (aemeasurable_orderSize h)
    (fun m ↦ aemeasurable_subAisle h m) (fun m ↦ aemeasurable_depth h m) i

/-- Under `IsOrderArrivalProcess`, `subAislePickTimeSum M subAisle pickTime i` is `P`-a.e.
measurable. -/
theorem aemeasurable_subAislePickTimeSum
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (i : ι) :
    AEMeasurable (subAislePickTimeSum M subAisle pickTime i) P :=
  aemeasurable_subAislePickTimeSum_of_aemeasurable (aemeasurable_orderSize h)
    (fun m ↦ aemeasurable_subAisle h m) (fun m ↦ aemeasurable_pickTime h m) i

end ProcessMeasurability

section ProcessNonneg

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSpace Ω] {lam : ℝ} {S : StoragePolicy ι} {μP : Measure ℝ}
  {M : Ω → ℕ} {subAisle : ℕ → Ω → ι} {depth pickTime : ℕ → Ω → ℝ} {P : Measure Ω}

/-- Under `IsOrderArrivalProcess`, `subAislePickTimeSum M subAisle pickTime i` is `P`-a.e.
nonnegative. -/
theorem ae_subAislePickTimeSum_nonneg
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (i : ι) :
    0 ≤ᵐ[P] subAislePickTimeSum M subAisle pickTime i := by
  filter_upwards [ae_forall_pickTime_nonneg h] with ω hω
  exact subAislePickTimeSum_nonneg fun m _ ↦ hω m

/-- Under `IsOrderArrivalProcess`, `furthestPickLoc M subAisle depth i ≤ 1` `P`-almost surely. -/
theorem ae_furthestPickLoc_le_one
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (i : ι) :
    ∀ᵐ ω ∂P, furthestPickLoc M subAisle depth i ω ≤ 1 := by
  filter_upwards [ae_forall_depth_mem_Icc h] with ω hω
  exact furthestPickLoc_le_one fun m _ ↦ (hω m).2

end ProcessNonneg

section RoutingMeasurabilityAndNonneg

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}

private lemma aemeasurable_ite_lt_furthestAisle {N : Fin k → Ω → ℕ} {P : Measure Ω}
    (hN : ∀ i, AEMeasurable (N i) P) (i : Fin k) (c : ℝ) :
    AEMeasurable (fun ω ↦ if (i : WithBot (Fin k)) < furthestAisle N ω then c else 0) P := by
  let g : (Fin k → ℕ) → ℝ := fun f ↦
    if (i : WithBot (Fin k)) < (Finset.univ.filter (fun j : Fin k ↦ 0 < f j)).max then c else 0
  exact (measurable_of_countable g).comp_aemeasurable (aemeasurable_pi_iff.mpr hN)

/-- Under `IsOrderArrivalProcess` on `Fin k`, `singleBlockAisleTime` is `P`-a.e. measurable. -/
theorem aemeasurable_singleBlockAisleTime [MeasurableSpace (Fin k)]
    [MeasurableSingletonClass (Fin k)] {lam l w_a v : ℝ} {S : StoragePolicy (Fin k)}
    {μP : Measure ℝ} {M : Ω → ℕ} {aisle : ℕ → Ω → Fin k} {depth pickTime : ℕ → Ω → ℝ}
    {P : Measure Ω} (h : IsOrderArrivalProcess lam S μP M aisle depth pickTime P) (i : Fin k) :
    AEMeasurable (singleBlockAisleTime l w_a v M aisle depth pickTime i) P := by
  have h1 := aemeasurable_subAislePickTimeSum h i
  have h2 := (aemeasurable_furthestPickLoc h i).const_mul (2 * l / v)
  have h3 := aemeasurable_ite_lt_furthestAisle
    (fun j ↦ aemeasurable_subAisleCount h j) i (2 * w_a / v)
  exact (h1.add h2).add h3

/-- Under `IsOrderArrivalProcess` on `Fin k`, `singleBlockTotalTime` is `P`-a.e. measurable. -/
theorem aemeasurable_singleBlockTotalTime [MeasurableSpace (Fin k)]
    [MeasurableSingletonClass (Fin k)] {lam l w_a v : ℝ} {S : StoragePolicy (Fin k)}
    {μP : Measure ℝ} {M : Ω → ℕ} {aisle : ℕ → Ω → Fin k} {depth pickTime : ℕ → Ω → ℝ}
    {P : Measure Ω} (h : IsOrderArrivalProcess lam S μP M aisle depth pickTime P) :
    AEMeasurable (singleBlockTotalTime l w_a v M aisle depth pickTime) P := by
  have heq : singleBlockTotalTime l w_a v M aisle depth pickTime =
      fun ω ↦ ∑ i : Fin k, singleBlockAisleTime l w_a v M aisle depth pickTime i ω := by
    ext ω; exact singleBlockTotalTime_eq_sum l w_a v M aisle depth pickTime ω
  rw [heq]
  exact aemeasurable_finset_sum_real Finset.univ fun i _ ↦ aemeasurable_singleBlockAisleTime h i

/-- Under `IsOrderArrivalProcess` on `Fin k` with `0 ≤ l`, `0 ≤ w_a`, and `0 ≤ v`,
`singleBlockAisleTime` is `P`-a.e. nonnegative. -/
theorem ae_singleBlockAisleTime_nonneg [MeasurableSpace (Fin k)]
    {lam l w_a v : ℝ} {S : StoragePolicy (Fin k)} {μP : Measure ℝ}
    {M : Ω → ℕ} {aisle : ℕ → Ω → Fin k} {depth pickTime : ℕ → Ω → ℝ} {P : Measure Ω}
    (h : IsOrderArrivalProcess lam S μP M aisle depth pickTime P)
    (hl : 0 ≤ l) (hw : 0 ≤ w_a) (hv : 0 ≤ v) (i : Fin k) :
    0 ≤ᵐ[P] singleBlockAisleTime l w_a v M aisle depth pickTime i := by
  filter_upwards [ae_forall_pickTime_nonneg h] with ω hω
  exact singleBlockAisleTime_nonneg (fun m _ ↦ hω m) hl hw hv i

/-- Under `IsOrderArrivalProcess` on `Fin k` with `0 ≤ l`, `0 ≤ w_a`, and `0 ≤ v`,
`singleBlockTotalTime` is `P`-a.e. nonnegative. -/
theorem ae_singleBlockTotalTime_nonneg [MeasurableSpace (Fin k)]
    {lam l w_a v : ℝ} {S : StoragePolicy (Fin k)} {μP : Measure ℝ}
    {M : Ω → ℕ} {aisle : ℕ → Ω → Fin k} {depth pickTime : ℕ → Ω → ℝ} {P : Measure Ω}
    (h : IsOrderArrivalProcess lam S μP M aisle depth pickTime P)
    (hl : 0 ≤ l) (hw : 0 ≤ w_a) (hv : 0 ≤ v) :
    0 ≤ᵐ[P] singleBlockTotalTime l w_a v M aisle depth pickTime := by
  filter_upwards [ae_forall_pickTime_nonneg h] with ω hω
  change 0 ≤ singleBlockTotalTime l w_a v M aisle depth pickTime ω
  rw [singleBlockTotalTime_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ singleBlockAisleTime_nonneg (fun m _ ↦ hω m) hl hw hv i

/-- Under `IsOrderArrivalProcess` on `Fin k × Fin 2`, `twoBlockAisleCount` is `P`-a.e.
measurable. -/
theorem aemeasurable_twoBlockAisleCount [MeasurableSpace (Fin k × Fin 2)]
    [MeasurableSingletonClass (Fin k × Fin 2)] {lam : ℝ} {S : StoragePolicy (Fin k × Fin 2)}
    {μP : Measure ℝ} {M : Ω → ℕ} {subAisle : ℕ → Ω → Fin k × Fin 2}
    {depth pickTime : ℕ → Ω → ℝ} {P : Measure Ω}
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (i : Fin k) :
    AEMeasurable (twoBlockAisleCount M subAisle i) P :=
  (aemeasurable_subAisleCount h (i, 0)).add (aemeasurable_subAisleCount h (i, 1))

/-- Under `IsOrderArrivalProcess` on `Fin k × Fin 2`, `twoBlockAisleTime` is `P`-a.e.
measurable. -/
theorem aemeasurable_twoBlockAisleTime [MeasurableSpace (Fin k × Fin 2)]
    [MeasurableSingletonClass (Fin k × Fin 2)] {lam l w_a v : ℝ}
    {S : StoragePolicy (Fin k × Fin 2)} {μP : Measure ℝ} {M : Ω → ℕ}
    {subAisle : ℕ → Ω → Fin k × Fin 2} {depth pickTime : ℕ → Ω → ℝ} {P : Measure Ω}
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (i : Fin k) :
    AEMeasurable (twoBlockAisleTime l w_a v M subAisle depth pickTime i) P := by
  have hp0 := aemeasurable_subAislePickTimeSum h (i, 0)
  have hp1 := aemeasurable_subAislePickTimeSum h (i, 1)
  have hd0 := aemeasurable_furthestPickLoc h (i, 0)
  have hd1 := aemeasurable_furthestPickLoc h (i, 1)
  have h3 := aemeasurable_ite_lt_furthestAisle
    (fun j ↦ aemeasurable_twoBlockAisleCount h j) i (2 * w_a / v)
  exact ((hp0.add hp1).add ((hd0.add hd1).const_mul (l / v))).add h3

/-- Under `IsOrderArrivalProcess` on `Fin k × Fin 2`, `twoBlockTotalTime` is `P`-a.e.
measurable. -/
theorem aemeasurable_twoBlockTotalTime [MeasurableSpace (Fin k × Fin 2)]
    [MeasurableSingletonClass (Fin k × Fin 2)] {lam l w_a v : ℝ}
    {S : StoragePolicy (Fin k × Fin 2)} {μP : Measure ℝ} {M : Ω → ℕ}
    {subAisle : ℕ → Ω → Fin k × Fin 2} {depth pickTime : ℕ → Ω → ℝ} {P : Measure Ω}
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) :
    AEMeasurable (twoBlockTotalTime l w_a v M subAisle depth pickTime) P := by
  have heq : twoBlockTotalTime l w_a v M subAisle depth pickTime =
      fun ω ↦ ∑ i : Fin k, twoBlockAisleTime l w_a v M subAisle depth pickTime i ω := by
    ext ω; exact twoBlockTotalTime_eq_sum l w_a v M subAisle depth pickTime ω
  rw [heq]
  exact aemeasurable_finset_sum_real Finset.univ fun i _ ↦ aemeasurable_twoBlockAisleTime h i

/-- Under `IsOrderArrivalProcess` on `Fin k × Fin 2` with `0 ≤ l`, `0 ≤ w_a`, and `0 ≤ v`,
`twoBlockAisleTime` is `P`-a.e. nonnegative. -/
theorem ae_twoBlockAisleTime_nonneg [MeasurableSpace (Fin k × Fin 2)]
    {lam l w_a v : ℝ} {S : StoragePolicy (Fin k × Fin 2)} {μP : Measure ℝ}
    {M : Ω → ℕ} {subAisle : ℕ → Ω → Fin k × Fin 2} {depth pickTime : ℕ → Ω → ℝ} {P : Measure Ω}
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (hl : 0 ≤ l) (hw : 0 ≤ w_a) (hv : 0 ≤ v) (i : Fin k) :
    0 ≤ᵐ[P] twoBlockAisleTime l w_a v M subAisle depth pickTime i := by
  filter_upwards [ae_forall_pickTime_nonneg h] with ω hω
  exact twoBlockAisleTime_nonneg (fun m _ ↦ hω m) hl hw hv i

/-- Under `IsOrderArrivalProcess` on `Fin k × Fin 2` with `0 ≤ l`, `0 ≤ w_a`, and `0 ≤ v`,
`twoBlockTotalTime` is `P`-a.e. nonnegative. -/
theorem ae_twoBlockTotalTime_nonneg [MeasurableSpace (Fin k × Fin 2)]
    {lam l w_a v : ℝ} {S : StoragePolicy (Fin k × Fin 2)} {μP : Measure ℝ}
    {M : Ω → ℕ} {subAisle : ℕ → Ω → Fin k × Fin 2} {depth pickTime : ℕ → Ω → ℝ} {P : Measure Ω}
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (hl : 0 ≤ l) (hw : 0 ≤ w_a) (hv : 0 ≤ v) :
    0 ≤ᵐ[P] twoBlockTotalTime l w_a v M subAisle depth pickTime := by
  filter_upwards [ae_forall_pickTime_nonneg h] with ω hω
  change 0 ≤ twoBlockTotalTime l w_a v M subAisle depth pickTime ω
  rw [twoBlockTotalTime_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ twoBlockAisleTime_nonneg (fun m _ ↦ hω m) hl hw hv i

end RoutingMeasurabilityAndNonneg

end MeasurabilityAndNonneg

end SubAisleVariables

end Papers.arxiv_2207_12695
