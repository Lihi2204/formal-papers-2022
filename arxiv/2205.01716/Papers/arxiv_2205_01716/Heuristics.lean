module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Friederich, Matthew Graham, Anirban
   Ghosh, Brian Hicks, Ronald Shevchenko, "Experiments with Unit Disk Cover Algorithms for
   Covering Massive Pointsets", arXiv:2205.01716, https://arxiv.org/abs/2205.01716. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01716.Defs
public import Papers.arxiv_2205_01716.Approximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heuristics 1 and 2: `FastCover+` and `FastCover++`

Formalizes Heuristic 1 (`FastCover+`, Algorithm 7, `main.tex:449-475, 489-529`) and Heuristic 2
(`FastCover++`, Algorithm 8, `main.tex:477-487, 532-599`) from Friederich, Graham, Ghosh, Hicks,
and Shevchenko (`arXiv:2205.01716`), including geometric soundness of the inner-square coordinate
pre-checks (`\alpha(i, j)` and `d = 1 - \sqrt{2}/2`), bounding-box coalescing (diagonal `\le 2`),
monotonic cover-size bounds, `7`-approximation preservation, and strict improvement witnesses.

## Main definitions

- `innerSquareMargin`, `innerSquareInterior`: the inner square $\alpha(i, j)$ at margin
  $d = 1 - \sqrt{2}/2$ inside $\sigma(i, j)$ (`main.tex:453-459`, Fig. 5).
- `fastCoverPlusCells`, `fastCoverPlus`: Algorithm 7 (`FastCover+`, `main.tex:489-529`).
- `BoundingBox`, `BoundingBox.singleton`, `BoundingBox.insert`, `BoundingBox.union`,
  `BoundingBox.center`, `BoundingBox.diagLen`: axis-parallel bounding boxes (`main.tex:479-486`).
- `adjacentCells`, `fastCoverPPPhase1`, `fastCoverPPCoalesceStep`, `fastCoverPlusPlus`:
  Algorithm 8 (`FastCover++`, `main.tex:545-599`).

## Main results

- `mem_gridDisk_east_imp`, `mem_gridDisk_west_imp`, `mem_gridDisk_north_imp`,
  `mem_gridDisk_south_imp`, `notMem_cardinal_gridDisks_of_mem_innerSquareInterior`: soundness of
  the four coordinate filters in Heuristic 1 (`main.tex:453-460`).
- `fastCoverPlus_card_le_fastCover`, `fastCoverPlus_seven_approx`,
  `fastCoverPlus_strictly_improves_witness`: validity, `7`-approximation, and strict improvement
  of `FastCover+`.
- `BoundingBox.mem_closedBall_center_of_diagLen_le_two`: a bounding box of diagonal `\le 2` is
  covered by the unit disk at its center (`main.tex:486`, Fig. 6).
- `fastCoverPlusPlus_card_le_fastCoverPlus`, `fastCoverPlusPlus_seven_approx`,
  `fastCoverPlusPlus_strictly_improves_witness`: validity, monotonicity, `7`-approximation, and
  strict improvement of `FastCover++`.
- `adjacentCells_length`: each grid-disk has exactly `8` adjacent cells (`main.tex:540`).
-/

public section

namespace Papers.arxiv_2205_01716

private lemma sqrt_two_sq' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma sqrt_two_pos' : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

private lemma inv_sqrt_two_eq : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
  have hs := sqrt_two_pos'
  field_simp [ne_of_gt hs]
  linarith [sqrt_two_sq']

private lemma one_lt_sqrt_two' : (1 : ℝ) < Real.sqrt 2 := by
  nlinarith [sqrt_two_sq', sqrt_two_pos']

/-! ### Heuristic 1: Inner Square $\alpha(i, j)$ and `FastCover+` (`main.tex:449-529`) -/

/-- Margin $d = 1 - \sqrt{2}/2$ between the inner square $\alpha(i, j)$ and the boundary of
cell $\sigma(i, j)$ (`main.tex:455`). -/
noncomputable def innerSquareMargin : ℝ :=
  1 - Real.sqrt 2 / 2

/-- Open interior of the axis-parallel square $\alpha(i, j) \subset \sigma(i, j)$ tangent to the
four cardinal neighboring grid-disks $N, S, E, W$ (`main.tex:453-459`, Fig. 5). -/
def innerSquareInterior (c : ℤ × ℤ) : Set Point2 :=
  {p | Real.sqrt 2 * ((c.1 : ℝ) - 1 / 2) + 1 < p 0 ∧
       p 0 < Real.sqrt 2 * ((c.1 : ℝ) + 3 / 2) - 1 ∧
       Real.sqrt 2 * ((c.2 : ℝ) - 1 / 2) + 1 < p 1 ∧
       p 1 < Real.sqrt 2 * ((c.2 : ℝ) + 3 / 2) - 1}

/-- The right boundary formula $\sqrt{2}(i + 1) - d = \sqrt{2}(i + 1.5) - 1$ (`main.tex:457`). -/
theorem innerSquare_right_boundary (i : ℤ) :
    Real.sqrt 2 * ((i : ℝ) + 1) - innerSquareMargin = Real.sqrt 2 * ((i : ℝ) + 3 / 2) - 1 := by
  dsimp only [innerSquareMargin]
  ring

/-- The left boundary formula $\sqrt{2} i + d = \sqrt{2}(i - 0.5) + 1$ (`main.tex:459`). -/
theorem innerSquare_left_boundary (i : ℤ) :
    Real.sqrt 2 * (i : ℝ) + innerSquareMargin = Real.sqrt 2 * ((i : ℝ) - 1 / 2) + 1 := by
  dsimp only [innerSquareMargin]
  ring

/-- Soundness of the East coordinate filter (`main.tex:457`): any point in $E = D(i + 1, j)$
satisfies $p_x \ge \sqrt{2}(i + 1.5) - 1$. -/
theorem mem_gridDisk_east_imp (c : ℤ × ℤ) {p : Point2} (hp : p ∈ gridDisk (c.1 + 1, c.2)) :
    Real.sqrt 2 * ((c.1 : ℝ) + 3 / 2) - 1 ≤ p 0 := by
  rw [mem_gridDisk_iff, mem_unitDisk_iff_coords, gridDiskCenter_zero, inv_sqrt_two_eq] at hp
  push_cast at hp
  have hdx : (p 0 - (Real.sqrt 2 * ((c.1 : ℝ) + 1) + Real.sqrt 2 / 2)) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (p 1 - gridDiskCenter (c.1 + 1, c.2) 1)]
  nlinarith

/-- Soundness of the West coordinate filter (`main.tex:459`): any point in $W = D(i - 1, j)$
satisfies $p_x \le \sqrt{2}(i - 0.5) + 1$. -/
theorem mem_gridDisk_west_imp (c : ℤ × ℤ) {p : Point2} (hp : p ∈ gridDisk (c.1 - 1, c.2)) :
    p 0 ≤ Real.sqrt 2 * ((c.1 : ℝ) - 1 / 2) + 1 := by
  rw [mem_gridDisk_iff, mem_unitDisk_iff_coords, gridDiskCenter_zero, inv_sqrt_two_eq] at hp
  push_cast at hp
  have hdx : (p 0 - (Real.sqrt 2 * ((c.1 : ℝ) - 1) + Real.sqrt 2 / 2)) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (p 1 - gridDiskCenter (c.1 - 1, c.2) 1)]
  nlinarith

/-- Soundness of the North coordinate filter (`main.tex:459`): any point in $N = D(i, j + 1)$
satisfies $p_y \ge \sqrt{2}(j + 1.5) - 1$. -/
theorem mem_gridDisk_north_imp (c : ℤ × ℤ) {p : Point2} (hp : p ∈ gridDisk (c.1, c.2 + 1)) :
    Real.sqrt 2 * ((c.2 : ℝ) + 3 / 2) - 1 ≤ p 1 := by
  rw [mem_gridDisk_iff, mem_unitDisk_iff_coords, gridDiskCenter_one, inv_sqrt_two_eq] at hp
  push_cast at hp
  have hdy : (p 1 - (Real.sqrt 2 * ((c.2 : ℝ) + 1) + Real.sqrt 2 / 2)) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (p 0 - gridDiskCenter (c.1, c.2 + 1) 0)]
  nlinarith

/-- Soundness of the South coordinate filter (`main.tex:459`): any point in $S = D(i, j - 1)$
satisfies $p_y \le \sqrt{2}(j - 0.5) + 1$. -/
theorem mem_gridDisk_south_imp (c : ℤ × ℤ) {p : Point2} (hp : p ∈ gridDisk (c.1, c.2 - 1)) :
    p 1 ≤ Real.sqrt 2 * ((c.2 : ℝ) - 1 / 2) + 1 := by
  rw [mem_gridDisk_iff, mem_unitDisk_iff_coords, gridDiskCenter_one, inv_sqrt_two_eq] at hp
  push_cast at hp
  have hdy : (p 1 - (Real.sqrt 2 * ((c.2 : ℝ) - 1) + Real.sqrt 2 / 2)) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (p 0 - gridDiskCenter (c.1, c.2 - 1) 0)]
  nlinarith

/-- Interior exclusion (`main.tex:453`, Fig. 5): any point in the open interior of $\alpha(i, j)$
lies outside all four cardinal neighboring grid-disks $E, W, N, S$. -/
theorem notMem_cardinal_gridDisks_of_mem_innerSquareInterior (c : ℤ × ℤ) {p : Point2}
    (hp : p ∈ innerSquareInterior c) :
    p ∉ gridDisk (c.1 + 1, c.2) ∧
    p ∉ gridDisk (c.1 - 1, c.2) ∧
    p ∉ gridDisk (c.1, c.2 + 1) ∧
    p ∉ gridDisk (c.1, c.2 - 1) := by
  rcases hp with ⟨hx1, hx2, hy1, hy2⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · linarith [mem_gridDisk_east_imp c h]
  · linarith [mem_gridDisk_west_imp c h]
  · linarith [mem_gridDisk_north_imp c h]
  · linarith [mem_gridDisk_south_imp c h]

/-- The cell center lies in `innerSquareInterior c`, witnessing that the interior is nonempty. -/
theorem gridDiskCenter_mem_innerSquareInterior (c : ℤ × ℤ) :
    gridDiskCenter c ∈ innerSquareInterior c := by
  simp only [innerSquareInterior, Set.mem_ofPred_eq, gridDiskCenter_zero, gridDiskCenter_one,
    inv_sqrt_two_eq]
  have hs := one_lt_sqrt_two'
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Cell assignment performed by Algorithms 7 and 8 (`FastCover+` and `FastCover++`,
`main.tex:499-525`, `main.tex:556-583`) when processing point `p` against currently placed
grid-disk cells `H`. Returns `(assignedCell, newlyInserted)`. -/
noncomputable def heuristic1Assign (H : Finset (ℤ × ℤ)) (p : Point2) : (ℤ × ℤ) × Bool := by
  classical
  let c := gridCell p
  exact
    if c ∈ H then (c, false)
    else if Real.sqrt 2 * ((c.1 : ℝ) + 3 / 2) - 1 ≤ p 0 ∧
        (c.1 + 1, c.2) ∈ H ∧ p ∈ gridDisk (c.1 + 1, c.2) then
      ((c.1 + 1, c.2), false)
    else if p 0 ≤ Real.sqrt 2 * ((c.1 : ℝ) - 1 / 2) + 1 ∧
        (c.1 - 1, c.2) ∈ H ∧ p ∈ gridDisk (c.1 - 1, c.2) then
      ((c.1 - 1, c.2), false)
    else if Real.sqrt 2 * ((c.2 : ℝ) + 3 / 2) - 1 ≤ p 1 ∧
        (c.1, c.2 + 1) ∈ H ∧ p ∈ gridDisk (c.1, c.2 + 1) then
      ((c.1, c.2 + 1), false)
    else if p 1 ≤ Real.sqrt 2 * ((c.2 : ℝ) - 1 / 2) + 1 ∧
        (c.1, c.2 - 1) ∈ H ∧ p ∈ gridDisk (c.1, c.2 - 1) then
      ((c.1, c.2 - 1), false)
    else (c, true)

/-- Soundness specification of `heuristic1Assign`: the assigned cell's grid-disk covers `p`,
a `true` flag indicates `gridCell p ∉ H`, and a `false` flag indicates reuse of a cell in `H`. -/
theorem heuristic1Assign_spec (H : Finset (ℤ × ℤ)) (p : Point2) :
    let res := heuristic1Assign H p
    p ∈ gridDisk res.1 ∧
    (res.2 = true → res.1 = gridCell p ∧ res.1 ∉ H) ∧
    (res.2 = false → res.1 ∈ H) := by
  classical
  dsimp only [heuristic1Assign]
  split_ifs with h0 hE hW hN hS
  · exact ⟨mem_gridDisk_gridCell p, fun h ↦ False.elim h, fun _ ↦ h0⟩
  · exact ⟨hE.2.2, fun h ↦ False.elim h, fun _ ↦ hE.2.1⟩
  · exact ⟨hW.2.2, fun h ↦ False.elim h, fun _ ↦ hW.2.1⟩
  · exact ⟨hN.2.2, fun h ↦ False.elim h, fun _ ↦ hN.2.1⟩
  · exact ⟨hS.2.2, fun h ↦ False.elim h, fun _ ↦ hS.2.1⟩
  · exact ⟨mem_gridDisk_gridCell p, fun _ ↦ ⟨rfl, h0⟩, fun h ↦ False.elim h⟩

/-- When `gridCell p ∈ H`, `heuristic1Assign H p` returns `(gridCell p, false)`. -/
theorem heuristic1Assign_of_mem {H : Finset (ℤ × ℤ)} {p : Point2} (hc : gridCell p ∈ H) :
    heuristic1Assign H p = (gridCell p, false) := by
  classical
  dsimp only [heuristic1Assign]
  simp [hc]

/-- When `gridCell p ∉ H`, `heuristic1Assign H p` selects the first matching guarded cardinal
neighbor in `[E, W, N, S]` via `List.find?`, or returns `(gridCell p, true)`. -/
theorem heuristic1Assign_of_notMem {H : Finset (ℤ × ℤ)} {p : Point2} (hc : gridCell p ∉ H)
    (pred : (ℤ × ℤ) → Bool) (hpred : ∀ d, pred d = true ↔ d ∈ H ∧ p ∈ gridDisk d) :
    let c := gridCell p
    let branches : List ((ℤ × ℤ) × Bool) :=
      [ ((c.1 + 1, c.2), decide (Real.sqrt 2 * ((c.1 : ℝ) + 3 / 2) - 1 ≤ p 0)),
        ((c.1 - 1, c.2), decide (p 0 ≤ Real.sqrt 2 * ((c.1 : ℝ) - 1 / 2) + 1)),
        ((c.1, c.2 + 1), decide (Real.sqrt 2 * ((c.2 : ℝ) + 3 / 2) - 1 ≤ p 1)),
        ((c.1, c.2 - 1), decide (p 1 ≤ Real.sqrt 2 * ((c.2 : ℝ) - 1 / 2) + 1)) ]
    heuristic1Assign H p =
      match branches.find? (fun x ↦ x.2 && pred x.1) with
      | some (d, _) => (d, false)
      | none => (c, true) := by
  classical
  dsimp only [heuristic1Assign]
  simp only [hc, ↓reduceIte]
  split_ifs with hE hW hN hS
  · rw [List.find?_cons_of_pos
      (by simp only [Bool.and_eq_true, decide_eq_true_eq, hpred]; exact hE)]
  · rw [List.find?_cons_of_neg
        (by simp only [Bool.and_eq_true, decide_eq_true_eq, hpred]; exact hE),
      List.find?_cons_of_pos
        (by simp only [Bool.and_eq_true, decide_eq_true_eq, hpred]; exact hW)]
  · rw [List.find?_cons_of_neg
        (by simp only [Bool.and_eq_true, decide_eq_true_eq, hpred]; exact hE),
      List.find?_cons_of_neg
        (by simp only [Bool.and_eq_true, decide_eq_true_eq, hpred]; exact hW),
      List.find?_cons_of_pos
        (by simp only [Bool.and_eq_true, decide_eq_true_eq, hpred]; exact hN)]
  · rw [List.find?_cons_of_neg
        (by simp only [Bool.and_eq_true, decide_eq_true_eq, hpred]; exact hE),
      List.find?_cons_of_neg
        (by simp only [Bool.and_eq_true, decide_eq_true_eq, hpred]; exact hW),
      List.find?_cons_of_neg
        (by simp only [Bool.and_eq_true, decide_eq_true_eq, hpred]; exact hN),
      List.find?_cons_of_pos
        (by simp only [Bool.and_eq_true, decide_eq_true_eq, hpred]; exact hS)]
  · rw [List.find?_cons_of_neg
        (by simp only [Bool.and_eq_true, decide_eq_true_eq, hpred]; exact hE),
      List.find?_cons_of_neg
        (by simp only [Bool.and_eq_true, decide_eq_true_eq, hpred]; exact hW),
      List.find?_cons_of_neg
        (by simp only [Bool.and_eq_true, decide_eq_true_eq, hpred]; exact hN),
      List.find?_cons_of_neg
        (by simp only [Bool.and_eq_true, decide_eq_true_eq, hpred]; exact hS),
      List.find?_nil]

/-- The set of grid-disk cells placed by Algorithm 7 (`FastCover+`, `main.tex:489-529`). -/
noncomputable def fastCoverPlusCells (P : List Point2) : Finset (ℤ × ℤ) :=
  P.foldl (fun H p ↦
    let res := heuristic1Assign H p
    if res.2 then insert res.1 H else H) ∅

/-- The set of unit disk centers placed by Algorithm 7 (`FastCover+`, `main.tex:489-529`). -/
noncomputable def fastCoverPlus (P : List Point2) : Finset Point2 := by
  classical
  exact (fastCoverPlusCells P).image gridDiskCenter

/-- `FastCover+` places the grid-disks centered at `fastCoverPlusCells P`. -/
theorem fastCoverPlus_eq_image (P : List Point2) :
    fastCoverPlus P = (fastCoverPlusCells P).image gridDiskCenter := by
  classical
  rfl

private lemma fastCoverPlusCells_foldl_inv (P : List Point2) (H0 : Finset (ℤ × ℤ)) :
    let Hf := P.foldl (fun H p ↦
      let res := heuristic1Assign H p
      if res.2 then insert res.1 H else H) H0
    H0 ⊆ Hf ∧
    Hf ⊆ H0 ∪ fastCoverCells P.toFinset ∧
    ∀ p ∈ P, ∃ c ∈ Hf, p ∈ gridDisk c := by
  induction P generalizing H0 with
  | nil =>
    simp
  | cons p ps ih =>
    simp only [List.foldl_cons]
    let res := heuristic1Assign H0 p
    let H1 := if res.2 then insert res.1 H0 else H0
    have hsp := heuristic1Assign_spec H0 p
    have hH0_H1 : H0 ⊆ H1 := by
      dsimp only [H1]
      split_ifs
      · exact Finset.subset_insert _ _
      · exact Finset.Subset.rfl
    have hH1_sub : H1 ⊆ insert (gridCell p) H0 := by
      dsimp only [H1]
      split_ifs with hnew
      · rw [(hsp.2.1 hnew).1]
      · exact Finset.subset_insert _ _
    have hp_cov : ∃ c ∈ H1, p ∈ gridDisk c := by
      refine ⟨res.1, ?_, hsp.1⟩
      dsimp only [H1]
      split_ifs with hnew
      · exact Finset.mem_insert_self _ _
      · exact hsp.2.2 (Bool.eq_false_iff.mpr hnew)
    have hrec := ih H1
    refine ⟨hH0_H1.trans hrec.1, ?_, ?_⟩
    · intro c hc
      have hc1 := hrec.2.1 hc
      rw [Finset.mem_union] at hc1
      rw [List.toFinset_cons, fastCoverCells_insert, Finset.mem_union, Finset.mem_insert]
      rcases hc1 with hcH1 | hcps
      · rcases Finset.mem_insert.mp (hH1_sub hcH1) with rfl | hcH0
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hcH0
      · exact Or.inr (Or.inr hcps)
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hqps
      · obtain ⟨c, hcH1, hpc⟩ := hp_cov
        exact ⟨c, hrec.1 hcH1, hpc⟩
      · exact hrec.2.2 q hqps

/-- Every grid cell placed by `FastCover+` is also placed by `FastCover`. -/
theorem fastCoverPlusCells_subset_fastCoverCells (P : List Point2) :
    fastCoverPlusCells P ⊆ fastCoverCells P.toFinset := by
  have h := (fastCoverPlusCells_foldl_inv P ∅).2.1
  simpa [fastCoverPlusCells] using h

/-- `FastCover+` always produces a valid unit disk cover of `P` (`main.tex:449-475`). -/
theorem isUnitDiskCover_fastCoverPlus (P : List Point2) :
    IsUnitDiskCover P.toFinset (fastCoverPlus P) := by
  classical
  rw [isUnitDiskCover_iff]
  intro p hp
  obtain ⟨c, hc, hpc⟩ := (fastCoverPlusCells_foldl_inv P ∅).2.2 p (List.mem_toFinset.mp hp)
  exact ⟨gridDiskCenter c, Finset.mem_image_of_mem _ hc, (mem_gridDisk_iff p c).mp hpc⟩

/-- The number of disks placed by `FastCover+` equals `(fastCoverPlusCells P).card`. -/
theorem fastCoverPlus_card_eq_cells_card (P : List Point2) :
    (fastCoverPlus P).card = (fastCoverPlusCells P).card := by
  classical
  rw [fastCoverPlus, Finset.card_image_of_injective _ gridDiskCenter_injective]

/-- `FastCover+` never places more disks than `FastCover`. -/
theorem fastCoverPlus_card_le_fastCover (P : List Point2) :
    (fastCoverPlus P).card ≤ (fastCover P.toFinset).card := by
  classical
  rw [fastCoverPlus, Finset.card_image_of_injective _ gridDiskCenter_injective,
    fastCover_card_eq_cells_card]
  exact Finset.card_le_card (fastCoverPlusCells_subset_fastCoverCells P)

/-- `FastCover+` is a valid `7`-approximation algorithm for UDC. -/
theorem fastCoverPlus_seven_approx (P : List Point2) :
    IsUnitDiskCover P.toFinset (fastCoverPlus P) ∧
    (fastCoverPlus P).card ≤ 7 * optUnitDiskCover P.toFinset :=
  ⟨isUnitDiskCover_fastCoverPlus P,
    (fastCoverPlus_card_le_fastCover P).trans (fastCover_seven_approx P.toFinset).2⟩

/-- Strict improvement witness for Heuristic 1: a concrete `2`-point input on which `FastCover+`
places `1` disk while `FastCover` places `2` disks. -/
theorem fastCoverPlus_strictly_improves_witness :
    let P : List Point2 := [mkPoint (1 / 2) (1 / 2), mkPoint (Real.sqrt 2) (1 / 2)]
    (fastCoverPlus P).card = 1 ∧ (fastCover P.toFinset).card = 2 := by
  classical
  intro P
  have hc1 : gridCell (mkPoint (1 / 2) (1 / 2)) = (0, 0) := by
    rw [gridCell_eq_iff]
    simp only [mkPoint_zero, mkPoint_one, Int.cast_zero, mul_zero, zero_add, mul_one]
    exact ⟨by norm_num, by linarith [one_lt_sqrt_two'], by norm_num, by linarith [one_lt_sqrt_two']⟩
  have hc2 : gridCell (mkPoint (Real.sqrt 2) (1 / 2)) = (1, 0) := by
    rw [gridCell_eq_iff]
    simp only [mkPoint_zero, mkPoint_one, Int.cast_one, Int.cast_zero, mul_zero, zero_add, mul_one]
    exact ⟨le_rfl, by linarith [sqrt_two_pos'], by norm_num, by linarith [one_lt_sqrt_two']⟩
  have hmemD : mkPoint (Real.sqrt 2) (1 / 2) ∈ gridDisk (0, 0) := by
    rw [mem_gridDisk_iff, mem_unitDisk_iff_coords, gridDiskCenter_zero, gridDiskCenter_one,
      inv_sqrt_two_eq]
    simp only [mkPoint_zero, mkPoint_one, Int.cast_zero, mul_zero, zero_add]
    nlinarith [sqrt_two_sq', one_lt_sqrt_two']
  have hwest : (mkPoint (Real.sqrt 2) (1 / 2)) 0 ≤ Real.sqrt 2 * ((1 : ℤ) - 1 / 2) + 1 := by
    simp only [mkPoint_zero, Int.cast_one]
    nlinarith [sqrt_two_sq', one_lt_sqrt_two']
  have hstep1 : heuristic1Assign ∅ (mkPoint (1 / 2) (1 / 2)) = ((0, 0), true) := by
    dsimp only [heuristic1Assign]
    rw [hc1]
    simp
  have hstep2 : heuristic1Assign {(0, 0)} (mkPoint (Real.sqrt 2) (1 / 2)) = ((0, 0), false) := by
    dsimp only [heuristic1Assign]
    rw [hc2]
    have hnot10 : ((1 : ℤ), (0 : ℤ)) ∉ ({(0, 0)} : Finset (ℤ × ℤ)) := by decide
    have hnot20 : ¬ (Real.sqrt 2 * ((1 : ℤ) + 3 / 2) - 1 ≤ (mkPoint (Real.sqrt 2) (1 / 2)) 0 ∧
        ((1 : ℤ) + 1, (0 : ℤ)) ∈ ({(0, 0)} : Finset (ℤ × ℤ)) ∧
        mkPoint (Real.sqrt 2) (1 / 2) ∈ gridDisk ((1 : ℤ) + 1, (0 : ℤ))) := by
      intro h
      exact absurd h.2.1 (by decide)
    have hWcond : (mkPoint (Real.sqrt 2) (1 / 2)) 0 ≤ Real.sqrt 2 * ((1 : ℤ) - 1 / 2) + 1 ∧
        ((1 : ℤ) - 1, (0 : ℤ)) ∈ ({(0, 0)} : Finset (ℤ × ℤ)) ∧
        mkPoint (Real.sqrt 2) (1 / 2) ∈ gridDisk ((1 : ℤ) - 1, (0 : ℤ)) := by
      have hsub00 : ((1 : ℤ) - 1, (0 : ℤ)) = (0, 0) := by decide
      refine ⟨hwest, ?_, ?_⟩
      · rw [hsub00]; decide
      · rw [hsub00]; exact hmemD
    simp only [hnot10, ↓reduceIte, hnot20, hWcond]
    decide
  have hcells : fastCoverPlusCells P = {(0, 0)} := by
    simp only [fastCoverPlusCells, P, List.foldl_cons, List.foldl_nil, hstep1, ↓reduceIte,
      Finset.insert_empty, hstep2, Bool.false_eq_true]
  have hfc_cells : fastCoverCells P.toFinset = {(0, 0), (1, 0)} := by
    simp only [P, List.toFinset_cons, List.toFinset_nil, Finset.insert_empty,
      fastCoverCells_insert, fastCoverCells_singleton, hc1, hc2]
  constructor
  · rw [fastCoverPlus, hcells, Finset.image_singleton, Finset.card_singleton]
  · rw [fastCover_card_eq_cells_card, hfc_cells]
    decide

/-! ### Heuristic 2: Bounding-Box Coalescing and `FastCover++` (`main.tex:477-599`) -/

/-- An axis-parallel bounding box `[minX, maxX] × [minY, maxY]` in $\mathbb{R}^2$
(`main.tex:479-486`). -/
@[ext]
structure BoundingBox where
  /-- Minimum $x$-coordinate. -/
  minX : ℝ
  /-- Maximum $x$-coordinate. -/
  maxX : ℝ
  /-- Minimum $y$-coordinate. -/
  minY : ℝ
  /-- Maximum $y$-coordinate. -/
  maxY : ℝ
  /-- Well-formedness in the $x$-coordinate. -/
  hX : minX ≤ maxX
  /-- Well-formedness in the $y$-coordinate. -/
  hY : minY ≤ maxY

/-- Membership of a point `p ∈ ℝ²` in an axis-parallel `BoundingBox`. -/
def BoundingBox.mem (B : BoundingBox) (p : Point2) : Prop :=
  B.minX ≤ p 0 ∧ p 0 ≤ B.maxX ∧ B.minY ≤ p 1 ∧ p 1 ≤ B.maxY

/-- Singleton bounding box initialized from a single point `p` (`main.tex:581`). -/
def BoundingBox.singleton (p : Point2) : BoundingBox where
  minX := p 0
  maxX := p 0
  minY := p 1
  maxY := p 1
  hX := le_rfl
  hY := le_rfl

/-- Constant-time update of a bounding box `B` to include point `p` (`main.tex:481`). -/
def BoundingBox.insert (p : Point2) (B : BoundingBox) : BoundingBox where
  minX := min B.minX (p 0)
  maxX := max B.maxX (p 0)
  minY := min B.minY (p 1)
  maxY := max B.maxY (p 1)
  hX := (min_le_left _ _).trans (B.hX.trans (le_max_left _ _))
  hY := (min_le_left _ _).trans (B.hY.trans (le_max_left _ _))

/-- Constant-time bounding-box union of `B₁` and `B₂` (`main.tex:483`). -/
def BoundingBox.union (B₁ B₂ : BoundingBox) : BoundingBox where
  minX := min B₁.minX B₂.minX
  maxX := max B₁.maxX B₂.maxX
  minY := min B₁.minY B₂.minY
  maxY := max B₁.maxY B₂.maxY
  hX := (min_le_left _ _).trans (B₁.hX.trans (le_max_left _ _))
  hY := (min_le_left _ _).trans (B₁.hY.trans (le_max_left _ _))

/-- Midpoint center of a bounding box (`main.tex:486`, Fig. 6). -/
noncomputable def BoundingBox.center (B : BoundingBox) : Point2 :=
  mkPoint ((B.minX + B.maxX) / 2) ((B.minY + B.maxY) / 2)

/-- Diagonal length of a bounding box (`main.tex:486`, Fig. 6). -/
noncomputable def BoundingBox.diagLen (B : BoundingBox) : ℝ :=
  Real.sqrt ((B.maxX - B.minX) ^ 2 + (B.maxY - B.minY) ^ 2)

/-- A point lies in its own singleton bounding box. -/
theorem BoundingBox.mem_singleton_self (p : Point2) : (BoundingBox.singleton p).mem p :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

/-- `BoundingBox.insert p B` contains `p`. -/
theorem BoundingBox.mem_insert_self (p : Point2) (B : BoundingBox) : (B.insert p).mem p :=
  ⟨min_le_right _ _, le_max_right _ _, min_le_right _ _, le_max_right _ _⟩

/-- `BoundingBox.insert p B` contains every point previously in `B`. -/
theorem BoundingBox.mem_insert_of_mem {p q : Point2} {B : BoundingBox} (hq : B.mem q) :
    (B.insert p).mem q :=
  ⟨(min_le_left _ _).trans hq.1, hq.2.1.trans (le_max_left _ _),
    (min_le_left _ _).trans hq.2.2.1, hq.2.2.2.trans (le_max_left _ _)⟩

/-- `BoundingBox.union B₁ B₂` contains every point of `B₁`. -/
theorem BoundingBox.mem_union_left {B₁ B₂ : BoundingBox} {p : Point2} (hp : B₁.mem p) :
    (B₁.union B₂).mem p :=
  ⟨(min_le_left _ _).trans hp.1, hp.2.1.trans (le_max_left _ _),
    (min_le_left _ _).trans hp.2.2.1, hp.2.2.2.trans (le_max_left _ _)⟩

/-- `BoundingBox.union B₁ B₂` contains every point of `B₂`. -/
theorem BoundingBox.mem_union_right {B₁ B₂ : BoundingBox} {p : Point2} (hp : B₂.mem p) :
    (B₁.union B₂).mem p :=
  ⟨(min_le_right _ _).trans hp.1, hp.2.1.trans (le_max_right _ _),
    (min_le_right _ _).trans hp.2.2.1, hp.2.2.2.trans (le_max_right _ _)⟩

/-- **Bounding-Box Coalescing Covering Lemma (`main.tex:486`, Fig. 6)**: if the diagonal length of
an axis-parallel bounding box `B` is at most `2`, then the unit disk centered at `B.center`
covers every point in `B`. -/
theorem BoundingBox.mem_closedBall_center_of_diagLen_le_two (B : BoundingBox)
    (hdiag : B.diagLen ≤ 2) {p : Point2} (hp : B.mem p) :
    p ∈ Metric.closedBall B.center 1 := by
  rw [mem_unitDisk_iff_coords, BoundingBox.center, mkPoint_zero, mkPoint_one]
  have hnonneg : 0 ≤ (B.maxX - B.minX) ^ 2 + (B.maxY - B.minY) ^ 2 := by positivity
  have hsq_le : (B.maxX - B.minX) ^ 2 + (B.maxY - B.minY) ^ 2 ≤ 4 := by
    have hsq : B.diagLen ^ 2 ≤ 4 := by
      have h0 : 0 ≤ B.diagLen := Real.sqrt_nonneg _
      nlinarith
    rwa [BoundingBox.diagLen, Real.sq_sqrt hnonneg] at hsq
  rcases hp with ⟨hx1, hx2, hy1, hy2⟩
  have hdx : (p 0 - (B.minX + B.maxX) / 2) ^ 2 ≤ ((B.maxX - B.minX) / 2) ^ 2 := by
    nlinarith
  have hdy : (p 1 - (B.minY + B.maxY) / 2) ^ 2 ≤ ((B.maxY - B.minY) / 2) ^ 2 := by
    nlinarith
  nlinarith

/-- Corollary for merging two bounding boxes (`main.tex:486`): if `(B₁.union B₂).diagLen ≤ 2`,
the unit disk centered at `(B₁.union B₂).center` covers all points in `B₁` and `B₂`. -/
theorem BoundingBox.union_covers_of_diagLen_le_two (B₁ B₂ : BoundingBox)
    (hdiag : (B₁.union B₂).diagLen ≤ 2) {p : Point2} (hp : B₁.mem p ∨ B₂.mem p) :
    p ∈ Metric.closedBall (B₁.union B₂).center 1 := by
  refine BoundingBox.mem_closedBall_center_of_diagLen_le_two (B₁.union B₂) hdiag ?_
  rcases hp with h1 | h2
  · exact BoundingBox.mem_union_left h1
  · exact BoundingBox.mem_union_right h2

/-- The `8` adjacent grid cells `(k, ℓ) ≠ (i, j)` satisfying `|i - k| ≤ 1` and `|j - ℓ| ≤ 1`
(`main.tex:477, 540, 587`). -/
def adjacentCells (c : ℤ × ℤ) : List (ℤ × ℤ) :=
  [ (c.1 + 1, c.2), (c.1 - 1, c.2), (c.1, c.2 + 1), (c.1, c.2 - 1),
    (c.1 + 1, c.2 + 1), (c.1 + 1, c.2 - 1), (c.1 - 1, c.2 + 1), (c.1 - 1, c.2 - 1) ]

/-- Every grid cell has exactly `8` adjacent cells (`main.tex:540`). -/
theorem adjacentCells_length (c : ℤ × ℤ) : (adjacentCells c).length = 8 := by rfl

/-- Exact characterization of `adjacentCells` (`main.tex:477, 587`). -/
theorem mem_adjacentCells_iff (c d : ℤ × ℤ) :
    d ∈ adjacentCells c ↔ d ≠ c ∧ |c.1 - d.1| ≤ 1 ∧ |c.2 - d.2| ≤ 1 := by
  rcases c with ⟨i, j⟩
  rcases d with ⟨k, l⟩
  simp only [adjacentCells, List.mem_cons, List.not_mem_nil, or_false, ne_eq, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    · refine ⟨by omega, ?_, ?_⟩ <;> simp
  · rintro ⟨hne, hx, hy⟩
    rw [abs_le] at hx hy
    have hkx : k = i - 1 ∨ k = i ∨ k = i + 1 := by omega
    have hly : l = j - 1 ∨ l = j ∨ l = j + 1 := by omega
    rcases hkx with rfl | rfl | rfl <;> rcases hly with rfl | rfl | rfl <;> omega

/-- Phase 1 state of Algorithm 8 (`FastCover++`, `main.tex:550-584`): active placed grid cells `H`
together with per-cell bounding boxes `boxOf`. -/
structure FastCoverPPPhase1State where
  /-- Set of placed grid-disk cells. -/
  cells : Finset (ℤ × ℤ)
  /-- Bounding box maintained for each placed grid cell. -/
  boxOf : ℤ × ℤ → Option BoundingBox

/-- Single point-processing step of Phase 1 of Algorithm 8 (`FastCover++`, `main.tex:553-584`). -/
noncomputable def fastCoverPPPhase1Step (st : FastCoverPPPhase1State) (p : Point2) :
    FastCoverPPPhase1State :=
  let res := heuristic1Assign st.cells p
  let c := res.1
  let newBox := match st.boxOf c with
    | none => BoundingBox.singleton p
    | some B => B.insert p
  let newCells := if res.2 then insert c st.cells else st.cells
  { cells := newCells, boxOf := Function.update st.boxOf c (some newBox) }

/-- Phase 1 of Algorithm 8 (`FastCover++`, `main.tex:550-584`). -/
noncomputable def fastCoverPPPhase1 (P : List Point2) : FastCoverPPPhase1State :=
  P.foldl fastCoverPPPhase1Step { cells := ∅, boxOf := fun _ ↦ none }

private lemma fastCoverPPPhase1_inv (P : List Point2) (st0 : FastCoverPPPhase1State)
    (hdom : ∀ c ∈ st0.cells, ∃ B, st0.boxOf c = some B)
    (hbox_sub : ∀ c B, st0.boxOf c = some B → c ∈ st0.cells) :
    let st := P.foldl fastCoverPPPhase1Step st0
    st.cells = P.foldl (fun H p ↦
      let res := heuristic1Assign H p
      if res.2 then insert res.1 H else H) st0.cells ∧
    (∀ c ∈ st.cells, ∃ B, st.boxOf c = some B) ∧
    (∀ c B0, st0.boxOf c = some B0 → ∃ Bf, st.boxOf c = some Bf ∧
      ∀ q, B0.mem q → Bf.mem q) ∧
    (∀ p ∈ P, ∃ c ∈ st.cells, p ∈ gridDisk c ∧ ∃ B, st.boxOf c = some B ∧ B.mem p) := by
  induction P generalizing st0 with
  | nil =>
    refine ⟨rfl, hdom, fun c B0 hB0 ↦ ⟨B0, hB0, fun _ h ↦ h⟩,
      fun _ hp ↦ absurd hp List.not_mem_nil⟩
  | cons p ps ih =>
    simp only [List.foldl_cons]
    let st1 := fastCoverPPPhase1Step st0 p
    let res := heuristic1Assign st0.cells p
    have hsp := heuristic1Assign_spec st0.cells p
    have hres_mem : res.1 ∈ st1.cells := by
      dsimp only [st1, fastCoverPPPhase1Step]
      split_ifs with hnew
      · exact Finset.mem_insert_self _ _
      · exact hsp.2.2 (Bool.eq_false_iff.mpr hnew)
    have hst0_sub : st0.cells ⊆ st1.cells := by
      dsimp only [st1, fastCoverPPPhase1Step]
      split_ifs
      · exact Finset.subset_insert _ _
      · exact Finset.Subset.rfl
    have hdom1 : ∀ c ∈ st1.cells, ∃ B, st1.boxOf c = some B := by
      intro c hc
      dsimp only [st1, fastCoverPPPhase1Step]
      by_cases hcr : c = res.1
      · subst hcr
        rw [Function.update_self]
        exact ⟨_, rfl⟩
      · rw [Function.update_of_ne hcr]
        have hc0 : c ∈ st0.cells := by
          dsimp only [st1, fastCoverPPPhase1Step] at hc
          split_ifs at hc
          · exact (Finset.mem_insert.mp hc).resolve_left hcr
          · exact hc
        exact hdom c hc0
    have hbox_sub1 : ∀ c B, st1.boxOf c = some B → c ∈ st1.cells := by
      intro c B hB
      dsimp only [st1, fastCoverPPPhase1Step] at hB
      by_cases hcr : c = res.1
      · exact hcr ▸ hres_mem
      · rw [Function.update_of_ne hcr] at hB
        exact hst0_sub (hbox_sub c B hB)
    have hmono1 : ∀ c B0, st0.boxOf c = some B0 →
        ∃ B1, st1.boxOf c = some B1 ∧ ∀ q, B0.mem q → B1.mem q := by
      intro c B0 hB0
      dsimp only [st1, fastCoverPPPhase1Step]
      by_cases hcr : c = res.1
      · subst hcr
        rw [Function.update_self, hB0]
        exact ⟨B0.insert p, rfl, fun _ hq ↦ BoundingBox.mem_insert_of_mem hq⟩
      · rw [Function.update_of_ne hcr]
        exact ⟨B0, hB0, fun _ hq ↦ hq⟩
    have hp_in_st1 : ∃ B1, st1.boxOf res.1 = some B1 ∧ B1.mem p := by
      dsimp only [st1, fastCoverPPPhase1Step]
      rw [Function.update_self]
      cases h : st0.boxOf res.1 with
      | none => exact ⟨BoundingBox.singleton p, rfl, BoundingBox.mem_singleton_self p⟩
      | some B => exact ⟨B.insert p, rfl, BoundingBox.mem_insert_self p B⟩
    have hrec := ih st1 hdom1 hbox_sub1
    refine ⟨hrec.1, hrec.2.1, ?_, ?_⟩
    · intro c B0 hB0
      obtain ⟨B1, hB1, hm1⟩ := hmono1 c B0 hB0
      obtain ⟨Bf, hBf, hm2⟩ := hrec.2.2.1 c B1 hB1
      exact ⟨Bf, hBf, fun q hq ↦ hm2 q (hm1 q hq)⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hqps
      · obtain ⟨B1, hB1, hpB1⟩ := hp_in_st1
        obtain ⟨Bf, hBf, hm⟩ := hrec.2.2.1 res.1 B1 hB1
        have hmemf : res.1 ∈ (ps.foldl fastCoverPPPhase1Step st1).cells := by
          rw [hrec.1]
          exact (fastCoverPlusCells_foldl_inv ps st1.cells).1 hres_mem
        exact ⟨res.1, hmemf, hsp.1, Bf, hBf, hm q hpB1⟩
      · exact hrec.2.2.2 q hqps

/-- Equation for the cell set after one Phase-1 step of `FastCover++`. -/
theorem fastCoverPPPhase1Step_cells (st : FastCoverPPPhase1State) (p : Point2) :
    (fastCoverPPPhase1Step st p).cells =
      let res := heuristic1Assign st.cells p
      if res.2 then insert res.1 st.cells else st.cells := by
  rfl

/-- Equation for the bounding-box map after one Phase-1 step of `FastCover++`. -/
theorem fastCoverPPPhase1Step_boxOf (st : FastCoverPPPhase1State) (p : Point2) :
    (fastCoverPPPhase1Step st p).boxOf =
      let res := heuristic1Assign st.cells p
      let newBox := match st.boxOf res.1 with
        | none => BoundingBox.singleton p
        | some B => B.insert p
      Function.update st.boxOf res.1 (some newBox) := by
  rfl

/-- Unfolding equation for `fastCoverPPPhase1`. -/
theorem fastCoverPPPhase1_eq_foldl (P : List Point2) :
    fastCoverPPPhase1 P = P.foldl fastCoverPPPhase1Step { cells := ∅, boxOf := fun _ ↦ none } := by
  rfl

/-- Phase 1 cell sets grow monotonically along any list of points. -/
theorem fastCoverPPPhase1_foldl_cells_subset (P : List Point2) (st0 : FastCoverPPPhase1State) :
    st0.cells ⊆ (P.foldl fastCoverPPPhase1Step st0).cells := by
  induction P generalizing st0 with
  | nil => exact Finset.Subset.rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    have h1 : st0.cells ⊆ (fastCoverPPPhase1Step st0 p).cells := by
      rw [fastCoverPPPhase1Step_cells]
      dsimp only
      split_ifs
      · exact Finset.subset_insert _ _
      · exact Finset.Subset.rfl
    exact h1.trans (ih _)

/-- Phase 1 of `FastCover++` places the exact same grid cells as `FastCover+`. -/
theorem fastCoverPPPhase1_cells_eq (P : List Point2) :
    (fastCoverPPPhase1 P).cells = fastCoverPlusCells P :=
  (fastCoverPPPhase1_inv P { cells := ∅, boxOf := fun _ ↦ none }
    (fun _ h ↦ absurd h (Finset.notMem_empty _)) (fun _ _ h ↦ by cases h)).1

/-- Boolean test deciding whether adjacent cell `d` is active in `active` and its bounding box can
be coalesced with `Bc` (merged bounding box diagonal length `≤ 2`, `main.tex:587-588`). -/
noncomputable def canCoalesceWith (boxOf : ℤ × ℤ → Option BoundingBox)
    (active : Finset (ℤ × ℤ)) (Bc : BoundingBox) (d : ℤ × ℤ) : Bool := by
  classical
  exact decide (d ∈ active ∧
    match boxOf d with
    | none => False
    | some Bd => (Bc.union Bd).diagLen ≤ 2)

/-- Propositional characterization of `canCoalesceWith`. -/
theorem canCoalesceWith_eq_true_iff (boxOf : ℤ × ℤ → Option BoundingBox)
    (active : Finset (ℤ × ℤ)) (Bc : BoundingBox) (d : ℤ × ℤ) :
    canCoalesceWith boxOf active Bc d = true ↔
      d ∈ active ∧
      match boxOf d with
      | none => False
      | some Bd => (Bc.union Bd).diagLen ≤ 2 := by
  classical
  dsimp only [canCoalesceWith]
  exact @decide_eq_true_iff
    (d ∈ active ∧ match boxOf d with | none => False | some Bd => (Bc.union Bd).diagLen ≤ 2)
    _

/-- Phase 2 coalescing step (`main.tex:586-591`): given an active cell set `active`, accumulated
coalesced centers `coalesced`, and candidate cell `c`, try to coalesce `c` with the first active
adjacent cell `d ∈ adjacentCells c` whose merged bounding box has diagonal length `≤ 2`. -/
noncomputable def fastCoverPPCoalesceStep (boxOf : ℤ × ℤ → Option BoundingBox)
    (st : Finset (ℤ × ℤ) × Finset Point2) (c : ℤ × ℤ) : Finset (ℤ × ℤ) × Finset Point2 := by
  classical
  exact if c ∈ st.1 then
    match boxOf c with
    | none => st
    | some Bc =>
      match (adjacentCells c).find? (canCoalesceWith boxOf st.1 Bc) with
      | none => st
      | some d =>
        match boxOf d with
        | none => st
        | some Bd =>
          ((st.1.erase c).erase d, insert (Bc.union Bd).center st.2)
  else st

/-- Execute Phase 2 coalescing over a given cell traversal order `order` and combine with Phase 3
remaining grid-disks (`main.tex:586-597`). -/
noncomputable def fastCoverPlusPlusWithOrder (P : List Point2) (order : List (ℤ × ℤ)) :
    Finset Point2 := by
  classical
  let st1 := fastCoverPPPhase1 P
  let st2 := order.foldl (fastCoverPPCoalesceStep st1.boxOf) (st1.cells, ∅)
  exact st2.2 ∪ st2.1.image gridDiskCenter

/-- Equation for `fastCoverPPCoalesceStep` when a coalescing partner `d` is found. -/
theorem fastCoverPPCoalesceStep_eq_coalesce (boxOf : ℤ × ℤ → Option BoundingBox)
    (st : Finset (ℤ × ℤ) × Finset Point2) (c d : ℤ × ℤ) (Bc Bd : BoundingBox)
    (hc : c ∈ st.1) (hBc : boxOf c = some Bc)
    (hfind : (adjacentCells c).find? (canCoalesceWith boxOf st.1 Bc) = some d)
    (hBd : boxOf d = some Bd) :
    fastCoverPPCoalesceStep boxOf st c =
      ((st.1.erase c).erase d, insert (Bc.union Bd).center st.2) := by
  classical
  dsimp only [fastCoverPPCoalesceStep]
  simp only [hc, ↓reduceIte, hBc, hfind, hBd]

/-- Equation for `fastCoverPPCoalesceStep` when no coalescing partner exists for `c`. -/
theorem fastCoverPPCoalesceStep_eq_self (boxOf : ℤ × ℤ → Option BoundingBox)
    (st : Finset (ℤ × ℤ) × Finset Point2) (c : ℤ × ℤ)
    (hnone : ¬ ∃ (Bc Bd : BoundingBox) (d : ℤ × ℤ),
        c ∈ st.1 ∧
        boxOf c = some Bc ∧
        (adjacentCells c).find? (canCoalesceWith boxOf st.1 Bc) = some d ∧
        boxOf d = some Bd) :
    fastCoverPPCoalesceStep boxOf st c = st := by
  classical
  dsimp only [fastCoverPPCoalesceStep]
  split_ifs with hc0
  · cases hBc : boxOf c with
    | none => rfl
    | some Bc =>
      dsimp only
      cases hfind : (adjacentCells c).find? (canCoalesceWith boxOf st.1 Bc) with
      | none => rfl
      | some d =>
        dsimp only
        cases hBd : boxOf d with
        | none => rfl
        | some Bd => exact absurd ⟨Bc, Bd, d, hc0, hBc, hfind, hBd⟩ hnone
  · rfl

/-- Characterization of `fastCoverPlusPlusWithOrder` in terms of Phase 1 and Phase 2 fold. -/
theorem fastCoverPlusPlusWithOrder_eq (P : List Point2) (order : List (ℤ × ℤ)) :
    let st1 := fastCoverPPPhase1 P
    let st2 := order.foldl (fastCoverPPCoalesceStep st1.boxOf) (st1.cells, ∅)
    fastCoverPlusPlusWithOrder P order = by
      classical
      exact st2.2 ∪ st2.1.image gridDiskCenter := by
  rfl

/-- Canonical instantiation of Algorithm 8 (`FastCover++`, `main.tex:545-599`) traversing placed
cells via `Finset.toList`. -/
noncomputable abbrev fastCoverPlusPlus (P : List Point2) : Finset Point2 :=
  fastCoverPlusPlusWithOrder P (fastCoverPPPhase1 P).cells.toList

private lemma fastCoverPPCoalesce_inv (boxOf : ℤ × ℤ → Option BoundingBox)
    (order : List (ℤ × ℤ)) (st0 : Finset (ℤ × ℤ) × Finset Point2) :
    let st := order.foldl (fastCoverPPCoalesceStep boxOf) st0
    st.1 ⊆ st0.1 ∧
    st.2.card + st.1.card ≤ st0.2.card + st0.1.card ∧
    (∀ c ∈ st0.1, ∀ B, boxOf c = some B → ∀ p, p ∈ gridDisk c → B.mem p →
      ∃ center ∈ st.2 ∪ st.1.image gridDiskCenter, p ∈ Metric.closedBall center 1) := by
  classical
  induction order generalizing st0 with
  | nil =>
    refine ⟨Finset.Subset.rfl, le_rfl, fun c hc _ _ p hpD _ ↦ ?_⟩
    exact ⟨gridDiskCenter c, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc),
      (mem_gridDisk_iff p c).mp hpD⟩
  | cons c cs ih =>
    simp only [List.foldl_cons]
    let st1 := fastCoverPPCoalesceStep boxOf st0 c
    have hstep : st1.1 ⊆ st0.1 ∧
        st1.2.card + st1.1.card ≤ st0.2.card + st0.1.card ∧
        st0.2 ⊆ st1.2 ∧
        (∀ c' ∈ st0.1, c' ∉ st1.1 → ∀ B, boxOf c' = some B → ∀ p, B.mem p →
          ∃ center ∈ st1.2, p ∈ Metric.closedBall center 1) := by
      dsimp only [st1, fastCoverPPCoalesceStep]
      split_ifs with hc0
      · cases hBc : boxOf c with
        | none =>
          dsimp only
          exact ⟨Finset.Subset.rfl, le_rfl, Finset.Subset.rfl, fun _ h1 h2 ↦ absurd h1 h2⟩
        | some Bc =>
          dsimp only
          cases hfind : (adjacentCells c).find? (canCoalesceWith boxOf st0.1 Bc) with
          | none =>
            dsimp only
            exact ⟨Finset.Subset.rfl, le_rfl, Finset.Subset.rfl, fun _ h1 h2 ↦ absurd h1 h2⟩
          | some d =>
            dsimp only
            have hd_prop := (canCoalesceWith_eq_true_iff _ _ _ _).mp (List.find?_some hfind)
            have hd_mem_adj : d ∈ adjacentCells c := List.mem_of_find?_eq_some hfind
            have hdc : d ≠ c := ((mem_adjacentCells_iff c d).mp hd_mem_adj).1
            rcases hd_prop with ⟨hd0, hd_box⟩
            cases hBd : boxOf d with
            | none =>
              rw [hBd] at hd_box
              exact False.elim hd_box
            | some Bd =>
              dsimp only
              rw [hBd] at hd_box
              have hsub1 : (st0.1.erase c).erase d ⊆ st0.1 :=
                (Finset.erase_subset d _).trans (Finset.erase_subset c _)
              have hd_in_erase : d ∈ st0.1.erase c := Finset.mem_erase.mpr ⟨hdc, hd0⟩
              have hcard_er : ((st0.1.erase c).erase d).card = st0.1.card - 2 := by
                rw [Finset.card_erase_of_mem hd_in_erase, Finset.card_erase_of_mem hc0]
                omega
              have htwo_le : 2 ≤ st0.1.card := by
                have h1 : 1 ≤ (st0.1.erase c).card := Finset.one_le_card.mpr ⟨d, hd_in_erase⟩
                rw [Finset.card_erase_of_mem hc0] at h1
                omega
              have hcard_le :
                  (insert (Bc.union Bd).center st0.2).card + ((st0.1.erase c).erase d).card ≤
                    st0.2.card + st0.1.card := by
                have hins := Finset.card_insert_le (Bc.union Bd).center st0.2
                omega
              refine ⟨hsub1, hcard_le, Finset.subset_insert _ _, ?_⟩
              intro c' hc'0 hc'not B' hB' p hp
              have hcase : c' = d ∨ c' = c := by
                by_contra hneither
                rcases not_or.mp hneither with ⟨hnd, hnc⟩
                exact hc'not (Finset.mem_erase.mpr ⟨hnd, Finset.mem_erase.mpr ⟨hnc, hc'0⟩⟩)
              refine ⟨(Bc.union Bd).center, Finset.mem_insert_self _ _, ?_⟩
              rcases hcase with rfl | rfl
              · rw [hBd] at hB'
                cases Option.some.inj hB'
                exact BoundingBox.union_covers_of_diagLen_le_two Bc Bd hd_box (Or.inr hp)
              · rw [hBc] at hB'
                cases Option.some.inj hB'
                exact BoundingBox.union_covers_of_diagLen_le_two Bc Bd hd_box (Or.inl hp)
      · exact ⟨Finset.Subset.rfl, le_rfl, Finset.Subset.rfl, fun _ h1 h2 ↦ absurd h1 h2⟩
    have hrec := ih st1
    have hst2_mono : ∀ (L : List (ℤ × ℤ)) (s : Finset (ℤ × ℤ) × Finset Point2),
        s.2 ⊆ (L.foldl (fastCoverPPCoalesceStep boxOf) s).2 := by
      intro L
      induction L with
      | nil => intro s; exact Finset.Subset.rfl
      | cons a as iha =>
        intro s
        simp only [List.foldl_cons]
        have hs1 : s.2 ⊆ (fastCoverPPCoalesceStep boxOf s a).2 := by
          dsimp only [fastCoverPPCoalesceStep]
          split_ifs
          · cases boxOf a
            · exact Finset.Subset.rfl
            · dsimp only
              cases List.find? _ (adjacentCells a)
              · exact Finset.Subset.rfl
              · rename_i d
                dsimp only
                cases boxOf d
                · exact Finset.Subset.rfl
                · exact Finset.subset_insert _ _
          · exact Finset.Subset.rfl
        exact hs1.trans (iha _)
    refine ⟨hrec.1.trans hstep.1, hrec.2.1.trans hstep.2.1, ?_⟩
    intro c' hc'0 B hB p hpD hpB
    by_cases hc'1 : c' ∈ st1.1
    · exact hrec.2.2 c' hc'1 B hB p hpD hpB
    · obtain ⟨center, hcen, hpball⟩ := hstep.2.2.2 c' hc'0 hc'1 B hB p hpB
      exact ⟨center, Finset.mem_union_left _ (hst2_mono cs st1 hcen), hpball⟩

/-- For any coalescing order `order`, `FastCover++` produces a valid unit disk cover of `P`
(`main.tex:477-487, 545-599`). -/
theorem isUnitDiskCover_fastCoverPlusPlusWithOrder (P : List Point2) (order : List (ℤ × ℤ)) :
    IsUnitDiskCover P.toFinset (fastCoverPlusPlusWithOrder P order) := by
  classical
  rw [isUnitDiskCover_iff]
  intro p hp
  have hp1 := (fastCoverPPPhase1_inv P { cells := ∅, boxOf := fun _ ↦ none }
    (fun _ h ↦ absurd h (Finset.notMem_empty _)) (fun _ _ h ↦ by cases h)).2.2.2
    p (List.mem_toFinset.mp hp)
  rcases hp1 with ⟨c, hc, hpD, B, hB, hpB⟩
  exact (fastCoverPPCoalesce_inv (fastCoverPPPhase1 P).boxOf order
    ((fastCoverPPPhase1 P).cells, ∅)).2.2 c hc B hB p hpD hpB

/-- `FastCover++` produces a valid unit disk cover of `P`. -/
theorem isUnitDiskCover_fastCoverPlusPlus (P : List Point2) :
    IsUnitDiskCover P.toFinset (fastCoverPlusPlus P) :=
  isUnitDiskCover_fastCoverPlusPlusWithOrder P _

/-- For any coalescing order `order`, `FastCover++` never places more disks than `FastCover+`. -/
theorem fastCoverPlusPlusWithOrder_card_le_fastCoverPlus (P : List Point2)
    (order : List (ℤ × ℤ)) :
    (fastCoverPlusPlusWithOrder P order).card ≤ (fastCoverPlus P).card := by
  classical
  set st1 := fastCoverPPPhase1 P
  set st2 := order.foldl (fastCoverPPCoalesceStep st1.boxOf) (st1.cells, ∅)
  have hcoal := (fastCoverPPCoalesce_inv st1.boxOf order (st1.cells, ∅)).2.1
  simp only [Finset.card_empty, zero_add] at hcoal
  calc (fastCoverPlusPlusWithOrder P order).card
      = (st2.2 ∪ st2.1.image gridDiskCenter).card := rfl
    _ ≤ st2.2.card + (st2.1.image gridDiskCenter).card := Finset.card_union_le _ _
    _ ≤ st2.2.card + st2.1.card := Nat.add_le_add_left Finset.card_image_le _
    _ ≤ st1.cells.card := hcoal
    _ = (fastCoverPlusCells P).card := by rw [fastCoverPPPhase1_cells_eq]
    _ = (fastCoverPlus P).card := by
        rw [fastCoverPlus, Finset.card_image_of_injective _ gridDiskCenter_injective]

/-- Monotonicity chain: `|FastCover++(P)| ≤ |FastCover+(P)| ≤ |FastCover(P)|`. -/
theorem fastCoverPlusPlus_card_le_fastCoverPlus (P : List Point2) :
    (fastCoverPlusPlus P).card ≤ (fastCoverPlus P).card ∧
    (fastCoverPlus P).card ≤ (fastCover P.toFinset).card :=
  ⟨fastCoverPlusPlusWithOrder_card_le_fastCoverPlus P _, fastCoverPlus_card_le_fastCover P⟩

/-- `FastCover++` is a valid `7`-approximation algorithm for UDC. -/
theorem fastCoverPlusPlus_seven_approx (P : List Point2) :
    IsUnitDiskCover P.toFinset (fastCoverPlusPlus P) ∧
    (fastCoverPlusPlus P).card ≤ 7 * optUnitDiskCover P.toFinset :=
  ⟨isUnitDiskCover_fastCoverPlusPlus P,
    (fastCoverPlusPlus_card_le_fastCoverPlus P).1.trans (fastCoverPlus_seven_approx P).2⟩

/-- Strict improvement witness for Heuristic 2: two points near `(√2, √2)` in diagonally adjacent
cells `(0, 0)` and `(1, 1)` cannot be merged by Heuristic 1 (which checks only cardinal
neighbors), so `FastCover` and `FastCover+` both place `2` disks, whereas `FastCover++`
coalesces their bounding boxes into `1` unit disk. -/
theorem fastCoverPlusPlus_strictly_improves_witness :
    let p1 : Point2 := mkPoint (Real.sqrt 2 - 1 / 10) (Real.sqrt 2 - 1 / 10)
    let p2 : Point2 := mkPoint (Real.sqrt 2 + 1 / 10) (Real.sqrt 2 + 1 / 10)
    let P : List Point2 := [p1, p2]
    (fastCoverPlusPlus P).card = 1 ∧
    (fastCoverPlus P).card = 2 ∧
    (fastCover P.toFinset).card = 2 := by
  classical
  intro p1 p2 P
  have hc1 : gridCell p1 = (0, 0) := by
    rw [gridCell_eq_iff]
    simp only [p1, mkPoint_zero, mkPoint_one, Int.cast_zero, mul_zero, zero_add, mul_one]
    exact ⟨by linarith [one_lt_sqrt_two'], by linarith, by linarith [one_lt_sqrt_two'], by linarith⟩
  have hc2 : gridCell p2 = (1, 1) := by
    rw [gridCell_eq_iff]
    simp only [p2, mkPoint_zero, mkPoint_one, Int.cast_one, mul_one]
    exact ⟨by linarith, by linarith [one_lt_sqrt_two'], by linarith, by linarith [one_lt_sqrt_two']⟩
  have hassign1 : heuristic1Assign ∅ p1 = ((0, 0), true) := by
    dsimp only [heuristic1Assign]
    rw [hc1]
    simp
  have hassign2 : heuristic1Assign {(0, 0)} p2 = ((1, 1), true) := by
    dsimp only [heuristic1Assign]
    rw [hc2]
    have h0 : ((1 : ℤ), (1 : ℤ)) ∉ ({(0, 0)} : Finset (ℤ × ℤ)) := by decide
    have hE : ¬ (Real.sqrt 2 * ((1 : ℤ) + 3 / 2) - 1 ≤ p2 0 ∧
        ((1 : ℤ) + 1, (1 : ℤ)) ∈ ({(0, 0)} : Finset (ℤ × ℤ)) ∧
        p2 ∈ gridDisk ((1 : ℤ) + 1, (1 : ℤ))) := fun h ↦ absurd h.2.1 (by decide)
    have hW : ¬ (p2 0 ≤ Real.sqrt 2 * ((1 : ℤ) - 1 / 2) + 1 ∧
        ((1 : ℤ) - 1, (1 : ℤ)) ∈ ({(0, 0)} : Finset (ℤ × ℤ)) ∧
        p2 ∈ gridDisk ((1 : ℤ) - 1, (1 : ℤ))) := fun h ↦ absurd h.2.1 (by decide)
    have hN : ¬ (Real.sqrt 2 * ((1 : ℤ) + 3 / 2) - 1 ≤ p2 1 ∧
        ((1 : ℤ), (1 : ℤ) + 1) ∈ ({(0, 0)} : Finset (ℤ × ℤ)) ∧
        p2 ∈ gridDisk ((1 : ℤ), (1 : ℤ) + 1)) := fun h ↦ absurd h.2.1 (by decide)
    have hS : ¬ (p2 1 ≤ Real.sqrt 2 * ((1 : ℤ) - 1 / 2) + 1 ∧
        ((1 : ℤ), (1 : ℤ) - 1) ∈ ({(0, 0)} : Finset (ℤ × ℤ)) ∧
        p2 ∈ gridDisk ((1 : ℤ), (1 : ℤ) - 1)) := fun h ↦ absurd h.2.1 (by decide)
    simp only [h0, hE, hW, hN, hS, ↓reduceIte]
  have hfcPlusCells : fastCoverPlusCells P = {(0, 0), (1, 1)} := by
    simp only [fastCoverPlusCells, P, List.foldl_cons, List.foldl_nil, hassign1, ↓reduceIte,
      Finset.insert_empty, hassign2]
    ext c
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hfcCells : fastCoverCells P.toFinset = {(0, 0), (1, 1)} := by
    simp only [P, List.toFinset_cons, List.toFinset_nil, Finset.insert_empty,
      fastCoverCells_insert, fastCoverCells_singleton, hc1, hc2]
  have hfcPlusCard : (fastCoverPlus P).card = 2 := by
    rw [fastCoverPlus, Finset.card_image_of_injective _ gridDiskCenter_injective, hfcPlusCells]
    decide
  have hfcCard : (fastCover P.toFinset).card = 2 := by
    rw [fastCover_card_eq_cells_card, hfcCells]
    decide
  have hst1_cells : (fastCoverPPPhase1 P).cells = {(0, 0), (1, 1)} := by
    rw [fastCoverPPPhase1_cells_eq, hfcPlusCells]
  have hst1_box00 : (fastCoverPPPhase1 P).boxOf (0, 0) = some (BoundingBox.singleton p1) := by
    simp only [fastCoverPPPhase1, P, List.foldl_cons, List.foldl_nil, fastCoverPPPhase1Step,
      hassign1, ↓reduceIte, Finset.insert_empty]
    have hne : ((0 : ℤ), (0 : ℤ)) ≠ (1, 1) := by decide
    rw [hassign2]
    dsimp only
    rw [Function.update_of_ne hne, Function.update_self]
  have hst1_box11 : (fastCoverPPPhase1 P).boxOf (1, 1) = some (BoundingBox.singleton p2) := by
    simp only [fastCoverPPPhase1, P, List.foldl_cons, List.foldl_nil, fastCoverPPPhase1Step,
      hassign1, ↓reduceIte, Finset.insert_empty]
    rw [hassign2]
    dsimp only
    rw [Function.update_self]
    have hne : ((1 : ℤ), (1 : ℤ)) ≠ (0, 0) := by decide
    rw [Function.update_of_ne hne]
  have hdiag12 : ((BoundingBox.singleton p1).union (BoundingBox.singleton p2)).diagLen ≤ 2 := by
    rw [BoundingBox.diagLen]
    have hinner : ((BoundingBox.singleton p1).union (BoundingBox.singleton p2)).maxX -
        ((BoundingBox.singleton p1).union (BoundingBox.singleton p2)).minX = 1 / 5 ∧
        ((BoundingBox.singleton p1).union (BoundingBox.singleton p2)).maxY -
        ((BoundingBox.singleton p1).union (BoundingBox.singleton p2)).minY = 1 / 5 := by
      simp only [BoundingBox.union, BoundingBox.singleton, p1, p2, mkPoint_zero, mkPoint_one]
      have hmin : min (Real.sqrt 2 - 1 / 10) (Real.sqrt 2 + 1 / 10) = Real.sqrt 2 - 1 / 10 :=
        min_eq_left (by linarith)
      have hmax : max (Real.sqrt 2 - 1 / 10) (Real.sqrt 2 + 1 / 10) = Real.sqrt 2 + 1 / 10 :=
        max_eq_right (by linarith)
      rw [hmin, hmax]
      constructor <;> ring
    rw [hinner.1, hinner.2]
    have hle : (1 / 5 : ℝ) ^ 2 + (1 / 5) ^ 2 ≤ 2 ^ 2 := by norm_num
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, hle⟩
  have hdiag21 : ((BoundingBox.singleton p2).union (BoundingBox.singleton p1)).diagLen ≤ 2 := by
    rw [BoundingBox.diagLen]
    have hinner : ((BoundingBox.singleton p2).union (BoundingBox.singleton p1)).maxX -
        ((BoundingBox.singleton p2).union (BoundingBox.singleton p1)).minX = 1 / 5 ∧
        ((BoundingBox.singleton p2).union (BoundingBox.singleton p1)).maxY -
        ((BoundingBox.singleton p2).union (BoundingBox.singleton p1)).minY = 1 / 5 := by
      simp only [BoundingBox.union, BoundingBox.singleton, p1, p2, mkPoint_zero, mkPoint_one]
      have hmin : min (Real.sqrt 2 + 1 / 10) (Real.sqrt 2 - 1 / 10) = Real.sqrt 2 - 1 / 10 :=
        min_eq_right (by linarith)
      have hmax : max (Real.sqrt 2 + 1 / 10) (Real.sqrt 2 - 1 / 10) = Real.sqrt 2 + 1 / 10 :=
        max_eq_left (by linarith)
      rw [hmin, hmax]
      constructor <;> ring
    rw [hinner.1, hinner.2]
    have hle : (1 / 5 : ℝ) ^ 2 + (1 / 5) ^ 2 ≤ 2 ^ 2 := by norm_num
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, hle⟩
  have hpp_le_one : (fastCoverPlusPlus P).card ≤ 1 := by
    have hcases : (fastCoverPPPhase1 P).cells.toList = [(0, 0), (1, 1)] ∨
        (fastCoverPPPhase1 P).cells.toList = [(1, 1), (0, 0)] := by
      have hlen : (fastCoverPPPhase1 P).cells.toList.length = 2 := by
        rw [Finset.length_toList, hst1_cells]; decide
      have hnd := Finset.nodup_toList (fastCoverPPPhase1 P).cells
      generalize hord : (fastCoverPPPhase1 P).cells.toList = L at hlen hnd ⊢
      match L with
      | [a, b] =>
        have ha : a ∈ ({(0, 0), (1, 1)} : Finset (ℤ × ℤ)) := by
          rw [← hst1_cells, ← Finset.mem_toList, hord]; simp
        have hb : b ∈ ({(0, 0), (1, 1)} : Finset (ℤ × ℤ)) := by
          rw [← hst1_cells, ← Finset.mem_toList, hord]; simp
        have hab : a ≠ b := by
          rw [List.nodup_cons] at hnd
          exact fun h ↦ hnd.1 (by simp [h])
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hab
      | [] => simp at hlen
      | [_] => simp at hlen
      | _ :: _ :: _ :: _ => simp at hlen
    have hstep00 : fastCoverPPCoalesceStep (fastCoverPPPhase1 P).boxOf ({(0, 0), (1, 1)}, ∅)
        (0, 0) = (∅, {((BoundingBox.singleton p1).union (BoundingBox.singleton p2)).center}) := by
      have hm : ((0 : ℤ), (0 : ℤ)) ∈ ({(0, 0), (1, 1)} : Finset (ℤ × ℤ)) := by decide
      have hfind : (adjacentCells (0, 0)).find?
          (canCoalesceWith (fastCoverPPPhase1 P).boxOf {(0, 0), (1, 1)}
            (BoundingBox.singleton p1)) = some (1, 1) := by
        simp only [adjacentCells, List.find?_cons, canCoalesceWith]
        have hf1 : ¬(((1 : ℤ), (0 : ℤ)) ∈ ({(0, 0), (1, 1)} : Finset (ℤ × ℤ))) := by decide
        have hf2 : ¬(((-1 : ℤ), (0 : ℤ)) ∈ ({(0, 0), (1, 1)} : Finset (ℤ × ℤ))) := by decide
        have hf3 : ¬(((0 : ℤ), (1 : ℤ)) ∈ ({(0, 0), (1, 1)} : Finset (ℤ × ℤ))) := by decide
        have hf4 : ¬(((0 : ℤ), (-1 : ℤ)) ∈ ({(0, 0), (1, 1)} : Finset (ℤ × ℤ))) := by decide
        have ht5 : ((1 : ℤ), (1 : ℤ)) ∈ ({(0, 0), (1, 1)} : Finset (ℤ × ℤ)) := by decide
        simp [hf1, hf2, hf3, hf4, ht5, hst1_box11, hdiag12]
      rw [fastCoverPPCoalesceStep_eq_coalesce _ _ _ _ _ _ hm hst1_box00 hfind hst1_box11]
      refine Prod.ext (by ext x; simp) rfl
    have hstep11 : fastCoverPPCoalesceStep (fastCoverPPPhase1 P).boxOf ({(0, 0), (1, 1)}, ∅)
        (1, 1) = (∅, {((BoundingBox.singleton p2).union (BoundingBox.singleton p1)).center}) := by
      have hm : ((1 : ℤ), (1 : ℤ)) ∈ ({(0, 0), (1, 1)} : Finset (ℤ × ℤ)) := by decide
      have hfind : (adjacentCells (1, 1)).find?
          (canCoalesceWith (fastCoverPPPhase1 P).boxOf {(0, 0), (1, 1)}
            (BoundingBox.singleton p2)) = some (0, 0) := by
        simp only [adjacentCells, List.find?_cons, canCoalesceWith]
        have hf1 : ¬(((2 : ℤ), (1 : ℤ)) ∈ ({(0, 0), (1, 1)} : Finset (ℤ × ℤ))) := by decide
        have hf2 : ¬(((0 : ℤ), (1 : ℤ)) ∈ ({(0, 0), (1, 1)} : Finset (ℤ × ℤ))) := by decide
        have hf3 : ¬(((1 : ℤ), (2 : ℤ)) ∈ ({(0, 0), (1, 1)} : Finset (ℤ × ℤ))) := by decide
        have hf4 : ¬(((1 : ℤ), (0 : ℤ)) ∈ ({(0, 0), (1, 1)} : Finset (ℤ × ℤ))) := by decide
        have hf5 : ¬(((2 : ℤ), (2 : ℤ)) ∈ ({(0, 0), (1, 1)} : Finset (ℤ × ℤ))) := by decide
        have hf6 : ¬(((2 : ℤ), (0 : ℤ)) ∈ ({(0, 0), (1, 1)} : Finset (ℤ × ℤ))) := by decide
        have hf7 : ¬(((0 : ℤ), (2 : ℤ)) ∈ ({(0, 0), (1, 1)} : Finset (ℤ × ℤ))) := by decide
        have ht8 : ((0 : ℤ), (0 : ℤ)) ∈ ({(0, 0), (1, 1)} : Finset (ℤ × ℤ)) := by decide
        simp [hf1, hf2, hf3, hf4, hf5, hf6, hf7, ht8, hst1_box00, hdiag21]
      rw [fastCoverPPCoalesceStep_eq_coalesce _ _ _ _ _ _ hm hst1_box11 hfind hst1_box00]
      refine Prod.ext (by ext x; simp; tauto) rfl
    rw [fastCoverPlusPlus, fastCoverPlusPlusWithOrder_eq]
    rcases hcases with hord | hord
    · rw [hord, hst1_cells, List.foldl_cons, hstep00, List.foldl_cons, List.foldl_nil]
      simp [fastCoverPPCoalesceStep]
    · rw [hord, hst1_cells, List.foldl_cons, hstep11, List.foldl_cons, List.foldl_nil]
      simp [fastCoverPPCoalesceStep]
  have hpp_ge_one : 1 ≤ (fastCoverPlusPlus P).card := by
    have hcov := isUnitDiskCover_fastCoverPlusPlus P
    have hp1_in : p1 ∈ P.toFinset := by simp [P]
    obtain ⟨c, hc, _⟩ := (isUnitDiskCover_iff _ _).mp hcov p1 hp1_in
    exact Finset.one_le_card.mpr ⟨c, hc⟩
  exact ⟨le_antisymm hpp_le_one hpp_ge_one, hfcPlusCard, hfcCard⟩

attribute [nolint defsWithUnderscore]
  innerSquareMargin innerSquareInterior heuristic1Assign fastCoverPlusCells
  fastCoverPlus BoundingBox.minX BoundingBox.maxX BoundingBox.minY
  BoundingBox.maxY BoundingBox.mem BoundingBox.singleton BoundingBox.insert
  BoundingBox.union BoundingBox.center BoundingBox.diagLen adjacentCells
  FastCoverPPPhase1State.cells FastCoverPPPhase1State.boxOf
  fastCoverPPPhase1Step fastCoverPPPhase1 canCoalesceWith
  fastCoverPPCoalesceStep fastCoverPlusPlusWithOrder fastCoverPlusPlus

end Papers.arxiv_2205_01716
