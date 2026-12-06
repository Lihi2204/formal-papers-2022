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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric 7-Approximation and Tightness Analysis of `FastCover`

Formalizes the geometric approximation proof, grid-point case analysis, and $7$-approximation
tightness lower bound of Theorem 1 (`main.tex:386-438`), together with the
pairwise-distance $> 2$ observation for `BLMS-2017` (`main.tex:309-326`), from Friederich,
Graham, Ghosh, Hicks, and Shevchenko (`arXiv:2205.01716`).

## Main definitions

- `cellCorners`, `diskGridPoints`: the grid vertices contained in a closed unit disk.
- `cellNeighborhood`, `diskHitCells`: the $\sqrt{2}$-grid cells intersected by a closed unit disk.
- `tightGadget`, `tightPointSet`: the $7$-point single-disk gadget and $7n$-point tightness
  family achieving `(fastCover P).card = 7 * optUnitDiskCover P`.
- `blms2017`: Algorithm 4 (`main.tex:311-326`).

## Main results

- `card_diskGridPoints_mem`: every unit disk contains `1`, `2`, or `4` grid points
  (`main.tex:393-396`).
- `card_diskHitCells_le_seven`: every unit disk intersects at most `7` cells of $\Gamma$
  (`main.tex:395-416`).
- `card_diskHitCells_eq_six_of_four_gridPoints` (`main.tex:413`) and
  `card_diskHitCells_le_six_of_one_gridPoint` (`main.tex:406` sharpened bound).
- `singleGridPoint_disk_six_cells_counterexample`: counterexample to the intermediate claim at
  `main.tex:406` that a $1$-grid-point unit disk triggers at most $4$ `FastCover` disks.
- `fastCover_seven_approx` and `fastCover_tight`: Theorem 1's $7$-approximation upper bound and
  matching $7n$-element lower bound for every $n \ge 1$ (`main.tex:386-388`).
- `shift_three_copy_counterexample`: formalization note on the unaligned $+3$ shift in the proof
  sketch at `main.tex:437`.
- `blms2017_far_points_four_opt`: Section 2.4 observation (`main.tex:309`).
-/

public section

namespace Papers.arxiv_2205_01716

private lemma sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma sqrt_two_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  nlinarith [sqrt_two_sq, sqrt_two_pos]

private lemma sqrt_two_lt_three_halves : Real.sqrt 2 < 3 / 2 := by
  nlinarith [sqrt_two_sq, sqrt_two_pos]

private lemma seven_fifths_lt_sqrt_two : (7 : ℝ) / 5 < Real.sqrt 2 := by
  nlinarith [sqrt_two_sq, sqrt_two_pos]

/-! ### Grid Points Contained in a Unit Disk (`main.tex:392-396`) -/

/-- The four grid vertices forming the corners of cell `c = (i, j)`. -/
def cellCorners (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(c.1, c.2), (c.1 + 1, c.2), (c.1, c.2 + 1), (c.1 + 1, c.2 + 1)}

/-- The finite set of grid vertices contained in the closed unit disk centered at `o`. -/
noncomputable def diskGridPoints (o : Point2) : Finset (ℤ × ℤ) := by
  classical
  exact (cellCorners (gridCell o)).filter (fun c ↦ gridPoint c ∈ Metric.closedBall o 1)

/-- The four corners of any cell are distinct, so `cellCorners c` has cardinality `4`. -/
theorem card_cellCorners (c : ℤ × ℤ) : (cellCorners c).card = 4 := by
  rcases c with ⟨i, j⟩
  simp only [cellCorners]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] <;>
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega

/-- A grid point lies in `Metric.closedBall o 1` if and only if its index lies in
`diskGridPoints o` (`main.tex:393`). -/
theorem mem_diskGridPoints_iff (o : Point2) (c : ℤ × ℤ) :
    c ∈ diskGridPoints o ↔ gridPoint c ∈ Metric.closedBall o 1 := by
  classical
  simp only [diskGridPoints, Finset.mem_filter, and_iff_right_iff_imp]
  intro hmem
  rw [mem_unitDisk_iff_coords, gridPoint_zero, gridPoint_one] at hmem
  have ho := (mem_gridCellSet_coords o (gridCell o)).mp (mem_gridCellSet_self o)
  set i := (gridCell o).1
  set j := (gridCell o).2
  have hs : 1 < Real.sqrt 2 := one_lt_sqrt_two
  have hdx : (Real.sqrt 2 * c.1 - o 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.sqrt 2 * c.2 - o 1)]
  have hdy : (Real.sqrt 2 * c.2 - o 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.sqrt 2 * c.1 - o 0)]
  have hx1 : i ≤ c.1 := by
    by_contra hlt
    have hle : (c.1 : ℝ) ≤ (i : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hlt)
    have hgap : Real.sqrt 2 ≤ o 0 - Real.sqrt 2 * c.1 := by nlinarith
    nlinarith
  have hx2 : c.1 ≤ i + 1 := by
    by_contra hlt
    have hge : (i : ℝ) + 2 ≤ (c.1 : ℝ) := by
      have : i + 2 ≤ c.1 := by omega
      exact_mod_cast this
    have hgap : Real.sqrt 2 < Real.sqrt 2 * c.1 - o 0 := by nlinarith
    nlinarith
  have hy1 : j ≤ c.2 := by
    by_contra hlt
    have hle : (c.2 : ℝ) ≤ (j : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hlt)
    have hgap : Real.sqrt 2 ≤ o 1 - Real.sqrt 2 * c.2 := by nlinarith
    nlinarith
  have hy2 : c.2 ≤ j + 1 := by
    by_contra hlt
    have hge : (j : ℝ) + 2 ≤ (c.2 : ℝ) := by
      have : j + 2 ≤ c.2 := by omega
      exact_mod_cast this
    have hgap : Real.sqrt 2 < Real.sqrt 2 * c.2 - o 1 := by nlinarith
    nlinarith
  simp only [cellCorners, Finset.mem_insert, Finset.mem_singleton]
  have hcx : c.1 = i ∨ c.1 = i + 1 := by omega
  have hcy : c.2 = j ∨ c.2 = j + 1 := by omega
  rcases hcx with hx | hx <;> rcases hcy with hy | hy
  · exact Or.inl (Prod.ext hx hy)
  · exact Or.inr (Or.inr (Or.inl (Prod.ext hx hy)))
  · exact Or.inr (Or.inl (Prod.ext hx hy))
  · exact Or.inr (Or.inr (Or.inr (Prod.ext hx hy)))

/-- Every closed unit disk in $\mathbb{R}^2$ contains at least one grid point (`main.tex:396`). -/
theorem diskGridPoints_nonempty (o : Point2) : (diskGridPoints o).Nonempty := by
  have ho := (mem_gridCellSet_coords o (gridCell o)).mp (mem_gridCellSet_self o)
  set i := (gridCell o).1
  set j := (gridCell o).2
  let a : ℤ := if o 0 ≤ Real.sqrt 2 * i + Real.sqrt 2 / 2 then i else i + 1
  let b : ℤ := if o 1 ≤ Real.sqrt 2 * j + Real.sqrt 2 / 2 then j else j + 1
  refine ⟨(a, b), (mem_diskGridPoints_iff o (a, b)).mpr ?_⟩
  rw [mem_unitDisk_iff_coords, gridPoint_zero, gridPoint_one]
  have hdx : (Real.sqrt 2 * a - o 0) ^ 2 ≤ 1 / 2 := by
    dsimp only [a]
    split_ifs with h
    · nlinarith [sqrt_two_sq]
    · push_cast
      nlinarith [sqrt_two_sq]
  have hdy : (Real.sqrt 2 * b - o 1) ^ 2 ≤ 1 / 2 := by
    dsimp only [b]
    split_ifs with h
    · nlinarith [sqrt_two_sq]
    · push_cast
      nlinarith [sqrt_two_sq]
  linarith

/-- Every closed unit disk contains at most `4` grid points (`main.tex:393`). -/
theorem card_diskGridPoints_le_four (o : Point2) : (diskGridPoints o).card ≤ 4 := by
  classical
  calc (diskGridPoints o).card ≤ (cellCorners (gridCell o)).card := Finset.card_filter_le _ _
    _ = 4 := card_cellCorners (gridCell o)

/-- If a unit disk contains at least `3` grid points, it must circumscribe `gridCell o` and hence
equal `gridDisk (gridCell o)` (`main.tex:393`). -/
theorem eq_gridDiskCenter_of_three_le_card_diskGridPoints (o : Point2)
    (h : 3 ≤ (diskGridPoints o).card) :
    o = gridDiskCenter (gridCell o) := by
  classical
  set i := (gridCell o).1
  set j := (gridCell o).2
  have hsub : diskGridPoints o ⊆ cellCorners (i, j) := Finset.filter_subset _ _
  by_cases h00 : (i, j) ∈ diskGridPoints o
  · by_cases h11 : (i + 1, j + 1) ∈ diskGridPoints o
    · exact eq_gridDiskCenter_of_diag_corners
        (Or.inl ⟨(mem_diskGridPoints_iff o _).mp h00, (mem_diskGridPoints_iff o _).mp h11⟩)
    · have hsub' : diskGridPoints o ⊆ {(i, j), (i + 1, j), (i, j + 1)} := by
        intro c hc
        have hmem := hsub hc
        simp only [cellCorners, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
        rcases hmem with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hc h11
      have h10 : (i + 1, j) ∈ diskGridPoints o := by
        by_contra hno
        have hsub2 : diskGridPoints o ⊆ {(i, j), (i, j + 1)} := by
          intro c hc
          have hmem := hsub' hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hc hno
          · exact Or.inr rfl
        have hle : (diskGridPoints o).card ≤ 2 :=
          (Finset.card_le_card hsub2).trans (by
            exact (Finset.card_insert_le _ _).trans (by simp))
        omega
      have h01 : (i, j + 1) ∈ diskGridPoints o := by
        by_contra hno
        have hsub2 : diskGridPoints o ⊆ {(i, j), (i + 1, j)} := by
          intro c hc
          have hmem := hsub' hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hc hno
        have hle : (diskGridPoints o).card ≤ 2 :=
          (Finset.card_le_card hsub2).trans (by
            exact (Finset.card_insert_le _ _).trans (by simp))
        omega
      exact eq_gridDiskCenter_of_diag_corners
        (Or.inr ⟨(mem_diskGridPoints_iff o _).mp h10, (mem_diskGridPoints_iff o _).mp h01⟩)
  · have hsub' : diskGridPoints o ⊆ {(i + 1, j), (i, j + 1), (i + 1, j + 1)} := by
      intro c hc
      have hmem := hsub hc
      simp only [cellCorners, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with rfl | rfl | rfl | rfl
      · exact absurd hc h00
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have h10 : (i + 1, j) ∈ diskGridPoints o := by
      by_contra hno
      have hsub2 : diskGridPoints o ⊆ {(i, j + 1), (i + 1, j + 1)} := by
        intro c hc
        have hmem := hsub' hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
        rcases hmem with rfl | rfl | rfl
        · exact absurd hc hno
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hle : (diskGridPoints o).card ≤ 2 :=
        (Finset.card_le_card hsub2).trans ((Finset.card_insert_le _ _).trans (by simp))
      omega
    have h01 : (i, j + 1) ∈ diskGridPoints o := by
      by_contra hno
      have hsub2 : diskGridPoints o ⊆ {(i + 1, j), (i + 1, j + 1)} := by
        intro c hc
        have hmem := hsub' hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
        rcases hmem with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hc hno
        · exact Or.inr rfl
      have hle : (diskGridPoints o).card ≤ 2 :=
        (Finset.card_le_card hsub2).trans ((Finset.card_insert_le _ _).trans (by simp))
      omega
    exact eq_gridDiskCenter_of_diag_corners
      (Or.inr ⟨(mem_diskGridPoints_iff o _).mp h10, (mem_diskGridPoints_iff o _).mp h01⟩)

/-- Every closed unit disk contains exactly `1`, `2`, or `4` grid points (`main.tex:393-396`). -/
theorem card_diskGridPoints_mem (o : Point2) :
    (diskGridPoints o).card ∈ ({1, 2, 4} : Finset ℕ) := by
  have hpos : 1 ≤ (diskGridPoints o).card :=
    Finset.one_le_card.mpr (diskGridPoints_nonempty o)
  have hle : (diskGridPoints o).card ≤ 4 := card_diskGridPoints_le_four o
  have hne3 : (diskGridPoints o).card ≠ 3 := by
    intro h3
    have ho : o = gridDiskCenter (gridCell o) :=
      eq_gridDiskCenter_of_three_le_card_diskGridPoints o (by omega)
    have h4 : diskGridPoints o = cellCorners (gridCell o) := by
      classical
      apply Finset.Subset.antisymm (Finset.filter_subset _ _)
      intro c hc
      refine Finset.mem_filter.mpr ⟨hc, ?_⟩
      rw [ho, ← mem_gridDisk_iff]
      have hcorn := gridPoint_corners_mem_gridDisk (gridCell o).1 (gridCell o).2
      simp only [cellCorners, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact hcorn.1
      · exact hcorn.2.1
      · exact hcorn.2.2.1
      · exact hcorn.2.2.2
    rw [h4, card_cellCorners] at h3
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-! ### Grid Cells Intersected by a Unit Disk (`main.tex:395-416`) -/

/-- The $3 \times 3$ block of grid cells centered at `c = (i, j)`. -/
def cellNeighborhood (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  ({c.1 - 1, c.1, c.1 + 1} : Finset ℤ) ×ˢ ({c.2 - 1, c.2, c.2 + 1} : Finset ℤ)

/-- Characterization of membership in the $3 \times 3$ cell neighborhood `cellNeighborhood c`. -/
theorem mem_cellNeighborhood_iff (c d : ℤ × ℤ) :
    d ∈ cellNeighborhood c ↔ |c.1 - d.1| ≤ 1 ∧ |c.2 - d.2| ≤ 1 := by
  simp only [cellNeighborhood, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, abs_le]
  omega

/-- Every $3 \times 3$ cell neighborhood has cardinality `9`. -/
theorem card_cellNeighborhood (c : ℤ × ℤ) : (cellNeighborhood c).card = 9 := by
  rcases c with ⟨i, j⟩
  have h3 : ∀ z : ℤ, ({z - 1, z, z + 1} : Finset ℤ).card = 3 := fun z ↦ by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
  rw [cellNeighborhood, Finset.card_product, h3, h3]

/-- The finite set of $\sqrt{2}$-grid cells intersected by the closed unit disk centered at `o`. -/
noncomputable def diskHitCells (o : Point2) : Finset (ℤ × ℤ) := by
  classical
  exact (cellNeighborhood (gridCell o)).filter
    (fun c ↦ (Metric.closedBall o 1 ∩ gridCellSet c).Nonempty)

/-- A grid cell $\sigma(c)$ meets `Metric.closedBall o 1` if and only if `c ∈ diskHitCells o`. -/
theorem mem_diskHitCells_iff (o : Point2) (c : ℤ × ℤ) :
    c ∈ diskHitCells o ↔ (Metric.closedBall o 1 ∩ gridCellSet c).Nonempty := by
  classical
  simp only [diskHitCells, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨p, hpD, hpC⟩
  rw [mem_unitDisk_iff_coords] at hpD
  have ho := (mem_gridCellSet_coords o (gridCell o)).mp (mem_gridCellSet_self o)
  have hp := (mem_gridCellSet_coords p c).mp hpC
  set i := (gridCell o).1
  set j := (gridCell o).2
  have hs : 1 < Real.sqrt 2 := one_lt_sqrt_two
  have hdx : (p 0 - o 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 1 - o 1)]
  have hdy : (p 1 - o 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 0 - o 0)]
  have hx1 : i - 1 ≤ c.1 := by
    by_contra hlt
    have hle : (c.1 : ℝ) + 1 ≤ (i : ℝ) - 1 := by
      have : c.1 + 1 ≤ i - 1 := by omega
      exact_mod_cast this
    have hgap : Real.sqrt 2 < o 0 - p 0 := by nlinarith
    nlinarith
  have hx2 : c.1 ≤ i + 1 := by
    by_contra hlt
    have hge : (i : ℝ) + 2 ≤ (c.1 : ℝ) := by
      have : i + 2 ≤ c.1 := by omega
      exact_mod_cast this
    have hgap : Real.sqrt 2 < p 0 - o 0 := by nlinarith
    nlinarith
  have hy1 : j - 1 ≤ c.2 := by
    by_contra hlt
    have hle : (c.2 : ℝ) + 1 ≤ (j : ℝ) - 1 := by
      have : c.2 + 1 ≤ j - 1 := by omega
      exact_mod_cast this
    have hgap : Real.sqrt 2 < o 1 - p 1 := by nlinarith
    nlinarith
  have hy2 : c.2 ≤ j + 1 := by
    by_contra hlt
    have hge : (j : ℝ) + 2 ≤ (c.2 : ℝ) := by
      have : j + 2 ≤ c.2 := by omega
      exact_mod_cast this
    have hgap : Real.sqrt 2 < p 1 - o 1 := by nlinarith
    nlinarith
  rw [cellNeighborhood, Finset.mem_product]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

private lemma diskHitCells_exists_coords (o : Point2) (c : ℤ × ℤ) (h : c ∈ diskHitCells o) :
    ∃ p : Point2,
      (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 ≤ 1 ∧
      Real.sqrt 2 * (gridCell o).1 ≤ o 0 ∧ o 0 < Real.sqrt 2 * ((gridCell o).1 + 1) ∧
      Real.sqrt 2 * (gridCell o).2 ≤ o 1 ∧ o 1 < Real.sqrt 2 * ((gridCell o).2 + 1) ∧
      Real.sqrt 2 * c.1 ≤ p 0 ∧ p 0 < Real.sqrt 2 * (c.1 + 1) ∧
      Real.sqrt 2 * c.2 ≤ p 1 ∧ p 1 < Real.sqrt 2 * (c.2 + 1) := by
  obtain ⟨p, hpD, hpC⟩ := (mem_diskHitCells_iff o c).mp h
  rw [mem_unitDisk_iff_coords] at hpD
  have ho := (mem_gridCellSet_coords o (gridCell o)).mp (mem_gridCellSet_self o)
  have hp := (mem_gridCellSet_coords p c).mp hpC
  exact ⟨p, hpD, ho.1, ho.2.1, ho.2.2.1, ho.2.2.2, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩

private lemma ne_corner_hit_imp (o : Point2)
    (h : ((gridCell o).1 + 1, (gridCell o).2 + 1) ∈ diskHitCells o) :
    (o 0 - Real.sqrt 2 * ((gridCell o).1 + 1)) ^ 2 +
      (o 1 - Real.sqrt 2 * ((gridCell o).2 + 1)) ^ 2 ≤ 1 := by
  obtain ⟨p, hpD, hox1, hox2, hoy1, hoy2, hpx1, hpx2, hpy1, hpy2⟩ :=
    diskHitCells_exists_coords o _ h
  push_cast at hpx1 hpx2 hpy1 hpy2
  nlinarith

private lemma sw_corner_hit_imp (o : Point2)
    (h : ((gridCell o).1 - 1, (gridCell o).2 - 1) ∈ diskHitCells o) :
    (o 0 - Real.sqrt 2 * (gridCell o).1) ^ 2 +
      (o 1 - Real.sqrt 2 * (gridCell o).2) ^ 2 < 1 := by
  obtain ⟨p, hpD, hox1, hox2, hoy1, hoy2, hpx1, hpx2, hpy1, hpy2⟩ :=
    diskHitCells_exists_coords o _ h
  push_cast at hpx1 hpx2 hpy1 hpy2
  nlinarith

private lemma se_corner_hit_imp (o : Point2)
    (h : ((gridCell o).1 + 1, (gridCell o).2 - 1) ∈ diskHitCells o) :
    (o 0 - Real.sqrt 2 * ((gridCell o).1 + 1)) ^ 2 +
      (o 1 - Real.sqrt 2 * (gridCell o).2) ^ 2 < 1 := by
  obtain ⟨p, hpD, hox1, hox2, hoy1, hoy2, hpx1, hpx2, hpy1, hpy2⟩ :=
    diskHitCells_exists_coords o _ h
  push_cast at hpx1 hpx2 hpy1 hpy2
  nlinarith

private lemma nw_corner_hit_imp (o : Point2)
    (h : ((gridCell o).1 - 1, (gridCell o).2 + 1) ∈ diskHitCells o) :
    (o 0 - Real.sqrt 2 * (gridCell o).1) ^ 2 +
      (o 1 - Real.sqrt 2 * ((gridCell o).2 + 1)) ^ 2 < 1 := by
  obtain ⟨p, hpD, hox1, hox2, hoy1, hoy2, hpx1, hpx2, hpy1, hpy2⟩ :=
    diskHitCells_exists_coords o _ h
  push_cast at hpx1 hpx2 hpy1 hpy2
  nlinarith

/-- A unit disk cannot simultaneously intersect the northeast and southwest corner cells of the
$3 \times 3$ neighborhood around `gridCell o`. -/
theorem not_both_ne_sw_mem_diskHitCells (o : Point2) :
    ¬(((gridCell o).1 + 1, (gridCell o).2 + 1) ∈ diskHitCells o ∧
      ((gridCell o).1 - 1, (gridCell o).2 - 1) ∈ diskHitCells o) := by
  rintro ⟨hne, hsw⟩
  have h1 := ne_corner_hit_imp o hne
  have h2 := sw_corner_hit_imp o hsw
  nlinarith [sqrt_two_sq,
    sq_nonneg (o 0 - Real.sqrt 2 * (gridCell o).1 - Real.sqrt 2 / 2),
    sq_nonneg (o 1 - Real.sqrt 2 * (gridCell o).2 - Real.sqrt 2 / 2)]

/-- A unit disk cannot simultaneously intersect the southeast and northwest corner cells of the
$3 \times 3$ neighborhood around `gridCell o`. -/
theorem not_both_se_nw_mem_diskHitCells (o : Point2) :
    ¬(((gridCell o).1 + 1, (gridCell o).2 - 1) ∈ diskHitCells o ∧
      ((gridCell o).1 - 1, (gridCell o).2 + 1) ∈ diskHitCells o) := by
  rintro ⟨hse, hnw⟩
  have h1 := se_corner_hit_imp o hse
  have h2 := nw_corner_hit_imp o hnw
  nlinarith [sqrt_two_sq,
    sq_nonneg (o 0 - Real.sqrt 2 * (gridCell o).1 - Real.sqrt 2 / 2),
    sq_nonneg (o 1 - Real.sqrt 2 * (gridCell o).2 - Real.sqrt 2 / 2)]

/-- **Core Geometric Cell-Intersection Bound (`main.tex:395-416`)**: every closed unit disk in
$\mathbb{R}^2$ intersects at most `7` cells of the $\sqrt{2}$-grid $\Gamma$. -/
theorem card_diskHitCells_le_seven (o : Point2) : (diskHitCells o).card ≤ 7 := by
  set i := (gridCell o).1
  set j := (gridCell o).2
  have hsub : diskHitCells o ⊆ cellNeighborhood (i, j) := by
    intro c hc
    have : c ∈ cellNeighborhood (gridCell o) := by
      classical
      exact (Finset.mem_filter.mp hc).1
    exact this
  have hmiss1 : ∃ a ∈ cellNeighborhood (i, j),
      (a = (i + 1, j + 1) ∨ a = (i - 1, j - 1)) ∧ a ∉ diskHitCells o := by
    by_cases hne : (i + 1, j + 1) ∈ diskHitCells o
    · refine ⟨(i - 1, j - 1), ?_, Or.inr rfl,
        fun hsw ↦ not_both_ne_sw_mem_diskHitCells o ⟨hne, hsw⟩⟩
      simp [cellNeighborhood]
    · refine ⟨(i + 1, j + 1), ?_, Or.inl rfl, hne⟩
      simp [cellNeighborhood]
  have hmiss2 : ∃ b ∈ cellNeighborhood (i, j),
      (b = (i + 1, j - 1) ∨ b = (i - 1, j + 1)) ∧ b ∉ diskHitCells o := by
    by_cases hse : (i + 1, j - 1) ∈ diskHitCells o
    · refine ⟨(i - 1, j + 1), ?_, Or.inr rfl,
        fun hnw ↦ not_both_se_nw_mem_diskHitCells o ⟨hse, hnw⟩⟩
      simp [cellNeighborhood]
    · refine ⟨(i + 1, j - 1), ?_, Or.inl rfl, hse⟩
      simp [cellNeighborhood]
  rcases hmiss1 with ⟨a, haN, haE, haOut⟩
  rcases hmiss2 with ⟨b, hbN, hbE, hbOut⟩
  have hab : a ≠ b := by
    rcases haE with rfl | rfl <;> rcases hbE with rfl | rfl <;>
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      omega
  have hsub2 : diskHitCells o ⊆ ((cellNeighborhood (i, j)).erase a).erase b := by
    intro c hc
    exact Finset.mem_erase.mpr ⟨fun hcb ↦ hbOut (hcb ▸ hc),
      Finset.mem_erase.mpr ⟨fun hca ↦ haOut (hca ▸ hc), hsub hc⟩⟩
  have hbIn : b ∈ (cellNeighborhood (i, j)).erase a := Finset.mem_erase.mpr ⟨hab.symm, hbN⟩
  calc (diskHitCells o).card
      ≤ (((cellNeighborhood (i, j)).erase a).erase b).card := Finset.card_le_card hsub2
    _ = ((cellNeighborhood (i, j)).erase a).card - 1 := Finset.card_erase_of_mem hbIn
    _ = (cellNeighborhood (i, j)).card - 1 - 1 := by rw [Finset.card_erase_of_mem haN]
    _ = 7 := by rw [card_cellNeighborhood]

/-- **Case 3 of Theorem 1 (`main.tex:413`)**: when a unit disk contains `4` grid points, it equals
`gridDisk (gridCell o)` and intersects exactly `6` grid cells. -/
theorem card_diskHitCells_eq_six_of_four_gridPoints (o : Point2)
    (h4 : (diskGridPoints o).card = 4) :
    (diskHitCells o).card = 6 := by
  have ho : o = gridDiskCenter (gridCell o) :=
    eq_gridDiskCenter_of_three_le_card_diskGridPoints o (by omega)
  set i := (gridCell o).1
  set j := (gridCell o).2
  have hspos : 0 < Real.sqrt 2 := sqrt_two_pos
  have hinv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    field_simp [ne_of_gt hspos]
    linarith [sqrt_two_sq]
  have hox : o 0 = Real.sqrt 2 * i + Real.sqrt 2 / 2 := by
    rw [ho, gridDiskCenter_zero, hinv]
  have hoy : o 1 = Real.sqrt 2 * j + Real.sqrt 2 / 2 := by
    rw [ho, gridDiskCenter_one, hinv]
  have hnot_sw : (i - 1, j - 1) ∉ diskHitCells o := fun h ↦ by
    have hlt := sw_corner_hit_imp o h
    nlinarith [sqrt_two_sq, hox, hoy]
  have hnot_se : (i + 1, j - 1) ∉ diskHitCells o := fun h ↦ by
    have hlt := se_corner_hit_imp o h
    nlinarith [sqrt_two_sq, hox, hoy]
  have hnot_nw : (i - 1, j + 1) ∉ diskHitCells o := fun h ↦ by
    have hlt := nw_corner_hit_imp o h
    nlinarith [sqrt_two_sq, hox, hoy]
  have heq : diskHitCells o =
      {(i, j), (i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1), (i + 1, j + 1)} := by
    apply Finset.Subset.antisymm
    · intro c hc
      have hN : c ∈ cellNeighborhood (i, j) := by
        classical
        exact (Finset.mem_filter.mp hc).1
      rw [cellNeighborhood, Finset.mem_product] at hN
      simp only [Finset.mem_insert, Finset.mem_singleton] at hN ⊢
      rcases c with ⟨a, b⟩
      rcases hN with ⟨ha, hb⟩
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd hc hnot_sw
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd hc hnot_nw
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact absurd hc hnot_se
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · intro c hc
      rw [mem_diskHitCells_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨o, Metric.mem_closedBall_self zero_le_one, mem_gridCellSet_self o⟩
      · refine ⟨mkPoint (Real.sqrt 2 * (i + 1)) (o 1), ?_, ?_⟩
        · rw [mem_unitDisk_iff_coords, mkPoint_zero, mkPoint_one]
          nlinarith [sqrt_two_sq, hox]
        · rw [mem_gridCellSet_coords, mkPoint_zero, mkPoint_one]
          push_cast
          exact ⟨le_rfl, by nlinarith [hspos], by nlinarith [hspos, hoy], by nlinarith [hspos, hoy]⟩
      · refine ⟨mkPoint (Real.sqrt 2 * i - 1 / 10) (o 1), ?_, ?_⟩
        · rw [mem_unitDisk_iff_coords, mkPoint_zero, mkPoint_one]
          nlinarith [sqrt_two_sq, hox, sqrt_two_lt_three_halves]
        · rw [mem_gridCellSet_coords, mkPoint_zero, mkPoint_one]
          push_cast
          exact ⟨by nlinarith [one_lt_sqrt_two], by linarith,
            by nlinarith [hspos, hoy], by nlinarith [hspos, hoy]⟩
      · refine ⟨mkPoint (o 0) (Real.sqrt 2 * (j + 1)), ?_, ?_⟩
        · rw [mem_unitDisk_iff_coords, mkPoint_zero, mkPoint_one]
          nlinarith [sqrt_two_sq, hoy]
        · rw [mem_gridCellSet_coords, mkPoint_zero, mkPoint_one]
          push_cast
          exact ⟨by nlinarith [hspos, hox], by nlinarith [hspos, hox], le_rfl, by nlinarith [hspos]⟩
      · refine ⟨mkPoint (o 0) (Real.sqrt 2 * j - 1 / 10), ?_, ?_⟩
        · rw [mem_unitDisk_iff_coords, mkPoint_zero, mkPoint_one]
          nlinarith [sqrt_two_sq, hoy, sqrt_two_lt_three_halves]
        · rw [mem_gridCellSet_coords, mkPoint_zero, mkPoint_one]
          push_cast
          exact ⟨by nlinarith [hspos, hox], by nlinarith [hspos, hox],
            by nlinarith [one_lt_sqrt_two], by linarith⟩
      · refine ⟨gridPoint (i + 1, j + 1), ?_, ?_⟩
        · rw [ho, ← mem_gridDisk_iff]
          exact (gridPoint_corners_mem_gridDisk i j).2.2.2
        · rw [mem_gridCellSet_coords, gridPoint_zero, gridPoint_one]
          push_cast
          exact ⟨le_rfl, by nlinarith [hspos], le_rfl, by nlinarith [hspos]⟩
  rw [heq]
  repeat rw [Finset.card_insert_of_notMem]
  · simp
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega

/-- **Corrected sharp Case 1 bound (`main.tex:406`)**: when a unit disk contains exactly `1` grid
point, it intersects at most `6` grid cells (sharpening the `4`-disk claim in `main.tex:406`, which
is refuted by `singleGridPoint_disk_six_cells_counterexample`). -/
theorem card_diskHitCells_le_six_of_one_gridPoint (o : Point2)
    (h1 : (diskGridPoints o).card = 1) :
    (diskHitCells o).card ≤ 6 := by
  set i := (gridCell o).1
  set j := (gridCell o).2
  let cornerCells : Finset (ℤ × ℤ) :=
    {(i + 1, j + 1), (i - 1, j - 1), (i + 1, j - 1), (i - 1, j + 1)}
  let hitCorners : Finset (ℤ × ℤ) := diskHitCells o ∩ cornerCells
  let mapCorner : ℤ × ℤ → ℤ × ℤ := fun c ↦
    if c.1 = i + 1 then
      if c.2 = j + 1 then (i + 1, j + 1) else (i + 1, j)
    else
      if c.2 = j + 1 then (i, j + 1) else (i, j)
  have hmaps : ∀ c ∈ hitCorners, mapCorner c ∈ diskGridPoints o := by
    intro c hc
    have hhit : c ∈ diskHitCells o := (Finset.mem_inter.mp hc).1
    have hcor : c ∈ cornerCells := (Finset.mem_inter.mp hc).2
    simp only [cornerCells, Finset.mem_insert, Finset.mem_singleton] at hcor
    rcases hcor with rfl | rfl | rfl | rfl
    · have hm : mapCorner (i + 1, j + 1) = (i + 1, j + 1) := by
        simp [mapCorner]
      rw [hm, mem_diskGridPoints_iff, mem_unitDisk_iff_coords, gridPoint_zero, gridPoint_one]
      push_cast
      have hne := ne_corner_hit_imp o hhit
      nlinarith
    · have hm : mapCorner (i - 1, j - 1) = (i, j) := by
        simp only [mapCorner]
        have hne1 : i - 1 ≠ i + 1 := by omega
        have hne2 : j - 1 ≠ j + 1 := by omega
        simp [hne1, hne2]
      rw [hm, mem_diskGridPoints_iff, mem_unitDisk_iff_coords, gridPoint_zero, gridPoint_one]
      have hsw := sw_corner_hit_imp o hhit
      nlinarith
    · have hm : mapCorner (i + 1, j - 1) = (i + 1, j) := by
        simp only [mapCorner]
        have hne2 : j - 1 ≠ j + 1 := by omega
        simp [hne2]
      rw [hm, mem_diskGridPoints_iff, mem_unitDisk_iff_coords, gridPoint_zero, gridPoint_one]
      push_cast
      have hse := se_corner_hit_imp o hhit
      nlinarith
    · have hm : mapCorner (i - 1, j + 1) = (i, j + 1) := by
        simp only [mapCorner]
        have hne1 : i - 1 ≠ i + 1 := by omega
        simp [hne1]
      rw [hm, mem_diskGridPoints_iff, mem_unitDisk_iff_coords, gridPoint_zero, gridPoint_one]
      push_cast
      have hnw := nw_corner_hit_imp o hhit
      nlinarith
  have hinj : Set.InjOn mapCorner hitCorners := by
    intro c₁ hc₁ c₂ hc₂ heq
    have h1c : c₁ ∈ cornerCells := (Finset.mem_inter.mp hc₁).2
    have h2c : c₂ ∈ cornerCells := (Finset.mem_inter.mp hc₂).2
    simp only [cornerCells, Finset.mem_insert, Finset.mem_singleton] at h1c h2c
    have hne1 : i - 1 ≠ i + 1 := by omega
    have hne2 : j - 1 ≠ j + 1 := by omega
    rcases h1c with rfl | rfl | rfl | rfl <;> rcases h2c with rfl | rfl | rfl | rfl <;>
      simp only [mapCorner, hne1, hne2, ↓reduceIte, Prod.mk.injEq] at heq ⊢ <;> omega
  have hhit_le : hitCorners.card ≤ 1 := by
    calc hitCorners.card
        = (hitCorners.image mapCorner).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (diskGridPoints o).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ = 1 := h1
  let nonCorners : Finset (ℤ × ℤ) :=
    {(i, j), (i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)}
  have hsplit : diskHitCells o ⊆ hitCorners ∪ nonCorners := by
    intro c hc
    have hN : c ∈ cellNeighborhood (i, j) := by
      classical
      exact (Finset.mem_filter.mp hc).1
    rw [cellNeighborhood, Finset.mem_product] at hN
    simp only [Finset.mem_insert, Finset.mem_singleton] at hN
    rcases c with ⟨a, b⟩
    rcases hN with ⟨ha, hb⟩
    rw [Finset.mem_union]
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact Or.inl (Finset.mem_inter.mpr ⟨hc, by simp [cornerCells]⟩)
    · exact Or.inr (by simp [nonCorners])
    · exact Or.inl (Finset.mem_inter.mpr ⟨hc, by simp [cornerCells]⟩)
    · exact Or.inr (by simp [nonCorners])
    · exact Or.inr (by simp [nonCorners])
    · exact Or.inr (by simp [nonCorners])
    · exact Or.inl (Finset.mem_inter.mpr ⟨hc, by simp [cornerCells]⟩)
    · exact Or.inr (by simp [nonCorners])
    · exact Or.inl (Finset.mem_inter.mpr ⟨hc, by simp [cornerCells]⟩)
  have hnc_card : nonCorners.card ≤ 5 := by
    dsimp only [nonCorners]
    have h1 := Finset.card_insert_le (i, j) {(i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)}
    have h2 := Finset.card_insert_le (i + 1, j) {(i - 1, j), (i, j + 1), (i, j - 1)}
    have h3 := Finset.card_insert_le (i - 1, j) {(i, j + 1), (i, j - 1)}
    have h4 := Finset.card_insert_le (i, j + 1) ({(i, j - 1)} : Finset (ℤ × ℤ))
    have h5 : ({(i, j - 1)} : Finset (ℤ × ℤ)).card = 1 := Finset.card_singleton _
    omega
  calc (diskHitCells o).card
      ≤ (hitCorners ∪ nonCorners).card := Finset.card_le_card hsplit
    _ ≤ hitCorners.card + nonCorners.card := Finset.card_union_le _ _
    _ ≤ 1 + 5 := Nat.add_le_add hhit_le hnc_card
    _ = 6 := rfl

/-- **Formalization Note Counterexample (`main.tex:406`)**: the unit disk centered at `(1/2, 1/2)`
contains the unique grid point `p(0, 0)`, yet intersects `6` distinct grid cells and causes
`FastCover` to place `6` grid-disks on a `6`-point subset of the disk, disproving the intermediate
`4`-disk claim in the proof at `main.tex:406` (while `Theorem 1` itself remains true). -/
theorem singleGridPoint_disk_six_cells_counterexample :
    let o : Point2 := mkPoint (1 / 2) (1 / 2)
    diskGridPoints o = {(0, 0)} ∧
    (diskGridPoints o).card = 1 ∧
    ∃ P : Finset Point2,
      (∀ p ∈ P, p ∈ Metric.closedBall o 1) ∧
      (fastCover P).card = 6 ∧
      (diskHitCells o).card = 6 := by
  intro o
  have ho_cell : gridCell o = (0, 0) := by
    rw [gridCell_eq_iff]
    simp only [o, mkPoint_zero, mkPoint_one, Int.cast_zero, mul_zero, zero_add, mul_one]
    exact ⟨by norm_num, by linarith [one_lt_sqrt_two], by norm_num, by linarith [one_lt_sqrt_two]⟩
  have hgp : diskGridPoints o = {(0, 0)} := by
    ext c
    rw [mem_diskGridPoints_iff, Finset.mem_singleton]
    constructor
    · intro hmem
      have hcorn : c ∈ cellCorners (0, 0) := by
        classical
        rw [← ho_cell]
        exact (Finset.mem_filter.mp ((mem_diskGridPoints_iff o c).mpr hmem)).1
      rw [mem_unitDisk_iff_coords, gridPoint_zero, gridPoint_one] at hmem
      simp only [o, mkPoint_zero, mkPoint_one] at hmem
      simp only [cellCorners, Finset.mem_insert, Finset.mem_singleton] at hcorn
      rcases hcorn with rfl | rfl | rfl | rfl
      · rfl
      · exfalso
        simp only [zero_add, Int.cast_one, mul_one, Int.cast_zero, mul_zero] at hmem
        nlinarith [sqrt_two_sq, seven_fifths_lt_sqrt_two]
      · exfalso
        simp only [zero_add, Int.cast_one, mul_one, Int.cast_zero, mul_zero] at hmem
        nlinarith [sqrt_two_sq, seven_fifths_lt_sqrt_two]
      · exfalso
        simp only [zero_add, Int.cast_one, mul_one] at hmem
        nlinarith [sqrt_two_sq, seven_fifths_lt_sqrt_two]
    · rintro rfl
      rw [mem_unitDisk_iff_coords, gridPoint_zero, gridPoint_one]
      simp only [o, mkPoint_zero, mkPoint_one, Int.cast_zero, mul_zero]
      norm_num
  refine ⟨hgp, by rw [hgp, Finset.card_singleton], ?_⟩
  classical
  let p0 : Point2 := mkPoint (1 / 2) (1 / 2)
  let p1 : Point2 := mkPoint (-1 / 10) (1 / 2)
  let p2 : Point2 := mkPoint (1 / 2) (-1 / 10)
  let p3 : Point2 := mkPoint (-1 / 10) (-1 / 10)
  let p4 : Point2 := mkPoint (Real.sqrt 2) (1 / 2)
  let p5 : Point2 := mkPoint (1 / 2) (Real.sqrt 2)
  let P : Finset Point2 := {p0, p1, p2, p3, p4, p5}
  have hc0 : gridCell p0 = (0, 0) := ho_cell
  have hc1 : gridCell p1 = (-1, 0) := by
    rw [gridCell_eq_iff]
    simp only [p1, mkPoint_zero, mkPoint_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
      mul_zero, zero_add, mul_one, neg_add_cancel]
    exact ⟨by linarith [one_lt_sqrt_two], by norm_num, by norm_num, by linarith [one_lt_sqrt_two]⟩
  have hc2 : gridCell p2 = (0, -1) := by
    rw [gridCell_eq_iff]
    simp only [p2, mkPoint_zero, mkPoint_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
      mul_zero, zero_add, mul_one, neg_add_cancel]
    exact ⟨by norm_num, by linarith [one_lt_sqrt_two], by linarith [one_lt_sqrt_two], by norm_num⟩
  have hc3 : gridCell p3 = (-1, -1) := by
    rw [gridCell_eq_iff]
    simp only [p3, mkPoint_zero, mkPoint_one, Int.cast_neg, Int.cast_one,
      mul_neg, mul_one, neg_add_cancel, mul_zero]
    exact ⟨by linarith [one_lt_sqrt_two], by norm_num, by linarith [one_lt_sqrt_two], by norm_num⟩
  have hc4 : gridCell p4 = (1, 0) := by
    rw [gridCell_eq_iff]
    simp only [p4, mkPoint_zero, mkPoint_one, Int.cast_one, Int.cast_zero,
      mul_zero, zero_add, mul_one]
    exact ⟨le_rfl, by linarith [sqrt_two_pos], by norm_num, by linarith [one_lt_sqrt_two]⟩
  have hc5 : gridCell p5 = (0, 1) := by
    rw [gridCell_eq_iff]
    simp only [p5, mkPoint_zero, mkPoint_one, Int.cast_one, Int.cast_zero,
      mul_zero, zero_add, mul_one]
    exact ⟨by norm_num, by linarith [one_lt_sqrt_two], le_rfl, by linarith [sqrt_two_pos]⟩
  have hPin : ∀ p ∈ P, p ∈ Metric.closedBall o 1 := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [mem_unitDisk_iff_coords]
      simp only [o, p0, p1, p2, p3, p4, p5, mkPoint_zero, mkPoint_one]
      nlinarith [sqrt_two_sq, sqrt_two_lt_three_halves, one_lt_sqrt_two]
  have hcells : fastCoverCells P = {(0, 0), (-1, 0), (0, -1), (-1, -1), (1, 0), (0, 1)} := by
    simp only [P, fastCoverCells_insert, fastCoverCells_singleton, hc0, hc1, hc2, hc3, hc4, hc5]
  have hfc_card : (fastCover P).card = 6 := by
    rw [fastCover_card_eq_cells_card, hcells]
    decide
  have hsub_hit : fastCoverCells P ⊆ diskHitCells o := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := mem_fastCoverCells_iff.mp hc
    exact (mem_diskHitCells_iff o (gridCell p)).mpr ⟨p, hPin p hp, mem_gridCellSet_self p⟩
  have hhit_ge : 6 ≤ (diskHitCells o).card := by
    have := Finset.card_le_card hsub_hit
    rw [← fastCover_card_eq_cells_card, hfc_card] at this
    exact this
  have hhit_le : (diskHitCells o).card ≤ 6 :=
    card_diskHitCells_le_six_of_one_gridPoint o (by rw [hgp, Finset.card_singleton])
  exact ⟨P, hPin, hfc_card, le_antisymm hhit_le hhit_ge⟩

/-! ### Theorem 1 (Part 1): 7-Approximation Upper Bound (`main.tex:386-388`) -/

/-- For any valid unit disk cover `C` of `P`, `FastCover` places at most `7 * C.card` disks
(`main.tex:395-416`). -/
theorem fastCover_card_le_seven_mul_cover {P C : Finset Point2} (hC : IsUnitDiskCover P C) :
    (fastCover P).card ≤ 7 * C.card := by
  classical
  have hsub : fastCoverCells P ⊆ C.biUnion diskHitCells := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := mem_fastCoverCells_iff.mp hc
    obtain ⟨o, hoC, hpo⟩ := (isUnitDiskCover_iff P C).mp hC p hp
    exact Finset.mem_biUnion.mpr
      ⟨o, hoC, (mem_diskHitCells_iff o (gridCell p)).mpr ⟨p, hpo, mem_gridCellSet_self p⟩⟩
  calc (fastCover P).card
      = (fastCoverCells P).card := fastCover_card_eq_cells_card P
    _ ≤ (C.biUnion diskHitCells).card := Finset.card_le_card hsub
    _ ≤ ∑ o ∈ C, (diskHitCells o).card := Finset.card_biUnion_le
    _ ≤ ∑ _o ∈ C, 7 := Finset.sum_le_sum (fun o _ ↦ card_diskHitCells_le_seven o)
    _ = 7 * C.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Theorem 1 (Approximation Ratio, `main.tex:386-388`)**: `FastCover` produces a valid unit
disk cover of `P` of size at most `7 * optUnitDiskCover P`. -/
theorem fastCover_seven_approx (P : Finset Point2) :
    IsUnitDiskCover P (fastCover P) ∧ (fastCover P).card ≤ 7 * optUnitDiskCover P := by
  obtain ⟨C, hcard, hcov⟩ := exists_optUnitDiskCover P
  refine ⟨isUnitDiskCover_fastCover P, ?_⟩
  rw [← hcard]
  exact fastCover_card_le_seven_mul_cover hcov

/-! ### Theorem 1 (Part 3): 7-Approximation Tightness (`main.tex:387, 434-438`) -/

/-- Center of the single optimal unit disk covering the `7`-point tightness gadget. -/
noncomputable def tightGadgetCenter : Point2 :=
  mkPoint (1 / 2) (7 / 10)

/-- The `7`-point gadget `Q` covered by a single unit disk `Metric.closedBall tightGadgetCenter 1`
for which `FastCover` places `7` distinct grid-disks (`main.tex:434-435`). -/
noncomputable def tightGadget : Finset Point2 := by
  classical
  exact {
    mkPoint (1 / 2) (7 / 10),
    mkPoint (3 / 2) (7 / 10),
    mkPoint (-1 / 10) (7 / 10),
    mkPoint (1 / 2) (3 / 2),
    mkPoint (1 / 2) (-1 / 10),
    mkPoint (-1 / 10) (3 / 2),
    mkPoint (-1 / 10) (-1 / 10)
  }

/-- Horizontal grid-aligned translation by `3 * √2 * k`. -/
noncomputable def shiftGridX (k : ℤ) (p : Point2) : Point2 :=
  mkPoint (p 0 + Real.sqrt 2 * (3 * k)) (p 1)

/-- The `7n`-element pointset `⋃_{k=0}^{n-1} shiftGridX k '' tightGadget` establishing tightness of
the `7`-approximation factor for every `n ≥ 1` (`main.tex:387, 434-438`). -/
noncomputable def tightPointSet (n : ℕ) : Finset Point2 := by
  classical
  exact (Finset.range n).biUnion (fun k ↦ tightGadget.image (shiftGridX (k : ℤ)))

private lemma tightGadget_cells :
    fastCoverCells tightGadget =
      {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (-1, 1), (-1, -1)} := by
  classical
  have h1 : gridCell (mkPoint (1 / 2) (7 / 10)) = (0, 0) := by
    rw [gridCell_eq_iff]
    simp only [mkPoint_zero, mkPoint_one, Int.cast_zero, mul_zero, zero_add, mul_one]
    exact ⟨by norm_num, by linarith [one_lt_sqrt_two], by norm_num, by linarith [one_lt_sqrt_two]⟩
  have h2 : gridCell (mkPoint (3 / 2) (7 / 10)) = (1, 0) := by
    rw [gridCell_eq_iff]
    simp only [mkPoint_zero, mkPoint_one, Int.cast_one, Int.cast_zero, mul_zero, zero_add, mul_one]
    exact ⟨by linarith [sqrt_two_lt_three_halves], by linarith [one_lt_sqrt_two],
      by norm_num, by linarith [one_lt_sqrt_two]⟩
  have h3 : gridCell (mkPoint (-1 / 10) (7 / 10)) = (-1, 0) := by
    rw [gridCell_eq_iff]
    simp only [mkPoint_zero, mkPoint_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
      mul_zero, zero_add, mul_one, neg_add_cancel]
    exact ⟨by linarith [one_lt_sqrt_two], by norm_num, by norm_num, by linarith [one_lt_sqrt_two]⟩
  have h4 : gridCell (mkPoint (1 / 2) (3 / 2)) = (0, 1) := by
    rw [gridCell_eq_iff]
    simp only [mkPoint_zero, mkPoint_one, Int.cast_one, Int.cast_zero, mul_zero, zero_add, mul_one]
    exact ⟨by norm_num, by linarith [one_lt_sqrt_two],
      by linarith [sqrt_two_lt_three_halves], by linarith [one_lt_sqrt_two]⟩
  have h5 : gridCell (mkPoint (1 / 2) (-1 / 10)) = (0, -1) := by
    rw [gridCell_eq_iff]
    simp only [mkPoint_zero, mkPoint_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
      mul_zero, zero_add, mul_one, neg_add_cancel]
    exact ⟨by norm_num, by linarith [one_lt_sqrt_two], by linarith [one_lt_sqrt_two], by norm_num⟩
  have h6 : gridCell (mkPoint (-1 / 10) (3 / 2)) = (-1, 1) := by
    rw [gridCell_eq_iff]
    simp only [mkPoint_zero, mkPoint_one, Int.cast_neg, Int.cast_one,
      mul_neg, mul_one, neg_add_cancel, mul_zero]
    exact ⟨by linarith [one_lt_sqrt_two], by norm_num,
      by linarith [sqrt_two_lt_three_halves], by linarith [one_lt_sqrt_two]⟩
  have h7 : gridCell (mkPoint (-1 / 10) (-1 / 10)) = (-1, -1) := by
    rw [gridCell_eq_iff]
    simp only [mkPoint_zero, mkPoint_one, Int.cast_neg, Int.cast_one,
      mul_neg, mul_one, neg_add_cancel, mul_zero]
    exact ⟨by linarith [one_lt_sqrt_two], by norm_num, by linarith [one_lt_sqrt_two], by norm_num⟩
  simp only [tightGadget, fastCoverCells_insert, fastCoverCells_singleton,
    h1, h2, h3, h4, h5, h6, h7]

private lemma tightGadget_covered :
    ∀ p ∈ tightGadget, p ∈ Metric.closedBall tightGadgetCenter 1 := by
  classical
  intro p hp
  simp only [tightGadget, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · rw [mem_unitDisk_iff_coords]
    simp only [tightGadgetCenter, mkPoint_zero, mkPoint_one]
    norm_num

private lemma tightGadget_card : tightGadget.card = 7 := by
  have hle : tightGadget.card ≤ 7 := by
    classical
    dsimp only [tightGadget]
    repeat apply (Finset.card_insert_le _ _).trans; apply Nat.add_le_add_right
    exact le_rfl
  have hge : 7 ≤ tightGadget.card := by
    have h7 : (fastCoverCells tightGadget).card = 7 := by
      rw [tightGadget_cells]
      decide
    rw [← h7]
    exact fastCoverCells_card_le_card tightGadget
  exact le_antisymm hle hge

private lemma gridCell_shiftGridX (k : ℤ) (p : Point2) :
    gridCell (shiftGridX k p) = ((gridCell p).1 + 3 * k, (gridCell p).2) := by
  have h := gridCell_shift_x p (3 * k)
  simpa [shiftGridX] using h

private lemma dist_shiftGridX (k : ℤ) (p q : Point2) :
    dist (shiftGridX k p) (shiftGridX k q) = dist p q := by
  have hsq : dist (shiftGridX k p) (shiftGridX k q) ^ 2 = dist p q ^ 2 := by
    rw [dist_sq_eq_coords, dist_sq_eq_coords]
    simp only [shiftGridX, mkPoint_zero, mkPoint_one]
    ring
  nlinarith [dist_nonneg (x := shiftGridX k p) (y := shiftGridX k q),
    dist_nonneg (x := p) (y := q)]

/-- The `7`-point gadget `tightGadget` is covered by `1` unit disk, yet `FastCover` places `7`
grid-disks (`main.tex:434-435`). -/
theorem tightGadget_props :
    tightGadget.card = 7 ∧
    optUnitDiskCover tightGadget = 1 ∧
    (fastCover tightGadget).card = 7 := by
  have hopt_le : optUnitDiskCover tightGadget ≤ 1 := by
    have hcov : IsUnitDiskCover tightGadget {tightGadgetCenter} :=
      (isUnitDiskCover_iff _ _).mpr fun p hp ↦
        ⟨tightGadgetCenter, Finset.mem_singleton_self _, tightGadget_covered p hp⟩
    exact (optUnitDiskCover_le hcov).trans (by simp)
  have hopt_ge : 1 ≤ optUnitDiskCover tightGadget := by
    have hmem : tightGadgetCenter ∈ tightGadget := by
      classical
      simp [tightGadget, tightGadgetCenter]
    have hfar : ∀ p ∈ ({tightGadgetCenter} : Finset Point2),
        ∀ q ∈ ({tightGadgetCenter} : Finset Point2), p ≠ q → 2 < dist p q := by
      intro p hp q hq hpq
      simp only [Finset.mem_singleton] at hp hq
      exact absurd (hp.trans hq.symm) hpq
    simpa using card_le_optUnitDiskCover_of_far (Finset.singleton_subset_iff.mpr hmem) hfar
  have hfc : (fastCover tightGadget).card = 7 := by
    rw [fastCover_card_eq_cells_card, tightGadget_cells]
    decide
  exact ⟨tightGadget_card, le_antisymm hopt_le hopt_ge, hfc⟩

private lemma tightPointSet_cells_card (n : ℕ) :
    (fastCoverCells (tightPointSet n)).card = 7 * n := by
  classical
  have hcells_eq :
      fastCoverCells (tightPointSet n) =
        (Finset.range n).biUnion
          (fun k ↦ (fastCoverCells tightGadget).image (fun c ↦ (c.1 + 3 * (k : ℤ), c.2))) := by
    ext c
    simp only [mem_fastCoverCells_iff, tightPointSet, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_range]
    constructor
    · rintro ⟨q, ⟨k, hk, p, hp, rfl⟩, rfl⟩
      exact ⟨k, hk, gridCell p, ⟨p, hp, rfl⟩, (gridCell_shiftGridX k p).symm⟩
    · rintro ⟨k, hk, c', ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨shiftGridX k p, ⟨k, hk, p, hp, rfl⟩, gridCell_shiftGridX k p⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ)
      (fun k ↦ (fastCoverCells tightGadget).image (fun c ↦ (c.1 + 3 * (k : ℤ), c.2))) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    rcases Finset.mem_image.mp hc1 with ⟨c₁, hc₁, rfl⟩
    rcases Finset.mem_image.mp hc2 with ⟨c₂, hc₂, heq⟩
    rw [tightGadget_cells] at hc₁ hc₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
    have hf : c₁.1 + 3 * (k₁ : ℤ) = c₂.1 + 3 * (k₂ : ℤ) := congrArg Prod.fst heq.symm
    have h1 : -1 ≤ c₁.1 ∧ c₁.1 ≤ 1 := by
      rcases hc₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h2 : -1 ≤ c₂.1 ∧ c₂.1 ≤ 1 := by
      rcases hc₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    omega
  rw [hcells_eq, Finset.card_biUnion hdisj]
  have hterm : ∀ k ∈ Finset.range n,
      ((fastCoverCells tightGadget).image (fun c ↦ (c.1 + 3 * (k : ℤ), c.2))).card = 7 := by
    intro k _
    rw [Finset.card_image_of_injective]
    · rw [tightGadget_cells]; decide
    · intro a b hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (by omega) hab.2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

private lemma tightPointSet_opt (n : ℕ) : optUnitDiskCover (tightPointSet n) = n := by
  classical
  let C : Finset Point2 :=
    (Finset.range n).image (fun k : ℕ ↦ shiftGridX (k : ℤ) tightGadgetCenter)
  have hcov : IsUnitDiskCover (tightPointSet n) C := by
    rw [isUnitDiskCover_iff]
    intro q hq
    simp only [tightPointSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hq
    rcases hq with ⟨k, hk, p, hp, rfl⟩
    refine ⟨shiftGridX (k : ℤ) tightGadgetCenter,
      Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_shiftGridX]
    exact Metric.mem_closedBall.mp (tightGadget_covered p hp)
  have hopt_le : optUnitDiskCover (tightPointSet n) ≤ n := by
    calc optUnitDiskCover (tightPointSet n) ≤ C.card := optUnitDiskCover_le hcov
      _ ≤ (Finset.range n).card := Finset.card_image_le
      _ = n := Finset.card_range n
  have hCsub : C ⊆ tightPointSet n := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
    simp only [tightPointSet, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨k, hk, tightGadgetCenter, by simp [tightGadget, tightGadgetCenter], rfl⟩
  have hCinj : Set.InjOn (fun k : ℕ ↦ shiftGridX (k : ℤ) tightGadgetCenter)
      (↑(Finset.range n) : Set ℕ) := by
    intro k₁ _ k₂ _ heq
    have hx := congrArg (fun p : Point2 ↦ p 0) heq
    simp only [shiftGridX, mkPoint_zero] at hx
    have hs : Real.sqrt 2 ≠ 0 := ne_of_gt sqrt_two_pos
    have hk : (3 * (k₁ : ℤ) : ℝ) = (3 * (k₂ : ℤ) : ℝ) := mul_left_cancel₀ hs (by linarith)
    push_cast at hk
    have hk' : (k₁ : ℝ) = (k₂ : ℝ) := by linarith
    exact Nat.cast_injective hk'
  have hCcard : C.card = n := by
    rw [Finset.card_image_of_injOn hCinj, Finset.card_range]
  have hfar : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → 2 < dist p q := by
    intro p hp q hq hpq
    rcases Finset.mem_image.mp hp with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨k₂, _, rfl⟩
    have hkne : k₁ ≠ k₂ := fun h ↦ hpq (by rw [h])
    have hdist_sq : 4 < dist (shiftGridX k₁ tightGadgetCenter)
        (shiftGridX k₂ tightGadgetCenter) ^ 2 := by
      rw [dist_sq_eq_coords]
      simp only [shiftGridX, mkPoint_zero, mkPoint_one, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      have hsq_diff : (1 : ℝ) ≤ ((k₁ : ℝ) - (k₂ : ℝ)) ^ 2 := by
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · have h1 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
          nlinarith
        · have h1 : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
          nlinarith
      have hcalc : (tightGadgetCenter 0 + Real.sqrt 2 * (3 * (k₁ : ℤ)) -
          (tightGadgetCenter 0 + Real.sqrt 2 * (3 * (k₂ : ℤ)))) ^ 2 =
          18 * ((k₁ : ℝ) - (k₂ : ℝ)) ^ 2 := by
        push_cast
        have h1 : tightGadgetCenter 0 + Real.sqrt 2 * (3 * (k₁ : ℝ)) -
            (tightGadgetCenter 0 + Real.sqrt 2 * (3 * (k₂ : ℝ))) =
            3 * Real.sqrt 2 * ((k₁ : ℝ) - (k₂ : ℝ)) := by ring
        rw [h1, mul_pow, mul_pow, sqrt_two_sq]
        ring
      rw [hcalc]
      nlinarith
    nlinarith [dist_nonneg (x := shiftGridX k₁ tightGadgetCenter)
      (y := shiftGridX k₂ tightGadgetCenter)]
  have hopt_ge : n ≤ optUnitDiskCover (tightPointSet n) := by
    calc n = C.card := hCcard.symm
      _ ≤ optUnitDiskCover (tightPointSet n) := card_le_optUnitDiskCover_of_far hCsub hfar
  exact le_antisymm hopt_le hopt_ge

/-- **Theorem 1 (Tightness Lower Bound, `main.tex:387, 434-438`)**: for every `n : ℕ` (in
particular every `n ≥ 1`), there exists a `7n`-element pointset `P` for which
`optUnitDiskCover P = n` and `FastCover` places `7 * optUnitDiskCover P = 7n` disks. -/
theorem fastCover_tight (n : ℕ) :
    ∃ P : Finset Point2,
      P.card = 7 * n ∧
      optUnitDiskCover P = n ∧
      (fastCover P).card = 7 * optUnitDiskCover P := by
  classical
  refine ⟨tightPointSet n, ?_, tightPointSet_opt n, ?_⟩
  · have hle : (tightPointSet n).card ≤ 7 * n := by
      calc (tightPointSet n).card
          ≤ ∑ k ∈ Finset.range n, (tightGadget.image (shiftGridX (k : ℤ))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _k ∈ Finset.range n, tightGadget.card :=
            Finset.sum_le_sum (fun k _ ↦ Finset.card_image_le)
        _ = 7 * n := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul, tightGadget_card, mul_comm]
    have hge : 7 * n ≤ (tightPointSet n).card := by
      rw [← tightPointSet_cells_card n]
      exact fastCoverCells_card_le_card (tightPointSet n)
    exact le_antisymm hle hge
  · rw [fastCover_card_eq_cells_card, tightPointSet_cells_card n, tightPointSet_opt n]

/-- **Formalization Note (`main.tex:437` unaligned shift)**: translating `tightGadget` by `(+3, 0)`
instead of a grid-aligned shift such as `(+3√2, 0)` breaks cell alignment, causing the shifted
copy to occupy only `4` cells instead of `7` (`11 < 14` total disks for `n = 2`). -/
theorem shift_three_copy_counterexample :
    let shiftThree : Point2 → Point2 := fun p ↦ mkPoint (p 0 + 3) (p 1)
    let P2 : Finset Point2 := by
      classical
      exact tightGadget ∪ tightGadget.image shiftThree
    (fastCover P2).card = 11 := by
  classical
  intro shiftThree P2
  have h1 : gridCell (shiftThree (mkPoint (1 / 2) (7 / 10))) = (2, 0) := by
    rw [gridCell_eq_iff]
    simp only [shiftThree, mkPoint_zero, mkPoint_one, Int.cast_ofNat, Int.cast_zero, mul_zero,
      zero_add, mul_one]
    exact ⟨by linarith [sqrt_two_lt_three_halves], by linarith [seven_fifths_lt_sqrt_two],
      by norm_num, by linarith [one_lt_sqrt_two]⟩
  have h2 : gridCell (shiftThree (mkPoint (3 / 2) (7 / 10))) = (3, 0) := by
    rw [gridCell_eq_iff]
    simp only [shiftThree, mkPoint_zero, mkPoint_one, Int.cast_ofNat, Int.cast_zero, mul_zero,
      zero_add, mul_one]
    exact ⟨by linarith [sqrt_two_lt_three_halves], by linarith [seven_fifths_lt_sqrt_two],
      by norm_num, by linarith [one_lt_sqrt_two]⟩
  have h3 : gridCell (shiftThree (mkPoint (-1 / 10) (7 / 10))) = (2, 0) := by
    rw [gridCell_eq_iff]
    simp only [shiftThree, mkPoint_zero, mkPoint_one, Int.cast_ofNat, Int.cast_zero, mul_zero,
      zero_add, mul_one]
    have hsqrt_lt : Real.sqrt 2 < 29 / 20 := by nlinarith [sqrt_two_sq, sqrt_two_pos]
    exact ⟨by linarith, by linarith [seven_fifths_lt_sqrt_two],
      by norm_num, by linarith [one_lt_sqrt_two]⟩
  have h4 : gridCell (shiftThree (mkPoint (1 / 2) (3 / 2))) = (2, 1) := by
    rw [gridCell_eq_iff]
    simp only [shiftThree, mkPoint_zero, mkPoint_one, Int.cast_ofNat, Int.cast_one, mul_one]
    exact ⟨by linarith [sqrt_two_lt_three_halves], by linarith [seven_fifths_lt_sqrt_two],
      by linarith [sqrt_two_lt_three_halves], by linarith [one_lt_sqrt_two]⟩
  have h5 : gridCell (shiftThree (mkPoint (1 / 2) (-1 / 10))) = (2, -1) := by
    rw [gridCell_eq_iff]
    simp only [shiftThree, mkPoint_zero, mkPoint_one, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
      mul_neg, mul_one, neg_add_cancel, mul_zero]
    exact ⟨by linarith [sqrt_two_lt_three_halves], by linarith [seven_fifths_lt_sqrt_two],
      by linarith [one_lt_sqrt_two], by norm_num⟩
  have h6 : gridCell (shiftThree (mkPoint (-1 / 10) (3 / 2))) = (2, 1) := by
    rw [gridCell_eq_iff]
    simp only [shiftThree, mkPoint_zero, mkPoint_one, Int.cast_ofNat, Int.cast_one, mul_one]
    have hsqrt_lt : Real.sqrt 2 < 29 / 20 := by nlinarith [sqrt_two_sq, sqrt_two_pos]
    exact ⟨by linarith, by linarith [seven_fifths_lt_sqrt_two],
      by linarith [sqrt_two_lt_three_halves], by linarith [one_lt_sqrt_two]⟩
  have h7 : gridCell (shiftThree (mkPoint (-1 / 10) (-1 / 10))) = (2, -1) := by
    rw [gridCell_eq_iff]
    simp only [shiftThree, mkPoint_zero, mkPoint_one, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
      mul_neg, mul_one, neg_add_cancel, mul_zero]
    have hsqrt_lt : Real.sqrt 2 < 29 / 20 := by nlinarith [sqrt_two_sq, sqrt_two_pos]
    exact ⟨by linarith, by linarith [seven_fifths_lt_sqrt_two],
      by linarith [one_lt_sqrt_two], by norm_num⟩
  have himg : fastCoverCells (tightGadget.image shiftThree) =
      {(2, 0), (3, 0), (2, 1), (2, -1)} := by
    simp only [tightGadget, Finset.image_insert, Finset.image_singleton,
      fastCoverCells_insert, fastCoverCells_singleton, h1, h2, h3, h4, h5, h6, h7]
    ext c
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hunion : fastCoverCells P2 =
      fastCoverCells tightGadget ∪ fastCoverCells (tightGadget.image shiftThree) := by
    exact fastCoverCells_union _ _
  rw [fastCover_card_eq_cells_card, hunion, tightGadget_cells, himg]
  decide

/-! ### Section 2.4 Observation: `BLMS-2017` on Pairwise Distance > 2 (`main.tex:309-326`) -/

/-- The four disk centers placed by Algorithm 4 (`BLMS-2017`, `main.tex:319`) for an uncovered
point `p`. -/
noncomputable def blmsFourDisks (p : Point2) : List Point2 :=
  [ p,
    mkPoint (p 0 + Real.sqrt 3) (p 1),
    mkPoint (p 0 + Real.sqrt 3 / 2) (p 1 + 3 / 2),
    mkPoint (p 0 + Real.sqrt 3 / 2) (p 1 - 3 / 2) ]

/-- Single iteration step of Algorithm 4 (`BLMS-2017`, `main.tex:317-323`). -/
noncomputable def blms2017Step (st : List Point2 × List Point2) (p : Point2) :
    List Point2 × List Point2 := by
  classical
  exact if ∀ c ∈ st.1, 2 < dist p c then
    (p :: st.1, blmsFourDisks p ++ st.2)
  else st

/-- Left-to-right lexicographic order on `Point2` (`main.tex:316`). -/
noncomputable def leftToRightLE (p q : Point2) : Bool := by
  classical
  exact decide (p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 ≤ q 1))

/-- Algorithm 4 (`BLMS-2017`, `main.tex:311-326`) emitting a list of placed disk centers after
sorting `P` from left to right (`main.tex:316`). -/
noncomputable def blms2017 (P : List Point2) : List Point2 :=
  ((P.mergeSort leftToRightLE).foldl blms2017Step ([], [])).2

/-- Section 2.4 observation (`main.tex:309`): if every two distinct points in `P` are at distance
strictly greater than `2`, then `optUnitDiskCover P.toFinset = P.length` and `BLMS-2017` places
exactly `4 * optUnitDiskCover P.toFinset` disks. -/
theorem blms2017_far_points_four_opt (P : List Point2) (hnd : P.Nodup)
    (hfar : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 < dist p q) :
    optUnitDiskCover P.toFinset = P.length ∧
    (blms2017 P).length = 4 * optUnitDiskCover P.toFinset := by
  classical
  have hopt_ge : P.length ≤ optUnitDiskCover P.toFinset := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact card_le_optUnitDiskCover_of_far Finset.Subset.rfl (fun p hp q hq hpq ↦
      hfar p (List.mem_toFinset.mp hp) q (List.mem_toFinset.mp hq) hpq)
  have hopt_le : optUnitDiskCover P.toFinset ≤ P.length := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact optUnitDiskCover_le_card P.toFinset
  have hopt : optUnitDiskCover P.toFinset = P.length := le_antisymm hopt_le hopt_ge
  refine ⟨hopt, ?_⟩
  rw [hopt]
  suffices hgen : ∀ (L : List Point2) (C D : List Point2),
      L.Nodup →
      (∀ p ∈ L, ∀ c ∈ C, 2 < dist p c) →
      (∀ p ∈ L, ∀ q ∈ L, p ≠ q → 2 < dist p q) →
      (L.foldl blms2017Step (C, D)).2.length = D.length + 4 * L.length by
    have hperm : (P.mergeSort leftToRightLE).Perm P := List.mergeSort_perm P leftToRightLE
    have hnd_s : (P.mergeSort leftToRightLE).Nodup := hperm.nodup_iff.mpr hnd
    have hfar_s : ∀ p ∈ P.mergeSort leftToRightLE, ∀ q ∈ P.mergeSort leftToRightLE,
        p ≠ q → 2 < dist p q :=
      fun p hp q hq hpq ↦ hfar p (hperm.mem_iff.mp hp) q (hperm.mem_iff.mp hq) hpq
    simpa [blms2017, hperm.length_eq] using
      hgen (P.mergeSort leftToRightLE) [] [] hnd_s
        (fun _ _ _ hc ↦ absurd hc List.not_mem_nil) hfar_s
  intro L
  induction L with
  | nil =>
    intro C D _ _ _
    simp
  | cons p ps ih =>
    intro C D hndL hC hL
    rw [List.nodup_cons] at hndL
    have hpC : ∀ c ∈ C, 2 < dist p c := hC p List.mem_cons_self
    have hstep : blms2017Step (C, D) p = (p :: C, blmsFourDisks p ++ D) := by
      dsimp only [blms2017Step]
      split_ifs with h
      · rfl
      · exact absurd hpC h
    rw [List.foldl_cons, hstep]
    have hpsC : ∀ q ∈ ps, ∀ c ∈ p :: C, 2 < dist q c := by
      intro q hq c hc
      rcases List.mem_cons.mp hc with hcp | hc'
      · rw [hcp]
        exact hL q (List.mem_cons_of_mem _ hq) p List.mem_cons_self (fun h ↦ hndL.1 (h ▸ hq))
      · exact hC q (List.mem_cons_of_mem _ hq) c hc'
    have hps : ∀ q₁ ∈ ps, ∀ q₂ ∈ ps, q₁ ≠ q₂ → 2 < dist q₁ q₂ :=
      fun q₁ h1 q₂ h2 hne ↦ hL q₁ (List.mem_cons_of_mem _ h1) q₂ (List.mem_cons_of_mem _ h2) hne
    rw [ih (p :: C) (blmsFourDisks p ++ D) hndL.2 hpsC hps, List.length_append]
    simp only [blmsFourDisks, List.length_cons, List.length_nil]
    omega

attribute [nolint defsWithUnderscore]
  cellCorners diskGridPoints cellNeighborhood diskHitCells
  tightGadgetCenter tightGadget shiftGridX tightPointSet
  blmsFourDisks blms2017Step leftToRightLE blms2017

end Papers.arxiv_2205_01716
