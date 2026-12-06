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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Unit Disk Cover and `FastCover`

Formalizes the Unit Disk Cover (UDC) problem, the $\sqrt{2}$-sized square grid $\Gamma$,
grid cells $\sigma(i, j)$, grid points $p(i, j)$, grid-disks $D(i, j)$, and Algorithm 6
(`FastCover`) from Friederich, Graham, Ghosh, Hicks, and Shevchenko,
*Experiments with Unit Disk Cover Algorithms for Covering Massive Pointsets*
(`arXiv:2205.01716`, Sections 1 and 2.6, `main.tex:125-173`, `main.tex:356-395`).

## Main definitions

- `Point2`: canonical Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
- `IsRadiusDiskCover`, `IsUnitDiskCover`, `optUnitDiskCover`: covering predicates and optimal
  unit disk cover cardinality.
- `gridCell`, `gridCellSet`, `gridPoint`, `gridDiskCenter`, `gridDisk`: the $\sqrt{2}$-grid
  $\Gamma$, its half-open cells $\sigma(i, j)$, grid vertices $p(i, j)$, and circumscribing
  unit grid-disks $D(i, j)$.
- `fastCoverCells`, `fastCover`, `fastCoverList`: set-level and sequential list versions of
  Algorithm 6 (`FastCover`, `main.tex:366-382`).

## Main results

- `isRadiusDiskCover_iff_scaled`: radius-$r$ disk covering reduces by scaling to unit disk
  covering (`main.tex:127`).
- `gridCellSet_subset_gridDisk`, `gridDisk_unique_circumscribing`, `iUnion_gridDisk_eq_univ`:
  every cell $\sigma(i, j)$ is circumscribed uniquely by $D(i, j)$ and the grid-disks cover
  $\mathbb{R}^2$ (`main.tex:358`, `main.tex:390`).
- `isUnitDiskCover_fastCover` and `fastCoverList_toFinset`: Algorithm 6 produces a valid,
  duplicate-free unit disk cover whose cardinality equals `(fastCoverCells P).card`.
-/

public section

namespace Papers.arxiv_2205_01716

/-- The Euclidean plane $\mathbb{R}^2$ equipped with the standard $\ell_2$ metric. -/
public abbrev Point2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a point in the Euclidean plane from its Cartesian coordinates $(x, y)$. -/
def mkPoint (x y : ℝ) : Point2 :=
  WithLp.toLp 2 ![x, y]

@[simp]
theorem mkPoint_zero (x y : ℝ) : mkPoint x y 0 = x := by rfl

@[simp]
theorem mkPoint_one (x y : ℝ) : mkPoint x y 1 = y := by rfl

/-- Extensionality for points in `Point2` via their two Cartesian coordinates. -/
theorem point2_ext {p q : Point2} (hx : p 0 = q 0) (hy : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact hx
  · exact hy

/-- Reconstruct a point from its two coordinates. -/
@[simp]
theorem mkPoint_coords (p : Point2) : mkPoint (p 0) (p 1) = p :=
  point2_ext (mkPoint_zero _ _) (mkPoint_one _ _)

/-- Injectivity of `mkPoint` in its Cartesian coordinates. -/
theorem mkPoint_injective {x₁ y₁ x₂ y₂ : ℝ} (h : mkPoint x₁ y₁ = mkPoint x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨congrArg (fun p : Point2 ↦ p 0) h, congrArg (fun p : Point2 ↦ p 1) h⟩

/-- Squared Euclidean distance between two points in `Point2` in terms of coordinates. -/
theorem dist_sq_eq_coords (p q : Point2) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- Characterization of membership in a closed disk of radius `r ≥ 0` in Cartesian coordinates. -/
theorem mem_closedBall_iff_coords (p c : Point2) {r : ℝ} (hr : 0 ≤ r) :
    p ∈ Metric.closedBall c r ↔ (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 ≤ r ^ 2 := by
  rw [Metric.mem_closedBall, ← dist_sq_eq_coords]
  constructor
  · intro h
    nlinarith [dist_nonneg (x := p) (y := c)]
  · intro h
    nlinarith [dist_nonneg (x := p) (y := c)]

/-- Characterization of membership in a closed unit disk in Cartesian coordinates. -/
theorem mem_unitDisk_iff_coords (p c : Point2) :
    p ∈ Metric.closedBall c 1 ↔ (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 ≤ 1 := by
  simpa using mem_closedBall_iff_coords p c (r := 1) zero_le_one

/-! ### Unit Disk Cover Problem (`main.tex:127, 170`) -/

/-- A finite set of centers `C` forms a radius-`r` disk cover of a finite pointset `P` if every
point of `P` lies in a closed disk of radius `r` centered at some point of `C`. -/
def IsRadiusDiskCover (r : ℝ) (P C : Finset Point2) : Prop :=
  ∀ p ∈ P, ∃ c ∈ C, p ∈ Metric.closedBall c r

/-- A finite set of centers `C` forms a unit disk cover of a finite pointset `P` (`main.tex:127`,
`main.tex:170`). -/
def IsUnitDiskCover (P C : Finset Point2) : Prop :=
  IsRadiusDiskCover 1 P C

/-- Characterization of `IsRadiusDiskCover`. -/
theorem isRadiusDiskCover_iff (r : ℝ) (P C : Finset Point2) :
    IsRadiusDiskCover r P C ↔ ∀ p ∈ P, ∃ c ∈ C, p ∈ Metric.closedBall c r := Iff.rfl

/-- Characterization of `IsUnitDiskCover`. -/
theorem isUnitDiskCover_iff (P C : Finset Point2) :
    IsUnitDiskCover P C ↔ ∀ p ∈ P, ∃ c ∈ C, p ∈ Metric.closedBall c 1 := Iff.rfl

/-- Placing a unit disk at every point of `P` always covers `P`. -/
theorem isUnitDiskCover_self (P : Finset Point2) : IsUnitDiskCover P P :=
  fun p hp ↦ ⟨p, hp, Metric.mem_closedBall_self zero_le_one⟩

/-- Monotonicity of `IsUnitDiskCover` under enlarging the center set or shrinking the pointset. -/
theorem IsUnitDiskCover.mono {P P' C C' : Finset Point2}
    (hP : P' ⊆ P) (hC : C ⊆ C') (hcov : IsUnitDiskCover P C) :
    IsUnitDiskCover P' C' := fun p hp ↦ by
  obtain ⟨c, hc, hpc⟩ := hcov p (hP hp)
  exact ⟨c, hC hc, hpc⟩

/-- Scaling equivalence (`main.tex:127`): covering `P` by closed disks of any fixed radius `r > 0`
is equivalent to covering the rescaled pointset `r⁻¹ • P` by unit disks. -/
theorem isRadiusDiskCover_iff_scaled {r : ℝ} (hr : 0 < r) (P C : Finset Point2) :
    IsRadiusDiskCover r P C ↔
      IsUnitDiskCover (P.image (fun p : Point2 ↦ r⁻¹ • p))
        (C.image (fun c : Point2 ↦ r⁻¹ • c)) := by
  classical
  have hdist : ∀ p c : Point2, dist (r⁻¹ • p) (r⁻¹ • c) = r⁻¹ * dist p c := fun p c ↦ by
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  constructor
  · intro hcov q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    obtain ⟨c, hc, hpc⟩ := hcov p hp
    refine ⟨r⁻¹ • c, Finset.mem_image_of_mem _ hc, ?_⟩
    rw [Metric.mem_closedBall, hdist]
    have hpc' : dist p c ≤ r := Metric.mem_closedBall.mp hpc
    calc r⁻¹ * dist p c ≤ r⁻¹ * r := by gcongr
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hr)
  · intro hcov p hp
    obtain ⟨c', hc', hpc'⟩ := hcov (r⁻¹ • p) (Finset.mem_image_of_mem _ hp)
    rcases Finset.mem_image.mp hc' with ⟨c, hc, rfl⟩
    refine ⟨c, hc, ?_⟩
    rw [Metric.mem_closedBall] at hpc' ⊢
    rw [hdist] at hpc'
    have hmul : r * (r⁻¹ * dist p c) ≤ r * 1 := by gcongr
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hr), one_mul, mul_one] at hmul

/-- The minimum number of unit disks required to cover a finite pointset `P` (`|OPT|`). -/
noncomputable def optUnitDiskCover (P : Finset Point2) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset Point2, C.card = k ∧ IsUnitDiskCover P C}

/-- Every finite pointset admits an optimal unit disk cover attaining `optUnitDiskCover P`. -/
theorem exists_optUnitDiskCover (P : Finset Point2) :
    ∃ C : Finset Point2, C.card = optUnitDiskCover P ∧ IsUnitDiskCover P C :=
  Nat.sInf_mem (s := {k : ℕ | ∃ C : Finset Point2, C.card = k ∧ IsUnitDiskCover P C})
    ⟨P.card, P, rfl, isUnitDiskCover_self P⟩

/-- Any valid unit disk cover of `P` has cardinality at least `optUnitDiskCover P`. -/
theorem optUnitDiskCover_le {P C : Finset Point2} (hC : IsUnitDiskCover P C) :
    optUnitDiskCover P ≤ C.card :=
  Nat.sInf_le ⟨C, rfl, hC⟩

/-- The optimal cover size never exceeds the number of input points. -/
theorem optUnitDiskCover_le_card (P : Finset Point2) : optUnitDiskCover P ≤ P.card :=
  optUnitDiskCover_le (isUnitDiskCover_self P)

/-- The empty pointset requires zero unit disks. -/
@[simp]
theorem optUnitDiskCover_empty : optUnitDiskCover ∅ = 0 :=
  Nat.eq_zero_of_le_zero
    (optUnitDiskCover_le (C := ∅) (fun _ hp ↦ absurd hp (Finset.notMem_empty _)))

/-- Monotonicity of `optUnitDiskCover` under pointset inclusion. -/
theorem optUnitDiskCover_mono {P Q : Finset Point2} (hPQ : P ⊆ Q) :
    optUnitDiskCover P ≤ optUnitDiskCover Q := by
  obtain ⟨C, hcard, hcov⟩ := exists_optUnitDiskCover Q
  rw [← hcard]
  exact optUnitDiskCover_le (hcov.mono hPQ Finset.Subset.rfl)

/-- If a subset `S ⊆ P` has all pairwise distances strictly greater than `2`, then no single unit
disk can cover two points of `S`, so `S.card ≤ optUnitDiskCover P`. -/
theorem card_le_optUnitDiskCover_of_far {P S : Finset Point2} (hS : S ⊆ P)
    (hfar : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 2 < dist p q) :
    S.card ≤ optUnitDiskCover P := by
  classical
  obtain ⟨C, hcard, hcov⟩ := exists_optUnitDiskCover P
  rw [← hcard]
  have hchoose : ∀ p : {x // x ∈ S}, ∃ c ∈ C, p.1 ∈ Metric.closedBall c 1 :=
    fun p ↦ hcov p.1 (hS p.2)
  choose f hfC hfp using hchoose
  have hinj : Function.Injective f := by
    intro p q hpq
    by_contra hne
    have hneq : p.1 ≠ q.1 := fun h ↦ hne (Subtype.ext h)
    have hgt : 2 < dist p.1 q.1 := hfar p.1 p.2 q.1 q.2 hneq
    have hp1 : dist p.1 (f p) ≤ 1 := Metric.mem_closedBall.mp (hfp p)
    have hq1 : dist q.1 (f p) ≤ 1 := by
      rw [hpq]
      exact Metric.mem_closedBall.mp (hfp q)
    have htri : dist p.1 q.1 ≤ dist p.1 (f p) + dist (f p) q.1 := dist_triangle p.1 (f p) q.1
    rw [dist_comm (f p) q.1] at htri
    linarith
  have hcard_le : Fintype.card {x // x ∈ S} ≤ Fintype.card {c // c ∈ C} :=
    Fintype.card_le_of_injective (fun p ↦ ⟨f p, hfC p⟩) (fun p q h ↦ hinj (congrArg Subtype.val h))
  simpa using hcard_le

/-! ### The $\sqrt{2}$-Grid $\Gamma$, Cells $\sigma(i, j)$, Grid Points, and Grid-Disks -/

/-- The grid cell coordinates `(⌊p_x / √2⌋, ⌊p_y / √2⌋)` of a point `p ∈ ℝ²` (`main.tex:363`). -/
noncomputable def gridCell (p : Point2) : ℤ × ℤ :=
  (⌊p 0 / Real.sqrt 2⌋, ⌊p 1 / Real.sqrt 2⌋)

/-- The half-open $\sqrt{2} \times \sqrt{2}$ grid cell
$\sigma(i, j) = [\sqrt{2} i, \sqrt{2}(i+1)) \times [\sqrt{2} j, \sqrt{2}(j+1))$
(`main.tex:358`). -/
def gridCellSet (c : ℤ × ℤ) : Set Point2 :=
  {p | Real.sqrt 2 * c.1 ≤ p 0 ∧ p 0 < Real.sqrt 2 * (c.1 + 1) ∧
       Real.sqrt 2 * c.2 ≤ p 1 ∧ p 1 < Real.sqrt 2 * (c.2 + 1)}

/-- The grid point (lattice vertex) $p(i, j) = (\sqrt{2} i, \sqrt{2} j)$ (`main.tex:392`). -/
noncomputable def gridPoint (c : ℤ × ℤ) : Point2 :=
  mkPoint (Real.sqrt 2 * c.1) (Real.sqrt 2 * c.2)

/-- The center $(\sqrt{2} i + 1/\sqrt{2}, \sqrt{2} j + 1/\sqrt{2})$ of the grid-disk $D(i, j)$
circumscribing $\sigma(i, j)$ (`main.tex:364`). -/
noncomputable def gridDiskCenter (c : ℤ × ℤ) : Point2 :=
  mkPoint (Real.sqrt 2 * c.1 + 1 / Real.sqrt 2) (Real.sqrt 2 * c.2 + 1 / Real.sqrt 2)

/-- The grid-disk $D(i, j)$ of radius $1$ circumscribing $\sigma(i, j)$ (`main.tex:358`). -/
noncomputable def gridDisk (c : ℤ × ℤ) : Set Point2 :=
  Metric.closedBall (gridDiskCenter c) 1

private lemma sqrt_two_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

private lemma floor_div_sqrt_two_eq_iff (x : ℝ) (k : ℤ) :
    ⌊x / Real.sqrt 2⌋ = k ↔ Real.sqrt 2 * k ≤ x ∧ x < Real.sqrt 2 * (k + 1) := by
  have hs : 0 < Real.sqrt 2 := sqrt_two_pos
  rw [Int.floor_eq_iff, le_div_iff₀ hs, div_lt_iff₀ hs]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Coordinate characterization of membership in the half-open grid cell $\sigma(i, j)$. -/
theorem mem_gridCellSet_coords (p : Point2) (c : ℤ × ℤ) :
    p ∈ gridCellSet c ↔
      Real.sqrt 2 * c.1 ≤ p 0 ∧ p 0 < Real.sqrt 2 * (c.1 + 1) ∧
      Real.sqrt 2 * c.2 ≤ p 1 ∧ p 1 < Real.sqrt 2 * (c.2 + 1) := by
  rfl

/-- Characterization of membership in `gridDisk c`. -/
theorem mem_gridDisk_iff (p : Point2) (c : ℤ × ℤ) :
    p ∈ gridDisk c ↔ p ∈ Metric.closedBall (gridDiskCenter c) 1 := by
  rfl

/-- A point lies in $\sigma(i, j)$ if and only if `gridCell p = (i, j)` (`main.tex:363`). -/
theorem mem_gridCellSet_iff (p : Point2) (c : ℤ × ℤ) :
    p ∈ gridCellSet c ↔ gridCell p = c := by
  rcases c with ⟨i, j⟩
  simp only [gridCellSet, Set.mem_ofPred_eq, gridCell, Prod.mk.injEq, floor_div_sqrt_two_eq_iff]
  tauto

/-- Coordinate characterization of `gridCell p = c`. -/
theorem gridCell_eq_iff (p : Point2) (c : ℤ × ℤ) :
    gridCell p = c ↔
      Real.sqrt 2 * c.1 ≤ p 0 ∧ p 0 < Real.sqrt 2 * (c.1 + 1) ∧
      Real.sqrt 2 * c.2 ≤ p 1 ∧ p 1 < Real.sqrt 2 * (c.2 + 1) :=
  (mem_gridCellSet_iff p c).symm.trans (mem_gridCellSet_coords p c)

/-- Every point belongs to its own grid cell $\sigma(\mathrm{gridCell}(p))$. -/
theorem mem_gridCellSet_self (p : Point2) : p ∈ gridCellSet (gridCell p) :=
  (mem_gridCellSet_iff p (gridCell p)).mpr rfl

/-- First coordinate of `gridPoint (i, j)`. -/
@[simp]
theorem gridPoint_zero (c : ℤ × ℤ) : gridPoint c 0 = Real.sqrt 2 * c.1 := by rfl

/-- Second coordinate of `gridPoint (i, j)`. -/
@[simp]
theorem gridPoint_one (c : ℤ × ℤ) : gridPoint c 1 = Real.sqrt 2 * c.2 := by rfl

/-- First coordinate of `gridDiskCenter (i, j)`. -/
@[simp]
theorem gridDiskCenter_zero (c : ℤ × ℤ) :
    gridDiskCenter c 0 = Real.sqrt 2 * c.1 + 1 / Real.sqrt 2 := by rfl

/-- Second coordinate of `gridDiskCenter (i, j)`. -/
@[simp]
theorem gridDiskCenter_one (c : ℤ × ℤ) :
    gridDiskCenter c 1 = Real.sqrt 2 * c.2 + 1 / Real.sqrt 2 := by rfl

/-- The grid-point map $c \mapsto p(c)$ is injective. -/
theorem gridPoint_injective : Function.Injective gridPoint := by
  intro c₁ c₂ h
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt sqrt_two_pos
  have hx : Real.sqrt 2 * c₁.1 = Real.sqrt 2 * c₂.1 := congrArg (fun p : Point2 ↦ p 0) h
  have hy : Real.sqrt 2 * c₁.2 = Real.sqrt 2 * c₂.2 := congrArg (fun p : Point2 ↦ p 1) h
  have h1 : (c₁.1 : ℝ) = c₂.1 := mul_left_cancel₀ hs hx
  have h2 : (c₁.2 : ℝ) = c₂.2 := mul_left_cancel₀ hs hy
  exact Prod.ext (Int.cast_injective h1) (Int.cast_injective h2)

/-- The grid-disk center map $c \mapsto c(i, j)$ is injective. -/
theorem gridDiskCenter_injective : Function.Injective gridDiskCenter := by
  intro c₁ c₂ h
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt sqrt_two_pos
  have hx : Real.sqrt 2 * c₁.1 + 1 / Real.sqrt 2 = Real.sqrt 2 * c₂.1 + 1 / Real.sqrt 2 :=
    congrArg (fun p : Point2 ↦ p 0) h
  have hy : Real.sqrt 2 * c₁.2 + 1 / Real.sqrt 2 = Real.sqrt 2 * c₂.2 + 1 / Real.sqrt 2 :=
    congrArg (fun p : Point2 ↦ p 1) h
  have h1 : (c₁.1 : ℝ) = c₂.1 := mul_left_cancel₀ hs (by linarith)
  have h2 : (c₁.2 : ℝ) = c₂.2 := mul_left_cancel₀ hs (by linarith)
  exact Prod.ext (Int.cast_injective h1) (Int.cast_injective h2)

/-- Shifting a point horizontally by $\sqrt{2} k$ shifts its cell index by $(k, 0)$. -/
theorem gridCell_shift_x (p : Point2) (k : ℤ) :
    gridCell (mkPoint (p 0 + Real.sqrt 2 * k) (p 1)) = ((gridCell p).1 + k, (gridCell p).2) := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt sqrt_two_pos
  apply Prod.ext
  · simp only [gridCell, mkPoint_zero]
    have hdiv : (p 0 + Real.sqrt 2 * k) / Real.sqrt 2 = p 0 / Real.sqrt 2 + k := by
      field_simp [hs]
    rw [hdiv, Int.floor_add_intCast]
  · rfl

private lemma inv_sqrt_two_eq_half : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [ne_of_gt sqrt_two_pos]
  linarith [hs]

/-- Every $\sqrt{2} \times \sqrt{2}$ square cell $\sigma(i, j)$ is inscribed in its grid-disk
$D(i, j)$ (`main.tex:215`, `main.tex:358`). -/
theorem gridCellSet_subset_gridDisk (c : ℤ × ℤ) : gridCellSet c ⊆ gridDisk c := by
  intro p hp
  rcases hp with ⟨hx1, hx2, hy1, hy2⟩
  rw [gridDisk, mem_unitDisk_iff_coords, gridDiskCenter_zero, gridDiskCenter_one,
    inv_sqrt_two_eq_half]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdx : (p 0 - (Real.sqrt 2 * c.1 + Real.sqrt 2 / 2)) ^ 2 ≤ 1 / 2 := by
    have h1 : -(Real.sqrt 2 / 2) ≤ p 0 - (Real.sqrt 2 * c.1 + Real.sqrt 2 / 2) := by linarith
    have h2 : p 0 - (Real.sqrt 2 * c.1 + Real.sqrt 2 / 2) ≤ Real.sqrt 2 / 2 := by linarith
    nlinarith [hs]
  have hdy : (p 1 - (Real.sqrt 2 * c.2 + Real.sqrt 2 / 2)) ^ 2 ≤ 1 / 2 := by
    have h1 : -(Real.sqrt 2 / 2) ≤ p 1 - (Real.sqrt 2 * c.2 + Real.sqrt 2 / 2) := by linarith
    have h2 : p 1 - (Real.sqrt 2 * c.2 + Real.sqrt 2 / 2) ≤ Real.sqrt 2 / 2 := by linarith
    nlinarith [hs]
  linarith

/-- Every point lies in the grid-disk of its own cell. -/
theorem mem_gridDisk_gridCell (p : Point2) : p ∈ gridDisk (gridCell p) :=
  gridCellSet_subset_gridDisk (gridCell p) (mem_gridCellSet_self p)

/-- The union of all grid-disks covers the entire Euclidean plane $\mathbb{R}^2$
(`main.tex:390`). -/
theorem iUnion_gridDisk_eq_univ : (⋃ c : ℤ × ℤ, gridDisk c) = Set.univ := by
  ext p
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨gridCell p, mem_gridDisk_gridCell p⟩

/-- All four corners of the closed cell $\overline{\sigma(i, j)}$ lie on the boundary of
$D(i, j)$. -/
theorem gridPoint_corners_mem_gridDisk (i j : ℤ) :
    gridPoint (i, j) ∈ gridDisk (i, j) ∧
    gridPoint (i + 1, j) ∈ gridDisk (i, j) ∧
    gridPoint (i, j + 1) ∈ gridDisk (i, j) ∧
    gridPoint (i + 1, j + 1) ∈ gridDisk (i, j) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [gridDisk, mem_unitDisk_iff_coords, gridPoint_zero, gridPoint_one,
      gridDiskCenter_zero, gridDiskCenter_one, inv_sqrt_two_eq_half]
    push_cast
    nlinarith [hs]

/-- Parallelogram rigidity for opposite cell corners: any unit disk containing two diagonally
opposite corners of $\sigma(i, j)$ must have center `gridDiskCenter (i, j)`. -/
theorem eq_gridDiskCenter_of_diag_corners {o : Point2} {i j : ℤ}
    (h : (gridPoint (i, j) ∈ Metric.closedBall o 1 ∧
          gridPoint (i + 1, j + 1) ∈ Metric.closedBall o 1) ∨
         (gridPoint (i + 1, j) ∈ Metric.closedBall o 1 ∧
          gridPoint (i, j + 1) ∈ Metric.closedBall o 1)) :
    o = gridDiskCenter (i, j) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv := inv_sqrt_two_eq_half
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [mem_unitDisk_iff_coords, gridPoint_zero, gridPoint_one] at h1 h2
    push_cast at h2
    have hsq : (o 0 - (Real.sqrt 2 * i + Real.sqrt 2 / 2)) ^ 2 +
        (o 1 - (Real.sqrt 2 * j + Real.sqrt 2 / 2)) ^ 2 ≤ 0 := by
      nlinarith [hs]
    have hx : o 0 = Real.sqrt 2 * i + 1 / Real.sqrt 2 := by
      rw [hinv]
      nlinarith [sq_nonneg (o 1 - (Real.sqrt 2 * j + Real.sqrt 2 / 2))]
    have hy : o 1 = Real.sqrt 2 * j + 1 / Real.sqrt 2 := by
      rw [hinv]
      nlinarith [sq_nonneg (o 0 - (Real.sqrt 2 * i + Real.sqrt 2 / 2))]
    exact point2_ext hx hy
  · rw [mem_unitDisk_iff_coords, gridPoint_zero, gridPoint_one] at h1 h2
    push_cast at h1 h2
    have hsq : (o 0 - (Real.sqrt 2 * i + Real.sqrt 2 / 2)) ^ 2 +
        (o 1 - (Real.sqrt 2 * j + Real.sqrt 2 / 2)) ^ 2 ≤ 0 := by
      nlinarith [hs]
    have hx : o 0 = Real.sqrt 2 * i + 1 / Real.sqrt 2 := by
      rw [hinv]
      nlinarith [sq_nonneg (o 1 - (Real.sqrt 2 * j + Real.sqrt 2 / 2))]
    have hy : o 1 = Real.sqrt 2 * j + 1 / Real.sqrt 2 := by
      rw [hinv]
      nlinarith [sq_nonneg (o 0 - (Real.sqrt 2 * i + Real.sqrt 2 / 2))]
    exact point2_ext hx hy

/-- Uniqueness of the circumscribing unit disk $D(i, j)$ (`main.tex:358`): any unit disk
containing all four corners of $\sigma(i, j)$ equals `gridDisk (i, j)`. -/
theorem gridDisk_unique_circumscribing {o : Point2} {i j : ℤ}
    (h00 : gridPoint (i, j) ∈ Metric.closedBall o 1)
    (h11 : gridPoint (i + 1, j + 1) ∈ Metric.closedBall o 1) :
    Metric.closedBall o 1 = gridDisk (i, j) := by
  rw [eq_gridDiskCenter_of_diag_corners (Or.inl ⟨h00, h11⟩), gridDisk]

/-! ### Algorithm 6: `FastCover` (`main.tex:366-382`) -/

/-- The finite set of grid cells occupied by points of `P`. -/
noncomputable def fastCoverCells (P : Finset Point2) : Finset (ℤ × ℤ) :=
  P.image gridCell

/-- The set of unit disk centers placed by Algorithm 6 (`FastCover`) on pointset `P`
(`main.tex:366-382`). -/
noncomputable def fastCover (P : Finset Point2) : Finset Point2 :=
  (fastCoverCells P).image gridDiskCenter

/-- Membership characterization for `fastCoverCells`. -/
theorem mem_fastCoverCells_iff {P : Finset Point2} {c : ℤ × ℤ} :
    c ∈ fastCoverCells P ↔ ∃ p ∈ P, gridCell p = c :=
  Finset.mem_image

/-- `fastCoverCells` on the empty set is empty. -/
@[simp]
theorem fastCoverCells_empty : fastCoverCells ∅ = ∅ := by
  simp [fastCoverCells]

/-- `fastCoverCells` on a singleton is the singleton of its grid cell. -/
@[simp]
theorem fastCoverCells_singleton (p : Point2) : fastCoverCells {p} = {gridCell p} := by
  simp [fastCoverCells]

/-- `fastCoverCells` distributes over `insert`. -/
@[simp]
theorem fastCoverCells_insert (p : Point2) (P : Finset Point2) :
    fastCoverCells (insert p P) = insert (gridCell p) (fastCoverCells P) := by
  classical
  simp [fastCoverCells]

/-- `fastCoverCells` distributes over finite union. -/
@[simp]
theorem fastCoverCells_union (P Q : Finset Point2) :
    fastCoverCells (P ∪ Q) = fastCoverCells P ∪ fastCoverCells Q := by
  classical
  simp [fastCoverCells, Finset.image_union]

/-- The number of occupied grid cells never exceeds the number of points. -/
theorem fastCoverCells_card_le_card (P : Finset Point2) :
    (fastCoverCells P).card ≤ P.card :=
  Finset.card_image_le

/-- Membership characterization for `fastCover`. -/
theorem mem_fastCover_iff {P : Finset Point2} {q : Point2} :
    q ∈ fastCover P ↔ ∃ c ∈ fastCoverCells P, gridDiskCenter c = q :=
  Finset.mem_image

/-- The number of disks placed by `FastCover` equals the number of occupied grid cells. -/
theorem fastCover_card_eq_cells_card (P : Finset Point2) :
    (fastCover P).card = (fastCoverCells P).card :=
  Finset.card_image_of_injective _ gridDiskCenter_injective

/-- `FastCover` never places more disks than input points. -/
theorem fastCover_card_le_card (P : Finset Point2) :
    (fastCover P).card ≤ P.card := by
  rw [fastCover_card_eq_cells_card]
  exact Finset.card_image_le

/-- `FastCover` always produces a valid unit disk cover of `P`. -/
theorem isUnitDiskCover_fastCover (P : Finset Point2) :
    IsUnitDiskCover P (fastCover P) := fun p hp ↦ by
  refine ⟨gridDiskCenter (gridCell p), ?_, mem_gridDisk_gridCell p⟩
  exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hp)

/-- Single sequential iteration step of Algorithm 6 (`FastCover`, `main.tex:373-379`), maintaining
the visited cell set `H` and accumulated center list `centers`. -/
noncomputable def fastCoverListStep (st : Finset (ℤ × ℤ) × List Point2) (p : Point2) :
    Finset (ℤ × ℤ) × List Point2 :=
  let c := gridCell p
  if c ∈ st.1 then st
  else (insert c st.1, gridDiskCenter c :: st.2)

/-- Sequential list-processing formulation of Algorithm 6 (`FastCover`, `main.tex:366-382`). -/
noncomputable def fastCoverList (P : List Point2) : List Point2 :=
  (P.foldl fastCoverListStep (∅, [])).2

private lemma fastCoverListStep_inv (P : List Point2) (st : Finset (ℤ × ℤ) × List Point2)
    (hnd : st.2.Nodup) (hset : st.2.toFinset = st.1.image gridDiskCenter) :
    let res := P.foldl fastCoverListStep st
    res.1 = st.1 ∪ fastCoverCells P.toFinset ∧
    res.2.Nodup ∧
    res.2.toFinset = res.1.image gridDiskCenter := by
  induction P generalizing st with
  | nil =>
    simp [fastCoverCells, hnd, hset]
  | cons p ps ih =>
    simp only [List.foldl_cons]
    have hstep : (fastCoverListStep st p).1 = insert (gridCell p) st.1 ∧
        (fastCoverListStep st p).2.Nodup ∧
        (fastCoverListStep st p).2.toFinset =
          (fastCoverListStep st p).1.image gridDiskCenter := by
      dsimp only [fastCoverListStep]
      split_ifs with hmem
      · refine ⟨(Finset.insert_eq_of_mem hmem).symm, hnd, hset⟩
      · refine ⟨rfl, ?_, ?_⟩
        · rw [List.nodup_cons]
          refine ⟨fun hcontra ↦ hmem ?_, hnd⟩
          have hmem' : gridDiskCenter (gridCell p) ∈ st.2.toFinset := List.mem_toFinset.mpr hcontra
          rw [hset] at hmem'
          rcases Finset.mem_image.mp hmem' with ⟨c, hc, hceq⟩
          rwa [gridDiskCenter_injective hceq] at hc
        · rw [List.toFinset_cons, hset, Finset.image_insert]
    obtain ⟨h1, h2, h3⟩ := ih (fastCoverListStep st p) hstep.2.1 hstep.2.2
    refine ⟨?_, h2, h3⟩
    rw [h1, hstep.1]
    ext c
    simp only [Finset.mem_union, Finset.mem_insert, mem_fastCoverCells_iff, List.mem_toFinset,
      List.mem_cons]
    constructor
    · rintro ((rfl | hc) | ⟨q, hq, rfl⟩)
      · exact Or.inr ⟨p, Or.inl rfl, rfl⟩
      · exact Or.inl hc
      · exact Or.inr ⟨q, Or.inr hq, rfl⟩
    · rintro (hc | ⟨q, rfl | hq, rfl⟩)
      · exact Or.inl (Or.inr hc)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨q, hq, rfl⟩

/-- The sequential list version of Algorithm 6 returns a duplicate-free list of disk centers. -/
theorem fastCoverList_nodup (P : List Point2) : (fastCoverList P).Nodup :=
  (fastCoverListStep_inv P (∅, []) List.nodup_nil (by simp)).2.1

/-- The sequential list version of Algorithm 6 produces the exact center set `fastCover`. -/
theorem fastCoverList_toFinset (P : List Point2) :
    (fastCoverList P).toFinset = fastCover P.toFinset := by
  have h := fastCoverListStep_inv P (∅, []) List.nodup_nil (by simp)
  rw [fastCoverList, h.2.2, h.1, Finset.empty_union, fastCover]

/-- The number of disks emitted by `fastCoverList P` equals `(fastCover P.toFinset).card`. -/
theorem fastCoverList_length (P : List Point2) :
    (fastCoverList P).length = (fastCover P.toFinset).card := by
  rw [← List.toFinset_card_of_nodup (fastCoverList_nodup P), fastCoverList_toFinset]

attribute [nolint defsWithUnderscore]
  Point2 mkPoint IsRadiusDiskCover IsUnitDiskCover optUnitDiskCover
  gridCell gridCellSet gridPoint gridDiskCenter gridDisk
  fastCoverCells fastCover fastCoverListStep fastCoverList

end Papers.arxiv_2205_01716
