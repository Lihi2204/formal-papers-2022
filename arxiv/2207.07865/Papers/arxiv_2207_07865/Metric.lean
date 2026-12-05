module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emily Frost, Dylan Helliwell, and Suki Shergill, "A new perspective on taxicab conic sections",
arXiv:2207.07865, https://arxiv.org/abs/2207.07865. Original paper copyright (c) 2022 Emily
Frost, Dylan Helliwell, and Suki Shergill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FinCases

/-!
# Section 2: The Taxicab Metric

This module formalizes Section 2 of *A new perspective on taxicab conic sections*
(`arXiv:2207.07865`, Section `\ref{taxicabmetricsection}`) on the canonical Mathlib carrier
`PiLp 1 (fun _ : Fin n ↦ ℝ)`.

## Main declarations

* `mkVec2`, `mkVec3`: 2D and 3D taxicab vector constructors.
* `dist_taxicab_eq_sum`, `dist_taxicab_fin2`,
  `dist_taxicab_fin3`, `dist_smul_taxicab`: taxicab distance
  formulas and dilation homogeneity.
* `coordLine`, `coordPlane`: coordinate line and plane slices.
* `partialDist1`, `partialDist2`: extended partial distances
  `d_i(x, T)` and `d_{i,j}(x, T)` into `ℝ≥0∞` (returning `⊤` on empty slices).
* `greatCircle`: great circles of a taxicab sphere in `ℝ³`.
* `isometry_translate`, `isometry_coordReflect`,
  `isometry_coordRot90`, `signedPermLinearIsometryEquiv`:
  translations, coordinate reflections, `π/2` coordinate rotations, and signed permutations.
* `coordPlaneIsometryEquiv`: coordinate planes in `ℝ³` inherit the 2D taxicab
  metric (see `ObliqueSubspaces` for one-axis and no-axis oblique planes).

## Source correspondence

* Section 2.1 (Definitions): `dist_taxicab_eq_sum`, `partialDist1`, `partialDist2`,
  `mem_taxicabSphere_iff`, `taxicabSphere_subset_convexHull_vertices`, `greatCircle`.
* Section 2.2 (Isometries): `isometry_translate`, `isometry_coordReflect`,
  `isometry_coordRot90`, `isometry_coordAxisRot90`, `signedPermLinearIsometryEquiv`.
* Section 2.3 (`subspacesec`): `coordPlaneIsometryEquiv` (oblique planes in `ObliqueSubspaces`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_07865

open Metric Set
open scoped ENNReal

section Vectors

/-- Construct a point in the 2-dimensional taxicab plane `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`. -/
def mkVec2 (x₁ x₂ : ℝ) : PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
  WithLp.toLp 1 ![x₁, x₂]

theorem mkVec2_def (x₁ x₂ : ℝ) :
    mkVec2 x₁ x₂ = WithLp.toLp 1 ![x₁, x₂] := rfl

@[simp]
theorem mkVec2_zero (x₁ x₂ : ℝ) : (mkVec2 x₁ x₂) 0 = x₁ := rfl

@[simp]
theorem mkVec2_one (x₁ x₂ : ℝ) : (mkVec2 x₁ x₂) 1 = x₂ := rfl

/-- Construct a point in 3-dimensional taxicab space `PiLp 1 (fun _ : Fin 3 ↦ ℝ)`. -/
def mkVec3 (x₁ x₂ x₃ : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
  WithLp.toLp 1 ![x₁, x₂, x₃]

theorem mkVec3_def (x₁ x₂ x₃ : ℝ) :
    mkVec3 x₁ x₂ x₃ = WithLp.toLp 1 ![x₁, x₂, x₃] := rfl

@[simp]
theorem mkVec3_zero (x₁ x₂ x₃ : ℝ) : (mkVec3 x₁ x₂ x₃) 0 = x₁ := rfl

@[simp]
theorem mkVec3_one (x₁ x₂ x₃ : ℝ) : (mkVec3 x₁ x₂ x₃) 1 = x₂ := rfl

@[simp]
theorem mkVec3_two (x₁ x₂ x₃ : ℝ) : (mkVec3 x₁ x₂ x₃) 2 = x₃ := rfl

@[simp]
theorem mkVec2_eq_iff (x₁ x₂ y₁ y₂ : ℝ) :
    mkVec2 x₁ x₂ = mkVec2 y₁ y₂ ↔ x₁ = y₁ ∧ x₂ = y₂ := by
  constructor
  · intro h
    exact ⟨congrArg (· 0) h, congrArg (· 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp]
theorem mkVec3_eq_iff (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    mkVec3 x₁ x₂ x₃ = mkVec3 y₁ y₂ y₃ ↔ x₁ = y₁ ∧ x₂ = y₂ ∧ x₃ = y₃ := by
  constructor
  · intro h
    exact ⟨congrArg (· 0) h, congrArg (· 1) h, congrArg (· 2) h⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

@[simp]
theorem mkVec2_add (x₁ x₂ y₁ y₂ : ℝ) :
    mkVec2 x₁ x₂ + mkVec2 y₁ y₂ = mkVec2 (x₁ + y₁) (x₂ + y₂) := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem mkVec2_smul (c x₁ x₂ : ℝ) :
    c • mkVec2 x₁ x₂ = mkVec2 (c * x₁) (c * x₂) := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem mkVec3_add (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    mkVec3 x₁ x₂ x₃ + mkVec3 y₁ y₂ y₃ = mkVec3 (x₁ + y₁) (x₂ + y₂) (x₃ + y₃) := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem mkVec3_smul (c x₁ x₂ x₃ : ℝ) :
    c • mkVec3 x₁ x₂ x₃ = mkVec3 (c * x₁) (c * x₂) (c * x₃) := by
  ext i
  fin_cases i <;> simp

end Vectors

section MetricAndPartialDistances

/-- The taxicab distance on `PiLp 1 (fun _ : Fin n ↦ ℝ)` equals `∑ i, |x i - y i|`. -/
theorem dist_taxicab_eq_sum {n : ℕ} (x y : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    dist x y = ∑ i : Fin n, |x i - y i| := by
  rw [PiLp.dist_eq_of_L1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.dist_eq]

/-- The extended taxicab distance on `PiLp 1 (fun _ : Fin n ↦ ℝ)`. -/
theorem edist_taxicab_eq_sum {n : ℕ} (x y : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    edist x y = ∑ i : Fin n, ENNReal.ofReal |x i - y i| := by
  rw [PiLp.edist_eq_of_L1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [edist_dist, Real.dist_eq]

/-- Explicit 2D taxicab distance formula. -/
theorem dist_taxicab_fin2 (x y : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    dist x y = |x 0 - y 0| + |x 1 - y 1| := by
  rw [dist_taxicab_eq_sum, Fin.sum_univ_two]

/-- Explicit 3D taxicab distance formula. -/
theorem dist_taxicab_fin3 (x y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    dist x y = |x 0 - y 0| + |x 1 - y 1| + |x 2 - y 2| := by
  rw [dist_taxicab_eq_sum, Fin.sum_univ_three]

/-- Dilation scales taxicab distances by `|c|`. -/
theorem dist_smul_taxicab {n : ℕ} (c : ℝ) (x y : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    dist (c • x) (c • y) = |c| * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]

/-- The `i`-th coordinate line slice of `T` passing through `x`. -/
def coordLine {n : ℕ} (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) (i : Fin n)
    (T : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) : Set (PiLp 1 (fun _ : Fin n ↦ ℝ)) :=
  {y ∈ T | ∀ j : Fin n, j ≠ i → y j = x j}

theorem coordLine_def {n : ℕ} (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) (i : Fin n)
    (T : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    coordLine x i T = {y ∈ T | ∀ j : Fin n, j ≠ i → y j = x j} := rfl

@[simp]
theorem mem_coordLine_iff {n : ℕ} {x y : PiLp 1 (fun _ : Fin n ↦ ℝ)} {i : Fin n}
    {T : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} :
    y ∈ coordLine x i T ↔ y ∈ T ∧ ∀ j : Fin n, j ≠ i → y j = x j := Iff.rfl

/-- The `(i, j)`-th coordinate plane slice of `T` passing through `x`. -/
def coordPlane {n : ℕ} (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) (i j : Fin n)
    (T : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) : Set (PiLp 1 (fun _ : Fin n ↦ ℝ)) :=
  {y ∈ T | ∀ k : Fin n, k ≠ i → k ≠ j → y k = x k}

theorem coordPlane_def {n : ℕ} (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) (i j : Fin n)
    (T : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    coordPlane x i j T = {y ∈ T | ∀ k : Fin n, k ≠ i → k ≠ j → y k = x k} := rfl

@[simp]
theorem mem_coordPlane_iff {n : ℕ} {x y : PiLp 1 (fun _ : Fin n ↦ ℝ)} {i j : Fin n}
    {T : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} :
    y ∈ coordPlane x i j T ↔ y ∈ T ∧ ∀ k : Fin n, k ≠ i → k ≠ j → y k = x k := Iff.rfl

/-- Partial distance `d_i(x, T)` into `ℝ≥0∞`, returning `⊤` when `coordLine x i T` is empty. -/
noncomputable def partialDist1 {n : ℕ} (i : Fin n) (x : PiLp 1 (fun _ : Fin n ↦ ℝ))
    (T : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) : ℝ≥0∞ :=
  Metric.infEDist x (coordLine x i T)

theorem partialDist1_def {n : ℕ} (i : Fin n) (x : PiLp 1 (fun _ : Fin n ↦ ℝ))
    (T : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    partialDist1 i x T = Metric.infEDist x (coordLine x i T) := rfl

/-- Partial distance `d_{i,j}(x, T)` into `ℝ≥0∞`, returning `⊤` on an empty coordinate slice. -/
noncomputable def partialDist2 {n : ℕ} (i j : Fin n) (x : PiLp 1 (fun _ : Fin n ↦ ℝ))
    (T : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) : ℝ≥0∞ :=
  Metric.infEDist x (coordPlane x i j T)

theorem partialDist2_def {n : ℕ} (i j : Fin n) (x : PiLp 1 (fun _ : Fin n ↦ ℝ))
    (T : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    partialDist2 i j x T = Metric.infEDist x (coordPlane x i j T) := rfl

theorem partialDist2_comm {n : ℕ} (i j : Fin n) (x : PiLp 1 (fun _ : Fin n ↦ ℝ))
    (T : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    partialDist2 i j x T = partialDist2 j i x T := by
  have h : coordPlane x i j T = coordPlane x j i T := by
    ext y
    simp only [mem_coordPlane_iff]
    constructor <;> rintro ⟨hy, hfun⟩ <;> exact ⟨hy, fun k hk1 hk2 ↦ hfun k hk2 hk1⟩
  rw [partialDist2_def, partialDist2_def, h]

theorem infEDist_le_partialDist1 {n : ℕ} (i : Fin n) (x : PiLp 1 (fun _ : Fin n ↦ ℝ))
    (T : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    Metric.infEDist x T ≤ partialDist1 i x T :=
  Metric.infEDist_anti fun _ hy ↦ hy.1

theorem infEDist_le_partialDist2 {n : ℕ} (i j : Fin n) (x : PiLp 1 (fun _ : Fin n ↦ ℝ))
    (T : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    Metric.infEDist x T ≤ partialDist2 i j x T :=
  Metric.infEDist_anti fun _ hy ↦ hy.1

@[simp]
theorem partialDist1_empty {n : ℕ} (i : Fin n) (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    partialDist1 i x ∅ = ⊤ := by
  rw [partialDist1_def, coordLine_def]
  simp

@[simp]
theorem partialDist2_empty {n : ℕ} (i j : Fin n) (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    partialDist2 i j x ∅ = ⊤ := by
  rw [partialDist2_def, coordPlane_def]
  simp

/-- Along the `i`-th coordinate line through `x`, taxicab distance reduces to `|x i - y i|`. -/
theorem dist_eq_abs_of_mem_coordLine {n : ℕ} {x y : PiLp 1 (fun _ : Fin n ↦ ℝ)} {i : Fin n}
    {T : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hy : y ∈ coordLine x i T) :
    dist x y = |x i - y i| := by
  rw [dist_taxicab_eq_sum]
  refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
  rw [hy.2 j hji, sub_self, abs_zero]

/-- Along the `(i, j)`-th coordinate plane through `x` (`i ≠ j`), distance reduces to
`|x i - y i| + |x j - y j|`. -/
theorem dist_eq_add_abs_of_mem_coordPlane {n : ℕ} {x y : PiLp 1 (fun _ : Fin n ↦ ℝ)}
    {i j : Fin n} (hij : i ≠ j) {T : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))}
    (hy : y ∈ coordPlane x i j T) :
    dist x y = |x i - y i| + |x j - y j| := by
  rw [dist_taxicab_eq_sum]
  have hsum : ∑ k ∈ Finset.univ, |x k - y k| =
      |x i - y i| + |x j - y j| +
        ∑ k ∈ (Finset.univ.erase i).erase j, |x k - y k| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hj, add_assoc]
  rw [hsum]
  have hzero : ∑ k ∈ (Finset.univ.erase i).erase j, |x k - y k| = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    rw [hy.2 k hk.2 hk.1, sub_self, abs_zero]
  rw [hzero, add_zero]

theorem partialDist1_eq_iInf {n : ℕ} (i : Fin n) (x : PiLp 1 (fun _ : Fin n ↦ ℝ))
    (T : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    partialDist1 i x T = ⨅ y ∈ coordLine x i T, ENNReal.ofReal |x i - y i| := by
  rw [partialDist1_def, Metric.infEDist]
  refine iInf_congr fun y ↦ ?_
  by_cases hy : y ∈ coordLine x i T
  · simp [hy, edist_dist, dist_eq_abs_of_mem_coordLine hy]
  · simp [hy]

theorem partialDist2_eq_iInf {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) (T : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    partialDist2 i j x T =
      ⨅ y ∈ coordPlane x i j T, ENNReal.ofReal (|x i - y i| + |x j - y j|) := by
  rw [partialDist2_def, Metric.infEDist]
  refine iInf_congr fun y ↦ ?_
  by_cases hy : y ∈ coordPlane x i j T
  · simp [hy, edist_dist, dist_eq_add_abs_of_mem_coordPlane hij hy]
  · simp [hy]

end MetricAndPartialDistances

section SpheresAndGreatCircles

/-- Characterization of a taxicab sphere `σ_r(y)` in coordinate form. -/
theorem mem_taxicabSphere_iff {n : ℕ} (y : PiLp 1 (fun _ : Fin n ↦ ℝ)) (r : ℝ)
    (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    x ∈ Metric.sphere y r ↔ ∑ i : Fin n, |x i - y i| = r := by
  rw [Metric.mem_sphere, dist_taxicab_eq_sum]

/-- Every vertex `y ± r • e_i` (`r ≥ 0`) lies on the taxicab sphere `σ_r(y)`. -/
theorem taxicabSphere_vertex_mem {n : ℕ} (y : PiLp 1 (fun _ : Fin n ↦ ℝ)) {r : ℝ} (hr : 0 ≤ r)
    (i : Fin n) (s : Bool) :
    y + (if s then r else -r) • (PiLp.single 1 i (1 : ℝ) : PiLp 1 (fun _ : Fin n ↦ ℝ)) ∈
      Metric.sphere y r := by
  rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have hsingle : ‖(PiLp.single 1 i (1 : ℝ) : PiLp 1 (fun _ : Fin n ↦ ℝ))‖ = 1 := by
    rw [PiLp.norm_eq_of_L1]
    simp only [PiLp.single_apply, Real.norm_eq_abs]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsingle, mul_one]
  cases s <;> simp [abs_of_nonneg hr]

/-- The `k`-th great circle of a 3D taxicab sphere `σ_r(y)` is its slice `{x ∈ σ_r(y) | x k = y k}`.
-/
def greatCircle (y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (r : ℝ) (k : Fin 3) :
    Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  {x ∈ Metric.sphere y r | x k = y k}

theorem greatCircle_def (y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (r : ℝ) (k : Fin 3) :
    greatCircle y r k = {x ∈ Metric.sphere y r | x k = y k} := rfl

@[simp]
theorem mem_greatCircle_iff {y x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {r : ℝ} {k : Fin 3} :
    x ∈ greatCircle y r k ↔ x ∈ Metric.sphere y r ∧ x k = y k := Iff.rfl

private lemma finset_sum_apply_piLp {ι : Type*} {n : ℕ} (s : Finset ι)
    (f : ι → PiLp 1 (fun _ : Fin n ↦ ℝ)) (k : Fin n) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Every point of a taxicab sphere `σ_r(y)` (`r ≥ 0`, `0 < n`) lies in the convex hull of its `2n`
vertices `y ± r • e_i`. -/
theorem taxicabSphere_subset_convexHull_vertices {n : ℕ} (hn : 0 < n)
    (y : PiLp 1 (fun _ : Fin n ↦ ℝ)) {r : ℝ} (hr : 0 ≤ r) :
    Metric.sphere y r ⊆ convexHull ℝ
      {z : PiLp 1 (fun _ : Fin n ↦ ℝ) |
        ∃ (i : Fin n) (s : Bool), z = y + (if s then r else -r) • PiLp.single 1 i (1 : ℝ)} := by
  refine Metric.sphere_subset_closedBall.trans ?_
  intro x hx
  let i₀ : Fin n := ⟨0, hn⟩
  let V : Set (PiLp 1 (fun _ : Fin n ↦ ℝ)) :=
    {z | ∃ (i : Fin n) (s : Bool), z = y + (if s then r else -r) • PiLp.single 1 i (1 : ℝ)}
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · rw [Metric.mem_closedBall, dist_le_zero] at hx
    rw [hx]
    have hyV : y ∈ V := ⟨i₀, true, by simp⟩
    exact subset_convexHull ℝ V hyV
  · have hxsum : ∑ i : Fin n, |x i - y i| ≤ r := by
      simpa [Metric.mem_closedBall, dist_taxicab_eq_sum] using hx
    let d : Fin n → ℝ := fun i ↦ x i - y i
    let slack : ℝ := 1 - ∑ i : Fin n, |d i| / r
    have hslack_nonneg : 0 ≤ slack := by
      dsimp [slack]
      rw [sub_nonneg, ← Finset.sum_div]
      exact (div_le_one hrpos).mpr hxsum
    let w : Fin n × Bool → ℝ := fun p ↦
      (if p.2 then max (d p.1) 0 / r else max (-d p.1) 0 / r) +
        (if p.1 = i₀ then slack / 2 else 0)
    let v : Fin n × Bool → PiLp 1 (fun _ : Fin n ↦ ℝ) := fun p ↦
      y + (if p.2 then r else -r) • PiLp.single 1 p.1 (1 : ℝ)
    have hw_nonneg : ∀ p ∈ (Finset.univ : Finset (Fin n × Bool)), 0 ≤ w p := by
      intro p _
      have h1 : 0 ≤ (if p.2 then max (d p.1) 0 / r else max (-d p.1) 0 / r) := by
        cases p.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          exact div_nonneg (le_max_right _ _) hrpos.le
      have h2 : 0 ≤ (if p.1 = i₀ then slack / 2 else 0) := by
        split_ifs <;> linarith
      exact add_nonneg h1 h2
    have hw_sum : ∑ p ∈ (Finset.univ : Finset (Fin n × Bool)), w p = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      have hsplit : ∑ i : Fin n, (w (i, true) + w (i, false)) =
          (∑ i : Fin n, (max (d i) 0 / r + max (-d i) 0 / r)) +
            ∑ i : Fin n, ((if i = i₀ then slack / 2 else 0) +
              (if i = i₀ then slack / 2 else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [w]
        ring
      have hpart : ∑ i : Fin n, (max (d i) 0 / r + max (-d i) 0 / r) =
          ∑ i : Fin n, |d i| / r := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← add_div, abs_eq_max_neg]
        rcases le_total 0 (d i) with hdi | hdi
        · rw [max_eq_left hdi, max_eq_right (neg_nonpos.mpr hdi), add_zero]
          rw [max_eq_left (by linarith)]
        · rw [max_eq_right hdi, max_eq_left (neg_nonneg.mpr hdi), zero_add]
          rw [max_eq_right (by linarith)]
      have hslack_sum : ∑ i : Fin n,
          ((if i = i₀ then slack / 2 else 0) + (if i = i₀ then slack / 2 else 0)) = slack := by
        rw [Finset.sum_eq_single i₀]
        · simp [add_halves]
        · intro j _ hji
          simp [hji]
        · intro h
          exact absurd (Finset.mem_univ i₀) h
      rw [hsplit, hpart, hslack_sum]
      dsimp [slack]
      ring
    have hv_mem : ∀ p ∈ (Finset.univ : Finset (Fin n × Bool)), v p ∈ V :=
      fun p _ ↦ ⟨p.1, p.2, rfl⟩
    have hx_eq : ∑ p ∈ (Finset.univ : Finset (Fin n × Bool)), w p • v p = x := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool]
      have hcoord : ∀ p : Fin n × Bool,
          w p • v p = w p • y +
            ((if p.2 then max (d p.1) 0 else -max (-d p.1) 0) +
              (if p.1 = i₀ then (if p.2 then slack / 2 * r else -(slack / 2 * r)) else 0)) •
                PiLp.single 1 p.1 (1 : ℝ) := by
        rintro ⟨i, b⟩
        dsimp [w, v]
        rw [smul_add, smul_smul]
        congr 1
        (cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
          congr 1 <;> field_simp [hrpos.ne'])
        all_goals ring
      have hsum_y : (∑ i : Fin n, (w (i, true) + w (i, false))) • y = y := by
        have htot : ∑ i : Fin n, (w (i, true) + w (i, false)) = 1 := by
          simpa [Fintype.sum_prod_type, Fintype.sum_bool] using hw_sum
        rw [htot, one_smul]
      have hsum_pair :
          (∑ i : Fin n, (w (i, true) • v (i, true) + w (i, false) • v (i, false))) =
            y + ∑ i : Fin n, d i • PiLp.single 1 i (1 : ℝ) := by
        have hstep :
            (∑ i : Fin n, (w (i, true) • v (i, true) + w (i, false) • v (i, false))) =
              ∑ i : Fin n, ((w (i, true) + w (i, false)) • y +
                (max (d i) 0 - max (-d i) 0) • PiLp.single 1 i (1 : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hcoord (i, true), hcoord (i, false)]
          simp only [↓reduceIte, Bool.false_eq_true]
          split_ifs <;> module
        rw [hstep, Finset.sum_add_distrib, ← Finset.sum_smul, hsum_y]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        rcases le_total 0 (d i) with hdi | hdi
        · rw [max_eq_left hdi, max_eq_right (neg_nonpos.mpr hdi), sub_zero]
        · rw [max_eq_right hdi, max_eq_left (neg_nonneg.mpr hdi), zero_sub, neg_neg]
      rw [hsum_pair]
      ext k
      rw [PiLp.add_apply, finset_sum_apply_piLp, Finset.sum_eq_single k]
      · simp [d]
      · intro j _ hjk
        simp [hjk]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    rw [← hx_eq]
    exact (convex_convexHull ℝ V).sum_mem hw_nonneg hw_sum fun p hp ↦
      subset_convexHull ℝ V (hv_mem p hp)

end SpheresAndGreatCircles

section Isometries

/-- Every translation is an isometry of taxicab space. -/
theorem isometry_translate {n : ℕ} (v : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    Isometry (fun x : PiLp 1 (fun _ : Fin n ↦ ℝ) ↦ x + v) := by
  intro x y
  simp [edist_dist]

/-- Reflection across a coordinate hyperplane `{x | x k = c}` is a taxicab isometry. -/
noncomputable def coordReflect {n : ℕ} (k : Fin n) (c : ℝ)
    (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) : PiLp 1 (fun _ : Fin n ↦ ℝ) :=
  WithLp.toLp 1 (Function.update x k (2 * c - x k))

theorem coordReflect_def {n : ℕ} (k : Fin n) (c : ℝ) (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    coordReflect k c x = WithLp.toLp 1 (Function.update x k (2 * c - x k)) := rfl

@[simp]
theorem coordReflect_apply_self {n : ℕ} (k : Fin n) (c : ℝ) (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    coordReflect k c x k = 2 * c - x k := by
  rw [coordReflect_def, PiLp.toLp_apply, Function.update_self]

@[simp]
theorem coordReflect_apply_of_ne {n : ℕ} {k j : Fin n} (hjk : j ≠ k) (c : ℝ)
    (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    coordReflect k c x j = x j := by
  rw [coordReflect_def, PiLp.toLp_apply, Function.update_of_ne hjk]

theorem isometry_coordReflect {n : ℕ} (k : Fin n) (c : ℝ) :
    Isometry (coordReflect k c) := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_taxicab_eq_sum, dist_taxicab_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjk : j = k
  · subst hjk
    simp only [coordReflect_apply_self]
    have h : (2 * c - x j) - (2 * c - y j) = -(x j - y j) := by ring
    rw [h, abs_neg]
  · rw [coordReflect_apply_of_ne hjk, coordReflect_apply_of_ne hjk]

/-- Rotation by `π/2` in the `(i, j)`-coordinate plane (`x_i ↦ -x_j`, `x_j ↦ x_i`). -/
noncomputable def coordRot90 {n : ℕ} (i j : Fin n)
    (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) : PiLp 1 (fun _ : Fin n ↦ ℝ) :=
  WithLp.toLp 1 fun k ↦ if k = i then -x j else if k = j then x i else x k

theorem coordRot90_def {n : ℕ} (i j : Fin n) (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    coordRot90 i j x =
      WithLp.toLp 1 fun k ↦ if k = i then -x j else if k = j then x i else x k := rfl

@[simp]
theorem coordRot90_apply {n : ℕ} (i j k : Fin n) (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    coordRot90 i j x k = if k = i then -x j else if k = j then x i else x k := rfl

theorem isometry_coordRot90 {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Isometry (coordRot90 i j) := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_taxicab_eq_sum, dist_taxicab_eq_sum]
  rw [← Finset.add_sum_erase Finset.univ
    (fun k ↦ |coordRot90 i j x k - coordRot90 i j y k|) (Finset.mem_univ i)]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase i)
    (fun k ↦ |coordRot90 i j x k - coordRot90 i j y k|) hj_mem]
  rw [← Finset.add_sum_erase Finset.univ (fun k ↦ |x k - y k|) (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ |x k - y k|) hj_mem]
  simp only [coordRot90_apply, ↓reduceIte, hij.symm]
  have hsub : |-x j - -y j| = |x j - y j| := by
    have h : -x j - -y j = -(x j - y j) := by ring
    rw [h, abs_neg]
  rw [hsub]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
      |(if k = i then -x j else if k = j then x i else x k) -
       (if k = i then -y j else if k = j then y i else y k)| =
      ∑ k ∈ (Finset.univ.erase i).erase j, |x k - y k| := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    have hki : ¬ k = i := hk.2
    have hkj : ¬ k = j := hk.1
    simp only [hki, hkj, ↓reduceIte]
  rw [hrest]
  ring

/-- Rotation by `π/2` around the coordinate line through `p` parallel to the third axis in `ℝ³`. -/
noncomputable def coordAxisRot90 (p : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i j : Fin 3)
    (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
  p + coordRot90 i j (x - p)

theorem coordAxisRot90_def (p : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i j : Fin 3)
    (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    coordAxisRot90 p i j x = p + coordRot90 i j (x - p) := rfl

theorem isometry_coordAxisRot90 (p : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) {i j : Fin 3} (hij : i ≠ j) :
    Isometry (coordAxisRot90 p i j) := by
  have hcomp : coordAxisRot90 p i j =
      (fun u ↦ u + p) ∘ coordRot90 i j ∘ (fun u ↦ u + (-p)) := by
    ext x k
    simp [coordAxisRot90_def, sub_eq_add_neg, add_comm]
  rw [hcomp]
  exact (isometry_translate p).comp ((isometry_coordRot90 hij).comp (isometry_translate (-p)))

/-- Every signed coordinate permutation (`σ : Perm (Fin n)`, `ε : Fin n → ℤˣ`) is a linear
isometry equivalence of `PiLp 1 (fun _ : Fin n ↦ ℝ)` (generating the symmetry group `D₄` for
`n = 2` and the octahedral group for `n = 3`). -/
noncomputable def signedPermLinearIsometryEquiv {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ε : Fin n → ℤˣ) :
    PiLp 1 (fun _ : Fin n ↦ ℝ) ≃ₗᵢ[ℝ] PiLp 1 (fun _ : Fin n ↦ ℝ) :=
  let flip : ∀ _ : Fin n, ℝ ≃ₗᵢ[ℝ] ℝ := fun i ↦
    { toLinearEquiv :=
        { toFun := fun t ↦ (ε i : ℝ) * t
          invFun := fun t ↦ (ε i : ℝ) * t
          left_inv := fun t ↦ by
            cases Int.units_eq_one_or (ε i) with
            | inl h => simp [h]
            | inr h => simp [h]
          right_inv := fun t ↦ by
            cases Int.units_eq_one_or (ε i) with
            | inl h => simp [h]
            | inr h => simp [h]
          map_add' := fun a b ↦ mul_add _ a b
          map_smul' := fun r a ↦ by
            simp only [smul_eq_mul, RingHom.id_apply]
            ring }
      norm_map' := fun t ↦ by
        simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, abs_mul]
        cases Int.units_eq_one_or (ε i) with
        | inl h => simp [h]
        | inr h => simp [h] }
  (LinearIsometryEquiv.piLpCongrRight 1 flip).trans
    (LinearIsometryEquiv.piLpCongrLeft 1 ℝ ℝ σ)

@[simp]
theorem signedPermLinearIsometryEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ε : Fin n → ℤˣ) (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) (j : Fin n) :
    signedPermLinearIsometryEquiv σ ε x j = (ε (σ.symm j) : ℝ) * x (σ.symm j) := rfl

end Isometries

section Subspaces

/-- Drop the `k`-th coordinate from a vector in `ℝ³`. -/
def dropCoord (k : Fin 3) (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
  WithLp.toLp 1 (fun j : Fin 2 ↦ x (k.succAbove j))

theorem dropCoord_def (k : Fin 3) (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    dropCoord k x = WithLp.toLp 1 (fun j : Fin 2 ↦ x (k.succAbove j)) := rfl

@[simp]
theorem dropCoord_apply (k : Fin 3) (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (j : Fin 2) :
    dropCoord k x j = x (k.succAbove j) := rfl

/-- Insert `h` at the `k`-th coordinate of a 2D vector to obtain a vector in `{x | x k = h}`. -/
def insertCoord (k : Fin 3) (h : ℝ) (u : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
  match k with
  | 0 => mkVec3 h (u 0) (u 1)
  | 1 => mkVec3 (u 0) h (u 1)
  | 2 => mkVec3 (u 0) (u 1) h

theorem insertCoord_def (k : Fin 3) (h : ℝ) (u : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    insertCoord k h u = match k with
      | 0 => mkVec3 h (u 0) (u 1)
      | 1 => mkVec3 (u 0) h (u 1)
      | 2 => mkVec3 (u 0) (u 1) h := rfl

@[simp]
theorem insertCoord_self (k : Fin 3) (h : ℝ) (u : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    insertCoord k h u k = h := by
  fin_cases k <;> rfl

@[simp]
theorem insertCoord_succAbove (k : Fin 3) (h : ℝ) (u : PiLp 1 (fun _ : Fin 2 ↦ ℝ))
    (j : Fin 2) :
    insertCoord k h u (k.succAbove j) = u j := by
  fin_cases k <;> fin_cases j <;> rfl

/-- Every coordinate plane `{x : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | x k = h}` inherits the exact 2D
taxicab metric via `dropCoord k` / `insertCoord k h`. -/
def coordPlaneIsometryEquiv (k : Fin 3) (h : ℝ) :
    {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | x k = h} ≃ᵢ PiLp 1 (fun _ : Fin 2 ↦ ℝ) where
  toFun x := dropCoord k x.1
  invFun u := ⟨insertCoord k h u, insertCoord_self k h u⟩
  left_inv x := by
    ext i
    have hx : x.1 k = h := x.2
    fin_cases k <;> fin_cases i
    · exact hx.symm
    · rfl
    · rfl
    · rfl
    · exact hx.symm
    · rfl
    · rfl
    · rfl
    · exact hx.symm
  right_inv u := by
    ext j
    simp
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro x y
    change dist (dropCoord k x.1) (dropCoord k y.1) = dist x.1 y.1
    rw [dist_taxicab_eq_sum, dist_taxicab_eq_sum]
    have hsum := Fin.sum_univ_succAbove (fun i : Fin 3 ↦ |x.1 i - y.1 i|) k
    rw [hsum, x.2, y.2, sub_self, abs_zero, zero_add]
    simp [dropCoord_apply]


/-- The affine plane containing `(1,0,0)`, `(0,1,0)`, and `(0,0,1)`. -/
def unitSumPlane : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  {x | x 0 + x 1 + x 2 = 1}

theorem unitSumPlane_def :
    unitSumPlane = {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | x 0 + x 1 + x 2 = 1} := rfl

@[simp]
theorem mem_unitSumPlane_iff {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    x ∈ unitSumPlane ↔ x 0 + x 1 + x 2 = 1 := Iff.rfl


end Subspaces

end Papers.arxiv_2207_07865
