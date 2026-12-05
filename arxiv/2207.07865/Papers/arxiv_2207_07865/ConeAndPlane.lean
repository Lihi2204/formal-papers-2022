module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emily Frost, Dylan Helliwell, and Suki Shergill, "A new perspective on taxicab conic sections",
arXiv:2207.07865, https://arxiv.org/abs/2207.07865. Original paper copyright (c) 2022 Emily
Frost, Dylan Helliwell, and Suki Shergill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_07865.Metric
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FinCases

/-!
# Sections 3.1–3.3: Taxicab Cones, Slicing Plane, and Distance to a Plane

This module formalizes Sections 3.1–3.3 (and the plane-slice geometry of Section 3.5) of
*A new perspective on taxicab conic sections* (`arXiv:2207.07865`).

## Main declarations

* `taxicabPlane`, `taxicabLine`, `linePoint`:
  defining planes `P_A` and lines `ℓ_a` through the origin in `(ℝ³, d)`.
* `IsNondegenerateCone`: `A 0 * a 0 + A 1 * a 1 + A 2 * a 2 ≠ 0`, characterizing
  `ℓ_a ∩ P_A = {0}`.
* `taxicabCone`: `C(ℓ_a, P_A, κ) = {x | infDist x (ℓ_a) = κ * infDist x (P_A)}`,
  together with dilation invariance, coordinate-plane slicing reductions (`slicingPlane`,
  `liftS`, `sliceTo2D`), and a concrete non-vacuity witness (`taxicabCone_nondegenerate_witness`).
* `planeMaxNorm`, `infDist_taxicabPlane_eq`: Theorem
  `\label{disttoplanethm}` (`d(x, P_A) = |A₁ x₁ + A₂ x₂ + A₃ x₃| / max{|A₁|, |A₂|, |A₃|}`) and
  exact partial-distance decomposition.
* `IsShallowPlane`, `IsTransitionalPlane`,
  `IsSteepPlane`, `IsVerticalPlane`,
  `IsHorizontalPlane`: plane classifications, parameter spaces `𝒫`
  (`planeCubeParamSpace`), `𝒫'` (`planeAltParamSpace`), `gnomonicPlaneEquiv`, cube face/edge/vertex
  first-contact sphere characterizations (`mem_sphere_inter_taxicabPlane_iff_of_mem_cube`), and
  `P^S` (`planeSliceLine`) contact characterizations across all of `𝒫'`.

## Source correspondence

* Section 3.1 (Cones): `taxicabPlane`, `taxicabLine`, `IsNondegenerateCone`,
  `taxicabLine_inter_taxicabPlane_eq_singleton_iff`, `taxicabCone`,
  `taxicabCone_nondegenerate_witness`.
* Section 3.2 (`slicingplanesec`): `slicingPlane`, `liftS`, `sliceTo2D`,
  `taxicabCone_dilation_invariant`, `exists_isometryEquiv_coordPlane_z`.
* Section 3.3.1: `planeMaxNorm`, `partialDist1_taxicabPlane_of_ne_zero`,
  `partialDist1_taxicabPlane_of_mem`, `partialDist1_taxicabPlane_of_eq_zero_notMem`,
  `infEDist_taxicabPlane_eq`, `infDist_taxicabPlane_eq`,
  `infEDist_taxicabPlane_eq_min_partialDist1`.
* Section 3.3.2–3.3.3 & Section 3.5 (`P^S`): `planeCubeParamSpace`, `planeAltParamSpace`,
  `gnomonicPlaneEquiv`, `isShallowPlane_iff_of_mem_cube`,
  `isTransitionalPlane_iff_of_mem_cube`, `isSteepPlane_iff_of_mem_cube`,
  `mem_sphere_inter_taxicabPlane_iff_of_mem_cube`, `planeDelta`, `planeSliceLine`,
  `isSteepPlane_iff_slice_intersects_openUnitDisk`,
  `isTransitionalPlane_iff_slice_tangent`, `isShallowPlane_iff_slice_disjoint`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_07865

open Metric Set
open scoped ENNReal

section Cones

/-- The defining plane `P_A = {y ∈ ℝ³ | A 0 * y 0 + A 1 * y 1 + A 2 * y 2 = 0}` through the
origin. -/
def taxicabPlane (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  {y | A 0 * y 0 + A 1 * y 1 + A 2 * y 2 = 0}

theorem taxicabPlane_def (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    taxicabPlane A = {y | A 0 * y 0 + A 1 * y 1 + A 2 * y 2 = 0} := rfl

@[simp]
theorem mem_taxicabPlane_iff {A y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    y ∈ taxicabPlane A ↔ A 0 * y 0 + A 1 * y 1 + A 2 * y 2 = 0 := Iff.rfl

theorem zero_mem_taxicabPlane (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    (0 : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) ∈ taxicabPlane A := by
  simp

theorem taxicabPlane_nonempty (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    (taxicabPlane A).Nonempty :=
  ⟨0, zero_mem_taxicabPlane A⟩

theorem taxicabPlane_smul_mem {A y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (r : ℝ)
    (hy : y ∈ taxicabPlane A) : r • y ∈ taxicabPlane A := by
  rw [mem_taxicabPlane_iff] at hy ⊢
  simp only [PiLp.smul_apply, smul_eq_mul]
  linear_combination r * hy

theorem taxicabPlane_smul_eq {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {r : ℝ} (hr : r ≠ 0) :
    taxicabPlane (r • A) = taxicabPlane A := by
  ext y
  simp only [mem_taxicabPlane_iff, PiLp.smul_apply, smul_eq_mul]
  constructor <;> intro h
  · have hmul : r * (A 0 * y 0 + A 1 * y 1 + A 2 * y 2) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hr
  · linear_combination r * h

/-- Point `ℓ(t) = t • a` on the defining line `ℓ_a`. -/
def linePoint (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (t : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
  t • a

theorem linePoint_def (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (t : ℝ) :
    linePoint a t = t • a := rfl

@[simp]
theorem linePoint_apply (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (t : ℝ) (i : Fin 3) :
    linePoint a t i = t * a i := rfl

/-- The defining line `ℓ_a = {t • a | t ∈ ℝ}` through the origin. -/
def taxicabLine (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  {y | ∃ t : ℝ, y = linePoint a t}

theorem taxicabLine_def (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    taxicabLine a = {y | ∃ t : ℝ, y = linePoint a t} := rfl

@[simp]
theorem mem_taxicabLine_iff {a y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    y ∈ taxicabLine a ↔ ∃ t : ℝ, y = linePoint a t := Iff.rfl

theorem linePoint_mem_taxicabLine (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (t : ℝ) :
    linePoint a t ∈ taxicabLine a :=
  ⟨t, rfl⟩

theorem zero_mem_taxicabLine (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    (0 : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) ∈ taxicabLine a :=
  ⟨0, by ext i; simp⟩

theorem taxicabLine_nonempty (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    (taxicabLine a).Nonempty :=
  ⟨0, zero_mem_taxicabLine a⟩

theorem taxicabLine_smul_mem {a y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (r : ℝ)
    (hy : y ∈ taxicabLine a) : r • y ∈ taxicabLine a := by
  obtain ⟨t, rfl⟩ := hy
  refine ⟨r * t, ?_⟩
  ext i
  simp [mul_assoc]

theorem taxicabLine_smul_eq {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {r : ℝ} (hr : r ≠ 0) :
    taxicabLine (r • a) = taxicabLine a := by
  ext y
  simp only [mem_taxicabLine_iff]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t * r, by ext i; simp [mul_assoc]⟩
  · rintro ⟨t, rfl⟩
    refine ⟨t / r, ?_⟩
    ext i
    simp only [linePoint_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hr]

/-- Standing nondegeneracy condition for a taxicab cone: `A 0 * a 0 + A 1 * a 1 + A 2 * a 2 ≠ 0`,
which holds if and only if `ℓ_a ∩ P_A = {0}`. -/
def IsNondegenerateCone (A a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : Prop :=
  A 0 * a 0 + A 1 * a 1 + A 2 * a 2 ≠ 0

theorem isNondegenerateCone_def (A a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    IsNondegenerateCone A a ↔ A 0 * a 0 + A 1 * a 1 + A 2 * a 2 ≠ 0 := Iff.rfl

theorem isNondegenerateCone_iff (A a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    IsNondegenerateCone A a ↔ A 0 * a 0 + A 1 * a 1 + A 2 * a 2 ≠ 0 := Iff.rfl

/-- `ℓ_a ∩ P_A = {0}` if and only if `IsNondegenerateCone A a` (when `a ≠ 0`). -/
theorem taxicabLine_inter_taxicabPlane_eq_singleton_iff {A a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha : a ≠ 0) :
    taxicabLine a ∩ taxicabPlane A = {0} ↔ IsNondegenerateCone A a := by
  rw [isNondegenerateCone_def]
  constructor
  · intro hinter hzero
    have ha_mem : a ∈ taxicabLine a ∩ taxicabPlane A :=
      ⟨⟨1, by ext i; simp⟩, by rw [mem_taxicabPlane_iff]; exact hzero⟩
    rw [hinter, mem_singleton_iff] at ha_mem
    exact ha ha_mem
  · intro hne
    ext y
    simp only [mem_inter_iff, mem_taxicabLine_iff, mem_taxicabPlane_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨t, rfl⟩, hp⟩
      simp only [linePoint_apply] at hp
      have hmul : t * (A 0 * a 0 + A 1 * a 1 + A 2 * a 2) = 0 := by linarith
      have ht : t = 0 := (mul_eq_zero.mp hmul).resolve_right hne
      subst ht
      ext i
      simp
    · rintro rfl
      exact ⟨⟨0, by ext i; simp⟩, by simp⟩

/-- The taxicab cone `C(ℓ_a, P_A, κ) = {x ∈ ℝ³ | d(x, ℓ_a) = κ * d(x, P_A)}`. -/
noncomputable def taxicabCone (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) :
    Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  {x | Metric.infDist x (taxicabLine a) = κ * Metric.infDist x (taxicabPlane A)}

theorem taxicabCone_def (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) :
    taxicabCone a A κ =
      {x | Metric.infDist x (taxicabLine a) = κ * Metric.infDist x (taxicabPlane A)} := rfl

@[simp]
theorem mem_taxicabCone_iff {a A x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {κ : ℝ} :
    x ∈ taxicabCone a A κ ↔
      Metric.infDist x (taxicabLine a) = κ * Metric.infDist x (taxicabPlane A) := Iff.rfl

theorem zero_mem_taxicabCone (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) :
    (0 : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) ∈ taxicabCone a A κ := by
  rw [mem_taxicabCone_iff]
  rw [Metric.infDist_zero_of_mem (zero_mem_taxicabLine a),
    Metric.infDist_zero_of_mem (zero_mem_taxicabPlane A), mul_zero]

theorem taxicabCone_smul_line {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (κ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    taxicabCone (r • a) A κ = taxicabCone a A κ := by
  ext x
  simp only [mem_taxicabCone_iff, taxicabLine_smul_eq hr]

theorem taxicabCone_smul_plane {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (κ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    taxicabCone a (r • A) κ = taxicabCone a A κ := by
  ext x
  simp only [mem_taxicabCone_iff, taxicabPlane_smul_eq hr]

private lemma edist_smul_pos {r : ℝ} (hr : 0 < r) (x y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    edist (r • x) (r • y) = ENNReal.ofReal r * edist x y := by
  rw [edist_dist, edist_dist, dist_smul_taxicab, abs_of_pos hr, ENNReal.ofReal_mul hr.le]

private lemma infEDist_smul_pos_le {T : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))}
    (hT : ∀ {s : ℝ} {y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}, 0 < s → y ∈ T → s • y ∈ T)
    {r : ℝ} (hr : 0 < r) (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    Metric.infEDist (r • x) T ≤ ENNReal.ofReal r * Metric.infEDist x T := by
  have hr_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hr_ne_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hinv_le : (ENNReal.ofReal r)⁻¹ * Metric.infEDist (r • x) T ≤ Metric.infEDist x T := by
    rw [Metric.le_infEDist]
    intro y hy
    have hle : Metric.infEDist (r • x) T ≤ edist (r • x) (r • y) :=
      Metric.infEDist_le_edist_of_mem (hT hr hy)
    rw [edist_smul_pos hr] at hle
    calc (ENNReal.ofReal r)⁻¹ * Metric.infEDist (r • x) T
      _ ≤ (ENNReal.ofReal r)⁻¹ * (ENNReal.ofReal r * edist x y) := mul_le_mul_right hle _
      _ = edist x y := by rw [← mul_assoc, ENNReal.inv_mul_cancel hr_ne0 hr_ne_top, one_mul]
  calc Metric.infEDist (r • x) T
    _ = ENNReal.ofReal r * ((ENNReal.ofReal r)⁻¹ * Metric.infEDist (r • x) T) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hr_ne0 hr_ne_top, one_mul]
    _ ≤ ENNReal.ofReal r * Metric.infEDist x T := mul_le_mul_right hinv_le _

private lemma infEDist_smul_pos {T : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))}
    (hT : ∀ {s : ℝ} {y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}, 0 < s → y ∈ T → s • y ∈ T)
    {r : ℝ} (hr : 0 < r) (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    Metric.infEDist (r • x) T = ENNReal.ofReal r * Metric.infEDist x T := by
  refine le_antisymm (infEDist_smul_pos_le hT hr x) ?_
  have hr_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hr_ne_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 := infEDist_smul_pos_le hT (inv_pos.mpr hr) (r • x)
  rw [inv_smul_smul₀ hr.ne', ENNReal.ofReal_inv_of_pos hr] at h1
  calc ENNReal.ofReal r * Metric.infEDist x T
    _ ≤ ENNReal.ofReal r * ((ENNReal.ofReal r)⁻¹ * Metric.infEDist (r • x) T) :=
        mul_le_mul_right h1 _
    _ = Metric.infEDist (r • x) T := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hr_ne0 hr_ne_top, one_mul]

private lemma infDist_smul_pos {T : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))}
    (hT : ∀ {s : ℝ} {y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}, 0 < s → y ∈ T → s • y ∈ T)
    {r : ℝ} (hr : 0 < r) (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    Metric.infDist (r • x) T = r * Metric.infDist x T := by
  rw [Metric.infDist, Metric.infDist, infEDist_smul_pos hT hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hr.le]

/-- Positive dilations preserve every taxicab cone `C(ℓ_a, P_A, κ)`. -/
theorem taxicabCone_dilation_invariant {a A x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (κ : ℝ)
    {r : ℝ} (hr : 0 < r) :
    x ∈ taxicabCone a A κ ↔ r • x ∈ taxicabCone a A κ := by
  rw [mem_taxicabCone_iff, mem_taxicabCone_iff]
  rw [infDist_smul_pos (fun {s y} _ hy ↦ taxicabLine_smul_mem s hy) hr x]
  rw [infDist_smul_pos (fun {s y} _ hy ↦ taxicabPlane_smul_mem s hy) hr x]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    have hmul : r * Metric.infDist x (taxicabLine a) =
        r * (κ * Metric.infDist x (taxicabPlane A)) := by linarith
    exact mul_left_cancel₀ hr.ne' hmul

end Cones

section SlicingPlane

/-- The horizontal slicing plane `S = {x ∈ ℝ³ | x 2 = 1}` (`x₃ = 1` in 1-based paper indexing).
-/
def slicingPlane : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  {x | x 2 = 1}

theorem slicingPlane_def :
    slicingPlane = {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | x 2 = 1} := rfl

@[simp]
theorem mem_slicingPlane_iff {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    x ∈ slicingPlane ↔ x 2 = 1 := Iff.rfl

/-- Lift a 2D point `(u 0, u 1)` to `(u 0, u 1, 1) ∈ slicingPlane`. -/
def liftS (u : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) : PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
  mkVec3 (u 0) (u 1) 1

theorem liftS_def (u : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    liftS u = mkVec3 (u 0) (u 1) 1 := rfl

@[simp]
theorem liftS_zero (u : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) : liftS u 0 = u 0 := rfl

@[simp]
theorem liftS_one (u : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) : liftS u 1 = u 1 := rfl

@[simp]
theorem liftS_two (u : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) : liftS u 2 = 1 := rfl

theorem liftS_mem_slicingPlane (u : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    liftS u ∈ slicingPlane := rfl

@[simp]
theorem dropCoord_liftS (u : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    dropCoord 2 (liftS u) = u := by
  ext j
  fin_cases j <;> rfl

theorem liftS_dropCoord {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hx : x ∈ slicingPlane) :
    liftS (dropCoord 2 x) = x := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · exact hx.symm

/-- View a subset `T ⊆ ℝ³` sliced by `slicingPlane` as a subset of `(ℝ², d)`. -/
def sliceTo2D (T : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
  {u | liftS u ∈ T}

theorem sliceTo2D_def (T : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) :
    sliceTo2D T = {u | liftS u ∈ T} := rfl

@[simp]
theorem mem_sliceTo2D_iff {T : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))}
    {u : PiLp 1 (fun _ : Fin 2 ↦ ℝ)} :
    u ∈ sliceTo2D T ↔ liftS u ∈ T := Iff.rfl

/-- Every coordinate plane `{x | x k = h}` in `ℝ³` maps via a signed coordinate-permutation
linear isometry onto `{y | y 2 = |h|}`. -/
theorem exists_isometryEquiv_coordPlane_z (k : Fin 3) (h : ℝ) :
    ∃ Φ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ≃ₗᵢ[ℝ] PiLp 1 (fun _ : Fin 3 ↦ ℝ),
      Φ '' {x | x k = h} = {y | y 2 = |h|} := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap k 2
  let ε : Fin 3 → ℤˣ := fun j ↦ if j = k then (if h < 0 then -1 else 1) else 1
  refine ⟨signedPermLinearIsometryEquiv σ ε, ?_⟩
  ext y
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨x, hxk, rfl⟩
    rw [signedPermLinearIsometryEquiv_apply]
    have hσ : σ.symm 2 = k := by simp [σ]
    rw [hσ]
    simp only [ε, ↓reduceIte]
    split_ifs with hh
    · simp [hxk, abs_of_neg hh]
    · simp [hxk, abs_of_nonneg (not_lt.mp hh)]
  · intro hy
    refine ⟨(signedPermLinearIsometryEquiv σ ε).symm y, ?_,
      (signedPermLinearIsometryEquiv σ ε).apply_symm_apply y⟩
    have happly := signedPermLinearIsometryEquiv_apply σ ε
      ((signedPermLinearIsometryEquiv σ ε).symm y) 2
    rw [(signedPermLinearIsometryEquiv σ ε).apply_symm_apply] at happly
    have hσ : σ.symm 2 = k := by simp [σ]
    rw [hσ, hy] at happly
    by_cases hh : h < 0
    · have hε : (ε k : ℝ) = -1 := by simp [ε, hh]
      rw [hε, abs_of_neg hh] at happly
      linarith
    · have hε : (ε k : ℝ) = 1 := by simp [ε, hh]
      rw [hε, abs_of_nonneg (not_lt.mp hh)] at happly
      linarith

/-- Any nonzero `z = h` slice (`h ≠ 0`) of a taxicab cone is similar (via scaling by `|h|⁻¹`)
to the unit slice `taxicabCone a A κ ∩ slicingPlane` (up to ambient isometry to `z = |h|`). -/
theorem coordPlane_cone_slice_similar {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (κ : ℝ)
    {h : ℝ} (hh : h ≠ 0) (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    x ∈ taxicabCone a A κ ∩ {y | y 2 = |h|} ↔
      (|h|⁻¹ • x) ∈ taxicabCone a A κ ∩ slicingPlane := by
  have hpos : 0 < |h|⁻¹ := inv_pos.mpr (abs_pos.mpr hh)
  simp only [mem_inter_iff, mem_ofPred_eq, mem_slicingPlane_iff, PiLp.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨hx_cone, hxz⟩
    refine ⟨(taxicabCone_dilation_invariant κ hpos).mp hx_cone, ?_⟩
    rw [hxz, inv_mul_cancel₀ (abs_pos.mpr hh).ne']
  · rintro ⟨hx_cone, hxz⟩
    refine ⟨(taxicabCone_dilation_invariant κ hpos).mpr hx_cone, ?_⟩
    have hne : |h| ≠ 0 := (abs_pos.mpr hh).ne'
    calc x 2 = |h| * (|h|⁻¹ * x 2) := by field_simp [hne]
      _ = |h| * 1 := by rw [hxz]
      _ = |h| := mul_one _

end SlicingPlane

section PlaneDistance

/-- `M = max{|A₀|, |A₁|, |A₂|}` appearing in the denominator of `d(x, P_A)`. -/
def planeMaxNorm (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : ℝ :=
  max (|A 0|) (max (|A 1|) (|A 2|))

theorem planeMaxNorm_def (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    planeMaxNorm A = max (|A 0|) (max (|A 1|) (|A 2|)) := rfl

theorem planeMaxNorm_nonneg (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    0 ≤ planeMaxNorm A :=
  le_trans (abs_nonneg (A 0)) (le_max_left _ _)

theorem planeMaxNorm_pos_iff (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    0 < planeMaxNorm A ↔ A ≠ 0 := by
  rw [planeMaxNorm_def]
  constructor
  · intro h hz
    simp [hz] at h
  · intro hne
    by_contra hle
    push Not at hle
    have h0 : |A 0| ≤ 0 := (le_max_left _ _).trans hle
    have h1 : |A 1| ≤ 0 := (le_max_left _ _).trans ((le_max_right _ _).trans hle)
    have h2 : |A 2| ≤ 0 := (le_max_right _ _).trans ((le_max_right _ _).trans hle)
    apply hne
    ext i
    fin_cases i
    · exact abs_nonpos_iff.mp h0
    · exact abs_nonpos_iff.mp h1
    · exact abs_nonpos_iff.mp h2

theorem abs_coord_le_planeMaxNorm (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i : Fin 3) :
    |A i| ≤ planeMaxNorm A := by
  rw [planeMaxNorm_def]
  fin_cases i
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem planeMaxNorm_smul (r : ℝ) (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    planeMaxNorm (r • A) = |r| * planeMaxNorm A := by
  rw [planeMaxNorm_def, planeMaxNorm_def]
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul]
  rw [← mul_max_of_nonneg _ _ (abs_nonneg r), ← mul_max_of_nonneg _ _ (abs_nonneg r)]

theorem exists_coord_eq_planeMaxNorm (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    ∃ i : Fin 3, |A i| = planeMaxNorm A := by
  rw [planeMaxNorm_def]
  rcases le_total (|A 0|) (max (|A 1|) (|A 2|)) with h0 | h0
  · rw [max_eq_right h0]
    rcases le_total (|A 1|) (|A 2|) with h1 | h1
    · exact ⟨2, by rw [max_eq_right h1]⟩
    · exact ⟨1, by rw [max_eq_left h1]⟩
  · exact ⟨0, by rw [max_eq_left h0]⟩

private lemma plane_dot_sub_eval (A x y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    (A 0 * x 0 + A 1 * x 1 + A 2 * x 2) - (A 0 * y 0 + A 1 * y 1 + A 2 * y 2) =
      A 0 * (x 0 - y 0) + A 1 * (x 1 - y 1) + A 2 * (x 2 - y 2) := by
  ring

private lemma plane_dot_diff_coordLine {A x y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {i : Fin 3}
    (hy : y ∈ coordLine x i (taxicabPlane A)) :
    A i * (x i - y i) = A 0 * x 0 + A 1 * x 1 + A 2 * x 2 := by
  have hyP : A 0 * y 0 + A 1 * y 1 + A 2 * y 2 = 0 := hy.1
  have hrest : ∑ j ∈ Finset.univ.erase i, A j * y j =
      ∑ j ∈ Finset.univ.erase i, A j * x j :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hy.2 j (Finset.mem_erase.mp hj).1]
  have hy_tot := Finset.add_sum_erase Finset.univ (fun j ↦ A j * y j) (Finset.mem_univ i)
  have hx_tot := Finset.add_sum_erase Finset.univ (fun j ↦ A j * x j) (Finset.mem_univ i)
  rw [Fin.sum_univ_three] at hy_tot hx_tot
  rw [mul_sub]
  linarith

/-- Explicit formula for the `i`-th partial distance `d_i(x, P_A)` when `A i ≠ 0`. -/
theorem partialDist1_taxicabPlane_of_ne_zero {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {i : Fin 3}
    (hAi : A i ≠ 0) (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    partialDist1 i x (taxicabPlane A) =
      ENNReal.ofReal (|A 0 * x 0 + A 1 * x 1 + A 2 * x 2| / |A i|) := by
  rw [partialDist1_def]
  let val := (A 0 * x 0 + A 1 * x 1 + A 2 * x 2) / A i
  let y : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp 1 (Function.update x i (x i - val))
  have hy_line : y ∈ coordLine x i (taxicabPlane A) := by
    rw [mem_coordLine_iff]
    refine ⟨?_, ?_⟩
    · rw [mem_taxicabPlane_iff, ← Fin.sum_univ_three (fun j ↦ A j * y j)]
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ A j * y j) (Finset.mem_univ i)]
      have hrest : ∑ j ∈ Finset.univ.erase i, A j * y j =
          ∑ j ∈ Finset.univ.erase i, A j * x j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [y, hji]
      rw [hrest]
      have hyi : A i * y i = A i * x i - (A 0 * x 0 + A 1 * x 1 + A 2 * x 2) := by
        have hup : y i = x i - val := by simp [y]
        rw [hup, mul_sub]
        dsimp [val]
        rw [mul_div_cancel₀ _ hAi]
      rw [hyi]
      have htot := Finset.add_sum_erase Finset.univ (fun j ↦ A j * x j) (Finset.mem_univ i)
      rw [Fin.sum_univ_three] at htot
      linarith
    · intro j hji
      simp [y, hji]
  have hed : edist x y = ENNReal.ofReal (|A 0 * x 0 + A 1 * x 1 + A 2 * x 2| / |A i|) := by
    rw [edist_dist, dist_eq_abs_of_mem_coordLine hy_line]
    have hxi : x i - y i = val := by simp [y]
    rw [hxi, abs_div]
  refine le_antisymm ?_ ?_
  · rw [← hed]
    exact Metric.infEDist_le_edist_of_mem hy_line
  · rw [Metric.le_infEDist]
    intro z hz
    rw [edist_dist, dist_eq_abs_of_mem_coordLine hz]
    have hdot := plane_dot_diff_coordLine hz
    have hEq : |A i| * |x i - z i| = |A 0 * x 0 + A 1 * x 1 + A 2 * x 2| := by
      rw [← abs_mul, hdot]
    have hdiv : |x i - z i| = |A 0 * x 0 + A 1 * x 1 + A 2 * x 2| / |A i| := by
      have ha_ne : |A i| ≠ 0 := abs_ne_zero.mpr hAi
      field_simp [ha_ne]
      linarith
    rw [hdiv]

/-- When `x ∈ P_A`, `partialDist1 i x (taxicabPlane A) = 0`. -/
theorem partialDist1_taxicabPlane_of_mem {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (i : Fin 3)
    {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hx : x ∈ taxicabPlane A) :
    partialDist1 i x (taxicabPlane A) = 0 := by
  rw [partialDist1_def]
  exact Metric.infEDist_zero_of_mem (mem_coordLine_iff.mpr ⟨hx, fun _ _ ↦ rfl⟩)

/-- When `A i = 0` and `x ∉ P_A`, `partialDist1 i x (taxicabPlane A) = ⊤`. -/
theorem partialDist1_taxicabPlane_of_eq_zero_notMem {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {i : Fin 3}
    (hAi : A i = 0) {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hx : x ∉ taxicabPlane A) :
    partialDist1 i x (taxicabPlane A) = ⊤ := by
  rw [partialDist1_def]
  have hempty : coordLine x i (taxicabPlane A) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro y hy
    have hdot := plane_dot_diff_coordLine hy
    rw [hAi, zero_mul] at hdot
    exact hx hdot.symm
  rw [hempty, Metric.infEDist_empty]

/-- Theorem `\label{disttoplanethm}` (extended metric version): for `A ≠ 0`,
`infEDist x (P_A) = ENNReal.ofReal (|A 0 * x 0 + A 1 * x 1 + A 2 * x 2| / planeMaxNorm A)`. -/
theorem infEDist_taxicabPlane_eq {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0)
    (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    Metric.infEDist x (taxicabPlane A) =
      ENNReal.ofReal (|A 0 * x 0 + A 1 * x 1 + A 2 * x 2| / planeMaxNorm A) := by
  have hMpos : 0 < planeMaxNorm A := (planeMaxNorm_pos_iff A).mpr hA
  obtain ⟨i₀, hi₀⟩ := exists_coord_eq_planeMaxNorm A
  have hAi₀ : A i₀ ≠ 0 := abs_pos.mp (hi₀.symm ▸ hMpos)
  refine le_antisymm ?_ ?_
  · calc Metric.infEDist x (taxicabPlane A)
      _ ≤ partialDist1 i₀ x (taxicabPlane A) := infEDist_le_partialDist1 i₀ x (taxicabPlane A)
      _ = ENNReal.ofReal (|A 0 * x 0 + A 1 * x 1 + A 2 * x 2| / |A i₀|) :=
          partialDist1_taxicabPlane_of_ne_zero hAi₀ x
      _ = ENNReal.ofReal (|A 0 * x 0 + A 1 * x 1 + A 2 * x 2| / planeMaxNorm A) := by
          rw [hi₀]
  · rw [Metric.le_infEDist]
    intro y hy
    rw [mem_taxicabPlane_iff] at hy
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have hbound : |A 0 * x 0 + A 1 * x 1 + A 2 * x 2| ≤ planeMaxNorm A * dist x y := by
      have hsub := plane_dot_sub_eval A x y
      rw [hy, sub_zero] at hsub
      rw [hsub, dist_taxicab_fin3]
      have h0 : |A 0 * (x 0 - y 0)| ≤ planeMaxNorm A * |x 0 - y 0| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_coord_le_planeMaxNorm A 0) (abs_nonneg _)
      have h1 : |A 1 * (x 1 - y 1)| ≤ planeMaxNorm A * |x 1 - y 1| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_coord_le_planeMaxNorm A 1) (abs_nonneg _)
      have h2 : |A 2 * (x 2 - y 2)| ≤ planeMaxNorm A * |x 2 - y 2| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_coord_le_planeMaxNorm A 2) (abs_nonneg _)
      calc |A 0 * (x 0 - y 0) + A 1 * (x 1 - y 1) + A 2 * (x 2 - y 2)|
        _ ≤ |A 0 * (x 0 - y 0) + A 1 * (x 1 - y 1)| + |A 2 * (x 2 - y 2)| := abs_add_le _ _
        _ ≤ |A 0 * (x 0 - y 0)| + |A 1 * (x 1 - y 1)| + |A 2 * (x 2 - y 2)| := by
            linarith [abs_add_le (A 0 * (x 0 - y 0)) (A 1 * (x 1 - y 1))]
        _ ≤ planeMaxNorm A * (|x 0 - y 0| + |x 1 - y 1| + |x 2 - y 2|) := by linarith
    exact (div_le_iff₀' hMpos).mpr hbound

/-- Theorem `\label{disttoplanethm}` (Equation `\eqref{disttoplaneeq}`): for `A ≠ 0`,
`d(x, P_A) = |A₀ x₀ + A₁ x₁ + A₂ x₂| / max{|A₀|, |A₁|, |A₂|}`. -/
theorem infDist_taxicabPlane_eq {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0)
    (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    Metric.infDist x (taxicabPlane A) =
      |A 0 * x 0 + A 1 * x 1 + A 2 * x 2| / planeMaxNorm A := by
  rw [Metric.infDist, infEDist_taxicabPlane_eq hA, ENNReal.toReal_ofReal]
  exact div_nonneg (abs_nonneg _) (planeMaxNorm_nonneg A)

/-- The distance from `x` to `P_A` equals `min {d_0(x, P_A), d_1(x, P_A), d_2(x, P_A)}`. -/
theorem infEDist_taxicabPlane_eq_min_partialDist1 {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0)
    (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    Metric.infEDist x (taxicabPlane A) =
      min (partialDist1 0 x (taxicabPlane A))
        (min (partialDist1 1 x (taxicabPlane A)) (partialDist1 2 x (taxicabPlane A))) := by
  refine le_antisymm ?_ ?_
  · exact le_min (infEDist_le_partialDist1 0 x _)
      (le_min (infEDist_le_partialDist1 1 x _) (infEDist_le_partialDist1 2 x _))
  · obtain ⟨i₀, hi₀⟩ := exists_coord_eq_planeMaxNorm A
    have hMpos : 0 < planeMaxNorm A := (planeMaxNorm_pos_iff A).mpr hA
    have hAi₀ : A i₀ ≠ 0 := abs_pos.mp (hi₀.symm ▸ hMpos)
    have hp : partialDist1 i₀ x (taxicabPlane A) = Metric.infEDist x (taxicabPlane A) := by
      rw [partialDist1_taxicabPlane_of_ne_zero hAi₀, infEDist_taxicabPlane_eq hA, hi₀]
    fin_cases i₀
    · exact (min_le_left _ _).trans_eq hp
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans_eq hp)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans_eq hp)

/-- Concrete non-vacuity witness: `x = (1, 0, 1) ≠ 0` lies on the nondegenerate taxicab cone
`C(ℓ_{(0,0,1)}, P_{(0,0,1)}, 1)` with `x ∉ P_A`, `d(x, P_A) = 1`, and `d(x, ℓ_a) = 1`. -/
theorem taxicabCone_nondegenerate_witness :
    let a := mkVec3 0 0 1
    let A := mkVec3 0 0 1
    let x := mkVec3 1 0 1
    a ≠ 0 ∧ A ≠ 0 ∧ IsNondegenerateCone A a ∧ x ≠ 0 ∧
      x ∉ taxicabPlane A ∧
      Metric.infDist x (taxicabPlane A) = 1 ∧
      Metric.infDist x (taxicabLine a) = 1 ∧
      x ∈ taxicabCone a A 1 := by
  intro a A x
  have ha : a ≠ 0 := by
    intro h
    have h2 := congrArg (· 2) h
    simp [a] at h2
  have hA : A ≠ 0 := ha
  have hx : x ≠ 0 := by
    intro h
    have h0 := congrArg (· 0) h
    simp [x] at h0
  have hnd : IsNondegenerateCone A a := by
    simp [isNondegenerateCone_def, A, a]
  have hxP : x ∉ taxicabPlane A := by
    simp [mem_taxicabPlane_iff, A, x]
  have hdP : Metric.infDist x (taxicabPlane A) = 1 := by
    rw [infDist_taxicabPlane_eq hA x]
    simp [A, x, planeMaxNorm_def]
  have hdL : Metric.infDist x (taxicabLine a) = 1 := by
    have hed : Metric.infEDist x (taxicabLine a) = 1 := by
      refine le_antisymm ?_ ?_
      · have hmem : linePoint a 1 ∈ taxicabLine a := linePoint_mem_taxicabLine a 1
        have hle : Metric.infEDist x (taxicabLine a) ≤ edist x (linePoint a 1) :=
          Metric.infEDist_le_edist_of_mem hmem
        have hed1 : edist x (linePoint a 1) = 1 := by
          rw [edist_dist, dist_taxicab_fin3]
          simp [x, a]
        exact hle.trans_eq hed1
      · rw [Metric.le_infEDist]
        rintro y ⟨t, rfl⟩
        rw [edist_dist, dist_taxicab_fin3]
        simp only [x, a, mkVec3_zero, mkVec3_one, mkVec3_two, linePoint_apply, mul_zero,
          sub_zero, abs_one, abs_zero, add_zero, mul_one]
        exact ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_right (abs_nonneg _))
    rw [Metric.infDist, hed, ENNReal.toReal_one]
  refine ⟨ha, hA, hnd, hx, hxP, hdP, hdL, ?_⟩
  rw [mem_taxicabCone_iff, hdL, hdP, one_mul]

end PlaneDistance

section PlaneParameterSpaces

/-- A defining plane `P_A` (`A ≠ 0`) is shallow if `max{|A₀|, |A₁|, |A₂|}` is strictly attained
by `|A₂|` alone. -/
def IsShallowPlane (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : Prop :=
  A ≠ 0 ∧ |A 0| < |A 2| ∧ |A 1| < |A 2|

theorem isShallowPlane_def (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    IsShallowPlane A ↔ A ≠ 0 ∧ |A 0| < |A 2| ∧ |A 1| < |A 2| := Iff.rfl

/-- A defining plane `P_A` (`A ≠ 0`) is transitional if `max{|A₀|, |A₁|, |A₂|}` is attained by
`|A₂|` together with at least one of `|A₀|, |A₁|`. -/
def IsTransitionalPlane (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : Prop :=
  A ≠ 0 ∧ max (|A 0|) (|A 1|) = |A 2|

theorem isTransitionalPlane_def (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    IsTransitionalPlane A ↔ A ≠ 0 ∧ max (|A 0|) (|A 1|) = |A 2| := Iff.rfl

/-- A defining plane `P_A` (`A ≠ 0`) is steep if `max{|A₀|, |A₁|} > |A₂|`. -/
def IsSteepPlane (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : Prop :=
  A ≠ 0 ∧ |A 2| < max (|A 0|) (|A 1|)

theorem isSteepPlane_def (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    IsSteepPlane A ↔ A ≠ 0 ∧ |A 2| < max (|A 0|) (|A 1|) := Iff.rfl

/-- A defining plane `P_A` (`A ≠ 0`) is vertical if `A 2 = 0`. -/
def IsVerticalPlane (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : Prop :=
  A ≠ 0 ∧ A 2 = 0

theorem isVerticalPlane_def (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    IsVerticalPlane A ↔ A ≠ 0 ∧ A 2 = 0 := Iff.rfl

/-- A defining plane `P_A` (`A ≠ 0`) is horizontal (parallel to `S`) if `A 0 = 0 ∧ A 1 = 0`. -/
def IsHorizontalPlane (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : Prop :=
  A ≠ 0 ∧ A 0 = 0 ∧ A 1 = 0

theorem isHorizontalPlane_def (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    IsHorizontalPlane A ↔ A ≠ 0 ∧ A 0 = 0 ∧ A 1 = 0 := Iff.rfl

theorem isSteepPlane_of_isVerticalPlane {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hv : IsVerticalPlane A) : IsSteepPlane A := by
  refine ⟨hv.1, ?_⟩
  rw [hv.2, abs_zero]
  by_contra hle
  push Not at hle
  apply hv.1
  ext i
  fin_cases i
  · exact abs_nonpos_iff.mp ((le_max_left _ _).trans hle)
  · exact abs_nonpos_iff.mp ((le_max_right _ _).trans hle)
  · exact hv.2

theorem isShallowPlane_of_isHorizontalPlane {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalPlane A) : IsShallowPlane A := by
  have hA2 : A 2 ≠ 0 := by
    intro h2
    apply hh.1
    ext i
    fin_cases i
    · exact hh.2.1
    · exact hh.2.2
    · exact h2
  refine ⟨hh.1, ?_, ?_⟩ <;> simp [hh.2.1, hh.2.2, abs_pos.mpr hA2]

/-- Every nonzero defining plane parameter is either shallow, transitional, or steep (and no two
hold simultaneously). -/
theorem plane_trichotomy {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0) :
    IsShallowPlane A ∨ IsTransitionalPlane A ∨ IsSteepPlane A := by
  rcases lt_trichotomy (max (|A 0|) (|A 1|)) (|A 2|) with hlt | heq | hgt
  · exact Or.inl ⟨hA, max_lt_iff.mp hlt⟩
  · exact Or.inr (Or.inl ⟨hA, heq⟩)
  · exact Or.inr (Or.inr ⟨hA, hgt⟩)

/-- The cubic parameter space `𝒫 = {A ∈ ℝ³ | max{|A₀|, |A₁|, |A₂|} = 1}` for defining planes. -/
def planeCubeParamSpace : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  {A | planeMaxNorm A = 1}

theorem planeCubeParamSpace_def :
    planeCubeParamSpace = {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | planeMaxNorm A = 1} := rfl

@[simp]
theorem mem_planeCubeParamSpace_iff {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    A ∈ planeCubeParamSpace ↔ planeMaxNorm A = 1 := Iff.rfl

theorem ne_zero_of_mem_planeCubeParamSpace {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : A ∈ planeCubeParamSpace) : A ≠ 0 :=
  (planeMaxNorm_pos_iff A).mp (by rw [mem_planeCubeParamSpace_iff] at hA; linarith)

/-- For `A ∈ 𝒫`, `d(x, P_A) = |A₀ x₀ + A₁ x₁ + A₂ x₂|`. -/
theorem infDist_taxicabPlane_of_mem_cube {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : A ∈ planeCubeParamSpace) (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    Metric.infDist x (taxicabPlane A) = |A 0 * x 0 + A 1 * x 1 + A 2 * x 2| := by
  rw [infDist_taxicabPlane_eq (ne_zero_of_mem_planeCubeParamSpace hA),
    mem_planeCubeParamSpace_iff.mp hA, div_one]

/-- Double-cover symmetry on `𝒫`: `A ∈ 𝒫 ↔ -A ∈ 𝒫` and `P_{-A} = P_A`. -/
theorem planeCubeParamSpace_neg_mem {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    -A ∈ planeCubeParamSpace ↔ A ∈ planeCubeParamSpace := by
  simp [planeMaxNorm_def]

theorem taxicabPlane_neg (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    taxicabPlane (-A) = taxicabPlane A := by
  have h : -A = (-1 : ℝ) • A := by ext i; simp
  rw [h]
  exact taxicabPlane_smul_eq (by norm_num)

/-- The planar parameter space `𝒫' = {A | A 2 = 1} ∪ {A ≠ 0 | A 2 = 0}`. -/
def planeAltParamSpace : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  {A | A 2 = 1} ∪ {A | A ≠ 0 ∧ A 2 = 0}

theorem planeAltParamSpace_def :
    planeAltParamSpace =
      {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | A 2 = 1} ∪ {A | A ≠ 0 ∧ A 2 = 0} := rfl

@[simp]
theorem mem_planeAltParamSpace_iff {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    A ∈ planeAltParamSpace ↔ A 2 = 1 ∨ (A ≠ 0 ∧ A 2 = 0) := Iff.rfl

theorem ne_zero_of_mem_planeAltParamSpace {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : A ∈ planeAltParamSpace) : A ≠ 0 := by
  rcases hA with h1 | ⟨hne, _⟩
  · intro hz
    simp [hz] at h1
  · exact hne

/-- The vertical indicator `δ` (`1` if `P_A` is non-vertical, `0` if vertical). -/
noncomputable def planeDelta (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : ℝ :=
  if A 2 = 0 then 0 else 1

theorem planeDelta_def (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    planeDelta A = if A 2 = 0 then 0 else 1 := rfl

theorem planeDelta_eq_of_mem_altParamSpace {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : A ∈ planeAltParamSpace) : planeDelta A = A 2 := by
  rw [mem_planeAltParamSpace_iff] at hA
  rcases hA with h1 | ⟨_, h0⟩
  · simp [planeDelta_def, h1]
  · simp [planeDelta_def, h0]

/-- Gnomonic bijection between the upper half `{A ∈ 𝒫 | A 2 > 0}` of the parameter cube and
the finite affine slice `{A ∈ 𝒫' | A 2 = 1}`. -/
noncomputable def gnomonicPlaneEquiv :
    {A ∈ planeCubeParamSpace | 0 < A 2} ≃ {A ∈ planeAltParamSpace | A 2 = 1} where
  toFun A := ⟨(A.1 2)⁻¹ • A.1, by
    refine ⟨Or.inl ?_, ?_⟩ <;> simp [inv_mul_cancel₀ A.2.2.ne']⟩
  invFun A := ⟨(planeMaxNorm A.1)⁻¹ • A.1, by
    have hA_ne : A.1 ≠ 0 := ne_zero_of_mem_planeAltParamSpace A.2.1
    have hMpos : 0 < planeMaxNorm A.1 := (planeMaxNorm_pos_iff A.1).mpr hA_ne
    refine ⟨?_, ?_⟩
    · rw [mem_planeCubeParamSpace_iff, planeMaxNorm_smul, abs_of_pos (inv_pos.mpr hMpos),
        inv_mul_cancel₀ hMpos.ne']
    · simp only [PiLp.smul_apply, smul_eq_mul, A.2.2, mul_one]
      exact inv_pos.mpr hMpos⟩
  left_inv A := by
    ext i
    have hM : planeMaxNorm A.1 = 1 := A.2.1
    have hpos : 0 < A.1 2 := A.2.2
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [planeMaxNorm_smul, hM, mul_one, abs_of_pos (inv_pos.mpr hpos), inv_inv]
    field_simp [hpos.ne']
  right_inv A := by
    ext i
    have hA_ne : A.1 ≠ 0 := ne_zero_of_mem_planeAltParamSpace A.2.1
    have hMpos : 0 < planeMaxNorm A.1 := (planeMaxNorm_pos_iff A.1).mpr hA_ne
    simp only [PiLp.smul_apply, smul_eq_mul, A.2.2, mul_one, inv_inv]
    field_simp [hMpos.ne']

theorem taxicabPlane_gnomonicPlaneEquiv (A : {A ∈ planeCubeParamSpace | 0 < A 2}) :
    taxicabPlane (gnomonicPlaneEquiv A).1 = taxicabPlane A.1 :=
  taxicabPlane_smul_eq (inv_pos.mpr A.2.2).ne'

/-- On `𝒫`, `P_A` is shallow iff `A` lies on the open top or bottom face (`|A₂| = 1` and
`|A₀|, |A₁| < 1`). -/
theorem isShallowPlane_iff_of_mem_cube {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : A ∈ planeCubeParamSpace) :
    IsShallowPlane A ↔ |A 2| = 1 ∧ |A 0| < 1 ∧ |A 1| < 1 := by
  have hAne : A ≠ 0 := ne_zero_of_mem_planeCubeParamSpace hA
  have hM : max (|A 0|) (max (|A 1|) (|A 2|)) = 1 := hA
  rw [isShallowPlane_def, and_iff_right hAne]
  constructor
  · rintro ⟨h0, h1⟩
    have h2 : |A 2| = 1 := by
      have h12 : max (|A 1|) (|A 2|) = |A 2| := max_eq_right h1.le
      have h02 : max (|A 0|) (|A 2|) = |A 2| := max_eq_right h0.le
      rwa [h12, h02] at hM
    exact ⟨h2, h2 ▸ h0, h2 ▸ h1⟩
  · rintro ⟨h2, h0, h1⟩
    exact ⟨h2 ▸ h0, h2 ▸ h1⟩

/-- On `𝒫`, `P_A` is transitional iff `A` lies on the top or bottom square edges
(`|A₂| = 1` and `max{|A₀|, |A₁|} = 1`). -/
theorem isTransitionalPlane_iff_of_mem_cube {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : A ∈ planeCubeParamSpace) :
    IsTransitionalPlane A ↔ |A 2| = 1 ∧ max (|A 0|) (|A 1|) = 1 := by
  have hAne : A ≠ 0 := ne_zero_of_mem_planeCubeParamSpace hA
  have hM : max (max (|A 0|) (|A 1|)) (|A 2|) = 1 := by
    rw [max_assoc]
    exact hA
  rw [isTransitionalPlane_def, and_iff_right hAne]
  constructor
  · intro heq
    have h2 : |A 2| = 1 := by simpa [heq] using hM
    exact ⟨h2, heq.trans h2⟩
  · rintro ⟨h2, hmax⟩
    exact hmax.trans h2.symm

/-- On `𝒫`, `P_A` is steep iff `A` lies on the vertical sides (`|A₂| < 1`). -/
theorem isSteepPlane_iff_of_mem_cube {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : A ∈ planeCubeParamSpace) :
    IsSteepPlane A ↔ |A 2| < 1 := by
  have hAne : A ≠ 0 := ne_zero_of_mem_planeCubeParamSpace hA
  have hM : max (max (|A 0|) (|A 1|)) (|A 2|) = 1 := by
    rw [max_assoc]
    exact hA
  rw [isSteepPlane_def, and_iff_right hAne]
  constructor
  · intro hlt
    have hle : max (|A 0|) (|A 1|) ≤ 1 := hM ▸ le_max_left _ _
    exact hlt.trans_le hle
  · intro hlt
    have hmax : max (|A 0|) (|A 1|) = 1 := by
      rcases max_choice (max (|A 0|) (|A 1|)) (|A 2|) with h | h
      · exact h ▸ hM
      · exfalso; linarith
    exact hmax ▸ hlt

private lemma norm_piLp_single_one_fin3 (i : Fin 3) :
    ‖(PiLp.single 1 i (1 : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ))‖ = 1 := by
  rw [PiLp.norm_eq_of_L1]
  simp only [PiLp.single_apply, Real.norm_eq_abs]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma convex_taxicabPlane (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    Convex ℝ (taxicabPlane A) := by
  intro u hu v hv a b _ _ _
  rw [mem_taxicabPlane_iff] at hu hv ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination a * hu + b * hv

private lemma finset_sum_apply_fin3 {ι : Type*} (s : Finset ι)
    (f : ι → PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (k : Fin 3) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Any first-contact point `y ∈ σ_r(x) ∩ P_A` (`A ∈ 𝒫`, `r = d(x, P_A)`) agrees with `x` on
every coordinate `i` where `|A_i| < 1`. -/
theorem eq_of_mem_sphere_inter_taxicabPlane_of_abs_lt
    {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ∈ planeCubeParamSpace)
    {x y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hy : y ∈ Metric.sphere x (Metric.infDist x (taxicabPlane A)) ∩ taxicabPlane A)
    {i : Fin 3} (hi : |A i| < 1) : y i = x i := by
  have hdist : dist x y = |A 0 * x 0 + A 1 * x 1 + A 2 * x 2| := by
    have hy1 := hy.1
    rw [Metric.mem_sphere, dist_comm, infDist_taxicabPlane_of_mem_cube hA] at hy1
    exact hy1
  have hyP : A 0 * y 0 + A 1 * y 1 + A 2 * y 2 = 0 := hy.2
  have hsub : A 0 * x 0 + A 1 * x 1 + A 2 * x 2 = ∑ j : Fin 3, A j * (x j - y j) := by
    rw [Fin.sum_univ_three]
    linarith
  have hle : ∀ j : Fin 3, |A j| * |x j - y j| ≤ |x j - y j| := fun j ↦
    mul_le_of_le_one_left (abs_nonneg _) (hA ▸ abs_coord_le_planeMaxNorm A j)
  have hchain : ∑ j : Fin 3, |x j - y j| ≤ ∑ j : Fin 3, |A j| * |x j - y j| := by
    calc ∑ j : Fin 3, |x j - y j|
      _ = dist x y := (dist_taxicab_eq_sum x y).symm
      _ = |∑ j : Fin 3, A j * (x j - y j)| := by rw [hdist, hsub]
      _ ≤ ∑ j : Fin 3, |A j * (x j - y j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin 3, |A j| * |x j - y j| :=
          Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
  have hsum_zero : ∑ j : Fin 3, (|x j - y j| - |A j| * |x j - y j|) = 0 := by
    have hge : ∑ j : Fin 3, |A j| * |x j - y j| ≤ ∑ j : Fin 3, |x j - y j| :=
      Finset.sum_le_sum fun j _ ↦ hle j
    rw [Finset.sum_sub_distrib]
    linarith
  have hterm : |x i - y i| - |A i| * |x i - y i| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hle j)).mp
      hsum_zero i (Finset.mem_univ i)
  have hmul : (1 - |A i|) * |x i - y i| = 0 := by linarith
  have hne : 1 - |A i| ≠ 0 := sub_ne_zero.mpr hi.ne'
  have habs : |x i - y i| = 0 := (mul_eq_zero.mp hmul).resolve_left hne
  exact (sub_eq_zero.mp (abs_eq_zero.mp habs)).symm

/-- First-contact sphere characterization (`\label{disttoplanethm}` / Section 3.3.2): for
`A ∈ 𝒫` and `x ∉ P_A` with `r = d(x, P_A)`, the first-contact set `σ_r(x) ∩ P_A` is the convex
hull of the contact vertices `x - ((A₀ x₀ + A₁ x₁ + A₂ x₂) / A_i) • e_i` over coordinates `i`
with `|A_i| = 1`. -/
theorem mem_sphere_inter_taxicabPlane_iff_of_mem_cube
    {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ∈ planeCubeParamSpace)
    {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hx : x ∉ taxicabPlane A)
    (y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    y ∈ Metric.sphere x (Metric.infDist x (taxicabPlane A)) ∩ taxicabPlane A ↔
      y ∈ convexHull ℝ
        {z : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | ∃ i : Fin 3, |A i| = 1 ∧
          z = x + (-(A 0 * x 0 + A 1 * x 1 + A 2 * x 2) / A i) •
            (PiLp.single 1 i (1 : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ))} := by
  let s : ℝ := A 0 * x 0 + A 1 * x 1 + A 2 * x 2
  have hs : s ≠ 0 := hx
  let v : Fin 3 → PiLp 1 (fun _ : Fin 3 ↦ ℝ) := fun i ↦
    x + (-s / A i) • (PiLp.single 1 i (1 : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ))
  let V : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) := {z | ∃ i : Fin 3, |A i| = 1 ∧ z = v i}
  let S : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
    Metric.sphere x (Metric.infDist x (taxicabPlane A)) ∩ taxicabPlane A
  change y ∈ S ↔ y ∈ convexHull ℝ V
  have hV_sub : V ⊆ S := by
    rintro z ⟨i, hi, rfl⟩
    have hAi : A i ≠ 0 := abs_pos.mp (hi ▸ zero_lt_one)
    refine ⟨?_, ?_⟩
    · dsimp only [v]
      rw [Metric.mem_sphere, infDist_taxicabPlane_of_mem_cube hA, dist_eq_norm,
        add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_piLp_single_one_fin3, mul_one,
        abs_div, abs_neg, hi, div_one]
    · rw [mem_taxicabPlane_iff, ← Fin.sum_univ_three (fun j ↦ A j * v i j)]
      have hterm : ∀ j : Fin 3, A j * v i j = A j * x j + (if j = i then -s else 0) := by
        intro j
        simp only [v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
        split_ifs with hji
        · subst hji
          field_simp [hAi]
        · ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Fin.sum_univ_three]
      dsimp only [s]
      ring
  have hS_eq : S = Metric.closedBall x (Metric.infDist x (taxicabPlane A)) ∩ taxicabPlane A := by
    ext z
    simp only [S, mem_inter_iff, Metric.mem_sphere, Metric.mem_closedBall]
    constructor
    · rintro ⟨hz1, hz2⟩
      exact ⟨hz1.le, hz2⟩
    · rintro ⟨hz1, hz2⟩
      have hz_ge : Metric.infDist x (taxicabPlane A) ≤ dist z x := by
        rw [dist_comm]
        exact Metric.infDist_le_dist_of_mem hz2
      exact ⟨le_antisymm hz1 hz_ge, hz2⟩
  have hS_conv : Convex ℝ S := by
    rw [hS_eq]
    exact (convex_closedBall x (Metric.infDist x (taxicabPlane A))).inter (convex_taxicabPlane A)
  constructor
  · intro hy
    let I : Finset (Fin 3) := Finset.univ.filter (fun i ↦ |A i| = 1)
    let w : Fin 3 → ℝ := fun i ↦ (A i * (x i - y i)) / s
    have hout : ∀ k : Fin 3, k ∉ I → y k = x k := by
      intro k hk
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hle1 : |A k| ≤ 1 := hA ▸ abs_coord_le_planeMaxNorm A k
      exact eq_of_mem_sphere_inter_taxicabPlane_of_abs_lt hA hy (lt_of_le_of_ne hle1 hk)
    have hw_out : ∀ k : Fin 3, k ∉ I → w k = 0 := by
      intro k hk
      simp [w, hout k hk]
    have hyP : A 0 * y 0 + A 1 * y 1 + A 2 * y 2 = 0 := hy.2
    have hsub : A 0 * x 0 + A 1 * x 1 + A 2 * x 2 = ∑ j : Fin 3, A j * (x j - y j) := by
      rw [Fin.sum_univ_three]
      linarith
    have hw_sum : ∑ i ∈ I, w i = 1 := by
      have hsub_sum : ∑ i ∈ I, w i = ∑ i : Fin 3, w i :=
        Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ hw_out k hk
      rw [hsub_sum]
      simp only [w, ← Finset.sum_div, ← hsub]
      exact div_self hs
    have hw_abs_sum : ∑ i ∈ I, |w i| = 1 := by
      have hterm : ∀ i ∈ I, |w i| = |x i - y i| / |s| := by
        intro i hi
        have hAi : |A i| = 1 := (Finset.mem_filter.mp hi).2
        simp only [w, abs_div, abs_mul, hAi, one_mul]
      rw [Finset.sum_congr rfl hterm]
      have hsub_abs : ∑ i ∈ I, |x i - y i| / |s| = ∑ i : Fin 3, |x i - y i| / |s| := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
        simp [hout k hk]
      rw [hsub_abs, ← Finset.sum_div, ← dist_taxicab_eq_sum]
      have hdist : dist x y = |s| := by
        have hy1 := hy.1
        rw [Metric.mem_sphere, dist_comm, infDist_taxicabPlane_of_mem_cube hA] at hy1
        exact hy1
      rw [hdist]
      exact div_self (abs_ne_zero.mpr hs)
    have hw_nonneg : ∀ i ∈ I, 0 ≤ w i := by
      have hdiff_sum : ∑ i ∈ I, (|w i| - w i) = 0 := by
        rw [Finset.sum_sub_distrib, hw_abs_sum, hw_sum, sub_self]
      intro i hi
      have hdiff : |w i| - w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (le_abs_self _)).mp
          hdiff_sum i hi
      have hwi_eq : w i = |w i| := by linarith
      rw [hwi_eq]
      exact abs_nonneg _
    have hy_eq : ∑ i ∈ I, w i • v i = y := by
      ext k
      rw [finset_sum_apply_fin3]
      have hcoord : ∀ i ∈ I, (w i • v i) k = w i * x k + (if i = k then y k - x k else 0) := by
        intro i hi
        have hAi : A i ≠ 0 := abs_pos.mp ((Finset.mem_filter.mp hi).2 ▸ zero_lt_one)
        by_cases hik : i = k
        · subst hik
          simp only [v, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, PiLp.single_apply, ite_true]
          dsimp [w]
          field_simp [hAi, hs]
          ring
        · simp only [v, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, PiLp.single_apply, hik,
            Ne.symm hik, ite_false]
          ring
      rw [Finset.sum_congr rfl hcoord, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul]
      by_cases hk : k ∈ I
      · rw [Finset.sum_ite_eq' I k (fun _ ↦ y k - x k)]
        simp only [hk, ite_true]
        ring
      · rw [Finset.sum_ite_eq' I k (fun _ ↦ y k - x k)]
        simp only [hk, ite_false, hout k hk, add_zero]
    rw [← hy_eq]
    exact (convex_convexHull ℝ V).sum_mem hw_nonneg hw_sum fun i hi ↦
      subset_convexHull ℝ V ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
  · exact fun hy ↦ convexHull_min hV_sub hS_conv hy

/-- Set-equality form of `mem_sphere_inter_taxicabPlane_iff_of_mem_cube`. -/
theorem sphere_inter_taxicabPlane_eq_convexHull_of_mem_cube
    {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ∈ planeCubeParamSpace)
    {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hx : x ∉ taxicabPlane A) :
    Metric.sphere x (Metric.infDist x (taxicabPlane A)) ∩ taxicabPlane A =
      convexHull ℝ
        {y : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | ∃ i : Fin 3, |A i| = 1 ∧
          y = x + (-(A 0 * x 0 + A 1 * x 1 + A 2 * x 2) / A i) •
            (PiLp.single 1 i (1 : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ))} :=
  Set.ext (mem_sphere_inter_taxicabPlane_iff_of_mem_cube hA hx)

/-- Open-face specialization: when `A ∈ 𝒫` lies on an open face (`|A_i| = 1` for a unique
coordinate `i`), first contact occurs at a single vertex of `σ_r(x)`. -/
theorem sphere_inter_taxicabPlane_eq_singleton_of_face
    {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ∈ planeCubeParamSpace)
    {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hx : x ∉ taxicabPlane A)
    {i : Fin 3} (hi : |A i| = 1) (hrest : ∀ j : Fin 3, j ≠ i → |A j| < 1) :
    Metric.sphere x (Metric.infDist x (taxicabPlane A)) ∩ taxicabPlane A =
      {x + (-(A 0 * x 0 + A 1 * x 1 + A 2 * x 2) / A i) •
        (PiLp.single 1 i (1 : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ))} := by
  rw [sphere_inter_taxicabPlane_eq_convexHull_of_mem_cube hA hx]
  have hset :
      {y : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | ∃ j : Fin 3, |A j| = 1 ∧
        y = x + (-(A 0 * x 0 + A 1 * x 1 + A 2 * x 2) / A j) •
          (PiLp.single 1 j (1 : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ))} =
      {x + (-(A 0 * x 0 + A 1 * x 1 + A 2 * x 2) / A i) •
        (PiLp.single 1 i (1 : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ))} := by
    ext y
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      by_cases hji : j = i
      · subst hji; rfl
      · exact absurd hj (hrest j hji).ne
    · rintro rfl
      exact ⟨i, hi, rfl⟩
  rw [hset, convexHull_singleton]

/-- Edge specialization: when `A ∈ 𝒫` lies on an open edge (`|A_i| = |A_j| = 1` for `i ≠ j` and
`|A_k| < 1` for `k ≠ i, j`), first contact occurs along an edge segment of `σ_r(x)`. -/
theorem sphere_inter_taxicabPlane_eq_segment_of_edge
    {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ∈ planeCubeParamSpace)
    {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hx : x ∉ taxicabPlane A)
    {i j : Fin 3} (hij : i ≠ j) (hi : |A i| = 1) (hj : |A j| = 1)
    (hrest : ∀ k : Fin 3, k ≠ i → k ≠ j → |A k| < 1) :
    Metric.sphere x (Metric.infDist x (taxicabPlane A)) ∩ taxicabPlane A =
      segment ℝ
        (x + (-(A 0 * x 0 + A 1 * x 1 + A 2 * x 2) / A i) •
          (PiLp.single 1 i (1 : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ)))
        (x + (-(A 0 * x 0 + A 1 * x 1 + A 2 * x 2) / A j) •
          (PiLp.single 1 j (1 : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ))) := by
  rw [sphere_inter_taxicabPlane_eq_convexHull_of_mem_cube hA hx]
  have hset :
      {y : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | ∃ m : Fin 3, |A m| = 1 ∧
        y = x + (-(A 0 * x 0 + A 1 * x 1 + A 2 * x 2) / A m) •
          (PiLp.single 1 m (1 : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ))} =
      {x + (-(A 0 * x 0 + A 1 * x 1 + A 2 * x 2) / A i) •
          (PiLp.single 1 i (1 : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ)),
       x + (-(A 0 * x 0 + A 1 * x 1 + A 2 * x 2) / A j) •
          (PiLp.single 1 j (1 : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ))} := by
    ext y
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨m, hm, rfl⟩
      by_cases hmi : m = i
      · exact Or.inl (by subst hmi; rfl)
      · by_cases hmj : m = j
        · exact Or.inr (by subst hmj; rfl)
        · exact absurd hm (hrest m hmi hmj).ne
    · rintro (rfl | rfl)
      · exact ⟨i, hi, rfl⟩
      · exact ⟨j, hj, rfl⟩
  rw [hset, convexHull_pair]

theorem isShallowPlane_iff_of_z_eq_one {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA2 : A 2 = 1) :
    IsShallowPlane A ↔ |A 0| < 1 ∧ |A 1| < 1 := by
  have hAne : A ≠ 0 := fun hz ↦ by simp [hz] at hA2
  simp [isShallowPlane_def, hAne, hA2]

theorem isTransitionalPlane_iff_of_z_eq_one {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA2 : A 2 = 1) :
    IsTransitionalPlane A ↔ max (|A 0|) (|A 1|) = 1 := by
  have hAne : A ≠ 0 := fun hz ↦ by simp [hz] at hA2
  simp [isTransitionalPlane_def, hAne, hA2]

theorem isSteepPlane_iff_of_z_eq_one {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA2 : A 2 = 1) :
    IsSteepPlane A ↔ 1 < max (|A 0|) (|A 1|) := by
  have hAne : A ≠ 0 := fun hz ↦ by simp [hz] at hA2
  simp [isSteepPlane_def, hAne, hA2]

/-- The intersection line `P^S = P_A ∩ S` in the slicing plane `S = {x | x 2 = 1}`. -/
def planeSliceLine (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  taxicabPlane A ∩ slicingPlane

theorem planeSliceLine_def (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    planeSliceLine A = taxicabPlane A ∩ slicingPlane := rfl

@[simp]
theorem mem_planeSliceLine_iff {A x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    x ∈ planeSliceLine A ↔ A 0 * x 0 + A 1 * x 1 + A 2 * x 2 = 0 ∧ x 2 = 1 := Iff.rfl

/-- For `a ∈ S`, `IsNondegenerateCone A a` holds if and only if `a ∉ P^S`. -/
theorem isNondegenerateCone_iff_notMem_planeSliceLine {A a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha : a ∈ slicingPlane) :
    IsNondegenerateCone A a ↔ a ∉ planeSliceLine A := by
  simp [isNondegenerateCone_def, mem_planeSliceLine_iff, mem_slicingPlane_iff.mp ha]

private lemma planeSliceLine_dist_lower {A x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA2 : A 2 = 1)
    (hx : x ∈ planeSliceLine A) :
    1 ≤ max (|A 0|) (|A 1|) * dist x (mkVec3 0 0 1) := by
  rw [mem_planeSliceLine_iff, hA2, one_mul] at hx
  rw [dist_taxicab_fin3]
  simp only [mkVec3_zero, mkVec3_one, mkVec3_two, sub_zero, hx.2, sub_self, abs_zero, add_zero]
  have h1 : 1 = |A 0 * x 0 + A 1 * x 1| := by
    have : A 0 * x 0 + A 1 * x 1 = -1 := by linarith
    rw [this, abs_neg, abs_one]
  calc 1 = |A 0 * x 0 + A 1 * x 1| := h1
    _ ≤ |A 0 * x 0| + |A 1 * x 1| := abs_add_le _ _
    _ = |A 0| * |x 0| + |A 1| * |x 1| := by rw [abs_mul, abs_mul]
    _ ≤ max (|A 0|) (|A 1|) * (|x 0| + |x 1|) := by
        nlinarith [le_max_left (|A 0|) (|A 1|), le_max_right (|A 0|) (|A 1|),
          abs_nonneg (x 0), abs_nonneg (x 1)]

private lemma exists_mem_planeSliceLine_dist_eq {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA2 : A 2 = 1)
    (hm : max (|A 0|) (|A 1|) ≠ 0) :
    ∃ x ∈ planeSliceLine A, dist x (mkVec3 0 0 1) = (max (|A 0|) (|A 1|))⁻¹ := by
  rcases le_total (|A 0|) (|A 1|) with h01 | h10
  · have hmax : max (|A 0|) (|A 1|) = |A 1| := max_eq_right h01
    have hA1 : A 1 ≠ 0 := abs_pos.mp (by rw [← hmax]; positivity)
    refine ⟨mkVec3 0 (-1 / A 1) 1, ?_, ?_⟩
    · simp only [mem_planeSliceLine_iff, mkVec3_zero, mkVec3_one, mkVec3_two, hA2]
      refine ⟨?_, trivial⟩
      field_simp [hA1]
      ring
    · rw [dist_taxicab_fin3]
      simp only [mkVec3_zero, mkVec3_one, mkVec3_two, sub_zero, sub_self, abs_zero, zero_add,
        add_zero, abs_div, abs_neg, abs_one, hmax, inv_eq_one_div]
  · have hmax : max (|A 0|) (|A 1|) = |A 0| := max_eq_left h10
    have hA0 : A 0 ≠ 0 := abs_pos.mp (by rw [← hmax]; positivity)
    refine ⟨mkVec3 (-1 / A 0) 0 1, ?_, ?_⟩
    · simp only [mem_planeSliceLine_iff, mkVec3_zero, mkVec3_one, mkVec3_two, hA2]
      refine ⟨?_, trivial⟩
      field_simp [hA0]
      ring
    · rw [dist_taxicab_fin3]
      simp only [mkVec3_zero, mkVec3_one, mkVec3_two, sub_zero, sub_self, abs_zero, add_zero,
        abs_div, abs_neg, abs_one, hmax, inv_eq_one_div]

private lemma isSteepPlane_iff_slice_of_z_eq_one {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA2 : A 2 = 1) :
    IsSteepPlane A ↔ ∃ x ∈ planeSliceLine A, dist x (mkVec3 0 0 1) < 1 := by
  rw [isSteepPlane_iff_of_z_eq_one hA2]
  constructor
  · intro hlt
    have hm : max (|A 0|) (|A 1|) ≠ 0 := by linarith
    obtain ⟨x, hx, hdist⟩ := exists_mem_planeSliceLine_dist_eq hA2 hm
    refine ⟨x, hx, ?_⟩
    rw [hdist]
    exact inv_lt_one_of_one_lt₀ hlt
  · rintro ⟨x, hx, hdist⟩
    have hbd := planeSliceLine_dist_lower hA2 hx
    have hpos : 0 ≤ max (|A 0|) (|A 1|) := le_trans (abs_nonneg _) (le_max_left _ _)
    nlinarith [dist_nonneg (x := x) (y := mkVec3 0 0 1)]

/-- For `A ∈ 𝒫'`, `P_A` is steep iff `P^S` intersects the open unit taxicab disk in `S` centered
at `(0, 0, 1)`. -/
theorem isSteepPlane_iff_slice_intersects_openUnitDisk {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : A ∈ planeAltParamSpace) :
    IsSteepPlane A ↔ ∃ x ∈ planeSliceLine A, dist x (mkVec3 0 0 1) < 1 := by
  rcases hA with hA2 | ⟨hAne, hA2⟩
  · exact isSteepPlane_iff_slice_of_z_eq_one hA2
  · constructor
    · intro _
      refine ⟨mkVec3 0 0 1, ?_, ?_⟩
      · simp [mem_planeSliceLine_iff, hA2]
      · simp
    · intro _
      exact isSteepPlane_of_isVerticalPlane ⟨hAne, hA2⟩

private lemma isTransitionalPlane_iff_slice_of_z_eq_one {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA2 : A 2 = 1) :
    IsTransitionalPlane A ↔
      (∃ x ∈ planeSliceLine A, dist x (mkVec3 0 0 1) = 1) ∧
        ∀ x ∈ planeSliceLine A, 1 ≤ dist x (mkVec3 0 0 1) := by
  rw [isTransitionalPlane_iff_of_z_eq_one hA2]
  constructor
  · intro heq
    constructor
    · obtain ⟨x, hx, hdist⟩ := exists_mem_planeSliceLine_dist_eq hA2 (by rw [heq]; norm_num)
      refine ⟨x, hx, ?_⟩
      rw [hdist, heq, inv_one]
    · intro x hx
      have hbd := planeSliceLine_dist_lower hA2 hx
      rw [heq, one_mul] at hbd
      exact hbd
  · rintro ⟨⟨x₀, hx₀, hdist₀⟩, hge⟩
    have hbd₀ := planeSliceLine_dist_lower hA2 hx₀
    rw [hdist₀, mul_one] at hbd₀
    have hle1 : max (|A 0|) (|A 1|) ≤ 1 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨x₁, hx₁, hdist₁⟩ := exists_mem_planeSliceLine_dist_eq hA2 (by linarith)
      have := hge x₁ hx₁
      rw [hdist₁] at this
      have := inv_lt_one_of_one_lt₀ hgt
      linarith
    exact le_antisymm hle1 hbd₀

/-- For `A ∈ 𝒫'`, `P_A` is transitional iff `P^S` intersects the unit taxicab circle in `S`
without entering the open unit disk. -/
theorem isTransitionalPlane_iff_slice_tangent {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : A ∈ planeAltParamSpace) :
    IsTransitionalPlane A ↔
      (∃ x ∈ planeSliceLine A, dist x (mkVec3 0 0 1) = 1) ∧
        ∀ x ∈ planeSliceLine A, 1 ≤ dist x (mkVec3 0 0 1) := by
  rcases hA with hA2 | ⟨hAne, hA2⟩
  · exact isTransitionalPlane_iff_slice_of_z_eq_one hA2
  · constructor
    · intro htrans
      have hsteep := isSteepPlane_of_isVerticalPlane ⟨hAne, hA2⟩
      exact absurd htrans.2 hsteep.2.ne'
    · rintro ⟨_, hge⟩
      have hmem : mkVec3 0 0 1 ∈ planeSliceLine A := by
        simp [mem_planeSliceLine_iff, hA2]
      have hle := hge (mkVec3 0 0 1) hmem
      simp at hle
      linarith

private lemma isShallowPlane_iff_slice_of_z_eq_one {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA2 : A 2 = 1) :
    IsShallowPlane A ↔ ∀ x ∈ planeSliceLine A, 1 < dist x (mkVec3 0 0 1) := by
  rw [isShallowPlane_iff_of_z_eq_one hA2]
  constructor
  · rintro ⟨h0, h1⟩ x hx
    have hmax : max (|A 0|) (|A 1|) < 1 := max_lt h0 h1
    have hbd := planeSliceLine_dist_lower hA2 hx
    have hpos : 0 ≤ max (|A 0|) (|A 1|) := le_trans (abs_nonneg _) (le_max_left _ _)
    nlinarith [dist_nonneg (x := x) (y := mkVec3 0 0 1)]
  · intro hgt
    by_contra hnot
    rw [not_and_or, not_lt, not_lt] at hnot
    have hge1 : 1 ≤ max (|A 0|) (|A 1|) := by
      rcases hnot with h | h
      · exact h.trans (le_max_left _ _)
      · exact h.trans (le_max_right _ _)
    obtain ⟨x, hx, hdist⟩ := exists_mem_planeSliceLine_dist_eq hA2 (by linarith)
    have hgt_x := hgt x hx
    rw [hdist] at hgt_x
    have hle_inv : (max (|A 0|) (|A 1|))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ hge1
    linarith

/-- For `A ∈ 𝒫'`, `P_A` is shallow iff `P^S` avoids the closed unit disk `{x | dist x (0,0,1) ≤ 1}`
in `S`. -/
theorem isShallowPlane_iff_slice_disjoint {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : A ∈ planeAltParamSpace) :
    IsShallowPlane A ↔ ∀ x ∈ planeSliceLine A, 1 < dist x (mkVec3 0 0 1) := by
  rcases hA with hA2 | ⟨hAne, hA2⟩
  · exact isShallowPlane_iff_slice_of_z_eq_one hA2
  · constructor
    · intro hshal
      have hlt : |A 0| < 0 := by simpa [hA2] using hshal.2.1
      exact absurd hlt (not_lt_of_ge (abs_nonneg _))
    · intro hgt
      have hmem : mkVec3 0 0 1 ∈ planeSliceLine A := by
        simp [mem_planeSliceLine_iff, hA2]
      have hlt := hgt (mkVec3 0 0 1) hmem
      simp at hlt
      linarith

end PlaneParameterSpaces

end Papers.arxiv_2207_07865
