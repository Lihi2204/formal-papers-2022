module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel J. Cole, Stuart J. Hall, Rachael
   Pirie, "Riemannian Geometry and Molecular Surfaces I: Spectrum of the Laplacian",
   arXiv:2201.04230 (v1), https://arxiv.org/abs/2201.04230. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.BallIntersection
public import PaperLib.Geometry.Sphere.CapArea
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Molecular Surface Data, Surface Area Formula, Rescaling, and Shape Descriptor Similarity

Formalization of the molecular surface geometric data, surface area proposition, area rescaling,
surface-area weighted spectral shape descriptor, and inverse Bray--Curtis similarity from
Daniel J. Cole, Stuart J. Hall, and Rachael Pirie, *Riemannian Geometry and Molecular Surfaces I:
Spectrum of the Laplacian* (`arXiv:2201.04230v1`), using standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Molecular surface data (`section:moldata`)**: `MolecularData`, `MolecularData.ofSpheres`,
   `ringReplacementRadius`, `centroid`, and the exposed surface `molecularSurface`.
2. **Intersection plane and surface area (`eqn:surf_area`, `eq:lambda`)**: radical signed distance
   `molLambda`, intersection-line point `molIntersectionPoint`, radical hyperplane equivalence
   `mem_sphere_inter_sphere_iff_inner_eq`, `removedCapArea`, `molecularSurfaceArea`, Hausdorff
   area formula `euclideanHausdorffMeasure_molecularSurface_eq`, and two-sphere non-vacuity
   witness `molecularSurfaceArea_two_equal_spheres`.
3. **Area rescaling**: `areaScaleFactor`, quadratic scaling `molecularSurfaceArea_smul`, and
   unit-sphere normalization `molecularSurfaceArea_rescaled_eq_four_pi`.
4. **Shape descriptors and inverse Bray--Curtis similarity (`section:similarity`,
   `section:SAweight`)**: `shapeDescriptorWeighted`, `shapeDescriptor`, and `invBrayCurtis` with
   symmetry, self-similarity, nonnegativity, upper bound `1`, equality characterization, and
   nonzero scale invariance.
-/

public section

namespace Papers.arxiv_2201_04230

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

noncomputable section

/-! ### 1. Molecular surface data, ring-replacement radius, centroid, and exposed surface -/

/-- Geometric and combinatorial data of a molecular surface formed by `n` spheres in `ℝ³`:
sphere centers, sphere radii, and an `n × n` adjacency matrix recording intersecting pairs. -/
@[ext]
structure MolecularData (n : ℕ) where
  /-- Centers `cᵢ ∈ ℝ³` of the constituent spheres. -/
  center : Fin n → EuclideanSpace ℝ (Fin 3)
  /-- Radii `rᵢ ∈ ℝ` of the constituent spheres. -/
  radius : Fin n → ℝ
  /-- Adjacency matrix `T` with `T i j = 1` for intersecting spheres and `0` otherwise. -/
  adj : Matrix (Fin n) (Fin n) ℝ

/-- Construct `MolecularData` from centers `c` and radii `r`, setting `adj i j = 1` precisely when
`i ≠ j` and the spheres intersect transversely (`|r i - r j| < dist (c i) (c j) < r i + r j`). -/
def MolecularData.ofSpheres {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3))
    (r : Fin n → ℝ) : MolecularData n where
  center := c
  radius := r
  adj := Matrix.of fun i j ↦
    if i ≠ j ∧ |r i - r j| < dist (c i) (c j) ∧ dist (c i) (c j) < r i + r j then 1 else 0

/-- Definitional unfolding of `MolecularData.ofSpheres`. -/
theorem MolecularData.ofSpheres_def {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3))
    (r : Fin n → ℝ) :
    MolecularData.ofSpheres c r =
      ⟨c, r, Matrix.of fun i j ↦
        if i ≠ j ∧ |r i - r j| < dist (c i) (c j) ∧ dist (c i) (c j) < r i + r j
        then 1 else 0⟩ := by rfl

@[simp, grind =]
theorem MolecularData.ofSpheres_center {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3))
    (r : Fin n → ℝ) : (MolecularData.ofSpheres c r).center = c := by rfl

@[simp, grind =]
theorem MolecularData.ofSpheres_radius {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3))
    (r : Fin n → ℝ) : (MolecularData.ofSpheres c r).radius = r := by rfl

@[simp, grind =]
theorem MolecularData.ofSpheres_adj {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3))
    (r : Fin n → ℝ) (i j : Fin n) :
    (MolecularData.ofSpheres c r).adj i j =
      if i ≠ j ∧ |r i - r j| < dist (c i) (c j) ∧ dist (c i) (c j) < r i + r j
      then 1 else 0 := by rfl

theorem MolecularData.ofSpheres_adj_symm {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3))
    (r : Fin n → ℝ) (i j : Fin n) :
    (MolecularData.ofSpheres c r).adj i j = (MolecularData.ofSpheres c r).adj j i := by
  simp only [ofSpheres_adj, ne_comm, abs_sub_comm, dist_comm, add_comm]

/-- Fixed replacement radius (`2.25` Å) used when collapsing an atomic ring into a single
sphere. -/
def ringReplacementRadius : ℝ := 2.25

/-- Definitional unfolding of `ringReplacementRadius`. -/
theorem ringReplacementRadius_def : ringReplacementRadius = 2.25 := by rfl

theorem ringReplacementRadius_pos : 0 < ringReplacementRadius := by
  rw [ringReplacementRadius_def]
  norm_num

/-- Geometric centroid `(1 / n) ∑ i, c i` of `n` sphere centers in `ℝ³`. -/
def centroid {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (n : ℝ)⁻¹ • ∑ i, c i

/-- Definitional unfolding of `centroid`. -/
theorem centroid_def {n : ℕ} :
    (centroid : (Fin n → EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3)) =
      fun c ↦ (n : ℝ)⁻¹ • ∑ i, c i := by rfl

@[simp, grind =]
theorem centroid_apply {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3)) :
    centroid c = (n : ℝ)⁻¹ • ∑ i, c i := by rfl

theorem centroid_coord {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    centroid c k = (n : ℝ)⁻¹ * ∑ i, c i k := by
  simp only [centroid_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]

theorem centroid_smul {n : ℕ} (s : ℝ) (c : Fin n → EuclideanSpace ℝ (Fin 3)) :
    centroid (s • c) = s • centroid c := by
  simp only [centroid_apply, Pi.smul_apply, ← Finset.smul_sum, smul_comm (n : ℝ)⁻¹ s]

/-- Exposed molecular surface formed by taking the union of the `n` spheres
`Metric.sphere (c i) (r i)` with the open interiors `Metric.ball (c j) (r j)` of all other
spheres `j ≠ i` removed. -/
def molecularSurface {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ i, (Metric.sphere (c i) (r i) \ ⋃ j ∈ ({j | j ≠ i} : Set (Fin n)), Metric.ball (c j) (r j))

/-- Definitional unfolding of `molecularSurface`. -/
theorem molecularSurface_def {n : ℕ} :
    (molecularSurface :
        (Fin n → EuclideanSpace ℝ (Fin 3)) → (Fin n → ℝ) → Set (EuclideanSpace ℝ (Fin 3))) =
      fun c r ↦
        ⋃ i, (Metric.sphere (c i) (r i) \
          ⋃ j ∈ ({j | j ≠ i} : Set (Fin n)), Metric.ball (c j) (r j)) := by rfl

theorem mem_molecularSurface_iff {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ molecularSurface c r ↔
      ∃ i, x ∈ Metric.sphere (c i) (r i) ∧ ∀ j, j ≠ i → x ∉ Metric.ball (c j) (r j) := by
  rw [molecularSurface_def]
  simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_ofPred_eq, not_exists]

@[simp, grind =]
theorem mem_molecularSurface_iff_dist {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3))
    (r : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ molecularSurface c r ↔
      ∃ i, dist x (c i) = r i ∧ ∀ j, j ≠ i → r j ≤ dist x (c j) := by
  simp only [mem_molecularSurface_iff, Metric.mem_sphere, Metric.mem_ball, not_lt]

theorem molecularSurface_subset_iUnion_sphere {n : ℕ}
    (c : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ) :
    molecularSurface c r ⊆ ⋃ i, Metric.sphere (c i) (r i) := by
  intro x hx
  rcases (mem_molecularSurface_iff c r x).mp hx with ⟨i, hi, _⟩
  exact Set.mem_iUnion.mpr ⟨i, hi⟩

theorem measurableSet_molecularSurface {n : ℕ}
    (c : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ) :
    MeasurableSet (molecularSurface c r) := by
  rw [molecularSurface_def]
  refine MeasurableSet.iUnion fun i ↦ Metric.isClosed_sphere.measurableSet.diff ?_
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet

/-! ### 2. Radical plane parameters, intersection plane, and surface area -/

/-- Signed distance `λᵢⱼ` from sphere center `c i` to the radical intersection plane with
sphere `j`, equal to `0` when `i = j` and
`(r i ^ 2 - r j ^ 2 + dist (c i) (c j) ^ 2) / (2 * dist (c i) (c j))` otherwise. -/
def molLambda {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  if i = j then 0
  else EuclideanGeometry.ballOverlapSignedDist₁ (r i) (r j) (dist (c i) (c j))

/-- Definitional unfolding of `molLambda`. -/
theorem molLambda_def {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ) :
    molLambda c r = fun i j ↦
      if i = j then 0
      else EuclideanGeometry.ballOverlapSignedDist₁ (r i) (r j) (dist (c i) (c j)) := by rfl

@[simp, grind =]
theorem molLambda_apply {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ)
    (i j : Fin n) :
    molLambda c r i j =
      if i = j then 0
      else EuclideanGeometry.ballOverlapSignedDist₁ (r i) (r j) (dist (c i) (c j)) := by rfl

theorem molLambda_self {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ)
    (i : Fin n) : molLambda c r i i = 0 := by
  simp

theorem molLambda_apply_ne {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    molLambda c r i j = (r i ^ 2 - r j ^ 2 + ‖c i - c j‖ ^ 2) / (2 * ‖c i - c j‖) := by
  rw [molLambda_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h)),
    EuclideanGeometry.ballOverlapSignedDist₁_def, dist_eq_norm]

/-- Point `pᵢⱼ` on the line joining `c i` and `c j` through which the radical plane passes. -/
def molIntersectionPoint {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ)
    (i j : Fin n) : EuclideanSpace ℝ (Fin 3) :=
  molLambda c r i j • ((dist (c i) (c j))⁻¹ • (c j - c i)) + c i

/-- Definitional unfolding of `molIntersectionPoint`. -/
theorem molIntersectionPoint_def {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ) :
    molIntersectionPoint c r = fun i j ↦
      molLambda c r i j • ((dist (c i) (c j))⁻¹ • (c j - c i)) + c i := by rfl

@[simp, grind =]
theorem molIntersectionPoint_apply {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ)
    (i j : Fin n) :
    molIntersectionPoint c r i j =
      molLambda c r i j • ((dist (c i) (c j))⁻¹ • (c j - c i)) + c i := by rfl

theorem molIntersectionPoint_self {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ)
    (i : Fin n) : molIntersectionPoint c r i i = c i := by
  simp

/-- Two spheres `Metric.sphere (c i) (r i)` and `Metric.sphere (c j) (r j)` (`i ≠ j`,
`c i ≠ c j`, `0 ≤ r j`) intersect in the hyperplane `⟪x, c i - c j⟫ = ⟪pᵢⱼ, c i - c j⟫`. -/
theorem mem_sphere_inter_sphere_iff_inner_eq {n : ℕ}
    (c : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) (hci : c i ≠ c j) (hrj : 0 ≤ r j)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ Metric.sphere (c i) (r i) ∩ Metric.sphere (c j) (r j) ↔
      x ∈ Metric.sphere (c i) (r i) ∧
        inner ℝ x (c i - c j) = inner ℝ (molIntersectionPoint c r i j) (c i - c j) := by
  simp only [Set.mem_inter_iff]
  refine and_congr_right fun hxi ↦ ?_
  have hd_ne : ‖c i - c j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hci)
  have hnorm_i : ‖x - c i‖ = r i := by simpa [Metric.mem_sphere, dist_eq_norm] using hxi
  have hx_sub : x - c j = (x - c i) + (c i - c j) := by abel
  have hnorm_j_sq : ‖x - c j‖ ^ 2 =
      r i ^ 2 + 2 * inner ℝ (x - c i) (c i - c j) + ‖c i - c j‖ ^ 2 := by
    calc ‖x - c j‖ ^ 2 = ‖(x - c i) + (c i - c j)‖ ^ 2 := by rw [hx_sub]
      _ = ‖x - c i‖ ^ 2 + 2 * inner ℝ (x - c i) (c i - c j) + ‖c i - c j‖ ^ 2 := by
          rw [norm_add_sq_real]
      _ = r i ^ 2 + 2 * inner ℝ (x - c i) (c i - c j) + ‖c i - c j‖ ^ 2 := by
          rw [hnorm_i]
  have hp_inner :
      inner ℝ (molIntersectionPoint c r i j - c i) (c i - c j) =
        -(r i ^ 2 - r j ^ 2 + ‖c i - c j‖ ^ 2) / 2 := by
    have hsub : molIntersectionPoint c r i j - c i =
        molLambda c r i j • ((dist (c i) (c j))⁻¹ • (-(c i - c j))) := by
      simp only [molIntersectionPoint_apply, add_sub_cancel_right, neg_sub]
    rw [hsub, smul_neg, smul_neg, inner_neg_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, molLambda_apply_ne c r hij, dist_eq_norm]
    field_simp [hd_ne]
  have hplane_iff :
      inner ℝ x (c i - c j) = inner ℝ (molIntersectionPoint c r i j) (c i - c j) ↔
        ‖x - c j‖ ^ 2 = r j ^ 2 := by
    have hshift :
        inner ℝ x (c i - c j) = inner ℝ (molIntersectionPoint c r i j) (c i - c j) ↔
          inner ℝ (x - c i) (c i - c j) =
            inner ℝ (molIntersectionPoint c r i j - c i) (c i - c j) := by
      simp only [inner_sub_left, sub_left_inj]
    rw [hshift, hp_inner, hnorm_j_sq]
    constructor <;> intro h <;> linarith
  rw [Metric.mem_sphere, dist_eq_norm, hplane_iff]
  constructor
  · intro h; rw [h]
  · intro h; nlinarith [norm_nonneg (x - c j), hrj]

/-- Total area `Kᵢ` removed from the `i`-th sphere by intersecting neighbors according to the
adjacency matrix `T`. -/
def removedCapArea {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  2 * Real.pi * r i * ∑ j, T i j * |r i - molLambda c r i j|

/-- Definitional unfolding of `removedCapArea`. -/
theorem removedCapArea_def {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) :
    removedCapArea c r T = fun i ↦ 2 * Real.pi * r i * ∑ j, T i j * |r i - molLambda c r i j| :=
  by rfl

@[simp, grind =]
theorem removedCapArea_apply {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    removedCapArea c r T i = 2 * Real.pi * r i * ∑ j, T i j * |r i - molLambda c r i j| := by
  rfl

/-- Total surface area formula `2π ∑ i, (2 rᵢ² - rᵢ ∑ j, Tᵢⱼ |rᵢ - λᵢⱼ|)` for a molecular
surface. -/
def molecularSurfaceArea {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  2 * Real.pi * ∑ i, (2 * r i ^ 2 - r i * ∑ j, T i j * |r i - molLambda c r i j|)

/-- Definitional unfolding of `molecularSurfaceArea`. -/
theorem molecularSurfaceArea_def {n : ℕ} :
    (molecularSurfaceArea :
        (Fin n → EuclideanSpace ℝ (Fin 3)) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ) =
      fun c r T ↦
        2 * Real.pi * ∑ i, (2 * r i ^ 2 - r i * ∑ j, T i j * |r i - molLambda c r i j|) := by
  rfl

@[simp, grind =]
theorem molecularSurfaceArea_apply {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) :
    molecularSurfaceArea c r T =
      2 * Real.pi * ∑ i, (2 * r i ^ 2 - r i * ∑ j, T i j * |r i - molLambda c r i j|) := by
  rfl

theorem molecularSurfaceArea_eq_sum_sub_removedCapArea {n : ℕ}
    (c : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    molecularSurfaceArea c r T = ∑ i, (4 * Real.pi * r i ^ 2 - removedCapArea c r T i) := by
  rw [molecularSurfaceArea_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [removedCapArea_apply]
  ring

/-! ### 3. Hausdorff measure surface area identity and two-sphere non-vacuity witness -/

private lemma measure_biUnion_ae_disjoint {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) {f : ι → Set α}
    (hmeas : ∀ i ∈ s, MeasurableSet (f i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ (f i ∩ f j) = 0) :
    μ (⋃ i ∈ s, f i) = ∑ i ∈ s, μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hmeas_a : ∀ i ∈ s, MeasurableSet (f i) := fun i hi ↦
        hmeas i (Finset.mem_insert_of_mem hi)
      have hdisj_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ (f i ∩ f j) = 0 := fun i hi j hj hij ↦
        hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
      have hnull : μ (f a ∩ ⋃ i ∈ s, f i) = 0 := by
        rw [Set.inter_iUnion₂]
        refine le_antisymm ((measure_biUnion_finset_le s fun i ↦ f a ∩ f i).trans ?_) bot_le
        have hzero : ∑ i ∈ s, μ (f a ∩ f i) = 0 := Finset.sum_eq_zero fun i hi ↦
          hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
            (fun h ↦ ha (h ▸ hi))
        exact hzero.le
      have hmeas_U : MeasurableSet (⋃ i ∈ s, f i) := Finset.measurableSet_biUnion s hmeas_a
      rw [Finset.set_biUnion_insert, measure_union₀ hmeas_U.nullMeasurableSet hnull,
        Finset.sum_insert ha, ih hmeas_a hdisj_s]

private lemma sphere_inter_ball_self_empty {E : Type*} [PseudoMetricSpace E]
    (c : E) (r : ℝ) : Metric.sphere c r ∩ Metric.ball c r = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Metric.mem_sphere, Metric.mem_ball, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro h; linarith

private lemma sphere_inter_ball_empty_of_add_le {E : Type*} [PseudoMetricSpace E]
    (c₁ c₂ : E) {r₁ r₂ : ℝ} (hle : r₁ + r₂ ≤ dist c₁ c₂) :
    Metric.sphere c₁ r₁ ∩ Metric.ball c₂ r₂ = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Metric.mem_sphere, Metric.mem_ball, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro hx₁ hx₂
  have htri : dist c₁ c₂ ≤ dist x c₁ + dist x c₂ := by
    simpa [dist_comm c₁ x] using dist_triangle c₁ x c₂
  linarith

private lemma sphere_inter_ball_empty_of_le_sub {E : Type*} [PseudoMetricSpace E]
    (c₁ c₂ : E) {r₁ r₂ : ℝ} (hle : dist c₁ c₂ ≤ r₁ - r₂) :
    Metric.sphere c₁ r₁ ∩ Metric.ball c₂ r₂ = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Metric.mem_sphere, Metric.mem_ball, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro hx₁ hx₂
  have htri : dist x c₁ ≤ dist x c₂ + dist c₁ c₂ := by
    simpa [dist_comm c₁ c₂] using dist_triangle x c₂ c₁
  linarith

private lemma hausdorff_sphere_inter_ball_term {n : ℕ}
    (c : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (hr : ∀ i, 0 < r i)
    (hT : ∀ i j, T i j =
      if i ≠ j ∧ |r i - r j| < dist (c i) (c j) ∧ dist (c i) (c j) < r i + r j
      then 1 else 0)
    (hnoswallow : ∀ i j, i ≠ j → r j - r i < dist (c i) (c j))
    (i j : Fin n) :
    μHE[2] (Metric.sphere (c i) (r i) ∩ Metric.ball (c j) (r j)) =
      ENNReal.ofReal (2 * Real.pi * r i * (T i j * |r i - molLambda c r i j|)) := by
  by_cases hij : i = j
  · subst hij
    rw [sphere_inter_ball_self_empty, measure_empty, hT i i,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (h.1 rfl)), zero_mul, mul_zero,
      ENNReal.ofReal_zero]
  · by_cases hinter : |r i - r j| < dist (c i) (c j) ∧ dist (c i) (c j) < r i + r j
    · have hcond : i ≠ j ∧ |r i - r j| < dist (c i) (c j) ∧ dist (c i) (c j) < r i + r j :=
        ⟨hij, hinter⟩
      have hlam_lt : molLambda c r i j < r i := by
        rw [molLambda_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))]
        exact EuclideanGeometry.ballOverlapSignedDist₁_lt hinter.1 hinter.2
      have habs : |r i - molLambda c r i j| = r i - molLambda c r i j :=
        abs_of_pos (sub_pos.mpr hlam_lt)
      rw [hT i j, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond)), one_mul, habs,
        molLambda_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))]
      exact Metric.euclideanHausdorffMeasure_sphere_inter_ball_fin_three
        (c i) (c j) (hr i) (hr j) hinter.1 hinter.2
    · have hcond : ¬(i ≠ j ∧ |r i - r j| < dist (c i) (c j) ∧ dist (c i) (c j) < r i + r j) :=
        fun h ↦ hinter ⟨h.2.1, h.2.2⟩
      rw [hT i j, ite_eq_right_iff.mpr (fun h ↦ False.elim (hcond h)), zero_mul, mul_zero,
        ENNReal.ofReal_zero]
      by_cases hle : r i + r j ≤ dist (c i) (c j)
      · rw [sphere_inter_ball_empty_of_add_le (c i) (c j) hle, measure_empty]
      · have hdist_lt : dist (c i) (c j) < r i + r j := lt_of_not_ge hle
        have hlo_le : dist (c i) (c j) ≤ |r i - r j| := by
          by_contra hlt
          exact hinter ⟨lt_of_not_ge hlt, hdist_lt⟩
        have hns : r j - r i < dist (c i) (c j) := hnoswallow i j hij
        have hle_sub : dist (c i) (c j) ≤ r i - r j := by
          rcases le_total (r j) (r i) with hri | hrj
          · rwa [abs_of_nonneg (sub_nonneg.mpr hri)] at hlo_le
          · exfalso
            rw [abs_of_nonpos (sub_nonpos.mpr hrj), neg_sub] at hlo_le
            linarith
        rw [sphere_inter_ball_empty_of_le_sub (c i) (c j) hle_sub, measure_empty]

private lemma cap_term_nonneg {n : ℕ}
    (c : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (hr : ∀ i, 0 < r i)
    (hT : ∀ i j, T i j =
      if i ≠ j ∧ |r i - r j| < dist (c i) (c j) ∧ dist (c i) (c j) < r i + r j
      then 1 else 0)
    (i j : Fin n) :
    0 ≤ 2 * Real.pi * r i * (T i j * |r i - molLambda c r i j|) := by
  have hT_nn : 0 ≤ T i j := by
    rw [hT i j]
    split_ifs <;> norm_num
  have hri : 0 ≤ r i := (hr i).le
  positivity

/-- Exact two-dimensional normalized Euclidean Hausdorff measure of a molecular surface under
non-swallowing and pairwise disjoint cap hypotheses. -/
theorem euclideanHausdorffMeasure_molecularSurface_eq {n : ℕ}
    (c : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (hr : ∀ i, 0 < r i) (hc : Function.Injective c)
    (hT : ∀ i j, T i j =
      if i ≠ j ∧ |r i - r j| < dist (c i) (c j) ∧ dist (c i) (c j) < r i + r j
      then 1 else 0)
    (hnoswallow : ∀ i j, i ≠ j → r j - r i < dist (c i) (c j))
    (hdisj : ∀ i j₁ j₂, j₁ ≠ j₂ → j₁ ≠ i → j₂ ≠ i →
      Disjoint (Metric.sphere (c i) (r i) ∩ Metric.ball (c j₁) (r j₁))
        (Metric.sphere (c i) (r i) ∩ Metric.ball (c j₂) (r j₂))) :
    μHE[2] (molecularSurface c r) = ENNReal.ofReal (molecularSurfaceArea c r T) := by
  let S : Fin n → Set (EuclideanSpace ℝ (Fin 3)) := fun i ↦ Metric.sphere (c i) (r i)
  let B : Fin n → Set (EuclideanSpace ℝ (Fin 3)) := fun j ↦ Metric.ball (c j) (r j)
  let E : Fin n → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun i ↦ S i \ ⋃ j ∈ ({j | j ≠ i} : Set (Fin n)), B j
  have hmol_eq : molecularSurface c r = ⋃ i ∈ (Finset.univ : Finset (Fin n)), E i := by
    rw [molecularSurface_def]
    simp only [Finset.mem_univ, Set.iUnion_true, S, B, E]
  have hE_meas : ∀ i ∈ (Finset.univ : Finset (Fin n)), MeasurableSet (E i) := fun i _ ↦
    Metric.isClosed_sphere.measurableSet.diff
      (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet)
  have hE_disj : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ∀ k ∈ (Finset.univ : Finset (Fin n)), i ≠ k → μHE[2] (E i ∩ E k) = 0 := by
    intro i _ k _ hik
    have hsub : E i ∩ E k ⊆ S i ∩ S k :=
      Set.inter_subset_inter Set.sdiff_subset Set.sdiff_subset
    have hnull : μHE[2] (S i ∩ S k) = 0 :=
      Metric.euclideanHausdorffMeasure_sphere_inter_sphere_eq_zero
        (c i) (c k) (hr i) (hr k) (hc.ne hik)
    exact measure_mono_null hsub hnull
  have hE_area : ∀ i : Fin n,
      0 ≤ 4 * Real.pi * r i ^ 2 - removedCapArea c r T i ∧
        μHE[2] (E i) = ENNReal.ofReal (4 * Real.pi * r i ^ 2 - removedCapArea c r T i) := by
    intro i
    let D : Set (EuclideanSpace ℝ (Fin 3)) :=
      ⋃ j ∈ (Finset.univ : Finset (Fin n)), (S i ∩ B j)
    have hED : E i = S i \ D := by
      ext x
      simp only [E, D, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff,
        Set.mem_ofPred_eq, not_exists, not_and, true_imp_iff]
      constructor
      · rintro ⟨hx, hnot⟩
        refine ⟨hx, fun j hxi hxj ↦ ?_⟩
        by_cases hji : j = i
        · exact Set.notMem_empty x
            (sphere_inter_ball_self_empty (c i) (r i) ▸ ⟨hxi, hji ▸ hxj⟩)
        · exact hnot j hji hxj
      · rintro ⟨hx, hnot⟩
        exact ⟨hx, fun j _ hxj ↦ hnot j hx hxj⟩
    have hD_sub : D ⊆ S i := by
      rintro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨j, _, hxj, _⟩
      exact hxj
    have hD_meas : MeasurableSet D :=
      Finset.measurableSet_biUnion Finset.univ fun j _ ↦
        Metric.isClosed_sphere.measurableSet.inter Metric.isOpen_ball.measurableSet
    have hD_disj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
        (fun j ↦ S i ∩ B j) := by
      intro j₁ _ j₂ _ hj12
      dsimp only [Function.onFun, S, B]
      by_cases hj1i : j₁ = i
      · rw [hj1i, sphere_inter_ball_self_empty]
        exact disjoint_bot_left
      · by_cases hj2i : j₂ = i
        · rw [hj2i, sphere_inter_ball_self_empty]
          exact disjoint_bot_right
        · exact hdisj i j₁ j₂ hj12 hj1i hj2i
    have hD_meas_val : μHE[2] D = ENNReal.ofReal (removedCapArea c r T i) := by
      rw [show D = ⋃ j ∈ (Finset.univ : Finset (Fin n)), (S i ∩ B j) from rfl,
        measure_biUnion_finset hD_disj (fun j _ ↦
          Metric.isClosed_sphere.measurableSet.inter Metric.isOpen_ball.measurableSet)]
      have hsum_terms :
          ∑ j : Fin n, μHE[2] (S i ∩ B j) =
            ∑ j : Fin n, ENNReal.ofReal
              (2 * Real.pi * r i * (T i j * |r i - molLambda c r i j|)) :=
        Finset.sum_congr rfl fun j _ ↦
          hausdorff_sphere_inter_ball_term c r T hr hT hnoswallow i j
      rw [hsum_terms, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ cap_term_nonneg c r T hr hT i j)]
      congr 1
      rw [removedCapArea_apply, Finset.mul_sum]
    have hS_meas_val : μHE[2] (S i) = ENNReal.ofReal (4 * Real.pi * r i ^ 2) :=
      Metric.euclideanHausdorffMeasure_sphere_fin_three (c i) (hr i).le
    have hD_ne_top : μHE[2] D ≠ ⊤ := by
      rw [hD_meas_val]
      exact ENNReal.ofReal_ne_top
    have hD_le_S : μHE[2] D ≤ μHE[2] (S i) := measure_mono hD_sub
    have hcap_nn : 0 ≤ removedCapArea c r T i := by
      rw [removedCapArea_apply, Finset.mul_sum]
      exact Finset.sum_nonneg fun j _ ↦ cap_term_nonneg c r T hr hT i j
    have hcap_le : removedCapArea c r T i ≤ 4 * Real.pi * r i ^ 2 := by
      rw [hD_meas_val, hS_meas_val, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hD_le_S
      exact hD_le_S
    refine ⟨sub_nonneg.mpr hcap_le, ?_⟩
    rw [hED, measure_sdiff hD_sub hD_meas.nullMeasurableSet hD_ne_top, hS_meas_val, hD_meas_val,
      ← ENNReal.ofReal_sub _ hcap_nn]
  rw [hmol_eq, measure_biUnion_ae_disjoint (μHE[2]) Finset.univ hE_meas hE_disj]
  have hsum_E :
      ∑ i : Fin n, μHE[2] (E i) =
        ∑ i : Fin n, ENNReal.ofReal (4 * Real.pi * r i ^ 2 - removedCapArea c r T i) :=
    Finset.sum_congr rfl fun i _ ↦ (hE_area i).2
  rw [hsum_E, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hE_area i).1),
    molecularSurfaceArea_eq_sum_sub_removedCapArea]

/-- Non-vacuity witness for `euclideanHausdorffMeasure_molecularSurface_eq`: two spheres of
radius `2` centered at `(0, 0, 0)` and `(0, 0, 2)` satisfy every hypothesis jointly and have
total molecular surface area `24 * π`. -/
theorem molecularSurfaceArea_two_equal_spheres :
    let c : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![0, EuclideanSpace.single 2 (2 : ℝ)]
    let r : Fin 2 → ℝ := fun _ ↦ 2
    let T := (MolecularData.ofSpheres c r).adj
    (∀ i, 0 < r i) ∧ Function.Injective c ∧
      (∀ i j, i ≠ j → r j - r i < dist (c i) (c j)) ∧
      (∀ i j₁ j₂, j₁ ≠ j₂ → j₁ ≠ i → j₂ ≠ i →
        Disjoint (Metric.sphere (c i) (r i) ∩ Metric.ball (c j₁) (r j₁))
          (Metric.sphere (c i) (r i) ∩ Metric.ball (c j₂) (r j₂))) ∧
      molecularSurfaceArea c r T = 24 * Real.pi ∧
      μHE[2] (molecularSurface c r) = ENNReal.ofReal (24 * Real.pi) := by
  intro c r T
  have hr : ∀ i, 0 < r i := fun _ ↦ by norm_num [r]
  have hc01 : c 0 ≠ c 1 := by
    intro h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    simp [c] at h2
  have hc : Function.Injective c := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hc01
    · exact absurd hij.symm hc01
    · rfl
  have hdist01 : dist (c 0) (c 1) = 2 := by
    simp [c, dist_zero_left]
  have hdist10 : dist (c 1) (c 0) = 2 := by
    rw [dist_comm, hdist01]
  have hnoswallow : ∀ i j, i ≠ j → r j - r i < dist (c i) (c j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [c, r, dist_zero_left]
    · rw [dist_comm]; simp [c, r, dist_zero_left]
    · exact absurd rfl hij
  have hdisj : ∀ i j₁ j₂, j₁ ≠ j₂ → j₁ ≠ i → j₂ ≠ i →
      Disjoint (Metric.sphere (c i) (r i) ∩ Metric.ball (c j₁) (r j₁))
        (Metric.sphere (c i) (r i) ∩ Metric.ball (c j₂) (r j₂)) := by
    intro i j₁ j₂ hj12 hj1i hj2i
    omega
  have hT01 : T 0 1 = 1 := by
    simp only [T, MolecularData.ofSpheres_adj, r]
    rw [ite_eq_left_iff]
    intro h
    exfalso
    exact h ⟨by decide, by rw [hdist01]; norm_num, by rw [hdist01]; norm_num⟩
  have hT10 : T 1 0 = 1 := by
    simp only [T, MolecularData.ofSpheres_adj, r]
    rw [ite_eq_left_iff]
    intro h
    exfalso
    exact h ⟨by decide, by rw [hdist10]; norm_num, by rw [hdist10]; norm_num⟩
  have hlam01 : molLambda c r 0 1 = 1 := by
    rw [molLambda_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (Fin.zero_ne_one h)),
      EuclideanGeometry.ballOverlapSignedDist₁_def, hdist01]
    norm_num [r]
  have hlam10 : molLambda c r 1 0 = 1 := by
    rw [molLambda_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (Fin.zero_ne_one h.symm)),
      EuclideanGeometry.ballOverlapSignedDist₁_def, hdist10]
    norm_num [r]
  have harea : molecularSurfaceArea c r T = 24 * Real.pi := by
    rw [molecularSurfaceArea_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hT00 : T 0 0 = 0 := by simp [T]
    have hT11 : T 1 1 = 0 := by simp [T]
    rw [hT00, hT01, hT10, hT11, hlam01, hlam10]
    norm_num [r]
    ring
  have hmeas : μHE[2] (molecularSurface c r) = ENNReal.ofReal (24 * Real.pi) := by
    rw [← harea]
    exact euclideanHausdorffMeasure_molecularSurface_eq c r T hr hc
      (fun i j ↦ MolecularData.ofSpheres_adj c r i j) hnoswallow hdisj
  exact ⟨hr, hc, hnoswallow, hdisj, harea, hmeas⟩

/-! ### 4. Area rescaling to `4π` -/

/-- Rescaling factor `√(4π / A)` used to normalize a molecular surface of positive area `A` to
have surface area `4π`. -/
def areaScaleFactor (A : ℝ) : ℝ := √(4 * Real.pi / A)

/-- Definitional unfolding of `areaScaleFactor`. -/
theorem areaScaleFactor_def : areaScaleFactor = fun A ↦ √(4 * Real.pi / A) := by rfl

@[simp, grind =]
theorem areaScaleFactor_apply (A : ℝ) : areaScaleFactor A = √(4 * Real.pi / A) := by rfl

theorem areaScaleFactor_pos {A : ℝ} (hA : 0 < A) : 0 < areaScaleFactor A := by
  rw [areaScaleFactor_apply]
  exact Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) Real.pi_pos) hA)

theorem areaScaleFactor_sq {A : ℝ} (hA : 0 < A) : areaScaleFactor A ^ 2 = 4 * Real.pi / A := by
  rw [areaScaleFactor_apply]
  exact Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hA.le)

theorem molLambda_smul {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ)
    {s : ℝ} (hs : 0 ≤ s) (i j : Fin n) :
    molLambda (s • c) (s • r) i j = s * molLambda c r i j := by
  by_cases hij : i = j
  · simp [hij]
  · rw [molLambda_apply_ne _ _ hij, molLambda_apply_ne _ _ hij]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hnorm : ‖s • c i - s • c j‖ = s * ‖c i - c j‖ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs]
    rw [hnorm]
    rcases hs.eq_or_lt with rfl | hs_pos
    · simp
    · by_cases hd : ‖c i - c j‖ = 0
      · simp [hd]
      · field_simp [hs_pos.ne', hd]

theorem molecularSurfaceArea_smul {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 3))
    (r : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) {s : ℝ} (hs : 0 ≤ s) :
    molecularSurfaceArea (s • c) (s • r) T = s ^ 2 * molecularSurfaceArea c r T := by
  rw [molecularSurfaceArea_apply, molecularSurfaceArea_apply]
  have hsum :
      (∑ i, (2 * (s • r) i ^ 2 -
          (s • r) i * ∑ j, T i j * |((s • r) i) - molLambda (s • c) (s • r) i j|)) =
        s ^ 2 * ∑ i, (2 * r i ^ 2 - r i * ∑ j, T i j * |r i - molLambda c r i j|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner :
        (∑ j, T i j * |((s • r) i) - molLambda (s • c) (s • r) i j|) =
          s * ∑ j, T i j * |r i - molLambda c r i j| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, molLambda_smul c r hs i j, ← mul_sub, abs_mul,
        abs_of_nonneg hs]
      ring
    rw [hinner, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsum]
  ring

theorem molecularSurfaceArea_rescaled_eq_four_pi {n : ℕ}
    (c : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (hA : 0 < molecularSurfaceArea c r T) :
    let s := areaScaleFactor (molecularSurfaceArea c r T)
    molecularSurfaceArea (s • c) (s • r) T = 4 * Real.pi := by
  intro s
  have hs_pos : 0 < s := areaScaleFactor_pos hA
  rw [molecularSurfaceArea_smul c r T hs_pos.le, areaScaleFactor_sq hA,
    div_mul_cancel₀ _ hA.ne']

/-! ### 5. Shape descriptors and inverse Bray--Curtis similarity -/

/-- Weighted spectral shape descriptor `(a / A, λ₁, ..., λ₈) ∈ ℝ⁹` replacing the trivial zero
eigenvalue with the inverse surface area weighted by `a`. -/
def shapeDescriptorWeighted (a A : ℝ) (lam : Fin 8 → ℝ) : Fin 9 → ℝ :=
  Fin.cons (a / A) lam

/-- Definitional unfolding of `shapeDescriptorWeighted`. -/
theorem shapeDescriptorWeighted_def :
    shapeDescriptorWeighted =
      fun a A lam ↦ (Fin.cons (a / A) lam : Fin 9 → ℝ) := by rfl

@[simp, grind =]
theorem shapeDescriptorWeighted_zero (a A : ℝ) (lam : Fin 8 → ℝ) :
    shapeDescriptorWeighted a A lam 0 = a / A := by rfl

@[simp, grind =]
theorem shapeDescriptorWeighted_succ (a A : ℝ) (lam : Fin 8 → ℝ) (i : Fin 8) :
    shapeDescriptorWeighted a A lam i.succ = lam i := by rfl

/-- Standard molecular shape descriptor `(10⁴ / A, λ₁, ..., λ₈) ∈ ℝ⁹` with area weight
`a = 10⁴`. -/
def shapeDescriptor (A : ℝ) (lam : Fin 8 → ℝ) : Fin 9 → ℝ :=
  shapeDescriptorWeighted (10 ^ 4) A lam

/-- Definitional unfolding of `shapeDescriptor`. -/
theorem shapeDescriptor_def :
    shapeDescriptor = fun A lam ↦ shapeDescriptorWeighted (10 ^ 4) A lam := by rfl

@[simp, grind =]
theorem shapeDescriptor_apply (A : ℝ) (lam : Fin 8 → ℝ) :
    shapeDescriptor A lam = shapeDescriptorWeighted (10 ^ 4) A lam := by rfl

/-- Inverse Bray--Curtis similarity `1 - (∑ i, |u i - v i|) / (∑ i, |u i + v i|)` between two
`k`-dimensional descriptor vectors. -/
def invBrayCurtis {k : ℕ} (u v : Fin k → ℝ) : ℝ :=
  1 - (∑ i, |u i - v i|) / (∑ i, |u i + v i|)

/-- Definitional unfolding of `invBrayCurtis`. -/
theorem invBrayCurtis_def {k : ℕ} :
    (invBrayCurtis : (Fin k → ℝ) → (Fin k → ℝ) → ℝ) =
      fun u v ↦ 1 - (∑ i, |u i - v i|) / (∑ i, |u i + v i|) := by rfl

@[simp, grind =]
theorem invBrayCurtis_apply {k : ℕ} (u v : Fin k → ℝ) :
    invBrayCurtis u v = 1 - (∑ i, |u i - v i|) / (∑ i, |u i + v i|) := by rfl

theorem invBrayCurtis_symm {k : ℕ} (u v : Fin k → ℝ) :
    invBrayCurtis u v = invBrayCurtis v u := by
  simp only [invBrayCurtis_apply]
  have hnum : (∑ i, |u i - v i|) = ∑ i, |v i - u i| :=
    Finset.sum_congr rfl fun i _ ↦ abs_sub_comm (u i) (v i)
  have hden : (∑ i, |u i + v i|) = ∑ i, |v i + u i| :=
    Finset.sum_congr rfl fun i _ ↦ by rw [add_comm]
  rw [hnum, hden]

theorem invBrayCurtis_self {k : ℕ} {u : Fin k → ℝ} (hu : ∃ i, u i ≠ 0) :
    invBrayCurtis u u = 1 := by
  rcases hu with ⟨i₀, hi₀⟩
  have hden : ∑ i, |u i + u i| ≠ 0 :=
    ne_of_gt (Finset.sum_pos' (fun i _ ↦ abs_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, abs_pos.mpr (fun h ↦ hi₀ (by linarith))⟩)
  rw [invBrayCurtis_apply, sub_eq_self, div_eq_iff hden, zero_mul]
  simp

theorem zero_le_invBrayCurtis {k : ℕ} {u v : Fin k → ℝ}
    (hnn : ∀ i, 0 ≤ u i ∧ 0 ≤ v i) (hpos : ∃ i, 0 < u i + v i) :
    0 ≤ invBrayCurtis u v := by
  rcases hpos with ⟨i₀, hi₀⟩
  have hden_pos : 0 < ∑ i, |u i + v i| :=
    Finset.sum_pos' (fun i _ ↦ abs_nonneg _) ⟨i₀, Finset.mem_univ i₀, abs_pos.mpr hi₀.ne'⟩
  have hnum_le : (∑ i, |u i - v i|) ≤ ∑ i, |u i + v i| := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hui := (hnn i).1
    have hvi := (hnn i).2
    rw [abs_of_nonneg (add_nonneg hui hvi), abs_le]
    exact ⟨by linarith, by linarith⟩
  rw [invBrayCurtis_apply, sub_nonneg, div_le_one hden_pos]
  exact hnum_le

theorem invBrayCurtis_le_one {k : ℕ} (u v : Fin k → ℝ) :
    invBrayCurtis u v ≤ 1 := by
  rw [invBrayCurtis_apply, sub_le_self_iff]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem invBrayCurtis_eq_one_iff {k : ℕ} {u v : Fin k → ℝ} (hpos : ∃ i, u i + v i ≠ 0) :
    invBrayCurtis u v = 1 ↔ u = v := by
  rcases hpos with ⟨i₀, hi₀⟩
  have hden_pos : 0 < ∑ i, |u i + v i| :=
    Finset.sum_pos' (fun i _ ↦ abs_nonneg _) ⟨i₀, Finset.mem_univ i₀, abs_pos.mpr hi₀⟩
  rw [invBrayCurtis_apply, sub_eq_self, div_eq_zero_iff, or_iff_left hden_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ abs_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, abs_eq_zero, sub_eq_zero]
  exact ⟨funext, fun h i ↦ congrFun h i⟩

theorem invBrayCurtis_scaleInvariant {k : ℕ} {s : ℝ} (hs : s ≠ 0) (u v : Fin k → ℝ) :
    invBrayCurtis (s • u) (s • v) = invBrayCurtis u v := by
  rw [invBrayCurtis_apply, invBrayCurtis_apply]
  have hnum : (∑ i, |(s • u) i - (s • v) i|) = |s| * ∑ i, |u i - v i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul]
  have hden : (∑ i, |(s • u) i + (s • v) i|) = |s| * ∑ i, |u i + v i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_add, abs_mul]
  rw [hnum, hden, mul_div_mul_left _ _ (abs_ne_zero.mpr hs)]

end

end Papers.arxiv_2201_04230
