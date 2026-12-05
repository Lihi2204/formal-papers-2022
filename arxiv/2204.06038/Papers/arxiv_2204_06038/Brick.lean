module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rory McClenagan, "Perfectly packing a cube
   by cubes of nearly harmonic sidelength", arXiv:2204.06038, https://arxiv.org/abs/2204.06038v1,
   DOI: https://doi.org/10.4153/s0008439523000140. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Geometry.Euclidean.Volume.Measure

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Axis-Aligned Bricks, Coordinate Projections, Sidelengths, and Eccentricity

This module defines `d`-dimensional closed axis-aligned bricks in `EuclideanSpace ℝ (Fin d)`
together with coordinate projections, hyperplane Hausdorff measure identities, sorted sidelengths,
width, height, volume, and eccentricity.

## Main declarations

* Coordinate slice helpers on `EuclideanSpace ℝ (Fin d)`: `projCoord`, `insertCoord`,
  `volume_image_projCoord_le_euclideanHausdorffMeasure`,
  `euclideanHausdorffMeasure_inter_hyperplane`, and `euclideanHausdorffMeasure_coordRidge_eq_zero`.
* Axis-aligned bricks and constructors: `Brick`, `Brick.ofOrigin`, `Brick.cube`, `Brick.originCube`,
  `permuteSpace`, `Brick.permuteAxes`, `Brick.toSet`, `Brick.openSet`, topological properties, and
  `Brick.disjoint_interior_iff_exists_coord_sep`.
* Sorted sidelengths and brick invariants: `Brick.sideLen`, `Brick.sortedSide`,
  `Brick.sortedSide_mono`, `Brick.width`, `Brick.height`, `Brick.IsCube`, `Brick.vol`,
  `Brick.volume_toSet`, `Brick.volume_openSet`, `Brick.volume_frontier_toSet`, `Brick.ecc`,
  `Brick.one_le_ecc`, and `Brick.ecc_eq_one_iff_isCube`.

## Source correspondence

* `main.tex` Section 1 (definitions of bricks and cubes) and
  Section 2 (`\label{s-lemmas}`: sorted sidelengths $w_1(B) \le \dots \le w_d(B)$, width $w(B)$,
  volume $\mathrm{vol}(B)$, and eccentricity $\mathrm{ecc}(B)$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_06038

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Ambient coordinate projections and hyperplane slices -/

section CoordinateMaps

/-- Orthogonal projection of `EuclideanSpace ℝ (Fin d)` deleting coordinate `k`. -/
def projCoord {d : ℕ} (k : Fin d) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ {j : Fin d // j ≠ k} :=
  fun x ↦ WithLp.toLp 2 (fun j ↦ x j.1)
theorem projCoord_def {d : ℕ} (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    projCoord k x = WithLp.toLp 2 (fun j ↦ x j.1) := rfl
@[simp, grind =] theorem projCoord_apply {d : ℕ} (k : Fin d) (x : EuclideanSpace ℝ (Fin d))
    (j : {j : Fin d // j ≠ k}) : projCoord k x j = x j.1 := rfl

/-- Deleting one coordinate from `EuclideanSpace ℝ (Fin d)` is `1`-Lipschitz. -/
theorem lipschitzWith_projCoord {d : ℕ} (k : Fin d) : LipschitzWith 1 (projCoord k) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, ← sq_le_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq,
    EuclideanSpace.dist_sq_eq]
  simp only [projCoord_apply]
  have hsum : (∑ j : {j : Fin d // j ≠ k}, dist (x j.1) (y j.1) ^ 2) =
      ∑ j : ↥(Finset.univ.erase k), dist (x j.1) (y j.1) ^ 2 :=
    Fintype.sum_equiv (Equiv.subtypeEquivRight fun j ↦ by simp) _ _ (fun _ ↦ rfl)
  rw [hsum, Finset.sum_coe_sort (Finset.univ.erase k) (fun i ↦ dist (x i) (y i) ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)

@[fun_prop] theorem continuous_projCoord {d : ℕ} (k : Fin d) : Continuous (projCoord k) :=
  (lipschitzWith_projCoord k).continuous

private theorem card_ne_eq {d : ℕ} (k : Fin d) : Fintype.card {j : Fin d // j ≠ k} = d - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

/-- Projecting away one coordinate does not increase `(d - 1)`-dimensional Euclidean Hausdorff
measure into `(d - 1)`-dimensional Lebesgue volume. -/
theorem volume_image_projCoord_le_euclideanHausdorffMeasure {d : ℕ} (hd : 1 ≤ d) (k : Fin d)
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    MeasureTheory.volume (projCoord k '' s) ≤ μHE[d - 1] s := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ {j : Fin d // j ≠ k}) = d - 1 := by
    rw [finrank_euclideanSpace, card_ne_eq k]
  have _ : d - 1 + 1 = d := Nat.sub_add_cancel hd
  calc
    MeasureTheory.volume (projCoord k '' s) = μHE[d - 1] (projCoord k '' s) := by
      rw [← hfin, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    _ ≤ μHE[d - 1] s := by
      rw [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul,
        Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul]
      gcongr
      simpa using (lipschitzWith_projCoord k).hausdorffMeasure_image_le
        (Nat.cast_nonneg (d - 1)) s

/-- Isometric slice embedding into `EuclideanSpace ℝ (Fin d)` fixing coordinate `k` to `c`. -/
def insertCoord {d : ℕ} (k : Fin d) (c : ℝ) :
    EuclideanSpace ℝ {j : Fin d // j ≠ k} → EuclideanSpace ℝ (Fin d) :=
  fun y ↦ WithLp.toLp 2 (fun j ↦ if hj : j = k then c else y ⟨j, hj⟩)
theorem insertCoord_def {d : ℕ} (k : Fin d) (c : ℝ) (y : EuclideanSpace ℝ {j : Fin d // j ≠ k}) :
    insertCoord k c y = WithLp.toLp 2 (fun j ↦ if hj : j = k then c else y ⟨j, hj⟩) := rfl
@[simp, grind =] theorem insertCoord_apply_same {d : ℕ} (k : Fin d) (c : ℝ)
    (y : EuclideanSpace ℝ {j : Fin d // j ≠ k}) : insertCoord k c y k = c := by
  simp [insertCoord_def]
@[simp, grind =] theorem insertCoord_apply_ne {d : ℕ} (k : Fin d) (c : ℝ)
    (y : EuclideanSpace ℝ {j : Fin d // j ≠ k}) {j : Fin d} (hj : j ≠ k) :
    insertCoord k c y j = y ⟨j, hj⟩ := by simp [insertCoord_def, hj]
@[simp, grind =] theorem projCoord_insertCoord {d : ℕ} (k : Fin d) (c : ℝ)
    (y : EuclideanSpace ℝ {j : Fin d // j ≠ k}) : projCoord k (insertCoord k c y) = y := by
  ext j; simp [j.2]

/-- Fixing one coordinate at `c` defines an isometry from the complementary coordinate space. -/
theorem isometry_insertCoord {d : ℕ} (k : Fin d) (c : ℝ) : Isometry (insertCoord k c) := by
  refine Isometry.of_dist_eq fun y₁ y₂ ↦ ?_
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [insertCoord_apply_same, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add]
  rw [← Finset.sum_coe_sort (Finset.univ.erase k)
    (fun j ↦ dist (insertCoord k c y₁ j) (insertCoord k c y₂ j) ^ 2)]
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight (fun j ↦ by simp)) _ _ (fun j ↦ ?_)
  have hj : j.1 ≠ k := (Finset.mem_erase.mp j.2).1
  simp only [insertCoord_apply_ne _ _ _ hj]; rfl

/-- The image of `insertCoord k c` is the coordinate hyperplane `{x | x k = c}`. -/
theorem range_insertCoord {d : ℕ} (k : Fin d) (c : ℝ) :
    Set.range (insertCoord k c) = {x : EuclideanSpace ℝ (Fin d) | x k = c} := by
  ext x; refine ⟨by rintro ⟨y, rfl⟩; simp, fun hx ↦ ⟨projCoord k x, ?_⟩⟩
  rw [Set.mem_ofPred_eq] at hx
  ext j; by_cases hj : j = k; · subst hj; simpa using hx.symm
  · simp [hj]

/-- The `(d - 1)`-dimensional Euclidean Hausdorff measure of a subset of a coordinate hyperplane
equals the `(d - 1)`-dimensional Lebesgue volume of its preimage under `insertCoord`. -/
theorem euclideanHausdorffMeasure_inter_hyperplane {d : ℕ} (hd : 1 ≤ d) (k : Fin d) (c : ℝ)
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    μHE[d - 1] (s ∩ {x | x k = c}) = MeasureTheory.volume (insertCoord k c ⁻¹' s) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ {j : Fin d // j ≠ k}) = d - 1 := by
    rw [finrank_euclideanSpace, card_ne_eq k]
  have _ : d - 1 + 1 = d := Nat.sub_add_cancel hd
  rw [← range_insertCoord k c, ← (isometry_insertCoord k c).euclideanHausdorffMeasure_preimage,
    ← hfin, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]

/-- Any `(d - 2)`-dimensional coordinate ridge `{x | x k₁ = c₁ ∧ x k₂ = c₂}` for `k₁ ≠ k₂`
has zero `(d - 1)`-dimensional Euclidean Hausdorff measure when `1 < d`. -/
theorem euclideanHausdorffMeasure_coordRidge_eq_zero {d : ℕ} (hd : 1 < d) {k₁ k₂ : Fin d}
    (hk : k₁ ≠ k₂) (c₁ c₂ : ℝ) :
    μHE[d - 1] ({x : EuclideanSpace ℝ (Fin d) | x k₁ = c₁ ∧ x k₂ = c₂}) = 0 := by
  classical
  let ι := {j : Fin d // j ≠ k₁ ∧ j ≠ k₂}
  let f : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin d) := fun y ↦
    WithLp.toLp 2 (fun j ↦ if h₁ : j = k₁ then c₁ else if h₂ : j = k₂ then c₂ else y ⟨j, h₁, h₂⟩)
  have hf_apply (y) (j : Fin d) :
      f y j = if h₁ : j = k₁ then c₁ else if h₂ : j = k₂ then c₂ else y ⟨j, h₁, h₂⟩ := rfl
  have hf_iso : Isometry f := Isometry.of_dist_eq fun y₁ y₂ ↦ by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₁)]
    simp only [hf_apply, ↓reduceDIte, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add]
    rw [← Finset.add_sum_erase (Finset.univ.erase k₁) _
      (Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ _⟩)]
    simp only [hk.symm, ↓reduceDIte, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add]
    rw [← Finset.sum_coe_sort ((Finset.univ.erase k₁).erase k₂)
      (fun j ↦ dist (f y₁ j) (f y₂ j) ^ 2)]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight (fun j ↦ by simp [and_comm])) _ _ fun j ↦ ?_
    have hj₁ : j.1 ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp j.2).2).1
    have hj₂ : j.1 ≠ k₂ := (Finset.mem_erase.mp j.2).1
    simp only [hf_apply, hj₁, ↓reduceDIte, hj₂]; rfl
  have hrange : Set.range f = {x : EuclideanSpace ℝ (Fin d) | x k₁ = c₁ ∧ x k₂ = c₂} := by
    ext x; refine ⟨by rintro ⟨y, rfl⟩; simp [hf_apply, hk.symm], fun ⟨hx₁, hx₂⟩ ↦
      ⟨WithLp.toLp 2 (fun j : ι ↦ x j.1), by ext j; dsimp [f]; split_ifs <;> simp_all⟩⟩
  rw [← hrange, ← Set.image_univ, hf_iso.euclideanHausdorffMeasure_image]
  have hcov : (Set.univ : Set (EuclideanSpace ℝ ι)) ⊆
      ⋃ n : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ ι) (n : ℝ) := fun y _ ↦
    let ⟨n, hn⟩ := exists_nat_ge ‖y‖
    Set.mem_iUnion.mpr ⟨n, by simpa [Metric.mem_closedBall, dist_zero_right] using hn⟩
  refine measure_mono_null hcov (measure_iUnion_null fun n ↦ ?_)
  have hcard : Fintype.card ι = d - 2 := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun j ↦ by simp [not_or] :
        ∀ j : Fin d, j ≠ k₁ ∧ j ≠ k₂ ↔ j ∉ ({k₁, k₂} : Finset (Fin d)))),
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Finset.card_pair hk]
  have hball_lt : μHE[d - 2] (Metric.closedBall (0 : EuclideanSpace ℝ ι) (n : ℝ)) < ⊤ := by
    rw [← show Module.finrank ℝ (EuclideanSpace ℝ ι) = d - 2 by rw [finrank_euclideanSpace, hcard],
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    exact MeasureTheory.measure_closedBall_lt_top
  exact (Measure.euclideanHausdorffMeasure_zero_or_top (X := EuclideanSpace ℝ ι)
    (show d - 2 < d - 1 by omega)
    (Metric.closedBall (0 : EuclideanSpace ℝ ι) (n : ℝ))).resolve_right hball_lt.ne

end CoordinateMaps

/-! ### Bricks, coordinate permutations, and basic topology -/

/-- A closed `d`-dimensional axis-aligned brick
`[lower 0, upper 0] × ... × [lower (d-1), upper (d-1)]` with positive coordinate sidelengths. -/
@[ext]
structure Brick (d : ℕ) where
  /-- Lower coordinate endpoints of the brick. -/
  lower : Fin d → ℝ
  /-- Upper coordinate endpoints of the brick. -/
  upper : Fin d → ℝ
  /-- Every coordinate interval has strictly positive length. -/
  lower_lt_upper : ∀ k : Fin d, lower k < upper k

section BrickBasic

variable {d : ℕ}

namespace Brick

theorem lower_le_upper (B : Brick d) (k : Fin d) : B.lower k ≤ B.upper k :=
  (B.lower_lt_upper k).le

/-- Constructs the brick `[0, side 0] × ... × [0, side (d - 1)]` anchored at the origin. -/
def ofOrigin {d : ℕ} (side : Fin d → ℝ) (hside : ∀ k, 0 < side k) : Brick d := ⟨0, side, hside⟩
@[simp, grind =] theorem lower_ofOrigin (side : Fin d → ℝ) (hside : ∀ k, 0 < side k)
    (k : Fin d) : (ofOrigin side hside).lower k = 0 := rfl
@[simp, grind =] theorem upper_ofOrigin (side : Fin d → ℝ) (hside : ∀ k, 0 < side k)
    (k : Fin d) : (ofOrigin side hside).upper k = side k := rfl

/-- Constructs the cube `[x 0, x 0 + w] × ... × [x (d - 1), x (d - 1) + w]` of sidelength `w`. -/
def cube (d : ℕ) (x : Fin d → ℝ) (w : ℝ) (hw : 0 < w) : Brick d :=
  ⟨x, fun k ↦ x k + w, fun k ↦ lt_add_of_pos_right (x k) hw⟩
@[simp, grind =] theorem lower_cube (x : Fin d → ℝ) (w : ℝ) (hw : 0 < w) (k : Fin d) :
    (cube d x w hw).lower k = x k := rfl
@[simp, grind =] theorem upper_cube (x : Fin d → ℝ) (w : ℝ) (hw : 0 < w) (k : Fin d) :
    (cube d x w hw).upper k = x k + w := rfl

/-- Constructs the cube `[0, w]^d` anchored at the origin. -/
def originCube (d : ℕ) (w : ℝ) (hw : 0 < w) : Brick d := cube d 0 w hw
@[simp, grind =] theorem lower_originCube (w : ℝ) (hw : 0 < w) (k : Fin d) :
    (originCube d w hw).lower k = 0 := rfl
@[simp, grind =] theorem upper_originCube (w : ℝ) (hw : 0 < w) (k : Fin d) :
    (originCube d w hw).upper k = w := by simp [originCube]

end Brick

/-- Coordinate permutation isometry on `EuclideanSpace ℝ (Fin d)` sending coordinate `k` to
`σ k`. -/
noncomputable def permuteSpace {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toIsometryEquiv

theorem permuteSpace_def {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    permuteSpace σ = (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toIsometryEquiv := rfl
@[simp, grind =] theorem permuteSpace_apply (σ : Equiv.Perm (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin d) : permuteSpace σ x k = x (σ.symm k) := rfl
@[simp] theorem permuteSpace_symm (σ : Equiv.Perm (Fin d)) :
    (permuteSpace σ).symm = permuteSpace σ.symm := by
  ext x k; simp [permuteSpace_def, LinearIsometryEquiv.piLpCongrLeft_symm]
@[simp] theorem permuteSpace_refl :
    permuteSpace (Equiv.refl (Fin d)) = IsometryEquiv.refl (EuclideanSpace ℝ (Fin d)) := by
  ext x k; rfl

@[simp]
theorem volume_image_permuteSpace (σ : Equiv.Perm (Fin d)) (s : Set (EuclideanSpace ℝ (Fin d))) :
    MeasureTheory.volume (permuteSpace σ '' s) = MeasureTheory.volume s := by
  have himg : permuteSpace σ '' s = permuteSpace σ.symm ⁻¹' s := by
    ext y; refine ⟨?_, fun hy ↦ ⟨permuteSpace σ.symm y, hy, ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩
      simpa only [Set.mem_preimage, ← permuteSpace_symm, (permuteSpace σ).symm_apply_apply x]
        using hx
    · rw [← permuteSpace_symm]; exact (permuteSpace σ).apply_symm_apply y
  rw [himg]
  exact (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm).measurePreserving.measure_preimage_emb
    (permuteSpace σ.symm).toHomeomorph.measurableEmbedding s

@[simp]
theorem euclideanHausdorffMeasure_image_permuteSpace (σ : Equiv.Perm (Fin d)) (k : ℕ)
    (s : Set (EuclideanSpace ℝ (Fin d))) : μHE[k] (permuteSpace σ '' s) = μHE[k] s :=
  (permuteSpace σ).isometry.euclideanHausdorffMeasure_image s

namespace Brick

/-- Reindexes the coordinate intervals of a brick `B` by a permutation `σ` of `Fin d`. -/
def permuteAxes {d : ℕ} (σ : Equiv.Perm (Fin d)) (B : Brick d) : Brick d :=
  ⟨B.lower ∘ σ, B.upper ∘ σ, fun k ↦ B.lower_lt_upper (σ k)⟩
theorem permuteAxes_def (σ : Equiv.Perm (Fin d)) (B : Brick d) :
    B.permuteAxes σ = ⟨B.lower ∘ σ, B.upper ∘ σ, fun k ↦ B.lower_lt_upper (σ k)⟩ := rfl
@[simp, grind =] theorem lower_permuteAxes (σ : Equiv.Perm (Fin d)) (B : Brick d) (k : Fin d) :
    (B.permuteAxes σ).lower k = B.lower (σ k) := rfl
@[simp, grind =] theorem upper_permuteAxes (σ : Equiv.Perm (Fin d)) (B : Brick d) (k : Fin d) :
    (B.permuteAxes σ).upper k = B.upper (σ k) := rfl

/-- The closed subset of `EuclideanSpace ℝ (Fin d)` realized by the brick `B`. -/
def toSet (B : Brick d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k, B.lower k ≤ x k ∧ x k ≤ B.upper k}
theorem toSet_def (B : Brick d) : B.toSet = {x | ∀ k, B.lower k ≤ x k ∧ x k ≤ B.upper k} := rfl
@[simp, grind =] theorem mem_toSet (B : Brick d) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ B.toSet ↔ ∀ k, B.lower k ≤ x k ∧ x k ≤ B.upper k := Iff.rfl

/-- The open interior subset of `EuclideanSpace ℝ (Fin d)` realized by the brick `B`. -/
def openSet (B : Brick d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k, B.lower k < x k ∧ x k < B.upper k}
theorem openSet_def (B : Brick d) :
    B.openSet = {x | ∀ k, B.lower k < x k ∧ x k < B.upper k} := rfl
@[simp, grind =] theorem mem_openSet (B : Brick d) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ B.openSet ↔ ∀ k, B.lower k < x k ∧ x k < B.upper k := Iff.rfl
theorem openSet_subset_toSet (B : Brick d) : B.openSet ⊆ B.toSet :=
  fun _ hx k ↦ ⟨(hx k).1.le, (hx k).2.le⟩
theorem permuteSpace_image_toSet (σ : Equiv.Perm (Fin d)) (B : Brick d) :
    permuteSpace σ '' B.toSet = (B.permuteAxes σ.symm).toSet := by
  ext x; rw [Set.mem_image]
  refine ⟨by rintro ⟨y, hy, rfl⟩ k; simpa using hy (σ.symm k), fun hx ↦ ?_⟩
  refine ⟨permuteSpace σ.symm x, fun k ↦ by simpa using hx (σ k), ?_⟩
  rw [← permuteSpace_symm]; exact (permuteSpace σ).apply_symm_apply x
private theorem toSet_eq_preimage_homeomorph (B : Brick d) :
    B.toSet = PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ) ⁻¹'
      Set.univ.pi (fun k ↦ Set.Icc (B.lower k) (B.upper k)) := by
  ext x; simp [PiLp.homeomorph, Pi.le_def, forall_and]
private theorem openSet_eq_preimage_homeomorph (B : Brick d) :
    B.openSet = PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ) ⁻¹'
      Set.univ.pi (fun k ↦ Set.Ioo (B.lower k) (B.upper k)) := by
  ext x; simp [PiLp.homeomorph]
theorem isClosed_toSet (B : Brick d) : IsClosed B.toSet := by
  rw [B.toSet_eq_preimage_homeomorph]
  exact (isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage (PiLp.homeomorph _ _).continuous
theorem isCompact_toSet (B : Brick d) : IsCompact B.toSet := by
  rw [B.toSet_eq_preimage_homeomorph]
  exact (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)
theorem convex_toSet (B : Brick d) : Convex ℝ B.toSet := by
  have h : B.toSet = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toLinearMap ⁻¹'
      Set.univ.pi (fun k ↦ Set.Icc (B.lower k) (B.upper k)) := by
    ext x; simp [Pi.le_def, forall_and]
  rw [h]; exact (convex_pi fun k _ ↦ convex_Icc (B.lower k) (B.upper k)).linear_preimage _
theorem toSet_nonempty (B : Brick d) : B.toSet.Nonempty :=
  ⟨WithLp.toLp 2 B.lower, fun k ↦ ⟨le_rfl, (B.lower_lt_upper k).le⟩⟩
theorem openSet_nonempty (B : Brick d) : B.openSet.Nonempty :=
  ⟨WithLp.toLp 2 (fun k ↦ (B.lower k + B.upper k) / 2),
    fun k ↦ ⟨by linarith [B.lower_lt_upper k], by linarith [B.lower_lt_upper k]⟩⟩
theorem isOpen_openSet (B : Brick d) : IsOpen B.openSet := by
  rw [B.openSet_eq_preimage_homeomorph]
  exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
    (PiLp.homeomorph _ _).continuous
theorem measurableSet_toSet (B : Brick d) : MeasurableSet B.toSet := B.isClosed_toSet.measurableSet
theorem measurableSet_openSet (B : Brick d) : MeasurableSet B.openSet :=
  B.isOpen_openSet.measurableSet
@[simp] theorem interior_toSet_eq_openSet (B : Brick d) : interior B.toSet = B.openSet := by
  rw [B.toSet_eq_preimage_homeomorph, ← (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).preimage_interior,
    interior_pi_set Set.finite_univ, B.openSet_eq_preimage_homeomorph]
  simp only [interior_Icc]
@[simp] theorem closure_openSet_eq_toSet (B : Brick d) : closure B.openSet = B.toSet := by
  rw [B.openSet_eq_preimage_homeomorph,
    ← (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).preimage_closure,
    closure_pi_set, B.toSet_eq_preimage_homeomorph]
  congr 1; ext y; simp only [Set.mem_univ_pi, closure_Ioo (B.lower_lt_upper _).ne]
theorem closure_interior_toSet (B : Brick d) : closure (interior B.toSet) = B.toSet := by simp
theorem frontier_toSet_eq (B : Brick d) : frontier B.toSet = B.toSet \ B.openSet := by
  rw [frontier, B.isClosed_toSet.closure_eq, B.interior_toSet_eq_openSet]

theorem frontier_toSet_eq_iUnion (B : Brick d) :
    frontier B.toSet = ⋃ k : Fin d, B.toSet ∩ ({x | x k = B.lower k} ∪ {x | x k = B.upper k}) := by
  rw [B.frontier_toSet_eq]; ext x
  simp only [Set.mem_sdiff, mem_toSet, mem_openSet, Set.mem_iUnion, Set.mem_inter_iff,
    Set.mem_union, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hx, hnot⟩ ↦ ?_, ?_⟩
  · push Not at hnot; obtain ⟨k, hk⟩ := hnot
    rcases (hx k).1.eq_or_lt with hlo | hlo
    · exact ⟨k, hx, Or.inl hlo.symm⟩
    · exact ⟨k, hx, Or.inr (le_antisymm (hx k).2 (hk hlo))⟩
  · rintro ⟨k, hx, hEq | hEq⟩ <;> [exact ⟨hx, fun hopen ↦ (hopen k).1.ne' hEq⟩;
      exact ⟨hx, fun hopen ↦ (hopen k).2.ne hEq⟩]

theorem permuteSpace_image_frontier_toSet (σ : Equiv.Perm (Fin d)) (B : Brick d) :
    permuteSpace σ '' frontier B.toSet = frontier (B.permuteAxes σ.symm).toSet := by
  rw [← B.permuteSpace_image_toSet]; exact (permuteSpace σ).toHomeomorph.image_frontier B.toSet

/-- Two bricks have disjoint interiors if and only if they are separated along some coordinate
axis. -/
theorem disjoint_interior_iff_exists_coord_sep (B₁ B₂ : Brick d) :
    Disjoint (interior B₁.toSet) (interior B₂.toSet) ↔
      ∃ k : Fin d, B₁.upper k ≤ B₂.lower k ∨ B₂.upper k ≤ B₁.lower k := by
  simp only [interior_toSet_eq_openSet, Set.disjoint_left, mem_openSet]
  refine ⟨fun hdisj ↦ ?_, fun ⟨k, hk⟩ x hx₁ hx₂ ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2
      (fun k ↦ (max (B₁.lower k) (B₂.lower k) + min (B₁.upper k) (B₂.upper k)) / 2)
    have hx (k : Fin d) :
        x k = (max (B₁.lower k) (B₂.lower k) + min (B₁.upper k) (B₂.upper k)) / 2 := rfl
    have hlt (k : Fin d) : max (B₁.lower k) (B₂.lower k) < min (B₁.upper k) (B₂.upper k) := by
      simp only [max_lt_iff, lt_min_iff]
      exact ⟨⟨B₁.lower_lt_upper k, (hnot k).1⟩, ⟨(hnot k).2, B₂.lower_lt_upper k⟩⟩
    exact hdisj
      (fun k ↦ ⟨(le_max_left _ _).trans_lt (by linarith [hx k, hlt k]),
        (by linarith [hx k, hlt k] : x k < min _ _).trans_le (min_le_left _ _)⟩)
      (fun k ↦ ⟨(le_max_right _ _).trans_lt (by linarith [hx k, hlt k]),
        (by linarith [hx k, hlt k] : x k < min _ _).trans_le (min_le_right _ _)⟩)
  · rcases hk with hk | hk <;> linarith [(hx₁ k).1, (hx₁ k).2, (hx₂ k).1, (hx₂ k).2]

theorem disjoint_toSet_interior_of_disjoint_interior {B₁ B₂ : Brick d}
    (h : Disjoint (interior B₁.toSet) (interior B₂.toSet)) :
    Disjoint B₁.toSet (interior B₂.toSet) := by
  simpa [B₁.closure_interior_toSet] using h.closure_left isOpen_interior

end Brick

end BrickBasic

/-! ### Sorted sidelengths, width, height, cubes, volume, and eccentricity -/

section Sidelengths

variable {d : ℕ}

namespace Brick

/-- The `k`-th coordinate sidelength `upper k - lower k` of a brick `B`. -/
def sideLen (B : Brick d) (k : Fin d) : ℝ := B.upper k - B.lower k
theorem sideLen_def (B : Brick d) (k : Fin d) : B.sideLen k = B.upper k - B.lower k := rfl
theorem sideLen_pos (B : Brick d) (k : Fin d) : 0 < B.sideLen k := sub_pos.mpr (B.lower_lt_upper k)
theorem sideLen_nonneg (B : Brick d) (k : Fin d) : 0 ≤ B.sideLen k := (B.sideLen_pos k).le
@[simp, grind =] theorem sideLen_ofOrigin (side : Fin d → ℝ) (hside : ∀ k, 0 < side k)
    (k : Fin d) : (ofOrigin side hside).sideLen k = side k := by simp [sideLen_def]
@[simp, grind =] theorem sideLen_cube (x : Fin d → ℝ) (w : ℝ) (hw : 0 < w) (k : Fin d) :
    (cube d x w hw).sideLen k = w := by simp [sideLen_def]
@[simp, grind =] theorem sideLen_originCube (w : ℝ) (hw : 0 < w) (k : Fin d) :
    (originCube d w hw).sideLen k = w := by simp [sideLen_def]
@[simp, grind =] theorem sideLen_permuteAxes (σ : Equiv.Perm (Fin d)) (B : Brick d) (k : Fin d) :
    (B.permuteAxes σ).sideLen k = B.sideLen (σ k) := rfl

/-- The nondecreasingly sorted sidelengths `w₁(B) ≤ ... ≤ w_d(B)` of a brick `B`. -/
noncomputable def sortedSide (B : Brick d) : Fin d → ℝ := B.sideLen ∘ Tuple.sort B.sideLen
theorem sortedSide_def (B : Brick d) : B.sortedSide = B.sideLen ∘ Tuple.sort B.sideLen := rfl
theorem sortedSide_apply (B : Brick d) (i : Fin d) :
    B.sortedSide i = B.sideLen (Tuple.sort B.sideLen i) := rfl
theorem monotone_sortedSide (B : Brick d) : Monotone B.sortedSide := Tuple.monotone_sort B.sideLen
theorem sortedSide_pos (B : Brick d) (i : Fin d) : 0 < B.sortedSide i := B.sideLen_pos _
theorem sortedSide_nonneg (B : Brick d) (i : Fin d) : 0 ≤ B.sortedSide i := (B.sortedSide_pos i).le
theorem prod_sortedSide_eq_prod_sideLen (B : Brick d) :
    ∏ i : Fin d, B.sortedSide i = ∏ k : Fin d, B.sideLen k :=
  Fintype.prod_equiv (Tuple.sort B.sideLen) _ _ (fun _ ↦ rfl)

/-- If every coordinate sidelength of `B₁` is at most that of `B₂`, then
`B₁.sortedSide i ≤ B₂.sortedSide i`. -/
theorem sortedSide_mono {B₁ B₂ : Brick d} (h : ∀ k, B₁.sideLen k ≤ B₂.sideLen k) (i : Fin d) :
    B₁.sortedSide i ≤ B₂.sortedSide i := by
  classical
  have hcard_eq (B : Brick d) (c : ℝ) :
      (Finset.univ.filter fun j : Fin d ↦ B.sortedSide j ≤ c).card =
        (Finset.univ.filter fun k : Fin d ↦ B.sideLen k ≤ c).card :=
    Finset.card_bij (fun j _ ↦ Tuple.sort B.sideLen j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [sortedSide_apply] using (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ (Tuple.sort B.sideLen).injective h)
      (fun k hk ↦ ⟨(Tuple.sort B.sideLen).symm k, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa [sortedSide_apply] using (Finset.mem_filter.mp hk).2⟩,
        by simp⟩)
  rw [← Tuple.lt_card_le_iff_apply_le_of_monotone B₁.monotone_sortedSide, hcard_eq]
  have hcard₂ :
      (i : ℕ) < (Finset.univ.filter fun k : Fin d ↦ B₂.sideLen k ≤ B₂.sortedSide i).card := by
    rw [← hcard_eq]
    exact (Tuple.lt_card_le_iff_apply_le_of_monotone B₂.monotone_sortedSide
      (j := i) (a := B₂.sortedSide i)).mpr le_rfl
  refine hcard₂.trans_le (Finset.card_le_card (Finset.monotone_filter_right Finset.univ ?_))
  intro k _ hk; exact (h k).trans hk

@[simp, grind =] theorem sortedSide_permuteAxes (σ : Equiv.Perm (Fin d)) (B : Brick d) :
    (B.permuteAxes σ).sortedSide = B.sortedSide :=
  show (B.sideLen ∘ σ) ∘ Tuple.sort (B.sideLen ∘ σ) = B.sideLen ∘ Tuple.sort B.sideLen from
    Tuple.comp_perm_comp_sort_eq_comp_sort

/-- The width `w(B) = w₁(B)` of a brick `B`, i.e., its minimum sidelength (`0` when `d = 0`). -/
noncomputable def width (B : Brick d) : ℝ := if hd : 0 < d then B.sortedSide ⟨0, hd⟩ else 0
theorem width_def (B : Brick d) : B.width = if hd : 0 < d then B.sortedSide ⟨0, hd⟩ else 0 := rfl
theorem width_eq_sortedSide_zero (B : Brick d) (hd : 0 < d) :
    B.width = B.sortedSide ⟨0, hd⟩ := by simp [width_def, hd]
theorem width_pos (B : Brick d) (hd : 0 < d) : 0 < B.width :=
  (B.width_eq_sortedSide_zero hd).symm ▸ B.sortedSide_pos _
theorem width_nonneg (B : Brick d) : 0 ≤ B.width :=
  if hd : 0 < d then (B.width_pos hd).le else by simp [width_def, hd]
theorem width_le_sortedSide (B : Brick d) (hd : 0 < d) (i : Fin d) : B.width ≤ B.sortedSide i := by
  rw [B.width_eq_sortedSide_zero hd]; exact B.monotone_sortedSide (Fin.mk_le_mk.mpr (Nat.zero_le _))
theorem width_le_sideLen (B : Brick d) (k : Fin d) : B.width ≤ B.sideLen k := by
  have hi : B.sortedSide ((Tuple.sort B.sideLen).symm k) = B.sideLen k := by simp [sortedSide_apply]
  exact hi ▸ B.width_le_sortedSide (Fin.pos k) _
theorem exists_sideLen_eq_width (B : Brick d) (hd : 0 < d) : ∃ k : Fin d, B.sideLen k = B.width :=
  ⟨Tuple.sort B.sideLen ⟨0, hd⟩, (B.width_eq_sortedSide_zero hd).symm⟩
theorem le_width_iff (B : Brick d) (hd : 0 < d) {c : ℝ} :
    c ≤ B.width ↔ ∀ k : Fin d, c ≤ B.sideLen k :=
  ⟨fun hc k ↦ hc.trans (B.width_le_sideLen k),
    fun hk ↦ let ⟨k, hk_eq⟩ := B.exists_sideLen_eq_width hd; hk_eq ▸ hk k⟩
theorem width_mono {B₁ B₂ : Brick d} (h : ∀ k, B₁.sideLen k ≤ B₂.sideLen k) :
    B₁.width ≤ B₂.width := by
  by_cases hd : 0 < d
  · rw [B₁.width_eq_sortedSide_zero hd, B₂.width_eq_sortedSide_zero hd]
    exact sortedSide_mono h ⟨0, hd⟩
  · simp [width_def, hd]
@[simp, grind =] theorem width_permuteAxes (σ : Equiv.Perm (Fin d)) (B : Brick d) :
    (B.permuteAxes σ).width = B.width := by simp [width_def]
@[simp, grind =] theorem width_cube (hd : 0 < d) (x : Fin d → ℝ) (w : ℝ) (hw : 0 < w) :
    (cube d x w hw).width = w := by
  obtain ⟨k, hk⟩ := (cube d x w hw).exists_sideLen_eq_width hd; simpa using hk.symm
@[simp, grind =] theorem width_originCube (hd : 0 < d) (w : ℝ) (hw : 0 < w) :
    (originCube d w hw).width = w := width_cube hd 0 w hw

/-- The height `w_d(B)` of a brick `B`, i.e., its maximum sidelength (`0` when `d = 0`). -/
noncomputable def height (B : Brick d) : ℝ :=
  if hd : 0 < d then B.sortedSide ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ else 0
theorem height_def (B : Brick d) :
    B.height = if hd : 0 < d then B.sortedSide ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ else 0 := rfl
theorem height_eq_sortedSide (B : Brick d) (hd : 0 < d) :
    B.height = B.sortedSide ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by simp [height_def, hd]
theorem height_pos (B : Brick d) (hd : 0 < d) : 0 < B.height :=
  (B.height_eq_sortedSide hd).symm ▸ B.sortedSide_pos _
theorem height_nonneg (B : Brick d) : 0 ≤ B.height :=
  if hd : 0 < d then (B.height_pos hd).le else by simp [height_def, hd]
theorem sortedSide_le_height (B : Brick d) (i : Fin d) : B.sortedSide i ≤ B.height := by
  rw [B.height_eq_sortedSide (Fin.pos i)]; exact B.monotone_sortedSide (Nat.le_sub_one_of_lt i.isLt)
theorem sideLen_le_height (B : Brick d) (k : Fin d) : B.sideLen k ≤ B.height := by
  have hi : B.sortedSide ((Tuple.sort B.sideLen).symm k) = B.sideLen k := by simp [sortedSide_apply]
  exact hi ▸ B.sortedSide_le_height _
theorem exists_sideLen_eq_height (B : Brick d) (hd : 0 < d) : ∃ k : Fin d, B.sideLen k = B.height :=
  ⟨Tuple.sort B.sideLen ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩, (B.height_eq_sortedSide hd).symm⟩
theorem height_le_iff (B : Brick d) (hd : 0 < d) {c : ℝ} :
    B.height ≤ c ↔ ∀ k : Fin d, B.sideLen k ≤ c :=
  ⟨fun hc k ↦ (B.sideLen_le_height k).trans hc,
    fun hk ↦ let ⟨k, hk_eq⟩ := B.exists_sideLen_eq_height hd; hk_eq ▸ hk k⟩
theorem width_le_height (B : Brick d) : B.width ≤ B.height := by
  by_cases hd : 0 < d
  · exact (B.width_le_sortedSide hd ⟨0, hd⟩).trans (B.sortedSide_le_height ⟨0, hd⟩)
  · simp [width_def, height_def, hd]
theorem height_mono {B₁ B₂ : Brick d} (h : ∀ k, B₁.sideLen k ≤ B₂.sideLen k) :
    B₁.height ≤ B₂.height := by
  by_cases hd : 0 < d
  · rw [B₁.height_eq_sortedSide hd, B₂.height_eq_sortedSide hd]; exact sortedSide_mono h _
  · simp [height_def, hd]
@[simp, grind =] theorem height_permuteAxes (σ : Equiv.Perm (Fin d)) (B : Brick d) :
    (B.permuteAxes σ).height = B.height := by simp [height_def]
@[simp, grind =] theorem height_cube (hd : 0 < d) (x : Fin d → ℝ) (w : ℝ) (hw : 0 < w) :
    (cube d x w hw).height = w := by
  obtain ⟨k, hk⟩ := (cube d x w hw).exists_sideLen_eq_height hd; simpa using hk.symm

/-- A brick `B` is a cube if all of its sorted sidelengths are equal. -/
def IsCube (B : Brick d) : Prop := ∀ i j : Fin d, B.sortedSide i = B.sortedSide j
theorem isCube_def (B : Brick d) :
    B.IsCube = (∀ i j : Fin d, B.sortedSide i = B.sortedSide j) := rfl
theorem isCube_iff (B : Brick d) :
    B.IsCube ↔ ∀ i j : Fin d, B.sortedSide i = B.sortedSide j := Iff.rfl
theorem isCube_iff_sideLen_eq (B : Brick d) :
    B.IsCube ↔ ∀ i j : Fin d, B.sideLen i = B.sideLen j := by
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ h _ _⟩
  have hi : B.sideLen i = B.sortedSide ((Tuple.sort B.sideLen).symm i) := by simp [sortedSide_apply]
  have hj : B.sideLen j = B.sortedSide ((Tuple.sort B.sideLen).symm j) := by simp [sortedSide_apply]
  rw [hi, hj]; exact h _ _
theorem isCube_iff_forall_sideLen_eq_width (B : Brick d) (hd : 0 < d) :
    B.IsCube ↔ ∀ k : Fin d, B.sideLen k = B.width := by
  rw [B.isCube_iff_sideLen_eq]
  exact ⟨fun h k ↦ let ⟨k₀, hk₀⟩ := B.exists_sideLen_eq_width hd; (h k k₀).trans hk₀,
    fun h i j ↦ (h i).trans (h j).symm⟩
theorem isCube_iff_forall_sortedSide_eq_width (B : Brick d) (hd : 0 < d) :
    B.IsCube ↔ ∀ i : Fin d, B.sortedSide i = B.width := by
  rw [B.isCube_iff_forall_sideLen_eq_width hd]
  exact ⟨fun h i ↦ h _,
    fun h k ↦ by simpa [sortedSide_apply] using h ((Tuple.sort B.sideLen).symm k)⟩
theorem IsCube.sideLen_eq_width {B : Brick d} (h : B.IsCube) (k : Fin d) :
    B.sideLen k = B.width := (B.isCube_iff_forall_sideLen_eq_width (Fin.pos k)).mp h k
theorem IsCube.sortedSide_eq_width {B : Brick d} (h : B.IsCube) (i : Fin d) :
    B.sortedSide i = B.width := (B.isCube_iff_forall_sortedSide_eq_width (Fin.pos i)).mp h i
@[simp] theorem isCube_cube (x : Fin d → ℝ) (w : ℝ) (hw : 0 < w) : (cube d x w hw).IsCube := by
  rw [isCube_iff_sideLen_eq]; simp
@[simp] theorem isCube_originCube (w : ℝ) (hw : 0 < w) : (originCube d w hw).IsCube :=
  isCube_cube 0 w hw
@[simp, grind =] theorem isCube_permuteAxes_iff (σ : Equiv.Perm (Fin d)) (B : Brick d) :
    (B.permuteAxes σ).IsCube ↔ B.IsCube := by simp [isCube_def]

/-- The volume `w₁(B) ⋯ w_d(B)` of a brick `B`. -/
noncomputable def vol (B : Brick d) : ℝ := ∏ i : Fin d, B.sortedSide i
theorem vol_def (B : Brick d) : B.vol = ∏ i : Fin d, B.sortedSide i := rfl
theorem vol_eq_prod_sideLen (B : Brick d) : B.vol = ∏ k : Fin d, B.sideLen k :=
  B.prod_sortedSide_eq_prod_sideLen
theorem vol_pos (B : Brick d) : 0 < B.vol := Finset.prod_pos (fun i _ ↦ B.sortedSide_pos i)
theorem vol_nonneg (B : Brick d) : 0 ≤ B.vol := B.vol_pos.le
theorem vol_mono {B₁ B₂ : Brick d} (h : ∀ k, B₁.sideLen k ≤ B₂.sideLen k) : B₁.vol ≤ B₂.vol := by
  rw [B₁.vol_eq_prod_sideLen, B₂.vol_eq_prod_sideLen]
  exact Finset.prod_le_prod₀ (fun k _ ↦ B₁.sideLen_nonneg k) (fun k _ ↦ h k)
@[simp, grind =] theorem vol_permuteAxes (σ : Equiv.Perm (Fin d)) (B : Brick d) :
    (B.permuteAxes σ).vol = B.vol := by simp [vol_def]
@[simp, grind =] theorem vol_cube (x : Fin d → ℝ) (w : ℝ) (hw : 0 < w) :
    (cube d x w hw).vol = w ^ d := by simp [vol_eq_prod_sideLen]
@[simp, grind =] theorem vol_originCube (w : ℝ) (hw : 0 < w) : (originCube d w hw).vol = w ^ d :=
  vol_cube 0 w hw

/-- The Lebesgue measure of `B.toSet` in `EuclideanSpace ℝ (Fin d)` equals
`ENNReal.ofReal B.vol`. -/
theorem volume_toSet (B : Brick d) : MeasureTheory.volume B.toSet = ENNReal.ofReal B.vol := by
  have hpre : B.toSet = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.Icc B.lower B.upper := by
    ext x; simp [mem_toSet, Set.mem_Icc, Pi.le_def, forall_and]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi, B.vol_eq_prod_sideLen,
    ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ B.sideLen_nonneg k)]; rfl

/-- The Lebesgue measure of `B.openSet` in `EuclideanSpace ℝ (Fin d)` equals
`ENNReal.ofReal B.vol`. -/
theorem volume_openSet (B : Brick d) : MeasureTheory.volume B.openSet = ENNReal.ofReal B.vol := by
  have hpre : B.openSet = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
      Set.univ.pi (fun k ↦ Set.Ioo (B.lower k) (B.upper k)) := by ext x; simp [mem_openSet]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
    Real.volume_pi_Ioo, B.vol_eq_prod_sideLen,
    ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ B.sideLen_nonneg k)]; rfl

/-- The boundary `frontier B.toSet` of any brick has Lebesgue measure zero. -/
theorem volume_frontier_toSet (B : Brick d) : MeasureTheory.volume (frontier B.toSet) = 0 := by
  rw [B.frontier_toSet_eq, measure_sdiff B.openSet_subset_toSet
    B.measurableSet_openSet.nullMeasurableSet
    (by rw [B.volume_openSet]; exact ENNReal.ofReal_ne_top),
    B.volume_toSet, B.volume_openSet, tsub_self]

theorem IsCube.vol_eq_width_pow {B : Brick d} (h : B.IsCube) : B.vol = B.width ^ d := by
  rw [B.vol_eq_prod_sideLen]; simp [h.sideLen_eq_width]
theorem width_pow_le_vol (B : Brick d) : B.width ^ d ≤ B.vol := by
  rw [B.vol_eq_prod_sideLen, show B.width ^ d = ∏ _ : Fin d, B.width by simp]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ B.width_nonneg) (fun k _ ↦ B.width_le_sideLen k)

/-- The eccentricity `vol(B) / w(B) ^ d` of a brick `B`. -/
noncomputable def ecc (B : Brick d) : ℝ := B.vol / B.width ^ d
theorem ecc_def (B : Brick d) : B.ecc = B.vol / B.width ^ d := rfl
theorem one_le_ecc (B : Brick d) (hd : 0 < d) : 1 ≤ B.ecc := by
  rw [ecc_def, one_le_div (pow_pos (B.width_pos hd) d)]; exact B.width_pow_le_vol

/-- A brick has eccentricity `1` if and only if it is a cube (when `0 < d`). -/
theorem ecc_eq_one_iff_isCube (B : Brick d) (hd : 0 < d) : B.ecc = 1 ↔ B.IsCube := by
  rw [ecc_def, div_eq_one_iff_eq (pow_pos (B.width_pos hd) d).ne']
  refine ⟨fun hvol ↦ ?_, fun hcube ↦ hcube.vol_eq_width_pow⟩
  rw [B.isCube_iff_forall_sortedSide_eq_width hd]
  by_contra hnot; push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot
  have hprod_lt : B.width ^ d < B.vol := by
    rw [B.vol_def, show B.width ^ d = ∏ _ : Fin d, B.width by simp]
    exact Finset.prod_lt_prod₀ (fun _ _ ↦ B.width_pos hd) (fun i _ ↦ B.width_le_sortedSide hd i)
      ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (B.width_le_sortedSide hd i₀) hi₀.symm⟩
  linarith

theorem IsCube.ecc_eq_one {B : Brick d} (h : B.IsCube) (hd : 0 < d) : B.ecc = 1 :=
  (B.ecc_eq_one_iff_isCube hd).mpr h
@[simp, grind =] theorem ecc_permuteAxes (σ : Equiv.Perm (Fin d)) (B : Brick d) :
    (B.permuteAxes σ).ecc = B.ecc := by simp [ecc_def]
@[simp, grind =] theorem ecc_cube (hd : 0 < d) (x : Fin d → ℝ) (w : ℝ) (hw : 0 < w) :
    (cube d x w hw).ecc = 1 := (isCube_cube x w hw).ecc_eq_one hd

end Brick

end Sidelengths

end Papers.arxiv_2204_06038
