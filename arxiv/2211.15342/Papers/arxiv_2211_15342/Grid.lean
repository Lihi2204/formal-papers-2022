module

/- Source paper attribution (adapted work):
Title: Normal-sized hypercuboids in a given hypercube
Authors: Takashi Hirotsu
Source: arXiv:2211.15342 (v1), https://arxiv.org/abs/2211.15342
Copyright: Copyright (c) 2022 Takashi Hirotsu
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Normed.Affine.MazurUlam
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Euclidean Hypercubes, Hypercuboids, and Grid Subdivisions

Euclidean geometry and Lebesgue volume theory of $n$-dimensional hypercubes, hypercuboids, and
uniform $m$-grid subdivisions in `EuclideanSpace ℝ (Fin n)`:

* **Boxes, hypercubes, and hypercuboids**: `axisBox`, `scaledCube`, `unitCube`, `IsHypercuboid`,
  `IsHypercubeOfEdge`, and `IsHypercube` under rigid motions `≃ᵢ`.
* **Lebesgue volume and `edgeLength`**: product volume formulas, isometric volume invariance via
  Mazur--Ulam, edge-length uniqueness ($n \ge 1$), and `edgeLength` ($\mathrm{vol}(H)^{1/n}$).
* **Grid symmetry and frame independence**: signed-permutation classification of automorphisms of
  $[0, a]^n$ ($a > 0$) and frame-independent `gridHypercuboids` and `gridHypercubes`.
* **Mean volume ratios and unit-cube reduction**: `hypercuboidMeanVolumeRatio`,
  `normalHypercuboidRatio`, `IsNormalSizedHypercuboid`, `IsNormalSizedHypercuboidIn`,
  `hypercubeMeanVolumeRatio`, `normalHypercubeRatio`, `IsNormalSizedHypercubeIn`, scale/frame
  invariance reducing to $[0, 1]^n$, and exact finite-sum formulas for $q_n(m)$ and $r_n(m)$.

## Main declarations

* `Papers.arxiv_2211_15342.axisBox`, `Papers.arxiv_2211_15342.scaledCube`,
  `Papers.arxiv_2211_15342.unitCube`, `Papers.arxiv_2211_15342.IsHypercuboid`,
  `Papers.arxiv_2211_15342.IsHypercubeOfEdge`, `Papers.arxiv_2211_15342.IsHypercube`,
  `Papers.arxiv_2211_15342.edgeLength`.
* `Papers.arxiv_2211_15342.volume_real_axisBox`,
  `Papers.arxiv_2211_15342.volume_real_scaledCube`,
  `Papers.arxiv_2211_15342.volume_real_unitCube`,
  `Papers.arxiv_2211_15342.volume_image_isometryEquiv`,
  `Papers.arxiv_2211_15342.volume_real_image_isometryEquiv`,
  `Papers.arxiv_2211_15342.IsHypercubeOfEdge.edgeLength_eq`.
* `Papers.arxiv_2211_15342.gridBoxParam`, `Papers.arxiv_2211_15342.cubeBoxParam`,
  `Papers.arxiv_2211_15342.scaledGridBox`,
  `Papers.arxiv_2211_15342.exists_signedPerm_of_image_scaledCube_eq`,
  `Papers.arxiv_2211_15342.gridHypercuboids`, `Papers.arxiv_2211_15342.gridHypercubes`,
  `Papers.arxiv_2211_15342.gridHypercuboids_eq_of_isHypercubeOfEdge`,
  `Papers.arxiv_2211_15342.gridHypercubes_eq_of_isHypercubeOfEdge`.
* `Papers.arxiv_2211_15342.hypercuboidMeanVolumeRatio`,
  `Papers.arxiv_2211_15342.normalHypercuboidRatio`,
  `Papers.arxiv_2211_15342.IsNormalSizedHypercuboid`,
  `Papers.arxiv_2211_15342.IsNormalSizedHypercuboidIn`,
  `Papers.arxiv_2211_15342.IsNormalSizedHypercuboid.volume_real_eq_of_isHypercubeOfEdge`,
  `Papers.arxiv_2211_15342.hypercubeMeanVolumeRatio`,
  `Papers.arxiv_2211_15342.normalHypercubeRatio`,
  `Papers.arxiv_2211_15342.IsNormalSizedHypercubeIn`,
  `Papers.arxiv_2211_15342.IsNormalSizedHypercubeIn.volume_real_eq_of_isHypercubeOfEdge`.
* `Papers.arxiv_2211_15342.card_gridHypercuboids`,
  `Papers.arxiv_2211_15342.card_gridHypercuboids_eq`,
  `Papers.arxiv_2211_15342.hypercuboidMeanVolumeRatio_eq_unitCube`,
  `Papers.arxiv_2211_15342.normalHypercuboidRatio_eq_unitCube`,
  `Papers.arxiv_2211_15342.hypercuboidMeanVolumeRatio_unitCube_sum_eq`,
  `Papers.arxiv_2211_15342.hypercuboidMeanVolumeRatio_unitCube_eq`,
  `Papers.arxiv_2211_15342.card_gridHypercubes`,
  `Papers.arxiv_2211_15342.card_gridHypercubes_eq_sum_pow`,
  `Papers.arxiv_2211_15342.hypercubeMeanVolumeRatio_eq_unitCube`,
  `Papers.arxiv_2211_15342.normalHypercubeRatio_eq_unitCube`,
  `Papers.arxiv_2211_15342.hypercubeMeanVolumeRatio_unitCube_eq`,
  `Papers.arxiv_2211_15342.hypercubeMeanVolumeRatio_unitCube_eq_div_sum_pow`.

## Source correspondence

* `main.tex` (`arXiv:2211.15342v1`):
  - Definition  (lines 43--50): `IsHypercubeOfEdge`, `IsHypercube`, `IsHypercuboid`,
    `edgeLength`, `gridHypercuboids`, `gridHypercubes`, `hypercuboidMeanVolumeRatio`,
    `normalHypercuboidRatio`, `IsNormalSizedHypercuboid`, `IsNormalSizedHypercuboidIn`,
    `IsNormalSizedHypercuboid.volume_real_eq_of_isHypercubeOfEdge`,
    `hypercubeMeanVolumeRatio`, `normalHypercubeRatio`, `IsNormalSizedHypercubeIn`,
    `IsNormalSizedHypercubeIn.volume_real_eq_of_isHypercubeOfEdge`.
  - Unit-cube reduction and finite sums in  (lines 56--60) and
    (lines 70--72): `hypercuboidMeanVolumeRatio_eq_unitCube`, `normalHypercuboidRatio_eq_unitCube`,
    `card_gridHypercuboids`, `hypercuboidMeanVolumeRatio_unitCube_sum_eq`,
    `hypercuboidMeanVolumeRatio_unitCube_eq`, `hypercubeMeanVolumeRatio_eq_unitCube`,
    `normalHypercubeRatio_eq_unitCube`, `card_gridHypercubes`,
    `hypercubeMeanVolumeRatio_unitCube_eq`, `hypercubeMeanVolumeRatio_unitCube_eq_div_sum_pow`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_15342

open Filter MeasureTheory Set WithLp
open scoped ENNReal

/-! ### Axis-aligned boxes, hypercubes, and hypercuboids -/

/-- The closed axis-aligned box $\prod_{i=1}^n [u_i, v_i]$ in `EuclideanSpace ℝ (Fin n)`. -/
def axisBox {n : ℕ} (u v : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, u i ≤ x i ∧ x i ≤ v i}
/-- Definitional unfolding of `axisBox`. -/
theorem axisBox_def {n : ℕ} (u v : Fin n → ℝ) :
    axisBox u v = {x | ∀ i, u i ≤ x i ∧ x i ≤ v i} := rfl
@[simp, grind =]
theorem mem_axisBox {n : ℕ} {u v : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ axisBox u v ↔ ∀ i, u i ≤ x i ∧ x i ≤ v i := Iff.rfl

private lemma axisBox_eq_preimage_Icc {n : ℕ} (u v : Fin n → ℝ) :
    axisBox u v = (ofLp (p := 2) (V := Fin n → ℝ)) ⁻¹' Set.Icc u v := by
  ext x; simp [Set.mem_Icc, Pi.le_def, forall_and]

private lemma eq_of_axisBox_eq {n : ℕ} {u₁ v₁ u₂ v₂ : Fin n → ℝ}
    (huv : ∀ i, u₁ i ≤ v₁ i) (heq : axisBox u₁ v₁ = axisBox u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hu₁ : toLp 2 u₁ ∈ axisBox u₂ v₂ := heq ▸ fun i ↦ ⟨le_rfl, huv i⟩
  have hv₁ : toLp 2 v₁ ∈ axisBox u₂ v₂ := heq ▸ fun i ↦ ⟨huv i, le_rfl⟩
  have huv₂ : ∀ i, u₂ i ≤ v₂ i := fun i ↦ (hu₁ i).1.trans (hu₁ i).2
  have hu₂ : toLp 2 u₂ ∈ axisBox u₁ v₁ := heq.symm ▸ fun i ↦ ⟨le_rfl, huv₂ i⟩
  have hv₂ : toLp 2 v₂ ∈ axisBox u₁ v₁ := heq.symm ▸ fun i ↦ ⟨huv₂ i, le_rfl⟩
  exact ⟨funext fun i ↦ le_antisymm (hu₂ i).1 (hu₁ i).1,
    funext fun i ↦ le_antisymm (hv₁ i).2 (hv₂ i).2⟩

/-- The standard closed hypercube $[0, a]^n$ in `EuclideanSpace ℝ (Fin n)`. -/
def scaledCube (n : ℕ) (a : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := axisBox 0 (fun _ ↦ a)
/-- Definitional unfolding of `scaledCube`. -/
theorem scaledCube_def (n : ℕ) (a : ℝ) : scaledCube n a = axisBox 0 (fun _ ↦ a) := rfl
@[simp, grind =]
theorem mem_scaledCube {n : ℕ} {a : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ scaledCube n a ↔ ∀ i, 0 ≤ x i ∧ x i ≤ a := by simp [scaledCube]

/-- The standard unit hypercube $[0, 1]^n$ in `EuclideanSpace ℝ (Fin n)`. -/
def unitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := scaledCube n 1
/-- Definitional unfolding of `unitCube`. -/
theorem unitCube_def (n : ℕ) : unitCube n = scaledCube n 1 := rfl
/-- The standard unit hypercube equals `scaledCube n 1`. -/
theorem unitCube_eq_scaledCube_one (n : ℕ) : unitCube n = scaledCube n 1 := rfl
@[simp, grind =]
theorem mem_unitCube {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitCube n ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by simp [unitCube]

private lemma image_refl_eq {α : Type*} [PseudoEMetricSpace α] (s : Set α) :
    (IsometryEquiv.refl α : α → α) '' s = s := by
  ext x; exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- A subset of `EuclideanSpace ℝ (Fin n)` is a closed $n$-dimensional hypercuboid if it is the
isometric image of a non-degenerate axis-aligned box ($u_i < v_i$). -/
def IsHypercuboid {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (u v : Fin n → ℝ) (φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)),
    (∀ i, u i < v i) ∧ B = φ '' axisBox u v
/-- Definitional unfolding of `IsHypercuboid`. -/
theorem isHypercuboid_def {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n))) :
    IsHypercuboid B =
      ∃ (u v : Fin n → ℝ) (φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)),
        (∀ i, u i < v i) ∧ B = φ '' axisBox u v := rfl
@[simp, grind =]
theorem isHypercuboid_iff {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))} :
    IsHypercuboid B ↔
      ∃ (u v : Fin n → ℝ) (φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)),
        (∀ i, u i < v i) ∧ B = φ '' axisBox u v := Iff.rfl

/-- A subset of `EuclideanSpace ℝ (Fin n)` is a closed hypercube of edge length $a$ if $a > 0$ and
it is the isometric image of $[0, a]^n$. -/
def IsHypercubeOfEdge {n : ℕ} (a : ℝ) (H : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  0 < a ∧ ∃ φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n), H = φ '' scaledCube n a
/-- Definitional unfolding of `IsHypercubeOfEdge`. -/
theorem isHypercubeOfEdge_def {n : ℕ} (a : ℝ) (H : Set (EuclideanSpace ℝ (Fin n))) :
    IsHypercubeOfEdge a H =
      (0 < a ∧ ∃ φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n),
        H = φ '' scaledCube n a) := rfl
@[simp, grind =]
theorem isHypercubeOfEdge_iff {n : ℕ} {a : ℝ} {H : Set (EuclideanSpace ℝ (Fin n))} :
    IsHypercubeOfEdge a H ↔
      0 < a ∧ ∃ φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n),
        H = φ '' scaledCube n a := Iff.rfl

/-- A subset of `EuclideanSpace ℝ (Fin n)` is a closed hypercube if it has some positive edge. -/
def IsHypercube {n : ℕ} (H : Set (EuclideanSpace ℝ (Fin n))) : Prop := ∃ a, IsHypercubeOfEdge a H
/-- Definitional unfolding of `IsHypercube`. -/
theorem isHypercube_def {n : ℕ} (H : Set (EuclideanSpace ℝ (Fin n))) :
    IsHypercube H = ∃ a, IsHypercubeOfEdge a H := rfl
@[simp, grind =]
theorem isHypercube_iff {n : ℕ} {H : Set (EuclideanSpace ℝ (Fin n))} :
    IsHypercube H ↔ ∃ a, IsHypercubeOfEdge a H := Iff.rfl

/-- Every hypercube of edge length $a$ has $a > 0$. -/
theorem IsHypercubeOfEdge.pos {n : ℕ} {a : ℝ} {H : Set (EuclideanSpace ℝ (Fin n))}
    (hH : IsHypercubeOfEdge a H) : 0 < a := hH.1

/-- Every hypercube of edge length $a$ is a hypercube. -/
theorem IsHypercubeOfEdge.isHypercube {n : ℕ} {a : ℝ} {H : Set (EuclideanSpace ℝ (Fin n))}
    (hH : IsHypercubeOfEdge a H) : IsHypercube H := ⟨a, hH⟩

/-- Every hypercube of edge length $a$ is a hypercuboid. -/
theorem IsHypercubeOfEdge.isHypercuboid {n : ℕ} {a : ℝ} {H : Set (EuclideanSpace ℝ (Fin n))}
    (hH : IsHypercubeOfEdge a H) : IsHypercuboid H :=
  let ⟨ha, φ, hφ⟩ := hH; ⟨0, fun _ ↦ a, φ, fun _ ↦ ha, hφ⟩

/-- Every hypercube is a hypercuboid. -/
theorem IsHypercube.isHypercuboid {n : ℕ} {H : Set (EuclideanSpace ℝ (Fin n))}
    (hH : IsHypercube H) : IsHypercuboid H := let ⟨_, ha⟩ := hH; ha.isHypercuboid

/-- For $a > 0$, `scaledCube n a` is a hypercube of edge length $a$. -/
theorem isHypercubeOfEdge_scaledCube {n : ℕ} {a : ℝ} (ha : 0 < a) :
    IsHypercubeOfEdge a (scaledCube n a) := ⟨ha, IsometryEquiv.refl _, (image_refl_eq _).symm⟩

/-- For $a > 0$, `scaledCube n a` is a hypercube. -/
theorem isHypercube_scaledCube {n : ℕ} {a : ℝ} (ha : 0 < a) : IsHypercube (scaledCube n a) :=
  ⟨a, isHypercubeOfEdge_scaledCube ha⟩

/-- The unit hypercube $[0, 1]^n$ is a hypercube of edge length $1$. -/
theorem isHypercubeOfEdge_unitCube (n : ℕ) : IsHypercubeOfEdge 1 (unitCube n) :=
  isHypercubeOfEdge_scaledCube zero_lt_one

/-- The unit hypercube $[0, 1]^n$ is a hypercube. -/
theorem isHypercube_unitCube (n : ℕ) : IsHypercube (unitCube n) := ⟨1, isHypercubeOfEdge_unitCube n⟩

/-- Any non-degenerate axis-aligned box ($u_i < v_i$ for all $i$) is a hypercuboid. -/
theorem isHypercuboid_axisBox {n : ℕ} {u v : Fin n → ℝ} (huv : ∀ i, u i < v i) :
    IsHypercuboid (axisBox u v) := ⟨u, v, IsometryEquiv.refl _, huv, (image_refl_eq _).symm⟩

/-- Images of hypercuboids under Euclidean isometries are hypercuboids. -/
theorem IsHypercuboid.image_isometryEquiv {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsHypercuboid B) (ψ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) :
    IsHypercuboid (ψ '' B) := by
  obtain ⟨u, v, φ, huv, rfl⟩ := hB; exact ⟨u, v, φ.trans ψ, huv, by rw [← Set.image_comp]; rfl⟩

/-- Images of hypercubes of edge length $a$ under Euclidean isometries have edge length $a$. -/
theorem IsHypercubeOfEdge.image_isometryEquiv {n : ℕ} {a : ℝ} {H : Set (EuclideanSpace ℝ (Fin n))}
    (hH : IsHypercubeOfEdge a H) (ψ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) :
    IsHypercubeOfEdge a (ψ '' H) := by
  obtain ⟨ha, φ, rfl⟩ := hH; exact ⟨ha, φ.trans ψ, by rw [← Set.image_comp]; rfl⟩

/-- Images of hypercubes under Euclidean isometries are hypercubes. -/
theorem IsHypercube.image_isometryEquiv {n : ℕ} {H : Set (EuclideanSpace ℝ (Fin n))}
    (hH : IsHypercube H) (ψ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) :
    IsHypercube (ψ '' H) := let ⟨a, ha⟩ := hH; ⟨a, ha.image_isometryEquiv ψ⟩

/-! ### Lebesgue volume and intrinsic edge length -/

/-- The Lebesgue `volume` of `axisBox u v` equals $\prod_i \mathrm{ofReal}(v_i - u_i)$. -/
theorem volume_axisBox {n : ℕ} (u v : Fin n → ℝ) :
    volume (axisBox u v) = ∏ i, ENNReal.ofReal (v i - u i) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  rw [axisBox_eq_preimage_Icc, ← MeasurableEquiv.coe_toLp_symm,
    ← MeasurableEquiv.map_apply, hmp.map_eq, Real.volume_Icc_pi]

/-- When $u_i \le v_i$ for all $i$, `volume.real (axisBox u v)` is $\prod_{i=1}^n (v_i - u_i)$. -/
theorem volume_real_axisBox {n : ℕ} {u v : Fin n → ℝ} (huv : ∀ i, u i ≤ v i) :
    volume.real (axisBox u v) = ∏ i, (v i - u i) := by
  rw [measureReal_def, volume_axisBox, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (sub_nonneg.2 (huv i))

/-- For $a \ge 0$, the real-valued Lebesgue volume of $[0, a]^n$ is $a^n$. -/
theorem volume_real_scaledCube {n : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    volume.real (scaledCube n a) = a ^ n := by
  have hle : ∀ i : Fin n, (0 : Fin n → ℝ) i ≤ a := fun _ ↦ ha
  rw [scaledCube_def, volume_real_axisBox hle]; simp

/-- The real-valued Lebesgue volume of the unit hypercube $[0, 1]^n$ is $1$. -/
@[simp]
theorem volume_real_unitCube (n : ℕ) : volume.real (unitCube n) = 1 := by
  rw [unitCube_def, volume_real_scaledCube zero_le_one, one_pow]

/-- Every isometric bijection of `EuclideanSpace ℝ (Fin n)` preserves Lebesgue measure. -/
theorem measurePreserving_isometryEquiv {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving φ volume volume := by
  simpa [IsometryEquiv.coeFn_toRealAffineIsometryEquiv] using
    φ.toRealAffineIsometryEquiv.measurePreserving

/-- Every isometric bijection of `EuclideanSpace ℝ (Fin n)` preserves `volume` on subsets. -/
theorem volume_image_isometryEquiv {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (s : Set (EuclideanSpace ℝ (Fin n))) : volume (φ '' s) = volume s := by
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    φ.symm.toHomeomorph.toMeasurableEquiv
  have hpre : φ '' s = e ⁻¹' s := by
    ext y; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa [e] using hx,
      fun hy ↦ ⟨φ.symm y, hy, φ.apply_symm_apply y⟩⟩
  rw [hpre, ← e.map_apply]
  change (Measure.map φ.symm volume) s = volume s
  rw [(measurePreserving_isometryEquiv φ.symm).map_eq]

/-- Every isometric bijection of `EuclideanSpace ℝ (Fin n)` preserves `volume.real` on subsets. -/
theorem volume_real_image_isometryEquiv {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (s : Set (EuclideanSpace ℝ (Fin n))) : volume.real (φ '' s) = volume.real s := by
  simp only [measureReal_def, volume_image_isometryEquiv]

/-- Every hypercube of edge length $a$ in $\mathbb{R}^n$ has real-valued Lebesgue volume $a^n$. -/
theorem IsHypercubeOfEdge.volume_real_eq {n : ℕ} {a : ℝ} {H : Set (EuclideanSpace ℝ (Fin n))}
    (hH : IsHypercubeOfEdge a H) : volume.real H = a ^ n := by
  obtain ⟨ha, φ, rfl⟩ := hH; rw [volume_real_image_isometryEquiv, volume_real_scaledCube ha.le]

/-- Every hypercube in $\mathbb{R}^n$ has strictly positive real-valued Lebesgue volume. -/
theorem IsHypercube.volume_real_pos {n : ℕ} {H : Set (EuclideanSpace ℝ (Fin n))}
    (hH : IsHypercube H) : 0 < volume.real H := by
  obtain ⟨a, ha⟩ := hH; rw [ha.volume_real_eq]; exact pow_pos ha.1 n

/-- Every hypercuboid in $\mathbb{R}^n$ has strictly positive real-valued Lebesgue volume. -/
theorem IsHypercuboid.volume_real_pos {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsHypercuboid B) : 0 < volume.real B := by
  obtain ⟨u, v, φ, huv, rfl⟩ := hB
  rw [volume_real_image_isometryEquiv, volume_real_axisBox fun i ↦ (huv i).le]
  exact Finset.prod_pos fun i _ ↦ sub_pos.2 (huv i)

/-- For $n \ge 1$, the edge length of an $n$-dimensional hypercube is uniquely determined. -/
theorem IsHypercubeOfEdge.eq_of_one_le {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    {H : Set (EuclideanSpace ℝ (Fin n))} (ha : IsHypercubeOfEdge a H)
    (hb : IsHypercubeOfEdge b H) : a = b :=
  (pow_left_inj₀ ha.1.le hb.1.le (by omega)).1 (ha.volume_real_eq.symm.trans hb.volume_real_eq)

/-- The intrinsic edge length $\mathrm{vol}(H)^{1/n}$ of a subset $H \subset \mathbb{R}^n$. -/
noncomputable def edgeLength {n : ℕ} (H : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (volume.real H) ^ (1 / (n : ℝ))
/-- Definitional unfolding of `edgeLength`. -/
theorem edgeLength_def {n : ℕ} (H : Set (EuclideanSpace ℝ (Fin n))) :
    edgeLength H = (volume.real H) ^ (1 / (n : ℝ)) := rfl

/-- For $n \ge 1$, the intrinsic `edgeLength` of a hypercube of edge length $a$ equals $a$. -/
theorem IsHypercubeOfEdge.edgeLength_eq {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    {H : Set (EuclideanSpace ℝ (Fin n))} (hH : IsHypercubeOfEdge a H) : edgeLength H = a := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [edgeLength_def, hH.volume_real_eq, ← Real.rpow_natCast a n,
    ← Real.rpow_mul hH.1.le, mul_one_div_cancel hn0, Real.rpow_one]

/-- For $n \ge 1$ and $a > 0$, the intrinsic `edgeLength` of $[0, a]^n$ is $a$. -/
theorem edgeLength_scaledCube {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) :
    edgeLength (scaledCube n a) = a := (isHypercubeOfEdge_scaledCube ha).edgeLength_eq hn

/-- For $n \ge 1$, the intrinsic `edgeLength` of $[0, 1]^n$ is $1$. -/
theorem edgeLength_unitCube {n : ℕ} (hn : 1 ≤ n) : edgeLength (unitCube n) = 1 :=
  (isHypercubeOfEdge_unitCube n).edgeLength_eq hn

/-- For $n \ge 1$, every hypercube in $\mathbb{R}^n$ has strictly positive `edgeLength`. -/
theorem IsHypercube.edgeLength_pos {n : ℕ} (hn : 1 ≤ n) {H : Set (EuclideanSpace ℝ (Fin n))}
    (hH : IsHypercube H) : 0 < edgeLength H := by
  obtain ⟨a, ha⟩ := hH; rw [ha.edgeLength_eq hn]; exact ha.1

/-- For $n \ge 1$, the real-valued Lebesgue volume of a hypercube equals `edgeLength H ^ n`. -/
theorem IsHypercube.volume_real_eq_edgeLength_pow {n : ℕ} (hn : 1 ≤ n)
    {H : Set (EuclideanSpace ℝ (Fin n))} (hH : IsHypercube H) :
    volume.real H = edgeLength H ^ n := by
  obtain ⟨a, ha⟩ := hH; rw [ha.volume_real_eq, ha.edgeLength_eq hn]

/-! ### Signed-permutation symmetries of `[0, a]^n` and canonical grid subdivisions -/

/-- The finite parameter set of grid sub-hypercuboid index pairs `(k, j)` in dimension `n` at
grid subdivision `m`, with $1 \le j_i$ and $k_i + j_i \le m$ for all $i$. -/
def gridBoxParam (n m : ℕ) : Finset ((Fin n → ℕ) × (Fin n → ℕ)) :=
  ((Fintype.piFinset fun _ : Fin n ↦ Finset.Iio m) ×ˢ
    (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 m)).filter fun p ↦ ∀ i, p.1 i + p.2 i ≤ m
/-- Definitional unfolding of `gridBoxParam`. -/
theorem gridBoxParam_def (n m : ℕ) :
    gridBoxParam n m =
      ((Fintype.piFinset fun _ : Fin n ↦ Finset.Iio m) ×ˢ
        (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 m)).filter
        fun p ↦ ∀ i, p.1 i + p.2 i ≤ m := rfl
@[simp, grind =]
theorem mem_gridBoxParam {n m : ℕ} {p : (Fin n → ℕ) × (Fin n → ℕ)} :
    p ∈ gridBoxParam n m ↔ ∀ i, 1 ≤ p.2 i ∧ p.1 i + p.2 i ≤ m := by
  simp only [gridBoxParam, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_Iio, Finset.mem_Icc]
  refine ⟨fun ⟨⟨_, hj⟩, hsum⟩ i ↦ ⟨(hj i).1, hsum i⟩, fun h ↦ ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩⟩
  · have := (h i).1; have := (h i).2; omega
  · exact ⟨(h i).1, by have := (h i).2; omega⟩
  · exact fun i ↦ (h i).2

/-- The finite parameter set of grid sub-hypercube index pairs `(k, j)` in dimension `n` at grid
subdivision `m`, with $1 \le j \le m$ and $k_i + j \le m$ for all $i$. -/
def cubeBoxParam (n m : ℕ) : Finset ((Fin n → ℕ) × ℕ) :=
  ((Fintype.piFinset fun _ : Fin n ↦ Finset.Iio m) ×ˢ Finset.Icc 1 m).filter
    fun p ↦ ∀ i, p.1 i + p.2 ≤ m
/-- Definitional unfolding of `cubeBoxParam`. -/
theorem cubeBoxParam_def (n m : ℕ) :
    cubeBoxParam n m =
      ((Fintype.piFinset fun _ : Fin n ↦ Finset.Iio m) ×ˢ Finset.Icc 1 m).filter
        fun p ↦ ∀ i, p.1 i + p.2 ≤ m := rfl
@[simp, grind =]
theorem mem_cubeBoxParam {n m : ℕ} {p : (Fin n → ℕ) × ℕ} :
    p ∈ cubeBoxParam n m ↔ 1 ≤ p.2 ∧ p.2 ≤ m ∧ ∀ i, p.1 i + p.2 ≤ m := by
  simp only [cubeBoxParam, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_Iio, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, hj₁, hj₂⟩, hsum⟩ ↦ ⟨hj₁, hj₂, hsum⟩,
    fun ⟨hj₁, hj₂, hsum⟩ ↦ ⟨⟨fun i ↦ by have := hsum i; omega, hj₁, hj₂⟩, hsum⟩⟩

/-- The closed axis-aligned grid sub-box $\prod_{i=1}^n [a k_i / m,\, a (k_i + j_i) / m]$. -/
noncomputable def scaledGridBox {n : ℕ} (a : ℝ) (m : ℕ) (k j : Fin n → ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  axisBox (fun i ↦ a * (k i : ℝ) / m) (fun i ↦ a * ((k i + j i : ℕ) : ℝ) / m)
/-- Definitional unfolding of `scaledGridBox`. -/
theorem scaledGridBox_def {n : ℕ} (a : ℝ) (m : ℕ) (k j : Fin n → ℕ) :
    scaledGridBox a m k j =
      axisBox (fun i ↦ a * (k i : ℝ) / m) (fun i ↦ a * ((k i + j i : ℕ) : ℝ) / m) := rfl
@[simp, grind =]
theorem mem_scaledGridBox {n : ℕ} {a : ℝ} {m : ℕ} {k j : Fin n → ℕ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ scaledGridBox a m k j ↔
      ∀ i, a * (k i : ℝ) / m ≤ x i ∧ x i ≤ a * ((k i + j i : ℕ) : ℝ) / m := Iff.rfl

private def isCubeVertex {n : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i, x i = 0 ∨ x i = a

private lemma midpoint_apply_real {n : ℕ} (y z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (midpoint ℝ y z) i = (y i + z i) / 2 := by
  rw [midpoint_eq_smul_add, invOf_eq_inv]
  change (2 : ℝ)⁻¹ * (y i + z i) = (y i + z i) / 2; ring

private lemma eq_of_midpoint_eq_vertex {n : ℕ} {a : ℝ} {x y z : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ scaledCube n a) (hz : z ∈ scaledCube n a) (hx : isCubeVertex a x)
    (hmid : midpoint ℝ y z = x) : y = z := by
  rw [mem_scaledCube] at hy hz; ext i
  have hm : (y i + z i) / 2 = x i := by rw [← midpoint_apply_real, hmid]
  have hyi := hy i; have hzi := hz i; rcases hx i with h0 | ha <;> linarith

private lemma isCubeVertex_of_midpoint_extr {n : ℕ} {a : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ scaledCube n a)
    (hextr : ∀ y z, y ∈ scaledCube n a → z ∈ scaledCube n a → midpoint ℝ y z = x → y = z) :
    isCubeVertex a x := by
  rw [mem_scaledCube] at hx; intro i
  have hxi := hx i; by_contra hnot; push Not at hnot
  let δ : ℝ := min (x i) (a - x i)
  have hδ : 0 < δ :=
    lt_min (lt_of_le_of_ne hxi.1 hnot.1.symm) (sub_pos.2 (lt_of_le_of_ne hxi.2 hnot.2))
  have hδ₁ : δ ≤ x i := min_le_left _ _
  have hδ₂ : δ ≤ a - x i := min_le_right _ _
  have hpert : ∀ s : ℝ, 0 ≤ x i + s → x i + s ≤ a →
      (toLp 2 fun k ↦ if k = i then x k + s else x k) ∈ scaledCube n a := fun s hs0 hsa ↦ by
    rw [mem_scaledCube]; intro k
    change 0 ≤ (if k = i then x k + s else x k) ∧ (if k = i then x k + s else x k) ≤ a
    split_ifs with hki; · subst hki; exact ⟨hs0, hsa⟩
    · exact hx k
  let y : EuclideanSpace ℝ (Fin n) := toLp 2 fun k ↦ if k = i then x k + (-δ) else x k
  let z : EuclideanSpace ℝ (Fin n) := toLp 2 fun k ↦ if k = i then x k + δ else x k
  have hmid : midpoint ℝ y z = x := by
    ext k; rw [midpoint_apply_real]
    change ((if k = i then x k + (-δ) else x k) + (if k = i then x k + δ else x k)) / 2 = x k
    split_ifs <;> ring
  have hyz := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w i)
    (hextr y z (hpert (-δ) (by linarith) (by linarith)) (hpert δ (by linarith) (by linarith)) hmid)
  change (if i = i then x i + (-δ) else x i) = (if i = i then x i + δ else x i) at hyz
  simp only [↓reduceIte] at hyz; linarith

private lemma isCubeVertex_map_of_image_scaledCube_eq {n : ℕ} {a : ℝ}
    (σ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (hσ : σ '' scaledCube n a = scaledCube n a)
    {x : EuclideanSpace ℝ (Fin n)} (hx_mem : x ∈ scaledCube n a) (hx : isCubeVertex a x) :
    isCubeVertex a (σ x) := by
  have hmem_symm : ∀ w ∈ scaledCube n a, σ.symm w ∈ scaledCube n a := by
    intro w hw; rw [← hσ] at hw; obtain ⟨u, hu, rfl⟩ := hw; simpa using hu
  refine isCubeVertex_of_midpoint_extr (hσ ▸ ⟨x, hx_mem, rfl⟩) fun y z hy hz hmid ↦ ?_
  have hmid' : midpoint ℝ (σ.symm y) (σ.symm z) = x := by
    rw [← σ.symm.map_midpoint, hmid, σ.symm_apply_apply]
  exact σ.symm.injective (eq_of_midpoint_eq_vertex (hmem_symm y hy) (hmem_symm z hz) hx hmid')

/-- Every isometric bijection $\sigma$ of `EuclideanSpace ℝ (Fin n)` preserving $[0, a]^n$
($a > 0$) acts by a signed coordinate permutation: there exist `π : Equiv.Perm (Fin n)` and
`flip : Fin n → Bool` with $(\sigma x)_i = a - x_{\pi(i)}$ if `flip i` and $x_{\pi(i)}$ else. -/
theorem exists_signedPerm_of_image_scaledCube_eq {n : ℕ} {a : ℝ} (ha : 0 < a)
    (σ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (hσ : σ '' scaledCube n a = scaledCube n a) :
    ∃ (π : Equiv.Perm (Fin n)) (flip : Fin n → Bool),
      ∀ (x : EuclideanSpace ℝ (Fin n)) (i : Fin n),
        σ x i = if flip i then a - x (π i) else x (π i) := by
  classical
  let v₀ : EuclideanSpace ℝ (Fin n) := σ 0
  have hv₀ : isCubeVertex a v₀ := isCubeVertex_map_of_image_scaledCube_eq σ hσ
    (mem_scaledCube.2 fun _ ↦ ⟨le_rfl, ha.le⟩) fun _ ↦ Or.inl rfl
  let L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := σ.toRealLinearIsometryEquiv
  have hL_apply : ∀ x i, L x i = σ x i - v₀ i := fun x i ↦ by
    simp [L, v₀, IsometryEquiv.toRealLinearIsometryEquiv_apply]
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ EuclideanSpace.single j a
  have hσe_vert : ∀ j, isCubeVertex a (σ (e j)) := by
    refine fun j ↦ isCubeVertex_map_of_image_scaledCube_eq σ hσ ?_ ?_
    · rw [mem_scaledCube]; intro i
      simp only [e, EuclideanSpace.single, PiLp.single_apply]
      split_ifs <;> constructor <;> linarith
    · intro i; simp only [e, EuclideanSpace.single, PiLp.single_apply]
      split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hLe_coord : ∀ j i, L (e j) i = 0 ∨ L (e j) i = (if v₀ i = a then -a else a) := by
    intro j i; rw [hL_apply]
    rcases hv₀ i with hv0 | hva <;> rcases hσe_vert j i with hs0 | hsa
    · left; linarith
    · right; split_ifs <;> linarith
    · right; split_ifs; linarith
    · left; linarith
  have hLe_norm_sq : ∀ j, ∑ i : Fin n, (L (e j) i) ^ 2 = a ^ 2 := fun j ↦ by
    rw [← EuclideanSpace.real_norm_sq_eq, L.norm_map, EuclideanSpace.real_norm_sq_eq]
    simp [e, EuclideanSpace.single, PiLp.single_apply]
  have hLe_unique : ∀ j, ∃ i, L (e j) i ≠ 0 ∧ ∀ k, k ≠ i → L (e j) k = 0 := by
    intro j
    have hex : ∃ i, L (e j) i ≠ 0 := by
      by_contra hall; push Not at hall; have hsum := hLe_norm_sq j
      simp only [hall, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero] at hsum; nlinarith
    obtain ⟨i, hi⟩ := hex; refine ⟨i, hi, fun k hki ↦ ?_⟩; by_contra hk
    have hi_sq : (L (e j) i) ^ 2 = a ^ 2 :=
      (hLe_coord j i).elim (fun h0 ↦ absurd h0 hi) fun hval ↦ by rw [hval]; split_ifs <;> ring
    have hk_sq : (L (e j) k) ^ 2 = a ^ 2 :=
      (hLe_coord j k).elim (fun h0 ↦ absurd h0 hk) fun hval ↦ by rw [hval]; split_ifs <;> ring
    have hle := Finset.add_le_sum (f := fun m ↦ (L (e j) m) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i) (Finset.mem_univ k) hki.symm
    rw [hi_sq, hk_sq, hLe_norm_sq j] at hle; nlinarith
  let q : Fin n → Fin n := fun j ↦ (hLe_unique j).choose
  have hq_ne : ∀ j, L (e j) (q j) ≠ 0 := fun j ↦ (hLe_unique j).choose_spec.1
  have hq_zero : ∀ j k, k ≠ q j → L (e j) k = 0 := fun j k ↦ (hLe_unique j).choose_spec.2 k
  have hLe_eq_single : ∀ j,
      L (e j) = EuclideanSpace.single (q j) (if v₀ (q j) = a then -a else a) := by
    intro j; ext k; simp only [EuclideanSpace.single, PiLp.single_apply]
    by_cases hkq : k = q j
    · subst hkq; simp only [↓reduceIte]
      exact (hLe_coord j (q j)).elim (fun h0 ↦ absurd h0 (hq_ne j)) id
    · simp only [hkq, ↓reduceIte]; exact hq_zero j k hkq
  have hq_inj : Function.Injective q := by
    intro j₁ j₂ hq₁₂
    have he₁₂ : e j₁ = e j₂ := L.injective (by rw [hLe_eq_single j₁, hLe_eq_single j₂, hq₁₂])
    have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w j₁) he₁₂
    simp only [e, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte] at hcoord
    by_contra hjne; simp only [hjne, ↓reduceIte] at hcoord; linarith
  let qEquiv : Equiv.Perm (Fin n) := Equiv.ofBijective q (Finite.injective_iff_bijective.1 hq_inj)
  let π : Equiv.Perm (Fin n) := qEquiv.symm
  have hqπ : ∀ i, q (π i) = i := qEquiv.apply_symm_apply
  refine ⟨π, fun i ↦ decide (v₀ i = a), fun x i ↦ ?_⟩
  have hsum_apply : ∀ (f : Fin n → EuclideanSpace ℝ (Fin n)) (k : Fin n),
      (∑ j : Fin n, f j) k = ∑ j : Fin n, f j k :=
    fun f k ↦ map_sum (EuclideanSpace.proj (𝕜 := ℝ) k) f Finset.univ
  have hx_decomp : x = ∑ j : Fin n, (x j / a) • e j := by
    ext k; rw [hsum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, e, EuclideanSpace.single, PiLp.single_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact (div_mul_cancel₀ (x k) ha.ne').symm
  have hLx_eq : L x i = (x (π i) / a) * (if v₀ i = a then -a else a) := by
    conv_lhs => rw [hx_decomp]
    rw [map_sum, hsum_apply]
    have hsum_eval : ∑ j : Fin n, L ((x j / a) • e j) i = ∑ j : Fin n, (x j / a) * L (e j) i :=
      Finset.sum_congr rfl fun j _ ↦ by simp [map_smul, smul_eq_mul]
    rw [hsum_eval, Finset.sum_eq_single (π i)]
    · rw [hLe_eq_single (π i), hqπ i]; simp [EuclideanSpace.single]
    · intro j _ hjne; rw [hq_zero j i fun hiq ↦ hjne (hq_inj (hiq ▸ (hqπ i).symm)), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ (π i)) hmem
  have hσx : σ x i = L x i + v₀ i := by linarith [hL_apply x i]
  rw [hσx, hLx_eq]
  rcases hv₀ i with hv0 | hva
  · have h0a : (0 : ℝ) ≠ a := ha.ne; simp [hv0, h0a, div_mul_cancel₀ _ ha.ne']
  · simp [hva, div_mul_cancel₀ _ ha.ne']; ring

private lemma image_scaledGridBox_of_signedPerm {n m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a)
    (σ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) (π : Equiv.Perm (Fin n))
    (flip : Fin n → Bool) (hσ : ∀ x i, σ x i = if flip i then a - x (π i) else x (π i))
    {k j : Fin n → ℕ} (hkj : (k, j) ∈ gridBoxParam n m) :
    σ '' scaledGridBox a m k j =
      scaledGridBox a m (fun i ↦ if flip i then m - (k (π i) + j (π i)) else k (π i))
        (fun i ↦ j (π i)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hkj' := mem_gridBoxParam.1 hkj; ext y
  have hy_mem : y ∈ σ '' scaledGridBox a m k j ↔ σ.symm y ∈ scaledGridBox a m k j :=
    ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa using hx, fun hy ↦ ⟨σ.symm y, hy, σ.apply_symm_apply y⟩⟩
  rw [hy_mem, mem_scaledGridBox, mem_scaledGridBox]
  refine (π.symm.forall_congr_left).trans (forall_congr' fun i ↦ ?_)
  dsimp only [Equiv.symm_symm]
  have hyi : y i = if flip i then a - σ.symm y (π i) else σ.symm y (π i) := by
    simpa using hσ (σ.symm y) i
  have hle_m : k (π i) + j (π i) ≤ m := (hkj' (π i)).2
  have hk_le_m : k (π i) ≤ m := le_trans (Nat.le_add_right _ _) hle_m
  cases hfl : flip i
  · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hyi ⊢; rw [hyi]
  · simp only [hfl, ↓reduceIte] at hyi ⊢
    have hsymm_i : σ.symm y (π i) = a - y i := by linarith
    have hnat_sum : m - (k (π i) + j (π i)) + j (π i) = m - k (π i) := by omega
    have hcast_lo : a * ((m - (k (π i) + j (π i)) : ℕ) : ℝ) / m =
        a - a * ((k (π i) + j (π i) : ℕ) : ℝ) / m := by rw [Nat.cast_sub hle_m]; field_simp [hm0]
    have hcast_hi : a * ((m - (k (π i) + j (π i)) + j (π i) : ℕ) : ℝ) / m =
        a - a * (k (π i) : ℝ) / m := by rw [hnat_sum, Nat.cast_sub hk_le_m]; field_simp [hm0]
    rw [hsymm_i, hcast_lo, hcast_hi]
    constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private lemma eq_univ_of_mem_fin0 {s : Set (EuclideanSpace ℝ (Fin 0))}
    {y : EuclideanSpace ℝ (Fin 0)} (hy : y ∈ s) : s = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ Subsingleton.elim y x ▸ hy

private lemma finset_image_eq_singleton_of_const {α β : Type*} [DecidableEq β]
    {s : Finset α} {x₀ : α} (hx₀ : x₀ ∈ s) {f : α → β} {c : β}
    (hc : ∀ x ∈ s, f x = c) : s.image f = {c} := by
  ext y; simp only [Finset.mem_image, Finset.mem_singleton]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy.symm.trans (hc x hx),
    fun hy ↦ ⟨x₀, hx₀, (hc x₀ hx₀).trans hy.symm⟩⟩

private lemma image_param_scaledGridBox_eq {α : Type*} {n m : ℕ} (hm : 1 ≤ m)
    (S : Finset α) (hne0 : n = 0 → S.Nonempty) (idx : α → (Fin n → ℕ) × (Fin n → ℕ))
    (hidx_mem : ∀ x ∈ S, idx x ∈ gridBoxParam n m)
    (hclosed : ∀ (π : Equiv.Perm (Fin n)) (flip : Fin n → Bool), ∀ x ∈ S,
      ∃ x' ∈ S, idx x' =
        (fun i ↦ if flip i then m - ((idx x).1 (π i) + (idx x).2 (π i)) else (idx x).1 (π i),
          fun i ↦ (idx x).2 (π i)))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (φ ψ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (heq : φ '' scaledCube n a = ψ '' scaledCube n b) :
    S.image (fun x ↦ φ '' scaledGridBox a m (idx x).1 (idx x).2) =
      S.image (fun x ↦ ψ '' scaledGridBox b m (idx x).1 (idx x).2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨x₀, hx₀⟩ := hne0 rfl
    have hconst : ∀ (c : ℝ) (ξ : EuclideanSpace ℝ (Fin 0) ≃ᵢ EuclideanSpace ℝ (Fin 0)),
        ∀ x ∈ S, ξ '' scaledGridBox c m (idx x).1 (idx x).2 = Set.univ := fun c ξ x _ ↦
      eq_univ_of_mem_fin0 (Set.mem_image_of_mem ξ
        ((mem_scaledGridBox (x := 0)).2 fun i ↦ i.elim0))
    rw [finset_image_eq_singleton_of_const hx₀ (hconst a φ),
      finset_image_eq_singleton_of_const hx₀ (hconst b ψ)]
  · have hab := IsHypercubeOfEdge.eq_of_one_le hn ⟨ha, φ, rfl⟩ ⟨hb, ψ, heq⟩; subst hab
    suffices hsub : ∀ (φ₁ ψ₁ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)),
        φ₁ '' scaledCube n a = ψ₁ '' scaledCube n a →
        S.image (fun x ↦ φ₁ '' scaledGridBox a m (idx x).1 (idx x).2) ⊆
          S.image (fun x ↦ ψ₁ '' scaledGridBox a m (idx x).1 (idx x).2) from
      Finset.Subset.antisymm (hsub φ ψ heq) (hsub ψ φ heq.symm)
    intro φ₁ ψ₁ h₁₂ B hB
    let σ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) := φ₁.trans ψ₁.symm
    have hσ : σ '' scaledCube n a = scaledCube n a := by
      change (ψ₁.symm ∘ φ₁) '' scaledCube n a = scaledCube n a
      rw [Set.image_comp, h₁₂, ← Set.image_comp]; simp
    obtain ⟨π, flip, hπ⟩ := exists_signedPerm_of_image_scaledCube_eq ha σ hσ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hB
    obtain ⟨x', hx', hidx'⟩ := hclosed π flip x hx
    refine Finset.mem_image.2 ⟨x', hx', ?_⟩
    rw [congrArg Prod.fst hidx', congrArg Prod.snd hidx',
      ← image_scaledGridBox_of_signedPerm hm ha σ π flip hπ (hidx_mem x hx)]
    change ψ₁ '' ((ψ₁.symm ∘ φ₁) '' _) = _; rw [Set.image_comp, ← Set.image_comp]; simp

/-- The finite set of all closed hypercuboids in an $n$-dimensional hypercube `H` whose edges lie
on the $m$-grid lines or the boundary of `H` (empty when `H` is not a hypercube or $m = 0$). -/
noncomputable def gridHypercuboids {n : ℕ} (H : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    Finset (Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  exact if h : IsHypercube H ∧ 1 ≤ m then
    (gridBoxParam n m).image
      fun p ↦ h.1.choose_spec.2.choose '' scaledGridBox h.1.choose m p.1 p.2
  else ∅

/-- Frame-independent characterization of `gridHypercuboids`: for `H = φ '' scaledCube n a`
($a > 0$) and $m \ge 1$, `gridHypercuboids H m` images `gridBoxParam n m` via `φ`. -/
theorem gridHypercuboids_eq_of_isHypercubeOfEdge {n m : ℕ} (hm : 1 ≤ m) {a : ℝ}
    {H : Set (EuclideanSpace ℝ (Fin n))} (φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (ha : 0 < a) (hH : H = φ '' scaledCube n a) :
    gridHypercuboids H m = (gridBoxParam n m).image (fun p ↦ φ '' scaledGridBox a m p.1 p.2) := by
  have hcond : IsHypercube H ∧ 1 ≤ m := ⟨⟨a, ha, φ, hH⟩, hm⟩
  dsimp only [gridHypercuboids]; split_ifs; have hb := hcond.1.choose_spec
  refine image_param_scaledGridBox_eq hm (gridBoxParam n m)
    (fun hn0 ↦ by subst hn0; exact ⟨(Fin.elim0, Fin.elim0), mem_gridBoxParam.2 fun i ↦ i.elim0⟩)
    id (fun _ hp ↦ hp) (fun π flip p hp ↦ ?_) hb.1 ha hb.2.choose φ (hb.2.choose_spec.symm.trans hH)
  refine ⟨(_, _), mem_gridBoxParam.2 fun i ↦ ?_, rfl⟩
  have hpi := mem_gridBoxParam.1 hp (π i)
  refine ⟨hpi.1, ?_⟩; cases hfl : flip i <;> simp [hfl] <;> omega

@[simp]
theorem gridHypercuboids_zero {n : ℕ} (H : Set (EuclideanSpace ℝ (Fin n))) :
    gridHypercuboids H 0 = ∅ := by
  dsimp only [gridHypercuboids]; split_ifs with hc; · omega
  · rfl

/-- On `scaledCube n a` ($a > 0$, $m \ge 1$), `gridHypercuboids` images `gridBoxParam n m`. -/
theorem gridHypercuboids_scaledCube {n m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) :
    gridHypercuboids (scaledCube n a) m =
      (gridBoxParam n m).image (fun p ↦ scaledGridBox a m p.1 p.2) := by
  simpa [image_refl_eq] using gridHypercuboids_eq_of_isHypercubeOfEdge hm
    (IsometryEquiv.refl (EuclideanSpace ℝ (Fin n))) ha (image_refl_eq (scaledCube n a)).symm

/-- On $[0, 1]^n$ ($m \ge 1$), `gridHypercuboids` images `gridBoxParam n m` by `scaledGridBox 1`. -/
theorem gridHypercuboids_unitCube {n m : ℕ} (hm : 1 ≤ m) :
    gridHypercuboids (unitCube n) m =
      (gridBoxParam n m).image (fun p ↦ scaledGridBox 1 m p.1 p.2) :=
  gridHypercuboids_scaledCube hm zero_lt_one

/-- The finite set of all closed hypercubes in an $n$-dimensional hypercube `H` whose edges lie
on the $m$-grid lines or the boundary of `H` (empty when `H` is not a hypercube or $m = 0$). -/
noncomputable def gridHypercubes {n : ℕ} (H : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    Finset (Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  exact if h : IsHypercube H ∧ 1 ≤ m then
    (cubeBoxParam n m).image
      fun p ↦ h.1.choose_spec.2.choose '' scaledGridBox h.1.choose m p.1 (fun _ ↦ p.2)
  else ∅

/-- Frame-independent characterization of `gridHypercubes`: for `H = φ '' scaledCube n a`
($a > 0$) and $m \ge 1$, `gridHypercubes H m` images `cubeBoxParam n m` via `φ`. -/
theorem gridHypercubes_eq_of_isHypercubeOfEdge {n m : ℕ} (hm : 1 ≤ m) {a : ℝ}
    {H : Set (EuclideanSpace ℝ (Fin n))} (φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (ha : 0 < a) (hH : H = φ '' scaledCube n a) :
    gridHypercubes H m =
      (cubeBoxParam n m).image (fun p ↦ φ '' scaledGridBox a m p.1 (fun _ ↦ p.2)) := by
  have hcond : IsHypercube H ∧ 1 ≤ m := ⟨⟨a, ha, φ, hH⟩, hm⟩
  dsimp only [gridHypercubes]; split_ifs; have hb := hcond.1.choose_spec
  refine image_param_scaledGridBox_eq hm (cubeBoxParam n m)
    (fun hn0 ↦ by
      subst hn0; exact ⟨(Fin.elim0, 1), mem_cubeBoxParam.2 ⟨le_rfl, hm, fun i ↦ i.elim0⟩⟩)
    (fun p ↦ (p.1, fun _ ↦ p.2))
    (fun p hp ↦ let h := mem_cubeBoxParam.1 hp; mem_gridBoxParam.2 fun i ↦ ⟨h.1, h.2.2 i⟩)
    (fun π flip p hp ↦ ?_) hb.1 ha hb.2.choose φ (hb.2.choose_spec.symm.trans hH)
  have hp' := mem_cubeBoxParam.1 hp
  refine ⟨(fun i ↦ if flip i then m - (p.1 (π i) + p.2) else p.1 (π i), p.2),
    mem_cubeBoxParam.2 ⟨hp'.1, hp'.2.1, fun i ↦ ?_⟩, rfl⟩
  have hpi := hp'.2.2 (π i); cases hfl : flip i <;> simp [hfl] <;> omega

@[simp]
theorem gridHypercubes_zero {n : ℕ} (H : Set (EuclideanSpace ℝ (Fin n))) :
    gridHypercubes H 0 = ∅ := by
  dsimp only [gridHypercubes]; split_ifs with hc; · omega
  · rfl

/-- On `scaledCube n a` ($a > 0$, $m \ge 1$), `gridHypercubes` images `cubeBoxParam n m`. -/
theorem gridHypercubes_scaledCube {n m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) :
    gridHypercubes (scaledCube n a) m =
      (cubeBoxParam n m).image (fun p ↦ scaledGridBox a m p.1 (fun _ ↦ p.2)) := by
  simpa [image_refl_eq] using gridHypercubes_eq_of_isHypercubeOfEdge hm
    (IsometryEquiv.refl (EuclideanSpace ℝ (Fin n))) ha (image_refl_eq (scaledCube n a)).symm

/-- On $[0, 1]^n$ ($m \ge 1$), `gridHypercubes` images `cubeBoxParam n m` by `scaledGridBox 1`. -/
theorem gridHypercubes_unitCube {n m : ℕ} (hm : 1 ≤ m) :
    gridHypercubes (unitCube n) m =
      (cubeBoxParam n m).image (fun p ↦ scaledGridBox 1 m p.1 (fun _ ↦ p.2)) :=
  gridHypercubes_scaledCube hm zero_lt_one

/-- For $a > 0$ and $m \ge 1$, `(k, j) ↦ φ '' scaledGridBox a m k j` is injective on
`gridBoxParam n m`. -/
theorem injOn_gridBoxParam_scaledGridBox {n m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a)
    (φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) :
    Set.InjOn (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦ φ '' scaledGridBox a m p.1 p.2)
      (gridBoxParam n m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  intro p _ q _ heq
  have hle : ∀ i, a * (p.1 i : ℝ) / m ≤ a * ((p.1 i + p.2 i : ℕ) : ℝ) / m :=
    fun _ ↦ by gcongr; exact Nat.le_add_right _ _
  obtain ⟨hlo, hhi⟩ := eq_of_axisBox_eq hle ((Set.image_injective.2 φ.injective) heq)
  have hp1 : p.1 = q.1 := funext fun i ↦ Nat.cast_injective
    (mul_left_cancel₀ ha.ne' ((div_left_inj₀ hm_pos.ne').1 (congrFun hlo i)))
  have hp2 : p.2 = q.2 := funext fun i ↦ by
    have hnat : p.1 i + p.2 i = q.1 i + q.2 i := Nat.cast_injective
      (mul_left_cancel₀ ha.ne' ((div_left_inj₀ hm_pos.ne').1 (congrFun hhi i)))
    have hk := congrFun hp1 i; omega
  exact Prod.ext hp1 hp2

/-- For $n \ge 1$, $a > 0$, and $m \ge 1$, `(k, j) ↦ φ '' scaledGridBox a m k (fun _ ↦ j)` is
injective on `cubeBoxParam n m`. -/
theorem injOn_cubeBoxParam_scaledGridBox {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a)
    (φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) :
    Set.InjOn (fun p : (Fin n → ℕ) × ℕ ↦ φ '' scaledGridBox a m p.1 (fun _ ↦ p.2))
      (cubeBoxParam n m) := by
  intro p hp q hq heq
  have hp_g : (p.1, fun _ : Fin n ↦ p.2) ∈ gridBoxParam n m := by
    rw [Finset.mem_coe, mem_cubeBoxParam] at hp; exact mem_gridBoxParam.2 fun i ↦ ⟨hp.1, hp.2.2 i⟩
  have hq_g : (q.1, fun _ : Fin n ↦ q.2) ∈ gridBoxParam n m := by
    rw [Finset.mem_coe, mem_cubeBoxParam] at hq; exact mem_gridBoxParam.2 fun i ↦ ⟨hq.1, hq.2.2 i⟩
  obtain ⟨hp1, hp2_fn⟩ := Prod.mk.inj (injOn_gridBoxParam_scaledGridBox hm ha φ hp_g hq_g heq)
  exact Prod.ext hp1 (congrFun hp2_fn ⟨0, hn⟩)

private lemma scaledGridBox_subset_scaledCube {n m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 ≤ a)
    {k j : Fin n → ℕ} (hkj : (k, j) ∈ gridBoxParam n m) :
    scaledGridBox a m k j ⊆ scaledCube n a := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hkj' := mem_gridBoxParam.1 hkj; intro x hx; rw [mem_scaledCube]; intro i
  refine ⟨le_trans (by positivity) (hx i).1, (hx i).2.trans ?_⟩
  have hle : ((k i + j i : ℕ) : ℝ) ≤ m := by exact_mod_cast (hkj' i).2
  calc a * ((k i + j i : ℕ) : ℝ) / m ≤ a * (m : ℝ) / m := by gcongr
    _ = a := mul_div_cancel_right₀ a hm_pos.ne'

/-- Every element of `gridHypercuboids H m` is a hypercuboid. -/
theorem isHypercuboid_of_mem_gridHypercuboids {n m : ℕ}
    {H B : Set (EuclideanSpace ℝ (Fin n))} (hB : B ∈ gridHypercuboids H m) : IsHypercuboid B := by
  dsimp only [gridHypercuboids] at hB; split_ifs at hB with h
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hB
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
    refine (isHypercuboid_axisBox fun i ↦ ?_).image_isometryEquiv _
    have hlt : (p.1 i : ℝ) < ((p.1 i + p.2 i : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_add_of_pos_right ((mem_gridBoxParam.1 hp i).1)
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt h.1.choose_spec.1) hm_pos
  · simp at hB

/-- Every element of `gridHypercuboids H m` is contained in `H`. -/
theorem subset_of_mem_gridHypercuboids {n m : ℕ}
    {H B : Set (EuclideanSpace ℝ (Fin n))} (hB : B ∈ gridHypercuboids H m) : B ⊆ H := by
  dsimp only [gridHypercuboids] at hB; split_ifs at hB with h
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hB
    have hb := h.1.choose_spec
    exact (Set.image_mono (scaledGridBox_subset_scaledCube h.2 hb.1.le hp)).trans
      hb.2.choose_spec.symm.subset
  · simp at hB

/-- Every grid sub-hypercube of `H` is a grid sub-hypercuboid of `H`. -/
theorem gridHypercubes_subset_gridHypercuboids {n m : ℕ}
    (H : Set (EuclideanSpace ℝ (Fin n))) : gridHypercubes H m ⊆ gridHypercuboids H m := by
  dsimp only [gridHypercubes, gridHypercuboids]; split_ifs with h
  · intro K hK; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hK; rw [mem_cubeBoxParam] at hp
    exact Finset.mem_image.2
      ⟨(p.1, fun _ ↦ p.2), mem_gridBoxParam.2 fun i ↦ ⟨hp.1, hp.2.2 i⟩, rfl⟩
  · exact Finset.Subset.refl ∅

/-- Every element of `gridHypercubes H m` belongs to `gridHypercuboids H m`. -/
theorem mem_gridHypercuboids_of_mem_gridHypercubes {n m : ℕ}
    {H K : Set (EuclideanSpace ℝ (Fin n))} (hK : K ∈ gridHypercubes H m) :
    K ∈ gridHypercuboids H m := gridHypercubes_subset_gridHypercuboids H hK

/-- Every element of `gridHypercubes H m` is a hypercube. -/
theorem isHypercube_of_mem_gridHypercubes {n m : ℕ}
    {H K : Set (EuclideanSpace ℝ (Fin n))} (hK : K ∈ gridHypercubes H m) : IsHypercube K := by
  dsimp only [gridHypercubes] at hK; split_ifs at hK with h
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hK; rw [mem_cubeBoxParam] at hp
    let a := h.1.choose
    have ha : 0 < a := h.1.choose_spec.1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
    have hj_pos : (0 : ℝ) < p.2 := Nat.cast_pos.2 (by omega)
    let s : ℝ := a * (p.2 : ℝ) / m
    let v : EuclideanSpace ℝ (Fin n) := toLp 2 fun i ↦ a * (p.1 i : ℝ) / m
    have hshift : scaledGridBox a m p.1 (fun _ ↦ p.2) =
        IsometryEquiv.addLeft v '' scaledCube n s := by
      ext x
      have hx_im : x ∈ IsometryEquiv.addLeft v '' scaledCube n s ↔ x - v ∈ scaledCube n s :=
        ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ by simpa using hy, fun hx ↦ ⟨x - v, hx, by simp⟩⟩
      rw [hx_im, mem_scaledCube, mem_scaledGridBox]; refine forall_congr' fun i ↦ ?_
      change a * (p.1 i : ℝ) / m ≤ x i ∧ x i ≤ a * ((p.1 i + p.2 : ℕ) : ℝ) / m ↔
        0 ≤ x i - a * (p.1 i : ℝ) / m ∧ x i - a * (p.1 i : ℝ) / m ≤ a * (p.2 : ℝ) / m
      have hadd : a * ((p.1 i + p.2 : ℕ) : ℝ) / m = a * (p.1 i : ℝ) / m + a * (p.2 : ℝ) / m := by
        push_cast; ring
      rw [hadd]; constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    rw [hshift]
    exact ⟨s, ((isHypercubeOfEdge_scaledCube (by positivity)).image_isometryEquiv
      (IsometryEquiv.addLeft v)).image_isometryEquiv _⟩
  · simp at hK

/-- Every element of `gridHypercubes H m` is contained in `H`. -/
theorem subset_of_mem_gridHypercubes {n m : ℕ}
    {H K : Set (EuclideanSpace ℝ (Fin n))} (hK : K ∈ gridHypercubes H m) : K ⊆ H :=
  subset_of_mem_gridHypercuboids (mem_gridHypercuboids_of_mem_gridHypercubes hK)

/-! ### Mean volume ratios, normal-sized hypercuboids/hypercubes, and unit-cube formulas -/

/-- The ratio $q_n(m)$ of the arithmetic mean of the volumes of all $m$-grid hypercuboids in `H`
to the total volume of `H`. -/
noncomputable def hypercuboidMeanVolumeRatio {n : ℕ}
    (H : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) : ℝ :=
  ((∑ B ∈ gridHypercuboids H m, volume.real B) / (gridHypercuboids H m).card) / volume.real H
/-- Definitional unfolding of `hypercuboidMeanVolumeRatio`. -/
theorem hypercuboidMeanVolumeRatio_def {n : ℕ} (H : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    hypercuboidMeanVolumeRatio H m =
      ((∑ B ∈ gridHypercuboids H m, volume.real B) / (gridHypercuboids H m).card) /
        volume.real H := rfl

/-- The asymptotic ratio $q_n = \lim_{m \to \infty} q_n(m)$ for $m$-grid hypercuboids in `H`. -/
noncomputable def normalHypercuboidRatio {n : ℕ} (H : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  limUnder atTop (hypercuboidMeanVolumeRatio H)
/-- Definitional unfolding of `normalHypercuboidRatio`. -/
theorem normalHypercuboidRatio_def {n : ℕ} (H : Set (EuclideanSpace ℝ (Fin n))) :
    normalHypercuboidRatio H = limUnder atTop (hypercuboidMeanVolumeRatio H) := rfl

/-- A hypercuboid `B` is *normal-sized* relative to `H` if `B` has volume $q_n a^n$. -/
def IsNormalSizedHypercuboid {n : ℕ} (H B : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsHypercuboid B ∧ volume.real B = normalHypercuboidRatio H * edgeLength H ^ n
/-- Definitional unfolding of `IsNormalSizedHypercuboid`. -/
theorem isNormalSizedHypercuboid_def {n : ℕ} (H B : Set (EuclideanSpace ℝ (Fin n))) :
    IsNormalSizedHypercuboid H B =
      (IsHypercuboid B ∧ volume.real B = normalHypercuboidRatio H * edgeLength H ^ n) := rfl
@[simp, grind =]
theorem isNormalSizedHypercuboid_iff {n : ℕ} {H B : Set (EuclideanSpace ℝ (Fin n))} :
    IsNormalSizedHypercuboid H B ↔
      IsHypercuboid B ∧ volume.real B = normalHypercuboidRatio H * edgeLength H ^ n := Iff.rfl

/-- A hypercuboid `B` is *normal-sized in `H`* if $B \subseteq H$ and `B` is normal-sized. -/
def IsNormalSizedHypercuboidIn {n : ℕ} (H B : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  B ⊆ H ∧ IsNormalSizedHypercuboid H B
/-- Definitional unfolding of `IsNormalSizedHypercuboidIn`. -/
theorem isNormalSizedHypercuboidIn_def {n : ℕ} (H B : Set (EuclideanSpace ℝ (Fin n))) :
    IsNormalSizedHypercuboidIn H B = (B ⊆ H ∧ IsNormalSizedHypercuboid H B) := rfl
@[simp, grind =]
theorem isNormalSizedHypercuboidIn_iff {n : ℕ} {H B : Set (EuclideanSpace ℝ (Fin n))} :
    IsNormalSizedHypercuboidIn H B ↔ B ⊆ H ∧ IsNormalSizedHypercuboid H B := Iff.rfl

/-- The ratio $r_n(m)$ of the arithmetic mean of the volumes of all $m$-grid hypercubes in `H`
to the total volume of `H`. -/
noncomputable def hypercubeMeanVolumeRatio {n : ℕ}
    (H : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) : ℝ :=
  ((∑ K ∈ gridHypercubes H m, volume.real K) / (gridHypercubes H m).card) / volume.real H
/-- Definitional unfolding of `hypercubeMeanVolumeRatio`. -/
theorem hypercubeMeanVolumeRatio_def {n : ℕ} (H : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    hypercubeMeanVolumeRatio H m =
      ((∑ K ∈ gridHypercubes H m, volume.real K) / (gridHypercubes H m).card) /
        volume.real H := rfl

/-- The asymptotic ratio $r_n = \lim_{m \to \infty} r_n(m)$ for $m$-grid hypercubes in `H`. -/
noncomputable def normalHypercubeRatio {n : ℕ} (H : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  limUnder atTop (hypercubeMeanVolumeRatio H)
/-- Definitional unfolding of `normalHypercubeRatio`. -/
theorem normalHypercubeRatio_def {n : ℕ} (H : Set (EuclideanSpace ℝ (Fin n))) :
    normalHypercubeRatio H = limUnder atTop (hypercubeMeanVolumeRatio H) := rfl

/-- A hypercube `K` in `H` is *normal-sized* if $K \subseteq H$ and `K` has volume $r_n a^n$. -/
def IsNormalSizedHypercubeIn {n : ℕ} (H K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsHypercube K ∧ K ⊆ H ∧ volume.real K = normalHypercubeRatio H * edgeLength H ^ n
/-- Definitional unfolding of `IsNormalSizedHypercubeIn`. -/
theorem isNormalSizedHypercubeIn_def {n : ℕ} (H K : Set (EuclideanSpace ℝ (Fin n))) :
    IsNormalSizedHypercubeIn H K =
      (IsHypercube K ∧ K ⊆ H ∧ volume.real K = normalHypercubeRatio H * edgeLength H ^ n) := rfl
@[simp, grind =]
theorem isNormalSizedHypercubeIn_iff {n : ℕ} {H K : Set (EuclideanSpace ℝ (Fin n))} :
    IsNormalSizedHypercubeIn H K ↔
      IsHypercube K ∧ K ⊆ H ∧ volume.real K = normalHypercubeRatio H * edgeLength H ^ n := Iff.rfl

/-- For $n \ge 1$ and a hypercube `H` of edge length $a$, every normal-sized hypercuboid `B`
relative to `H` has volume $q_n a^n$. -/
theorem IsNormalSizedHypercuboid.volume_real_eq_of_isHypercubeOfEdge {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    {H B : Set (EuclideanSpace ℝ (Fin n))} (hH : IsHypercubeOfEdge a H)
    (hB : IsNormalSizedHypercuboid H B) : volume.real B = normalHypercuboidRatio H * a ^ n := by
  rw [hB.2, hH.edgeLength_eq hn]

/-- For $n \ge 1$ and a hypercube `H` of edge length $a$, every normal-sized hypercube `K` in `H`
has volume $r_n a^n$. -/
theorem IsNormalSizedHypercubeIn.volume_real_eq_of_isHypercubeOfEdge {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    {H K : Set (EuclideanSpace ℝ (Fin n))} (hH : IsHypercubeOfEdge a H)
    (hK : IsNormalSizedHypercubeIn H K) : volume.real K = normalHypercubeRatio H * a ^ n := by
  rw [hK.2.2, hH.edgeLength_eq hn]

private lemma volume_real_scaledGridBox {n m : ℕ} {a : ℝ} (ha : 0 ≤ a) (k j : Fin n → ℕ) :
    volume.real (scaledGridBox a m k j) = a ^ n * ∏ i, ((j i : ℝ) / m) := by
  have hle : ∀ i, a * (k i : ℝ) / m ≤ a * ((k i + j i : ℕ) : ℝ) / m :=
    fun _ ↦ by gcongr; exact Nat.le_add_right _ _
  rw [scaledGridBox_def, volume_real_axisBox hle]
  have hdiff : ∀ i, a * ((k i + j i : ℕ) : ℝ) / m - a * (k i : ℝ) / m = a * ((j i : ℝ) / m) :=
    fun _ ↦ by push_cast; ring
  simp_rw [hdiff]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma sum_Icc_sub_rev {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 m, g (m + 1 - j) = ∑ i ∈ Finset.Icc 1 m, g i := by
  refine Finset.sum_nbij' (fun j ↦ m + 1 - j) (fun i ↦ m + 1 - i) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
  · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
  · intro j hj; rw [Finset.mem_Icc] at hj; omega
  · intro i hi; rw [Finset.mem_Icc] at hi; omega

private lemma sum_Icc_id_eq (m : ℕ) : ∑ i ∈ Finset.Icc 1 m, i = m * (m + 1) / 2 := by
  have hmul : ∀ k, 2 * ∑ i ∈ Finset.range (k + 1), i = k * (k + 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ d ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hrange : ∑ i ∈ Finset.Icc 1 m, i = ∑ i ∈ Finset.range (m + 1), i := by
    refine Finset.sum_subset (fun x hx ↦ ?_) (fun x hx hnot ↦ ?_)
    · rw [Finset.mem_Icc] at hx; rw [Finset.mem_range]; omega
    · rw [Finset.mem_range] at hx; rw [Finset.mem_Icc] at hnot; omega
  have hm_eq := hmul m; omega

private lemma sum_biUnion_piFinset_range {α M : Type*} [DecidableEq α] [CommSemiring M]
    (n : ℕ) (s : Finset α) (len : α → Fin n → ℕ) (g : α → M) :
    ∑ p ∈ s.biUnion (fun a ↦ (Fintype.piFinset fun i : Fin n ↦ Finset.range (len a i)).map
        ⟨fun k ↦ (k, a), fun _ _ h ↦ (Prod.mk.inj h).1⟩), g p.2 =
      ∑ a ∈ s, (∏ i, (len a i : M)) * g a := by
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_map]
    change ∑ _k ∈ Fintype.piFinset (fun i : Fin n ↦ Finset.range (len a i)), g a = _
    rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset]; simp [Finset.card_range]
  · intro a₁ _ a₂ _ hne t ht₁ ht₂ x hx
    obtain ⟨k₁, _, heq₁⟩ := Finset.mem_map.1 (ht₁ hx)
    obtain ⟨k₂, _, heq₂⟩ := Finset.mem_map.1 (ht₂ hx)
    exact False.elim (hne (congrArg Prod.snd (heq₁.trans heq₂.symm)))

private lemma sum_gridBoxParam_snd {M : Type*} [CommSemiring M] (n m : ℕ) (g : (Fin n → ℕ) → M) :
    ∑ p ∈ gridBoxParam n m, g p.2 =
      ∑ j ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc 1 m),
        (∏ i, ((m + 1 - j i : ℕ) : M)) * g j := by
  have hbi : gridBoxParam n m = (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 m).biUnion
      fun j ↦ (Fintype.piFinset fun i : Fin n ↦ Finset.range (m + 1 - j i)).map
        ⟨fun k ↦ (k, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
    ext ⟨k, j⟩
    simp only [mem_gridBoxParam, Finset.mem_biUnion, Finset.mem_map, Fintype.mem_piFinset,
      Finset.mem_Icc, Finset.mem_range]
    refine ⟨fun h ↦ ⟨j, fun i ↦ ⟨(h i).1, by have := (h i).2; omega⟩, k, fun i ↦ ?_, rfl⟩, ?_⟩
    · have := (h i).1; have := (h i).2; omega
    · rintro ⟨j', hj', k', hk', heq⟩ i
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (k', j') = (k, j) from heq)
      have := (hj' i).1; have := (hj' i).2; have := hk' i; omega
  rw [hbi, sum_biUnion_piFinset_range]

private lemma sum_cubeBoxParam_snd {M : Type*} [CommSemiring M] (n m : ℕ) (g : ℕ → M) :
    ∑ p ∈ cubeBoxParam n m, g p.2 =
      ∑ j ∈ Finset.Icc 1 m, ((m + 1 - j : ℕ) : M) ^ n * g j := by
  have hbi : cubeBoxParam n m = (Finset.Icc 1 m).biUnion
      fun j ↦ (Fintype.piFinset fun _ : Fin n ↦ Finset.range (m + 1 - j)).map
        ⟨fun k ↦ (k, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
    ext ⟨k, j⟩
    simp only [mem_cubeBoxParam, Finset.mem_biUnion, Finset.mem_map, Fintype.mem_piFinset,
      Finset.mem_Icc, Finset.mem_range]
    refine ⟨fun ⟨hj₁, hj₂, hsum⟩ ↦ ⟨j, ⟨hj₁, hj₂⟩, k, fun i ↦ by have := hsum i; omega, rfl⟩, ?_⟩
    rintro ⟨j', ⟨hj₁, hj₂⟩, k', hk', heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (k', j') = (k, j) from heq)
    exact ⟨hj₁, hj₂, fun i ↦ by have := hk' i; omega⟩
  rw [hbi, sum_biUnion_piFinset_range]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Finset.prod_const]

private lemma meanRatio_image_scaledGridBox {α : Type*} {n m : ℕ} (S : Finset α)
    (k j : α → Fin n → ℕ) {a : ℝ} (ha : 0 < a)
    (φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (hinj : Set.InjOn (fun x ↦ φ '' scaledGridBox a m (k x) (j x)) S) :
    ((∑ B ∈ S.image (fun x ↦ φ '' scaledGridBox a m (k x) (j x)), volume.real B) /
      (S.image (fun x ↦ φ '' scaledGridBox a m (k x) (j x))).card) /
      volume.real (φ '' scaledCube n a) =
      (∑ x ∈ S, ∏ i, ((j x i : ℝ) / m)) / S.card := by
  rw [Finset.sum_image hinj, Finset.card_image_of_injOn hinj,
    (IsHypercubeOfEdge.volume_real_eq ⟨ha, φ, rfl⟩)]
  simp_rw [volume_real_image_isometryEquiv, volume_real_scaledGridBox ha.le]
  rw [← Finset.mul_sum]; have han : a ^ n ≠ 0 := pow_ne_zero n ha.ne'; field_simp [han]

/-- For any $n$-dimensional hypercube `H` and $m \ge 1$, the number of $m$-grid hypercuboids in `H`
is $(\sum_{j=1}^m (m + 1 - j))^n$. -/
theorem card_gridHypercuboids {n m : ℕ} (hm : 1 ≤ m) {H : Set (EuclideanSpace ℝ (Fin n))}
    (hH : IsHypercube H) :
    (gridHypercuboids H m).card = (∑ j ∈ Finset.Icc 1 m, (m + 1 - j)) ^ n := by
  obtain ⟨a, ha, φ, rfl⟩ := hH
  rw [gridHypercuboids_eq_of_isHypercubeOfEdge hm φ ha rfl,
    Finset.card_image_of_injOn (injOn_gridBoxParam_scaledGridBox hm ha φ)]
  have hcard : (gridBoxParam n m).card = ∑ p ∈ gridBoxParam n m, 1 := by simp
  rw [hcard, sum_gridBoxParam_snd n m fun _ ↦ (1 : ℕ)]; simp only [Nat.cast_id, mul_one]
  exact (Finset.sum_pow' (Finset.Icc 1 m) (fun k : ℕ ↦ m + 1 - k) n).symm

/-- For any $n$-dimensional hypercube `H` and $m \ge 1$, `(gridHypercuboids H m).card` equals
$(m(m + 1)/2)^n$. -/
theorem card_gridHypercuboids_eq {n m : ℕ} (hm : 1 ≤ m) {H : Set (EuclideanSpace ℝ (Fin n))}
    (hH : IsHypercube H) : (gridHypercuboids H m).card = (m * (m + 1) / 2) ^ n := by
  rw [card_gridHypercuboids hm hH, sum_Icc_sub_rev m (fun i ↦ i), sum_Icc_id_eq]

/-- Scale and isometry invariance of $q_n(m)$: for every $n$-dimensional hypercube `H` and every
$m \in \mathbb{N}$, `hypercuboidMeanVolumeRatio H m` equals that of $[0, 1]^n$. -/
theorem hypercuboidMeanVolumeRatio_eq_unitCube {n : ℕ} {H : Set (EuclideanSpace ℝ (Fin n))}
    (hH : IsHypercube H) (m : ℕ) :
    hypercuboidMeanVolumeRatio H m = hypercuboidMeanVolumeRatio (unitCube n) m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [hypercuboidMeanVolumeRatio]
  · obtain ⟨a, ha, φ, rfl⟩ := hH
    have hunit : unitCube n = IsometryEquiv.refl _ '' scaledCube n 1 :=
      (image_refl_eq (scaledCube n 1)).symm
    rw [hypercuboidMeanVolumeRatio_def, gridHypercuboids_eq_of_isHypercubeOfEdge hm φ ha rfl,
      meanRatio_image_scaledGridBox (gridBoxParam n m) Prod.fst Prod.snd ha φ
        (injOn_gridBoxParam_scaledGridBox hm ha φ),
      hypercuboidMeanVolumeRatio_def, hunit,
      gridHypercuboids_eq_of_isHypercubeOfEdge hm (IsometryEquiv.refl _) zero_lt_one rfl,
      meanRatio_image_scaledGridBox (gridBoxParam n m) Prod.fst Prod.snd zero_lt_one
        (IsometryEquiv.refl _)
        (injOn_gridBoxParam_scaledGridBox hm zero_lt_one (IsometryEquiv.refl _))]

/-- Scale and isometry invariance of $q_n$: for every $n$-dimensional hypercube `H`,
`normalHypercuboidRatio H` equals `normalHypercuboidRatio (unitCube n)`. -/
theorem normalHypercuboidRatio_eq_unitCube {n : ℕ} {H : Set (EuclideanSpace ℝ (Fin n))}
    (hH : IsHypercube H) : normalHypercuboidRatio H = normalHypercuboidRatio (unitCube n) := by
  rw [normalHypercuboidRatio_def, normalHypercuboidRatio_def]
  exact congrArg (limUnder atTop) (funext (hypercuboidMeanVolumeRatio_eq_unitCube hH))

/-- Multi-index finite-sum formula for `hypercuboidMeanVolumeRatio (unitCube n) m` ($m \ge 1$)
summing over side-length tuples $j \in \{1, \dots, m\}^n$. -/
theorem hypercuboidMeanVolumeRatio_unitCube_sum_eq {n m : ℕ} (hm : 1 ≤ m) :
    hypercuboidMeanVolumeRatio (unitCube n) m =
      (∑ j ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc 1 m),
        (∏ i, ((m + 1 - j i : ℕ) : ℝ)) * (∏ i, ((j i : ℝ) / m))) /
      (∑ j ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc 1 m),
        ∏ i, ((m + 1 - j i : ℕ) : ℝ)) := by
  have hunit : unitCube n = IsometryEquiv.refl _ '' scaledCube n 1 :=
    (image_refl_eq (scaledCube n 1)).symm
  rw [hypercuboidMeanVolumeRatio_def, hunit,
    gridHypercuboids_eq_of_isHypercubeOfEdge hm (IsometryEquiv.refl _) zero_lt_one rfl,
    meanRatio_image_scaledGridBox (gridBoxParam n m) Prod.fst Prod.snd zero_lt_one
      (IsometryEquiv.refl _)
      (injOn_gridBoxParam_scaledGridBox hm zero_lt_one (IsometryEquiv.refl _)),
    sum_gridBoxParam_snd n m (fun j ↦ ∏ i, ((j i : ℝ) / m))]
  have hcard : ((gridBoxParam n m).card : ℝ) = ∑ p ∈ gridBoxParam n m, (1 : ℝ) := by simp
  rw [hcard, sum_gridBoxParam_snd n m (fun _ ↦ (1 : ℝ))]; simp only [mul_one]

/-- Factored one-dimensional sum formula for `hypercuboidMeanVolumeRatio (unitCube n) m`
($m \ge 1$):
$$q_n(m) = \frac{\left(\sum_{i=1}^m (m + 1 - i) i\right)^n}{m^n \left(\sum_{i=1}^m i\right)^n}.$$ -/
theorem hypercuboidMeanVolumeRatio_unitCube_eq {n m : ℕ} (hm : 1 ≤ m) :
    hypercuboidMeanVolumeRatio (unitCube n) m =
      (∑ i ∈ Finset.Icc 1 m, ((m + 1 - i : ℕ) : ℝ) * (i : ℝ)) ^ n /
        ((m : ℝ) ^ n * (∑ i ∈ Finset.Icc 1 m, (i : ℝ)) ^ n) := by
  rw [hypercuboidMeanVolumeRatio_unitCube_sum_eq hm]
  have hnum : (∑ j ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc 1 m),
      (∏ i, ((m + 1 - j i : ℕ) : ℝ)) * (∏ i, ((j i : ℝ) / m))) =
      (∑ i ∈ Finset.Icc 1 m, ((m + 1 - i : ℕ) : ℝ) * (i : ℝ)) ^ n / (m : ℝ) ^ n := by
    simp_rw [← Finset.prod_mul_distrib, mul_div_assoc']
    rw [← Finset.sum_pow' (Finset.Icc 1 m) (fun k : ℕ ↦ ((m + 1 - k : ℕ) : ℝ) * (k : ℝ) / m) n,
      ← Finset.sum_div, div_pow]
  have hden : (∑ j ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc 1 m),
      ∏ i, ((m + 1 - j i : ℕ) : ℝ)) = (∑ i ∈ Finset.Icc 1 m, (i : ℝ)) ^ n := by
    rw [← Finset.sum_pow' (Finset.Icc 1 m) (fun k : ℕ ↦ ((m + 1 - k : ℕ) : ℝ)) n,
      sum_Icc_sub_rev m (fun i : ℕ ↦ (i : ℝ))]
  rw [hnum, hden, div_div]

/-- For $n \ge 1$, $m \ge 1$, and any $n$-dimensional hypercube `H`, the number of $m$-grid
hypercubes in `H` is $\sum_{j=1}^m (m + 1 - j)^n$. -/
theorem card_gridHypercubes {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {H : Set (EuclideanSpace ℝ (Fin n))} (hH : IsHypercube H) :
    (gridHypercubes H m).card = ∑ j ∈ Finset.Icc 1 m, (m + 1 - j) ^ n := by
  obtain ⟨a, ha, φ, rfl⟩ := hH
  rw [gridHypercubes_eq_of_isHypercubeOfEdge hm φ ha rfl,
    Finset.card_image_of_injOn (injOn_cubeBoxParam_scaledGridBox hn hm ha φ)]
  have hcard : (cubeBoxParam n m).card = ∑ p ∈ cubeBoxParam n m, 1 := by simp
  rw [hcard, sum_cubeBoxParam_snd n m fun _ ↦ (1 : ℕ)]; simp

/-- For $n \ge 1$, $m \ge 1$, and any $n$-dimensional hypercube `H`, `(gridHypercubes H m).card`
equals $\sum_{i=1}^m i^n$. -/
theorem card_gridHypercubes_eq_sum_pow {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {H : Set (EuclideanSpace ℝ (Fin n))} (hH : IsHypercube H) :
    (gridHypercubes H m).card = ∑ i ∈ Finset.Icc 1 m, i ^ n := by
  rw [card_gridHypercubes hn hm hH, sum_Icc_sub_rev m (fun i ↦ i ^ n)]

/-- Scale and isometry invariance of $r_n(m)$: for every $n$-dimensional hypercube `H` and every
$m \in \mathbb{N}$, `hypercubeMeanVolumeRatio H m` equals that of $[0, 1]^n$. -/
theorem hypercubeMeanVolumeRatio_eq_unitCube {n : ℕ} {H : Set (EuclideanSpace ℝ (Fin n))}
    (hH : IsHypercube H) (m : ℕ) :
    hypercubeMeanVolumeRatio H m = hypercubeMeanVolumeRatio (unitCube n) m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨a, _, φ, rfl⟩ := hH
    have heq_univ : φ '' scaledCube 0 a = unitCube 0 :=
      (eq_univ_of_mem_fin0 (Set.mem_image_of_mem φ
        ((mem_scaledCube (x := 0)).2 fun i ↦ i.elim0))).trans
        (eq_univ_of_mem_fin0 (y := 0) (mem_unitCube.2 fun i ↦ i.elim0)).symm
    rw [heq_univ]
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hypercubeMeanVolumeRatio]
    · obtain ⟨a, ha, φ, rfl⟩ := hH
      have hunit : unitCube n = IsometryEquiv.refl _ '' scaledCube n 1 :=
        (image_refl_eq (scaledCube n 1)).symm
      rw [hypercubeMeanVolumeRatio_def, gridHypercubes_eq_of_isHypercubeOfEdge hm φ ha rfl,
        meanRatio_image_scaledGridBox (cubeBoxParam n m) Prod.fst (fun p _ ↦ p.2) ha φ
          (injOn_cubeBoxParam_scaledGridBox hn hm ha φ),
        hypercubeMeanVolumeRatio_def, hunit,
        gridHypercubes_eq_of_isHypercubeOfEdge hm (IsometryEquiv.refl _) zero_lt_one rfl,
        meanRatio_image_scaledGridBox (cubeBoxParam n m) Prod.fst (fun p _ ↦ p.2) zero_lt_one
          (IsometryEquiv.refl _)
          (injOn_cubeBoxParam_scaledGridBox hn hm zero_lt_one (IsometryEquiv.refl _))]

/-- Scale and isometry invariance of $r_n$: for every $n$-dimensional hypercube `H`,
`normalHypercubeRatio H` equals `normalHypercubeRatio (unitCube n)`. -/
theorem normalHypercubeRatio_eq_unitCube {n : ℕ} {H : Set (EuclideanSpace ℝ (Fin n))}
    (hH : IsHypercube H) : normalHypercubeRatio H = normalHypercubeRatio (unitCube n) := by
  rw [normalHypercubeRatio_def, normalHypercubeRatio_def]
  exact congrArg (limUnder atTop) (funext (hypercubeMeanVolumeRatio_eq_unitCube hH))

/-- Finite-sum formula for `hypercubeMeanVolumeRatio (unitCube n) m` ($m \ge 1$):
$$r_n(m) = \frac{\sum_{j=1}^m (m + 1 - j)^n (j / m)^n}{\sum_{j=1}^m (m + 1 - j)^n}.$$ -/
theorem hypercubeMeanVolumeRatio_unitCube_eq {n m : ℕ} (hm : 1 ≤ m) :
    hypercubeMeanVolumeRatio (unitCube n) m =
      (∑ j ∈ Finset.Icc 1 m, ((m + 1 - j : ℕ) : ℝ) ^ n * ((j : ℝ) / m) ^ n) /
        (∑ j ∈ Finset.Icc 1 m, ((m + 1 - j : ℕ) : ℝ) ^ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hx₀ : (Fin.elim0, 1) ∈ cubeBoxParam 0 m :=
      mem_cubeBoxParam.2 ⟨le_rfl, hm, fun i ↦ i.elim0⟩
    have hconst : ∀ p ∈ cubeBoxParam 0 m,
        scaledGridBox 1 m p.1 (fun _ ↦ p.2) = unitCube 0 := fun p _ ↦
      (eq_univ_of_mem_fin0 (y := 0) (mem_scaledGridBox.2 fun i ↦ i.elim0)).trans
        (eq_univ_of_mem_fin0 (y := 0) (mem_unitCube.2 fun i ↦ i.elim0)).symm
    have hgrid : gridHypercubes (unitCube 0) m = {unitCube 0} :=
      (gridHypercubes_unitCube hm).trans (finset_image_eq_singleton_of_const hx₀ hconst)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [hypercubeMeanVolumeRatio_def, hgrid, Finset.sum_singleton, Finset.card_singleton,
      Nat.cast_one, div_one, volume_real_unitCube, div_one]
    simp [Nat.card_Icc, Nat.add_sub_cancel m 1, div_self hm_ne]
  · have hunit : unitCube n = IsometryEquiv.refl _ '' scaledCube n 1 :=
      (image_refl_eq (scaledCube n 1)).symm
    rw [hypercubeMeanVolumeRatio_def, hunit,
      gridHypercubes_eq_of_isHypercubeOfEdge hm (IsometryEquiv.refl _) zero_lt_one rfl,
      meanRatio_image_scaledGridBox (cubeBoxParam n m) Prod.fst (fun p _ ↦ p.2) zero_lt_one
        (IsometryEquiv.refl _)
        (injOn_cubeBoxParam_scaledGridBox hn hm zero_lt_one (IsometryEquiv.refl _))]
    simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [sum_cubeBoxParam_snd n m (fun j ↦ ((j : ℝ) / m) ^ n)]
    have hcard : ((cubeBoxParam n m).card : ℝ) = ∑ p ∈ cubeBoxParam n m, (1 : ℝ) := by simp
    rw [hcard, sum_cubeBoxParam_snd n m (fun _ ↦ (1 : ℝ))]; simp only [mul_one]

/-- Reindexed finite-sum formula for `hypercubeMeanVolumeRatio (unitCube n) m` ($m \ge 1$) with
denominator $m^n \sum_{i=1}^m i^n$. -/
theorem hypercubeMeanVolumeRatio_unitCube_eq_div_sum_pow {n m : ℕ} (hm : 1 ≤ m) :
    hypercubeMeanVolumeRatio (unitCube n) m =
      (∑ j ∈ Finset.Icc 1 m, ((m + 1 - j : ℕ) : ℝ) ^ n * (j : ℝ) ^ n) /
        ((m : ℝ) ^ n * ∑ i ∈ Finset.Icc 1 m, (i : ℝ) ^ n) := by
  rw [hypercubeMeanVolumeRatio_unitCube_eq hm]
  have hnum : (∑ j ∈ Finset.Icc 1 m, ((m + 1 - j : ℕ) : ℝ) ^ n * ((j : ℝ) / m) ^ n) =
      (∑ j ∈ Finset.Icc 1 m, ((m + 1 - j : ℕ) : ℝ) ^ n * (j : ℝ) ^ n) / (m : ℝ) ^ n := by
    simp_rw [div_pow, mul_div_assoc']; rw [← Finset.sum_div]
  rw [hnum, sum_Icc_sub_rev m (fun i : ℕ ↦ (i : ℝ) ^ n), div_div]

end Papers.arxiv_2211_15342
