module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Otfried Cheong, Xavier Goaoc, Andreas F.
   Holmsen, "No weak epsilon nets for lines and convex sets in space", arXiv:2202.02719 (v12),
   https://arxiv.org/abs/2202.02719, DOI: https://doi.org/10.1007/s00454-023-00573-2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact

/-!
# Affine Line Space, Compactness, Distances, and General Position

Canonical infrastructure for affine lines in real inner product spaces and
`EuclideanSpace ℝ (Fin d)` on top of `AffineSubspace ℝ E`:
1. `AffineLine E` (`SetLike`, `ext_set`, `nonempty`, `mkLine`, `exists_unit_dir`).
2. Metric/topology (`footpoint`, `dirProj`, `toFootProj`, `MetricSpace (AffineLine E)`,
   `continuous_mkLine`, `isCompact_hitting`).
3. Distances (`ptLineDist`, `lineDist`, `continuous_lineDist`, `lineDist_pos_iff_disjoint`,
   `disjoint_add_closedBall_of_lt_lineDist`, `exists_pos_dist_of_disjoint`).
4. General position (`LinesInGeneralPosition`, `exists_perturbation_linesInGeneralPosition`).

## Main declarations

- `Papers.arxiv_2202_02719.AffineLine`, `AffineLine.mkLine`, `AffineLine.exists_unit_dir`,
  `AffineLine.footpoint`, `AffineLine.dirProj`, `AffineLine.toFootProj`,
  `AffineLine.instMetricSpace`, `AffineLine.continuous_mkLine`, `AffineLine.isCompact_hitting`.
- `Papers.arxiv_2202_02719.ptLineDist`, `Papers.arxiv_2202_02719.lineDist`,
  `Papers.arxiv_2202_02719.disjoint_add_closedBall_of_lt_lineDist`,
  `Papers.arxiv_2202_02719.exists_pos_dist_of_disjoint`.
- `Papers.arxiv_2202_02719.LinesInGeneralPosition`,
  `Papers.arxiv_2202_02719.exists_perturbation_linesInGeneralPosition`.

## Source correspondence

Formalizes the affine-line infrastructure underlying `v12_arxiv.tex`
(`arXiv:2202.02719v12`):  (Sec. 2),  (Sec. 3),
 (Secs. 1, 4, 5), and  (Sec. 6).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_02719

open scoped Pointwise RealInnerProductSpace

section AffineLineCore

/-- An affine line in `E`, modeled as an `AffineSubspace ℝ E` with direction of rank `1`. -/
@[ext]
structure AffineLine (E : Type*) [AddCommGroup E] [Module ℝ E] where
  /-- The underlying affine subspace of `E`. -/
  toAffineSubspace : AffineSubspace ℝ E
  /-- The direction submodule of an affine line has dimension `1`. -/
  finrank_direction : Module.finrank ℝ toAffineSubspace.direction = 1

namespace AffineLine

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

instance instSetLike : SetLike (AffineLine E) E where
  coe ℓ := (ℓ.toAffineSubspace : Set E)
  coe_injective _ _ h := AffineLine.ext (SetLike.coe_injective h)

/-- Two affine lines with the same underlying set of points are equal. -/
theorem ext_set {ℓ₁ ℓ₂ : AffineLine E} (h : (ℓ₁ : Set E) = (ℓ₂ : Set E)) : ℓ₁ = ℓ₂ :=
  SetLike.coe_injective h

/-- The underlying affine subspace of an affine line is not `⊥`. -/
theorem toAffineSubspace_ne_bot (ℓ : AffineLine E) : ℓ.toAffineSubspace ≠ ⊥ := fun hbot ↦ by
  have h0 : Module.finrank ℝ ℓ.toAffineSubspace.direction = 0 := by
    rw [hbot, AffineSubspace.direction_bot, finrank_bot]
  have h1 := ℓ.finrank_direction; omega

/-- Every affine line is nonempty. -/
theorem nonempty (ℓ : AffineLine E) : (ℓ : Set E).Nonempty :=
  (AffineSubspace.nonempty_iff_ne_bot ℓ.toAffineSubspace).mpr ℓ.toAffineSubspace_ne_bot

/-- Relative to `p ∈ ℓ`, `x ∈ ℓ` holds iff `x - p ∈ ℓ.toAffineSubspace.direction`. -/
theorem mem_iff_sub_mem_direction {p : E} {ℓ : AffineLine E} (hp : p ∈ ℓ) {x : E} :
    x ∈ ℓ ↔ x - p ∈ ℓ.toAffineSubspace.direction :=
  (AffineSubspace.vsub_right_mem_direction_iff_mem hp x).symm

/-- Translating `p ∈ ℓ` by a direction vector stays on `ℓ`. -/
theorem add_mem_of_mem_direction {p v : E} {ℓ : AffineLine E} (hp : p ∈ ℓ)
    (hv : v ∈ ℓ.toAffineSubspace.direction) : p + v ∈ ℓ := by
  change p + v ∈ ℓ.toAffineSubspace; rw [add_comm]
  exact AffineSubspace.vadd_mem_of_mem_direction hv hp

/-- The difference of two points on `ℓ` lies in `ℓ.toAffineSubspace.direction`. -/
theorem sub_mem_direction {p q : E} {ℓ : AffineLine E} (hp : p ∈ ℓ) (hq : q ∈ ℓ) :
    p - q ∈ ℓ.toAffineSubspace.direction := AffineSubspace.vsub_mem_direction hp hq

/-- Construct the affine line through `p` with nonzero direction vector `u`. -/
def mkLine (p u : E) (hu : u ≠ 0) : AffineLine E where
  toAffineSubspace := AffineSubspace.mk' p (ℝ ∙ u)
  finrank_direction := by rw [AffineSubspace.direction_mk', finrank_span_singleton hu]

/-- The direction of `mkLine p u hu` is `ℝ ∙ u`. -/
@[simp] theorem direction_mkLine (p u : E) (hu : u ≠ 0) :
    (mkLine p u hu).toAffineSubspace.direction = ℝ ∙ u :=
  AffineSubspace.direction_mk' p (ℝ ∙ u)

/-- Membership in `mkLine p u hu` is parameterization by `p + t • u`. -/
@[simp, grind =] theorem mem_mkLine_iff (x p u : E) (hu : u ≠ 0) :
    x ∈ mkLine p u hu ↔ ∃ t : ℝ, x = p + t • u := by
  change x ∈ AffineSubspace.mk' p (ℝ ∙ u) ↔ _
  rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by rw [ht]; abel⟩, fun ⟨t, ht⟩ ↦ ⟨t, by rw [ht]; abel⟩⟩

/-- The basepoint `p` lies on `mkLine p u hu`. -/
theorem self_mem_mkLine (p u : E) (hu : u ≠ 0) : p ∈ mkLine p u hu :=
  (mem_mkLine_iff p p u hu).mpr ⟨0, by simp⟩

/-- Two lines with a common point and the same span-singleton direction are equal. -/
theorem eq_mkLine_of_mem_of_direction_eq {ℓ : AffineLine E} {p u : E} (hp : p ∈ ℓ) (hu : u ≠ 0)
    (hdir : ℓ.toAffineSubspace.direction = ℝ ∙ u) : ℓ = mkLine p u hu :=
  AffineLine.ext ((AffineSubspace.eq_iff_direction_eq_of_mem hp
    (self_mem_mkLine p u hu)).mpr (by rw [hdir, direction_mkLine]))

/-- A line is determined by any point on it and any nonzero vector in its direction. -/
theorem eq_mkLine_of_mem_of_mem_direction {ℓ : AffineLine E} {p u : E} (hp : p ∈ ℓ) (hu : u ≠ 0)
    (hudir : u ∈ ℓ.toAffineSubspace.direction) : ℓ = mkLine p u hu :=
  eq_mkLine_of_mem_of_direction_eq hp hu
    (eq_span_singleton_of_mem_of_finrank_eq_one ℓ.finrank_direction hudir hu)

/-- Two distinct points `p` and `q` on `ℓ` present `ℓ` as `mkLine p (q - p) _`. -/
theorem eq_mkLine_of_mem_of_mem {ℓ : AffineLine E} {p q : E} (hp : p ∈ ℓ) (hq : q ∈ ℓ)
    (hpq : p ≠ q) : ℓ = mkLine p (q - p) (sub_ne_zero.mpr hpq.symm) :=
  eq_mkLine_of_mem_of_mem_direction hp (sub_ne_zero.mpr hpq.symm) (sub_mem_direction hq hp)

end Module

/-- Every affine line in a real inner product space admits a unit direction vector. -/
theorem exists_unit_dir {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℓ : AffineLine E) : ∃ u : E, ‖u‖ = 1 ∧ ℓ.toAffineSubspace.direction = ℝ ∙ u := by
  have hne : ℓ.toAffineSubspace.direction ≠ ⊥ := fun hbot ↦ by
    have := ℓ.finrank_direction
    rw [hbot, finrank_bot] at this; exact absurd this (by decide)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let u : E := ‖v‖⁻¹ • v; have hnorm : ‖u‖ = 1 := norm_smul_inv_norm hv0
  exact ⟨u, hnorm, eq_span_singleton_of_mem_of_finrank_eq_one ℓ.finrank_direction
    (ℓ.toAffineSubspace.direction.smul_mem _ hv)
    (norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero))⟩

section MetricTopology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The unique point of an affine line `ℓ` closest to the origin `0`. -/
noncomputable def footpoint (ℓ : AffineLine E) : E :=
  ℓ.nonempty.some - ℓ.toAffineSubspace.direction.starProjection ℓ.nonempty.some

/-- Definition of `AffineLine.footpoint` via `ℓ.nonempty.some`. -/
theorem footpoint_def (ℓ : AffineLine E) : ℓ.footpoint =
    ℓ.nonempty.some - ℓ.toAffineSubspace.direction.starProjection ℓ.nonempty.some := rfl

/-- `ℓ.footpoint` is independent of the choice of point `p ∈ ℓ`. -/
theorem footpoint_eq_sub_starProjection {ℓ : AffineLine E} {p : E} (hp : p ∈ ℓ) :
    ℓ.footpoint = p - ℓ.toAffineSubspace.direction.starProjection p := by
  rw [footpoint_def, sub_eq_sub_iff_sub_eq_sub, ← map_sub,
    Submodule.starProjection_eq_self_iff.mpr (sub_mem_direction ℓ.nonempty.some_mem hp)]

/-- `ℓ.footpoint` lies on `ℓ`. -/
theorem footpoint_mem (ℓ : AffineLine E) : ℓ.footpoint ∈ ℓ := by
  rw [footpoint_def, sub_eq_add_neg]
  exact add_mem_of_mem_direction ℓ.nonempty.some_mem
    (Submodule.neg_mem _ (Submodule.starProjection_apply_mem _ _))

/-- The orthogonal projection of `ℓ.footpoint` onto the direction of `ℓ` is `0`. -/
@[simp] theorem starProjection_footpoint (ℓ : AffineLine E) :
    ℓ.toAffineSubspace.direction.starProjection ℓ.footpoint = 0 := by
  rw [footpoint_def, map_sub,
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _), sub_self]

/-- `ℓ.footpoint` minimizes the norm among all points of `ℓ`. -/
theorem norm_footpoint_le {ℓ : AffineLine E} {p : E} (hp : p ∈ ℓ) : ‖ℓ.footpoint‖ ≤ ‖p‖ := by
  rw [footpoint_eq_sub_starProjection hp, ← Submodule.starProjection_orthogonal_val]
  exact Submodule.norm_starProjection_apply_le _ p

/-- Footpoint formula for `mkLine p u hu`. -/
theorem footpoint_mkLine (p u : E) (hu : u ≠ 0) :
    (mkLine p u hu).footpoint = p - (ℝ ∙ u).starProjection p := by
  rw [footpoint_eq_sub_starProjection (self_mem_mkLine p u hu), direction_mkLine]

/-- Orthogonal projection onto the direction of `ℓ`. -/
noncomputable def dirProj (ℓ : AffineLine E) : E →L[ℝ] E :=
  ℓ.toAffineSubspace.direction.starProjection

/-- Definition of `AffineLine.dirProj`. -/
theorem dirProj_def (ℓ : AffineLine E) :
    ℓ.dirProj = ℓ.toAffineSubspace.direction.starProjection := rfl

/-- Pointwise action of `ℓ.dirProj`. -/
theorem dirProj_apply (ℓ : AffineLine E) (x : E) :
    ℓ.dirProj x = ℓ.toAffineSubspace.direction.starProjection x := rfl

/-- `ℓ.dirProj` vanishes on `ℓ.footpoint`. -/
@[simp] theorem dirProj_footpoint (ℓ : AffineLine E) : ℓ.dirProj ℓ.footpoint = 0 :=
  ℓ.starProjection_footpoint

/-- `ℓ.dirProj` on `mkLine p u hu` is `(ℝ ∙ u).starProjection`. -/
@[simp] theorem dirProj_mkLine (p u : E) (hu : u ≠ 0) :
    (mkLine p u hu).dirProj = (ℝ ∙ u).starProjection := by rw [dirProj_def, direction_mkLine]

/-- The canonical embedding `ℓ ↦ (ℓ.footpoint, ℓ.dirProj)` into `E × (E →L[ℝ] E)`. -/
noncomputable def toFootProj (ℓ : AffineLine E) : E × (E →L[ℝ] E) := (ℓ.footpoint, ℓ.dirProj)

/-- Definition of `AffineLine.toFootProj`. -/
theorem toFootProj_def (ℓ : AffineLine E) : ℓ.toFootProj = (ℓ.footpoint, ℓ.dirProj) := rfl

/-- First coordinate of `ℓ.toFootProj`. -/
@[simp] theorem fst_toFootProj (ℓ : AffineLine E) : ℓ.toFootProj.1 = ℓ.footpoint := rfl

/-- Second coordinate of `ℓ.toFootProj`. -/
@[simp] theorem snd_toFootProj (ℓ : AffineLine E) : ℓ.toFootProj.2 = ℓ.dirProj := rfl

/-- `toFootProj` uniquely determines an affine line from its footpoint and direction projection. -/
theorem toFootProj_injective : Function.Injective (toFootProj (E := E)) := by
  intro ℓ₁ ℓ₂ h
  have hfoot : ℓ₁.footpoint = ℓ₂.footpoint := congrArg Prod.fst h
  have hproj : ℓ₁.dirProj = ℓ₂.dirProj := congrArg Prod.snd h
  have hdir : ℓ₁.toAffineSubspace.direction = ℓ₂.toAffineSubspace.direction := by
    have hr := congrArg (fun f : E →L[ℝ] E ↦ LinearMap.range (f : E →ₗ[ℝ] E)) hproj
    simpa only [dirProj_def, Submodule.range_starProjection] using hr
  exact AffineLine.ext ((AffineSubspace.eq_iff_direction_eq_of_mem ℓ₁.footpoint_mem
    (hfoot ▸ ℓ₂.footpoint_mem)).mpr hdir)

/-- Canonical metric space structure on `AffineLine E` induced by `toFootProj`. -/
noncomputable instance instMetricSpace : MetricSpace (AffineLine E) :=
  MetricSpace.induced toFootProj toFootProj_injective inferInstance

/-- Distance formula on `AffineLine E`. -/
theorem dist_def (ℓ₁ ℓ₂ : AffineLine E) : dist ℓ₁ ℓ₂ = dist ℓ₁.toFootProj ℓ₂.toFootProj := rfl

/-- `toFootProj` is a topological inducing map for the induced metric space on `AffineLine E`. -/
theorem isInducing_toFootProj : Topology.IsInducing (toFootProj (E := E)) :=
  IsUniformInducing.isInducing ⟨rfl⟩

/-- `toFootProj` is continuous. -/
theorem continuous_toFootProj : Continuous (toFootProj (E := E)) := isInducing_toFootProj.continuous

/-- `footpoint` is continuous on `AffineLine E`. -/
theorem continuous_footpoint : Continuous (footpoint (E := E)) :=
  continuous_fst.comp continuous_toFootProj

/-- `dirProj` is continuous on `AffineLine E`. -/
theorem continuous_dirProj : Continuous (dirProj (E := E)) :=
  continuous_snd.comp continuous_toFootProj

/-- `mkLine` is continuous in `(p, u)` on `{(p, u) : E × E | u ≠ 0}`. -/
theorem continuous_mkLine :
    Continuous (fun q : { q : E × E // q.2 ≠ 0 } ↦ mkLine q.1.1 q.1.2 q.2) := by
  rw [isInducing_toFootProj.continuous_iff]
  have hp := continuous_fst.comp (continuous_subtype_val (p := fun q : E × E ↦ q.2 ≠ 0))
  have hu := continuous_snd.comp (continuous_subtype_val (p := fun q : E × E ↦ q.2 ≠ 0))
  have hnz : ∀ q : { q : E × E // q.2 ≠ 0 }, ‖q.1.2‖ ^ 2 ≠ 0 :=
    fun q ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr q.2)
  refine Continuous.prodMk ?_ (continuous_clm_apply.mpr fun y ↦ ?_)
  · rw [show (fun q : { q : E × E // q.2 ≠ 0 } ↦ (mkLine q.1.1 q.1.2 q.2).footpoint) =
        fun q ↦ q.1.1 - (⟪q.1.2, q.1.1⟫ / ‖q.1.2‖ ^ 2) • q.1.2 from funext fun q ↦ by
      rw [footpoint_mkLine, Submodule.starProjection_singleton]; rfl]
    exact hp.sub ((Continuous.div (hu.inner hp) (hu.norm.pow 2) hnz).smul hu)
  · rw [show (fun q : { q : E × E // q.2 ≠ 0 } ↦ (mkLine q.1.1 q.1.2 q.2).dirProj y) =
        fun q ↦ (⟪q.1.2, y⟫ / ‖q.1.2‖ ^ 2) • q.1.2 from funext fun q ↦ by
      rw [dirProj_mkLine, Submodule.starProjection_singleton]; rfl]
    exact (Continuous.div (hu.inner continuous_const) (hu.norm.pow 2) hnz).smul hu

/-- `mkLine` is continuous on `E × Metric.sphere (0 : E) 1`. -/
theorem continuous_mkLine_sphere : Continuous (fun q : E × Metric.sphere (0 : E) 1 ↦
    mkLine q.1 q.2.1 (ne_zero_of_mem_unit_sphere q.2)) :=
  continuous_mkLine.comp ((continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk fun q ↦
    ne_zero_of_mem_unit_sphere q.2)

/-- The set of affine lines hitting a compact set `K` is compact in `AffineLine E`. -/
theorem isCompact_hitting {K : Set E} (hK : IsCompact K) :
    IsCompact {ℓ : AffineLine E | ((ℓ : Set E) ∩ K).Nonempty} := by
  have hsphere : CompactSpace (Metric.sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have himg_eq : {ℓ : AffineLine E | ((ℓ : Set E) ∩ K).Nonempty} =
      (fun q : E × Metric.sphere (0 : E) 1 ↦ mkLine q.1 q.2.1 (ne_zero_of_mem_unit_sphere q.2)) ''
        (K ×ˢ (Set.univ : Set (Metric.sphere (0 : E) 1))) := by
    ext ℓ
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_univ, and_true, Prod.exists]
    refine ⟨fun ⟨p, hpℓ, hpK⟩ ↦ ?_, fun ⟨p, ⟨u, _⟩, hpK, h⟩ ↦ h ▸ ⟨p, self_mem_mkLine p u _, hpK⟩⟩
    obtain ⟨u, hu_norm, hu_dir⟩ := ℓ.exists_unit_dir
    have hu_sph : u ∈ Metric.sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr hu_norm
    exact ⟨p, ⟨u, hu_sph⟩, hpK, (eq_mkLine_of_mem_of_direction_eq hpℓ
      (ne_zero_of_mem_unit_sphere ⟨u, hu_sph⟩) hu_dir).symm⟩
  rw [himg_eq]; exact (hK.prod isCompact_univ).image continuous_mkLine_sphere

end MetricTopology

end AffineLine

end AffineLineCore

section PointLineDist

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Euclidean distance from a point `y : E` to an affine line `ℓ : AffineLine E`. -/
noncomputable def ptLineDist (y : E) (ℓ : AffineLine E) : ℝ :=
  ‖(y - ℓ.footpoint) - ℓ.dirProj (y - ℓ.footpoint)‖

/-- Definitional formula for `ptLineDist`. -/
theorem ptLineDist_def (y : E) (ℓ : AffineLine E) :
    ptLineDist y ℓ = ‖(y - ℓ.footpoint) - ℓ.dirProj (y - ℓ.footpoint)‖ := rfl

/-- Formula for `ptLineDist y ℓ` relative to any point `p ∈ ℓ`. -/
theorem ptLineDist_eq_norm_sub_starProjection {y p : E} {ℓ : AffineLine E} (hp : p ∈ ℓ) :
    ptLineDist y ℓ = ‖(y - p) - ℓ.dirProj (y - p)‖ := by
  rw [ptLineDist_def]
  have hproj : ℓ.dirProj (p - ℓ.footpoint) = p - ℓ.footpoint :=
    Submodule.starProjection_eq_self_iff.mpr (AffineLine.sub_mem_direction hp ℓ.footpoint_mem)
  rw [show (y - ℓ.footpoint) - ℓ.dirProj (y - ℓ.footpoint) = (y - p) - ℓ.dirProj (y - p) by
    rw [show y - ℓ.footpoint = (y - p) + (p - ℓ.footpoint) by abel, map_add, hproj]; abel]

/-- `ptLineDist` is jointly continuous on `E × AffineLine E`. -/
theorem ptLineDist_continuous : Continuous (fun p : E × AffineLine E ↦ ptLineDist p.1 p.2) :=
  have hdiff : Continuous (fun p : E × AffineLine E ↦ p.1 - p.2.footpoint) :=
    continuous_fst.sub (AffineLine.continuous_footpoint.comp continuous_snd)
  (hdiff.sub ((AffineLine.continuous_dirProj.comp continuous_snd).clm_apply hdiff)).norm

/-- `ptLineDist y ℓ` is always nonnegative. -/
theorem ptLineDist_nonneg (y : E) (ℓ : AffineLine E) : 0 ≤ ptLineDist y ℓ := norm_nonneg _

/-- `ptLineDist y ℓ = 0` if and only if `y ∈ ℓ`. -/
@[simp] theorem ptLineDist_eq_zero_iff (y : E) (ℓ : AffineLine E) : ptLineDist y ℓ = 0 ↔ y ∈ ℓ := by
  rw [ptLineDist_def, norm_eq_zero, sub_eq_zero, eq_comm, AffineLine.dirProj_apply,
    Submodule.starProjection_eq_self_iff, ← AffineLine.mem_iff_sub_mem_direction ℓ.footpoint_mem]

/-- `ptLineDist` is `1`-Lipschitz in its point argument. -/
theorem ptLineDist_sub_ptLineDist_le_dist (x y : E) (ℓ : AffineLine E) :
    ptLineDist y ℓ - ptLineDist x ℓ ≤ dist y x := by
  let P := ℓ.toAffineSubspace.directionᗮ.starProjection
  have hr (z : E) : (z - ℓ.footpoint) - ℓ.dirProj (z - ℓ.footpoint) = P (z - ℓ.footpoint) := by
    rw [AffineLine.dirProj_apply, Submodule.starProjection_orthogonal_val]
  rw [ptLineDist_def, ptLineDist_def, hr y, hr x]
  calc ‖P (y - ℓ.footpoint)‖ - ‖P (x - ℓ.footpoint)‖
      ≤ ‖P (y - ℓ.footpoint) - P (x - ℓ.footpoint)‖ := norm_sub_norm_le _ _
    _ = ‖P (y - x)‖ := by rw [← map_sub, sub_sub_sub_cancel_right]
    _ ≤ ‖y - x‖ := Submodule.norm_starProjection_apply_le _ _
    _ = dist y x := (dist_eq_norm y x).symm

/-- `ptLineDist y ℓ` is bounded above by `dist y z` for every `z ∈ ℓ`. -/
theorem ptLineDist_le_dist (y : E) {ℓ : AffineLine E} {z : E} (hz : z ∈ ℓ) :
    ptLineDist y ℓ ≤ dist y z := by
  have h := ptLineDist_sub_ptLineDist_le_dist z y ℓ
  rw [(ptLineDist_eq_zero_iff z ℓ).mpr hz, sub_zero] at h; exact h

/-- There exists a point `z ∈ ℓ` whose distance to `y` equals `ptLineDist y ℓ`. -/
theorem exists_mem_dist_eq_ptLineDist (y : E) (ℓ : AffineLine E) :
    ∃ z ∈ ℓ, dist y z = ptLineDist y ℓ :=
  ⟨ℓ.footpoint + ℓ.dirProj (y - ℓ.footpoint), AffineLine.add_mem_of_mem_direction
    ℓ.footpoint_mem (Submodule.starProjection_apply_mem _ _), by
    rw [dist_eq_norm, ptLineDist_def, show y - (ℓ.footpoint + ℓ.dirProj (y - ℓ.footpoint)) =
      (y - ℓ.footpoint) - ℓ.dirProj (y - ℓ.footpoint) by abel]⟩

/-- `ptLineDist y ℓ` equals `Metric.infDist y (ℓ : Set E)`. -/
theorem ptLineDist_eq_infDist (y : E) (ℓ : AffineLine E) :
    ptLineDist y ℓ = Metric.infDist y (ℓ : Set E) := by
  obtain ⟨z₀, hz₀, hdz₀⟩ := exists_mem_dist_eq_ptLineDist y ℓ
  exact le_antisymm ((Metric.le_infDist ℓ.nonempty).mpr fun z hz ↦ ptLineDist_le_dist y hz)
    (hdz₀ ▸ Metric.infDist_le_dist_of_mem hz₀)

/-- Minimum distance from a set `K : Set E` to an affine line `ℓ : AffineLine E`. -/
noncomputable def lineDist (K : Set E) (ℓ : AffineLine E) : ℝ :=
  sInf ((fun y ↦ ptLineDist y ℓ) '' K)

/-- Definitional formula for `lineDist`. -/
theorem lineDist_def (K : Set E) (ℓ : AffineLine E) :
    lineDist K ℓ = sInf ((fun y ↦ ptLineDist y ℓ) '' K) := rfl

/-- `lineDist K ℓ` is always nonnegative. -/
theorem lineDist_nonneg (K : Set E) (ℓ : AffineLine E) : 0 ≤ lineDist K ℓ :=
  Real.sInf_nonneg fun _ ⟨y, _, hy⟩ ↦ hy ▸ ptLineDist_nonneg y ℓ

/-- `lineDist K ℓ` is at most `ptLineDist y ℓ` for every `y ∈ K`. -/
theorem lineDist_le_ptLineDist {K : Set E} {y : E} (hy : y ∈ K) (ℓ : AffineLine E) :
    lineDist K ℓ ≤ ptLineDist y ℓ :=
  csInf_le ⟨0, fun _ ⟨z, _, hz⟩ ↦ hz ▸ ptLineDist_nonneg z ℓ⟩ ⟨y, hy, rfl⟩

/-- A nonempty compact set `K` attains its minimum distance `lineDist K ℓ` to a line `ℓ`. -/
theorem exists_mem_ptLineDist_eq_lineDist {K : Set E} (hKne : K.Nonempty) (hK : IsCompact K)
    (ℓ : AffineLine E) : ∃ y ∈ K, ptLineDist y ℓ = lineDist K ℓ := by
  obtain ⟨y₀, hy₀, hy₀_min⟩ := hK.exists_isMinOn hKne
    (ptLineDist_continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  exact ⟨y₀, hy₀, le_antisymm (le_csInf (hKne.image _) fun _ ⟨y, hy, hyr⟩ ↦ hyr ▸ hy₀_min hy)
    (lineDist_le_ptLineDist hy₀ ℓ)⟩

/-- For a nonempty compact set `K`, `lineDist K` is continuous on `AffineLine E`. -/
theorem continuous_lineDist {K : Set E} (hKne : K.Nonempty) (hK : IsCompact K) :
    Continuous (lineDist K) := by
  rw [Metric.continuous_iff]; intro ℓ₀ ε hε
  have hcov : ∀ y : K, ∃ (U : Set E) (V : Set (AffineLine E)), IsOpen U ∧ y.1 ∈ U ∧ IsOpen V ∧
      ℓ₀ ∈ V ∧ ∀ y' ∈ U, ∀ ℓ' ∈ V, |ptLineDist y' ℓ' - ptLineDist y.1 ℓ₀| < ε / 2 := fun y ↦ by
    have hcont : ContinuousAt (fun p : E × AffineLine E ↦ ptLineDist p.1 p.2) (y.1, ℓ₀) :=
      ptLineDist_continuous.continuousAt
    obtain ⟨δ, hδ, hδb⟩ := (Metric.continuousAt_iff.mp hcont) (ε / 2) (half_pos hε)
    refine ⟨Metric.ball y.1 δ, Metric.ball ℓ₀ δ, Metric.isOpen_ball, Metric.mem_ball_self hδ,
      Metric.isOpen_ball, Metric.mem_ball_self hδ, fun y' hy' ℓ' hℓ' ↦ ?_⟩
    have hdist : dist (y', ℓ') (y.1, ℓ₀) < δ := by
      rw [Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp hy') (Metric.mem_ball.mp hℓ')
    simpa [Real.dist_eq] using hδb hdist
  choose U V hU_open hyU hV_open hℓ₀V hUV_bound using hcov
  obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover U hU_open fun y hy ↦
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyU ⟨y, hy⟩⟩
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp
    (isOpen_biInter_finset fun y _ ↦ hV_open y) ℓ₀ (Set.mem_biInter fun y _ ↦ hℓ₀V y)
  refine ⟨δ, hδ, fun ℓ hℓ ↦ ?_⟩
  have hpt : ∀ y ∈ K, |ptLineDist y ℓ - ptLineDist y ℓ₀| < ε := fun y hy ↦ by
    obtain ⟨y₁, hy₁t, hyU₁⟩ := Set.mem_iUnion₂.mp (ht_cov hy)
    have h1 := hUV_bound y₁ y hyU₁ ℓ (Set.mem_iInter₂.mp (hball_sub hℓ) y₁ hy₁t)
    have h2 := hUV_bound y₁ y hyU₁ ℓ₀ (hℓ₀V y₁)
    have hle := abs_sub_le (ptLineDist y ℓ) (ptLineDist y₁.1 ℓ₀) (ptLineDist y ℓ₀)
    rw [abs_sub_comm (ptLineDist y₁.1 ℓ₀)] at hle; linarith
  obtain ⟨y₀, hy₀K, _⟩ := exists_mem_ptLineDist_eq_lineDist hKne hK ℓ₀
  obtain ⟨y₁, hy₁K, _⟩ := exists_mem_ptLineDist_eq_lineDist hKne hK ℓ
  have h0 := (abs_lt.mp (hpt y₀ hy₀K)).2; have h1 := (abs_lt.mp (hpt y₁ hy₁K)).1
  have hl0 := lineDist_le_ptLineDist hy₀K ℓ; have hl1 := lineDist_le_ptLineDist hy₁K ℓ₀
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- A nonempty compact set `K` has positive `lineDist K ℓ` iff `K` is disjoint from `ℓ`. -/
theorem lineDist_pos_iff_disjoint {K : Set E} (hKne : K.Nonempty) (hK : IsCompact K)
    (ℓ : AffineLine E) : 0 < lineDist K ℓ ↔ Disjoint K (ℓ : Set E) := by
  refine ⟨fun hpos ↦ Set.disjoint_left.mpr fun y hyK hyℓ ↦ ?_, fun hdisj ↦ ?_⟩
  · have hle := lineDist_le_ptLineDist hyK ℓ
    rw [(ptLineDist_eq_zero_iff y ℓ).mpr hyℓ] at hle; linarith
  · obtain ⟨y, hyK, hy_eq⟩ := exists_mem_ptLineDist_eq_lineDist hKne hK ℓ
    rw [← hy_eq]; refine lt_of_le_of_ne (ptLineDist_nonneg y ℓ) fun hzero ↦ ?_
    rw [eq_comm, ptLineDist_eq_zero_iff] at hzero; exact Set.disjoint_left.mp hdisj hyK hzero

/-- If `r < lineDist K ℓ`, `K + Metric.closedBall 0 r` is disjoint from `ℓ`. -/
theorem disjoint_add_closedBall_of_lt_lineDist {K : Set E} {ℓ : AffineLine E} {r : ℝ}
    (hr : r < lineDist K ℓ) : Disjoint (K + Metric.closedBall 0 r) (ℓ : Set E) := by
  rw [Set.disjoint_left]; rintro x ⟨k, hk, b, hb, rfl⟩ hxℓ
  have hle1 := lineDist_le_ptLineDist hk ℓ; have hle2 := ptLineDist_le_dist k hxℓ
  have hdist : dist k (k + b) = ‖b‖ := by rw [dist_eq_norm]; simp
  have hb_norm : ‖b‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
  linarith

/-- Any two disjoint affine lines in a finite-dimensional real inner product space are separated
by a strictly positive distance `δ > 0`. -/
theorem exists_pos_dist_of_disjoint (ℓ₁ ℓ₂ : AffineLine E)
    (h : Disjoint (ℓ₁ : Set E) (ℓ₂ : Set E)) :
    ∃ δ > 0, ∀ p ∈ (ℓ₁ : Set E), ∀ q ∈ (ℓ₂ : Set E), δ ≤ dist p q := by
  obtain ⟨p₁, hp₁⟩ := ℓ₁.nonempty; obtain ⟨p₂, hp₂⟩ := ℓ₂.nonempty
  let W : Submodule ℝ E := ℓ₁.toAffineSubspace.direction ⊔ ℓ₂.toAffineSubspace.direction
  refine ⟨‖Wᗮ.starProjection (p₁ - p₂)‖, lt_of_le_of_ne (norm_nonneg _) fun hzero ↦ ?_,
    fun p hp q hq ↦ ?_⟩
  · have hproj0 : Wᗮ.starProjection (p₁ - p₂) = 0 := norm_eq_zero.mp hzero.symm
    rw [Submodule.starProjection_orthogonal_val, sub_eq_zero, eq_comm,
      Submodule.starProjection_eq_self_iff] at hproj0
    obtain ⟨d₁, hd₁, d₂, hd₂, hd_sum⟩ := Submodule.mem_sup.mp hproj0
    exact Set.disjoint_left.mp h ((show p₂ + d₂ = p₁ + (-d₁) by
      rw [eq_sub_of_add_eq' hd_sum]; abel) ▸ AffineLine.add_mem_of_mem_direction hp₁
      (Submodule.neg_mem _ hd₁)) (AffineLine.add_mem_of_mem_direction hp₂ hd₂)
  · have hdiff_W : (p - q) - (p₁ - p₂) ∈ W := by
      rw [show (p - q) - (p₁ - p₂) = (p - p₁) - (q - p₂) by abel]
      exact W.sub_mem (Submodule.mem_sup_left (AffineLine.sub_mem_direction hp hp₁))
        (Submodule.mem_sup_right (AffineLine.sub_mem_direction hq hp₂))
    have hproj_eq : Wᗮ.starProjection (p - q) = Wᗮ.starProjection (p₁ - p₂) := by
      rw [← sub_eq_zero, ← map_sub, Submodule.starProjection_orthogonal_val,
        Submodule.starProjection_eq_self_iff.mpr hdiff_W, sub_self]
    calc ‖Wᗮ.starProjection (p₁ - p₂)‖ = ‖Wᗮ.starProjection (p - q)‖ := by rw [← hproj_eq]
      _ ≤ ‖p - q‖ := Submodule.norm_starProjection_apply_le _ _
      _ = dist p q := (dist_eq_norm p q).symm

end PointLineDist

section GeneralPosition

/-- A finite set `L` of affine lines in `EuclideanSpace ℝ (Fin d)` is in *general position* if
distinct lines are disjoint, any at most `d` lines have linearly independent directions, and any
nonempty `S ⊆ L` has `vectorSpan` of dimension `min d (2 * S.card - 1)`. -/
def LinesInGeneralPosition {d : ℕ} (L : Finset (AffineLine (EuclideanSpace ℝ (Fin d)))) : Prop :=
  (L : Set (AffineLine (EuclideanSpace ℝ (Fin d)))).Pairwise
      (fun ℓ₁ ℓ₂ ↦ Disjoint (ℓ₁ : Set (EuclideanSpace ℝ (Fin d)))
        (ℓ₂ : Set (EuclideanSpace ℝ (Fin d)))) ∧
    (∀ S ⊆ L, S.card ≤ d → ∀ u : S → EuclideanSpace ℝ (Fin d),
      (∀ s, u s ≠ 0 ∧ u s ∈ s.1.toAffineSubspace.direction) → LinearIndependent ℝ u) ∧
    (∀ S ⊆ L, S.Nonempty → Module.finrank ℝ
      (vectorSpan ℝ (⋃ ℓ ∈ S, (ℓ : Set (EuclideanSpace ℝ (Fin d))))) = min d (2 * S.card - 1))

/-- Definitional expansion of `LinesInGeneralPosition`. -/
theorem linesInGeneralPosition_def {d : ℕ} (L : Finset (AffineLine (EuclideanSpace ℝ (Fin d)))) :
    LinesInGeneralPosition L ↔
      (L : Set (AffineLine (EuclideanSpace ℝ (Fin d)))).Pairwise
          (fun ℓ₁ ℓ₂ ↦ Disjoint (ℓ₁ : Set (EuclideanSpace ℝ (Fin d)))
            (ℓ₂ : Set (EuclideanSpace ℝ (Fin d)))) ∧
        (∀ S ⊆ L, S.card ≤ d → ∀ u : S → EuclideanSpace ℝ (Fin d),
          (∀ s, u s ≠ 0 ∧ u s ∈ s.1.toAffineSubspace.direction) → LinearIndependent ℝ u) ∧
        (∀ S ⊆ L, S.Nonempty → Module.finrank ℝ
          (vectorSpan ℝ (⋃ ℓ ∈ S, (ℓ : Set (EuclideanSpace ℝ (Fin d))))) =
            min d (2 * S.card - 1)) := Iff.rfl

/-- Characterization of `LinesInGeneralPosition`. -/
@[simp, grind =] theorem linesInGeneralPosition_iff {d : ℕ}
    (L : Finset (AffineLine (EuclideanSpace ℝ (Fin d)))) :
    LinesInGeneralPosition L ↔
      (L : Set (AffineLine (EuclideanSpace ℝ (Fin d)))).Pairwise
          (fun ℓ₁ ℓ₂ ↦ Disjoint (ℓ₁ : Set (EuclideanSpace ℝ (Fin d)))
            (ℓ₂ : Set (EuclideanSpace ℝ (Fin d)))) ∧
        (∀ S ⊆ L, S.card ≤ d → ∀ u : S → EuclideanSpace ℝ (Fin d),
          (∀ s, u s ≠ 0 ∧ u s ∈ s.1.toAffineSubspace.direction) → LinearIndependent ℝ u) ∧
        (∀ S ⊆ L, S.Nonempty → Module.finrank ℝ
          (vectorSpan ℝ (⋃ ℓ ∈ S, (ℓ : Set (EuclideanSpace ℝ (Fin d))))) =
            min d (2 * S.card - 1)) := linesInGeneralPosition_def L

namespace LinesInGeneralPosition

/-- Any subset of a family of lines in general position is again in general position. -/
theorem subset {d : ℕ} {L₁ L₂ : Finset (AffineLine (EuclideanSpace ℝ (Fin d)))}
    (h : LinesInGeneralPosition L₂) (hsub : L₁ ⊆ L₂) : LinesInGeneralPosition L₁ := by
  rw [linesInGeneralPosition_iff] at h ⊢
  exact ⟨h.1.mono (Finset.coe_subset.mpr hsub), fun S hS ↦ h.2.1 S (hS.trans hsub),
    fun S hS ↦ h.2.2 S (hS.trans hsub)⟩

/-- Distinct lines in a general-position family are disjoint. -/
theorem disjoint_of_ne {d : ℕ} {L : Finset (AffineLine (EuclideanSpace ℝ (Fin d)))}
    (h : LinesInGeneralPosition L) {ℓ₁ ℓ₂ : AffineLine (EuclideanSpace ℝ (Fin d))}
    (h₁ : ℓ₁ ∈ L) (h₂ : ℓ₂ ∈ L) (hne : ℓ₁ ≠ ℓ₂) :
    Disjoint (ℓ₁ : Set (EuclideanSpace ℝ (Fin d))) (ℓ₂ : Set (EuclideanSpace ℝ (Fin d))) :=
  ((linesInGeneralPosition_iff L).mp h).1 h₁ h₂ hne

/-- Any subfamily of size at most `d` has linearly independent direction vectors. -/
theorem linearIndependent_of_card_le {d : ℕ} {L : Finset (AffineLine (EuclideanSpace ℝ (Fin d)))}
    (h : LinesInGeneralPosition L) {S : Finset (AffineLine (EuclideanSpace ℝ (Fin d)))}
    (hS : S ⊆ L) (hcard : S.card ≤ d) {u : S → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ s, u s ≠ 0 ∧ u s ∈ s.1.toAffineSubspace.direction) : LinearIndependent ℝ u :=
  ((linesInGeneralPosition_iff L).mp h).2.1 S hS hcard u hu

/-- The `vectorSpan` of any nonempty subfamily `S ⊆ L` has dimension `min d (2 * S.card - 1)`. -/
theorem finrank_vectorSpan {d : ℕ} {L : Finset (AffineLine (EuclideanSpace ℝ (Fin d)))}
    (h : LinesInGeneralPosition L) {S : Finset (AffineLine (EuclideanSpace ℝ (Fin d)))}
    (hS : S ⊆ L) (hne : S.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ (⋃ ℓ ∈ S, (ℓ : Set (EuclideanSpace ℝ (Fin d))))) =
      min d (2 * S.card - 1) := ((linesInGeneralPosition_iff L).mp h).2.2 S hS hne

end LinesInGeneralPosition

section PerturbationHelpers

private lemma sdiff_biUnion_proper_affineSubspace_open_and_nonempty {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) (hUne : U.Nonempty) {ι : Type*} (s : Finset ι)
    (A : ι → AffineSubspace ℝ E) (hA : ∀ i ∈ s, A i ≠ ⊤) :
    IsOpen (U \ ⋃ i ∈ s, (A i : Set E)) ∧ (U \ ⋃ i ∈ s, (A i : Set E)).Nonempty := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ⟨hU, hUne⟩
  | insert a s _ ih =>
    obtain ⟨hW_open, hW_ne⟩ := ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    rw [show (U \ ⋃ i ∈ insert a s, (A i : Set E)) = (U \ ⋃ i ∈ s, (A i : Set E)) \ (A a : Set E)
      by ext z; simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_insert, exists_prop,
        or_and_right, exists_or, not_or, exists_eq_left]; tauto]
    have hclosed : IsClosed (A a : Set E) := by
      rcases (A a : Set E).eq_empty_or_nonempty with hemp | ⟨p, hp⟩
      · exact hemp ▸ isClosed_empty
      · rw [show (A a : Set E) = (fun z : E ↦ z - p) ⁻¹' ((A a).direction : Set E) from Set.ext
          fun z ↦ by simp only [Set.mem_preimage, SetLike.mem_coe, ← vsub_eq_sub]; exact
            ⟨fun hz ↦ (A a).vsub_mem_direction hz hp,
              fun hv ↦ by simpa using (A a).vadd_mem_of_mem_direction hv hp⟩]
        exact (A a).direction.isClosed_of_finiteDimensional.preimage
          (continuous_id.sub continuous_const)
    refine ⟨hW_open.sdiff hclosed, ?_⟩
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hint : interior (A a : Set E) = ∅ := by
      by_contra hne; obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
      exact hA a (Finset.mem_insert_self a s) <| top_unique <| (isOpen_interior.affineSpan_eq_top
        ⟨x, hx⟩) ▸ (affineSpan_mono ℝ interior_subset).trans_eq (AffineSubspace.affineSpan_coe _)
    have hsub := interior_maximal hemp hW_open
    rw [hint, Set.subset_empty_iff] at hsub; exact hW_ne.ne_empty hsub

private lemma mk'_ne_top_of_finrank_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : E) {W : Submodule ℝ E}
    (hW : Module.finrank ℝ W < Module.finrank ℝ E) : AffineSubspace.mk' p W ≠ ⊤ := fun htop ↦ by
  have hdir := congrArg AffineSubspace.direction htop
  rw [AffineSubspace.direction_mk', AffineSubspace.direction_top] at hdir
  rw [hdir, finrank_top] at hW; exact lt_irrefl _ hW

private lemma finrank_sup_span_singleton_of_notMem {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (W : Submodule ℝ E) {v : E} (hv : v ∉ W) :
    Module.finrank ℝ ↥(W ⊔ (ℝ ∙ v)) = Module.finrank ℝ W + 1 := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (ℝ ∙ v)
  rw [disjoint_iff.mp (Submodule.disjoint_span_singleton.mpr (fun h ↦ absurd h hv)),
    finrank_bot, add_zero, finrank_span_singleton (fun (h : v = 0) ↦ hv (h ▸ W.zero_mem))] at hsup
  exact hsup

private lemma vectorSpan_insert_line {E : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq (AffineLine E)] (T : Finset (AffineLine E)) (p₀ p u : E) (hu : u ≠ 0)
    (hp₀ : p₀ ∈ ⋃ ℓ ∈ T, (ℓ : Set E)) :
    vectorSpan ℝ (⋃ ℓ ∈ insert (AffineLine.mkLine p u hu) T, (ℓ : Set E)) =
      (vectorSpan ℝ (⋃ ℓ ∈ T, (ℓ : Set E)) ⊔ (ℝ ∙ u)) ⊔ (ℝ ∙ (p - p₀)) := by
  let ℓnew := AffineLine.mkLine p u hu
  let W : Submodule ℝ E := (vectorSpan ℝ (⋃ ℓ ∈ T, (ℓ : Set E)) ⊔ (ℝ ∙ u)) ⊔ (ℝ ∙ (p - p₀))
  have hU_sub : ⋃ ℓ ∈ T, (ℓ : Set E) ⊆ ⋃ ℓ ∈ insert ℓnew T, (ℓ : Set E) := fun x hx ↦ by
    obtain ⟨ℓ, hℓ, hxℓ⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨ℓ, Finset.mem_insert_of_mem hℓ, hxℓ⟩
  have hp_mem : p ∈ ⋃ ℓ ∈ insert ℓnew T, (ℓ : Set E) :=
    Set.mem_iUnion₂.mpr ⟨ℓnew, Finset.mem_insert_self _ _, AffineLine.self_mem_mkLine p u hu⟩
  have hpu_mem : p + u ∈ ⋃ ℓ ∈ insert ℓnew T, (ℓ : Set E) := Set.mem_iUnion₂.mpr
    ⟨ℓnew, Finset.mem_insert_self _ _, (AffineLine.mem_mkLine_iff (p + u) p u hu).mpr ⟨1, by simp⟩⟩
  refine le_antisymm ?_ (sup_le (sup_le (vectorSpan_mono ℝ hU_sub)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (by simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hpu_mem hp_mem)))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (by simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hp_mem (hU_sub hp₀))))
  rw [vectorSpan_def, Submodule.span_le]; rintro z ⟨x, hx, y, hy, rfl⟩
  have hmem_p₀ : ∀ w ∈ ⋃ ℓ ∈ insert ℓnew T, (ℓ : Set E), w - p₀ ∈ W := fun w hw ↦ by
    obtain ⟨ℓ, hℓ, hwℓ⟩ := Set.mem_iUnion₂.mp hw
    rcases Finset.mem_insert.mp hℓ with rfl | hℓT
    · obtain ⟨t, rfl⟩ := (AffineLine.mem_mkLine_iff w p u hu).mp hwℓ
      rw [show (p + t • u) - p₀ = t • u + (p - p₀) by abel]
      exact W.add_mem (Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.smul_mem _ t (Submodule.mem_span_singleton_self u))))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (p - p₀)))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left
        (vsub_mem_vectorSpan ℝ (Set.mem_iUnion₂.mpr ⟨ℓ, hℓT, hwℓ⟩) hp₀))
  change x - y ∈ W; rw [show x - y = (x - p₀) - (y - p₀) by abel]
  exact W.sub_mem (hmem_p₀ x hx) (hmem_p₀ y hy)

private lemma exists_perturbation_step {d : ℕ} (hd : 3 ≤ d)
    [DecidableEq (AffineLine (EuclideanSpace ℝ (Fin d)))]
    (L₀ : Finset (AffineLine (EuclideanSpace ℝ (Fin d)))) (hgp₀ : LinesInGeneralPosition L₀)
    (p u : EuclideanSpace ℝ (Fin d)) (hu : u ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p_last u_last : EuclideanSpace ℝ (Fin d)) (hu_last : u_last ≠ 0),
      dist p_last p < ε ∧ dist u_last u < ε ∧
      (∀ ℓ ∈ L₀, Disjoint (AffineLine.mkLine p_last u_last hu_last :
        Set (EuclideanSpace ℝ (Fin d))) (ℓ : Set (EuclideanSpace ℝ (Fin d)))) ∧
      LinesInGeneralPosition (insert (AffineLine.mkLine p_last u_last hu_last) L₀) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  have hfin_d : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have hdir_choice : ∀ ℓ : AffineLine E, ∃ v : E, v ≠ 0 ∧ v ∈ ℓ.toAffineSubspace.direction :=
    fun ℓ ↦ let ⟨v, hn, hd⟩ := ℓ.exists_unit_dir
      ⟨v, norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero),
        hd ▸ Submodule.mem_span_singleton_self v⟩
  choose dirOf hdirOf_ne hdirOf_mem using hdir_choice
  let r : ℝ := min ε ‖u‖; have hr : 0 < r := lt_min hε (norm_pos_iff.mpr hu)
  let BadDir := L₀.powerset.filter fun T ↦ T.card < d
  let BadSpan := L₀.powerset.filter fun T ↦ T.Nonempty ∧ 2 * T.card + 1 ≤ d
  let BadHalf := L₀.powerset.filter fun T ↦ T.Nonempty ∧ 2 * T.card = d
  obtain ⟨hU₁_open, hU₁_ne⟩ := sdiff_biUnion_proper_affineSubspace_open_and_nonempty
    Metric.isOpen_ball ⟨u, Metric.mem_ball_self hr⟩ BadDir
    (fun T ↦ AffineSubspace.mk' 0 (Submodule.span ℝ (dirOf '' (T : Set (AffineLine E)))))
    fun T hT ↦ mk'_ne_top_of_finrank_lt 0 <| by
      rw [show dirOf '' (T : Set (AffineLine E)) = (T.image dirOf : Set E) by ext; simp, hfin_d]
      exact (finrank_span_finset_le_card _).trans_lt
        (Finset.card_image_le.trans_lt (Finset.mem_filter.mp hT).2)
  obtain ⟨_, hU₂_ne⟩ := sdiff_biUnion_proper_affineSubspace_open_and_nonempty
    hU₁_open hU₁_ne BadSpan (fun T ↦ AffineSubspace.mk' 0 (vectorSpan ℝ (⋃ ℓ ∈ T, (ℓ : Set E))))
    fun T hT ↦ by
      obtain ⟨hTpow, hTne, _⟩ := Finset.mem_filter.mp hT
      refine mk'_ne_top_of_finrank_lt 0 ?_
      rw [hgp₀.finrank_vectorSpan (Finset.mem_powerset.mp hTpow) hTne, hfin_d]
      have := hTne.card_pos; omega
  obtain ⟨u_last, ⟨hu_last_ball, hu_last_not_dir⟩, hu_last_not_span⟩ := hU₂_ne
  have hu_last_dist : dist u_last u < ε :=
    lt_of_lt_of_le (Metric.mem_ball.mp hu_last_ball) (min_le_left _ _)
  have hu_last_ne : u_last ≠ 0 := fun h0 ↦ lt_irrefl ‖u‖ <| by
    have hlt : dist u_last u < ‖u‖ := (Metric.mem_ball.mp hu_last_ball).trans_le (min_le_right _ _)
    rwa [h0, dist_zero_left] at hlt
  let basePt : Finset (AffineLine E) → E := fun T ↦ if h : T.Nonempty then h.choose.footpoint else 0
  have hbasePt_mem : ∀ {T : Finset (AffineLine E)}, T.Nonempty → basePt T ∈ ⋃ ℓ ∈ T, (ℓ : Set E) :=
    fun {T} hT ↦ by simpa [basePt, hT] using (Set.mem_iUnion₂.mpr
      ⟨hT.choose, hT.choose_spec, hT.choose.footpoint_mem⟩ :
      hT.choose.footpoint ∈ ⋃ ℓ ∈ T, (ℓ : Set E))
  obtain ⟨hP₁_open, hP₁_ne⟩ := sdiff_biUnion_proper_affineSubspace_open_and_nonempty
    Metric.isOpen_ball ⟨p, Metric.mem_ball_self hε⟩ BadSpan
    (fun T ↦ AffineSubspace.mk' (basePt T) (vectorSpan ℝ (⋃ ℓ ∈ T, (ℓ : Set E)) ⊔ (ℝ ∙ u_last)))
    fun T hT ↦ by
      obtain ⟨hTpow, hTne, _⟩ := Finset.mem_filter.mp hT
      refine mk'_ne_top_of_finrank_lt _ ?_; rw [hfin_d]
      rw [finrank_sup_span_singleton_of_notMem _ (fun hm ↦
        hu_last_not_span (Set.mem_iUnion₂.mpr ⟨T, hT, by simpa using hm⟩)),
        hgp₀.finrank_vectorSpan (Finset.mem_powerset.mp hTpow) hTne]; have := hTne.card_pos; omega
  obtain ⟨_, hP₂_ne⟩ := sdiff_biUnion_proper_affineSubspace_open_and_nonempty hP₁_open hP₁_ne
    BadHalf (fun T ↦ AffineSubspace.mk' (basePt T) (vectorSpan ℝ (⋃ ℓ ∈ T, (ℓ : Set E))))
    fun T hT ↦ by
      obtain ⟨hTpow, hTne, _⟩ := Finset.mem_filter.mp hT
      refine mk'_ne_top_of_finrank_lt _ ?_
      rw [hgp₀.finrank_vectorSpan (Finset.mem_powerset.mp hTpow) hTne, hfin_d]
      have := hTne.card_pos; omega
  obtain ⟨p_last, ⟨hp_last_ball, hp_last_not_span⟩, hp_last_not_half⟩ := hP₂_ne
  let ℓ_last := AffineLine.mkLine p_last u_last hu_last_ne
  have hsub_of : ∀ {S}, S ⊆ insert ℓ_last L₀ → ℓ_last ∉ S → S ⊆ L₀ := fun hS hn ℓ hℓ ↦
    (Finset.mem_insert.mp (hS hℓ)).resolve_left fun h ↦ hn (by rw [← h]; exact hℓ)
  have herase_sub : ∀ {S}, S ⊆ insert ℓ_last L₀ → S.erase ℓ_last ⊆ L₀ := fun hS ↦
    hsub_of (fun _ h ↦ hS (Finset.mem_of_mem_erase h)) (Finset.notMem_erase _ _)
  have hdisj_last : ∀ ℓ ∈ L₀, Disjoint (ℓ_last : Set E) (ℓ : Set E) := by
    intro ℓ hℓL₀; let T : Finset (AffineLine E) := {ℓ}
    have hT_bp : T ∈ BadSpan := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hℓL₀),
        Finset.singleton_nonempty ℓ, by simp [T]; omega⟩
    have hV_eq : vectorSpan ℝ (⋃ ℓ' ∈ T, (ℓ' : Set E)) = ℓ.toAffineSubspace.direction := by
      simp [T, AffineSubspace.direction_eq_vectorSpan]; rfl
    have hp_not : p_last - basePt T ∉ ℓ.toAffineSubspace.direction ⊔ (ℝ ∙ u_last) := by
      have hp0 := fun h ↦ hp_last_not_span (Set.mem_iUnion₂.mpr ⟨T, hT_bp, h⟩)
      rwa [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, hV_eq] at hp0
    rw [Set.disjoint_left]; intro x hx_last hx_ℓ
    obtain ⟨t, rfl⟩ := (AffineLine.mem_mkLine_iff x p_last u_last hu_last_ne).mp hx_last
    exact hp_not <| by
      rw [show p_last - basePt T =
        ((p_last + t • u_last) - basePt T) + (-t) • u_last by rw [neg_smul]; abel]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (AffineLine.sub_mem_direction hx_ℓ
        (by simpa [T] using hbasePt_mem (Finset.singleton_nonempty ℓ))))
        (Submodule.mem_sup_right (Submodule.smul_mem _ (-t) (Submodule.mem_span_singleton_self _)))
  refine ⟨p_last, u_last, hu_last_ne, Metric.mem_ball.mp hp_last_ball, hu_last_dist, hdisj_last, ?_⟩
  rw [linesInGeneralPosition_iff]; refine ⟨?_, ?_, ?_⟩
  · intro ℓ₁ h₁ ℓ₂ h₂ hne
    rcases Finset.mem_insert.mp h₁ with rfl | h₁L <;>
      rcases Finset.mem_insert.mp h₂ with rfl | h₂L
    exacts [absurd rfl hne, hdisj_last ℓ₂ h₂L, (hdisj_last ℓ₁ h₁L).symm,
      hgp₀.disjoint_of_ne h₁L h₂L hne]
  · intro S hS hcard w hw
    by_cases hlast : ℓ_last ∈ S
    · let T := S.erase ℓ_last; have hTsub := herase_sub hS
      have hTcard : T.card < d := lt_of_lt_of_le (Finset.card_erase_lt_of_mem hlast) hcard
      let w' : AffineLine E → E := fun s ↦ if hs : s ∈ S then w ⟨s, hs⟩ else dirOf s
      rw [← (funext fun s ↦ by simp [w', s.2] : (fun s : S ↦ w' s.1) = w)]
      change LinearIndepOn ℝ w' (S : Set (AffineLine E))
      rw [show (S : Set (AffineLine E)) = insert ℓ_last (T : Set (AffineLine E)) from by
        rw [← Finset.coe_insert, Finset.insert_erase hlast], linearIndepOn_insert (by simp [T])]
      refine ⟨hgp₀.linearIndependent_of_card_le hTsub hTcard.le fun t ↦ by
        simpa [w', Finset.mem_of_mem_erase t.2] using hw ⟨t.1, Finset.mem_of_mem_erase t.2⟩, ?_⟩
      have hw'_last : w' ℓ_last = w ⟨ℓ_last, hlast⟩ := by simp [w', hlast]
      have hw_last := (hw ⟨ℓ_last, hlast⟩).2; dsimp only [ℓ_last] at hw_last
      rw [AffineLine.direction_mkLine] at hw_last
      obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp (hw'_last.symm ▸ hw_last :
        w' ℓ_last ∈ ℝ ∙ u_last)
      have hα_ne : α ≠ 0 := fun h0 ↦ (hw ⟨ℓ_last, hlast⟩).1 (by
        rw [← hw'_last, ← hα, h0, zero_smul])
      have hspan_le : Submodule.span ℝ (w' '' (T : Set (AffineLine E))) ≤
          Submodule.span ℝ (dirOf '' (T : Set (AffineLine E))) := by
        rw [Submodule.span_le]; rintro _ ⟨t, ht, rfl⟩
        have htS : t ∈ S := Finset.mem_of_mem_erase ht
        have hdir_eq := eq_span_singleton_of_mem_of_finrank_eq_one
          t.finrank_direction (hdirOf_mem t) (hdirOf_ne t)
        obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.mp
          (by simpa [w', htS] using hdir_eq ▸ (hw ⟨t, htS⟩).2 : w' t ∈ ℝ ∙ dirOf t)
        exact hβ ▸ Submodule.smul_mem _ β (Submodule.subset_span (Set.mem_image_of_mem dirOf ht))
      intro hm; have hu_mem := Submodule.smul_mem _ α⁻¹ (hspan_le hm)
      rw [← hα, smul_smul, inv_mul_cancel₀ hα_ne, one_smul] at hu_mem
      exact hu_last_not_dir (Set.mem_iUnion₂.mpr
        ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTsub, hTcard⟩, by simpa using hu_mem⟩)
    · exact hgp₀.linearIndependent_of_card_le (hsub_of hS hlast) hcard hw
  · intro S hS hSne
    by_cases hlast : ℓ_last ∈ S
    · let T := S.erase ℓ_last; have hTsub := herase_sub hS
      have hST : S = insert ℓ_last T := (Finset.insert_erase hlast).symm
      have hScard : S.card = T.card + 1 :=
        hST ▸ Finset.card_insert_of_notMem (Finset.notMem_erase _ _)
      rcases T.eq_empty_or_nonempty with hT_empty | hTne
      · have hS_eq : S = {ℓ_last} := by rw [hST, hT_empty]; rfl
        have hU_eq : (⋃ ℓ ∈ S, (ℓ : Set E)) = (ℓ_last.toAffineSubspace : Set E) := by
          rw [hS_eq]; ext x; simp; rfl
        rw [hU_eq, ← AffineSubspace.direction_eq_vectorSpan, ℓ_last.finrank_direction, hS_eq,
          Finset.card_singleton]; omega
      · have hV_T_rank := hgp₀.finrank_vectorSpan hTsub hTne
        let V_T := vectorSpan ℝ (⋃ ℓ ∈ T, (ℓ : Set E))
        by_cases hT_full : d ≤ 2 * T.card - 1
        · have hVT_top : V_T = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by rw [hfin_d, hV_T_rank]; exact min_eq_left hT_full)
          have hVS_top : vectorSpan ℝ (⋃ ℓ ∈ S, (ℓ : Set E)) = ⊤ := top_unique <|
            hVT_top ▸ vectorSpan_mono ℝ fun x hx ↦ by
              obtain ⟨ℓ, hℓT, hxℓ⟩ := Set.mem_iUnion₂.mp hx
              exact Set.mem_iUnion₂.mpr ⟨ℓ, Finset.mem_of_mem_erase hℓT, hxℓ⟩
          rw [hVS_top, finrank_top, hfin_d, hScard]; omega
        · have hVS_eq : vectorSpan ℝ (⋃ ℓ ∈ S, (ℓ : Set E)) =
              (V_T ⊔ (ℝ ∙ u_last)) ⊔ (ℝ ∙ (p_last - basePt T)) :=
            hST ▸ vectorSpan_insert_line T (basePt T) p_last u_last hu_last_ne (hbasePt_mem hTne)
          have hcard_pos : 1 ≤ T.card := hTne.card_pos
          dsimp only [T] at hV_T_rank hScard hT_full hcard_pos ⊢
          by_cases hT_step : 2 * (S.erase ℓ_last).card + 1 ≤ d
          · have hTB : T ∈ BadSpan :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTsub, hTne, hT_step⟩
            have hp_not : p_last - basePt T ∉ V_T ⊔ (ℝ ∙ u_last) := by
              simpa [AffineSubspace.mem_mk', vsub_eq_sub] using
                fun h ↦ hp_last_not_span (Set.mem_iUnion₂.mpr ⟨T, hTB, h⟩)
            have hu_not : u_last ∉ V_T := fun h ↦
              hu_last_not_span (Set.mem_iUnion₂.mpr ⟨T, hTB, by simpa using h⟩)
            rw [min_eq_right (by omega)] at hV_T_rank
            rw [hVS_eq, finrank_sup_span_singleton_of_notMem _ hp_not,
              finrank_sup_span_singleton_of_notMem _ hu_not, hV_T_rank, hScard,
              min_eq_right (by omega)]; omega
          · have hTB : T ∈ BadHalf :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTsub, hTne, by dsimp [T]; omega⟩
            have hp_not : p_last - basePt T ∉ V_T := by
              simpa [AffineSubspace.mem_mk', vsub_eq_sub] using
                fun h ↦ hp_last_not_half (Set.mem_iUnion₂.mpr ⟨T, hTB, h⟩)
            have hVT_rank_eq : Module.finrank ℝ V_T = d - 1 := by
              rw [hV_T_rank, min_eq_right (by omega)]; omega
            have hstrict : V_T < V_T ⊔ (ℝ ∙ (p_last - basePt T)) := lt_of_le_of_ne le_sup_left
              fun heq ↦ hp_not (by
                rw [heq]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
            have hlt_VS : d - 1 <
                Module.finrank ℝ (vectorSpan ℝ (⋃ ℓ ∈ S, (ℓ : Set (EuclideanSpace ℝ (Fin d))))) :=
              hVT_rank_eq ▸ (Submodule.finrank_lt_finrank_of_lt hstrict).trans_le
                (Submodule.finrank_mono
                  (hVS_eq ▸ sup_le (le_sup_of_le_left le_sup_left) le_sup_right))
            have hle_d : Module.finrank ℝ
                (vectorSpan ℝ (⋃ ℓ ∈ S, (ℓ : Set (EuclideanSpace ℝ (Fin d))))) ≤ d :=
              (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
            rw [hScard, min_eq_left (by omega)]; exact le_antisymm hle_d (by omega)
    · exact hgp₀.finrank_vectorSpan (hsub_of hS hlast) hSne

private lemma exists_perturbation_fin {d n : ℕ} (hd : 3 ≤ d)
    [DecidableEq (AffineLine (EuclideanSpace ℝ (Fin d)))]
    (p u : Fin n → EuclideanSpace ℝ (Fin d)) (hu : ∀ i, u i ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ p' u' : Fin n → EuclideanSpace ℝ (Fin d), ∃ hu' : ∀ i, u' i ≠ 0,
      (∀ i, dist (p' i) (p i) < ε ∧ dist (u' i) (u i) < ε) ∧
      Function.Injective (fun i ↦ AffineLine.mkLine (p' i) (u' i) (hu' i)) ∧
      LinesInGeneralPosition
        (Finset.univ.image fun i ↦ AffineLine.mkLine (p' i) (u' i) (hu' i)) := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
    rw [linesInGeneralPosition_iff]; refine ⟨by simp, fun S hS _ _ _ ↦ ?_, fun S hS hSne ↦ ?_⟩
    · rcases Finset.subset_empty.mp (by simpa using hS) with rfl; exact linearIndependent_empty_type
    · rcases Finset.subset_empty.mp (by simpa using hS) with rfl; exact absurd hSne (by simp)
  | succ n ih =>
    let E := EuclideanSpace ℝ (Fin d)
    obtain ⟨p₀', u₀', hu₀', hdist₀, hinj₀, hgp₀⟩ :=
      ih (fun i ↦ p i.castSucc) (fun i ↦ u i.castSucc) (fun i ↦ hu i.castSucc)
    let ℓ₀' : Fin n → AffineLine E := fun i ↦ AffineLine.mkLine (p₀' i) (u₀' i) (hu₀' i)
    let L₀ : Finset (AffineLine E) := Finset.univ.image ℓ₀'
    obtain ⟨p_last, u_last, hu_last, hp_dist, hu_dist, hdisj_last, hgp_ins⟩ :=
      exists_perturbation_step hd L₀ hgp₀ (p (Fin.last n)) (u (Fin.last n)) (hu (Fin.last n)) hε
    let p' : Fin (n + 1) → E := Fin.lastCases p_last p₀'
    let u' : Fin (n + 1) → E := Fin.lastCases u_last u₀'
    have hu' : ∀ i, u' i ≠ 0 := fun i ↦ by cases i using Fin.lastCases <;> simp [u', hu_last, hu₀']
    let ℓ_last := AffineLine.mkLine p_last u_last hu_last
    let ℓ' : Fin (n + 1) → AffineLine E := fun i ↦ AffineLine.mkLine (p' i) (u' i) (hu' i)
    have hℓ'_cast : ∀ i : Fin n, ℓ' i.castSucc = ℓ₀' i := fun i ↦ by simp [ℓ', ℓ₀', p', u']
    have hℓ'_last : ℓ' (Fin.last n) = ℓ_last := by simp [ℓ', ℓ_last, p', u']
    have hℓ_last_not_L₀ : ℓ_last ∉ L₀ := fun hm ↦ by
      obtain ⟨x, hx⟩ := ℓ_last.nonempty; exact Set.disjoint_left.mp (hdisj_last ℓ_last hm) hx hx
    have hinj' : Function.Injective ℓ' := fun i j hij ↦ by
      cases i using Fin.lastCases <;> cases j using Fin.lastCases
      · rfl
      · rw [hℓ'_last, hℓ'_cast] at hij
        exact absurd (hij ▸ Finset.mem_image_of_mem ℓ₀' (Finset.mem_univ _)) hℓ_last_not_L₀
      · rw [hℓ'_cast, hℓ'_last] at hij
        exact absurd (hij.symm ▸ Finset.mem_image_of_mem ℓ₀' (Finset.mem_univ _)) hℓ_last_not_L₀
      · rw [hℓ'_cast, hℓ'_cast] at hij; exact congrArg Fin.castSucc (hinj₀ hij)
    have himg_eq : Finset.univ.image ℓ' = insert ℓ_last L₀ := by
      ext ℓ; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, L₀]
      refine ⟨?_, fun h ↦ ?_⟩
      · rintro ⟨i, rfl⟩; cases i using Fin.lastCases with
        | last => exact Or.inl hℓ'_last | cast i₀ => exact Or.inr ⟨i₀, (hℓ'_cast i₀).symm⟩
      · rcases h with rfl | ⟨i₀, rfl⟩; exacts [⟨Fin.last n, hℓ'_last⟩, ⟨i₀.castSucc, hℓ'_cast i₀⟩]
    refine ⟨p', u', hu', fun i ↦ ?_, hinj', himg_eq ▸ hgp_ins⟩
    cases i using Fin.lastCases with
    | last => simpa [p', u'] using ⟨hp_dist, hu_dist⟩
    | cast i₀ => simpa [p', u'] using hdist₀ i₀

end PerturbationHelpers

/-- For `d ≥ 3`, any finite family of lines `(p i, u i)` can be perturbed by an arbitrarily small
`ε > 0` into pairwise distinct lines in general position. -/
theorem exists_perturbation_linesInGeneralPosition {d : ℕ} (hd : 3 ≤ d)
    {ι : Type*} [Fintype ι]
    (p u : ι → EuclideanSpace ℝ (Fin d)) (hu : ∀ i, u i ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ p' u' : ι → EuclideanSpace ℝ (Fin d), ∃ hu' : ∀ i, u' i ≠ 0,
      (∀ i, dist (p' i) (p i) < ε ∧ dist (u' i) (u i) < ε) ∧
      Function.Injective (fun i ↦ AffineLine.mkLine (p' i) (u' i) (hu' i)) ∧
      (by classical
        exact LinesInGeneralPosition (d := d)
          (Finset.univ.image fun i ↦ AffineLine.mkLine (p' i) (u' i) (hu' i))) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨p₀', u₀', hu₀', hdist₀, hinj₀, hgp₀⟩ :=
    exists_perturbation_fin hd (p ∘ e.symm) (u ∘ e.symm) (fun j ↦ hu (e.symm j)) hε
  let p' : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ p₀' (e i)
  let u' : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ u₀' (e i)
  have himg_eq : Finset.univ.image (fun i ↦ AffineLine.mkLine (p' i) (u' i) (hu₀' (e i))) =
      Finset.univ.image (fun j ↦ AffineLine.mkLine (p₀' j) (u₀' j) (hu₀' j)) := by
    ext ℓ; simp only [Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩,
      fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa [p', u', e.apply_symm_apply] using hj⟩⟩
  refine ⟨p', u', fun i ↦ hu₀' (e i), fun i ↦ by simpa [p', u'] using hdist₀ (e i),
    fun i₁ i₂ h ↦ e.injective (hinj₀ h), himg_eq ▸ hgp₀⟩

end GeneralPosition

end Papers.arxiv_2202_02719
