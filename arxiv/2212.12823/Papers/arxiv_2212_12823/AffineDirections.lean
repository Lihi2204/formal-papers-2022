module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabor Somlai, "A new proof of R\'edei's
   theorem on the number of directions", arXiv:2212.12823 (v1),
   https://arxiv.org/abs/2212.12823. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.FiniteDirection.Defs
public import PaperLib.LinearAlgebra.LinearSet.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Projectivization.Subspace

/-!
# Affine and Projective Directions in the Plane

This module formalizes projective directions in `ℙ F (F × F)`, the set of directions `projDirs F H`
determined by a subset `H ⊆ F × F`, and affine equivariance under `(F × F) ≃ᵃ[F] (F × F)`.

## Main declarations

* `Papers.arxiv_2212_12823.slopeDir`, `Papers.arxiv_2212_12823.verticalDir`: projective
  directions in `ℙ F (F × F)` corresponding to non-vertical slopes `m : F` and the vertical
  direction `(0, 1)`, together with `Papers.arxiv_2212_12823.eq_verticalDir_or_exists_slopeDir`
  and `Papers.arxiv_2212_12823.eq_verticalDir_or_exists_unique_slopeDir`.
* `Papers.arxiv_2212_12823.projDirs`,
  `Papers.arxiv_2212_12823.projDirs_eq_affineDirectionSet`: the set of projective directions
  determined by pairs of distinct points in `H ⊆ F × F` (defined as
  `Projectivization.affineDirectionSet F H`), along with its bridge
  `Papers.arxiv_2212_12823.projDirs_graph_eq` to `FiniteField.directionSet`.
* `Papers.arxiv_2212_12823.affineProjDirEquiv`,
  `Papers.arxiv_2212_12823.affineProjDirEquiv_refl`,
  `Papers.arxiv_2212_12823.affineProjDirEquiv_trans`,
  `Papers.arxiv_2212_12823.projDirs_image_affineEquiv`,
  `Papers.arxiv_2212_12823.ncard_projDirs_image_affineEquiv`,
  `Papers.arxiv_2212_12823.exists_affineEquiv_map_eq_verticalDir`,
  `Papers.arxiv_2212_12823.swapCoordAffineEquiv`: affine-equivalence action on `ℙ F (F × F)` and
  direction alignment.

## Source correspondence

* `main.tex` (`arXiv:2212.12823`):
  * Section 1 (`\label{sec:intro}`, lines 246–247): `Papers.arxiv_2212_12823.projDirs`
    (`D(H) \subset PG(1, \F_p)`).
  * Section 2 (`\label{lem:kissomlai}`, lines 281–285): affine coordinate alignment via
    `Papers.arxiv_2212_12823.affineProjDirEquiv` and
    `Papers.arxiv_2212_12823.exists_affineEquiv_map_eq_verticalDir`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_12823

open FiniteField
open scoped LinearAlgebra.Projectivization

/-! ### 1. Projective Directions in `ℙ F (F × F)` -/

section ProjectiveDirections

/-- The non-vertical projective direction of slope `m : F` in `ℙ F (F × F)`, represented by
`(1, m)`. -/
def slopeDir (F : Type*) [Field F] (m : F) : ℙ F (F × F) :=
  Projectivization.mk F (1, m) (by simp)

/-- Definitional unfolding of `Papers.arxiv_2212_12823.slopeDir`. -/
theorem slopeDir_def (F : Type*) [Field F] (m : F) :
    slopeDir F m = Projectivization.mk F (1, m) (by simp) := rfl

/-- `Papers.arxiv_2212_12823.slopeDir F` is injective. -/
theorem slopeDir_injective (F : Type*) [Field F] : Function.Injective (slopeDir F) := by
  intro m₁ m₂ h
  rw [slopeDir_def, slopeDir_def, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨c, hc⟩ := h
  have h1 : c * 1 = (1 : F) := congrArg Prod.fst hc
  have h2 : c * m₂ = m₁ := congrArg Prod.snd hc
  rw [mul_one] at h1
  rw [h1, one_mul] at h2
  exact h2.symm

@[simp]
theorem slopeDir_inj {F : Type*} [Field F] {m₁ m₂ : F} :
    slopeDir F m₁ = slopeDir F m₂ ↔ m₁ = m₂ :=
  (slopeDir_injective F).eq_iff

/-- Membership in the 1-dimensional submodule `(slopeDir F m).submodule` is `v.2 = m * v.1`. -/
theorem mem_submodule_slopeDir_iff {F : Type*} [Field F] {m : F} {v : F × F} :
    v ∈ (slopeDir F m).submodule ↔ v.2 = m * v.1 := by
  rw [slopeDir_def, Projectivization.submodule_mk, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    simp [mul_comm]
  · intro hv
    refine ⟨v.1, ?_⟩
    ext <;> simp [hv, mul_comm]

/-- The vertical projective direction in `ℙ F (F × F)`, represented by `(0, 1)`. -/
def verticalDir (F : Type*) [Field F] : ℙ F (F × F) :=
  Projectivization.mk F (0, 1) (by simp)

/-- Definitional unfolding of `Papers.arxiv_2212_12823.verticalDir`. -/
theorem verticalDir_def (F : Type*) [Field F] :
    verticalDir F = Projectivization.mk F (0, 1) (by simp) := rfl

@[simp]
theorem slopeDir_ne_verticalDir {F : Type*} [Field F] (m : F) :
    slopeDir F m ≠ verticalDir F := by
  intro h
  rw [slopeDir_def, verticalDir_def, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨c, hc⟩ := h
  have h1 : c * 0 = (1 : F) := congrArg Prod.fst hc
  simp at h1

@[simp]
theorem verticalDir_ne_slopeDir {F : Type*} [Field F] (m : F) :
    verticalDir F ≠ slopeDir F m :=
  (slopeDir_ne_verticalDir m).symm

/-- Membership in the 1-dimensional submodule `(verticalDir F).submodule` is `v.1 = 0`. -/
theorem mem_submodule_verticalDir_iff {F : Type*} [Field F] {v : F × F} :
    v ∈ (verticalDir F).submodule ↔ v.1 = 0 := by
  rw [verticalDir_def, Projectivization.submodule_mk, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    simp
  · intro hv
    refine ⟨v.2, ?_⟩
    ext <;> simp [hv]

/-- Every projective direction in `ℙ F (F × F)` is either `verticalDir F` or `slopeDir F m`
for some `m : F`. -/
theorem eq_verticalDir_or_exists_slopeDir {F : Type*} [Field F] (d : ℙ F (F × F)) :
    d = verticalDir F ∨ ∃ m : F, d = slopeDir F m := by
  induction d using Projectivization.ind with | h v hv =>
  by_cases hv1 : v.1 = 0
  · left
    rw [verticalDir_def, Projectivization.mk_eq_mk_iff']
    refine ⟨v.2, ?_⟩
    ext <;> simp [hv1]
  · right
    refine ⟨v.2 / v.1, ?_⟩
    rw [slopeDir_def, Projectivization.mk_eq_mk_iff']
    refine ⟨v.1, ?_⟩
    ext
    · simp
    · simp [mul_div_cancel₀ _ hv1]

/-- Every projective direction in `ℙ F (F × F)` is either `verticalDir F` or `slopeDir F m`
for a unique `m : F`. -/
theorem eq_verticalDir_or_exists_unique_slopeDir {F : Type*} [Field F] (d : ℙ F (F × F)) :
    d = verticalDir F ∨ ∃! m : F, d = slopeDir F m := by
  rcases eq_verticalDir_or_exists_slopeDir d with rfl | ⟨m, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨m, rfl, fun m' hm' ↦ (slopeDir_inj.mp hm').symm⟩

end ProjectiveDirections

/-! ### 2. Set of Directions `projDirs` and Affine Equivariance -/

section ProjDirs

/-- The set of projective directions in `ℙ F (F × F)` determined by pairs of distinct points in
`H : Set (F × F)`, defined via `Projectivization.affineDirectionSet`. -/
def projDirs (F : Type*) [Field F] (H : Set (F × F)) : Set (ℙ F (F × F)) :=
  Projectivization.affineDirectionSet F H

/-- `Papers.arxiv_2212_12823.projDirs` coincides with `Projectivization.affineDirectionSet`. -/
theorem projDirs_eq_affineDirectionSet (F : Type*) [Field F] (H : Set (F × F)) :
    projDirs F H = Projectivization.affineDirectionSet F H :=
  rfl

/-- Definitional unfolding of `Papers.arxiv_2212_12823.projDirs`. -/
theorem projDirs_def (F : Type*) [Field F] (H : Set (F × F)) :
    projDirs F H = {d : ℙ F (F × F) |
      ∃ u ∈ H, ∃ v ∈ H, ∃ huv : u ≠ v,
        Projectivization.mk F (u - v) (sub_ne_zero.mpr huv) = d} := by
  ext d
  simp only [projDirs_eq_affineDirectionSet, Projectivization.mem_affineDirectionSet_iff,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨u, hu, v, hv, h, hd⟩ ↦ ⟨u, hu, v, hv, sub_ne_zero.mp h, hd⟩,
    fun ⟨u, hu, v, hv, huv, hd⟩ ↦ ⟨u, hu, v, hv, sub_ne_zero.mpr huv, hd⟩⟩

@[simp, grind =]
theorem mem_projDirs_iff {F : Type*} [Field F] {H : Set (F × F)} {d : ℙ F (F × F)} :
    d ∈ projDirs F H ↔
      ∃ u ∈ H, ∃ v ∈ H, ∃ huv : u ≠ v,
        Projectivization.mk F (u - v) (sub_ne_zero.mpr huv) = d := by
  rw [projDirs_def]; rfl

/-- Characterization of `d ∈ projDirs F H` in terms of the 1-dimensional submodule `d.submodule`.
-/
theorem mem_projDirs_iff_submodule {F : Type*} [Field F] {H : Set (F × F)} {d : ℙ F (F × F)} :
    d ∈ projDirs F H ↔ ∃ u ∈ H, ∃ v ∈ H, u ≠ v ∧ u - v ∈ d.submodule := by
  rw [mem_projDirs_iff]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦
    exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨huv, rfl⟩
    refine ⟨huv, ?_⟩
    rw [Projectivization.submodule_mk]
    exact Submodule.subset_span (Set.mem_singleton _)
  · rintro ⟨huv, hmem⟩
    refine ⟨huv, ?_⟩
    rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    rw [← Projectivization.mk_rep d, Projectivization.mk_eq_mk_iff']
    exact ⟨c, hc⟩

@[simp]
theorem projDirs_empty (F : Type*) [Field F] : projDirs F ∅ = ∅ := by
  ext d
  simp

@[simp]
theorem projDirs_singleton (F : Type*) [Field F] (p : F × F) : projDirs F {p} = ∅ := by
  ext d
  simp

/-- `Papers.arxiv_2212_12823.projDirs` is monotone with respect to set inclusion. -/
theorem projDirs_mono {F : Type*} [Field F] {H₁ H₂ : Set (F × F)} (h : H₁ ⊆ H₂) :
    projDirs F H₁ ⊆ projDirs F H₂ := by
  intro d hd
  rw [mem_projDirs_iff] at hd ⊢
  obtain ⟨u, hu, v, hv, huv, rfl⟩ := hd
  exact ⟨u, h hu, v, h hv, huv, rfl⟩

/-- Slope characterization of `slopeDir F m ∈ projDirs F H` via linear equations
`u.2 - m * u.1 = v.2 - m * v.1`. -/
theorem slopeDir_mem_projDirs_iff_exists_eq {F : Type*} [Field F] {H : Set (F × F)} {m : F} :
    slopeDir F m ∈ projDirs F H ↔
      ∃ u ∈ H, ∃ v ∈ H, u ≠ v ∧ u.2 - m * u.1 = v.2 - m * v.1 := by
  rw [mem_projDirs_iff_submodule]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦
    exists_congr fun v ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [mem_submodule_slopeDir_iff, Prod.snd_sub, Prod.fst_sub]
  constructor <;> intro h <;> linear_combination h

/-- Slope characterization of `slopeDir F m ∈ projDirs F H` via difference quotients. -/
theorem slopeDir_mem_projDirs_iff {F : Type*} [Field F] {H : Set (F × F)} {m : F} :
    slopeDir F m ∈ projDirs F H ↔
      ∃ u ∈ H, ∃ v ∈ H, u.1 ≠ v.1 ∧ (u.2 - v.2) / (u.1 - v.1) = m := by
  rw [slopeDir_mem_projDirs_iff_exists_eq]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦
    exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨huv, heq⟩
    have hu1 : u.1 ≠ v.1 := by
      intro h1
      apply huv
      ext
      · exact h1
      · linear_combination heq + m * h1
    refine ⟨hu1, ?_⟩
    rw [div_eq_iff (sub_ne_zero.mpr hu1)]
    linear_combination heq
  · rintro ⟨hu1, hdiv⟩
    refine ⟨fun h ↦ hu1 (congrArg Prod.fst h), ?_⟩
    rw [div_eq_iff (sub_ne_zero.mpr hu1)] at hdiv
    linear_combination hdiv

/-- Characterization of `verticalDir F ∈ projDirs F H`. -/
theorem verticalDir_mem_projDirs_iff {F : Type*} [Field F] {H : Set (F × F)} :
    verticalDir F ∈ projDirs F H ↔ ∃ u ∈ H, ∃ v ∈ H, u.1 = v.1 ∧ u.2 ≠ v.2 := by
  rw [mem_projDirs_iff_submodule]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦
    exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [mem_submodule_verticalDir_iff, Prod.fst_sub, sub_eq_zero]
  constructor
  · rintro ⟨huv, h1⟩
    refine ⟨h1, fun h2 ↦ huv (Prod.ext h1 h2)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h ↦ h2 (congrArg Prod.snd h), h1⟩

/-- For any `f : F → F`, the projective directions determined by its graph equal the image of
`FiniteField.directionSet f` under `Papers.arxiv_2212_12823.slopeDir F`. -/
theorem projDirs_graph_eq {F : Type*} [Field F] (f : F → F) :
    projDirs F (Set.range fun x : F ↦ (x, f x)) = slopeDir F '' directionSet f := by
  ext d
  rcases eq_verticalDir_or_exists_slopeDir d with rfl | ⟨m, rfl⟩
  · constructor
    · intro h
      rw [verticalDir_mem_projDirs_iff] at h
      obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hxy, hfx⟩ := h
      exact False.elim (hfx (congrArg f hxy))
    · rintro ⟨m, _, hm⟩
      exact absurd hm (slopeDir_ne_verticalDir m)
  · rw [(slopeDir_injective F).mem_set_image, slopeDir_mem_projDirs_iff, mem_directionSet]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hxy, hm⟩
      exact ⟨x, y, hxy, hm⟩
    · rintro ⟨x, y, hxy, hm⟩
      exact ⟨(x, f x), ⟨x, rfl⟩, (y, f y), ⟨y, rfl⟩, hxy, hm⟩

/-- The projective bijection on `ℙ F (F × F)` induced by an affine equivalence
`e : (F × F) ≃ᵃ[F] (F × F)`, via `Projectivization.mapEquiv e.linear`. -/
def affineProjDirEquiv {F : Type*} [Field F] (e : (F × F) ≃ᵃ[F] (F × F)) :
    ℙ F (F × F) ≃ ℙ F (F × F) :=
  Projectivization.mapEquiv e.linear

@[simp]
theorem affineProjDirEquiv_apply {F : Type*} [Field F] (e : (F × F) ≃ᵃ[F] (F × F))
    (d : ℙ F (F × F)) :
    affineProjDirEquiv e d = Projectivization.map e.linear.toLinearMap e.linear.injective d :=
  Projectivization.mapEquiv_apply e.linear d

@[simp]
theorem affineProjDirEquiv_symm_apply {F : Type*} [Field F] (e : (F × F) ≃ᵃ[F] (F × F))
    (d : ℙ F (F × F)) :
    (affineProjDirEquiv e).symm d =
      Projectivization.map e.linear.symm.toLinearMap e.linear.symm.injective d := by
  change (Projectivization.mapEquiv e.linear).symm d = _
  rw [Projectivization.mapEquiv_symm, Projectivization.mapEquiv_apply]

/-- Symmetry of `Papers.arxiv_2212_12823.affineProjDirEquiv`. -/
theorem affineProjDirEquiv_symm {F : Type*} [Field F] (e : (F × F) ≃ᵃ[F] (F × F)) :
    (affineProjDirEquiv e).symm = affineProjDirEquiv e.symm :=
  Projectivization.mapEquiv_symm e.linear

@[simp]
theorem affineProjDirEquiv_refl (F : Type*) [Field F] :
    affineProjDirEquiv (AffineEquiv.refl F (F × F)) = Equiv.refl (ℙ F (F × F)) :=
  Projectivization.mapEquiv_refl

@[simp]
theorem affineProjDirEquiv_trans {F : Type*} [Field F] (e₁ e₂ : (F × F) ≃ᵃ[F] (F × F)) :
    affineProjDirEquiv (e₁.trans e₂) =
      (affineProjDirEquiv e₁).trans (affineProjDirEquiv e₂) :=
  Projectivization.mapEquiv_trans e₁.linear e₂.linear

/-- Evaluation of `Papers.arxiv_2212_12823.affineProjDirEquiv` on `Projectivization.mk`. -/
theorem affineProjDirEquiv_mk {F : Type*} [Field F] (e : (F × F) ≃ᵃ[F] (F × F))
    (v : F × F) (hv : v ≠ 0) :
    affineProjDirEquiv e (Projectivization.mk F v hv) =
      Projectivization.mk F (e.linear v) (by simpa using e.linear.injective.ne hv) :=
  Projectivization.mapEquiv_mk e.linear v hv

/-- Action of `Papers.arxiv_2212_12823.affineProjDirEquiv` on the associated 1-dimensional
submodule. -/
theorem affineProjDirEquiv_submodule {F : Type*} [Field F] (e : (F × F) ≃ᵃ[F] (F × F))
    (d : ℙ F (F × F)) :
    (affineProjDirEquiv e d).submodule = d.submodule.map e.linear.toLinearMap := by
  induction d using Projectivization.ind with | h v hv =>
  rw [affineProjDirEquiv_mk, Projectivization.submodule_mk, Projectivization.submodule_mk,
    Submodule.map_span, Set.image_singleton]
  rfl

/-- `Papers.arxiv_2212_12823.projDirs` transforms equivariantly under affine equivalences. -/
theorem projDirs_image_affineEquiv {F : Type*} [Field F] (e : (F × F) ≃ᵃ[F] (F × F))
    (H : Set (F × F)) :
    projDirs F (e '' H) = affineProjDirEquiv e '' projDirs F H := by
  ext d
  simp only [mem_projDirs_iff, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, huv, rfl⟩
    have huv' : u ≠ v := fun h ↦ huv (congrArg e h)
    refine ⟨Projectivization.mk F (u - v) (sub_ne_zero.mpr huv'),
      ⟨u, hu, v, hv, huv', rfl⟩, ?_⟩
    rw [affineProjDirEquiv_mk]
    congr 1
    exact AffineMap.linear_apply_vsub e.toAffineMap u v
  · rintro ⟨d₀, ⟨u, hu, v, hv, huv, rfl⟩, rfl⟩
    have huv' : e u ≠ e v := e.injective.ne huv
    refine ⟨e u, ⟨u, hu, rfl⟩, e v, ⟨v, hv, rfl⟩, huv', ?_⟩
    rw [affineProjDirEquiv_mk]
    congr 1
    exact (AffineMap.linear_apply_vsub e.toAffineMap u v).symm

/-- The number of projective directions is invariant under affine equivalences. -/
theorem ncard_projDirs_image_affineEquiv {F : Type*} [Field F] (e : (F × F) ≃ᵃ[F] (F × F))
    (H : Set (F × F)) :
    (projDirs F (e '' H)).ncard = (projDirs F H).ncard := by
  rw [projDirs_image_affineEquiv, Set.ncard_image_of_injective _ (affineProjDirEquiv e).injective]

/-- Linear shear `(x, y) ↦ (y - m * x, x)` sending `(1, m)` to `(0, 1)`. -/
private def shearToVerticalLinear (F : Type*) [Field F] (m : F) : (F × F) ≃ₗ[F] (F × F) where
  toFun p := (p.2 - m * p.1, p.1)
  invFun q := (q.2, q.1 + m * q.2)
  map_add' p q := by ext <;> simp; ring
  map_smul' c p := by ext <;> simp; ring
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

/-- Every projective direction `d₀ : ℙ F (F × F)` can be mapped to `verticalDir F` by an affine
equivalence of `F × F`. -/
theorem exists_affineEquiv_map_eq_verticalDir {F : Type*} [Field F] (d₀ : ℙ F (F × F)) :
    ∃ e : (F × F) ≃ᵃ[F] (F × F), affineProjDirEquiv e d₀ = verticalDir F := by
  rcases eq_verticalDir_or_exists_slopeDir d₀ with rfl | ⟨m, rfl⟩
  · refine ⟨AffineEquiv.refl F (F × F), ?_⟩
    rw [verticalDir_def, affineProjDirEquiv_mk]
    rfl
  · refine ⟨(shearToVerticalLinear F m).toAffineEquiv, ?_⟩
    rw [slopeDir_def, affineProjDirEquiv_mk, verticalDir_def]
    congr 1
    change (m - m * 1, (1 : F)) = (0, 1)
    simp

/-- The coordinate-swap affine equivalence `(x, y) ↦ (y, x)` on `F × F`. -/
def swapCoordAffineEquiv (F : Type*) [Field F] : (F × F) ≃ᵃ[F] (F × F) :=
  AffineEquiv.prodComm F F F

@[simp]
theorem swapCoordAffineEquiv_apply {F : Type*} [Field F] (p : F × F) :
    swapCoordAffineEquiv F p = (p.2, p.1) :=
  rfl

@[simp]
theorem swapCoordAffineEquiv_symm_apply {F : Type*} [Field F] (p : F × F) :
    (swapCoordAffineEquiv F).symm p = (p.2, p.1) :=
  rfl

/-- `swapCoordAffineEquiv F` maps `verticalDir F` to the horizontal direction `slopeDir F 0`. -/
theorem affineProjDirEquiv_swapCoord_verticalDir (F : Type*) [Field F] :
    affineProjDirEquiv (swapCoordAffineEquiv F) (verticalDir F) = slopeDir F 0 := by
  rw [verticalDir_def, affineProjDirEquiv_mk, slopeDir_def]
  rfl

end ProjDirs

end Papers.arxiv_2212_12823
