module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi, Tamás Király, Tamás Schwarcz, Yutaro Yamaguchi, and Yu Yokoi,
"Hypergraph characterization of split matroids", arXiv:2202.04371,
https://arxiv.org/abs/2202.04371 (DOI: 10.1016/j.jcta.2022.105697).
Original paper copyright (c) 2022–2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Representable
public import Papers.arxiv_2202_04371.ExcludedMinorElem
public import Papers.arxiv_2202_04371.PolytopeSplits

/-!
# Split Matroid Invariance, Separator Geometry, and Hyperplane Formulation

This module establishes the isomorphism invariance, separator product geometry, and equivalence
between the hyperplane-split and flacet-split definitions of finite split matroids used in
Section 2 and Section 5.1 of Bérczi, Király, Schwarcz, Yamaguchi, and Yokoi,
*"Hypergraph characterization of split matroids"* (`arXiv:2202.04371`):

- **Isomorphism invariance of split matroids** (`iso_isSplitMatroid_iff`,
  `isIso_isSplitMatroid_iff`, `isFacet_image_affineEquiv`, `isPolytopeSplit_image_affineEquiv`):
  matroid isomorphisms induce coordinate affine equivalences preserving `basePolytope`,
  `baseHullCube`, `flatHyperplane`, flacets, split flacets, and `IsSplitMatroid`.
- **Separator product decomposition** (`sepCoordLE`, `sepCoordAE`, `isFacet_prod_right`,
  `isPolytopeSplit_prod_right`, `sepCoordAE_image_flatFace_of_isSeparator`,
  `sepCoordAE_image_baseHullCube_of_isSeparator`): separators split `baseHullCube M` and flat
  faces into coordinate products compatible with polytope splits.
- **Hyperplane-split formulation and equivalence** (`IsHyperplaneSplitMatroid`,
  `isHyperplaneSplitMatroid_iff_isSplitMatroid`, `iso_isHyperplaneSplitMatroid_iff`,
  `isIso_isHyperplaneSplitMatroid_iff`, `isUniform_not_isSplitFlacet`,
  `isFlacet_pos_rk_and_ne_ground`, `isHyperplaneSplitMatroid_iff_isSplitMatroid_of_connected`):
  distinct split flacets define distinct split hyperplanes, so `IsHyperplaneSplitMatroid`
  coincides unconditionally with `IsSplitMatroid` on finite matroids.

## Main declarations

- Isomorphism invariance and affine-equivalence transport:
  `iso_isSplitMatroid_iff`, `isIso_isSplitMatroid_iff`, `isFacet_image_affineEquiv`,
  `isPolytopeSplit_image_affineEquiv`.
- Separator product coordinates and face/cube decompositions:
  `sepCoordLE`, `sepCoordAE`, `isFacet_prod_right`, `isPolytopeSplit_prod_right`,
  `sepCoordAE_image_flatFace_of_isSeparator`, `sepCoordAE_image_baseHullCube_of_isSeparator`.
- Hyperplane-split matroids and equivalence with `IsSplitMatroid`:
  `IsHyperplaneSplitMatroid`, `isHyperplaneSplitMatroid_def`, `IsHyperplaneSplitMatroid.finite`,
  `isHyperplaneSplitMatroid_iff`, `isHyperplaneSplitMatroid_iff_isSplitMatroid`,
  `iso_isHyperplaneSplitMatroid_iff`, `isIso_isHyperplaneSplitMatroid_iff`,
  `isFace_eq_of_affineDim_eq`, `isUniform_not_isSplitFlacet`,
  `isFlacet_pos_rk_and_ne_ground`, `isHyperplaneSplitMatroid_iff_isSplitMatroid_of_connected`.

## Source correspondence

In `split.tex`:
- Section 1–2 (`split.tex:125–132`): `IsHyperplaneSplitMatroid`,
  `isHyperplaneSplitMatroid_iff_isSplitMatroid`, `iso_isSplitMatroid_iff`,
  `iso_isHyperplaneSplitMatroid_iff`.
- Section 2 (`prop:flacet`, `split.tex:214–220`) and Section 5.1 (`sec:app`, `split.tex:382`):
  `sepCoordAE_image_flatFace_of_isSeparator`, `sepCoordAE_image_baseHullCube_of_isSeparator`,
  `isUniform_not_isSplitFlacet`, `isFlacet_pos_rk_and_ne_ground`,
  `isHyperplaneSplitMatroid_iff_isSplitMatroid_of_connected`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2202_04371

open Set Function Filter Topology Convex Matroid

/-! ### 1. Isomorphism Invariance, Connected Components, and Direct Sums of Split Matroids -/

section SplitDirectSum

variable {α β : Type*} {M : Matroid α} {N : Matroid β}

private def isoCoordLE (e : M.Iso N) : (M.E → ℝ) ≃ₗ[ℝ] (N.E → ℝ) where
  toFun x j := x (e.toEquiv.symm j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y i := y (e.toEquiv i)
  left_inv x := funext fun i ↦ by simp
  right_inv y := funext fun j ↦ by simp

private def isoCoordAE (e : M.Iso N) : (M.E → ℝ) ≃ᵃ[ℝ] (N.E → ℝ) :=
  (isoCoordLE e).toAffineEquiv

private def isoCoordHomeo (e : M.Iso N) : (M.E → ℝ) ≃ₜ (N.E → ℝ) :=
  Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) e.toEquiv

private lemma isoCoordAE_apply (e : M.Iso N) (x : M.E → ℝ) (j : N.E) :
    isoCoordAE e x j = x (e.toEquiv.symm j) := rfl

private lemma isoCoordAE_symm_apply (e : M.Iso N) (y : N.E → ℝ) (i : M.E) :
    (isoCoordAE e).symm y i = y (e.toEquiv i) := rfl

private lemma isoCoordAE_coe_homeo (e : M.Iso N) :
    (isoCoordAE e : (M.E → ℝ) → (N.E → ℝ)) = isoCoordHomeo e := by
  ext x j; simp [isoCoordAE_apply, isoCoordHomeo, Homeomorph.piCongrLeft_apply]

private lemma affineEquiv_symm_image_image {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (φ : E₁ ≃ᵃ[ℝ] E₂) (s : Set E₁) :
    φ.symm '' (φ '' s) = s := by
  ext x; simp

private lemma affineEquiv_image_affineSpan {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (φ : E₁ ≃ᵃ[ℝ] E₂) (s : Set E₁) :
    φ '' (affineSpan ℝ s : Set E₁) = (affineSpan ℝ (φ '' s) : Set E₂) := by
  have h1 := AffineSubspace.map_span φ.toAffineMap s
  have h2 := congr_arg (fun A : AffineSubspace ℝ E₂ ↦ (A : Set E₂)) h1
  simpa using h2

private lemma affineEquiv_image_convexHull {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (φ : E₁ ≃ᵃ[ℝ] E₂) (s : Set E₁) :
    φ '' convexHull ℝ s = convexHull ℝ (φ '' s) :=
  φ.toAffineMap.image_convexHull s

private lemma affineDim_image_affineEquiv {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (φ : E₁ ≃ᵃ[ℝ] E₂) (s : Set E₁) :
    affineDim (φ '' s) = affineDim s := by
  rw [affineDim_eq_finrank_span_sub, affineDim_eq_finrank_span_sub]
  have hmap : Submodule.map φ.linear.toLinearMap
      (Submodule.span ℝ {x : E₁ | ∃ v ∈ s, ∃ w ∈ s, x = v - w}) =
      Submodule.span ℝ {y : E₂ | ∃ v ∈ φ '' s, ∃ w ∈ φ '' s, y = v - w} := by
    rw [Submodule.map_span]
    congr 1; ext y; simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨v, hv, w, hw, rfl⟩, rfl⟩
      refine ⟨φ v, ⟨v, hv, rfl⟩, φ w, ⟨w, hw, rfl⟩, ?_⟩
      simpa [vsub_eq_sub] using φ.toAffineMap.linear_apply_vsub v w
    · rintro ⟨_, ⟨v, hv, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨v - w, ⟨v, hv, w, hw, rfl⟩, ?_⟩
      simpa [vsub_eq_sub] using φ.toAffineMap.linear_apply_vsub v w
  rw [← hmap]
  exact LinearEquiv.finrank_map_eq φ.linear _

private lemma isoCoordAE_image_intrinsicInterior (e : M.Iso N) (P : Set (M.E → ℝ)) :
    isoCoordAE e '' intrinsicInterior ℝ P = intrinsicInterior ℝ (isoCoordAE e '' P) := by
  have haff : (affineSpan ℝ (isoCoordAE e '' P) : Set (N.E → ℝ)) =
      isoCoordAE e '' (affineSpan ℝ P : Set (M.E → ℝ)) :=
    (affineEquiv_image_affineSpan (isoCoordAE e) P).symm
  ext y; simp only [mem_image, mem_intrinsicInterior, mem_interior_iff_mem_nhds, mem_nhds_iff,
    isOpen_induced_iff]
  constructor
  · rintro ⟨_, ⟨z, ⟨_, hUP, ⟨U, hUo, rfl⟩, hzU⟩, rfl⟩, rfl⟩
    have hzA : isoCoordAE e z ∈ affineSpan ℝ (isoCoordAE e '' P) := by
      rw [← SetLike.mem_coe, haff]; exact ⟨z, z.2, rfl⟩
    refine ⟨⟨isoCoordAE e z, hzA⟩, ⟨_, ?_, ⟨isoCoordHomeo e '' U, (isoCoordHomeo e).isOpenMap U hUo,
      rfl⟩, ⟨z, hzU, by simp [isoCoordAE_coe_homeo]⟩⟩, rfl⟩
    rintro ⟨w, hwA⟩ ⟨u, huU, huw⟩
    rw [← SetLike.mem_coe, haff] at hwA
    obtain ⟨p, hpA, hp⟩ := hwA
    have hpu : p = u := (isoCoordHomeo e).injective (by
      simpa [isoCoordAE_coe_homeo] using hp.trans huw.symm)
    exact ⟨p, hUP (a := ⟨p, hpA⟩) (hpu ▸ huU), hp⟩
  · rintro ⟨y₀', ⟨_, hVP, ⟨V, hVo, rfl⟩, hyV⟩, rfl⟩
    have hy₀A : (y₀' : N.E → ℝ) ∈ affineSpan ℝ (isoCoordAE e '' P) := y₀'.2
    rw [← SetLike.mem_coe, haff] at hy₀A
    obtain ⟨x₀, hx₀A, hx₀y⟩ := hy₀A
    refine ⟨x₀, ⟨⟨x₀, hx₀A⟩, ⟨_, ?_, ⟨isoCoordHomeo e ⁻¹' V,
      hVo.preimage (isoCoordHomeo e).continuous, rfl⟩,
      by change isoCoordHomeo e x₀ ∈ V; rw [← isoCoordAE_coe_homeo, hx₀y]; exact hyV⟩,
      rfl⟩, hx₀y⟩
    rintro ⟨p, hpA⟩ hpV
    have hpA' : isoCoordAE e p ∈ affineSpan ℝ (isoCoordAE e '' P) := by
      rw [← SetLike.mem_coe, haff]; exact ⟨p, hpA, rfl⟩
    obtain ⟨q, hqP, hqp⟩ := hVP (by simpa [isoCoordAE_coe_homeo] using hpV :
      (⟨isoCoordAE e p, hpA'⟩ : affineSpan ℝ (isoCoordAE e '' P)) ∈ _)
    exact ((isoCoordAE e).injective hqp) ▸ hqP

private lemma iso_image_val_image (e : M.Iso N) (B₀ : Set M.E) :
    e.image ((↑) '' B₀) = (↑) '' (e.toEquiv '' B₀) := by
  ext b; simp only [Iso.image_def, mem_image, mem_preimage]
  constructor
  · rintro ⟨j, ⟨i, ⟨i', hiB, hi'i⟩, hji⟩, rfl⟩
    exact ⟨e.toEquiv i, ⟨i, Subtype.ext hi'i ▸ hiB, rfl⟩, by simp [hji]⟩
  · rintro ⟨_, ⟨i, hiB, rfl⟩, rfl⟩
    exact ⟨e.toEquiv i, ⟨i, ⟨i, hiB, rfl⟩, rfl⟩, rfl⟩

private lemma isoCoordAE_image_basePolytope (e : M.Iso N) :
    isoCoordAE e '' (M.restrictSubtype M.E).basePolytope =
      (N.restrictSubtype N.E).basePolytope := by
  rw [basePolytope_def, basePolytope_def, affineEquiv_image_convexHull]
  congr 1; ext y; simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨B₀, hB₀, rfl⟩, rfl⟩
    refine ⟨e.toEquiv '' B₀, ?_, funext fun j ↦ by
      by_cases hj : e.toEquiv.symm j ∈ B₀ <;> simp [isoCoordAE_apply, hj]⟩
    rw [restrictSubtype_ground_isBase_iff] at hB₀ ⊢
    rw [← iso_image_val_image]
    exact (e.isBase_image_iff (by rintro _ ⟨i, _, rfl⟩; exact i.2)).mpr hB₀
  · rintro ⟨B₁, hB₁, rfl⟩
    refine ⟨baseIndicator (e.toEquiv.symm '' B₁), ⟨e.toEquiv.symm '' B₁, ?_, rfl⟩,
      funext fun j ↦ by by_cases hj : j ∈ B₁ <;> simp [isoCoordAE_apply, hj]⟩
    rw [restrictSubtype_ground_isBase_iff] at hB₁ ⊢
    have heq : (e.toEquiv.symm '' B₁ : Set M.E) = e.symm.toEquiv '' B₁ := rfl
    rw [heq, ← iso_image_val_image e.symm]
    exact (e.symm.isBase_image_iff (by rintro _ ⟨j, _, rfl⟩; exact j.2)).mpr hB₁

private lemma isoCoordAE_image_baseHullCube (e : M.Iso N) :
    isoCoordAE e '' baseHullCube M = baseHullCube N := by
  ext y; simp only [mem_image, mem_baseHullCube_iff]
  constructor
  · rintro ⟨x, ⟨hxaff, hxb⟩, rfl⟩
    refine ⟨?_, fun j ↦ by rw [isoCoordAE_apply]; exact hxb _⟩
    rw [← SetLike.mem_coe, ← isoCoordAE_image_basePolytope e,
      ← affineEquiv_image_affineSpan (isoCoordAE e)]
    exact ⟨x, hxaff, rfl⟩
  · rintro ⟨hyaff, hyb⟩
    refine ⟨(isoCoordAE e).symm y, ⟨?_, fun i ↦ by rw [isoCoordAE_symm_apply]; exact hyb _⟩,
      (isoCoordAE e).apply_symm_apply y⟩
    rw [← SetLike.mem_coe, ← isoCoordAE_image_basePolytope e,
      ← affineEquiv_image_affineSpan (isoCoordAE e)] at hyaff
    obtain ⟨x, hxaff, hxy⟩ := hyaff
    rwa [← hxy, (isoCoordAE e).symm_apply_apply]

private lemma isoCoordAE_sum_groundFinset (e : M.Iso N) [M.Finite] [N.Finite]
    (F : Set α) (x : M.E → ℝ) :
    ∑ j ∈ groundFinset N (e.image F), isoCoordAE e x j = ∑ i ∈ groundFinset M F, x i := by
  refine Finset.sum_bij (fun (j : N.E) _ ↦ e.toEquiv.symm j) ?_ (fun _ _ _ _ h ↦
    e.toEquiv.symm.injective h) ?_ (fun _ _ ↦ rfl)
  · intro j hj; rw [mem_groundFinset_iff] at hj ⊢
    obtain ⟨_, ⟨i, hiF, rfl⟩, hji⟩ := hj
    exact (e.toEquiv.symm_apply_eq.mpr (Subtype.ext hji.symm)) ▸ hiF
  · intro i hi; rw [mem_groundFinset_iff] at hi
    exact ⟨e.toEquiv i, mem_groundFinset_iff.mpr ⟨e.toEquiv i, ⟨i, hi, rfl⟩, rfl⟩,
      e.toEquiv.symm_apply_apply i⟩

private lemma isoCoordAE_image_flatHyperplane (e : M.Iso N) [M.Finite] [N.Finite]
    {F : Set α} (hF : F ⊆ M.E) :
    isoCoordAE e '' (flatHyperplane M F : Set (M.E → ℝ)) =
      (flatHyperplane N (e.image F) : Set (N.E → ℝ)) := by
  ext y; simp only [mem_image, SetLike.mem_coe, mem_flatHyperplane_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩; rw [isoCoordAE_sum_groundFinset e F, hx, e.rk_image hF]
  · intro hy; refine ⟨(isoCoordAE e).symm y, ?_, (isoCoordAE e).apply_symm_apply y⟩
    have h1 : ∑ j ∈ groundFinset N (e.image F), y j =
        ∑ i ∈ groundFinset M F, (isoCoordAE e).symm y i := by
      simpa [(isoCoordAE e).apply_symm_apply] using
        isoCoordAE_sum_groundFinset e F ((isoCoordAE e).symm y)
    rw [← h1, hy, e.rk_image hF]

private lemma isPolytope_image_affineEquiv {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (φ : E₁ ≃ᵃ[ℝ] E₂) {P : Set E₁} (hP : IsPolytope P) :
    IsPolytope (φ '' P) := by
  classical
  obtain ⟨S, rfl⟩ := hP
  exact ⟨S.image φ, by rw [Finset.coe_image, affineEquiv_image_convexHull]⟩

private lemma isFace_image_affineEquiv {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (φ : E₁ ≃ᵃ[ℝ] E₂) {P F : Set E₁} (hF : IsFace P F) :
    IsFace (φ '' P) (φ '' F) := by
  rw [isFace_def] at hF ⊢
  rintro ⟨_, x₀, hx₀, rfl⟩
  obtain ⟨l, hl⟩ := hF ⟨x₀, hx₀⟩
  let l' : E₂ →L[ℝ] ℝ :=
    { toLinearMap := l.toLinearMap.comp φ.linear.symm.toLinearMap
      cont := LinearMap.continuous_of_finiteDimensional _ }
  have hdiff (z x : E₁) : l' (φ z) - l' (φ x) = l z - l x := by
    change l (φ.linear.symm (φ z)) - l (φ.linear.symm (φ x)) = l z - l x
    have hsub : φ.linear.symm (φ z) - φ.linear.symm (φ x) = z - x := by
      rw [← map_sub]; apply φ.linear.injective
      simpa [vsub_eq_sub, eq_comm] using φ.toAffineMap.linear_apply_vsub z x
    rw [← map_sub, hsub, map_sub]
  refine ⟨l', ?_⟩
  ext y; simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨x, hxF, rfl⟩
    have hx := (Set.ext_iff.mp hl x).mp hxF
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    rintro _ ⟨z, hzP, rfl⟩
    have := hx.2 z hzP; linarith [hdiff z x]
  · rintro ⟨⟨x, hxP, rfl⟩, hmax⟩
    refine ⟨x, (Set.ext_iff.mp hl x).mpr ⟨hxP, fun z hzP ↦ ?_⟩, rfl⟩
    have h1 := hmax (φ z) (by exact ⟨z, hzP, rfl⟩)
    linarith [hdiff z x]

/-- Affine equivalences preserve `IsFacet`. -/
lemma isFacet_image_affineEquiv {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (φ : E₁ ≃ᵃ[ℝ] E₂) {P F : Set E₁} (hF : IsFacet P F) :
    IsFacet (φ '' P) (φ '' F) := by
  rw [isFacet_iff] at hF ⊢
  exact ⟨isFace_image_affineEquiv φ hF.1, hF.2.1.image φ,
    fun hEq ↦ hF.2.2.1 (φ.injective.image_injective hEq),
    by rw [affineDim_image_affineEquiv, affineDim_image_affineEquiv]; exact hF.2.2.2⟩

private lemma affineEquiv_image_extremePoints {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (φ : E₁ ≃ᵃ[ℝ] E₂) (S : Set E₁) :
    φ '' S.extremePoints ℝ = (φ '' S).extremePoints ℝ := by
  have hmap (a b : ℝ) (hab : a + b = 1) (u v : E₁) : φ (a • u + b • v) = a • φ u + b • φ v := by
    have hb : b = 1 - a := by linarith
    subst hb
    have h1 : a • u + (1 - a) • v = a • (u - v) +ᵥ v := by rw [vadd_eq_add]; module
    have h2 : a • φ u + (1 - a) • φ v = a • (φ u - φ v) +ᵥ φ v := by rw [vadd_eq_add]; module
    have hv : φ.linear (u - v) = φ u - φ v := by
      simpa [vsub_eq_sub, eq_comm] using φ.toAffineMap.linear_apply_vsub u v
    rw [h1, φ.map_vadd, map_smul, hv, ← h2]
  ext y; simp only [mem_image, mem_extremePoints]
  constructor
  · rintro ⟨x, ⟨hxS, hxext⟩, rfl⟩
    refine ⟨⟨x, hxS, rfl⟩, ?_⟩
    rintro _ ⟨u, huS, rfl⟩ _ ⟨v, hvS, rfl⟩ ⟨a, b, ha, hb, hab, hcomb⟩
    obtain ⟨rfl, rfl⟩ := hxext u huS v hvS ⟨a, b, ha, hb, hab,
      φ.injective ((hmap a b hab u v).trans hcomb)⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨⟨x, hxS, rfl⟩, hyext⟩
    refine ⟨x, ⟨hxS, fun u huS v hvS ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩, rfl⟩
    obtain ⟨hu, hv⟩ := hyext (φ u) ⟨u, huS, rfl⟩ (φ v) ⟨v, hvS, rfl⟩
      ⟨a, b, ha, hb, hab, (hmap a b hab u v).symm.trans (congr_arg φ hcomb)⟩
    exact ⟨φ.injective hu, φ.injective hv⟩

/-- Affine equivalences preserve `IsPolytopeSplit`. -/
lemma isPolytopeSplit_image_affineEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (φ : E₁ ≃ᵃ[ℝ] E₂) {P P₁ P₂ : Set E₁} (h : IsPolytopeSplit P P₁ P₂) :
    IsPolytopeSplit (φ '' P) (φ '' P₁) (φ '' P₂) := by
  obtain ⟨hP, hP₁, hP₂, hss₁, hss₂, hun, hext₁, hext₂, hf₁, hf₂⟩ := h
  refine ⟨isPolytope_image_affineEquiv φ hP, isPolytope_image_affineEquiv φ hP₁,
    isPolytope_image_affineEquiv φ hP₂, φ.injective.image_strictMono hss₁,
    φ.injective.image_strictMono hss₂, by rw [← image_union, hun], ?_, ?_, ?_, ?_⟩
  · rw [← affineEquiv_image_extremePoints, ← affineEquiv_image_extremePoints]
    exact image_mono hext₁
  · rw [← affineEquiv_image_extremePoints, ← affineEquiv_image_extremePoints]
    exact image_mono hext₂
  · rw [← image_inter φ.injective]; exact isFace_image_affineEquiv φ hf₁
  · rw [← image_inter φ.injective]; exact isFace_image_affineEquiv φ hf₂

private lemma iso_isFlacet_image_iff (e : M.Iso N) [M.Finite] [N.Finite]
    {F : Set α} (hF : F ⊆ M.E) :
    IsFlacet N (e.image F) ↔ IsFlacet M F := by
  let _ : Fintype M.E := M.ground_finite.fintype
  let _ : Fintype N.E := N.ground_finite.fintype
  have hface_img (K : Set α) (hK : K ⊆ M.E) :
      (isoCoordAE e) '' flatFace M K = flatFace N (e.image K) := by
    rw [flatFace_def, flatFace_def, image_inter (isoCoordAE e).injective,
      isoCoordAE_image_basePolytope e, isoCoordAE_image_flatHyperplane e hK]
  rw [isFlacet_def, isFlacet_def, e.isFlat_image_iff hF]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · rw [← isoCoordAE_image_basePolytope e, ← hface_img F hF]
    refine ⟨fun hf ↦ ?_, fun hf ↦ isFacet_image_affineEquiv (isoCoordAE e) hf⟩
    have h1 := isFacet_image_affineEquiv (isoCoordAE e).symm hf
    rwa [affineEquiv_symm_image_image, affineEquiv_symm_image_image] at h1
  · refine ⟨fun hmin F' hF' heq ↦ ?_, fun hmin G' hG' heq ↦ ?_⟩
    · have hF'E : F' ⊆ M.E := hF'.subset_ground
      have h1 := hmin (e.image F') ((e.isFlat_image_iff hF'E).mpr hF')
        (by rw [← hface_img F hF, ← hface_img F' hF'E, heq])
      intro x hxF
      have hximg : (e.toEquiv ⟨x, hF hxF⟩ : β) ∈ e.image F' :=
        h1 ⟨e.toEquiv ⟨x, hF hxF⟩, ⟨⟨x, hF hxF⟩, hxF, rfl⟩, rfl⟩
      rw [Iso.image_def] at hximg
      obtain ⟨_, ⟨y, hyF', rfl⟩, hyx⟩ := hximg
      simpa [e.toEquiv.injective (Subtype.ext hyx)] using hyF'
    · have hG'E : G' ⊆ N.E := hG'.subset_ground
      have hG'eq : e.image (e.symm.image G') = G' := e.image_symm_image hG'E
      have h1 := hmin (e.symm.image G') ((e.symm.isFlat_image_iff hG'E).mpr hG')
        ((isoCoordAE e).injective.image_injective
          (by rw [hface_img F hF, hface_img _ (e.symm.image_subset_ground G'), hG'eq, heq]))
      rw [← hG'eq]; exact e.image_mono h1

private lemma iso_isSplitFlacet_image_iff (e : M.Iso N) [M.Finite] [N.Finite]
    {F : Set α} (hF : F ⊆ M.E) :
    IsSplitFlacet N (e.image F) ↔ IsSplitFlacet M F := by
  let _ : Fintype M.E := M.ground_finite.fintype
  let _ : Fintype N.E := N.ground_finite.fintype
  have hle_img : (isoCoordAE e) '' (baseHullCube M ∩ halfspaceLe M F) =
      baseHullCube N ∩ halfspaceLe N (e.image F) := by
    rw [image_inter (isoCoordAE e).injective, isoCoordAE_image_baseHullCube e]
    congr 1; ext y; simp only [mem_image, mem_halfspaceLe_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [isoCoordAE_sum_groundFinset e F, e.rk_image hF]; exact hx
    · intro hy; refine ⟨(isoCoordAE e).symm y, ?_, (isoCoordAE e).apply_symm_apply y⟩
      have h2 : ∑ j ∈ groundFinset N (e.image F), y j =
          ∑ i ∈ groundFinset M F, (isoCoordAE e).symm y i := by
        simpa [(isoCoordAE e).apply_symm_apply] using
          isoCoordAE_sum_groundFinset e F ((isoCoordAE e).symm y)
      rw [← h2]; exact hy.trans (by rw [e.rk_image hF])
  have hge_img : (isoCoordAE e) '' (baseHullCube M ∩ halfspaceGe M F) =
      baseHullCube N ∩ halfspaceGe N (e.image F) := by
    rw [image_inter (isoCoordAE e).injective, isoCoordAE_image_baseHullCube e]
    congr 1; ext y; simp only [mem_image, mem_halfspaceGe_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [isoCoordAE_sum_groundFinset e F, e.rk_image hF]; exact hx
    · intro hy; refine ⟨(isoCoordAE e).symm y, ?_, (isoCoordAE e).apply_symm_apply y⟩
      have h2 : ∑ j ∈ groundFinset N (e.image F), y j =
          ∑ i ∈ groundFinset M F, (isoCoordAE e).symm y i := by
        simpa [(isoCoordAE e).apply_symm_apply] using
          isoCoordAE_sum_groundFinset e F ((isoCoordAE e).symm y)
      rw [← h2]; exact (by rw [e.rk_image hF] : (M.rk F : ℝ) ≤ N.rk (e.image F)).trans hy
  rw [isSplitFlacet_def, isSplitFlacet_def, iso_isFlacet_image_iff e hF]
  refine and_congr_right fun _ ↦ ⟨fun hsp ↦ ?_, fun hsp ↦ ?_⟩
  · have h1 := isPolytopeSplit_image_affineEquiv (isoCoordAE e).symm hsp
    rw [← hle_img, ← hge_img, ← isoCoordAE_image_baseHullCube e] at h1
    rwa [affineEquiv_symm_image_image, affineEquiv_symm_image_image,
      affineEquiv_symm_image_image] at h1
  · have h1 := isPolytopeSplit_image_affineEquiv (isoCoordAE e) hsp
    rwa [isoCoordAE_image_baseHullCube e, hle_img, hge_img] at h1

private lemma isoCoordAE_image_splitHyperplane (e : M.Iso N) [M.Finite] [N.Finite]
    {K : Set α} (hK : K ⊆ M.E) :
    (affineSpan ℝ (baseHullCube N ∩ (flatHyperplane N (e.image K) : Set (N.E → ℝ))) :
      Set (N.E → ℝ)) =
      (isoCoordAE e) '' (affineSpan ℝ (baseHullCube M ∩
        (flatHyperplane M K : Set (M.E → ℝ))) : Set (M.E → ℝ)) := by
  rw [← isoCoordAE_image_baseHullCube e, ← isoCoordAE_image_flatHyperplane e hK,
    ← image_inter (isoCoordAE e).injective, affineEquiv_image_affineSpan (isoCoordAE e)]

private lemma iso_isSplitMatroid_mp (e : M.Iso N) (hM : IsSplitMatroid M) : IsSplitMatroid N := by
  have _ : M.Finite := hM.finite
  have _ : N.Finite := ⟨by rw [← e.image_ground]; exact ((M.ground_finite.preimage
      Subtype.val_injective.injOn).image _).image _⟩
  rw [isSplitMatroid_iff] at hM ⊢
  intro F' G' hF' hG' hFG'
  have hF'E : F' ⊆ N.E := hF'.1.subset_ground
  have hG'E : G' ⊆ N.E := hG'.1.subset_ground
  have hFG : e.symm.image F' ≠ e.symm.image G' := fun hEq ↦ hFG' (by
    rw [← e.image_symm_image hF'E, ← e.image_symm_image hG'E]; exact congr_arg e.image hEq)
  have hcomp := hM _ _ ((iso_isSplitFlacet_image_iff e.symm hF'E).mpr hF')
    ((iso_isSplitFlacet_image_iff e.symm hG'E).mpr hG') hFG
  rw [areCompatibleSplitHyperplanes_iff, ← e.image_symm_image hF'E, ← e.image_symm_image hG'E,
    isoCoordAE_image_splitHyperplane e (e.symm.image_subset_ground F'),
    isoCoordAE_image_splitHyperplane e (e.symm.image_subset_ground G'),
    ← image_inter (isoCoordAE e).injective,
    ← isoCoordAE_image_baseHullCube e, ← isoCoordAE_image_intrinsicInterior e]
  exact (Set.disjoint_image_iff (isoCoordAE e).injective).mpr hcomp

/-- Bundled matroid isomorphisms preserve and reflect `IsSplitMatroid`. -/
theorem iso_isSplitMatroid_iff (e : M.Iso N) : IsSplitMatroid M ↔ IsSplitMatroid N :=
  ⟨iso_isSplitMatroid_mp e, iso_isSplitMatroid_mp e.symm⟩

/-- Propositional matroid isomorphism preserves and reflects `IsSplitMatroid`. -/
theorem isIso_isSplitMatroid_iff (h : M.IsIso N) : IsSplitMatroid M ↔ IsSplitMatroid N :=
  let ⟨e⟩ := h; iso_isSplitMatroid_iff e

/-- Coordinate-splitting linear equivalence for a separator `C` of `M`. -/
def sepCoordLE (M : Matroid α) {C : Set α} [DecidablePred (· ∈ C)] (hC : C ⊆ M.E) :
    (M.E → ℝ) ≃ₗ[ℝ] ((M ↾ C).E → ℝ) × ((M ↾ (M.E \ C)).E → ℝ) where
  toFun x := (fun a ↦ x ⟨a.1, hC a.2⟩, fun b ↦ x ⟨b.1, b.2.1⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p e := if h : e.1 ∈ C then p.1 ⟨e.1, by rwa [restrict_ground_eq]⟩
    else p.2 ⟨e.1, by rw [restrict_ground_eq]; exact ⟨e.2, h⟩⟩
  left_inv x := funext fun e ↦ by
    by_cases h : e.1 ∈ C
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
  right_inv p := Prod.ext
    (funext fun a ↦ by have ha : a.1 ∈ C := a.2; simp only [ha, ↓reduceDIte])
    (funext fun b ↦ by have hb : b.1 ∉ C := b.2.2; simp only [hb, ↓reduceDIte])

/-- Coordinate-splitting affine equivalence for a separator `C` of `M`. -/
def sepCoordAE (M : Matroid α) {C : Set α} [DecidablePred (· ∈ C)] (hC : C ⊆ M.E) :
    (M.E → ℝ) ≃ᵃ[ℝ] ((M ↾ C).E → ℝ) × ((M ↾ (M.E \ C)).E → ℝ) :=
  (sepCoordLE M hC).toAffineEquiv

private lemma sepCoordAE_apply (M : Matroid α) {C : Set α} [DecidablePred (· ∈ C)] (hC : C ⊆ M.E)
    (x : M.E → ℝ) :
    sepCoordAE M hC x = (fun a ↦ x ⟨a.1, hC a.2⟩, fun b ↦ x ⟨b.1, b.2.1⟩) := rfl

private lemma affineDim_prod {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {A : Set E₁} {B : Set E₂} (hA : A.Nonempty) (hB : B.Nonempty) :
    affineDim (A ×ˢ B) = affineDim A + affineDim B := by
  have hne1 : ((affineSpan ℝ A : Set E₁)).Nonempty :=
    ⟨hA.some, subset_affineSpan ℝ A hA.some_mem⟩
  have hne2 : ((affineSpan ℝ B : Set E₂)).Nonempty :=
    ⟨hB.some, subset_affineSpan ℝ B hB.some_mem⟩
  have hne12 : (((affineSpan ℝ A).prod (affineSpan ℝ B) : Set (E₁ × E₂))).Nonempty :=
    ⟨(hA.some, hB.some), (AffineSubspace.mem_prod _ _ _).mpr
      ⟨subset_affineSpan ℝ A hA.some_mem, subset_affineSpan ℝ B hB.some_mem⟩⟩
  have hneA : Nonempty (affineSpan ℝ A) := ⟨⟨hne1.some, hne1.some_mem⟩⟩
  have hneB : Nonempty (affineSpan ℝ B) := ⟨⟨hne2.some, hne2.some_mem⟩⟩
  let p := (affineSpan ℝ A).direction
  let q := (affineSpan ℝ B).direction
  have hdir : ((affineSpan ℝ A).prod (affineSpan ℝ B)).direction = p.prod q := by
    ext ⟨u, v⟩
    rw [Submodule.mem_prod, AffineSubspace.mem_direction_iff_eq_vsub (h := hne12),
      AffineSubspace.mem_direction_iff_eq_vsub (h := hne1),
      AffineSubspace.mem_direction_iff_eq_vsub (h := hne2)]
    constructor
    · rintro ⟨⟨x₁, y₁⟩, hx₁, ⟨x₂, y₂⟩, hx₂, heq⟩
      simp only [AffineSubspace.mem_prod] at hx₁ hx₂
      exact ⟨⟨x₁, hx₁.1, x₂, hx₂.1, congr_arg Prod.fst heq⟩,
        ⟨y₁, hx₁.2, y₂, hx₂.2, congr_arg Prod.snd heq⟩⟩
    · rintro ⟨⟨x₁, hx₁, x₂, hx₂, hu⟩, ⟨y₁, hy₁, y₂, hy₂, hv⟩⟩
      exact ⟨(x₁, y₁), (AffineSubspace.mem_prod _ _ _).mpr ⟨hx₁, hy₁⟩,
        (x₂, y₂), (AffineSubspace.mem_prod _ _ _).mpr ⟨hx₂, hy₂⟩, Prod.ext hu hv⟩
  let eqv : ↥(p.prod q) ≃ₗ[ℝ] ↥p × ↥q :=
    { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [affineDim_eq_finrank_direction_affineSpan, affineDim_eq_finrank_direction_affineSpan,
    affineDim_eq_finrank_direction_affineSpan, affineSpan_prod_eq, hdir,
    LinearEquiv.finrank_eq eqv, Module.finrank_prod]

private lemma isFace_prod_right {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {P A : Set E₁} {Q : Set E₂} (hQne : Q.Nonempty) :
    IsFace (P ×ˢ Q) (A ×ˢ Q) ↔ IsFace P A := by
  obtain ⟨q₀, hq₀⟩ := hQne
  rw [isFace_def, isFace_def]
  refine ⟨fun h ⟨x₀, hx₀⟩ ↦ ?_, fun h ⟨⟨x₀, q₁⟩, hx₀, hq₁⟩ ↦ ?_⟩
  · obtain ⟨l, hl⟩ := h ⟨(x₀, q₀), ⟨hx₀, hq₀⟩⟩
    refine ⟨l.comp (ContinuousLinearMap.inl ℝ E₁ E₂), ?_⟩
    ext x; simp only [mem_ofPred_eq, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.inl_apply]
    constructor
    · intro hxA
      have hmem : (x, q₀) ∈ A ×ˢ Q := ⟨hxA, hq₀⟩
      rw [hl] at hmem
      refine ⟨hmem.1.1, fun z hzP ↦ ?_⟩
      have hle := hmem.2 (z, q₀) ⟨hzP, hq₀⟩
      have hdiff : l (z, q₀) - l (x, q₀) = l (z, 0) - l (x, 0) := by
        rw [← map_sub, ← map_sub]; congr 1; ext <;> simp
      linarith
    · rintro ⟨hxP, hmax⟩
      have hmem : (x, q₀) ∈ {z | z ∈ P ×ˢ Q ∧ ∀ y ∈ P ×ˢ Q, l y ≤ l z} := by
        refine ⟨⟨hxP, hq₀⟩, fun ⟨z, q⟩ ⟨hzP, hqQ⟩ ↦ ?_⟩
        have h1 := hmax z hzP
        have h2 : l (x₀, q) ≤ l (x₀, q₀) := by
          have hx₀mem : (x₀, q₀) ∈ A ×ˢ Q := ⟨hx₀, hq₀⟩
          rw [hl] at hx₀mem; exact hx₀mem.2 (x₀, q) ⟨hx₀mem.1.1, hqQ⟩
        have hlin1 : l (z, q) = l (z, 0) + l (0, q) := by
          rw [← map_add]; congr 1; ext <;> simp
        have hlin2 : l (x, q₀) = l (x, 0) + l (0, q₀) := by
          rw [← map_add]; congr 1; ext <;> simp
        have hlin3 : l (x₀, q) = l (x₀, 0) + l (0, q) := by
          rw [← map_add]; congr 1; ext <;> simp
        have hlin4 : l (x₀, q₀) = l (x₀, 0) + l (0, q₀) := by
          rw [← map_add]; congr 1; ext <;> simp
        linarith
      rw [← hl] at hmem; exact hmem.1
  · obtain ⟨l, hl⟩ := h ⟨x₀, hx₀⟩
    refine ⟨l.comp (ContinuousLinearMap.fst ℝ E₁ E₂), ?_⟩
    ext ⟨x, q⟩; simp only [mem_prod, mem_ofPred_eq, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.coe_fst']
    constructor
    · rintro ⟨hxA, hqQ⟩
      rw [hl] at hxA
      exact ⟨⟨hxA.1, hqQ⟩, fun ⟨z, _⟩ ⟨hzP, _⟩ ↦ hxA.2 z hzP⟩
    · rintro ⟨⟨hxP, hqQ⟩, hmax⟩
      refine ⟨?_, hqQ⟩
      rw [hl]
      exact ⟨hxP, fun z hzP ↦ hmax (z, q₁) ⟨hzP, hq₁⟩⟩

/-- Product of a facet on the left with a nonempty set on the right. -/
lemma isFacet_prod_right {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {P A : Set E₁} {Q : Set E₂} (hQne : Q.Nonempty) :
    IsFacet (P ×ˢ Q) (A ×ˢ Q) ↔ IsFacet P A := by
  rw [isFacet_iff, isFacet_iff, isFace_prod_right hQne]
  refine and_congr_right fun hface ↦ ?_
  constructor
  · rintro ⟨hAQne, hne, hdim⟩
    have hAne : A.Nonempty := ⟨hAQne.some.1, hAQne.some_mem.1⟩
    have hPne : P.Nonempty := ⟨hAne.some, hface.subset hAne.some_mem⟩
    have hAPne : A ≠ P := fun hEq ↦ hne (hEq ▸ rfl)
    rw [affineDim_prod hAne hQne, affineDim_prod hPne hQne] at hdim
    exact ⟨hAne, hAPne, by omega⟩
  · rintro ⟨hAne, hAPne, hdim⟩
    have hPne : P.Nonempty := ⟨hAne.some, hface.subset hAne.some_mem⟩
    have hAQne : (A ×ˢ Q).Nonempty := ⟨(hAne.some, hQne.some), ⟨hAne.some_mem, hQne.some_mem⟩⟩
    have hne : A ×ˢ Q ≠ P ×ˢ Q := fun hEq ↦ hAPne (by
      ext x; exact ⟨fun hx ↦ (Set.ext_iff.mp hEq (x, hQne.some) |>.mp ⟨hx, hQne.some_mem⟩).1,
        fun hx ↦ (Set.ext_iff.mp hEq (x, hQne.some) |>.mpr ⟨hx, hQne.some_mem⟩).1⟩)
    rw [affineDim_prod hAne hQne, affineDim_prod hPne hQne]
    exact ⟨hAQne, hne, by omega⟩

private lemma isPolytope_prod_right {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] {A : Set E₁} {Q : Set E₂}
    (hQ : IsPolytope Q) (hQne : Q.Nonempty) :
    IsPolytope (A ×ˢ Q) ↔ IsPolytope A := by
  classical
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨S.image (LinearMap.fst ℝ E₁ E₂), ?_⟩
    rw [Finset.coe_image, ← (LinearMap.fst ℝ E₁ E₂).image_convexHull, hS]
    ext x; simp only [mem_image, LinearMap.fst_apply, Prod.exists, mem_prod]
    exact ⟨fun ⟨a, b, ⟨ha, _⟩, hab⟩ ↦ hab ▸ ha,
      fun hx ↦ ⟨x, hQne.some, ⟨hx, hQne.some_mem⟩, rfl⟩⟩
  · rintro ⟨S_A, rfl⟩
    obtain ⟨S_Q, rfl⟩ := hQ
    refine ⟨S_A ×ˢ S_Q, ?_⟩
    rw [Finset.coe_product, convexHull_prod]

private lemma extremePoints_prod {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (A : Set E₁) (B : Set E₂) :
    (A ×ˢ B).extremePoints ℝ = A.extremePoints ℝ ×ˢ B.extremePoints ℝ := by
  ext ⟨x, y⟩; simp only [mem_extremePoints, mem_prod]
  constructor
  · rintro ⟨⟨hxA, hyB⟩, hext⟩
    refine ⟨⟨hxA, fun u huA v hvA ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩,
      ⟨hyB, fun u huB v hvB ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩⟩
    · have h1 := hext (u, y) ⟨huA, hyB⟩ (v, y) ⟨hvA, hyB⟩
        ⟨a, b, ha, hb, hab, Prod.ext hcomb (by simp [← add_smul, hab])⟩
      exact ⟨congr_arg Prod.fst h1.1, congr_arg Prod.fst h1.2⟩
    · have h1 := hext (x, u) ⟨hxA, huB⟩ (x, v) ⟨hxA, hvB⟩
        ⟨a, b, ha, hb, hab, Prod.ext (by simp [← add_smul, hab]) hcomb⟩
      exact ⟨congr_arg Prod.snd h1.1, congr_arg Prod.snd h1.2⟩
  · rintro ⟨⟨hxA, hxext⟩, ⟨hyB, hyext⟩⟩
    refine ⟨⟨hxA, hyB⟩, fun ⟨u₁, u₂⟩ ⟨hu₁, hu₂⟩ ⟨v₁, v₂⟩ ⟨hv₁, hv₂⟩
      ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := hxext u₁ hu₁ v₁ hv₁ ⟨a, b, ha, hb, hab, congr_arg Prod.fst hcomb⟩
    obtain ⟨rfl, rfl⟩ := hyext u₂ hu₂ v₂ hv₂ ⟨a, b, ha, hb, hab, congr_arg Prod.snd hcomb⟩
    exact ⟨rfl, rfl⟩

/-- Product of a polytope split on the left with a nonempty polytope on the right. -/
lemma isPolytopeSplit_prod_right {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {P P₁ P₂ : Set E₁} {Q : Set E₂} (hQ : IsPolytope Q) (hQne : Q.Nonempty) :
    IsPolytopeSplit (P ×ˢ Q) (P₁ ×ˢ Q) (P₂ ×ˢ Q) ↔ IsPolytopeSplit P P₁ P₂ := by
  have hQext_ne : (Q.extremePoints ℝ).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have h1 := hQ.convexHull_extremePoints
    rw [hemp, convexHull_empty] at h1
    exact hQne.ne_empty h1
  have hss_iff (A B : Set E₁) : A ×ˢ Q ⊂ B ×ˢ Q ↔ A ⊂ B := by
    rw [ssubset_iff_subset_ne, ssubset_iff_subset_ne]
    refine and_congr ?_ (not_congr ?_)
    · refine ⟨fun h x hx ↦ ?_, fun h ⟨x, q⟩ ⟨hx, hq⟩ ↦ ⟨h hx, hq⟩⟩
      have h1 : (x, hQne.some) ∈ A ×ˢ Q := ⟨hx, hQne.some_mem⟩
      exact (h h1).1
    · exact ⟨fun h ↦ by ext x; exact ⟨fun hx ↦ (Set.ext_iff.mp h (x, hQne.some) |>.mp
          ⟨hx, hQne.some_mem⟩).1, fun hx ↦ (Set.ext_iff.mp h (x, hQne.some) |>.mpr
          ⟨hx, hQne.some_mem⟩).1⟩, fun h ↦ h ▸ rfl⟩
  have hun_iff : (P₁ ×ˢ Q) ∪ (P₂ ×ˢ Q) = P ×ˢ Q ↔ P₁ ∪ P₂ = P := by
    rw [← union_prod]
    exact ⟨fun h ↦ by ext x; exact ⟨fun hx ↦ (Set.ext_iff.mp h (x, hQne.some) |>.mp
          ⟨hx, hQne.some_mem⟩).1, fun hx ↦ (Set.ext_iff.mp h (x, hQne.some) |>.mpr
          ⟨hx, hQne.some_mem⟩).1⟩, fun h ↦ h ▸ rfl⟩
  have hext_iff (A : Set E₁) :
      (A ×ˢ Q).extremePoints ℝ ⊆ (P ×ˢ Q).extremePoints ℝ ↔
        A.extremePoints ℝ ⊆ P.extremePoints ℝ := by
    rw [extremePoints_prod, extremePoints_prod]
    refine ⟨fun h x hx ↦ ?_, fun h ⟨x, q⟩ ⟨hx, hq⟩ ↦ ⟨h hx, hq⟩⟩
    have h1 : (x, hQext_ne.some) ∈ A.extremePoints ℝ ×ˢ Q.extremePoints ℝ :=
      ⟨hx, hQext_ne.some_mem⟩
    exact (h h1).1
  have hprod_inter : (P₁ ×ˢ Q) ∩ (P₂ ×ˢ Q) = (P₁ ∩ P₂) ×ˢ Q := by
    ext ⟨x, q⟩; simp only [mem_inter_iff, mem_prod]; tauto
  rw [isPolytopeSplit_def, isPolytopeSplit_def, hprod_inter]
  simp only [isPolytope_prod_right hQ hQne, hss_iff, hun_iff, hext_iff, isFace_prod_right hQne]

/-- Image of `flatFace M F` under the separator coordinate splitting `sepCoordAE`. -/
lemma sepCoordAE_image_flatFace_of_isSeparator (M : Matroid α) [M.Finite]
    {C : Set α} [DecidablePred (· ∈ C)] [(M ↾ C).Finite] [(M ↾ (M.E \ C)).Finite]
    (hC : M.IsSeparator C) {F : Set α} (hFE : F ⊆ M.E) :
    (sepCoordAE M hC.subset_ground) '' flatFace M F =
      flatFace (M ↾ C) (F ∩ C) ×ˢ flatFace (M ↾ (M.E \ C)) (F \ C) := by
  classical
  let _ : Fintype M.E := M.ground_finite.fintype
  let _ : Fintype (M ↾ C).E := (M ↾ C).ground_finite.fintype
  let _ : Fintype (M ↾ (M.E \ C)).E := (M ↾ (M.E \ C)).ground_finite.fintype
  have hfaceC := flatFace_eq_disjointSum M hC.subset_ground
  rw [← hC.delete_eq_contract, delete_eq_restrict] at hfaceC
  have hfaceC_all : flatFace M C = (M.restrictSubtype M.E).basePolytope := by
    have h1 := flatFace_eq_basePolytope_disjointSum M hC.subset_ground
    have h2 : (M ↾ C).disjointSum (M ／ C) (restrict_contract_disjoint M C) = M := by
      refine ext_indep ?_ fun I _ ↦ ?_
      · rw [disjointSum_ground_eq, restrict_ground_eq, contract_ground,
          union_sdiff_cancel hC.subset_ground]
      · rw [disjointSum_indep_iff, ← hC.delete_eq_contract, delete_eq_restrict]
        conv_rhs => rw [hC.eq_disjointSum]
        have hR := disjointSum_indep_iff (M := M ↾ C) (N := M ↾ (M.E \ C))
          (h := disjoint_sdiff_right) (I := I)
        rw [hR]
    rwa [h2] at h1
  rw [hfaceC_all] at hfaceC
  have hsum_split (x : M.E → ℝ) :
      ∑ e ∈ groundFinset M F, x e =
        (∑ a ∈ groundFinset (M ↾ C) (F ∩ C), (sepCoordAE M hC.subset_ground x).1 a) +
          (∑ b ∈ groundFinset (M ↾ (M.E \ C)) (F \ C), (sepCoordAE M hC.subset_ground x).2 b) := by
    let emb₁ : (M ↾ C).E ↪ M.E :=
      ⟨fun a ↦ ⟨a.1, hC.subset_ground a.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    let emb₂ : (M ↾ (M.E \ C)).E ↪ M.E :=
      ⟨fun b ↦ ⟨b.1, b.2.1⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have himg₁ : (groundFinset (M ↾ C) (F ∩ C)).map emb₁ = groundFinset M (F ∩ C) := by
      ext e; rw [Finset.mem_map, mem_groundFinset_iff]
      refine ⟨fun ⟨a, ha, hae⟩ ↦ ?_, fun he ↦ ⟨⟨e.1, by rw [restrict_ground_eq]; exact he.2⟩,
        mem_groundFinset_iff.mpr he, Subtype.ext rfl⟩⟩
      have ha1 : a.1 ∈ F ∩ C := mem_groundFinset_iff.mp ha
      exact (congr_arg Subtype.val hae) ▸ ha1
    have himg₂ : (groundFinset (M ↾ (M.E \ C)) (F \ C)).map emb₂ = groundFinset M (F \ C) := by
      ext e; rw [Finset.mem_map, mem_groundFinset_iff]
      refine ⟨fun ⟨b, hb, hbe⟩ ↦ ?_, fun he ↦ ⟨⟨e.1, by rw [restrict_ground_eq]; exact ⟨e.2, he.2⟩⟩,
        mem_groundFinset_iff.mpr he, Subtype.ext rfl⟩⟩
      have hb1 : b.1 ∈ F \ C := mem_groundFinset_iff.mp hb
      exact (congr_arg Subtype.val hbe) ▸ hb1
    have hdj : Disjoint (groundFinset M (F ∩ C)) (groundFinset M (F \ C)) := by
      rw [Finset.disjoint_left]; intro e he₁ he₂
      exact (mem_groundFinset_iff.mp he₂).2 (mem_groundFinset_iff.mp he₁).2
    have hun : groundFinset M (F ∩ C) ∪ groundFinset M (F \ C) = groundFinset M F := by
      refine Finset.ext fun e ↦ ?_
      rw [Finset.mem_union, mem_groundFinset_iff, mem_groundFinset_iff, mem_groundFinset_iff]
      refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1), fun (heF : e.1 ∈ F) ↦ ?_⟩
      by_cases heC : e.1 ∈ C
      · exact Or.inl ⟨heF, heC⟩
      · exact Or.inr ⟨heF, heC⟩
    conv_lhs =>
      rw [← hun, Finset.sum_union hdj, ← himg₁, ← himg₂, Finset.sum_map, Finset.sum_map]
    simp only [sepCoordAE, sepCoordLE, LinearEquiv.coe_toAffineEquiv,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rfl
  have hrk_split :
      (M.rk F : ℝ) = ((M ↾ C).rk (F ∩ C) : ℝ) + ((M ↾ (M.E \ C)).rk (F \ C) : ℝ) := by
    obtain ⟨I₁, hI₁⟩ := (M ↾ C).exists_isBasis (F ∩ C)
      (by rw [restrict_ground_eq]; exact inter_subset_right)
    obtain ⟨I₂, hI₂⟩ := (M ↾ (M.E \ C)).exists_isBasis (F \ C)
      (by rw [restrict_ground_eq]; exact sdiff_subset_sdiff hFE Subset.rfl)
    have hI₁sub : I₁ ⊆ F ∩ C := hI₁.subset
    have hI₂sub : I₂ ⊆ F \ C := hI₂.subset
    have hdjI : Disjoint I₁ I₂ := Disjoint.mono hI₁sub hI₂sub
      (by rw [disjoint_left]; intro _ h1 h2; exact h2.2 h1.2)
    have hI_ind : M.Indep (I₁ ∪ I₂) := by
      rw [hC.eq_disjointSum]
      have hR := disjointSum_indep_iff (M := M ↾ C) (N := M ↾ (M.E \ C))
        (h := disjoint_sdiff_right) (I := I₁ ∪ I₂)
      rw [hR, restrict_ground_eq, restrict_ground_eq]
      refine ⟨?_, ?_, union_subset (hI₁sub.trans (inter_subset_right.trans subset_union_left))
        (hI₂sub.trans ((sdiff_subset_sdiff hFE Subset.rfl).trans subset_union_right))⟩
      · convert hI₁.indep using 1; ext x; simp only [mem_inter_iff, mem_union]
        exact ⟨fun ⟨hx, hxC⟩ ↦ hx.elim id fun hx2 ↦ False.elim ((hI₂sub hx2).2 hxC),
          fun hx ↦ ⟨Or.inl hx, (hI₁sub hx).2⟩⟩
      · convert hI₂.indep using 1; ext x; simp only [mem_inter_iff, mem_union]
        exact ⟨fun ⟨hx, hxNC⟩ ↦ hx.elim (fun hx1 ↦ False.elim (hxNC.2 (hI₁sub hx1).2)) id,
          fun hx ↦ ⟨Or.inr hx, ⟨hFE (hI₂sub hx).1, (hI₂sub hx).2⟩⟩⟩
    have hI_basis : M.IsBasis (I₁ ∪ I₂) F := by
      refine hI_ind.isBasis_of_subset_of_subset_closure
        (union_subset (hI₁sub.trans inter_subset_left) (hI₂sub.trans sdiff_subset)) fun x hxF ↦ ?_
      by_cases hxC : x ∈ C
      · have hx1 := hI₁.subset_closure ⟨hxF, hxC⟩
        rw [restrict_closure_eq _ (hI₁sub.trans inter_subset_right) hC.subset_ground] at hx1
        exact M.closure_subset_closure subset_union_left hx1.1
      · have hx2 := hI₂.subset_closure ⟨hxF, hxC⟩
        rw [restrict_closure_eq _ (hI₂sub.trans (sdiff_subset_sdiff hFE Subset.rfl))
          sdiff_subset] at hx2
        exact M.closure_subset_closure subset_union_right hx2.1
    rw [hI_basis.rk_eq_ncard, hI₁.rk_eq_ncard, hI₂.rk_eq_ncard,
      ncard_union_eq hdjI (M.set_finite I₁ (hI₁sub.trans (inter_subset_left.trans hFE)))
        (M.set_finite I₂ (hI₂sub.trans (sdiff_subset.trans hFE)))]
    push_cast; rfl
  have hle₁ (u : (M ↾ C).E → ℝ) (hu : u ∈ ((M ↾ C).restrictSubtype (M ↾ C).E).basePolytope) :
      ∑ a ∈ groundFinset (M ↾ C) (F ∩ C), u a ≤ ((M ↾ C).rk (F ∩ C) : ℝ) := by
    rw [← restrictSubtype_rk_groundFinset (M ↾ C) (F ∩ C)]
    exact sum_subset_le_rk_of_mem_basePolytope (groundFinset (M ↾ C) (F ∩ C)) hu
  have hle₂ (v : (M ↾ (M.E \ C)).E → ℝ)
      (hv : v ∈ ((M ↾ (M.E \ C)).restrictSubtype (M ↾ (M.E \ C)).E).basePolytope) :
      ∑ b ∈ groundFinset (M ↾ (M.E \ C)) (F \ C), v b ≤
        ((M ↾ (M.E \ C)).rk (F \ C) : ℝ) := by
    rw [← restrictSubtype_rk_groundFinset (M ↾ (M.E \ C)) (F \ C)]
    exact sum_subset_le_rk_of_mem_basePolytope (groundFinset (M ↾ (M.E \ C)) (F \ C)) hv
  have hbase_iff (x : M.E → ℝ) :
      x ∈ (M.restrictSubtype M.E).basePolytope ↔
        (sepCoordAE M hC.subset_ground x).1 ∈
            ((M ↾ C).restrictSubtype (M ↾ C).E).basePolytope ∧
          (sepCoordAE M hC.subset_ground x).2 ∈
            ((M ↾ (M.E \ C)).restrictSubtype (M ↾ (M.E \ C)).E).basePolytope := by
    rw [hfaceC]; simp only [mem_ofPred_eq, restrict_ground_eq]; rfl
  ext ⟨u, v⟩; simp only [mem_image, mem_prod, mem_flatFace_iff]
  constructor
  · rintro ⟨x, ⟨hxP, hxsum⟩, hxp⟩
    have hu_eq : u = (sepCoordAE M hC.subset_ground x).1 := (congr_arg Prod.fst hxp).symm
    have hv_eq : v = (sepCoordAE M hC.subset_ground x).2 := (congr_arg Prod.snd hxp).symm
    obtain ⟨huP, hvP⟩ := (hbase_iff x).mp hxP
    have h1 := hsum_split x
    rw [hxsum, hrk_split] at h1
    have hle1 := hle₁ _ huP
    have hle2 := hle₂ _ hvP
    have heq1 : ∑ a ∈ groundFinset (M ↾ C) (F ∩ C), (sepCoordAE M hC.subset_ground x).1 a =
        ((M ↾ C).rk (F ∩ C) : ℝ) := by linarith
    have heq2 : ∑ b ∈ groundFinset (M ↾ (M.E \ C)) (F \ C), (sepCoordAE M hC.subset_ground x).2 b =
        ((M ↾ (M.E \ C)).rk (F \ C) : ℝ) := by linarith
    rw [hu_eq, hv_eq]
    exact ⟨⟨huP, heq1⟩, ⟨hvP, heq2⟩⟩
  · rintro ⟨⟨huP, husum⟩, ⟨hvP, hvsum⟩⟩
    refine ⟨(sepCoordAE M hC.subset_ground).symm (u, v), ?_,
      (sepCoordAE M hC.subset_ground).apply_symm_apply (u, v)⟩
    have hsymm := (sepCoordAE M hC.subset_ground).apply_symm_apply (u, v)
    have h1 : (sepCoordAE M hC.subset_ground ((sepCoordAE M hC.subset_ground).symm (u, v))).1 = u :=
      congr_arg Prod.fst hsymm
    have h2 : (sepCoordAE M hC.subset_ground ((sepCoordAE M hC.subset_ground).symm (u, v))).2 = v :=
      congr_arg Prod.snd hsymm
    refine ⟨(hbase_iff _).mpr ?_, ?_⟩
    · rw [h1, h2]; exact ⟨huP, hvP⟩
    · rw [hsum_split, h1, h2, husum, hvsum, hrk_split]

/-- A matroid `M` is a **split matroid** (hyperplane-compatibility formulation of Section 2 of
`arXiv:2202.04371`) if it is finite and any two distinct split hyperplanes of `baseHullCube M`
corresponding to split flacets of `M` are compatible. By minimality of flacets, distinct split
flacets define distinct split hyperplanes on every finite matroid, so `IsHyperplaneSplitMatroid`
coincides unconditionally with `IsSplitMatroid` (`isHyperplaneSplitMatroid_iff_isSplitMatroid`). -/
def IsHyperplaneSplitMatroid (M : Matroid α) : Prop :=
  ∃ (_ : M.Finite), ∀ F G, IsSplitFlacet M F → IsSplitFlacet M G →
    affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M F : Set (M.E → ℝ))) ≠
      affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M G : Set (M.E → ℝ))) →
    AreCompatibleSplitHyperplanes (baseHullCube M)
      (affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M F : Set (M.E → ℝ))))
      (affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M G : Set (M.E → ℝ))))

/-- Definitional unfolding of `IsHyperplaneSplitMatroid`. -/
theorem isHyperplaneSplitMatroid_def (M : Matroid α) :
    IsHyperplaneSplitMatroid M ↔ ∃ (_ : M.Finite), ∀ F G, IsSplitFlacet M F → IsSplitFlacet M G →
      affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M F : Set (M.E → ℝ))) ≠
        affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M G : Set (M.E → ℝ))) →
      AreCompatibleSplitHyperplanes (baseHullCube M)
        (affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M F : Set (M.E → ℝ))))
        (affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M G : Set (M.E → ℝ)))) := Iff.rfl

/-- Every matroid satisfying `IsHyperplaneSplitMatroid` is finite. -/
lemma IsHyperplaneSplitMatroid.finite {M : Matroid α} (hM : IsHyperplaneSplitMatroid M) :
    M.Finite := hM.1

/-- Characterization of `IsHyperplaneSplitMatroid` on a finite matroid `M`. -/
theorem isHyperplaneSplitMatroid_iff {M : Matroid α} [hfin : M.Finite] :
    IsHyperplaneSplitMatroid M ↔ ∀ F G, IsSplitFlacet M F → IsSplitFlacet M G →
      affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M F : Set (M.E → ℝ))) ≠
        affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M G : Set (M.E → ℝ))) →
      AreCompatibleSplitHyperplanes (baseHullCube M)
        (affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M F : Set (M.E → ℝ))))
        (affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M G : Set (M.E → ℝ)))) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hfin, h⟩⟩

private lemma flatFace_eq_inter_affineSpan_baseHullCube (M : Matroid α) [M.Finite]
    (F : Set α) :
    flatFace M F = (M.restrictSubtype M.E).basePolytope ∩
      (affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M F : Set (M.E → ℝ))) :
        Set (M.E → ℝ)) := by
  ext x
  simp only [mem_flatFace_iff, mem_inter_iff, SetLike.mem_coe]
  refine and_congr_right fun hxP ↦ ⟨fun hxF ↦ subset_affineSpan ℝ _ ?_, fun hxA ↦ ?_⟩
  · exact ⟨basePolytope_subset_baseHullCube M hxP, mem_flatHyperplane_iff.mpr hxF⟩
  · have hle : affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M F : Set (M.E → ℝ))) ≤
        flatHyperplane M F :=
      affineSpan_le.mpr inter_subset_right
    exact mem_flatHyperplane_iff.mp (hle hxA)

/-- Unconditional equivalence between `IsHyperplaneSplitMatroid` and `IsSplitMatroid` for
all finite matroids (connected or disconnected). -/
theorem isHyperplaneSplitMatroid_iff_isSplitMatroid (M : Matroid α) :
    IsHyperplaneSplitMatroid M ↔ IsSplitMatroid M := by
  refine ⟨fun ⟨hfin, h⟩ ↦ ⟨hfin, fun F G hF hG hFG ↦ ?_⟩,
    fun ⟨hfin, h⟩ ↦ ⟨hfin, fun F G hF hG hHeq ↦ ?_⟩⟩
  · have _ : M.Finite := hfin
    refine h F G hF hG fun hHeq ↦ hFG ?_
    have hface : flatFace M F = flatFace M G := by
      rw [flatFace_eq_inter_affineSpan_baseHullCube,
        flatFace_eq_inter_affineSpan_baseHullCube, hHeq]
    exact Subset.antisymm (hF.isFlacet.minimal hG.isFlacet.isFlat hface.symm)
      (hG.isFlacet.minimal hF.isFlacet.isFlat hface)
  · have _ : M.Finite := hfin
    exact h F G hF hG fun hEq ↦ hHeq (hEq ▸ rfl)

private lemma iso_isHyperplaneSplitMatroid_mp (e : M.Iso N)
    (hM : IsHyperplaneSplitMatroid M) : IsHyperplaneSplitMatroid N := by
  have _ : M.Finite := hM.finite
  have _ : N.Finite := ⟨by rw [← e.image_ground]; exact ((M.ground_finite.preimage
      Subtype.val_injective.injOn).image _).image _⟩
  rw [isHyperplaneSplitMatroid_iff] at hM ⊢
  intro F' G' hF' hG' hHne'
  have hF'E : F' ⊆ N.E := hF'.1.subset_ground
  have hG'E : G' ⊆ N.E := hG'.1.subset_ground
  let F := e.symm.image F'
  let G := e.symm.image G'
  have hFE : F ⊆ M.E := e.symm.image_subset_ground F'
  have hGE : G ⊆ M.E := e.symm.image_subset_ground G'
  have hF : IsSplitFlacet M F := (iso_isSplitFlacet_image_iff e.symm hF'E).mpr hF'
  have hG : IsSplitFlacet M G := (iso_isSplitFlacet_image_iff e.symm hG'E).mpr hG'
  have hH_img (K : Set α) (hK : K ⊆ M.E) :
      (affineSpan ℝ (baseHullCube N ∩ (flatHyperplane N (e.image K) : Set (N.E → ℝ))) :
        Set (N.E → ℝ)) =
        (isoCoordAE e) '' (affineSpan ℝ (baseHullCube M ∩
          (flatHyperplane M K : Set (M.E → ℝ))) : Set (M.E → ℝ)) := by
    rw [← isoCoordAE_image_baseHullCube e, ← isoCoordAE_image_flatHyperplane e hK,
      ← image_inter (isoCoordAE e).injective, affineEquiv_image_affineSpan (isoCoordAE e)]
  have hHne : affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M F : Set (M.E → ℝ))) ≠
      affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M G : Set (M.E → ℝ))) := fun hEq ↦ hHne' (by
    apply SetLike.coe_injective
    rw [← e.image_symm_image hF'E, ← e.image_symm_image hG'E, hH_img F hFE,
      hH_img G hGE, hEq])
  have hcomp := hM F G hF hG hHne
  rw [areCompatibleSplitHyperplanes_iff, ← e.image_symm_image hF'E, ← e.image_symm_image hG'E,
    hH_img F hFE, hH_img G hGE, ← image_inter (isoCoordAE e).injective,
    ← isoCoordAE_image_baseHullCube e, ← isoCoordAE_image_intrinsicInterior e]
  exact Set.disjoint_image_iff (isoCoordAE e).injective |>.mpr hcomp

/-- Bundled matroid isomorphisms preserve and reflect `IsHyperplaneSplitMatroid`. -/
theorem iso_isHyperplaneSplitMatroid_iff (e : M.Iso N) :
    IsHyperplaneSplitMatroid M ↔ IsHyperplaneSplitMatroid N :=
  ⟨iso_isHyperplaneSplitMatroid_mp e, iso_isHyperplaneSplitMatroid_mp e.symm⟩

/-- Propositional matroid isomorphism preserves and reflects `IsHyperplaneSplitMatroid`. -/
theorem isIso_isHyperplaneSplitMatroid_iff (h : M.IsIso N) :
    IsHyperplaneSplitMatroid M ↔ IsHyperplaneSplitMatroid N :=
  let ⟨e⟩ := h; iso_isHyperplaneSplitMatroid_iff e

/-- A nonempty face `A` of a finite-dimensional convex set `P` with `affineDim A = affineDim P`
equals `P`. -/
lemma isFace_eq_of_affineDim_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P A : Set E} (hface : IsFace P A) (hAne : A.Nonempty)
    (hdim : affineDim A = affineDim P) : A = P := by
  obtain ⟨x₀, hx₀⟩ := hAne
  obtain ⟨l, hl⟩ := hface ⟨x₀, hx₀⟩
  have hAP : A ⊆ P := hface.subset
  have hdir_le : (affineSpan ℝ A).direction ≤ (affineSpan ℝ P).direction :=
    AffineSubspace.direction_le (affineSpan_mono ℝ hAP)
  have hdir_eq : (affineSpan ℝ A).direction = (affineSpan ℝ P).direction := by
    apply Submodule.eq_of_le_of_finrank_eq hdir_le
    rw [affineDim_eq_finrank_direction_affineSpan, affineDim_eq_finrank_direction_affineSpan]
      at hdim
    exact hdim
  have hspan_eq : affineSpan ℝ A = affineSpan ℝ P :=
    AffineSubspace.ext_of_direction_eq hdir_eq
      ⟨x₀, subset_affineSpan ℝ A hx₀, subset_affineSpan ℝ P (hAP hx₀)⟩
  refine Subset.antisymm hAP fun y hyP ↦ ?_
  have hy_span : y ∈ affineSpan ℝ A := hspan_eq ▸ subset_affineSpan ℝ P hyP
  have hly : l y = l x₀ := by
    refine AffineMap.eqOn_affineSpan (f := l.toAffineMap)
      (g := AffineMap.const ℝ E (l x₀)) (s := A) (fun a ha ↦ ?_) hy_span
    have h1 : a ∈ {z | z ∈ P ∧ ∀ w ∈ P, l w ≤ l z} := hl ▸ ha
    have h2 : x₀ ∈ {z | z ∈ P ∧ ∀ w ∈ P, l w ≤ l z} := hl ▸ hx₀
    exact le_antisymm (h2.2 a (hAP ha)) (h1.2 x₀ (hAP hx₀))
  have hx₀' : x₀ ∈ {z | z ∈ P ∧ ∀ w ∈ P, l w ≤ l z} := hl ▸ hx₀
  have hy' : y ∈ {z | z ∈ P ∧ ∀ w ∈ P, l w ≤ l z} :=
    ⟨hyP, fun w hw ↦ hly ▸ hx₀'.2 w hw⟩
  rwa [← hl] at hy'

private lemma sepCoordAE_sum_left (M : Matroid α) [M.Finite]
    {C : Set α} [DecidablePred (· ∈ C)] [(M ↾ C).Finite]
    (hC : M.IsSeparator C) (x : M.E → ℝ) {D : Set α} (hDC : D ⊆ C) :
    let _ : Fintype M.E := M.ground_finite.fintype
    let _ : Fintype (M ↾ C).E := (M ↾ C).ground_finite.fintype
    ∑ a ∈ groundFinset (M ↾ C) D, (sepCoordAE M hC.subset_ground x).1 a =
      ∑ e ∈ groundFinset M D, x e := by
  let _ : Fintype M.E := M.ground_finite.fintype
  let _ : Fintype (M ↾ C).E := (M ↾ C).ground_finite.fintype
  let emb₁ : (M ↾ C).E ↪ M.E :=
    ⟨fun a ↦ ⟨a.1, hC.subset_ground a.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have himg : (groundFinset (M ↾ C) D).map emb₁ = groundFinset M D := by
    ext e; rw [Finset.mem_map, mem_groundFinset_iff]
    refine ⟨fun ⟨a, ha, hae⟩ ↦ ?_, fun he ↦ ⟨⟨e.1, by rw [restrict_ground_eq]; exact hDC he⟩,
      mem_groundFinset_iff.mpr he, Subtype.ext rfl⟩⟩
    have ha1 : a.1 ∈ D := mem_groundFinset_iff.mp ha
    exact (congr_arg Subtype.val hae) ▸ ha1
  rw [← himg, Finset.sum_map]; simp only [sepCoordAE, sepCoordLE, LinearEquiv.coe_toAffineEquiv,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]; rfl

private lemma sepCoordAE_sum_right (M : Matroid α) [M.Finite]
    {C : Set α} [DecidablePred (· ∈ C)] [(M ↾ (M.E \ C)).Finite]
    (hC : M.IsSeparator C) (x : M.E → ℝ) {D : Set α} (hDT : D ⊆ M.E \ C) :
    let _ : Fintype M.E := M.ground_finite.fintype
    let _ : Fintype (M ↾ (M.E \ C)).E := (M ↾ (M.E \ C)).ground_finite.fintype
    ∑ b ∈ groundFinset (M ↾ (M.E \ C)) D, (sepCoordAE M hC.subset_ground x).2 b =
      ∑ e ∈ groundFinset M D, x e := by
  let _ : Fintype M.E := M.ground_finite.fintype
  let _ : Fintype (M ↾ (M.E \ C)).E := (M ↾ (M.E \ C)).ground_finite.fintype
  let emb₂ : (M ↾ (M.E \ C)).E ↪ M.E :=
    ⟨fun b ↦ ⟨b.1, b.2.1⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have himg : (groundFinset (M ↾ (M.E \ C)) D).map emb₂ = groundFinset M D := by
    ext e; rw [Finset.mem_map, mem_groundFinset_iff]
    refine ⟨fun ⟨b, hb, hbe⟩ ↦ ?_, fun he ↦ ⟨⟨e.1, by rw [restrict_ground_eq]; exact hDT he⟩,
      mem_groundFinset_iff.mpr he, Subtype.ext rfl⟩⟩
    have hb1 : b.1 ∈ D := mem_groundFinset_iff.mp hb
    exact (congr_arg Subtype.val hbe) ▸ hb1
  rw [← himg, Finset.sum_map]; simp only [sepCoordAE, sepCoordLE, LinearEquiv.coe_toAffineEquiv,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]; rfl

/-- Image of `baseHullCube M` under the separator coordinate splitting `sepCoordAE`. -/
lemma sepCoordAE_image_baseHullCube_of_isSeparator (M : Matroid α) [M.Finite]
    {C : Set α} [DecidablePred (· ∈ C)] [(M ↾ C).Finite] [(M ↾ (M.E \ C)).Finite]
    (hC : M.IsSeparator C) :
    (sepCoordAE M hC.subset_ground) '' baseHullCube M =
      baseHullCube (M ↾ C) ×ˢ baseHullCube (M ↾ (M.E \ C)) := by
  let _ : Fintype M.E := M.ground_finite.fintype
  let _ : Fintype (M ↾ C).E := (M ↾ C).ground_finite.fintype
  let _ : Fintype (M ↾ (M.E \ C)).E := (M ↾ (M.E \ C)).ground_finite.fintype
  have hmem_iff (x : M.E → ℝ) :
      x ∈ baseHullCube M ↔
        (sepCoordAE M hC.subset_ground x).1 ∈ baseHullCube (M ↾ C) ∧
          (sepCoordAE M hC.subset_ground x).2 ∈ baseHullCube (M ↾ (M.E \ C)) := by
    rw [mem_baseHullCube_iff_forall_connectedComponents,
      mem_baseHullCube_iff_forall_connectedComponents,
      mem_baseHullCube_iff_forall_connectedComponents]
    constructor
    · rintro ⟨hbnd, hcomp⟩
      refine ⟨⟨fun a ↦ by rw [sepCoordAE_apply]; exact hbnd ⟨a.1, hC.subset_ground a.2⟩,
          fun D hD ↦ ?_⟩,
        ⟨fun b ↦ by rw [sepCoordAE_apply]; exact hbnd ⟨b.1, b.2.1⟩, fun D hD ↦ ?_⟩⟩
      · rw [connectedComponents_restrict_separator hC] at hD
        rw [sepCoordAE_sum_left M hC x hD.2, hcomp D hD.1, restrict_rk_eq',
          inter_eq_self_of_subset_left hD.2]
      · rw [connectedComponents_restrict_separator hC.compl] at hD
        rw [sepCoordAE_sum_right M hC x hD.2, hcomp D hD.1, restrict_rk_eq',
          inter_eq_self_of_subset_left hD.2]
    · rintro ⟨⟨hbnd1, hcomp1⟩, ⟨hbnd2, hcomp2⟩⟩
      refine ⟨fun e ↦ ?_, fun D hD ↦ ?_⟩
      · by_cases heC : e.1 ∈ C
        · simpa only [sepCoordAE_apply] using hbnd1 ⟨e.1, by rw [restrict_ground_eq]; exact heC⟩
        · simpa only [sepCoordAE_apply] using
            hbnd2 ⟨e.1, by rw [restrict_ground_eq]; exact ⟨e.2, heC⟩⟩
      · obtain ⟨e₀, he₀, rfl⟩ := mem_connectedComponents_iff.mp hD
        by_cases he₀C : e₀ ∈ C
        · have hsub : {f ∈ M.E | M.CircuitRel e₀ f} ⊆ C :=
            fun f hf ↦ hC.mem_of_circuitRel he₀C hf.2
          have hDC : {f ∈ M.E | M.CircuitRel e₀ f} ∈ (M ↾ C).connectedComponents := by
            rw [connectedComponents_restrict_separator hC]; exact ⟨hD, hsub⟩
          have h1 := hcomp1 _ hDC
          rwa [sepCoordAE_sum_left M hC x hsub, restrict_rk_eq',
            inter_eq_self_of_subset_left hsub] at h1
        · have hsub : {f ∈ M.E | M.CircuitRel e₀ f} ⊆ M.E \ C :=
            fun f hf ↦ hC.compl.mem_of_circuitRel ⟨he₀, he₀C⟩ hf.2
          have hDT : {f ∈ M.E | M.CircuitRel e₀ f} ∈ (M ↾ (M.E \ C)).connectedComponents := by
            rw [connectedComponents_restrict_separator hC.compl]; exact ⟨hD, hsub⟩
          have h1 := hcomp2 _ hDT
          rwa [sepCoordAE_sum_right M hC x hsub, restrict_rk_eq',
            inter_eq_self_of_subset_left hsub] at h1
  ext ⟨u, v⟩; simp only [mem_image, mem_prod]
  constructor
  · rintro ⟨x, hx, hxp⟩
    have hu_eq : u = (sepCoordAE M hC.subset_ground x).1 := (congr_arg Prod.fst hxp).symm
    have hv_eq : v = (sepCoordAE M hC.subset_ground x).2 := (congr_arg Prod.snd hxp).symm
    rw [hu_eq, hv_eq]; exact (hmem_iff x).mp hx
  · rintro ⟨hu, hv⟩
    refine ⟨(sepCoordAE M hC.subset_ground).symm (u, v), ?_,
      (sepCoordAE M hC.subset_ground).apply_symm_apply (u, v)⟩
    have hsymm := (sepCoordAE M hC.subset_ground).apply_symm_apply (u, v)
    have h1 : (sepCoordAE M hC.subset_ground ((sepCoordAE M hC.subset_ground).symm (u, v))).1 = u :=
      congr_arg Prod.fst hsymm
    have h2 : (sepCoordAE M hC.subset_ground ((sepCoordAE M hC.subset_ground).symm (u, v))).2 = v :=
      congr_arg Prod.snd hsymm
    rw [hmem_iff, h1, h2]; exact ⟨hu, hv⟩

private lemma groundFinset_card_eq (K : Matroid α) [K.Finite] {F : Set α} (hFE : F ⊆ K.E) :
    (groundFinset K F).card = F.ncard := by
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1; ext a; simp only [Finset.mem_coe, mem_image, mem_groundFinset_iff, Subtype.exists,
    exists_and_left]
  exact ⟨fun ⟨_, haF, _, rfl⟩ ↦ haF, fun haF ↦ ⟨a, haF, hFE haF, rfl⟩⟩

/-- Uniform matroids have no split flacets. -/
lemma isUniform_not_isSplitFlacet {K : Matroid α} [K.Finite] (hK : IsUniform K)
    (F : Set α) : ¬ IsSplitFlacet K F := by
  classical
  let _ : Fintype K.E := K.ground_finite.fintype
  rintro ⟨hfl, hsplit⟩
  have hFE : F ⊆ K.E := hfl.1.subset_ground
  obtain ⟨x₁, hx₁, hx₁not⟩ := exists_of_ssubset hsplit.2.2.2.1
  have hx₁gt : (K.rk F : ℝ) < ∑ e ∈ groundFinset K F, x₁ e := by
    by_contra hle; push Not at hle
    exact hx₁not ⟨hx₁, mem_halfspaceLe_iff.mpr hle⟩
  have hx₁le_card : ∑ e ∈ groundFinset K F, x₁ e ≤ (F.ncard : ℝ) := by
    have h1 : ∑ e ∈ groundFinset K F, x₁ e ≤ ∑ _e ∈ groundFinset K F, (1 : ℝ) :=
      Finset.sum_le_sum fun e _ ↦ ((mem_baseHullCube_iff.mp hx₁).2 e).2
    rwa [Finset.sum_const, nsmul_eq_mul, mul_one, groundFinset_card_eq K hFE] at h1
  have hrk_lt_card : K.rk F < F.ncard := by exact_mod_cast hx₁gt.trans_le hx₁le_card
  have hrank_lt : K.rank < F.ncard := by
    by_contra hle; push Not at hle
    have hFind : K.Indep F := by
      rw [hK, unifOn_indep_iff, (K.set_finite F hFE).encard_eq_coe]
      exact ⟨hFE, Nat.cast_le.mpr hle⟩
    rw [hFind.rk_eq_ncard] at hrk_lt_card; omega
  have hrk_eq : K.rk F = K.rank := by
    obtain ⟨I, hIF, hIcard⟩ := exists_subset_card_eq (by omega : K.rank ≤ F.ncard)
    have hIind : K.Indep I := by
      rw [hK, unifOn_indep_iff, (K.set_finite I (hIF.trans hFE)).encard_eq_coe]
      exact ⟨hIF.trans hFE, Nat.cast_le.mpr hIcard.le⟩
    exact le_antisymm (K.rk_le_rank F) (by rw [← hIcard, ← hIind.rk_eq_ncard]; exact K.rk_mono hIF)
  have hsumE : ∑ e : K.E, x₁ e = (K.rank : ℝ) := by
    have h2 := AffineMap.eqOn_affineSpan (f := (flatCoordLM K K.E).toAffineMap)
      (g := AffineMap.const ℝ (K.E → ℝ) (K.rank : ℝ)) (s := (K.restrictSubtype K.E).basePolytope)
      (fun y hy ↦ by
        change flatCoordLM K K.E y = (K.rank : ℝ)
        rw [flatCoordLM_apply, show groundFinset K K.E = Finset.univ by ext e; simp [e.2],
          ← restrictSubtype_rank_eq K]
        exact sum_eq_rank_of_mem_basePolytope hy) (mem_baseHullCube_iff.mp hx₁).1
    simpa [flatCoordLM_apply, show groundFinset K K.E = Finset.univ by ext e; simp [e.2]] using h2
  have hsub_le : ∑ e ∈ groundFinset K F, x₁ e ≤ ∑ e : K.E, x₁ e :=
    Finset.sum_le_univ_sum_of_nonneg fun e ↦ ((mem_baseHullCube_iff.mp hx₁).2 e).1
  rw [hrk_eq] at hx₁gt; linarith

/-- Every flacet `F` of a finite matroid `K` has positive rank and is not equal to `K.E`. -/
lemma isFlacet_pos_rk_and_ne_ground {K : Matroid α} [K.Finite] {F : Set α}
    (hF : IsFlacet K F) : 0 < K.rk F ∧ F ≠ K.E := by
  classical
  let _ : Fintype K.E := K.ground_finite.fintype
  constructor
  · by_contra h0; push Not at h0
    have hF0 : K.rk F = 0 := by omega
    exact hF.2.1.2.2.1 (by
      ext x; simp only [mem_flatFace_iff, hF0, Nat.cast_zero, and_iff_left_iff_imp]; intro hxP
      have hle : ∑ e ∈ groundFinset K F, x e ≤ (0 : ℝ) := by
        have h1 := sum_subset_le_rk_of_mem_basePolytope (groundFinset K F) hxP
        rwa [restrictSubtype_rk_groundFinset, hF0, Nat.cast_zero] at h1
      have hge : (0 : ℝ) ≤ ∑ e ∈ groundFinset K F, x e :=
        Finset.sum_nonneg fun e _ ↦ ((mem_basePolytope_bounds hxP).1 e).1
      linarith)
  · intro hEq; exact hF.2.1.2.2.1 (by
      ext x; simp only [mem_flatFace_iff, and_iff_left_iff_imp]; intro hxP
      subst hEq; rw [show groundFinset K K.E = Finset.univ by ext e; simp [e.2], rk_ground,
        ← restrictSubtype_rank_eq K]
      exact sum_eq_rank_of_mem_basePolytope hxP)

private lemma connected_rank_lt_ncard (K : Matroid α) [K.Finite] (hKconn : K.Connected)
    (h2 : 2 ≤ K.E.ncard) : K.rank < K.E.ncard := by
  by_contra hge; push Not at hge
  have hKind : K.Indep K.E := by
    obtain ⟨B, hB⟩ := K.exists_isBase
    have hBE : B = K.E := eq_of_subset_of_ncard_le hB.subset_ground
      (by rw [hB.ncard_eq_rank]; omega) K.ground_finite
    exact hBE ▸ hB.indep
  obtain ⟨a, ha⟩ := (ncard_pos K.ground_finite).mp (by omega)
  have hne : (K.E \ {a}).Nonempty := (ncard_pos K.ground_finite.sdiff).mp
    (by rw [ncard_sdiff_singleton_of_mem ha]; omega)
  obtain ⟨b, hb⟩ := hne
  rcases (connected_iff_forall_circuitRel.mp hKconn) a ha b hb.1 with
    ⟨rfl, _⟩ | ⟨D, hD, _, _⟩
  · exact hb.2 rfl
  · exact hD.not_indep (hKind.subset hD.subset_ground)

/-- On a finite connected matroid `M`, `IsHyperplaneSplitMatroid M` coincides with
`IsSplitMatroid M`. -/
theorem isHyperplaneSplitMatroid_iff_isSplitMatroid_of_connected (M : Matroid α)
    [M.Finite] [M.Connected] :
    IsHyperplaneSplitMatroid M ↔ IsSplitMatroid M := by
  classical
  let _ : Fintype M.E := M.ground_finite.fintype
  rw [isHyperplaneSplitMatroid_iff, isSplitMatroid_iff]
  refine ⟨fun h F G hF hG hFG ↦ h F G hF hG fun hHeq ↦ hFG ?_,
    fun h F G hF hG hHeq ↦ h F G hF hG fun hEq ↦ hHeq (hEq ▸ rfl)⟩
  have hFflat := hF.1.1
  have hGflat := hG.1.1
  obtain ⟨hrF_pos, hFneE⟩ := isFlacet_pos_rk_and_ne_ground hF.1
  obtain ⟨hrG_pos, hGneE⟩ := isFlacet_pos_rk_and_ne_ground hG.1
  have hFE : F ⊆ M.E := hFflat.subset_ground
  have hGE : G ⊆ M.E := hGflat.subset_ground
  have hFcard2 : 2 ≤ F.ncard := by
    obtain ⟨x₁, hx₁, hx₁not⟩ := exists_of_ssubset hF.2.2.2.2.1
    have hx₁gt : (M.rk F : ℝ) < ∑ e ∈ groundFinset M F, x₁ e := by
      by_contra hle; push Not at hle
      exact hx₁not ⟨hx₁, mem_halfspaceLe_iff.mpr hle⟩
    have hx₁le_card : ∑ e ∈ groundFinset M F, x₁ e ≤ (F.ncard : ℝ) := by
      have h1 : ∑ e ∈ groundFinset M F, x₁ e ≤ ∑ _e ∈ groundFinset M F, (1 : ℝ) :=
        Finset.sum_le_sum fun e _ ↦ ((mem_baseHullCube_iff.mp hx₁).2 e).2
      rwa [Finset.sum_const, nsmul_eq_mul, mul_one, groundFinset_card_eq M hFE] at h1
    have hrk_lt : M.rk F < F.ncard := by exact_mod_cast hx₁gt.trans_le hx₁le_card
    omega
  have hCne : (M.E \ F).Nonempty := sdiff_nonempty.mpr fun hs ↦ hFneE (Subset.antisymm hFE hs)
  have hMcard2 : 2 ≤ M.E.ncard := hFcard2.trans (ncard_le_ncard hFE M.ground_finite)
  have hCcard2 : 2 ≤ (M.E \ F).ncard := by
    by_contra hlt; push Not at hlt
    have hC1 : (M.E \ F).ncard = 1 := by
      have := (ncard_pos M.ground_finite.sdiff).mpr hCne; omega
    obtain ⟨c, hc⟩ := ncard_eq_one.mp hC1
    have hcE : c ∈ M.E := (hc ▸ mem_singleton c : c ∈ M.E \ F).1
    have hFcompl : M.E \ {c} = F := by rw [← hc, sdiff_sdiff_cancel_left hFE]
    have hcol : M.IsColoop c := by
      rw [isColoop_iff_notMem_closure_compl hcE, hFcompl, hFflat.closure]
      exact fun hcF ↦ (hc ▸ mem_singleton c : c ∈ M.E \ F).2 hcF
    rw [hcol.eq_singleton_of_connected, ncard_singleton] at hMcard2; omega
  have _ : (M ↾ F).Finite := ⟨by rw [restrict_ground_eq]; exact M.set_finite F hFE⟩
  have _ : (M ／ F).Finite := ⟨by rw [contract_ground]; exact M.ground_finite.sdiff⟩
  have hdim_fl := affineDim_flatFace_eq M hFE
  have hdim_F := basePolytopeDim_restrictSubtype_le_and_iff F.ncard (K := M ↾ F)
    (by rw [restrict_ground_eq])
    (by rw [restrict_ground_eq]; exact (ncard_pos (M.set_finite F hFE)).mp (by omega))
  rw [restrict_ground_eq] at hdim_F
  have hdim_C := basePolytopeDim_restrictSubtype_le_and_iff (M.E \ F).ncard (K := M ／ F)
    (by rw [contract_ground]) (by rw [contract_ground]; exact hCne)
  rw [contract_ground] at hdim_C
  have hdim_P : affineDim (M.restrictSubtype M.E).basePolytope = (M.E.ncard - 1 : ℤ) := by
    have _ : (M.restrictSubtype M.E).Connected := (restrictSubtype_connected_iff M).mpr ‹_›
    rw [affineDim_def, ← basePolytopeDim_def, basePolytopeDim_eq_card_sub_one_of_connected,
      restrictSubtype_ground, ncard_univ, Nat.card_coe_set_eq]
    omega
  have hcard_sum : F.ncard + (M.E \ F).ncard = M.E.ncard := by
    rw [← ncard_union_eq disjoint_sdiff_right (M.set_finite F hFE) M.ground_finite.sdiff,
      union_sdiff_cancel hFE]
  have hfl_dim := hF.1.2.1.2.2.2
  have hconnF : (M ↾ F).Connected := hdim_F.2.mp (by omega)
  have hconnC : (M ／ F).Connected := hdim_C.2.mp (by omega)
  have hrF_lt : M.rk F < F.ncard := by
    have h1 := connected_rank_lt_ncard (M ↾ F) hconnF (by rwa [restrict_ground_eq])
    rwa [← rk_ground, restrict_ground_eq, restrict_rk_eq', inter_self] at h1
  have hcrk := M.contract_rk_add_rk_eq F (M.E \ F)
  rw [union_comm, union_sdiff_cancel hFE, rk_ground, ← contract_ground, rk_ground] at hcrk
  have hrC_pos : 1 ≤ (M ／ F).rank := by
    by_contra h0; push Not at h0
    obtain ⟨B, hB⟩ := M.exists_isBasis F
    have hBbase : M.IsBase B := hB.indep.isBase_of_forall_insert fun e ⟨heE, heB⟩ hI ↦ by
      have hle := M.rk_mono (insert_subset heE (hB.subset.trans hFE))
      rw [hI.rk_eq_ncard, ncard_insert_of_notMem heB (M.set_finite B (hB.subset.trans hFE)),
        ← hB.rk_eq_ncard, rk_ground] at hle
      omega
    have hFEq : M.E ⊆ F := hBbase.closure_eq ▸ hFflat.closure ▸ M.closure_subset_closure hB.subset
    exact hFneE (Subset.antisymm hFE hFEq)
  have hrC_lt : (M ／ F).rank < (M.E \ F).ncard := by
    have h1 := connected_rank_lt_ncard (M ／ F) hconnC (by rwa [contract_ground])
    rwa [contract_ground] at h1
  let pF : ℝ := (M.rk F : ℝ) / (F.ncard : ℝ)
  let pC : ℝ := ((M ／ F).rank : ℝ) / ((M.E \ F).ncard : ℝ)
  have hpF_pos : 0 < pF :=
    div_pos (by exact_mod_cast hrF_pos) (by exact_mod_cast (by omega : 0 < F.ncard))
  have hpF_lt1 : pF < 1 := (div_lt_one (by exact_mod_cast (by omega : 0 < F.ncard))).mpr
    (by exact_mod_cast hrF_lt)
  have hpC_pos : 0 < pC := div_pos (by exact_mod_cast hrC_pos)
    (by exact_mod_cast (by omega : 0 < (M.E \ F).ncard))
  have hpC_lt1 : pC < 1 := (div_lt_one (by exact_mod_cast (by omega : 0 < (M.E \ F).ncard))).mpr
    (by exact_mod_cast hrC_lt)
  let x₁ : M.E → ℝ := fun e ↦ if e.1 ∈ F then pF else pC
  have hgfF_card : (groundFinset M F).card = F.ncard := groundFinset_card_eq M hFE
  have hgfC_card : (Finset.univ \ groundFinset M F).card = (M.E \ F).ncard := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1; ext a
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_image,
      mem_groundFinset_iff, Subtype.exists, Set.mem_sdiff]
    exact ⟨fun ⟨_, ha, hnot, rfl⟩ ↦ ⟨ha, hnot⟩, fun ha ↦ ⟨a, ha.1, ha.2, rfl⟩⟩
  have hx₁_sumF : ∑ e ∈ groundFinset M F, x₁ e = (M.rk F : ℝ) := by
    have h1 : ∑ e ∈ groundFinset M F, x₁ e = ∑ _e ∈ groundFinset M F, pF :=
      Finset.sum_congr rfl fun e he ↦ by simp [x₁, mem_groundFinset_iff.mp he]
    rw [h1, Finset.sum_const, nsmul_eq_mul, hgfF_card, mul_div_cancel₀ _
      (by exact_mod_cast (by omega : F.ncard ≠ 0))]
  have hx₁_sum_all : ∑ e : M.E, x₁ e = (M.rank : ℝ) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ (groundFinset M F)), hx₁_sumF]
    have h1 : ∑ e ∈ Finset.univ \ groundFinset M F, x₁ e =
        ∑ _e ∈ Finset.univ \ groundFinset M F, pC :=
      Finset.sum_congr rfl fun e he ↦ by
        simp [x₁, show e.1 ∉ F from fun hf ↦ (Finset.mem_sdiff.mp he).2
          (mem_groundFinset_iff.mpr hf)]
    rw [h1, Finset.sum_const, nsmul_eq_mul, hgfC_card, mul_div_cancel₀ _
      (by exact_mod_cast (by omega : (M.E \ F).ncard ≠ 0))]
    have hcast : ((M ／ F).rank : ℝ) + (M.rk F : ℝ) = (M.rank : ℝ) := by exact_mod_cast hcrk
    linarith
  have hx₁_cube : x₁ ∈ baseHullCube M := by
    rw [baseHullCube_eq_hypersimplex_of_connected, mem_hypersimplex_iff]
    exact ⟨fun e ↦ by dsimp only [x₁]; split_ifs <;> linarith,
      fun e ↦ by dsimp only [x₁]; split_ifs <;> linarith, hx₁_sum_all⟩
  have hevalG (x : M.E → ℝ) (hxC : x ∈ baseHullCube M)
      (hxF : ∑ e ∈ groundFinset M F, x e = (M.rk F : ℝ)) :
      ∑ e ∈ groundFinset M G, x e = (M.rk G : ℝ) := by
    have h1 : x ∈ (affineSpan ℝ (baseHullCube M ∩
        (flatHyperplane M G : Set (M.E → ℝ))) : Set (M.E → ℝ)) := by
      rw [← hHeq]; exact subset_affineSpan ℝ _ ⟨hxC, mem_flatHyperplane_iff.mpr hxF⟩
    simpa [flatCoordLM_apply] using AffineMap.eqOn_affineSpan
      (f := (flatCoordLM M G).toAffineMap) (g := AffineMap.const ℝ (M.E → ℝ) (M.rk G : ℝ))
      (s := baseHullCube M ∩ (flatHyperplane M G : Set (M.E → ℝ)))
      (fun y hy ↦ by simpa [flatCoordLM_apply] using mem_flatHyperplane_iff.mp hy.2) h1
  have hx₁_G := hevalG x₁ hx₁_cube hx₁_sumF
  let ε : ℝ := min (min pF (1 - pF)) (min pC (1 - pC))
  have hε : 0 < ε := lt_min (lt_min hpF_pos (by linarith)) (lt_min hpC_pos (by linarith))
  have hε1 : ε ≤ pF := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ 1 - pF := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ pC := (min_le_right _ _).trans (min_le_left _ _)
  have hε4 : ε ≤ 1 - pC := (min_le_right _ _).trans (min_le_right _ _)
  have hpert (u v : M.E) (huv : u ≠ v) (huvF : u.1 ∈ F ↔ v.1 ∈ F) : u.1 ∈ G ↔ v.1 ∈ G := by
    let x₂ : M.E → ℝ := fun e ↦ x₁ e + (if e = u then ε else 0) - (if e = v then ε else 0)
    have hx₂_bounds (e : M.E) : 0 ≤ x₂ e ∧ x₂ e ≤ 1 := by
      dsimp only [x₂, x₁]
      by_cases heu : e = u
      · subst heu; simp only [↓reduceIte, huv, sub_zero]
        split_ifs <;> exact ⟨by linarith, by linarith⟩
      · by_cases hev : e = v
        · subst hev; simp only [heu, ↓reduceIte, add_zero]
          split_ifs <;> exact ⟨by linarith, by linarith⟩
        · simp only [heu, hev, ↓reduceIte, add_zero, sub_zero]
          split_ifs <;> exact ⟨by linarith, by linarith⟩
    have hx₂_cube : x₂ ∈ baseHullCube M := by
      rw [baseHullCube_eq_hypersimplex_of_connected, mem_hypersimplex_iff]
      refine ⟨fun e ↦ (hx₂_bounds e).1, fun e ↦ (hx₂_bounds e).2, ?_⟩
      simp only [x₂, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, hx₁_sum_all]; ring
    have hx₂_sumF : ∑ e ∈ groundFinset M F, x₂ e = (M.rk F : ℝ) := by
      simp only [x₂, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        mem_groundFinset_iff, hx₁_sumF]
      by_cases huF : u.1 ∈ F
      · have hvF : v.1 ∈ F := huvF.mp huF; simp [huF, hvF]
      · have hvF : v.1 ∉ F := fun h ↦ huF (huvF.mpr h); simp [huF, hvF]
    have hx₂_G := hevalG x₂ hx₂_cube hx₂_sumF
    simp only [x₂, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      mem_groundFinset_iff, hx₁_G] at hx₂_G
    by_cases huG : u.1 ∈ G <;> by_cases hvG : v.1 ∈ G <;> simp [huG, hvG] at hx₂_G ⊢ <;> linarith
  obtain ⟨a₀, ha₀F⟩ := (ncard_pos (M.set_finite F hFE)).mp (by omega)
  obtain ⟨b₀, hb₀C⟩ := hCne
  have hsameF : ∀ a ∈ F, (a ∈ G ↔ a₀ ∈ G) := fun a haF ↦ by
    by_cases haa₀ : a = a₀
    · subst haa₀; rfl
    · exact hpert ⟨a, hFE haF⟩ ⟨a₀, hFE ha₀F⟩ (fun h ↦ haa₀ (congr_arg Subtype.val h))
        (iff_of_true haF ha₀F)
  have hsameC : ∀ b ∈ M.E \ F, (b ∈ G ↔ b₀ ∈ G) := fun b hbC ↦ by
    by_cases hbb₀ : b = b₀
    · subst hbb₀; rfl
    · exact hpert ⟨b, hbC.1⟩ ⟨b₀, hb₀C.1⟩ (fun h ↦ hbb₀ (congr_arg Subtype.val h))
        (iff_of_false hbC.2 hb₀C.2)
  by_cases ha₀G : a₀ ∈ G <;> by_cases hb₀G : b₀ ∈ G
  · exfalso; apply hGneE; refine Subset.antisymm hGE fun x hxE ↦ ?_
    by_cases hxF : x ∈ F
    · exact (hsameF x hxF).mpr ha₀G
    · exact (hsameC x ⟨hxE, hxF⟩).mpr hb₀G
  · exfalso; apply hFG; ext x; refine ⟨fun hxF ↦ (hsameF x hxF).mpr ha₀G,
      fun hxG ↦ by_contra fun hxF ↦ hb₀G ((hsameC x ⟨hGE hxG, hxF⟩).mp hxG)⟩
  · exfalso
    have hGeqC : G = M.E \ F := by
      ext x; refine ⟨fun hxG ↦ ⟨hGE hxG, fun hxF ↦ ha₀G ((hsameF x hxF).mp hxG)⟩,
        fun hxC ↦ (hsameC x hxC).mpr hb₀G⟩
    have hsumC : ∑ e ∈ groundFinset M (M.E \ F), x₁ e = ((M ／ F).rank : ℝ) := by
      have h1 : ∑ e ∈ groundFinset M (M.E \ F), x₁ e = ∑ _e ∈ groundFinset M (M.E \ F), pC :=
        Finset.sum_congr rfl fun e he ↦ by simp [x₁, (mem_groundFinset_iff.mp he).2]
      have hcard : (groundFinset M (M.E \ F)).card = (M.E \ F).ncard :=
        groundFinset_card_eq M Set.sdiff_subset
      rw [h1, Finset.sum_const, nsmul_eq_mul, hcard, mul_div_cancel₀ _
        (by exact_mod_cast (by omega : (M.E \ F).ncard ≠ 0))]
    rw [hGeqC, hsumC] at hx₁_G
    have hrk_eq : (M ／ F).rank = M.rk (M.E \ F) := by exact_mod_cast hx₁_G
    rcases (isSeparator_iff_rk_add_rk_compl_eq_rank.mpr ⟨hFE, by omega⟩).eq_empty_or_eq_ground
      with h0 | hEqE
    · subst h0; simp at hrF_pos
    · exact hFneE hEqE
  · exfalso; have hG0 : G = ∅ := by
      ext x; refine ⟨fun hxG ↦ ?_, False.elim⟩
      by_cases hxF : x ∈ F
      · exact ha₀G ((hsameF x hxF).mp hxG)
      · exact hb₀G ((hsameC x ⟨hGE hxG, hxF⟩).mp hxG)
    subst hG0; simp at hrG_pos

end SplitDirectSum

end Papers.arxiv_2202_04371
