module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Dow, Klaas Pieter Hart, Jan van Mill,
   and Hans Vermeer, "Some realcompact spaces", arXiv:2211.16545,
   https://arxiv.org/abs/2211.16545. Original paper copyright (c) 2022-2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactification.GleasonCover.Basic
public import Papers.arxiv_2211_16545.Defs
public import Papers.arxiv_2211_16545.Helpers
public import Papers.arxiv_2211_16545.PlankV
public import TauCeti.Topology.Maps.Proper.Basic

import PaperLib.MeasureTheory.Constructions.BaireRealcompact
import PaperLib.Topology.Compactness.Pseudocompact

/-!
# Proper Irreducible Map from $\mathbb{V}$ onto $\mathbb{J}$ and the Iliadis Absolute

This module formalizes the closing "Comments" subsection of Section 4 of Alan Dow, Klaas Pieter
Hart, Jan van Mill, and Hans Vermeer, *Some realcompact spaces* (`arXiv:2211.16545`):

1. **Perfect irreducible product map**: the canonical Stone--Čech extensions
   $q_1 : \beta\omega_1 \to \omega_1 + 1$ (`Papers.arxiv_2211_16545.plankVFactorMap1`) and
   $q_2 : \beta\omega_0 \to \omega_0 + 1$ (`Papers.arxiv_2211_16545.plankVFactorMap2`) and their
   product $q_1 \times q_2$ (`Papers.arxiv_2211_16545.plankVProdMap`) are proper (perfect) and
   irreducible, with $(q_1 \times q_2)^{-1}(\mathbb{J}) = \mathbb{V}$
   (`Papers.arxiv_2211_16545.preimage_plankVProdMap_compl_infty`).
2. **Failure of realcompactness preservation under perfect maps**: restricting $q_1 \times q_2$ to
   $\mathbb{V}$ yields a proper irreducible continuous surjection
   `plankVToPlankJ : PlankV → PlankJ` from the realcompact Tychonoff space $\mathbb{V}$ onto the
   non-realcompact Tychonoff space $\mathbb{J}$
   (`Papers.arxiv_2211_16545.exists_isProperMap_surjective_plankV_to_plankJ`).
3. **Extremal disconnectedness and the Iliadis absolute**: $\mathbb{V}$ is extremally
   disconnected (`Papers.arxiv_2211_16545.instExtremallyDisconnectedPlankV`), exhibits the
   Iliadis absolute of $\mathbb{J}$
   (`Papers.arxiv_2211_16545.isIliadisAbsolute_plankVToPlankJ`), and is canonically homeomorphic
   over $\mathbb{J}$ to the preimage of $\mathbb{J}$ in the Gleason cover
   `GleasonCover (OnePoint DiscreteOmega1 × OnePoint ℕ)`
   (`Papers.arxiv_2211_16545.plankVGleasonAbsoluteHomeomorph`,
   `Papers.arxiv_2211_16545.plankVToPlankJ_plankVGleasonAbsoluteHomeomorph`).

## Main declarations

- `Papers.arxiv_2211_16545.plankVFactorMap1`,
  `Papers.arxiv_2211_16545.isProperMap_plankVFactorMap1`,
  `Papers.arxiv_2211_16545.isIrreducibleMap_plankVFactorMap1`,
  `Papers.arxiv_2211_16545.plankVFactorMap2`,
  `Papers.arxiv_2211_16545.isProperMap_plankVFactorMap2`,
  `Papers.arxiv_2211_16545.isIrreducibleMap_plankVFactorMap2`,
  `Papers.arxiv_2211_16545.plankVProdMap`,
  `Papers.arxiv_2211_16545.isProperMap_plankVProdMap`,
  `Papers.arxiv_2211_16545.isIrreducibleMap_plankVProdMap`:
  canonical Stone--Čech-to-one-point compactification maps and their product.
- `Papers.arxiv_2211_16545.preimage_plankVProdMap_compl_infty`,
  `Papers.arxiv_2211_16545.plankVToPlankJ`,
  `Papers.arxiv_2211_16545.isProperMap_plankVToPlankJ`,
  `Papers.arxiv_2211_16545.isIrreducibleMap_plankVToPlankJ`,
  `Papers.arxiv_2211_16545.surjective_plankVToPlankJ`,
  `Papers.arxiv_2211_16545.exists_isProperMap_surjective_plankV_to_plankJ`:
  the restricted proper irreducible map $\mathbb{V} \to \mathbb{J}$ and non-preservation of
  realcompactness under perfect maps.
- `Papers.arxiv_2211_16545.instExtremallyDisconnectedPlankV`,
  `Papers.arxiv_2211_16545.IsIliadisAbsolute`,
  `Papers.arxiv_2211_16545.isIliadisAbsolute_plankVToPlankJ`,
  `Papers.arxiv_2211_16545.not_extremallyDisconnected_plankJ`,
  `Papers.arxiv_2211_16545.not_isIliadisAbsolute_id_plankJ`,
  `Papers.arxiv_2211_16545.plankVGleasonAbsolute`,
  `Papers.arxiv_2211_16545.plankVGleasonToPlankV`,
  `Papers.arxiv_2211_16545.bijective_plankVGleasonToPlankV`,
  `Papers.arxiv_2211_16545.isProperMap_plankVGleasonToPlankV`,
  `Papers.arxiv_2211_16545.plankVGleasonAbsoluteHomeomorph`,
  `Papers.arxiv_2211_16545.plankVToPlankJ_plankVGleasonAbsoluteHomeomorph`:
  extremal disconnectedness of $\mathbb{V}$ and its characterization as the Iliadis absolute of
  $\mathbb{J}$.

## Source correspondence

`main.tex`, Section 4, Subsection "Comments" (`lines 490–506`):
- Perfect irreducible maps $\beta\omega_1 \to \omega_1 + 1$, $\beta\omega_0 \to \omega_0 + 1$,
  and $\Pi \to (\omega_1 + 1) \times (\omega_0 + 1)$ (`lines 492–496`):
  `plankVFactorMap1`, `isProperMap_plankVFactorMap1`, `isIrreducibleMap_plankVFactorMap1`,
  `plankVFactorMap2`, `isProperMap_plankVFactorMap2`, `isIrreducibleMap_plankVFactorMap2`,
  `plankVProdMap`, `isProperMap_plankVProdMap`, `isIrreducibleMap_plankVProdMap`.
- Preimage identity and perfect map $\mathbb{V} \to \mathbb{J}$ not preserving realcompactness
  (`lines 497–502`): `preimage_plankVProdMap_compl_infty`, `plankVToPlankJ`,
  `isProperMap_plankVToPlankJ`, `isIrreducibleMap_plankVToPlankJ`, `surjective_plankVToPlankJ`,
  `exists_isProperMap_surjective_plankV_to_plankJ`.
- Extremal disconnectedness of $\mathbb{V}$ and identification as the absolute of $\mathbb{J}$
  (`lines 504–505`): `instExtremallyDisconnectedPlankV`, `IsIliadisAbsolute`,
  `isIliadisAbsolute_plankVToPlankJ`, `not_extremallyDisconnected_plankJ`,
  `not_isIliadisAbsolute_id_plankJ`, `plankVGleasonAbsolute`, `plankVGleasonToPlankV`,
  `bijective_plankVGleasonToPlankV`, `isProperMap_plankVGleasonToPlankV`,
  `plankVGleasonAbsoluteHomeomorph`, `plankVToPlankJ_plankVGleasonAbsoluteHomeomorph`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2211_16545

open Cardinal Filter Function Set Topology TopologicalSpace
open scoped OnePoint

private instance instInfiniteDiscreteOmega1Maps : Infinite DiscreteOmega1 :=
  DiscreteOmega1.infinite

/-! ### 1. Perfect irreducible factor and product maps -/

section ProperIrreducibleHelpers

private lemma isHausdorffCompactification_onePoint_of_discrete_infinite {D : Type*}
    [TopologicalSpace D] [DiscreteTopology D] [Infinite D] :
    IsHausdorffCompactification ((↑) : D → OnePoint D) := by
  have : NoncompactSpace D := not_compactSpace_iff.mp fun hc ↦
    (Set.infinite_univ : (Set.univ : Set D).Infinite) hc.isCompact_univ.finite_of_discrete
  exact isHausdorffCompactification_iff.mpr
    ⟨inferInstance, inferInstance, OnePoint.isDenseEmbedding_coe⟩

private lemma isProperMap_and_isIrreducibleMap_stoneCechExtend_onePoint {D : Type*}
    [TopologicalSpace D] [DiscreteTopology D] [Infinite D] :
    IsProperMap (stoneCechExtend (OnePoint.continuous_coe : Continuous ((↑) : D → OnePoint D))) ∧
      IsIrreducibleMap
        (stoneCechExtend (OnePoint.continuous_coe : Continuous ((↑) : D → OnePoint D))) ∧
      stoneCechExtend (OnePoint.continuous_coe : Continuous ((↑) : D → OnePoint D)) ⁻¹' {∞} =
        (Set.range (stoneCechUnit : D → StoneCech D))ᶜ := by
  let q : StoneCech D → OnePoint D := stoneCechExtend OnePoint.continuous_coe
  have hq : Continuous q := continuous_stoneCechExtend OnePoint.continuous_coe
  have hcomm : q ∘ stoneCechUnit = ((↑) : D → OnePoint D) :=
    stoneCechExtend_extends OnePoint.continuous_coe
  have hι₁ := isHausdorffCompactification_stoneCechUnit_of_discrete (D := D)
  have hι₂ := isHausdorffCompactification_onePoint_of_discrete_infinite (D := D)
  have hprop : IsProperMap q := hι₁.isProperMap_of_continuous_comp_eq hι₂ hq hcomm
  have hsurj : Surjective q := hι₁.surjective_of_continuous_comp_eq hι₂ hq hcomm
  have hpre : q ⁻¹' {∞} = (Set.range (stoneCechUnit : D → StoneCech D))ᶜ := by
    have hrem := hι₁.preimage_compactificationRemainder_eq hι₂ hq hcomm
    have hrem₂ : compactificationRemainder ((↑) : D → OnePoint D) = {∞} := by
      ext y
      rw [mem_compactificationRemainder_iff, OnePoint.notMem_range_coe_iff, mem_singleton_iff]
    have hrem₁ : compactificationRemainder (stoneCechUnit : D → StoneCech D) =
        (Set.range (stoneCechUnit : D → StoneCech D))ᶜ := by
      ext y
      simp
    rwa [hrem₂, hrem₁] at hrem
  refine ⟨hprop, isIrreducibleMap_iff.mpr ⟨hq, hsurj, fun F hF him ↦ ?_⟩, hpre⟩
  have hsub : Set.range (stoneCechUnit : D → StoneCech D) ⊆ F := by
    rintro _ ⟨d, rfl⟩
    obtain ⟨y, hyF, hqy⟩ := him.symm ▸ mem_univ (d : OnePoint D)
    rwa [← hι₁.eq_apply_of_map_eq hι₂ hq hcomm hqy]
  exact univ_subset_iff.mp
    ((denseRange_stoneCechUnit (α := D)).closure_range ▸ hF.closure_subset_iff.mpr hsub)

private lemma isIrreducibleMap_restrict_preimage_open {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {f : A → B} (hf : IsIrreducibleMap f) {U : Set B} (hUo : IsOpen U) :
    IsIrreducibleMap (fun x : f ⁻¹' U ↦ (⟨f x.1, x.2⟩ : U)) := by
  let g : f ⁻¹' U → U := fun x ↦ ⟨f x.1, x.2⟩
  have hg_cont : Continuous g := (hf.continuous.comp continuous_subtype_val).subtype_mk _
  have hg_surj : Surjective g := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, rfl⟩ := hf.surjective y
    exact ⟨⟨x, hy⟩, rfl⟩
  refine isIrreducibleMap_iff.mpr ⟨hg_cont, hg_surj, fun F hF him ↦ ?_⟩
  rw [← compl_empty_iff]
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.mpr hne
  have hV_open : IsOpen (f ⁻¹' U) := hUo.preimage hf.continuous
  let W : Set A := Subtype.val '' Fᶜ
  have hW_open : IsOpen W := hV_open.isOpenMap_subtype_val Fᶜ hF.isOpen_compl
  have hW_ne : W.Nonempty := ⟨x₀.1, mem_image_of_mem Subtype.val hx₀⟩
  obtain ⟨y, hy⟩ := hf.nonempty_smallImage hW_open hW_ne
  obtain ⟨a₀, rfl⟩ := hf.surjective y
  have ha₀W : a₀ ∈ W := mem_smallImage_iff.mp hy a₀ rfl
  obtain ⟨z₀, -, rfl⟩ := ha₀W
  have hmem : (⟨f z₀.1, z₀.2⟩ : U) ∈ g '' F := him.symm ▸ mem_univ _
  obtain ⟨w, hwF, hgw⟩ := hmem
  have hfw : f w.1 = f z₀.1 := congrArg Subtype.val hgw
  obtain ⟨w', hw'Fc, hww'⟩ := mem_smallImage_iff.mp hy w.1 hfw
  exact hw'Fc (Subtype.ext hww'.symm ▸ hwF)

private lemma isIrreducibleMap_congr_homeomorph {A₁ A₂ B₁ B₂ : Type*} [TopologicalSpace A₁]
    [TopologicalSpace A₂] [TopologicalSpace B₁] [TopologicalSpace B₂] (eDom : A₁ ≃ₜ A₂)
    (eCod : B₁ ≃ₜ B₂) {g : A₂ → B₁} (hg : IsIrreducibleMap g) :
    IsIrreducibleMap (eCod ∘ g ∘ eDom) := by
  refine isIrreducibleMap_iff.mpr
    ⟨eCod.continuous.comp (hg.continuous.comp eDom.continuous),
      eCod.surjective.comp (hg.surjective.comp eDom.surjective), fun F hF him ↦ ?_⟩
  rw [Set.image_comp, Set.image_comp] at him
  have him₁ : g '' (eDom '' F) = Set.univ :=
    eCod.injective.image_injective (him.trans (image_univ_of_surjective eCod.surjective).symm)
  have him₂ := hg.eq_univ_of_isClosed_of_image_eq_univ (eDom.isClosed_image.mpr hF) him₁
  exact eDom.injective.image_injective
    (him₂.trans (image_univ_of_surjective eDom.surjective).symm)

end ProperIrreducibleHelpers

/-- Canonical continuous extension $q_1 : \beta\omega_1 \to \omega_1 + 1$ of the open inclusion
$\omega_1 \hookrightarrow \mathrm{OnePoint}\,\omega_1$. -/
@[expose] noncomputable def plankVFactorMap1 :
    StoneCech DiscreteOmega1 → OnePoint DiscreteOmega1 :=
  stoneCechExtend OnePoint.continuous_coe

/-- Definitional formula for `Papers.arxiv_2211_16545.plankVFactorMap1`. -/
theorem plankVFactorMap1_def :
    plankVFactorMap1 =
      stoneCechExtend (OnePoint.continuous_coe : Continuous ((↑) : DiscreteOmega1 → _)) :=
  rfl

@[simp, grind =]
theorem plankVFactorMap1_stoneCechUnit (α : DiscreteOmega1) :
    plankVFactorMap1 (stoneCechUnit α) = (α : OnePoint DiscreteOmega1) :=
  stoneCechExtend_stoneCechUnit OnePoint.continuous_coe α

/-- The canonical map $q_1 : \beta\omega_1 \to \omega_1 + 1$ is proper (perfect). -/
theorem isProperMap_plankVFactorMap1 : IsProperMap plankVFactorMap1 :=
  (isProperMap_and_isIrreducibleMap_stoneCechExtend_onePoint (D := DiscreteOmega1)).1

/-- The canonical map $q_1 : \beta\omega_1 \to \omega_1 + 1$ is an irreducible continuous
surjection. -/
theorem isIrreducibleMap_plankVFactorMap1 : IsIrreducibleMap plankVFactorMap1 :=
  (isProperMap_and_isIrreducibleMap_stoneCechExtend_onePoint (D := DiscreteOmega1)).2.1

/-- Canonical continuous extension $q_2 : \beta\omega_0 \to \omega_0 + 1$ of the open inclusion
$\mathbb{N} \hookrightarrow \mathrm{OnePoint}\,\mathbb{N}$. -/
@[expose] noncomputable def plankVFactorMap2 : StoneCech ℕ → OnePoint ℕ :=
  stoneCechExtend OnePoint.continuous_coe

/-- Definitional formula for `Papers.arxiv_2211_16545.plankVFactorMap2`. -/
theorem plankVFactorMap2_def :
    plankVFactorMap2 = stoneCechExtend (OnePoint.continuous_coe : Continuous ((↑) : ℕ → _)) :=
  rfl

@[simp, grind =]
theorem plankVFactorMap2_stoneCechUnit (n : ℕ) :
    plankVFactorMap2 (stoneCechUnit n) = (n : OnePoint ℕ) :=
  stoneCechExtend_stoneCechUnit OnePoint.continuous_coe n

/-- The canonical map $q_2 : \beta\omega_0 \to \omega_0 + 1$ is proper (perfect). -/
theorem isProperMap_plankVFactorMap2 : IsProperMap plankVFactorMap2 :=
  (isProperMap_and_isIrreducibleMap_stoneCechExtend_onePoint (D := ℕ)).1

/-- The canonical map $q_2 : \beta\omega_0 \to \omega_0 + 1$ is an irreducible continuous
surjection. -/
theorem isIrreducibleMap_plankVFactorMap2 : IsIrreducibleMap plankVFactorMap2 :=
  (isProperMap_and_isIrreducibleMap_stoneCechExtend_onePoint (D := ℕ)).2.1

/-- The product map $q_1 \times q_2 : \beta\omega_1 \times \beta\omega_0 \to (\omega_1 + 1) \times
(\omega_0 + 1)$. -/
@[expose] noncomputable def plankVProdMap :
    StoneCech DiscreteOmega1 × StoneCech ℕ → OnePoint DiscreteOmega1 × OnePoint ℕ :=
  Prod.map plankVFactorMap1 plankVFactorMap2

/-- Definitional formula for `Papers.arxiv_2211_16545.plankVProdMap`. -/
theorem plankVProdMap_def :
    plankVProdMap = Prod.map plankVFactorMap1 plankVFactorMap2 :=
  rfl

@[simp, grind =]
theorem plankVProdMap_apply (p : StoneCech DiscreteOmega1 × StoneCech ℕ) :
    plankVProdMap p = (plankVFactorMap1 p.1, plankVFactorMap2 p.2) :=
  rfl

/-- The product map $q_1 \times q_2 : \Pi \to (\omega_1 + 1) \times (\omega_0 + 1)$ is proper
(perfect). -/
theorem isProperMap_plankVProdMap : IsProperMap plankVProdMap :=
  isProperMap_plankVFactorMap1.prodMap isProperMap_plankVFactorMap2

/-- The product map $q_1 \times q_2 : \Pi \to (\omega_1 + 1) \times (\omega_0 + 1)$ is an
irreducible continuous surjection. -/
theorem isIrreducibleMap_plankVProdMap : IsIrreducibleMap plankVProdMap :=
  isIrreducibleMap_plankVFactorMap1.prodMap isIrreducibleMap_plankVFactorMap2

/-! ### 2. Restriction $\mathbb{V} \to \mathbb{J}$ and non-preservation of realcompactness -/

/-- Exact preimage identity: $(q_1 \times q_2)^{-1}\bigl((\omega_1 + 1) \times (\omega_0 + 1)
\setminus \{(\infty, \infty)\}\bigr)$ equals the plank $\mathbb{V}$. -/
theorem preimage_plankVProdMap_compl_infty :
    plankVProdMap ⁻¹' ({(∞, ∞)}ᶜ : Set (OnePoint DiscreteOmega1 × OnePoint ℕ)) =
      Set.range (Subtype.val : PlankV → StoneCech DiscreteOmega1 × StoneCech ℕ) := by
  have hpre1 : plankVFactorMap1 ⁻¹' {∞} =
      (Set.range (stoneCechUnit : DiscreteOmega1 → StoneCech DiscreteOmega1))ᶜ :=
    (isProperMap_and_isIrreducibleMap_stoneCechExtend_onePoint (D := DiscreteOmega1)).2.2
  have hpre2 : plankVFactorMap2 ⁻¹' {∞} =
      (Set.range (stoneCechUnit : ℕ → StoneCech ℕ))ᶜ :=
    (isProperMap_and_isIrreducibleMap_stoneCechExtend_onePoint (D := ℕ)).2.2
  ext p
  rw [Subtype.range_coe_subtype, mem_preimage, mem_compl_iff, mem_singleton_iff,
    plankVProdMap_apply, Prod.ext_iff, not_and_or]
  have h1 : plankVFactorMap1 p.1 = ∞ ↔ p.1 ∉ Set.range stoneCechUnit :=
    Set.ext_iff.mp hpre1 p.1
  have h2 : plankVFactorMap2 p.2 = ∞ ↔ p.2 ∉ Set.range stoneCechUnit :=
    Set.ext_iff.mp hpre2 p.2
  simp [h1, h2]

/-- The restricted canonical map $\mathbb{V} \to \mathbb{J}$ induced by $q_1 \times q_2$. -/
@[expose] noncomputable def plankVToPlankJ (p : PlankV) : PlankJ :=
  ⟨plankVProdMap p.1, by
    have hmem : p.1 ∈ plankVProdMap ⁻¹' ({(∞, ∞)}ᶜ : Set _) := by
      rw [preimage_plankVProdMap_compl_infty]
      exact ⟨p, rfl⟩
    exact hmem⟩

/-- Definitional formula for `Papers.arxiv_2211_16545.plankVToPlankJ`. -/
theorem plankVToPlankJ_def (p : PlankV) :
    (plankVToPlankJ p).1 = plankVProdMap p.1 :=
  rfl

@[simp, grind =]
theorem coe_plankVToPlankJ_apply (p : PlankV) :
    (plankVToPlankJ p : OnePoint DiscreteOmega1 × OnePoint ℕ) = plankVProdMap p.1 :=
  rfl

/-- The canonical map `plankVToPlankJ : PlankV → PlankJ` is proper (perfect). -/
theorem isProperMap_plankVToPlankJ : IsProperMap plankVToPlankJ :=
  isProperMap_plankVProdMap.of_isEmbedding_of_range_eq
    IsEmbedding.subtypeVal IsEmbedding.subtypeVal rfl
    (by
      have hr : Set.range (Subtype.val : PlankJ → _) = {(∞, ∞)}ᶜ := by
        ext q
        simp
      rw [hr, preimage_plankVProdMap_compl_infty])

/-- The canonical map `plankVToPlankJ : PlankV → PlankJ` is an irreducible continuous surjection.
-/
theorem isIrreducibleMap_plankVToPlankJ : IsIrreducibleMap plankVToPlankJ := by
  let U : Set (OnePoint DiscreteOmega1 × OnePoint ℕ) := {(∞, ∞)}ᶜ
  have hUo : IsOpen U := isClosed_singleton.isOpen_compl
  have heq : plankVProdMap ⁻¹' U =
      Set.range (Subtype.val : PlankV → StoneCech DiscreteOmega1 × StoneCech ℕ) :=
    preimage_plankVProdMap_compl_infty
  have hmem : ∀ x : plankVProdMap ⁻¹' U,
      x.1.1 ∈ Set.range stoneCechUnit ∨ x.1.2 ∈ Set.range stoneCechUnit := fun x ↦ by
    have hx : x.1 ∈ Set.range (Subtype.val : PlankV → _) := heq ▸ x.2
    rwa [Subtype.range_coe_subtype] at hx
  let e : plankVProdMap ⁻¹' U ≃ₜ PlankV :=
    { toFun := fun x ↦ ⟨x.1, hmem x⟩
      invFun := fun p ↦ ⟨p.1, heq.symm ▸ ⟨p, rfl⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val.subtype_mk hmem
      continuous_invFun := continuous_subtype_val.subtype_mk fun p ↦ heq.symm ▸ ⟨p, rfl⟩ }
  exact isIrreducibleMap_congr_homeomorph e.symm (Homeomorph.refl _)
    (isIrreducibleMap_restrict_preimage_open isIrreducibleMap_plankVProdMap hUo)

/-- The canonical map `plankVToPlankJ : PlankV → PlankJ` is surjective. -/
theorem surjective_plankVToPlankJ : Surjective plankVToPlankJ :=
  isIrreducibleMap_plankVToPlankJ.surjective

private lemma not_isRealcompactSpace_plankJ_aux : ¬ IsRealcompactSpace PlankJ := by
  classical
  let mkR : ℕ → PlankJ := fun n ↦
    ⟨(∞, (n : OnePoint ℕ)), fun h ↦ OnePoint.coe_ne_infty n (congrArg Prod.snd h)⟩
  let R : Set PlankJ := Set.range mkR
  have hmkR_inj : Injective mkR := fun m n h ↦
    OnePoint.coe_injective (congrArg (fun p : PlankJ ↦ p.1.2) h)
  have hR_closed : IsClosed R := by
    have heq : R = (fun p : PlankJ ↦ p.1.1) ⁻¹' {∞} := by
      ext p
      simp only [R, mkR, mem_range, mem_preimage, mem_singleton_iff]
      refine ⟨?_, fun hp1 ↦ ?_⟩
      · rintro ⟨n, rfl⟩; rfl
      · by_cases hp2 : p.1.2 = ∞
        · exact False.elim (p.2 (Prod.ext hp1 hp2))
        · obtain ⟨n, hn⟩ := OnePoint.ne_infty_iff_exists.mp hp2
          exact ⟨n, Subtype.ext (Prod.ext hp1.symm hn)⟩
    rw [heq]
    exact isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val)
  have hR_open_pt : ∀ n : ℕ, IsOpen ({(⟨mkR n, ⟨n, rfl⟩⟩ : R)} : Set R) := fun n ↦ by
    refine isOpen_induced_iff.mpr
      ⟨Subtype.val ⁻¹' (Set.univ ×ˢ {(n : OnePoint ℕ)}),
        (isOpen_univ.prod (isClopen_singleton_coe_onePoint n).isOpen).preimage
          continuous_subtype_val,
        Set.ext fun ⟨_, m, rfl⟩ ↦ ?_⟩
    simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_singleton_iff]
    exact ⟨fun h ↦ Subtype.ext (congrArg mkR (OnePoint.coe_injective h)),
      fun h ↦ congrArg (fun q : PlankJ ↦ q.1.2) (congrArg Subtype.val h)⟩
  have hR_copy : IsClosedCopyOfNat R :=
    isClosedCopyOfNat_iff_isClosed_discrete_countable_infinite.mpr
      ⟨hR_closed, discreteTopology_iff_isOpen_singleton.mpr fun ⟨_, n, rfl⟩ ↦ hR_open_pt n,
        Set.countable_range mkR, Set.infinite_range_of_injective hmkR_inj⟩
  refine not_isRealcompactSpace_of_closedCopyOfNat hR_copy fun N hNR hNcopy hNC ↦ ?_
  obtain ⟨_, hN_disc, _, hN_inf⟩ :=
    isClosedCopyOfNat_iff_isClosed_discrete_countable_infinite.mp hNcopy
  let S : Set ℕ := {n : ℕ | mkR n ∈ N}
  have hS_inf : S.Infinite := fun hS_fin ↦ hN_inf ((hS_fin.image mkR).subset fun p hpN ↦ by
    obtain ⟨n, rfl⟩ := hNR hpN
    exact ⟨n, hpN, rfl⟩)
  have hNR_ex : ∀ p : N, ∃ n : ℕ, mkR n = p.1 := fun p ↦ hNR p.2
  let fFun : N → ℝ := fun p ↦ ((Classical.choose (hNR_ex p) : ℕ) : ℝ)
  obtain ⟨g, hg⟩ := isCEmbedded_iff.mp hNC ⟨fFun, continuous_of_discreteTopology⟩
  have hg_mkR : ∀ n ∈ S, g (mkR n) = (n : ℝ) := by
    intro n hnS
    have hchoose : Classical.choose (hNR_ex ⟨mkR n, hnS⟩) = n :=
      hmkR_inj (Classical.choose_spec (hNR_ex ⟨mkR n, hnS⟩))
    simpa [fFun, hchoose] using hg ⟨mkR n, hnS⟩
  have hcnt : ∀ n ∈ S,
      ({α : DiscreteOmega1 |
        g ⟨((α : OnePoint DiscreteOmega1), (n : OnePoint ℕ)),
          fun h ↦ OnePoint.coe_ne_infty α (congrArg Prod.fst h)⟩ ≠ (n : ℝ)}).Countable := by
    intro n hnS
    let ψ : OnePoint DiscreteOmega1 → ℝ := fun x ↦
      g ⟨(x, (n : OnePoint ℕ)), fun h ↦ OnePoint.coe_ne_infty n (congrArg Prod.snd h)⟩
    have hψ_cont : Continuous ψ :=
      g.continuous.comp ((continuous_id.prodMk continuous_const).subtype_mk _)
    have hψ_inf : ψ ∞ = (n : ℝ) := hg_mkR n hnS
    simpa [ψ, hψ_inf] using countable_ne_infty_of_continuous_onePoint ψ hψ_cont
  let B : Set DiscreteOmega1 := ⋃ n ∈ S,
    {α : DiscreteOmega1 |
      g ⟨((α : OnePoint DiscreteOmega1), (n : OnePoint ℕ)),
        fun h ↦ OnePoint.coe_ne_infty α (congrArg Prod.fst h)⟩ ≠ (n : ℝ)}
  have hB_cnt : B.Countable := (Set.to_countable S).biUnion hcnt
  have hB_ne : B ≠ Set.univ := fun huniv ↦ by
    have : Uncountable DiscreteOmega1 := DiscreteOmega1.uncountable
    rw [huniv] at hB_cnt
    exact not_countable (Set.countable_univ_iff.mp hB_cnt)
  obtain ⟨α₀, hα₀⟩ := Set.nonempty_compl.mpr hB_ne
  have hg_α₀ : ∀ n ∈ S,
      g ⟨((α₀ : OnePoint DiscreteOmega1), (n : OnePoint ℕ)),
        fun h ↦ OnePoint.coe_ne_infty α₀ (congrArg Prod.fst h)⟩ = (n : ℝ) := by
    intro n hnS
    by_contra hne
    exact hα₀ (mem_biUnion hnS hne)
  let h : OnePoint ℕ → ℝ := fun y ↦
    g ⟨((α₀ : OnePoint DiscreteOmega1), y),
      fun h ↦ OnePoint.coe_ne_infty α₀ (congrArg Prod.fst h)⟩
  have hh_cont : Continuous h :=
    g.continuous.comp ((continuous_const.prodMk continuous_id).subtype_mk _)
  obtain ⟨M, hM⟩ := (isCompact_range hh_cont).isBounded.exists_norm_le
  obtain ⟨k, hk⟩ := exists_nat_gt M
  obtain ⟨n, hnS, hkn⟩ := hS_inf.exists_gt k
  have hle : (n : ℝ) ≤ M := by
    have hnorm : ‖h (n : OnePoint ℕ)‖ ≤ M := hM (h (n : OnePoint ℕ)) ⟨(n : OnePoint ℕ), rfl⟩
    have heq : h (n : OnePoint ℕ) = (n : ℝ) := hg_α₀ n hnS
    rw [heq, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)] at hnorm
    exact hnorm
  have hkn' : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
  linarith

/-- Non-preservation of realcompactness under perfect surjections directly onto `PlankJ`:
`plankVToPlankJ` is a proper (perfect) irreducible continuous surjection from the realcompact
Tychonoff space `PlankV` onto the non-realcompact Tychonoff space `PlankJ`. -/
theorem exists_isProperMap_surjective_plankV_to_plankJ :
    IsRealcompactSpace PlankV ∧ ¬ IsRealcompactSpace PlankJ ∧
      IsProperMap plankVToPlankJ ∧ IsIrreducibleMap plankVToPlankJ ∧
      Surjective plankVToPlankJ :=
  ⟨isRealcompactSpace_plankV, not_isRealcompactSpace_plankJ_aux, isProperMap_plankVToPlankJ,
    isIrreducibleMap_plankVToPlankJ, surjective_plankVToPlankJ⟩

/-! ### 3. Extremal disconnectedness of $\mathbb{V}$ and the Iliadis absolute of $\mathbb{J}$ -/

private lemma isOpen_inter_closure_of_open_homeomorph {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [ExtremallyDisconnected E] {W : Set X} (hW : IsOpen W) (e : E ≃ₜ W)
    {G : Set X} (hG : IsOpen G) :
    IsOpen (W ∩ closure G) := by
  let f : E → X := Subtype.val ∘ e
  have hf : IsOpenEmbedding f := hW.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have hrange : Set.range f = W := by
    ext x
    simp only [f, mem_range, Function.comp_apply]
    exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ (e z).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  have hUE : IsOpen (f ⁻¹' G) := hG.preimage hf.continuous
  have hcl_open : IsOpen (f '' closure (f ⁻¹' G)) :=
    hf.isOpenMap _ (ExtremallyDisconnected.open_closure _ hUE)
  have heq1 : f '' closure (f ⁻¹' G) = W ∩ closure (W ∩ G) := by
    rw [hf.isInducing.closure_eq_preimage_closure_image, image_preimage_eq_inter_range,
      image_preimage_eq_inter_range, hrange, inter_comm G W, inter_comm (closure _) W]
  have heq2 : W ∩ closure (W ∩ G) = W ∩ closure G := by
    refine Subset.antisymm (inter_subset_inter_right W (closure_mono inter_subset_right)) ?_
    rintro x ⟨hxW, hxcl⟩
    refine ⟨hxW, mem_closure_iff.mpr fun O hO hxO ↦ ?_⟩
    obtain ⟨z, ⟨hzO, hzW⟩, hzG⟩ := mem_closure_iff.mp hxcl (O ∩ W) (hO.inter hW) ⟨hxO, hxW⟩
    exact ⟨z, hzO, hzW, hzG⟩
  rwa [heq1, heq2] at hcl_open

/-- The plank $\mathbb{V}$ is extremally disconnected. -/
scoped instance instExtremallyDisconnectedPlankV : ExtremallyDisconnected PlankV where
  open_closure G hG := by
    have : ExtremallyDisconnected (StoneCech DiscreteOmega1) :=
      StoneCech.projective.extremallyDisconnected
    have : ExtremallyDisconnected (StoneCech ℕ) :=
      StoneCech.projective.extremallyDisconnected
    have hcov : closure G =
        (⋃ α : DiscreteOmega1, plankVVert α ∩ closure G) ∪
          (⋃ n : ℕ, plankVHoriz n ∩ closure G) := by
      rw [← iUnion_inter, ← iUnion_inter, ← union_inter_distrib_right,
        iUnion_plankVVert_union_iUnion_plankVHoriz, univ_inter]
    rw [hcov]
    exact (isOpen_iUnion fun α ↦ isOpen_inter_closure_of_open_homeomorph
      (isClopen_plankVVert α).isOpen (plankVVertHomeomorph α) hG).union
      (isOpen_iUnion fun n ↦ isOpen_inter_closure_of_open_homeomorph
        (isClopen_plankVHoriz n).isOpen (plankVHorizHomeomorph n) hG)

/-- A map $\pi : E \to X$ exhibits $E$ as an *Iliadis absolute* of $X$ if $E$ is an extremally
disconnected Tychonoff ($T_{3\frac{1}{2}}$) space and $\pi$ is a proper (perfect) irreducible
continuous surjection onto $X$. -/
@[expose] def IsIliadisAbsolute {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (π : E → X) : Prop :=
  ExtremallyDisconnected E ∧ T35Space E ∧ IsProperMap π ∧ IsIrreducibleMap π

/-- Definitional formula for `Papers.arxiv_2211_16545.IsIliadisAbsolute`. -/
theorem isIliadisAbsolute_def {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] (π : E → X) :
    IsIliadisAbsolute π =
      (ExtremallyDisconnected E ∧ T35Space E ∧ IsProperMap π ∧ IsIrreducibleMap π) :=
  rfl

/-- Logical unfolding characterization for `Papers.arxiv_2211_16545.IsIliadisAbsolute`. -/
@[simp, grind =]
theorem isIliadisAbsolute_iff {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {π : E → X} :
    IsIliadisAbsolute π ↔
      ExtremallyDisconnected E ∧ T35Space E ∧ IsProperMap π ∧ IsIrreducibleMap π :=
  Iff.rfl

/-- The plank $\mathbb{V}$ together with `plankVToPlankJ` is the Iliadis absolute of `PlankJ`. -/
theorem isIliadisAbsolute_plankVToPlankJ : IsIliadisAbsolute plankVToPlankJ :=
  ⟨inferInstance, t35Space_plankV, isProperMap_plankVToPlankJ, isIrreducibleMap_plankVToPlankJ⟩

/-- The plank $\mathbb{J}$ (`PlankJ`) is not extremally disconnected. -/
theorem not_extremallyDisconnected_plankJ : ¬ ExtremallyDisconnected PlankJ := by
  intro hed
  obtain ⟨α₀⟩ : Nonempty DiscreteOmega1 := inferInstance
  let jPt : ℕ → PlankJ := fun n ↦
    ⟨((α₀ : OnePoint DiscreteOmega1), (n : OnePoint ℕ)),
      fun h ↦ OnePoint.coe_ne_infty α₀ (congrArg Prod.fst h)⟩
  let qInf : PlankJ :=
    ⟨((α₀ : OnePoint DiscreteOmega1), ∞),
      fun h ↦ OnePoint.coe_ne_infty α₀ (congrArg Prod.fst h)⟩
  have hsingle_open : ∀ n : ℕ, IsOpen ({jPt n} : Set PlankJ) := fun n ↦ by
    have heq : ({jPt n} : Set PlankJ) =
        Subtype.val ⁻¹' ({(α₀ : OnePoint DiscreteOmega1)} ×ˢ {(n : OnePoint ℕ)}) := by
      ext q
      simp [jPt, Subtype.ext_iff, Prod.ext_iff]
    rw [heq]
    exact ((isClopen_singleton_coe_onePoint α₀).isOpen.prod
      (isClopen_singleton_coe_onePoint n).isOpen).preimage continuous_subtype_val
  let U₀ : Set PlankJ := ⋃ k : ℕ, {jPt (2 * k)}
  let U₁ : Set PlankJ := ⋃ k : ℕ, {jPt (2 * k + 1)}
  have hU₀ : IsOpen U₀ := isOpen_iUnion fun k ↦ hsingle_open (2 * k)
  have hU₁ : IsOpen U₁ := isOpen_iUnion fun k ↦ hsingle_open (2 * k + 1)
  have hdisj : Disjoint U₀ U₁ := by
    rw [Set.disjoint_left]
    intro q hq₀ hq₁
    simp only [U₀, U₁, mem_iUnion, mem_singleton_iff] at hq₀ hq₁
    obtain ⟨k₀, rfl⟩ := hq₀
    obtain ⟨k₁, heq⟩ := hq₁
    have hnat : 2 * k₀ = 2 * k₁ + 1 :=
      OnePoint.coe_injective (congrArg (fun z : PlankJ ↦ z.1.2) heq)
    omega
  have htend : Tendsto jPt atTop (𝓝 qInf) := by
    have hcont : Continuous (fun y : OnePoint ℕ ↦
        (⟨((α₀ : OnePoint DiscreteOmega1), y),
          fun h ↦ OnePoint.coe_ne_infty α₀ (congrArg Prod.fst h)⟩ : PlankJ)) :=
      (continuous_const.prodMk continuous_id).subtype_mk _
    exact (OnePoint.continuous_iff_from_nat _).mp hcont
  have htend_even : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩
  have htend_odd : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩
  have hcl₀ : qInf ∈ closure U₀ := mem_closure_of_tendsto (htend.comp htend_even)
    (Eventually.of_forall fun k ↦ mem_iUnion.mpr ⟨k, rfl⟩)
  have hcl₁ : qInf ∈ closure U₁ := mem_closure_of_tendsto (htend.comp htend_odd)
    (Eventually.of_forall fun k ↦ mem_iUnion.mpr ⟨k, rfl⟩)
  exact Set.disjoint_left.mp
    (ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen hdisj hU₀ hU₁) hcl₀ hcl₁

/-- Negative benchmark check for `Papers.arxiv_2211_16545.IsIliadisAbsolute`: the identity map on
`PlankJ` is not an Iliadis absolute, since `PlankJ` is not extremally disconnected. -/
theorem not_isIliadisAbsolute_id_plankJ : ¬ IsIliadisAbsolute (id : PlankJ → PlankJ) :=
  fun h ↦ not_extremallyDisconnected_plankJ h.1

/-- Canonical Gleason-cover realization of the Iliadis absolute of $\mathbb{J}$, defined as the
preimage of $\mathbb{J}$ in `GleasonCover (OnePoint DiscreteOmega1 × OnePoint ℕ)` under
`gleasonCoverMap`. -/
@[expose] noncomputable def plankVGleasonAbsolute :
    Set (GleasonCover (OnePoint DiscreteOmega1 × OnePoint ℕ)) :=
  gleasonCoverMap (OnePoint DiscreteOmega1 × OnePoint ℕ) ⁻¹' {(∞, ∞)}ᶜ

/-- Definitional formula for `Papers.arxiv_2211_16545.plankVGleasonAbsolute`. -/
theorem plankVGleasonAbsolute_def :
    plankVGleasonAbsolute =
      gleasonCoverMap (OnePoint DiscreteOmega1 × OnePoint ℕ) ⁻¹' {(∞, ∞)}ᶜ :=
  rfl

/-- Membership characterization for `Papers.arxiv_2211_16545.plankVGleasonAbsolute`. -/
@[simp, grind =]
theorem mem_plankVGleasonAbsolute_iff
    {z : GleasonCover (OnePoint DiscreteOmega1 × OnePoint ℕ)} :
    z ∈ plankVGleasonAbsolute ↔
      gleasonCoverMap (OnePoint DiscreteOmega1 × OnePoint ℕ) z ≠ (∞, ∞) :=
  Iff.rfl

private lemma plankVGleasonAbsolute_eq_preimage_lift :
    plankVGleasonAbsolute =
      isIrreducibleMap_plankVProdMap.gleasonCoverLift ⁻¹'
        Set.range (Subtype.val : PlankV → StoneCech DiscreteOmega1 × StoneCech ℕ) := by
  ext z
  rw [mem_plankVGleasonAbsolute_iff, ← isIrreducibleMap_plankVProdMap.comp_gleasonCoverLift z,
    mem_preimage, ← preimage_plankVProdMap_compl_infty, mem_preimage, mem_compl_iff,
    mem_singleton_iff]

/-- Canonical restriction of the universal Gleason lift sending `plankVGleasonAbsolute` onto
`PlankV`. -/
@[expose] noncomputable def plankVGleasonToPlankV (z : plankVGleasonAbsolute) : PlankV :=
  ⟨isIrreducibleMap_plankVProdMap.gleasonCoverLift z.1, by
    have hz : z.1 ∈ isIrreducibleMap_plankVProdMap.gleasonCoverLift ⁻¹'
        Set.range (Subtype.val : PlankV → StoneCech DiscreteOmega1 × StoneCech ℕ) :=
      plankVGleasonAbsolute_eq_preimage_lift ▸ z.2
    rwa [mem_preimage, Subtype.range_coe_subtype] at hz⟩

/-- Definitional formula for `Papers.arxiv_2211_16545.plankVGleasonToPlankV`. -/
theorem plankVGleasonToPlankV_def (z : plankVGleasonAbsolute) :
    (plankVGleasonToPlankV z).1 = isIrreducibleMap_plankVProdMap.gleasonCoverLift z.1 :=
  rfl

@[simp, grind =]
theorem coe_plankVGleasonToPlankV_apply (z : plankVGleasonAbsolute) :
    (plankVGleasonToPlankV z : StoneCech DiscreteOmega1 × StoneCech ℕ) =
      isIrreducibleMap_plankVProdMap.gleasonCoverLift z.1 :=
  rfl

/-- The restricted Gleason lift `plankVGleasonToPlankV` is proper (perfect). -/
theorem isProperMap_plankVGleasonToPlankV : IsProperMap plankVGleasonToPlankV := by
  let L := isIrreducibleMap_plankVProdMap.gleasonCoverLift
  have hL_irr : IsIrreducibleMap L :=
    isIrreducibleMap_plankVProdMap.isIrreducibleMap_gleasonCoverLift
  exact hL_irr.continuous.isProperMap.of_isEmbedding_of_range_eq
    IsEmbedding.subtypeVal IsEmbedding.subtypeVal rfl
    (by rw [Subtype.range_val, plankVGleasonAbsolute_eq_preimage_lift])

/-- The restricted Gleason lift `plankVGleasonToPlankV` is bijective onto `PlankV`. -/
theorem bijective_plankVGleasonToPlankV : Bijective plankVGleasonToPlankV := by
  let L := isIrreducibleMap_plankVProdMap.gleasonCoverLift
  have hL_irr : IsIrreducibleMap L :=
    isIrreducibleMap_plankVProdMap.isIrreducibleMap_gleasonCoverLift
  let Vset : Set (StoneCech DiscreteOmega1 × StoneCech ℕ) :=
    Set.range (Subtype.val : PlankV → StoneCech DiscreteOmega1 × StoneCech ℕ)
  have hℓ_prop : IsProperMap plankVGleasonToPlankV := isProperMap_plankVGleasonToPlankV
  have hy_mem : ∀ y : Vset,
      y.1.1 ∈ Set.range stoneCechUnit ∨ y.1.2 ∈ Set.range stoneCechUnit := fun y ↦ by
    have hy : y.1 ∈ Set.range (Subtype.val : PlankV → _) := y.2
    rwa [Subtype.range_coe_subtype] at hy
  have hℓ_irr : IsIrreducibleMap plankVGleasonToPlankV := by
    let eDom : plankVGleasonAbsolute ≃ₜ L ⁻¹' Vset :=
      Homeomorph.setCongr plankVGleasonAbsolute_eq_preimage_lift
    let eCod : Vset ≃ₜ PlankV :=
      { toFun := fun y ↦ ⟨y.1, hy_mem y⟩
        invFun := fun p ↦ ⟨p.1, ⟨p, rfl⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_subtype_val.subtype_mk hy_mem
        continuous_invFun := continuous_subtype_val.subtype_mk fun p ↦ ⟨p, rfl⟩ }
    exact isIrreducibleMap_congr_homeomorph eDom eCod
      (isIrreducibleMap_restrict_preimage_open hL_irr isOpen_range_val_plankV)
  have hℓ_inj : Injective plankVGleasonToPlankV := by
    intro z₁ z₂ hz
    by_contra hne
    obtain ⟨O₁, O₂, hO₁, hO₂, hz₁, hz₂, hdisj⟩ := t2_separation hne
    have hS₁ : IsOpen (smallImage plankVGleasonToPlankV O₁) :=
      hℓ_prop.isClosedMap.isOpen_smallImage hO₁
    have hS₂ : IsOpen (smallImage plankVGleasonToPlankV O₂) :=
      hℓ_prop.isClosedMap.isOpen_smallImage hO₂
    have hdS : Disjoint (smallImage plankVGleasonToPlankV O₁)
        (smallImage plankVGleasonToPlankV O₂) :=
      disjoint_smallImage_of_surjective hℓ_irr.surjective hdisj
    have hzorn : ∀ E₀ : Set plankVGleasonAbsolute, E₀ ≠ Set.univ → IsClosed E₀ →
        plankVGleasonToPlankV '' E₀ ≠ Set.univ :=
      fun _ hne_u hcl him ↦ hne_u (hℓ_irr.eq_univ_of_isClosed_of_image_eq_univ hcl him)
    have hmem₁ : plankVGleasonToPlankV z₁ ∈ closure (smallImage plankVGleasonToPlankV O₁) :=
      image_subset_closure_compl_image_compl_of_isOpen hℓ_irr.continuous hℓ_irr.surjective hzorn
        hO₁ (mem_image_of_mem plankVGleasonToPlankV hz₁)
    have hmem₂ : plankVGleasonToPlankV z₂ ∈ closure (smallImage plankVGleasonToPlankV O₂) :=
      image_subset_closure_compl_image_compl_of_isOpen hℓ_irr.continuous hℓ_irr.surjective hzorn
        hO₂ (mem_image_of_mem plankVGleasonToPlankV hz₂)
    exact Set.disjoint_left.mp
      (ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen hdS hS₁ hS₂) hmem₁ (hz ▸ hmem₂)
  exact ⟨hℓ_inj, hℓ_irr.surjective⟩

/-- Canonical homeomorphism between the Gleason-cover Iliadis absolute `plankVGleasonAbsolute` and
the plank $\mathbb{V}$. -/
@[expose] noncomputable def plankVGleasonAbsoluteHomeomorph : plankVGleasonAbsolute ≃ₜ PlankV :=
  let eqv : plankVGleasonAbsolute ≃ PlankV :=
    Equiv.ofBijective plankVGleasonToPlankV bijective_plankVGleasonToPlankV
  { toEquiv := eqv
    continuous_toFun := isProperMap_plankVGleasonToPlankV.continuous
    continuous_invFun := continuous_iff_isClosed.mpr fun K hK ↦ by
      change IsClosed (eqv.symm ⁻¹' K)
      have himg : eqv.symm ⁻¹' K = plankVGleasonToPlankV '' K := by
        ext v
        refine ⟨fun hv ↦ ⟨eqv.symm v, hv, eqv.apply_symm_apply v⟩, ?_⟩
        rintro ⟨z, hzK, rfl⟩
        change eqv.symm (eqv z) ∈ K
        rwa [eqv.symm_apply_apply]
      rw [himg]
      exact isProperMap_plankVGleasonToPlankV.isClosedMap K hK }

@[simp, grind =]
theorem coe_plankVGleasonAbsoluteHomeomorph_apply (z : plankVGleasonAbsolute) :
    (plankVGleasonAbsoluteHomeomorph z : StoneCech DiscreteOmega1 × StoneCech ℕ) =
      isIrreducibleMap_plankVProdMap.gleasonCoverLift z.1 :=
  rfl

/-- The canonical homeomorphism `plankVGleasonAbsoluteHomeomorph` intertwines the Gleason covering
projection onto $\mathbb{J}$ with `plankVToPlankJ`. -/
@[simp]
theorem plankVToPlankJ_plankVGleasonAbsoluteHomeomorph (z : plankVGleasonAbsolute) :
    plankVToPlankJ (plankVGleasonAbsoluteHomeomorph z) =
      ⟨gleasonCoverMap (OnePoint DiscreteOmega1 × OnePoint ℕ) z.1, z.2⟩ :=
  Subtype.ext (isIrreducibleMap_plankVProdMap.comp_gleasonCoverLift z.1)

end Papers.arxiv_2211_16545
