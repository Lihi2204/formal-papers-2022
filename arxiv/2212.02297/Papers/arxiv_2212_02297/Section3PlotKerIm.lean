module

/- Source paper attribution (adapted work):
   Adapted from: Ekaterina Pervova, "Finite-dimensional diffeological vector spaces being and not
   being coproducts", arXiv:2212.02297v1 (2022-12-05), https://arxiv.org/abs/2212.02297v1.
   Copyright (c) 2022 Ekaterina Pervova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import PaperLib.Geometry.Diffeology.PlotCategory
public import Papers.arxiv_2212_02297.Defs
public import Papers.arxiv_2212_02297.Section2Example
public import Papers.arxiv_2212_02297.Section3Nonsmooth

/-!
# Section 3 (Part 3): Plot Categories and `Ker(f) ⊕ Im(f)` Splittings

Formalization of the concluding part of Section 3 (lines 204–216) of Ekaterina Pervova,
*Finite-dimensional diffeological vector spaces being and not being coproducts*,
`arXiv:2212.02297` (`2022-12-05`), covering:

1. **Plot-category characterizations of smooth direct sums and decomposability**:
   bridging `IsSmoothDirectSum` and `IsDecomposableDVS` with categorical invertibility of
   `addPlotFunctor V V₁ V₂ : EqualizerPlotCat V V₁ V₂ ⥤ PlotCat V` and the equalizer and pullback
   realizations of `EqualizerPlotCat` in `Cat`, together with concrete instantiations on
   `(ℝ × ℝ, sec2Diffeology)` (positive axis splitting) and `(Fin 3 → ℝ, nonsmooth3DDiffeology)`
   (negative splitting on `V₀ = span {e₀, e₁}` and `V₁ = span {e₂}`, alongside positive splitting
   on the characteristic subspace `W₀ = span {e₀, e₁}` and maximal isotropic line
   `I = span {e₁ + e₂}`).
2. **Indecomposable obstruction to `Ker(f) ⊕ Im(f)` splittings**:
   for any indecomposable diffeological vector space `V` (`¬ IsDecomposableDVS V`) and any linear
   map `f : V →ₗ[ℝ] W` with nontrivial kernel and nontrivial range, `V` admits no smooth linear
   equivalence with `LinearMap.ker f × LinearMap.range f` when `LinearMap.range f` carries the
   pushforward diffeology `coinducedDiffeology f.rangeRestrict`.
3. **Smooth `Ker(f) ⊕ Im(f)` splitting with a non-smooth kernel summand**:
   for `V = (Fin 3 → ℝ, nonsmooth3DDiffeology)` and the projection
   `nonsmooth3DProj : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)` sending `e₀ ↦ e₀`, `e₁ ↦ e₁`, `e₂ ↦ 0`,
   the kernel `LinearMap.ker nonsmooth3DProj = span {e₂}` is a summand in the non-smooth algebraic
   decomposition `V₀ ⊕ LinearMap.ker nonsmooth3DProj`, yet `V` admits explicit smooth linear
   equivalences with both `LinearMap.ker nonsmooth3DProj × LinearMap.range nonsmooth3DProj` and
   `LinearMap.ker nonsmooth3DProj × (Fin 2 → ℝ)` equipped with pushforward diffeology on the second
   factor (via the smooth complement `span {e₀, e₁ + e₂}` of `LinearMap.ker nonsmooth3DProj`).

## Main declarations

* `Papers.«arxiv-2212.02297».isSmoothDirectSum_iff_nonempty_isCatIso_addPlotFunctor`
* `Papers.«arxiv-2212.02297».isSmoothDirectSum_iff_isIso_toCatHom_addPlotFunctor`
* `Papers.«arxiv-2212.02297».isDecomposableDVS_iff_exists_addPlotFunctor_isCatIso`
* `Papers.«arxiv-2212.02297».IsSmoothDirectSum.plotCatIsoEqualizer`
* `Papers.«arxiv-2212.02297».IsSmoothDirectSum.plotCatIsoPullback`
* `Papers.«arxiv-2212.02297».isDecomposableDVS_sec2Diffeology`
* `Papers.«arxiv-2212.02297».sec2_addPlotFunctor_isCatIso`
* `Papers.«arxiv-2212.02297».nonsmooth3D_axes_not_isCatIso_addPlotFunctor`
* `Papers.«arxiv-2212.02297».isSmoothDirectSum_nonsmooth3D_characteristic`
* `Papers.«arxiv-2212.02297».nonsmooth3D_characteristic_addPlotFunctor_isCatIso`
* `Papers.«arxiv-2212.02297».isDiffeologicalModule_coinducedDiffeology_rangeRestrict`
* `Papers.«arxiv-2212.02297».not_dSmoothLinearEquiv_ker_prod_range_of_not_isDecomposable`
* `Papers.«arxiv-2212.02297».not_dSmoothLinearEquiv_ker_prod_range_of_ne_zero`
* `Papers.«arxiv-2212.02297».not_dSmoothLinearEquiv_ker_prod_target_of_not_isDecomposable`
* `Papers.«arxiv-2212.02297».nonsmooth3DProj`
* `Papers.«arxiv-2212.02297».surjective_nonsmooth3DProj`
* `Papers.«arxiv-2212.02297».ker_nonsmooth3DProj`
* `Papers.«arxiv-2212.02297».coinducedDiffeology_nonsmooth3DProj`
* `Papers.«arxiv-2212.02297».f_ker_complement_nonsmooth3D`
* `Papers.«arxiv-2212.02297».nonsmooth3DKerProdRangeEquiv`
* `Papers.«arxiv-2212.02297».nonsmooth3DKerProdTargetEquiv`
* `Papers.«arxiv-2212.02297».isSmoothDirectSum_nonsmooth3D_ker_span`

## Source correspondence

* `main.tex` (`arXiv:2212.02297`, `2022-12-05`),
  Section 3 (lines 204–216).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_02297

open CategoryTheory CategoryTheory.Limits Diffeology Function Set TauCeti.Diffeology
open scoped ContDiff

universe u

/-! ### 1. Plot-category characterizations and paper instantiations -/

section PlotCategoryBridge
variable {V : Type u} [AddCommGroup V] [Module ℝ V] [DiffeologicalSpace V]
  [IsDiffeologicalModule ℝ V]

/-- Two subspaces `V₁` and `V₂` of a diffeological real vector space `V` form a smooth direct sum
if and only if the pointwise-addition functor `addPlotFunctor V V₁ V₂` from
`EqualizerPlotCat V V₁ V₂` to `PlotCat V` admits a strict two-sided inverse functor. -/
theorem isSmoothDirectSum_iff_nonempty_isCatIso_addPlotFunctor (V₁ V₂ : Submodule ℝ V) :
    IsSmoothDirectSum V V₁ V₂ ↔
      ∃ G : PlotCat V ⥤ EqualizerPlotCat V V₁ V₂,
        addPlotFunctor V V₁ V₂ ⋙ G = 𝟭 _ ∧ G ⋙ addPlotFunctor V V₁ V₂ = 𝟭 _ :=
  (isSmoothDirectSum_def V₁ V₂).trans (addPlotFunctor_isCatIso_iff V V₁ V₂).symm

/-- Two subspaces `V₁` and `V₂` of a diffeological real vector space `V` form a smooth direct sum
if and only if `(addPlotFunctor V V₁ V₂).toCatHom` is an isomorphism in `Cat`. -/
theorem isSmoothDirectSum_iff_isIso_toCatHom_addPlotFunctor (V₁ V₂ : Submodule ℝ V) :
    IsSmoothDirectSum V V₁ V₂ ↔ IsIso (addPlotFunctor V V₁ V₂).toCatHom := by
  rw [isSmoothDirectSum_iff_nonempty_isCatIso_addPlotFunctor]
  refine ⟨fun ⟨G, hL, hR⟩ ↦ ⟨G.toCatHom, Cat.Hom.ext hL, Cat.Hom.ext hR⟩, fun h ↦ ?_⟩
  obtain ⟨g, hL, hR⟩ := h
  exact ⟨g.toFunctor, congrArg Cat.Hom.toFunctor hL, congrArg Cat.Hom.toFunctor hR⟩

/-- A diffeological real vector space `V` is smoothly decomposable if and only if there exist two
nontrivial subspaces `V₁` and `V₂` for which `addPlotFunctor V V₁ V₂` admits a strict two-sided
inverse functor. -/
theorem isDecomposableDVS_iff_exists_addPlotFunctor_isCatIso :
    IsDecomposableDVS V ↔
      ∃ V₁ V₂ : Submodule ℝ V, V₁ ≠ ⊥ ∧ V₂ ≠ ⊥ ∧
        ∃ G : PlotCat V ⥤ EqualizerPlotCat V V₁ V₂,
          addPlotFunctor V V₁ V₂ ⋙ G = 𝟭 _ ∧ G ⋙ addPlotFunctor V V₁ V₂ = 𝟭 _ := by
  rw [isDecomposableDVS_def]
  exact exists_congr fun V₁ ↦ exists_congr fun V₂ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ isSmoothDirectSum_iff_nonempty_isCatIso_addPlotFunctor V₁ V₂

end PlotCategoryBridge

section SmallPlotCategoryLimits
variable {V : Type} [AddCommGroup V] [Module ℝ V] [DiffeologicalSpace V]
  [IsDiffeologicalModule ℝ V] {V₁ V₂ : Submodule ℝ V}

/-- Canonical isomorphism in `Cat` identifying `PlotCat V` with the equalizer of `domProjLeft` and
`domProjRight` when `V` splits as the smooth direct sum of `V₁` and `V₂`. -/
def IsSmoothDirectSum.plotCatIsoEqualizer (h : IsSmoothDirectSum V V₁ V₂) :
    Cat.of (PlotCat V) ≅
      equalizer (EqualizerPlotCat.domProjLeft V V₁ V₂).toCatHom
        (EqualizerPlotCat.domProjRight V V₁ V₂).toCatHom :=
  let hiso : IsIso (addPlotFunctor V V₁ V₂).toCatHom :=
    (isSmoothDirectSum_iff_isIso_toCatHom_addPlotFunctor V₁ V₂).mp h
  (@asIso _ _ _ _ (addPlotFunctor V V₁ V₂).toCatHom hiso).symm ≪≫
    EqualizerPlotCat.isoEqualizer V V₁ V₂

/-- Definitional formula for `IsSmoothDirectSum.plotCatIsoEqualizer`. -/
theorem IsSmoothDirectSum.plotCatIsoEqualizer_def (h : IsSmoothDirectSum V V₁ V₂) :
    IsSmoothDirectSum.plotCatIsoEqualizer h =
      (@asIso _ _ _ _ (addPlotFunctor V V₁ V₂).toCatHom
        ((isSmoothDirectSum_iff_isIso_toCatHom_addPlotFunctor V₁ V₂).mp h)).symm ≪≫
        EqualizerPlotCat.isoEqualizer V V₁ V₂ := rfl

/-- Canonical isomorphism in `Cat` identifying `PlotCat V` with the pullback of
`plotDomainFunctor V₁` and `plotDomainFunctor V₂` over `Cart` when `V` splits as the smooth direct
sum of `V₁` and `V₂`. -/
def IsSmoothDirectSum.plotCatIsoPullback (h : IsSmoothDirectSum V V₁ V₂) :
    Cat.of (PlotCat V) ≅
      pullback (plotDomainFunctor V₁).toCatHom (plotDomainFunctor V₂).toCatHom :=
  let hiso : IsIso (addPlotFunctor V V₁ V₂).toCatHom :=
    (isSmoothDirectSum_iff_isIso_toCatHom_addPlotFunctor V₁ V₂).mp h
  (@asIso _ _ _ _ (addPlotFunctor V V₁ V₂).toCatHom hiso).symm ≪≫
    EqualizerPlotCat.isoPullback V V₁ V₂

/-- Definitional formula for `IsSmoothDirectSum.plotCatIsoPullback`. -/
theorem IsSmoothDirectSum.plotCatIsoPullback_def (h : IsSmoothDirectSum V V₁ V₂) :
    IsSmoothDirectSum.plotCatIsoPullback h =
      (@asIso _ _ _ _ (addPlotFunctor V V₁ V₂).toCatHom
        ((isSmoothDirectSum_iff_isIso_toCatHom_addPlotFunctor V₁ V₂).mp h)).symm ≪≫
        EqualizerPlotCat.isoPullback V V₁ V₂ := rfl

end SmallPlotCategoryLimits

section PaperPlotCategoryExamples

/-- The two-dimensional example `(ℝ × ℝ, sec2Diffeology)` is smoothly decomposable. -/
theorem isDecomposableDVS_sec2Diffeology :
    @IsDecomposableDVS (ℝ × ℝ) _ _ sec2Diffeology := by
  let E₁ : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {((1 : ℝ), (0 : ℝ))}
  let E₂ : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {((0 : ℝ), (1 : ℝ))}
  have hE₁ : E₁ ≠ ⊥ := fun hbot ↦ by
    have hmem : ((1 : ℝ), (0 : ℝ)) ∈ E₁ := Submodule.subset_span (mem_singleton _)
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (Prod.ext_iff.mp hmem).1
  have hE₂ : E₂ ≠ ⊥ := fun hbot ↦ by
    have hmem : ((0 : ℝ), (1 : ℝ)) ∈ E₂ := Submodule.subset_span (mem_singleton _)
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (Prod.ext_iff.mp hmem).2
  exact (@isDecomposableDVS_def (ℝ × ℝ) _ _ sec2Diffeology).mpr
    ⟨E₁, E₂, hE₁, hE₂, isSmoothDirectSum_sec2Diffeology_span_axes⟩

/-- On `(ℝ × ℝ, sec2Diffeology)` with `E₁ = span {(1, 0)}` and `E₂ = span {(0, 1)}`, the sum
functor `addPlotFunctor` is an isomorphism of categories, identifying `PlotCat (ℝ × ℝ)` in `Cat`
with both the equalizer of `domProjLeft` and `domProjRight` and the pullback of the subspace plot
domain functors over `Cart`. -/
theorem sec2_addPlotFunctor_isCatIso :
    let E₁ : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {((1 : ℝ), (0 : ℝ))}
    let E₂ : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {((0 : ℝ), (1 : ℝ))}
    let F := @addPlotFunctor (ℝ × ℝ) _ _ sec2Diffeology isDiffeologicalModule_sec2Diffeology E₁ E₂
    (∃ G : @PlotCat (ℝ × ℝ) sec2Diffeology ⥤ @EqualizerPlotCat (ℝ × ℝ) _ _ sec2Diffeology E₁ E₂,
      F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _) ∧
      IsIso F.toCatHom ∧
      Nonempty (Cat.of (@PlotCat (ℝ × ℝ) sec2Diffeology) ≅
        equalizer (@EqualizerPlotCat.domProjLeft (ℝ × ℝ) _ _ sec2Diffeology E₁ E₂).toCatHom
          (@EqualizerPlotCat.domProjRight (ℝ × ℝ) _ _ sec2Diffeology E₁ E₂).toCatHom) ∧
      Nonempty (Cat.of (@PlotCat (ℝ × ℝ) sec2Diffeology) ≅
        pullback
          (@plotDomainFunctor E₁
            (@instDiffeologicalSpaceSubtype (ℝ × ℝ) sec2Diffeology (· ∈ E₁))).toCatHom
          (@plotDomainFunctor E₂
            (@instDiffeologicalSpaceSubtype (ℝ × ℝ) sec2Diffeology (· ∈ E₂))).toCatHom) := by
  intro E₁ E₂ F
  have hsum : @IsSmoothDirectSum (ℝ × ℝ) _ _ sec2Diffeology E₁ E₂ :=
    isSmoothDirectSum_sec2Diffeology_span_axes
  exact ⟨(@isSmoothDirectSum_iff_nonempty_isCatIso_addPlotFunctor (ℝ × ℝ) _ _ sec2Diffeology
      isDiffeologicalModule_sec2Diffeology E₁ E₂).mp hsum,
    (@isSmoothDirectSum_iff_isIso_toCatHom_addPlotFunctor (ℝ × ℝ) _ _ sec2Diffeology
      isDiffeologicalModule_sec2Diffeology E₁ E₂).mp hsum,
    ⟨@IsSmoothDirectSum.plotCatIsoEqualizer (ℝ × ℝ) _ _ sec2Diffeology
      isDiffeologicalModule_sec2Diffeology E₁ E₂ hsum⟩,
    ⟨@IsSmoothDirectSum.plotCatIsoPullback (ℝ × ℝ) _ _ sec2Diffeology
      isDiffeologicalModule_sec2Diffeology E₁ E₂ hsum⟩⟩

/-- On `(Fin 3 → ℝ, nonsmooth3DDiffeology)`, for the complementary fine subspaces
`V₀ = span {e₀, e₁}` and `V₁ = span {e₂}`, the addition functor `addPlotFunctor` admits no
categorical inverse and is not an isomorphism in `Cat`. -/
theorem nonsmooth3D_axes_not_isCatIso_addPlotFunctor :
    let V₀ : Submodule ℝ (Fin 3 → ℝ) :=
      Submodule.span ℝ {Pi.single (0 : Fin 3) (1 : ℝ), Pi.single 1 1}
    let V₁ : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {Pi.single (2 : Fin 3) (1 : ℝ)}
    let F := @addPlotFunctor (Fin 3 → ℝ) _ _ nonsmooth3DDiffeology
      isDiffeologicalModule_nonsmooth3DDiffeology V₀ V₁
    (¬ ∃ G : @PlotCat (Fin 3 → ℝ) nonsmooth3DDiffeology ⥤
        @EqualizerPlotCat (Fin 3 → ℝ) _ _ nonsmooth3DDiffeology V₀ V₁,
      F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _) ∧
      ¬ IsIso F.toCatHom := by
  intro V₀ V₁ F
  have hnot : ¬ @IsSmoothDirectSum (Fin 3 → ℝ) _ _ nonsmooth3DDiffeology V₀ V₁ :=
    not_isSmoothDirectSum_nonsmooth3D_V0_V1
  exact ⟨fun hG ↦ hnot ((@isSmoothDirectSum_iff_nonempty_isCatIso_addPlotFunctor (Fin 3 → ℝ) _ _
      nonsmooth3DDiffeology isDiffeologicalModule_nonsmooth3DDiffeology V₀ V₁).mpr hG),
    fun hiso ↦ hnot ((@isSmoothDirectSum_iff_isIso_toCatHom_addPlotFunctor (Fin 3 → ℝ) _ _
      nonsmooth3DDiffeology isDiffeologicalModule_nonsmooth3DDiffeology V₀ V₁).mpr hiso)⟩

/-- On `(Fin 3 → ℝ, nonsmooth3DDiffeology)`, the characteristic subspace `W₀ = span {e₀, e₁}` and
the maximal isotropic line `I = span {e₁ + e₂}` form a smooth direct sum. -/
theorem isSmoothDirectSum_nonsmooth3D_characteristic :
    let W₀ : Submodule ℝ (Fin 3 → ℝ) :=
      Submodule.span ℝ {Pi.single (0 : Fin 3) (1 : ℝ), Pi.single 1 1}
    let I : Submodule ℝ (Fin 3 → ℝ) :=
      Submodule.span ℝ {Pi.single (1 : Fin 3) (1 : ℝ) + Pi.single 2 1}
    @IsSmoothDirectSum (Fin 3 → ℝ) _ _ nonsmooth3DDiffeology W₀ I := by
  intro W₀ I
  have hchar : @IsCharacteristicSubspace (Fin 3 → ℝ) _ _ nonsmooth3DDiffeology W₀ :=
    nonsmooth3D_nonunique_characteristic.1
  obtain ⟨_, hcomp, _⟩ :=
    (@isCharacteristicSubspace_def (Fin 3 → ℝ) _ _ nonsmooth3DDiffeology W₀).mp hchar
  obtain ⟨U, hsum⟩ :=
    (@isSmoothComplemented_def (Fin 3 → ℝ) _ _ nonsmooth3DDiffeology W₀).mp hcomp
  have hU : U = I :=
    (@eq_maximalIsotropicSubspace_of_isCharacteristicSubspace (Fin 3 → ℝ) _ _
      nonsmooth3DDiffeology isDiffeologicalModule_nonsmooth3DDiffeology W₀ U hchar hsum).trans
      maximalIsotropicSubspace_nonsmooth3D
  exact hU ▸ hsum

/-- On `(Fin 3 → ℝ, nonsmooth3DDiffeology)` with `W₀ = span {e₀, e₁}` and `I = span {e₁ + e₂}`,
`addPlotFunctor` is an isomorphism of categories, identifying `PlotCat (Fin 3 → ℝ)` in `Cat` with
both the equalizer of `domProjLeft` and `domProjRight` and the pullback of the subspace plot domain
functors over `Cart`. -/
theorem nonsmooth3D_characteristic_addPlotFunctor_isCatIso :
    let W₀ : Submodule ℝ (Fin 3 → ℝ) :=
      Submodule.span ℝ {Pi.single (0 : Fin 3) (1 : ℝ), Pi.single 1 1}
    let I : Submodule ℝ (Fin 3 → ℝ) :=
      Submodule.span ℝ {Pi.single (1 : Fin 3) (1 : ℝ) + Pi.single 2 1}
    let F := @addPlotFunctor (Fin 3 → ℝ) _ _ nonsmooth3DDiffeology
      isDiffeologicalModule_nonsmooth3DDiffeology W₀ I
    (∃ G : @PlotCat (Fin 3 → ℝ) nonsmooth3DDiffeology ⥤
        @EqualizerPlotCat (Fin 3 → ℝ) _ _ nonsmooth3DDiffeology W₀ I,
      F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _) ∧
      IsIso F.toCatHom ∧
      Nonempty (Cat.of (@PlotCat (Fin 3 → ℝ) nonsmooth3DDiffeology) ≅
        equalizer
          (@EqualizerPlotCat.domProjLeft (Fin 3 → ℝ) _ _ nonsmooth3DDiffeology W₀ I).toCatHom
          (@EqualizerPlotCat.domProjRight (Fin 3 → ℝ) _ _ nonsmooth3DDiffeology W₀ I).toCatHom) ∧
      Nonempty (Cat.of (@PlotCat (Fin 3 → ℝ) nonsmooth3DDiffeology) ≅
        pullback
          (@plotDomainFunctor W₀
            (@instDiffeologicalSpaceSubtype (Fin 3 → ℝ) nonsmooth3DDiffeology (· ∈ W₀))).toCatHom
          (@plotDomainFunctor I
            (@instDiffeologicalSpaceSubtype (Fin 3 → ℝ)
              nonsmooth3DDiffeology (· ∈ I))).toCatHom) := by
  intro W₀ I F
  have hsum : @IsSmoothDirectSum (Fin 3 → ℝ) _ _ nonsmooth3DDiffeology W₀ I :=
    isSmoothDirectSum_nonsmooth3D_characteristic
  exact ⟨(@isSmoothDirectSum_iff_nonempty_isCatIso_addPlotFunctor (Fin 3 → ℝ) _ _
      nonsmooth3DDiffeology isDiffeologicalModule_nonsmooth3DDiffeology W₀ I).mp hsum,
    (@isSmoothDirectSum_iff_isIso_toCatHom_addPlotFunctor (Fin 3 → ℝ) _ _
      nonsmooth3DDiffeology isDiffeologicalModule_nonsmooth3DDiffeology W₀ I).mp hsum,
    ⟨@IsSmoothDirectSum.plotCatIsoEqualizer (Fin 3 → ℝ) _ _ nonsmooth3DDiffeology
      isDiffeologicalModule_nonsmooth3DDiffeology W₀ I hsum⟩,
    ⟨@IsSmoothDirectSum.plotCatIsoPullback (Fin 3 → ℝ) _ _ nonsmooth3DDiffeology
      isDiffeologicalModule_nonsmooth3DDiffeology W₀ I hsum⟩⟩

end PaperPlotCategoryExamples

/-! ### 2. Obstructions to `Ker(f) ⊕ Im(f)` splittings on indecomposable spaces -/

section IndecomposableKerIm

/-- For any linear map `f : V →ₗ[ℝ] W` out of a diffeological real vector space `V`, the
pushforward diffeology `coinducedDiffeology f.rangeRestrict` equips `LinearMap.range f` with a
diffeological real vector space structure. -/
theorem isDiffeologicalModule_coinducedDiffeology_rangeRestrict {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [DiffeologicalSpace V] [IsDiffeologicalModule ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W) :
    @IsDiffeologicalModule ℝ (LinearMap.range f) _ _ _ _
      (coinducedDiffeology f.rangeRestrict) :=
  isDiffeologicalModule_coinduced_linearMap f.surjective_rangeRestrict

/-- If `V` is an indecomposable diffeological real vector space (`¬ IsDecomposableDVS V`), then no
linear map `f : V →ₗ[ℝ] W` with nontrivial kernel and nontrivial range admits a smooth linear
equivalence `V ≃ₗᵈ LinearMap.ker f × LinearMap.range f` when `LinearMap.range f` carries the
pushforward diffeology `coinducedDiffeology f.rangeRestrict`. -/
theorem not_dSmoothLinearEquiv_ker_prod_range_of_not_isDecomposable {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [DiffeologicalSpace V]
    [AddCommGroup W] [Module ℝ W]
    (hnd : ¬ IsDecomposableDVS V) (f : V →ₗ[ℝ] W)
    (hker : LinearMap.ker f ≠ ⊥) (hrange : LinearMap.range f ≠ ⊥) :
    IsEmpty (@DSmoothLinearEquiv V (LinearMap.ker f × LinearMap.range f) _ _ _ _ _
      (@instDiffeologicalSpaceProd (LinearMap.ker f) (LinearMap.range f) _
        (coinducedDiffeology f.rangeRestrict))) :=
  not_exists_dSmoothLinearEquiv_ker_prod_range_of_not_isDecomposable f hker hrange hnd

/-- Equivalent formulation in terms of `f ≠ 0`: on an indecomposable diffeological real vector
space `V`, no nonzero linear map `f : V →ₗ[ℝ] W` with nontrivial kernel admits a smooth linear
equivalence `V ≃ₗᵈ LinearMap.ker f × LinearMap.range f` with pushforward diffeology on
`LinearMap.range f`. -/
theorem not_dSmoothLinearEquiv_ker_prod_range_of_ne_zero {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [DiffeologicalSpace V]
    [AddCommGroup W] [Module ℝ W]
    (hnd : ¬ IsDecomposableDVS V) {f : V →ₗ[ℝ] W}
    (hf : f ≠ 0) (hker : LinearMap.ker f ≠ ⊥) :
    IsEmpty (@DSmoothLinearEquiv V (LinearMap.ker f × LinearMap.range f) _ _ _ _ _
      (@instDiffeologicalSpaceProd (LinearMap.ker f) (LinearMap.range f) _
        (coinducedDiffeology f.rangeRestrict))) :=
  not_dSmoothLinearEquiv_ker_prod_range_of_not_isDecomposable hnd f hker
    (mt LinearMap.range_eq_bot.mp hf)

/-- For any linear map `f : V →ₗ[ℝ] W` into a nontrivial vector space `W` with nontrivial kernel,
if `¬ IsDecomposableDVS V` then `V` admits no smooth linear equivalence with `LinearMap.ker f × W`
when `W` carries the pushforward diffeology `coinducedDiffeology f`. -/
theorem not_dSmoothLinearEquiv_ker_prod_target_of_not_isDecomposable {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [DiffeologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [Nontrivial W]
    (hnd : ¬ IsDecomposableDVS V) (f : V →ₗ[ℝ] W)
    (hker : LinearMap.ker f ≠ ⊥) :
    IsEmpty (@DSmoothLinearEquiv V (LinearMap.ker f × W) _ _ _ _ _
      (@instDiffeologicalSpaceProd (LinearMap.ker f) W _ (coinducedDiffeology f))) := by
  let : DiffeologicalSpace W := coinducedDiffeology f
  have : Nontrivial (LinearMap.ker f) := Submodule.nontrivial_iff_ne_bot.mpr hker
  exact ⟨fun e ↦ hnd (isDecomposableDVS_of_dSmoothLinearEquiv_prod e)⟩

end IndecomposableKerIm

/-! ### 3. Smooth `Ker(f) ⊕ Im(f)` splitting on the 3D non-smooth direct sum example -/

section Nonsmooth3DKerIm

/-- The coordinate projection `(Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)` sending `e₀ ↦ e₀`, `e₁ ↦ e₁`, and
`e₂ ↦ 0` (`x ↦ fun i ↦ x (Fin.castSucc i)`). -/
def nonsmooth3DProj : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x i := x (Fin.castSucc i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional formula for `nonsmooth3DProj`. -/
theorem nonsmooth3DProj_def (x : Fin 3 → ℝ) :
    nonsmooth3DProj x = fun i ↦ x (Fin.castSucc i) := rfl

/-- Coordinate evaluation of `nonsmooth3DProj` at `i : Fin 2`. -/
@[simp, grind =] theorem nonsmooth3DProj_apply (x : Fin 3 → ℝ) (i : Fin 2) :
    nonsmooth3DProj x i = x (Fin.castSucc i) := rfl

/-- `nonsmooth3DProj` maps the first standard basis vector `e₀` to `e₀`. -/
@[simp, grind =] theorem nonsmooth3DProj_single_zero :
    nonsmooth3DProj (Pi.single (0 : Fin 3) (1 : ℝ)) = Pi.single (0 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

/-- `nonsmooth3DProj` maps the second standard basis vector `e₁` to `e₁`. -/
@[simp, grind =] theorem nonsmooth3DProj_single_one :
    nonsmooth3DProj (Pi.single (1 : Fin 3) (1 : ℝ)) = Pi.single (1 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

/-- `nonsmooth3DProj` annihilates the third standard basis vector `e₂`. -/
@[simp, grind =] theorem nonsmooth3DProj_single_two :
    nonsmooth3DProj (Pi.single (2 : Fin 3) (1 : ℝ)) = 0 := by
  ext i
  fin_cases i <;> simp

/-- `nonsmooth3DProj` is surjective onto `Fin 2 → ℝ`. -/
theorem surjective_nonsmooth3DProj : Surjective nonsmooth3DProj := fun y ↦ by
  refine ⟨y 0 • Pi.single (0 : Fin 3) (1 : ℝ) + y 1 • Pi.single (1 : Fin 3) (1 : ℝ), ?_⟩
  ext i
  fin_cases i <;> simp

/-- The range of `nonsmooth3DProj` is the entire target `⊤ : Submodule ℝ (Fin 2 → ℝ)`. -/
theorem range_nonsmooth3DProj : LinearMap.range nonsmooth3DProj = ⊤ :=
  LinearMap.range_eq_top.mpr surjective_nonsmooth3DProj

/-- The kernel of `nonsmooth3DProj` is the third coordinate line `span {e₂}`. -/
theorem ker_nonsmooth3DProj :
    LinearMap.ker nonsmooth3DProj = Submodule.span ℝ {Pi.single (2 : Fin 3) (1 : ℝ)} := by
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ⟨x 2, ?_⟩, ?_⟩
  · have hx0 : x 0 = 0 := congrFun hx 0
    have hx1 : x 1 = 0 := congrFun hx 1
    ext j
    fin_cases j
    · simpa using hx0.symm
    · simpa using hx1.symm
    · simp
  · rintro ⟨c, rfl⟩
    simp

/-- `LinearMap.ker nonsmooth3DProj` is nontrivial (`≠ ⊥`). -/
theorem ker_nonsmooth3DProj_ne_bot : LinearMap.ker nonsmooth3DProj ≠ ⊥ := fun hbot ↦ by
  have hmem : Pi.single (2 : Fin 3) (1 : ℝ) ∈ LinearMap.ker nonsmooth3DProj := by
    simp [LinearMap.mem_ker]
  rw [hbot, Submodule.mem_bot] at hmem
  have h2 := congrFun hmem 2
  simp at h2

/-- `LinearMap.range nonsmooth3DProj` is nontrivial (`≠ ⊥`). -/
theorem range_nonsmooth3DProj_ne_bot : LinearMap.range nonsmooth3DProj ≠ ⊥ := by
  rw [range_nonsmooth3DProj]
  exact top_ne_bot

/-- Pushing forward `nonsmooth3DDiffeology` along `nonsmooth3DProj` equips `Fin 2 → ℝ` with the
vector-space diffeology generated by `t ↦ |t| • e₁`. -/
theorem coinducedDiffeology_nonsmooth3DProj :
    @coinducedDiffeology (Fin 3 → ℝ) (Fin 2 → ℝ) nonsmooth3DDiffeology nonsmooth3DProj =
      dvsGen1 (Fin 2 → ℝ) (fun t ↦ |t| • Pi.single 1 (1 : ℝ)) := by
  rw [nonsmooth3DDiffeology_def,
    coinducedDiffeology_surjective_dvsGen1 _ surjective_nonsmooth3DProj]
  congr 1
  ext t i
  fin_cases i <;> simp

/-- Pushing forward `nonsmooth3DDiffeology` along `nonsmooth3DProj` makes `Fin 2 → ℝ` a
diffeological real vector space. -/
theorem isDiffeologicalModule_coinducedDiffeology_nonsmooth3DProj :
    @IsDiffeologicalModule ℝ (Fin 2 → ℝ) _ _ _ _
      (@coinducedDiffeology (Fin 3 → ℝ) (Fin 2 → ℝ) nonsmooth3DDiffeology nonsmooth3DProj) :=
  @isDiffeologicalModule_coinduced_linearMap (Fin 3 → ℝ) _ _ (Fin 2 → ℝ) _ _
    nonsmooth3DDiffeology isDiffeologicalModule_nonsmooth3DDiffeology
    nonsmooth3DProj surjective_nonsmooth3DProj

/-- The kernel `LinearMap.ker nonsmooth3DProj = span {e₂}` is an algebraic direct complement of
`V₀ = span {e₀, e₁}` in `Fin 3 → ℝ`, yet `V₀` and `LinearMap.ker nonsmooth3DProj` do not form a
smooth direct sum under `nonsmooth3DDiffeology`. -/
theorem f_ker_complement_nonsmooth3D :
    let V₀ : Submodule ℝ (Fin 3 → ℝ) :=
      Submodule.span ℝ {Pi.single (0 : Fin 3) (1 : ℝ), Pi.single 1 1}
    IsCompl (LinearMap.ker nonsmooth3DProj) V₀ ∧
      ¬ @IsSmoothDirectSum (Fin 3 → ℝ) _ _ nonsmooth3DDiffeology
        V₀ (LinearMap.ker nonsmooth3DProj) := by
  intro V₀
  rw [ker_nonsmooth3DProj]
  exact ⟨isCompl_nonsmooth3D_V0_V1.symm, not_isSmoothDirectSum_nonsmooth3D_V0_V1⟩

private def nonsmooth3DKerProj : (Fin 3 → ℝ) →ₗ[ℝ] LinearMap.ker nonsmooth3DProj where
  toFun x := ⟨(x 2 - x 1) • Pi.single (2 : Fin 3) (1 : ℝ), by simp [LinearMap.mem_ker]⟩
  map_add' x y := Subtype.ext <| by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Submodule.coe_add, smul_eq_mul]
    ring
  map_smul' r x := Subtype.ext <| by
    ext i
    simp only [Pi.smul_apply, SetLike.val_smul, smul_eq_mul, RingHom.id_apply]
    ring

private def nonsmooth3DSection : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun y := y 0 • Pi.single (0 : Fin 3) (1 : ℝ) +
    y 1 • (Pi.single (1 : Fin 3) (1 : ℝ) + Pi.single 2 1)
  map_add' y₁ y₂ := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  map_smul' r y := by
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, RingHom.id_apply]
    ring

private lemma kerProj_add_section_proj (x : Fin 3 → ℝ) :
    (nonsmooth3DKerProj x : Fin 3 → ℝ) + nonsmooth3DSection (nonsmooth3DProj x) = x := by
  ext i
  fin_cases i <;> simp [nonsmooth3DKerProj, nonsmooth3DSection]

private lemma proj_section_apply (y : Fin 2 → ℝ) :
    nonsmooth3DProj (nonsmooth3DSection y) = y := by
  ext i
  fin_cases i <;> simp [nonsmooth3DSection]

private lemma kerProj_section_apply (y : Fin 2 → ℝ) :
    nonsmooth3DKerProj (nonsmooth3DSection y) = 0 := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [nonsmooth3DKerProj, nonsmooth3DSection]

private lemma kerProj_coe_ker (z : LinearMap.ker nonsmooth3DProj) :
    nonsmooth3DKerProj (z : Fin 3 → ℝ) = z := by
  have hz : nonsmooth3DProj (z : Fin 3 → ℝ) = 0 := z.2
  have hz0 : (z : Fin 3 → ℝ) 0 = 0 := congrFun hz 0
  have hz1 : (z : Fin 3 → ℝ) 1 = 0 := congrFun hz 1
  apply Subtype.ext
  ext i
  fin_cases i
  · simpa [nonsmooth3DKerProj] using hz0.symm
  · simpa [nonsmooth3DKerProj] using hz1.symm
  · simp [nonsmooth3DKerProj, hz1]

private lemma dSmooth_coe_nonsmooth3DKerProj :
    @DSmooth (Fin 3 → ℝ) (Fin 3 → ℝ) nonsmooth3DDiffeology nonsmooth3DDiffeology
      (fun x ↦ (nonsmooth3DKerProj x : Fin 3 → ℝ)) := by
  let : DiffeologicalSpace (Fin 3 → ℝ) := nonsmooth3DDiffeology
  have : IsDiffeologicalModule ℝ (Fin 3 → ℝ) := isDiffeologicalModule_nonsmooth3DDiffeology
  let φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2 -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  have hφ : DSmooth φ := (dSmooth_nonsmooth3DDiffeology_real_iff φ).mpr (by
    have h0 : (fun t : ℝ ↦
        φ (|t| • ((Pi.single 1 (1 : ℝ) + Pi.single 2 (1 : ℝ)) : Fin 3 → ℝ))) =
        fun _ ↦ (0 : ℝ) := funext fun t ↦ by simp [φ]
    exact h0 ▸ contDiff_const)
  exact hφ.smul_comp dSmooth_const

private lemma dSmooth_nonsmooth3DKerProj :
    @DSmooth (Fin 3 → ℝ) (LinearMap.ker nonsmooth3DProj) nonsmooth3DDiffeology
      (@instDiffeologicalSpaceSubtype (Fin 3 → ℝ) nonsmooth3DDiffeology
        (· ∈ LinearMap.ker nonsmooth3DProj))
      nonsmooth3DKerProj := by
  let : DiffeologicalSpace (Fin 3 → ℝ) := nonsmooth3DDiffeology
  rw [dSmooth_inducedDiffeology_rng]
  exact dSmooth_coe_nonsmooth3DKerProj

private lemma dSmooth_section_comp_proj :
    @DSmooth (Fin 3 → ℝ) (Fin 3 → ℝ) nonsmooth3DDiffeology nonsmooth3DDiffeology
      (nonsmooth3DSection ∘ nonsmooth3DProj) := by
  let : DiffeologicalSpace (Fin 3 → ℝ) := nonsmooth3DDiffeology
  have : IsDiffeologicalModule ℝ (Fin 3 → ℝ) := isDiffeologicalModule_nonsmooth3DDiffeology
  have heq : (nonsmooth3DSection ∘ nonsmooth3DProj) =
      fun x : Fin 3 → ℝ ↦ x - (nonsmooth3DKerProj x : Fin 3 → ℝ) :=
    funext fun x ↦ eq_sub_of_add_eq' (kerProj_add_section_proj x)
  exact heq ▸ dSmooth_id.sub_comp dSmooth_coe_nonsmooth3DKerProj

private lemma dSmooth_nonsmooth3DSection :
    @DSmooth (Fin 2 → ℝ) (Fin 3 → ℝ)
      (@coinducedDiffeology (Fin 3 → ℝ) (Fin 2 → ℝ) nonsmooth3DDiffeology nonsmooth3DProj)
      nonsmooth3DDiffeology nonsmooth3DSection := by
  rw [@dSmooth_coinducedDiffeology_dom (Fin 3 → ℝ) (Fin 2 → ℝ) (Fin 3 → ℝ)
    nonsmooth3DDiffeology nonsmooth3DDiffeology nonsmooth3DProj nonsmooth3DSection]
  exact dSmooth_section_comp_proj

private lemma dSmooth_nonsmooth3DSection_range :
    @DSmooth (LinearMap.range nonsmooth3DProj) (Fin 3 → ℝ)
      (@coinducedDiffeology (Fin 3 → ℝ) (LinearMap.range nonsmooth3DProj)
        nonsmooth3DDiffeology nonsmooth3DProj.rangeRestrict)
      nonsmooth3DDiffeology (fun y : LinearMap.range nonsmooth3DProj ↦ nonsmooth3DSection y.1) := by
  rw [@dSmooth_coinducedDiffeology_dom (Fin 3 → ℝ) (LinearMap.range nonsmooth3DProj) (Fin 3 → ℝ)
    nonsmooth3DDiffeology nonsmooth3DDiffeology nonsmooth3DProj.rangeRestrict _]
  exact dSmooth_section_comp_proj

/-- Explicit smooth linear equivalence between `(Fin 3 → ℝ, nonsmooth3DDiffeology)` and
`LinearMap.ker nonsmooth3DProj × LinearMap.range nonsmooth3DProj`, where
`LinearMap.ker nonsmooth3DProj` carries the subspace diffeology and
`LinearMap.range nonsmooth3DProj` carries the pushforward diffeology
`coinducedDiffeology nonsmooth3DProj.rangeRestrict`. -/
def nonsmooth3DKerProdRangeEquiv :
    @DSmoothLinearEquiv (Fin 3 → ℝ)
      (LinearMap.ker nonsmooth3DProj × LinearMap.range nonsmooth3DProj)
      _ _ nonsmooth3DDiffeology _ _
      (@instDiffeologicalSpaceProd
        (LinearMap.ker nonsmooth3DProj) (LinearMap.range nonsmooth3DProj)
        (@instDiffeologicalSpaceSubtype (Fin 3 → ℝ) nonsmooth3DDiffeology
          (· ∈ LinearMap.ker nonsmooth3DProj))
        (@coinducedDiffeology (Fin 3 → ℝ) (LinearMap.range nonsmooth3DProj)
          nonsmooth3DDiffeology nonsmooth3DProj.rangeRestrict)) :=
  @DSmoothLinearEquiv.mk (Fin 3 → ℝ)
    (LinearMap.ker nonsmooth3DProj × LinearMap.range nonsmooth3DProj)
    _ _ nonsmooth3DDiffeology _ _
    (@instDiffeologicalSpaceProd
      (LinearMap.ker nonsmooth3DProj) (LinearMap.range nonsmooth3DProj)
      (@instDiffeologicalSpaceSubtype (Fin 3 → ℝ) nonsmooth3DDiffeology
        (· ∈ LinearMap.ker nonsmooth3DProj))
      (@coinducedDiffeology (Fin 3 → ℝ) (LinearMap.range nonsmooth3DProj)
        nonsmooth3DDiffeology nonsmooth3DProj.rangeRestrict))
    { toFun := fun x ↦
        (⟨(x 2 - x 1) • Pi.single (2 : Fin 3) (1 : ℝ), by simp [LinearMap.mem_ker]⟩,
          nonsmooth3DProj.rangeRestrict x)
      invFun := fun p ↦
        (p.1 : Fin 3 → ℝ) +
          (p.2.1 0 • Pi.single (0 : Fin 3) (1 : ℝ) +
            p.2.1 1 • (Pi.single (1 : Fin 3) (1 : ℝ) + Pi.single 2 1))
      left_inv := by exact kerProj_add_section_proj
      right_inv := by
        rintro ⟨z, y⟩
        refine Prod.ext ?_ (Subtype.ext ?_)
        · change nonsmooth3DKerProj ((z : Fin 3 → ℝ) + nonsmooth3DSection y.1) = z
          rw [map_add, kerProj_coe_ker, kerProj_section_apply, add_zero]
        · change nonsmooth3DProj ((z : Fin 3 → ℝ) + nonsmooth3DSection y.1) = y.1
          rw [map_add, z.2, proj_section_apply, zero_add]
      map_add' := by
        intro x y
        exact Prod.ext (map_add nonsmooth3DKerProj x y) (map_add _ x y)
      map_smul' := by
        intro r x
        exact Prod.ext (map_smul nonsmooth3DKerProj r x) (map_smul _ r x) }
    (by
      intro n p hp
      exact (@isPlot_prod_iff _ _
        (@instDiffeologicalSpaceSubtype (Fin 3 → ℝ) nonsmooth3DDiffeology
          (· ∈ LinearMap.ker nonsmooth3DProj))
        (@coinducedDiffeology (Fin 3 → ℝ) (LinearMap.range nonsmooth3DProj)
          nonsmooth3DDiffeology nonsmooth3DProj.rangeRestrict) n _).mpr
        ⟨dSmooth_nonsmooth3DKerProj n p hp,
          @dSmooth_coinducedDiffeology_rng (Fin 3 → ℝ) (LinearMap.range nonsmooth3DProj)
            nonsmooth3DDiffeology nonsmooth3DProj.rangeRestrict n p hp⟩)
    (by
      let dKer : DiffeologicalSpace (LinearMap.ker nonsmooth3DProj) :=
        @instDiffeologicalSpaceSubtype (Fin 3 → ℝ) nonsmooth3DDiffeology
          (· ∈ LinearMap.ker nonsmooth3DProj)
      let dIm : DiffeologicalSpace (LinearMap.range nonsmooth3DProj) :=
        @coinducedDiffeology (Fin 3 → ℝ) (LinearMap.range nonsmooth3DProj)
          nonsmooth3DDiffeology nonsmooth3DProj.rangeRestrict
      let dProd : DiffeologicalSpace
          (LinearMap.ker nonsmooth3DProj × LinearMap.range nonsmooth3DProj) :=
        @instDiffeologicalSpaceProd _ _ dKer dIm
      have h1 : @DSmooth (LinearMap.ker nonsmooth3DProj × LinearMap.range nonsmooth3DProj)
          (Fin 3 → ℝ) dProd nonsmooth3DDiffeology (fun p ↦ (p.1 : Fin 3 → ℝ)) :=
        @DSmooth.comp _ _ _ dProd dKer nonsmooth3DDiffeology _ _
          (@dSmooth_subtype_val (Fin 3 → ℝ) nonsmooth3DDiffeology _)
          (@dSmooth_fst _ _ dKer dIm)
      have h2 : @DSmooth (LinearMap.ker nonsmooth3DProj × LinearMap.range nonsmooth3DProj)
          (Fin 3 → ℝ) dProd nonsmooth3DDiffeology (fun p ↦ nonsmooth3DSection p.2.1) :=
        @DSmooth.comp _ _ _ dProd dIm nonsmooth3DDiffeology _ _
          dSmooth_nonsmooth3DSection_range (@dSmooth_snd _ _ dKer dIm)
      exact @DSmooth.add_comp _ _ dProd nonsmooth3DDiffeology _
        isDiffeologicalModule_nonsmooth3DDiffeology.toDSmoothAdd _ _ h1 h2)

/-- Definitional formula for `nonsmooth3DKerProdRangeEquiv`. -/
theorem nonsmooth3DKerProdRangeEquiv_def (x : Fin 3 → ℝ) :
    ((nonsmooth3DKerProdRangeEquiv x).1 : Fin 3 → ℝ) =
        (x 2 - x 1) • Pi.single (2 : Fin 3) (1 : ℝ) ∧
      (nonsmooth3DKerProdRangeEquiv x).2 = nonsmooth3DProj.rangeRestrict x :=
  ⟨rfl, rfl⟩

/-- Ambient value of the `ker nonsmooth3DProj` component of `nonsmooth3DKerProdRangeEquiv`. -/
@[simp, grind =] theorem nonsmooth3DKerProdRangeEquiv_fst_coe (x : Fin 3 → ℝ) :
    ((nonsmooth3DKerProdRangeEquiv x).1 : Fin 3 → ℝ) =
      (x 2 - x 1) • Pi.single (2 : Fin 3) (1 : ℝ) := rfl

/-- Second component of `nonsmooth3DKerProdRangeEquiv` as `nonsmooth3DProj.rangeRestrict`. -/
@[simp, grind =] theorem nonsmooth3DKerProdRangeEquiv_snd (x : Fin 3 → ℝ) :
    (nonsmooth3DKerProdRangeEquiv x).2 = nonsmooth3DProj.rangeRestrict x := rfl

/-- Evaluation of the inverse equivalence `nonsmooth3DKerProdRangeEquiv.symm`. -/
@[simp, grind =] theorem nonsmooth3DKerProdRangeEquiv_symm_apply
    (p : LinearMap.ker nonsmooth3DProj × LinearMap.range nonsmooth3DProj) :
    (@DSmoothLinearEquiv.symm (Fin 3 → ℝ)
      (LinearMap.ker nonsmooth3DProj × LinearMap.range nonsmooth3DProj)
      _ _ nonsmooth3DDiffeology _ _
      (@instDiffeologicalSpaceProd
        (LinearMap.ker nonsmooth3DProj) (LinearMap.range nonsmooth3DProj)
        (@instDiffeologicalSpaceSubtype (Fin 3 → ℝ) nonsmooth3DDiffeology
          (· ∈ LinearMap.ker nonsmooth3DProj))
        (@coinducedDiffeology (Fin 3 → ℝ) (LinearMap.range nonsmooth3DProj)
          nonsmooth3DDiffeology nonsmooth3DProj.rangeRestrict))
      nonsmooth3DKerProdRangeEquiv) p =
      (p.1 : Fin 3 → ℝ) +
        (p.2.1 0 • Pi.single (0 : Fin 3) (1 : ℝ) +
          p.2.1 1 • (Pi.single (1 : Fin 3) (1 : ℝ) + Pi.single 2 1)) := rfl

/-- Explicit smooth linear equivalence between `(Fin 3 → ℝ, nonsmooth3DDiffeology)` and
`LinearMap.ker nonsmooth3DProj × (Fin 2 → ℝ)`, where `LinearMap.ker nonsmooth3DProj` carries the
subspace diffeology and `Fin 2 → ℝ` carries the pushforward diffeology
`coinducedDiffeology nonsmooth3DProj`. -/
def nonsmooth3DKerProdTargetEquiv :
    @DSmoothLinearEquiv (Fin 3 → ℝ)
      (LinearMap.ker nonsmooth3DProj × (Fin 2 → ℝ))
      _ _ nonsmooth3DDiffeology _ _
      (@instDiffeologicalSpaceProd
        (LinearMap.ker nonsmooth3DProj) (Fin 2 → ℝ)
        (@instDiffeologicalSpaceSubtype (Fin 3 → ℝ) nonsmooth3DDiffeology
          (· ∈ LinearMap.ker nonsmooth3DProj))
        (@coinducedDiffeology (Fin 3 → ℝ) (Fin 2 → ℝ)
          nonsmooth3DDiffeology nonsmooth3DProj)) :=
  @DSmoothLinearEquiv.mk (Fin 3 → ℝ)
    (LinearMap.ker nonsmooth3DProj × (Fin 2 → ℝ))
    _ _ nonsmooth3DDiffeology _ _
    (@instDiffeologicalSpaceProd
      (LinearMap.ker nonsmooth3DProj) (Fin 2 → ℝ)
      (@instDiffeologicalSpaceSubtype (Fin 3 → ℝ) nonsmooth3DDiffeology
        (· ∈ LinearMap.ker nonsmooth3DProj))
      (@coinducedDiffeology (Fin 3 → ℝ) (Fin 2 → ℝ)
        nonsmooth3DDiffeology nonsmooth3DProj))
    { toFun := fun x ↦
        (⟨(x 2 - x 1) • Pi.single (2 : Fin 3) (1 : ℝ), by simp [LinearMap.mem_ker]⟩,
          nonsmooth3DProj x)
      invFun := fun p ↦
        (p.1 : Fin 3 → ℝ) +
          (p.2 0 • Pi.single (0 : Fin 3) (1 : ℝ) +
            p.2 1 • (Pi.single (1 : Fin 3) (1 : ℝ) + Pi.single 2 1))
      left_inv := by exact kerProj_add_section_proj
      right_inv := by
        rintro ⟨z, y⟩
        refine Prod.ext ?_ ?_
        · change nonsmooth3DKerProj ((z : Fin 3 → ℝ) + nonsmooth3DSection y) = z
          rw [map_add, kerProj_coe_ker, kerProj_section_apply, add_zero]
        · change nonsmooth3DProj ((z : Fin 3 → ℝ) + nonsmooth3DSection y) = y
          rw [map_add, z.2, proj_section_apply, zero_add]
      map_add' := by
        intro x y
        exact Prod.ext (map_add nonsmooth3DKerProj x y) (map_add _ x y)
      map_smul' := by
        intro r x
        exact Prod.ext (map_smul nonsmooth3DKerProj r x) (map_smul _ r x) }
    (by
      intro n p hp
      exact (@isPlot_prod_iff _ _
        (@instDiffeologicalSpaceSubtype (Fin 3 → ℝ) nonsmooth3DDiffeology
          (· ∈ LinearMap.ker nonsmooth3DProj))
        (@coinducedDiffeology (Fin 3 → ℝ) (Fin 2 → ℝ)
          nonsmooth3DDiffeology nonsmooth3DProj) n _).mpr
        ⟨dSmooth_nonsmooth3DKerProj n p hp,
          @dSmooth_coinducedDiffeology_rng (Fin 3 → ℝ) (Fin 2 → ℝ)
            nonsmooth3DDiffeology nonsmooth3DProj n p hp⟩)
    (by
      let dKer : DiffeologicalSpace (LinearMap.ker nonsmooth3DProj) :=
        @instDiffeologicalSpaceSubtype (Fin 3 → ℝ) nonsmooth3DDiffeology
          (· ∈ LinearMap.ker nonsmooth3DProj)
      let dTarget : DiffeologicalSpace (Fin 2 → ℝ) :=
        @coinducedDiffeology (Fin 3 → ℝ) (Fin 2 → ℝ)
          nonsmooth3DDiffeology nonsmooth3DProj
      let dProd : DiffeologicalSpace (LinearMap.ker nonsmooth3DProj × (Fin 2 → ℝ)) :=
        @instDiffeologicalSpaceProd _ _ dKer dTarget
      have h1 : @DSmooth (LinearMap.ker nonsmooth3DProj × (Fin 2 → ℝ))
          (Fin 3 → ℝ) dProd nonsmooth3DDiffeology (fun p ↦ (p.1 : Fin 3 → ℝ)) :=
        @DSmooth.comp _ _ _ dProd dKer nonsmooth3DDiffeology _ _
          (@dSmooth_subtype_val (Fin 3 → ℝ) nonsmooth3DDiffeology _)
          (@dSmooth_fst _ _ dKer dTarget)
      have h2 : @DSmooth (LinearMap.ker nonsmooth3DProj × (Fin 2 → ℝ))
          (Fin 3 → ℝ) dProd nonsmooth3DDiffeology (fun p ↦ nonsmooth3DSection p.2) :=
        @DSmooth.comp _ _ _ dProd dTarget nonsmooth3DDiffeology _ _
          dSmooth_nonsmooth3DSection (@dSmooth_snd _ _ dKer dTarget)
      exact @DSmooth.add_comp _ _ dProd nonsmooth3DDiffeology _
        isDiffeologicalModule_nonsmooth3DDiffeology.toDSmoothAdd _ _ h1 h2)

/-- Definitional formula for `nonsmooth3DKerProdTargetEquiv`. -/
theorem nonsmooth3DKerProdTargetEquiv_def (x : Fin 3 → ℝ) :
    ((nonsmooth3DKerProdTargetEquiv x).1 : Fin 3 → ℝ) =
        (x 2 - x 1) • Pi.single (2 : Fin 3) (1 : ℝ) ∧
      (nonsmooth3DKerProdTargetEquiv x).2 = nonsmooth3DProj x :=
  ⟨rfl, rfl⟩

/-- Ambient value of the `ker nonsmooth3DProj` component of `nonsmooth3DKerProdTargetEquiv`. -/
@[simp, grind =] theorem nonsmooth3DKerProdTargetEquiv_fst_coe (x : Fin 3 → ℝ) :
    ((nonsmooth3DKerProdTargetEquiv x).1 : Fin 3 → ℝ) =
      (x 2 - x 1) • Pi.single (2 : Fin 3) (1 : ℝ) := rfl

/-- Second component of `nonsmooth3DKerProdTargetEquiv` as `nonsmooth3DProj`. -/
@[simp, grind =] theorem nonsmooth3DKerProdTargetEquiv_snd (x : Fin 3 → ℝ) :
    (nonsmooth3DKerProdTargetEquiv x).2 = nonsmooth3DProj x := rfl

/-- Evaluation of the inverse equivalence `nonsmooth3DKerProdTargetEquiv.symm`. -/
@[simp, grind =] theorem nonsmooth3DKerProdTargetEquiv_symm_apply
    (p : LinearMap.ker nonsmooth3DProj × (Fin 2 → ℝ)) :
    (@DSmoothLinearEquiv.symm (Fin 3 → ℝ)
      (LinearMap.ker nonsmooth3DProj × (Fin 2 → ℝ))
      _ _ nonsmooth3DDiffeology _ _
      (@instDiffeologicalSpaceProd
        (LinearMap.ker nonsmooth3DProj) (Fin 2 → ℝ)
        (@instDiffeologicalSpaceSubtype (Fin 3 → ℝ) nonsmooth3DDiffeology
          (· ∈ LinearMap.ker nonsmooth3DProj))
        (@coinducedDiffeology (Fin 3 → ℝ) (Fin 2 → ℝ)
          nonsmooth3DDiffeology nonsmooth3DProj))
      nonsmooth3DKerProdTargetEquiv) p =
      (p.1 : Fin 3 → ℝ) +
        (p.2 0 • Pi.single (0 : Fin 3) (1 : ℝ) +
          p.2 1 • (Pi.single (1 : Fin 3) (1 : ℝ) + Pi.single 2 1)) := rfl

/-- Although `LinearMap.ker nonsmooth3DProj` fails to split smoothly off `V₀ = span {e₀, e₁}`, it
does form a smooth direct sum with `W' = span {e₀, e₁ + e₂}` inside
`(Fin 3 → ℝ, nonsmooth3DDiffeology)`. -/
theorem isSmoothDirectSum_nonsmooth3D_ker_span :
    let W' : Submodule ℝ (Fin 3 → ℝ) :=
      Submodule.span ℝ
        {Pi.single (0 : Fin 3) (1 : ℝ), Pi.single (1 : Fin 3) (1 : ℝ) + Pi.single 2 1}
    @IsSmoothDirectSum (Fin 3 → ℝ) _ _ nonsmooth3DDiffeology
      (LinearMap.ker nonsmooth3DProj) W' := by
  intro W'
  let : DiffeologicalSpace (Fin 3 → ℝ) := nonsmooth3DDiffeology
  have : IsDiffeologicalModule ℝ (Fin 3 → ℝ) := isDiffeologicalModule_nonsmooth3DDiffeology
  have hsec_mem : ∀ y : Fin 2 → ℝ, nonsmooth3DSection y ∈ W' := fun y ↦
    W'.add_mem (W'.smul_mem _ (Submodule.subset_span (Or.inl rfl)))
      (W'.smul_mem _ (Submodule.subset_span (Or.inr rfl)))
  have hW'_ker : ∀ w ∈ W', w 2 - w 1 = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem v hv =>
      rcases hv with rfl | rfl <;> simp
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ =>
      simp only [Pi.add_apply]
      linarith
    | smul r x _ ih =>
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination r * ih
  have hcompl : IsCompl (LinearMap.ker nonsmooth3DProj) W' := by
    refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxk, hxw⟩ ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
    · have hx0 : x 0 = 0 := congrFun hxk 0
      have hx1 : x 1 = 0 := congrFun hxk 1
      have hx21 : x 2 - x 1 = 0 := hW'_ker x hxw
      ext i
      fin_cases i
      · exact hx0
      · exact hx1
      · change x 2 = 0
        linarith
    · exact kerProj_add_section_proj x ▸
        Submodule.add_mem_sup (nonsmooth3DKerProj x).2 (hsec_mem (nonsmooth3DProj x))
  refine isSmoothDirectSum_of_dSmooth_projectionOnto hcompl ?_
  have heq : ((LinearMap.ker nonsmooth3DProj).projectionOnto W' hcompl :
      (Fin 3 → ℝ) → LinearMap.ker nonsmooth3DProj) = nonsmooth3DKerProj := by
    ext x
    have hdec := kerProj_add_section_proj x
    conv_lhs => rw [← hdec, map_add]
    rw [Submodule.projectionOnto_apply_left hcompl,
      Submodule.projectionOnto_apply_of_mem_right hcompl (hsec_mem (nonsmooth3DProj x)),
      add_zero]
  exact heq ▸ dSmooth_nonsmooth3DKerProj

end Nonsmooth3DKerIm

end Papers.arxiv_2212_02297
