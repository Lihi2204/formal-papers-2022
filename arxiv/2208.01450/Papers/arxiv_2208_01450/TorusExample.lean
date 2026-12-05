module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saugata Basu, Negin Karisani, Laxmi Parida,
   "Sequents, barcodes, and homology", arXiv:2208.01450, https://arxiv.org/abs/2208.01450.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01450.PersistentHomology
public import Papers.arxiv_2208_01450.TorusSublevels

import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# Height-Filtered Embedded 2-Torus Persistent Homology Barcodes

This module evaluates the persistent homology submodules, birth-death subspaces, subquotients,
diagonal multiplicities, and off-diagonal persistent barcodes of the height-filtered 2-torus of
`arXiv:2208.01450v1` under standard Lean axioms, building on the sublevel topology and homology
calculations in `Papers.«arxiv-2208.01450».TorusSublevels`.

## Main declarations

- `persistentSubmodule_torusHeightPersistence_zero_eq_top`,
  `injective_torusHeightPersistence_one_map_of_torusT2_le_lt_torusT4`,
  `isIso_torusHeightPersistence_one_map_of_torusT4_le`
- `repairedBirthDeathSubmoduleN`, `offDiagPersistentBarcode`,
  `birthDeathSubmoduleN_ne_M_one_torusT4_self`,
  `infinite_persistentBarcode_torusHeightPersistence_zero`
- `offDiagPersistentBarcode_torusHeightPersistence_zero`,
  `offDiagPersistentBarcode_torusHeightPersistence_one`,
  `offDiagPersistentBarcode_torusHeightPersistence_two`,
  `offDiagPersistentBarcode_torusHeightPersistence_add_three`

## Source correspondence

- Appendix A.4, Definitions A.7–A.9, Remark 9, and Example A.1 (`main.tex` lines 1733–1794).

See `README.md#formalization-notes` for discussion of the diagonal boundary $t = s$ in
$N^{s, t}_p(\mathcal{F})$.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicTopology Set

namespace Papers.arxiv_2208_01450

/-! ### 1. Degree-0 and degree-1 persistence submodules via meridian and longitude loops -/

private theorem persistentSubmodule_eq_top_of_isIso {T : Type*} [Preorder T]
    {k : Type*} [Ring k] (M : T ⥤ ModuleCat k) {s t : T} (hst : s ≤ t)
    [IsIso (M.map (homOfLE hst))] :
    persistentSubmodule M hst = ⊤ :=
  eq_top_iff.mpr fun y _ ↦ mem_persistentSubmodule_iff.mpr ⟨(inv (M.map (homOfLE hst))).hom y,
      congrArg (fun f ↦ f.hom y) (IsIso.inv_hom_id (M.map (homOfLE hst)))⟩

theorem persistentSubmodule_torusHeightPersistence_zero_eq_top {s t : ℝ}
    (hs : torusT0 ≤ s) (hst : s ≤ t) : persistentSubmodule (torusHeightPersistence 0) hst = ⊤ := by
  have := isIso_torusHeightPersistence_zero_map hs hst
  exact persistentSubmodule_eq_top_of_isIso (torusHeightPersistence 0) hst

section LoopBasisH1

private noncomputable abbrev F1Functor : TopCat.{0} ⥤ ModuleCat.{0} ℚ := singularHomologyQ 1
private noncomputable abbrev H1CircleObj : ModuleCat.{0} ℚ := F1Functor.obj (TopCat.of Circle1)
private noncomputable abbrev H1SubObj (t : ℝ) : ModuleCat.{0} ℚ :=
  F1Functor.obj (TopCat.of (TorusSublevel t))
private noncomputable def horizHom {t : ℝ} (ht2 : torusT2 ≤ t) : H1CircleObj ⟶ H1SubObj t :=
  F1Functor.map (TopCat.ofHom (horizLoopContinuousMap ht2))
private noncomputable def horizLin {t : ℝ} (ht2 : torusT2 ≤ t) :
    H1CircleObj →ₗ[ℚ] (torusHeightPersistence 1).obj t := (horizHom ht2).hom
private noncomputable def vertHom {t : ℝ} (ht4 : torusT4 ≤ t) : H1CircleObj ⟶ H1SubObj t :=
  F1Functor.map (TopCat.ofHom (vertLoopContinuousMap ht4))
private noncomputable def projFstHom (t : ℝ) : H1SubObj t ⟶ H1CircleObj :=
  F1Functor.map (TopCat.ofHom (projFstSublevelContinuousMap t))
private noncomputable def projSndHom (t : ℝ) : H1SubObj t ⟶ H1CircleObj :=
  F1Functor.map (TopCat.ofHom (projSndSublevelContinuousMap t))
private noncomputable def inclHom {s t : ℝ} (hst : s ≤ t) : H1SubObj s ⟶ H1SubObj t :=
  F1Functor.map (TopCat.ofHom (ContinuousMap.inclusion (TauCeti.sublevel_mono torusHeight hst)))
private theorem horizHom_comp_projFstHom {t : ℝ} (ht2 : torusT2 ≤ t) :
    horizHom ht2 ≫ projFstHom t = 𝟙 H1CircleObj := by
  dsimp only [horizHom, projFstHom]
  rw [← F1Functor.map_comp, ← TopCat.ofHom_comp, projFst_comp_horizLoop, TopCat.ofHom_id,
    F1Functor.map_id]
private theorem vertHom_comp_projSndHom {t : ℝ} (ht4 : torusT4 ≤ t) :
    vertHom ht4 ≫ projSndHom t = 𝟙 H1CircleObj := by
  dsimp only [vertHom, projSndHom]
  rw [← F1Functor.map_comp, ← TopCat.ofHom_comp, projSnd_comp_vertLoop, TopCat.ofHom_id,
    F1Functor.map_id]
private theorem F1_map_const_eq_zero (c : Circle1) :
    F1Functor.map (TopCat.ofHom (ContinuousMap.const Circle1 c)) = 0 := by
  have hfac : TopCat.ofHom (ContinuousMap.const Circle1 c) =
      TopCat.ofHom (ContinuousMap.const Circle1 PUnit.unit) ≫
        TopCat.ofHom (ContinuousMap.const PUnit c) := rfl
  have hZ : IsZero (F1Functor.obj (TopCat.of PUnit)) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℚ ℚ)
      (TopCat.of PUnit) (by omega)
  rw [hfac, F1Functor.map_comp,
    hZ.eq_of_tgt (F1Functor.map (TopCat.ofHom (ContinuousMap.const Circle1 PUnit.unit))) 0,
    zero_comp]
private theorem horizHom_comp_projSndHom {t : ℝ} (ht2 : torusT2 ≤ t) :
    horizHom ht2 ≫ projSndHom t = 0 := by
  dsimp only [horizHom, projSndHom]; rw [← F1Functor.map_comp, ← TopCat.ofHom_comp]
  rw [show (projSndSublevelContinuousMap t).comp (horizLoopContinuousMap ht2) =
    ContinuousMap.const Circle1 southPole by ext1 _; rfl, F1_map_const_eq_zero]
private theorem vertHom_comp_projFstHom {t : ℝ} (ht4 : torusT4 ≤ t) :
    vertHom ht4 ≫ projFstHom t = 0 := by
  dsimp only [vertHom, projFstHom]; rw [← F1Functor.map_comp, ← TopCat.ofHom_comp]
  rw [show (projFstSublevelContinuousMap t).comp (vertLoopContinuousMap ht4) =
    ContinuousMap.const Circle1 southPole by ext1 _; rfl, F1_map_const_eq_zero]
private theorem injective_horizLin {t : ℝ} (ht2 : torusT2 ≤ t) :
    Function.Injective (horizLin ht2) :=
  Function.LeftInverse.injective (g := (projFstHom t).hom) fun a ↦
    congrArg (fun f ↦ f.hom a) (horizHom_comp_projFstHom ht2)
private theorem isIso_projFstHom_of_lt_torusT4 {s : ℝ} (hs2 : torusT2 ≤ s) (hs4 : s < torusT4) :
    IsIso (projFstHom s) := by
  have heq : projFstHom s = ((torusSublevelHomotopyEquivCircle hs2 hs4).singularHomologyIso
      (ModuleCat.of ℚ ℚ) 1).hom :=
    (ContinuousMap.HomotopyEquiv.singularHomologyIso_hom
      (torusSublevelHomotopyEquivCircle hs2 hs4) (ModuleCat.of ℚ ℚ) 1).symm
  rw [heq]; exact Iso.isIso_hom _
private theorem isIso_horizHom_of_lt_torusT4 {s : ℝ} (hs2 : torusT2 ≤ s) (hs4 : s < torusT4) :
    IsIso (horizHom hs2) := by
  have := isIso_projFstHom_of_lt_torusT4 hs2 hs4
  have : IsIso (horizHom hs2 ≫ projFstHom s) := by rw [horizHom_comp_projFstHom hs2]; infer_instance
  exact IsIso.of_isIso_comp_right (horizHom hs2) (projFstHom s)
theorem injective_torusHeightPersistence_one_map_of_torusT2_le_lt_torusT4 {s t : ℝ}
    (hs2 : torusT2 ≤ s) (hs4 : s < torusT4) (hst : s ≤ t) :
    Function.Injective (((torusHeightPersistence 1).map (homOfLE hst)).hom) := by
  have := isIso_projFstHom_of_lt_torusT4 hs2 hs4
  have hcomp : inclHom hst ≫ projFstHom t = projFstHom s := by
    dsimp only [inclHom, projFstHom]; rw [← F1Functor.map_comp, ← TopCat.ofHom_comp]; rfl
  have hinj : Function.Injective (projFstHom s).hom :=
    (ModuleCat.mono_iff_injective (projFstHom s)).mp inferInstance
  rw [torusHeightPersistence_map_eq]; intro x y hxy; apply hinj
  have hx := congrArg (fun f ↦ f.hom x) hcomp; have hy := congrArg (fun f ↦ f.hom y) hcomp
  dsimp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hx hy
  rw [← hx, ← hy]; exact congrArg (projFstHom t).hom hxy
private theorem horizHom_comp_inclHom {s t : ℝ} (hs2 : torusT2 ≤ s) (hst : s ≤ t) :
    horizHom hs2 ≫ inclHom hst = horizHom (hs2.trans hst) := by
  dsimp only [horizHom, inclHom]; rw [← F1Functor.map_comp, ← TopCat.ofHom_comp]; rfl
private theorem map_horizLin {s t : ℝ} (hs2 : torusT2 ≤ s) (hst : s ≤ t) (a : H1CircleObj) :
    ((torusHeightPersistence 1).map (homOfLE hst)).hom (horizLin hs2 a) =
      horizLin (hs2.trans hst) a := by
  rw [torusHeightPersistence_map_eq]
  exact congrArg (fun f ↦ f.hom a) (horizHom_comp_inclHom hs2 hst)
private theorem persistentSubmodule_one_eq_range_horizLin {s t : ℝ}
    (hs2 : torusT2 ≤ s) (hs4 : s < torusT4) (hst : s ≤ t) :
    persistentSubmodule (torusHeightPersistence 1) hst =
      LinearMap.range (horizLin (hs2.trans hst)) := by
  have := isIso_horizHom_of_lt_torusT4 hs2 hs4
  have hsurj : Function.Surjective (horizLin hs2) :=
    (ConcreteCategory.bijective_of_isIso (horizHom hs2)).surjective
  ext y; rw [mem_persistentSubmodule_iff, LinearMap.mem_range]
  exact ⟨fun ⟨z, hz⟩ ↦ by
      obtain ⟨a, rfl⟩ := hsurj z; exact ⟨a, (map_horizLin hs2 hst a).symm.trans hz⟩,
    fun ⟨a, ha⟩ ↦ ⟨horizLin hs2 a, (map_horizLin hs2 hst a).trans ha⟩⟩
theorem persistentSubmodule_torusHeightPersistence_one_eq_top_of_lt_torusT4 {s t : ℝ}
    (hs2 : torusT2 ≤ s) (hst : s ≤ t) (ht4 : t < torusT4) :
    persistentSubmodule (torusHeightPersistence 1) hst = ⊤ := by
  rw [persistentSubmodule_one_eq_range_horizLin hs2 (hst.trans_lt ht4) hst, eq_top_iff]
  have := isIso_horizHom_of_lt_torusT4 (hs2.trans hst) ht4
  intro y _; exact (ConcreteCategory.bijective_of_isIso (horizHom (hs2.trans hst))).surjective y
private theorem isIso_biprodDesc_horiz_vert {t : ℝ} (ht4 : torusT4 ≤ t) :
    IsIso (biprod.desc (horizHom (torusT2_lt_torusT4.le.trans ht4)) (vertHom ht4)) := by
  let φ := biprod.desc (horizHom (torusT2_lt_torusT4.le.trans ht4)) (vertHom ht4)
  let ψ := biprod.lift (projFstHom t) (projSndHom t)
  have hcomp : φ ≫ ψ = 𝟙 (H1CircleObj ⊞ H1CircleObj) := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp only [φ, ψ, biprod.inl_desc_assoc, biprod.inr_desc_assoc, Category.assoc,
        biprod.lift_fst, biprod.lift_snd, Category.id_comp, biprod.inl_fst, biprod.inl_snd,
        biprod.inr_fst, biprod.inr_snd, horizHom_comp_projFstHom, vertHom_comp_projSndHom,
        horizHom_comp_projSndHom, vertHom_comp_projFstHom]
  have hinj : Function.Injective φ.hom :=
    Function.LeftInverse.injective (g := ψ.hom) fun x ↦ congrArg (fun f ↦ f.hom x) hcomp
  let eBip := (ModuleCat.biprodIsoProd H1CircleObj H1CircleObj).toLinearEquiv
  have : FiniteDimensional ℚ (H1CircleObj ⊞ H1CircleObj : ModuleCat.{0} ℚ) :=
    Module.Finite.equiv eBip.symm
  have : FiniteDimensional ℚ (H1SubObj t) := instFiniteDimensionalTorusHeightPersistence 1 t
  have hdim : Module.finrank ℚ (H1CircleObj ⊞ H1CircleObj : ModuleCat.{0} ℚ) =
      Module.finrank ℚ (H1SubObj t) := by
    rw [eBip.finrank_eq, Module.finrank_prod, finrank_circleSingularHomology_one]
    change 1 + 1 = Module.finrank ℚ ((torusHeightPersistence 1).obj t)
    rcases lt_or_ge t torusT5 with ht5 | ht5
    · rw [finrank_torusHeightPersistence_one_of_torusT4_le_lt_torusT5 ht4 ht5]
    · rw [finrank_torusHeightPersistence_one_of_torusT5_le ht5]
  have hbij : Function.Bijective φ.hom :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  have hφ : φ = (LinearEquiv.ofBijective φ.hom hbij).toModuleIso.hom := ModuleCat.hom_ext rfl
  change IsIso φ; rw [hφ]; exact Iso.isIso_hom _
theorem isIso_torusHeightPersistence_one_map_of_torusT4_le {s t : ℝ} (hs4 : torusT4 ≤ s)
    (hst : s ≤ t) : IsIso ((torusHeightPersistence 1).map (homOfLE hst)) := by
  have := isIso_biprodDesc_horiz_vert hs4
  have := isIso_biprodDesc_horiz_vert (hs4.trans hst)
  have hfac : biprod.desc (horizHom (torusT2_lt_torusT4.le.trans hs4)) (vertHom hs4) ≫
      inclHom hst = biprod.desc (horizHom (torusT2_lt_torusT4.le.trans (hs4.trans hst)))
        (vertHom (hs4.trans hst)) := by
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, biprod.inl_desc, horizHom_comp_inclHom]
    · rw [biprod.inr_desc_assoc, biprod.inr_desc]
      dsimp only [vertHom, inclHom]; rw [← F1Functor.map_comp, ← TopCat.ofHom_comp]; rfl
  have : IsIso (biprod.desc (horizHom (torusT2_lt_torusT4.le.trans hs4)) (vertHom hs4) ≫
      inclHom hst) := by rw [hfac]; infer_instance
  rw [torusHeightPersistence_map_eq]
  exact IsIso.of_isIso_comp_left
    (biprod.desc (horizHom (torusT2_lt_torusT4.le.trans hs4)) (vertHom hs4)) (inclHom hst)
theorem persistentSubmodule_torusHeightPersistence_one_eq_top_of_torusT4_le {s t : ℝ}
    (hs4 : torusT4 ≤ s) (hst : s ≤ t) :
    persistentSubmodule (torusHeightPersistence 1) hst = ⊤ := by
  have := isIso_torusHeightPersistence_one_map_of_torusT4_le hs4 hst
  exact persistentSubmodule_eq_top_of_isIso (torusHeightPersistence 1) hst

end LoopBasisH1

/-! ### 2. Birth-death subspaces, subquotients, multiplicities, diagonal boundary behavior, and
barcodes -/

section PersistenceHelpers

universe w

variable {T : Type*} [LinearOrder T] {k : Type*} [DivisionRing k]
private theorem subsingleton_persistentSubquotient_of_M_eq_bot {M : T ⥤ ModuleCat.{w} k}
    {s t : T} {hst : s ≤ t} (hM : birthDeathSubmoduleM M hst = ⊥) :
    Subsingleton (persistentSubquotient M hst) :=
  Submodule.Quotient.subsingleton_iff.mpr
    (eq_top_iff.mpr fun x _ ↦ Submodule.mem_comap.mpr ((hM.trans_le bot_le) x.2))
private theorem persistentMultiplicity_coe_of_forall_M_eq_bot {M : T ⥤ ModuleCat.{w} k} {s₀ : T}
    (hM : ∀ {t : T} (hst : s₀ ≤ t), birthDeathSubmoduleM M hst = ⊥) (t : T) :
    persistentMultiplicity M s₀ (t : WithTop T) = 0 := by
  rcases lt_or_ge t s₀ with hts | hst
  · exact persistentMultiplicity_coe_of_lt M hts
  · exact persistentMultiplicity_eq_zero_of_M_le_N hst ((hM hst).trans_le bot_le)

/-- Linear equivalence `persistentSubquotientInf M s₀ ≃ₗ[k] M.obj s₀` when every
`birthDeathSubmoduleM M hst` vanishes for `s₀ ≤ t`. -/
noncomputable def quotEquivOfForallM_eq_bot {M : T ⥤ ModuleCat.{w} k} {s₀ : T}
    (hM : ∀ {t : T} (hst : s₀ ≤ t), birthDeathSubmoduleM M hst = ⊥) :
    persistentSubquotientInf M s₀ ≃ₗ[k] M.obj s₀ :=
  Submodule.quotEquivOfEqBot _ <| eq_bot_iff.mpr (iSup₂_le fun _ ht ↦ (hM ht).le)

private theorem persistentMultiplicity_top_of_forall_M_eq_bot {M : T ⥤ ModuleCat.{w} k} {s₀ : T}
    (hM : ∀ {t : T} (hst : s₀ ≤ t), birthDeathSubmoduleM M hst = ⊥) :
    persistentMultiplicity M s₀ ⊤ = Module.finrank k (M.obj s₀) :=
  persistentMultiplicityInf_eq_finrank_of_sup_eq_bot
    (eq_bot_iff.mpr (iSup₂_le fun _ hst ↦ (hM hst).le))
private theorem birthDeathSubmoduleM_eq_bot_of_subsingleton_lt (M : T ⥤ ModuleCat.{w} k) {s₀ t : T}
    (hst : s₀ ≤ t) (hsub : ∀ {s' : T}, s' < s₀ → Subsingleton (M.obj s'))
    (hinj : Function.Injective ((M.map (homOfLE hst)).hom)) : birthDeathSubmoduleM M hst = ⊥ := by
  rw [birthDeathSubmoduleM_def, eq_bot_iff]; refine iSup₂_le fun s' hs' x hx ↦ ?_
  rw [Submodule.mem_comap, mem_persistentSubmodule_iff] at hx; obtain ⟨α, hα⟩ := hx
  have := hsub hs'; rw [Subsingleton.elim α 0, map_zero] at hα; rw [Submodule.mem_bot]
  exact hinj (hα.symm.trans (map_zero _).symm)
private theorem comap_birthDeathSubmoduleN_self_eq_bot (M : T ⥤ ModuleCat.{w} k) (s : T) :
    (birthDeathSubmoduleN M (le_refl s)).comap (birthDeathSubmoduleM M (le_refl s)).subtype = ⊥ :=
  eq_bot_iff.mpr fun x hx ↦ by
    rw [Submodule.mem_comap, birthDeathSubmoduleN_self, Submodule.mem_bot] at hx
    rw [Submodule.mem_bot]; exact Subtype.ext hx
private theorem no_offDiag_bars_of_persistentSubmodule_eq_top (M : T ⥤ ModuleCat.{w} k)
    {s' s : T} (hs's : s' < s) (htop : persistentSubmodule M hs's.le = ⊤) :
    birthDeathSubmoduleM M (le_refl s) = ⊤ ∧ persistentMultiplicity M s ⊤ = 0 ∧
    (∀ {t : T}, t ≠ s → persistentMultiplicity M s (t : WithTop T) = 0) ∧
    persistentMultiplicity M s (s : WithTop T) = Module.finrank k (M.obj s) := by
  have hMss : birthDeathSubmoduleM M (le_refl s) = ⊤ :=
    eq_top_iff.mpr fun _ _ ↦ birthDeathSubmoduleM_def M (le_refl s) ▸ Submodule.mem_iSup_of_mem s'
      (Submodule.mem_iSup_of_mem hs's (by rw [Submodule.mem_comap, htop]; exact Submodule.mem_top))
  refine ⟨hMss, ?_, fun {t} hne ↦ ?_, ?_⟩
  · rw [persistentMultiplicity_top]
    have : Subsingleton (persistentSubquotientInf M s) :=
      Submodule.Quotient.subsingleton_iff.mpr <| eq_top_iff.mpr <| hMss ▸
        le_iSup₂ (f := fun (t : T) (hst : s ≤ t) ↦ birthDeathSubmoduleM M hst) s le_rfl
    exact Module.finrank_zero_of_subsingleton
  · rcases lt_or_gt_of_ne hne with hts | hst_lt
    · exact persistentMultiplicity_coe_of_lt M hts
    · refine persistentMultiplicity_eq_zero_of_M_le_N hst_lt.le (le_trans le_top ?_)
      exact eq_top_iff.mp <| eq_top_iff.mpr fun _ _ ↦ birthDeathSubmoduleN_def M hst_lt.le ▸
        Submodule.mem_iSup_of_mem s' (Submodule.mem_iSup_of_mem hs's (Submodule.mem_iSup_of_mem s
          (Submodule.mem_iSup_of_mem le_rfl (Submodule.mem_iSup_of_mem hst_lt
            (by rw [Submodule.mem_comap, htop]; exact Submodule.mem_top)))))
  · rw [persistentMultiplicity_coe_of_le M (le_refl s)]
    exact ((Submodule.quotEquivOfEqBot _ (comap_birthDeathSubmoduleN_self_eq_bot M s)).trans
      (LinearEquiv.ofTop _ hMss)).finrank_eq
private theorem not_offDiag_of_persistentSubmodule_eq_top (M : T ⥤ ModuleCat.{w} k)
    {s' s : T} {t : WithTop T} (hs's : s' < s) (htop : persistentSubmodule M hs's.le = ⊤)
    (hm : 0 < persistentMultiplicity M s t) (hlt : (s : WithTop T) < t) : False := by
  have hno := no_offDiag_bars_of_persistentSubmodule_eq_top M hs's htop
  induction t using WithTop.recTopCoe with
  | top => rw [hno.2.1] at hm; omega
  | coe t₀ => rw [hno.2.2.1 (WithTop.coe_lt_coe.mp hlt).ne'] at hm; omega

end PersistenceHelpers

/-- Repaired birth-death subspace $\widetilde{N}^{s, t} = (\sum_{s' < s} \mathrm{H}^{s', s}(M))
\sqcup N^{s, t}$. -/
def repairedBirthDeathSubmoduleN {T : Type*} [Preorder T] {k : Type*} [Ring k]
    (M : T ⥤ ModuleCat k) {s t : T} (hst : s ≤ t) : Submodule k (M.obj s) :=
  (⨆ (s' : T) (hs' : s' < s), persistentSubmodule M hs'.le) ⊔ birthDeathSubmoduleN M hst

theorem repairedBirthDeathSubmoduleN_def {T : Type*} [Preorder T] {k : Type*} [Ring k]
    (M : T ⥤ ModuleCat k) {s t : T} (hst : s ≤ t) :
    repairedBirthDeathSubmoduleN M hst =
      (⨆ (s' : T) (hs' : s' < s), persistentSubmodule M hs'.le) ⊔ birthDeathSubmoduleN M hst := rfl

theorem repairedBirthDeathSubmoduleN_eq_of_lt {T : Type*} [Preorder T] {k : Type*} [Ring k]
    (M : T ⥤ ModuleCat k) {s t : T} (hst : s < t) :
    repairedBirthDeathSubmoduleN M hst.le = birthDeathSubmoduleN M hst.le := by
  rw [repairedBirthDeathSubmoduleN_def, sup_eq_right]; refine iSup₂_le fun s' hs' ↦ ?_
  have hcomap : persistentSubmodule M hs'.le ≤ (persistentSubmodule M (hs'.le.trans le_rfl)).comap
        (M.map (homOfLE (le_refl s))).hom := fun x hx ↦ by
    rw [Submodule.mem_comap, show homOfLE (le_refl s) = 𝟙 s from rfl, M.map_id]; exact hx
  rw [birthDeathSubmoduleN_def]
  exact hcomap.trans <| le_iSup₂_of_le s' hs' <| le_iSup₂_of_le s le_rfl <|
    le_iSup_of_le (f := fun _ : s < t ↦ (persistentSubmodule M (hs'.le.trans le_rfl)).comap
        (M.map (homOfLE (le_refl s))).hom) hst le_rfl

@[simp] theorem repairedBirthDeathSubmoduleN_self {T : Type*} [Preorder T] {k : Type*} [Ring k]
    (M : T ⥤ ModuleCat k) (s : T) :
    repairedBirthDeathSubmoduleN M (le_refl s) = birthDeathSubmoduleM M (le_refl s) := by
  rw [repairedBirthDeathSubmoduleN_def, birthDeathSubmoduleN_self, sup_bot_eq,
    birthDeathSubmoduleM_def]
  apply le_antisymm <;> refine iSup₂_le fun s' hs' ↦ le_iSup₂_of_le s' hs' fun x hx ↦ ?_
  · rw [Submodule.mem_comap, show homOfLE (le_refl s) = 𝟙 s from rfl, M.map_id]; exact hx
  · rw [Submodule.mem_comap, show homOfLE (le_refl s) = 𝟙 s from rfl, M.map_id] at hx; exact hx

/-- Off-diagonal persistent barcode $\{(s, t, \mu^{s, t}(M)) \in \mathcal{B}(M) \mid s < t\}$. -/
def offDiagPersistentBarcode {T : Type*} [Preorder T] {k : Type*} [Ring k]
    (M : T ⥤ ModuleCat k) : Set (T × WithTop T × ℕ) :=
  {b ∈ persistentBarcode M | (b.1 : WithTop T) < b.2.1}

theorem offDiagPersistentBarcode_def {T : Type*} [Preorder T] {k : Type*} [Ring k]
    (M : T ⥤ ModuleCat k) :
    offDiagPersistentBarcode M = {b ∈ persistentBarcode M | (b.1 : WithTop T) < b.2.1} := rfl

@[simp, grind =] theorem mem_offDiagPersistentBarcode_iff {T : Type*} [Preorder T]
    {k : Type*} [Ring k] {M : T ⥤ ModuleCat k} {b : T × WithTop T × ℕ} :
    b ∈ offDiagPersistentBarcode M ↔
      (b.2.2 = persistentMultiplicity M b.1 b.2.1 ∧ 0 < b.2.2) ∧ (b.1 : WithTop T) < b.2.1 :=
  Iff.rfl

@[simp] theorem birthDeathSubmoduleM_zero_torusT0 {t : ℝ} (ht : torusT0 ≤ t) :
    birthDeathSubmoduleM (torusHeightPersistence 0) ht = ⊥ := by
  have := isIso_torusHeightPersistence_zero_map le_rfl ht
  exact birthDeathSubmoduleM_eq_bot_of_subsingleton_lt (torusHeightPersistence 0) ht
    (fun hs' ↦ subsingleton_torusHeightPersistence_of_lt_torusT0 hs' 0)
    ((ModuleCat.mono_iff_injective _).mp inferInstance)

theorem subsingleton_persistentSubquotient_zero_torusT0 {t : ℝ} (ht : torusT0 ≤ t) :
    Subsingleton (persistentSubquotient (torusHeightPersistence 0) ht) :=
  subsingleton_persistentSubquotient_of_M_eq_bot (birthDeathSubmoduleM_zero_torusT0 ht)

@[simp] theorem persistentMultiplicity_zero_torusT0_coe (t : ℝ) :
    persistentMultiplicity (torusHeightPersistence 0) torusT0 (t : WithTop ℝ) = 0 :=
  persistentMultiplicity_coe_of_forall_M_eq_bot birthDeathSubmoduleM_zero_torusT0 t

/-- Identification $P_0^{t_0, \infty}(\mathcal{F}) \simeq_{\mathbb{Q}}
\mathrm{H}_0(S_{\le t_0}; \mathbb{Q})$. -/
noncomputable def persistentSubquotientInfZeroTorusT0Equiv :
    persistentSubquotientInf (torusHeightPersistence 0) torusT0 ≃ₗ[ℚ]
      (torusHeightPersistence 0).obj torusT0 :=
  quotEquivOfForallM_eq_bot birthDeathSubmoduleM_zero_torusT0

theorem persistentMultiplicity_zero_torusT0_top :
    persistentMultiplicity (torusHeightPersistence 0) torusT0 ⊤ = 1 :=
  (persistentMultiplicity_top_of_forall_M_eq_bot birthDeathSubmoduleM_zero_torusT0).trans
    (finrank_torusHeightPersistence_zero le_rfl)

/-- Diagonal discrepancy for $p = 0$: for every $s > t_0$, $\mu_0^{s, s}(\mathcal{F}) = 1$. -/
theorem persistentMultiplicity_zero_diag_eq_one_of_gt_torusT0 {s : ℝ} (hs : torusT0 < s) :
    persistentMultiplicity (torusHeightPersistence 0) s (s : WithTop ℝ) = 1 :=
  ((no_offDiag_bars_of_persistentSubmodule_eq_top (torusHeightPersistence 0) hs
    (persistentSubmodule_torusHeightPersistence_zero_eq_top le_rfl hs.le)).2.2.2).trans
    (finrank_torusHeightPersistence_zero hs.le)

/-- The unrestricted literal barcode `persistentBarcode (torusHeightPersistence 0)` is infinite. -/
theorem infinite_persistentBarcode_torusHeightPersistence_zero :
    (persistentBarcode (torusHeightPersistence 0)).Infinite := by
  let f : Ioi torusT0 → ℝ × WithTop ℝ × ℕ := fun s ↦ (s.1, (s.1 : WithTop ℝ), 1)
  have hinj : Function.Injective f := fun _ _ hab ↦ Subtype.ext (congrArg Prod.fst hab)
  have : Infinite (Ioi torusT0) := (Ioi_infinite torusT0).to_subtype
  refine (infinite_range_of_injective hinj).mono ?_; rintro _ ⟨s, rfl⟩
  exact ⟨(persistentMultiplicity_zero_diag_eq_one_of_gt_torusT0 s.2).symm, zero_lt_one⟩

@[simp] theorem birthDeathSubmoduleM_one_torusT2 {t : ℝ} (ht : torusT2 ≤ t) :
    birthDeathSubmoduleM (torusHeightPersistence 1) ht = ⊥ :=
  birthDeathSubmoduleM_eq_bot_of_subsingleton_lt (torusHeightPersistence 1) ht
    (fun hs' ↦ subsingleton_torusHeightPersistence_succ_of_lt_torusT2 hs' 0)
    (injective_torusHeightPersistence_one_map_of_torusT2_le_lt_torusT4 le_rfl torusT2_lt_torusT4 ht)

theorem subsingleton_persistentSubquotient_one_torusT2 {t : ℝ} (ht : torusT2 ≤ t) :
    Subsingleton (persistentSubquotient (torusHeightPersistence 1) ht) :=
  subsingleton_persistentSubquotient_of_M_eq_bot (birthDeathSubmoduleM_one_torusT2 ht)

@[simp] theorem persistentMultiplicity_one_torusT2_coe (t : ℝ) :
    persistentMultiplicity (torusHeightPersistence 1) torusT2 (t : WithTop ℝ) = 0 :=
  persistentMultiplicity_coe_of_forall_M_eq_bot birthDeathSubmoduleM_one_torusT2 t

/-- Identification $P_1^{t_2, \infty}(\mathcal{F}) \simeq_{\mathbb{Q}}
\mathrm{H}_1(S_{\le t_2}; \mathbb{Q})$. -/
noncomputable def persistentSubquotientInfOneTorusT2Equiv :
    persistentSubquotientInf (torusHeightPersistence 1) torusT2 ≃ₗ[ℚ]
      (torusHeightPersistence 1).obj torusT2 :=
  quotEquivOfForallM_eq_bot birthDeathSubmoduleM_one_torusT2

theorem persistentMultiplicity_one_torusT2_top :
    persistentMultiplicity (torusHeightPersistence 1) torusT2 ⊤ = 1 :=
  (persistentMultiplicity_top_of_forall_M_eq_bot birthDeathSubmoduleM_one_torusT2).trans
    (finrank_torusHeightPersistence_one_of_torusT2_le_lt_torusT4 le_rfl torusT2_lt_torusT4)

theorem iSup_lt_torusT4_persistentSubmodule_one : (⨆ (s' : ℝ) (hs' : s' < torusT4),
      persistentSubmodule (torusHeightPersistence 1) hs'.le) =
      persistentSubmodule (torusHeightPersistence 1) torusT2_lt_torusT4.le := by
  refine le_antisymm (iSup₂_le fun s' hs' ↦ ?_) (le_iSup₂ (f := fun (s' : ℝ) (hs' : s' < torusT4) ↦
      persistentSubmodule (torusHeightPersistence 1) hs'.le) torusT2 torusT2_lt_torusT4)
  rcases lt_or_ge s' torusT2 with hs'2 | hs'2
  · intro y hy; rw [mem_persistentSubmodule_iff] at hy; obtain ⟨α, rfl⟩ := hy
    have := subsingleton_torusHeightPersistence_succ_of_lt_torusT2 hs'2 0
    rw [Subsingleton.elim α 0, map_zero]; exact Submodule.zero_mem _
  · rw [persistentSubmodule_one_eq_range_horizLin hs'2 hs' hs'.le,
      persistentSubmodule_one_eq_range_horizLin le_rfl torusT2_lt_torusT4 torusT2_lt_torusT4.le]

theorem finrank_persistentSubmodule_one_torusT2_torusT4 : Module.finrank ℚ
      (persistentSubmodule (torusHeightPersistence 1) torusT2_lt_torusT4.le) = 1 := by
  rw [persistentSubmodule_one_eq_range_horizLin le_rfl torusT2_lt_torusT4 torusT2_lt_torusT4.le,
    LinearMap.finrank_range_of_inj (injective_horizLin torusT2_lt_torusT4.le),
    finrank_circleSingularHomology_one]

theorem birthDeathSubmoduleM_one_torusT4 {t : ℝ} (ht : torusT4 ≤ t) :
    birthDeathSubmoduleM (torusHeightPersistence 1) ht =
      persistentSubmodule (torusHeightPersistence 1) torusT2_lt_torusT4.le := by
  have := isIso_torusHeightPersistence_one_map_of_torusT4_le le_rfl ht
  have hinj : Function.Injective (((torusHeightPersistence 1).map (homOfLE ht)).hom) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have hcomap_horiz : (LinearMap.range (horizLin (torusT2_lt_torusT4.le.trans ht))).comap
        (((torusHeightPersistence 1).map (homOfLE ht)).hom) =
        LinearMap.range (horizLin torusT2_lt_torusT4.le) := by
    ext x; rw [Submodule.mem_comap, LinearMap.mem_range, LinearMap.mem_range]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, hinj ((map_horizLin torusT2_lt_torusT4.le ht a).trans ha)⟩,
      fun ⟨a, ha⟩ ↦ ⟨a, (map_horizLin torusT2_lt_torusT4.le ht a).symm.trans (congrArg _ ha)⟩⟩
  rw [persistentSubmodule_one_eq_range_horizLin le_rfl torusT2_lt_torusT4 torusT2_lt_torusT4.le]
  refine le_antisymm ?_ ?_
  · rw [birthDeathSubmoduleM_def]; refine iSup₂_le fun s' hs' ↦ ?_
    rcases lt_or_ge s' torusT2 with hs'2 | hs'2
    · intro x hx; rw [Submodule.mem_comap, mem_persistentSubmodule_iff] at hx; obtain ⟨α, hα⟩ := hx
      have := subsingleton_torusHeightPersistence_succ_of_lt_torusT2 hs'2 0
      rw [Subsingleton.elim α 0, map_zero] at hα
      rw [hinj (hα.symm.trans (map_zero _).symm)]; exact Submodule.zero_mem _
    · rw [persistentSubmodule_one_eq_range_horizLin hs'2 hs' (hs'.le.trans ht), hcomap_horiz]
  · rw [← hcomap_horiz, ← persistentSubmodule_one_eq_range_horizLin le_rfl torusT2_lt_torusT4
        (torusT2_lt_torusT4.le.trans ht), birthDeathSubmoduleM_def]
    exact le_iSup₂ (f := fun (s' : ℝ) (hs' : s' < torusT4) ↦
      (persistentSubmodule (torusHeightPersistence 1)
        (hs'.le.trans ht)).comap (((torusHeightPersistence 1).map (homOfLE ht)).hom))
      torusT2 torusT2_lt_torusT4

theorem birthDeathSubmoduleM_eq_N_one_torusT4_of_lt {t : ℝ} (ht : torusT4 < t) :
    birthDeathSubmoduleM (torusHeightPersistence 1) ht.le =
      birthDeathSubmoduleN (torusHeightPersistence 1) ht.le := by
  apply le_antisymm _ (birthDeathSubmoduleN_le_M (torusHeightPersistence 1) ht.le)
  rw [birthDeathSubmoduleM_one_torusT4 ht.le, birthDeathSubmoduleN_def]
  refine le_trans (fun x hx ↦ ?_) (le_iSup₂_of_le torusT2 torusT2_lt_torusT4 <|
    le_iSup₂_of_le torusT4 le_rfl <| le_iSup_of_le (f := fun _ : torusT4 < t ↦
        (persistentSubmodule (torusHeightPersistence 1) (torusT2_lt_torusT4.le.trans le_rfl)).comap
          (((torusHeightPersistence 1).map (homOfLE (le_refl torusT4))).hom)) ht le_rfl)
  rw [Submodule.mem_comap, show homOfLE (le_refl torusT4) = 𝟙 torusT4 from rfl,
    (torusHeightPersistence 1).map_id]; exact hx

theorem persistentMultiplicity_one_torusT4_coe_of_ne {t : ℝ} (hne : t ≠ torusT4) :
    persistentMultiplicity (torusHeightPersistence 1) torusT4 (t : WithTop ℝ) = 0 := by
  rcases lt_or_gt_of_ne hne with ht | ht
  · exact persistentMultiplicity_coe_of_lt (torusHeightPersistence 1) ht
  · exact persistentMultiplicity_eq_zero_of_M_le_N ht.le
      (birthDeathSubmoduleM_eq_N_one_torusT4_of_lt ht).le

/-- Diagonal discrepancy at $t = t_4$: $N_1^{t_4, t_4} = \bot \ne M_1^{t_4, t_4}$ and
$\mu_1^{t_4, t_4} = 1$. -/
theorem birthDeathSubmoduleN_ne_M_one_torusT4_self :
    birthDeathSubmoduleN (torusHeightPersistence 1) (le_refl torusT4) ≠
      birthDeathSubmoduleM (torusHeightPersistence 1) (le_refl torusT4) ∧
    persistentMultiplicity (torusHeightPersistence 1) torusT4 (torusT4 : WithTop ℝ) = 1 := by
  have hrank : Module.finrank ℚ
      (birthDeathSubmoduleM (torusHeightPersistence 1) (le_refl torusT4)) = 1 := by
    rw [birthDeathSubmoduleM_one_torusT4 le_rfl]
    exact finrank_persistentSubmodule_one_torusT2_torusT4
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [birthDeathSubmoduleN_self] at h
    have h0 : Module.finrank ℚ
        (⊥ : Submodule ℚ ((torusHeightPersistence 1).obj torusT4)) = 1 := h.symm ▸ hrank
    rw [finrank_bot] at h0; norm_num at h0
  · rw [persistentMultiplicity_coe_of_le (torusHeightPersistence 1) (le_refl torusT4)]
    exact ((Submodule.quotEquivOfEqBot _
      (comap_birthDeathSubmoduleN_self_eq_bot (torusHeightPersistence 1) torusT4)).finrank_eq).trans
      hrank

theorem iSup_birthDeathSubmoduleM_one_torusT4 :
    (⨆ (t : ℝ) (ht : torusT4 ≤ t), birthDeathSubmoduleM (torusHeightPersistence 1) ht) =
      persistentSubmodule (torusHeightPersistence 1) torusT2_lt_torusT4.le :=
  le_antisymm (iSup₂_le fun _ ht ↦ (birthDeathSubmoduleM_one_torusT4 ht).le)
    ((birthDeathSubmoduleM_one_torusT4 le_rfl).symm ▸
      le_iSup₂ (f := fun (t : ℝ) (ht : torusT4 ≤ t) ↦
        birthDeathSubmoduleM (torusHeightPersistence 1) ht) torusT4 le_rfl)

/-- Identification $P_1^{t_4, \infty}(\mathcal{F}) \simeq_{\mathbb{Q}}
\mathrm{H}_1(S_{\le t_4}; \mathbb{Q}) / \mathrm{H}_1^{t_2, t_4}(\mathcal{F})$. -/
noncomputable def persistentSubquotientInfOneTorusT4Equiv :
    persistentSubquotientInf (torusHeightPersistence 1) torusT4 ≃ₗ[ℚ]
      (torusHeightPersistence 1).obj torusT4 ⧸
        persistentSubmodule (torusHeightPersistence 1) torusT2_lt_torusT4.le :=
  Submodule.quotEquivOfEq _ _ iSup_birthDeathSubmoduleM_one_torusT4

theorem persistentMultiplicity_one_torusT4_top :
    persistentMultiplicity (torusHeightPersistence 1) torusT4 ⊤ = 1 := by
  rw [persistentMultiplicity_top, persistentSubquotientInfOneTorusT4Equiv.finrank_eq]
  have hadd := Submodule.finrank_quotient_add_finrank
    (persistentSubmodule (torusHeightPersistence 1) torusT2_lt_torusT4.le)
  rw [finrank_persistentSubmodule_one_torusT2_torusT4,
    finrank_torusHeightPersistence_one_of_torusT4_le_lt_torusT5 le_rfl torusT4_lt_torusT5] at hadd
  omega

@[simp] theorem birthDeathSubmoduleM_two_torusT5 {t : ℝ} (ht : torusT5 ≤ t) :
    birthDeathSubmoduleM (torusHeightPersistence 2) ht = ⊥ := by
  have := isIso_torusHeightPersistence_map_of_torusT5_le le_rfl ht 2
  exact birthDeathSubmoduleM_eq_bot_of_subsingleton_lt (torusHeightPersistence 2) ht
    (fun hs' ↦ subsingleton_torusHeightPersistence_add_two_of_lt_torusT5 hs' 0)
    ((ModuleCat.mono_iff_injective _).mp inferInstance)

theorem subsingleton_persistentSubquotient_two_torusT5 {t : ℝ} (ht : torusT5 ≤ t) :
    Subsingleton (persistentSubquotient (torusHeightPersistence 2) ht) :=
  subsingleton_persistentSubquotient_of_M_eq_bot (birthDeathSubmoduleM_two_torusT5 ht)

@[simp] theorem persistentMultiplicity_two_torusT5_coe (t : ℝ) :
    persistentMultiplicity (torusHeightPersistence 2) torusT5 (t : WithTop ℝ) = 0 :=
  persistentMultiplicity_coe_of_forall_M_eq_bot birthDeathSubmoduleM_two_torusT5 t

/-- Identification $P_2^{t_5, \infty}(\mathcal{F}) \simeq_{\mathbb{Q}}
\mathrm{H}_2(S^1 \times S^1; \mathbb{Q})$. -/
noncomputable def persistentSubquotientInfTwoTorusT5Equiv :
    persistentSubquotientInf (torusHeightPersistence 2) torusT5 ≃ₗ[ℚ]
      ((singularHomologyQ 2).obj (TopCat.of (Circle1 × Circle1))) :=
  (quotEquivOfForallM_eq_bot birthDeathSubmoduleM_two_torusT5).trans
    ((singularHomologyQ 2).mapIso (TopCat.isoOfHomeo
      ((Homeomorph.setCongr (torusSublevel_eq_univ le_rfl)).trans (Homeomorph.Set.univ _)))
    ).toLinearEquiv

theorem persistentMultiplicity_two_torusT5_top :
    persistentMultiplicity (torusHeightPersistence 2) torusT5 ⊤ = 1 :=
  (persistentMultiplicity_top_of_forall_M_eq_bot birthDeathSubmoduleM_two_torusT5).trans
    (finrank_torusHeightPersistence_two_of_torusT5_le le_rfl)

private theorem offDiagPersistentBarcode_single {M : ℝ ⥤ ModuleCat.{0} ℚ} {s₀ : ℝ}
    (hsub : ∀ {s}, s < s₀ → Subsingleton (M.obj s))
    (hc : ∀ t : ℝ, persistentMultiplicity M s₀ (t : WithTop ℝ) = 0)
    (htop0 : persistentMultiplicity M s₀ ⊤ = 1)
    (hgt : ∀ {s} (hs : s₀ < s), persistentSubmodule M hs.le = ⊤) :
    offDiagPersistentBarcode M = {(s₀, ⊤, 1)} := by
  ext ⟨s, t, m⟩; simp only [mem_offDiagPersistentBarcode_iff, mem_singleton_iff, Prod.mk.injEq]
  refine ⟨?_, fun ⟨h1, h2, h3⟩ ↦ by
    subst h1 h2 h3; exact ⟨⟨htop0.symm, zero_lt_one⟩, WithTop.coe_lt_top _⟩⟩
  rintro ⟨⟨rfl, hm⟩, hlt⟩
  rcases lt_trichotomy s s₀ with hs | rfl | hs
  · have := hsub hs; rw [persistentMultiplicity_eq_zero_of_subsingleton M s t] at hm; omega
  · induction t using WithTop.recTopCoe with
    | top => exact ⟨rfl, rfl, htop0⟩
    | coe t₀ => rw [hc t₀] at hm; omega
  · exact (not_offDiag_of_persistentSubmodule_eq_top M hs (hgt hs) hm hlt).elim

/-- Exact degree-$0$ barcode: $\mathcal{B}_0^{\mathrm{off}}(\mathcal{F}) = \{(t_0, \infty, 1)\}$. -/
theorem offDiagPersistentBarcode_torusHeightPersistence_zero :
    offDiagPersistentBarcode (torusHeightPersistence 0) = {(torusT0, ⊤, 1)} :=
  offDiagPersistentBarcode_single (fun hs ↦ subsingleton_torusHeightPersistence_of_lt_torusT0 hs 0)
    persistentMultiplicity_zero_torusT0_coe persistentMultiplicity_zero_torusT0_top
    (fun hs ↦ persistentSubmodule_torusHeightPersistence_zero_eq_top le_rfl hs.le)

/-- Exact degree-$1$ barcode:
$\mathcal{B}_1^{\mathrm{off}}(\mathcal{F}) = \{(t_2, \infty, 1), (t_4, \infty, 1)\}$. -/
theorem offDiagPersistentBarcode_torusHeightPersistence_one :
    offDiagPersistentBarcode (torusHeightPersistence 1) = {(torusT2, ⊤, 1), (torusT4, ⊤, 1)} := by
  ext ⟨s, t, m⟩
  simp only [mem_offDiagPersistentBarcode_iff, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨rfl, hm⟩, hlt⟩
    rcases lt_trichotomy s torusT2 with hs2 | rfl | hs2
    · have := subsingleton_torusHeightPersistence_succ_of_lt_torusT2 hs2 0
      rw [persistentMultiplicity_eq_zero_of_subsingleton (torusHeightPersistence 1) s t] at hm
      omega
    · induction t using WithTop.recTopCoe with
      | top => exact Or.inl ⟨rfl, rfl, persistentMultiplicity_one_torusT2_top⟩
      | coe t₀ => rw [persistentMultiplicity_one_torusT2_coe t₀] at hm; omega
    · rcases lt_trichotomy s torusT4 with hs4 | rfl | hs4
      · exact (not_offDiag_of_persistentSubmodule_eq_top (torusHeightPersistence 1) hs2
          (persistentSubmodule_torusHeightPersistence_one_eq_top_of_lt_torusT4 le_rfl hs2.le hs4)
          hm hlt).elim
      · induction t using WithTop.recTopCoe with
        | top => exact Or.inr ⟨rfl, rfl, persistentMultiplicity_one_torusT4_top⟩
        | coe t₀ =>
          rw [persistentMultiplicity_one_torusT4_coe_of_ne (WithTop.coe_lt_coe.mp hlt).ne'] at hm
          omega
      · exact (not_offDiag_of_persistentSubmodule_eq_top (torusHeightPersistence 1) hs4
          (persistentSubmodule_torusHeightPersistence_one_eq_top_of_torusT4_le le_rfl hs4.le)
          hm hlt).elim
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨⟨persistentMultiplicity_one_torusT2_top.symm, zero_lt_one⟩, WithTop.coe_lt_top _⟩
    · exact ⟨⟨persistentMultiplicity_one_torusT4_top.symm, zero_lt_one⟩, WithTop.coe_lt_top _⟩

/-- Exact degree-$2$ barcode: $\mathcal{B}_2^{\mathrm{off}}(\mathcal{F}) = \{(t_5, \infty, 1)\}$. -/
theorem offDiagPersistentBarcode_torusHeightPersistence_two :
    offDiagPersistentBarcode (torusHeightPersistence 2) = {(torusT5, ⊤, 1)} :=
  offDiagPersistentBarcode_single
    (fun hs ↦ subsingleton_torusHeightPersistence_add_two_of_lt_torusT5 hs 0)
    persistentMultiplicity_two_torusT5_coe persistentMultiplicity_two_torusT5_top
    (fun hs ↦ by
      have := isIso_torusHeightPersistence_map_of_torusT5_le le_rfl hs.le 2
      exact persistentSubmodule_eq_top_of_isIso (torusHeightPersistence 2) hs.le)

@[simp] theorem persistentBarcode_torusHeightPersistence_add_three (p : ℕ) :
    persistentBarcode (torusHeightPersistence (p + 3)) = ∅ := by
  ext ⟨s, t, m⟩; have := subsingleton_torusHeightPersistence_add_three s p
  simp [persistentMultiplicity_eq_zero_of_subsingleton (torusHeightPersistence (p + 3)) s t]

@[simp] theorem offDiagPersistentBarcode_torusHeightPersistence_add_three (p : ℕ) :
    offDiagPersistentBarcode (torusHeightPersistence (p + 3)) = ∅ := by
  ext ⟨s, t, m⟩; simp [offDiagPersistentBarcode_def]

end Papers.arxiv_2208_01450
