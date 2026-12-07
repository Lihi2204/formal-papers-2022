module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Zeuner, Anders Mörtberg, "A Univalent
   Formalization of Constructive Affine Schemes", arXiv:2212.02902,
   https://arxiv.org/abs/2212.02902, DOI: https://doi.org/10.4230/LIPIcs.TYPES.2022.14. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.LatticeSheaf
public import PaperLib.RingTheory.Spectrum.ZariskiLattice.Basic
public import PaperLib.RingTheory.Spectrum.ZariskiLattice.Universal
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.Ring.Under.Basic
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.RingTheory.Localization.Away.Basic

import Papers.arxiv_2212_02902.Localizations
import Papers.arxiv_2212_02902.ZariskiSpectrum

/-!
# Universal Algebra Presheaves, Basic Sections, and Global Sections

Formalization of the first half of Section 5 ("The structure sheaf") of *A Univalent Formalization
of Constructive Affine Schemes* (`arXiv:2212.02902`,
`structuresheaf.tex`), proving the coherent descent lemma
(`recPTtoCommAlgebra`), the universal `R`-algebra presheaf construction (`universalPShf`), the
definition of the structure presheaf on basic opens (`𝓟ᵤ`, `𝓞ᴮ`) and its right Kan extension
`𝓞` to `RingTheory.ZariskiLattice R`, and the section identifications `baseSections`
($\mathcal{O}(D(f)) \cong R_f$) and `globalSections` ($\mathcal{O}(\top) \cong R$).

In Lean 4's type theory (`Prop`-irrelevant `Nonempty` with `Classical.choice` rather than Cubical
Agda's higher-inductive propositional truncation and univalence/SIP), `recPTtoCommAlgebra` and
`universalPShf` produce canonical objects equipped with coherent unique `Under (CommRingCat.of R)`
isomorphisms to every witness `F x`, and ring/algebra paths in the source correspond to
`CommRingCat` and `Under (CommRingCat.of R)` isomorphisms.

## Main declarations

- `Papers.arxiv_2212_02902.recPTtoCommAlgebra`,
  `Papers.arxiv_2212_02902.recPTtoCommAlgebraObj`,
  `Papers.arxiv_2212_02902.recPTtoCommAlgebraIso`,
  `Papers.arxiv_2212_02902.recPTtoCommAlgebraIso_trans`: `recPTtoCommAlgebra`
  (`structuresheaf.tex`, Lemma 5).
- `Papers.arxiv_2212_02902.universalPShf`,
  `Papers.arxiv_2212_02902.universalPShf_hom_unique`,
  `Papers.arxiv_2212_02902.universalPShfObjIso`,
  `Papers.arxiv_2212_02902.universalPShf_map_eq_unique`: `universalPShf`
  (`structuresheaf.tex`, Lemma 6).
- `Papers.arxiv_2212_02902.structureBasisPresheafUnder`,
  `Papers.arxiv_2212_02902.structureBasisPresheaf`,
  `Papers.arxiv_2212_02902.structureSheaf`: $\mathcal{P}_u$, $\mathcal{O}^B$, and
  $\mathcal{O}$ on `RingTheory.ZariskiLattice R`.
- `Papers.arxiv_2212_02902.baseSections`,
  `Papers.arxiv_2212_02902.baseSectionsRingEquiv`: `baseSections`
  (`structuresheaf.tex`, Proposition 1), $\mathcal{O}(D(f)) \cong R_f$.
- `Papers.arxiv_2212_02902.globalSections`,
  `Papers.arxiv_2212_02902.globalSectionsRingEquiv`: `globalSections`
  (`structuresheaf.tex`, Corollary 1), $\mathcal{O}(\top) \cong R$.

## Source correspondence

- `structuresheaf.tex`, Section 5:
  - Lemma 5 (`recPTtoCommAlgebra`, lines 46–72).
  - Lemma 6 (`universalPShf`, lines 76–125).
  - $\mathcal{P}_u$, $\mathcal{O}^B$, $\mathcal{O}$ (lines 126–144).
  - Proposition 1 (`baseSections`, lines 146–157).
  - Corollary 1 (`globalSections`, lines 159–167).

## Formalization Notes

- In Lean 4's non-univalent classical type theory (lacking HIT propositional truncation,
  univalence/SIP, and Kraus's Prop. 2.3), Lemma 5 (`recPTtoCommAlgebra`) and Lemma 6
  (`universalPShf`) eliminate out of `Nonempty` using `Classical.choice` (`recPTtoCommAlgebraObj`)
  together with coherent canonical `Under (CommRingCat.of R)` isomorphisms
  (`recPTtoCommAlgebraIso`, `universalPShfObjIso`, `universalPShf_map_eq_unique`) and universal
  uniqueness (`recPTtoCommAlgebra`).
- Univalent equality paths between commutative rings in Proposition 1 (`baseSections`) and
  Corollary 1 (`globalSections`) are formalized as canonical `CommRingCat` isomorphisms and
  `RingEquiv` equivalences (`≃+*`).
-/

public section

universe u v w

namespace Papers.arxiv_2212_02902

open CategoryTheory CategoryTheory.Limits Opposite RingTheory

section UniversalPresheaf

variable {R : Type u} [CommRing R]

/-- Representative `R`-algebra selected from a nonempty witness family `F : X → Under R`. -/
noncomputable def recPTtoCommAlgebraObj {X : Type*}
    (F : X → Under (CommRingCat.of R)) (h : Nonempty X) :
    Under (CommRingCat.of R) :=
  F (Classical.choice h)

/-- Canonical `R`-algebra isomorphism `recPTtoCommAlgebraObj F h ≅ F x` induced by a coherent
isomorphism family `φ`. -/
noncomputable def recPTtoCommAlgebraIso {X : Type*}
    (F : X → Under (CommRingCat.of R))
    (φ : ∀ x y : X, F x ≅ F y) (h : Nonempty X) (x : X) :
    recPTtoCommAlgebraObj F h ≅ F x :=
  φ (Classical.choice h) x

/-- Coherence of `recPTtoCommAlgebraIso` under composition with `φ`. -/
lemma recPTtoCommAlgebraIso_trans {X : Type*}
    (F : X → Under (CommRingCat.of R))
    (φ : ∀ x y : X, F x ≅ F y)
    (hcoh : ∀ x y z : X, φ x z = φ x y ≪≫ φ y z)
    (h : Nonempty X) (x y : X) :
    recPTtoCommAlgebraIso F φ h y =
      recPTtoCommAlgebraIso F φ h x ≪≫ φ x y :=
  hcoh (Classical.choice h) x y

/-- `recPTtoCommAlgebra` (`structuresheaf.tex`, Lemma 5): given a family
`F : X → Under (CommRingCat.of R)` equipped with coherent isomorphisms `φ x y : F x ≅ F y`
satisfying `φ x z = φ x y ≪≫ φ y z`, there exists a descent map
`G : Nonempty X → Under (CommRingCat.of R)` equipped with coherent isomorphisms `e h x : G h ≅ F x`
satisfying `e h y = e h x ≪≫ φ x y`, uniquely determined up to unique coherent isomorphism. -/
theorem recPTtoCommAlgebra {X : Type*}
    (F : X → Under (CommRingCat.of R))
    (φ : ∀ x y : X, F x ≅ F y)
    (hcoh : ∀ x y z : X, φ x z = φ x y ≪≫ φ y z) :
    ∃ (G : Nonempty X → Under (CommRingCat.of R))
      (e : ∀ (h : Nonempty X) (x : X), G h ≅ F x),
      (∀ (h : Nonempty X) (x y : X), e h y = e h x ≪≫ φ x y) ∧
      (∀ (h : Nonempty X) (A : Under (CommRingCat.of R))
        (e' : ∀ x : X, A ≅ F x),
        (∀ x y : X, e' y = e' x ≪≫ φ x y) →
        ∃! ψ : A ≅ G h, ∀ x : X, ψ ≪≫ e h x = e' x) := by
  refine ⟨recPTtoCommAlgebraObj F, recPTtoCommAlgebraIso F φ,
    fun h x y ↦ recPTtoCommAlgebraIso_trans F φ hcoh h x y, fun h A e' he' ↦ ?_⟩
  let x₀ : X := Classical.choice h
  have hid : φ x₀ x₀ = Iso.refl (F x₀) := by
    ext1
    have h1 := congrArg Iso.hom (hcoh x₀ x₀ x₀)
    dsimp at h1
    exact (cancel_mono (φ x₀ x₀).hom).mp (by simpa using h1.symm)
  refine ⟨e' x₀, fun x ↦ (he' x₀ x).symm, fun ψ hψ ↦ ?_⟩
  have h0 := hψ x₀
  change ψ ≪≫ φ x₀ x₀ = e' x₀ at h0
  rw [hid] at h0
  exact (Iso.trans_refl ψ).symm.trans h0

/-- Helper producing the unique isomorphism `F x p ≅ F x q` from contractible `Hom_R` spaces. -/
noncomputable def uniqueIsoOfContractible {C : Type*} [Category* C]
    {x : C} {P : C → Type*} (F : (c : C) → P c → Under (CommRingCat.of R))
    (hcontr : ∀ {a b : C} (pa : P a) (qb : P b), (a ⟶ b) →
      Nonempty (Unique (F b qb ⟶ F a pa)))
    (p q : P x) : F x p ≅ F x q :=
  let u1 := Classical.choice (hcontr q p (𝟙 x))
  let u2 := Classical.choice (hcontr p q (𝟙 x))
  let hss1 : Subsingleton (F x p ⟶ F x p) := by
    obtain ⟨u⟩ := hcontr p p (𝟙 x)
    exact ⟨fun a b ↦ (u.uniq a).trans (u.uniq b).symm⟩
  let hss2 : Subsingleton (F x q ⟶ F x q) := by
    obtain ⟨u⟩ := hcontr q q (𝟙 x)
    exact ⟨fun a b ↦ (u.uniq a).trans (u.uniq b).symm⟩
  { hom := u1.default
    inv := u2.default
    hom_inv_id := @Subsingleton.elim _ hss1 _ _
    inv_hom_id := @Subsingleton.elim _ hss2 _ _ }

/-- `universalPShf` (`structuresheaf.tex`, Lemma 6): universal `R`-algebra
presheaf on the full subcategory `{ x : C // Nonempty (P x) }` induced by any family
`F : (x : C) → P x → Under (CommRingCat.of R)` with contractible morphism types along `C`. -/
noncomputable def universalPShf {C : Type*} [Category* C]
    (P : C → Type*) (F : (x : C) → P x → Under (CommRingCat.of R))
    (hcontr : ∀ {x y : C} (p : P x) (q : P y), (x ⟶ y) →
      Nonempty (Unique (F y q ⟶ F x p))) :
    (ObjectProperty.FullSubcategory (fun x : C ↦ Nonempty (P x)))ᵒᵖ ⥤
      Under (CommRingCat.of R) where
  obj x := recPTtoCommAlgebraObj (F x.unop.obj) x.unop.property
  map {x y} f :=
    (Classical.choice (hcontr (Classical.choice y.unop.property)
      (Classical.choice x.unop.property) f.unop.hom)).default
  map_id x := by
    obtain ⟨u⟩ := hcontr (Classical.choice x.unop.property) (Classical.choice x.unop.property)
      (𝟙 x.unop.obj)
    exact (u.uniq _).trans (u.uniq _).symm
  map_comp {x y z} f g := by
    obtain ⟨u⟩ := hcontr (Classical.choice z.unop.property) (Classical.choice x.unop.property)
      (g.unop.hom ≫ f.unop.hom)
    exact (u.uniq _).trans (u.uniq _).symm

/-- Every restriction hom-type between values of `universalPShf` is uniquely inhabited. -/
lemma universalPShf_hom_unique {C : Type*} [Category* C]
    (P : C → Type*) (F : (x : C) → P x → Under (CommRingCat.of R))
    (hcontr : ∀ {x y : C} (p : P x) (q : P y), (x ⟶ y) →
      Nonempty (Unique (F y q ⟶ F x p)))
    {x y : ObjectProperty.FullSubcategory (fun c : C ↦ Nonempty (P c))} (f : y ⟶ x) :
    Nonempty (Unique ((universalPShf P F hcontr).obj (op x) ⟶
      (universalPShf P F hcontr).obj (op y))) :=
  hcontr (Classical.choice y.property) (Classical.choice x.property) f.hom

/-- Canonical `R`-algebra isomorphism identifying `(universalPShf P F hcontr).obj (op ⟨x, ⟨p⟩⟩)`
with `F x p`. -/
noncomputable def universalPShfObjIso {C : Type*} [Category* C]
    (P : C → Type*) (F : (x : C) → P x → Under (CommRingCat.of R))
    (hcontr : ∀ {x y : C} (p : P x) (q : P y), (x ⟶ y) →
      Nonempty (Unique (F y q ⟶ F x p)))
    (x : C) (p : P x) :
    (universalPShf P F hcontr).obj (op ⟨x, ⟨p⟩⟩) ≅ F x p :=
  recPTtoCommAlgebraIso (F x) (uniqueIsoOfContractible F hcontr) ⟨p⟩ p

/-- Under `universalPShfObjIso`, the action of `universalPShf` on any morphism `f : x ⟶ y`
equals the unique `R`-algebra morphism `F y q ⟶ F x p`. -/
theorem universalPShf_map_eq_unique {C : Type*} [Category* C]
    (P : C → Type*) (F : (x : C) → P x → Under (CommRingCat.of R))
    (hcontr : ∀ {x y : C} (p : P x) (q : P y), (x ⟶ y) →
      Nonempty (Unique (F y q ⟶ F x p)))
    {x y : C} (p : P x) (q : P y) (f : x ⟶ y) (ψ : F y q ⟶ F x p) :
    (universalPShfObjIso P F hcontr y q).inv ≫
      (universalPShf P F hcontr).map
        (ObjectProperty.homMk (P := fun c : C ↦ Nonempty (P c))
          (X := ⟨x, ⟨p⟩⟩) (Y := ⟨y, ⟨q⟩⟩) f).op ≫
      (universalPShfObjIso P F hcontr x p).hom = ψ := by
  obtain ⟨u⟩ := hcontr p q f
  exact (u.uniq _).trans (u.uniq ψ).symm

end UniversalPresheaf

section StructureSheafDef

variable (R : Type u) [CommRing R]

private def basicOpenFiber (a : ZariskiLattice R) : Type u :=
  { f : R // ZariskiLattice.basicOpen f = a }

private noncomputable def basicOpenSubcatOpFunctor :
    (↥(ZariskiLattice.basicOpenSet R))ᵒᵖ ⥤
      (ObjectProperty.FullSubcategory
        (fun a : ZariskiLattice R ↦ Nonempty (basicOpenFiber R a)))ᵒᵖ where
  obj x := op ⟨x.unop.1,
    ⟨⟨Classical.choose (ZariskiLattice.mem_basicOpenSet_iff.mp x.unop.2),
      Classical.choose_spec (ZariskiLattice.mem_basicOpenSet_iff.mp x.unop.2)⟩⟩⟩
  map f := (ObjectProperty.homMk (homOfLE (leOfHom f.unop))).op

/-- The `R`-algebra valued presheaf `𝓟ᵤ` on `ZariskiLattice.basicOpenSet R` constructed via
`universalPShf`. -/
noncomputable def structureBasisPresheafUnder :
    (↥(ZariskiLattice.basicOpenSet R))ᵒᵖ ⥤ Under (CommRingCat.of R) :=
  basicOpenSubcatOpFunctor R ⋙
    universalPShf (basicOpenFiber R)
      (fun _ p ↦ CommRingCat.mkUnder (CommRingCat.of R) (Localization.Away p.1))
      (fun {a b} pa qb hab ↦ by
        have hle : ZariskiLattice.basicOpen pa.1 ≤ ZariskiLattice.basicOpen qb.1 := by
          rw [pa.2, qb.2]
          exact leOfHom hab
        exact basicOpen_le_iff_unique_under_hom.mp hle)

/-- The `CommRingCat`-valued presheaf `𝓞ᴮ` on `ZariskiLattice.basicOpenSet R`, obtained by
composing `structureBasisPresheafUnder R` with the forgetful functor `Under (CommRingCat.of R) ⥤
CommRingCat`. -/
@[expose] noncomputable def structureBasisPresheaf :
    (↥(ZariskiLattice.basicOpenSet R))ᵒᵖ ⥤ CommRingCat.{u} :=
  structureBasisPresheafUnder R ⋙ Under.forget (CommRingCat.of R)

/-- The structure sheaf `𝓞 : (ZariskiLattice R)ᵒᵖ ⥤ CommRingCat.{u}` defined as the pointwise
right Kan extension of `structureBasisPresheaf R` along `Order.inclusionOp`. -/
noncomputable def structureSheaf : (ZariskiLattice R)ᵒᵖ ⥤ CommRingCat.{u} :=
  Order.basisRan (ZariskiLattice.basicOpenSet R) (structureBasisPresheaf R)

lemma structureBasisPresheaf_def :
    structureBasisPresheaf R =
      structureBasisPresheafUnder R ⋙ Under.forget (CommRingCat.of R) :=
  rfl

lemma structureSheaf_def :
    structureSheaf R =
      Order.basisRan (ZariskiLattice.basicOpenSet R) (structureBasisPresheaf R) := by
  rfl

variable {R}

/-- Canonical `Under (CommRingCat.of R)` isomorphism identifying
`(structureBasisPresheafUnder R).obj (op ⟨D(f), _⟩)` with `R_f`. -/
noncomputable def structureBasisPresheafUnderIso (f : R) :
    (structureBasisPresheafUnder R).obj
        (op ⟨ZariskiLattice.basicOpen f, ZariskiLattice.basicOpen_mem_basicOpenSet f⟩) ≅
      CommRingCat.mkUnder (CommRingCat.of R) (Localization.Away f) :=
  universalPShfObjIso (basicOpenFiber R)
    (fun _ p ↦ CommRingCat.mkUnder (CommRingCat.of R) (Localization.Away p.1))
    (fun {a b} pa qb hab ↦ by
      have hle : ZariskiLattice.basicOpen pa.1 ≤ ZariskiLattice.basicOpen qb.1 := by
        rw [pa.2, qb.2]
        exact leOfHom hab
      exact basicOpen_le_iff_unique_under_hom.mp hle)
    (ZariskiLattice.basicOpen f) ⟨f, rfl⟩

/-- `baseSections` (`structuresheaf.tex`, Proposition 1): canonical isomorphism
`𝓞(D(f)) ≅ R_f` in `CommRingCat`. -/
noncomputable def baseSections (f : R) :
    (structureSheaf R).obj (op (ZariskiLattice.basicOpen f)) ≅
      CommRingCat.of (Localization.Away f) :=
  let u : ↥(ZariskiLattice.basicOpenSet R) :=
    ⟨ZariskiLattice.basicOpen f, ZariskiLattice.basicOpen_mem_basicOpenSet f⟩
  (Order.basisRanCounitIso (ZariskiLattice.basicOpenSet R)
      (structureBasisPresheaf R)).app (op u) ≪≫
    (Under.forget (CommRingCat.of R)).mapIso (structureBasisPresheafUnderIso f)

/-- Ring equivalence form of `baseSections` (`𝓞(D(f)) ≃+* R_f`). -/
noncomputable def baseSectionsRingEquiv (f : R) :
    ((structureSheaf R).obj (op (ZariskiLattice.basicOpen f))) ≃+* Localization.Away f :=
  (baseSections f).commRingCatIsoToRingEquiv

/-- `globalSections` (`structuresheaf.tex`, Corollary 1): canonical isomorphism
`𝓞(⊤) ≅ R` in `CommRingCat`. -/
noncomputable def globalSections :
    (structureSheaf R).obj (op (⊤ : ZariskiLattice R)) ≅ CommRingCat.of R :=
  (structureSheaf R).mapIso (eqToIso (congrArg op ZariskiLattice.basicOpen_one.symm)) ≪≫
    baseSections (1 : R) ≪≫
    RingEquiv.toCommRingCatIso (locAwayOfIsUnitRingEquiv (R := R) isUnit_one)

/-- Ring equivalence form of `globalSections` (`𝓞(⊤) ≃+* R`). -/
noncomputable def globalSectionsRingEquiv :
    ((structureSheaf R).obj (op (⊤ : ZariskiLattice R))) ≃+* R :=
  globalSections.commRingCatIsoToRingEquiv

end StructureSheafDef

end Papers.arxiv_2212_02902
