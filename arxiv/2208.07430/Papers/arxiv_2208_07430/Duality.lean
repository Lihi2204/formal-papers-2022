module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph McDonald, Katalin Bimbó,
   "Topological duality for orthomodular lattices", arXiv:2208.07430v2,
   https://arxiv.org/abs/2208.07430. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Opposites
public import Papers.arxiv_2208_07430.Representation

/-!
# Functorial Topological Duality for Orthomodular Lattices

This module formalizes Section 4 of Joseph McDonald and Katalin Bimbó, *"Topological duality for
orthomodular lattices"* (`arXiv:2208.07430v2`), under standard Lean axioms.

Building on the topological representation and algebraic realization theorems of Section 3, we
define orthomodular lattice homomorphisms and the concrete category $\mathbb{OML}$ (`OMLCat`),
continuous weak $p$-morphisms and the concrete category $\mathbb{OMS}$ (`OMSCat`), the contravariant
filter-spectrum functor $\mathscr{S}_F$ (`spectrumMap`, `spectrumFunctorOp`, `spectrumFunctorToOp`),
and the contravariant clopen $\perp$-stable subset functor $\mathscr{A}_F$ (`algebraMap`,
`algebraFunctorToOp`, `algebraFunctorOp`). We then prove the naturality identities
$h(\phi(a)) = \mathscr{A}_1(\mathscr{S}_1(\phi))(h(a))$ and
$f(\psi(x)) = \mathscr{S}_1(\mathscr{A}_1(\psi))(f(x))$, establish the contravariant bijections on
hom-sets, and assemble the categorical dual equivalences $\mathbb{OML}^{\mathrm{op}} \simeq
\mathbb{OMS}$ and $\mathbb{OMS}^{\mathrm{op}} \simeq \mathbb{OML}$.

## Main declarations

- `Papers.arxiv_2208_07430.IsOMLHom`, `Papers.arxiv_2208_07430.OMLHom`,
  `Papers.arxiv_2208_07430.omlHomOfReduced`, `Papers.arxiv_2208_07430.OMLIso`,
  `Papers.arxiv_2208_07430.repOMLHom`, `Papers.arxiv_2208_07430.repOMLIso`,
  `Papers.arxiv_2208_07430.OMLCat`: orthomodular lattice homomorphisms (`OrtholatticeHom`) and
  isomorphisms (`OrtholatticeEquiv`), Definition 4.1's reduced-signature constructor
  $\langle \cdot, -, 0 \rangle$, canonical representation isomorphism, and bundled category
  $\mathbb{OML}$.
- `Papers.arxiv_2208_07430.IsWeakPMorphism`, `Papers.arxiv_2208_07430.WeakPMorphism`,
  `Papers.arxiv_2208_07430.IsStrongPMorphism`,
  `Papers.arxiv_2208_07430.OMSRelHomeomorph.toWeakPMorphism`,
  `Papers.arxiv_2208_07430.realizationWeakPMorphism`, `Papers.arxiv_2208_07430.OMSCat`:
  continuous weak $p$-morphisms between orthomodular spaces, relation to modal $B$-frame
  $p$-morphisms on proper states, and bundled category $\mathbb{OMS}$.
- `Papers.arxiv_2208_07430.FilterSpectrum.comap`, `Papers.arxiv_2208_07430.FilterSpectrum.map`,
  `Papers.arxiv_2208_07430.spectrumMap`, `Papers.arxiv_2208_07430.spectrumFunctorOp`,
  `Papers.arxiv_2208_07430.spectrumFunctorToOp`: contravariant filter-spectrum functor
  $\mathscr{S}_F$ on morphisms and categories.
- `Papers.arxiv_2208_07430.ClopenOrthoStable.comap`, `Papers.arxiv_2208_07430.algebraMap`,
  `Papers.arxiv_2208_07430.algebraFunctorToOp`, `Papers.arxiv_2208_07430.algebraFunctorOp`:
  contravariant clopen $\perp$-stable preimage functor $\mathscr{A}_F$ on morphisms and categories.
- `Papers.arxiv_2208_07430.repClopen_naturality`,
  `Papers.arxiv_2208_07430.realizationMap_naturality`,
  `Papers.arxiv_2208_07430.omlHomEquivWeakPMorphism`,
  `Papers.arxiv_2208_07430.weakPMorphismEquivOMLHom`,
  `Papers.arxiv_2208_07430.omlOpEquivOMS`, `Papers.arxiv_2208_07430.omsOpEquivOML`: naturality
  squares, hom-set bijections, and functorial dual equivalences between $\mathbb{OML}$ and
  $\mathbb{OMS}$.

## Source correspondence

- Definition 4.1: `IsOMLHom`, `OMLHom` (`OrtholatticeHom`), `omlHomOfReduced`,
  `isOMLHom_iff_exists_omlHom`, `omlHom_isOMLHom`, `omlHom_map_sasakiProj`,
  `omlHom_map_sasakiHook`, `OMLIso` (`OrtholatticeEquiv`), `omlIso_isOrthomodularIso`,
  `repOMLHom`, `repOMLIso`, `OMLCat`.
- Definition 4.2 & modal $B$-frame remark: `IsWeakPMorphism`,
  `WeakPMorphism`, `WeakPMorphism.map_top`, `WeakPMorphism.preimage_singleton_top`,
  `WeakPMorphism.preimage_orthoCompl`, `WeakPMorphism.monotone`,
  `not_ortho_refl_on_ne_top`, `not_ortho_symm`, `IsStrongPMorphism`,
  `OMSRelHomeomorph.toWeakPMorphism`, `OMSCat`.
- Lemma 4.3: `FilterSpectrum.comap`,
  `FilterSpectrum.continuous_comap`, `FilterSpectrum.not_ortho_comap`,
  `FilterSpectrum.map`, `FilterSpectrum.exists_not_ortho_le_comap`, `spectrumMap`,
  `spectrumMap_id`, `spectrumMap_comp`, `spectrumFunctorOp`, `spectrumFunctorToOp`.
- Lemma 4.4:
  `WeakPMorphism.isClopenOrthoStable_preimage`, `ClopenOrthoStable.comap`, `algebraMap`,
  `algebraMap_id`, `algebraMap_comp`, `algebraFunctorToOp`, `algebraFunctorOp`.
- Theorem 4.5 & commutative diagrams: `repClopen_naturality`,
  `repOMLHom_naturality`, `realizationMap_naturality`, `realizationWeakPMorphism_naturality`,
  `omlHomEquivWeakPMorphism`, `spectrumMap_bijective`, `weakPMorphismEquivOMLHom`,
  `algebraMap_bijective`, `omlOpEquivOMS`, `omsOpEquivOML`.
-/

public section

namespace Papers.arxiv_2208_07430

universe u

open CategoryTheory
open scoped Papers.arxiv_2208_07430

/-! ### Orthomodular lattice homomorphisms, isomorphisms, and the category $\mathbb{OML}$ -/

/-- Predicate characterizing an orthomodular lattice homomorphism $\phi \colon \mathfrak{A} \to
\mathfrak{A}'$ preserving binary meets, orthocomplements, and the least element. -/
@[expose] def IsOMLHom {A B : Type*} [ComplOrthomodularLattice A] [ComplOrthomodularLattice B]
    (f : A → B) : Prop :=
  (∀ a b : A, f (a ⊓ b) = f a ⊓ f b) ∧ (∀ a : A, f aᶜ = (f a)ᶜ) ∧ f ⊥ = ⊥
/-- Definitional unfolding of `IsOMLHom`. -/
lemma isOMLHom_def {A B : Type*} [ComplOrthomodularLattice A] [ComplOrthomodularLattice B]
    (f : A → B) :
    IsOMLHom f = ((∀ a b : A, f (a ⊓ b) = f a ⊓ f b) ∧ (∀ a : A, f aᶜ = (f a)ᶜ) ∧ f ⊥ = ⊥) := rfl
/-- Equivalence unpacking `IsOMLHom f`. -/
@[grind =] lemma isOMLHom_iff {A B : Type*} [ComplOrthomodularLattice A]
    [ComplOrthomodularLattice B] {f : A → B} :
    IsOMLHom f ↔ (∀ a b : A, f (a ⊓ b) = f a ⊓ f b) ∧ (∀ a : A, f aᶜ = (f a)ᶜ) ∧ f ⊥ = ⊥ :=
  Iff.rfl

/-- An orthomodular lattice isomorphism is equivalently a bijective orthomodular lattice
homomorphism. -/
theorem isOrthomodularIso_iff_bijective_and_isOMLHom {A B : Type*} [ComplOrthomodularLattice A]
    [ComplOrthomodularLattice B] {f : A → B} :
    IsOrthomodularIso f ↔ Function.Bijective f ∧ IsOMLHom f := isOrthomodularIso_iff

/-- Bundled homomorphism $\phi \colon \mathfrak{A} \to \mathfrak{A}'$ between orthomodular lattices
(canonical alias for `OrtholatticeHom A B`). -/
abbrev OMLHom (A B : Type*) [ComplOrthomodularLattice A] [ComplOrthomodularLattice B] : Type _ :=
  OrtholatticeHom A B

/-- Bundled isomorphism between orthomodular lattices (canonical alias for
`OrtholatticeEquiv A B`). -/
abbrev OMLIso (A B : Type*) [ComplOrthomodularLattice A] [ComplOrthomodularLattice B] : Type _ :=
  OrtholatticeEquiv A B

/-- Construct an `OMLHom` from Definition 4.1's reduced signature $\langle \cdot, -, 0 \rangle$
preserving binary meets, orthocomplementation, and the least element. -/
@[expose] def omlHomOfReduced {A B : Type*}
    [ComplOrthomodularLattice A] [ComplOrthomodularLattice B]
    (f : A → B) (hinf : ∀ a b : A, f (a ⊓ b) = f a ⊓ f b)
    (hcompl : ∀ a : A, f aᶜ = (f a)ᶜ) (hbot : f ⊥ = ⊥) : OMLHom A B :=
  OrtholatticeHom.ofMapInfSupCompl f
    (by rw [top_eq_compl_bot_of_ortholattice, hcompl, hbot, Ortholattice.compl_bot])
    hbot hcompl
    (fun a b ↦ by
      rw [sup_eq_compl_inf_compl_of_ortholattice a b, hcompl, hinf, hcompl, hcompl,
        ← sup_eq_compl_inf_compl_of_ortholattice])
    hinf

/-- Evaluation of `omlHomOfReduced` on an element reduces to `f a`. -/
@[simp, grind =] lemma omlHomOfReduced_apply {A B : Type*} [ComplOrthomodularLattice A]
    [ComplOrthomodularLattice B] (f : A → B) (hinf : ∀ a b : A, f (a ⊓ b) = f a ⊓ f b)
    (hcompl : ∀ a : A, f aᶜ = (f a)ᶜ) (hbot : f ⊥ = ⊥) (a : A) :
    omlHomOfReduced f hinf hcompl hbot a = f a := rfl

/-- A function `f : A → B` satisfies `IsOMLHom` if and only if it is the underlying map of a
bundled `OMLHom A B`. -/
theorem isOMLHom_iff_exists_omlHom {A B : Type*} [ComplOrthomodularLattice A]
    [ComplOrthomodularLattice B] {f : A → B} :
    IsOMLHom f ↔ ∃ φ : OMLHom A B, (φ : A → B) = f :=
  ⟨fun ⟨hinf, hcompl, hbot⟩ ↦ ⟨omlHomOfReduced f hinf hcompl hbot, rfl⟩,
   fun ⟨φ, hφ⟩ ↦ hφ ▸ ⟨map_inf φ, φ.map_compl, map_bot φ⟩⟩

/-- Every `OMLHom` satisfies `IsOMLHom`. -/
theorem omlHom_isOMLHom {A B : Type*} [ComplOrthomodularLattice A]
    [ComplOrthomodularLattice B] (φ : OMLHom A B) : IsOMLHom φ :=
  ⟨map_inf φ, φ.map_compl, map_bot φ⟩

/-- Every `OMLHom` preserves Sasaki projections. -/
theorem omlHom_map_sasakiProj {A B : Type*} [ComplOrthomodularLattice A]
    [ComplOrthomodularLattice B] (φ : OMLHom A B) (a b : A) :
    φ (Ortholattice.sasakiProj a b) = Ortholattice.sasakiProj (φ a) (φ b) := by
  rw [Ortholattice.sasakiProj_def, Ortholattice.sasakiProj_def, map_inf, map_sup, φ.map_compl]

/-- Every `OMLHom` preserves Sasaki hooks. -/
theorem omlHom_map_sasakiHook {A B : Type*} [ComplOrthomodularLattice A]
    [ComplOrthomodularLattice B] (φ : OMLHom A B) (a b : A) :
    φ (Ortholattice.sasakiHook a b) = Ortholattice.sasakiHook (φ a) (φ b) := by
  rw [Ortholattice.sasakiHook_def, Ortholattice.sasakiHook_def, map_sup, φ.map_compl, map_inf]

/-- Every `OMLIso` satisfies `IsOrthomodularIso`. -/
theorem omlIso_isOrthomodularIso {A B : Type*} [ComplOrthomodularLattice A]
    [ComplOrthomodularLattice B] (e : OMLIso A B) : IsOrthomodularIso e :=
  isOrthomodularIso_iff.mpr ⟨EquivLike.bijective e, map_inf e, e.map_compl, map_bot e⟩

/-- Composition of `e.symm.toOrtholatticeHom` with `e.toOrtholatticeHom` is the identity
homomorphism. -/
@[simp] theorem omlIso_symm_toOMLHom_comp {A B : Type*} [ComplOrthomodularLattice A]
    [ComplOrthomodularLattice B] (e : OMLIso A B) :
    e.symm.toOrtholatticeHom.comp e.toOrtholatticeHom = OrtholatticeHom.id A :=
  OrtholatticeHom.ext e.symm_apply_apply

/-- Composition of `e.toOrtholatticeHom` with `e.symm.toOrtholatticeHom` is the identity
homomorphism. -/
@[simp] theorem omlIso_toOMLHom_comp_symm {A B : Type*} [ComplOrthomodularLattice A]
    [ComplOrthomodularLattice B] (e : OMLIso A B) :
    e.toOrtholatticeHom.comp e.symm.toOrtholatticeHom = OrtholatticeHom.id B :=
  OrtholatticeHom.ext e.apply_symm_apply

/-- Canonical topological representation homomorphism $h \colon \mathfrak{A} \to
\mathscr{A}_0(\mathscr{S}_0(\mathfrak{A}))$ bundled as an `OMLHom`. -/
@[expose] def repOMLHom (A : Type*) [ComplOrthomodularLattice A] :
    OMLHom A (ClopenOrthoStable (FilterSpectrum A)) :=
  omlHomOfReduced repClopen repClopen_inf repClopen_compl repClopen_bot
/-- Definitional unfolding of `repOMLHom` to `repClopen`. -/
lemma repOMLHom_def (A : Type*) [ComplOrthomodularLattice A] :
    (repOMLHom A : A → ClopenOrthoStable (FilterSpectrum A)) = repClopen := rfl
/-- Evaluation of `repOMLHom A` at `a` equals `repClopen a`. -/
@[simp, grind =] lemma repOMLHom_apply {A : Type*} [ComplOrthomodularLattice A] (a : A) :
    repOMLHom A a = repClopen a := rfl

/-- Canonical topological representation isomorphism $h \colon \mathfrak{A} \xrightarrow{\sim}
\mathscr{A}_0(\mathscr{S}_0(\mathfrak{A}))$ bundled as an `OMLIso`. -/
@[expose] noncomputable def repOMLIso (A : Type*) [ComplOrthomodularLattice A] :
    OMLIso A (ClopenOrthoStable (FilterSpectrum A)) where
  toRelIso := repOrderIso A
  map_compl' := repOrderIso_compl
/-- Evaluation of `repOMLIso A` at `a` equals `repClopen a`. -/
@[simp, grind =] lemma repOMLIso_apply {A : Type*} [ComplOrthomodularLattice A] (a : A) :
    repOMLIso A a = repClopen a := rfl
/-- Underlying `OrtholatticeHom` of `repOMLIso A` equals `repOMLHom A`. -/
@[simp] theorem repOMLIso_toOrtholatticeHom (A : Type*) [ComplOrthomodularLattice A] :
    (repOMLIso A).toOrtholatticeHom = repOMLHom A :=
  OrtholatticeHom.ext fun _ ↦ rfl
/-- Evaluation of `(repOMLIso A).symm` on `repClopen a` recovers `a`. -/
@[simp] theorem repOMLIso_symm_repClopen {A : Type*} [ComplOrthomodularLattice A] (a : A) :
    (repOMLIso A).symm (repClopen a) = a := (repOMLIso A).symm_apply_apply a
/-- Applying `repClopen` to `(repOMLIso A).symm U` recovers `U`. -/
@[simp] theorem repClopen_repOMLIso_symm {A : Type*} [ComplOrthomodularLattice A]
    (U : ClopenOrthoStable (FilterSpectrum A)) :
    repClopen ((repOMLIso A).symm U) = U := (repOMLIso A).apply_symm_apply U

/-- Bundled category $\mathbb{OML}$ (`OMLCat.{u}`) of orthomodular lattices and orthomodular
lattice homomorphisms. -/
structure OMLCat where
  /-- The underlying orthomodular lattice carrier. -/
  carrier : Type u
  /-- Orthomodular lattice structure on `carrier`. -/
  [instComplOrthomodularLattice : ComplOrthomodularLattice carrier]

attribute [scoped instance] OMLCat.instComplOrthomodularLattice

namespace OMLCat

/-- Coercion from an object of `OMLCat.{u}` to its underlying carrier type. -/
instance instCoeSort : CoeSort OMLCat.{u} (Type u) := ⟨OMLCat.carrier⟩
attribute [coe] OMLCat.carrier

/-- Bundle a type equipped with `ComplOrthomodularLattice` as an object of `OMLCat.{u}`. -/
abbrev of (A : Type u) [ComplOrthomodularLattice A] : OMLCat.{u} := ⟨A⟩
/-- Coercion of `OMLCat.of A` to `Type u` is `A`. -/
theorem coe_of (A : Type u) [ComplOrthomodularLattice A] : (of A : Type u) = A := rfl

/-- Bundled morphisms in `OMLCat.{u}`. -/
@[ext] structure Hom (A B : OMLCat.{u}) where
  /-- The underlying `OMLHom`. -/
  hom' : OMLHom A B

/-- Category structure on `OMLCat.{u}` with orthomodular lattice homomorphisms as morphisms. -/
instance instCategory : Category OMLCat.{u} where
  Hom A B := Hom A B; id A := ⟨OrtholatticeHom.id A⟩; comp f g := ⟨g.hom'.comp f.hom'⟩
/-- Concrete category structure on `OMLCat.{u}` over `OMLHom`. -/
instance instConcreteCategory : ConcreteCategory OMLCat.{u} (OMLHom · ·) where
  hom := Hom.hom'; ofHom := Hom.mk

/-- Extract the underlying `OMLHom` from a morphism in `OMLCat.{u}`. -/
abbrev Hom.hom {A B : OMLCat.{u}} (f : Hom A B) : OMLHom A B :=
  ConcreteCategory.hom (C := OMLCat.{u}) f
/-- Bundle an `OMLHom` as a morphism in `OMLCat.{u}`. -/
abbrev ofHom {A B : Type u} [ComplOrthomodularLattice A] [ComplOrthomodularLattice B]
    (φ : OMLHom A B) : of A ⟶ of B := ConcreteCategory.ofHom (C := OMLCat.{u}) φ
/-- Underlying `OMLHom` of `OMLCat.ofHom φ` is `φ`. -/
@[simp] lemma hom_ofHom {A B : Type u} [ComplOrthomodularLattice A] [ComplOrthomodularLattice B]
    (φ : OMLHom A B) : (ofHom φ).hom = φ := rfl
/-- Evaluation of `OMLCat.ofHom φ` on `a` is `φ a`. -/
@[simp, grind =] lemma ofHom_apply {A B : Type u} [ComplOrthomodularLattice A]
    [ComplOrthomodularLattice B] (φ : OMLHom A B) (a : A) : (ofHom φ) a = φ a := rfl
/-- Pointwise extensionality of morphisms in `OMLCat.{u}`. -/
@[ext] lemma ext {A B : OMLCat.{u}} {f g : A ⟶ B} (w : ∀ a : A, f a = g a) : f = g :=
  ConcreteCategory.hom_ext _ _ w
/-- Morphism extensionality via `Hom.hom`. -/
@[ext] lemma hom_ext {A B : OMLCat.{u}} {f g : A ⟶ B} (hf : f.hom = g.hom) : f = g := Hom.ext hf
/-- Underlying `OMLHom` of the categorical identity morphism. -/
@[simp] lemma hom_id {A : OMLCat.{u}} : (𝟙 A : A ⟶ A).hom = OrtholatticeHom.id A := rfl
/-- Underlying `OMLHom` of categorical composition. -/
@[simp] lemma hom_comp {A B C : OMLCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
/-- Roundtrip identity `ofHom f.hom = f`. -/
@[simp] lemma ofHom_hom {A B : OMLCat.{u}} (f : A ⟶ B) : ofHom f.hom = f := rfl
/-- Default one-element orthomodular lattice inhabiting `OMLCat.{u}`. -/
instance instInhabited : Inhabited OMLCat.{u} := ⟨of PUnit⟩

/-- Construct a categorical isomorphism in `OMLCat.{u}` from a bundled `OMLIso`. -/
@[expose] def Iso.mk {A B : OMLCat.{u}} (e : OMLIso A B) : A ≅ B where
  hom := ofHom e.toOrtholatticeHom; inv := ofHom e.symm.toOrtholatticeHom
  hom_inv_id := ext e.symm_apply_apply; inv_hom_id := ext e.apply_symm_apply
/-- Forward morphism of `OMLCat.Iso.mk e`. -/
@[simp] lemma Iso.mk_hom {A B : OMLCat.{u}} (e : OMLIso A B) :
    (Iso.mk e).hom = ofHom e.toOrtholatticeHom := rfl
/-- Inverse morphism of `OMLCat.Iso.mk e`. -/
@[simp] lemma Iso.mk_inv {A B : OMLCat.{u}} (e : OMLIso A B) :
    (Iso.mk e).inv = ofHom e.symm.toOrtholatticeHom := rfl

/-- Extract a bundled `OMLIso` from any categorical isomorphism in `OMLCat.{u}`. -/
noncomputable def Iso.toOMLIso {A B : OMLCat.{u}} (e : A ≅ B) : OMLIso A B :=
  OrtholatticeEquiv.ofBijective e.hom.hom
    ⟨fun a₁ a₂ h ↦ by
      have h' : Hom.hom (e.hom ≫ e.inv) a₁ = Hom.hom (e.hom ≫ e.inv) a₂ := congrArg e.inv.hom h
      rw [e.hom_inv_id] at h'; exact h',
     fun b ↦ ⟨e.inv.hom b, by change Hom.hom (e.inv ≫ e.hom) b = b; rw [e.inv_hom_id]; rfl⟩⟩
/-- Pointwise evaluation of `OMLCat.Iso.toOMLIso`. -/
@[simp, grind =] lemma Iso.toOMLIso_apply {A B : OMLCat.{u}} (e : A ≅ B) (a : A) :
    Iso.toOMLIso e a = e.hom a := by rfl

end OMLCat

/-! ### Continuous weak $p$-morphisms and the category $\mathbb{OMS}$ -/

/-- Predicate characterizing a continuous weak $p$-morphism $\psi \colon \mathcal{X} \to
\mathcal{X}'$ between orthomodular spaces. -/
@[expose] def IsWeakPMorphism {X Y : Type*} [TopologicalSpace X] [OrthomodularSpace X]
    [TopologicalSpace Y] [OrthomodularSpace Y] (ψ : X → Y) : Prop :=
  Continuous ψ ∧
    (∀ ⦃x y : X⦄, ¬ OrthomodularFrame.ortho x y → ¬ OrthomodularFrame.ortho (ψ x) (ψ y)) ∧
    (∀ ⦃z' : Y⦄ ⦃y : X⦄, ¬ OrthomodularFrame.ortho z' (ψ y) →
      ∃ x : X, ¬ OrthomodularFrame.ortho x y ∧ z' ≤ ψ x)
/-- Definitional unfolding of `IsWeakPMorphism`. -/
lemma isWeakPMorphism_def {X Y : Type*} [TopologicalSpace X] [OrthomodularSpace X]
    [TopologicalSpace Y] [OrthomodularSpace Y] (ψ : X → Y) :
    IsWeakPMorphism ψ =
      (Continuous ψ ∧
        (∀ ⦃x y : X⦄, ¬ OrthomodularFrame.ortho x y → ¬ OrthomodularFrame.ortho (ψ x) (ψ y)) ∧
        (∀ ⦃z' : Y⦄ ⦃y : X⦄, ¬ OrthomodularFrame.ortho z' (ψ y) →
          ∃ x : X, ¬ OrthomodularFrame.ortho x y ∧ z' ≤ ψ x)) := rfl
/-- Equivalence unpacking `IsWeakPMorphism ψ`. -/
@[grind =] lemma isWeakPMorphism_iff {X Y : Type*} [TopologicalSpace X] [OrthomodularSpace X]
    [TopologicalSpace Y] [OrthomodularSpace Y] {ψ : X → Y} :
    IsWeakPMorphism ψ ↔
      Continuous ψ ∧
        (∀ ⦃x y : X⦄, ¬ OrthomodularFrame.ortho x y → ¬ OrthomodularFrame.ortho (ψ x) (ψ y)) ∧
        (∀ ⦃z' : Y⦄ ⦃y : X⦄, ¬ OrthomodularFrame.ortho z' (ψ y) →
          ∃ x : X, ¬ OrthomodularFrame.ortho x y ∧ z' ≤ ψ x) := Iff.rfl

/-- Bundled continuous weak $p$-morphism $\psi \colon \mathcal{X} \to \mathcal{X}'$ between
orthomodular spaces. -/
structure WeakPMorphism (X Y : Type*) [TopologicalSpace X] [OrthomodularSpace X]
    [TopologicalSpace Y] [OrthomodularSpace Y] where
  /-- The underlying function between orthomodular spaces. -/
  toFun : X → Y
  /-- Continuity with respect to the orthomodular space topologies. -/
  continuous_toFun : Continuous toFun
  /-- Forward condition: $x \not\perp_X y \Rightarrow \psi(x) \not\perp_Y \psi(y)$. -/
  not_ortho_map' :
    ∀ ⦃x y : X⦄, ¬ OrthomodularFrame.ortho x y → ¬ OrthomodularFrame.ortho (toFun x) (toFun y)
  /-- Weak back-condition:
  $z' \not\perp_Y \psi(y) \Rightarrow \exists x (x \not\perp_X y \wedge z' \preceq_Y \psi(x))$. -/
  exists_not_ortho_le_map' :
    ∀ ⦃z' : Y⦄ ⦃y : X⦄, ¬ OrthomodularFrame.ortho z' (toFun y) →
      ∃ x : X, ¬ OrthomodularFrame.ortho x y ∧ z' ≤ toFun x

namespace WeakPMorphism

section Basic

variable {X Y Z W : Type*} [TopologicalSpace X] [OrthomodularSpace X]
  [TopologicalSpace Y] [OrthomodularSpace Y] [TopologicalSpace Z] [OrthomodularSpace Z]
  [TopologicalSpace W] [OrthomodularSpace W]

/-- `FunLike` coercion of a `WeakPMorphism` to its underlying continuous map. -/
instance instFunLike : FunLike (WeakPMorphism X Y) X Y where
  coe := toFun
  coe_injective | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, h => by cases h; rfl

/-- Pointwise extensionality for continuous weak $p$-morphisms. -/
@[ext] theorem ext {ψ₁ ψ₂ : WeakPMorphism X Y} (h : ∀ x : X, ψ₁ x = ψ₂ x) : ψ₁ = ψ₂ :=
  DFunLike.ext ψ₁ ψ₂ h
/-- Evaluation of `WeakPMorphism.mk` at `x` reduces to `f x`. -/
@[simp, grind =] lemma mk_apply (f : X → Y) (hc : Continuous f)
    (hfwd : ∀ ⦃x y : X⦄, ¬ OrthomodularFrame.ortho x y → ¬ OrthomodularFrame.ortho (f x) (f y))
    (hback : ∀ ⦃z' : Y⦄ ⦃y : X⦄, ¬ OrthomodularFrame.ortho z' (f y) →
      ∃ x : X, ¬ OrthomodularFrame.ortho x y ∧ z' ≤ f x) (x : X) :
    (⟨f, hc, hfwd, hback⟩ : WeakPMorphism X Y) x = f x := rfl
/-- Every `WeakPMorphism` is continuous. -/
theorem continuous (ψ : WeakPMorphism X Y) : Continuous ψ := ψ.continuous_toFun
/-- Forward preservation of non-orthogonality under `ψ`. -/
theorem not_ortho_map (ψ : WeakPMorphism X Y) {x y : X} (h : ¬ OrthomodularFrame.ortho x y) :
    ¬ OrthomodularFrame.ortho (ψ x) (ψ y) := ψ.not_ortho_map' h
/-- Contrapositive of forward preservation: orthogonality of images implies orthogonality in the
domain. -/
theorem ortho_of_ortho_map (ψ : WeakPMorphism X Y) {x y : X}
    (h : OrthomodularFrame.ortho (ψ x) (ψ y)) : OrthomodularFrame.ortho x y := by
  by_contra hn; exact ψ.not_ortho_map hn h
/-- Weak back-condition of `ψ` for non-orthogonality. -/
theorem exists_not_ortho_le_map (ψ : WeakPMorphism X Y) {z' : Y} {y : X}
    (h : ¬ OrthomodularFrame.ortho z' (ψ y)) :
    ∃ x : X, ¬ OrthomodularFrame.ortho x y ∧ z' ≤ ψ x := ψ.exists_not_ortho_le_map' h
/-- Every `WeakPMorphism` satisfies `IsWeakPMorphism`. -/
theorem isWeakPMorphism (ψ : WeakPMorphism X Y) : IsWeakPMorphism ψ :=
  ⟨ψ.continuous, ψ.not_ortho_map', ψ.exists_not_ortho_le_map'⟩

/-- Construct a `WeakPMorphism` from a map satisfying `IsWeakPMorphism`. -/
@[expose] def ofIsWeakPMorphism (f : X → Y) (hf : IsWeakPMorphism f) : WeakPMorphism X Y :=
  ⟨f, hf.1, hf.2.1, hf.2.2⟩
/-- Evaluation of `WeakPMorphism.ofIsWeakPMorphism` reduces to `f x`. -/
@[simp, grind =] lemma ofIsWeakPMorphism_apply (f : X → Y) (hf : IsWeakPMorphism f) (x : X) :
    ofIsWeakPMorphism f hf x = f x := rfl

/-- Every continuous weak $p$-morphism maps the top state `⊤` to `⊤`. -/
@[simp] theorem map_top (ψ : WeakPMorphism X Y) : ψ ⊤ = ⊤ := by
  by_contra hne
  rcases OrthomodularFrame.exists_not_ortho_of_ne_top hne with ⟨z', hz'⟩
  have hz'' : ¬ OrthomodularFrame.ortho z' (ψ ⊤) := fun h ↦ hz' (OrthomodularFrame.ortho_symm h)
  rcases ψ.exists_not_ortho_le_map hz'' with ⟨x, hxtop, _⟩
  exact hxtop (OrthomodularFrame.ortho_top x)

/-- A continuous weak $p$-morphism reflects `⊤`: `ψ x = ⊤ ↔ x = ⊤`. -/
@[simp] theorem map_eq_top_iff (ψ : WeakPMorphism X Y) {x : X} : ψ x = ⊤ ↔ x = ⊤ := by
  refine ⟨fun htop ↦ ?_, fun hx ↦ hx ▸ ψ.map_top⟩
  by_contra hne
  rcases OrthomodularFrame.exists_not_ortho_of_ne_top hne with ⟨z, hxz⟩
  have hmap := ψ.not_ortho_map hxz
  rw [htop] at hmap
  exact hmap (OrthomodularFrame.top_ortho (ψ z))

/-- Every continuous weak $p$-morphism preserves properness (`ψ x ≠ ⊤ ↔ x ≠ ⊤`). -/
theorem map_ne_top_iff (ψ : WeakPMorphism X Y) {x : X} : ψ x ≠ ⊤ ↔ x ≠ ⊤ := ψ.map_eq_top_iff.not

/-- Preimage of `{⊤}` under any continuous weak $p$-morphism equals `{⊤}`:
$\psi^{-1}[\{\omega'\}] = \{\omega\}$. -/
@[simp] theorem preimage_singleton_top (ψ : WeakPMorphism X Y) :
    ψ ⁻¹' ({⊤} : Set Y) = {⊤} := by
  ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, ψ.map_eq_top_iff]

/-- For every subset `U : Set Y`, `ψ ⁻¹' orthoCompl U ⊆ orthoCompl (ψ ⁻¹' U)`. -/
theorem preimage_orthoCompl_subset (ψ : WeakPMorphism X Y) (U : Set Y) :
    ψ ⁻¹' orthoCompl U ⊆ orthoCompl (ψ ⁻¹' U) :=
  fun _ hx _ hy ↦ ψ.ortho_of_ortho_map (mem_orthoCompl_iff.mp hx _ hy)

/-- For every upper set `U : Set Y`, preimage under `ψ` commutes with orthogonal complementation:
$\psi^{-1}[U^\perp] = \psi^{-1}[U]^\perp$. -/
theorem preimage_orthoCompl (ψ : WeakPMorphism X Y) {U : Set Y} (hU : IsUpperSet U) :
    ψ ⁻¹' orthoCompl U = orthoCompl (ψ ⁻¹' U) := by
  refine Set.Subset.antisymm (ψ.preimage_orthoCompl_subset U) fun x hx ↦ ?_
  rw [Set.mem_preimage, mem_orthoCompl_iff]
  intro y' hy'
  by_contra hno
  have hno' : ¬ OrthomodularFrame.ortho y' (ψ x) := fun h ↦ hno (OrthomodularFrame.ortho_symm h)
  rcases ψ.exists_not_ortho_le_map hno' with ⟨z, hzx, hy'z⟩
  exact hzx (OrthomodularFrame.ortho_symm (mem_orthoCompl_iff.mp hx z (hU hy'z hy')))

/-- Preimage of any `⊥`-stable subset under a continuous weak $p$-morphism is `⊥`-stable. -/
theorem isOrthoStable_preimage (ψ : WeakPMorphism X Y) {U : Set Y} (hU : IsOrthoStable U) :
    IsOrthoStable (ψ ⁻¹' U) := by
  rw [isOrthoStable_iff, ← ψ.preimage_orthoCompl (isUpperSet_of_isOrthoStable hU),
    ← ψ.preimage_orthoCompl (isUpperSet_orthoCompl U), ← isOrthoStable_iff.mp hU]

/-- Preimage of any clopen `⊥`-stable subset under a continuous weak $p$-morphism is clopen and
`⊥`-stable. -/
theorem isClopenOrthoStable_preimage (ψ : WeakPMorphism X Y) {U : Set Y}
    (hU : IsClopenOrthoStable U) : IsClopenOrthoStable (ψ ⁻¹' U) := by
  rw [isClopenOrthoStable_iff] at hU ⊢
  exact ⟨⟨hU.1.1.preimage ψ.continuous, hU.1.2.preimage ψ.continuous⟩,
    ψ.isOrthoStable_preimage hU.2⟩

/-- Every continuous weak $p$-morphism between orthomodular spaces is automatically monotone with
respect to $\preceq$ (confirming that monotonicity need not be postulated separately). -/
theorem monotone (ψ : WeakPMorphism X Y) : Monotone ψ := by
  intro x₁ x₂ hx
  by_contra hnle
  rcases OrthomodularSpace.exists_clopenOrthoStable_of_not_le hnle with ⟨U, hU, hx₁U, hx₂U⟩
  have hup : IsUpperSet (ψ ⁻¹' U) :=
    isUpperSet_of_isOrthoStable (ψ.isOrthoStable_preimage (isClopenOrthoStable_iff.mp hU).2)
  exact hx₂U (hup hx hx₁U)

variable (X) in
/-- Identity continuous weak $p$-morphism $\mathrm{id}_{\mathcal{X}} \colon \mathcal{X} \to
\mathcal{X}$. -/
@[expose] def id : WeakPMorphism X X :=
  ⟨_root_.id, continuous_id, fun _ _ h ↦ h, fun z _ h ↦ ⟨z, h, le_rfl⟩⟩
variable (X) in
/-- Definitional unfolding of `WeakPMorphism.id`. -/
lemma id_def : (WeakPMorphism.id X : X → X) = _root_.id := rfl
/-- Pointwise evaluation of `WeakPMorphism.id X`. -/
@[simp, grind =] lemma id_apply (x : X) : WeakPMorphism.id X x = x := rfl

/-- Composition $\psi_2 \circ \psi_1$ of continuous weak $p$-morphisms. -/
@[expose] def comp (ψ₂ : WeakPMorphism Y Z) (ψ₁ : WeakPMorphism X Y) : WeakPMorphism X Z where
  toFun x := ψ₂ (ψ₁ x)
  continuous_toFun := ψ₂.continuous.comp ψ₁.continuous
  not_ortho_map' _ _ h := ψ₂.not_ortho_map (ψ₁.not_ortho_map h)
  exists_not_ortho_le_map' {_ _} h := by
    rcases ψ₂.exists_not_ortho_le_map h with ⟨y, hy, hz⟩
    rcases ψ₁.exists_not_ortho_le_map hy with ⟨x, hx, hyx⟩
    exact ⟨x, hx, hz.trans (ψ₂.monotone hyx)⟩
/-- Definitional unfolding of `WeakPMorphism.comp` on underlying functions. -/
lemma comp_def (ψ₂ : WeakPMorphism Y Z) (ψ₁ : WeakPMorphism X Y) :
    (ψ₂.comp ψ₁ : X → Z) = ψ₂ ∘ ψ₁ := rfl
/-- Pointwise evaluation of `ψ₂.comp ψ₁`. -/
@[simp, grind =] lemma comp_apply (ψ₂ : WeakPMorphism Y Z) (ψ₁ : WeakPMorphism X Y) (x : X) :
    ψ₂.comp ψ₁ x = ψ₂ (ψ₁ x) := rfl
/-- Associativity of composition of continuous weak $p$-morphisms. -/
theorem comp_assoc (ψ₃ : WeakPMorphism Z W) (ψ₂ : WeakPMorphism Y Z) (ψ₁ : WeakPMorphism X Y) :
    (ψ₃.comp ψ₂).comp ψ₁ = ψ₃.comp (ψ₂.comp ψ₁) := rfl
/-- Left identity law for `WeakPMorphism.comp`. -/
@[simp] theorem id_comp (ψ : WeakPMorphism X Y) : (WeakPMorphism.id Y).comp ψ = ψ := rfl
/-- Right identity law for `WeakPMorphism.comp`. -/
@[simp] theorem comp_id (ψ : WeakPMorphism X Y) : ψ.comp (WeakPMorphism.id X) = ψ := rfl

end Basic

end WeakPMorphism

/-! ### Modal $B$-frames on proper states and relational homeomorphisms -/

/-- On the proper states $X \setminus \{\omega\}$ of any orthomodular frame, the compatibility
relation $\not\perp$ is reflexive. -/
theorem not_ortho_refl_on_ne_top {X : Type*} [OrthomodularFrame X] {x : X} (hx : x ≠ ⊤) :
    ¬ OrthomodularFrame.ortho x x :=
  fun h ↦ hx (OrthomodularFrame.eq_top_of_ortho_self h)

/-- On any orthomodular frame, the compatibility relation $\not\perp$ is symmetric. -/
theorem not_ortho_symm {X : Type*} [OrthomodularFrame X] {x y : X}
    (h : ¬ OrthomodularFrame.ortho x y) : ¬ OrthomodularFrame.ortho y x :=
  fun hyx ↦ h (OrthomodularFrame.ortho_symm hyx)

/-- Strengthened modal $p$-morphism condition obtained by replacing $\preceq$ with $=$ in the
second condition of a weak $p$-morphism. -/
@[expose] def IsStrongPMorphism {X Y : Type*} [TopologicalSpace X] [OrthomodularSpace X]
    [TopologicalSpace Y] [OrthomodularSpace Y] (ψ : X → Y) : Prop :=
  Continuous ψ ∧
    (∀ ⦃x y : X⦄, ¬ OrthomodularFrame.ortho x y → ¬ OrthomodularFrame.ortho (ψ x) (ψ y)) ∧
    (∀ ⦃z' : Y⦄ ⦃y : X⦄, ¬ OrthomodularFrame.ortho z' (ψ y) →
      ∃ x : X, ¬ OrthomodularFrame.ortho x y ∧ z' = ψ x)
/-- Definitional unfolding of `IsStrongPMorphism`. -/
lemma isStrongPMorphism_def {X Y : Type*} [TopologicalSpace X] [OrthomodularSpace X]
    [TopologicalSpace Y] [OrthomodularSpace Y] (ψ : X → Y) :
    IsStrongPMorphism ψ =
      (Continuous ψ ∧
        (∀ ⦃x y : X⦄, ¬ OrthomodularFrame.ortho x y → ¬ OrthomodularFrame.ortho (ψ x) (ψ y)) ∧
        (∀ ⦃z' : Y⦄ ⦃y : X⦄, ¬ OrthomodularFrame.ortho z' (ψ y) →
          ∃ x : X, ¬ OrthomodularFrame.ortho x y ∧ z' = ψ x)) := rfl

/-- Every strong $p$-morphism is a continuous weak $p$-morphism, and restricts over the reflexive
symmetric modal $B$-frames $X \setminus \{\omega\}$ and $Y \setminus \{\omega'\}$ to a standard
Kripke $p$-morphism for $\not\perp$. -/
theorem IsStrongPMorphism.toWeakPMorphism_and_proper_pMorphism {X Y : Type*}
    [TopologicalSpace X] [OrthomodularSpace X] [TopologicalSpace Y] [OrthomodularSpace Y]
    {ψ : X → Y} (hψ : IsStrongPMorphism ψ) :
    IsWeakPMorphism ψ ∧
      (∀ x : X, x ≠ ⊤ → ψ x ≠ ⊤) ∧
      (∀ x y : X, x ≠ ⊤ → y ≠ ⊤ →
        ¬ OrthomodularFrame.ortho x y → ¬ OrthomodularFrame.ortho (ψ x) (ψ y)) ∧
      (∀ z' : Y, ∀ y : X, z' ≠ ⊤ → y ≠ ⊤ → ¬ OrthomodularFrame.ortho z' (ψ y) →
        ∃ x : X, x ≠ ⊤ ∧ ¬ OrthomodularFrame.ortho x y ∧ z' = ψ x) := by
  have hw : IsWeakPMorphism ψ :=
    ⟨hψ.1, hψ.2.1, fun {_ _} h ↦ let ⟨x, hx, heq⟩ := hψ.2.2 h; ⟨x, hx, heq.le⟩⟩
  let ψw : WeakPMorphism X Y := WeakPMorphism.ofIsWeakPMorphism ψ hw
  refine ⟨hw, fun x hx ↦ ψw.map_ne_top_iff.mpr hx, fun x y _ _ hxy ↦ hψ.2.1 hxy,
    fun z' y _ _ hz' ↦ ?_⟩
  rcases hψ.2.2 hz' with ⟨x, hxy, heq⟩
  exact ⟨x, fun htop ↦ hxy (htop ▸ OrthomodularFrame.top_ortho y), hxy, heq⟩

/-- Convert a relational homeomorphism `e : OMSRelHomeomorph X Y` into a `WeakPMorphism X Y`. -/
@[expose] def RelHomeomorph.toWeakPMorphism {X Y : Type*} [TopologicalSpace X]
    [OrthomodularSpace X] [TopologicalSpace Y] [OrthomodularSpace Y]
    (e : OMSRelHomeomorph X Y) : WeakPMorphism X Y where
  toFun := e
  continuous_toFun := e.toHomeomorph.continuous
  not_ortho_map' {_ _} h hmap := h (e.map_rel₂_iff.mp hmap)
  exists_not_ortho_le_map' {z' y} h :=
    ⟨e.symm z', fun hxy ↦ by
      have hmap : OrthomodularFrame.ortho (e (e.symm z')) (e y) := e.map_rel₂_iff.mpr hxy
      have happ : e (e.symm z') = z' := e.toHomeomorph.apply_symm_apply z'
      rw [happ] at hmap; exact h hmap,
     (e.toHomeomorph.apply_symm_apply z').ge⟩

/-- Alias `OMSRelHomeomorph.toWeakPMorphism` for `RelHomeomorph.toWeakPMorphism`. -/
abbrev OMSRelHomeomorph.toWeakPMorphism {X Y : Type*} [TopologicalSpace X] [OrthomodularSpace X]
    [TopologicalSpace Y] [OrthomodularSpace Y] (e : OMSRelHomeomorph X Y) : WeakPMorphism X Y :=
  RelHomeomorph.toWeakPMorphism e
/-- Pointwise evaluation of `e.toWeakPMorphism` agrees with `e`. -/
@[simp, grind =] lemma RelHomeomorph.toWeakPMorphism_apply {X Y : Type*} [TopologicalSpace X]
    [OrthomodularSpace X] [TopologicalSpace Y] [OrthomodularSpace Y] (e : OMSRelHomeomorph X Y)
    (x : X) : e.toWeakPMorphism x = e x := rfl
/-- Evaluation of `e.symm` on `e x` for `RelHomeomorph`. -/
@[simp] lemma RelHomeomorph.symm_apply_apply {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {R_X Q_X : X → X → Prop} {R_Y Q_Y : Y → Y → Prop}
    (e : RelHomeomorph X Y R_X Q_X R_Y Q_Y) (x : X) : e.symm (e x) = x :=
  e.toHomeomorph.symm_apply_apply x
/-- Evaluation of `e` on `e.symm y` for `RelHomeomorph`. -/
@[simp] lemma RelHomeomorph.apply_symm_apply {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {R_X Q_X : X → X → Prop} {R_Y Q_Y : Y → Y → Prop}
    (e : RelHomeomorph X Y R_X Q_X R_Y Q_Y) (y : Y) : e (e.symm y) = y :=
  e.toHomeomorph.apply_symm_apply y

/-- Every relational homeomorphism between orthomodular spaces is a strong $p$-morphism. -/
theorem OMSRelHomeomorph.isStrongPMorphism {X Y : Type*} [TopologicalSpace X] [OrthomodularSpace X]
    [TopologicalSpace Y] [OrthomodularSpace Y] (e : OMSRelHomeomorph X Y) :
    IsStrongPMorphism e :=
  ⟨e.toHomeomorph.continuous, e.toWeakPMorphism.not_ortho_map',
   fun {z' y} h ↦ ⟨e.symm z', fun hxy ↦ h (by simpa using e.map_rel₂_iff.mpr hxy),
     (e.apply_symm_apply z').symm⟩⟩

/-- Composition of `e.symm.toWeakPMorphism` with `e.toWeakPMorphism` is the identity morphism. -/
@[simp] theorem OMSRelHomeomorph.symm_toWeakPMorphism_comp_toWeakPMorphism {X Y : Type*}
    [TopologicalSpace X] [OrthomodularSpace X] [TopologicalSpace Y] [OrthomodularSpace Y]
    (e : OMSRelHomeomorph X Y) :
    e.symm.toWeakPMorphism.comp e.toWeakPMorphism = WeakPMorphism.id X :=
  WeakPMorphism.ext e.symm_apply_apply
/-- Composition of `e.toWeakPMorphism` with `e.symm.toWeakPMorphism` is the identity morphism. -/
@[simp] theorem OMSRelHomeomorph.toWeakPMorphism_comp_symm_toWeakPMorphism {X Y : Type*}
    [TopologicalSpace X] [OrthomodularSpace X] [TopologicalSpace Y] [OrthomodularSpace Y]
    (e : OMSRelHomeomorph X Y) :
    e.toWeakPMorphism.comp e.symm.toWeakPMorphism = WeakPMorphism.id Y :=
  WeakPMorphism.ext e.apply_symm_apply

/-- Canonical algebraic realization map $f \colon \mathcal{X} \to
\mathscr{S}_0(\mathscr{A}_0(\mathcal{X}))$ bundled as a continuous weak $p$-morphism. -/
@[expose] noncomputable def realizationWeakPMorphism (X : Type*) [TopologicalSpace X]
    [OrthomodularSpace X] : WeakPMorphism X (FilterSpectrum (ClopenOrthoStable X)) :=
  (realizationRelHomeomorph X).toWeakPMorphism
/-- Evaluation of `realizationWeakPMorphism X` at `x` equals `realizationMap x`. -/
@[simp, grind =] lemma realizationWeakPMorphism_apply {X : Type*} [TopologicalSpace X]
    [OrthomodularSpace X] (x : X) :
    realizationWeakPMorphism X x = realizationMap x := rfl

/-- Bundled category $\mathbb{OMS}$ (`OMSCat.{u}`) of orthomodular spaces and continuous weak
$p$-morphisms. -/
structure OMSCat where
  /-- The underlying orthomodular space carrier. -/
  carrier : Type u
  /-- Topology on `carrier`. -/
  [topSpace : TopologicalSpace carrier]
  /-- Orthomodular space structure on `carrier`. -/
  [orthomodularSpace : OrthomodularSpace carrier]

attribute [scoped instance] OMSCat.topSpace OMSCat.orthomodularSpace

namespace OMSCat

/-- Coercion from an object of `OMSCat.{u}` to its underlying carrier type. -/
instance instCoeSort : CoeSort OMSCat.{u} (Type u) := ⟨OMSCat.carrier⟩
attribute [coe] OMSCat.carrier

/-- Bundle a topological orthomodular space as an object of `OMSCat.{u}`. -/
abbrev of (X : Type u) [TopologicalSpace X] [OrthomodularSpace X] : OMSCat.{u} := ⟨X⟩
/-- Coercion of `OMSCat.of X` to `Type u` is `X`. -/
theorem coe_of (X : Type u) [TopologicalSpace X] [OrthomodularSpace X] :
    (of X : Type u) = X := rfl

/-- Bundled morphisms in `OMSCat.{u}`. -/
@[ext] structure Hom (X Y : OMSCat.{u}) where
  /-- The underlying `WeakPMorphism`. -/
  hom' : WeakPMorphism X Y

/-- Category structure on `OMSCat.{u}` with continuous weak `p`-morphisms as morphisms. -/
instance instCategory : Category OMSCat.{u} where
  Hom X Y := Hom X Y; id X := ⟨WeakPMorphism.id X⟩; comp f g := ⟨g.hom'.comp f.hom'⟩
/-- Concrete category structure on `OMSCat.{u}` over `WeakPMorphism`. -/
instance instConcreteCategory : ConcreteCategory OMSCat.{u} (WeakPMorphism · ·) where
  hom := Hom.hom'; ofHom := Hom.mk

/-- Extract the underlying `WeakPMorphism` from a morphism in `OMSCat.{u}`. -/
abbrev Hom.hom {X Y : OMSCat.{u}} (f : Hom X Y) : WeakPMorphism X Y :=
  ConcreteCategory.hom (C := OMSCat.{u}) f
/-- Bundle a `WeakPMorphism` as a morphism in `OMSCat.{u}`. -/
abbrev ofHom {X Y : Type u} [TopologicalSpace X] [OrthomodularSpace X]
    [TopologicalSpace Y] [OrthomodularSpace Y] (ψ : WeakPMorphism X Y) : of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := OMSCat.{u}) ψ
/-- Underlying `WeakPMorphism` of `OMSCat.ofHom ψ` is `ψ`. -/
@[simp] lemma hom_ofHom {X Y : Type u} [TopologicalSpace X] [OrthomodularSpace X]
    [TopologicalSpace Y] [OrthomodularSpace Y] (ψ : WeakPMorphism X Y) :
    (ofHom ψ).hom = ψ := rfl
/-- Evaluation of `OMSCat.ofHom ψ` at `x` is `ψ x`. -/
@[simp, grind =] lemma ofHom_apply {X Y : Type u} [TopologicalSpace X] [OrthomodularSpace X]
    [TopologicalSpace Y] [OrthomodularSpace Y] (ψ : WeakPMorphism X Y) (x : X) :
    (ofHom ψ) x = ψ x := rfl
/-- Pointwise extensionality of morphisms in `OMSCat.{u}`. -/
@[ext] lemma ext {X Y : OMSCat.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w
/-- Morphism extensionality via `Hom.hom`. -/
@[ext] lemma hom_ext {X Y : OMSCat.{u}} {f g : X ⟶ Y} (hf : f.hom = g.hom) : f = g := Hom.ext hf
/-- Underlying `WeakPMorphism` of the categorical identity morphism. -/
@[simp] lemma hom_id {X : OMSCat.{u}} : (𝟙 X : X ⟶ X).hom = WeakPMorphism.id X := rfl
/-- Underlying `WeakPMorphism` of categorical composition. -/
@[simp] lemma hom_comp {X Y Z : OMSCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
/-- Roundtrip identity `ofHom f.hom = f`. -/
@[simp] lemma ofHom_hom {X Y : OMSCat.{u}} (f : X ⟶ Y) : ofHom f.hom = f := rfl
/-- Default one-point orthomodular space inhabiting `OMSCat.{u}`. -/
instance instInhabited : Inhabited OMSCat.{u} := ⟨of (FilterSpectrum PUnit.{u + 1})⟩

/-- Construct a categorical isomorphism in `OMSCat.{u}` from a relational homeomorphism
`OMSRelHomeomorph X Y`. -/
@[expose] def Iso.mk {X Y : OMSCat.{u}} (e : OMSRelHomeomorph X Y) : X ≅ Y where
  hom := ofHom e.toWeakPMorphism; inv := ofHom e.symm.toWeakPMorphism
  hom_inv_id := ext e.symm_apply_apply; inv_hom_id := ext e.apply_symm_apply
/-- Forward morphism of `OMSCat.Iso.mk e`. -/
@[simp] lemma Iso.mk_hom {X Y : OMSCat.{u}} (e : OMSRelHomeomorph X Y) :
    (Iso.mk e).hom = ofHom e.toWeakPMorphism := rfl
/-- Inverse morphism of `OMSCat.Iso.mk e`. -/
@[simp] lemma Iso.mk_inv {X Y : OMSCat.{u}} (e : OMSRelHomeomorph X Y) :
    (Iso.mk e).inv = ofHom e.symm.toWeakPMorphism := rfl

/-- Extract a bundled `OMSRelHomeomorph` from any categorical isomorphism in `OMSCat.{u}`. -/
def Iso.toOMSRelHomeomorph {X Y : OMSCat.{u}} (e : X ≅ Y) : OMSRelHomeomorph X Y :=
  let hleft : ∀ x : X, e.inv.hom (e.hom.hom x) = x := fun x ↦ by
    change Hom.hom (e.hom ≫ e.inv) x = x; rw [e.hom_inv_id]; rfl
  let hright : ∀ y : Y, e.hom.hom (e.inv.hom y) = y := fun y ↦ by
    change Hom.hom (e.inv ≫ e.hom) y = y; rw [e.inv_hom_id]; rfl
  let hhomeo : X ≃ₜ Y :=
    { toFun := e.hom.hom, invFun := e.inv.hom, left_inv := hleft, right_inv := hright,
      continuous_toFun := e.hom.hom.continuous, continuous_invFun := e.inv.hom.continuous }
  { toHomeomorph := hhomeo
    map_rel₁' := fun {x y} ↦
      ⟨fun hxy ↦ e.hom.hom.monotone hxy,
       fun hmap ↦ by
         have hinv : e.inv.hom (e.hom.hom x) ≤ e.inv.hom (e.hom.hom y) := e.inv.hom.monotone hmap
         rwa [hleft x, hleft y] at hinv⟩
    map_rel₂' := fun {x y} ↦
      ⟨fun hxy ↦ by
         have ho : OrthomodularFrame.ortho (e.inv.hom (e.hom.hom x)) (e.inv.hom (e.hom.hom y)) := by
           rwa [hleft x, hleft y]
         exact e.inv.hom.ortho_of_ortho_map ho,
       fun hmap ↦ e.hom.hom.ortho_of_ortho_map hmap⟩ }
/-- Pointwise evaluation of `OMSCat.Iso.toOMSRelHomeomorph`. -/
@[simp, grind =] lemma Iso.toOMSRelHomeomorph_apply {X Y : OMSCat.{u}} (e : X ≅ Y) (x : X) :
    Iso.toOMSRelHomeomorph e x = e.hom x := by rfl

end OMSCat

/-! ### Contravariant filter-spectrum functor $\mathscr{S}_F$ -/

namespace FilterSpectrum

section SpectrumPullback

variable {A A' A'' : Type*} [ComplOrthomodularLattice A] [ComplOrthomodularLattice A']
  [ComplOrthomodularLattice A'']

/-- Contravariant preimage of a filter $x \in \mathfrak{F}(\mathfrak{A}')$ along an orthomodular
lattice homomorphism $\phi \colon \mathfrak{A} \to \mathfrak{A}'$, sending $x$ to $\phi^{-1}[x]$. -/
@[expose] def comap (φ : OMLHom A A') (x : FilterSpectrum A') : FilterSpectrum A :=
  ofSet (φ ⁻¹' (x : Set A'))
    (by change φ ⊤ ∈ x; rw [map_top φ]; exact top_mem x)
    (fun {a b} ha hb ↦ by change φ (a ⊓ b) ∈ x; rw [map_inf φ]; exact inf_mem ha hb)
    (fun {_ _} hab ha ↦ mem_of_le (φ.mono hab) ha)
/-- Definitional characterization of the carrier of `FilterSpectrum.comap φ x`. -/
lemma comap_def (φ : OMLHom A A') (x : FilterSpectrum A') :
    ((comap φ x : FilterSpectrum A) : Set A) = φ ⁻¹' (x : Set A') := rfl
/-- Membership characterization for `FilterSpectrum.comap`: `a ∈ comap φ x ↔ φ a ∈ x`. -/
@[simp, grind =] lemma mem_comap_iff {φ : OMLHom A A'} {x : FilterSpectrum A'} {a : A} :
    a ∈ comap φ x ↔ φ a ∈ x := Iff.rfl
/-- Coercion of `FilterSpectrum.comap φ x` to `Set A` is `φ ⁻¹' x`. -/
@[simp, norm_cast] lemma coe_comap (φ : OMLHom A A') (x : FilterSpectrum A') :
    ((comap φ x : FilterSpectrum A) : Set A) = φ ⁻¹' (x : Set A') := rfl
/-- `FilterSpectrum.comap φ` is monotone with respect to filter inclusion. -/
theorem comap_mono (φ : OMLHom A A') : Monotone (comap φ) := fun _ _ hxy _ ha ↦ hxy ha
/-- `FilterSpectrum.comap φ` maps the improper filter `⊤` to `⊤`. -/
@[simp] theorem comap_top (φ : OMLHom A A') : comap φ ⊤ = ⊤ :=
  ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩

/-- Preimage of a subbasic open `repSet a` under `FilterSpectrum.comap φ` equals `repSet (φ a)`:
$(\phi^{-1})^{-1}[h(a)] = h(\phi(a))$. -/
@[simp] theorem comap_preimage_repSet (φ : OMLHom A A') (a : A) :
    comap φ ⁻¹' repSet a = repSet (φ a) := by
  ext x; simp only [Set.mem_preimage, mem_repSet_iff, mem_comap_iff]

/-- Preimage of a subbasic complement `(repSet a)ᶜ` under `FilterSpectrum.comap φ` equals
`(repSet (φ a))ᶜ`: $(\phi^{-1})^{-1}[\mathfrak{F}(\mathfrak{A}) \setminus h(a)] =
\mathfrak{F}(\mathfrak{A}') \setminus h(\phi(a))$. -/
theorem comap_preimage_compl_repSet (φ : OMLHom A A') (a : A) :
    comap φ ⁻¹' (repSet a)ᶜ = (repSet (φ a))ᶜ := by
  ext x; simp only [Set.mem_preimage, Set.mem_compl_iff, mem_repSet_iff, mem_comap_iff]

/-- Continuity of `FilterSpectrum.comap φ` with respect to the Stone subbasis topologies. -/
theorem continuous_comap (φ : OMLHom A A') : Continuous (comap φ) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro S (⟨a, rfl⟩ | ⟨a, rfl⟩)
  · rw [comap_preimage_repSet]; exact (isClopen_repSet (φ a)).2
  · rw [comap_preimage_compl_repSet]; exact (isClopen_repSet (φ a)).1.isOpen_compl

/-- Forward preservation of non-orthogonality by `FilterSpectrum.comap φ`. -/
theorem not_ortho_comap (φ : OMLHom A A') ⦃x y : FilterSpectrum A'⦄
    (hxy : ¬ OrthomodularFrame.ortho x y) :
    ¬ OrthomodularFrame.ortho (comap φ x) (comap φ y) := by
  rintro ⟨a, hax, hacy⟩
  rw [mem_comap_iff] at hax hacy; rw [φ.map_compl] at hacy
  exact hxy ⟨φ a, hax, hacy⟩

/-- Upward-closed filter on `A'` generated by the image $\phi[z]$ of $z \in
\mathfrak{F}(\mathfrak{A})$ along $\phi \colon \mathfrak{A} \to \mathfrak{A}'$. -/
def map (φ : OMLHom A A') (z : FilterSpectrum A) : FilterSpectrum A' :=
  ofSet {b' : A' | ∃ a ∈ z, φ a ≤ b'}
    ⟨⊤, top_mem z, by rw [map_top φ]⟩
    (fun {_ _} ⟨a₁, ha₁, hb₁⟩ ⟨a₂, ha₂, hb₂⟩ ↦
      ⟨a₁ ⊓ a₂, inf_mem ha₁ ha₂, by rw [map_inf φ]; exact inf_le_inf hb₁ hb₂⟩)
    (fun {_ _} hb ⟨a, ha, hb₁⟩ ↦ ⟨a, ha, hb₁.trans hb⟩)
/-- Membership characterization for `FilterSpectrum.map φ z`. -/
@[simp, grind =] lemma mem_map_iff {φ : OMLHom A A'} {z : FilterSpectrum A} {b' : A'} :
    b' ∈ map φ z ↔ ∃ a ∈ z, φ a ≤ b' := Iff.rfl

/-- Galois adjunction between `FilterSpectrum.map φ` and `FilterSpectrum.comap φ`:
`map φ z ≤ x ↔ z ≤ comap φ x`. -/
theorem map_le_comap_iff (φ : OMLHom A A') {z : FilterSpectrum A} {x : FilterSpectrum A'} :
    map φ z ≤ x ↔ z ≤ comap φ x :=
  ⟨fun h _ haz ↦ h ⟨_, haz, le_rfl⟩, fun h _ ⟨_, haz, hab'⟩ ↦ mem_of_le hab' (h haz)⟩
/-- Unit inequality `z ≤ comap φ (map φ z)` of the filter adjunction. -/
theorem le_comap_map (φ : OMLHom A A') (z : FilterSpectrum A) : z ≤ comap φ (map φ z) :=
  (map_le_comap_iff φ).mp le_rfl

/-- Weak back-condition for `FilterSpectrum.comap φ`: if $z \not\perp_A \phi^{-1}[y]$, then
$x = {\uparrow}\phi[z] \in \mathfrak{F}(\mathfrak{A}')$ satisfies $x \not\perp_{A'} y$ and
$z \subseteq \phi^{-1}[x]$. -/
theorem exists_not_ortho_le_comap (φ : OMLHom A A') ⦃z : FilterSpectrum A⦄ ⦃y : FilterSpectrum A'⦄
    (hz : ¬ OrthomodularFrame.ortho z (comap φ y)) :
    ∃ x : FilterSpectrum A', ¬ OrthomodularFrame.ortho x y ∧ z ≤ comap φ x := by
  refine ⟨map φ z, ?_, le_comap_map φ z⟩
  rintro ⟨b', ⟨a, haz, hab'⟩, hb'cy⟩
  have hle : b'ᶜ ≤ φ aᶜ := by rw [φ.map_compl]; exact Ortholattice.compl_anti hab'
  exact hz ⟨a, haz, mem_comap_iff.mpr (mem_of_le hle hb'cy)⟩

/-- Identity functoriality of `FilterSpectrum.comap`. -/
@[simp] theorem comap_id (x : FilterSpectrum A) : comap (OrtholatticeHom.id A) x = x :=
  ext fun _ ↦ Iff.rfl
/-- Contravariant composition law for `FilterSpectrum.comap`. -/
@[simp] theorem comap_comp (φ₂ : OMLHom A' A'') (φ₁ : OMLHom A A') (x : FilterSpectrum A'') :
    comap (φ₂.comp φ₁) x = comap φ₁ (comap φ₂ x) := ext fun _ ↦ Iff.rfl

end SpectrumPullback

end FilterSpectrum

/-- Action $\mathscr{S}_1(\phi) := \phi^{-1}$ of the contravariant spectrum functor on an
orthomodular lattice homomorphism $\phi \colon \mathfrak{A} \to \mathfrak{A}'$, bundled as a
continuous weak $p$-morphism $\mathscr{S}_0(\mathfrak{A}') \to \mathscr{S}_0(\mathfrak{A})$. -/
@[expose] def spectrumMap {A A' : Type*}
    [ComplOrthomodularLattice A] [ComplOrthomodularLattice A']
    (φ : OMLHom A A') : WeakPMorphism (FilterSpectrum A') (FilterSpectrum A) where
  toFun := FilterSpectrum.comap φ
  continuous_toFun := FilterSpectrum.continuous_comap φ
  not_ortho_map' := FilterSpectrum.not_ortho_comap φ
  exists_not_ortho_le_map' := FilterSpectrum.exists_not_ortho_le_comap φ
/-- Definitional unfolding of `spectrumMap` to `FilterSpectrum.comap`. -/
lemma spectrumMap_def {A A' : Type*} [ComplOrthomodularLattice A] [ComplOrthomodularLattice A']
    (φ : OMLHom A A') :
    (spectrumMap φ : FilterSpectrum A' → FilterSpectrum A) = FilterSpectrum.comap φ := rfl
/-- Pointwise evaluation of `spectrumMap φ` at `x`. -/
@[simp, grind =] lemma spectrumMap_apply {A A' : Type*} [ComplOrthomodularLattice A]
    [ComplOrthomodularLattice A'] (φ : OMLHom A A') (x : FilterSpectrum A') :
    spectrumMap φ x = FilterSpectrum.comap φ x := rfl
/-- Membership characterization `a ∈ spectrumMap φ x ↔ φ a ∈ x`. -/
@[grind =] lemma mem_spectrumMap_iff {A A' : Type*} [ComplOrthomodularLattice A]
    [ComplOrthomodularLattice A'] {φ : OMLHom A A'} {x : FilterSpectrum A'} {a : A} :
    a ∈ spectrumMap φ x ↔ φ a ∈ x := Iff.rfl
/-- `spectrumMap` preserves identity morphisms:
$\mathscr{S}_1(\mathrm{id}_{\mathfrak{A}}) = \mathrm{id}_{\mathscr{S}_0(\mathfrak{A})}$. -/
@[simp] theorem spectrumMap_id (A : Type*) [ComplOrthomodularLattice A] :
    spectrumMap (OrtholatticeHom.id A) = WeakPMorphism.id (FilterSpectrum A) :=
  WeakPMorphism.ext FilterSpectrum.comap_id
/-- `spectrumMap` reverses morphism composition:
$\mathscr{S}_1(\phi_2 \circ \phi_1) = \mathscr{S}_1(\phi_1) \circ \mathscr{S}_1(\phi_2)$. -/
@[simp] theorem spectrumMap_comp {A₁ A₂ A₃ : Type*} [ComplOrthomodularLattice A₁]
    [ComplOrthomodularLattice A₂] [ComplOrthomodularLattice A₃]
    (φ₂ : OMLHom A₂ A₃) (φ₁ : OMLHom A₁ A₂) :
    spectrumMap (φ₂.comp φ₁) = (spectrumMap φ₁).comp (spectrumMap φ₂) :=
  WeakPMorphism.ext (FilterSpectrum.comap_comp φ₂ φ₁)

/-- `spectrumMap φ` is surjective if and only if `φ` is injective. -/
theorem spectrumMap_surjective_iff_injective {A A' : Type*} [ComplOrthomodularLattice A]
    [ComplOrthomodularLattice A'] (φ : OMLHom A A') :
    Function.Surjective (spectrumMap φ) ↔ Function.Injective φ := by
  constructor
  · intro hsurj a₁ a₂ heq
    have hle : ∀ b₁ b₂ : A, φ b₁ = φ b₂ → b₁ ≤ b₂ := fun b₁ b₂ hbeq ↦ by
      rcases hsurj (FilterSpectrum.principal b₁) with ⟨x, hx⟩
      have hb₁ : b₁ ∈ spectrumMap φ x := by rw [hx, FilterSpectrum.mem_principal]
      have hb₂ : b₂ ∈ spectrumMap φ x := by
        rw [mem_spectrumMap_iff, ← hbeq]; exact mem_spectrumMap_iff.mp hb₁
      rwa [hx, FilterSpectrum.mem_principal] at hb₂
    exact le_antisymm (hle a₁ a₂ heq) (hle a₂ a₁ heq.symm)
  · intro hinj z
    refine ⟨FilterSpectrum.map φ z, FilterSpectrum.ext fun a ↦ ?_⟩
    rw [spectrumMap_apply, FilterSpectrum.mem_comap_iff, FilterSpectrum.mem_map_iff]
    exact ⟨fun ⟨b, hbz, hle⟩ ↦
      FilterSpectrum.mem_of_le ((φ.map_le_map_iff_of_injective hinj).mp hle) hbz,
     fun haz ↦ ⟨a, haz, le_rfl⟩⟩

/-- Contravariant filter-spectrum functor $\mathscr{S}_F \colon \mathbb{OML}^{\mathrm{op}} \to
\mathbb{OMS}$. -/
@[expose] def spectrumFunctorOp : OMLCat.{u}ᵒᵖ ⥤ OMSCat.{u} where
  obj A := OMSCat.of (FilterSpectrum A.unop)
  map φ := OMSCat.ofHom (spectrumMap φ.unop.hom)
  map_id A := OMSCat.hom_ext (spectrumMap_id A.unop)
  map_comp φ₁ φ₂ := OMSCat.hom_ext (spectrumMap_comp φ₁.unop.hom φ₂.unop.hom)
/-- Action of `spectrumFunctorOp` on objects. -/
@[simp] lemma spectrumFunctorOp_obj (A : OMLCat.{u}ᵒᵖ) :
    spectrumFunctorOp.obj A = OMSCat.of (FilterSpectrum A.unop) := rfl
/-- Action of `spectrumFunctorOp` on morphisms. -/
@[simp] lemma spectrumFunctorOp_map {A B : OMLCat.{u}ᵒᵖ} (φ : A ⟶ B) :
    spectrumFunctorOp.map φ = OMSCat.ofHom (spectrumMap φ.unop.hom) := rfl

/-- Contravariant filter-spectrum functor presented as $\mathscr{S}_F \colon \mathbb{OML} \to
\mathbb{OMS}^{\mathrm{op}}$. -/
@[expose] def spectrumFunctorToOp : OMLCat.{u} ⥤ OMSCat.{u}ᵒᵖ where
  obj A := Opposite.op (OMSCat.of (FilterSpectrum A))
  map φ := (OMSCat.ofHom (spectrumMap φ.hom)).op
  map_id A := Quiver.Hom.unop_inj (OMSCat.hom_ext (spectrumMap_id A))
  map_comp φ₁ φ₂ := Quiver.Hom.unop_inj (OMSCat.hom_ext (spectrumMap_comp φ₂.hom φ₁.hom))
/-- Action of `spectrumFunctorToOp` on objects. -/
@[simp] lemma spectrumFunctorToOp_obj (A : OMLCat.{u}) :
    spectrumFunctorToOp.obj A = Opposite.op (OMSCat.of (FilterSpectrum A)) := rfl
/-- Action of `spectrumFunctorToOp` on morphisms. -/
@[simp] lemma spectrumFunctorToOp_map {A B : OMLCat.{u}} (φ : A ⟶ B) :
    spectrumFunctorToOp.map φ = (OMSCat.ofHom (spectrumMap φ.hom)).op := rfl

/-! ### Contravariant clopen $\perp$-stable preimage functor $\mathscr{A}_F$ -/

/-- Contravariant preimage homomorphism $\mathscr{A}_1(\psi) := \psi^{-1} \colon
\mathscr{A}_0(\mathcal{X}') \to \mathscr{A}_0(\mathcal{X})$ induced by a continuous weak
$p$-morphism $\psi \colon \mathcal{X} \to \mathcal{X}'$. -/
@[expose] def ClopenOrthoStable.comap {X X' : Type*} [TopologicalSpace X] [OrthomodularSpace X]
    [TopologicalSpace X'] [OrthomodularSpace X'] (ψ : WeakPMorphism X X') :
    OMLHom (ClopenOrthoStable X') (ClopenOrthoStable X) :=
  omlHomOfReduced
    (fun U ↦ ⟨ψ ⁻¹' (U : Set X'), ψ.isClopenOrthoStable_preimage U.isClopenOrthoStable⟩)
    (fun _ _ ↦ ClopenOrthoStable.ext fun _ ↦ Iff.rfl)
    (fun U ↦ SetLike.coe_injective (ψ.preimage_orthoCompl U.isUpperSet))
    (SetLike.coe_injective ψ.preimage_singleton_top)
/-- Definitional characterization of the carrier of `ClopenOrthoStable.comap ψ U`. -/
lemma ClopenOrthoStable.comap_def {X X' : Type*} [TopologicalSpace X] [OrthomodularSpace X]
    [TopologicalSpace X'] [OrthomodularSpace X'] (ψ : WeakPMorphism X X')
    (U : ClopenOrthoStable X') :
    ((ClopenOrthoStable.comap ψ U : ClopenOrthoStable X) : Set X) = ψ ⁻¹' (U : Set X') := rfl
/-- Coercion of `ClopenOrthoStable.comap ψ U` to `Set X` is `ψ ⁻¹' U`. -/
@[simp, norm_cast] lemma ClopenOrthoStable.coe_comap {X X' : Type*} [TopologicalSpace X]
    [OrthomodularSpace X] [TopologicalSpace X'] [OrthomodularSpace X']
    (ψ : WeakPMorphism X X') (U : ClopenOrthoStable X') :
    ((ClopenOrthoStable.comap ψ U : ClopenOrthoStable X) : Set X) = ψ ⁻¹' (U : Set X') := rfl
/-- Membership characterization for `ClopenOrthoStable.comap`:
`x ∈ ClopenOrthoStable.comap ψ U ↔ ψ x ∈ U`. -/
@[simp, grind =] lemma ClopenOrthoStable.mem_comap_iff {X X' : Type*} [TopologicalSpace X]
    [OrthomodularSpace X] [TopologicalSpace X'] [OrthomodularSpace X']
    {ψ : WeakPMorphism X X'} {U : ClopenOrthoStable X'} {x : X} :
    x ∈ ClopenOrthoStable.comap ψ U ↔ ψ x ∈ U := Iff.rfl

/-- Action $\mathscr{A}_1(\psi) := \psi^{-1}$ of the contravariant dual-algebra functor on a
continuous weak $p$-morphism $\psi \colon \mathcal{X} \to \mathcal{X}'$. -/
abbrev algebraMap {X X' : Type*} [TopologicalSpace X] [OrthomodularSpace X]
    [TopologicalSpace X'] [OrthomodularSpace X'] (ψ : WeakPMorphism X X') :
    OMLHom (ClopenOrthoStable X') (ClopenOrthoStable X) := ClopenOrthoStable.comap ψ
/-- Definitional unfolding of `algebraMap` to `ClopenOrthoStable.comap`. -/
lemma algebraMap_def {X X' : Type*} [TopologicalSpace X] [OrthomodularSpace X]
    [TopologicalSpace X'] [OrthomodularSpace X'] (ψ : WeakPMorphism X X') :
    algebraMap ψ = ClopenOrthoStable.comap ψ := rfl
/-- Membership characterization `x ∈ algebraMap ψ U ↔ ψ x ∈ U`. -/
@[grind =] lemma mem_algebraMap_iff {X X' : Type*} [TopologicalSpace X]
    [OrthomodularSpace X] [TopologicalSpace X'] [OrthomodularSpace X']
    {ψ : WeakPMorphism X X'} {U : ClopenOrthoStable X'} {x : X} :
    x ∈ algebraMap ψ U ↔ ψ x ∈ U := Iff.rfl
/-- `algebraMap` preserves identity morphisms:
$\mathscr{A}_1(\mathrm{id}_{\mathcal{X}}) = \mathrm{id}_{\mathscr{A}_0(\mathcal{X})}$. -/
@[simp] theorem algebraMap_id (X : Type*) [TopologicalSpace X] [OrthomodularSpace X] :
    algebraMap (WeakPMorphism.id X) = OrtholatticeHom.id (ClopenOrthoStable X) :=
  OrtholatticeHom.ext fun _ ↦ ClopenOrthoStable.ext fun _ ↦ Iff.rfl
/-- `algebraMap` reverses morphism composition:
$\mathscr{A}_1(\psi_2 \circ \psi_1) = \mathscr{A}_1(\psi_1) \circ \mathscr{A}_1(\psi_2)$. -/
@[simp] theorem algebraMap_comp {X₁ X₂ X₃ : Type*} [TopologicalSpace X₁] [OrthomodularSpace X₁]
    [TopologicalSpace X₂] [OrthomodularSpace X₂] [TopologicalSpace X₃] [OrthomodularSpace X₃]
    (ψ₂ : WeakPMorphism X₂ X₃) (ψ₁ : WeakPMorphism X₁ X₂) :
    algebraMap (ψ₂.comp ψ₁) = (algebraMap ψ₁).comp (algebraMap ψ₂) :=
  OrtholatticeHom.ext fun _ ↦ ClopenOrthoStable.ext fun _ ↦ Iff.rfl

/-- Contravariant dual-algebra functor $\mathscr{A}_F \colon \mathbb{OMS} \to
\mathbb{OML}^{\mathrm{op}}$. -/
@[expose] def algebraFunctorToOp : OMSCat.{u} ⥤ OMLCat.{u}ᵒᵖ where
  obj X := Opposite.op (OMLCat.of (ClopenOrthoStable X))
  map ψ := (OMLCat.ofHom (algebraMap ψ.hom)).op
  map_id X := Quiver.Hom.unop_inj (OMLCat.hom_ext (algebraMap_id X))
  map_comp ψ₁ ψ₂ := Quiver.Hom.unop_inj (OMLCat.hom_ext (algebraMap_comp ψ₂.hom ψ₁.hom))
/-- Action of `algebraFunctorToOp` on objects. -/
@[simp] lemma algebraFunctorToOp_obj (X : OMSCat.{u}) :
    algebraFunctorToOp.obj X = Opposite.op (OMLCat.of (ClopenOrthoStable X)) := rfl
/-- Action of `algebraFunctorToOp` on morphisms. -/
@[simp] lemma algebraFunctorToOp_map {X Y : OMSCat.{u}} (ψ : X ⟶ Y) :
    algebraFunctorToOp.map ψ = (OMLCat.ofHom (algebraMap ψ.hom)).op := rfl

/-- Contravariant dual-algebra functor presented as $\mathscr{A}_F \colon
\mathbb{OMS}^{\mathrm{op}} \to \mathbb{OML}$. -/
@[expose] def algebraFunctorOp : OMSCat.{u}ᵒᵖ ⥤ OMLCat.{u} where
  obj X := OMLCat.of (ClopenOrthoStable X.unop)
  map ψ := OMLCat.ofHom (algebraMap ψ.unop.hom)
  map_id X := OMLCat.hom_ext (algebraMap_id X.unop)
  map_comp ψ₁ ψ₂ := OMLCat.hom_ext (algebraMap_comp ψ₁.unop.hom ψ₂.unop.hom)
/-- Action of `algebraFunctorOp` on objects. -/
@[simp] lemma algebraFunctorOp_obj (X : OMSCat.{u}ᵒᵖ) :
    algebraFunctorOp.obj X = OMLCat.of (ClopenOrthoStable X.unop) := rfl
/-- Action of `algebraFunctorOp` on morphisms. -/
@[simp] lemma algebraFunctorOp_map {X Y : OMSCat.{u}ᵒᵖ} (ψ : X ⟶ Y) :
    algebraFunctorOp.map ψ = OMLCat.ofHom (algebraMap ψ.unop.hom) := rfl

/-! ### Functorial duality between $\mathbb{OML}$ and $\mathbb{OMS}$ -/

/-- Naturality of the canonical representation map $h$ with respect to orthomodular lattice
homomorphisms: $h(\phi(a)) = \mathscr{A}_1(\mathscr{S}_1(\phi))(h(a))$. -/
theorem repClopen_naturality {A A' : Type*} [ComplOrthomodularLattice A]
    [ComplOrthomodularLattice A'] (φ : OMLHom A A') (a : A) :
    repClopen (φ a) = algebraMap (spectrumMap φ) (repClopen a) :=
  ClopenOrthoStable.ext fun _ ↦ Iff.rfl
/-- Simplification form of `repClopen_naturality`. -/
@[simp] theorem algebraMap_spectrumMap_repClopen {A A' : Type*} [ComplOrthomodularLattice A]
    [ComplOrthomodularLattice A'] (φ : OMLHom A A') (a : A) :
    algebraMap (spectrumMap φ) (repClopen a) = repClopen (φ a) := (repClopen_naturality φ a).symm

/-- Commuting square of `OMLHom` morphisms for the representation isomorphism:
$h_{\mathfrak{A}'} \circ \phi = \mathscr{A}_1(\mathscr{S}_1(\phi)) \circ h_{\mathfrak{A}}$. -/
theorem repOMLHom_naturality {A A' : Type*} [ComplOrthomodularLattice A]
    [ComplOrthomodularLattice A'] (φ : OMLHom A A') :
    (repOMLHom A').comp φ = (algebraMap (spectrumMap φ)).comp (repOMLHom A) :=
  OrtholatticeHom.ext (repClopen_naturality φ)
/-- Function-level commuting diagram identity
$\mathscr{A}_1(\mathscr{S}_1(\phi)) \circ h = h \circ \phi$. -/
theorem algebraMap_spectrumMap_comp_repClopen {A A' : Type*} [ComplOrthomodularLattice A]
    [ComplOrthomodularLattice A'] (φ : OMLHom A A') :
    algebraMap (spectrumMap φ) ∘ repClopen = repClopen ∘ φ :=
  funext (algebraMap_spectrumMap_repClopen φ)

/-- Naturality of the algebraic realization map $f$ with respect to continuous weak $p$-morphisms:
$f(\psi(x)) = \mathscr{S}_1(\mathscr{A}_1(\psi))(f(x))$. -/
theorem realizationMap_naturality {X X' : Type*} [TopologicalSpace X] [OrthomodularSpace X]
    [TopologicalSpace X'] [OrthomodularSpace X'] (ψ : WeakPMorphism X X') (x : X) :
    realizationMap (ψ x) = spectrumMap (algebraMap ψ) (realizationMap x) :=
  FilterSpectrum.ext fun _ ↦ Iff.rfl
/-- Symmetric equation for `realizationMap_naturality`. -/
theorem spectrumMap_algebraMap_realizationMap {X X' : Type*} [TopologicalSpace X]
    [OrthomodularSpace X] [TopologicalSpace X'] [OrthomodularSpace X']
    (ψ : WeakPMorphism X X') (x : X) :
    spectrumMap (algebraMap ψ) (realizationMap x) = realizationMap (ψ x) :=
  (realizationMap_naturality ψ x).symm

/-- Commuting square of `WeakPMorphism` morphisms for the algebraic realization map:
$f_{\mathcal{X}'} \circ \psi = \mathscr{S}_1(\mathscr{A}_1(\psi)) \circ f_{\mathcal{X}}$. -/
theorem realizationWeakPMorphism_naturality {X X' : Type*} [TopologicalSpace X]
    [OrthomodularSpace X] [TopologicalSpace X'] [OrthomodularSpace X']
    (ψ : WeakPMorphism X X') :
    (realizationWeakPMorphism X').comp ψ =
      (spectrumMap (algebraMap ψ)).comp (realizationWeakPMorphism X) :=
  WeakPMorphism.ext (realizationMap_naturality ψ)
/-- Function-level commuting diagram identity
$\mathscr{S}_1(\mathscr{A}_1(\psi)) \circ f = f \circ \psi$. -/
theorem spectrumMap_algebraMap_comp_realizationMap {X X' : Type*} [TopologicalSpace X]
    [OrthomodularSpace X] [TopologicalSpace X'] [OrthomodularSpace X']
    (ψ : WeakPMorphism X X') :
    spectrumMap (algebraMap ψ) ∘ realizationMap = realizationMap ∘ ψ :=
  funext (spectrumMap_algebraMap_realizationMap ψ)

/-- `algebraMap ψ` is injective if and only if `ψ` is surjective. -/
theorem algebraMap_injective_iff_surjective {X X' : Type*} [TopologicalSpace X]
    [OrthomodularSpace X] [TopologicalSpace X'] [OrthomodularSpace X']
    (ψ : WeakPMorphism X X') :
    Function.Injective (algebraMap ψ) ↔ Function.Surjective ψ := by
  rw [← spectrumMap_surjective_iff_injective (algebraMap ψ)]
  refine ⟨fun hsurj y' ↦ ?_, fun hsurj z' ↦ ?_⟩
  · rcases hsurj (realizationMap y') with ⟨z, hz⟩
    rcases realizationMap_surjective X z with ⟨x, rfl⟩
    rw [spectrumMap_algebraMap_realizationMap] at hz
    exact ⟨x, realizationMap_injective X' hz⟩
  · rcases realizationMap_surjective X' z' with ⟨y', rfl⟩
    rcases hsurj y' with ⟨x, rfl⟩
    exact ⟨realizationMap x, spectrumMap_algebraMap_realizationMap ψ x⟩

/-- Contravariant bijection (`1-1` correspondence) between orthomodular lattice homomorphisms
$\mathfrak{A} \to \mathfrak{A}'$ and continuous weak $p$-morphisms
$\mathscr{S}_0(\mathfrak{A}') \to \mathscr{S}_0(\mathfrak{A})$. -/
@[expose] noncomputable def omlHomEquivWeakPMorphism (A A' : Type*) [ComplOrthomodularLattice A]
    [ComplOrthomodularLattice A'] :
    OMLHom A A' ≃ WeakPMorphism (FilterSpectrum A') (FilterSpectrum A) where
  toFun := spectrumMap
  invFun ψ :=
    (repOMLIso A').symm.toOrtholatticeHom.comp
      ((algebraMap ψ).comp (repOMLIso A).toOrtholatticeHom)
  left_inv φ := OrtholatticeHom.ext fun a ↦ by
    change (repOMLIso A').symm (algebraMap (spectrumMap φ) (repClopen a)) = φ a
    rw [algebraMap_spectrumMap_repClopen, repOMLIso_symm_repClopen]
  right_inv ψ := WeakPMorphism.ext fun x ↦ FilterSpectrum.ext fun a ↦ by
    change (repOMLIso A').symm (algebraMap ψ (repClopen a)) ∈ x ↔ a ∈ ψ x
    rw [← mem_repClopen_iff, repClopen_repOMLIso_symm, mem_algebraMap_iff, mem_repClopen_iff]
/-- Forward application of `omlHomEquivWeakPMorphism` equals `spectrumMap`. -/
@[simp, grind =] lemma omlHomEquivWeakPMorphism_apply {A A' : Type*} [ComplOrthomodularLattice A]
    [ComplOrthomodularLattice A'] (φ : OMLHom A A') :
    omlHomEquivWeakPMorphism A A' φ = spectrumMap φ := rfl

/-- `spectrumMap` is bijective on hom-sets (fullness and faithfulness of $\mathscr{S}_F$). -/
theorem spectrumMap_bijective (A A' : Type*) [ComplOrthomodularLattice A]
    [ComplOrthomodularLattice A'] :
    Function.Bijective (spectrumMap (A := A) (A' := A')) :=
  (omlHomEquivWeakPMorphism A A').bijective
/-- `spectrumMap` is injective on hom-sets (faithfulness of $\mathscr{S}_F$). -/
theorem spectrumMap_injective (A A' : Type*) [ComplOrthomodularLattice A]
    [ComplOrthomodularLattice A'] :
    Function.Injective (spectrumMap (A := A) (A' := A')) := (spectrumMap_bijective A A').1
/-- `spectrumMap` is surjective on hom-sets (fullness of $\mathscr{S}_F$). -/
theorem spectrumMap_surjective (A A' : Type*) [ComplOrthomodularLattice A]
    [ComplOrthomodularLattice A'] :
    Function.Surjective (spectrumMap (A := A) (A' := A')) := (spectrumMap_bijective A A').2

/-- Contravariant bijection (`1-1` correspondence) between continuous weak $p$-morphisms
$\mathcal{X} \to \mathcal{X}'$ and orthomodular lattice homomorphisms
$\mathscr{A}_0(\mathcal{X}') \to \mathscr{A}_0(\mathcal{X})$. -/
@[expose] noncomputable def weakPMorphismEquivOMLHom (X X' : Type*) [TopologicalSpace X]
    [OrthomodularSpace X] [TopologicalSpace X'] [OrthomodularSpace X'] :
    WeakPMorphism X X' ≃ OMLHom (ClopenOrthoStable X') (ClopenOrthoStable X) where
  toFun := algebraMap
  invFun φ :=
    (realizationRelHomeomorph X').symm.toWeakPMorphism.comp
      ((spectrumMap φ).comp (realizationRelHomeomorph X).toWeakPMorphism)
  left_inv ψ := WeakPMorphism.ext fun x ↦ by
    apply realizationMap_injective X'
    have happ : realizationMap ((realizationRelHomeomorph X').symm
        (spectrumMap (algebraMap ψ) (realizationMap x))) =
        spectrumMap (algebraMap ψ) (realizationMap x) :=
      (realizationRelHomeomorph X').apply_symm_apply _
    change realizationMap ((realizationRelHomeomorph X').symm
      (spectrumMap (algebraMap ψ) (realizationMap x))) = realizationMap (ψ x)
    rw [happ, spectrumMap_algebraMap_realizationMap]
  right_inv φ := OrtholatticeHom.ext fun U ↦ ClopenOrthoStable.ext fun x ↦ by
    have happ : realizationMap ((realizationRelHomeomorph X').symm
        (spectrumMap φ (realizationMap x))) = spectrumMap φ (realizationMap x) :=
      (realizationRelHomeomorph X').apply_symm_apply _
    change (realizationRelHomeomorph X').symm (spectrumMap φ (realizationMap x)) ∈ U ↔ x ∈ φ U
    rw [← mem_realizationMap_iff, happ, mem_spectrumMap_iff, mem_realizationMap_iff]
/-- Forward application of `weakPMorphismEquivOMLHom` equals `algebraMap`. -/
@[simp, grind =] lemma weakPMorphismEquivOMLHom_apply {X X' : Type*} [TopologicalSpace X]
    [OrthomodularSpace X] [TopologicalSpace X'] [OrthomodularSpace X'] (ψ : WeakPMorphism X X') :
    weakPMorphismEquivOMLHom X X' ψ = algebraMap ψ := rfl

/-- `algebraMap` is bijective on hom-sets (fullness and faithfulness of $\mathscr{A}_F$). -/
theorem algebraMap_bijective (X X' : Type*) [TopologicalSpace X] [OrthomodularSpace X]
    [TopologicalSpace X'] [OrthomodularSpace X'] :
    Function.Bijective (algebraMap (X := X) (X' := X')) :=
  (weakPMorphismEquivOMLHom X X').bijective
/-- `algebraMap` is injective on hom-sets (faithfulness of $\mathscr{A}_F$). -/
theorem algebraMap_injective (X X' : Type*) [TopologicalSpace X] [OrthomodularSpace X]
    [TopologicalSpace X'] [OrthomodularSpace X'] :
    Function.Injective (algebraMap (X := X) (X' := X')) := (algebraMap_bijective X X').1
/-- `algebraMap` is surjective on hom-sets (fullness of $\mathscr{A}_F$). -/
theorem algebraMap_surjective (X X' : Type*) [TopologicalSpace X] [OrthomodularSpace X]
    [TopologicalSpace X'] [OrthomodularSpace X'] :
    Function.Surjective (algebraMap (X := X) (X' := X')) := (algebraMap_bijective X X').2

/-- Double-dual hom-set bijection `φ ↦ algebraMap (spectrumMap φ)` corresponding to the composite
`1-1` correspondence in the first duality diagram. -/
@[expose] noncomputable def doubleDualOMLHomEquiv (A A' : Type*) [ComplOrthomodularLattice A]
    [ComplOrthomodularLattice A'] :
    OMLHom A A' ≃
      OMLHom (ClopenOrthoStable (FilterSpectrum A)) (ClopenOrthoStable (FilterSpectrum A')) :=
  (omlHomEquivWeakPMorphism A A').trans
    (weakPMorphismEquivOMLHom (FilterSpectrum A') (FilterSpectrum A))
/-- Forward application of `doubleDualOMLHomEquiv` sends `φ` to `algebraMap (spectrumMap φ)`. -/
@[simp, grind =] lemma doubleDualOMLHomEquiv_apply {A A' : Type*} [ComplOrthomodularLattice A]
    [ComplOrthomodularLattice A'] (φ : OMLHom A A') :
    doubleDualOMLHomEquiv A A' φ = algebraMap (spectrumMap φ) := rfl

/-- Double-dual hom-set bijection `ψ ↦ spectrumMap (algebraMap ψ)` corresponding to the composite
`1-1` correspondence in the second duality diagram. -/
@[expose] noncomputable def doubleDualWeakPMorphismEquiv (X X' : Type*) [TopologicalSpace X]
    [OrthomodularSpace X] [TopologicalSpace X'] [OrthomodularSpace X'] :
    WeakPMorphism X X' ≃
      WeakPMorphism (FilterSpectrum (ClopenOrthoStable X))
        (FilterSpectrum (ClopenOrthoStable X')) :=
  (weakPMorphismEquivOMLHom X X').trans
    (omlHomEquivWeakPMorphism (ClopenOrthoStable X') (ClopenOrthoStable X))
/-- Forward application of `doubleDualWeakPMorphismEquiv` sends `ψ` to
`spectrumMap (algebraMap ψ)`. -/
@[simp, grind =] lemma doubleDualWeakPMorphismEquiv_apply {X X' : Type*} [TopologicalSpace X]
    [OrthomodularSpace X] [TopologicalSpace X'] [OrthomodularSpace X'] (ψ : WeakPMorphism X X') :
    doubleDualWeakPMorphismEquiv X X' ψ = spectrumMap (algebraMap ψ) := rfl

/-- Functorial topological duality between orthomodular lattices and orthomodular spaces:
categorical equivalence $\mathbb{OML}^{\mathrm{op}} \simeq \mathbb{OMS}$ implemented by
$\mathscr{S}_F$ and $\mathscr{A}_F$. -/
@[expose] noncomputable def omlOpEquivOMS : OMLCat.{u}ᵒᵖ ≌ OMSCat.{u} where
  functor := spectrumFunctorOp
  inverse := algebraFunctorToOp
  unitIso := NatIso.ofComponents
    (fun A ↦ (OMLCat.Iso.mk (repOMLIso A.unop)).op.symm)
    (fun {A B} f ↦ Quiver.Hom.unop_inj <| OMLCat.ext fun U ↦ by
      let U' : ClopenOrthoStable (FilterSpectrum B.unop) := U
      apply EquivLike.injective (repOMLIso A.unop)
      change repClopen (f.unop.hom ((repOMLIso B.unop).symm U')) =
        repClopen ((repOMLIso A.unop).symm (algebraMap (spectrumMap f.unop.hom) U'))
      rw [repClopen_naturality, repClopen_repOMLIso_symm, repClopen_repOMLIso_symm])
  counitIso := NatIso.ofComponents
    (fun X ↦ (OMSCat.Iso.mk (realizationRelHomeomorph X)).symm)
    (fun {X Y} f ↦ OMSCat.ext fun z ↦ by
      let z' : FilterSpectrum (ClopenOrthoStable X) := z
      apply realizationMap_injective Y
      have hY : realizationMap ((realizationRelHomeomorph Y).symm
          (spectrumMap (algebraMap f.hom) z')) = spectrumMap (algebraMap f.hom) z' :=
        (realizationRelHomeomorph Y).apply_symm_apply _
      have hX : realizationMap ((realizationRelHomeomorph X).symm z') = z' :=
        (realizationRelHomeomorph X).apply_symm_apply z'
      change realizationMap ((realizationRelHomeomorph Y).symm
          (spectrumMap (algebraMap f.hom) z')) =
        realizationMap (f.hom ((realizationRelHomeomorph X).symm z'))
      rw [hY, realizationMap_naturality, hX])
  functor_unitIso_comp A := OMSCat.ext fun x ↦ by
    let x' : FilterSpectrum A.unop := x
    let Q : FilterSpectrum (ClopenOrthoStable (FilterSpectrum A.unop)) :=
      spectrumMap (repOMLIso A.unop).symm.toOrtholatticeHom x'
    apply realizationMap_injective (FilterSpectrum A.unop)
    have hQ : realizationMap ((realizationRelHomeomorph (FilterSpectrum A.unop)).symm Q) = Q :=
      (realizationRelHomeomorph (FilterSpectrum A.unop)).apply_symm_apply Q
    change realizationMap ((realizationRelHomeomorph (FilterSpectrum A.unop)).symm Q) =
      realizationMap x'
    rw [hQ]
    ext U
    change (repOMLIso A.unop).symm U ∈ x' ↔ x' ∈ U
    rw [← mem_repClopen_iff, repClopen_repOMLIso_symm]

/-- Forward functor of `omlOpEquivOMS` is `spectrumFunctorOp`. -/
@[simp] lemma omlOpEquivOMS_functor : omlOpEquivOMS.{u}.functor = spectrumFunctorOp := rfl
/-- Inverse functor of `omlOpEquivOMS` is `algebraFunctorToOp`. -/
@[simp] lemma omlOpEquivOMS_inverse : omlOpEquivOMS.{u}.inverse = algebraFunctorToOp := rfl

/-- Symmetric presentation of functorial topological duality: categorical equivalence
$\mathbb{OMS}^{\mathrm{op}} \simeq \mathbb{OML}$ implemented by $\mathscr{A}_F$ and
$\mathscr{S}_F$. -/
@[expose] noncomputable def omsOpEquivOML : OMSCat.{u}ᵒᵖ ≌ OMLCat.{u} where
  functor := algebraFunctorOp
  inverse := spectrumFunctorToOp
  unitIso := NatIso.ofComponents
    (fun X ↦ (OMSCat.Iso.mk (realizationRelHomeomorph X.unop)).op.symm)
    (fun {X Y} f ↦ Quiver.Hom.unop_inj <| OMSCat.ext fun z ↦ by
      let z' : FilterSpectrum (ClopenOrthoStable Y.unop) := z
      apply realizationMap_injective X.unop
      have hX : realizationMap ((realizationRelHomeomorph X.unop).symm
          (spectrumMap (algebraMap f.unop.hom) z')) = spectrumMap (algebraMap f.unop.hom) z' :=
        (realizationRelHomeomorph X.unop).apply_symm_apply _
      have hY : realizationMap ((realizationRelHomeomorph Y.unop).symm z') = z' :=
        (realizationRelHomeomorph Y.unop).apply_symm_apply z'
      change realizationMap (f.unop.hom ((realizationRelHomeomorph Y.unop).symm z')) =
        realizationMap ((realizationRelHomeomorph X.unop).symm
          (spectrumMap (algebraMap f.unop.hom) z'))
      rw [realizationMap_naturality, hY, hX])
  counitIso := NatIso.ofComponents
    (fun A ↦ (OMLCat.Iso.mk (repOMLIso A)).symm)
    (fun {A B} f ↦ OMLCat.ext fun U ↦ by
      let U' : ClopenOrthoStable (FilterSpectrum A) := U
      apply EquivLike.injective (repOMLIso B)
      change repClopen ((repOMLIso B).symm (algebraMap (spectrumMap f.hom) U')) =
        repClopen (f.hom ((repOMLIso A).symm U'))
      rw [repClopen_repOMLIso_symm, repClopen_naturality, repClopen_repOMLIso_symm])
  functor_unitIso_comp X := OMLCat.ext fun U ↦ by
    let U' : ClopenOrthoStable X.unop := U
    let W : ClopenOrthoStable (FilterSpectrum (ClopenOrthoStable X.unop)) :=
      algebraMap (realizationRelHomeomorph X.unop).symm.toWeakPMorphism U'
    apply EquivLike.injective (repOMLIso (ClopenOrthoStable X.unop))
    change repClopen ((repOMLIso (ClopenOrthoStable X.unop)).symm W) = repClopen U'
    rw [repClopen_repOMLIso_symm]
    ext z
    have hz : realizationMap ((realizationRelHomeomorph X.unop).symm z) = z :=
      (realizationRelHomeomorph X.unop).apply_symm_apply z
    change (realizationRelHomeomorph X.unop).symm z ∈ U' ↔ U' ∈ z
    rw [← mem_realizationMap_iff, hz]

/-- Forward functor of `omsOpEquivOML` is `algebraFunctorOp`. -/
@[simp] lemma omsOpEquivOML_functor : omsOpEquivOML.{u}.functor = algebraFunctorOp := rfl
/-- Inverse functor of `omsOpEquivOML` is `spectrumFunctorToOp`. -/
@[simp] lemma omsOpEquivOML_inverse : omsOpEquivOML.{u}.inverse = spectrumFunctorToOp := rfl

/-! ### Concrete non-vacuity witnesses -/

/-- Underlying map of the canonical orthomodular lattice embedding
$\mathrm{O}_{2 \times 2} \hookrightarrow \mathrm{OML}_6$ identifying the Boolean subalgebra
$\{0, a, -a, 1\}$ inside the six-element Chinese-lantern orthomodular lattice. -/
@[expose] def embedO2x2ToOML6Fun : LatticeO2x2 → LatticeOML6
  | .bot => .bot
  | .a => .a
  | .aCompl => .negA
  | .top => .top

/-- Non-trivial orthomodular lattice homomorphism $\mathrm{O}_{2 \times 2} \hookrightarrow
\mathrm{OML}_6$. -/
@[expose] def embedO2x2ToOML6 : OMLHom LatticeO2x2 LatticeOML6 :=
  omlHomOfReduced embedO2x2ToOML6Fun
    (fun x y ↦ by cases x <;> cases y <;> decide)
    (fun x ↦ by cases x <;> rfl)
    rfl

/-- `embedO2x2ToOML6` is injective. -/
theorem embedO2x2ToOML6_injective : Function.Injective embedO2x2ToOML6 := by
  intro x y h; cases x <;> cases y <;> cases h <;> rfl

/-- `embedO2x2ToOML6` is strictly non-surjective (`LatticeOML6.b` lies outside its range). -/
theorem embedO2x2ToOML6_not_surjective : ¬ Function.Surjective embedO2x2ToOML6 := by
  intro hsurj; rcases hsurj LatticeOML6.b with ⟨x, hx⟩; cases x <;> nomatch hx

/-- The dual continuous weak $p$-morphism
$\mathscr{S}_1(\mathrm{embedO2x2ToOML6}) \colon \mathscr{S}_0(\mathrm{OML}_6) \to
\mathscr{S}_0(\mathrm{O}_{2 \times 2})$ is surjective. -/
theorem spectrumMap_embedO2x2ToOML6_surjective :
    Function.Surjective (spectrumMap embedO2x2ToOML6) :=
  (spectrumMap_surjective_iff_injective embedO2x2ToOML6).mpr embedO2x2ToOML6_injective

/-- The dual continuous weak $p$-morphism $\mathscr{S}_1(\mathrm{embedO2x2ToOML6})$ is strictly
non-injective, collapsing `principal b` and `principal negB` to `⊥`. -/
theorem spectrumMap_embedO2x2ToOML6_not_injective :
    ¬ Function.Injective (spectrumMap embedO2x2ToOML6) := by
  intro hinj
  have heq : spectrumMap embedO2x2ToOML6 (FilterSpectrum.principal LatticeOML6.b) =
      spectrumMap embedO2x2ToOML6 (FilterSpectrum.principal LatticeOML6.negB) := by
    ext u
    rw [mem_spectrumMap_iff, mem_spectrumMap_iff, FilterSpectrum.mem_principal,
      FilterSpectrum.mem_principal]
    cases u <;> decide
  have hne : FilterSpectrum.principal LatticeOML6.b ≠ FilterSpectrum.principal LatticeOML6.negB :=
    fun h ↦ by cases FilterSpectrum.principal_inj.mp h
  exact hne (hinj heq)

/-- Bundled object of `OMLCat.{0}` given by the non-distributive projection lattice of closed
subspaces of $\ell^2(\mathbb{N}, \mathbb{C})$. -/
@[expose] noncomputable def hilbertLpOMLObj : OMLCat.{0} :=
  OMLCat.of (ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2))

/-- Bundled object of `OMSCat.{0}` given by the dual orthomodular Stone space of the projection
lattice of $\ell^2(\mathbb{N}, \mathbb{C})$. -/
@[expose] noncomputable def hilbertLpOMSObj : OMSCat.{0} :=
  spectrumFunctorOp.obj (Opposite.op hilbertLpOMLObj)

/-- Joint non-vacuity witness for `OMLCat.{0}`, `OMSCat.{0}`, non-isomorphic morphisms under
`spectrumFunctorOp` and `algebraFunctorToOp`, and the infinite-dimensional Hilbert projection
lattice object under `omlOpEquivOMS`. -/
theorem duality_nonvacuity_witnesses :
    (Function.Injective embedO2x2ToOML6 ∧ ¬ Function.Surjective embedO2x2ToOML6) ∧
      (Function.Surjective (spectrumMap embedO2x2ToOML6) ∧
        ¬ Function.Injective (spectrumMap embedO2x2ToOML6)) ∧
      Nonempty (Opposite.op hilbertLpOMLObj ≅
        (omlOpEquivOMS.functor ⋙ omlOpEquivOMS.inverse).obj (Opposite.op hilbertLpOMLObj)) ∧
      Nonempty ((omlOpEquivOMS.inverse ⋙ omlOpEquivOMS.functor).obj hilbertLpOMSObj ≅
        hilbertLpOMSObj) :=
  ⟨⟨embedO2x2ToOML6_injective, embedO2x2ToOML6_not_surjective⟩,
   ⟨spectrumMap_embedO2x2ToOML6_surjective, spectrumMap_embedO2x2ToOML6_not_injective⟩,
   ⟨omlOpEquivOMS.unitIso.app (Opposite.op hilbertLpOMLObj)⟩,
   ⟨omlOpEquivOMS.counitIso.app hilbertLpOMSObj⟩⟩

end Papers.arxiv_2208_07430
