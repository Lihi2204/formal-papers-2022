module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "Sets completely separated
   by functions in Bishop Set Theory", arXiv:2208.07826, https://arxiv.org/abs/2208.07826.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2208_07826.EmbeddingLemma
public import Papers.arxiv_2208_07826.FamiliesCompletelySeparated
public import Papers.arxiv_2208_07826.StoneCech

/-!
# A Set-Theoretic Tychonoff Embedding Theorem

This module formalizes the dual completely separated set, the contravariant dual functor, and
the set-theoretic Tychonoff embedding theorem from Section 7 of Iosif
Petrakis, *Sets completely separated by functions in Bishop Set Theory* (`arXiv:2208.07826`):
the dual `\mathbf{X}^* = (F, =_F, \neq_F; \widehat{X})` and `\mathrm{Dual} :
\mathbf{FunSpace}^{\mathrm{op}} → \mathbf{SetAffine}`, the double-dual
isomorphism `(X; F) \cong (\widehat{X}; \widehat{F})` for separating function spaces
(together with counterexamples showing separation is necessary, both for empty and inhabited
function sets), the constant family over `\mathbf{X}^*` and `\mathbf{R}^F ∈
\mathbf{SetComplSep}`, and both directions of the Tychonoff embedding theorem, instantiated on
metric spaces.

## Main declarations

- `FunctionSpace.evalFun`, `FunctionSpace.dualSepSet`, `FunctionSpace.dual`,
  `FunctionSpace.dualMap`, `dualFunctor`: the dual completely separated set `\mathbf{X}^*` and
  contravariant functor `\mathrm{Dual} : \mathbf{FunSpace}^{\mathrm{op}} → \mathbf{SetAffine}`.
- `FunctionSpace.doubleDual`, `SepFunctionSpace.doubleDualIso`,
  `not_nonempty_iso_doubleDual_boolEmpty`, `not_nonempty_iso_doubleDual_boolConst`: double-dual
  identification `(X; F) \cong (\widehat{X}; \widehat{F})` on separating function spaces and
  counterexamples when `F` is non-separating (`main.tex:3080-3083`).
- `dualRealConstFamily`, `powReal`: the constant family `\mathbf{R}` over `\mathbf{X}^*` and
  `\mathbf{R}^F ∈ \mathbf{SetComplSep}`.
- `tychonoffEvalSection`, `tychonoffEvalMap`, `tychonoffEvalAffine`,
  `tychonoffEmbedding_of_isTight`, `tychonoffEmbedding_of_isSeparating`,
  `isTight_inducedBy_of_affine_embedding`, `isSeparating_of_affine_embedding`: the
  set-theoretic Tychonoff embedding theorem.
- `metricTychonoffAffineEmbedding`, `prodRealTychonoffAffineEmbedding`: concrete
  intended-domain instantiations on metric spaces and `ℝ × ℝ`.

## Source correspondence

-  (`main.tex:3069-3078`): `FunctionSpace.dual`, `FunctionSpace.dualSepSet`,
  `dualFunctor`.
- `main.tex:3080-3083`: `FunctionSpace.doubleDual`, `SepFunctionSpace.doubleDualIso`,
  `not_nonempty_iso_doubleDual_boolEmpty`, `not_nonempty_iso_doubleDual_boolConst`.
-  (`main.tex:3085-3105`): `dualRealConstFamily` (`(i)`), `powReal`
  (`(ii)`).
-  (`main.tex:3118-3174`): `tychonoffEmbedding_of_isTight` (`(i)`),
  `tychonoffEmbedding_of_isSeparating` (`(i)`), `isTight_inducedBy_of_affine_embedding` (`(ii)`),
  `isSeparating_of_affine_embedding` (`(ii)`).

## Formalization Notes

- Section 7 prose (`main.tex:3080-3083`) states for a general function space `(X, =_X; F)` that
  `(X, =_X; F)` is isomorphic to `(\widehat{X}, =_{\widehat{X}}; \widehat{F})` in
  `\mathbf{FunSpace}` via `x ↦ \widehat{x}` and `\widehat{x} ↦ x`. When `F` does not separate
  points of `X`, `\widehat{x} ↦ x` fails to preserve equality; for both
  `boolEmptyFunSpace = (\mathrm{Bool}, =; \emptyset)` and the inhabited constant function space
  `boolConstFunSpace = (\mathrm{Bool}, =; \mathrm{Const}(\mathrm{Bool}))`, the double dual is a
  subsingleton so no isomorphism exists in `\mathbf{FunSpace}`
  (`not_nonempty_iso_doubleDual_boolEmpty`, `not_nonempty_iso_doubleDual_boolConst`). Repaired on
  `SepFunctionSpace` (`SepFunctionSpace.doubleDualIso`).
-/

@[expose] public section

namespace Papers.arxiv_2208_07826

open PaperLib.Topology

universe u v

/-! ### 1. Definition : dual completely separated set and functor -/

namespace FunctionSpace

/-- Point evaluation functional `\widehat{x} : F → ℝ`, `\widehat{x}(f) := f(x)`. -/
def evalFun (X : FunctionSpace.{u}) (x : X) :
    BishopFun (X.funSet.asIneqSet X.toBishopSet IneqSet.real).toBishopSet BishopSet.real where
  toFun f := f.1 x
  map_rel' _ _ h := h x

@[simp]
lemma evalFun_apply (X : FunctionSpace.{u}) (x : X) (f : X.funSet) :
    X.evalFun x f = f.1 x := rfl

/-- Evaluation separating set `\widehat{X} := \{\widehat{x} \mid x ∈ X\} \subseteq
\mathbb{F}(F)`. -/
def dualSepSet (X : FunctionSpace.{u}) :
    RealFunSet (X.funSet.asIneqSet X.toBishopSet IneqSet.real).toBishopSet :=
  RealFunSet.ofSet {u | ∃ x : X, ∀ f : X.funSet, u f = f.1 x}

@[simp]
lemma mem_dualSepSet (X : FunctionSpace.{u})
    (u : BishopFun (X.funSet.asIneqSet X.toBishopSet IneqSet.real).toBishopSet BishopSet.real) :
    u ∈ X.dualSepSet ↔ ∃ x : X, ∀ f : X.funSet, u f = f.1 x := Iff.rfl

/-- The dual completely separated set `\mathbf{X}^* := (F, =_F, \neq_F; \widehat{X})`
associated to a function space `(X, =_X; F)`. -/
def dual (X : FunctionSpace.{u}) : ComplSepSet.{u} where
  toIneqSet := X.funSet.asIneqSet X.toBishopSet IneqSet.real
  sepSet := X.dualSepSet
  ne_iff_induced' f g := by
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨X.evalFun x, ⟨x, fun _ ↦ rfl⟩, hx⟩
    · rintro ⟨u, ⟨x, hx⟩, hne⟩
      have hne' := (IneqSet.real_ne (u f) (u g)).mp hne
      rw [hx f, hx g] at hne'
      exact ⟨x, (IneqSet.real_ne _ _).mpr hne'⟩
  tight_induced' f g heq x := heq (X.evalFun x) ⟨x, fun _ ↦ rfl⟩

/-- Pullback affine arrow `h^* : \mathbf{Y}^* → \mathbf{X}^*`, `g ↦ g \circ h`, induced by
`h : X → Y` in `\mathbf{FunSpace}`. -/
def dualMap {X Y : FunctionSpace.{u}} (h : FunctionSpace.AffineFun X Y) :
    Papers.arxiv_2208_07826.AffineFun Y.dual X.dual where
  toBishopFun :=
    { toFun := fun g ↦ ⟨g.1.comp h.toBishopFun, h.affine g.2⟩
      map_rel' := fun _ _ hrel x ↦ hrel (h x) }
  affine' u hu := by
    rcases hu with ⟨x, hx⟩
    refine ⟨h x, fun g ↦ ?_⟩
    change u ⟨g.1.comp h.toBishopFun, h.affine g.2⟩ = g.1 (h x)
    exact hx ⟨g.1.comp h.toBishopFun, h.affine g.2⟩

@[simp]
lemma dualMap_apply {X Y : FunctionSpace.{u}} (h : FunctionSpace.AffineFun X Y)
    (g : Y.dual) (x : X) :
    (dualMap h g).1 x = g.1 (h x) := rfl

end FunctionSpace

/-- The contravariant dual functor `\mathrm{Dual} : \mathbf{FunSpace}^{\mathrm{op}} →
\mathbf{SetAffine}`. -/
def dualFunctor : CategoryTheory.Functor FunctionSpace.{u}ᵒᵖ AffineSet.{u} where
  obj X := AffineSet.mk X.unop.dual
  map {X _Y} (h : X ⟶ _Y) := Quotient.liftOn h.unop
    (fun h' ↦ (AffineHom.mk (FunctionSpace.dualMap h') :
      AffineHom X.unop.dual _Y.unop.dual))
    (fun _ _ hr ↦ Quotient.sound fun g x ↦ g.1.map_rel (hr x))
  map_id _ := Quotient.sound fun _ _ ↦ rfl
  map_comp {_X _Y _Z} f g := by
    rcases Quotient.exists_rep f.unop with ⟨f'', hf''⟩
    rcases Quotient.exists_rep g.unop with ⟨g'', hg''⟩
    have hunop :
        (CategoryTheory.CategoryStruct.comp f g).unop =
          CategoryTheory.CategoryStruct.comp g.unop f.unop := rfl
    change Quotient.liftOn (CategoryTheory.CategoryStruct.comp f g).unop _ _ =
      AffineHom.comp (Quotient.liftOn f.unop _ _) (Quotient.liftOn g.unop _ _)
    rw [hunop, ← hf'', ← hg'']
    exact Quotient.sound fun _ _ ↦ rfl

/-! ### 2. Double-dual identification (`main.tex:3080-3083`) and erratum witnesses -/

namespace FunctionSpace

/-- The double-dual function space `(\widehat{X}, =_{\widehat{X}}; \widehat{F})`
(`main.tex:3080-3083`). -/
def doubleDual (X : FunctionSpace.{u}) : FunctionSpace.{u} where
  toBishopSet := (X.dualSepSet.asIneqSet _ IneqSet.real).toBishopSet
  funSet := RealFunSet.ofSet {φ | ∃ f : X.funSet, ∀ u : X.dualSepSet, φ u = u.1 f}

end FunctionSpace

/-- Repaired double-dual isomorphism `main.tex:3080-3083`: for any separating function space
`(X, =_X; F)`, `(X, =_X; F)` is isomorphic to `(\widehat{X}, =_{\widehat{X}}; \widehat{F})`
in `\mathbf{FunSpace}`. -/
noncomputable def SepFunctionSpace.doubleDualIso (X : SepFunctionSpace.{u}) :
    X.toFunctionSpace ≅ X.toFunctionSpace.doubleDual where
  hom := FunctionSpace.Hom.mk
    { toBishopFun :=
        { toFun := fun x ↦ ⟨X.toFunctionSpace.evalFun x, ⟨x, fun _ ↦ rfl⟩⟩
          map_rel' := fun _ _ hrel f ↦ f.1.map_rel hrel }
      affine' := fun φ hφ ↦ by
        rcases hφ with ⟨f, hf⟩
        exact X.toFunctionSpace.funSet.mem_of_rel f.2 fun x ↦
          (hf ⟨X.toFunctionSpace.evalFun x, ⟨x, fun _ ↦ rfl⟩⟩).symm }
  inv := FunctionSpace.Hom.mk
    { toBishopFun :=
        { toFun := fun u ↦ Classical.choose u.2
          map_rel' := fun u v huv ↦ X.isSeparating' fun f hf ↦ by
            have hu := Classical.choose_spec u.2 ⟨f, hf⟩
            have hv := Classical.choose_spec v.2 ⟨f, hf⟩
            exact hu.symm.trans ((huv ⟨f, hf⟩).trans hv) }
      affine' := fun f hf ↦ ⟨⟨f, hf⟩, fun u ↦ (Classical.choose_spec u.2 ⟨f, hf⟩).symm⟩ }
  hom_inv_id := Quotient.sound fun x ↦ X.isSeparating' fun f hf ↦ by
    let u : X.toFunctionSpace.dualSepSet := ⟨X.toFunctionSpace.evalFun x, ⟨x, fun _ ↦ rfl⟩⟩
    exact (Classical.choose_spec u.2 ⟨f, hf⟩).symm
  inv_hom_id := Quotient.sound fun u f ↦
    (Classical.choose_spec u.2 f).symm

/-- Counterexample for `main.tex:3080-3083` without point separation:
`boolEmptyFunSpace` is not isomorphic in `\mathbf{FunSpace}` to its double dual
`(\widehat{\mathrm{Bool}}, =_{\widehat{\mathrm{Bool}}}; \widehat{\emptyset})`. -/
theorem not_nonempty_iso_doubleDual_boolEmpty :
    IsEmpty (boolEmptyFunSpace ≅ boolEmptyFunSpace.doubleDual) := by
  refine ⟨fun iso ↦ ?_⟩
  have hsub : Subsingleton boolEmptyFunSpace.doubleDual := ⟨fun u v ↦ by
    apply Subtype.ext
    apply DFunLike.ext
    intro f
    exact False.elim f.2⟩
  induction hhom : iso.hom using Quotient.inductionOn with | _ hom' =>
  induction hinv : iso.inv using Quotient.inductionOn with | _ inv' =>
  have hid : FunctionSpace.Hom.comp iso.hom iso.inv =
      CategoryTheory.CategoryStruct.id boolEmptyFunSpace := iso.hom_inv_id
  rw [hhom, hinv] at hid
  have hpt := Quotient.exact hid
  have htr : inv' (hom' true) = true := hpt true
  have hfa : inv' (hom' false) = false := hpt false
  have heq : hom' true = hom' false := Subsingleton.elim _ _
  rw [heq, hfa] at htr
  exact Bool.noConfusion htr

/-- Inhabited-function-set counterexample for `main.tex:3080-3083`: for the discrete two-point
space equipped with the inhabited constant function set `\mathrm{Const}(\mathrm{Bool})`, all
elements of `boolConstFunSpace.doubleDual` are equal, so no isomorphism exists in
`\mathbf{FunSpace}`. -/
theorem not_nonempty_iso_doubleDual_boolConst :
    IsEmpty (boolConstFunSpace ≅ boolConstFunSpace.doubleDual) := by
  refine ⟨fun iso ↦ ?_⟩
  have hsub : Subsingleton boolConstFunSpace.doubleDual := ⟨fun u v ↦ by
    apply Subtype.ext
    apply DFunLike.ext
    intro f
    rcases u.2 with ⟨x, hx⟩
    rcases v.2 with ⟨y, hy⟩
    rcases f.2 with ⟨c, hc⟩
    rw [hx f, hy f, hc x, hc y]⟩
  induction hhom : iso.hom using Quotient.inductionOn with | _ hom' =>
  induction hinv : iso.inv using Quotient.inductionOn with | _ inv' =>
  have hid : FunctionSpace.Hom.comp iso.hom iso.inv =
      CategoryTheory.CategoryStruct.id boolConstFunSpace := iso.hom_inv_id
  rw [hhom, hinv] at hid
  have hpt := Quotient.exact hid
  have htr : inv' (hom' true) = true := hpt true
  have hfa : inv' (hom' false) = false := hpt false
  have heq : hom' true = hom' false := Subsingleton.elim _ _
  rw [heq, hfa] at htr
  exact Bool.noConfusion htr

/-! ### 3. Remark : `\mathbf{R}^F ∈ \mathbf{SetComplSep}` -/

/-- Remark `(i)`: the constant family
`(\mathbf{R}; \{\mathrm{id}_{\mathbb{R}}\})` over the dual completely separated set `\mathbf{X}^*`.
-/
abbrev dualRealConstFamily (X : FunctionSpace.{u}) :
    ComplSepFamily.{u, 0} X.dual :=
  ComplSepFamily.const X.dual ComplSepSet.real

/-- Remark `(ii)`: `\mathbf{R}^F := \prod_{f \in F} \mathbf{R}` as a
completely separated set in `\mathbf{SetComplSep}`. -/
def powReal (X : FunctionSpace.{u}) : ComplSepSet.{u} :=
  (dualRealConstFamily X).pi

@[simp]
lemma powReal_rel_iff (X : FunctionSpace.{u}) (Θ Θ' : powReal X) :
    Θ ≈ Θ' ↔ ∀ f : X.dual, Θ.1 f = Θ'.1 f := Iff.rfl

@[simp]
lemma powReal_ne_iff (X : FunctionSpace.{u}) (Θ Θ' : powReal X) :
    (powReal X).toIneqSet.ne Θ Θ' ↔ ∃ f : X.dual, IneqSet.real.ne (Θ.1 f) (Θ'.1 f) := Iff.rfl

/-! ### 4. Theorem : Tychonoff embedding theorem -/

/-- The canonical dependent section `H(F) ∈ \prod_{f \in F} \mathbb{F}(X, ℝ)` defined by
`H(F)_f := f` (`main.tex:3135-3139`). -/
def tychonoffEvalSection (X : FunctionSpace.{u}) :
    (IneqFamily.homFamily X.toBishopSet (dualRealConstFamily X).toIneqFamily).pi where
  val f := f.1
  property _ _ hfg x := (hfg x).symm

/-- The canonical evaluation map `e^{H(F)} : X → \mathbb{R}^F`, `[e^{H(F)}(x)]_f := f(x)`
(`main.tex:3140-3142`). -/
def tychonoffEvalMap (X : FunctionSpace.{u}) :
    BishopFun X.toBishopSet (powReal X).toIneqSet.toBishopSet :=
  evalMap (X := IneqSet.inducedBy X.toBishopSet (Y := IneqSet.real) X.funSet)
    (I := X.dual.toIneqSet) (Λ := (dualRealConstFamily X).toIneqFamily)
    (tychonoffEvalSection X)

@[simp]
lemma tychonoffEvalMap_apply (X : FunctionSpace.{u}) (x : X) (f : X.dual) :
    (tychonoffEvalMap X x).1 f = f.1 x := rfl

/-- Bundled affine map `e^{H(F)} : (X, =_X, \neq_{(X, F)}; F) → \mathbf{R}^F` when
`\neq_{(X, F)}` is tight (`(i)`). -/
def tychonoffEvalAffine (X : FunctionSpace.{u})
    (ht : (IneqSet.inducedBy X.toBishopSet (Y := IneqSet.real) X.funSet).IsTight) :
    AffineFun
      (ComplSepSet.ofInduced X.toBishopSet X.funSet
        ((isTight_inducedBy_real_iff_isSeparating X.toBishopSet X.funSet).mp ht))
      (powReal X) where
  toBishopFun := tychonoffEvalMap X
  affine' k hk := by
    rcases hk with ⟨f, φ, hφ, rfl⟩
    have hid : BishopFun.id BishopSet.real ≈ φ := (RealFunSet.mem_idSingleton φ).mp hφ
    exact X.funSet.mem_of_rel f.2 fun x ↦ hid (f.1 x)

@[simp]
lemma tychonoffEvalAffine_apply (X : FunctionSpace.{u})
    (ht : (IneqSet.inducedBy X.toBishopSet (Y := IneqSet.real) X.funSet).IsTight)
    (x : X) (f : X.dual) :
    (tychonoffEvalAffine X ht x).1 f = f.1 x := rfl

/-- Theorem `(i)`: if `\neq_{(X, F)}` is tight, then `e^{H(F)}` is an affine
embedding of `(X, =_X, \neq_{(X, F)}; F)` into `\mathbf{R}^F`. -/
theorem tychonoffEmbedding_of_isTight (X : FunctionSpace.{u})
    (ht : (IneqSet.inducedBy X.toBishopSet (Y := IneqSet.real) X.funSet).IsTight) :
    (tychonoffEvalAffine X ht).toBishopFun.IsEmbedding := by
  refine evalMap_isEmbedding_of_isSeparating
    (X := IneqSet.inducedBy X.toBishopSet (Y := IneqSet.real) X.funSet)
    (I := X.dual.toIneqSet) (Λ := (dualRealConstFamily X).toIneqFamily)
    (tychonoffEvalSection X) fun x x' heq ↦ ?_
  have hsep := (isTight_inducedBy_real_iff_isSeparating X.toBishopSet X.funSet).mp ht
  refine hsep fun f hf ↦ ?_
  exact heq (tychonoffEvalMap X) (ExtFunSet.mem_singleton.mpr (Setoid.refl _)) ⟨f, hf⟩

/-- Existence formulation of Theorem `(i)` under point separation of `F`. -/
theorem tychonoffEmbedding_of_isSeparating (X : FunctionSpace.{u})
    (hsep : X.funSet.IsSeparating) :
    ∃ e : AffineFun (ComplSepSet.ofInduced X.toBishopSet X.funSet hsep) (powReal X),
      e.toBishopFun.IsEmbedding :=
  let ht := (isTight_inducedBy_real_iff_isSeparating X.toBishopSet X.funSet).mpr hsep
  ⟨tychonoffEvalAffine X ht, tychonoffEmbedding_of_isTight X ht⟩

/-- Theorem `(ii)`: if there is an affine embedding
`e : (X, =_X; F) → (\mathbb{R}^F, =_{\mathbb{R}^F}; \bigotimes_{f \in F}
\{\mathrm{id}_{\mathbb{R}}\})`, then `\neq_{(X, F)}` is tight (so
`(X, =_X, \neq_{(X, F)}; F) ∈ \mathbf{SetComplSep}`). -/
theorem isTight_inducedBy_of_affine_embedding (X : FunctionSpace.{u})
    (e : FunctionSpace.AffineFun X (powReal X).toFunctionSpace)
    (he : e.toBishopFun.IsEmbedding) :
    (IneqSet.inducedBy X.toBishopSet (Y := IneqSet.real) X.funSet).IsTight := by
  rw [isTight_inducedBy_real_iff_isSeparating]
  intro x x' hind
  apply he
  intro f
  let prf : BishopFun (powReal X).toIneqSet.toBishopSet BishopSet.real :=
    (BishopFun.id BishopSet.real).comp
      (ComplSepFamily.piProj (dualRealConstFamily X).toIneqFamily f).toBishopFun
  have hprf : prf ∈ (powReal X).toFunctionSpace.funSet :=
    ⟨f, BishopFun.id BishopSet.real,
      (RealFunSet.mem_idSingleton _).mpr (Setoid.refl _), rfl⟩
  exact hind (prf.comp e.toBishopFun) (e.affine hprf)

/-- Separation and `ComplSepSet` corollary of Theorem `(ii)`. -/
theorem isSeparating_of_affine_embedding (X : FunctionSpace.{u})
    (e : FunctionSpace.AffineFun X (powReal X).toFunctionSpace)
    (he : e.toBishopFun.IsEmbedding) :
    X.funSet.IsSeparating :=
  (isTight_inducedBy_real_iff_isSeparating X.toBishopSet X.funSet).mp
    (isTight_inducedBy_of_affine_embedding X e he)

/-! ### 5. Concrete intended-domain witnesses on metric spaces and `ℝ × ℝ` -/

/-- Every metric space `(Z, d)` embeds affinely via Tychonoff evaluation into
`\mathbf{R}^{U_0(Z)}`. -/
theorem metricTychonoffAffineEmbedding (Z : Type u) [MetricSpace Z] :
    ∃ e : AffineFun (ComplSepSet.ofMetric Z)
      (powReal (ComplSepSet.ofMetric Z).toFunctionSpace), e.toBishopFun.IsEmbedding := by
  let X := (ComplSepSet.ofMetric Z).toFunctionSpace
  have hsep : X.funSet.IsSeparating := RealFunSet.distSet_isSeparating Z
  have ht := (isTight_inducedBy_real_iff_isSeparating X.toBishopSet X.funSet).mpr hsep
  refine ⟨⟨(tychonoffEvalAffine X ht).toBishopFun, ?_⟩, tychonoffEmbedding_of_isTight X ht⟩
  intro k hk
  exact (tychonoffEvalAffine X ht).affine hk

/-- Concrete intended-domain witness on the product metric space `ℝ × ℝ`. -/
theorem prodRealTychonoffAffineEmbedding :
    ∃ e : AffineFun (ComplSepSet.ofMetric (ℝ × ℝ))
      (powReal (ComplSepSet.ofMetric (ℝ × ℝ)).toFunctionSpace), e.toBishopFun.IsEmbedding :=
  metricTychonoffAffineEmbedding (ℝ × ℝ)

end Papers.arxiv_2208_07826
