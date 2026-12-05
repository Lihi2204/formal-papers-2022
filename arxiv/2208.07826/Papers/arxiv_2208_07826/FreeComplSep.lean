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

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Papers.arxiv_2208_07826.CompletelySeparated

/-!
# The Free Completely Separated Set

This module formalizes Section 5 of Iosif Petrakis, *Sets completely
separated by functions in Bishop Set Theory* (`arXiv:2208.07826`): the free completely
separated set `\varepsilon\mathbf{X}` on a Bishop set `(X, =_X)`, its
universal property, the quotient surjection `\varepsilon\mathbf{X} \twoheadrightarrow \mathbf{X}`
for any completely separated set `\mathbf{X}`, and the adjunction
`\mathrm{Free} \dashv \mathrm{Frg}` between `\mathbf{Set}` and `\mathbf{SetComplSep}`.

## Main declarations

- `free`, `freeInclusion`, `freeLift`, `freeLift_comp`, `freeLift_unique`: the free completely
  separated set `\varepsilon\mathbf{X}` and its universal property (,
  `(i)`).
- `freeQuotientMap`, `freeQuotientMap_isSurjective`: every completely separated set is a
  strongly extensional quotient of the free completely separated set over it
  (`(ii)`).
- `freeFunctor`, `forgetComplSepFunctor`, `freeForgetAdjunction`: the adjunction
  `\mathrm{Free} \dashv \mathrm{Frg}` (`(iii)`).

## Source correspondence

-  (`main.tex:2401-2405`): `free`.
-  (`main.tex:2411-2559`): `freeInclusion`, `freeLift`, `freeLift_comp`,
  `freeLift_unique` (`(i)`), `freeQuotientMap`, `freeQuotientMap_isSurjective` (`(ii)`),
  `freeFunctor`, `forgetComplSepFunctor`, `freeForgetAdjunction` (`(iii)`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_07826

open PaperLib.Topology

universe u v

/-! ### 1. Definition : the free completely separated set -/

/-- The free completely separated set `\varepsilon\mathbf{X} := (X, =_{(X, \mathbb{F}(X))},
\neq_{(X, \mathbb{F}(X))}; \mathbb{F}(X))` on a Bishop set `X`. -/
def free (X : BishopSet.{u}) : ComplSepSet.{u} where
  toIneqSet := IneqSet.inducedByInduced X (Y := IneqSet.real) (ExtFunSet.univ X BishopSet.real)
  sepSet := ExtFunSet.univ _ BishopSet.real
  ne_iff_induced' x x' := by
    constructor
    · rintro ⟨f, _, hne⟩
      exact ⟨{ toFun := f, map_rel' := fun _ _ h ↦ h f (ExtFunSet.mem_univ f) },
        ExtFunSet.mem_univ _, hne⟩
    · rintro ⟨f, _, hne⟩
      exact ⟨{ toFun := f
               map_rel' := fun _ _ h ↦ f.map_rel (inducedEq_of_rel (ExtFunSet.univ X _) h) },
        ExtFunSet.mem_univ _, hne⟩
  tight_induced' x x' heq f _ :=
    heq { toFun := f, map_rel' := fun _ _ h ↦ h f (ExtFunSet.mem_univ f) } (ExtFunSet.mem_univ _)

@[simp]
lemma free_rel_iff (X : BishopSet.{u}) (x x' : free X) :
    x ≈ x' ↔ inducedEq X (ExtFunSet.univ X BishopSet.real) x x' := Iff.rfl

@[simp]
lemma free_ne_iff (X : BishopSet.{u}) (x x' : free X) :
    (free X).toIneqSet.ne x x' ↔
      inducedNe X (Y := IneqSet.real) (ExtFunSet.univ X BishopSet.real) x x' := Iff.rfl

/-! ### 2. Theorem : universal property, quotient, and adjunction -/

/-- Canonical equality-preserving insertion `i_X : X → |\varepsilon\mathbf{X}|`
(`(i)`). -/
def freeInclusion (X : BishopSet.{u}) : BishopFun X (free X).toIneqSet.toBishopSet where
  toFun := id
  map_rel' _ _ h := inducedEq_of_rel (ExtFunSet.univ X BishopSet.real) h

@[simp]
lemma freeInclusion_apply (X : BishopSet.{u}) (x : X) :
    freeInclusion X x = x := rfl

/-- Universal strongly extensional lift `\varepsilon h : \varepsilon\mathbf{X} → \mathbf{Y}`
associated to `h : X → |\mathbf{Y}|` (`(i)`). -/
def freeLift {X : BishopSet.{u}} {Y : ComplSepSet.{v}}
    (h : BishopFun X Y.toIneqSet.toBishopSet) :
    StrongExtFun (free X).toIneqSet Y.toIneqSet where
  toBishopFun :=
    { toFun := h
      map_rel' := fun _ _ hxx' ↦
        Y.isSeparating fun g _ ↦ hxx' (g.comp h) (ExtFunSet.mem_univ _) }
  strongExt' x x' hne := by
    rcases (Y.ne_iff_induced (h x) (h x')).mp hne with ⟨g, _, hne_g⟩
    exact ⟨g.comp h, ExtFunSet.mem_univ _, hne_g⟩

@[simp]
lemma freeLift_apply {X : BishopSet.{u}} {Y : ComplSepSet.{v}}
    (h : BishopFun X Y.toIneqSet.toBishopSet) (x : X) :
    freeLift h x = h x := rfl

/-- Commutativity of the universal triangle `\varepsilon h \circ i_X = h`
(`(i)`). -/
theorem freeLift_comp {X : BishopSet.{u}} {Y : ComplSepSet.{v}}
    (h : BishopFun X Y.toIneqSet.toBishopSet) :
    (freeLift h).toBishopFun.comp (freeInclusion X) = h := rfl

/-- Uniqueness of `\varepsilon h` in `\mathbf{SetComplSep}` (`(i)`). -/
theorem freeLift_unique {X : BishopSet.{u}} {Y : ComplSepSet.{v}}
    (h : BishopFun X Y.toIneqSet.toBishopSet) (k : StrongExtFun (free X).toIneqSet Y.toIneqSet)
    (hk : k.toBishopFun.comp (freeInclusion X) ≈ h) :
    k ≈ freeLift h :=
  fun x ↦ hk x

/-- Theorem `(ii)`: canonical strongly extensional quotient map from
`\varepsilon\mathbf{X}` onto any completely separated set `\mathbf{X}`. -/
def freeQuotientMap (X : ComplSepSet.{u}) :
    StrongExtFun (free X.toIneqSet.toBishopSet).toIneqSet X.toIneqSet :=
  freeLift (BishopFun.id X.toIneqSet.toBishopSet)

@[simp]
lemma freeQuotientMap_apply (X : ComplSepSet.{u}) (x : X) :
    freeQuotientMap X x = x := rfl

/-- Theorem `(ii)`: `freeQuotientMap X` is surjective (and hence `\mathbf{X}`
is a quotient of `\varepsilon\mathbf{X}`). -/
theorem freeQuotientMap_isSurjective (X : ComplSepSet.{u}) :
    (freeQuotientMap X).toBishopFun.IsSurjective :=
  fun x ↦ ⟨x, Setoid.refl x⟩

/-- The free functor `\mathrm{Free} : \mathbf{Set} → \mathbf{SetComplSep}`
(`(iii)`). -/
def freeFunctor : CategoryTheory.Functor BishopSet.{u} ComplSepSet.{u} where
  obj := free
  map f := Quotient.liftOn f
    (fun f' ↦ StrongExtHom.mk (freeLift ((freeInclusion _).comp f')))
    (fun _ _ h ↦ Quotient.sound fun x ↦ inducedEq_of_rel _ (h x))
  map_id _ := Quotient.sound fun _ ↦ Setoid.refl _
  map_comp f g := Quotient.inductionOn₂ f g fun _ _ ↦ Quotient.sound fun _ ↦ Setoid.refl _

/-- The forgetful functor `\mathrm{Frg} : \mathbf{SetComplSep} → \mathbf{Set}`
(`(iii)`). -/
def forgetComplSepFunctor : CategoryTheory.Functor ComplSepSet.{u} BishopSet.{u} where
  obj X := X.toIneqSet.toBishopSet
  map h := Quotient.liftOn h (fun h' ↦ BishopHom.mk h'.toBishopFun) fun _ _ hr ↦
    Quotient.sound hr
  map_id _ := rfl
  map_comp f g := Quotient.inductionOn₂ f g fun _ _ ↦ rfl

/-- Theorem `(iii)`: `\mathrm{Free}` is left adjoint to `\mathrm{Frg}`. -/
def freeForgetAdjunction : freeFunctor.{u} ⊣ forgetComplSepFunctor.{u} :=
  CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := fun X _Y ↦
        { toFun := fun k ↦ Quotient.liftOn k
            (fun k' ↦ BishopHom.mk (k'.toBishopFun.comp (freeInclusion X)))
            (fun _ _ hk ↦ Quotient.sound fun x ↦ hk x)
          invFun := fun h ↦ Quotient.liftOn h
            (fun h' ↦ StrongExtHom.mk (freeLift h'))
            (fun _ _ hh ↦ Quotient.sound fun x ↦ hh x)
          left_inv := fun k ↦ Quotient.inductionOn k fun _ ↦ Quotient.sound fun _ ↦ Setoid.refl _
          right_inv := fun h ↦ Quotient.inductionOn h fun _ ↦ Quotient.sound fun _ ↦ Setoid.refl _ }
      homEquiv_naturality_left_symm := fun f g ↦
        Quotient.inductionOn₂ f g fun _ _ ↦ Quotient.sound fun _ ↦ Setoid.refl _
      homEquiv_naturality_right := fun f g ↦
        Quotient.inductionOn₂ f g fun _ _ ↦ Quotient.sound fun _ ↦ Setoid.refl _ }

/-! ### 3. Concrete intended-domain witness on `ℝ` -/

/-- On `BishopSet.real`, the identity `ℝ → ℝ` lifts to a strongly extensional bijection
`\varepsilon\mathbf{R} → (\mathbf{R}; \{\mathrm{id}_{\mathbb{R}}\})`. -/
theorem freeQuotientMap_real_isEmbedding :
    (freeQuotientMap ComplSepSet.real).toBishopFun.IsEmbedding := by
  intro x y hxy
  exact inducedEq_of_rel _ hxy

end Papers.arxiv_2208_07826
