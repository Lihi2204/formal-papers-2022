module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Burak Gulen, Alexander McCleary,
   "Galois Connections in Persistent Homology", arXiv:2201.06650,
   https://arxiv.org/abs/2201.06650. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Inv
public import Papers.arxiv_2201_06650.PersistenceModules

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Free Persistence Modules and Free Presentations

This module formalizes Subsection 4.1 of Gülen and McCleary,
*Galois Connections in Persistent Homology* (`arXiv:2201.06650`), under standard Lean axioms:

- **Free persistence modules and free presentations** (`main.tex:572–575`): `IsFreeFunctor` as a
  functor isomorphic to a finite direct sum `freeBiprodFunctor K gen` of principal upset modules
  $\mathbb{K}^{\uparrow a_i}$ (equivalently `freeModelFunctor K gen`), injective transition maps,
  closure under finite biproducts and Galois-connection pullbacks, constructibility on finite
  posets and bounded join-semilattices, Möbius inversion of pointwise dimensions, and
  `FreePresentation`.
- **Example 4.7**: explicit free presentation
  `exampleYFreePresentation` of `exampleYModule` by $\bigoplus_{i=1}^5 \mathbb{K}^{\uparrow a}$
  over `DiamondYPoset`.
- **Lemma 4.8**: pullback `FreePresentation.pullback` along any
  morphism in $\mathsf{PMod}$ (`PersistenceModule`).
- **Proposition 4.9**: every persistence module $M \in
  \mathsf{PMod}$ admits a constructible free presentation (`exists_freePresentation`,
  `exists_constructible_freePresentation`).
- **Example 4.11 (`main.tex:640–646`)**: counterexamples `constRealFunctor` on $\mathbb{R}$ and
  `posOpenFunctor` on $[0,\infty]$ showing that non-constructible functors need not admit free
  presentations (`not_exists_freePresentation_constReal`, `not_exists_freePresentation_posOpen`).

## Main declarations

- `Papers.arxiv_2201_06650.IsFreeFunctor`
- `Papers.arxiv_2201_06650.FreePresentation`
- `Papers.arxiv_2201_06650.exampleYFreePresentation`
- `Papers.arxiv_2201_06650.FreePresentation.pullback`
- `Papers.arxiv_2201_06650.exists_freePresentation`
- `Papers.arxiv_2201_06650.exists_constructible_freePresentation`
- `Papers.arxiv_2201_06650.constRealFunctor`, `Papers.arxiv_2201_06650.posOpenFunctor`
- `Papers.arxiv_2201_06650.not_exists_freePresentation_constReal`
- `Papers.arxiv_2201_06650.not_exists_freePresentation_posOpen`

## Source correspondence

- `main.tex` (`arXiv:2201.06650`):
  - Section 4.1 (`main.tex:572–660`, , ,
    ): `IsFreeFunctor`, `FreePresentation`,
    `exampleYFreePresentation`, `FreePresentation.pullback`, `exists_freePresentation`,
    `constRealFunctor`, `posOpenFunctor`, `not_exists_freePresentation_constReal`,
    `not_exists_freePresentation_posOpen`.

## Formalization Notes

- None in Section 4.1 beyond the standing Section 4 Galois-connection vs. Galois-insertion usage
  documented in `PersistenceModules.lean`.
-/

public section

namespace Papers.arxiv_2201_06650

open CategoryTheory CategoryTheory.Limits
open scoped ENNReal

universe u v

/-! ### 1. Free Functors and Basic Closure Properties -/

section FreePredicates

variable (K : Type u) [Field K] {P : Type v} [PartialOrder P]

/-- A functor $F : P \to \mathsf{Vec}_K$ is *free* (`main.tex:572–573`) if it is naturally
isomorphic to a finite direct sum $\bigoplus_{i \in \mathrm{Fin}\, n} \mathbb{K}^{\uparrow a_i}$
of principal upset modules. -/
def IsFreeFunctor (F : P ⥤ FGModuleCat.{u} K) : Prop :=
  ∃ (n : ℕ) (gen : Fin n → P), Nonempty (F ≅ freeBiprodFunctor K gen)

variable {K}

/-- Any functor isomorphic to a free functor is free. -/
theorem IsFreeFunctor.of_iso {F G : P ⥤ FGModuleCat.{u} K} (hF : IsFreeFunctor K F)
    (e : F ≅ G) : IsFreeFunctor K G := by
  rcases hF with ⟨n, gen, ⟨eF⟩⟩
  exact ⟨n, gen, ⟨e.symm ≪≫ eF⟩⟩

/-- Characterization of `IsFreeFunctor` via the coordinate model `freeModelFunctor`. -/
theorem isFreeFunctor_iff_exists_freeModel (F : P ⥤ FGModuleCat.{u} K) :
    IsFreeFunctor K F ↔
      ∃ (n : ℕ) (gen : Fin n → P), Nonempty (F ≅ freeModelFunctor K gen) := by
  constructor
  · rintro ⟨n, gen, ⟨e⟩⟩
    exact ⟨n, gen, ⟨e ≪≫ (freeModelIsoFreeBiprod K gen).symm⟩⟩
  · rintro ⟨n, gen, ⟨e⟩⟩
    exact ⟨n, gen, ⟨e ≪≫ freeModelIsoFreeBiprod K gen⟩⟩

/-- Any `freeModelFunctor K gen` indexed by an arbitrary finite type `ι : Type` is free. -/
theorem isFreeFunctor_freeModel {ι : Type} [Finite ι] (gen : ι → P) :
    IsFreeFunctor K (freeModelFunctor K gen) := by
  classical
  cases nonempty_fintype ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [isFreeFunctor_iff_exists_freeModel]
  exact ⟨Fintype.card ι, gen ∘ e, ⟨(freeModelFunctorEquivIso K e gen).symm⟩⟩

/-- Every `freeBiprodFunctor K gen` is free. -/
theorem isFreeFunctor_freeBiprod {n : ℕ} (gen : Fin n → P) :
    IsFreeFunctor K (freeBiprodFunctor K gen) :=
  ⟨n, gen, ⟨Iso.refl _⟩⟩

/-- Principal upset modules `upsetFunctor K a` are free. -/
theorem isFreeFunctor_upset (a : P) : IsFreeFunctor K (upsetFunctor K a) := by
  rw [upsetFunctor_eq_freeModelFunctor]
  exact isFreeFunctor_freeModel (fun _ : Unit ↦ a)

/-- The zero functor on any poset `P` is free. -/
theorem isFreeFunctor_zero :
    IsFreeFunctor K ((Functor.const P).obj (FGModuleCat.of K PUnit)) := by
  have hiso : (Functor.const P).obj (FGModuleCat.of K PUnit) ≅
      freeModelFunctor K (Fin.elim0 : Fin 0 → P) :=
    NatIso.ofComponents
      (fun b ↦ LinearEquiv.toFGModuleCatIso
        { toFun := fun _ i ↦ Fin.elim0 i.1
          map_add' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i.1
          map_smul' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i.1
          invFun := fun _ ↦ PUnit.unit
          left_inv := fun u ↦ by cases u; rfl
          right_inv := fun v ↦ funext fun i ↦ Fin.elim0 i.1 } ≪≫
        LinearEquiv.toFGModuleCatIso (freeModelFunctorObjEquiv K Fin.elim0 b).symm)
      fun _ ↦ by
        apply FGModuleCat.hom_ext
        apply LinearMap.ext
        intro _
        apply (freeModelFunctorObjEquiv K Fin.elim0 _).injective
        funext i
        exact Fin.elim0 i.1
  exact (isFreeFunctor_freeModel (P := P) (Fin.elim0 : Fin 0 → P)).of_iso hiso.symm

/-- Binary biproducts of free functors are free. -/
theorem IsFreeFunctor.biprod {F₁ F₂ : P ⥤ FGModuleCat.{u} K}
    (hF₁ : IsFreeFunctor K F₁) (hF₂ : IsFreeFunctor K F₂) :
    IsFreeFunctor K (F₁ ⊞ F₂) := by
  rw [isFreeFunctor_iff_exists_freeModel] at hF₁ hF₂
  rcases hF₁ with ⟨n₁, gen₁, ⟨e₁⟩⟩
  rcases hF₂ with ⟨n₂, gen₂, ⟨e₂⟩⟩
  have hsum : IsFreeFunctor K (freeModelFunctor K (Sum.elim gen₁ gen₂)) :=
    isFreeFunctor_freeModel (Sum.elim gen₁ gen₂)
  exact hsum.of_iso <|
    (freeModelFunctorSumIso K gen₁ gen₂) ≪≫ CategoryTheory.Limits.biprod.mapIso e₁.symm e₂.symm

/-- Transition maps of any free functor are injective. -/
theorem IsFreeFunctor.map_injective {F : P ⥤ FGModuleCat.{u} K} (hF : IsFreeFunctor K F)
    {a b : P} (hab : a ≤ b) :
    Function.Injective ((F.map (homOfLE hab)).hom.hom) := by
  rw [isFreeFunctor_iff_exists_freeModel] at hF
  rcases hF with ⟨n, gen, ⟨e⟩⟩
  have hnat : F.map (homOfLE hab) ≫ (e.hom.app b) = (e.hom.app a) ≫
      (freeModelFunctor K gen).map (homOfLE hab) := e.hom.naturality (homOfLE hab)
  intro x y hxy
  have hmap : (e.hom.app b).hom.hom ((F.map (homOfLE hab)).hom.hom x) =
      (e.hom.app b).hom.hom ((F.map (homOfLE hab)).hom.hom y) := congrArg _ hxy
  have h1 : ∀ z : F.obj a, (e.hom.app b).hom.hom ((F.map (homOfLE hab)).hom.hom z) =
      ((freeModelFunctor K gen).map (homOfLE hab)).hom.hom ((e.hom.app a).hom.hom z) :=
    fun z ↦ congrArg (fun m : F.obj a ⟶ (freeModelFunctor K gen).obj b ↦ m.hom.hom z) hnat
  rw [h1 x, h1 y] at hmap
  have heq : (e.hom.app a).hom.hom x = (e.hom.app a).hom.hom y :=
    freeModelFunctor_map_injective K gen hab hmap
  have heqv : (e.inv.app a).hom.hom ((e.hom.app a).hom.hom x) =
      (e.inv.app a).hom.hom ((e.hom.app a).hom.hom y) := congrArg _ heq
  change ((e.hom.app a ≫ e.inv.app a).hom.hom x) = ((e.hom.app a ≫ e.inv.app a).hom.hom y) at heqv
  rw [e.hom_inv_id_app a] at heqv
  simpa using heqv

/-- For any free functor $F : P \to \mathsf{Vec}_K$ on any poset $P$, the pointwise dimension
function $b \mapsto \dim_K F(b)$ admits a finitely supported Möbius inversion on $P$. -/
theorem IsFreeFunctor.exists_finrank_moebiusInversion {F : P ⥤ FGModuleCat.{u} K}
    (hF : IsFreeFunctor K F) :
    ∃ w : P →₀ ℤ, IsMoebiusInversion (fun b : P ↦ (Module.finrank K (F.obj b) : ℤ)) w := by
  classical
  rw [isFreeFunctor_iff_exists_freeModel] at hF
  rcases hF with ⟨n, gen, ⟨e⟩⟩
  refine ⟨∑ i : Fin n, Finsupp.single (gen i) (1 : ℤ), ?_⟩
  rw [isMoebiusInversion_iff]
  intro b
  have hdim : Module.finrank K (F.obj b) = Fintype.card (ActiveGen gen b) := by
    have eobj : (F.obj b : Type u) ≃ₗ[K] (ActiveGen gen b → K) :=
      (FGModuleCat.isoToLinearEquiv (e.app b)).trans (freeModelFunctorObjEquiv K gen b)
    rw [LinearEquiv.finrank_eq eobj, Module.finrank_fintype_fun_eq_card]
  have hcard : (Fintype.card (ActiveGen gen b) : ℤ) =
      ∑ i : Fin n, if gen i ≤ b then (1 : ℤ) else 0 := by
    have hsub : Fintype.card {i : Fin n // gen i ≤ b} =
        (Finset.univ.filter (fun i : Fin n ↦ gen i ≤ b)).card := Fintype.card_subtype _
    rw [hsub, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [hdim, hcard]
  have hsum_add : ∀ s : Finset (Fin n),
      zetaSum (∑ i ∈ s, Finsupp.single (gen i) (1 : ℤ)) b =
        ∑ i ∈ s, zetaSum (Finsupp.single (gen i) (1 : ℤ)) b := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, zetaSum_add, ih]
  rw [hsum_add Finset.univ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zetaSum_def]
  have hsupp : (Finsupp.single (gen i) (1 : ℤ)).support = {gen i} :=
    Finsupp.support_single _ one_ne_zero
  rw [hsupp, Finset.filter_singleton]
  split_ifs <;> simp

private noncomputable def activeGenAdjEquiv {Q : Type*} [PartialOrder Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) {ι : Type} (gen : ι → P) (q : Q) :
    (ActiveGen gen (g q) → K) ≃ₗ[K] (ActiveGen (f ∘ gen) q → K) where
  toFun v i := v ⟨i.1, (gc (gen i.1) q).mp i.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w i := w ⟨i.1, (gc (gen i.1) q).mpr i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Pulling back a `freeModelFunctor` along the right adjoint of a Galois connection
`f : P ↔s Q : g` gives a functor naturally isomorphic to `freeModelFunctor K (f ∘ gen)`. -/
noncomputable def freeModelFunctorCompRightAdjIso {Q : Type*} [PartialOrder Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) {ι : Type} [Finite ι] (gen : ι → P) :
    gc.monotone_u.functor ⋙ freeModelFunctor K gen ≅ freeModelFunctor K (f ∘ gen) := by
  classical
  let compEq (q : Q) :
      ((gc.monotone_u.functor ⋙ freeModelFunctor K gen).obj q : Type u) ≃ₗ[K]
        ((freeModelFunctor K (f ∘ gen)).obj q : Type u) :=
    (freeModelFunctorObjEquiv K gen (g q)).trans
      ((activeGenAdjEquiv gc gen q).trans (freeModelFunctorObjEquiv K (f ∘ gen) q).symm)
  refine NatIso.ofComponents (fun q ↦ LinearEquiv.toFGModuleCatIso (compEq q)) fun {q₁ q₂} hq ↦ by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    apply (freeModelFunctorObjEquiv K (f ∘ gen) q₂).injective
    funext i
    have hLHS :
        freeModelFunctorObjEquiv K (f ∘ gen) q₂
            ((((gc.monotone_u.functor ⋙ freeModelFunctor K gen).map hq) ≫
              (LinearEquiv.toFGModuleCatIso (compEq q₂)).hom).hom.hom v) i =
          freeModelFunctorObjEquiv K gen (g q₂)
            (((freeModelFunctor K gen).map (homOfLE (gc.monotone_u hq.le))).hom.hom v)
            ⟨i.1, (gc (gen i.1) q₂).mp i.2⟩ := by
      change freeModelFunctorObjEquiv K (f ∘ gen) q₂
          (compEq q₂ (((freeModelFunctor K gen).map (homOfLE (gc.monotone_u hq.le))).hom.hom v))
          i = _
      simp [compEq, activeGenAdjEquiv]
    have hRHS :
        freeModelFunctorObjEquiv K (f ∘ gen) q₂
            (((LinearEquiv.toFGModuleCatIso (compEq q₁)).hom ≫
              (freeModelFunctor K (f ∘ gen)).map hq).hom.hom v) i =
          freeModelFunctorObjEquiv K (f ∘ gen) q₂
            (((freeModelFunctor K (f ∘ gen)).map (homOfLE hq.le)).hom.hom
              ((compEq q₁) v)) i := rfl
    rw [hLHS, hRHS]
    by_cases h1 : gen i.1 ≤ g q₁
    · have h1' : f (gen i.1) ≤ q₁ := (gc (gen i.1) q₁).mpr h1
      rw [freeModelFunctor_map_apply_of_le (P := P) K gen (gc.monotone_u hq.le) v
            ⟨i.1, (gc (gen i.1) q₂).mp i.2⟩ h1,
          freeModelFunctor_map_apply_of_le (P := Q) K (f ∘ gen) hq.le _ i h1']
      simp [compEq, activeGenAdjEquiv]
    · have h1' : ¬ f (gen i.1) ≤ q₁ := fun h ↦ h1 ((gc (gen i.1) q₁).mp h)
      rw [freeModelFunctor_map_apply_of_not_le (P := P) K gen (gc.monotone_u hq.le) v
            ⟨i.1, (gc (gen i.1) q₂).mp i.2⟩ h1,
          freeModelFunctor_map_apply_of_not_le (P := Q) K (f ∘ gen) hq.le _ i h1']

/-- Pullback of a free functor along the right adjoint of any Galois connection is free. -/
theorem IsFreeFunctor.comp_rightAdj {Q : Type*} [PartialOrder Q] {f : P → Q} {g : Q → P}
    (gc : GaloisConnection f g) {F : P ⥤ FGModuleCat.{u} K} (hF : IsFreeFunctor K F) :
    IsFreeFunctor K (gc.monotone_u.functor ⋙ F) := by
  rw [isFreeFunctor_iff_exists_freeModel] at hF ⊢
  rcases hF with ⟨n, gen, ⟨e⟩⟩
  exact ⟨n, f ∘ gen,
    ⟨Functor.isoWhiskerLeft gc.monotone_u.functor e ≪≫ freeModelFunctorCompRightAdjIso gc gen⟩⟩

private structure BoolFunPoset (n : ℕ) where
  fn : Fin n → Bool

private instance instPartialOrderBoolFunPoset (n : ℕ) : PartialOrder (BoolFunPoset n) :=
  PartialOrder.lift (fun s i ↦ s.fn i) fun a b h ↦ by
    cases a; cases b; congr

private theorem boolFunPoset_le_iff {n : ℕ} (a b : BoolFunPoset n) :
    a ≤ b ↔ ∀ i : Fin n, a.fn i = true → b.fn i = true := by
  change (∀ i : Fin n, a.fn i ≤ b.fn i) ↔ ∀ i : Fin n, a.fn i = true → b.fn i = true
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · have h' := h i
    rw [hi] at h'
    exact Bool.eq_true_of_true_le h'
  · cases ha : a.fn i
    · exact Bool.false_le _
    · simp [h i ha]

private instance instFiniteBoolFunPoset (n : ℕ) : Finite (BoolFunPoset n) :=
  Finite.of_injective (fun s ↦ s.fn) fun a b h ↦ by
    cases a; cases b; congr

private noncomputable def activeGenBoolEquiv {n : ℕ} (gen : Fin n → P) (p : P) :
    (ActiveGen (fun i : Fin n ↦ BoolFunPoset.mk (fun j ↦ decide (j = i)))
      (BoolFunPoset.mk (fun i ↦ by classical exact decide (gen i ≤ p))) → K) ≃ₗ[K]
      (ActiveGen gen p → K) where
  toFun v j := v ⟨j.1, (boolFunPoset_le_iff _ _).mpr fun k hk ↦ by
    classical
    have hkj : k = j.1 := of_decide_eq_true hk
    subst hkj
    exact decide_eq_true j.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w i := w ⟨i.1, by
    classical
    have hi := (boolFunPoset_le_iff _ _).mp i.2 i.1 (decide_eq_true rfl)
    exact of_decide_eq_true hi⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- On any bounded join-semilattice `[OrderBot P] [SemilatticeSup P]` (such as `[0, ∞]`), every
free functor is constructible. -/
theorem IsFreeFunctor.isConstructibleFunctor_of_semilatticeSup {Q : Type v} [SemilatticeSup Q]
    [OrderBot Q] {F : Q ⥤ FGModuleCat.{u} K} (hF : IsFreeFunctor K F) :
    IsConstructibleFunctor F := by
  classical
  rw [isFreeFunctor_iff_exists_freeModel] at hF
  rcases hF with ⟨n, gen, ⟨e⟩⟩
  let S : Type := BoolFunPoset n
  let α : S → Q := fun s ↦ Finset.univ.sup (fun i ↦ if s.fn i then gen i else ⊥)
  let β : Q → S := fun p ↦ ⟨fun i ↦ decide (gen i ≤ p)⟩
  have hgc : GaloisConnection α β := by
    intro s p
    change Finset.univ.sup (fun i ↦ if s.fn i then gen i else ⊥) ≤ p ↔ s ≤ β p
    rw [Finset.sup_le_iff, boolFunPoset_le_iff]
    constructor
    · intro h i hsi
      have h' := h i (Finset.mem_univ i)
      simp only [hsi, ite_true] at h'
      exact decide_eq_true h'
    · intro h i _
      split_ifs with hsi
      · exact of_decide_eq_true (h i hsi)
      · exact bot_le
  let genS : Fin n → S := fun i ↦ ⟨fun j ↦ decide (j = i)⟩
  let F' : S ⥤ FGModuleCat.{u} K := freeModelFunctor K genS
  have heq : hgc.monotone_u.functor ⋙ F' ≅ freeModelFunctor K gen := by
    let objEq (p : Q) :
        ((hgc.monotone_u.functor ⋙ F').obj p : Type u) ≃ₗ[K]
          ((freeModelFunctor K gen).obj p : Type u) :=
      (freeModelFunctorObjEquiv K genS (β p)).trans
        ((activeGenBoolEquiv gen p).trans (freeModelFunctorObjEquiv K gen p).symm)
    refine NatIso.ofComponents (fun p ↦ LinearEquiv.toFGModuleCatIso (objEq p)) fun {p q} f ↦ by
      apply FGModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      apply (freeModelFunctorObjEquiv K gen q).injective
      funext j
      have hLHS :
          freeModelFunctorObjEquiv K gen q
              ((((hgc.monotone_u.functor ⋙ F').map f) ≫
                (LinearEquiv.toFGModuleCatIso (objEq q)).hom).hom.hom v) j =
            freeModelFunctorObjEquiv K genS (β q)
              ((F'.map (homOfLE (hgc.monotone_u f.le))).hom.hom v)
              ⟨j.1, (boolFunPoset_le_iff _ _).mpr fun k hk ↦ by
                have hkj : k = j.1 := of_decide_eq_true hk
                subst hkj
                exact decide_eq_true j.2⟩ := by
        change freeModelFunctorObjEquiv K gen q
            (objEq q ((F'.map (homOfLE (hgc.monotone_u f.le))).hom.hom v)) j = _
        simp [objEq, activeGenBoolEquiv]
      have hRHS :
          freeModelFunctorObjEquiv K gen q
              (((LinearEquiv.toFGModuleCatIso (objEq p)).hom ≫
                (freeModelFunctor K gen).map f).hom.hom v) j =
            freeModelFunctorObjEquiv K gen q
              (((freeModelFunctor K gen).map (homOfLE f.le)).hom.hom
                ((objEq p) v)) j := rfl
      rw [hLHS, hRHS]
      by_cases hpj : gen j.1 ≤ p
      · have hS : genS j.1 ≤ β p := (boolFunPoset_le_iff _ _).mpr fun k hk ↦ by
          have hkj : k = j.1 := of_decide_eq_true hk
          subst hkj
          exact decide_eq_true hpj
        rw [freeModelFunctor_map_apply_of_le (P := S) K genS (hgc.monotone_u f.le) v _ hS,
            freeModelFunctor_map_apply_of_le (P := Q) K gen f.le ((objEq p) v) j hpj]
        simp [objEq, activeGenBoolEquiv]
      · have hS : ¬ genS j.1 ≤ β p := by
          intro hle
          have h := (boolFunPoset_le_iff _ _).mp hle j.1 (decide_eq_true rfl)
          exact hpj (of_decide_eq_true h)
        rw [freeModelFunctor_map_apply_of_not_le (P := S) K genS (hgc.monotone_u f.le) v _ hS,
            freeModelFunctor_map_apply_of_not_le (P := Q) K gen f.le ((objEq p) v) j hpj]
  exact (IsSConstructibleFunctor.mk' (S := S) inferInstance α β hgc F'
    (heq ≪≫ e.symm)).isConstructibleFunctor

end FreePredicates

/-! ### 2. Free Presentations (`FreePresentation`) -/

/-- A *free presentation* (`main.tex:574–575`) of a functor $M : P \to \mathsf{Vec}_K$ consists of
a free functor $F : P \to \mathsf{Vec}_K$ and a pointwise surjective natural transformation
$\varphi : F \Rightarrow M$. -/
structure FreePresentation {K : Type u} [Field K] {P : Type v} [PartialOrder P]
    (M : P ⥤ FGModuleCat.{u} K) where
  /-- Underlying free functor $F : P \to \mathsf{Vec}_K$. -/
  free : P ⥤ FGModuleCat.{u} K
  /-- Proof that `free` is free (`IsFreeFunctor`). -/
  isFree : IsFreeFunctor K free
  /-- Natural transformation $\varphi : F \Rightarrow M$. -/
  hom : free ⟶ M
  /-- Pointwise surjectivity $\varphi_b : F(b) \twoheadrightarrow M(b)$ for every $b \in P$. -/
  epi : ∀ b : P, Function.Surjective ((hom.app b).hom.hom)

namespace FreePresentation

variable {K : Type u} [Field K] {P : Type v} [PartialOrder P]

/-- Every transition map of the free functor in a free presentation is injective. -/
theorem free_map_injective {M : P ⥤ FGModuleCat.{u} K} (φ : FreePresentation M)
    {a b : P} (hab : a ≤ b) :
    Function.Injective ((φ.free.map (homOfLE hab)).hom.hom) :=
  φ.isFree.map_injective hab

/-- Transport a free presentation along an isomorphism $M \cong N$. -/
def postcompIso {M N : P ⥤ FGModuleCat.{u} K} (φ : FreePresentation M) (e : M ≅ N) :
    FreePresentation N where
  free := φ.free
  isFree := φ.isFree
  hom := φ.hom ≫ e.hom
  epi b := by
    intro y
    obtain ⟨x, hx⟩ := φ.epi b ((e.inv.app b).hom.hom y)
    refine ⟨x, ?_⟩
    change (e.hom.app b).hom.hom ((φ.hom.app b).hom.hom x) = y
    rw [hx]
    have hcomp := congrArg (fun m : N.obj b ⟶ N.obj b ↦ m.hom.hom y) (e.inv_hom_id_app b)
    change (e.hom.app b).hom.hom ((e.inv.app b).hom.hom y) = y at hcomp
    exact hcomp

/-- **Lemma 4.8**: Pulling back a free presentation `φ` of `M` along
any morphism `α : M ⟶ N` in $\mathsf{PMod}$ yields a free presentation of `N`. -/
noncomputable def pullback {M N : PersistenceModule.{u, v} K} (φ : FreePresentation M.functor)
    (α : M ⟶ N) : FreePresentation N.functor := by
  classical
  let e : α.gc.monotone_u.functor ⋙ M.functor ≅ N.functor := α.iso_exists.some
  exact
    { free := α.gc.monotone_u.functor ⋙ φ.free
      isFree := φ.isFree.comp_rightAdj α.gc
      hom := Functor.whiskerLeft α.gc.monotone_u.functor φ.hom ≫ e.hom
      epi := fun q y ↦ by
        obtain ⟨x, hx⟩ := φ.epi (α.rightAdj q) ((e.inv.app q).hom.hom y)
        refine ⟨x, ?_⟩
        change (e.hom.app q).hom.hom ((φ.hom.app (α.rightAdj q)).hom.hom x) = y
        rw [hx]
        have hcomp := congrArg (fun m : N.functor.obj q ⟶ N.functor.obj q ↦ m.hom.hom y)
          (e.inv_hom_id_app q)
        change (e.hom.app q).hom.hom ((e.inv.app q).hom.hom y) = y at hcomp
        exact hcomp }

/-- Underlying free functor of a pulled-back free presentation. -/
@[simp]
theorem pullback_free {M N : PersistenceModule.{u, v} K} (φ : FreePresentation M.functor)
    (α : M ⟶ N) :
    (φ.pullback α).free = α.gc.monotone_u.functor ⋙ φ.free := by
  unfold pullback
  rfl

/-- Compatibility of the pulled-back natural transformation with `φ.hom` and an isomorphism
`α.gc.monotone_u.functor ⋙ M.functor ≅ N.functor`. -/
theorem pullback_hom_exists {M N : PersistenceModule.{u, v} K} (φ : FreePresentation M.functor)
    (α : M ⟶ N) :
    ∃ e : α.gc.monotone_u.functor ⋙ M.functor ≅ N.functor,
      (φ.pullback α).hom =
        eqToHom (pullback_free φ α) ≫ Functor.whiskerLeft α.gc.monotone_u.functor φ.hom ≫
          e.hom := by
  classical
  refine ⟨α.iso_exists.some, ?_⟩
  change Functor.whiskerLeft α.gc.monotone_u.functor φ.hom ≫ α.iso_exists.some.hom =
    𝟙 (α.gc.monotone_u.functor ⋙ φ.free) ≫
      Functor.whiskerLeft α.gc.monotone_u.functor φ.hom ≫ α.iso_exists.some.hom
  rw [Category.id_comp]

end FreePresentation

/-! ### 3. Construction of Free Presentations (Proposition 4.9) -/

section ExistsPresentation

variable {K : Type u} [Field K]

private noncomputable def evalSummandMap {S : Type} [PartialOrder S] [Finite S]
    (M' : S ⥤ FGModuleCat.{u} K) (b : S) :
    (ActiveGen (fun x : (a : S) × Fin (Module.finrank K (M'.obj a)) ↦ x.1) b → K) →ₗ[K]
      (M'.obj b : Type u) :=
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (ActiveGen (fun x : (a : S) × Fin (Module.finrank K (M'.obj a)) ↦ x.1) b) :=
    Fintype.ofFinite _
  { toFun := fun v ↦
      ∑ x : ActiveGen (fun x : (a : S) × Fin (Module.finrank K (M'.obj a)) ↦ x.1) b,
        v x • ((M'.map (homOfLE x.2)).hom.hom (Module.finBasis K (M'.obj x.1.1) x.1.2))
    map_add' := fun v₁ v₂ ↦ by
      simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r v ↦ by
      simp [Pi.smul_apply, smul_smul, Finset.smul_sum] }

/-- Explicit free presentation of any persistence module `M' : S ⥤ FGModuleCat K` over a finite
poset `S : Type`, following the proof of Proposition 4.9 (`main.tex:612–627`). -/
noncomputable def finiteFreePresentation {S : Type} [PartialOrder S] [Finite S]
    (M' : S ⥤ FGModuleCat.{u} K) : FreePresentation M' := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let ι : Type := (a : S) × Fin (Module.finrank K (M'.obj a))
  let gen : ι → S := fun x ↦ x.1
  let _ (s : S) : Fintype (ActiveGen gen s) := Fintype.ofFinite _
  let F : S ⥤ FGModuleCat.{u} K := freeModelFunctor K gen
  let compHom (b : S) : F.obj b ⟶ M'.obj b :=
    FGModuleCat.ofHom
      ((evalSummandMap M' b).comp (freeModelFunctorObjEquiv K gen b).toLinearMap)
  refine
    { free := F
      isFree := isFreeFunctor_freeModel gen
      hom :=
        { app := compHom
          naturality := fun {b c} f ↦ by
            apply FGModuleCat.hom_ext
            apply LinearMap.ext
            intro v
            change evalSummandMap M' c (freeModelFunctorObjEquiv K gen c ((F.map f).hom.hom v)) =
              (M'.map f).hom.hom (evalSummandMap M' b (freeModelFunctorObjEquiv K gen b v))
            simp only [evalSummandMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
            have hact : ∀ (x : ActiveGen gen c) (hxb : x.1.1 ≤ b),
                (M'.map (homOfLE x.2)).hom.hom (Module.finBasis K (M'.obj x.1.1) x.1.2) =
                  (M'.map f).hom.hom ((M'.map (homOfLE hxb)).hom.hom
                    (Module.finBasis K (M'.obj x.1.1) x.1.2)) := by
              intro x hxb
              have hcomp : (homOfLE hxb ≫ f : x.1.1 ⟶ c) = homOfLE x.2 := Subsingleton.elim _ _
              rw [← hcomp, M'.map_comp]
              rfl
            have hbij :
                (∑ x : ActiveGen gen c,
                    freeModelFunctorObjEquiv K gen c ((F.map (homOfLE f.le)).hom.hom v) x •
                      (M'.map (homOfLE x.2)).hom.hom
                        (Module.finBasis K (M'.obj x.1.1) x.1.2)) =
                  ∑ y : ActiveGen gen b,
                    freeModelFunctorObjEquiv K gen b v y •
                      (M'.map f).hom.hom ((M'.map (homOfLE y.2)).hom.hom
                        (Module.finBasis K (M'.obj y.1.1) y.1.2)) := by
              rw [← Finset.sum_filter_add_sum_filter_not
                (p := fun x : ActiveGen gen c ↦ x.1.1 ≤ b) Finset.univ]
              have hzero :
                  (∑ x ∈ Finset.univ.filter (fun x : ActiveGen gen c ↦ ¬ x.1.1 ≤ b),
                    freeModelFunctorObjEquiv K gen c ((F.map (homOfLE f.le)).hom.hom v) x •
                      (M'.map (homOfLE x.2)).hom.hom
                        (Module.finBasis K (M'.obj x.1.1) x.1.2)) = 0 := by
                refine Finset.sum_eq_zero fun x hx ↦ ?_
                have hxb := (Finset.mem_filter.mp hx).2
                rw [freeModelFunctor_map_apply_of_not_le (P := S) K gen f.le v x hxb, zero_smul]
              rw [hzero, add_zero]
              refine Finset.sum_bij (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2⟩)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun x₁ _ x₂ _ h ↦ Subtype.ext (congrArg (fun z : ActiveGen gen b ↦ z.1) h))
                (fun y _ ↦ ⟨⟨y.1, y.2.trans f.le⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
                fun x hx ↦ ?_
              have hxb := (Finset.mem_filter.mp hx).2
              rw [freeModelFunctor_map_apply_of_le (P := S) K gen f.le v x hxb, hact x hxb]
            exact hbij }
      epi := fun b y ↦ by
        let B := Module.finBasis K (M'.obj b)
        let w : ActiveGen gen b → K := fun x ↦
          if hx : x.1.1 = b then B.repr y (Fin.cast (by rw [hx]) x.1.2) else 0
        refine ⟨(freeModelFunctorObjEquiv K gen b).symm w, ?_⟩
        change evalSummandMap M' b (freeModelFunctorObjEquiv K gen b
          ((freeModelFunctorObjEquiv K gen b).symm w)) = y
        rw [LinearEquiv.apply_symm_apply]
        simp only [evalSummandMap, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← Finset.sum_filter_add_sum_filter_not
          (p := fun x : ActiveGen gen b ↦ x.1.1 = b) Finset.univ]
        have hzero :
            (∑ x ∈ Finset.univ.filter (fun x : ActiveGen gen b ↦ ¬ x.1.1 = b),
              w x • (M'.map (homOfLE x.2)).hom.hom
                (Module.finBasis K (M'.obj x.1.1) x.1.2)) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hne := (Finset.mem_filter.mp hx).2
          simp [w, hne]
        rw [hzero, add_zero]
        have hsum :
            (∑ x ∈ Finset.univ.filter (fun x : ActiveGen gen b ↦ x.1.1 = b),
                w x • (M'.map (homOfLE x.2)).hom.hom
                  (Module.finBasis K (M'.obj x.1.1) x.1.2)) =
              ∑ j : Fin (Module.finrank K (M'.obj b)), B.repr y j • B j := by
          refine Finset.sum_bij
            (fun x hx ↦ Fin.cast (by rw [(Finset.mem_filter.mp hx).2]) x.1.2)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun x₁ hx₁ x₂ hx₂ h ↦ by
              have h1 : x₁.1.1 = b := (Finset.mem_filter.mp hx₁).2
              have h2 : x₂.1.1 = b := (Finset.mem_filter.mp hx₂).2
              rcases x₁ with ⟨⟨a₁, i₁⟩, ha₁⟩
              rcases x₂ with ⟨⟨a₂, i₂⟩, ha₂⟩
              dsimp at h1 h2 h
              subst h1; subst h2
              have hi : i₁ = i₂ := Fin.ext (Fin.val_eq_of_eq h)
              subst hi
              rfl)
            (fun j _ ↦ ⟨⟨⟨b, j⟩, le_rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
            fun x hx ↦ ?_
          have hxb : x.1.1 = b := (Finset.mem_filter.mp hx).2
          rcases x with ⟨⟨a, i⟩, ha⟩
          dsimp at hxb
          subst hxb
          have hid : (homOfLE ha : a ⟶ a) = 𝟙 a := Subsingleton.elim _ _
          rw [hid, M'.map_id]
          simp [w, B]
        rw [hsum]
        exact B.sum_repr y }

/-- **Proposition 4.9** with constructibility witness: every
persistence module $M \in \mathsf{PMod}$ admits a constructible free presentation. -/
theorem exists_constructible_freePresentation
    (M : PersistenceModule.{u, v} K) :
    ∃ φ : FreePresentation M.functor, IsConstructibleFunctor φ.free := by
  classical
  rcases M.constructible.elim with ⟨S, instS, hfin, α, β, gc, M', ⟨eIso⟩⟩
  let _ : PartialOrder S := instS
  let _ : Finite S := hfin
  let ψ : FreePresentation M' := finiteFreePresentation M'
  let F : M.Poset ⥤ FGModuleCat.{u} K := gc.monotone_u.functor ⋙ ψ.free
  have hF_free : IsFreeFunctor K F := ψ.isFree.comp_rightAdj gc
  have hF_const : IsConstructibleFunctor F :=
    (IsSConstructibleFunctor.mk' hfin α β gc ψ.free (Iso.refl _)).isConstructibleFunctor
  let φ : FreePresentation M.functor :=
    { free := F
      isFree := hF_free
      hom := Functor.whiskerLeft gc.monotone_u.functor ψ.hom ≫ eIso.hom
      epi := fun p y ↦ by
        obtain ⟨x, hx⟩ := ψ.epi (β p) ((eIso.inv.app p).hom.hom y)
        refine ⟨x, ?_⟩
        change (eIso.hom.app p).hom.hom ((ψ.hom.app (β p)).hom.hom x) = y
        rw [hx]
        have hcomp := congrArg (fun m : M.functor.obj p ⟶ M.functor.obj p ↦ m.hom.hom y)
          (eIso.inv_hom_id_app p)
        change (eIso.hom.app p).hom.hom ((eIso.inv.app p).hom.hom y) = y at hcomp
        exact hcomp }
  exact ⟨φ, hF_const⟩

/-- **Proposition 4.9**: every persistence module $M$ in
$\mathsf{PMod}$ admits a free presentation. -/
theorem exists_freePresentation
    (M : PersistenceModule.{u, v} K) : Nonempty (FreePresentation M.functor) :=
  let ⟨φ, _⟩ := exists_constructible_freePresentation (K := K) M
  ⟨φ⟩

end ExistsPresentation

/-! ### 4. Concrete Example on `DiamondYPoset` -/

section ExampleYPresentation

private theorem exampleYDim_a_lt_five : exampleYDim .a < 5 := by
  rw [exampleYDim_a]; decide

private noncomputable def exampleYProjA (K : Type u) [Field K] :
    (ActiveGen (fun _ : Fin 5 ↦ DiamondYPoset.a) .a → K) →ₗ[K]
      (Fin (exampleYDim .a) → K) where
  toFun v i := v ⟨⟨i.1, Nat.lt_trans i.2 exampleYDim_a_lt_five⟩, le_rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem exampleY_a_le (p : DiamondYPoset) : (.a : DiamondYPoset) ≤ p := by
  rw [diamondY_le_iff]
  cases p <;> trivial

/-- Free presentation of `exampleYModule` from Example 4.7 (`main.tex:580–583`, Figure 3,
) by $\bigoplus_{i=1}^5 \mathbb{K}^{\uparrow a}$ via
$\varphi_a(x_1,\dots,x_5) = (x_1,\dots,x_4)$ and $\varphi_p = M(a \le p) \circ \varphi_a$. -/
noncomputable def exampleYFreePresentation (K : Type u) [Field K] :
    FreePresentation (exampleYModule K) := by
  classical
  let gen : Fin 5 → DiamondYPoset := fun _ ↦ .a
  let F : DiamondYPoset ⥤ FGModuleCat.{u} K := freeModelFunctor K gen
  let phiA : F.obj .a ⟶ (exampleYModule K).obj .a :=
    FGModuleCat.ofHom
      ((exampleYModuleObjEquiv K .a).symm.toLinearMap.comp
        ((exampleYProjA K).comp (freeModelFunctorObjEquiv K gen .a).toLinearMap))
  let toA (p : DiamondYPoset) : (ActiveGen gen p → K) →ₗ[K] (ActiveGen gen .a → K) :=
    { toFun := fun v j ↦ v ⟨j.1, exampleY_a_le p⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let phiApp (p : DiamondYPoset) : F.obj p ⟶ (exampleYModule K).obj p :=
    (freeModelFunctorObjEquiv K gen p).toLinearMap |> fun eP ↦
      FGModuleCat.ofHom
        (((exampleYModule K).map (homOfLE (exampleY_a_le p))).hom.hom.comp
          (phiA.hom.hom.comp ((freeModelFunctorObjEquiv K gen .a).symm.toLinearMap.comp
            ((toA p).comp eP))))
  let natPhi : F ⟶ exampleYModule K :=
    { app := phiApp
      naturality := fun {p q} f ↦ by
        apply FGModuleCat.hom_ext
        apply LinearMap.ext
        intro v
        have hcomp : homOfLE (exampleY_a_le p) ≫ f = homOfLE (exampleY_a_le q) :=
          Subsingleton.elim _ _
        have hM : (exampleYModule K).map (homOfLE (exampleY_a_le p)) ≫
            (exampleYModule K).map f = (exampleYModule K).map (homOfLE (exampleY_a_le q)) := by
          rw [← (exampleYModule K).map_comp, hcomp]
        have hF : ∀ j : ActiveGen gen .a,
            freeModelFunctorObjEquiv K gen q ((F.map f).hom.hom v) ⟨j.1, exampleY_a_le q⟩ =
              freeModelFunctorObjEquiv K gen p v ⟨j.1, exampleY_a_le p⟩ := fun j ↦
          freeModelFunctor_map_apply_of_le (P := DiamondYPoset) K gen f.le v
            ⟨j.1, exampleY_a_le q⟩ (exampleY_a_le p)
        have hto : toA q (freeModelFunctorObjEquiv K gen q ((F.map f).hom.hom v)) =
            toA p (freeModelFunctorObjEquiv K gen p v) := by
          funext j
          exact hF j
        have hLHS :
            (phiApp q).hom.hom ((F.map f).hom.hom v) =
              ((exampleYModule K).map (homOfLE (exampleY_a_le q))).hom.hom
                (phiA.hom.hom ((freeModelFunctorObjEquiv K gen .a).symm
                  (toA q (freeModelFunctorObjEquiv K gen q ((F.map f).hom.hom v))))) := rfl
        have hRHS :
            ((exampleYModule K).map f).hom.hom ((phiApp p).hom.hom v) =
              ((exampleYModule K).map f).hom.hom
                (((exampleYModule K).map (homOfLE (exampleY_a_le p))).hom.hom
                  (phiA.hom.hom ((freeModelFunctorObjEquiv K gen .a).symm
                    (toA p (freeModelFunctorObjEquiv K gen p v))))) := rfl
        change (phiApp q).hom.hom ((F.map f).hom.hom v) =
          ((exampleYModule K).map f).hom.hom ((phiApp p).hom.hom v)
        rw [hLHS, hRHS, hto]
        have hMv := congrArg (fun m : (exampleYModule K).obj .a ⟶ (exampleYModule K).obj q ↦
          m.hom.hom (phiA.hom.hom ((freeModelFunctorObjEquiv K gen .a).symm
            (toA p (freeModelFunctorObjEquiv K gen p v))))) hM
        exact hMv.symm }
  refine
    { free := freeBiprodFunctor K gen
      isFree := isFreeFunctor_freeBiprod gen
      hom := (freeModelIsoFreeBiprod K gen).inv ≫ natPhi
      epi := fun p y ↦ by
        have hsurjA : Function.Surjective (phiA.hom.hom) := by
          intro w
          let u : ActiveGen gen .a → K := fun j ↦
            if hj : j.1.1 < exampleYDim .a then exampleYModuleObjEquiv K .a w ⟨j.1.1, hj⟩ else 0
          refine ⟨(freeModelFunctorObjEquiv K gen .a).symm u, ?_⟩
          apply (exampleYModuleObjEquiv K .a).injective
          funext i
          have hphiA :
              exampleYModuleObjEquiv K .a
                  (phiA.hom.hom ((freeModelFunctorObjEquiv K gen .a).symm u)) i =
                exampleYProjA K u i := by
            change exampleYModuleObjEquiv K .a
                ((exampleYModuleObjEquiv K .a).symm
                  (exampleYProjA K (freeModelFunctorObjEquiv K gen .a
                    ((freeModelFunctorObjEquiv K gen .a).symm u)))) i =
              exampleYProjA K u i
            simp
          rw [hphiA]
          have hi4 : i.1 < exampleYDim .a := i.2
          change u ⟨⟨i.1, Nat.lt_trans hi4 exampleYDim_a_lt_five⟩, le_rfl⟩ =
            exampleYModuleObjEquiv K .a w i
          dsimp only [u]
          rw [dite_eq_left_of_eq_true (eq_true hi4)]
        have hsurjM : Function.Surjective
            (((exampleYModule K).map (homOfLE (exampleY_a_le p))).hom.hom) := by
          intro w
          cases p with
          | a =>
            refine ⟨w, ?_⟩
            have hid : homOfLE (exampleY_a_le .a) = 𝟙 (.a : DiamondYPoset) := Subsingleton.elim _ _
            rw [hid, (exampleYModule K).map_id]
            rfl
          | b =>
            let wA := exampleYModuleObjEquiv K .b w
            let pre : Fin (exampleYDim .a) → K := fun i ↦
              if hi : i.1 < exampleYDim .b then wA ⟨i.1, hi⟩ else 0
            refine ⟨(exampleYModuleObjEquiv K .a).symm pre, ?_⟩
            apply (exampleYModuleObjEquiv K .b).injective
            funext i
            rw [exampleYModule_map_ab K (exampleY_a_le .b), LinearEquiv.apply_symm_apply]
            have hi3 : i.1 < exampleYDim .b := i.2
            dsimp only [pre]
            rw [dite_eq_left_of_eq_true (eq_true hi3)]
          | c =>
            let wC := exampleYModuleObjEquiv K .c w ⟨0, by rw [exampleYDim_c]; decide⟩
            let pre : Fin (exampleYDim .a) → K := fun _ ↦ wC
            refine ⟨(exampleYModuleObjEquiv K .a).symm pre, ?_⟩
            apply (exampleYModuleObjEquiv K .c).injective
            funext i
            rw [exampleYModule_map_ac K (exampleY_a_le .c), LinearEquiv.apply_symm_apply]
            have hi : i.1 < 1 := exampleYDim_c ▸ i.2
            have hieq : i = ⟨0, by rw [exampleYDim_c]; decide⟩ := Fin.ext (Nat.lt_one_iff.mp hi)
            rw [hieq]
          | d =>
            refine ⟨0, ?_⟩
            have _ : Subsingleton ((exampleYModule K).obj .d : Type u) :=
              exampleYModule_map_subsingleton_d K
            exact Subsingleton.elim _ _
        obtain ⟨uA, huA⟩ := hsurjM y
        obtain ⟨vA, hvA⟩ := hsurjA uA
        let vP : F.obj p := (freeModelFunctorObjEquiv K gen p).symm
          (fun j ↦ freeModelFunctorObjEquiv K gen .a vA ⟨j.1, le_rfl⟩)
        refine ⟨((freeModelIsoFreeBiprod K gen).hom.app p).hom.hom vP, ?_⟩
        have hcomp :
            ((((freeModelIsoFreeBiprod K gen).inv ≫ natPhi).app p).hom.hom
              (((freeModelIsoFreeBiprod K gen).hom.app p).hom.hom vP)) =
              (natPhi.app p).hom.hom vP := by
          change (natPhi.app p).hom.hom
            ((((freeModelIsoFreeBiprod K gen).hom.app p ≫
              (freeModelIsoFreeBiprod K gen).inv.app p).hom.hom vP)) = (natPhi.app p).hom.hom vP
          rw [(freeModelIsoFreeBiprod K gen).hom_inv_id_app p]
          rfl
        change ((((freeModelIsoFreeBiprod K gen).inv ≫ natPhi).app p).hom.hom
          (((freeModelIsoFreeBiprod K gen).hom.app p).hom.hom vP)) = y
        rw [hcomp]
        have hto : toA p (freeModelFunctorObjEquiv K gen p vP) =
            freeModelFunctorObjEquiv K gen .a vA := by
          funext j
          simp [vP, toA]
        have hnat :
            (natPhi.app p).hom.hom vP =
              ((exampleYModule K).map (homOfLE (exampleY_a_le p))).hom.hom
                (phiA.hom.hom ((freeModelFunctorObjEquiv K gen .a).symm
                  (toA p (freeModelFunctorObjEquiv K gen p vP)))) := rfl
        rw [hnat, hto, LinearEquiv.symm_apply_apply]
        change ((exampleYModule K).map (homOfLE (exampleY_a_le p))).hom.hom (phiA.hom.hom vA) = y
        rw [hvA, huA] }

end ExampleYPresentation

/-! ### 5. Counterexamples Without Constructibility (Example 4.11) -/

section Counterexamples

variable (K : Type u) [Field K]

/-- Constant persistence functor $\mathbb{R} \to \mathsf{Vec}_K$ sending every $a \in \mathbb{R}$
to $K$ and every morphism to $\mathrm{id}_K$ (`main.tex:642`). -/
noncomputable def constRealFunctor : ℝ ⥤ FGModuleCat.{u} K :=
  (Functor.const ℝ).obj (FGModuleCat.of K K)

/-- Poset $[0,\infty] \to \mathsf{Vec}_K$ functor sending $0 \mapsto 0$, $a > 0 \mapsto K$, and
$a \le b$ ($a > 0$) to $\mathrm{id}_K$ (`main.tex:644`). -/
noncomputable def posOpenFunctor : ℝ≥0∞ ⥤ FGModuleCat.{u} K where
  obj a := FGModuleCat.of K (Fin (if a = 0 then 0 else 1) → K)
  map {a b} _ :=
    FGModuleCat.ofHom
      { toFun := fun v _ ↦ if ha : a = 0 then 0 else v ⟨0, by simp [ha]⟩
        map_add' := fun v₁ v₂ ↦ funext fun _ ↦ by
          by_cases ha : a = 0
          · simp [ha]
          · simp [ha]
        map_smul' := fun r v ↦ funext fun _ ↦ by
          by_cases ha : a = 0
          · simp [ha]
          · simp [ha] }
  map_id a := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    funext i
    by_cases ha : a = 0
    · exfalso
      have hi := i.2
      simp [ha] at hi
    · have hi0 : i = ⟨0, by simp [ha]⟩ := by
        ext
        have hi' := i.2
        simp [ha] at hi'
        omega
      subst hi0
      change (if h : a = 0 then 0 else v ⟨0, by simp [h]⟩) = v ⟨0, by simp [ha]⟩
      rw [dite_eq_right_of_eq_false (eq_false ha)]
  map_comp {a b c} f g := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    funext i
    by_cases ha : a = 0
    · change (if h : a = 0 then 0 else _) =
        if hb : b = 0 then 0 else (if h : a = 0 then 0 else _)
      rw [dite_eq_left_of_eq_true (eq_true ha)]
      split_ifs <;> rfl
    · have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr ha) f.le)
      change (if h : a = 0 then 0 else v ⟨0, by simp [h]⟩) =
        if h' : b = 0 then 0 else (if h : a = 0 then 0 else v ⟨0, by simp [h]⟩)
      rw [dite_eq_right_of_eq_false (eq_false ha), dite_eq_right_of_eq_false (eq_false hb)]

/-- **Example 4.11 (part 1, `main.tex:642–643`)**: `constRealFunctor K` on $\mathbb{R}$ has no
free presentation. -/
theorem not_exists_freePresentation_constReal :
    IsEmpty (FreePresentation (constRealFunctor K)) := by
  classical
  refine ⟨fun φ ↦ ?_⟩
  have hF := φ.isFree
  rw [isFreeFunctor_iff_exists_freeModel] at hF
  rcases hF with ⟨n, gen, ⟨e⟩⟩
  let b : ℝ := if h : (Finset.univ : Finset (Fin n)).Nonempty then
      (Finset.univ.image gen).min' (h.image gen) - 1
    else 0
  have hno : ∀ i : Fin n, ¬ gen i ≤ b := by
    intro i hi
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
    have hmin : (Finset.univ.image gen).min' (hne.image gen) ≤ gen i :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem gen (Finset.mem_univ i))
    have hb : b = (Finset.univ.image gen).min' (hne.image gen) - 1 := by
      dsimp only [b]
      exact dite_eq_left_of_eq_true (eq_true hne) ▸ rfl
    linarith
  have hsubF : Subsingleton (φ.free.obj b) := by
    refine ⟨fun x y ↦ ?_⟩
    apply (FGModuleCat.isoToLinearEquiv (e.app b)).injective
    apply (freeModelFunctorObjEquiv K gen b).injective
    funext i
    exact absurd i.2 (hno i.1)
  let oneVec : ((constRealFunctor K).obj b : Type u) :=
    (LinearEquiv.refl K K).symm (1 : K)
  obtain ⟨x, hx⟩ := φ.epi b oneVec
  have h0 : x = 0 := Subsingleton.elim x 0
  rw [h0, map_zero] at hx
  have h10 : ((LinearEquiv.refl K K).symm (1 : K) : K) = (0 : K) := hx.symm
  exact one_ne_zero h10

/-- **Example 4.11 (part 2, `main.tex:644–645`)**: `posOpenFunctor K` on $[0,\infty]$ has no free
presentation. -/
theorem not_exists_freePresentation_posOpen :
    IsEmpty (FreePresentation (posOpenFunctor K)) := by
  classical
  refine ⟨fun φ ↦ ?_⟩
  have hF := φ.isFree
  rw [isFreeFunctor_iff_exists_freeModel] at hF
  rcases hF with ⟨n, gen, ⟨e⟩⟩
  let finPosGens : Finset (Fin n) := Finset.univ.filter (fun i ↦ gen i ≠ 0 ∧ gen i ≠ ⊤)
  let b : ℝ≥0∞ := if h : finPosGens.Nonempty then
      ((finPosGens.image gen).min' (h.image gen)) / 2
    else 1
  have hb_pos : 0 < b := by
    by_cases h : finPosGens.Nonempty
    · have hmin_mem : (finPosGens.image gen).min' (h.image gen) ∈ finPosGens.image gen :=
        Finset.min'_mem _ _
      rcases Finset.mem_image.mp hmin_mem with ⟨i, hi, hig⟩
      have hpos : (0 : ℝ≥0∞) < gen i := pos_iff_ne_zero.mpr (Finset.mem_filter.mp hi).2.1
      have hmin_pos : (0 : ℝ≥0∞) < (finPosGens.image gen).min' (h.image gen) := hig ▸ hpos
      change 0 < if h : finPosGens.Nonempty then (finPosGens.image gen).min' (h.image gen) / 2
        else 1
      rw [dite_eq_left_of_eq_true (eq_true h)]
      exact ENNReal.div_pos hmin_pos.ne' (by norm_num)
    · change 0 < if h : finPosGens.Nonempty then (finPosGens.image gen).min' (h.image gen) / 2
        else 1
      rw [dite_eq_right_of_eq_false (eq_false h)]
      exact one_pos
  have hb_ne_zero : b ≠ 0 := hb_pos.ne'
  have hb_ne_top : b ≠ ⊤ := by
    by_cases h : finPosGens.Nonempty
    · have hmin_mem : (finPosGens.image gen).min' (h.image gen) ∈ finPosGens.image gen :=
        Finset.min'_mem _ _
      rcases Finset.mem_image.mp hmin_mem with ⟨i, hi, hig⟩
      have hntop : gen i ≠ ⊤ := (Finset.mem_filter.mp hi).2.2
      change (if h : finPosGens.Nonempty then (finPosGens.image gen).min' (h.image gen) / 2
        else 1) ≠ ⊤
      rw [dite_eq_left_of_eq_true (eq_true h), ← hig]
      exact ENNReal.div_ne_top hntop (by norm_num)
    · change (if h : finPosGens.Nonempty then (finPosGens.image gen).min' (h.image gen) / 2
        else 1) ≠ ⊤
      rw [dite_eq_right_of_eq_false (eq_false h)]
      exact ENNReal.one_ne_top
  have hb_lt_pos : ∀ i : Fin n, gen i ≠ 0 → b < gen i := by
    intro i hi
    by_cases htop : gen i = ⊤
    · rw [htop]
      exact lt_top_iff_ne_top.mpr hb_ne_top
    · have hip : i ∈ finPosGens := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, htop⟩
      have hne : finPosGens.Nonempty := ⟨i, hip⟩
      have hmin_le : (finPosGens.image gen).min' (hne.image gen) ≤ gen i :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem gen hip)
      have hmin_mem : (finPosGens.image gen).min' (hne.image gen) ∈ finPosGens.image gen :=
        Finset.min'_mem _ _
      rcases Finset.mem_image.mp hmin_mem with ⟨i₀, hi₀, hi₀g⟩
      have hmin_pos : (finPosGens.image gen).min' (hne.image gen) ≠ 0 := by
        rw [← hi₀g]
        exact (Finset.mem_filter.mp hi₀).2.1
      have hmin_ntop : (finPosGens.image gen).min' (hne.image gen) ≠ ⊤ := by
        rw [← hi₀g]
        exact (Finset.mem_filter.mp hi₀).2.2
      have hb_eq : b = (finPosGens.image gen).min' (hne.image gen) / 2 := by
        dsimp only [b]
        exact dite_eq_left_of_eq_true (eq_true hne) ▸ rfl
      rw [hb_eq]
      exact lt_of_lt_of_le (ENNReal.half_lt_self hmin_pos hmin_ntop) hmin_le
  have hsurj_zero_b :
      Function.Surjective ((φ.free.map (homOfLE (bot_le : (0 : ℝ≥0∞) ≤ b))).hom.hom) := by
    intro v
    let wB := freeModelFunctorObjEquiv K gen b ((e.hom.app b).hom.hom v)
    let w0 : ActiveGen gen (0 : ℝ≥0∞) → K := fun j ↦ wB ⟨j.1, j.2.trans bot_le⟩
    let v0 : φ.free.obj 0 :=
      (e.inv.app 0).hom.hom ((freeModelFunctorObjEquiv K gen 0).symm w0)
    refine ⟨v0, ?_⟩
    apply (FGModuleCat.isoToLinearEquiv (e.app b)).injective
    apply (freeModelFunctorObjEquiv K gen b).injective
    funext i
    have hnat : φ.free.map (homOfLE (bot_le : (0 : ℝ≥0∞) ≤ b)) ≫ e.hom.app b =
        e.hom.app 0 ≫ (freeModelFunctor K gen).map (homOfLE (bot_le : (0 : ℝ≥0∞) ≤ b)) :=
      e.hom.naturality (homOfLE (bot_le : (0 : ℝ≥0∞) ≤ b))
    have h1 := congrArg (fun m : φ.free.obj 0 ⟶ (freeModelFunctor K gen).obj b ↦
      freeModelFunctorObjEquiv K gen b (m.hom.hom v0) i) hnat
    have he0 : (e.hom.app 0).hom.hom v0 = (freeModelFunctorObjEquiv K gen 0).symm w0 := by
      change (e.inv.app 0 ≫ e.hom.app 0).hom.hom ((freeModelFunctorObjEquiv K gen 0).symm w0) = _
      rw [e.inv_hom_id_app 0]
      rfl
    have hgen0 : gen i.1 = 0 := by
      by_contra hne0
      exact absurd i.2 (not_le_of_gt (hb_lt_pos i.1 hne0))
    have hi0 : gen i.1 ≤ (0 : ℝ≥0∞) := hgen0.le
    change freeModelFunctorObjEquiv K gen b ((e.hom.app b).hom.hom
        ((φ.free.map (homOfLE (bot_le : (0 : ℝ≥0∞) ≤ b))).hom.hom v0)) i =
      freeModelFunctorObjEquiv K gen b ((e.hom.app b).hom.hom v) i
    change freeModelFunctorObjEquiv K gen b ((e.hom.app b).hom.hom
        ((φ.free.map (homOfLE (bot_le : (0 : ℝ≥0∞) ≤ b))).hom.hom v0)) i =
      freeModelFunctorObjEquiv K gen b
        (((freeModelFunctor K gen).map (homOfLE (bot_le : (0 : ℝ≥0∞) ≤ b))).hom.hom
          ((e.hom.app 0).hom.hom v0)) i at h1
    rw [h1, he0, freeModelFunctor_map_apply_of_le (P := ℝ≥0∞) K gen bot_le _ i hi0]
    exact congrArg (fun u : ActiveGen gen (0 : ℝ≥0∞) → K ↦ u ⟨i.1, hi0⟩)
      ((freeModelFunctorObjEquiv K gen (0 : ℝ≥0∞)).apply_symm_apply w0)
  let y : (posOpenFunctor K).obj b := fun _ ↦ (1 : K)
  obtain ⟨v, hv⟩ := φ.epi b y
  obtain ⟨v0, hv0⟩ := hsurj_zero_b v
  have hnatM : φ.free.map (homOfLE (bot_le : (0 : ℝ≥0∞) ≤ b)) ≫ φ.hom.app b =
      φ.hom.app 0 ≫ (posOpenFunctor K).map (homOfLE (bot_le : (0 : ℝ≥0∞) ≤ b)) :=
    φ.hom.naturality (homOfLE (bot_le : (0 : ℝ≥0∞) ≤ b))
  have hzero : ((posOpenFunctor K).map (homOfLE (bot_le : (0 : ℝ≥0∞) ≤ b))).hom.hom
      ((φ.hom.app 0).hom.hom v0) = 0 := by
    have hsub0 : Subsingleton ((posOpenFunctor K).obj 0 : Type u) :=
      ⟨fun u₁ u₂ ↦ funext fun i ↦ by
        change Fin (if (0 : ℝ≥0∞) = 0 then 0 else 1) at i
        simp only [ite_true] at i
        exact Fin.elim0 i⟩
    have h0sub : (φ.hom.app 0).hom.hom v0 = 0 := Subsingleton.elim _ _
    rw [h0sub, map_zero]
  have hy0 : y = 0 := by
    rw [← hv, ← hv0]
    have hm := congrArg (fun m : φ.free.obj 0 ⟶ (posOpenFunctor K).obj b ↦ m.hom.hom v0) hnatM
    change ((φ.hom.app b).hom.hom
        ((φ.free.map (homOfLE (bot_le : (0 : ℝ≥0∞) ≤ b))).hom.hom v0)) =
      ((posOpenFunctor K).map (homOfLE (bot_le : (0 : ℝ≥0∞) ≤ b))).hom.hom
        ((φ.hom.app 0).hom.hom v0) at hm
    rw [hm, hzero]
  have h00 := congr_fun hy0 ⟨0, by simp [hb_ne_zero]⟩
  exact one_ne_zero h00

/-- Consequently, `posOpenFunctor K` on $[0,\infty]$ is not constructible (since every
constructible functor admits a free presentation by Proposition 4.9). -/
theorem not_isConstructibleFunctor_posOpen :
    ¬ IsConstructibleFunctor (posOpenFunctor K) := by
  intro hconst
  obtain ⟨φ⟩ := exists_freePresentation (K := K) ⟨ℝ≥0∞, posOpenFunctor K, hconst⟩
  exact (not_exists_freePresentation_posOpen K).elim φ

end Counterexamples

end Papers.arxiv_2201_06650
