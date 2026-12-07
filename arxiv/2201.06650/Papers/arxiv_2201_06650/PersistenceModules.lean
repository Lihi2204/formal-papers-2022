module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Burak Gulen, Alexander McCleary,
   "Galois Connections in Persistent Homology", arXiv:2201.06650v4,
   https://arxiv.org/abs/2201.06650. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.FGModuleCat.Colimits
public import Mathlib.Algebra.Category.FGModuleCat.Limits
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2201_06650.RotaGalois

import Mathlib.Data.Fintype.Card

/-!
# Constructible Functors, the Category of Persistence Modules, and Principal Upsets

This module formalizes the first part of Section 4 of Gülen and McCleary, *Galois Connections in
Persistent Homology* (`arXiv:2201.06650v4`), under standard Lean axioms:

- **Constructible functors and Remark 4.2**: $S$-constructible and constructible functors
  $M : P \to \mathsf{Vec}_K$ (`IsSConstructibleFunctor`, `IsConstructibleFunctor`), proof that
  $\mathbb{R}$ admits no Galois connection from any finite poset and hence no constructible
  functors (`not_isConstructibleFunctor_real`), and existence of constructible functors on
  $[0,\infty]$ (`ℝ≥0∞`), $[0,\infty)$ (`ℝ≥0`), $[-\infty,\infty]$ (`EReal`), and $[-\infty,\infty)$
  (`WithBot ℝ`).
- **Category of persistence modules $\mathsf{PMod}$**: bundled `PersistenceModule K` with morphisms
  given by Galois connections $(f, g) : P \leftrightarrows Q$ satisfying $M \circ g \cong N$ and its
  `Category` instance.
- **Principal upset and coordinate free modules**: $\mathbb{K}^{\uparrow a}$ (`upsetFunctor`,
  `main.tex:535–545`), finite direct sums `freeModelFunctor` and iterated categorical biproducts
  `freeBiprodFunctor`, natural isomorphism `freeModelIsoFreeBiprod`, and the Y-poset persistence
  module (`exampleYModule`).

## Main declarations

- `Papers.arxiv_2201_06650.IsSConstructibleFunctor`
- `Papers.arxiv_2201_06650.IsConstructibleFunctor`
- `Papers.arxiv_2201_06650.isConstructibleFunctor_of_finite`
- `Papers.arxiv_2201_06650.not_exists_galoisConnection_finite_real`
- `Papers.arxiv_2201_06650.not_isConstructibleFunctor_real`
- `Papers.arxiv_2201_06650.not_exists_galoisInsertion_finite_extended_reals`
- `Papers.arxiv_2201_06650.PersistenceModule`
- `Papers.arxiv_2201_06650.freeModelFunctor`
- `Papers.arxiv_2201_06650.upsetFunctor`
- `Papers.arxiv_2201_06650.freeBiprodFunctor`
- `Papers.arxiv_2201_06650.freeModelIsoFreeBiprod`
- `Papers.arxiv_2201_06650.exampleYModule`

## Source correspondence

- `main.tex` (`arXiv:2201.06650v4`):
  - Section 4 (`main.tex:514–564`): `IsSConstructibleFunctor`,
    `IsConstructibleFunctor`, `isConstructibleFunctor_of_finite`,
    `not_exists_galoisConnection_finite_real`, `not_isConstructibleFunctor_real`,
    `exists_isConstructibleFunctor_orderBot`, `exists_constructibleFunctors_extended_reals`,
    `PersistenceModule`, `upsetFunctor`, `exampleYModule`.

## Formalization Notes

- Definitions 4.1 (`main.tex:515`) and 4.3 (`main.tex:527`) write "Galois insertion" where Remark
  4.2 (`main.tex:520`), Proposition 6.4 (`main.tex:941`), Definition 6.1 (`main.tex:853`), and
  Proposition 7.2 (`main.tex:1251`) require Galois connections (since no finite poset maps
  surjectively onto any of `[0, ∞]`, `[0, ∞)`, `[-∞, ∞]`, `[-∞, ∞)`; see
  `not_exists_galoisInsertion_finite_ennreal` in `RotaGalois.lean` and
  `not_exists_galoisInsertion_finite_extended_reals`).
-/

public section

namespace Papers.arxiv_2201_06650

open CategoryTheory CategoryTheory.Limits
open scoped ENNReal NNReal

universe u v

/-! ### 1. Constructible Functors and Poset Obstructions -/

private structure FinLiftPoset (n : ℕ) where
  val : Fin n

/-- A functor $M : P \to \mathsf{Vec}_K$ is $S$-constructible if $S$ is a finite poset and there
exist a Galois connection $\alpha : S \leftrightarrows P : \beta$ and a functor
$M' : S \to \mathsf{Vec}_K$ such that $M \cong M' \circ \beta$. -/
def IsSConstructibleFunctor {K : Type u} [Field K] {P : Type v} [PartialOrder P]
    (S : Type*) [PartialOrder S] (M : P ⥤ FGModuleCat.{u} K) : Prop :=
  Finite S ∧ ∃ (α : S → P) (β : P → S) (gc : GaloisConnection α β)
    (M' : S ⥤ FGModuleCat.{u} K), Nonempty (gc.monotone_u.functor ⋙ M' ≅ M)

/-- A functor $M : P \to \mathsf{Vec}_K$ is constructible if it is $S$-constructible for some
finite poset $S$ in `Type`. -/
def IsConstructibleFunctor {K : Type u} [Field K] {P : Type v} [PartialOrder P]
    (M : P ⥤ FGModuleCat.{u} K) : Prop :=
  ∃ (S : Type) (_ : PartialOrder S), IsSConstructibleFunctor S M

/-- Constructibility witness destructor for `IsConstructibleFunctor`. -/
theorem IsConstructibleFunctor.elim {K : Type u} [Field K] {P : Type v} [PartialOrder P]
    {M : P ⥤ FGModuleCat.{u} K} (hM : IsConstructibleFunctor M) :
    ∃ (S : Type) (_ : PartialOrder S), Finite S ∧
      ∃ (α : S → P) (β : P → S) (gc : GaloisConnection α β)
        (M' : S ⥤ FGModuleCat.{u} K), Nonempty (gc.monotone_u.functor ⋙ M' ≅ M) :=
  hM

/-- Direct constructor for `IsSConstructibleFunctor` from its data. -/
theorem IsSConstructibleFunctor.mk' {K : Type u} [Field K] {P : Type v} [PartialOrder P]
    {S : Type*} [PartialOrder S] {M : P ⥤ FGModuleCat.{u} K}
    (hfin : Finite S) (α : S → P) (β : P → S) (gc : GaloisConnection α β)
    (M' : S ⥤ FGModuleCat.{u} K) (e : gc.monotone_u.functor ⋙ M' ≅ M) :
    IsSConstructibleFunctor S M :=
  ⟨hfin, α, β, gc, M', ⟨e⟩⟩

/-- Universe-polymorphic bridge showing that $S$-constructibility for any finite poset `S : Type*`
implies `IsConstructibleFunctor`. -/
theorem IsSConstructibleFunctor.isConstructibleFunctor {K : Type u} [Field K]
    {P : Type v} [PartialOrder P] {S : Type*} [PartialOrder S]
    {M : P ⥤ FGModuleCat.{u} K} (hM : IsSConstructibleFunctor S M) :
    IsConstructibleFunctor M := by
  classical
  rcases hM with ⟨hfin, α, β, gc, M', ⟨eIso⟩⟩
  cases nonempty_fintype S
  let e := Fintype.equivFin S
  let instPO : PartialOrder (FinLiftPoset (Fintype.card S)) :=
    PartialOrder.lift (fun x ↦ e.symm x.val) (fun x y h ↦ by
      have hv : x.val = y.val := e.symm.injective h
      cases x; cases y; cases hv; rfl)
  let _ : PartialOrder (FinLiftPoset (Fintype.card S)) := instPO
  let _ : Finite (FinLiftPoset (Fintype.card S)) :=
    Finite.of_injective (fun x ↦ x.val) (fun x y h ↦ by cases x; cases y; cases h; rfl)
  let fromS : S → FinLiftPoset (Fintype.card S) := fun s ↦ ⟨e s⟩
  let toS : FinLiftPoset (Fintype.card S) → S := fun x ↦ e.symm x.val
  have hmono_toS : Monotone toS := fun _ _ h ↦ h
  have hmono_fromS : Monotone fromS := fun s₁ s₂ h ↦ by
    change e.symm (e s₁) ≤ e.symm (e s₂)
    simpa [e.symm_apply_apply] using h
  have hgc : GaloisConnection (α ∘ toS) (fromS ∘ β) := fun x p ↦ by
    change α (e.symm x.val) ≤ p ↔ e.symm x.val ≤ e.symm (e (β p))
    rw [e.symm_apply_apply]
    exact gc (e.symm x.val) p
  let M'' : FinLiftPoset (Fintype.card S) ⥤ FGModuleCat.{u} K := hmono_toS.functor ⋙ M'
  let heqObj : ∀ p : P, (hgc.monotone_u.functor ⋙ M'').obj p = (gc.monotone_u.functor ⋙ M').obj p :=
    fun p ↦ congrArg M'.obj (e.symm_apply_apply (β p))
  have hnat : hgc.monotone_u.functor ⋙ M'' ≅ M :=
    NatIso.ofComponents (fun p ↦ eqToIso (heqObj p) ≪≫ eIso.app p) fun {p q} f ↦ by
      have he := eIso.hom.naturality f
      simp only [Functor.comp_obj, Functor.comp_map] at he
      change (M''.map (hgc.monotone_u.functor.map f) ≫ eqToHom (heqObj q)) ≫ eIso.hom.app q =
        (eqToHom (heqObj p) ≫ eIso.hom.app p) ≫ M.map f
      rw [Category.assoc (eqToHom (heqObj p)), ← he, ← Category.assoc]
      refine congrArg (· ≫ eIso.hom.app q) ?_
      change M'.map (hmono_toS.functor.map (hgc.monotone_u.functor.map f)) ≫
          eqToHom (heqObj q) =
        eqToHom (heqObj p) ≫ M'.map (gc.monotone_u.functor.map f)
      have hsub : ∀ {s₁ s₂ t₁ t₂ : S} (h₁ : s₁ = t₁) (h₂ : s₂ = t₂)
          (g₁ : s₁ ⟶ s₂) (g₂ : t₁ ⟶ t₂),
          M'.map g₁ ≫ eqToHom (congrArg M'.obj h₂) =
            eqToHom (congrArg M'.obj h₁) ≫ M'.map g₂ := by
        intro s₁ s₂ t₁ t₂ h₁ h₂ g₁ g₂
        cases h₁; cases h₂
        simp [Subsingleton.elim g₁ g₂]
      exact hsub (e.symm_apply_apply (β p)) (e.symm_apply_apply (β q)) _ _
  exact ⟨FinLiftPoset (Fintype.card S), instPO, inferInstance, α ∘ toS, fromS ∘ β, hgc,
    M'', ⟨hnat⟩⟩

/-- Every functor on a finite poset $P$ is constructible (via the identity Galois connection). -/
theorem isConstructibleFunctor_of_finite {K : Type u} [Field K] {P : Type v} [PartialOrder P]
    [Finite P] (M : P ⥤ FGModuleCat.{u} K) : IsConstructibleFunctor M :=
  IsSConstructibleFunctor.isConstructibleFunctor
    ⟨inferInstance, _root_.id, _root_.id, GaloisConnection.id, M, ⟨Functor.leftUnitor M⟩⟩

/-- There is no Galois connection $\alpha : S \leftrightarrows \mathbb{R} : \beta$ between any
finite poset $S$ and $\mathbb{R}$. -/
theorem not_exists_galoisConnection_finite_real (S : Type*) [Preorder S] [Finite S] :
    ¬ ∃ (α : S → ℝ) (β : ℝ → S), GaloisConnection α β := by
  classical
  cases nonempty_fintype S
  rintro ⟨α, β, gc⟩
  have hne : (Finset.univ : Finset S).Nonempty := ⟨β 0, Finset.mem_univ _⟩
  let m : ℝ := Finset.inf' Finset.univ hne α
  have hle : α (β (m - 1)) ≤ m - 1 := gc.l_u_le (m - 1)
  have hmin : m ≤ α (β (m - 1)) := Finset.inf'_le α (Finset.mem_univ _)
  linarith

/-- There are no constructible functors defined on $\mathbb{R}$. -/
theorem not_isConstructibleFunctor_real {K : Type u} [Field K]
    (M : ℝ ⥤ FGModuleCat.{u} K) : ¬ IsConstructibleFunctor M := by
  rintro ⟨S, _, _, α, β, gc, _, _⟩
  exact not_exists_galoisConnection_finite_real S ⟨α, β, gc⟩

/-- Any poset $P$ with a bottom element $\bot$ (including $[0,\infty]$, $[0,\infty)$,
$[-\infty,\infty]$, and $[-\infty,\infty)$) admits a Galois connection from the singleton poset
`Unit` via $\alpha(*) = \bot$, hence admits constructible functors.
-/
theorem exists_isConstructibleFunctor_orderBot (K : Type u) [Field K] (P : Type v)
    [PartialOrder P] [OrderBot P] :
    ∃ M : P ⥤ FGModuleCat.{u} K,
      IsConstructibleFunctor M ∧ Nonempty (M.obj ⊥ ≅ FGModuleCat.of K K) := by
  have gc : GaloisConnection (fun _ : Unit ↦ (⊥ : P)) (fun _ : P ↦ ()) := fun _ _ ↦ by simp
  let M' : Unit ⥤ FGModuleCat.{u} K := (Functor.const Unit).obj (FGModuleCat.of K K)
  refine ⟨gc.monotone_u.functor ⋙ M', ⟨Unit, inferInstance, inferInstance,
    fun _ ↦ ⊥, fun _ ↦ (), gc, M', ⟨Iso.refl _⟩⟩, ⟨Iso.refl _⟩⟩

/-- Explicit instantiation of `exists_isConstructibleFunctor_orderBot` on the four posets named in
Remark 4.2: $[0,\infty]$ (`ℝ≥0∞`), $[0,\infty)$ (`ℝ≥0`), $[-\infty,\infty]$ (`EReal`), and
$[-\infty,\infty)$ (`WithBot ℝ`). -/
theorem exists_constructibleFunctors_extended_reals (K : Type u) [Field K] :
    (∃ M : ℝ≥0∞ ⥤ FGModuleCat.{u} K, IsConstructibleFunctor M) ∧
    (∃ M : ℝ≥0 ⥤ FGModuleCat.{u} K, IsConstructibleFunctor M) ∧
    (∃ M : EReal ⥤ FGModuleCat.{u} K, IsConstructibleFunctor M) ∧
    (∃ M : WithBot ℝ ⥤ FGModuleCat.{u} K, IsConstructibleFunctor M) := by
  obtain ⟨M₁, h₁, _⟩ := exists_isConstructibleFunctor_orderBot K ℝ≥0∞
  obtain ⟨M₂, h₂, _⟩ := exists_isConstructibleFunctor_orderBot K ℝ≥0
  obtain ⟨M₃, h₃, _⟩ := exists_isConstructibleFunctor_orderBot K EReal
  obtain ⟨M₄, h₄, _⟩ := exists_isConstructibleFunctor_orderBot K (WithBot ℝ)
  exact ⟨⟨M₁, h₁⟩, ⟨M₂, h₂⟩, ⟨M₃, h₃⟩, ⟨M₄, h₄⟩⟩

/-- Remark 4.2 (`main.tex:520`): none of the four extended-real posets `[0, ∞]` (`ℝ≥0∞`),
`[0, ∞)` (`ℝ≥0`), `[-∞, ∞]` (`EReal`), or `[-∞, ∞)` (`WithBot ℝ`) admits a Galois insertion
from any finite preordered set $S$. -/
theorem not_exists_galoisInsertion_finite_extended_reals (S : Type*) [Preorder S] [Finite S] :
    (¬ ∃ (α : S → ℝ≥0∞) (β : ℝ≥0∞ → S), Nonempty (GaloisInsertion α β)) ∧
    (¬ ∃ (α : S → ℝ≥0) (β : ℝ≥0 → S), Nonempty (GaloisInsertion α β)) ∧
    (¬ ∃ (α : S → EReal) (β : EReal → S), Nonempty (GaloisInsertion α β)) ∧
    (¬ ∃ (α : S → WithBot ℝ) (β : WithBot ℝ → S), Nonempty (GaloisInsertion α β)) := by
  refine ⟨not_exists_galoisInsertion_finite_ennreal S, ?_, ?_, ?_⟩
  · rintro ⟨α, β, ⟨gi⟩⟩
    have hfin : Finite ℝ≥0 := Finite.of_surjective α gi.l_surjective
    have hinf : Infinite ℝ≥0 := Infinite.of_injective (Nat.cast : ℕ → ℝ≥0) Nat.cast_injective
    exact hinf.not_finite hfin
  · rintro ⟨α, β, ⟨gi⟩⟩
    have hfin : Finite EReal := Finite.of_surjective α gi.l_surjective
    have hinf : Infinite EReal := Infinite.of_injective (Nat.cast : ℕ → EReal) Nat.cast_injective
    exact hinf.not_finite hfin
  · rintro ⟨α, β, ⟨gi⟩⟩
    have hfin : Finite (WithBot ℝ) := Finite.of_surjective α gi.l_surjective
    have hinf : Infinite (WithBot ℝ) :=
      Infinite.of_injective (fun n : ℕ ↦ ((n : ℝ) : WithBot ℝ))
        (WithBot.coe_injective.comp Nat.cast_injective)
    exact hinf.not_finite hfin

/-! ### 2. The Category $\mathsf{PMod}$ of Persistence Modules -/

/-- A bundled persistence module over a field $K$: a poset $P$
equipped with a constructible functor $M : P \to \mathsf{Vec}_K$. -/
structure PersistenceModule (K : Type u) [Field K] where
  /-- Underlying indexing poset $P$. -/
  Poset : Type v
  /-- Partial order on `Poset`. -/
  [instPartialOrder : PartialOrder Poset]
  /-- Underlying constructible functor $P \to \mathsf{Vec}_K$. -/
  functor : Poset ⥤ FGModuleCat.{u} K
  /-- Constructibility witness. -/
  constructible : IsConstructibleFunctor functor

scoped[Papers.arxiv_2201_06650] attribute [instance] PersistenceModule.instPartialOrder

namespace PersistenceModule

variable {K : Type u} [Field K]

/-- A morphism in $\mathsf{PMod}$ from $M : P \to \mathsf{Vec}_K$ to $N : Q \to \mathsf{Vec}_K$
consists of a Galois connection $f : P \leftrightarrows Q : g$ such that $M \circ g \cong N$. -/
structure Hom (M N : PersistenceModule.{u, v} K) where
  /-- Left adjoint $f : P \to Q$. -/
  leftAdj : M.Poset → N.Poset
  /-- Right adjoint $g : Q \to P$. -/
  rightAdj : N.Poset → M.Poset
  /-- Galois connection witness $f \dashv g$. -/
  gc : GaloisConnection leftAdj rightAdj
  /-- Isomorphism witness $M \circ g \cong N$. -/
  iso_exists : Nonempty (gc.monotone_u.functor ⋙ M.functor ≅ N.functor)

/-- Two morphisms in $\mathsf{PMod}$ coincide iff their left adjoints coincide (since right
adjoints of Galois connections between posets are uniquely determined). -/
@[ext]
theorem Hom.ext {M N : PersistenceModule.{u, v} K} {φ ψ : Hom M N}
    (h : φ.leftAdj = ψ.leftAdj) : φ = ψ := by
  have hg : φ.rightAdj = ψ.rightAdj := funext fun q ↦
    φ.gc.u_unique ψ.gc (fun p ↦ congr_fun h p)
  cases φ; cases ψ
  cases h; cases hg
  rfl

/-- Identity morphism in $\mathsf{PMod}$. -/
def Hom.id (M : PersistenceModule.{u, v} K) : Hom M M where
  leftAdj := _root_.id
  rightAdj := _root_.id
  gc := GaloisConnection.id
  iso_exists := ⟨Functor.leftUnitor M.functor⟩

/-- Composition of morphisms in $\mathsf{PMod}$. -/
def Hom.comp {L M N : PersistenceModule.{u, v} K} (φ : Hom L M) (ψ : Hom M N) : Hom L N where
  leftAdj := ψ.leftAdj ∘ φ.leftAdj
  rightAdj := φ.rightAdj ∘ ψ.rightAdj
  gc := φ.gc.compose ψ.gc
  iso_exists := by
    obtain ⟨e₁⟩ := φ.iso_exists
    obtain ⟨e₂⟩ := ψ.iso_exists
    have hfun : (φ.gc.compose ψ.gc).monotone_u.functor =
        ψ.gc.monotone_u.functor ⋙ φ.gc.monotone_u.functor :=
      CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
    refine ⟨eqToIso (congrArg (· ⋙ L.functor) hfun) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft ψ.gc.monotone_u.functor e₁ ≪≫ e₂⟩

/-- Category instance on `PersistenceModule K` ($\mathsf{PMod}$). -/
instance instCategory : Category (PersistenceModule.{u, v} K) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

@[simp]
theorem id_leftAdj (M : PersistenceModule.{u, v} K) :
    (𝟙 M : M ⟶ M).leftAdj = _root_.id := by
  change (Hom.id M).leftAdj = _root_.id
  rfl

@[simp]
theorem id_rightAdj (M : PersistenceModule.{u, v} K) :
    (𝟙 M : M ⟶ M).rightAdj = _root_.id := by
  change (Hom.id M).rightAdj = _root_.id
  rfl

@[simp]
theorem comp_leftAdj {L M N : PersistenceModule.{u, v} K} (φ : L ⟶ M) (ψ : M ⟶ N) :
    (φ ≫ ψ).leftAdj = ψ.leftAdj ∘ φ.leftAdj := by
  change (Hom.comp φ ψ).leftAdj = ψ.leftAdj ∘ φ.leftAdj
  rfl

@[simp]
theorem comp_rightAdj {L M N : PersistenceModule.{u, v} K} (φ : L ⟶ M) (ψ : M ⟶ N) :
    (φ ≫ ψ).rightAdj = φ.rightAdj ∘ ψ.rightAdj := by
  change (Hom.comp φ ψ).rightAdj = φ.rightAdj ∘ ψ.rightAdj
  rfl

end PersistenceModule

/-! ### 3. Principal Free Modules $\mathbb{K}^{\uparrow a}$ and Concrete Examples -/

section FreeModules

variable (K : Type u) [Field K] {P : Type v} [Preorder P]

/-- Active generator subtype $\{i \in \iota \mid \mathrm{gen}(i) \le b\}$ in `Type`, used as the
coordinate basis of $\bigoplus_{i \in \iota} \mathbb{K}^{\uparrow \mathrm{gen}(i)}$ at $b \in P$. -/
abbrev ActiveGen {ι : Type} (gen : ι → P) (b : P) : Type :=
  {i : ι // gen i ≤ b}

private noncomputable def extendActiveLinearMap {ι : Type} (gen : ι → P) {b c : P}
    (_hbc : b ≤ c) :
    (ActiveGen gen b → K) →ₗ[K] (ActiveGen gen c → K) where
  toFun v j := by
    classical
    exact if hj : gen j.1 ≤ b then v ⟨j.1, hj⟩ else 0
  map_add' v₁ v₂ := by
    classical
    ext j; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' r v := by
    classical
    ext j; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

/-- Explicit coordinate functor $\bigoplus_{i \in \iota} \mathbb{K}^{\uparrow \mathrm{gen}(i)} :
P \to \mathsf{Vec}_K$ indexed by a finite type `ι : Type`. -/
noncomputable def freeModelFunctor {ι : Type} [Finite ι] (gen : ι → P) :
    P ⥤ FGModuleCat.{u} K where
  obj b :=
    let _ : Finite (ActiveGen gen b) := Subtype.finite
    let _ : Module.Finite K (ActiveGen gen b → K) := by
      classical
      cases nonempty_fintype (ActiveGen gen b)
      infer_instance
    FGModuleCat.of K (ActiveGen gen b → K)
  map {b c} f := FGModuleCat.ofHom (extendActiveLinearMap K gen f.le)
  map_id b := by
    classical
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    funext j
    change (if hj : gen j.1 ≤ b then v ⟨j.1, hj⟩ else 0) = v j
    simp [j.2]
  map_comp {a b c} f g := by
    classical
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    funext j
    change (if hja : gen j.1 ≤ a then v ⟨j.1, hja⟩ else 0) =
      if hjb : gen j.1 ≤ b then (if hja : gen j.1 ≤ a then v ⟨j.1, hja⟩ else 0) else 0
    by_cases hja : gen j.1 ≤ a
    · have hjb : gen j.1 ≤ b := hja.trans f.le
      simp [hja, hjb]
    · split_ifs <;> rfl

/-- Linear equivalence `(freeModelFunctor K gen).obj b ≃ₗ[K] (ActiveGen gen b → K)`. -/
noncomputable def freeModelFunctorObjEquiv {ι : Type} [Finite ι] (gen : ι → P) (b : P) :
    ((freeModelFunctor K gen).obj b : Type u) ≃ₗ[K] (ActiveGen gen b → K) := by
  let equiv : ((freeModelFunctor K gen).obj b : Type u) ≃ₗ[K] (ActiveGen gen b → K) :=
    LinearEquiv.refl K (ActiveGen gen b → K)
  exact equiv

/-- Evaluation of `freeModelFunctor` transition maps on an index already active at `b`. -/
@[simp]
theorem freeModelFunctor_map_apply_of_le {ι : Type} [Finite ι] (gen : ι → P) {b c : P}
    (hbc : b ≤ c) (v : ((freeModelFunctor K gen).obj b : Type u)) (j : ActiveGen gen c)
    (hj : gen j.1 ≤ b) :
    freeModelFunctorObjEquiv K gen c
        (((freeModelFunctor K gen).map (homOfLE hbc)).hom.hom v) j =
      freeModelFunctorObjEquiv K gen b v ⟨j.1, hj⟩ := by
  classical
  change (if h : gen j.1 ≤ b then v ⟨j.1, h⟩ else 0) = v ⟨j.1, hj⟩
  simp [hj]

/-- Evaluation of `freeModelFunctor` transition maps on an index not yet active at `b`. -/
@[simp]
theorem freeModelFunctor_map_apply_of_not_le {ι : Type} [Finite ι] (gen : ι → P) {b c : P}
    (hbc : b ≤ c) (v : ((freeModelFunctor K gen).obj b : Type u)) (j : ActiveGen gen c)
    (hj : ¬ gen j.1 ≤ b) :
    freeModelFunctorObjEquiv K gen c
        (((freeModelFunctor K gen).map (homOfLE hbc)).hom.hom v) j = 0 := by
  classical
  change (if h : gen j.1 ≤ b then v ⟨j.1, h⟩ else 0) = 0
  simp [hj]

/-- Transition maps in `freeModelFunctor K gen` are injective for every $b \le c$. -/
theorem freeModelFunctor_map_injective {ι : Type} [Finite ι] (gen : ι → P) {b c : P}
    (hbc : b ≤ c) :
    Function.Injective (((freeModelFunctor K gen).map (homOfLE hbc)).hom.hom) := by
  classical
  intro v₁ v₂ h
  funext i
  have hi := congr_fun h ⟨i.1, i.2.trans hbc⟩
  change (if hj : gen i.1 ≤ b then v₁ ⟨i.1, hj⟩ else 0) =
    (if hj : gen i.1 ≤ b then v₂ ⟨i.1, hj⟩ else 0) at hi
  simpa [i.2] using hi

/-- Principal upset functor $\mathbb{K}^{\uparrow a} : P \to \mathsf{Vec}_K$ (`main.tex:535–545`),
taking value $K$ on $\uparrow a = \{b \in P \mid a \le b\}$ with identity transition maps and $0$
elsewhere. -/
noncomputable def upsetFunctor (a : P) : P ⥤ FGModuleCat.{u} K :=
  freeModelFunctor K (fun _ : Unit ↦ a)

/-- Identification of `upsetFunctor K a` with `freeModelFunctor K (fun _ : Unit ↦ a)`. -/
theorem upsetFunctor_eq_freeModelFunctor (a : P) :
    upsetFunctor K a = freeModelFunctor K (fun _ : Unit ↦ a) := by
  unfold upsetFunctor; rfl

/-- For $a \le b$, $(\mathbb{K}^{\uparrow a})(b) \simeq_K K$. -/
noncomputable def upsetFunctorObjEquivOfLe {a b : P} (hab : a ≤ b) :
    ((upsetFunctor K a).obj b : Type u) ≃ₗ[K] K := by
  let equiv : (ActiveGen (fun _ : Unit ↦ a) b → K) ≃ₗ[K] K :=
    { toFun := fun v ↦ v ⟨(), hab⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun x _ ↦ x
      left_inv := fun _ ↦ funext fun ⟨⟨⟩, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (freeModelFunctorObjEquiv K (fun _ : Unit ↦ a) b).trans equiv

/-- Transition maps of `upsetFunctor K a` act as the identity under `upsetFunctorObjEquivOfLe`
for $a \le b \le c$. -/
@[simp]
theorem upsetFunctorObjEquivOfLe_map {a b c : P} (hab : a ≤ b) (hbc : b ≤ c)
    (v : ((upsetFunctor K a).obj b : Type u)) :
    upsetFunctorObjEquivOfLe K (hab.trans hbc)
        (((upsetFunctor K a).map (homOfLE hbc)).hom.hom v) =
      upsetFunctorObjEquivOfLe K hab v := by
  classical
  change (if h : a ≤ b then v ⟨(), h⟩ else 0) = v ⟨(), hab⟩
  simp [hab]

/-- For $a \not\le b$, $(\mathbb{K}^{\uparrow a})(b)$ is zero-dimensional (`Subsingleton`). -/
theorem subsingleton_upsetFunctor_obj_of_not_le {a b : P} (hab : ¬ a ≤ b) :
    Subsingleton ((upsetFunctor K a).obj b : Type u) :=
  ⟨fun v₁ v₂ ↦ by
    apply (freeModelFunctorObjEquiv K (fun _ : Unit ↦ a) b).injective
    funext j
    exact absurd j.2 hab⟩


/-- Iterated categorical biproduct $\bigoplus_{i \in \mathrm{Fin}\, n} \mathbb{K}^{\uparrow a_i}$
in $P \to \mathsf{Vec}_K$. -/
noncomputable def freeBiprodFunctor : ∀ {n : ℕ}, (Fin n → P) → (P ⥤ FGModuleCat.{u} K)
  | 0, _ => (Functor.const P).obj (FGModuleCat.of K PUnit)
  | n + 1, gen => upsetFunctor K (gen 0) ⊞ freeBiprodFunctor (fun i : Fin n ↦ gen i.succ)

private noncomputable def sumProjLeft {ι₁ ι₂ : Type} (gen₁ : ι₁ → P) (gen₂ : ι₂ → P) (b : P) :
    (ActiveGen (Sum.elim gen₁ gen₂) b → K) →ₗ[K] (ActiveGen gen₁ b → K) where
  toFun v i := v ⟨Sum.inl i.1, i.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def sumProjRight {ι₁ ι₂ : Type} (gen₁ : ι₁ → P) (gen₂ : ι₂ → P) (b : P) :
    (ActiveGen (Sum.elim gen₁ gen₂) b → K) →ₗ[K] (ActiveGen gen₂ b → K) where
  toFun v j := v ⟨Sum.inr j.1, j.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def sumToBiprodLeft {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    (gen₁ : ι₁ → P) (gen₂ : ι₂ → P) (b : P) :
    ((freeModelFunctor K (Sum.elim gen₁ gen₂)).obj b : Type u) →ₗ[K]
      ((freeModelFunctor K gen₁).obj b : Type u) :=
  (freeModelFunctorObjEquiv K gen₁ b).symm.toLinearMap.comp
    ((sumProjLeft K gen₁ gen₂ b).comp
      (freeModelFunctorObjEquiv K (Sum.elim gen₁ gen₂) b).toLinearMap)

private noncomputable def sumToBiprodRight {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    (gen₁ : ι₁ → P) (gen₂ : ι₂ → P) (b : P) :
    ((freeModelFunctor K (Sum.elim gen₁ gen₂)).obj b : Type u) →ₗ[K]
      ((freeModelFunctor K gen₂).obj b : Type u) :=
  (freeModelFunctorObjEquiv K gen₂ b).symm.toLinearMap.comp
    ((sumProjRight K gen₁ gen₂ b).comp
      (freeModelFunctorObjEquiv K (Sum.elim gen₁ gen₂) b).toLinearMap)

private theorem sumToBiprodLeft_apply {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    (gen₁ : ι₁ → P) (gen₂ : ι₂ → P) (b : P)
    (v : ((freeModelFunctor K (Sum.elim gen₁ gen₂)).obj b : Type u)) (i : ActiveGen gen₁ b) :
    freeModelFunctorObjEquiv K gen₁ b (sumToBiprodLeft K gen₁ gen₂ b v) i =
      freeModelFunctorObjEquiv K (Sum.elim gen₁ gen₂) b v ⟨Sum.inl i.1, i.2⟩ := by
  unfold sumToBiprodLeft sumProjLeft
  simp

private theorem sumToBiprodRight_apply {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    (gen₁ : ι₁ → P) (gen₂ : ι₂ → P) (b : P)
    (v : ((freeModelFunctor K (Sum.elim gen₁ gen₂)).obj b : Type u)) (j : ActiveGen gen₂ b) :
    freeModelFunctorObjEquiv K gen₂ b (sumToBiprodRight K gen₁ gen₂ b v) j =
      freeModelFunctorObjEquiv K (Sum.elim gen₁ gen₂) b v ⟨Sum.inr j.1, j.2⟩ := by
  unfold sumToBiprodRight sumProjRight
  simp

private noncomputable def biprodToSumCoord {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    (gen₁ : ι₁ → P) (gen₂ : ι₂ → P) (b : P) :
    (((freeModelFunctor K gen₁ ⊞ freeModelFunctor K gen₂).obj b) : Type u) →ₗ[K]
      (ActiveGen (Sum.elim gen₁ gen₂) b → K) :=
  let X₁ : P ⥤ FGModuleCat.{u} K := freeModelFunctor K gen₁
  let X₂ : P ⥤ FGModuleCat.{u} K := freeModelFunctor K gen₂
  let fstNat : X₁ ⊞ X₂ ⟶ X₁ := biprod.fst
  let sndNat : X₁ ⊞ X₂ ⟶ X₂ := biprod.snd
  { toFun := fun z k ↦
      match k with
      | ⟨Sum.inl i, hi⟩ => freeModelFunctorObjEquiv K gen₁ b ((fstNat.app b).hom.hom z) ⟨i, hi⟩
      | ⟨Sum.inr j, hj⟩ => freeModelFunctorObjEquiv K gen₂ b ((sndNat.app b).hom.hom z) ⟨j, hj⟩
    map_add' := fun z₁ z₂ ↦ funext fun ⟨s, hs⟩ ↦ by
      cases s with
      | inl i =>
        dsimp only
        rw [map_add, map_add]
        rfl
      | inr j =>
        dsimp only
        rw [map_add, map_add]
        rfl
    map_smul' := fun r z ↦ funext fun ⟨s, hs⟩ ↦ by
      cases s with
      | inl i =>
        dsimp only
        rw [map_smul, map_smul]
        rfl
      | inr j =>
        dsimp only
        rw [map_smul, map_smul]
        rfl }

private noncomputable def biprodToSumMap {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    (gen₁ : ι₁ → P) (gen₂ : ι₂ → P) (b : P) :
    (((freeModelFunctor K gen₁ ⊞ freeModelFunctor K gen₂).obj b) : Type u) →ₗ[K]
      ((freeModelFunctor K (Sum.elim gen₁ gen₂)).obj b : Type u) :=
  (freeModelFunctorObjEquiv K (Sum.elim gen₁ gen₂) b).symm.toLinearMap.comp
    (biprodToSumCoord K gen₁ gen₂ b)

private theorem biprodToSumMap_apply_inl {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    (gen₁ : ι₁ → P) (gen₂ : ι₂ → P) (b : P)
    (z : (((freeModelFunctor K gen₁ ⊞ freeModelFunctor K gen₂).obj b) : Type u))
    (i : ι₁) (hi : Sum.elim gen₁ gen₂ (Sum.inl i) ≤ b) :
    freeModelFunctorObjEquiv K (Sum.elim gen₁ gen₂) b (biprodToSumMap K gen₁ gen₂ b z)
        ⟨Sum.inl i, hi⟩ =
      freeModelFunctorObjEquiv K gen₁ b
        (((biprod.fst : freeModelFunctor K gen₁ ⊞ freeModelFunctor K gen₂ ⟶
          freeModelFunctor K gen₁).app b).hom.hom z) ⟨i, hi⟩ := by
  unfold biprodToSumMap biprodToSumCoord
  simp

private theorem biprodToSumMap_apply_inr {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    (gen₁ : ι₁ → P) (gen₂ : ι₂ → P) (b : P)
    (z : (((freeModelFunctor K gen₁ ⊞ freeModelFunctor K gen₂).obj b) : Type u))
    (j : ι₂) (hj : Sum.elim gen₁ gen₂ (Sum.inr j) ≤ b) :
    freeModelFunctorObjEquiv K (Sum.elim gen₁ gen₂) b (biprodToSumMap K gen₁ gen₂ b z)
        ⟨Sum.inr j, hj⟩ =
      freeModelFunctorObjEquiv K gen₂ b
        (((biprod.snd : freeModelFunctor K gen₁ ⊞ freeModelFunctor K gen₂ ⟶
          freeModelFunctor K gen₂).app b).hom.hom z) ⟨j, hj⟩ := by
  unfold biprodToSumMap biprodToSumCoord
  simp

/-- Natural isomorphism between `freeModelFunctor K (Sum.elim gen₁ gen₂)` and the binary biproduct
`freeModelFunctor K gen₁ ⊞ freeModelFunctor K gen₂`. -/
noncomputable def freeModelFunctorSumIso {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    (gen₁ : ι₁ → P) (gen₂ : ι₂ → P) :
    freeModelFunctor K (Sum.elim gen₁ gen₂) ≅
      freeModelFunctor K gen₁ ⊞ freeModelFunctor K gen₂ := by
  classical
  let X₁ : P ⥤ FGModuleCat.{u} K := freeModelFunctor K gen₁
  let X₂ : P ⥤ FGModuleCat.{u} K := freeModelFunctor K gen₂
  let X : P ⥤ FGModuleCat.{u} K := freeModelFunctor K (Sum.elim gen₁ gen₂)
  let inlNat : X₁ ⟶ X₁ ⊞ X₂ := biprod.inl
  let inrNat : X₂ ⟶ X₁ ⊞ X₂ := biprod.inr
  let fstNat : X₁ ⊞ X₂ ⟶ X₁ := biprod.fst
  let sndNat : X₁ ⊞ X₂ ⟶ X₂ := biprod.snd
  refine NatIso.ofComponents
    (fun b ↦
      let p₁ : X.obj b ⟶ X₁.obj b := FGModuleCat.ofHom (sumToBiprodLeft K gen₁ gen₂ b)
      let p₂ : X.obj b ⟶ X₂.obj b := FGModuleCat.ofHom (sumToBiprodRight K gen₁ gen₂ b)
      let invMap := biprodToSumMap K gen₁ gen₂ b
      { hom := p₁ ≫ inlNat.app b + p₂ ≫ inrNat.app b
        inv := FGModuleCat.ofHom invMap
        hom_inv_id := by
          apply FGModuleCat.hom_ext
          apply LinearMap.ext
          intro v
          apply (freeModelFunctorObjEquiv K (Sum.elim gen₁ gen₂) b).injective
          funext ⟨s, hs⟩
          have h11 : inlNat.app b ≫ fstNat.app b = 𝟙 (X₁.obj b) :=
            congrFun (congrArg NatTrans.app (biprod.inl_fst (X := X₁) (Y := X₂))) b
          have h12 : inlNat.app b ≫ sndNat.app b = 0 :=
            congrFun (congrArg NatTrans.app (biprod.inl_snd (X := X₁) (Y := X₂))) b
          have h21 : inrNat.app b ≫ fstNat.app b = 0 :=
            congrFun (congrArg NatTrans.app (biprod.inr_fst (X := X₁) (Y := X₂))) b
          have h22 : inrNat.app b ≫ sndNat.app b = 𝟙 (X₂.obj b) :=
            congrFun (congrArg NatTrans.app (biprod.inr_snd (X := X₁) (Y := X₂))) b
          change freeModelFunctorObjEquiv K (Sum.elim gen₁ gen₂) b
              (invMap ((p₁ ≫ inlNat.app b + p₂ ≫ inrNat.app b).hom.hom v)) ⟨s, hs⟩ =
            freeModelFunctorObjEquiv K (Sum.elim gen₁ gen₂) b v ⟨s, hs⟩
          cases s with
          | inl i =>
            rw [biprodToSumMap_apply_inl]
            have hc : (p₁ ≫ inlNat.app b + p₂ ≫ inrNat.app b) ≫ fstNat.app b = p₁ := by
              rw [Preadditive.add_comp, Category.assoc, h11, Category.comp_id,
                Category.assoc, h21, Limits.comp_zero, add_zero]
            have hv := congrArg (fun m : X.obj b ⟶ X₁.obj b ↦
              freeModelFunctorObjEquiv K gen₁ b (m.hom.hom v) ⟨i, hs⟩) hc
            change freeModelFunctorObjEquiv K gen₁ b
                ((fstNat.app b).hom.hom ((p₁ ≫ inlNat.app b + p₂ ≫ inrNat.app b).hom.hom v))
                ⟨i, hs⟩ =
              freeModelFunctorObjEquiv K gen₁ b (sumToBiprodLeft K gen₁ gen₂ b v) ⟨i, hs⟩ at hv
            rw [hv, sumToBiprodLeft_apply]
          | inr j =>
            rw [biprodToSumMap_apply_inr]
            have hc : (p₁ ≫ inlNat.app b + p₂ ≫ inrNat.app b) ≫ sndNat.app b = p₂ := by
              rw [Preadditive.add_comp, Category.assoc, h12, Limits.comp_zero,
                Category.assoc, h22, Category.comp_id, zero_add]
            have hv := congrArg (fun m : X.obj b ⟶ X₂.obj b ↦
              freeModelFunctorObjEquiv K gen₂ b (m.hom.hom v) ⟨j, hs⟩) hc
            change freeModelFunctorObjEquiv K gen₂ b
                ((sndNat.app b).hom.hom ((p₁ ≫ inlNat.app b + p₂ ≫ inrNat.app b).hom.hom v))
                ⟨j, hs⟩ =
              freeModelFunctorObjEquiv K gen₂ b (sumToBiprodRight K gen₁ gen₂ b v) ⟨j, hs⟩ at hv
            rw [hv, sumToBiprodRight_apply]
        inv_hom_id := by
          apply FGModuleCat.hom_ext
          apply LinearMap.ext
          intro z
          have htot : fstNat.app b ≫ inlNat.app b + sndNat.app b ≫ inrNat.app b =
              𝟙 ((X₁ ⊞ X₂).obj b) :=
            congrFun (congrArg NatTrans.app (biprod.total (X := X₁) (Y := X₂))) b
          have hp1 : FGModuleCat.ofHom invMap ≫ p₁ = fstNat.app b := by
            apply FGModuleCat.hom_ext
            apply LinearMap.ext
            intro w
            apply (freeModelFunctorObjEquiv K gen₁ b).injective
            funext ⟨i, hi⟩
            change freeModelFunctorObjEquiv K gen₁ b (sumToBiprodLeft K gen₁ gen₂ b (invMap w))
                ⟨i, hi⟩ =
              freeModelFunctorObjEquiv K gen₁ b ((fstNat.app b).hom.hom w) ⟨i, hi⟩
            rw [sumToBiprodLeft_apply]
            exact biprodToSumMap_apply_inl K gen₁ gen₂ b w i hi
          have hp2 : FGModuleCat.ofHom invMap ≫ p₂ = sndNat.app b := by
            apply FGModuleCat.hom_ext
            apply LinearMap.ext
            intro w
            apply (freeModelFunctorObjEquiv K gen₂ b).injective
            funext ⟨j, hj⟩
            change freeModelFunctorObjEquiv K gen₂ b (sumToBiprodRight K gen₁ gen₂ b (invMap w))
                ⟨j, hj⟩ =
              freeModelFunctorObjEquiv K gen₂ b ((sndNat.app b).hom.hom w) ⟨j, hj⟩
            rw [sumToBiprodRight_apply]
            exact biprodToSumMap_apply_inr K gen₁ gen₂ b w j hj
          have hcomp : FGModuleCat.ofHom invMap ≫ (p₁ ≫ inlNat.app b + p₂ ≫ inrNat.app b) =
              𝟙 ((X₁ ⊞ X₂).obj b) := by
            rw [Preadditive.comp_add, ← Category.assoc, hp1, ← Category.assoc, hp2, htot]
          exact congrArg (fun m : (X₁ ⊞ X₂).obj b ⟶ (X₁ ⊞ X₂).obj b ↦ m.hom.hom z) hcomp })
    fun {b c} f ↦ by
      apply FGModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      have hinl : X₁.map f ≫ inlNat.app c = inlNat.app b ≫ (X₁ ⊞ X₂).map f :=
        inlNat.naturality f
      have hinr : X₂.map f ≫ inrNat.app c = inrNat.app b ≫ (X₁ ⊞ X₂).map f :=
        inrNat.naturality f
      let p₁b : X.obj b ⟶ X₁.obj b := FGModuleCat.ofHom (sumToBiprodLeft K gen₁ gen₂ b)
      let p₁c : X.obj c ⟶ X₁.obj c := FGModuleCat.ofHom (sumToBiprodLeft K gen₁ gen₂ c)
      let p₂b : X.obj b ⟶ X₂.obj b := FGModuleCat.ofHom (sumToBiprodRight K gen₁ gen₂ b)
      let p₂c : X.obj c ⟶ X₂.obj c := FGModuleCat.ofHom (sumToBiprodRight K gen₁ gen₂ c)
      have hp1 : X.map f ≫ p₁c = p₁b ≫ X₁.map f := by
        apply FGModuleCat.hom_ext
        apply LinearMap.ext
        intro u
        apply (freeModelFunctorObjEquiv K gen₁ c).injective
        funext ⟨i, hi⟩
        change freeModelFunctorObjEquiv K gen₁ c
            (sumToBiprodLeft K gen₁ gen₂ c ((X.map f).hom.hom u)) ⟨i, hi⟩ =
          freeModelFunctorObjEquiv K gen₁ c
            ((X₁.map f).hom.hom (sumToBiprodLeft K gen₁ gen₂ b u)) ⟨i, hi⟩
        rw [sumToBiprodLeft_apply]
        have hLHS := freeModelFunctor_map_apply_of_le (P := P) K (Sum.elim gen₁ gen₂) f.le u
          ⟨Sum.inl i, hi⟩
        have hLHS' := freeModelFunctor_map_apply_of_not_le (P := P) K (Sum.elim gen₁ gen₂) f.le u
          ⟨Sum.inl i, hi⟩
        have hRHS := freeModelFunctor_map_apply_of_le (P := P) K gen₁ f.le
          (sumToBiprodLeft K gen₁ gen₂ b u) ⟨i, hi⟩
        have hRHS' := freeModelFunctor_map_apply_of_not_le (P := P) K gen₁ f.le
          (sumToBiprodLeft K gen₁ gen₂ b u) ⟨i, hi⟩
        change freeModelFunctorObjEquiv K (Sum.elim gen₁ gen₂) c
            (((freeModelFunctor K (Sum.elim gen₁ gen₂)).map (homOfLE f.le)).hom.hom u)
            ⟨Sum.inl i, hi⟩ =
          freeModelFunctorObjEquiv K gen₁ c
            (((freeModelFunctor K gen₁).map (homOfLE f.le)).hom.hom
              (sumToBiprodLeft K gen₁ gen₂ b u)) ⟨i, hi⟩
        by_cases hbi : gen₁ i ≤ b
        · rw [hLHS hbi, hRHS hbi, sumToBiprodLeft_apply]
        · rw [hLHS' hbi, hRHS' hbi]
      have hp2 : X.map f ≫ p₂c = p₂b ≫ X₂.map f := by
        apply FGModuleCat.hom_ext
        apply LinearMap.ext
        intro u
        apply (freeModelFunctorObjEquiv K gen₂ c).injective
        funext ⟨j, hj⟩
        change freeModelFunctorObjEquiv K gen₂ c
            (sumToBiprodRight K gen₁ gen₂ c ((X.map f).hom.hom u)) ⟨j, hj⟩ =
          freeModelFunctorObjEquiv K gen₂ c
            ((X₂.map f).hom.hom (sumToBiprodRight K gen₁ gen₂ b u)) ⟨j, hj⟩
        rw [sumToBiprodRight_apply]
        have hLHS := freeModelFunctor_map_apply_of_le (P := P) K (Sum.elim gen₁ gen₂) f.le u
          ⟨Sum.inr j, hj⟩
        have hLHS' := freeModelFunctor_map_apply_of_not_le (P := P) K (Sum.elim gen₁ gen₂) f.le u
          ⟨Sum.inr j, hj⟩
        have hRHS := freeModelFunctor_map_apply_of_le (P := P) K gen₂ f.le
          (sumToBiprodRight K gen₁ gen₂ b u) ⟨j, hj⟩
        have hRHS' := freeModelFunctor_map_apply_of_not_le (P := P) K gen₂ f.le
          (sumToBiprodRight K gen₁ gen₂ b u) ⟨j, hj⟩
        change freeModelFunctorObjEquiv K (Sum.elim gen₁ gen₂) c
            (((freeModelFunctor K (Sum.elim gen₁ gen₂)).map (homOfLE f.le)).hom.hom u)
            ⟨Sum.inr j, hj⟩ =
          freeModelFunctorObjEquiv K gen₂ c
            (((freeModelFunctor K gen₂).map (homOfLE f.le)).hom.hom
              (sumToBiprodRight K gen₁ gen₂ b u)) ⟨j, hj⟩
        by_cases hbj : gen₂ j ≤ b
        · rw [hLHS hbj, hRHS hbj, sumToBiprodRight_apply]
        · rw [hLHS' hbj, hRHS' hbj]
      have heq : X.map f ≫ (p₁c ≫ inlNat.app c + p₂c ≫ inrNat.app c) =
          (p₁b ≫ inlNat.app b + p₂b ≫ inrNat.app b) ≫ (X₁ ⊞ X₂).map f := by
        rw [Preadditive.comp_add, Preadditive.add_comp, ← Category.assoc, hp1, Category.assoc, hinl,
          ← Category.assoc, ← Category.assoc, hp2, Category.assoc p₂b, hinr, ← Category.assoc]
      exact congrArg (fun m : X.obj b ⟶ (X₁ ⊞ X₂).obj c ↦ m.hom.hom v) heq

/-- Reindexing `freeModelFunctor` along a bijection `e : ι₁ ≃ ι₂` yields a naturally isomorphic
functor. -/
noncomputable def freeModelFunctorEquivIso {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    (e : ι₁ ≃ ι₂) (gen : ι₂ → P) :
    freeModelFunctor K (gen ∘ e) ≅ freeModelFunctor K gen := by
  classical
  refine NatIso.ofComponents
    (fun b ↦ LinearEquiv.toFGModuleCatIso
      { toFun := fun v j ↦ v ⟨e.symm j.1, by simp [j.2]⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun w i ↦ w ⟨e i.1, i.2⟩
        left_inv := fun v ↦ funext fun i ↦ by simp
        right_inv := fun w ↦ funext fun j ↦ by simp })
    fun {b c} f ↦ by
      apply FGModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      funext j
      change (if hj : gen (e (e.symm j.1)) ≤ b then v ⟨e.symm j.1, hj⟩ else 0) =
        (if hj : gen j.1 ≤ b then v ⟨e.symm j.1, by simpa using hj⟩ else 0)
      by_cases hj : gen j.1 ≤ b
      · simp [hj]
      · simp [hj]

/-- Reindexing `freeModelFunctor` along an arbitrary extensionally equal generator map yields a
naturally isomorphic functor. -/
noncomputable def freeModelFunctorCongrIso {ι : Type} [Finite ι] {gen₁ gen₂ : ι → P}
    (h : gen₁ = gen₂) :
    freeModelFunctor K gen₁ ≅ freeModelFunctor K gen₂ :=
  eqToIso (congrArg (fun g ↦ freeModelFunctor K g) h)

/-- Natural isomorphism `freeModelFunctor K gen ≅ freeBiprodFunctor K gen` for every finite tuple
`gen : Fin n → P`. -/
noncomputable def freeModelIsoFreeBiprod : ∀ {n : ℕ} (gen : Fin n → P),
    freeModelFunctor K gen ≅ freeBiprodFunctor K gen
  | 0, gen =>
      NatIso.ofComponents
        (fun b ↦ LinearEquiv.toFGModuleCatIso
          { toFun := fun _ ↦ PUnit.unit
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            invFun := fun _ i ↦ Fin.elim0 i.1
            left_inv := fun v ↦ funext fun i ↦ Fin.elim0 i.1
            right_inv := fun u ↦ by cases u; rfl })
        fun {b c} f ↦ by
          apply FGModuleCat.hom_ext
          apply LinearMap.ext
          intro _
          change PUnit.unit =
            (((Functor.const P).obj (FGModuleCat.of K PUnit)).map f).hom.hom PUnit.unit
          rfl
  | n + 1, gen =>
      let e : Unit ⊕ Fin n ≃ Fin (n + 1) :=
        { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
          invFun := Fin.cases (Sum.inl ()) Sum.inr
          left_inv := fun x ↦ by rcases x with ⟨⟩ | i <;> simp
          right_inv := fun i ↦ by refine Fin.cases ?_ ?_ i <;> simp }
      have hgen : gen ∘ e = Sum.elim (fun _ : Unit ↦ gen 0) (fun i : Fin n ↦ gen i.succ) := by
        funext x
        rcases x with ⟨⟩ | i <;> rfl
      (freeModelFunctorEquivIso K e gen).symm ≪≫
        freeModelFunctorCongrIso K hgen ≪≫
        freeModelFunctorSumIso K (fun _ : Unit ↦ gen 0) (fun i : Fin n ↦ gen i.succ) ≪≫
        biprod.mapIso (Iso.refl _) (freeModelIsoFreeBiprod (fun i : Fin n ↦ gen i.succ))

end FreeModules

/-! ### 4. Concrete Example on `DiamondYPoset` -/

section ExampleY

private theorem diamondY_a_lt_b : (.a : DiamondYPoset) < .b :=
  DiamondYPoset.relations_spec.1

private theorem diamondY_b_lt_c : (.b : DiamondYPoset) < .c :=
  DiamondYPoset.relations_spec.2.1

private theorem diamondY_b_lt_d : (.b : DiamondYPoset) < .d :=
  DiamondYPoset.relations_spec.2.2.1

private theorem diamondY_not_c_le_d : ¬ ((.c : DiamondYPoset) ≤ .d) :=
  DiamondYPoset.relations_spec.2.2.2.1

private theorem diamondY_not_d_le_c : ¬ ((.d : DiamondYPoset) ≤ .c) :=
  DiamondYPoset.relations_spec.2.2.2.2

/-- Exact characterization of the partial order on `DiamondYPoset` for callers across module
boundaries. -/
theorem diamondY_le_iff (x y : DiamondYPoset) :
    x ≤ y ↔
      match x, y with
      | .a, _ => True
      | .b, .b | .b, .c | .b, .d => True
      | .c, .c => True
      | .d, .d => True
      | _, _ => False := by
  have hab : (.a : DiamondYPoset) ≤ .b := diamondY_a_lt_b.le
  have hbc : (.b : DiamondYPoset) ≤ .c := diamondY_b_lt_c.le
  have hbd : (.b : DiamondYPoset) ≤ .d := diamondY_b_lt_d.le
  have hba : ¬ ((.b : DiamondYPoset) ≤ .a) := fun h ↦ diamondY_a_lt_b.not_ge h
  have hcb : ¬ ((.c : DiamondYPoset) ≤ .b) := fun h ↦ diamondY_b_lt_c.not_ge h
  have hdb : ¬ ((.d : DiamondYPoset) ≤ .b) := fun h ↦ diamondY_b_lt_d.not_ge h
  have hca : ¬ ((.c : DiamondYPoset) ≤ .a) := fun h ↦ hcb (h.trans hab)
  have hda : ¬ ((.d : DiamondYPoset) ≤ .a) := fun h ↦ hdb (h.trans hab)
  cases x <;> cases y
  · exact ⟨fun _ ↦ trivial, fun _ ↦ le_rfl⟩
  · exact ⟨fun _ ↦ trivial, fun _ ↦ hab⟩
  · exact ⟨fun _ ↦ trivial, fun _ ↦ hab.trans hbc⟩
  · exact ⟨fun _ ↦ trivial, fun _ ↦ hab.trans hbd⟩
  · exact ⟨fun h ↦ False.elim (hba h), fun h ↦ False.elim h⟩
  · exact ⟨fun _ ↦ trivial, fun _ ↦ le_rfl⟩
  · exact ⟨fun _ ↦ trivial, fun _ ↦ hbc⟩
  · exact ⟨fun _ ↦ trivial, fun _ ↦ hbd⟩
  · exact ⟨fun h ↦ False.elim (hca h), fun h ↦ False.elim h⟩
  · exact ⟨fun h ↦ False.elim (hcb h), fun h ↦ False.elim h⟩
  · exact ⟨fun _ ↦ trivial, fun _ ↦ le_rfl⟩
  · exact ⟨fun h ↦ False.elim (diamondY_not_c_le_d h), fun h ↦ False.elim h⟩
  · exact ⟨fun h ↦ False.elim (hda h), fun h ↦ False.elim h⟩
  · exact ⟨fun h ↦ False.elim (hdb h), fun h ↦ False.elim h⟩
  · exact ⟨fun h ↦ False.elim (diamondY_not_d_le_c h), fun h ↦ False.elim h⟩
  · exact ⟨fun _ ↦ trivial, fun _ ↦ le_rfl⟩

/-- Coordinate dimension of the persistence module `exampleYModule` at each node of
`DiamondYPoset`. -/
def exampleYDim : DiamondYPoset → ℕ
  | .a => 4
  | .b => 3
  | .c => 1
  | .d => 0

@[simp]
theorem exampleYDim_a : exampleYDim .a = 4 := by
  unfold exampleYDim; rfl

@[simp]
theorem exampleYDim_b : exampleYDim .b = 3 := by
  unfold exampleYDim; rfl

@[simp]
theorem exampleYDim_c : exampleYDim .c = 1 := by
  unfold exampleYDim; rfl

@[simp]
theorem exampleYDim_d : exampleYDim .d = 0 := by
  unfold exampleYDim; rfl

private def exampleYMapAux (K : Type u) [Field K] :
    (x y : DiamondYPoset) → (Fin (exampleYDim x) → K) →ₗ[K] (Fin (exampleYDim y) → K)
  | .a, .a => LinearMap.id
  | .b, .b => LinearMap.id
  | .c, .c => LinearMap.id
  | .d, .d => LinearMap.id
  | .a, .b =>
      { toFun := fun v i ↦ v ⟨i.1, Nat.lt_trans i.2 (by decide)⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  | .a, .c =>
      { toFun := fun v _ ↦ v ⟨0, by decide⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  | .b, .c =>
      { toFun := fun v _ ↦ v ⟨0, by decide⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  | _, _ => 0

/-- Concrete persistence module $M : P \to \mathsf{Vec}_K$ on `DiamondYPoset` from Example 4.5
(`main.tex:547–564`, Figure 2): $M(a) = K^4$, $M(b) = K^3$, $M(c) = K^1$,
$M(d) = K^0$, with projections $\pi(x,y,z,w) = (x,y,z)$ and $\theta(x,y,z) = x$. -/
noncomputable def exampleYModule (K : Type u) [Field K] :
    DiamondYPoset ⥤ FGModuleCat.{u} K where
  obj x := FGModuleCat.of K (Fin (exampleYDim x) → K)
  map {x y} _ := FGModuleCat.ofHom (exampleYMapAux K x y)
  map_id x := by
    cases x <;> apply FGModuleCat.hom_ext <;> apply LinearMap.ext <;> intro v <;> rfl
  map_comp {x y z} f g := by
    have hf : x ≤ y := f.le
    have hg : y ≤ z := g.le
    rw [diamondY_le_iff] at hf hg
    cases x <;> cases y <;> cases z <;>
      first
      | exact False.elim hf
      | exact False.elim hg
      | (apply FGModuleCat.hom_ext
         apply LinearMap.ext
         intro v
         funext i
         first
         | exact Fin.elim0 i
         | rfl)

/-- Linear equivalence `(exampleYModule K).obj x ≃ₗ[K] (Fin (exampleYDim x) → K)`. -/
noncomputable def exampleYModuleObjEquiv (K : Type u) [Field K] (x : DiamondYPoset) :
    ((exampleYModule K).obj x : Type u) ≃ₗ[K] (Fin (exampleYDim x) → K) := by
  let equiv : ((exampleYModule K).obj x : Type u) ≃ₗ[K] (Fin (exampleYDim x) → K) :=
    LinearEquiv.refl K (Fin (exampleYDim x) → K)
  exact equiv

/-- Evaluation of `(exampleYModule K).map` at `(a, b)`. -/
theorem exampleYModule_map_ab (K : Type u) [Field K] (h : (.a : DiamondYPoset) ≤ .b)
    (v : (exampleYModule K).obj .a) (i : Fin (exampleYDim .b)) :
    exampleYModuleObjEquiv K .b (((exampleYModule K).map (homOfLE h)).hom.hom v) i =
      exampleYModuleObjEquiv K .a v ⟨i.1, Nat.lt_trans i.2 (by decide)⟩ := by
  unfold exampleYModuleObjEquiv exampleYModule
  rfl

/-- Evaluation of `(exampleYModule K).map` at `(b, c)`. -/
theorem exampleYModule_map_bc (K : Type u) [Field K] (h : (.b : DiamondYPoset) ≤ .c)
    (v : (exampleYModule K).obj .b) (i : Fin (exampleYDim .c)) :
    exampleYModuleObjEquiv K .c (((exampleYModule K).map (homOfLE h)).hom.hom v) i =
      exampleYModuleObjEquiv K .b v ⟨0, by decide⟩ := by
  unfold exampleYModuleObjEquiv exampleYModule
  rfl

/-- Evaluation of `(exampleYModule K).map` at `(a, c)`. -/
theorem exampleYModule_map_ac (K : Type u) [Field K] (h : (.a : DiamondYPoset) ≤ .c)
    (v : (exampleYModule K).obj .a) (i : Fin (exampleYDim .c)) :
    exampleYModuleObjEquiv K .c (((exampleYModule K).map (homOfLE h)).hom.hom v) i =
      exampleYModuleObjEquiv K .a v ⟨0, by decide⟩ := by
  unfold exampleYModuleObjEquiv exampleYModule
  rfl

/-- Evaluation of `(exampleYModule K).map` at `(b, d)` and `(a, d)` (zero maps). -/
theorem exampleYModule_map_subsingleton_d (K : Type u) [Field K] :
    Subsingleton ((exampleYModule K).obj .d : Type u) :=
  ⟨fun u₁ u₂ ↦ by
    apply (exampleYModuleObjEquiv K .d).injective
    funext i
    exact Fin.elim0 i⟩

end ExampleY

end Papers.arxiv_2201_06650
