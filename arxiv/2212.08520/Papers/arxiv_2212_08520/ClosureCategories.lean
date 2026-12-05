module
/-
Source paper attribution (adapted work):
Authors: Abha Tripathi and S. P. Tiwari.
Title: "On categories of spaces with L-fuzzy partitions, L-fuzzy closure system spaces and
coalgebras (dialgebras)", arXiv:2212.08520 (v1), https://arxiv.org/abs/2212.08520.
Copyright (c) 2022 Abha Tripathi and S. P. Tiwari. Licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties of any kind
(CC BY 4.0, Section 5 disclaimer of warranties).
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
from the source preprint; nothing herein implies endorsement by the original authors or licensors.
-/

public import Papers.arxiv_2212_08520.CategoryPrelims
public import Papers.arxiv_2212_08520.ResiduatedLattice

/-!
# Categories of $L$-Fuzzy Closure System Spaces and $L$-Fuzzy Closure Spaces

Formalization of Section 4 (lines 342–392 and 444–460) of Abha Tripathi and S. P. Tiwari,
*On categories of spaces with $L$-fuzzy partitions, $L$-fuzzy closure system spaces and coalgebras
(dialgebras)* (`arXiv:2212.08520v1`), under standard Lean axioms:

1. **Categories $\mathbf{FCSS}$ and $\mathbf{EFCSS}$** (`Definition 4.1`, `Definition 4.2`,
   `Remark 4.1`, `Proposition 4.1`): basic infimum API for `IsLFuzzyClosureSystem`, scaled
   continuous maps `LFuzzyClosureSystemSpace.Hom`, category structure on
   `LFuzzyClosureSystemSpace`, the full subcategory `EnrichedLFuzzyClosureSystemSpace` via
   `CategoryTheory.ObjectProperty.FullSubcategory`, its inclusion `efcssInclusion`, and the
   concrete `[0, 1]`-valued witness `impZeroOneNatEFCSS`.
2. **Initial and terminal objects in $\mathbf{FCSS}$** (`Proposition 4.2`, `Proposition 4.3`):
   initiality of `emptyFCSS`, counterexample `maxUnitFCSS` on `unitInterval` showing not every
   singleton closure system is terminal, terminality of `minUnitFCSS`, and the uniqueness
   characterization `nonempty_isTerminal_punit_iff_eq_minUnitFCSS`.
3. **Semiadditive structure on commutative-monoid closure system spaces** (`Proposition 4.4`):
   counterexamples on `unitInterval` and `ℕ` (`not_forall_add_eq_inf_nat_unitInterval`,
   `not_fcssHom_zero_nat_unitInterval`, `not_comp_add_const_one_nat`), the semiadditive category
   `AddMonoidLFuzzyClosureSystemSpace` with `Semiadditive` instance and faithful forgetful functor
   `forgetToFCSS`, and the non-idempotent `[0, 1]`-valued witness `natProdAddMonoidFCSS`.
4. **Categories $\mathbf{FCS}$, $\mathbf{SFCS}$, and Moore variants** (`Definition 4.3`,
   `Remark 4.2`, `Proposition 4.8`): scaled continuous maps and categories for
   `LFuzzyClosureSpace`, `StrongLFuzzyClosureSpace`, `LFuzzyMooreClosureSpace`, and
   `StrongLFuzzyMooreClosureSpace`, full inclusion functors, and `supBoolSFCS`.
-/

namespace Papers.arxiv_2212_08520

public section

open CategoryTheory
open scoped Quantale unitInterval

/-! ### 1. $L$-Fuzzy Closure System Spaces and the Categories `FCSS` and `EFCSS` -/

section ClosureSystemPredicates

universe u v

/-- An $L$-fuzzy closure system sends the constant-`1` fuzzy set to `1`. -/
lemma IsLFuzzyClosureSystem.map_one {L : Type*} [CompleteLattice L] [One L] {X : Type*}
    {Υ : FuzzySet.LFuzzySet L X → L} (hΥ : IsLFuzzyClosureSystem Υ) : Υ 1 = 1 :=
  (isLFuzzyClosureSystem_iff.mp hΥ).1

/-- An $L$-fuzzy closure system satisfies `(⨅ f ∈ S, Υ f) ≤ Υ (sInf S)` on subsets `S`. -/
lemma IsLFuzzyClosureSystem.sInf_le {L : Type*} [CompleteLattice L] [One L] {X : Type*}
    {Υ : FuzzySet.LFuzzySet L X → L} (hΥ : IsLFuzzyClosureSystem Υ)
    (S : Set (FuzzySet.LFuzzySet L X)) :
    (⨅ f ∈ S, Υ f) ≤ Υ (sInf S) :=
  (isLFuzzyClosureSystem_iff.mp hΥ).2 S

/-- An $L$-fuzzy closure system satisfies `(⨅ i, Υ (f i)) ≤ Υ (⨅ i, f i)` for families indexed by
any sort `ι`. -/
theorem IsLFuzzyClosureSystem.iInf_le {ι : Sort*} {L : Type*} [CompleteLattice L] [One L]
    {X : Type*} {Υ : FuzzySet.LFuzzySet L X → L} (hΥ : IsLFuzzyClosureSystem Υ)
    (f : ι → FuzzySet.LFuzzySet L X) :
    (⨅ i, Υ (f i)) ≤ Υ (⨅ i, f i) := by
  have h := hΥ.sInf_le (Set.range f)
  rwa [iInf_range] at h

/-- An $L$-fuzzy closure system satisfies `Υ f ⊓ Υ g ≤ Υ (f ⊓ g)` on binary meets. -/
theorem IsLFuzzyClosureSystem.inf_le {L : Type*} [CompleteLattice L] [One L] {X : Type*}
    {Υ : FuzzySet.LFuzzySet L X → L} (hΥ : IsLFuzzyClosureSystem Υ)
    (f g : FuzzySet.LFuzzySet L X) :
    Υ f ⊓ Υ g ≤ Υ (f ⊓ g) := by
  have h := hΥ.iInf_le (fun b : Bool ↦ cond b f g)
  simpa [iInf_bool_eq] using h

/-- Equivalence of `IsLFuzzyClosureSystem` with preservation of indexed infima over arbitrary index
types in `Type (max u v)`. -/
theorem isLFuzzyClosureSystem_iff_forall_iInf {L : Type u} [CompleteLattice L] [One L]
    {X : Type v} {Υ : FuzzySet.LFuzzySet L X → L} :
    IsLFuzzyClosureSystem Υ ↔
      Υ 1 = 1 ∧ ∀ (J : Type (max u v)) (f : J → FuzzySet.LFuzzySet L X),
        (⨅ i, Υ (f i)) ≤ Υ (⨅ i, f i) := by
  refine ⟨fun hΥ ↦ ⟨hΥ.map_one, fun _ f ↦ hΥ.iInf_le f⟩, fun ⟨h1, hiInf⟩ ↦ ?_⟩
  refine isLFuzzyClosureSystem_iff.mpr ⟨h1, fun S ↦ ?_⟩
  have h := hiInf (↥S) Subtype.val
  rwa [iInf_subtype, ← sInf_eq_iInf'] at h

/-- Every strong functional fixing `1` over an integral commutative quantale assigns value `1` to
every constant $L$-fuzzy set `constFuzzy X a`. -/
theorem IsStrongClosureSystem.apply_constFuzzy {L : Type*} [CompleteLattice L] [CommMonoid L]
    [MultiplicativeLattice.IsIntegral L] {X : Type*} {Υ : FuzzySet.LFuzzySet L X → L}
    (hS : IsStrongClosureSystem Υ) (h1 : Υ 1 = 1) (a : L) :
    Υ (constFuzzy X a) = 1 := by
  rw [← one_le_iff_eq_one]
  have hmul : constFuzzy X a * (1 : FuzzySet.LFuzzySet L X) = constFuzzy X a := by
    ext x; simp
  calc (1 : L) = Υ 1 := h1.symm
    _ ≤ Υ (constFuzzy X a * 1) := isStrongClosureSystem_iff.mp hS a 1
    _ = Υ (constFuzzy X a) := by rw [hmul]

end ClosureSystemPredicates

section ClosureSystemCategory

universe u v

/-- Composition of scaled continuity witnesses for $L$-fuzzy closure system functionals. -/
theorem exists_scale_comp_sys {L : Type u} [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] [Fact (MultiplicativeLattice.IsDomain L)] {X Y Z : Type v}
    {sysX : FuzzySet.LFuzzySet L X → L} {sysY : FuzzySet.LFuzzySet L Y → L}
    {sysZ : FuzzySet.LFuzzySet L Z → L} {φ : X → Y} {ψ : Y → Z}
    (hφ : ∃ l : L, ⊥ < l ∧ ∀ f : FuzzySet.LFuzzySet L Y, sysY f * l ≤ sysX (zadehPull φ f))
    (hψ : ∃ l : L, ⊥ < l ∧ ∀ g : FuzzySet.LFuzzySet L Z, sysZ g * l ≤ sysY (zadehPull ψ g)) :
    ∃ l : L, ⊥ < l ∧ ∀ g : FuzzySet.LFuzzySet L Z,
      sysZ g * l ≤ sysX (zadehPull (ψ ∘ φ) g) := by
  obtain ⟨l₁, hl₁, h₁⟩ := hφ
  obtain ⟨l₂, hl₂, h₂⟩ := hψ
  refine ⟨l₂ * l₁, bot_lt_mul' hl₂ hl₁, fun g ↦ ?_⟩
  calc sysZ g * (l₂ * l₁)
      = (sysZ g * l₂) * l₁ := (mul_assoc _ _ _).symm
    _ ≤ sysY (zadehPull ψ g) * l₁ := mul_le_mul_left (h₂ g) l₁
    _ ≤ sysX (zadehPull φ (zadehPull ψ g)) := h₁ (zadehPull ψ g)
    _ = sysX (zadehPull (ψ ∘ φ) g) := by rw [← zadehPull_comp]

namespace LFuzzyClosureSystemSpace

/-- A continuous function (`FCSS`-morphism, `Definition 4.2`, `\label{cc}`) between $L$-fuzzy
closure system spaces `X` and `Y`. -/
@[ext] structure Hom {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    (X Y : LFuzzyClosureSystemSpace.{u, v} L) where
  /-- The underlying function between point carriers. -/
  toFun : X.carrier → Y.carrier
  /-- Existence of a strictly positive scale witnessing continuity of `toFun`. -/
  exists_scale : ∃ l : L, ⊥ < l ∧
    ∀ f : FuzzySet.LFuzzySet L Y.carrier, Y.sys f * l ≤ X.sys (zadehPull toFun f)

/-- Equivalence between the monoidal-product and residuated forms of the continuity condition for
functions between $L$-fuzzy closure system spaces (`Definition 4.2`). -/
theorem exists_scale_iff_residuated {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    {X Y : LFuzzyClosureSystemSpace.{u, v} L} (φ : X.carrier → Y.carrier) :
    (∃ l : L, ⊥ < l ∧ ∀ f : FuzzySet.LFuzzySet L Y.carrier,
        Y.sys f * l ≤ X.sys (zadehPull φ f)) ↔
      ∃ l : L, ⊥ < l ∧ ∀ f : FuzzySet.LFuzzySet L Y.carrier,
        Y.sys f ≤ l ⇨ᵣ X.sys (zadehPull φ f) := by
  simp only [le_rightMulResiduation_iff]

/-- At unit scale `l = 1`, the scaled continuity inequality reduces to the unscaled inequality
`∀ f, Y.sys f ≤ X.sys (zadehPull φ f)` (`Remark 4.1`). -/
theorem scale_one_iff {L : Type u} [CompleteLattice L] [CommMonoid L]
    {X Y : LFuzzyClosureSystemSpace.{u, v} L} (φ : X.carrier → Y.carrier) :
    (∀ f : FuzzySet.LFuzzySet L Y.carrier, Y.sys f * 1 ≤ X.sys (zadehPull φ f)) ↔
      ∀ f : FuzzySet.LFuzzySet L Y.carrier, Y.sys f ≤ X.sys (zadehPull φ f) := by
  simp only [mul_one]

/-- Any unscaled continuous map (`∀ f, Y.sys f ≤ X.sys (zadehPull φ f)`) defines a morphism of
$L$-fuzzy closure system spaces with unit scale `l = 1`. -/
@[expose] def Hom.ofLe {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    [MultiplicativeLattice.IsIntegral L] [Nontrivial L]
    {X Y : LFuzzyClosureSystemSpace.{u, v} L} (φ : X.carrier → Y.carrier)
    (hφ : ∀ f : FuzzySet.LFuzzySet L Y.carrier, Y.sys f ≤ X.sys (zadehPull φ f)) : Hom X Y where
  toFun := φ
  exists_scale := ⟨1, bot_lt_one, (scale_one_iff φ).mpr hφ⟩

@[simp, grind =] lemma Hom.ofLe_toFun {L : Type u} [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] [MultiplicativeLattice.IsIntegral L] [Nontrivial L]
    {X Y : LFuzzyClosureSystemSpace.{u, v} L} (φ : X.carrier → Y.carrier)
    (hφ : ∀ f : FuzzySet.LFuzzySet L Y.carrier, Y.sys f ≤ X.sys (zadehPull φ f)) :
    (Hom.ofLe φ hφ).toFun = φ := rfl

/-- $L$-fuzzy closure system spaces and their scaled continuous functions form a category
(`FCSS`, `Proposition 4.1`, `\label{clc}`). -/
instance instCategory {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)]
    [Nontrivial L] :
    Category (LFuzzyClosureSystemSpace.{u, v} L) where
  Hom := Hom
  id X := Hom.ofLe id fun f ↦ by rw [zadehPull_id]
  comp φ ψ :=
    { toFun := ψ.toFun ∘ φ.toFun
      exists_scale := exists_scale_comp_sys φ.exists_scale ψ.exists_scale }
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

section CategoryAPI

variable {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L]

@[ext] lemma hom_ext {X Y : LFuzzyClosureSystemSpace.{u, v} L} {φ ψ : X ⟶ Y}
    (h : φ.toFun = ψ.toFun) : φ = ψ := Hom.ext h

@[simp, grind =] lemma id_toFun (X : LFuzzyClosureSystemSpace.{u, v} L) :
    (𝟙 X : X ⟶ X).toFun = id := rfl

@[simp, grind =] lemma comp_toFun {X Y Z : LFuzzyClosureSystemSpace.{u, v} L}
    (φ : X ⟶ Y) (ψ : Y ⟶ Z) : (φ ≫ ψ).toFun = ψ.toFun ∘ φ.toFun := rfl

end CategoryAPI

end LFuzzyClosureSystemSpace

/-- Full subcategory `EFCSS` of enriched $L$-fuzzy closure system spaces (`Proposition 4.1`). -/
abbrev EnrichedLFuzzyClosureSystemSpace (L : Type u) [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)]
    [Nontrivial L] : Type (max u (v + 1)) :=
  ObjectProperty.FullSubcategory fun X : LFuzzyClosureSystemSpace.{u, v} L ↦
    IsEnrichedClosureSystem X.sys

/-- The full and faithful inclusion functor `EFCSS ⥤ FCSS` forgetting enrichment. -/
abbrev efcssInclusion {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)]
    [Nontrivial L] :
    EnrichedLFuzzyClosureSystemSpace.{u, v} L ⥤ LFuzzyClosureSystemSpace.{u, v} L :=
  ObjectProperty.ι fun X : LFuzzyClosureSystemSpace.{u, v} L ↦ IsEnrichedClosureSystem X.sys

/-- Concrete `[0, 1]`-valued enriched $L$-fuzzy closure system space on `ℕ` sending `f` to
`f 0 ⇨ᵣ f 1`. -/
@[expose] noncomputable def impZeroOneNatEFCSS :
    EnrichedLFuzzyClosureSystemSpace.{0, 0} unitInterval :=
  ⟨{ carrier := ℕ
     sys := fun f : FuzzySet.LFuzzySet unitInterval ℕ ↦ f 0 ⇨ᵣ f 1
     isSystem := isLFuzzyClosureSystem_iff.mpr
       ⟨rightMulResiduation_one (1 : unitInterval), fun S ↦ by
         rw [FuzzySet.LFuzzySet.sInf_apply, FuzzySet.LFuzzySet.sInf_apply,
           le_rightMulResiduation_iff]
         refine le_sInf fun y ⟨f, hfS, hy⟩ ↦ ?_
         subst hy
         calc (⨅ g ∈ S, g 0 ⇨ᵣ g 1) *
               sInf ((fun μ : FuzzySet.LFuzzySet unitInterval ℕ ↦ μ 0) '' S)
             ≤ (f 0 ⇨ᵣ f 1) * f 0 :=
               mul_le_mul (iInf₂_le f hfS) (sInf_le ⟨f, hfS, rfl⟩) bot_le bot_le
           _ ≤ f 1 := rightMulResiduation_mul_le (f 0) (f 1)⟩ },
   isEnrichedClosureSystem_iff.mpr fun a (f : FuzzySet.LFuzzySet unitInterval ℕ) ↦ by
     simp only [fuzzyImp_apply, constFuzzy_apply]
     exact rightMulResiduation_le_rightMulResiduation_right a (f 0) (f 1)⟩

/-- The concrete `[0, 1]`-valued enriched closure system `impZeroOneNatEFCSS` on `ℕ` is also
strong. -/
theorem isStrongClosureSystem_impZeroOneNatEFCSS :
    IsStrongClosureSystem impZeroOneNatEFCSS.obj.sys :=
  isStrongClosureSystem_iff.mpr fun a (f : FuzzySet.LFuzzySet unitInterval ℕ) ↦
    rightMulResiduation_le_mul_rightMulResiduation_mul a (f 0) (f 1)

end ClosureSystemCategory

/-! ### 2. Initial and Terminal Objects in `FCSS` -/

section InitialAndTerminal

universe u v

/-- The canonical empty $L$-fuzzy closure system space `(PEmpty, 1)`. -/
@[expose] def emptyFCSS {L : Type u} [CompleteLattice L] [One L]
    [MultiplicativeLattice.IsIntegral L] :
    LFuzzyClosureSystemSpace.{u, v} L where
  carrier := PEmpty.{v + 1}
  sys _ := 1
  isSystem := isLFuzzyClosureSystem_iff.mpr ⟨rfl, fun _ ↦ le_one _⟩

@[simp] lemma emptyFCSS_carrier {L : Type u} [CompleteLattice L] [One L]
    [MultiplicativeLattice.IsIntegral L] : (emptyFCSS.{u, v} (L := L)).carrier = PEmpty.{v + 1} :=
  rfl

@[simp, grind =] lemma emptyFCSS_sys {L : Type u} [CompleteLattice L] [One L]
    [MultiplicativeLattice.IsIntegral L]
    (f : FuzzySet.LFuzzySet L (emptyFCSS.{u, v} (L := L)).carrier) :
    (emptyFCSS.{u, v} (L := L)).sys f = 1 := rfl

/-- Any $L$-fuzzy closure system space whose underlying carrier is empty is an initial object in
`LFuzzyClosureSystemSpace L` (`Proposition 4.2`). -/
def isInitialOfIsEmpty {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L]
    (X : LFuzzyClosureSystemSpace.{u, v} L) [IsEmpty X.carrier] :
    Limits.IsInitial X :=
  Limits.IsInitial.ofUniqueHom
    (fun Y ↦ LFuzzyClosureSystemSpace.Hom.ofLe isEmptyElim fun f ↦ by
      have hpull : zadehPull (isEmptyElim : X.carrier → Y.carrier) f = 1 :=
        FuzzySet.LFuzzySet.ext (funext fun x ↦ isEmptyElim x)
      rw [hpull, X.isSystem.map_one]
      exact le_one (Y.sys f))
    (fun _ _ ↦ LFuzzyClosureSystemSpace.Hom.ext (funext fun x ↦ isEmptyElim x))

/-- The canonical empty closure system space `emptyFCSS` is an initial object in
`LFuzzyClosureSystemSpace L` (`Proposition 4.2`). -/
def isInitialEmptyFCSS {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L] :
    Limits.IsInitial (emptyFCSS.{u, v} (L := L)) :=
  @isInitialOfIsEmpty.{u, v} L _ _ _ _ _ _ (emptyFCSS.{u, v} (L := L)) PEmpty.instIsEmpty

/-- The minimal $L$-fuzzy closure system on `X`, sending `1` to `1` and every `f ≠ 1` to `⊥`. -/
@[expose] def minClosureSystem {L : Type*} [CompleteLattice L] [One L] (X : Type*)
    (f : FuzzySet.LFuzzySet L X) : L :=
  ⨆ (_ : f = 1), 1

/-- Definitional unfolding of `minClosureSystem`. -/
lemma minClosureSystem_def {L : Type*} [CompleteLattice L] [One L] (X : Type*)
    (f : FuzzySet.LFuzzySet L X) :
    minClosureSystem X f = ⨆ (_ : f = 1), 1 := rfl

lemma minClosureSystem_of_eq_one {L : Type*} [CompleteLattice L] [One L] {X : Type*}
    {f : FuzzySet.LFuzzySet L X} (hf : f = 1) : minClosureSystem X f = 1 :=
  iSup_pos hf

lemma minClosureSystem_of_ne_one {L : Type*} [CompleteLattice L] [One L] {X : Type*}
    {f : FuzzySet.LFuzzySet L X} (hf : f ≠ 1) : minClosureSystem X f = ⊥ :=
  iSup_neg hf

@[simp] lemma minClosureSystem_one {L : Type*} [CompleteLattice L] [One L] (X : Type*) :
    minClosureSystem X (1 : FuzzySet.LFuzzySet L X) = 1 :=
  minClosureSystem_of_eq_one rfl

/-- Over any integral complete lattice, `minClosureSystem X` satisfies `IsLFuzzyClosureSystem`. -/
theorem isLFuzzyClosureSystem_minClosureSystem {L : Type*} [CompleteLattice L] [One L]
    [MultiplicativeLattice.IsIntegral L] (X : Type*) :
    IsLFuzzyClosureSystem (minClosureSystem (L := L) X) := by
  refine isLFuzzyClosureSystem_iff.mpr ⟨minClosureSystem_one X, fun S ↦ ?_⟩
  by_cases hS : ∀ f ∈ S, f = 1
  · have hsInf : sInf S = 1 := by
      ext x
      rw [FuzzySet.LFuzzySet.sInf_apply, lFuzzySet_one_apply]
      refine le_antisymm (le_one _) (le_sInf ?_)
      rintro _ ⟨f, hfS, rfl⟩
      exact (congr_arg (fun F : FuzzySet.LFuzzySet L X ↦ F x) (hS f hfS)).symm.le
    rw [hsInf, minClosureSystem_one]
    exact le_one _
  · push Not at hS
    obtain ⟨f₀, hf₀S, hf₀⟩ := hS
    exact (iInf₂_le f₀ hf₀S).trans ((minClosureSystem_of_ne_one hf₀).trans_le bot_le)

/-- The singleton $L$-fuzzy closure system space on `PUnit` equipped with the minimal closure
system (`1 ↦ 1`, and `f ↦ ⊥` for `f ≠ 1`). -/
@[expose] def minUnitFCSS {L : Type u} [CompleteLattice L] [One L]
    [MultiplicativeLattice.IsIntegral L] :
    LFuzzyClosureSystemSpace.{u, v} L where
  carrier := PUnit.{v + 1}
  sys := minClosureSystem PUnit.{v + 1}
  isSystem := isLFuzzyClosureSystem_minClosureSystem PUnit.{v + 1}

@[simp] lemma minUnitFCSS_carrier {L : Type u} [CompleteLattice L] [One L]
    [MultiplicativeLattice.IsIntegral L] :
    (minUnitFCSS.{u, v} (L := L)).carrier = PUnit.{v + 1} := rfl

@[simp, grind =] lemma minUnitFCSS_sys {L : Type u} [CompleteLattice L] [One L]
    [MultiplicativeLattice.IsIntegral L]
    (f : FuzzySet.LFuzzySet L (minUnitFCSS.{u, v} (L := L)).carrier) :
    (minUnitFCSS.{u, v} (L := L)).sys f = minClosureSystem PUnit.{v + 1} f := rfl

/-- The singleton `[0, 1]`-fuzzy closure system space on `PUnit` equipped with the maximal closure
system (`sys _ = 1`). -/
@[expose] def maxUnitFCSS : LFuzzyClosureSystemSpace.{0, 0} unitInterval where
  carrier := PUnit
  sys _ := 1
  isSystem := isLFuzzyClosureSystem_iff.mpr ⟨rfl, fun _ ↦ le_one _⟩

@[simp] lemma maxUnitFCSS_carrier : maxUnitFCSS.carrier = PUnit := rfl

@[simp, grind =] lemma maxUnitFCSS_sys (f : FuzzySet.LFuzzySet unitInterval maxUnitFCSS.carrier) :
    maxUnitFCSS.sys f = 1 := rfl

/-- Counterexample on `unitInterval`: there is no `FCSS`-morphism from the minimal singleton
closure system space `minUnitFCSS` to the maximal singleton closure system space `maxUnitFCSS`. -/
theorem isEmpty_hom_minUnitFCSS_maxUnitFCSS :
    IsEmpty (minUnitFCSS.{0, 0} (L := unitInterval) ⟶ maxUnitFCSS) := by
  refine ⟨fun φ ↦ ?_⟩
  obtain ⟨l, hl, hscale⟩ := φ.exists_scale
  let ψ : PUnit → PUnit := φ.toFun
  have hbot : (1 : unitInterval) * l ≤ minClosureSystem PUnit (zadehPull ψ ⊥) := hscale ⊥
  have hne : (⊥ : FuzzySet.LFuzzySet unitInterval PUnit) ≠ 1 := fun h ↦
    zero_ne_one (congr_arg (fun F : FuzzySet.LFuzzySet unitInterval PUnit ↦ F PUnit.unit) h)
  rw [one_mul, zadehPull_bot, minClosureSystem_of_ne_one hne] at hbot
  exact hl.not_ge hbot

/-- Not every closure system on a singleton is terminal in `FCSS`: `maxUnitFCSS` admits no
terminal-object structure over `unitInterval` (`Proposition 4.3` counterexample). -/
theorem not_nonempty_isTerminal_maxUnitFCSS : ¬ Nonempty (Limits.IsTerminal maxUnitFCSS) := by
  rintro ⟨hT⟩
  exact isEmpty_hom_minUnitFCSS_maxUnitFCSS.false (hT.from (minUnitFCSS.{0, 0} (L := unitInterval)))

/-- The singleton closure system space `minUnitFCSS` equipped with the minimal closure system is a
terminal object in `LFuzzyClosureSystemSpace L` (`Proposition 4.3`). -/
def isTerminalMinUnitFCSS {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)]
    [Nontrivial L] :
    Limits.IsTerminal (minUnitFCSS.{u, v} (L := L)) :=
  Limits.IsTerminal.ofUniqueHom
    (fun X ↦ LFuzzyClosureSystemSpace.Hom.ofLe
      (fun _ : X.carrier ↦ (PUnit.unit : (minUnitFCSS.{u, v} (L := L)).carrier)) fun f ↦ by
        dsimp [minUnitFCSS] at f ⊢
        rcases eq_or_ne f 1 with rfl | hf
        · rw [minClosureSystem_one, zadehPull_one, X.isSystem.map_one]
        · rw [minClosureSystem_of_ne_one hf]; exact bot_le)
    (fun _ φ ↦ LFuzzyClosureSystemSpace.Hom.ext (funext fun x ↦ by
      change (PUnit.unit : PUnit.{v + 1}) = (φ.toFun x : PUnit.{v + 1})
      exact Subsingleton.elim _ _))

/-- Over any nontrivial integral commutative quantale without bottom divisors, an $L$-fuzzy
closure system `Υ` on `PUnit` defines a terminal object in `FCSS` if and only if it coincides with
`minUnitFCSS` (`Proposition 4.3`). -/
theorem nonempty_isTerminal_punit_iff_eq_minUnitFCSS {L : Type u} [CompleteLattice L]
    [CommMonoid L] [IsQuantale L] [MultiplicativeLattice.IsIntegral L]
    [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L]
    (Υ : FuzzySet.LFuzzySet L PUnit.{v + 1} → L) (hΥ : IsLFuzzyClosureSystem Υ) :
    Nonempty (Limits.IsTerminal (⟨PUnit.{v + 1}, Υ, hΥ⟩ : LFuzzyClosureSystemSpace.{u, v} L)) ↔
      (⟨PUnit.{v + 1}, Υ, hΥ⟩ : LFuzzyClosureSystemSpace.{u, v} L) =
        minUnitFCSS.{u, v} (L := L) := by
  refine ⟨fun ⟨hT⟩ ↦ ?_, fun hEq ↦ hEq ▸ ⟨isTerminalMinUnitFCSS⟩⟩
  let φ : minUnitFCSS.{u, v} (L := L) ⟶ ⟨PUnit.{v + 1}, Υ, hΥ⟩ :=
    hT.from (minUnitFCSS.{u, v} (L := L))
  obtain ⟨l, hl, hscale⟩ := φ.exists_scale
  have hΥ_eq : Υ = minClosureSystem PUnit.{v + 1} := by
    ext f
    rcases eq_or_ne f 1 with rfl | hf
    · rw [hΥ.map_one, minClosureSystem_one]
    · have hle := hscale f
      dsimp [minUnitFCSS] at φ hscale hle
      have hpull : zadehPull φ.toFun f = f := by
        ext u
        change f (φ.toFun u) = f u
        congr 1
      rw [hpull, minClosureSystem_of_ne_one hf] at hle
      have hmul_bot : Υ f * l = ⊥ := le_bot_iff.mp hle
      have hΥf : Υ f = ⊥ :=
        (MultiplicativeLattice.isDomain_iff.mp Fact.out (Υ f) l hmul_bot).resolve_right hl.ne'
      rw [hΥf, minClosureSystem_of_ne_one hf]
  subst hΥ_eq
  rfl

end InitialAndTerminal

/-! ### 3. Discrepancy Counterexamples and Semiadditive Commutative-Monoid Closure Systems -/

section SemiadditiveCounterexamples

/-- Counterexample on `unitInterval` and `ℕ`: not every fuzzy set
`f : FuzzySet.LFuzzySet unitInterval ℕ` turns addition into binary meet (`f (x + y) =
  f x ⊓ f y`). -/
theorem not_forall_add_eq_inf_nat_unitInterval :
    ¬ ∀ (f : FuzzySet.LFuzzySet unitInterval ℕ) (x y : ℕ), f (x + y) = f x ⊓ f y := by
  intro h
  have h01 := h (crispIndicator {1}) 0 1
  have h0 : crispIndicator (L := unitInterval) ({1} : Set ℕ) 0 = ⊥ :=
    crispIndicator_singleton_of_ne (by decide)
  rw [Nat.zero_add, crispIndicator_singleton_self, h0, bot_inf_eq] at h01
  exact one_ne_zero h01

/-- The minimal `[0, 1]`-fuzzy closure system space on `ℕ`. -/
@[expose] noncomputable def minNatFCSS : LFuzzyClosureSystemSpace.{0, 0} unitInterval where
  carrier := ℕ
  sys := minClosureSystem ℕ
  isSystem := isLFuzzyClosureSystem_minClosureSystem ℕ

/-- The `[0, 1]`-fuzzy closure system space on `ℕ` given by evaluation at `1` (`sys f = f 1`). -/
@[expose] def evalOneNatFCSS : LFuzzyClosureSystemSpace.{0, 0} unitInterval where
  carrier := ℕ
  sys (f : FuzzySet.LFuzzySet unitInterval ℕ) := f 1
  isSystem := isLFuzzyClosureSystem_iff.mpr ⟨rfl, fun S ↦ by
    rw [FuzzySet.LFuzzySet.sInf_apply]; exact le_sInf fun _ ⟨f, hfS, hf⟩ ↦ hf ▸ iInf₂_le f hfS⟩

@[simp, grind =] lemma evalOneNatFCSS_sys
    (f : FuzzySet.LFuzzySet unitInterval evalOneNatFCSS.carrier) :
    evalOneNatFCSS.sys f = f (1 : ℕ) := rfl

/-- Counterexample on `unitInterval` and `ℕ`: the constant zero map `fun _ : ℕ ↦ 0` fails the
scaled continuity condition from `minNatFCSS` to `evalOneNatFCSS`. -/
theorem not_fcssHom_zero_nat_unitInterval :
    ¬ ∃ l : unitInterval, ⊥ < l ∧ ∀ f : FuzzySet.LFuzzySet unitInterval ℕ,
      evalOneNatFCSS.sys f * l ≤ minNatFCSS.sys (zadehPull (fun _ : ℕ ↦ (0 : ℕ)) f) := by
  rintro ⟨l, hl, hscale⟩
  have hf : crispIndicator (L := unitInterval) ({1} : Set ℕ) 1 * l ≤
      minClosureSystem ℕ
        (zadehPull (fun _ : ℕ ↦ (0 : ℕ)) (crispIndicator (L := unitInterval) {1})) :=
    hscale (crispIndicator {1})
  have h0 : crispIndicator (L := unitInterval) ({1} : Set ℕ) 0 = ⊥ :=
    crispIndicator_singleton_of_ne (by decide)
  have hpull_ne : zadehPull (fun _ : ℕ ↦ (0 : ℕ))
      (crispIndicator (L := unitInterval) ({1} : Set ℕ)) ≠ 1 := by
    intro hEq
    have hval := congr_arg (fun F : FuzzySet.LFuzzySet unitInterval ℕ ↦ F 0) hEq
    rw [zadehPull_apply, h0, lFuzzySet_one_apply] at hval
    exact zero_ne_one hval
  rw [crispIndicator_singleton_self, one_mul, minClosureSystem_of_ne_one hpull_ne] at hf
  exact hl.not_ge hf

/-- Post-composition by a non-additive map (`fun _ : ℕ ↦ 1`) fails left distributivity over
pointwise function addition (`ζ ∘ (ψ + η) ≠ ζ ∘ ψ + ζ ∘ η`). -/
theorem not_comp_add_const_one_nat :
    (fun _ : ℕ ↦ (1 : ℕ)) ∘ ((fun _ : ℕ ↦ (0 : ℕ)) + (fun _ : ℕ ↦ (0 : ℕ))) ≠
      ((fun _ : ℕ ↦ (1 : ℕ)) ∘ (fun _ : ℕ ↦ (0 : ℕ))) +
        ((fun _ : ℕ ↦ (1 : ℕ)) ∘ (fun _ : ℕ ↦ (0 : ℕ))) := by
  intro h
  have h0 := congr_fun h 0
  simp at h0

end SemiadditiveCounterexamples

section SemiadditiveCategory

universe u v

/-- When `f : FuzzySet.LFuzzySet L M` converts addition into binary meets
(`f (y₁ + y₂) = f y₁ ⊓ f y₂`), Zadeh's pullback along a pointwise sum `φ₁ + φ₂` equals the meet
of the individual pullbacks (`Proposition 4.4`). -/
theorem zadehPull_add_eq_inf {X M L : Type*} [Add M] [CompleteLattice L]
    (φ₁ φ₂ : X → M) {f : FuzzySet.LFuzzySet L M} (hf : ∀ y₁ y₂ : M, f (y₁ + y₂) = f y₁ ⊓ f y₂) :
    zadehPull (φ₁ + φ₂) f = zadehPull φ₁ f ⊓ zadehPull φ₂ f :=
  FuzzySet.LFuzzySet.ext (funext fun x ↦ hf (φ₁ x) (φ₂ x))

/-- Predicate asserting that `f : FuzzySet.LFuzzySet L M` sends `0` to `1` and converts addition
into meets. -/
def IsAddInfNorm {M L : Type*} [AddZeroClass M] [Min L] [One L] (f : FuzzySet.LFuzzySet L M) :
    Prop :=
  f 0 = 1 ∧ ∀ x y : M, f (x + y) = f x ⊓ f y

@[simp, grind =] lemma isAddInfNorm_iff {M L : Type*} [AddZeroClass M] [Min L] [One L]
    {f : FuzzySet.LFuzzySet L M} : IsAddInfNorm f ↔ f 0 = 1 ∧ ∀ x y : M, f (x + y) = f x ⊓ f y :=
  Iff.rfl

/-- A commutative-monoid $L$-fuzzy closure system space (`Proposition 4.4`), consisting of an
additive commutative monoid `carrier` and an $L$-fuzzy closure system `sys` whose non-bottom
support satisfies `IsAddInfNorm`. -/
@[ext] structure AddMonoidLFuzzyClosureSystemSpace (L : Type u) [CompleteLattice L] [One L] where
  /-- The underlying additive commutative monoid carrier. -/
  carrier : Type v
  /-- The additive commutative monoid structure on `carrier`. -/
  [instAddCommMonoid : AddCommMonoid carrier]
  /-- The $L$-fuzzy closure system functional on `FuzzySet.LFuzzySet L carrier`. -/
  sys : FuzzySet.LFuzzySet L carrier → L
  /-- Proof that `sys` satisfies the $L$-fuzzy closure system axioms. -/
  isSystem : IsLFuzzyClosureSystem sys
  /-- Every fuzzy set with non-bottom closure degree fixes `0 ↦ 1` and turns `+` into `⊓`. -/
  support_add : ∀ f : FuzzySet.LFuzzySet L carrier, sys f ≠ ⊥ →
    f 0 = 1 ∧ ∀ x y : carrier, f (x + y) = f x ⊓ f y

/-- Scoped `AddCommMonoid` instance on `X.carrier` for `AddMonoidLFuzzyClosureSystemSpace`. -/
scoped instance AddMonoidLFuzzyClosureSystemSpace.instAddCommMonoidCarrier
    {L : Type u} [CompleteLattice L] [One L] (X : AddMonoidLFuzzyClosureSystemSpace.{u, v} L) :
    AddCommMonoid X.carrier :=
  X.instAddCommMonoid

namespace AddMonoidLFuzzyClosureSystemSpace

/-- Underlying `LFuzzyClosureSystemSpace` of an `AddMonoidLFuzzyClosureSystemSpace`. -/
@[expose] def toLFuzzyClosureSystemSpace {L : Type u} [CompleteLattice L] [One L]
    (X : AddMonoidLFuzzyClosureSystemSpace.{u, v} L) : LFuzzyClosureSystemSpace.{u, v} L :=
  ⟨X.carrier, X.sys, X.isSystem⟩

/-- A morphism of commutative-monoid $L$-fuzzy closure system spaces, consisting of an additive
monoid homomorphism (`map_add`, `map_zero`) satisfying the scaled continuity condition. -/
@[ext] structure Hom {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    (X Y : AddMonoidLFuzzyClosureSystemSpace.{u, v} L) where
  /-- The underlying map between commutative-monoid carriers. -/
  toFun : X.carrier → Y.carrier
  /-- Preservation of addition `+`. -/
  map_add : ∀ x y : X.carrier, toFun (x + y) = toFun x + toFun y
  /-- Preservation of the additive identity `0`. -/
  map_zero : toFun 0 = 0
  /-- Existence of a strictly positive scale witnessing continuity of `toFun`. -/
  exists_scale : ∃ l : L, ⊥ < l ∧
    ∀ f : FuzzySet.LFuzzySet L Y.carrier, Y.sys f * l ≤ X.sys (zadehPull toFun f)

/-- Commutative-monoid $L$-fuzzy closure system spaces and their additive scaled continuous maps
form a category. -/
instance instCategory {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)]
    [Nontrivial L] :
    Category (AddMonoidLFuzzyClosureSystemSpace.{u, v} L) where
  Hom := Hom
  id X :=
    { toFun := id
      map_add := fun _ _ ↦ rfl
      map_zero := rfl
      exists_scale := ⟨1, bot_lt_one, fun f ↦ by rw [mul_one, zadehPull_id]⟩ }
  comp φ ψ :=
    { toFun := ψ.toFun ∘ φ.toFun
      map_add := fun x y ↦ by simp only [Function.comp_apply, φ.map_add, ψ.map_add]
      map_zero := by simp only [Function.comp_apply, φ.map_zero, ψ.map_zero]
      exists_scale := exists_scale_comp_sys φ.exists_scale ψ.exists_scale }
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

section SemiadditiveAPI

variable {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L]

@[ext] lemma hom_ext {X Y : AddMonoidLFuzzyClosureSystemSpace.{u, v} L} {φ ψ : X ⟶ Y}
    (h : φ.toFun = ψ.toFun) : φ = ψ := Hom.ext h

@[simp, grind =] lemma id_toFun (X : AddMonoidLFuzzyClosureSystemSpace.{u, v} L) :
    (𝟙 X : X ⟶ X).toFun = id := rfl

@[simp, grind =] lemma comp_toFun {X Y Z : AddMonoidLFuzzyClosureSystemSpace.{u, v} L}
    (φ : X ⟶ Y) (ψ : Y ⟶ Z) : (φ ≫ ψ).toFun = ψ.toFun ∘ φ.toFun := rfl

/-- Faithful forgetful functor from `AddMonoidLFuzzyClosureSystemSpace L` to
`LFuzzyClosureSystemSpace L`. -/
@[expose, simps] def forgetToFCSS :
    AddMonoidLFuzzyClosureSystemSpace.{u, v} L ⥤ LFuzzyClosureSystemSpace.{u, v} L where
  obj X := X.toLFuzzyClosureSystemSpace
  map φ := ⟨φ.toFun, φ.exists_scale⟩

/-- The forgetful functor `forgetToFCSS` is faithful. -/
instance instFaithfulForgetToFCSS : (forgetToFCSS.{u, v} (L := L)).Faithful where
  map_injective h := Hom.ext (congr_arg LFuzzyClosureSystemSpace.Hom.toFun h)

/-- The constant-`0` zero morphism between commutative-monoid $L$-fuzzy closure system spaces. -/
@[expose] def zeroHom (X Y : AddMonoidLFuzzyClosureSystemSpace.{u, v} L) : X ⟶ Y where
  toFun _ := 0
  map_add _ _ := (add_zero (0 : Y.carrier)).symm
  map_zero := rfl
  exists_scale := by
    refine ⟨1, bot_lt_one, fun f ↦ ?_⟩
    rw [mul_one]
    rcases eq_or_ne (Y.sys f) ⊥ with hbot | hne
    · rw [hbot]; exact bot_le
    · have hfzero : zadehPull (fun _ : X.carrier ↦ (0 : Y.carrier)) f = 1 :=
        FuzzySet.LFuzzySet.ext (funext fun _ ↦ (Y.support_add f hne).1)
      rw [hfzero, X.isSystem.map_one]
      exact le_one (Y.sys f)

/-- Pointwise sum `φ₁ + φ₂` of two morphisms in `AddMonoidLFuzzyClosureSystemSpace L`. -/
@[expose] def addHom {X Y : AddMonoidLFuzzyClosureSystemSpace.{u, v} L} (φ₁ φ₂ : X ⟶ Y) :
    X ⟶ Y where
  toFun := φ₁.toFun + φ₂.toFun
  map_add x y := by
    simp only [Pi.add_apply, φ₁.map_add, φ₂.map_add]
    exact add_add_add_comm (φ₁.toFun x) (φ₁.toFun y) (φ₂.toFun x) (φ₂.toFun y)
  map_zero := by simp only [Pi.add_apply, φ₁.map_zero, φ₂.map_zero, add_zero]
  exists_scale := by
    obtain ⟨l₁, hl₁, h₁⟩ := φ₁.exists_scale
    obtain ⟨l₂, hl₂, h₂⟩ := φ₂.exists_scale
    refine ⟨l₁ * l₂, bot_lt_mul' hl₁ hl₂, fun f ↦ ?_⟩
    rcases eq_or_ne (Y.sys f) ⊥ with hbot | hne
    · rw [hbot, Quantale.bot_mul]; exact bot_le
    · have hpull := zadehPull_add_eq_inf φ₁.toFun φ₂.toFun (Y.support_add f hne).2
      rw [hpull]
      refine (le_inf ?_ ?_).trans (X.isSystem.inf_le _ _)
      · exact (mul_le_mul_right (mul_le_left l₁ l₂) (Y.sys f)).trans (h₁ f)
      · exact (mul_le_mul_right (mul_le_right l₁ l₂) (Y.sys f)).trans (h₂ f)

/-- Natural-number scalar multiplication on morphisms in `AddMonoidLFuzzyClosureSystemSpace L`. -/
@[expose] def nsmulHom {X Y : AddMonoidLFuzzyClosureSystemSpace.{u, v} L} :
    ℕ → (X ⟶ Y) → (X ⟶ Y)
  | 0, _ => zeroHom X Y
  | n + 1, φ => addHom (nsmulHom n φ) φ

/-- The category `AddMonoidLFuzzyClosureSystemSpace L` is semiadditive (`Proposition 4.4`) under
pointwise addition of morphisms and constant-`0` zero morphisms. -/
instance instSemiadditive :
    Semiadditive (AddMonoidLFuzzyClosureSystemSpace.{u, v} L) where
  homAddCommMonoid X Y :=
    { zero := zeroHom X Y
      add := addHom
      add_assoc := fun φ₁ φ₂ φ₃ ↦
        Hom.ext (funext fun x ↦ add_assoc (φ₁.toFun x) (φ₂.toFun x) (φ₃.toFun x))
      zero_add := fun φ ↦ Hom.ext (funext fun x ↦ zero_add (φ.toFun x))
      add_zero := fun φ ↦ Hom.ext (funext fun x ↦ add_zero (φ.toFun x))
      nsmul := nsmulHom
      nsmul_zero := fun _ ↦ rfl
      nsmul_succ := fun _ _ ↦ rfl
      add_comm := fun φ₁ φ₂ ↦
        Hom.ext (funext fun x ↦ add_comm (φ₁.toFun x) (φ₂.toFun x)) }
  add_comp _ _ _ f g h := by
    apply Hom.ext
    funext x
    rfl
  comp_add _ _ _ f g h := by
    apply Hom.ext
    funext x
    exact h.map_add (f.toFun x) (g.toFun x)

@[simp, grind =] lemma zero_toFun (X Y : AddMonoidLFuzzyClosureSystemSpace.{u, v} L)
    (x : X.carrier) : (0 : X ⟶ Y).toFun x = 0 := rfl

@[simp, grind =] lemma add_toFun {X Y : AddMonoidLFuzzyClosureSystemSpace.{u, v} L}
    (φ₁ φ₂ : X ⟶ Y) (x : X.carrier) : (φ₁ + φ₂).toFun x = φ₁.toFun x + φ₂.toFun x := rfl

end SemiadditiveAPI

end AddMonoidLFuzzyClosureSystemSpace

/-- Closure system functional on `ℕ × ℕ` evaluating normalized add-to-meet fuzzy sets at `(1, 1)`
and sending all other fuzzy sets to `⊥`. -/
@[expose] noncomputable def natProdAddMonoidSys (f : FuzzySet.LFuzzySet unitInterval (ℕ × ℕ)) :
    unitInterval :=
  ⨆ (_ : IsAddInfNorm f), f (1, 1)

lemma natProdAddMonoidSys_of_norm {f : FuzzySet.LFuzzySet unitInterval (ℕ × ℕ)}
    (hf : IsAddInfNorm f) : natProdAddMonoidSys f = f (1, 1) :=
  iSup_pos hf

lemma natProdAddMonoidSys_of_not_norm {f : FuzzySet.LFuzzySet unitInterval (ℕ × ℕ)}
    (hf : ¬ IsAddInfNorm f) : natProdAddMonoidSys f = ⊥ :=
  iSup_neg hf

private lemma isAddInfNorm_le_nsmul {M : Type*} [AddCommMonoid M]
    {f : FuzzySet.LFuzzySet unitInterval M} (hf : IsAddInfNorm f) (x : M) :
    ∀ k : ℕ, f x ≤ f (k • x)
  | 0 => by rw [zero_nsmul, hf.1]; exact unitInterval.le_one _
  | k + 1 => by rw [succ_nsmul, hf.2]; exact le_inf (isAddInfNorm_le_nsmul hf x k) le_rfl

private lemma isAddInfNorm_one_one_le {f : FuzzySet.LFuzzySet unitInterval (ℕ × ℕ)}
    (hf : IsAddInfNorm f) (p : ℕ × ℕ) : f (1, 1) ≤ f p := by
  have hp : p.1 • ((1 : ℕ), (0 : ℕ)) + p.2 • ((0 : ℕ), (1 : ℕ)) = p := by
    ext <;> simp
  have h11 : f (1, 1) = f (1, 0) ⊓ f (0, 1) := hf.2 (1, 0) (0, 1)
  rw [← hp, hf.2, h11]
  exact inf_le_inf (isAddInfNorm_le_nsmul hf (1, 0) p.1) (isAddInfNorm_le_nsmul hf (0, 1) p.2)

/-- Concrete non-idempotent `[0, 1]`-valued commutative-monoid closure system space on `ℕ × ℕ`,
assigning `f (1, 1)` to fuzzy sets satisfying `f 0 = 1` and `f (u + v) = f u ⊓ f v`, and `⊥`
otherwise. -/
@[expose] noncomputable def natProdAddMonoidFCSS :
    AddMonoidLFuzzyClosureSystemSpace.{0, 0} unitInterval where
  carrier := ℕ × ℕ
  sys := natProdAddMonoidSys
  isSystem := isLFuzzyClosureSystem_iff.mpr
    ⟨natProdAddMonoidSys_of_norm
        (isAddInfNorm_iff.mpr ⟨rfl, fun _ _ ↦ (inf_idem (1 : unitInterval)).symm⟩),
      fun S ↦ by
        by_cases hS : ∀ f ∈ S, IsAddInfNorm f
        · have hsInf_norm : IsAddInfNorm (sInf S) := by
            refine isAddInfNorm_iff.mpr ⟨?_, fun u v ↦ ?_⟩
            · rw [FuzzySet.LFuzzySet.sInf_apply]
              refine le_antisymm (le_one _) (le_sInf ?_)
              rintro _ ⟨f, hfS, rfl⟩
              exact (hS f hfS).1.symm.le
            · rw [FuzzySet.LFuzzySet.sInf_apply, FuzzySet.LFuzzySet.sInf_apply,
                FuzzySet.LFuzzySet.sInf_apply]
              refine le_antisymm
                (le_inf
                  (le_sInf fun y hy ↦ by
                    rcases hy with ⟨f, hfS, rfl⟩
                    have huv : f (u + v) = f u ⊓ f v := (hS f hfS).2 u v
                    exact (sInf_le (s := (fun μ : FuzzySet.LFuzzySet unitInterval (ℕ × ℕ) ↦
                      μ (u + v)) '' S) ⟨f, hfS, rfl⟩).trans
                      ((le_of_eq huv).trans inf_le_left))
                  (le_sInf fun y hy ↦ by
                    rcases hy with ⟨f, hfS, rfl⟩
                    have huv : f (u + v) = f u ⊓ f v := (hS f hfS).2 u v
                    exact (sInf_le (s := (fun μ : FuzzySet.LFuzzySet unitInterval (ℕ × ℕ) ↦
                      μ (u + v)) '' S) ⟨f, hfS, rfl⟩).trans
                      ((le_of_eq huv).trans inf_le_right)))
                (le_sInf fun y hy ↦ ?_)
              rcases hy with ⟨f, hfS, rfl⟩
              have huv : f (u + v) = f u ⊓ f v := (hS f hfS).2 u v
              change sInf ((fun μ : FuzzySet.LFuzzySet unitInterval (ℕ × ℕ) ↦ μ u) '' S) ⊓
                  sInf ((fun μ : FuzzySet.LFuzzySet unitInterval (ℕ × ℕ) ↦ μ v) '' S) ≤
                f (u + v)
              rw [huv]
              exact inf_le_inf (sInf_le ⟨f, hfS, rfl⟩) (sInf_le ⟨f, hfS, rfl⟩)
          rw [natProdAddMonoidSys_of_norm hsInf_norm, FuzzySet.LFuzzySet.sInf_apply]
          refine le_sInf fun y hy ↦ ?_
          rcases hy with ⟨f, hfS, rfl⟩
          exact (iInf₂_le f hfS).trans (natProdAddMonoidSys_of_norm (hS f hfS)).le
        · push Not at hS
          obtain ⟨f₀, hf₀S, hf₀⟩ := hS
          exact (iInf₂_le f₀ hf₀S).trans ((natProdAddMonoidSys_of_not_norm hf₀).trans_le bot_le)⟩
  support_add f hne := by
    by_contra hnot
    exact hne (natProdAddMonoidSys_of_not_norm hnot)

/-- Constructs an endomorphism of `natProdAddMonoidFCSS` from any additive monoid endomorphism of
`ℕ × ℕ`. -/
@[expose] def natProdEndHom (φ : ℕ × ℕ → ℕ × ℕ)
    (hadd : ∀ x y : ℕ × ℕ, φ (x + y) = φ x + φ y) (hzero : φ 0 = 0) :
    natProdAddMonoidFCSS ⟶ natProdAddMonoidFCSS where
  toFun := φ
  map_add := hadd
  map_zero := hzero
  exists_scale := by
    refine ⟨1, bot_lt_one, fun f ↦ ?_⟩
    dsimp [natProdAddMonoidFCSS] at f ⊢
    rw [mul_one]
    by_cases hf : IsAddInfNorm f
    · have hpull : IsAddInfNorm (zadehPull φ f) :=
        ⟨by rw [zadehPull_apply, hzero, hf.1],
          fun u v ↦ by rw [zadehPull_apply, hadd, hf.2, zadehPull_apply, zadehPull_apply]⟩
      rw [natProdAddMonoidSys_of_norm hf, natProdAddMonoidSys_of_norm hpull, zadehPull_apply]
      exact isAddInfNorm_one_one_le hf (φ (1, 1))
    · rw [natProdAddMonoidSys_of_not_norm hf]; exact bot_le

/-- First-coordinate projection `(m, n) ↦ (m, 0)` on `natProdAddMonoidFCSS`. -/
@[expose] def natProdFstHom : natProdAddMonoidFCSS ⟶ natProdAddMonoidFCSS :=
  natProdEndHom (fun p ↦ (p.1, 0)) (fun _ _ ↦ by ext <;> simp) rfl

/-- Second-coordinate projection `(m, n) ↦ (0, n)` on `natProdAddMonoidFCSS`. -/
@[expose] def natProdSndHom : natProdAddMonoidFCSS ⟶ natProdAddMonoidFCSS :=
  natProdEndHom (fun p ↦ (0, p.2)) (fun _ _ ↦ by ext <;> simp) rfl

/-- Decomposition of the identity endomorphism of `natProdAddMonoidFCSS` as the sum
`natProdFstHom + natProdSndHom = 𝟙 natProdAddMonoidFCSS`. -/
theorem natProdFstHom_add_sndHom_eq_id :
    natProdFstHom + natProdSndHom = 𝟙 natProdAddMonoidFCSS := by
  apply AddMonoidLFuzzyClosureSystemSpace.Hom.ext
  funext ⟨m, n⟩
  change (m + 0, 0 + n) = (m, n)
  simp

/-- Non-idempotency witness: hom-addition on `natProdAddMonoidFCSS` is genuinely non-idempotent
(`𝟙 X + 𝟙 X ≠ 𝟙 X`). -/
theorem natProdId_add_id_ne_id :
    (𝟙 natProdAddMonoidFCSS : natProdAddMonoidFCSS ⟶ natProdAddMonoidFCSS) +
      𝟙 natProdAddMonoidFCSS ≠ 𝟙 natProdAddMonoidFCSS := by
  intro h
  have hp := congr_fun (congr_arg AddMonoidLFuzzyClosureSystemSpace.Hom.toFun h) (1, 0)
  change ((1 : ℕ) + 1, (0 : ℕ) + 0) = (1, 0) at hp
  simp at hp

end SemiadditiveCategory

/-! ### 4. Categories of $L$-Fuzzy Closure Spaces (`FCS`, `SFCS`) and Moore Variants -/

section ClosureSpaceCategories

universe u v

/-- Composition of scaled continuity witnesses for $L$-fuzzy closure and Moore closure
operators. -/
theorem exists_scale_comp_cl {L : Type u} [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] [Fact (MultiplicativeLattice.IsDomain L)] {X Y Z : Type v}
    {clX : FuzzySet.LFuzzySet L X → FuzzySet.LFuzzySet L X}
    {clY : FuzzySet.LFuzzySet L Y → FuzzySet.LFuzzySet L Y}
    {clZ : FuzzySet.LFuzzySet L Z → FuzzySet.LFuzzySet L Z}
    {φ : X → Y} {ψ : Y → Z}
    (hφ : ∃ l : L, ⊥ < l ∧ ∀ (x : X) (f : FuzzySet.LFuzzySet L Y),
      clX (zadehPull φ f) x * l ≤ zadehPull φ (clY f) x)
    (hψ : ∃ l : L, ⊥ < l ∧ ∀ (y : Y) (g : FuzzySet.LFuzzySet L Z),
      clY (zadehPull ψ g) y * l ≤ zadehPull ψ (clZ g) y) :
    ∃ l : L, ⊥ < l ∧ ∀ (x : X) (g : FuzzySet.LFuzzySet L Z),
      clX (zadehPull (ψ ∘ φ) g) x * l ≤ zadehPull (ψ ∘ φ) (clZ g) x := by
  obtain ⟨l₁, hl₁, h₁⟩ := hφ
  obtain ⟨l₂, hl₂, h₂⟩ := hψ
  refine ⟨l₁ * l₂, bot_lt_mul' hl₁ hl₂, fun x g ↦ ?_⟩
  calc clX (zadehPull (ψ ∘ φ) g) x * (l₁ * l₂)
      = (clX (zadehPull φ (zadehPull ψ g)) x * l₁) * l₂ := by rw [zadehPull_comp, mul_assoc]
    _ ≤ zadehPull φ (clY (zadehPull ψ g)) x * l₂ :=
        mul_le_mul_left (h₁ x (zadehPull ψ g)) l₂
    _ = clY (zadehPull ψ g) (φ x) * l₂ := rfl
    _ ≤ zadehPull ψ (clZ g) (φ x) := h₂ (φ x) g
    _ = zadehPull (ψ ∘ φ) (clZ g) x := rfl

namespace LFuzzyClosureSpace

/-- A continuous function (`FCS`-morphism, `Definition 4.3`) between $L$-fuzzy closure spaces
`X` and `Y`. -/
@[ext] structure Hom {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    (X Y : LFuzzyClosureSpace.{u, v} L) where
  /-- The underlying map between point carriers. -/
  toFun : X.carrier → Y.carrier
  /-- Existence of a strictly positive scale witnessing continuity of `toFun`. -/
  exists_scale : ∃ l : L, ⊥ < l ∧ ∀ (x : X.carrier) (f : FuzzySet.LFuzzySet L Y.carrier),
    X.cl (zadehPull toFun f) x * l ≤ zadehPull toFun (Y.cl f) x

/-- Equivalence between the monoidal-product and residuated forms of the continuity condition for
functions between $L$-fuzzy closure spaces (`Definition 4.3`). -/
theorem exists_scale_iff_residuated {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    {X Y : LFuzzyClosureSpace.{u, v} L} (φ : X.carrier → Y.carrier) :
    (∃ l : L, ⊥ < l ∧ ∀ (x : X.carrier) (f : FuzzySet.LFuzzySet L Y.carrier),
        X.cl (zadehPull φ f) x * l ≤ zadehPull φ (Y.cl f) x) ↔
      ∃ l : L, ⊥ < l ∧ ∀ (x : X.carrier) (f : FuzzySet.LFuzzySet L Y.carrier),
        X.cl (zadehPull φ f) x ≤ l ⇨ᵣ zadehPull φ (Y.cl f) x := by
  simp only [le_rightMulResiduation_iff]

/-- At unit scale `l = 1`, the pointwise scaled continuity condition reduces to
`∀ f, X.cl (zadehPull φ f) ≤ zadehPull φ (Y.cl f)` (`Remark 4.2`). -/
theorem scale_one_iff {L : Type u} [CompleteLattice L] [CommMonoid L]
    {X Y : LFuzzyClosureSpace.{u, v} L} (φ : X.carrier → Y.carrier) :
    (∀ (x : X.carrier) (f : FuzzySet.LFuzzySet L Y.carrier),
        X.cl (zadehPull φ f) x * 1 ≤ zadehPull φ (Y.cl f) x) ↔
      ∀ f : FuzzySet.LFuzzySet L Y.carrier, X.cl (zadehPull φ f) ≤ zadehPull φ (Y.cl f) :=
  ⟨fun h f x ↦ by simpa only [mul_one] using h x f,
    fun h x f ↦ by simpa only [mul_one] using h f x⟩

/-- Any unscaled continuous map (`∀ f, X.cl (zadehPull φ f) ≤ zadehPull φ (Y.cl f)`) defines a
morphism in `LFuzzyClosureSpace L` with unit scale `l = 1`. -/
@[expose] def Hom.ofLe {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    [MultiplicativeLattice.IsIntegral L] [Nontrivial L]
    {X Y : LFuzzyClosureSpace.{u, v} L} (φ : X.carrier → Y.carrier)
    (hφ : ∀ f : FuzzySet.LFuzzySet L Y.carrier, X.cl (zadehPull φ f) ≤ zadehPull φ (Y.cl f)) :
    Hom X Y where
  toFun := φ
  exists_scale := ⟨1, bot_lt_one, (scale_one_iff φ).mpr hφ⟩

@[simp, grind =] lemma Hom.ofLe_toFun {L : Type u} [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] [MultiplicativeLattice.IsIntegral L] [Nontrivial L]
    {X Y : LFuzzyClosureSpace.{u, v} L} (φ : X.carrier → Y.carrier)
    (hφ : ∀ f : FuzzySet.LFuzzySet L Y.carrier, X.cl (zadehPull φ f) ≤ zadehPull φ (Y.cl f)) :
    (Hom.ofLe φ hφ).toFun = φ := rfl

/-- $L$-fuzzy closure spaces and their scaled continuous functions form a category
(`FCS`, `Proposition 4.8`). -/
instance instCategory {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)]
    [Nontrivial L] :
    Category (LFuzzyClosureSpace.{u, v} L) where
  Hom := Hom
  id X := Hom.ofLe id fun f ↦ by simp only [zadehPull_id, le_rfl]
  comp φ ψ :=
    { toFun := ψ.toFun ∘ φ.toFun
      exists_scale := exists_scale_comp_cl φ.exists_scale ψ.exists_scale }
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

section CategoryAPI

variable {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L]

@[ext] lemma hom_ext {X Y : LFuzzyClosureSpace.{u, v} L} {φ ψ : X ⟶ Y}
    (h : φ.toFun = ψ.toFun) : φ = ψ := Hom.ext h

@[simp, grind =] lemma id_toFun (X : LFuzzyClosureSpace.{u, v} L) :
    (𝟙 X : X ⟶ X).toFun = id := rfl

@[simp, grind =] lemma comp_toFun {X Y Z : LFuzzyClosureSpace.{u, v} L}
    (φ : X ⟶ Y) (ψ : Y ⟶ Z) : (φ ≫ ψ).toFun = ψ.toFun ∘ φ.toFun := rfl

end CategoryAPI

end LFuzzyClosureSpace

/-- Full subcategory `SFCS` of strong $L$-fuzzy closure spaces (`Proposition 4.8`). -/
abbrev StrongLFuzzyClosureSpace (L : Type u) [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)]
    [Nontrivial L] : Type (max u (v + 1)) :=
  ObjectProperty.FullSubcategory fun X : LFuzzyClosureSpace.{u, v} L ↦ IsStrongClosureOp X.cl

/-- The full and faithful inclusion functor `SFCS ⥤ FCS` forgetting strongness. -/
abbrev sfcsInclusion {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)]
    [Nontrivial L] :
    StrongLFuzzyClosureSpace.{u, v} L ⥤ LFuzzyClosureSpace.{u, v} L :=
  ObjectProperty.ι fun X : LFuzzyClosureSpace.{u, v} L ↦ IsStrongClosureOp X.cl

private noncomputable def supBoolClosureOp :
    ClosureOperator (FuzzySet.LFuzzySet unitInterval Bool) :=
  ClosureOperator.mk'
    (fun f : FuzzySet.LFuzzySet unitInterval Bool ↦ constFuzzy Bool (⨆ y : Bool, f y))
    (fun _ _ hfg x ↦ iSup_mono fun y ↦ hfg y)
    (fun f x ↦ le_iSup (fun y : Bool ↦ f y) x)
    (fun f x ↦ by simp [ciSup_const])

private lemma supBoolClosureOp_apply (f : FuzzySet.LFuzzySet unitInterval Bool) :
    supBoolClosureOp f = constFuzzy Bool (⨆ y : Bool, f y) := rfl

/-- Concrete `[0, 1]`-valued strong $L$-fuzzy closure space on `Bool` sending each fuzzy set `f` to
the constant fuzzy set at its supremum `⨆ y : Bool, f y`. -/
noncomputable def supBoolSFCS : StrongLFuzzyClosureSpace.{0, 0} unitInterval where
  obj :=
    { carrier := Bool
      cl := supBoolClosureOp
      map_one := by ext x; rw [supBoolClosureOp_apply]; simp [ciSup_const]
      map_sup := fun f g ↦ by ext x; simp only [supBoolClosureOp_apply]; simp [iSup_sup_eq] }
  property := isStrongClosureOp_iff.mpr fun a (f : FuzzySet.LFuzzySet unitInterval Bool) x ↦ by
    change a * (supBoolClosureOp f) x ≤ (supBoolClosureOp (constFuzzy Bool a * f)) x
    simp only [supBoolClosureOp_apply, constFuzzy_apply, lFuzzySet_mul_apply,
      Quantale.mul_iSup_distrib, le_rfl]

namespace LFuzzyMooreClosureSpace

/-- A scaled continuous function between $L$-fuzzy Moore closure spaces `X` and `Y`. -/
@[ext] structure Hom {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    (X Y : LFuzzyMooreClosureSpace.{u, v} L) where
  /-- The underlying map between point carriers. -/
  toFun : X.carrier → Y.carrier
  /-- Existence of a strictly positive scale witnessing continuity of `toFun`. -/
  exists_scale : ∃ l : L, ⊥ < l ∧ ∀ (x : X.carrier) (f : FuzzySet.LFuzzySet L Y.carrier),
    X.cl (zadehPull toFun f) x * l ≤ zadehPull toFun (Y.cl f) x

/-- $L$-fuzzy Moore closure spaces and their scaled continuous functions form a category. -/
instance instCategory {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)]
    [Nontrivial L] :
    Category (LFuzzyMooreClosureSpace.{u, v} L) where
  Hom := Hom
  id X :=
    { toFun := id
      exists_scale := ⟨1, bot_lt_one, fun x f ↦ by simp only [zadehPull_id, mul_one, le_rfl]⟩ }
  comp φ ψ :=
    { toFun := ψ.toFun ∘ φ.toFun
      exists_scale := exists_scale_comp_cl φ.exists_scale ψ.exists_scale }
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

section CategoryAPI

variable {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L]

@[ext] lemma hom_ext {X Y : LFuzzyMooreClosureSpace.{u, v} L} {φ ψ : X ⟶ Y}
    (h : φ.toFun = ψ.toFun) : φ = ψ := Hom.ext h

@[simp, grind =] lemma id_toFun (X : LFuzzyMooreClosureSpace.{u, v} L) :
    (𝟙 X : X ⟶ X).toFun = id := rfl

@[simp, grind =] lemma comp_toFun {X Y Z : LFuzzyMooreClosureSpace.{u, v} L}
    (φ : X ⟶ Y) (ψ : Y ⟶ Z) : (φ ≫ ψ).toFun = ψ.toFun ∘ φ.toFun := rfl

end CategoryAPI

end LFuzzyMooreClosureSpace

/-- Full subcategory of strong $L$-fuzzy Moore closure spaces. -/
abbrev StrongLFuzzyMooreClosureSpace (L : Type u) [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] [MultiplicativeLattice.IsIntegral L]
    [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L] : Type (max u (v + 1)) :=
  ObjectProperty.FullSubcategory fun X : LFuzzyMooreClosureSpace.{u, v} L ↦
    IsStrongClosureOp X.cl

/-- The canonical full and faithful inclusion functor from strong $L$-fuzzy Moore closure spaces
into `LFuzzyMooreClosureSpace L`. -/
abbrev sfcsMooreInclusion {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)]
    [Nontrivial L] :
    StrongLFuzzyMooreClosureSpace.{u, v} L ⥤ LFuzzyMooreClosureSpace.{u, v} L :=
  ObjectProperty.ι fun X : LFuzzyMooreClosureSpace.{u, v} L ↦ IsStrongClosureOp X.cl

section MooreFunctors

variable {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L]

/-- Full and faithful inclusion functor from $L$-fuzzy closure spaces (`FCS`) into $L$-fuzzy Moore
closure spaces. -/
@[expose, simps] def fcsToMooreFunctor :
    LFuzzyClosureSpace.{u, v} L ⥤ LFuzzyMooreClosureSpace.{u, v} L where
  obj X := X.toLFuzzyMooreClosureSpace
  map φ := ⟨φ.toFun, φ.exists_scale⟩

/-- The inclusion functor `fcsToMooreFunctor` is full. -/
instance instFullFcsToMooreFunctor : (fcsToMooreFunctor.{u, v} (L := L)).Full where
  map_surjective φ := ⟨⟨φ.toFun, φ.exists_scale⟩, rfl⟩

/-- The inclusion functor `fcsToMooreFunctor` is faithful. -/
instance instFaithfulFcsToMooreFunctor : (fcsToMooreFunctor.{u, v} (L := L)).Faithful where
  map_injective h := LFuzzyClosureSpace.Hom.ext
    (congr_arg LFuzzyMooreClosureSpace.Hom.toFun h)

/-- Full and faithful inclusion functor from strong $L$-fuzzy closure spaces (`SFCS`) into strong
$L$-fuzzy Moore closure spaces. -/
@[expose, simps] def sfcsToStrongMooreFunctor :
    StrongLFuzzyClosureSpace.{u, v} L ⥤ StrongLFuzzyMooreClosureSpace.{u, v} L where
  obj X := ⟨X.obj.toLFuzzyMooreClosureSpace, X.property⟩
  map φ := ObjectProperty.homMk ⟨φ.hom.toFun, φ.hom.exists_scale⟩

/-- The inclusion functor `sfcsToStrongMooreFunctor` is full. -/
instance instFullSfcsToStrongMooreFunctor :
    (sfcsToStrongMooreFunctor.{u, v} (L := L)).Full where
  map_surjective φ := ⟨ObjectProperty.homMk ⟨φ.hom.toFun, φ.hom.exists_scale⟩, rfl⟩

/-- The inclusion functor `sfcsToStrongMooreFunctor` is faithful. -/
instance instFaithfulSfcsToStrongMooreFunctor :
    (sfcsToStrongMooreFunctor.{u, v} (L := L)).Faithful where
  map_injective h := ObjectProperty.hom_ext _
    (LFuzzyClosureSpace.Hom.ext (congr_arg LFuzzyMooreClosureSpace.Hom.toFun
      (congr_arg InducedCategory.Hom.hom h)))

/-- Commutation of the full subcategory inclusions connecting strong and ordinary $L$-fuzzy
(Kuratowski and Moore) closure spaces. -/
theorem sfcsToStrongMooreFunctor_comp_inclusion :
    sfcsToStrongMooreFunctor.{u, v} (L := L) ⋙ sfcsMooreInclusion =
      sfcsInclusion ⋙ fcsToMooreFunctor := rfl

end MooreFunctors

end ClosureSpaceCategories

end

end Papers.arxiv_2212_08520
