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

public import Papers.arxiv_2212_08520.CoalgebraCategories

/-!
# Counterexamples, Monotone Equivalences, and Zadeh-Bijective Equivalence for `COA` and `DIA`

This module formalizes the remaining categorical results of Section 5 (lines 686–765) of Abha
Tripathi and S. P. Tiwari, *On categories of spaces with $L$-fuzzy partitions, $L$-fuzzy closure
system spaces and coalgebras (dialgebras)* (`arXiv:2212.08520v1`), under standard Lean axioms:

1. **Counterexamples to unrestricted morphism transfer** (`exists_coaHom_not_diaHom_unitInterval`,
   `exists_diaHom_not_coaHom_unitInterval`): concrete non-monotone coalgebras and dialgebras over
   `unitInterval` showing that neither currying nor uncurrying preserves morphisms without extra
   hypotheses when `φ` fails to be injective or surjective.
2. **Monotone coalgebras and dialgebras** (`Propositions 5.13–5.15, 5.17`, `\label{T}`,
   `\label{adj1}`): full subcategories `MonoT1Coalgebra` (`MonoCOA`) and `MonoT2T3Dialgebra`
   (`MonoDIA`) with upper-approximation models (`upperApproxMonoCoalgebra`,
   `upperApproxMonoDialgebra`), strict inverse functors `monoCoaToDiaFunctor` ($T$) and
   `monoDiaToCoaFunctor` ($T'$), the equivalence `monoCoaEquivDia`, universal-arrow
   left-adjointness `isUniversalArrowLeftAdjoint_monoCoaToDiaFunctor`, and the adjunction
   `monoCoaDiaAdjunction` (`T ⊣ T'`).
3. **Positively graded monotone coalgebras and dialgebras**: `GradedMonoT1Coalgebra`,
   `GradedMonoT2T3Dialgebra`, `gradedMonoCoaToDiaFunctor`, `gradedMonoDiaToCoaFunctor`,
   `gradedMonoCoaEquivDia`, and `gradedMonoCoaDiaAdjunction`.
4. **Wide subcategories of Zadeh-bijective morphisms**: `BijT1Coalgebra` (`BijCOA`) and
   `BijT2T3Dialgebra` (`BijDIA`), faithful inclusions `bijCoaInclusion` and `bijDiaInclusion`,
   and the strict equivalence and adjunction `bijCoaEquivDia`, `bijCoaDiaAdjunction` for
   arbitrary (possibly non-monotone) structure maps.
-/

namespace Papers.arxiv_2212_08520

public section

open CategoryTheory
open scoped Quantale unitInterval

universe u

/-! ### 1. Counterexamples on `unitInterval` to Unrestricted Morphism Transfer -/

/-- Counterexample on `unitInterval` ($[0, 1]$ with standard multiplication) showing that a
`COA`-morphism `φ : X ⟶ Y` between non-monotone $T_1$-coalgebras need not induce a `DIA`-morphism
`X.toDialgebra ⟶ Y.toDialgebra` when `φ.toFun` is not injective. -/
theorem exists_coaHom_not_diaHom_unitInterval :
    ∃ (X Y : T1Coalgebra.{0} unitInterval) (φ : X ⟶ Y),
      ¬ ∃ ψ : X.toDialgebra ⟶ Y.toDialgebra, ψ.toFun = φ.toFun := by
  classical
  let X : T1Coalgebra.{0} unitInterval :=
    { carrier := Bool
      str := fun _ f ↦ if f false = f true then 0 else 1 }
  let Y : T1Coalgebra.{0} unitInterval :=
    { carrier := PUnit
      str := fun _ _ ↦ 0 }
  let φ : X ⟶ Y :=
    { toFun := fun _ ↦ PUnit.unit
      hom_le := fun x g ↦ by simp [X, Y] }
  refine ⟨X, Y, φ, ?_⟩
  rintro ⟨ψ, _⟩
  have hle : ¬ (0 : unitInterval) = ⊤ → (⊤ : unitInterval) = 0 := by
    simpa [X, Y] using ψ.hom_le false ⟨fun b ↦ cond b 1 0⟩
  exact top_ne_bot (hle bot_ne_top)

/-- Counterexample on `unitInterval` ($[0, 1]$ with standard multiplication) showing that a
`DIA`-morphism `φ : X ⟶ Y` between non-monotone $(T_2, T_3)$-dialgebras need not induce a
`COA`-morphism `X.toCoalgebra ⟶ Y.toCoalgebra` when `φ.toFun` is not surjective. -/
theorem exists_diaHom_not_coaHom_unitInterval :
    ∃ (X Y : T2T3Dialgebra.{0} unitInterval) (φ : X ⟶ Y),
      ¬ ∃ ψ : X.toCoalgebra ⟶ Y.toCoalgebra, ψ.toFun = φ.toFun := by
  classical
  let X : T2T3Dialgebra.{0} unitInterval :=
    { carrier := PUnit
      str := fun _ ↦ 1 }
  let Y : T2T3Dialgebra.{0} unitInterval :=
    { carrier := Bool
      str := fun p ↦ if p.2 true = 0 then 1 else 0 }
  let φ : X ⟶ Y :=
    { toFun := fun _ ↦ false
      hom_le := fun _ _ ↦ by
        have hbot : (⊥ : unitInterval) = 0 := rfl
        simp [X, Y, hbot] }
  refine ⟨X, Y, φ, ?_⟩
  rintro ⟨ψ, hψ⟩
  have hle := ψ.hom_le PUnit.unit ⟨fun _ ↦ 1⟩
  change X.str (PUnit.unit, zadehPull ψ.toFun ⟨fun _ ↦ 1⟩) ≤
    Y.str (ψ.toFun PUnit.unit, ⟨fun _ ↦ 1⟩) at hle
  rw [hψ] at hle
  have hle' : ¬ (⊤ : unitInterval) = 0 → (0 : unitInterval) = ⊤ := by simpa [X, Y] using hle
  exact bot_ne_top (hle' top_ne_bot)

/-! ### 2. Monotone Coalgebras and Dialgebras (`MonoCOA` and `MonoDIA`) -/

/-- A monotone $T_1$-coalgebra over `L`, i.e., a `T1Coalgebra L` whose structure functional
`str x : FuzzySet.LFuzzySet L carrier → L` is monotone for every `x : carrier`. -/
@[ext] structure MonoT1Coalgebra (L : Type u) [CompleteLattice L] extends T1Coalgebra.{u} L where
  /-- Pointwise monotonicity of the coalgebra structure functional `α_X(x)`. -/
  mono : ∀ x : carrier, Monotone (str x)

namespace MonoT1Coalgebra

/-- Full subcategory structure on `MonoT1Coalgebra L` inherited from `T1Coalgebra L`. -/
instance instCategory {L : Type u} [CompleteLattice L] : Category (MonoT1Coalgebra.{u} L) where
  Hom X Y := X.toT1Coalgebra ⟶ Y.toT1Coalgebra
  id X := 𝟙 X.toT1Coalgebra
  comp φ ψ := φ ≫ ψ

@[ext] lemma hom_ext {L : Type u} [CompleteLattice L] {X Y : MonoT1Coalgebra.{u} L}
    {φ ψ : X ⟶ Y} (h : φ.toFun = ψ.toFun) : φ = ψ :=
  T1Coalgebra.Hom.ext h

@[simp, grind =] lemma id_toFun {L : Type u} [CompleteLattice L] (X : MonoT1Coalgebra.{u} L) :
    (𝟙 X : X ⟶ X).toFun = id := rfl

@[simp, grind =] lemma comp_toFun {L : Type u} [CompleteLattice L] {X Y Z : MonoT1Coalgebra.{u} L}
    (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).toFun = ψ.toFun ∘ φ.toFun := rfl

end MonoT1Coalgebra

/-- The full and faithful inclusion functor `MonoT1Coalgebra L ⥤ T1Coalgebra L`. -/
@[expose] def monoCoaInclusion (L : Type u) [CompleteLattice L] :
    MonoT1Coalgebra.{u} L ⥤ T1Coalgebra.{u} L where
  obj X := X.toT1Coalgebra
  map φ := φ

@[simp, grind =] lemma monoCoaInclusion_obj (L : Type u) [CompleteLattice L]
    (X : MonoT1Coalgebra.{u} L) :
    (monoCoaInclusion L).obj X = X.toT1Coalgebra := rfl

@[simp, grind =] lemma monoCoaInclusion_map (L : Type u) [CompleteLattice L]
    {X Y : MonoT1Coalgebra.{u} L} (φ : X ⟶ Y) :
    (monoCoaInclusion L).map φ = φ := rfl

/-- `monoCoaInclusion L` is a full functor. -/
instance instFullMonoCoaInclusion (L : Type u) [CompleteLattice L] :
    (monoCoaInclusion L).Full where
  map_surjective φ := ⟨φ, rfl⟩

/-- `monoCoaInclusion L` is a faithful functor. -/
instance instFaithfulMonoCoaInclusion (L : Type u) [CompleteLattice L] :
    (monoCoaInclusion L).Faithful where
  map_injective h := h

/-- A monotone $(T_2, T_3)$-dialgebra over `L`, i.e., a `T2T3Dialgebra L` whose partial structure
map `fun f ↦ str (x, f)` is monotone for every `x : carrier`. -/
@[ext] structure MonoT2T3Dialgebra (L : Type u) [CompleteLattice L]
    extends T2T3Dialgebra.{u} L where
  /-- Pointwise monotonicity of `fun f ↦ β_X(x, f)` for every `x`. -/
  mono : ∀ x : carrier, Monotone (fun f ↦ str (x, f))

namespace MonoT2T3Dialgebra

/-- Full subcategory structure on `MonoT2T3Dialgebra L` inherited from `T2T3Dialgebra L`. -/
instance instCategory {L : Type u} [CompleteLattice L] : Category (MonoT2T3Dialgebra.{u} L) where
  Hom X Y := X.toT2T3Dialgebra ⟶ Y.toT2T3Dialgebra
  id X := 𝟙 X.toT2T3Dialgebra
  comp φ ψ := φ ≫ ψ

@[ext] lemma hom_ext {L : Type u} [CompleteLattice L] {X Y : MonoT2T3Dialgebra.{u} L}
    {φ ψ : X ⟶ Y} (h : φ.toFun = ψ.toFun) : φ = ψ :=
  T2T3Dialgebra.Hom.ext h

@[simp, grind =] lemma id_toFun {L : Type u} [CompleteLattice L] (X : MonoT2T3Dialgebra.{u} L) :
    (𝟙 X : X ⟶ X).toFun = id := rfl

@[simp, grind =] lemma comp_toFun {L : Type u} [CompleteLattice L]
    {X Y Z : MonoT2T3Dialgebra.{u} L} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).toFun = ψ.toFun ∘ φ.toFun := rfl

end MonoT2T3Dialgebra

/-- The full and faithful inclusion functor `MonoT2T3Dialgebra L ⥤ T2T3Dialgebra L`. -/
@[expose] def monoDiaInclusion (L : Type u) [CompleteLattice L] :
    MonoT2T3Dialgebra.{u} L ⥤ T2T3Dialgebra.{u} L where
  obj X := X.toT2T3Dialgebra
  map φ := φ

@[simp, grind =] lemma monoDiaInclusion_obj (L : Type u) [CompleteLattice L]
    (X : MonoT2T3Dialgebra.{u} L) :
    (monoDiaInclusion L).obj X = X.toT2T3Dialgebra := rfl

@[simp, grind =] lemma monoDiaInclusion_map (L : Type u) [CompleteLattice L]
    {X Y : MonoT2T3Dialgebra.{u} L} (φ : X ⟶ Y) :
    (monoDiaInclusion L).map φ = φ := rfl

/-- `monoDiaInclusion L` is a full functor. -/
instance instFullMonoDiaInclusion (L : Type u) [CompleteLattice L] :
    (monoDiaInclusion L).Full where
  map_surjective φ := ⟨φ, rfl⟩

/-- `monoDiaInclusion L` is a faithful functor. -/
instance instFaithfulMonoDiaInclusion (L : Type u) [CompleteLattice L] :
    (monoDiaInclusion L).Faithful where
  map_injective h := h

/-- Canonical monotone $T_1$-coalgebra on `X` induced by the upper approximation operator
`upperApprox R` of an $L$-fuzzy relation `R : X → X → L`. -/
@[expose] def upperApproxMonoCoalgebra {L : Type u} [CompleteLattice L] [Mul L] [MulLeftMono L]
    {X : Type u} (R : X → X → L) : MonoT1Coalgebra.{u} L where
  carrier := X
  str x f := upperApprox R f x
  mono x _ _ hfg := upperApprox_mono R hfg x

/-- Canonical monotone $(T_2, T_3)$-dialgebra on `X` induced by the upper approximation operator
`upperApprox R` of an $L$-fuzzy relation `R : X → X → L`. -/
@[expose] def upperApproxMonoDialgebra {L : Type u} [CompleteLattice L] [Mul L] [MulLeftMono L]
    {X : Type u} (R : X → X → L) : MonoT2T3Dialgebra.{u} L where
  carrier := X
  str p := upperApprox R p.2 p.1
  mono x _ _ hfg := upperApprox_mono R hfg x

/-- Uncurrying functor $T : \mathrm{MonoCOA} \to \mathrm{MonoDIA}$ (`Proposition 5.13`, `\label{T}`)
sending every monotone $T_1$-coalgebra `(X, α_X)` to `(X, β_{α_X})` and every morphism `φ` to `φ`
via the Zadeh Galois unit `f ≤ zadehPull φ (zadehPush φ f)`. -/
@[expose] def monoCoaToDiaFunctor (L : Type u) [CompleteLattice L] :
    MonoT1Coalgebra.{u} L ⥤ MonoT2T3Dialgebra.{u} L where
  obj X :=
    { toT2T3Dialgebra := X.toT1Coalgebra.toDialgebra
      mono := X.mono }
  map {X Y} φ :=
    { toFun := φ.toFun
      hom_le := fun x f ↦
        (X.mono x (le_zadehPull_zadehPush φ.toFun f)).trans
          (φ.hom_le x (zadehPush φ.toFun f)) }

@[simp, grind =] lemma monoCoaToDiaFunctor_obj_toT2T3Dialgebra (L : Type u) [CompleteLattice L]
    (X : MonoT1Coalgebra.{u} L) :
    ((monoCoaToDiaFunctor L).obj X).toT2T3Dialgebra = X.toT1Coalgebra.toDialgebra := rfl

@[simp, grind =] lemma monoCoaToDiaFunctor_map_toFun (L : Type u) [CompleteLattice L]
    {X Y : MonoT1Coalgebra.{u} L} (φ : X ⟶ Y) :
    ((monoCoaToDiaFunctor L).map φ).toFun = φ.toFun := rfl

/-- `monoCoaToDiaFunctor L` sends `upperApproxMonoCoalgebra R` to `upperApproxMonoDialgebra R`. -/
@[simp] theorem monoCoaToDiaFunctor_obj_upperApprox {L : Type u} [CompleteLattice L] [Mul L]
    [MulLeftMono L] {X : Type u} (R : X → X → L) :
    (monoCoaToDiaFunctor L).obj (upperApproxMonoCoalgebra R) = upperApproxMonoDialgebra R := rfl

/-- Currying functor $T' : \mathrm{MonoDIA} \to \mathrm{MonoCOA}$ (`Proposition 5.14`) sending every
monotone $(T_2, T_3)$-dialgebra `(X, β_X)` to `(X, α_{β_X})` and every morphism `φ` to `φ` via
the Zadeh Galois counit `zadehPush φ (zadehPull φ g) ≤ g`. -/
@[expose] def monoDiaToCoaFunctor (L : Type u) [CompleteLattice L] :
    MonoT2T3Dialgebra.{u} L ⥤ MonoT1Coalgebra.{u} L where
  obj X :=
    { toT1Coalgebra := X.toT2T3Dialgebra.toCoalgebra
      mono := X.mono }
  map {X Y} φ :=
    { toFun := φ.toFun
      hom_le := fun x g ↦
        (φ.hom_le x (zadehPull φ.toFun g)).trans
          (Y.mono (φ.toFun x) (zadehPush_zadehPull_le φ.toFun g)) }

@[simp, grind =] lemma monoDiaToCoaFunctor_obj_toT1Coalgebra (L : Type u) [CompleteLattice L]
    (X : MonoT2T3Dialgebra.{u} L) :
    ((monoDiaToCoaFunctor L).obj X).toT1Coalgebra = X.toT2T3Dialgebra.toCoalgebra := rfl

@[simp, grind =] lemma monoDiaToCoaFunctor_map_toFun (L : Type u) [CompleteLattice L]
    {X Y : MonoT2T3Dialgebra.{u} L} (φ : X ⟶ Y) :
    ((monoDiaToCoaFunctor L).map φ).toFun = φ.toFun := rfl

/-- Strict left-inverse identity `T ⋙ T' = 𝟭 _` between monotone $T_1$-coalgebras and monotone
$(T_2, T_3)$-dialgebras (`Proposition 5.15`). -/
@[simp] theorem monoCoaToDiaFunctor_comp_monoDiaToCoaFunctor (L : Type u) [CompleteLattice L] :
    monoCoaToDiaFunctor L ⋙ monoDiaToCoaFunctor L = 𝟭 (MonoT1Coalgebra.{u} L) := rfl

/-- Strict right-inverse identity `T' ⋙ T = 𝟭 _` between monotone $(T_2, T_3)$-dialgebras and
monotone $T_1$-coalgebras (`Proposition 5.15`). -/
@[simp] theorem monoDiaToCoaFunctor_comp_monoCoaToDiaFunctor (L : Type u) [CompleteLattice L] :
    monoDiaToCoaFunctor L ⋙ monoCoaToDiaFunctor L = 𝟭 (MonoT2T3Dialgebra.{u} L) := rfl

/-- Categorical equivalence (strict isomorphism) between `MonoT1Coalgebra L` and
`MonoT2T3Dialgebra L` (`Proposition 5.15`). -/
@[expose] def monoCoaEquivDia (L : Type u) [CompleteLattice L] :
    MonoT1Coalgebra.{u} L ≌ MonoT2T3Dialgebra.{u} L where
  functor := monoCoaToDiaFunctor L
  inverse := monoDiaToCoaFunctor L
  unitIso := Iso.refl _
  counitIso := Iso.refl _

@[simp] lemma monoCoaEquivDia_functor (L : Type u) [CompleteLattice L] :
    (monoCoaEquivDia L).functor = monoCoaToDiaFunctor L := rfl

@[simp] lemma monoCoaEquivDia_inverse (L : Type u) [CompleteLattice L] :
    (monoCoaEquivDia L).inverse = monoDiaToCoaFunctor L := rfl

/-- Universal-arrow left-adjointness of `monoCoaToDiaFunctor L` to `monoDiaToCoaFunctor L` with
identity unit `Ψ = 𝟙 _` (`Proposition 5.17`, `\label{adj1}`). -/
theorem isUniversalArrowLeftAdjoint_monoCoaToDiaFunctor (L : Type u) [CompleteLattice L] :
    IsUniversalArrowLeftAdjoint (monoCoaToDiaFunctor L) (monoDiaToCoaFunctor L) (𝟙 _) :=
  isUniversalArrowLeftAdjoint_iff.mpr fun X Y φ ↦ by
    refine ⟨(monoCoaToDiaFunctor L).map φ, Category.id_comp φ, fun ρ hρ ↦ ?_⟩
    have hρ' : (monoDiaToCoaFunctor L).map ρ = φ := (Category.id_comp _).symm.trans hρ
    exact MonoT2T3Dialgebra.hom_ext (congr_arg T1Coalgebra.Hom.toFun hρ')

/-- Adjunction `monoCoaToDiaFunctor L ⊣ monoDiaToCoaFunctor L` ($T$ is left adjoint to $T'$ and
$T'$ is right adjoint to $T$, `Proposition 5.17`, `\label{adj1}`). -/
@[expose] def monoCoaDiaAdjunction (L : Type u) [CompleteLattice L] :
    monoCoaToDiaFunctor L ⊣ monoDiaToCoaFunctor L :=
  Adjunction.mkOfUnitCounit
    { unit := 𝟙 _
      counit := 𝟙 _ }

@[simp] lemma monoCoaDiaAdjunction_unit (L : Type u) [CompleteLattice L] :
    (monoCoaDiaAdjunction L).unit = 𝟙 _ := rfl

@[simp] lemma monoCoaDiaAdjunction_counit (L : Type u) [CompleteLattice L] :
    (monoCoaDiaAdjunction L).counit = 𝟙 _ := rfl

/-! ### 3. Positively Graded Monotone Coalgebras and Dialgebras -/

/-- A monotone $T_1$-coalgebra viewed in the positively graded lax category
`GradedMonoT1Coalgebra L`. -/
@[ext] structure GradedMonoT1Coalgebra (L : Type u) [CompleteLattice L]
    extends GradedT1Coalgebra.{u} L where
  /-- Pointwise monotonicity of the coalgebra structure functional `α_X(x)`. -/
  mono : ∀ x : carrier, Monotone (str x)

/-- A monotone $(T_2, T_3)$-dialgebra viewed in the positively graded lax category
`GradedMonoT2T3Dialgebra L`. -/
@[ext] structure GradedMonoT2T3Dialgebra (L : Type u) [CompleteLattice L]
    extends GradedT2T3Dialgebra.{u} L where
  /-- Pointwise monotonicity of `fun f ↦ β_X(x, f)` for every `x`. -/
  mono : ∀ x : carrier, Monotone (fun f ↦ str (x, f))

section GradedMono

variable (L : Type u) [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L]

/-- Full subcategory structure on `GradedMonoT1Coalgebra L` inherited from
`GradedT1Coalgebra L`. -/
instance GradedMonoT1Coalgebra.instCategory : Category (GradedMonoT1Coalgebra.{u} L) where
  Hom X Y := X.toGradedT1Coalgebra ⟶ Y.toGradedT1Coalgebra
  id X := 𝟙 X.toGradedT1Coalgebra
  comp φ ψ := φ ≫ ψ

/-- Full subcategory structure on `GradedMonoT2T3Dialgebra L` inherited from
`GradedT2T3Dialgebra L`. -/
instance GradedMonoT2T3Dialgebra.instCategory : Category (GradedMonoT2T3Dialgebra.{u} L) where
  Hom X Y := X.toGradedT2T3Dialgebra ⟶ Y.toGradedT2T3Dialgebra
  id X := 𝟙 X.toGradedT2T3Dialgebra
  comp φ ψ := φ ≫ ψ

/-- Uncurrying functor `GradedMonoT1Coalgebra L ⥤ GradedMonoT2T3Dialgebra L` over all functions. -/
@[expose] def gradedMonoCoaToDiaFunctor :
    GradedMonoT1Coalgebra.{u} L ⥤ GradedMonoT2T3Dialgebra.{u} L where
  obj X :=
    { carrier := X.carrier
      str := fun p ↦ X.str p.1 p.2
      mono := X.mono }
  map {X Y} φ :=
    { toFun := φ.toFun
      exists_grade := by
        obtain ⟨l, hl, hφ⟩ := φ.exists_grade
        refine ⟨l, hl, fun x f ↦ ?_⟩
        exact (mul_le_mul_left (X.mono x (le_zadehPull_zadehPush φ.toFun f)) l).trans
          (hφ x (zadehPush φ.toFun f)) }

/-- Currying functor `GradedMonoT2T3Dialgebra L ⥤ GradedMonoT1Coalgebra L` over all functions. -/
@[expose] def gradedMonoDiaToCoaFunctor :
    GradedMonoT2T3Dialgebra.{u} L ⥤ GradedMonoT1Coalgebra.{u} L where
  obj X :=
    { carrier := X.carrier
      str := fun x f ↦ X.str (x, f)
      mono := X.mono }
  map {X Y} φ :=
    { toFun := φ.toFun
      exists_grade := by
        obtain ⟨l, hl, hφ⟩ := φ.exists_grade
        refine ⟨l, hl, fun x g ↦ ?_⟩
        exact (hφ x (zadehPull φ.toFun g)).trans
          (Y.mono (φ.toFun x) (zadehPush_zadehPull_le φ.toFun g)) }

/-- Strict left-inverse identity for `gradedMonoCoaToDiaFunctor` and `gradedMonoDiaToCoaFunctor`. -/
@[simp] theorem gradedMonoCoaToDiaFunctor_comp_gradedMonoDiaToCoaFunctor :
    gradedMonoCoaToDiaFunctor L ⋙ gradedMonoDiaToCoaFunctor L =
      𝟭 (GradedMonoT1Coalgebra.{u} L) := rfl

/-- Strict right-inverse identity for `gradedMonoDiaToCoaFunctor` and
`gradedMonoCoaToDiaFunctor`. -/
@[simp] theorem gradedMonoDiaToCoaFunctor_comp_gradedMonoCoaToDiaFunctor :
    gradedMonoDiaToCoaFunctor L ⋙ gradedMonoCoaToDiaFunctor L =
      𝟭 (GradedMonoT2T3Dialgebra.{u} L) := rfl

/-- Categorical equivalence (strict isomorphism) between `GradedMonoT1Coalgebra L` and
`GradedMonoT2T3Dialgebra L`. -/
@[expose] def gradedMonoCoaEquivDia :
    GradedMonoT1Coalgebra.{u} L ≌ GradedMonoT2T3Dialgebra.{u} L where
  functor := gradedMonoCoaToDiaFunctor L
  inverse := gradedMonoDiaToCoaFunctor L
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- Adjunction `gradedMonoCoaToDiaFunctor L ⊣ gradedMonoDiaToCoaFunctor L`. -/
@[expose] def gradedMonoCoaDiaAdjunction :
    gradedMonoCoaToDiaFunctor L ⊣ gradedMonoDiaToCoaFunctor L :=
  Adjunction.mkOfUnitCounit
    { unit := 𝟙 _
      counit := 𝟙 _ }

end GradedMono

/-! ### 4. Wide Subcategories of Zadeh-Bijective Morphisms (`BijCOA` and `BijDIA`) -/

/-- A $T_1$-coalgebra (with arbitrary, possibly non-monotone structure map) viewed as an object of
the wide subcategory `BijT1Coalgebra L` whose morphisms satisfy
`Function.Bijective (zadehPush toFun)`. -/
@[ext] structure BijT1Coalgebra (L : Type u) extends T1Coalgebra.{u} L

namespace BijT1Coalgebra

/-- A morphism in `BijT1Coalgebra L`: a lax $T_1$-coalgebra homomorphism whose Zadeh forward
extension `zadehPush toFun` is bijective. -/
@[ext] structure Hom {L : Type u} [CompleteLattice L] (X Y : BijT1Coalgebra.{u} L)
    extends T1Coalgebra.Hom X.toT1Coalgebra Y.toT1Coalgebra where
  /-- Bijectivity of Zadeh's forward extension `zadehPush toFun`. -/
  bijective_zadehPush : Function.Bijective (zadehPush (L := L) toFun)

/-- Wide subcategory structure on `BijT1Coalgebra L` with Zadeh-bijective morphisms. -/
instance instCategory {L : Type u} [CompleteLattice L] : Category (BijT1Coalgebra.{u} L) where
  Hom := Hom
  id X :=
    { toFun := id
      hom_le := fun x g ↦ by simp
      bijective_zadehPush := bijective_zadehPush_id X.carrier L }
  comp φ ψ :=
    { toFun := ψ.toFun ∘ φ.toFun
      hom_le := fun x h ↦ by
        rw [doubleZadehPull_comp]
        exact (doubleZadehPull_mono ψ.toFun (φ.hom_le x) h).trans (ψ.hom_le (φ.toFun x) h)
      bijective_zadehPush :=
        bijective_zadehPush_comp ψ.bijective_zadehPush φ.bijective_zadehPush }
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

@[ext] lemma hom_ext {L : Type u} [CompleteLattice L] {X Y : BijT1Coalgebra.{u} L}
    {φ ψ : X ⟶ Y} (h : φ.toFun = ψ.toFun) : φ = ψ :=
  Hom.ext h

@[simp, grind =] lemma id_toFun {L : Type u} [CompleteLattice L] (X : BijT1Coalgebra.{u} L) :
    (𝟙 X : X ⟶ X).toFun = id := rfl

@[simp, grind =] lemma comp_toFun {L : Type u} [CompleteLattice L]
    {X Y Z : BijT1Coalgebra.{u} L} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).toFun = ψ.toFun ∘ φ.toFun := rfl

end BijT1Coalgebra

/-- Faithful wide-subcategory inclusion functor `BijT1Coalgebra L ⥤ T1Coalgebra L`. -/
@[expose] def bijCoaInclusion (L : Type u) [CompleteLattice L] :
    BijT1Coalgebra.{u} L ⥤ T1Coalgebra.{u} L where
  obj X := X.toT1Coalgebra
  map φ := φ.toHom

@[simp, grind =] lemma bijCoaInclusion_obj (L : Type u) [CompleteLattice L]
    (X : BijT1Coalgebra.{u} L) :
    (bijCoaInclusion L).obj X = X.toT1Coalgebra := rfl

@[simp, grind =] lemma bijCoaInclusion_map (L : Type u) [CompleteLattice L]
    {X Y : BijT1Coalgebra.{u} L} (φ : X ⟶ Y) :
    (bijCoaInclusion L).map φ = φ.toHom := rfl

/-- `bijCoaInclusion L` is a faithful functor. -/
instance instFaithfulBijCoaInclusion (L : Type u) [CompleteLattice L] :
    (bijCoaInclusion L).Faithful where
  map_injective h := BijT1Coalgebra.Hom.ext (congr_arg T1Coalgebra.Hom.toFun h)

/-- A $(T_2, T_3)$-dialgebra (with arbitrary, possibly non-monotone structure map) viewed as an
object of the wide subcategory `BijT2T3Dialgebra L` whose morphisms satisfy
`Function.Bijective (zadehPush toFun)`. -/
@[ext] structure BijT2T3Dialgebra (L : Type u) extends T2T3Dialgebra.{u} L

namespace BijT2T3Dialgebra

/-- A morphism in `BijT2T3Dialgebra L`: a lax $(T_2, T_3)$-dialgebra homomorphism whose Zadeh
forward extension `zadehPush toFun` is bijective. -/
@[ext] structure Hom {L : Type u} [CompleteLattice L] (X Y : BijT2T3Dialgebra.{u} L)
    extends T2T3Dialgebra.Hom X.toT2T3Dialgebra Y.toT2T3Dialgebra where
  /-- Bijectivity of Zadeh's forward extension `zadehPush toFun`. -/
  bijective_zadehPush : Function.Bijective (zadehPush (L := L) toFun)

/-- Wide subcategory structure on `BijT2T3Dialgebra L` with Zadeh-bijective morphisms. -/
instance instCategory {L : Type u} [CompleteLattice L] : Category (BijT2T3Dialgebra.{u} L) where
  Hom := Hom
  id X :=
    { toFun := id
      hom_le := fun x f ↦ by simp
      bijective_zadehPush := bijective_zadehPush_id X.carrier L }
  comp φ ψ :=
    { toFun := ψ.toFun ∘ φ.toFun
      hom_le := fun x f ↦ by
        rw [zadehPush_comp]
        exact (φ.hom_le x f).trans (ψ.hom_le (φ.toFun x) (zadehPush φ.toFun f))
      bijective_zadehPush :=
        bijective_zadehPush_comp ψ.bijective_zadehPush φ.bijective_zadehPush }
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

@[ext] lemma hom_ext {L : Type u} [CompleteLattice L] {X Y : BijT2T3Dialgebra.{u} L}
    {φ ψ : X ⟶ Y} (h : φ.toFun = ψ.toFun) : φ = ψ :=
  Hom.ext h

@[simp, grind =] lemma id_toFun {L : Type u} [CompleteLattice L] (X : BijT2T3Dialgebra.{u} L) :
    (𝟙 X : X ⟶ X).toFun = id := rfl

@[simp, grind =] lemma comp_toFun {L : Type u} [CompleteLattice L]
    {X Y Z : BijT2T3Dialgebra.{u} L} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).toFun = ψ.toFun ∘ φ.toFun := rfl

end BijT2T3Dialgebra

/-- Faithful wide-subcategory inclusion functor `BijT2T3Dialgebra L ⥤ T2T3Dialgebra L`. -/
@[expose] def bijDiaInclusion (L : Type u) [CompleteLattice L] :
    BijT2T3Dialgebra.{u} L ⥤ T2T3Dialgebra.{u} L where
  obj X := X.toT2T3Dialgebra
  map φ := φ.toHom

@[simp, grind =] lemma bijDiaInclusion_obj (L : Type u) [CompleteLattice L]
    (X : BijT2T3Dialgebra.{u} L) :
    (bijDiaInclusion L).obj X = X.toT2T3Dialgebra := rfl

@[simp, grind =] lemma bijDiaInclusion_map (L : Type u) [CompleteLattice L]
    {X Y : BijT2T3Dialgebra.{u} L} (φ : X ⟶ Y) :
    (bijDiaInclusion L).map φ = φ.toHom := rfl

/-- `bijDiaInclusion L` is a faithful functor. -/
instance instFaithfulBijDiaInclusion (L : Type u) [CompleteLattice L] :
    (bijDiaInclusion L).Faithful where
  map_injective h := BijT2T3Dialgebra.Hom.ext (congr_arg T2T3Dialgebra.Hom.toFun h)

/-- Uncurrying functor $T : \mathrm{BijCOA} \to \mathrm{BijDIA}$ for arbitrary (possibly
non-monotone) coalgebras, induced on morphisms by `T1Coalgebra.Hom.toDialgebraHomOfInjective`. -/
@[expose] def bijCoaToDiaFunctor (L : Type u) [CompleteLattice L] :
    BijT1Coalgebra.{u} L ⥤ BijT2T3Dialgebra.{u} L where
  obj X := ⟨X.toT1Coalgebra.toDialgebra⟩
  map {X Y} φ :=
    { toHom :=
        T1Coalgebra.Hom.toDialgebraHomOfInjective
          (φ.toHom : X.toT1Coalgebra ⟶ Y.toT1Coalgebra) φ.bijective_zadehPush.1
      bijective_zadehPush := φ.bijective_zadehPush }
  map_id _ := BijT2T3Dialgebra.hom_ext rfl
  map_comp _ _ := BijT2T3Dialgebra.hom_ext rfl

@[simp, grind =] lemma bijCoaToDiaFunctor_obj_toT2T3Dialgebra (L : Type u) [CompleteLattice L]
    (X : BijT1Coalgebra.{u} L) :
    ((bijCoaToDiaFunctor L).obj X).toT2T3Dialgebra = X.toT1Coalgebra.toDialgebra := rfl

@[simp, grind =] lemma bijCoaToDiaFunctor_map_toFun (L : Type u) [CompleteLattice L]
    {X Y : BijT1Coalgebra.{u} L} (φ : X ⟶ Y) :
    ((bijCoaToDiaFunctor L).map φ).toFun = φ.toFun := rfl

/-- Currying functor $T' : \mathrm{BijDIA} \to \mathrm{BijCOA}$ for arbitrary (possibly
non-monotone) dialgebras, induced on morphisms by `T2T3Dialgebra.Hom.toCoalgebraHomOfSurjective`. -/
@[expose] def bijDiaToCoaFunctor (L : Type u) [CompleteLattice L] :
    BijT2T3Dialgebra.{u} L ⥤ BijT1Coalgebra.{u} L where
  obj X := ⟨X.toT2T3Dialgebra.toCoalgebra⟩
  map {X Y} φ :=
    { toHom :=
        T2T3Dialgebra.Hom.toCoalgebraHomOfSurjective
          (φ.toHom : X.toT2T3Dialgebra ⟶ Y.toT2T3Dialgebra) φ.bijective_zadehPush.2
      bijective_zadehPush := φ.bijective_zadehPush }
  map_id _ := BijT1Coalgebra.hom_ext rfl
  map_comp _ _ := BijT1Coalgebra.hom_ext rfl

@[simp, grind =] lemma bijDiaToCoaFunctor_obj_toT1Coalgebra (L : Type u) [CompleteLattice L]
    (X : BijT2T3Dialgebra.{u} L) :
    ((bijDiaToCoaFunctor L).obj X).toT1Coalgebra = X.toT2T3Dialgebra.toCoalgebra := rfl

@[simp, grind =] lemma bijDiaToCoaFunctor_map_toFun (L : Type u) [CompleteLattice L]
    {X Y : BijT2T3Dialgebra.{u} L} (φ : X ⟶ Y) :
    ((bijDiaToCoaFunctor L).map φ).toFun = φ.toFun := rfl

/-- Strict left-inverse identity `T ⋙ T' = 𝟭 _` on `BijT1Coalgebra L`. -/
@[simp] theorem bijCoaToDiaFunctor_comp_bijDiaToCoaFunctor (L : Type u) [CompleteLattice L] :
    bijCoaToDiaFunctor L ⋙ bijDiaToCoaFunctor L = 𝟭 (BijT1Coalgebra.{u} L) := rfl

/-- Strict right-inverse identity `T' ⋙ T = 𝟭 _` on `BijT2T3Dialgebra L`. -/
@[simp] theorem bijDiaToCoaFunctor_comp_bijCoaToDiaFunctor (L : Type u) [CompleteLattice L] :
    bijDiaToCoaFunctor L ⋙ bijCoaToDiaFunctor L = 𝟭 (BijT2T3Dialgebra.{u} L) := rfl

/-- Categorical equivalence (strict isomorphism) between `BijT1Coalgebra L` and
`BijT2T3Dialgebra L`. -/
@[expose] def bijCoaEquivDia (L : Type u) [CompleteLattice L] :
    BijT1Coalgebra.{u} L ≌ BijT2T3Dialgebra.{u} L where
  functor := bijCoaToDiaFunctor L
  inverse := bijDiaToCoaFunctor L
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := by
    refine BijT2T3Dialgebra.hom_ext ?_
    rfl

@[simp] lemma bijCoaEquivDia_functor (L : Type u) [CompleteLattice L] :
    (bijCoaEquivDia L).functor = bijCoaToDiaFunctor L := rfl

@[simp] lemma bijCoaEquivDia_inverse (L : Type u) [CompleteLattice L] :
    (bijCoaEquivDia L).inverse = bijDiaToCoaFunctor L := rfl

/-- Universal-arrow left-adjointness of `bijCoaToDiaFunctor L` to `bijDiaToCoaFunctor L` with
identity unit `Ψ = 𝟙 _`. -/
theorem isUniversalArrowLeftAdjoint_bijCoaToDiaFunctor (L : Type u) [CompleteLattice L] :
    IsUniversalArrowLeftAdjoint (bijCoaToDiaFunctor L) (bijDiaToCoaFunctor L) (𝟙 _) :=
  isUniversalArrowLeftAdjoint_iff.mpr fun X Y φ ↦ by
    refine ⟨(bijCoaToDiaFunctor L).map φ, Category.id_comp φ, fun ρ hρ ↦ ?_⟩
    have hρ' : (bijDiaToCoaFunctor L).map ρ = φ := (Category.id_comp _).symm.trans hρ
    exact BijT2T3Dialgebra.hom_ext (congr_arg (fun f ↦ f.toFun) hρ')

/-- Adjunction `bijCoaToDiaFunctor L ⊣ bijDiaToCoaFunctor L` ($T$ is left adjoint to $T'$ and
$T'$ is right adjoint to $T$). -/
@[expose] def bijCoaDiaAdjunction (L : Type u) [CompleteLattice L] :
    bijCoaToDiaFunctor L ⊣ bijDiaToCoaFunctor L :=
  Adjunction.mkOfUnitCounit
    { unit := 𝟙 _
      counit := 𝟙 _
      left_triangle := by ext; rfl
      right_triangle := by ext; rfl }

@[simp] lemma bijCoaDiaAdjunction_unit (L : Type u) [CompleteLattice L] :
    (bijCoaDiaAdjunction L).unit = 𝟙 _ := rfl

@[simp] lemma bijCoaDiaAdjunction_counit (L : Type u) [CompleteLattice L] :
    (bijCoaDiaAdjunction L).counit = 𝟙 _ := rfl

end

end Papers.arxiv_2212_08520
