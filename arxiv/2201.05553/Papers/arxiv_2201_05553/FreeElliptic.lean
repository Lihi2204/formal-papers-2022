module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilia Pirashvili, "Elliptic groups and rings",
   arXiv:2201.05553 (source dated 2022-01-14), https://arxiv.org/abs/2201.05553. Original paper
   copyright (c) 2022 Ilia Pirashvili, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.Logic.Small.Defs
public import «Papers».arxiv_2201_05553.CategoryFlex
public import «Papers».arxiv_2201_05553.Congruences

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Free Elliptic Groups, Colimits in `EllGrpCat`, Finitely Generated Elliptic Groups, and `_0 ℤ`

Formalization of Section 3.1 and Section 8 of Ilia Pirashvili, *Elliptic groups and rings*
(`arXiv:2201.05553`):

- **Section 3.1 (L200–202)**: `freeEllipticFunctor`, `freeEllipticAdjunction`,
  `EllGrpCat.instHasColimitsOfShape`, `EllGrpCat.instHasColimits`,
  `EllGrpCat.instHasBinaryCoproducts`.
- **Section 8.1.1 (L506–508)**: `Pi.instEllipticGroup`, `Shift.freeFinEquiv`,
  `Shift.freeFinShiftEquiv`, `freeEllipticFinEquiv`.
- **Section 8.1.2 (L541)**: `FreeEllipticGroup`, `FreeEllipticGroup.isEmpty_of_isEmpty`,
  `FreeEllipticGroup.equivShiftFreeAbelian`, `FreeEllipticGroup.lift`.
- **Section 8.2 (L545–555)**: `EllipticSubgroup`, `closure`, `EllipticGroup.FG`,
  `fg_iff_exists_surjective_freeEllipticFin`, `fg_iff_exists_surjective_shift`,
  `addGroup_fg_assocAdd_of_fg`, `Shift.fg_of_addGroup_fg`, `fg_iff_addGroup_fg`.
- **Section 8.3 (L557–569)**: `shiftZeroModSubgroup`, `mod3_union_eq_univ`, `mod5_union_eq_univ`,
  `mod3_pairwise_disjoint`, `mod5_pairwise_disjoint`, `mod3ZeroEquiv`, `mod3OneEquiv`,
  `mod3TwoEquiv`, `mod9ZeroEquiv`, `mod9ThreeEquiv`, `mod9SixEquiv`.

## Formalization notes

- Section 8.3 (L567): the source defines `f : _1 ℤ → 1 + 3ℤ` by `f(x) = 3x + 1`. Because
  `f(0 ⋆₁ 0) = f(1) = 4 ≠ -2 = 1 ⋆₀ 1 = f(0) ⋆₀ f(0)`, `x ↦ 3x + 1` is not a morphism
  (`not_isHom_three_mul_add_one`); the corrected isomorphism is `f(x) = 1 - 3x` (`mod3OneEquiv`),
  while `g(x) = 3x - 1` (`mod3TwoEquiv`) holds as stated.
-/

public section
namespace Papers.arxiv_2201_05553
open CategoryTheory CategoryTheory.Limits
open scoped EllipticGroup
universe u v w
namespace EllipticGroup

/-! ### Pi Elliptic Groups and Shift Product Identification -/

section PiInstances
/-- Coordinatewise elliptic group structure on dependent function types `∀ i, T i`. -/
instance Pi.instEllipticGroup {ι : Type*} {T : ι → Type*} [∀ i, EllipticGroup (T i)] :
    EllipticGroup (∀ i, T i) where
  op f g i := f i ⋆ g i
  op_comm f g := funext fun i ↦ op_comm (f i) (g i)
  op_op_left f g := funext fun i ↦ op_op_left (f i) (g i)
  op_entropic a b c d := funext fun i ↦ op_entropic (a i) (b i) (c i) (d i)
@[simp, grind =] theorem Pi.op_apply {ι : Type*} {T : ι → Type*} [∀ i, EllipticGroup (T i)]
    (f g : ∀ i, T i) (i : ι) : (f ⋆ g) i = f i ⋆ g i := by rfl

/-- Canonical identification `(∀ i, Shift (a i)) ≃ₑ Shift a` for a family of shifts. -/
def Shift.piEquiv {ι : Type*} {A : ι → Type*} [∀ i, AddCommGroup (A i)] (a : ∀ i, A i) :
    (∀ i, Shift (a i)) ≃ₑ Shift a where
  toFun f := ⟨fun i ↦ (f i).val⟩
  invFun x i := ⟨x.val i⟩
  left_inv _ := funext fun _ ↦ Shift.ext rfl
  right_inv _ := Shift.ext rfl
  map_op' _ _ := Shift.ext rfl
@[simp, grind =] theorem Shift.piEquiv_apply {ι : Type*} {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] (a : ∀ i, A i) (f : ∀ i, Shift (a i)) (i : ι) :
    (Shift.piEquiv a f).val i = (f i).val := by rfl
@[simp, grind =] theorem Shift.piEquiv_symm_apply {ι : Type*} {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] (a : ∀ i, A i) (x : Shift a) (i : ι) :
    ((Shift.piEquiv a).symm x i).val = x.val i := by rfl

/-- Coercion isomorphism between `Shift a` and `Shift b` when `a = b`. -/
def Shift.equivOfEq {A : Type*} [AddCommGroup A] {a b : A} (h : a = b) :
    Shift a ≃ₑ Shift b where
  toFun x := ⟨x.val⟩
  invFun y := ⟨y.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_op' _ _ := Shift.ext (by simp [h])
@[simp, grind =] theorem Shift.equivOfEq_apply {A : Type*} [AddCommGroup A] {a b : A} (h : a = b)
    (x : Shift a) : (Shift.equivOfEq h x).val = x.val := by rfl
@[simp, grind =] theorem Shift.equivOfEq_symm_apply {A : Type*} [AddCommGroup A] {a b : A}
    (h : a = b) (y : Shift b) : ((Shift.equivOfEq h).symm y).val = y.val := by rfl
end PiInstances

/-! ### General Free Elliptic Group (Section 8.1.2) -/

section FreeEllipticGroupSec
/-- Augmentation map `FreeAbelianGroup X →+ ZMod 3` sending each generator to `1`. -/
def aug3 {X : Type u} : FreeAbelianGroup X →+ ZMod 3 :=
  FreeAbelianGroup.lift (fun _ : X ↦ (1 : ZMod 3))
theorem aug3_def {X : Type u} :
    aug3 (X := X) = FreeAbelianGroup.lift (fun _ : X ↦ (1 : ZMod 3)) := by rfl
@[simp, grind =] theorem aug3_of {X : Type u} (x : X) : aug3 (FreeAbelianGroup.of x) = 1 :=
  FreeAbelianGroup.lift_apply_of (fun _ : X ↦ (1 : ZMod 3)) x

/-- The **free elliptic group** on a type `X`, realized as the elements of augmentation `1 mod 3`
in `FreeAbelianGroup X` under `u ⋆ v = -u - v`. -/
@[ext]
structure FreeEllipticGroup (X : Type u) : Type u where
  /-- The underlying element of `FreeAbelianGroup X`. -/
  val : FreeAbelianGroup X
  /-- Augmentation condition `aug3 val = 1` in `ZMod 3`. -/
  aug_eq : aug3 val = 1

namespace FreeEllipticGroup
instance instEllipticGroup {X : Type u} : EllipticGroup (FreeEllipticGroup X) where
  op x y := ⟨-x.val - y.val, by rw [map_sub, map_neg, x.aug_eq, y.aug_eq]; decide⟩
  op_comm _ _ := FreeEllipticGroup.ext (by dsimp only; abel)
  op_op_left _ _ := FreeEllipticGroup.ext (by dsimp only; abel)
  op_entropic _ _ _ _ := FreeEllipticGroup.ext (by dsimp only; abel)
@[simp, grind =] theorem val_op {X : Type u} (x y : FreeEllipticGroup X) :
    (x ⋆ y).val = -x.val - y.val := by rfl
/-- Canonical generator embedding `X → FreeEllipticGroup X`. -/
def of {X : Type u} (x : X) : FreeEllipticGroup X := ⟨FreeAbelianGroup.of x, aug3_of x⟩
@[simp, grind =] theorem val_of {X : Type u} (x : X) :
    (of x).val = FreeAbelianGroup.of x := by rfl
theorem of_injective {X : Type u} : Function.Injective (of (X := X)) := fun _ _ h ↦
  FreeAbelianGroup.of_injective (congrArg val h)

/-- When `X` is empty, `FreeEllipticGroup X` is empty. -/
theorem isEmpty_of_isEmpty {X : Type u} [IsEmpty X] : IsEmpty (FreeEllipticGroup X) :=
  ⟨fun z ↦ absurd (by have h := z.aug_eq; rwa [Subsingleton.elim z.val 0, map_zero] at h)
    (by decide)⟩

/-- Isomorphism `FreeEllipticGroup X ≃ₑ PEmpty` whenever `X` is empty. -/
def equivEmpty {X : Type u} [IsEmpty X] : FreeEllipticGroup X ≃ₑ PEmpty.{v + 1} where
  toFun z := (isEmpty_of_isEmpty.false z).elim
  invFun e := e.elim
  left_inv z := (isEmpty_of_isEmpty.false z).elim
  right_inv e := e.elim
  map_op' z := (isEmpty_of_isEmpty.false z).elim

section ExplicitShiftIso

private noncomputable def projNe {X : Type u} (a : X) :
    FreeAbelianGroup X →+ FreeAbelianGroup X :=
  FreeAbelianGroup.lift fun x ↦
    @ite _ (x = a) (Classical.propDecidable _) 0 (FreeAbelianGroup.of x)
private def sumCoeff {X : Type u} : FreeAbelianGroup X →+ ℤ :=
  FreeAbelianGroup.lift (fun _ : X ↦ (1 : ℤ))
private noncomputable def coordAt {X : Type u} (a : X) : FreeAbelianGroup X →+ ℤ :=
  FreeAbelianGroup.lift fun x ↦ @ite _ (x = a) (Classical.propDecidable _) (1 : ℤ) 0
private noncomputable def liftShiftGen {X : Type u} (a : X) :
    FreeAbelianGroup X →+ FreeAbelianGroup X :=
  FreeAbelianGroup.lift fun x ↦ @ite _ (x = a) (Classical.propDecidable _)
    ((-3 : ℤ) • FreeAbelianGroup.of a) (FreeAbelianGroup.of x - FreeAbelianGroup.of a)

private lemma sumCoeff_zmod3 {X : Type u} (u : FreeAbelianGroup X) :
    ((sumCoeff u : ℤ) : ZMod 3) = aug3 u :=
  congrArg (fun φ : FreeAbelianGroup X →+ ZMod 3 ↦ φ u)
    (FreeAbelianGroup.lift_ext ((Int.castAddHom (ZMod 3)).comp sumCoeff) aug3
      fun x ↦ by simp [sumCoeff, aug3])

private lemma three_dvd_sumCoeff_sub_of {X : Type u} (a : X) (z : FreeEllipticGroup X) :
    (3 : ℤ) ∣ sumCoeff (z.val - FreeAbelianGroup.of a) := by
  have h0 : ((sumCoeff (z.val - FreeAbelianGroup.of a) : ℤ) : ZMod 3) = 0 := by
    rw [sumCoeff_zmod3, map_sub, z.aug_eq, aug3_of, sub_self]
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0

private lemma aug3_liftShiftGen {X : Type u} (a : X) (u : FreeAbelianGroup X) :
    aug3 (liftShiftGen a u) = 0 := by
  classical
  refine congrArg (fun φ : FreeAbelianGroup X →+ ZMod 3 ↦ φ u)
    (FreeAbelianGroup.lift_ext ((aug3 (X := X)).comp (liftShiftGen a)) 0 fun x ↦ ?_)
  simp only [AddMonoidHom.comp_apply, liftShiftGen, FreeAbelianGroup.lift_apply_of,
    AddMonoidHom.zero_apply]
  split_ifs
  · rw [map_zsmul, aug3_of]; decide
  · simp [aug3_of]

private lemma liftShiftGen_projNe {X : Type u} (a : X) (u : FreeAbelianGroup X) :
    liftShiftGen a (projNe a u) = u - sumCoeff u • FreeAbelianGroup.of a := by
  classical
  induction u using FreeAbelianGroup.induction_on with
  | zero => simp
  | of x =>
    simp only [projNe, sumCoeff, FreeAbelianGroup.lift_apply_of]
    split_ifs with hxa <;> simp [liftShiftGen, hxa]
  | neg _ ih => simp only [map_neg, ih]; abel
  | add _ _ ihx ihy => simp only [map_add, ihx, ihy, add_smul]; abel

private lemma projNe_liftShiftGen {X : Type u} (a : X) (v : FreeAbelianGroup X) :
    projNe a (liftShiftGen a v) = v - coordAt a v • FreeAbelianGroup.of a := by
  classical
  induction v using FreeAbelianGroup.induction_on with
  | zero => simp
  | of x =>
    simp only [liftShiftGen, coordAt, FreeAbelianGroup.lift_apply_of]
    split_ifs with hxa
    · subst hxa; rw [map_zsmul]; simp [projNe]
    · rw [map_sub]; simp [projNe, hxa]
  | neg _ ih => simp only [map_neg, ih, neg_smul, sub_neg_eq_add]; abel
  | add _ _ ihx ihy => simp only [map_add, ihx, ihy, add_smul]; abel

private lemma sumCoeff_liftShiftGen {X : Type u} (a : X) (v : FreeAbelianGroup X) :
    sumCoeff (liftShiftGen a v) = -3 * coordAt a v := by
  classical
  induction v using FreeAbelianGroup.induction_on with
  | zero => simp
  | of x =>
    simp only [liftShiftGen, coordAt, FreeAbelianGroup.lift_apply_of]
    split_ifs <;> simp [sumCoeff]
  | neg _ ih => simp only [map_neg, ih]; ring
  | add _ _ ihx ihy => simp only [map_add, ihx, ihy]; ring

/-- **Section 8.1.2 (L541)**: Explicit isomorphism
`FreeEllipticGroup X ≃ₑ Shift (FreeAbelianGroup.of a)` for any chosen `a : X`. -/
noncomputable def equivShiftFreeAbelian {X : Type u} (a : X) :
    FreeEllipticGroup X ≃ₑ Shift (FreeAbelianGroup.of a) where
  toFun z := ⟨projNe a (z.val - FreeAbelianGroup.of a) -
      (sumCoeff (z.val - FreeAbelianGroup.of a) / 3) • FreeAbelianGroup.of a⟩
  invFun y := ⟨FreeAbelianGroup.of a + liftShiftGen a y.val, by
      rw [map_add, aug3_of, aug3_liftShiftGen, add_zero]⟩
  left_inv z := by
    classical
    apply FreeEllipticGroup.ext; dsimp only
    obtain ⟨k, hk⟩ := three_dvd_sumCoeff_sub_of a z
    rw [show sumCoeff (z.val - FreeAbelianGroup.of a) / 3 = k from
        hk ▸ Int.mul_ediv_cancel_left k (by decide), map_sub, liftShiftGen_projNe, map_zsmul, hk,
      show liftShiftGen a (FreeAbelianGroup.of a) = (-3 : ℤ) • FreeAbelianGroup.of a by
        simp [liftShiftGen], ← mul_zsmul, show k * (-3 : ℤ) = -(3 * k) by ring, neg_smul]
    abel
  right_inv y := by
    apply Shift.ext; dsimp only
    rw [add_sub_cancel_left, projNe_liftShiftGen, sumCoeff_liftShiftGen,
      show (-3 * coordAt a y.val) / 3 = -coordAt a y.val from by
        rw [show (-3 : ℤ) * coordAt a y.val = 3 * (-coordAt a y.val) by ring,
          Int.mul_ediv_cancel_left _ (by decide)], neg_smul, sub_neg_eq_add, sub_add_cancel]
  map_op' z₁ z₂ := by
    classical
    apply Shift.ext; dsimp only [Shift.op_val]
    obtain ⟨k₁, hk₁⟩ := three_dvd_sumCoeff_sub_of a z₁
    obtain ⟨k₂, hk₂⟩ := three_dvd_sumCoeff_sub_of a z₂
    have hw : (z₁ ⋆ z₂).val - FreeAbelianGroup.of a =
        -(z₁.val - FreeAbelianGroup.of a) - (z₂.val - FreeAbelianGroup.of a) -
          (3 : ℤ) • FreeAbelianGroup.of a := by
      rw [val_op]; simp only [show (3 : ℤ) = 1 + 1 + 1 by rfl, add_zsmul, one_zsmul]; abel
    have hp : projNe a ((z₁ ⋆ z₂).val - FreeAbelianGroup.of a) =
        -projNe a (z₁.val - FreeAbelianGroup.of a) -
          projNe a (z₂.val - FreeAbelianGroup.of a) := by
      rw [hw, map_sub, map_sub, map_neg, map_zsmul,
        show projNe a (FreeAbelianGroup.of a) = 0 by simp [projNe], smul_zero, sub_zero]
    have hd : sumCoeff ((z₁ ⋆ z₂).val - FreeAbelianGroup.of a) / 3 = -1 - k₁ - k₂ := by
      have hs : sumCoeff ((z₁ ⋆ z₂).val - FreeAbelianGroup.of a) = 3 * (-1 - k₁ - k₂) := by
        rw [hw, map_sub, map_sub, map_neg, map_zsmul, hk₁, hk₂]
        simp only [sumCoeff, FreeAbelianGroup.lift_apply_of, smul_eq_mul, mul_one]; ring
      rw [hs, Int.mul_ediv_cancel_left _ (by decide)]
    rw [hp, hd, show sumCoeff (z₁.val - FreeAbelianGroup.of a) / 3 = k₁ from
        hk₁ ▸ Int.mul_ediv_cancel_left k₁ (by decide),
      show sumCoeff (z₂.val - FreeAbelianGroup.of a) / 3 = k₂ from
        hk₂ ▸ Int.mul_ediv_cancel_left k₂ (by decide),
      show (-1 - k₁ - k₂) • FreeAbelianGroup.of a =
        -(FreeAbelianGroup.of a) - k₁ • FreeAbelianGroup.of a - k₂ • FreeAbelianGroup.of a by
        simp only [sub_smul, neg_smul, one_smul]]
    abel

@[simp, grind =] theorem equivShiftFreeAbelian_of_self {X : Type u} (a : X) :
    equivShiftFreeAbelian a (of a) = ⟨0⟩ := by
  classical
  apply Shift.ext
  change projNe a (FreeAbelianGroup.of a - FreeAbelianGroup.of a) -
    (sumCoeff (FreeAbelianGroup.of a - FreeAbelianGroup.of a) / 3) • FreeAbelianGroup.of a = 0
  simp
@[simp, grind =] theorem equivShiftFreeAbelian_of_ne {X : Type u} {a x : X} (hx : x ≠ a) :
    equivShiftFreeAbelian a (of x) = ⟨FreeAbelianGroup.of x⟩ := by
  classical
  apply Shift.ext
  change projNe a (FreeAbelianGroup.of x - FreeAbelianGroup.of a) -
    (sumCoeff (FreeAbelianGroup.of x - FreeAbelianGroup.of a) / 3) •
      FreeAbelianGroup.of a = FreeAbelianGroup.of x
  simp [projNe, sumCoeff, hx]
theorem equivShiftFreeAbelian_symm_zero {X : Type u} (a : X) :
    (equivShiftFreeAbelian a).symm ⟨0⟩ = of a :=
  ((equivShiftFreeAbelian a).symm_apply_eq).mpr (equivShiftFreeAbelian_of_self a).symm
theorem equivShiftFreeAbelian_symm_of_ne {X : Type u} {a x : X} (hx : x ≠ a) :
    (equivShiftFreeAbelian a).symm ⟨FreeAbelianGroup.of x⟩ = of x :=
  ((equivShiftFreeAbelian a).symm_apply_eq).mpr (equivShiftFreeAbelian_of_ne hx).symm
end ExplicitShiftIso

section UniversalProperty
private noncomputable def liftHomFunNonempty {X : Type u} {S : Type v} [EllipticGroup S]
    (a : X) (f : X → S) : FreeEllipticGroup X →ₑ S :=
  let o : S := f a; let c : AssocAdd S o := ⟨o ⋆ o⟩
  let φ₁ : FreeAbelianGroup X →+ AssocAdd S o :=
    FreeAbelianGroup.lift fun x ↦ @ite _ (x = a) (Classical.propDecidable _) c ⟨f x⟩
  have hcompat : (3 : ℕ) • (0 : AssocAdd S o) + φ₁ (FreeAbelianGroup.of a) = c := by simp [φ₁]
  (equivShiftAssocAdd o).symm.toHom.comp
    (((Shift.homEquiv (FreeAbelianGroup.of a) c).symm ⟨(0, φ₁), hcompat⟩).comp
      (equivShiftFreeAbelian a).toHom)

private lemma liftHomFunNonempty_of {X : Type u} {S : Type v} [EllipticGroup S]
    (a : X) (f : X → S) (x : X) : liftHomFunNonempty a f (of x) = f x := by
  classical
  dsimp only [liftHomFunNonempty, Hom.comp_apply, Equiv.coe_toHom]
  apply (equivShiftAssocAdd (f a)).injective; rw [Equiv.apply_symm_apply]; apply Shift.ext
  by_cases hx : x = a
  · subst hx
    rw [equivShiftFreeAbelian_of_self, Shift.homEquiv_symm_apply, map_zero, add_zero]; rfl
  · rw [equivShiftFreeAbelian_of_ne hx, Shift.homEquiv_symm_apply, zero_add,
      FreeAbelianGroup.lift_apply_of, ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]; rfl

private noncomputable def liftHomFun {X : Type u} {S : Type v} [EllipticGroup S]
    (f : X → S) : FreeEllipticGroup X →ₑ S :=
  @dite _ (Nonempty X) (Classical.propDecidable _)
    (fun hX ↦ liftHomFunNonempty (Classical.choice hX) f)
    (fun hX ↦
      { toFun z := False.elim ((@isEmpty_of_isEmpty X (not_nonempty_iff.mp hX)).false z)
        map_op' z := False.elim ((@isEmpty_of_isEmpty X (not_nonempty_iff.mp hX)).false z) })

private lemma liftHomFun_of {X : Type u} {S : Type v} [EllipticGroup S]
    (f : X → S) (x : X) : liftHomFun f (of x) = f x := by
  have hX : Nonempty X := ⟨x⟩; dsimp only [liftHomFun]; split_ifs
  exact liftHomFunNonempty_of _ f x

/-- Morphisms out of `FreeEllipticGroup X` are uniquely determined by values on generators. -/
theorem hom_ext {X : Type u} {S : Type v} [EllipticGroup S] {g₁ g₂ : FreeEllipticGroup X →ₑ S}
    (h : ∀ x : X, g₁ (of x) = g₂ (of x)) : g₁ = g₂ := by
  by_cases hX : Nonempty X
  · obtain ⟨a⟩ := hX
    let eS := equivShiftAssocAdd (g₁ (of a)); let eF := equivShiftFreeAbelian a
    let k₁ := eS.toHom.comp (g₁.comp eF.symm.toHom)
    let k₂ := eS.toHom.comp (g₂.comp eF.symm.toHom)
    have hk0 : k₁ ⟨0⟩ = k₂ ⟨0⟩ := by simp [k₁, k₂, eF, equivShiftFreeAbelian_symm_zero, h a]
    let ℓ₁ : FreeAbelianGroup X →+ AssocAdd S (g₁ (of a)) :=
      AddMonoidHom.mk' (fun u ↦ (k₁ ⟨u⟩).val - (k₁ ⟨0⟩).val) (Shift.hom_linear_add k₁)
    let ℓ₂ : FreeAbelianGroup X →+ AssocAdd S (g₁ (of a)) :=
      AddMonoidHom.mk' (fun u ↦ (k₂ ⟨u⟩).val - (k₂ ⟨0⟩).val) (Shift.hom_linear_add k₂)
    have hℓ : ℓ₁ = ℓ₂ := FreeAbelianGroup.lift_ext ℓ₁ ℓ₂ fun x ↦ by
      simp only [ℓ₁, ℓ₂, AddMonoidHom.mk'_apply]
      have hkx : k₁ ⟨FreeAbelianGroup.of x⟩ = k₂ ⟨FreeAbelianGroup.of x⟩ := by
        by_cases hx : x = a
        · subst hx
          have h00 : (⟨FreeAbelianGroup.of x⟩ : Shift (FreeAbelianGroup.of x)) = ⟨0⟩ ⋆ ⟨0⟩ :=
            Shift.ext (by simp)
          rw [h00, k₁.map_op, k₂.map_op, hk0]
        · simp [k₁, k₂, eF, equivShiftFreeAbelian_symm_of_ne hx, h x]
      rw [hkx, hk0]
    refine DFunLike.ext g₁ g₂ fun z ↦ eS.injective ?_
    have hu := congrArg (fun φ : FreeAbelianGroup X →+ AssocAdd S (g₁ (of a)) ↦ φ (eF z).val) hℓ
    simp only [ℓ₁, ℓ₂, AddMonoidHom.mk'_apply] at hu
    have hval : (k₁ (eF z)).val = (k₂ (eF z)).val := by
      rw [← sub_add_cancel (k₁ (eF z)).val (k₁ ⟨0⟩).val, hu, congrArg Shift.val hk0,
        sub_add_cancel]
    simpa [k₁, k₂, eF, eS] using (Shift.ext hval : k₁ (eF z) = k₂ (eF z))
  · have _ : IsEmpty X := not_nonempty_iff.mp hX
    ext z; exact (isEmpty_of_isEmpty.false z).elim

/-- Universal property of `FreeEllipticGroup X`: maps `X → S` biject with morphisms
`FreeEllipticGroup X →ₑ S`. -/
noncomputable def lift {X : Type u} {S : Type v} [EllipticGroup S] :
    (X → S) ≃ (FreeEllipticGroup X →ₑ S) where
  toFun := liftHomFun
  invFun φ x := φ (of x)
  left_inv f := funext (liftHomFun_of f)
  right_inv φ := hom_ext fun x ↦ liftHomFun_of (fun y ↦ φ (of y)) x

@[simp, grind =] theorem lift_of {X : Type u} {S : Type v} [EllipticGroup S] (f : X → S)
    (x : X) : lift f (of x) = f x := liftHomFun_of f x
@[simp] theorem lift_symm_apply {X : Type u} {S : Type v} [EllipticGroup S]
    (φ : FreeEllipticGroup X →ₑ S) (x : X) : lift.symm φ x = φ (of x) := by rfl
theorem lift_unique {X : Type u} {S : Type v} [EllipticGroup S] (f : X → S)
    (g : FreeEllipticGroup X →ₑ S) (hg : ∀ x : X, g (of x) = f x) : g = lift f :=
  hom_ext fun x ↦ by rw [hg, lift_of]
@[simp] theorem lift_comp_of {X : Type u} {S : Type v} [EllipticGroup S]
    (g : FreeEllipticGroup X →ₑ S) : lift (fun x ↦ g (of x)) = g :=
  (lift_unique _ g fun _ ↦ rfl).symm
end UniversalProperty
end FreeEllipticGroup
end FreeEllipticGroupSec

/-! ### Free-Forgetful Adjunction and Colimits in `EllGrpCat` (Section 3.1) -/

section CategoryAdjunctionColimits

/-- **Section 3.1 (L202)**: The free elliptic group functor `Type u ⥤ EllGrpCat.{u}`. -/
@[expose] noncomputable def freeEllipticFunctor : Type u ⥤ EllGrpCat.{u} where
  obj X := EllGrpCat.of (FreeEllipticGroup X)
  map f := EllGrpCat.ofHom (FreeEllipticGroup.lift (FreeEllipticGroup.of ∘ f))
  map_id X := EllGrpCat.ext fun z ↦
    DFunLike.congr_fun (FreeEllipticGroup.hom_ext (X := X) fun x ↦ by simp) z
  map_comp f g := EllGrpCat.ext fun z ↦
    DFunLike.congr_fun (FreeEllipticGroup.hom_ext fun x ↦ by simp) z

@[simp] theorem freeEllipticFunctor_obj (X : Type u) :
    freeEllipticFunctor.obj X = EllGrpCat.of (FreeEllipticGroup X) := by rfl
@[simp] theorem freeEllipticFunctor_map {X Y : Type u} (f : X ⟶ Y) (x : X) :
    (freeEllipticFunctor.map f) (FreeEllipticGroup.of x) = FreeEllipticGroup.of (f x) :=
  FreeEllipticGroup.lift_of _ x

/-- **Section 3.1 (L202)**: Free-forgetful adjunction `freeEllipticFunctor ⊣ forget EllGrpCat`. -/
noncomputable def freeEllipticAdjunction : freeEllipticFunctor.{u} ⊣ forget EllGrpCat.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun φ := TypeCat.ofHom fun x ↦ φ (FreeEllipticGroup.of x)
          invFun g := EllGrpCat.ofHom (FreeEllipticGroup.lift (fun x ↦ g x))
          left_inv φ := EllGrpCat.ext fun z ↦
            DFunLike.congr_fun (FreeEllipticGroup.lift_comp_of φ.hom) z
          right_inv g := by ext x; exact FreeEllipticGroup.lift_of _ x }
      homEquiv_naturality_left_symm f g := EllGrpCat.ext fun z ↦ by
        change FreeEllipticGroup.lift (fun x ↦ g (f x)) z =
          FreeEllipticGroup.lift (fun x ↦ g x) ((freeEllipticFunctor.map f) z)
        have h : FreeEllipticGroup.lift (fun x ↦ g (f x)) =
            (FreeEllipticGroup.lift (fun x ↦ g x)).comp
              (FreeEllipticGroup.lift (FreeEllipticGroup.of ∘ ⇑f)) :=
          FreeEllipticGroup.hom_ext fun x ↦ by simp
        exact DFunLike.congr_fun h z
      homEquiv_naturality_right _ _ := rfl }

/-- **Section 3.1 (L200)**: Every small diagram in `EllGrpCat` has a colimit constructed as a
congruence quotient of `FreeEllipticGroup`. -/
noncomputable instance EllGrpCat.instHasColimitsOfShape {J : Type v} [Category.{w} J]
    [Small.{u} J] : HasColimitsOfShape J EllGrpCat.{u} where
  has_colimit F := by
    let α := Shrink.{u} (Σ j : J, (F.obj j : Type u))
    let eα : (Σ j : J, (F.obj j : Type u)) ≃ α := equivShrink _
    let rel : FreeEllipticGroup α → FreeEllipticGroup α → Prop := fun x y ↦
      (∃ (j : J) (a b : F.obj j), x = FreeEllipticGroup.of (eα ⟨j, a ⋆ b⟩) ∧
        y = FreeEllipticGroup.of (eα ⟨j, a⟩) ⋆ FreeEllipticGroup.of (eα ⟨j, b⟩)) ∨
      (∃ (j k : J) (f : j ⟶ k) (a : F.obj j), x = FreeEllipticGroup.of (eα ⟨j, a⟩) ∧
        y = FreeEllipticGroup.of (eα ⟨k, F.map f a⟩))
    let cong := Congruence.congruenceClosure rel
    let c : Cocone F :=
      { pt := EllGrpCat.of cong.Quotient
        ι :=
          { app j := EllGrpCat.ofHom
              { toFun a := cong.mk' (FreeEllipticGroup.of (eα ⟨j, a⟩))
                map_op' a b := by
                  rw [← (cong.mk').map_op, Congruence.mk'_eq_iff]
                  exact Congruence.rel_congruenceClosure (Or.inl ⟨j, a, b, rfl, rfl⟩) }
            naturality j k f := by
              ext a; change cong.mk' _ = cong.mk' _
              symm; rw [Congruence.mk'_eq_iff]
              exact Congruence.rel_congruenceClosure (Or.inr ⟨j, k, f, a, rfl, rfl⟩) } }
    let pick (s : Cocone F) (idx : α) : s.pt := let p := eα.symm idx; s.ι.app p.1 p.2
    have hpick (s : Cocone F) (j : J) (a : F.obj j) : pick s (eα ⟨j, a⟩) = s.ι.app j a := by
      dsimp only [pick]; generalize hp : eα.symm (eα ⟨j, a⟩) = p
      have : p = ⟨j, a⟩ := hp ▸ eα.symm_apply_apply _; subst this; rfl
    let descHom (s : Cocone F) : cong.Quotient →ₑ s.pt :=
      let g : FreeEllipticGroup α →ₑ s.pt := FreeEllipticGroup.lift (pick s)
      have hg (j : J) (a : F.obj j) : g (FreeEllipticGroup.of (eα ⟨j, a⟩)) = s.ι.app j a :=
        (FreeEllipticGroup.lift_of _ _).trans (hpick s j a)
      cong.lift g fun x y hxy ↦ (Congruence.ker_apply g x y).mp <|
        (Congruence.congruenceClosure_le (c := Congruence.ker g)).mpr (fun u v huv ↦ by
          rcases huv with ⟨j, a, b, rfl, rfl⟩ | ⟨j, k, f, a, rfl, rfl⟩
          · rw [Congruence.ker_apply, g.map_op, hg, hg, hg]; exact (s.ι.app j).hom.map_op a b
          · rw [Congruence.ker_apply, hg, hg]
            exact congrArg (fun k' : F.obj j ⟶ s.pt ↦ k' a) (s.ι.naturality f).symm) x y hxy
    have hdesc (s : Cocone F) (j : J) (a : F.obj j) :
        descHom s (cong.mk' (FreeEllipticGroup.of (eα ⟨j, a⟩))) = s.ι.app j a := by
      dsimp only [descHom]; rw [Congruence.lift_mk', FreeEllipticGroup.lift_of, hpick]
    refine ⟨⟨c, IsColimit.mk (fun s ↦ EllGrpCat.ofHom (descHom s))
      (fun s j ↦ by ext a; exact hdesc s j a)
      (fun s m hm ↦ by
        ext q; refine DFunLike.congr_fun ?_ q
        apply Congruence.hom_ext; apply FreeEllipticGroup.hom_ext; intro idx
        let p := eα.symm idx; rw [show idx = eα p from (eα.apply_symm_apply idx).symm]
        exact (congrArg (fun k : F.obj p.1 ⟶ s.pt ↦ k p.2) (hm p.1)).trans
          (hdesc s p.1 p.2).symm)⟩⟩

noncomputable instance EllGrpCat.instHasColimits : HasColimits EllGrpCat.{u} :=
  ⟨fun _ _ ↦ inferInstance⟩
noncomputable instance EllGrpCat.instHasBinaryCoproducts : HasBinaryCoproducts EllGrpCat.{u} :=
  inferInstance

end CategoryAdjunctionColimits

/-! ### Finitely Generated Free Elliptic Groups (Section 8.1.1) -/

section FinitelyGeneratedFree

private lemma sum_single_zsmul {M : Type*} [AddCommGroup M] {n : ℕ} (j : Fin n)
    (f : Fin n → M) : (∑ i : Fin n, (Pi.single j (1 : ℤ) : Fin n → ℤ) i • f i) = f j := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

private lemma fin_pi_eq_sum_single {n : ℕ} (x : Fin n → ℤ) :
    x = ∑ i : Fin n, x i • (Pi.single i (1 : ℤ) : Fin n → ℤ) := by
  ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-- Additive isomorphism `FreeAbelianGroup (Fin n) ≃+ (Fin n → ℤ)`. -/
def freeAbelianFinEquiv (n : ℕ) : FreeAbelianGroup (Fin n) ≃+ (Fin n → ℤ) where
  toFun := FreeAbelianGroup.lift fun i ↦ (Pi.single i (1 : ℤ) : Fin n → ℤ)
  invFun v := ∑ i : Fin n, v i • FreeAbelianGroup.of i
  left_inv z := by
    induction z using FreeAbelianGroup.induction_on with
    | zero => simp
    | of i => rw [FreeAbelianGroup.lift_apply_of]; exact sum_single_zsmul i FreeAbelianGroup.of
    | neg _ ih => simp only [map_neg, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, ih]
    | add _ _ ihx ihy =>
      simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib, ihx, ihy]
  right_inv v := by
    dsimp only; simp only [map_sum, map_zsmul, FreeAbelianGroup.lift_apply_of]
    exact (fin_pi_eq_sum_single v).symm
  map_add' := map_add _

@[simp, grind =] theorem freeAbelianFinEquiv_of (n : ℕ) (i : Fin n) :
    freeAbelianFinEquiv n (FreeAbelianGroup.of i) = (Pi.single i (1 : ℤ) : Fin n → ℤ) :=
  FreeAbelianGroup.lift_apply_of (fun k : Fin n ↦ (Pi.single k (1 : ℤ) : Fin n → ℤ)) i

private def freeFinShiftAux (n : ℕ) [NeZero n] {A : Type*} [AddCommGroup A] (c : A)
    (s : Fin n → Shift c) : Shift (Pi.single 0 (1 : ℤ) : Fin n → ℤ) →ₑ Shift c :=
  let lin : (Fin n → ℤ) →+ A :=
    { toFun x :=
        ∑ i : Fin n, x i • (if i = 0 then c - (3 : ℕ) • (s 0).val else (s i).val - (s 0).val)
      map_zero' := by simp
      map_add' x y := by simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib] }
  have hcompat : (3 : ℕ) • (s 0).val + lin (Pi.single 0 (1 : ℤ) : Fin n → ℤ) = c := by
    have hsum : lin (Pi.single 0 (1 : ℤ) : Fin n → ℤ) = c - (3 : ℕ) • (s 0).val :=
      (sum_single_zsmul (0 : Fin n)
        (fun i ↦ if i = 0 then c - (3 : ℕ) • (s 0).val else (s i).val - (s 0).val)).trans
        (by simp)
    rw [hsum]; abel
  (Shift.homEquiv (Pi.single 0 (1 : ℤ) : Fin n → ℤ) c).symm ⟨((s 0).val, lin), hcompat⟩

private lemma freeFinShiftAux_zero (n : ℕ) [NeZero n] {A : Type*} [AddCommGroup A] (c : A)
    (s : Fin n → Shift c) : freeFinShiftAux n c s ⟨0⟩ = s 0 := by
  apply Shift.ext; change (s 0).val + ∑ i : Fin n, (0 : ℤ) • _ = (s 0).val; simp
private lemma freeFinShiftAux_single (n : ℕ) [NeZero n] {A : Type*} [AddCommGroup A] (c : A)
    (s : Fin n → Shift c) {j : Fin n} (hj : j ≠ 0) :
    freeFinShiftAux n c s ⟨(Pi.single j (1 : ℤ) : Fin n → ℤ)⟩ = s j := by
  apply Shift.ext
  change (s 0).val + ∑ i : Fin n, (Pi.single j (1 : ℤ) : Fin n → ℤ) i • _ = (s j).val
  rw [sum_single_zsmul j, ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]; abel
private lemma freeFinShiftAux_eq_of_shift (n : ℕ) [NeZero n] {A : Type*} [AddCommGroup A] (c : A)
    (φ : Shift (Pi.single 0 (1 : ℤ) : Fin n → ℤ) →ₑ Shift c) :
    freeFinShiftAux n c (fun i ↦ if i = 0 then φ ⟨0⟩ else φ ⟨Pi.single i 1⟩) = φ := by
  ext ⟨x⟩
  let s : Fin n → Shift c := fun i ↦ if i = 0 then φ ⟨0⟩ else φ ⟨Pi.single i 1⟩
  have hs0 : s 0 = φ ⟨0⟩ := by simp [s]
  let f₁ : (Fin n → ℤ) →+ A :=
    AddMonoidHom.mk' (fun u ↦ (φ ⟨u⟩).val - (φ ⟨0⟩).val) (Shift.hom_linear_add φ)
  have hlin : ∑ i : Fin n,
      x i • (if i = 0 then c - (3 : ℕ) • (s 0).val else (s i).val - (s 0).val) = f₁ x := by
    conv_rhs => rw [fin_pi_eq_sum_single x, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul]; split_ifs with hi
    · subst hi; rw [show f₁ (Pi.single 0 (1 : ℤ) : Fin n → ℤ) = c - (3 : ℕ) • (s 0).val by
        rw [hs0]; exact eq_sub_of_add_eq' (Shift.hom_compat φ)]
    · rw [show f₁ (Pi.single i (1 : ℤ) : Fin n → ℤ) = (s i).val - (s 0).val by
        simp only [f₁, AddMonoidHom.mk'_apply, s, hi, hs0, ite_false]]
  change (s 0).val + ∑ i : Fin n,
    x i • (if i = 0 then c - (3 : ℕ) • (s 0).val else (s i).val - (s 0).val) = (φ ⟨x⟩).val
  rw [hlin, hs0]; change (φ ⟨0⟩).val + ((φ ⟨x⟩).val - (φ ⟨0⟩).val) = (φ ⟨x⟩).val; abel

/-- **Section 8.1.1, Theorem (L506–508)**: For any `n ≥ 1` and elliptic group `S`,
`(Shift (Pi.single 0 1 : Fin n → ℤ) →ₑ S) ≃ₑ (Fin n → S)` via evaluation at
`0, e₂, ..., eₙ`. -/
def Shift.freeFinEquiv (n : ℕ) [NeZero n] (S : Type*) [EllipticGroup S] :
    (Shift (Pi.single 0 (1 : ℤ) : Fin n → ℤ) →ₑ S) ≃ₑ (Fin n → S) where
  toFun f i := if i = 0 then f ⟨0⟩ else f ⟨Pi.single i 1⟩
  invFun s :=
    let e := equivShiftAssocAdd (s 0)
    e.symm.toHom.comp (freeFinShiftAux n (⟨s 0 ⋆ s 0⟩ : AssocAdd S (s 0)) fun i ↦ e (s i))
  left_inv φ := by
    let s : Fin n → S := fun i ↦ if i = 0 then φ ⟨0⟩ else φ ⟨Pi.single i 1⟩
    let e := equivShiftAssocAdd (s 0)
    ext ⟨x⟩; apply e.injective
    change e (e.symm _) = e (φ ⟨x⟩); rw [e.apply_symm_apply]
    have hfun : (fun i : Fin n ↦ e (s i)) = fun i : Fin n ↦
        if i = 0 then (e.toHom.comp φ) ⟨0⟩ else (e.toHom.comp φ) ⟨Pi.single i 1⟩ :=
      funext fun i ↦ apply_ite e _ _ _
    rw [hfun, freeFinShiftAux_eq_of_shift]; rfl
  right_inv s := by
    funext i; dsimp only [Hom.comp_apply, Equiv.coe_toHom]
    by_cases hi : i = 0
    · subst hi; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), freeFinShiftAux_zero,
        Equiv.symm_apply_apply]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), freeFinShiftAux_single n _ _ hi,
        Equiv.symm_apply_apply]
  map_op' _ _ := by funext i; simp only [Hom.op_apply, Pi.op_apply]; split_ifs <;> rfl

@[simp, grind =] theorem Shift.freeFinEquiv_apply (n : ℕ) [NeZero n] (S : Type*)
    [EllipticGroup S] (f : Shift (Pi.single 0 (1 : ℤ) : Fin n → ℤ) →ₑ S) (i : Fin n) :
    Shift.freeFinEquiv n S f i = if i = 0 then f ⟨0⟩ else f ⟨Pi.single i 1⟩ := by rfl

/-- **Section 8.1.1, Theorem (L507)**: For `S = Shift a`,
`(Shift e₁ →ₑ Shift a) ≃ₑ Shift (fun _ : Fin n ↦ a)`. -/
def Shift.freeFinShiftEquiv (n : ℕ) [NeZero n] {A : Type*} [AddCommGroup A] (a : A) :
    (Shift (Pi.single 0 (1 : ℤ) : Fin n → ℤ) →ₑ Shift a) ≃ₑ Shift (fun _ : Fin n ↦ a) :=
  (Shift.freeFinEquiv n (Shift a)).trans (Shift.piEquiv (fun _ : Fin n ↦ a))

/-- Explicit isomorphism `FreeEllipticGroup (Fin n) ≃ₑ Shift (Pi.single 0 (1 : ℤ) : Fin n → ℤ)`
for `n ≥ 1`. -/
noncomputable def freeEllipticFinEquiv (n : ℕ) [NeZero n] :
    FreeEllipticGroup (Fin n) ≃ₑ Shift (Pi.single 0 (1 : ℤ) : Fin n → ℤ) :=
  ((FreeEllipticGroup.equivShiftFreeAbelian (0 : Fin n)).trans
    (Shift.equivOfAddEquiv (freeAbelianFinEquiv n) (FreeAbelianGroup.of 0))).trans
    (Shift.equivOfEq (freeAbelianFinEquiv_of n 0))

@[simp, grind =] theorem freeEllipticFinEquiv_of_zero (n : ℕ) [NeZero n] :
    freeEllipticFinEquiv n (FreeEllipticGroup.of 0) = ⟨0⟩ := by
  apply Shift.ext; simp [freeEllipticFinEquiv]
@[simp, grind =] theorem freeEllipticFinEquiv_of_ne (n : ℕ) [NeZero n] {i : Fin n} (hi : i ≠ 0) :
    freeEllipticFinEquiv n (FreeEllipticGroup.of i) = ⟨(Pi.single i (1 : ℤ) : Fin n → ℤ)⟩ := by
  apply Shift.ext; simp [freeEllipticFinEquiv, hi]

end FinitelyGeneratedFree

/-! ### Elliptic Subgroups, Closure, and Finitely Generated Elliptic Groups (Section 8.2) -/

section FinitelyGenerated

/-- An **elliptic subgroup** of an elliptic group `S` is a subset closed under `⋆`. -/
@[ext]
structure EllipticSubgroup (S : Type*) [EllipticGroup S] where
  /-- The underlying subset of `S`. -/
  carrier : Set S
  /-- Closure under `⋆`. -/
  op_mem' : ∀ {x y : S}, x ∈ carrier → y ∈ carrier → x ⋆ y ∈ carrier

namespace EllipticSubgroup
instance instSetLike {S : Type*} [EllipticGroup S] : SetLike (EllipticSubgroup S) S where
  coe H := H.carrier
  coe_injective H₁ H₂ _ := by cases H₁; cases H₂; congr
@[simp] theorem mem_mk {S : Type*} [EllipticGroup S] (c : Set S)
    (hc : ∀ {x y : S}, x ∈ c → y ∈ c → x ⋆ y ∈ c) (x : S) :
    x ∈ (⟨c, hc⟩ : EllipticSubgroup S) ↔ x ∈ c := Iff.rfl
theorem op_mem {S : Type*} [EllipticGroup S] (H : EllipticSubgroup S) {x y : S}
    (hx : x ∈ H) (hy : y ∈ H) : x ⋆ y ∈ H := H.op_mem' hx hy
instance instEllipticGroup {S : Type*} [EllipticGroup S] (H : EllipticSubgroup S) :
    EllipticGroup H where
  op x y := ⟨x.1 ⋆ y.1, H.op_mem x.2 y.2⟩
  op_comm x y := Subtype.ext (op_comm x.1 y.1)
  op_op_left x y := Subtype.ext (op_op_left x.1 y.1)
  op_entropic a b c d := Subtype.ext (op_entropic a.1 b.1 c.1 d.1)
@[simp, grind =] theorem coe_op {S : Type*} [EllipticGroup S] (H : EllipticSubgroup S)
    (x y : H) : ((x ⋆ y : H) : S) = (x : S) ⋆ (y : S) := by rfl
/-- Canonical inclusion morphism `H →ₑ S` of an elliptic subgroup. -/
def subtype {S : Type*} [EllipticGroup S] (H : EllipticSubgroup S) : H →ₑ S where
  toFun := Subtype.val
  map_op' _ _ := rfl
@[simp, grind =] theorem subtype_apply {S : Type*} [EllipticGroup S] (H : EllipticSubgroup S)
    (x : H) : H.subtype x = x.1 := by rfl
end EllipticSubgroup

/-- Inductive membership predicate for the elliptic subgroup generated by `X ⊆ S`. -/
inductive ClosureMem {S : Type*} [EllipticGroup S] (X : Set S) : S → Prop
  | mem {x : S} : x ∈ X → ClosureMem X x
  | op {x y : S} : ClosureMem X x → ClosureMem X y → ClosureMem X (x ⋆ y)

/-- The smallest `⋆`-closed subset of `S` containing `X`. -/
def closure {S : Type*} [EllipticGroup S] (X : Set S) : Set S := { x : S | ClosureMem X x }
theorem subset_closure {S : Type*} [EllipticGroup S] (X : Set S) : X ⊆ closure X :=
  fun _ hx ↦ ClosureMem.mem hx
theorem op_mem_closure {S : Type*} [EllipticGroup S] {X : Set S} {x y : S}
    (hx : x ∈ closure X) (hy : y ∈ closure X) : x ⋆ y ∈ closure X := ClosureMem.op hx hy
theorem closure_minimal {S : Type*} [EllipticGroup S] {X : Set S} (H : EllipticSubgroup S)
    (hX : X ⊆ H) : closure X ⊆ H := fun _ hx ↦ by
  induction hx with | mem h => exact hX h | op _ _ ih₁ ih₂ => exact H.op_mem ih₁ ih₂
/-- The elliptic subgroup generated by `X ⊆ S`. -/
def subgroupClosure {S : Type*} [EllipticGroup S] (X : Set S) : EllipticSubgroup S where
  carrier := closure X
  op_mem' := op_mem_closure
@[simp] theorem coe_subgroupClosure {S : Type*} [EllipticGroup S] (X : Set S) :
    (subgroupClosure X : Set S) = closure X := by rfl
theorem closure_eq_sInter {S : Type*} [EllipticGroup S] (X : Set S) :
    closure X = ⋂₀ { T : Set S | X ⊆ T ∧ ∀ x ∈ T, ∀ y ∈ T, x ⋆ y ∈ T } := by
  ext x; exact ⟨fun hx T ⟨hXT, hTop⟩ ↦ closure_minimal ⟨T, fun ha hb ↦ hTop _ ha _ hb⟩ hXT hx,
    fun hx ↦ hx (closure X) ⟨subset_closure X, fun _ ha _ hb ↦ op_mem_closure ha hb⟩⟩
/-- The elliptic closure of `Set.range f` equals the range of `FreeEllipticGroup.lift f`. -/
theorem closure_eq_range_lift {X : Type u} {S : Type v} [EllipticGroup S] (f : X → S) :
    closure (Set.range f) = Set.range (FreeEllipticGroup.lift f) := by
  apply Set.Subset.antisymm
  · refine closure_minimal ⟨Set.range (FreeEllipticGroup.lift f), ?_⟩ ?_
    · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a ⋆ b, (FreeEllipticGroup.lift f).map_op a b⟩
    · rintro _ ⟨x, rfl⟩; exact ⟨FreeEllipticGroup.of x, FreeEllipticGroup.lift_of f x⟩
  · rintro _ ⟨z, rfl⟩
    let g : FreeEllipticGroup X →ₑ subgroupClosure (Set.range f) :=
      FreeEllipticGroup.lift fun x ↦ ⟨f x, subset_closure _ ⟨x, rfl⟩⟩
    rw [← show (subgroupClosure (Set.range f)).subtype.comp g = FreeEllipticGroup.lift f from
      FreeEllipticGroup.hom_ext fun x ↦ by simp [g]]
    exact (g z).2

/-- **Section 8.2 (L545)**: An elliptic group `S` is **finitely generated** if it equals the
closure of a finite subset. -/
def FG (S : Type*) [EllipticGroup S] : Prop := ∃ X : Finset S, closure (X : Set S) = Set.univ
theorem fg_iff (S : Type*) [EllipticGroup S] :
    FG S ↔ ∃ X : Finset S, closure (X : Set S) = Set.univ := Iff.rfl
theorem fg_of_surjective {S T : Type*} [EllipticGroup S] [EllipticGroup T]
    (hS : FG S) (φ : S →ₑ T) (hφ : Function.Surjective φ) : FG T := by
  obtain ⟨X, hX⟩ := hS
  classical
  refine ⟨X.image φ, Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hφ y
  have hx : x ∈ closure (X : Set S) := hX ▸ Set.mem_univ x
  induction hx with
  | mem ha => exact subset_closure _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem φ ha))
  | op _ _ ih₁ ih₂ => rw [φ.map_op]; exact op_mem_closure ih₁ ih₂

/-- **Section 8.2 (L545)**: `S` is finitely generated iff there is a surjective morphism
`FreeEllipticGroup (Fin n) →ₑ S` for some `n : ℕ`. -/
theorem fg_iff_exists_surjective_freeEllipticFin (S : Type*) [EllipticGroup S] :
    FG S ↔ ∃ (n : ℕ) (φ : FreeEllipticGroup (Fin n) →ₑ S), Function.Surjective φ := by
  constructor
  · rintro ⟨X, hX⟩; let e : Fin X.card ≃ X := X.equivFin.symm
    refine ⟨X.card, FreeEllipticGroup.lift (fun i ↦ (e i).1), ?_⟩
    rw [← Set.range_eq_univ, ← closure_eq_range_lift,
      show Set.range (fun i : Fin X.card ↦ (e i).1) = (X : Set S) from
        Set.ext fun s ↦ ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hs ↦ ⟨e.symm ⟨s, hs⟩, by simp⟩⟩, hX]
  · rintro ⟨n, φ, hφ⟩
    classical
    refine ⟨Finset.univ.image (fun i : Fin n ↦ φ (FreeEllipticGroup.of i)), ?_⟩
    rw [show (Finset.univ.image (fun i : Fin n ↦ φ (FreeEllipticGroup.of i)) : Set S) =
        Set.range (fun i : Fin n ↦ φ (FreeEllipticGroup.of i)) from by ext s; simp,
      closure_eq_range_lift, FreeEllipticGroup.lift_comp_of, Set.range_eq_univ]
    exact hφ

/-- **Section 8.2 (L545)**: `S` is finitely generated iff either `S` is empty or `S` is a
surjective image of `Shift (Pi.single 0 1 : Fin n → ℤ)` for some `n ≥ 1`. -/
theorem fg_iff_exists_surjective_shift (S : Type*) [EllipticGroup S] :
    FG S ↔ IsEmpty S ∨
      ∃ (n : ℕ) (_ : NeZero n) (φ : Shift (Pi.single 0 (1 : ℤ) : Fin n → ℤ) →ₑ S),
        Function.Surjective φ := by
  rw [fg_iff_exists_surjective_freeEllipticFin]; constructor
  · rintro ⟨_ | m, φ, hφ⟩
    · exact Or.inl ⟨fun s ↦
        let ⟨z, _⟩ := hφ s; (FreeEllipticGroup.isEmpty_of_isEmpty (X := Fin 0)).false z⟩
    · exact Or.inr ⟨m + 1, inferInstance, φ.comp (freeEllipticFinEquiv (m + 1)).symm.toHom,
        hφ.comp (freeEllipticFinEquiv (m + 1)).symm.surjective⟩
  · rintro (hS | ⟨n, _, φ, hφ⟩)
    · exact ⟨0, ⟨fun z ↦ (FreeEllipticGroup.isEmpty_of_isEmpty.false z).elim,
        fun z ↦ (FreeEllipticGroup.isEmpty_of_isEmpty.false z).elim⟩, fun s ↦ (hS.false s).elim⟩
    · exact ⟨n, φ.comp (freeEllipticFinEquiv n).toHom,
        hφ.comp (freeEllipticFinEquiv n).surjective⟩

private lemma addGroup_fg_pi_int (n : ℕ) : AddGroup.FG (Fin n → ℤ) := by
  rw [AddGroup.fg_iff]
  refine ⟨Set.range (fun i : Fin n ↦ (Pi.single i (1 : ℤ) : Fin n → ℤ)), ?_, Set.finite_range _⟩
  rw [eq_top_iff]; intro v _; rw [fin_pi_eq_sum_single v]
  exact sum_mem fun i _ ↦ zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) (v i)

/-- **Section 8.2, Lemma (i) (L547)**: If `S` is nonempty and finitely generated as an elliptic
group, then `(S, +_c)` is a finitely generated abelian group for every `c : S`. -/
theorem addGroup_fg_assocAdd_of_fg {S : Type*} [EllipticGroup S] [Nonempty S]
    (hfg : FG S) (c : S) : AddGroup.FG (AssocAdd S c) := by
  rcases (fg_iff_exists_surjective_shift S).mp hfg with hEmpty | ⟨n, _, φ, hφ⟩
  · exact (not_isEmpty_of_nonempty S hEmpty).elim
  · have _ : AddGroup.FG (Fin n → ℤ) := addGroup_fg_pi_int n
    have hfg0 : AddGroup.FG (AssocAdd (Shift (Pi.single 0 (1 : ℤ) : Fin n → ℤ)) ⟨0⟩) :=
      AddGroup.fg_of_surjective
        (f := (Shift.assocAddEquiv (Pi.single 0 (1 : ℤ) : Fin n → ℤ) 0).toAddMonoidHom)
        (Shift.assocAddEquiv (Pi.single 0 (1 : ℤ) : Fin n → ℤ) 0).surjective
    have hfg_c0 : AddGroup.FG (AssocAdd S (φ ⟨0⟩)) :=
      @AddGroup.fg_of_surjective _ _ _ _ hfg0 (φ.toAddMonoidHom ⟨0⟩)
        fun y ↦ let ⟨x, hx⟩ := hφ y.val; ⟨⟨x⟩, AssocAdd.ext hx⟩
    exact @AddGroup.fg_of_surjective _ _ _ _ hfg_c0 (assocAddEquiv (φ ⟨0⟩) c)
      (assocAddEquiv (φ ⟨0⟩) c).surjective

/-- **Section 8.2, Lemma (ii) (L549)**: If `A` is a finitely generated abelian group, then
`Shift c` is a finitely generated elliptic group for every `c : A`. -/
theorem Shift.fg_of_addGroup_fg {A : Type*} [AddCommGroup A] (hA : AddGroup.FG A) (c : A) :
    FG (Shift c) := by
  rw [AddGroup.fg_iff] at hA; obtain ⟨S, hS, hSfin⟩ := hA
  classical
  let Sfin : Finset A := hSfin.toFinset; let e : Fin Sfin.card ≃ Sfin := Sfin.equivFin.symm
  let φ : Shift (Pi.single 0 (1 : ℤ) : Fin (Sfin.card + 1) → ℤ) →ₑ Shift c :=
    (Shift.freeFinEquiv (Sfin.card + 1) (Shift c)).symm (Fin.cases ⟨0⟩ fun i ↦ ⟨(e i).1⟩)
  have hφ_eval (i : Fin (Sfin.card + 1)) :
      (if i = 0 then φ ⟨0⟩ else φ ⟨Pi.single i 1⟩) = Fin.cases ⟨0⟩ (fun k ↦ ⟨(e k).1⟩) i :=
    congrFun ((Shift.freeFinEquiv (Sfin.card + 1) (Shift c)).apply_symm_apply _) i
  have hφ0 : φ ⟨0⟩ = ⟨0⟩ := by simpa using hφ_eval 0
  have hφ_succ (i : Fin Sfin.card) : φ ⟨Pi.single i.succ 1⟩ = ⟨(e i).1⟩ := by
    simpa [Fin.succ_ne_zero i] using hφ_eval i.succ
  let ψ : (Fin (Sfin.card + 1) → ℤ) →+ A :=
    { toFun x := (φ ⟨x⟩).val
      map_zero' := by simp [hφ0]
      map_add' x y := by simpa [congrArg Shift.val hφ0] using Shift.hom_linear_add φ x y }
  have hψ_range : ψ.range = ⊤ := by
    rw [eq_top_iff, ← hS, AddSubgroup.closure_le, ← hSfin.coe_toFinset]
    intro x hx; refine ⟨Pi.single (e.symm ⟨x, hx⟩).succ 1, ?_⟩
    change (φ ⟨Pi.single (e.symm ⟨x, hx⟩).succ 1⟩).val = x; rw [hφ_succ]; simp
  exact (fg_iff_exists_surjective_shift (Shift c)).mpr (Or.inr ⟨Sfin.card + 1, inferInstance, φ,
    fun ⟨y⟩ ↦ let ⟨x, hx⟩ := show y ∈ ψ.range from hψ_range ▸ trivial; ⟨⟨x⟩, Shift.ext hx⟩⟩)

/-- A nonempty elliptic group `S` is finitely generated iff `(S, +_c)` is a finitely generated
abelian group. -/
theorem fg_iff_addGroup_fg {S : Type*} [EllipticGroup S] [Nonempty S] (c : S) :
    FG S ↔ AddGroup.FG (AssocAdd S c) :=
  ⟨fun h ↦ addGroup_fg_assocAdd_of_fg h c, fun hA ↦
    fg_of_surjective (Shift.fg_of_addGroup_fg hA _) (equivShiftAssocAdd c).symm.toHom
      (equivShiftAssocAdd c).symm.surjective⟩

end FinitelyGenerated

/-! ### The `_0 ℤ` Partition Example (Section 8.3) -/

section FunnyExample

/-- Residue-class elliptic subgroup `r + mℤ` inside `Shift (0 : ℤ)` whenever `m ∣ 3 * r`. -/
def shiftZeroModSubgroup (m r : ℤ) (hmr : m ∣ 3 * r) : EllipticSubgroup (Shift (0 : ℤ)) where
  carrier := { x : Shift (0 : ℤ) | ∃ k : ℤ, x.val = m * k + r }
  op_mem' := by
    rintro x y ⟨k₁, hx⟩ ⟨k₂, hy⟩; obtain ⟨q, hq⟩ := hmr
    exact ⟨-k₁ - k₂ - q, by change 0 - x.val - y.val = m * (-k₁ - k₂ - q) + r; linarith⟩
@[simp, grind =] theorem mem_shiftZeroModSubgroup (m r : ℤ) (hmr : m ∣ 3 * r)
    (x : Shift (0 : ℤ)) : x ∈ shiftZeroModSubgroup m r hmr ↔ ∃ k : ℤ, x.val = m * k + r := Iff.rfl

/-- The elliptic subgroup `3ℤ` of `Shift (0 : ℤ)`. -/
def mod3ZeroSubgroup : EllipticSubgroup (Shift (0 : ℤ)) := shiftZeroModSubgroup 3 0 ⟨0, rfl⟩
/-- The elliptic subgroup `1 + 3ℤ` of `Shift (0 : ℤ)`. -/
def mod3OneSubgroup : EllipticSubgroup (Shift (0 : ℤ)) := shiftZeroModSubgroup 3 1 ⟨1, rfl⟩
/-- The elliptic subgroup `2 + 3ℤ` of `Shift (0 : ℤ)`. -/
def mod3TwoSubgroup : EllipticSubgroup (Shift (0 : ℤ)) := shiftZeroModSubgroup 3 2 ⟨2, rfl⟩
/-- The elliptic subgroup `9ℤ` of `Shift (0 : ℤ)`. -/
def mod9ZeroSubgroup : EllipticSubgroup (Shift (0 : ℤ)) := shiftZeroModSubgroup 9 0 ⟨0, rfl⟩
/-- The elliptic subgroup `3 + 9ℤ` of `Shift (0 : ℤ)`. -/
def mod9ThreeSubgroup : EllipticSubgroup (Shift (0 : ℤ)) := shiftZeroModSubgroup 9 3 ⟨1, rfl⟩
/-- The elliptic subgroup `6 + 9ℤ` of `Shift (0 : ℤ)`. -/
def mod9SixSubgroup : EllipticSubgroup (Shift (0 : ℤ)) := shiftZeroModSubgroup 9 6 ⟨2, rfl⟩

private lemma shiftZeroMod_disjoint {m₁ r₁ m₂ r₂ : ℤ} (hm₁ : m₁ ∣ 3 * r₁) (hm₂ : m₂ ∣ 3 * r₂)
    (h : ∀ k₁ k₂ : ℤ, m₁ * k₁ + r₁ ≠ m₂ * k₂ + r₂) :
    Disjoint (shiftZeroModSubgroup m₁ r₁ hm₁ : Set (Shift (0 : ℤ)))
      (shiftZeroModSubgroup m₂ r₂ hm₂) := by
  rw [Set.disjoint_left]; rintro x ⟨k₁, h₁⟩ ⟨k₂, h₂⟩; exact h k₁ k₂ (h₁.symm.trans h₂)
/-- **Section 8.3 (L561)**: Pairwise disjointness of `3ℤ`, `1 + 3ℤ`, and `2 + 3ℤ`. -/
theorem mod3_pairwise_disjoint :
    Pairwise (Function.onFun Disjoint
      ![(mod3ZeroSubgroup : Set (Shift (0 : ℤ))), mod3OneSubgroup, mod3TwoSubgroup]) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
    (dsimp only [Function.onFun, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
     exact shiftZeroMod_disjoint _ _ (by intros; omega))
/-- **Section 8.3 (L561)**: Partition `_0 ℤ = 3ℤ ⊔ (1 + 3ℤ) ⊔ (2 + 3ℤ)`. -/
theorem mod3_union_eq_univ :
    (mod3ZeroSubgroup : Set (Shift (0 : ℤ))) ∪ mod3OneSubgroup ∪ mod3TwoSubgroup = Set.univ := by
  rw [Set.eq_univ_iff_forall]; rintro ⟨n⟩; by_cases h0 : n % 3 = 0
  · exact Or.inl (Or.inl ⟨n / 3, by change n = 3 * (n / 3) + 0; omega⟩)
  · by_cases h1 : n % 3 = 1
    · exact Or.inl (Or.inr ⟨n / 3, by change n = 3 * (n / 3) + 1; omega⟩)
    · exact Or.inr ⟨n / 3, by change n = 3 * (n / 3) + 2; omega⟩
theorem mod3Zero_eq_mod9_union :
    (mod3ZeroSubgroup : Set (Shift (0 : ℤ))) =
      (mod9ZeroSubgroup : Set (Shift (0 : ℤ))) ∪ mod9ThreeSubgroup ∪ mod9SixSubgroup := by
  ext ⟨n⟩; constructor
  · rintro ⟨k, hk⟩; change n = 3 * k + 0 at hk; by_cases h0 : k % 3 = 0
    · exact Or.inl (Or.inl ⟨k / 3, by change n = 9 * (k / 3) + 0; omega⟩)
    · by_cases h1 : k % 3 = 1
      · exact Or.inl (Or.inr ⟨k / 3, by change n = 9 * (k / 3) + 3; omega⟩)
      · exact Or.inr ⟨k / 3, by change n = 9 * (k / 3) + 6; omega⟩
  · rintro ((⟨k, hk⟩ | ⟨k, hk⟩) | ⟨k, hk⟩)
    · exact ⟨3 * k, by change n = 3 * (3 * k) + 0; change n = 9 * k + 0 at hk; omega⟩
    · exact ⟨3 * k + 1, by change n = 3 * (3 * k + 1) + 0; change n = 9 * k + 3 at hk; omega⟩
    · exact ⟨3 * k + 2, by change n = 3 * (3 * k + 2) + 0; change n = 9 * k + 6 at hk; omega⟩
/-- **Section 8.3 (L568)**: Refined 5-part partition
`_0 ℤ = (1 + 3ℤ) ⊔ 9ℤ ⊔ (3 + 9ℤ) ⊔ (6 + 9ℤ) ⊔ (2 + 3ℤ)`. -/
theorem mod5_union_eq_univ :
    (mod3OneSubgroup : Set (Shift (0 : ℤ))) ∪ mod9ZeroSubgroup ∪ mod9ThreeSubgroup ∪
      mod9SixSubgroup ∪ mod3TwoSubgroup = Set.univ := by
  have h := mod3_union_eq_univ; rw [mod3Zero_eq_mod9_union] at h
  ext x; have hx := congrArg (fun S : Set (Shift (0 : ℤ)) ↦ x ∈ S) h
  simp only [Set.mem_union, Set.mem_univ, iff_true] at hx ⊢; tauto
/-- **Section 8.3 (L568)**: Pairwise disjointness of the 5-part partition of `_0 ℤ`. -/
theorem mod5_pairwise_disjoint :
    Pairwise (Function.onFun Disjoint
      ![(mod3OneSubgroup : Set (Shift (0 : ℤ))), mod9ZeroSubgroup, mod9ThreeSubgroup,
        mod9SixSubgroup, mod3TwoSubgroup]) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
    (dsimp only [Function.onFun, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
     exact shiftZeroMod_disjoint _ _ (by intros; omega))

private def modSubgroupEquiv (a m r s b : ℤ) (hmr : m ∣ 3 * r) (hs : s = m ∨ s = -m)
    (hm0 : m ≠ 0) (hb : ∃ c : ℤ, b = r + m * c) (ha : s * a + 3 * b = 0) :
    Shift a ≃ₑ shiftZeroModSubgroup m r hmr where
  toFun x := ⟨⟨s * x.val + b⟩, by
    obtain ⟨c, rfl⟩ := hb; rcases hs with hsm | hsm <;>
      [exact ⟨x.val + c, by rw [hsm]; ring⟩; exact ⟨-x.val + c, by rw [hsm]; ring⟩]⟩
  invFun y := ⟨(y.1.val - b) / s⟩
  left_inv x := Shift.ext <| by
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> simp [hm0]
    dsimp only; rw [add_sub_cancel_right, Int.mul_ediv_cancel_left _ hs0]
  right_inv y := Subtype.ext <| Shift.ext <| by
    obtain ⟨k, hk⟩ := y.2; obtain ⟨c, rfl⟩ := hb; change y.1.val = m * k + r at hk
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> simp [hm0]
    obtain ⟨t, ht⟩ : ∃ t : ℤ, y.1.val - (r + m * c) = s * t := by
      rcases hs with rfl | rfl <;> [exact ⟨k - c, by linarith⟩; exact ⟨c - k, by linarith⟩]
    change s * ((y.1.val - (r + m * c)) / s) + (r + m * c) = y.1.val
    rw [ht, Int.mul_ediv_cancel_left _ hs0]; linarith
  map_op' x y := Subtype.ext <| Shift.ext <| by
    change s * (a - x.val - y.val) + b = 0 - (s * x.val + b) - (s * y.val + b); linarith

/-- **Section 8.3 (L567)**: Isomorphism `Shift (0 : ℤ) ≃ₑ 3ℤ` given by `x ↦ 3x`. -/
def mod3ZeroEquiv : Shift (0 : ℤ) ≃ₑ mod3ZeroSubgroup :=
  modSubgroupEquiv 0 3 0 3 0 ⟨0, rfl⟩ (Or.inl rfl) (by decide) ⟨0, rfl⟩ rfl
/-- **Section 8.3 (L565, repaired sign)**: Isomorphism `Shift (1 : ℤ) ≃ₑ 1 + 3ℤ`
given by `x ↦ 1 - 3x`. -/
def mod3OneEquiv : Shift (1 : ℤ) ≃ₑ mod3OneSubgroup :=
  modSubgroupEquiv 1 3 1 (-3) 1 ⟨1, rfl⟩ (Or.inr rfl) (by decide) ⟨0, rfl⟩ rfl
/-- **Section 8.3 (L565–567)**: Isomorphism `Shift (1 : ℤ) ≃ₑ 2 + 3ℤ` given by `x ↦ 3x - 1`. -/
def mod3TwoEquiv : Shift (1 : ℤ) ≃ₑ mod3TwoSubgroup :=
  modSubgroupEquiv 1 3 2 3 (-1) ⟨2, rfl⟩ (Or.inl rfl) (by decide) ⟨-1, rfl⟩ rfl
/-- **Section 8.3 (L567–569)**: Isomorphism `Shift (0 : ℤ) ≃ₑ 9ℤ` given by `x ↦ 9x`. -/
def mod9ZeroEquiv : Shift (0 : ℤ) ≃ₑ mod9ZeroSubgroup :=
  modSubgroupEquiv 0 9 0 9 0 ⟨0, rfl⟩ (Or.inl rfl) (by decide) ⟨0, rfl⟩ rfl
/-- **Section 8.3 (L568–569)**: Isomorphism `Shift (1 : ℤ) ≃ₑ 3 + 9ℤ` given by `x ↦ 3 - 9x`. -/
def mod9ThreeEquiv : Shift (1 : ℤ) ≃ₑ mod9ThreeSubgroup :=
  modSubgroupEquiv 1 9 3 (-9) 3 ⟨1, rfl⟩ (Or.inr rfl) (by decide) ⟨0, rfl⟩ rfl
/-- **Section 8.3 (L568–569)**: Isomorphism `Shift (1 : ℤ) ≃ₑ 6 + 9ℤ` given by `x ↦ 9x - 3`. -/
def mod9SixEquiv : Shift (1 : ℤ) ≃ₑ mod9SixSubgroup :=
  modSubgroupEquiv 1 9 6 9 (-3) ⟨2, rfl⟩ (Or.inl rfl) (by decide) ⟨-1, rfl⟩ rfl
@[simp] theorem mod3ZeroEquiv_apply (x : Shift (0 : ℤ)) :
    (mod3ZeroEquiv x).1.val = 3 * x.val := by change 3 * x.val + 0 = 3 * x.val; ring
@[simp] theorem mod3OneEquiv_apply (x : Shift (1 : ℤ)) :
    (mod3OneEquiv x).1.val = 1 - 3 * x.val := by change (-3) * x.val + 1 = 1 - 3 * x.val; ring
@[simp] theorem mod3TwoEquiv_apply (x : Shift (1 : ℤ)) :
    (mod3TwoEquiv x).1.val = 3 * x.val - 1 := by rfl
@[simp] theorem mod9ZeroEquiv_apply (x : Shift (0 : ℤ)) :
    (mod9ZeroEquiv x).1.val = 9 * x.val := by change 9 * x.val + 0 = 9 * x.val; ring
@[simp] theorem mod9ThreeEquiv_apply (x : Shift (1 : ℤ)) :
    (mod9ThreeEquiv x).1.val = 3 - 9 * x.val := by change (-9) * x.val + 3 = 3 - 9 * x.val; ring
@[simp] theorem mod9SixEquiv_apply (x : Shift (1 : ℤ)) :
    (mod9SixEquiv x).1.val = 9 * x.val - 3 := by rfl
/-- **Erratum witness (Section 8.3, L567)**: `f(x) = 3x + 1` is not an elliptic group morphism
`Shift (1 : ℤ) →ₑ Shift (0 : ℤ)` because `f(0 ⋆ 0) = 4 ≠ -2 = f(0) ⋆ f(0)`. -/
theorem not_isHom_three_mul_add_one :
    ¬ ∃ φ : Shift (1 : ℤ) →ₑ Shift (0 : ℤ), ∀ x : Shift (1 : ℤ), φ x = ⟨3 * x.val + 1⟩ := by
  rintro ⟨φ, hφ⟩; have hop := φ.map_op ⟨0⟩ ⟨0⟩; rw [hφ (⟨0⟩ ⋆ ⟨0⟩), hφ ⟨0⟩] at hop
  have hval := congrArg Shift.val hop; dsimp only [Shift.op_ofAdd, Shift.op_val] at hval; omega

end FunnyExample
end EllipticGroup
end Papers.arxiv_2201_05553
