module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilia Pirashvili, "Elliptic groups and rings",
   arXiv:2201.05553 (source dated 2022-01-14), https://arxiv.org/abs/2201.05553. Original paper
   copyright (c) 2022 Ilia Pirashvili, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Data.Int.ModEq
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import «Papers».arxiv_2201_05553.CategoryFlex

import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.Tactic.Abel

/-!
# Coproducts and Automorphism Groups of Elliptic Groups

Formalization of Sections 10 and 11 of Ilia Pirashvili, *Elliptic groups and rings*
(`arXiv:2201.05553`): explicit coproducts in `EllGrpCat` (Section 10, Propositions 1–4) and
automorphism groups of elliptic groups (Section 11, Proposition and Corollaries (i)–(ii)).

## Main declarations

- Helpers: `prodEquiv`, `mulThreeCast`, `castPowAddHom`.
- Section 10, Prop 1–4: `coprodZero{Inl,Inr,Desc,IsColimit}`, `existsUnique_coprodZero`,
  `coprodInt{Inl,Inr,Desc,IsColimit}`, `existsUnique_coprodInt`,
  `coprodULiftInt{Inl,Inr,Desc,IsColimit}`, `existsUnique_coprodULiftInt`,
  `coprodZModPowZero{Inl,Inr,Desc,IsColimit}`, `existsUnique_coprodZModPowZero`,
  `coprodZModPow{Inl,Inr,Desc,IsColimit}`, `existsUnique_coprodZModPow`.
- Section 11: `AutE`, `instGroupAutE`, `threeSMulSubgroup`, `autShiftBeta`, `autShiftAlpha`,
  `autShiftEta`, `autShiftBeta_injective`, `range_autShiftBeta_eq_ker_autShiftAlpha`,
  `range_autShiftAlpha_eq`, `autShiftAction`, `autShiftZeroSection`, `autShiftZeroMulEquiv`,
  `glIntEquivAddAut`, `congSubgroupGL`, `autShiftFreeMulEquiv`.

## Source correspondence

- Section 10, Prop 1–4: `coprodZero*`, `coprodInt*` / `coprodULiftInt*`, `coprodZModPowZero*`,
  `coprodZModPow*`.
- Section 11, Prop & Corollaries (i)–(ii): `AutE`, `threeSMulSubgroup`, `autShiftBeta`,
  `autShiftAlpha`, `autShiftEta`, `autShiftZeroMulEquiv`, `congSubgroupGL`,
  `autShiftFreeMulEquiv`.

## Formalization notes

- Section 10, Proposition 3: the source displays `i([a]_{3^k}) = ([1 - 3a]_{3^{k+1}}, 0)` and
  `h : _0 (ℤ/3^{k+1}ℤ ⊕ A) → E`, omitting `b ∈ B` and `⊕ B`. Both are restored here, and the
  literal `B`-omitting diagram is refuted by `Shift.coprodZModPowZero_literal_no_factor`.
- Section 10, Proposition 4: minor proof typos occur (`i([n]_{3^k}, a) = i([n + 3^k]_{3^k}, a)`
  and `h(1, 0, 0, 0) = u + v + α(a)` for `h(1, 0, 0, a)`); the formalized proofs establish the
  intended equalities.
- Section 11, Corollary (ii): a free elliptic group with `n` generators requires `n ≥ 1`
  (`[NeZero n]`) for the `Shift (Pi.single 0 1)` presentation.
-/

public section

namespace Papers.arxiv_2201_05553

open CategoryTheory CategoryTheory.Limits
open scoped EllipticGroup

universe u

namespace EllipticGroup

namespace Shift

/-! ### Shared Product and Cyclic-Shift Helpers -/

section Helpers

section ProdEquiv
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Isomorphism `_a A × _b B ≃ₑ _{(a, b)} (A × B)`. -/
def prodEquiv (a : A) (b : B) : Shift a × Shift b ≃ₑ Shift (a, b) where
  toFun p := ⟨(p.1.val, p.2.val)⟩; invFun z := (⟨z.val.1⟩, ⟨z.val.2⟩)
  left_inv _ := Prod.ext rfl rfl; right_inv _ := rfl
  map_op' _ _ := Shift.ext (Prod.ext rfl rfl)

@[simp, grind =] theorem prodEquiv_apply (a : A) (b : B) (p : Shift a × Shift b) :
    prodEquiv a b p = ⟨(p.1.val, p.2.val)⟩ := by rfl

@[simp, grind =] theorem prodEquiv_symm_apply (a : A) (b : B) (z : Shift (a, b)) :
    (prodEquiv a b).symm z = (⟨z.val.1⟩, ⟨z.val.2⟩) := by rfl
end ProdEquiv

private def prod3AddHom {X₁ X₂ X₃ C : Type*} [AddCommGroup X₁] [AddCommGroup X₂]
    [AddCommGroup X₃] [AddCommGroup C] (φ₁ : X₁ →+ C) (φ₂ : X₂ →+ C) (φ₃ : X₃ →+ C) :
    X₁ × X₂ × X₃ →+ C where
  toFun z := φ₁ z.1 + φ₂ z.2.1 + φ₃ z.2.2
  map_zero' := by simp
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel

private def prod4AddHom {X₁ X₂ X₃ X₄ C : Type*} [AddCommGroup X₁] [AddCommGroup X₂]
    [AddCommGroup X₃] [AddCommGroup X₄] [AddCommGroup C]
    (φ₁ : X₁ →+ C) (φ₂ : X₂ →+ C) (φ₃ : X₃ →+ C) (φ₄ : X₄ →+ C) :
    X₁ × X₂ × X₃ × X₄ →+ C where
  toFun z := φ₁ z.1 + φ₂ z.2.1 + φ₃ z.2.2.1 + φ₄ z.2.2.2
  map_zero' := by simp
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel

private lemma zmodPowAddHom_apply_one {k : ℕ} {B : Type*} [AddCommGroup B] (c₀ : B)
    (hc₀ : (3 ^ k : ℕ) • c₀ = 0) : zmodPowAddHom c₀ hc₀ 1 = c₀ := by
  rcases k with _ | k
  · have h0 : c₀ = 0 := by simpa using hc₀
    change (1 : ZMod (3 ^ 0)).val • c₀ = c₀; rw [h0, smul_zero]
  · have hv : (1 : ZMod (3 ^ (k + 1))).val = 1 :=
      (ZMod.val_one_eq_one_mod _).trans (Nat.mod_eq_of_lt (one_lt_pow₀ (by decide) k.succ_ne_zero))
    change (1 : ZMod (3 ^ (k + 1))).val • c₀ = c₀; rw [hv, one_smul]

private lemma zmodAddHom_apply_eq (k : ℕ) {C : Type*} [AddCommGroup C]
    (γ : ZMod (3 ^ k) →+ C) (m : ZMod (3 ^ k)) : γ m = m.val • γ 1 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val m, ← nsmul_one m.val, map_nsmul]

private lemma shift_hom_sub_val {A C : Type*} [AddCommGroup A] [AddCommGroup C]
    {a : A} {c : C} (p : Shift a →ₑ Shift c) (x y : A) :
    (p ⟨x - y⟩).val - (p ⟨0⟩).val =
      ((p ⟨x⟩).val - (p ⟨0⟩).val) - ((p ⟨y⟩).val - (p ⟨0⟩).val) :=
  map_sub (Shift.homEquiv a c p).1.2 x y

private lemma shift_hom_nsmul_val {A C : Type*} [AddCommGroup A] [AddCommGroup C]
    {a : A} {c : C} (p : Shift a →ₑ Shift c) (k : ℕ) (x : A) :
    (p ⟨k • x⟩).val - (p ⟨0⟩).val = k • ((p ⟨x⟩).val - (p ⟨0⟩).val) :=
  map_nsmul (Shift.homEquiv a c p).1.2 k x

private lemma shift_hom_zsmul_val {A C : Type*} [AddCommGroup A] [AddCommGroup C]
    {a : A} {c : C} (p : Shift a →ₑ Shift c) (n : ℤ) (x : A) :
    (p ⟨n • x⟩).val - (p ⟨0⟩).val = n • ((p ⟨x⟩).val - (p ⟨0⟩).val) :=
  map_zsmul (Shift.homEquiv a c p).1.2 n x

section ProdShift
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

private def prodShiftHom {a : A} {b : B} {c : C} (f : Shift a × Shift b →ₑ Shift c) :
    A × B →+ C :=
  (Shift.homEquiv (a, b) c (f.comp (prodEquiv a b).symm.toHom)).1.2

private def prodShiftFstHom {a : A} {b : B} {c : C} (f : Shift a × Shift b →ₑ Shift c) : A →+ C :=
  (prodShiftHom f).comp (AddMonoidHom.inl A B)

private def prodShiftSndHom {a : A} {b : B} {c : C} (f : Shift a × Shift b →ₑ Shift c) : B →+ C :=
  (prodShiftHom f).comp (AddMonoidHom.inr A B)

private lemma prodShift_val_eq {a : A} {b : B} {c : C} (f : Shift a × Shift b →ₑ Shift c)
    (x : A) (y : B) :
    (f (⟨x⟩, ⟨y⟩)).val = (f (⟨0⟩, ⟨0⟩)).val + prodShiftFstHom f x + prodShiftSndHom f y := by
  have h : prodShiftHom f (x, y) = prodShiftHom f (x, 0) + prodShiftHom f (0, y) := by
    rw [← map_add]; congr 1; ext <;> simp
  change (f (⟨x⟩, ⟨y⟩)).val - (f (⟨0⟩, ⟨0⟩)).val = prodShiftFstHom f x + prodShiftSndHom f y at h
  calc (f (⟨x⟩, ⟨y⟩)).val
    _ = (f (⟨0⟩, ⟨0⟩)).val + ((f (⟨x⟩, ⟨y⟩)).val - (f (⟨0⟩, ⟨0⟩)).val) := by abel
    _ = (f (⟨0⟩, ⟨0⟩)).val + prodShiftFstHom f x + prodShiftSndHom f y := by rw [h]; abel

private lemma prodShift_fst_one_eq [One A] {c : C}
    (f : Shift (1 : A) × Shift (0 : B) →ₑ Shift c) :
    prodShiftFstHom f 1 = c - 3 • (f (⟨0⟩, ⟨0⟩)).val := by
  have h := Shift.hom_compat (f.comp (prodEquiv (1 : A) (0 : B)).symm.toHom)
  exact eq_sub_of_add_eq' (by simpa [prodShiftFstHom, prodShiftHom] using h)
end ProdShift

private lemma three_pow_nsmul_eq_of_compat {k : ℕ} {A C : Type*} [AddCommGroup A]
    [AddCommGroup C] {c : C} (f : Shift (1 : ZMod (3 ^ k)) × Shift (0 : A) →ₑ Shift c) :
    (3 ^ (k + 1) : ℕ) • (f (⟨0⟩, ⟨0⟩)).val = (3 ^ k : ℕ) • c := by
  have hcompat : 3 • (f (⟨0⟩, ⟨0⟩)).val + prodShiftFstHom f 1 = c := by
    rw [prodShift_fst_one_eq f]; abel
  have h0 : (3 ^ k : ℕ) • prodShiftFstHom f 1 = 0 := by
    rw [← map_nsmul, show (3 ^ k : ℕ) • (1 : ZMod (3 ^ k)) = 0 by simp, map_zero]
  have hmul := congrArg ((3 ^ k : ℕ) • ·) hcompat
  rwa [smul_add, h0, add_zero, ← mul_nsmul', ← pow_succ] at hmul

private lemma shift_prod3_ext {X₁ X₂ X₃ C : Type*} [AddCommGroup X₁] [AddCommGroup X₂]
    [AddCommGroup X₃] [AddCommGroup C] {a : X₁ × X₂ × X₃} {c : C}
    {p q : Shift a →ₑ Shift c} (h0 : (p ⟨0⟩).val = (q ⟨0⟩).val)
    (h1 : ∀ x : X₁, (p ⟨(x, 0, 0)⟩).val - (p ⟨0⟩).val = (q ⟨(x, 0, 0)⟩).val - (q ⟨0⟩).val)
    (h2 : ∀ y : X₂, (p ⟨(0, y, 0)⟩).val - (p ⟨0⟩).val = (q ⟨(0, y, 0)⟩).val - (q ⟨0⟩).val)
    (h3 : ∀ z : X₃, (p ⟨(0, 0, z)⟩).val - (p ⟨0⟩).val = (q ⟨(0, 0, z)⟩).val - (q ⟨0⟩).val) :
    p = q := by
  let p₁ := (Shift.homEquiv a c p).1.2; let q₁ := (Shift.homEquiv a c q).1.2
  apply DFunLike.coe_injective; funext ⟨⟨x, y, z⟩⟩; apply Shift.ext
  rw [show (p ⟨(x, y, z)⟩).val = (p ⟨0⟩).val + p₁ (x, y, z) by simp [p₁],
    show (q ⟨(x, y, z)⟩).val = (q ⟨0⟩).val + q₁ (x, y, z) by simp [q₁],
    show (x, y, z) = (x, (0 : X₂), (0 : X₃)) + (0, y, 0) + (0, 0, z) by ext <;> simp,
    map_add, map_add, map_add, map_add]
  simp only [p₁, q₁, Shift.homEquiv_apply_snd]; rw [h1 x, h2 y, h3 z, h0]

private lemma shift_prod4_ext {X₁ X₂ X₃ X₄ C : Type*} [AddCommGroup X₁] [AddCommGroup X₂]
    [AddCommGroup X₃] [AddCommGroup X₄] [AddCommGroup C] {a : X₁ × X₂ × X₃ × X₄} {c : C}
    {p q : Shift a →ₑ Shift c} (h0 : (p ⟨0⟩).val = (q ⟨0⟩).val)
    (h1 : ∀ x, (p ⟨(x, 0, 0, 0)⟩).val - (p ⟨0⟩).val = (q ⟨(x, 0, 0, 0)⟩).val - (q ⟨0⟩).val)
    (h2 : ∀ y, (p ⟨(0, y, 0, 0)⟩).val - (p ⟨0⟩).val = (q ⟨(0, y, 0, 0)⟩).val - (q ⟨0⟩).val)
    (h3 : ∀ z, (p ⟨(0, 0, z, 0)⟩).val - (p ⟨0⟩).val = (q ⟨(0, 0, z, 0)⟩).val - (q ⟨0⟩).val)
    (h4 : ∀ w, (p ⟨(0, 0, 0, w)⟩).val - (p ⟨0⟩).val = (q ⟨(0, 0, 0, w)⟩).val - (q ⟨0⟩).val) :
    p = q := by
  let p₁ := (Shift.homEquiv a c p).1.2; let q₁ := (Shift.homEquiv a c q).1.2
  apply DFunLike.coe_injective; funext ⟨⟨x, y, z, w⟩⟩; apply Shift.ext
  rw [show (p ⟨(x, y, z, w)⟩).val = (p ⟨0⟩).val + p₁ (x, y, z, w) by simp [p₁],
    show (q ⟨(x, y, z, w)⟩).val = (q ⟨0⟩).val + q₁ (x, y, z, w) by simp [q₁],
    show (x, y, z, w) = (x, (0 : X₂), (0 : X₃), (0 : X₄)) +
      (0, y, 0, 0) + (0, 0, z, 0) + (0, 0, 0, w) by ext <;> simp,
    map_add, map_add, map_add, map_add, map_add, map_add]
  simp only [p₁, q₁, Shift.homEquiv_apply_snd]; rw [h1 x, h2 y, h3 z, h4 w, h0]

/-- Canonical additive homomorphism `ℤ/3^kℤ →+ ℤ/3^{k+1}ℤ` sending `[n]_{3^k} ↦ [3n]_{3^{k+1}}`. -/
def mulThreeCast (k : ℕ) : ZMod (3 ^ k) →+ ZMod (3 ^ (k + 1)) :=
  zmodPowAddHom (3 : ZMod (3 ^ (k + 1))) (by
    have h : ((3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) * ((3 : ℕ) : ZMod (3 ^ (k + 1))) = 0 := by
      rw [← Nat.cast_mul, ← pow_succ, ZMod.natCast_self]
    simpa [nsmul_eq_mul] using h)

@[simp, grind =] theorem mulThreeCast_apply (k : ℕ) (n : ZMod (3 ^ k)) :
    mulThreeCast k n = n.val • (3 : ZMod (3 ^ (k + 1))) := by rfl

@[grind =] theorem mulThreeCast_one (k : ℕ) : mulThreeCast k 1 = 3 :=
  zmodPowAddHom_apply_one (3 : ZMod (3 ^ (k + 1))) _

theorem mulThreeCast_intCast (k : ℕ) (n : ℤ) :
    mulThreeCast k (n : ZMod (3 ^ k)) = 3 * (n : ZMod (3 ^ (k + 1))) := by
  rw [show (n : ZMod (3 ^ k)) = n • (1 : ZMod (3 ^ k)) by simp, map_zsmul,
    mulThreeCast_one, zsmul_eq_mul, mul_comm]

/-- Canonical projection `ℤ/3^kℤ →+ ℤ/3^ℓℤ` for `ℓ ≤ k`. -/
def castPowAddHom {ℓ k : ℕ} (hlk : ℓ ≤ k) : ZMod (3 ^ k) →+ ZMod (3 ^ ℓ) :=
  (ZMod.castHom (Nat.pow_dvd_pow 3 hlk) (ZMod (3 ^ ℓ))).toAddMonoidHom

@[simp, grind =] theorem castPowAddHom_apply {ℓ k : ℕ} (hlk : ℓ ≤ k) (n : ZMod (3 ^ k)) :
    castPowAddHom hlk n = ZMod.castHom (Nat.pow_dvd_pow 3 hlk) (ZMod (3 ^ ℓ)) n := by rfl

@[grind =] theorem castPowAddHom_one {ℓ k : ℕ} (hlk : ℓ ≤ k) : castPowAddHom hlk 1 = 1 :=
  map_one (ZMod.castHom (Nat.pow_dvd_pow 3 hlk) (ZMod (3 ^ ℓ)))

theorem castPowAddHom_intCast {ℓ k : ℕ} (hlk : ℓ ≤ k) (n : ℤ) :
    castPowAddHom hlk (n : ZMod (3 ^ k)) = (n : ZMod (3 ^ ℓ)) :=
  map_intCast (ZMod.castHom (Nat.pow_dvd_pow 3 hlk) (ZMod (3 ^ ℓ))) n

private lemma zmodPow_one_sub_mulThreeCast_smul {k : ℕ} {C : Type*} [AddCommGroup C]
    (x : C) (hx : (3 ^ (k + 1) : ℕ) • x = 0) (n : ZMod (3 ^ k)) :
    (1 - mulThreeCast k n).val • x = x - n.val • (3 • x) := by
  let φ := zmodPowAddHom x hx
  have h1 : φ 1 = x := zmodPowAddHom_apply_one x hx
  have h3 : φ 3 = 3 • x := by
    rw [show (3 : ZMod (3 ^ (k + 1))) = (3 : ℕ) • 1 by simp, map_nsmul, h1]
  change φ (1 - mulThreeCast k n) = x - n.val • (3 • x)
  rw [map_sub, zmodAddHom_apply_eq k (mulThreeCast k) n, mulThreeCast_one, map_nsmul, h1, h3]

private lemma zmodPow_castPow_smul {ℓ k : ℕ} (hlk : ℓ ≤ k) {C : Type*} [AddCommGroup C]
    (y : C) (hy : (3 ^ ℓ : ℕ) • y = 0) (n : ZMod (3 ^ k)) :
    (castPowAddHom hlk n).val • y = n.val • y := by
  change zmodPowAddHom y hy (castPowAddHom hlk n) = n.val • y
  rw [zmodAddHom_apply_eq k (castPowAddHom hlk) n, castPowAddHom_one, map_nsmul,
    zmodPowAddHom_apply_one y hy]

private def coprodDescOfShift {X Y P E : Type*} [EllipticGroup X] [EllipticGroup Y]
    [EllipticGroup P] [EllipticGroup E] (o : E)
    (descShift : ∀ {c : AssocAdd E o}, (X →ₑ Shift c) → (Y →ₑ Shift c) → (P →ₑ Shift c))
    (f : X →ₑ E) (g : Y →ₑ E) : P →ₑ E :=
  let e := equivShiftAssocAdd o; e.symm.toHom.comp (descShift (e.toHom.comp f) (e.toHom.comp g))

private lemma coprodDescOfShift_spec {X Y P E : Type*} [EllipticGroup X] [EllipticGroup Y]
    [EllipticGroup P] [EllipticGroup E] (inl : X →ₑ P) (inr : Y →ₑ P) (o : E)
    (descShift : ∀ {c : AssocAdd E o}, (X →ₑ Shift c) → (Y →ₑ Shift c) → (P →ₑ Shift c))
    (h_spec : ∀ {c : AssocAdd E o} (f' : X →ₑ Shift c) (g' : Y →ₑ Shift c),
      (descShift f' g').comp inl = f' ∧ (descShift f' g').comp inr = g' ∧
        ∀ p : P →ₑ Shift c, p.comp inl = f' → p.comp inr = g' → p = descShift f' g')
    (f : X →ₑ E) (g : Y →ₑ E) :
    (coprodDescOfShift o descShift f g).comp inl = f ∧
      (coprodDescOfShift o descShift f g).comp inr = g ∧
      ∀ p : P →ₑ E, p.comp inl = f ∧ p.comp inr = g → p = coprodDescOfShift o descShift f g := by
  let e := equivShiftAssocAdd o; have hs := h_spec (e.toHom.comp f) (e.toHom.comp g)
  refine ⟨DFunLike.coe_injective (funext fun x ↦ ?_),
    DFunLike.coe_injective (funext fun y ↦ ?_), fun p ⟨hp₁, hp₂⟩ ↦ ?_⟩
  · simpa [coprodDescOfShift, e] using congrArg e.symm (DFunLike.congr_fun hs.1 x)
  · simpa [coprodDescOfShift, e] using congrArg e.symm (DFunLike.congr_fun hs.2.1 y)
  · have hp := hs.2.2 (e.toHom.comp p)
      (DFunLike.coe_injective (funext fun x ↦ congrArg e (DFunLike.congr_fun hp₁ x)))
      (DFunLike.coe_injective (funext fun y ↦ congrArg e (DFunLike.congr_fun hp₂ y)))
    exact DFunLike.coe_injective (funext fun z ↦ by
      simpa [coprodDescOfShift, e] using congrArg e.symm (DFunLike.congr_fun hp z))

private def coprodIsColimitOf {X Y P : Type u} [EllipticGroup X] [EllipticGroup Y]
    [EllipticGroup P] (inl : X →ₑ P) (inr : Y →ₑ P)
    (desc : ∀ {E : Type u} [EllipticGroup E], (X →ₑ E) → (Y →ₑ E) → (P →ₑ E))
    (h_inl : ∀ {E : Type u} [EllipticGroup E] (f : X →ₑ E) (g : Y →ₑ E), (desc f g).comp inl = f)
    (h_inr : ∀ {E : Type u} [EllipticGroup E] (f : X →ₑ E) (g : Y →ₑ E), (desc f g).comp inr = g)
    (h_uniq : ∀ {E : Type u} [EllipticGroup E] (f : X →ₑ E) (g : Y →ₑ E),
      ∃! h : P →ₑ E, h.comp inl = f ∧ h.comp inr = g) :
    IsColimit (BinaryCofan.mk (EllGrpCat.ofHom inl) (EllGrpCat.ofHom inr)) :=
  BinaryCofan.IsColimit.mk _ (fun {T} f g ↦ EllGrpCat.ofHom (desc f.hom g.hom))
    (fun {T} f g ↦ by ext x; exact DFunLike.congr_fun (h_inl f.hom g.hom) x)
    (fun {T} f g ↦ by ext y; exact DFunLike.congr_fun (h_inr f.hom g.hom) y)
    (fun {T} f g m hm₁ hm₂ ↦ by
      have hu := (h_uniq f.hom g.hom).unique
        ⟨DFunLike.coe_injective (funext fun x ↦ congrArg (fun k : EllGrpCat.of X ⟶ T ↦ k x) hm₁),
         DFunLike.coe_injective (funext fun y ↦ congrArg (fun k : EllGrpCat.of Y ⟶ T ↦ k y) hm₂)⟩
        ⟨h_inl f.hom g.hom, h_inr f.hom g.hom⟩
      ext z; exact DFunLike.congr_fun hu z)

end Helpers

/-! ### Section 10: Explicit Coproducts -/

section Coproducts

/-! #### Proposition 1: `_0 A ⨿ _0 B ≅ _0 (A × B × ℤ/3ℤ)` -/

section Prop1

section InlInr
variable (A B : Type*) [AddCommGroup A] [AddCommGroup B]

/-- First coprojection `_0 A →ₑ _0 (A × B × ℤ/3ℤ)` given by `x ↦ (x, 0, 0)`. -/
def coprodZeroInl : Shift (0 : A) →ₑ Shift (0 : A × B × ZMod 3) where
  toFun x := ⟨(x.val, 0, 0)⟩
  map_op' _ _ := Shift.ext (Prod.ext rfl (Prod.ext (by simp) (by simp)))

/-- Second coprojection `_0 B →ₑ _0 (A × B × ℤ/3ℤ)` given by `y ↦ (0, y, 1)`. -/
def coprodZeroInr : Shift (0 : B) →ₑ Shift (0 : A × B × ZMod 3) where
  toFun y := ⟨(0, y.val, 1)⟩
  map_op' _ _ := Shift.ext (Prod.ext (by simp) (Prod.ext rfl (by
    change (1 : ZMod 3) = 0 - 1 - 1; decide)))

@[simp, grind =] theorem coprodZeroInl_apply (x : Shift (0 : A)) :
    coprodZeroInl A B x = ⟨(x.val, 0, 0)⟩ := by rfl

@[simp, grind =] theorem coprodZeroInr_apply (y : Shift (0 : B)) :
    coprodZeroInr A B y = ⟨(0, y.val, 1)⟩ := by rfl
end InlInr

section ShiftDesc
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] {c : C}
  (f : Shift (0 : A) →ₑ Shift c) (g : Shift (0 : B) →ₑ Shift c)

private def coprodZeroShiftDesc : Shift (0 : A × B × ZMod 3) →ₑ Shift c :=
  let u := (f ⟨0⟩).val; let v := (g ⟨0⟩).val
  have hfu : 3 • u = c := by simpa using Shift.hom_compat f
  have hgv : 3 • v = c := by simpa using Shift.hom_compat g
  have hvu : (3 : ℤ) • (v - u) = 0 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, natCast_zsmul, smul_sub, hgv, hfu, sub_self]
  let h₁ := prod3AddHom (Shift.homEquiv (0 : A) c f).1.2 (Shift.homEquiv (0 : B) c g).1.2
    (zmod3AddHom ⟨v - u, hvu⟩)
  (Shift.homEquiv (0 : A × B × ZMod 3) c).symm ⟨(u, h₁), by simpa [h₁] using hfu⟩

private lemma coprodZeroShiftDesc_spec :
    (coprodZeroShiftDesc f g).comp (coprodZeroInl A B) = f ∧
      (coprodZeroShiftDesc f g).comp (coprodZeroInr A B) = g ∧
      ∀ p : Shift (0 : A × B × ZMod 3) →ₑ Shift c,
        p.comp (coprodZeroInl A B) = f → p.comp (coprodZeroInr A B) = g →
          p = coprodZeroShiftDesc f g := by
  refine ⟨DFunLike.coe_injective (funext fun ⟨x⟩ ↦ Shift.ext (by
      simp [coprodZeroShiftDesc, prod3AddHom])),
    DFunLike.coe_injective (funext fun ⟨y⟩ ↦ Shift.ext (by
      simp [coprodZeroShiftDesc, prod3AddHom, ZMod.val_one])), fun p hp₁ hp₂ ↦ ?_⟩
  have hpf (x : A) : (p ⟨(x, 0, 0)⟩).val = (f ⟨x⟩).val :=
    congrArg Shift.val (DFunLike.congr_fun hp₁ ⟨x⟩)
  have hpg (y : B) : (p ⟨(0, y, 1)⟩).val = (g ⟨y⟩).val :=
    congrArg Shift.val (DFunLike.congr_fun hp₂ ⟨y⟩)
  have hp0 : (p ⟨0⟩).val = (f ⟨0⟩).val := hpf 0
  refine shift_prod3_ext (by rw [hp0]; simp [coprodZeroShiftDesc])
    (fun x ↦ by rw [hpf x, hp0]; simp [coprodZeroShiftDesc, prod3AddHom])
    (fun y ↦ ?_) (fun k ↦ ?_)
  · rw [show ((0 : A), y, (0 : ZMod 3)) = (0, y, 1) - (0, 0, 1) by ext <;> simp,
      shift_hom_sub_val p, hp0, hpg y, hpg 0]
    simp [coprodZeroShiftDesc, prod3AddHom]
  · rw [show ((0 : A), (0 : B), k) = k.val • ((0 : A), (0 : B), (1 : ZMod 3)) by ext <;> simp,
      shift_hom_nsmul_val p, hp0, hpg 0]
    simp [coprodZeroShiftDesc, prod3AddHom]
end ShiftDesc

section Univ
variable {A B E : Type*} [AddCommGroup A] [AddCommGroup B] [EllipticGroup E]
  (f : Shift (0 : A) →ₑ E) (g : Shift (0 : B) →ₑ E)

/-- Universal morphism `_0 (A × B × ℤ/3ℤ) →ₑ E` induced by `f : _0 A →ₑ E` and `g : _0 B →ₑ E`. -/
def coprodZeroDesc : Shift (0 : A × B × ZMod 3) →ₑ E :=
  coprodDescOfShift (f ⟨0⟩) (fun {c} ↦ coprodZeroShiftDesc (c := c)) f g

@[simp] theorem coprodZeroDesc_comp_inl :
    (coprodZeroDesc f g).comp (coprodZeroInl A B) = f :=
  (coprodDescOfShift_spec _ _ (f ⟨0⟩) (fun {c} ↦ coprodZeroShiftDesc (c := c))
    (fun {c} ↦ coprodZeroShiftDesc_spec (c := c)) f g).1

@[simp] theorem coprodZeroDesc_comp_inr :
    (coprodZeroDesc f g).comp (coprodZeroInr A B) = g :=
  (coprodDescOfShift_spec _ _ (f ⟨0⟩) (fun {c} ↦ coprodZeroShiftDesc (c := c))
    (fun {c} ↦ coprodZeroShiftDesc_spec (c := c)) f g).2.1

/-- **Section 10, Proposition 1**: Universal property of `_0 A ⨿ _0 B ≅ _0 (A × B × ℤ/3ℤ)`. -/
theorem existsUnique_coprodZero :
    ∃! h : Shift (0 : A × B × ZMod 3) →ₑ E,
      h.comp (coprodZeroInl A B) = f ∧ h.comp (coprodZeroInr A B) = g :=
  ⟨coprodZeroDesc f g, ⟨coprodZeroDesc_comp_inl f g, coprodZeroDesc_comp_inr f g⟩,
    (coprodDescOfShift_spec _ _ (f ⟨0⟩) (fun {c} ↦ coprodZeroShiftDesc (c := c))
      (fun {c} ↦ coprodZeroShiftDesc_spec (c := c)) f g).2.2⟩
end Univ

/-- **Section 10, Proposition 1 (`EllGrpCat`)**: `_0 (A × B × ℤ/3ℤ)` is a colimit binary cofan
for `_0 A` and `_0 B` in `EllGrpCat`. -/
def coprodZeroIsColimit (A B : Type u) [AddCommGroup A] [AddCommGroup B] :
    IsColimit (BinaryCofan.mk (EllGrpCat.ofHom (coprodZeroInl A B))
      (EllGrpCat.ofHom (coprodZeroInr A B))) :=
  coprodIsColimitOf (coprodZeroInl A B) (coprodZeroInr A B) coprodZeroDesc
    coprodZeroDesc_comp_inl coprodZeroDesc_comp_inr existsUnique_coprodZero

end Prop1

/-! #### Proposition 2: `(_1 ℤ × _0 B) ⨿ _a A ≅ _{(0, 0, a)} (ℤ × B × A)` -/

section Prop2

section InlInr
variable (B : Type*) [AddCommGroup B] {A : Type*} [AddCommGroup A] (a : A)

/-- First coprojection `_1 ℤ × _0 B →ₑ _{(0, 0, a)} (ℤ × B × A)` sending
`(n, b) ↦ (1 - 3n, b, n • a)`. -/
def coprodIntInl : Shift (1 : ℤ) × Shift (0 : B) →ₑ Shift ((0 : ℤ), (0 : B), a) where
  toFun p := ⟨(1 - 3 * p.1.val, p.2.val, p.1.val • a)⟩
  map_op' p q := Shift.ext <| Prod.ext
    (by change 1 - 3 * (1 - p.1.val - q.1.val) = 0 - (1 - 3 * p.1.val) - (1 - 3 * q.1.val); ring)
    (Prod.ext rfl (by
      change (1 - p.1.val - q.1.val) • a = a - p.1.val • a - q.1.val • a
      rw [sub_zsmul, sub_zsmul, one_zsmul]; abel))

/-- Second coprojection `_a A →ₑ _{(0, 0, a)} (ℤ × B × A)` sending `x ↦ (0, 0, x)`. -/
def coprodIntInr : Shift a →ₑ Shift ((0 : ℤ), (0 : B), a) where
  toFun x := ⟨(0, 0, x.val)⟩
  map_op' _ _ := Shift.ext (Prod.ext (by simp) (Prod.ext (by simp) rfl))

@[simp, grind =] theorem coprodIntInl_apply (p : Shift (1 : ℤ) × Shift (0 : B)) :
    coprodIntInl B a p = ⟨(1 - 3 * p.1.val, p.2.val, p.1.val • a)⟩ := by rfl

@[simp, grind =] theorem coprodIntInr_apply (x : Shift a) :
    coprodIntInr B a x = ⟨(0, 0, x.val)⟩ := by rfl
end InlInr

section ShiftDesc
variable {B A C : Type*} [AddCommGroup B] [AddCommGroup A] [AddCommGroup C] (a : A) {c : C}
  (f : Shift (1 : ℤ) × Shift (0 : B) →ₑ Shift c) (g : Shift a →ₑ Shift c)

private def coprodIntShiftDesc : Shift ((0 : ℤ), (0 : B), a) →ₑ Shift c :=
  let u := (g ⟨0⟩).val; let v := (f (⟨0⟩, ⟨0⟩)).val - u
  let h₁ := prod3AddHom (AddMonoidHom.mk' (fun n : ℤ ↦ n • v) (add_zsmul v))
    (prodShiftSndHom f) (Shift.homEquiv a c g).1.2
  (Shift.homEquiv ((0 : ℤ), (0 : B), a) c).symm
    ⟨(u, h₁), by simpa [h₁, prod3AddHom] using Shift.hom_compat g⟩

private lemma coprodIntShiftDesc_spec :
    (coprodIntShiftDesc a f g).comp (coprodIntInl B a) = f ∧
      (coprodIntShiftDesc a f g).comp (coprodIntInr B a) = g ∧
      ∀ p : Shift ((0 : ℤ), (0 : B), a) →ₑ Shift c,
        p.comp (coprodIntInl B a) = f → p.comp (coprodIntInr B a) = g →
          p = coprodIntShiftDesc a f g := by
  refine ⟨?_, DFunLike.coe_injective (funext fun ⟨x⟩ ↦ Shift.ext (by
      simp [coprodIntShiftDesc, prod3AddHom])), fun p hp₁ hp₂ ↦ ?_⟩
  · have hga : (g ⟨a⟩).val - (g ⟨0⟩).val = c - (3 : ℤ) • (g ⟨0⟩).val := by
      have hc := Shift.hom_compat g
      rw [show (3 : ℕ) • (g ⟨0⟩).val = (3 : ℤ) • (g ⟨0⟩).val from (natCast_zsmul _ 3).symm] at hc
      exact eq_sub_of_add_eq' hc
    have hf1 : prodShiftFstHom f 1 = c - (3 : ℤ) • (f (⟨0⟩, ⟨0⟩)).val := by
      rw [prodShift_fst_one_eq f,
        show (3 : ℕ) • (f (⟨0⟩, ⟨0⟩)).val = (3 : ℤ) • (f (⟨0⟩, ⟨0⟩)).val from
          (natCast_zsmul _ 3).symm]
    apply DFunLike.coe_injective; funext ⟨⟨n⟩, ⟨b⟩⟩; apply Shift.ext
    have hfn : prodShiftFstHom f n = n • prodShiftFstHom f 1 := by
      simpa using map_zsmul (prodShiftFstHom f) n 1
    simp only [Hom.comp_apply, coprodIntInl_apply, coprodIntShiftDesc, Shift.homEquiv_symm_apply,
      prod3AddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.mk'_apply]
    rw [map_zsmul, Shift.homEquiv_apply_snd, hga, sub_zsmul, one_zsmul, mul_comm 3 n, mul_zsmul,
      prodShift_val_eq f n b, hfn, hf1]
    simp only [zsmul_sub]; abel
  · have hpg (x : A) : (p ⟨(0, 0, x)⟩).val = (g ⟨x⟩).val :=
      congrArg Shift.val (DFunLike.congr_fun hp₂ ⟨x⟩)
    have hpf (n : ℤ) (b : B) : (p ⟨(1 - 3 * n, b, n • a)⟩).val = (f (⟨n⟩, ⟨b⟩)).val := by
      simpa using congrArg Shift.val (DFunLike.congr_fun hp₁ (⟨n⟩, ⟨b⟩))
    have hp0b (b : B) : (p ⟨(1, b, 0)⟩).val = (f (⟨0⟩, ⟨b⟩)).val := by simpa using hpf 0 b
    have hp0 : (p ⟨0⟩).val = (g ⟨0⟩).val := hpg 0
    refine shift_prod3_ext (by rw [hp0]; simp [coprodIntShiftDesc]) (fun n ↦ ?_) (fun b ↦ ?_)
      (fun x ↦ by rw [hpg x, hp0]; simp [coprodIntShiftDesc, prod3AddHom])
    · rw [show (n, (0 : B), (0 : A)) = n • ((1 : ℤ), (0 : B), (0 : A)) by ext <;> simp,
        shift_hom_zsmul_val p, hp0, hp0b 0]
      simp [coprodIntShiftDesc, prod3AddHom]
    · rw [show ((0 : ℤ), b, (0 : A)) = (1, b, 0) - (1, 0, 0) by ext <;> simp,
        shift_hom_sub_val p, hp0, hp0b b, hp0b 0]
      simp [coprodIntShiftDesc, prod3AddHom, prodShiftSndHom, prodShiftHom]
end ShiftDesc

section Univ
variable {B A E : Type*} [AddCommGroup B] [AddCommGroup A] [EllipticGroup E] (a : A)
  (f : Shift (1 : ℤ) × Shift (0 : B) →ₑ E) (g : Shift a →ₑ E)

/-- Universal morphism `_{(0, 0, a)} (ℤ × B × A) →ₑ E` for Proposition 2. -/
def coprodIntDesc : Shift ((0 : ℤ), (0 : B), a) →ₑ E :=
  coprodDescOfShift (g ⟨0⟩) (fun {c} ↦ coprodIntShiftDesc a (c := c)) f g

@[simp] theorem coprodIntDesc_comp_inl :
    (coprodIntDesc a f g).comp (coprodIntInl B a) = f :=
  (coprodDescOfShift_spec _ _ (g ⟨0⟩) (fun {c} ↦ coprodIntShiftDesc a (c := c))
    (fun {c} ↦ coprodIntShiftDesc_spec a (c := c)) f g).1

@[simp] theorem coprodIntDesc_comp_inr :
    (coprodIntDesc a f g).comp (coprodIntInr B a) = g :=
  (coprodDescOfShift_spec _ _ (g ⟨0⟩) (fun {c} ↦ coprodIntShiftDesc a (c := c))
    (fun {c} ↦ coprodIntShiftDesc_spec a (c := c)) f g).2.1

/-- **Section 10, Proposition 2**: Universal property of
`(_1 ℤ × _0 B) ⨿ _a A ≅ _{(0, 0, a)} (ℤ × B × A)`. -/
theorem existsUnique_coprodInt :
    ∃! h : Shift ((0 : ℤ), (0 : B), a) →ₑ E,
      h.comp (coprodIntInl B a) = f ∧ h.comp (coprodIntInr B a) = g :=
  ⟨coprodIntDesc a f g, ⟨coprodIntDesc_comp_inl a f g, coprodIntDesc_comp_inr a f g⟩,
    (coprodDescOfShift_spec _ _ (g ⟨0⟩) (fun {c} ↦ coprodIntShiftDesc a (c := c))
      (fun {c} ↦ coprodIntShiftDesc_spec a (c := c)) f g).2.2⟩
end Univ

/-- **Section 10, Proposition 2 (`EllGrpCat.{0}`)**: `_{(0, 0, a)} (ℤ × B × A)` is a colimit
binary cofan for `_1 ℤ × _0 B` and `_a A` in `EllGrpCat.{0}`. -/
def coprodIntIsColimit (B : Type) [AddCommGroup B] {A : Type} [AddCommGroup A] (a : A) :
    IsColimit (BinaryCofan.mk (EllGrpCat.ofHom (coprodIntInl B a))
      (EllGrpCat.ofHom (coprodIntInr B a))) :=
  coprodIsColimitOf (coprodIntInl B a) (coprodIntInr B a) (coprodIntDesc a)
    (coprodIntDesc_comp_inl a) (coprodIntDesc_comp_inr a) (existsUnique_coprodInt a)

section ULiftProp2

private def uliftProdShiftEquiv (B : Type u) [AddCommGroup B] :
    Shift (1 : ULift.{u} ℤ) × Shift (0 : B) ≃ₑ Shift (1 : ℤ) × Shift (0 : B) where
  toFun p := (⟨p.1.val.down⟩, p.2); invFun q := (⟨ULift.up q.1.val⟩, q.2)
  left_inv _ := rfl; right_inv _ := rfl
  map_op' _ _ := Prod.ext (Shift.ext (by simp [ULift.one_down])) rfl

private def uliftTargetShiftEquiv (B : Type u) [AddCommGroup B] {A : Type u} [AddCommGroup A]
    (a : A) : Shift ((0 : ULift.{u} ℤ), (0 : B), a) ≃ₑ Shift ((0 : ℤ), (0 : B), a) where
  toFun z := ⟨(z.val.1.down, z.val.2.1, z.val.2.2)⟩
  invFun w := ⟨(ULift.up w.val.1, w.val.2.1, w.val.2.2)⟩
  left_inv _ := rfl; right_inv _ := rfl
  map_op' _ _ := Shift.ext (Prod.ext rfl (Prod.ext rfl rfl))

section ULiftInlInr
variable (B : Type u) [AddCommGroup B] {A : Type u} [AddCommGroup A] (a : A)

/-- Universe-polymorphic first coprojection for Proposition 2 using `ULift.{u} ℤ`. -/
def coprodULiftIntInl :
    Shift (1 : ULift.{u} ℤ) × Shift (0 : B) →ₑ Shift ((0 : ULift.{u} ℤ), (0 : B), a) :=
  (uliftTargetShiftEquiv B a).symm.toHom.comp
    ((coprodIntInl B a).comp (uliftProdShiftEquiv B).toHom)

/-- Universe-polymorphic second coprojection for Proposition 2 using `ULift.{u} ℤ`. -/
def coprodULiftIntInr : Shift a →ₑ Shift ((0 : ULift.{u} ℤ), (0 : B), a) :=
  (uliftTargetShiftEquiv B a).symm.toHom.comp (coprodIntInr B a)

@[simp, grind =] theorem coprodULiftIntInl_apply (p : Shift (1 : ULift.{u} ℤ) × Shift (0 : B)) :
    coprodULiftIntInl B a p =
      ⟨(ULift.up (1 - 3 * p.1.val.down), p.2.val, p.1.val.down • a)⟩ := by rfl

@[simp, grind =] theorem coprodULiftIntInr_apply (x : Shift a) :
    coprodULiftIntInr B a x = ⟨(0, 0, x.val)⟩ := by rfl
end ULiftInlInr

section ULiftUniv
variable {B A : Type u} {E : Type*} [AddCommGroup B] [AddCommGroup A] [EllipticGroup E] (a : A)
  (f : Shift (1 : ULift.{u} ℤ) × Shift (0 : B) →ₑ E) (g : Shift a →ₑ E)

/-- Universe-polymorphic universal morphism for Proposition 2 using `ULift.{u} ℤ`. -/
def coprodULiftIntDesc : Shift ((0 : ULift.{u} ℤ), (0 : B), a) →ₑ E :=
  (coprodIntDesc a (f.comp (uliftProdShiftEquiv B).symm.toHom) g).comp
    (uliftTargetShiftEquiv B a).toHom

@[simp] theorem coprodULiftIntDesc_comp_inl :
    (coprodULiftIntDesc a f g).comp (coprodULiftIntInl B a) = f := by
  ext p; exact DFunLike.congr_fun
    (coprodIntDesc_comp_inl a (f.comp (uliftProdShiftEquiv B).symm.toHom) g)
    (uliftProdShiftEquiv B p)

@[simp] theorem coprodULiftIntDesc_comp_inr :
    (coprodULiftIntDesc a f g).comp (coprodULiftIntInr B a) = g := by
  ext x; exact DFunLike.congr_fun
    (coprodIntDesc_comp_inr a (f.comp (uliftProdShiftEquiv B).symm.toHom) g) x

/-- Universe-polymorphic universal property for Proposition 2 using `ULift.{u} ℤ`. -/
theorem existsUnique_coprodULiftInt :
    ∃! h : Shift ((0 : ULift.{u} ℤ), (0 : B), a) →ₑ E,
      h.comp (coprodULiftIntInl B a) = f ∧ h.comp (coprodULiftIntInr B a) = g := by
  refine ⟨coprodULiftIntDesc a f g,
    ⟨coprodULiftIntDesc_comp_inl a f g, coprodULiftIntDesc_comp_inr a f g⟩, fun p ⟨hp₁, hp₂⟩ ↦ ?_⟩
  have h1 : (p.comp (uliftTargetShiftEquiv B a).symm.toHom).comp (coprodIntInl B a) =
      f.comp (uliftProdShiftEquiv B).symm.toHom := by
    ext q; exact DFunLike.congr_fun hp₁ ((uliftProdShiftEquiv B).symm q)
  have h2 : (p.comp (uliftTargetShiftEquiv B a).symm.toHom).comp (coprodIntInr B a) = g := by
    ext x; exact DFunLike.congr_fun hp₂ x
  have hu := (existsUnique_coprodInt a (f.comp (uliftProdShiftEquiv B).symm.toHom) g).unique
    ⟨h1, h2⟩ ⟨coprodIntDesc_comp_inl _ _ _, coprodIntDesc_comp_inr _ _ _⟩
  ext z; exact DFunLike.congr_fun hu (uliftTargetShiftEquiv B a z)
end ULiftUniv

/-- **Section 10, Proposition 2 (`EllGrpCat.{u}`)**: Universe-polymorphic colimit cocone using
`ULift.{u} ℤ`. -/
def coprodULiftIntIsColimit (B : Type u) [AddCommGroup B] {A : Type u} [AddCommGroup A] (a : A) :
    IsColimit (BinaryCofan.mk (EllGrpCat.ofHom (coprodULiftIntInl B a))
      (EllGrpCat.ofHom (coprodULiftIntInr B a))) :=
  coprodIsColimitOf (coprodULiftIntInl B a) (coprodULiftIntInr B a) (coprodULiftIntDesc a)
    (coprodULiftIntDesc_comp_inl a) (coprodULiftIntDesc_comp_inr a)
    (existsUnique_coprodULiftInt a)

end ULiftProp2

end Prop2

/-! #### Proposition 3: `(_1 (ℤ/3^kℤ) × _0 B) ⨿ _0 A ≅ _0 (ℤ/3^{k+1}ℤ × B × A)` -/

section Prop3

section InlInr
variable (k : ℕ) (B A : Type*) [AddCommGroup B] [AddCommGroup A]

/-- First coprojection `_1 (ℤ/3^kℤ) × _0 B →ₑ _0 (ℤ/3^{k+1}ℤ × B × A)` sending
`([n]_{3^k}, b) ↦ ([1 - 3n]_{3^{k+1}}, b, 0)` (repairing the source display omission of `b`). -/
def coprodZModPowZeroInl :
    Shift (1 : ZMod (3 ^ k)) × Shift (0 : B) →ₑ Shift (0 : ZMod (3 ^ (k + 1)) × B × A) where
  toFun p := ⟨(1 - mulThreeCast k p.1.val, p.2.val, 0)⟩
  map_op' p q := Shift.ext <| Prod.ext (by
    change 1 - mulThreeCast k (1 - p.1.val - q.1.val) =
      0 - (1 - mulThreeCast k p.1.val) - (1 - mulThreeCast k q.1.val)
    rw [map_sub, map_sub, mulThreeCast_one]; ring) (Prod.ext rfl (by simp))

/-- Second coprojection `_0 A →ₑ _0 (ℤ/3^{k+1}ℤ × B × A)` sending `x ↦ (0, 0, x)`. -/
def coprodZModPowZeroInr : Shift (0 : A) →ₑ Shift (0 : ZMod (3 ^ (k + 1)) × B × A) where
  toFun x := ⟨(0, 0, x.val)⟩
  map_op' _ _ := Shift.ext (Prod.ext (by simp) (Prod.ext (by simp) rfl))

@[simp, grind =] theorem coprodZModPowZeroInl_apply (p : Shift (1 : ZMod (3 ^ k)) × Shift (0 : B)) :
    coprodZModPowZeroInl k B A p = ⟨(1 - mulThreeCast k p.1.val, p.2.val, 0)⟩ := by rfl

@[simp, grind =] theorem coprodZModPowZeroInr_apply (x : Shift (0 : A)) :
    coprodZModPowZeroInr k B A x = ⟨(0, 0, x.val)⟩ := by rfl

theorem coprodZModPowZeroInl_intCast (n : ℤ) (b : B) :
    coprodZModPowZeroInl k B A (⟨(n : ZMod (3 ^ k))⟩, ⟨b⟩) =
      ⟨((1 - 3 * n : ZMod (3 ^ (k + 1))), b, 0)⟩ := by
  simp only [coprodZModPowZeroInl_apply, mulThreeCast_intCast]
end InlInr

section ShiftDesc
variable (k : ℕ) {B A C : Type*} [AddCommGroup B] [AddCommGroup A] [AddCommGroup C] {c : C}
  (f : Shift (1 : ZMod (3 ^ k)) × Shift (0 : B) →ₑ Shift c) (g : Shift (0 : A) →ₑ Shift c)

private def coprodZModPowZeroShiftDesc : Shift (0 : ZMod (3 ^ (k + 1)) × B × A) →ₑ Shift c :=
  let r := (g ⟨0⟩).val; let p := (f (⟨0⟩, ⟨0⟩)).val
  have hrc : 3 • r = c := by simpa using Shift.hom_compat g
  have hpr : (3 ^ (k + 1) : ℕ) • (p - r) = 0 := by
    rw [smul_sub, three_pow_nsmul_eq_of_compat f, pow_succ, mul_nsmul', hrc, sub_self]
  let h₁ := prod3AddHom (zmodPowAddHom (p - r) hpr) (prodShiftSndHom f)
    (Shift.homEquiv (0 : A) c g).1.2
  (Shift.homEquiv (0 : ZMod (3 ^ (k + 1)) × B × A) c).symm ⟨(r, h₁), by simpa [h₁] using hrc⟩

private lemma coprodZModPowZeroShiftDesc_spec :
    (coprodZModPowZeroShiftDesc k f g).comp (coprodZModPowZeroInl k B A) = f ∧
      (coprodZModPowZeroShiftDesc k f g).comp (coprodZModPowZeroInr k B A) = g ∧
      ∀ q : Shift (0 : ZMod (3 ^ (k + 1)) × B × A) →ₑ Shift c,
        q.comp (coprodZModPowZeroInl k B A) = f → q.comp (coprodZModPowZeroInr k B A) = g →
          q = coprodZModPowZeroShiftDesc k f g := by
  refine ⟨?_, DFunLike.coe_injective (funext fun ⟨x⟩ ↦ Shift.ext (by
      simp [coprodZModPowZeroShiftDesc, prod3AddHom])), fun q hq₁ hq₂ ↦ ?_⟩
  · have hrc : 3 • (g ⟨0⟩).val = c := by simpa using Shift.hom_compat g
    have hpr : (3 ^ (k + 1) : ℕ) • ((f (⟨0⟩, ⟨0⟩)).val - (g ⟨0⟩).val) = 0 := by
      rw [smul_sub, three_pow_nsmul_eq_of_compat f, pow_succ, mul_nsmul', hrc, sub_self]
    have hsub : 3 • ((f (⟨0⟩, ⟨0⟩)).val - (g ⟨0⟩).val) = -(c - 3 • (f (⟨0⟩, ⟨0⟩)).val) := by
      rw [smul_sub, hrc]; abel
    apply DFunLike.coe_injective; funext ⟨⟨m⟩, ⟨b⟩⟩; apply Shift.ext
    simp only [Hom.comp_apply, coprodZModPowZeroInl_apply, coprodZModPowZeroShiftDesc,
      Shift.homEquiv_symm_apply, prod3AddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_zero,
      add_zero]
    change (g ⟨0⟩).val + ((1 - mulThreeCast k m).val • ((f (⟨0⟩, ⟨0⟩)).val - (g ⟨0⟩).val) +
      prodShiftSndHom f b) = (f (⟨m⟩, ⟨b⟩)).val
    rw [zmodPow_one_sub_mulThreeCast_smul _ hpr m, hsub, prodShift_val_eq f m b,
      zmodAddHom_apply_eq k (prodShiftFstHom f) m, prodShift_fst_one_eq f]
    simp only [smul_neg, smul_sub]; abel
  · have hqg (x : A) : (q ⟨(0, 0, x)⟩).val = (g ⟨x⟩).val :=
      congrArg Shift.val (DFunLike.congr_fun hq₂ ⟨x⟩)
    have hqf (b : B) : (q ⟨(1, b, 0)⟩).val = (f (⟨0⟩, ⟨b⟩)).val := by
      simpa using congrArg Shift.val (DFunLike.congr_fun hq₁ (⟨0⟩, ⟨b⟩))
    have hq0 : (q ⟨0⟩).val = (g ⟨0⟩).val := hqg 0
    refine shift_prod3_ext (by rw [hq0]; simp [coprodZModPowZeroShiftDesc])
      (fun n ↦ ?_) (fun b ↦ ?_)
      (fun x ↦ by rw [hqg x, hq0]; simp [coprodZModPowZeroShiftDesc, prod3AddHom])
    · rw [show (n, (0 : B), (0 : A)) = n.val • ((1 : ZMod (3 ^ (k + 1))), (0 : B), (0 : A)) by
          ext <;> simp, shift_hom_nsmul_val q, hq0, hqf 0]
      simp [coprodZModPowZeroShiftDesc, prod3AddHom]; rfl
    · rw [show ((0 : ZMod (3 ^ (k + 1))), b, (0 : A)) = (1, b, 0) - (1, 0, 0) by ext <;> simp,
        shift_hom_sub_val q, hq0, hqf b, hqf 0]
      simp [coprodZModPowZeroShiftDesc, prod3AddHom, prodShiftSndHom, prodShiftHom]
end ShiftDesc

section Univ
variable (k : ℕ) {B A E : Type*} [AddCommGroup B] [AddCommGroup A] [EllipticGroup E]
  (f : Shift (1 : ZMod (3 ^ k)) × Shift (0 : B) →ₑ E) (g : Shift (0 : A) →ₑ E)

/-- Universal morphism `_0 (ℤ/3^{k+1}ℤ × B × A) →ₑ E` for Proposition 3. -/
def coprodZModPowZeroDesc : Shift (0 : ZMod (3 ^ (k + 1)) × B × A) →ₑ E :=
  coprodDescOfShift (g ⟨0⟩) (fun {c} ↦ coprodZModPowZeroShiftDesc k (c := c)) f g

@[simp] theorem coprodZModPowZeroDesc_comp_inl :
    (coprodZModPowZeroDesc k f g).comp (coprodZModPowZeroInl k B A) = f :=
  (coprodDescOfShift_spec _ _ (g ⟨0⟩) (fun {c} ↦ coprodZModPowZeroShiftDesc k (c := c))
    (fun {c} ↦ coprodZModPowZeroShiftDesc_spec k (c := c)) f g).1

@[simp] theorem coprodZModPowZeroDesc_comp_inr :
    (coprodZModPowZeroDesc k f g).comp (coprodZModPowZeroInr k B A) = g :=
  (coprodDescOfShift_spec _ _ (g ⟨0⟩) (fun {c} ↦ coprodZModPowZeroShiftDesc k (c := c))
    (fun {c} ↦ coprodZModPowZeroShiftDesc_spec k (c := c)) f g).2.1

/-- **Section 10, Proposition 3 [repaired]**: Universal property of
`(_1 (ℤ/3^kℤ) × _0 B) ⨿ _0 A ≅ _0 (ℤ/3^{k+1}ℤ × B × A)`. -/
theorem existsUnique_coprodZModPowZero :
    ∃! h : Shift (0 : ZMod (3 ^ (k + 1)) × B × A) →ₑ E,
      h.comp (coprodZModPowZeroInl k B A) = f ∧ h.comp (coprodZModPowZeroInr k B A) = g :=
  ⟨coprodZModPowZeroDesc k f g,
    ⟨coprodZModPowZeroDesc_comp_inl k f g, coprodZModPowZeroDesc_comp_inr k f g⟩,
    (coprodDescOfShift_spec _ _ (g ⟨0⟩) (fun {c} ↦ coprodZModPowZeroShiftDesc k (c := c))
      (fun {c} ↦ coprodZModPowZeroShiftDesc_spec k (c := c)) f g).2.2⟩
end Univ

/-- **Section 10, Proposition 3 (`EllGrpCat`)**: `_0 (ℤ/3^{k+1}ℤ × B × A)` is a colimit binary
cofan for `_1 (ℤ/3^kℤ) × _0 B` and `_0 A` in `EllGrpCat`. -/
def coprodZModPowZeroIsColimit (k : ℕ) (B A : Type u) [AddCommGroup B] [AddCommGroup A] :
    IsColimit (BinaryCofan.mk (EllGrpCat.ofHom (coprodZModPowZeroInl k B A))
      (EllGrpCat.ofHom (coprodZModPowZeroInr k B A))) :=
  coprodIsColimitOf (coprodZModPowZeroInl k B A) (coprodZModPowZeroInr k B A)
    (coprodZModPowZeroDesc k) (coprodZModPowZeroDesc_comp_inl k)
    (coprodZModPowZeroDesc_comp_inr k) (existsUnique_coprodZModPowZero k)

/-- The literal `B`-omitting map `([a]_{3^k}, b) ↦ ([1 - 3a]_{3^{k+1}}, 0)` printed in the display
of Section 10, Proposition 3. -/
def coprodZModPowZeroLiteralInl (k : ℕ) (B A : Type*) [AddCommGroup B] [AddCommGroup A] :
    Shift (1 : ZMod (3 ^ k)) × Shift (0 : B) →ₑ Shift (0 : ZMod (3 ^ (k + 1)) × A) where
  toFun p := ⟨(1 - mulThreeCast k p.1.val, 0)⟩
  map_op' p q := Shift.ext <| Prod.ext (by
    change 1 - mulThreeCast k (1 - p.1.val - q.1.val) =
      0 - (1 - mulThreeCast k p.1.val) - (1 - mulThreeCast k q.1.val)
    rw [map_sub, map_sub, mulThreeCast_one]; ring) (by simp)

/-- Counterexample (`k = 1, B = ℤ, A = PUnit`): `Hom.snd` on `_1 (ℤ/3ℤ) × _0 ℤ` cannot factor
through the literal `B`-omitting map `coprodZModPowZeroLiteralInl` into `_0 (ℤ/9ℤ × PUnit)`. -/
theorem coprodZModPowZero_literal_no_factor :
    ¬ ∃ h : Shift (0 : ZMod (3 ^ 2) × PUnit) →ₑ Shift (0 : ℤ),
      h.comp (coprodZModPowZeroLiteralInl 1 ℤ PUnit) =
        Hom.snd (Shift (1 : ZMod (3 ^ 1))) (Shift (0 : ℤ)) := by
  rintro ⟨h, hh⟩
  have h0 := congrArg Shift.val (DFunLike.congr_fun hh (⟨0⟩, ⟨0⟩))
  have h1 := congrArg Shift.val (DFunLike.congr_fun hh (⟨0⟩, ⟨1⟩))
  have heq : coprodZModPowZeroLiteralInl 1 ℤ PUnit (⟨0⟩, ⟨0⟩) =
      coprodZModPowZeroLiteralInl 1 ℤ PUnit (⟨0⟩, ⟨1⟩) := rfl
  simp only [Hom.comp_apply, Hom.snd_apply] at h0 h1
  rw [heq, h1] at h0
  omega

end Prop3

/-! #### Proposition 4: `(_1 ℤ/3^kℤ × _0 A) ⨿ (_1 ℤ/3^ℓℤ × _0 B)` (`ℓ ≤ k`) -/

section Prop4

section InlInr
variable (A B : Type*) [AddCommGroup A] [AddCommGroup B]

/-- First coprojection `_1 (ℤ/3^kℤ) × _0 A →ₑ _{(0, 1, 0, 0)} (ℤ/3^{k+1}ℤ × ℤ/3^ℓℤ × A × B)`
for `ℓ ≤ k`, sending `([n]_{3^k}, a) ↦ ([1 - 3n]_{3^{k+1}}, [n]_{3^ℓ}, a, 0)`. -/
def coprodZModPowInl {ℓ k : ℕ} (hlk : ℓ ≤ k) :
    Shift (1 : ZMod (3 ^ k)) × Shift (0 : A) →ₑ
      Shift ((0 : ZMod (3 ^ (k + 1))), (1 : ZMod (3 ^ ℓ)), (0 : A), (0 : B)) where
  toFun p := ⟨(1 - mulThreeCast k p.1.val, castPowAddHom hlk p.1.val, p.2.val, 0)⟩
  map_op' p q := Shift.ext <| Prod.ext (by
    change 1 - mulThreeCast k (1 - p.1.val - q.1.val) =
      0 - (1 - mulThreeCast k p.1.val) - (1 - mulThreeCast k q.1.val)
    rw [map_sub, map_sub, mulThreeCast_one]; ring) <| Prod.ext (by
    change castPowAddHom hlk (1 - p.1.val - q.1.val) =
      1 - castPowAddHom hlk p.1.val - castPowAddHom hlk q.1.val
    rw [map_sub, map_sub, castPowAddHom_one]) (Prod.ext rfl (by simp))

/-- Second coprojection `_1 (ℤ/3^ℓℤ) × _0 B →ₑ _{(0, 1, 0, 0)} (ℤ/3^{k+1}ℤ × ℤ/3^ℓℤ × A × B)`
sending `([m]_{3^ℓ}, b) ↦ (0, [m]_{3^ℓ}, 0, b)`. -/
def coprodZModPowInr (ℓ k : ℕ) :
    Shift (1 : ZMod (3 ^ ℓ)) × Shift (0 : B) →ₑ
      Shift ((0 : ZMod (3 ^ (k + 1))), (1 : ZMod (3 ^ ℓ)), (0 : A), (0 : B)) where
  toFun q := ⟨(0, q.1.val, 0, q.2.val)⟩
  map_op' _ _ := Shift.ext <| Prod.ext (by simp) <| Prod.ext rfl <| Prod.ext (by simp) rfl

@[simp, grind =] theorem coprodZModPowInl_apply {ℓ k : ℕ} (hlk : ℓ ≤ k)
    (p : Shift (1 : ZMod (3 ^ k)) × Shift (0 : A)) :
    coprodZModPowInl A B hlk p =
      ⟨(1 - mulThreeCast k p.1.val, castPowAddHom hlk p.1.val, p.2.val, 0)⟩ := by rfl

@[simp, grind =] theorem coprodZModPowInr_apply (ℓ k : ℕ)
    (q : Shift (1 : ZMod (3 ^ ℓ)) × Shift (0 : B)) :
    coprodZModPowInr A B ℓ k q = ⟨(0, q.1.val, 0, q.2.val)⟩ := by rfl

theorem coprodZModPowInl_intCast {ℓ k : ℕ} (hlk : ℓ ≤ k) (n : ℤ) (a : A) :
    coprodZModPowInl A B hlk (⟨(n : ZMod (3 ^ k))⟩, ⟨a⟩) =
      ⟨((1 - 3 * n : ZMod (3 ^ (k + 1))), (n : ZMod (3 ^ ℓ)), a, 0)⟩ := by
  simp only [coprodZModPowInl_apply, mulThreeCast_intCast, castPowAddHom_intCast]
end InlInr

section ShiftDesc
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] {c : C}

private lemma coprodZModPow_torsion {ℓ k : ℕ} (hlk : ℓ ≤ k)
    (f : Shift (1 : ZMod (3 ^ k)) × Shift (0 : A) →ₑ Shift c)
    (g : Shift (1 : ZMod (3 ^ ℓ)) × Shift (0 : B) →ₑ Shift c) :
    (3 ^ (k + 1) : ℕ) • ((f (⟨0⟩, ⟨0⟩)).val - (g (⟨0⟩, ⟨0⟩)).val) = 0 ∧
      (3 ^ ℓ : ℕ) • (c - 3 • (g (⟨0⟩, ⟨0⟩)).val) = 0 := by
  have hrl := three_pow_nsmul_eq_of_compat g
  refine ⟨?_, by rw [smul_sub, ← mul_nsmul', ← pow_succ, hrl, sub_self]⟩
  have hk : k + 1 = (k - ℓ) + (ℓ + 1) := by omega
  have hk' : k = (k - ℓ) + ℓ := by omega
  rw [smul_sub, three_pow_nsmul_eq_of_compat f, hk, pow_add, mul_nsmul', hrl, ← mul_nsmul',
    ← pow_add, ← hk', sub_self]

private def coprodZModPowShiftDesc {ℓ k : ℕ} (hlk : ℓ ≤ k)
    (f : Shift (1 : ZMod (3 ^ k)) × Shift (0 : A) →ₑ Shift c)
    (g : Shift (1 : ZMod (3 ^ ℓ)) × Shift (0 : B) →ₑ Shift c) :
    Shift ((0 : ZMod (3 ^ (k + 1))), (1 : ZMod (3 ^ ℓ)), (0 : A), (0 : B)) →ₑ Shift c :=
  let p := (f (⟨0⟩, ⟨0⟩)).val; let r := (g (⟨0⟩, ⟨0⟩)).val
  have ht := coprodZModPow_torsion hlk f g
  let φ₁ := zmodPowAddHom (p - r) ht.1; let φ₂ := zmodPowAddHom (c - 3 • r) ht.2
  let h₁ := prod4AddHom φ₁ φ₂ (prodShiftSndHom f) (prodShiftSndHom g)
  (Shift.homEquiv ((0 : ZMod (3 ^ (k + 1))), (1 : ZMod (3 ^ ℓ)), (0 : A), (0 : B)) c).symm
    ⟨(r, h₁), by
      change 3 • r + (φ₁ 0 + φ₂ 1 + prodShiftSndHom f 0 + prodShiftSndHom g 0) = c
      rw [map_zero φ₁, map_zero, map_zero, zmodPowAddHom_apply_one (c - 3 • r) ht.2]; abel⟩

private lemma coprodZModPowShiftDesc_spec {ℓ k : ℕ} (hlk : ℓ ≤ k)
    (f : Shift (1 : ZMod (3 ^ k)) × Shift (0 : A) →ₑ Shift c)
    (g : Shift (1 : ZMod (3 ^ ℓ)) × Shift (0 : B) →ₑ Shift c) :
    (coprodZModPowShiftDesc hlk f g).comp (coprodZModPowInl A B hlk) = f ∧
      (coprodZModPowShiftDesc hlk f g).comp (coprodZModPowInr A B ℓ k) = g ∧
      ∀ q : Shift ((0 : ZMod (3 ^ (k + 1))), (1 : ZMod (3 ^ ℓ)), (0 : A), (0 : B)) →ₑ Shift c,
        q.comp (coprodZModPowInl A B hlk) = f → q.comp (coprodZModPowInr A B ℓ k) = g →
          q = coprodZModPowShiftDesc hlk f g := by
  refine ⟨?_, ?_, fun q hq₁ hq₂ ↦ ?_⟩
  · have ht := coprodZModPow_torsion hlk f g
    apply DFunLike.coe_injective; funext ⟨⟨n⟩, ⟨a⟩⟩; apply Shift.ext
    simp only [Hom.comp_apply, coprodZModPowInl_apply, coprodZModPowShiftDesc,
      Shift.homEquiv_symm_apply, prod4AddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_zero,
      add_zero]
    change (g (⟨0⟩, ⟨0⟩)).val + ((1 - mulThreeCast k n).val • ((f (⟨0⟩, ⟨0⟩)).val -
      (g (⟨0⟩, ⟨0⟩)).val) + (castPowAddHom hlk n).val • (c - 3 • (g (⟨0⟩, ⟨0⟩)).val) +
      prodShiftSndHom f a) = (f (⟨n⟩, ⟨a⟩)).val
    rw [zmodPow_one_sub_mulThreeCast_smul _ ht.1 n, zmodPow_castPow_smul hlk _ ht.2 n,
      prodShift_val_eq f n a, zmodAddHom_apply_eq k (prodShiftFstHom f) n, prodShift_fst_one_eq f]
    simp only [smul_sub]; abel
  · apply DFunLike.coe_injective; funext ⟨⟨m⟩, ⟨b⟩⟩; apply Shift.ext
    simp only [Hom.comp_apply, coprodZModPowInr_apply, coprodZModPowShiftDesc,
      Shift.homEquiv_symm_apply, prod4AddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_zero,
      zero_add, add_zero]
    change (g (⟨0⟩, ⟨0⟩)).val + (m.val • (c - 3 • (g (⟨0⟩, ⟨0⟩)).val) + prodShiftSndHom g b) =
      (g (⟨m⟩, ⟨b⟩)).val
    rw [← prodShift_fst_one_eq g, ← zmodAddHom_apply_eq ℓ (prodShiftFstHom g) m,
      prodShift_val_eq g m b, add_assoc]
  · have hqg (m : ZMod (3 ^ ℓ)) (b : B) : (q ⟨(0, m, 0, b)⟩).val = (g (⟨m⟩, ⟨b⟩)).val := by
      simpa using congrArg Shift.val (DFunLike.congr_fun hq₂ (⟨m⟩, ⟨b⟩))
    have hqf (a : A) : (q ⟨(1, 0, a, 0)⟩).val = (f (⟨0⟩, ⟨a⟩)).val := by
      simpa using congrArg Shift.val (DFunLike.congr_fun hq₁ (⟨0⟩, ⟨a⟩))
    have hq0 : (q ⟨0⟩).val = (g (⟨0⟩, ⟨0⟩)).val := hqg 0 0
    refine shift_prod4_ext (by rw [hq0]; simp [coprodZModPowShiftDesc])
      (fun n ↦ ?_) (fun m ↦ ?_) (fun a ↦ ?_) (fun b ↦ by
        rw [hqg 0 b, hq0]
        simp [coprodZModPowShiftDesc, prod4AddHom, prodShiftSndHom, prodShiftHom])
    · rw [show (n, (0 : ZMod (3 ^ ℓ)), (0 : A), (0 : B)) =
          n.val • ((1 : ZMod (3 ^ (k + 1))), (0 : ZMod (3 ^ ℓ)), (0 : A), (0 : B)) by ext <;> simp,
        shift_hom_nsmul_val q, hq0, hqf 0]
      simp [coprodZModPowShiftDesc, prod4AddHom]; rfl
    · rw [show ((0 : ZMod (3 ^ (k + 1))), m, (0 : A), (0 : B)) =
          m.val • ((0 : ZMod (3 ^ (k + 1))), (1 : ZMod (3 ^ ℓ)), (0 : A), (0 : B)) by ext <;> simp,
        shift_hom_nsmul_val q, hq0, hqg 1 0,
        show (g (⟨1⟩, ⟨0⟩)).val - (g (⟨0⟩, ⟨0⟩)).val = prodShiftFstHom g 1 from rfl,
        prodShift_fst_one_eq g]
      simp [coprodZModPowShiftDesc, prod4AddHom]; rfl
    · rw [show ((0 : ZMod (3 ^ (k + 1))), (0 : ZMod (3 ^ ℓ)), a, (0 : B)) =
          (1, 0, a, 0) - (1, 0, 0, 0) by ext <;> simp, shift_hom_sub_val q, hq0, hqf a, hqf 0]
      simp [coprodZModPowShiftDesc, prod4AddHom, prodShiftSndHom, prodShiftHom]
end ShiftDesc

section Univ
variable {A B E : Type*} [AddCommGroup A] [AddCommGroup B] [EllipticGroup E]

/-- Universal morphism `_{(0, 1, 0, 0)} (ℤ/3^{k+1}ℤ × ℤ/3^ℓℤ × A × B) →ₑ E` for Proposition 4. -/
def coprodZModPowDesc {ℓ k : ℕ} (hlk : ℓ ≤ k)
    (f : Shift (1 : ZMod (3 ^ k)) × Shift (0 : A) →ₑ E)
    (g : Shift (1 : ZMod (3 ^ ℓ)) × Shift (0 : B) →ₑ E) :
    Shift ((0 : ZMod (3 ^ (k + 1))), (1 : ZMod (3 ^ ℓ)), (0 : A), (0 : B)) →ₑ E :=
  coprodDescOfShift (g (⟨0⟩, ⟨0⟩)) (fun {c} ↦ coprodZModPowShiftDesc hlk (c := c)) f g

@[simp] theorem coprodZModPowDesc_comp_inl {ℓ k : ℕ} (hlk : ℓ ≤ k)
    (f : Shift (1 : ZMod (3 ^ k)) × Shift (0 : A) →ₑ E)
    (g : Shift (1 : ZMod (3 ^ ℓ)) × Shift (0 : B) →ₑ E) :
    (coprodZModPowDesc hlk f g).comp (coprodZModPowInl A B hlk) = f :=
  (coprodDescOfShift_spec _ _ (g (⟨0⟩, ⟨0⟩)) (fun {c} ↦ coprodZModPowShiftDesc hlk (c := c))
    (fun {c} ↦ coprodZModPowShiftDesc_spec hlk (c := c)) f g).1

@[simp] theorem coprodZModPowDesc_comp_inr {ℓ k : ℕ} (hlk : ℓ ≤ k)
    (f : Shift (1 : ZMod (3 ^ k)) × Shift (0 : A) →ₑ E)
    (g : Shift (1 : ZMod (3 ^ ℓ)) × Shift (0 : B) →ₑ E) :
    (coprodZModPowDesc hlk f g).comp (coprodZModPowInr A B ℓ k) = g :=
  (coprodDescOfShift_spec _ _ (g (⟨0⟩, ⟨0⟩)) (fun {c} ↦ coprodZModPowShiftDesc hlk (c := c))
    (fun {c} ↦ coprodZModPowShiftDesc_spec hlk (c := c)) f g).2.1

/-- **Section 10, Proposition 4**: Universal property of
`(_1 (ℤ/3^kℤ) × _0 A) ⨿ (_1 (ℤ/3^ℓℤ) × _0 B)` for `ℓ ≤ k`. -/
theorem existsUnique_coprodZModPow {ℓ k : ℕ} (hlk : ℓ ≤ k)
    (f : Shift (1 : ZMod (3 ^ k)) × Shift (0 : A) →ₑ E)
    (g : Shift (1 : ZMod (3 ^ ℓ)) × Shift (0 : B) →ₑ E) :
    ∃! h : Shift ((0 : ZMod (3 ^ (k + 1))), (1 : ZMod (3 ^ ℓ)), (0 : A), (0 : B)) →ₑ E,
      h.comp (coprodZModPowInl A B hlk) = f ∧ h.comp (coprodZModPowInr A B ℓ k) = g :=
  ⟨coprodZModPowDesc hlk f g,
    ⟨coprodZModPowDesc_comp_inl hlk f g, coprodZModPowDesc_comp_inr hlk f g⟩,
    (coprodDescOfShift_spec _ _ (g (⟨0⟩, ⟨0⟩)) (fun {c} ↦ coprodZModPowShiftDesc hlk (c := c))
      (fun {c} ↦ coprodZModPowShiftDesc_spec hlk (c := c)) f g).2.2⟩
end Univ

/-- **Section 10, Proposition 4 (`EllGrpCat`)**: `_{(0, 1, 0, 0)} (ℤ/3^{k+1}ℤ × ℤ/3^ℓℤ × A × B)`
is a colimit binary cofan for `_1 (ℤ/3^kℤ) × _0 A` and `_1 (ℤ/3^ℓℤ) × _0 B` in `EllGrpCat`. -/
def coprodZModPowIsColimit {ℓ k : ℕ} (hlk : ℓ ≤ k) (A B : Type u) [AddCommGroup A]
    [AddCommGroup B] :
    IsColimit (BinaryCofan.mk (EllGrpCat.ofHom (coprodZModPowInl A B hlk))
      (EllGrpCat.ofHom (coprodZModPowInr A B ℓ k))) :=
  coprodIsColimitOf (coprodZModPowInl A B hlk) (coprodZModPowInr A B ℓ k)
    (coprodZModPowDesc hlk) (coprodZModPowDesc_comp_inl hlk)
    (coprodZModPowDesc_comp_inr hlk) (existsUnique_coprodZModPow hlk)

end Prop4

end Coproducts

end Shift

/-! ### Section 11: Automorphism Groups of Elliptic Groups -/

section Automorphisms

/-- The group of automorphisms of an elliptic group `S`. -/
abbrev AutE (S : Type*) [EllipticGroup S] : Type _ := S ≃ₑ S

/-- Group structure on `AutE S` by composition `(e₁ * e₂) x = e₁ (e₂ x)`. -/
instance instGroupAutE (S : Type*) [EllipticGroup S] : Group (AutE S) where
  mul e₁ e₂ := e₂.trans e₁; one := Equiv.refl S; inv := Equiv.symm
  mul_assoc _ _ _ := rfl; one_mul _ := rfl; mul_one _ := rfl
  inv_mul_cancel e := DFunLike.coe_injective (funext fun x ↦ e.symm_apply_apply x)

namespace AutE
variable {S : Type*} [EllipticGroup S]

theorem ext {e₁ e₂ : AutE S} (h : ∀ x : S, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h
theorem mul_def (e₁ e₂ : AutE S) : e₁ * e₂ = e₂.trans e₁ := by rfl
theorem one_def : (1 : AutE S) = Equiv.refl S := by rfl
theorem inv_def (e : AutE S) : e⁻¹ = e.symm := by rfl
theorem coe_mul (e₁ e₂ : AutE S) : ⇑(e₁ * e₂) = e₁ ∘ e₂ := by rfl
theorem coe_one : ⇑(1 : AutE S) = id := by rfl
theorem coe_inv (e : AutE S) : ⇑e⁻¹ = e.symm := by rfl
@[simp, grind =] theorem mul_apply (e₁ e₂ : AutE S) (x : S) : (e₁ * e₂) x = e₁ (e₂ x) := by rfl
@[simp, grind =] theorem one_apply (x : S) : (1 : AutE S) x = x := by rfl
@[simp, grind =] theorem inv_apply (e : AutE S) (x : S) : e⁻¹ x = e.symm x := by rfl
end AutE

/-- The subgroup `3A = {3 • x | x : A}` of an additive abelian group `A`. -/
def threeSMulSubgroup (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := {a : A | ∃ x : A, 3 • x = a}
  zero_mem' := ⟨0, smul_zero 3⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, smul_add 3 x y⟩
  neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, smul_neg 3 x⟩

@[simp, grind =] theorem mem_threeSMulSubgroup {A : Type*} [AddCommGroup A] {a : A} :
    a ∈ threeSMulSubgroup A ↔ ∃ x : A, 3 • x = a := by rfl

section ExactSequence
variable {A : Type*} [AddCommGroup A]

/-- The inclusion `β : Ann₃(A) →* AutE (_c A)` sending `a ↦ (x ↦ a + x)`. -/
def autShiftBeta (c : A) :
    Multiplicative (AddSubgroup.torsionBy A (3 : ℤ)) →* AutE (Shift c) where
  toFun a := (Shift.equivEquiv c c).symm
    ⟨(a.toAdd.1, AddEquiv.refl A), by
      have ha : ((3 : ℕ) : ℤ) • a.toAdd.1 = 0 := a.toAdd.2
      rw [natCast_zsmul] at ha; dsimp only; rw [ha, zero_add, AddEquiv.coe_refl, id_eq]⟩
  map_one' := AutE.ext fun ⟨x⟩ ↦ Shift.ext (by simp [Shift.equivEquiv_symm_apply])
  map_mul' _ _ := AutE.ext fun ⟨x⟩ ↦ Shift.ext (by simp [Shift.equivEquiv_symm_apply, add_assoc])

@[simp, grind =] theorem autShiftBeta_apply (c : A)
    (a : Multiplicative (AddSubgroup.torsionBy A (3 : ℤ))) (x : Shift c) :
    (autShiftBeta c a x).val = a.toAdd.1 + x.val := by rfl

/-- The linear-part homomorphism `α : AutE (_c A) →* Multiplicative (AddAut A)` sending
`f₀ + f₁ ↦ f₁`. -/
def autShiftAlpha (c : A) : AutE (Shift c) →* Multiplicative (AddAut A) where
  toFun e := Multiplicative.ofAdd ((Shift.equivEquiv c c e).1.2)
  map_one' := Multiplicative.toAdd.injective (AddEquiv.ext fun x ↦ by
    simp only [toAdd_ofAdd, Shift.equivEquiv_apply_snd, AutE.one_apply, sub_zero, toAdd_one,
      AddAut.zero_apply])
  map_mul' e₁ e₂ := Multiplicative.toAdd.injective (AddEquiv.ext fun x ↦ by
    simp only [toAdd_ofAdd, Shift.equivEquiv_apply_snd, AutE.mul_apply, toAdd_mul, AddAut.add_apply]
    let g₁ := (Shift.equivEquiv c c e₁).1.2
    have h₁ (z : A) : g₁ z = (e₁ ⟨z⟩).val - (e₁ ⟨0⟩).val := rfl
    change (e₁ ⟨(e₂ ⟨x⟩).val⟩).val - (e₁ ⟨(e₂ ⟨0⟩).val⟩).val = g₁ ((e₂ ⟨x⟩).val - (e₂ ⟨0⟩).val)
    rw [map_sub g₁, h₁, h₁]; abel)

@[simp, grind =] theorem autShiftAlpha_apply (c : A) (e : AutE (Shift c)) (x : A) :
    (autShiftAlpha c e).toAdd x = (e ⟨x⟩).val - (e ⟨0⟩).val := by rfl

/-- The obstruction map `η : Multiplicative (AddAut A) → A / 3A` sending `g ↦ ⟦c - g c⟧`. -/
def autShiftEta (c : A) (g : Multiplicative (AddAut A)) : A ⧸ threeSMulSubgroup A :=
  QuotientAddGroup.mk (c - g.toAdd c)

@[simp, grind =] theorem autShiftEta_def (c : A) (g : Multiplicative (AddAut A)) :
    autShiftEta c g = QuotientAddGroup.mk (c - g.toAdd c) := by rfl

/-- **Section 11, Proposition (injectivity of `β`)**: `autShiftBeta c` is injective. -/
theorem autShiftBeta_injective (c : A) : Function.Injective (autShiftBeta c) := fun _ _ h ↦ by
  have h0 := congrArg Shift.val (DFunLike.congr_fun h ⟨0⟩)
  simp only [autShiftBeta_apply, add_zero] at h0
  exact Multiplicative.toAdd.injective (Subtype.ext h0)

/-- **Section 11, Proposition (exactness at `AutE`)**:
`range (autShiftBeta c) = ker (autShiftAlpha c)`. -/
theorem range_autShiftBeta_eq_ker_autShiftAlpha (c : A) :
    (autShiftBeta c).range = (autShiftAlpha c).ker := by
  ext e; constructor
  · rintro ⟨a, rfl⟩; rw [MonoidHom.mem_ker]; apply Multiplicative.toAdd.injective; ext x
    simp [autShiftAlpha_apply, autShiftBeta_apply]
  · intro he; rw [MonoidHom.mem_ker] at he
    have hlin (x : A) : (e ⟨x⟩).val = (e ⟨0⟩).val + x := by
      have hx := congrArg (fun g : Multiplicative (AddAut A) ↦ g.toAdd x) he
      simp only [autShiftAlpha_apply, toAdd_one, AddAut.zero_apply] at hx
      exact eq_add_of_sub_eq' hx
    have h3 : (3 : ℤ) • (e ⟨0⟩).val = 0 := by
      have hc := Shift.hom_compat e.toHom
      simp only [Equiv.coe_toHom] at hc; rw [hlin c, add_sub_cancel_left] at hc
      rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, natCast_zsmul]
      exact add_right_cancel (hc.trans (zero_add c).symm)
    exact ⟨Multiplicative.ofAdd ⟨(e ⟨0⟩).val, h3⟩, AutE.ext fun ⟨x⟩ ↦ Shift.ext (hlin x).symm⟩

/-- Set-level formulation of exactness at `AutE (_c A)`. -/
theorem set_range_autShiftBeta_eq_ker_autShiftAlpha (c : A) :
    Set.range (autShiftBeta c) = ((autShiftAlpha c).ker : Set (AutE (Shift c))) := by
  rw [← range_autShiftBeta_eq_ker_autShiftAlpha c]; rfl

/-- **Section 11, Proposition (exactness at `Aut A`)**:
`g ∈ range (autShiftAlpha c)` iff `autShiftEta c g = 0`. -/
theorem mem_range_autShiftAlpha_iff (c : A) (g : Multiplicative (AddAut A)) :
    g ∈ (autShiftAlpha c).range ↔ autShiftEta c g = 0 := by
  constructor
  · rintro ⟨e, rfl⟩
    rw [autShiftEta_def, QuotientAddGroup.eq_zero_iff, mem_threeSMulSubgroup]
    exact ⟨(e ⟨0⟩).val, eq_sub_of_add_eq (Shift.hom_compat e.toHom)⟩
  · intro hg
    rw [autShiftEta_def, QuotientAddGroup.eq_zero_iff, mem_threeSMulSubgroup] at hg
    obtain ⟨f₀, hf₀⟩ := hg
    refine ⟨(Shift.equivEquiv c c).symm ⟨(f₀, g.toAdd), by rw [hf₀]; abel⟩, ?_⟩
    apply Multiplicative.toAdd.injective; ext x
    simp [autShiftAlpha_apply, Shift.equivEquiv_symm_apply]

/-- Set-level formulation of exactness at `Aut(A)`. -/
theorem range_autShiftAlpha_eq (c : A) :
    Set.range (autShiftAlpha c) = {g : Multiplicative (AddAut A) | autShiftEta c g = 0} := by
  ext g; exact mem_range_autShiftAlpha_iff c g
end ExactSequence

/-! #### Corollary (i): `AutE (_0 A) ≃* Ann₃(A) ⋊ Aut(A)` -/

section CorollaryI
variable (A : Type*) [AddCommGroup A]

private lemma autShiftZero_val_mem_torsion (e : AutE (Shift (0 : A))) :
    (3 : ℤ) • (e ⟨0⟩).val = 0 := by
  have hc := Shift.hom_compat e.toHom; simp only [Equiv.coe_toHom, sub_self, add_zero] at hc
  rwa [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, natCast_zsmul]

/-- Action of `Multiplicative (AddAut A)` on `Multiplicative (AddSubgroup.torsionBy A 3)` by
`(g, a) ↦ g a`. -/
def autShiftAction :
    Multiplicative (AddAut A) →* MulAut (Multiplicative (AddSubgroup.torsionBy A (3 : ℤ))) where
  toFun g :=
    have hmap (e : A ≃+ A) (t : AddSubgroup.torsionBy A (3 : ℤ)) : (3 : ℤ) • e t.1 = 0 := by
      have ht : (3 : ℤ) • t.1 = 0 := t.2; rw [← map_zsmul e (3 : ℤ) t.1, ht, map_zero]
    { toFun t := Multiplicative.ofAdd ⟨g.toAdd t.toAdd.1, hmap g.toAdd t.toAdd⟩
      invFun t := Multiplicative.ofAdd ⟨g.toAdd.symm t.toAdd.1, hmap g.toAdd.symm t.toAdd⟩
      left_inv t := Multiplicative.toAdd.injective (Subtype.ext (g.toAdd.symm_apply_apply _))
      right_inv t := Multiplicative.toAdd.injective (Subtype.ext (g.toAdd.apply_symm_apply _))
      map_mul' _ _ := Multiplicative.toAdd.injective (Subtype.ext (map_add g.toAdd _ _)) }
  map_one' := by ext t; rfl
  map_mul' _ _ := by ext t; rfl

@[simp, grind =] theorem autShiftAction_apply (g : Multiplicative (AddAut A))
    (t : Multiplicative (AddSubgroup.torsionBy A (3 : ℤ))) :
    ((autShiftAction A g t).toAdd : A) = g.toAdd t.toAdd.1 := by rfl

/-- Splitting homomorphism `Multiplicative (AddAut A) →* AutE (_0 A)` sending `g ↦ (x ↦ g x)`. -/
def autShiftZeroSection : Multiplicative (AddAut A) →* AutE (Shift (0 : A)) where
  toFun g := (Shift.equivEquiv (0 : A) (0 : A)).symm ⟨(0, g.toAdd), by simp⟩
  map_one' := AutE.ext fun ⟨x⟩ ↦ Shift.ext (by simp [Shift.equivEquiv_symm_apply])
  map_mul' _ _ := AutE.ext fun ⟨x⟩ ↦ Shift.ext (by simp [Shift.equivEquiv_symm_apply])

@[simp, grind =] theorem autShiftZeroSection_apply (g : Multiplicative (AddAut A))
    (x : Shift (0 : A)) : (autShiftZeroSection A g x).val = g.toAdd x.val := by
  change 0 + g.toAdd x.val = g.toAdd x.val; exact zero_add _

theorem autShiftAlpha_comp_autShiftZeroSection :
    (autShiftAlpha (0 : A)).comp (autShiftZeroSection A) = MonoidHom.id _ :=
  MonoidHom.ext fun _ ↦ Multiplicative.toAdd.injective <| AddEquiv.ext fun _ ↦ by
    simp [autShiftAlpha_apply, autShiftZeroSection_apply]

/-- **Section 11, Corollary (i)**: `AutE (_0 A) ≃* Ann₃(A) ⋊ Aut(A)`. -/
def autShiftZeroMulEquiv :
    AutE (Shift (0 : A)) ≃*
      Multiplicative (AddSubgroup.torsionBy A (3 : ℤ)) ⋊[autShiftAction A]
        Multiplicative (AddAut A) where
  toFun e :=
    ⟨Multiplicative.ofAdd ⟨(e ⟨0⟩).val, autShiftZero_val_mem_torsion A e⟩,
      autShiftAlpha (0 : A) e⟩
  invFun p := autShiftBeta (0 : A) p.left * autShiftZeroSection A p.right
  left_inv e := AutE.ext fun ⟨x⟩ ↦ Shift.ext <| by
    simp only [AutE.mul_apply, autShiftBeta_apply, autShiftZeroSection_apply,
      autShiftAlpha_apply, toAdd_ofAdd]; abel
  right_inv p := SemidirectProduct.ext
    (Multiplicative.toAdd.injective (Subtype.ext <| by simp))
    (Multiplicative.toAdd.injective (AddEquiv.ext fun _ ↦ by simp))
  map_mul' e₁ e₂ := SemidirectProduct.ext
    (Multiplicative.toAdd.injective (Subtype.ext <| by
      simp only [AutE.mul_apply, SemidirectProduct.mul_left, toAdd_mul, AddSubgroup.coe_add,
        toAdd_ofAdd, autShiftAction_apply, autShiftAlpha_apply]
      change (e₁ ⟨(e₂ ⟨0⟩).val⟩).val = (e₁ ⟨0⟩).val + ((e₁ ⟨(e₂ ⟨0⟩).val⟩).val - (e₁ ⟨0⟩).val)
      abel))
    (map_mul (autShiftAlpha (0 : A)) e₁ e₂)

@[simp] theorem autShiftZeroMulEquiv_apply (e : AutE (Shift (0 : A))) :
    (autShiftZeroMulEquiv A e).left.toAdd.1 = (e ⟨0⟩).val := by rfl

@[simp] theorem autShiftZeroMulEquiv_apply_right (e : AutE (Shift (0 : A))) :
    (autShiftZeroMulEquiv A e).right = autShiftAlpha (0 : A) e := by rfl

@[simp] theorem autShiftZeroMulEquiv_symm_apply
    (p : Multiplicative (AddSubgroup.torsionBy A (3 : ℤ)) ⋊[autShiftAction A]
      Multiplicative (AddAut A)) (x : Shift (0 : A)) :
    ((autShiftZeroMulEquiv A).symm p x).val = p.left.toAdd.1 + p.right.toAdd x.val := by
  change (autShiftBeta (0 : A) p.left (autShiftZeroSection A p.right x)).val = _
  rw [autShiftBeta_apply, autShiftZeroSection_apply]
end CorollaryI

/-! #### Corollary (ii): `AutE (_{e₁} ℤⁿ)` and Congruence Subgroup of `GLₙ(ℤ)` -/

section CorollaryII
variable (n : ℕ)

/-- Canonical group isomorphism `GL (Fin n) ℤ ≃* Multiplicative (AddAut (Fin n → ℤ))`. -/
def glIntEquivAddAut :
    Matrix.GeneralLinearGroup (Fin n) ℤ ≃* Multiplicative (AddAut (Fin n → ℤ)) :=
  (Matrix.GeneralLinearGroup.toLin (n := Fin n) (R := ℤ)).trans
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ (Fin n → ℤ)).trans
      { toFun f := Multiplicative.ofAdd f.toAddEquiv
        invFun g := g.toAdd.toIntLinearEquiv
        left_inv f := LinearEquiv.toAddEquiv_toIntLinearEquiv f
        right_inv _ := Multiplicative.toAdd.injective (AddEquiv.toIntLinearEquiv_toAddEquiv _)
        map_mul' f₁ f₂ := Multiplicative.toAdd.injective (AddEquiv.ext fun x ↦ by
          change (f₁ * f₂) x = f₁ (f₂ x); exact mul_apply_eq_comp f₁ f₂ x) })

@[simp, grind =] theorem glIntEquivAddAut_apply (M : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (v : Fin n → ℤ) :
    (glIntEquivAddAut n M).toAdd v = Matrix.mulVec (M : Matrix (Fin n) (Fin n) ℤ) v := by rfl

section NeZeroN
variable [NeZero n]

private theorem mem_range_autShiftAlpha_glIntEquivAddAut_iff
    (M : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    glIntEquivAddAut n M ∈ (autShiftAlpha (Pi.single 0 (1 : ℤ) : Fin n → ℤ)).range ↔
      (M 0 0 : ℤ) ≡ 1 [ZMOD 3] ∧ ∀ i : Fin n, i ≠ 0 → (M i 0 : ℤ) ≡ 0 [ZMOD 3] := by
  let e₁ : Fin n → ℤ := Pi.single 0 (1 : ℤ)
  rw [mem_range_autShiftAlpha_iff, autShiftEta_def, QuotientAddGroup.eq_zero_iff,
    mem_threeSMulSubgroup, show (glIntEquivAddAut n M).toAdd e₁ =
      (M : Matrix (Fin n) (Fin n) ℤ).col 0 by
      rw [glIntEquivAddAut_apply]; exact Matrix.mulVec_single_one _ 0]
  constructor
  · rintro ⟨x, hx⟩; refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [Int.modEq_iff_dvd]; exact ⟨x 0, by simpa [e₁, zsmul_eq_mul] using (congrFun hx 0).symm⟩
    · rw [Int.modEq_iff_dvd, zero_sub]
      exact ⟨x i, by simpa [e₁, hi, zsmul_eq_mul] using (congrFun hx i).symm⟩
  · rintro ⟨h00, hi0⟩
    have hqi (i : Fin n) : ∃ q : ℤ, e₁ i - (M : Matrix (Fin n) (Fin n) ℤ) i 0 = 3 * q := by
      by_cases hi : i = 0
      · subst hi; obtain ⟨q₀, hq₀⟩ := Int.modEq_iff_dvd.mp h00
        exact ⟨q₀, by simpa [e₁] using hq₀⟩
      · have hmod := Int.modEq_iff_dvd.mp (hi0 i hi); rw [zero_sub] at hmod
        obtain ⟨q, hq⟩ := hmod; exact ⟨q, by simp [e₁, hi, hq]⟩
    choose q hq using hqi
    exact ⟨q, funext fun i ↦ by simpa [zsmul_eq_mul] using (hq i).symm⟩

/-- The congruence subgroup of `GL (Fin n) ℤ` consisting of matrices `M` satisfying
`M 0 0 ≡ 1 [ZMOD 3]` and `M i 0 ≡ 0 [ZMOD 3]` for all `i ≠ 0`. -/
def congSubgroupGL : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ) where
  carrier := {M | (M 0 0 : ℤ) ≡ 1 [ZMOD 3] ∧ ∀ i : Fin n, i ≠ 0 → (M i 0 : ℤ) ≡ 0 [ZMOD 3]}
  one_mem' := (mem_range_autShiftAlpha_glIntEquivAddAut_iff n 1).mp (by
    rw [map_one]; exact one_mem _)
  mul_mem' {M N} hM hN := (mem_range_autShiftAlpha_glIntEquivAddAut_iff n (M * N)).mp (by
    rw [map_mul]; exact mul_mem ((mem_range_autShiftAlpha_glIntEquivAddAut_iff n M).mpr hM)
      ((mem_range_autShiftAlpha_glIntEquivAddAut_iff n N).mpr hN))
  inv_mem' {M} hM := (mem_range_autShiftAlpha_glIntEquivAddAut_iff n M⁻¹).mp (by
    rw [map_inv]; exact inv_mem ((mem_range_autShiftAlpha_glIntEquivAddAut_iff n M).mpr hM))

@[simp, grind =] theorem mem_congSubgroupGL {M : Matrix.GeneralLinearGroup (Fin n) ℤ} :
    M ∈ congSubgroupGL n ↔
      (M 0 0 : ℤ) ≡ 1 [ZMOD 3] ∧ ∀ i : Fin n, i ≠ 0 → (M i 0 : ℤ) ≡ 0 [ZMOD 3] := by rfl

theorem autShiftAlpha_free_injective :
    Function.Injective (autShiftAlpha (Pi.single 0 (1 : ℤ) : Fin n → ℤ)) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro e he; rw [← range_autShiftBeta_eq_ker_autShiftAlpha] at he; obtain ⟨t, rfl⟩ := he
  have ht0 : t.toAdd.1 = 0 := funext fun i ↦
    (Int.mul_eq_zero.mp (congrFun t.toAdd.2 i)).resolve_left (by decide)
  rw [show t = 1 from Multiplicative.toAdd.injective (Subtype.ext ht0), map_one]

theorem autShiftEta_free_eq_zero_iff (M : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    autShiftEta (Pi.single 0 (1 : ℤ) : Fin n → ℤ) (glIntEquivAddAut n M) = 0 ↔
      M ∈ congSubgroupGL n := by
  rw [← mem_range_autShiftAlpha_iff, mem_range_autShiftAlpha_glIntEquivAddAut_iff,
    mem_congSubgroupGL]

/-- **Section 11, Corollary (ii)**: `AutE (_{e₁} ℤⁿ) ≃* congSubgroupGL n` for `[NeZero n]`. -/
def autShiftFreeMulEquiv :
    AutE (Shift (Pi.single 0 (1 : ℤ) : Fin n → ℤ)) ≃* congSubgroupGL n where
  toFun e :=
    ⟨(glIntEquivAddAut n).symm (autShiftAlpha _ e), by
      rw [mem_congSubgroupGL, ← mem_range_autShiftAlpha_glIntEquivAddAut_iff,
        MulEquiv.apply_symm_apply]
      exact ⟨e, rfl⟩⟩
  invFun M :=
    let e₁ : Fin n → ℤ := Pi.single 0 (1 : ℤ)
    let f₀ : Fin n → ℤ := fun i ↦ (e₁ i - M.1 i 0) / 3
    have hcompat : 3 • f₀ + (glIntEquivAddAut n M.1).toAdd e₁ = e₁ := by
      rw [glIntEquivAddAut_apply, Matrix.mulVec_single_one]; ext i
      have hdvd : (3 : ℤ) ∣ e₁ i - M.1 i 0 := by
        by_cases hi : i = 0
        · subst hi; simpa [e₁] using Int.modEq_iff_dvd.mp ((mem_congSubgroupGL n).mp M.2).1
        · have hmod := Int.modEq_iff_dvd.mp (((mem_congSubgroupGL n).mp M.2).2 i hi)
          rw [zero_sub] at hmod; simpa [e₁, hi] using hmod
      change (3 : ℤ) * ((e₁ i - M.1 i 0) / 3) + M.1 i 0 = e₁ i
      rw [Int.mul_ediv_cancel' hdvd]; abel
    (Shift.equivEquiv e₁ e₁).symm ⟨(f₀, (glIntEquivAddAut n M.1).toAdd), hcompat⟩
  left_inv e := by
    apply autShiftAlpha_free_injective n; apply Multiplicative.toAdd.injective; ext x
    simp [autShiftAlpha_apply, Shift.equivEquiv_symm_apply]
  right_inv M := Subtype.ext <| by
    apply (glIntEquivAddAut n).injective; rw [MulEquiv.apply_symm_apply]
    apply Multiplicative.toAdd.injective; ext x
    simp [autShiftAlpha_apply, Shift.equivEquiv_symm_apply]
  map_mul' _ _ := Subtype.ext <| by simp only [Subgroup.coe_mul, map_mul]

@[simp] theorem autShiftFreeMulEquiv_apply
    (e : AutE (Shift (Pi.single 0 (1 : ℤ) : Fin n → ℤ))) :
    ((autShiftFreeMulEquiv n e : congSubgroupGL n) : Matrix.GeneralLinearGroup (Fin n) ℤ) =
      (glIntEquivAddAut n).symm (autShiftAlpha _ e) := by rfl
end NeZeroN

end CorollaryII

end Automorphisms

end EllipticGroup

end Papers.arxiv_2201_05553
