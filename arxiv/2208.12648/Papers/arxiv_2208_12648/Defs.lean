/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aslanbek Naziev, "On the independence of
   conditions in the linear mapping definition (revised)", arXiv:2208.12648 (v3),
   https://arxiv.org/abs/2208.12648. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.HomogeneousMap
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.FieldTheory.PrimeField

import Mathlib.Algebra.Algebra.ZMod

/-!
# Preliminaries: Additivity, Homogeneity, Prime Subfields, and Independence

This module defines the fundamental predicates and prime-subfield tools for studying the
(in)dependence of the additivity condition `(A)` and degree-`1` homogeneity condition `(H)` in
the theory of vector spaces over a scalar field `F`.

## Main definitions

- `Papers.«arxiv-2208.12648».IsAdditive`: condition `(A)` for maps `U → V`, with bridges to
  `AddHomClass`, `AddHom` (`→ₙ+`), and `AddMonoidHom` (`→+`) via `IsAdditive.toAddHom` and
  `IsAdditive.toAddMonoidHom`.
- `Papers.«arxiv-2208.12648».primeSubfield` and `Papers.«arxiv-2208.12648».IsPrimeField`: the
  smallest subfield `⊥ : Subfield F` and the predicate `primeSubfield F = ⊤`.
- `Papers.«arxiv-2208.12648».ImpliesAddToHom`, `Papers.«arxiv-2208.12648».ImpliesHomToAdd`, and
  `Papers.«arxiv-2208.12648».ConditionsIndependent`: predicates capturing whether `(A)` implies
  `(H)`, `(H)` implies `(A)`, or neither implication holds over `F`.

## Main results

- `Papers.«arxiv-2208.12648».isLinearMap_iff_isAdditive_and_isHomogeneous`: characterization of
  `IsLinearMap` as `IsAdditive` and `IsHomogeneousMap`, paired with
  `HomogeneousMap.mem_linearSubmodule_iff_isAdditive`.
- `Papers.«arxiv-2208.12648».primeSubfieldRatEquiv`,
  `Papers.«arxiv-2208.12648».primeSubfieldZModEquiv`, and
  `Papers.«arxiv-2208.12648».primeSubfield_iso_rat_or_zmod`: ring isomorphisms identifying
  `primeSubfield F` with `ℚ` or `ZMod p` for prime `p` via `Mathlib.FieldTheory.PrimeField`.
- `Papers.«arxiv-2208.12648».isPrimeField_iff_iso_rat_or_zmod`,
  `Papers.«arxiv-2208.12648».isPrimeField_rat`, and `Papers.«arxiv-2208.12648».isPrimeField_zmod`:
  prime-field classification and prime-field witnesses for `ℚ` and `ZMod p`.

## References

- Aslanbek Naziev, *On the dependence of conditions in the linear mapping definition* (arXiv
  metadata title: *On the independence of conditions in the linear mapping definition (revised)*),
  `arXiv:2208.12648v3` (`main.tex`, Sections 1 and 2.1).
-/

public section

namespace Papers.arxiv_2208_12648

universe u

/-! ### Additivity and Linearity -/

section Additivity

/-- Condition `(A)` (additivity): a map `φ : U → V` satisfies `φ (u₁ + u₂) = φ u₁ + φ u₂`
for all `u₁, u₂ : U`. -/
@[expose] def IsAdditive {U V : Type*} [Add U] [Add V] (φ : U → V) : Prop :=
  ∀ u₁ u₂ : U, φ (u₁ + u₂) = φ u₁ + φ u₂

theorem isAdditive_iff {U V : Type*} [Add U] [Add V] (φ : U → V) :
    IsAdditive φ ↔ ∀ u₁ u₂ : U, φ (u₁ + u₂) = φ u₁ + φ u₂ :=
  Iff.rfl

/-- Every additive homomorphism in an `AddHomClass` satisfies `IsAdditive`. -/
theorem AddHomClass.isAdditive {F U V : Type*} [Add U] [Add V]
    [FunLike F U V] [AddHomClass F U V] (φ : F) : IsAdditive φ :=
  map_add φ

/-- Every `AddMonoidHom` satisfies `IsAdditive`. -/
theorem AddMonoidHom.isAdditive {U V : Type*} [AddZeroClass U] [AddZeroClass V] (φ : U →+ V) :
    IsAdditive φ :=
  AddHomClass.isAdditive φ

/-- Package an additive map as an `AddHom`. -/
def IsAdditive.toAddHom {U V : Type*} [Add U] [Add V]
    {φ : U → V} (hφ : IsAdditive φ) : U →ₙ+ V where
  toFun := φ
  map_add' := hφ

@[simp]
theorem IsAdditive.toAddHom_apply {U V : Type*} [Add U] [Add V]
    {φ : U → V} (hφ : IsAdditive φ) (u : U) :
    hφ.toAddHom u = φ u := by
  rfl

/-- Package an additive map from an `AddZeroClass` into an `AddGroup` as an `AddMonoidHom`. -/
def IsAdditive.toAddMonoidHom {U V : Type*} [AddZeroClass U] [AddGroup V]
    {φ : U → V} (hφ : IsAdditive φ) : U →+ V :=
  AddMonoidHom.mk' φ hφ

@[simp]
theorem IsAdditive.toAddMonoidHom_apply {U V : Type*} [AddZeroClass U] [AddGroup V]
    {φ : U → V} (hφ : IsAdditive φ) (u : U) :
    hφ.toAddMonoidHom u = φ u := by
  rfl

/-- Every `IsLinearMap` satisfies `IsAdditive`. -/
theorem IsLinearMap.isAdditive {R U V : Type*}
    [Semiring R] [AddCommMonoid U] [AddCommMonoid V] [Module R U] [Module R V]
    {φ : U → V} (hφ : IsLinearMap R φ) : IsAdditive φ :=
  hφ.map_add

/-- Every `LinearMap` satisfies `IsAdditive`. -/
theorem LinearMap.isAdditive {R U V : Type*}
    [Semiring R] [AddCommMonoid U] [AddCommMonoid V] [Module R U] [Module R V]
    (L : U →ₗ[R] V) : IsAdditive L :=
  AddHomClass.isAdditive L

/-- A mapping `φ : U → V` between `R`-modules is `R`-linear if and only if it is both additive
and `R`-homogeneous. -/
theorem isLinearMap_iff_isAdditive_and_isHomogeneous {R U V : Type*}
    [Semiring R] [AddCommMonoid U] [AddCommMonoid V] [Module R U] [Module R V]
    (φ : U → V) :
    IsLinearMap R φ ↔ IsAdditive φ ∧ IsHomogeneousMap R φ :=
  ⟨fun h ↦ ⟨h.map_add, h.map_smul⟩, fun ⟨hA, hH⟩ ↦ ⟨hA, hH⟩⟩

/-- A bundled `R`-homogeneous map lies in `HomogeneousMap.linearSubmodule R U V` if and only if
it is additive. -/
theorem HomogeneousMap.mem_linearSubmodule_iff_isAdditive {R U V : Type*}
    [CommSemiring R] [AddCommMonoid U] [AddCommMonoid V] [Module R U] [Module R V]
    (H : HomogeneousMap R U V) :
    H ∈ HomogeneousMap.linearSubmodule R U V ↔ IsAdditive H :=
  HomogeneousMap.mem_linearSubmodule_iff_add R U V

end Additivity

/-! ### Prime Subfield and Prime Fields -/

section PrimeSubfield

/-- The prime subfield of a field `F`, defined as the smallest subfield `⊥ : Subfield F`. -/
@[expose] def primeSubfield (F : Type*) [Field F] : Subfield F :=
  ⊥

theorem primeSubfield_def (F : Type*) [Field F] :
    primeSubfield F = (⊥ : Subfield F) :=
  rfl

@[simp]
theorem primeSubfield_le {F : Type*} [Field F] (S : Subfield F) :
    primeSubfield F ≤ S :=
  bot_le

/-- Every rational cast into `F` belongs to `primeSubfield F`. -/
theorem ratCast_mem_primeSubfield {F : Type*} [Field F] (q : ℚ) :
    (q : F) ∈ primeSubfield F :=
  SubfieldClass.ratCast_mem (primeSubfield F) q

/-- Every integer cast into `F` belongs to `primeSubfield F`. -/
theorem intCast_mem_primeSubfield {F : Type*} [Field F] (n : ℤ) :
    (n : F) ∈ primeSubfield F :=
  intCast_mem (primeSubfield F) n

/-- Every natural number cast into `F` belongs to `primeSubfield F`. -/
theorem natCast_mem_primeSubfield {F : Type*} [Field F] (n : ℕ) :
    (n : F) ∈ primeSubfield F :=
  natCast_mem (primeSubfield F) n

/-- A field `F` is a prime field if it coincides with its prime subfield. -/
@[expose] def IsPrimeField (F : Type*) [Field F] : Prop :=
  primeSubfield F = ⊤

theorem isPrimeField_iff (F : Type*) [Field F] :
    IsPrimeField F ↔ ∀ x : F, x ∈ primeSubfield F := by
  rw [IsPrimeField, SetLike.ext_iff]
  simp only [Subfield.mem_top, iff_true]

/-- `ℚ` is a prime field. -/
theorem isPrimeField_rat : IsPrimeField ℚ :=
  Subsingleton.elim ⊥ ⊤

/-- `ZMod p` is a prime field for every prime `p`. -/
theorem isPrimeField_zmod (p : ℕ) [Fact p.Prime] : IsPrimeField (ZMod p) :=
  Subsingleton.elim ⊥ ⊤

/-- Canonical ring isomorphism from `ℚ` onto the prime subfield of a characteristic-zero field. -/
noncomputable def primeSubfieldRatEquiv (F : Type*) [Field F] [CharZero F] :
    ℚ ≃+* primeSubfield F :=
  (Subfield.botEquivRat F).symm

theorem coe_primeSubfieldRatEquiv_apply (F : Type*) [Field F] [CharZero F] (q : ℚ) :
    ((primeSubfieldRatEquiv F q : primeSubfield F) : F) = (q : F) := by
  rfl

/-- Canonical ring isomorphism from `ZMod p` onto the prime subfield of a field of prime
characteristic `p`. -/
noncomputable def primeSubfieldZModEquiv (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    ZMod p ≃+* primeSubfield F :=
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  (Subfield.botEquivZMod F p).symm

@[simp]
theorem coe_primeSubfieldZModEquiv_apply (F : Type*) [Field F] (p : ℕ) [Fact p.Prime]
    [CharP F p] (x : ZMod p) :
    ((primeSubfieldZModEquiv F p x : primeSubfield F) : F) = ZMod.cast x := by
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  exact Subfield.coe_botEquivZMod_symm_apply p x

/-- The prime subfield of any field `F` is ring-isomorphic either to `ℚ` or to `ZMod p` for some
prime number `p`. -/
theorem primeSubfield_iso_rat_or_zmod (F : Type*) [Field F] :
    Nonempty (ℚ ≃+* primeSubfield F) ∨
      ∃ p : ℕ, Nat.Prime p ∧ Nonempty (ZMod p ≃+* primeSubfield F) := by
  by_cases h0 : ringChar F = 0
  · have : CharP F 0 := ringChar.of_eq h0
    have : CharZero F := CharP.charP_to_charZero F
    exact Or.inl ⟨primeSubfieldRatEquiv F⟩
  · have hp : Nat.Prime (ringChar F) :=
      (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right h0
    have : Fact (ringChar F).Prime := ⟨hp⟩
    exact Or.inr ⟨ringChar F, hp, ⟨primeSubfieldZModEquiv F (ringChar F)⟩⟩

private lemma isPrimeField_of_ringEquiv {K F : Type*} [Field K] [Field F]
    (hK : IsPrimeField K) (e : K ≃+* F) : IsPrimeField F := by
  rw [IsPrimeField, primeSubfield_def, ← Subfield.map_bot e.toRingHom,
    ← primeSubfield_def, hK, ← RingHom.fieldRange_eq_map, SetLike.ext_iff]
  intro x
  simp only [Subfield.mem_top, iff_true]
  exact ⟨e.symm x, e.apply_symm_apply x⟩

/-- A field `F` is a prime field if and only if it is ring-isomorphic to `ℚ` or to `ZMod p` for
some prime number `p`. -/
theorem isPrimeField_iff_iso_rat_or_zmod (F : Type*) [Field F] :
    IsPrimeField F ↔
      Nonempty (ℚ ≃+* F) ∨ ∃ p : ℕ, Nat.Prime p ∧ Nonempty (ZMod p ≃+* F) := by
  constructor
  · intro hpk
    have hTop : primeSubfield F = ⊤ := hpk
    rcases primeSubfield_iso_rat_or_zmod F with h | ⟨p, hp, h⟩
    · obtain ⟨e⟩ := h
      exact Or.inl ⟨(e.trans (RingEquiv.subfieldCongr hTop)).trans Subfield.topEquiv⟩
    · obtain ⟨e⟩ := h
      exact Or.inr ⟨p, hp, ⟨(e.trans (RingEquiv.subfieldCongr hTop)).trans Subfield.topEquiv⟩⟩
  · rintro (h | ⟨p, hp, h⟩)
    · obtain ⟨e⟩ := h
      exact isPrimeField_of_ringEquiv isPrimeField_rat e
    · obtain ⟨e⟩ := h
      have : Fact p.Prime := ⟨hp⟩
      exact isPrimeField_of_ringEquiv (isPrimeField_zmod p) e

end PrimeSubfield

/-! ### Implication and Independence in Vector Spaces over `F` -/

section Independence

/-- Condition `(A)` implies condition `(H)` in the theory of vector spaces over `F`:
every additive map between `F`-vector spaces is `F`-homogeneous. -/
@[expose] def ImpliesAddToHom (F : Type u) [Field F] : Prop :=
  ∀ {U V : Type u} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (φ : U → V), IsAdditive φ → IsHomogeneousMap F φ

theorem impliesAddToHom_iff (F : Type u) [Field F] :
    ImpliesAddToHom F ↔
      ∀ {U V : Type u} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
        (φ : U → V), IsAdditive φ → IsHomogeneousMap F φ :=
  Iff.rfl

/-- Condition `(H)` implies condition `(A)` in the theory of vector spaces over `F`:
every `F`-homogeneous map between `F`-vector spaces is additive. -/
@[expose] def ImpliesHomToAdd (F : Type u) [Field F] : Prop :=
  ∀ {U V : Type u} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (φ : U → V), IsHomogeneousMap F φ → IsAdditive φ

theorem impliesHomToAdd_iff (F : Type u) [Field F] :
    ImpliesHomToAdd F ↔
      ∀ {U V : Type u} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
        (φ : U → V), IsHomogeneousMap F φ → IsAdditive φ :=
  Iff.rfl

/-- Conditions `(A)` and `(H)` are independent in the theory of vector spaces over `F`:
neither implies the other. -/
@[expose] def ConditionsIndependent (F : Type u) [Field F] : Prop :=
  ¬ ImpliesAddToHom F ∧ ¬ ImpliesHomToAdd F

theorem conditionsIndependent_iff (F : Type u) [Field F] :
    ConditionsIndependent F ↔ ¬ ImpliesAddToHom F ∧ ¬ ImpliesHomToAdd F :=
  Iff.rfl

end Independence

end Papers.arxiv_2208_12648

end
