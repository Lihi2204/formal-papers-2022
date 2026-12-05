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

public import Papers.arxiv_2208_12648.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# From Additivity to Homogeneity

This module formalizes Section 2.1 of Aslanbek Naziev's paper *On the dependence of conditions in
the linear mapping definition* (arXiv metadata title: *On the independence of conditions in the
linear mapping definition (revised)*; `arXiv:2208.12648v3`), characterizing when additivity `(A)`
implies homogeneity `(H)` for mappings between vector spaces over a field `F`:

- Over a prime field (`primeSubfield F = ⊤`), every additive map between `F`-vector spaces
  commutes with scalar multiplication by elements of `primeSubfield F` via subfield closure
  induction (`map_smul_of_mem_primeSubfield`), hence is `F`-homogeneous and `F`-linear
  (`ImpliesAddToHom F`).
- Over a non-prime field (`¬ IsPrimeField F`), choosing `f ∉ primeSubfield F`, extending `{1, f}`
  to a `primeSubfield F`-basis of `F`, and mapping every basis element to `f` yields an additive
  self-map `F → F` that is neither `F`-homogeneous nor `F`-linear (`¬ ImpliesAddToHom F`).
- Combining both implications proves `ImpliesAddToHom F ↔ IsPrimeField F` under standard Lean
  axioms.

## Main declarations

- `Papers.«arxiv-2208.12648».map_smul_of_mem_primeSubfield`
- `Papers.«arxiv-2208.12648».toPrimeSubfieldLinearMap`
- `Papers.«arxiv-2208.12648».additive_isHomogeneous_of_isPrimeField`
- `Papers.«arxiv-2208.12648».additive_isLinear_of_isPrimeField`
- `Papers.«arxiv-2208.12648».toLinearMapOfIsPrimeField`
- `Papers.«arxiv-2208.12648».impliesAddToHom_of_isPrimeField`
- `Papers.«arxiv-2208.12648».exists_self_additive_not_isHomogeneous_of_not_isPrimeField`
- `Papers.«arxiv-2208.12648».exists_additive_not_isHomogeneous_of_not_isPrimeField`
- `Papers.«arxiv-2208.12648».not_impliesAddToHom_of_not_isPrimeField`
- `Papers.«arxiv-2208.12648».impliesAddToHom_iff_isPrimeField`

## Source correspondence

- `main.tex` (`arXiv:2208.12648v3`), Section 2.1 ("From (A) to (H)",
  lines 108–168):
  - Prime field case (`F = k`): `map_smul_of_mem_primeSubfield`, `toPrimeSubfieldLinearMap`,
    `additive_isHomogeneous_of_isPrimeField`, `additive_isLinear_of_isPrimeField`,
    `toLinearMapOfIsPrimeField`, `impliesAddToHom_of_isPrimeField`.
  - Non-prime field case (`F ≠ k`): `exists_self_additive_not_isHomogeneous_of_not_isPrimeField`,
    `exists_additive_not_isHomogeneous_of_not_isPrimeField`,
    `not_impliesAddToHom_of_not_isPrimeField`.
  - Equivalence: `impliesAddToHom_iff_isPrimeField`.

## References

- Aslanbek Naziev, *On the dependence of conditions in the linear mapping definition* (arXiv
  metadata title: *On the independence of conditions in the linear mapping definition (revised)*),
  `arXiv:2208.12648v3` (`main.tex`, Section 2.1, lines 108–168).
-/

public section

namespace Papers.arxiv_2208_12648

universe u

/-! ### Prime Field Case: Additivity Implies Homogeneity -/

section PrimeFieldCase

/-- Every additive map between `F`-vector spaces commutes with scalar multiplication by any
element of the prime subfield of `F`. -/
theorem map_smul_of_mem_primeSubfield {F : Type*} [Field F]
    {U V : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    {φ : U → V} (hφ : IsAdditive φ) {r : F} (hr : r ∈ primeSubfield F) (u : U) :
    φ (r • u) = r • φ u := by
  have hzero : φ 0 = 0 := by
    have h0 := hφ 0 0
    rw [zero_add] at h0
    exact left_eq_add.mp h0
  have hneg : ∀ w : U, φ (-w) = -φ w := fun w ↦
    eq_neg_of_add_eq_zero_left <| by rw [← hφ (-w) w, neg_add_cancel, hzero]
  rw [primeSubfield_def, ← Subfield.closure_empty] at hr
  refine Subfield.closure_induction (motive := fun x _ ↦ ∀ u : U, φ (x • u) = x • φ u)
    ?_ ?_ ?_ ?_ ?_ ?_ hr u
  · intro x hx
    exact False.elim (Set.notMem_empty x hx)
  · intro w
    simp only [one_smul]
  · intro x y _ _ ihx ihy w
    rw [add_smul, hφ (x • w) (y • w), ihx w, ihy w, ← add_smul]
  · intro x _ ihx w
    rw [neg_smul, hneg (x • w), ihx w, ← neg_smul]
  · intro x _ ihx w
    by_cases hx : x = 0
    · subst hx
      rw [inv_zero, zero_smul, hzero, zero_smul]
    · have h1 := ihx (x⁻¹ • w)
      rw [smul_smul, mul_inv_cancel₀ hx, one_smul] at h1
      rw [← inv_smul_smul₀ hx (φ (x⁻¹ • w)), ← h1]
  · intro x y _ _ ihx ihy w
    rw [mul_smul, ihx (y • w), ihy w, ← mul_smul]

/-- View an additive group homomorphism between `F`-vector spaces as a linear map over the
prime subfield `primeSubfield F`. -/
def toPrimeSubfieldLinearMap {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (φ : U →+ V) : U →ₗ[primeSubfield F] V where
  toFun := φ
  map_add' := φ.map_add
  map_smul' r u := map_smul_of_mem_primeSubfield φ.map_add r.2 u

@[simp, grind =]
theorem toPrimeSubfieldLinearMap_apply {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (φ : U →+ V) (u : U) :
    toPrimeSubfieldLinearMap (F := F) φ u = φ u := by
  rfl

/-- Over a prime field `F`, every additive map between `F`-vector spaces is `F`-homogeneous. -/
theorem additive_isHomogeneous_of_isPrimeField {F : Type*} [Field F]
    (hpk : IsPrimeField F)
    {U V : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    {φ : U → V} (hφ : IsAdditive φ) :
    IsHomogeneousMap F φ :=
  fun r u ↦ map_smul_of_mem_primeSubfield hφ ((isPrimeField_iff F).mp hpk r) u

/-- Over a prime field `F`, every additive map between `F`-vector spaces is `F`-linear. -/
theorem additive_isLinear_of_isPrimeField {F : Type*} [Field F]
    (hpk : IsPrimeField F)
    {U V : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    {φ : U → V} (hφ : IsAdditive φ) :
    IsLinearMap F φ :=
  (isLinearMap_iff_isAdditive_and_isHomogeneous φ).mpr
    ⟨hφ, additive_isHomogeneous_of_isPrimeField hpk hφ⟩

/-- Promote an additive group homomorphism between vector spaces over a prime field `F` to an
`F`-linear map. -/
def toLinearMapOfIsPrimeField {F : Type*} [Field F]
    (hpk : IsPrimeField F)
    {U V : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (φ : U →+ V) : U →ₗ[F] V where
  toFun := φ
  map_add' := φ.map_add
  map_smul' r u := additive_isHomogeneous_of_isPrimeField hpk φ.map_add r u

@[simp, grind =]
theorem toLinearMapOfIsPrimeField_apply {F : Type*} [Field F]
    (hpk : IsPrimeField F)
    {U V : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (φ : U →+ V) (u : U) :
    toLinearMapOfIsPrimeField hpk φ u = φ u := by
  rfl

/-- Over a prime field `F`, condition `(A)` implies condition `(H)` (`ImpliesAddToHom F`). -/
theorem impliesAddToHom_of_isPrimeField {F : Type*} [Field F]
    (hpk : IsPrimeField F) : ImpliesAddToHom F :=
  (impliesAddToHom_iff F).mpr fun _ hφ ↦ additive_isHomogeneous_of_isPrimeField hpk hφ

end PrimeFieldCase

/-! ### Non-Prime Field Case: Counterexamples to Homogeneity -/

section NonPrimeFieldCase

private lemma pair_one_linearIndependent {F : Type*} [Field F]
    {f : F} (hf : f ∉ primeSubfield F) :
    LinearIndependent (primeSubfield F) ![(1 : F), f] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 : s • (1 : F) = (s : F) := mul_one (s : F)
  have h2 : t • f = (t : F) * f := rfl
  have hst' : (s : F) + (t : F) * f = 0 := by rwa [h1, h2] at hst
  by_cases ht : t = 0
  · subst ht
    rw [Subfield.coe_zero, zero_mul, add_zero] at hst'
    exact ⟨Subtype.ext hst', rfl⟩
  · have ht0 : (t : F) ≠ 0 := fun h ↦ ht (Subtype.ext h)
    have hf_eq : f = -(s : F) / (t : F) := by
      refine eq_div_of_mul_eq ht0 ?_
      rw [mul_comm]
      exact eq_neg_of_add_eq_zero_right hst'
    have hf_mem : f ∈ primeSubfield F :=
      hf_eq ▸ (primeSubfield F).div_mem ((primeSubfield F).neg_mem s.2) t.2
    exact False.elim (hf hf_mem)

/-- Over any non-prime field `F`, there exists an additive self-map `φ : F → F` that is neither
`F`-homogeneous nor `F`-linear. -/
theorem exists_self_additive_not_isHomogeneous_of_not_isPrimeField
    {F : Type*} [Field F] (hne : ¬ IsPrimeField F) :
    ∃ φ : F → F, IsAdditive φ ∧ ¬ IsHomogeneousMap F φ ∧ ¬ IsLinearMap F φ := by
  classical
  rw [isPrimeField_iff, not_forall] at hne
  obtain ⟨f, hf⟩ := hne
  have hs : LinearIndepOn (primeSubfield F) id (Set.range ![(1 : F), f]) :=
    (pair_one_linearIndependent hf).linearIndepOn_id
  let B := Module.Basis.extend hs
  let φ : F →ₗ[primeSubfield F] F := B.constr (primeSubfield F) (fun _ ↦ f)
  let i₁ : hs.extend (Set.subset_univ _) := ⟨1, hs.subset_extend _ ⟨0, rfl⟩⟩
  let i₂ : hs.extend (Set.subset_univ _) := ⟨f, hs.subset_extend _ ⟨1, rfl⟩⟩
  have hφ1 : φ 1 = f := by
    calc φ 1 = φ (B i₁) := by rw [Module.Basis.extend_apply_self hs i₁]
      _ = f := B.constr_basis (primeSubfield F) (fun _ ↦ f) i₁
  have hφf : φ f = f := by
    calc φ f = φ (B i₂) := by rw [Module.Basis.extend_apply_self hs i₂]
      _ = f := B.constr_basis (primeSubfield F) (fun _ ↦ f) i₂
  have hNotHom : ¬ IsHomogeneousMap F φ := by
    intro hHom
    have hHomf := hHom f 1
    rw [smul_eq_mul, mul_one, hφf, smul_eq_mul, hφ1] at hHomf
    have hmul : f * (f - 1) = 0 := by
      rw [mul_sub, mul_one, ← hHomf, sub_self]
    rcases mul_eq_zero.mp hmul with hf0 | hf1
    · subst hf0
      exact hf (primeSubfield F).zero_mem
    · have hf1' : f = 1 := sub_eq_zero.mp hf1
      subst hf1'
      exact hf (primeSubfield F).one_mem
  exact ⟨φ, φ.map_add, hNotHom, fun hLin ↦ hNotHom hLin.map_smul⟩

/-- Over any non-prime field `F`, there exist `F`-vector spaces `U` and `V` and an additive map
`φ : U → V` that is neither `F`-homogeneous nor `F`-linear. -/
theorem exists_additive_not_isHomogeneous_of_not_isPrimeField
    {F : Type u} [Field F] (hne : ¬ IsPrimeField F) :
    ∃ (U V : Type u) (_ : AddCommGroup U) (_ : Module F U)
      (_ : AddCommGroup V) (_ : Module F V) (φ : U → V),
      IsAdditive φ ∧ ¬ IsHomogeneousMap F φ ∧ ¬ IsLinearMap F φ := by
  obtain ⟨φ, hφ⟩ := exists_self_additive_not_isHomogeneous_of_not_isPrimeField hne
  exact ⟨F, F, inferInstance, inferInstance, inferInstance, inferInstance, φ, hφ⟩

/-- Over any non-prime field `F`, condition `(A)` does not imply condition `(H)`
(`¬ ImpliesAddToHom F`). -/
theorem not_impliesAddToHom_of_not_isPrimeField {F : Type*} [Field F]
    (hne : ¬ IsPrimeField F) : ¬ ImpliesAddToHom F := by
  intro himp
  obtain ⟨φ, hadd, nhom, _⟩ := exists_self_additive_not_isHomogeneous_of_not_isPrimeField hne
  exact nhom ((impliesAddToHom_iff F).mp himp φ hadd)

/-- In the theory of vector spaces over a field `F`, additivity implies homogeneity if and only
if `F` is a prime field. -/
theorem impliesAddToHom_iff_isPrimeField (F : Type*) [Field F] :
    ImpliesAddToHom F ↔ IsPrimeField F :=
  ⟨fun himp ↦ by_contra fun hne ↦ not_impliesAddToHom_of_not_isPrimeField hne himp,
   impliesAddToHom_of_isPrimeField⟩

end NonPrimeFieldCase

end Papers.arxiv_2208_12648

end
