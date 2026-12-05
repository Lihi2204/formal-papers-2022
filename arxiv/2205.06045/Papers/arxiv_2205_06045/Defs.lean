module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Filimoshina, Dmitry Shirokov, "On
   generalization of Lipschitz groups and spin groups", arXiv:2205.06045,
   https://arxiv.org/abs/2205.06045, DOI: https://doi.org/10.1002/mma.8530. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06045.Subspaces

import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading

/-!
# Representations, Stabilizer Subgroups, and Norm-Type Subgroups

This module defines the adjoint representation `ad`, the twisted adjoint representation
`twistedAd`, the stabilizer subgroups `gammaAdj` (`Γ(S)`) and `gammaCheck` (`Γ̌(S)`), and the
core parity and norm-type subgroups `scalarUnits`, `centerUnits`, `pPlus`, `pPlusMinus`, `pGroup`,
`aGroup`, `aPlusMinus`, `bGroup`, `bPlusMinus`, `qGroup`, and `qPlusMinus`.

## Main declarations

* `Papers.arxiv_2205_06045.ad` and `twistedAd`: the adjoint and twisted adjoint representations.
* `Papers.arxiv_2205_06045.gammaAdj` and `gammaCheck`: stabilizer subgroups `Γ(S)` and `Γ̌(S)`.
* `Papers.arxiv_2205_06045.scalarUnits`, `centerUnits`, `pPlus`, `pPlusMinus`, `pGroup`.
* `Papers.arxiv_2205_06045.aGroup`, `aPlusMinus`, `bGroup`, `bPlusMinus`, `qGroup`, `qPlusMinus`.

## Source correspondence

Corresponds to the definitions of the adjoint/twisted adjoint representations, stabilizer
subgroups, and norm-type subgroups in `wileyNJD-Doc.tex` (Sections 1–5).
-/

public section

namespace Papers.arxiv_2205_06045

open CliffordAlgebra

/-! ### Adjoint and twisted adjoint representations -/

section Representations

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (Q : QuadraticForm R M)

/-- The adjoint representation `ad T U = T * U * T⁻¹` of `(CliffordAlgebra Q)ˣ` by
`R`-algebra automorphisms. -/
def ad (T : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q ≃ₐ[R] CliffordAlgebra Q where
  toFun U := (T : CliffordAlgebra Q) * U * ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
  invFun U := ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * U * (T : CliffordAlgebra Q)
  left_inv U := by
    dsimp only
    rw [mul_assoc, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one,
      ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv U := by
    dsimp only
    rw [mul_assoc, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one,
      ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  map_mul' U V := by
    calc (T : CliffordAlgebra Q) * (U * V) * ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
        = (T : CliffordAlgebra Q) * U * (((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
            (T : CliffordAlgebra Q)) * V *
            ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
          simp only [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, mul_assoc]
      _ = ((T : CliffordAlgebra Q) * U * ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) *
            ((T : CliffordAlgebra Q) * V *
              ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) := by
          simp only [mul_assoc]
  map_add' U V := by simp only [mul_add, add_mul]
  commutes' r := by
    rw [← Algebra.commutes r (T : CliffordAlgebra Q), mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, mul_one]

@[simp]
theorem ad_apply (T : (CliffordAlgebra Q)ˣ) (U : CliffordAlgebra Q) :
    ad Q T U =
      (T : CliffordAlgebra Q) * U * ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
  rfl

@[simp]
theorem ad_symm_eq_inv (T : (CliffordAlgebra Q)ˣ) : (ad Q T).symm = ad Q T⁻¹ := by
  ext U
  rfl

@[simp]
theorem ad_one : ad Q 1 = AlgEquiv.refl := by
  ext U
  simp

theorem ad_mul (T₁ T₂ : (CliffordAlgebra Q)ˣ) :
    ad Q (T₁ * T₂) = (ad Q T₂).trans (ad Q T₁) := by
  ext U
  simp only [AlgEquiv.trans_apply, ad_apply, Units.val_mul, mul_inv_rev, mul_assoc]

/-- The twisted adjoint representation `twistedAd T U = involute T * U * T⁻¹` of
`(CliffordAlgebra Q)ˣ` by `R`-linear automorphisms. -/
def twistedAd (T : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q ≃ₗ[R] CliffordAlgebra Q where
  toFun U := involute (T : CliffordAlgebra Q) * U *
    ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
  invFun U := involute ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * U *
    (T : CliffordAlgebra Q)
  left_inv U := by
    dsimp only
    rw [mul_assoc, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one,
      ← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul]
  right_inv U := by
    dsimp only
    rw [mul_assoc, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one,
      ← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul]
  map_add' U V := by simp only [mul_add, add_mul]
  map_smul' r U := by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

@[simp]
theorem twistedAd_apply (T : (CliffordAlgebra Q)ˣ) (U : CliffordAlgebra Q) :
    twistedAd Q T U = involute (T : CliffordAlgebra Q) * U *
      ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
  rfl

@[simp]
theorem twistedAd_symm_eq_inv (T : (CliffordAlgebra Q)ˣ) :
    (twistedAd Q T).symm = twistedAd Q T⁻¹ := by
  ext U
  apply (twistedAd Q T).injective
  simp only [LinearEquiv.apply_symm_apply, twistedAd_apply, inv_inv]
  rw [mul_assoc, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one,
    ← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul]

@[simp]
theorem twistedAd_one : twistedAd Q 1 = LinearEquiv.refl R (CliffordAlgebra Q) := by
  ext U
  simp

theorem twistedAd_mul (T₁ T₂ : (CliffordAlgebra Q)ˣ) :
    twistedAd Q (T₁ * T₂) = (twistedAd Q T₂).trans (twistedAd Q T₁) := by
  ext U
  simp only [LinearEquiv.trans_apply, twistedAd_apply, Units.val_mul, map_mul, mul_inv_rev,
    mul_assoc]

end Representations

/-! ### Stabilizer subgroups `Γ(S)` and `Γ̌(S)` -/

section Stabilizers

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (Q : QuadraticForm K V)

/-- The stabilizer subgroup `Γ(S) = {T ∈ C^× | ∀ u ∈ S, ad Q T u ∈ S}` preserving a subspace
`S` under the adjoint representation. -/
def gammaAdj (S : Submodule K (CliffordAlgebra Q)) : Subgroup (CliffordAlgebra Q)ˣ where
  carrier := {T | ∀ u ∈ S, ad Q T u ∈ S}
  mul_mem' {T₁ T₂} h₁ h₂ u hu := by
    rw [ad_mul, AlgEquiv.trans_apply]
    exact h₁ _ (h₂ u hu)
  one_mem' u hu := by simpa using hu
  inv_mem' {T} hT u hu := by
    let f : S →ₗ[K] S :=
      { toFun := fun v ↦ ⟨ad Q T v.1, hT v.1 v.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add (ad Q T) x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (map_smul (ad Q T) r x.1) }
    have hf_inj : Function.Injective f := fun _ _ hxy ↦
      Subtype.ext ((ad Q T).injective (congrArg Subtype.val hxy))
    obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hf_inj ⟨u, hu⟩
    have hv' : ad Q T v.1 = u := congrArg Subtype.val hv
    have heq : ad Q T⁻¹ u = v.1 := by
      rw [← ad_symm_eq_inv]
      exact (ad Q T).symm_apply_eq.mpr hv'.symm
    rw [heq]
    exact v.2

variable {Q} in
@[simp]
theorem mem_gammaAdj_iff {S : Submodule K (CliffordAlgebra Q)} {T : (CliffordAlgebra Q)ˣ} :
    T ∈ gammaAdj Q S ↔ ∀ u ∈ S, ad Q T u ∈ S := by
  rfl

/-- The stabilizer subgroup `Γ̌(S) = {T ∈ C^× | ∀ u ∈ S, twistedAd Q T u ∈ S}` preserving a
subspace `S` under the twisted adjoint representation. -/
def gammaCheck (S : Submodule K (CliffordAlgebra Q)) : Subgroup (CliffordAlgebra Q)ˣ where
  carrier := {T | ∀ u ∈ S, twistedAd Q T u ∈ S}
  mul_mem' {T₁ T₂} h₁ h₂ u hu := by
    rw [twistedAd_mul, LinearEquiv.trans_apply]
    exact h₁ _ (h₂ u hu)
  one_mem' u hu := by simpa using hu
  inv_mem' {T} hT u hu := by
    let f : S →ₗ[K] S :=
      { toFun := fun v ↦ ⟨twistedAd Q T v.1, hT v.1 v.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add (twistedAd Q T) x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (map_smul (twistedAd Q T) r x.1) }
    have hf_inj : Function.Injective f := fun _ _ hxy ↦
      Subtype.ext ((twistedAd Q T).injective (congrArg Subtype.val hxy))
    obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hf_inj ⟨u, hu⟩
    have hv' : twistedAd Q T v.1 = u := congrArg Subtype.val hv
    have heq : twistedAd Q T⁻¹ u = v.1 := by
      rw [← twistedAd_symm_eq_inv]
      exact (twistedAd Q T).symm_apply_eq.mpr hv'.symm
    rw [heq]
    exact v.2

variable {Q} in
@[simp]
theorem mem_gammaCheck_iff {S : Submodule K (CliffordAlgebra Q)} {T : (CliffordAlgebra Q)ˣ} :
    T ∈ gammaCheck Q S ↔ ∀ u ∈ S, twistedAd Q T u ∈ S := by
  rfl

end Stabilizers

/-! ### Central, parity, and norm subgroups -/

section ParityAndNormGroups

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (Q : QuadraticForm R M)

/-- The central unit subgroup `Z^×` of invertible central elements of `CliffordAlgebra Q`. -/
def centerUnits : Subgroup (CliffordAlgebra Q)ˣ where
  carrier := {T | (T : CliffordAlgebra Q) ∈ Subalgebra.center R (CliffordAlgebra Q)}
  mul_mem' {T₁ T₂} h₁ h₂ := by
    change ((T₁ * T₂ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈
      Subalgebra.center R (CliffordAlgebra Q)
    rw [Units.val_mul]
    exact Subalgebra.mul_mem _ h₁ h₂
  one_mem' := Subalgebra.one_mem (Subalgebra.center R (CliffordAlgebra Q))
  inv_mem' {T} hT := by
    have hTc : (T : CliffordAlgebra Q) ∈ Subalgebra.center R (CliffordAlgebra Q) := hT
    change ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈
      Subalgebra.center R (CliffordAlgebra Q)
    rw [Subalgebra.mem_center_iff]
    intro x
    calc x * ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
        = ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
            ((T : CliffordAlgebra Q) * x) *
            ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
            (x * (T : CliffordAlgebra Q)) *
            ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
          rw [Subalgebra.mem_center_iff.mp hTc x]
      _ = ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * x := by
          rw [mul_assoc, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

variable {Q} in
@[simp]
theorem mem_centerUnits_iff {T : (CliffordAlgebra Q)ˣ} :
    T ∈ centerUnits Q ↔ (T : CliffordAlgebra Q) ∈ Subalgebra.center R (CliffordAlgebra Q) := by
  rfl

private lemma antiMul_inv_mem_center (f : CliffordAlgebra Q → CliffordAlgebra Q)
    (hf1 : f 1 = 1) (hfm : ∀ a b, f (a * b) = f b * f a) {T : (CliffordAlgebra Q)ˣ}
    (hT : f (T : CliffordAlgebra Q) * T ∈ Subalgebra.center R (CliffordAlgebra Q)) :
    f ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
        ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈
      Subalgebra.center R (CliffordAlgebra Q) := by
  have hunit : IsUnit (f (T : CliffordAlgebra Q)) :=
    ⟨⟨f T, f (T⁻¹ : (CliffordAlgebra Q)ˣ),
      by rw [← hfm, ← Units.val_mul, inv_mul_cancel, Units.val_one, hf1],
      by rw [← hfm, ← Units.val_mul, mul_inv_cancel, Units.val_one, hf1]⟩, rfl⟩
  have hcomm : (T : CliffordAlgebra Q) * f T = f T * T := by
    calc (T : CliffordAlgebra Q) * f T
        = (T : CliffordAlgebra Q) * f T * ((T : CliffordAlgebra Q) *
            ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) := by simp [← Units.val_mul]
      _ = (T : CliffordAlgebra Q) * (f T * T) *
            ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by simp only [mul_assoc]
      _ = (f T * T) * ((T : CliffordAlgebra Q) *
            ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) := by
          rw [Subalgebra.mem_center_iff.mp hT T, mul_assoc]
      _ = f T * T := by simp [← Units.val_mul]
  let z : (CliffordAlgebra Q)ˣ := hunit.unit * T
  have hz_inv : z⁻¹ ∈ centerUnits Q := (centerUnits Q).inv_mem (by simpa [z] using hT)
  have hinv_eq : (z⁻¹ : (CliffordAlgebra Q)ˣ) =
      (⟨f (T⁻¹ : (CliffordAlgebra Q)ˣ), f T,
        by rw [← hfm, ← Units.val_mul, mul_inv_cancel, Units.val_one, hf1],
        by rw [← hfm, ← Units.val_mul, inv_mul_cancel, Units.val_one, hf1]⟩ * T⁻¹ :
        (CliffordAlgebra Q)ˣ) := by
    apply inv_eq_of_mul_eq_one_right
    apply Units.ext
    change (f (T : CliffordAlgebra Q) * T) *
      (f ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
        ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) = 1
    rw [← hcomm]
    calc (T : CliffordAlgebra Q) * f T *
          (f ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
            ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))
        = (T : CliffordAlgebra Q) * (f T * f (T⁻¹ : (CliffordAlgebra Q)ˣ)) *
            ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by simp only [mul_assoc]
      _ = 1 := by
          rw [← hfm, ← Units.val_mul, inv_mul_cancel, Units.val_one, hf1, mul_one,
            ← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [mem_centerUnits_iff] at hz_inv
  simpa [hinv_eq] using hz_inv

/-- The group `A = {T ∈ C^× | reverse T * T ∈ Z^×}`. -/
def aGroup : Subgroup (CliffordAlgebra Q)ˣ where
  carrier := {T | reverse (T : CliffordAlgebra Q) * T ∈ Subalgebra.center R (CliffordAlgebra Q)}
  mul_mem' {T₁ T₂} h₁ h₂ := by
    have h₁c : reverse (T₁ : CliffordAlgebra Q) * T₁ ∈ Subalgebra.center R (CliffordAlgebra Q) := h₁
    change reverse ((T₁ * T₂ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
      ((T₁ * T₂ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈
      Subalgebra.center R (CliffordAlgebra Q)
    rw [Units.val_mul, reverse.map_mul, mul_assoc,
      ← mul_assoc _ (T₁ : CliffordAlgebra Q), ← Subalgebra.mem_center_iff.mp h₁c T₂, ← mul_assoc]
    exact Subalgebra.mul_mem _ h₂ h₁
  one_mem' := by simp
  inv_mem' {T} hT :=
    antiMul_inv_mem_center Q reverse reverse.map_one (fun a b ↦ reverse.map_mul a b) hT

variable {Q} in
@[simp]
theorem mem_aGroup_iff {T : (CliffordAlgebra Q)ˣ} :
    T ∈ aGroup Q ↔
      reverse (T : CliffordAlgebra Q) * T ∈ Subalgebra.center R (CliffordAlgebra Q) := by
  rfl

/-- The group `B = {T ∈ C^× | star T * T ∈ Z^×}`. -/
def bGroup : Subgroup (CliffordAlgebra Q)ˣ where
  carrier := {T | star (T : CliffordAlgebra Q) * T ∈ Subalgebra.center R (CliffordAlgebra Q)}
  mul_mem' {T₁ T₂} h₁ h₂ := by
    have h₁c : star (T₁ : CliffordAlgebra Q) * T₁ ∈ Subalgebra.center R (CliffordAlgebra Q) := h₁
    change star ((T₁ * T₂ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
      ((T₁ * T₂ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈
      Subalgebra.center R (CliffordAlgebra Q)
    rw [Units.val_mul, star_mul, mul_assoc,
      ← mul_assoc _ (T₁ : CliffordAlgebra Q), ← Subalgebra.mem_center_iff.mp h₁c T₂, ← mul_assoc]
    exact Subalgebra.mul_mem _ h₂ h₁
  one_mem' := by simp
  inv_mem' {T} hT :=
    antiMul_inv_mem_center Q star (star_one (CliffordAlgebra Q)) star_mul hT

variable {Q} in
@[simp]
theorem mem_bGroup_iff {T : (CliffordAlgebra Q)ˣ} :
    T ∈ bGroup Q ↔ star (T : CliffordAlgebra Q) * T ∈ Subalgebra.center R (CliffordAlgebra Q) := by
  rfl

section ParityGroups

variable [Invertible (2 : R)]

/-- The even invertible subgroup `P^+ = C^{(0)×}`. -/
def pPlus : Subgroup (CliffordAlgebra Q)ˣ where
  carrier := {T | (T : CliffordAlgebra Q) ∈ evenOdd Q 0}
  mul_mem' {T₁ T₂} h₁ h₂ := by
    change ↑(T₁ * T₂) ∈ evenOdd Q 0
    rw [Units.val_mul, ← zero_add (0 : ZMod 2)]
    exact evenOdd_mul_le Q 0 0 (Submodule.mul_mem_mul h₁ h₂)
  one_mem' := one_le_evenOdd_zero Q (Submodule.mem_one.mpr ⟨1, map_one _⟩)
  inv_mem' {T} hT := by
    change ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ evenOdd Q 0
    rw [← involute_eq_self_iff]
    have hmul : involute ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
        (T : CliffordAlgebra Q) = 1 := by
      rw [← involute_eq_self_iff.mpr hT, ← map_mul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, map_one]
    calc involute ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
        = (involute ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
            (T : CliffordAlgebra Q)) *
            ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
          simp [mul_assoc, ← Units.val_mul]
      _ = ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by rw [hmul, one_mul]

variable {Q} in
@[simp]
theorem mem_pPlus_iff {T : (CliffordAlgebra Q)ˣ} :
    T ∈ pPlus Q ↔ (T : CliffordAlgebra Q) ∈ evenOdd Q 0 := by
  rfl

/-- The parity-homogeneous invertible subgroup `P^± = C^{(0)×} ∪ C^{(1)×}`. -/
def pPlusMinus : Subgroup (CliffordAlgebra Q)ˣ where
  carrier := {T | (T : CliffordAlgebra Q) ∈ evenOdd Q 0 ∨ (T : CliffordAlgebra Q) ∈ evenOdd Q 1}
  mul_mem' {T₁ T₂} h₁ h₂ := by
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · left
      rw [Units.val_mul, ← zero_add (0 : ZMod 2)]
      exact evenOdd_mul_le Q 0 0 (Submodule.mul_mem_mul h₁ h₂)
    · right
      rw [Units.val_mul, ← zero_add (1 : ZMod 2)]
      exact evenOdd_mul_le Q 0 1 (Submodule.mul_mem_mul h₁ h₂)
    · right
      rw [Units.val_mul, ← add_zero (1 : ZMod 2)]
      exact evenOdd_mul_le Q 1 0 (Submodule.mul_mem_mul h₁ h₂)
    · left
      rw [Units.val_mul, show (0 : ZMod 2) = 1 + 1 from rfl]
      exact evenOdd_mul_le Q 1 1 (Submodule.mul_mem_mul h₁ h₂)
  one_mem' := Or.inl (one_le_evenOdd_zero Q (Submodule.mem_one.mpr ⟨1, map_one _⟩))
  inv_mem' {T} hT := by
    rcases hT with h₀ | h₁
    · exact Or.inl ((pPlus Q).inv_mem h₀)
    · right
      change ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ evenOdd Q 1
      rw [← involute_eq_neg_iff]
      have hmul : involute ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          (T : CliffordAlgebra Q) = -1 := by
        calc involute ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
              (T : CliffordAlgebra Q)
            = -(involute ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
                involute (T : CliffordAlgebra Q)) := by
              rw [involute_eq_neg_iff.mpr h₁, mul_neg, neg_neg]
          _ = -1 := by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      calc involute ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
          = (involute ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
              (T : CliffordAlgebra Q)) *
              ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
            simp [mul_assoc, ← Units.val_mul]
        _ = -((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by rw [hmul, neg_one_mul]

variable {Q} in
@[simp]
theorem mem_pPlusMinus_iff {T : (CliffordAlgebra Q)ˣ} :
    T ∈ pPlusMinus Q ↔
      (T : CliffordAlgebra Q) ∈ evenOdd Q 0 ∨ (T : CliffordAlgebra Q) ∈ evenOdd Q 1 := by
  rfl

variable {Q} in
theorem mem_pPlusMinus_iff_involute {T : (CliffordAlgebra Q)ˣ} :
    T ∈ pPlusMinus Q ↔
      involute (T : CliffordAlgebra Q) = T ∨ involute (T : CliffordAlgebra Q) = -T := by
  rw [mem_pPlusMinus_iff, involute_eq_self_iff, involute_eq_neg_iff]

/-- The group `P = Z^× (C^{(0)×} ∪ C^{(1)×}) = Z^× P^±`. -/
def pGroup : Subgroup (CliffordAlgebra Q)ˣ :=
  centerUnits Q ⊔ pPlusMinus Q

theorem pGroup_def : pGroup Q = centerUnits Q ⊔ pPlusMinus Q := by
  rfl

variable {Q} in
theorem mem_pGroup_iff {T : (CliffordAlgebra Q)ˣ} :
    T ∈ pGroup Q ↔ ∃ W ∈ centerUnits Q, ∃ U ∈ pPlusMinus Q, T = W * U := by
  rw [pGroup_def, Subgroup.sup_eq_closure]
  refine ⟨fun hT ↦ ?_, ?_⟩
  · induction hT using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with hW | hU
      · exact ⟨x, hW, 1, (pPlusMinus Q).one_mem, (mul_one x).symm⟩
      · exact ⟨1, (centerUnits Q).one_mem, x, hU, (one_mul x).symm⟩
    | one => exact ⟨1, (centerUnits Q).one_mem, 1, (pPlusMinus Q).one_mem, (mul_one 1).symm⟩
    | mul x y _ _ hx hy =>
      obtain ⟨W₁, hW₁, U₁, hU₁, rfl⟩ := hx
      obtain ⟨W₂, hW₂, U₂, hU₂, rfl⟩ := hy
      have hcomm : U₁ * W₂ = W₂ * U₁ := by
        apply Units.ext
        simpa [Units.val_mul] using
          Subalgebra.mem_center_iff.mp (mem_centerUnits_iff.mp hW₂) (U₁ : CliffordAlgebra Q)
      refine ⟨W₁ * W₂, (centerUnits Q).mul_mem hW₁ hW₂,
        U₁ * U₂, (pPlusMinus Q).mul_mem hU₁ hU₂, ?_⟩
      calc (W₁ * U₁) * (W₂ * U₂) = W₁ * (U₁ * W₂) * U₂ := by simp only [mul_assoc]
        _ = (W₁ * W₂) * (U₁ * U₂) := by rw [hcomm]; simp only [mul_assoc]
    | inv x _ hx =>
      obtain ⟨W, hW, U, hU, rfl⟩ := hx
      have hcomm : U⁻¹ * W⁻¹ = W⁻¹ * U⁻¹ := by
        apply Units.ext
        simpa [Units.val_mul] using
          Subalgebra.mem_center_iff.mp (mem_centerUnits_iff.mp ((centerUnits Q).inv_mem hW))
            ((U⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
      refine ⟨W⁻¹, (centerUnits Q).inv_mem hW, U⁻¹, (pPlusMinus Q).inv_mem hU, ?_⟩
      rw [mul_inv_rev, hcomm]
  · rintro ⟨W, hW, U, hU, rfl⟩
    exact Subgroup.mul_mem _
      (Subgroup.subset_closure (Set.mem_union_left _ hW))
      (Subgroup.subset_closure (Set.mem_union_right _ hU))

/-- The group `Q = {T ∈ P | reverse T * T ∈ Z^×}`. -/
def qGroup : Subgroup (CliffordAlgebra Q)ˣ :=
  pGroup Q ⊓ aGroup Q

theorem qGroup_def : qGroup Q = pGroup Q ⊓ aGroup Q := by
  rfl

variable {Q} in
@[simp]
theorem mem_qGroup_iff {T : (CliffordAlgebra Q)ˣ} :
    T ∈ qGroup Q ↔ T ∈ pGroup Q ∧ T ∈ aGroup Q := by
  rfl

end ParityGroups

end ParityAndNormGroups

section FieldGroups

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)

/-- The scalar unit subgroup `C^{0×}` of invertible scalars in `CliffordAlgebra Q`. -/
def scalarUnits : Subgroup (CliffordAlgebra Q)ˣ where
  carrier := {T | (T : CliffordAlgebra Q) ∈ (1 : Submodule K (CliffordAlgebra Q))}
  mul_mem' {T₁ T₂} h₁ h₂ := by
    obtain ⟨r₁, hr₁⟩ := Submodule.mem_one.mp h₁
    obtain ⟨r₂, hr₂⟩ := Submodule.mem_one.mp h₂
    exact Submodule.mem_one.mpr ⟨r₁ * r₂, by rw [map_mul, hr₁, hr₂, Units.val_mul]⟩
  one_mem' := Submodule.mem_one.mpr ⟨1, map_one _⟩
  inv_mem' {T} hT := by
    rcases subsingleton_or_nontrivial (CliffordAlgebra Q) with hsub | hnt
    · exact Submodule.mem_one.mpr ⟨1, Subsingleton.elim _ _⟩
    · obtain ⟨r, hr⟩ := Submodule.mem_one.mp hT
      have hr0 : r ≠ 0 := by
        rintro rfl
        exact T.ne_zero (by simpa using hr.symm)
      refine Submodule.mem_one.mpr ⟨r⁻¹, ?_⟩
      calc algebraMap K (CliffordAlgebra Q) r⁻¹
          = algebraMap K (CliffordAlgebra Q) r⁻¹ *
              ((T : CliffordAlgebra Q) * ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) := by
            simp [← Units.val_mul]
        _ = (algebraMap K (CliffordAlgebra Q) r⁻¹ * algebraMap K (CliffordAlgebra Q) r) *
              ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
            rw [← hr, mul_assoc]
        _ = ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
            rw [← map_mul, inv_mul_cancel₀ hr0, map_one, one_mul]

variable {Q} in
@[simp]
theorem mem_scalarUnits_iff {T : (CliffordAlgebra Q)ˣ} :
    T ∈ scalarUnits Q ↔ (T : CliffordAlgebra Q) ∈ (1 : Submodule K (CliffordAlgebra Q)) := by
  rfl

private lemma antiMul_inv_mem_one (f : CliffordAlgebra Q → CliffordAlgebra Q)
    (hf1 : f 1 = 1) (hfm : ∀ a b, f (a * b) = f b * f a) {T : (CliffordAlgebra Q)ˣ}
    (hT : f (T : CliffordAlgebra Q) * T ∈ (1 : Submodule K (CliffordAlgebra Q))) :
    f ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
        ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈
      (1 : Submodule K (CliffordAlgebra Q)) := by
  rcases subsingleton_or_nontrivial (CliffordAlgebra Q) with hsub | hnt
  · exact Submodule.mem_one.mpr ⟨1, Subsingleton.elim _ _⟩
  · obtain ⟨r, hr⟩ := Submodule.mem_one.mp hT
    have hunit : IsUnit (f (T : CliffordAlgebra Q)) :=
      ⟨⟨f T, f (T⁻¹ : (CliffordAlgebra Q)ˣ),
        by rw [← hfm, ← Units.val_mul, inv_mul_cancel, Units.val_one, hf1],
        by rw [← hfm, ← Units.val_mul, mul_inv_cancel, Units.val_one, hf1]⟩, rfl⟩
    have hcomm : (T : CliffordAlgebra Q) * f T = algebraMap K (CliffordAlgebra Q) r := by
      calc (T : CliffordAlgebra Q) * f T
          = (T : CliffordAlgebra Q) * (f T * T) *
              ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
            simp [mul_assoc, ← Units.val_mul]
        _ = algebraMap K (CliffordAlgebra Q) r := by
            rw [← hr, ← Algebra.commutes r (T : CliffordAlgebra Q), mul_assoc, ← Units.val_mul,
              mul_inv_cancel, Units.val_one, mul_one]
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [map_zero] at hr
      exact (hunit.mul T.isUnit).ne_zero hr.symm
    refine Submodule.mem_one.mpr ⟨r⁻¹, ?_⟩
    have hmul : (T : CliffordAlgebra Q) * f T *
        (f ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) = 1 := by
      rw [mul_assoc, ← mul_assoc (f T), ← hfm, ← Units.val_mul, inv_mul_cancel, Units.val_one, hf1,
        one_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hcomm] at hmul
    calc algebraMap K (CliffordAlgebra Q) r⁻¹
        = algebraMap K (CliffordAlgebra Q) r⁻¹ *
            (algebraMap K (CliffordAlgebra Q) r *
              (f ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
                ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))) := by
          rw [hmul, mul_one]
      _ = f ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
            ((T⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hr0, map_one, one_mul]

/-- The group `A_± = {T ∈ C^× | reverse T * T ∈ C^{0×}}`. -/
def aPlusMinus : Subgroup (CliffordAlgebra Q)ˣ where
  carrier := {T | reverse (T : CliffordAlgebra Q) * T ∈ (1 : Submodule K (CliffordAlgebra Q))}
  mul_mem' {T₁ T₂} h₁ h₂ := by
    obtain ⟨r₁, hr₁⟩ := Submodule.mem_one.mp h₁
    obtain ⟨r₂, hr₂⟩ := Submodule.mem_one.mp h₂
    refine Submodule.mem_one.mpr ⟨r₁ * r₂, ?_⟩
    calc algebraMap K (CliffordAlgebra Q) (r₁ * r₂)
        = algebraMap K (CliffordAlgebra Q) r₁ * algebraMap K (CliffordAlgebra Q) r₂ := map_mul _ _ _
      _ = algebraMap K (CliffordAlgebra Q) r₁ *
            (reverse (T₂ : CliffordAlgebra Q) * T₂) := by rw [hr₂]
      _ = reverse (T₂ : CliffordAlgebra Q) *
            (algebraMap K (CliffordAlgebra Q) r₁ * T₂) := by
          rw [← mul_assoc, Algebra.commutes r₁ (reverse (T₂ : CliffordAlgebra Q)), mul_assoc]
      _ = reverse ↑(T₁ * T₂) * ↑(T₁ * T₂) := by
          rw [hr₁, Units.val_mul, reverse.map_mul]; simp only [mul_assoc]
  one_mem' := Submodule.mem_one.mpr ⟨1, by simp⟩
  inv_mem' {T} hT :=
    antiMul_inv_mem_one Q reverse reverse.map_one (fun a b ↦ reverse.map_mul a b) hT

variable {Q} in
@[simp]
theorem mem_aPlusMinus_iff {T : (CliffordAlgebra Q)ˣ} :
    T ∈ aPlusMinus Q ↔
      reverse (T : CliffordAlgebra Q) * T ∈ (1 : Submodule K (CliffordAlgebra Q)) := by
  rfl

/-- The group `B_± = {T ∈ C^× | star T * T ∈ C^{0×}}`. -/
def bPlusMinus : Subgroup (CliffordAlgebra Q)ˣ where
  carrier := {T | star (T : CliffordAlgebra Q) * T ∈ (1 : Submodule K (CliffordAlgebra Q))}
  mul_mem' {T₁ T₂} h₁ h₂ := by
    obtain ⟨r₁, hr₁⟩ := Submodule.mem_one.mp h₁
    obtain ⟨r₂, hr₂⟩ := Submodule.mem_one.mp h₂
    refine Submodule.mem_one.mpr ⟨r₁ * r₂, ?_⟩
    calc algebraMap K (CliffordAlgebra Q) (r₁ * r₂)
        = algebraMap K (CliffordAlgebra Q) r₁ * algebraMap K (CliffordAlgebra Q) r₂ := map_mul _ _ _
      _ = algebraMap K (CliffordAlgebra Q) r₁ *
            (star (T₂ : CliffordAlgebra Q) * T₂) := by rw [hr₂]
      _ = star (T₂ : CliffordAlgebra Q) *
            (algebraMap K (CliffordAlgebra Q) r₁ * T₂) := by
          rw [← mul_assoc, Algebra.commutes r₁ (star (T₂ : CliffordAlgebra Q)), mul_assoc]
      _ = star ↑(T₁ * T₂) * ↑(T₁ * T₂) := by
          rw [hr₁, Units.val_mul, star_mul]; simp only [mul_assoc]
  one_mem' := Submodule.mem_one.mpr ⟨1, by simp⟩
  inv_mem' {T} hT :=
    antiMul_inv_mem_one Q star (star_one (CliffordAlgebra Q)) star_mul hT

variable {Q} in
@[simp]
theorem mem_bPlusMinus_iff {T : (CliffordAlgebra Q)ˣ} :
    T ∈ bPlusMinus Q ↔
      star (T : CliffordAlgebra Q) * T ∈ (1 : Submodule K (CliffordAlgebra Q)) := by
  rfl

/-- The group `Q^± = P^± ∩ A_±`. -/
def qPlusMinus [Invertible (2 : K)] : Subgroup (CliffordAlgebra Q)ˣ :=
  pPlusMinus Q ⊓ aPlusMinus Q

theorem qPlusMinus_def [Invertible (2 : K)] : qPlusMinus Q = pPlusMinus Q ⊓ aPlusMinus Q := by
  rfl

variable {Q} in
@[simp]
theorem mem_qPlusMinus_iff [Invertible (2 : K)] {T : (CliffordAlgebra Q)ˣ} :
    T ∈ qPlusMinus Q ↔ T ∈ pPlusMinus Q ∧ T ∈ aPlusMinus Q := by
  rfl

end FieldGroups

end Papers.arxiv_2205_06045
