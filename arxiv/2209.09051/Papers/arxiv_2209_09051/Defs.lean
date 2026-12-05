module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Zhang, Qin Huang, "Derivative
   Descendants and Ascendants of Binary Cyclic Codes, and Derivative Decoding", arXiv:2209.09051
   (v1), https://arxiv.org/abs/2209.09051. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.MinimalCyclicCode
public import PaperLib.NumberTheory.AsymptoticBasis.BinarySupport

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Foundational Definitions for Derivative Descendants and Ascendants

Shared definitions and core API for `arXiv:2209.09051v1` (*"Derivative Descendants of Cyclic Codes
and Derivative Decoding"*, Bin Zhang and Qin Huang), strictly inside
`namespace Papers.«arxiv-2209.09051»`:

1. **Coordinate bijection and extended cyclic shifts**: `coordEquiv` (`Option (Fin n) ≃ K`),
   `extCyclicShiftPerm`, `extCyclicShift`, and parity-extension shift equivariance.
2. **Extended binary cyclic codes**: `IsExtendedCyclicCode`, `extendedCode`, `extendedMinimalCode`,
   `extendedCodeExponentSet`, `exists_genPoly_of_isCyclicCode`, and Mattson–Solomon evaluation on
   `coordEquiv`.
3. **Binary supports and proper coverings**: `Nat.bitSupport` ($W_s$), `properCoveredSet` ($P(s)$),
   `card_bitSupport_two_mul_mod`, and `exponentDeg` ($\mathrm{deg}(S)$).
4. **Directional derivatives, cyclic descendants, and cyclic ascendants**: `directionalDeriv`,
   `cyclicClosure`, `minimalDerivativeDescendant` ($\mathcal{D}_\beta(\mathcal{C})$),
   `cyclicDerivativeDescendant` ($\mathcal{D}(\mathcal{C}, \beta)$), and
   `cyclicDerivativeAscendant` ($\mathcal{A}(\mathcal{C})$).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2209_09051

/-! ### 1. Coordinate bijection and extended cyclic shifts -/

section CoordAndShift

/-- Over a finite field `K` over `ZMod 2` with `Fintype.card K = n + 1` (`n ≠ 0`), `n` is odd so
`(n : ZMod 2) = 1`. -/
theorem natCast_eq_one_of_card_eq_succ {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) :
    (n : ZMod 2) = 1 := by
  have hpow : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
  have hpos : 0 < Module.finrank (ZMod 2) K := by
    by_contra h0
    have hle : Module.finrank (ZMod 2) K = 0 := by omega
    rw [hle, pow_zero] at hpow
    have hn0 : n = 0 := by omega
    exact NeZero.ne n hn0
  have hdvd : 2 ∣ Fintype.card K := by
    rw [hpow]
    exact dvd_pow_self 2 hpos.ne'
  rw [hcard] at hdvd
  obtain ⟨t, ht⟩ := hdvd
  have hmod : n % 2 = 1 := by omega
  rw [← ZMod.natCast_mod, hmod, Nat.cast_one]

/-- Coordinate bijection `Option (Fin n) ≃ K` sending `none ↦ 0` and `some i ↦ α ^ i.1` when
`Fintype.card K = n + 1` and `α` is a primitive `n`-th root of unity. -/
noncomputable def coordEquiv {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) :
    Option (Fin n) ≃ K :=
  Equiv.ofBijective (fun x : Option (Fin n) ↦ match x with | none => 0 | some i => α ^ (i : ℕ))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro x y hxy
      rcases x with _ | i <;> rcases y with _ | j
      · rfl
      · exfalso
        exact pow_ne_zero (j : ℕ) (hα.ne_zero (NeZero.ne n)) hxy.symm
      · exfalso
        exact pow_ne_zero (i : ℕ) (hα.ne_zero (NeZero.ne n)) hxy
      · exact congrArg some (Fin.ext (hα.pow_inj i.2 j.2 hxy)), by
      simp [hcard]⟩)

@[simp]
theorem coordEquiv_none {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) :
    coordEquiv hcard hα none = 0 := (rfl)

@[simp]
theorem coordEquiv_some {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) (i : Fin n) :
    coordEquiv hcard hα (some i) = α ^ (i : ℕ) := (rfl)

@[simp]
theorem coordEquiv_symm_zero {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) :
    (coordEquiv hcard hα).symm 0 = none :=
  (coordEquiv hcard hα).symm_apply_eq.mpr (coordEquiv_none hcard hα).symm

@[simp]
theorem coordEquiv_symm_pow {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) (i : Fin n) :
    (coordEquiv hcard hα).symm (α ^ (i : ℕ)) = some i :=
  (coordEquiv hcard hα).symm_apply_eq.mpr (coordEquiv_some hcard hα i).symm

/-- Extended cyclic shift permutation on `Option (Fin n)` fixing `none` (`∞`) and shifting
`some i` by `TauCeti.cyclicShiftPerm n`. -/
def extCyclicShiftPerm (n : ℕ) : Equiv.Perm (Option (Fin n)) :=
  (TauCeti.cyclicShiftPerm n).optionCongr

theorem extCyclicShiftPerm_def (n : ℕ) :
    extCyclicShiftPerm n = (TauCeti.cyclicShiftPerm n).optionCongr := (rfl)

@[simp]
theorem extCyclicShiftPerm_none (n : ℕ) : extCyclicShiftPerm n none = none := (rfl)

@[simp]
theorem extCyclicShiftPerm_some (n : ℕ) (i : Fin n) :
    extCyclicShiftPerm n (some i) = some (TauCeti.cyclicShiftPerm n i) := (rfl)

@[simp]
theorem extCyclicShiftPerm_symm_none (n : ℕ) : (extCyclicShiftPerm n).symm none = none := (rfl)

@[simp]
theorem extCyclicShiftPerm_symm_some (n : ℕ) (i : Fin n) :
    (extCyclicShiftPerm n).symm (some i) = some ((TauCeti.cyclicShiftPerm n).symm i) := (rfl)

theorem coordEquiv_extCyclicShiftPerm {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) (x : Option (Fin n)) :
    coordEquiv hcard hα (extCyclicShiftPerm n x) = α * coordEquiv hcard hα x := by
  rcases x with _ | i
  · simp
  · simp only [extCyclicShiftPerm_some, coordEquiv_some, TauCeti.cyclicShiftPerm_apply_val]
    conv_rhs => rw [mul_comm, ← pow_succ]
    conv_rhs => rw [← Nat.div_add_mod ((i : ℕ) + 1) n, pow_add, pow_mul, hα.pow_eq_one,
      one_pow, one_mul]

theorem coordEquiv_extCyclicShiftPerm_symm {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) (x : Option (Fin n)) :
    coordEquiv hcard hα ((extCyclicShiftPerm n).symm x) = α⁻¹ * coordEquiv hcard hα x := by
  have h := coordEquiv_extCyclicShiftPerm hcard hα ((extCyclicShiftPerm n).symm x)
  rw [Equiv.apply_symm_apply] at h
  have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne n)
  calc
    coordEquiv hcard hα ((extCyclicShiftPerm n).symm x)
        = α⁻¹ * (α * coordEquiv hcard hα ((extCyclicShiftPerm n).symm x)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hα0, one_mul]
    _ = α⁻¹ * coordEquiv hcard hα x := by rw [← h]

theorem coordEquiv_extCyclicShiftPerm_pow {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) (b : ℕ)
    (x : Option (Fin n)) :
    coordEquiv hcard hα ((extCyclicShiftPerm n ^ b) x) = α ^ b * coordEquiv hcard hα x := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, coordEquiv_extCyclicShiftPerm hcard hα, ih,
      ← mul_assoc, ← pow_succ']

/-- Extended cyclic right-shift linear equivalence on `Option (Fin n) → F`. -/
def extCyclicShift (F : Type*) [Semiring F] (n : ℕ) :
    (Option (Fin n) → F) ≃ₗ[F] (Option (Fin n) → F) :=
  LinearEquiv.funCongrLeft F F (extCyclicShiftPerm n).symm

theorem extCyclicShift_def (F : Type*) [Semiring F] (n : ℕ) :
    extCyclicShift F n = LinearEquiv.funCongrLeft F F (extCyclicShiftPerm n).symm := (rfl)

@[simp]
theorem extCyclicShift_apply {F : Type*} [Semiring F] (n : ℕ) (v : Option (Fin n) → F)
    (x : Option (Fin n)) :
    extCyclicShift F n v x = v ((extCyclicShiftPerm n).symm x) := (rfl)

@[simp]
theorem extCyclicShift_symm_apply {F : Type*} [Semiring F] (n : ℕ) (v : Option (Fin n) → F)
    (x : Option (Fin n)) :
    (extCyclicShift F n).symm v x = v (extCyclicShiftPerm n x) := (rfl)

@[simp]
theorem extCyclicShift_symm_pow_apply {F : Type*} [Semiring F] (n : ℕ) (b : ℕ)
    (v : Option (Fin n) → F) (x : Option (Fin n)) :
    ((extCyclicShift F n).symm ^ b) v x = v ((extCyclicShiftPerm n ^ b) x) := by
  induction b generalizing v with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, extCyclicShift_symm_apply,
      pow_succ', Equiv.Perm.mul_apply]

theorem extCyclicShift_parityExtend {F : Type*} [CommRing F] (n : ℕ) (a : Fin n → F) :
    extCyclicShift F n (TauCeti.parityExtend a) =
      TauCeti.parityExtend (TauCeti.cyclicShift F n a) := by
  ext x
  rcases x with _ | i
  · simp only [extCyclicShift_apply, extCyclicShiftPerm_symm_none, TauCeti.parityExtend_none]
    congr 1
    exact (Equiv.sum_comp (TauCeti.cyclicShiftPerm n).symm a).symm
  · simp [TauCeti.cyclicShift_apply]

theorem extCyclicShift_symm_parityExtend {F : Type*} [CommRing F] (n : ℕ) (a : Fin n → F) :
    (extCyclicShift F n).symm (TauCeti.parityExtend a) =
      TauCeti.parityExtend ((TauCeti.cyclicShiftEquiv F n).symm a) := by
  ext x
  rcases x with _ | i
  · simp only [extCyclicShift_symm_apply, extCyclicShiftPerm_none, TauCeti.parityExtend_none]
    congr 1
    exact (Equiv.sum_comp (TauCeti.cyclicShiftPerm n) a).symm
  · simp [TauCeti.cyclicShiftEquiv_symm_apply]

theorem extCyclicShift_symm_pow_parityExtend {F : Type*} [CommRing F] (n : ℕ) (b : ℕ)
    (a : Fin n → F) :
    ((extCyclicShift F n).symm ^ b) (TauCeti.parityExtend a) =
      TauCeti.parityExtend (((TauCeti.cyclicShiftEquiv F n).symm ^ b) a) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ih,
      extCyclicShift_symm_parityExtend]

theorem extCyclicShift_pow_self {F : Type*} [Semiring F] (n : ℕ) :
    (extCyclicShift F n) ^ n = 1 := by
  have hperm_fwd : (extCyclicShiftPerm n) ^ n = 1 := by
    refine Equiv.ext fun x ↦ ?_
    rcases x with _ | i
    · have hnone : ∀ k : ℕ, (extCyclicShiftPerm n ^ k) none = none := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, extCyclicShiftPerm_none]
      exact hnone n
    · have hpow : ∀ k : ℕ, (extCyclicShiftPerm n ^ k) (some i) =
          some ((TauCeti.cyclicShiftPerm n ^ k) i) := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, extCyclicShiftPerm_some,
            pow_succ', Equiv.Perm.mul_apply]
      rw [hpow n, TauCeti.cyclicShiftPerm_pow_self n]
      rfl
  have hperm_inv : ((extCyclicShiftPerm n).symm ^ n) = 1 := by
    change (extCyclicShiftPerm n)⁻¹ ^ n = 1
    rw [inv_pow, hperm_fwd, inv_one]
  ext v x
  have hfun : ∀ (k : ℕ) (w : Option (Fin n) → F),
      ((extCyclicShift F n) ^ k) w x = w (((extCyclicShiftPerm n).symm ^ k) x) := fun k ↦ by
    induction k with
    | zero => intro w; rfl
    | succ k ih =>
      intro w
      rw [pow_succ, mul_apply_eq_comp, ih, extCyclicShift_apply,
        pow_succ', Equiv.Perm.mul_apply]
  rw [hfun n v, hperm_inv, Equiv.Perm.one_apply]
  rfl

end CoordAndShift

/-! ### 2. Extended binary cyclic codes and exponent-set correspondence -/

section ExtendedCyclicCodes

/-- Every cyclic linear code over a field `F` of length `n ≠ 0` is generated by a polynomial
`g ∣ X ^ n - 1`. -/
theorem exists_genPoly_of_isCyclicCode {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C) :
    ∃ g : F[X], g ∣ X ^ n - 1 ∧ C = TauCeti.cyclicCodeOfGenPoly n g := by
  let Jset : Set F[X] :=
    { f : F[X] | ∃ a ∈ C, (X ^ n - 1 : F[X]) ∣ f - TauCeti.codewordToPoly a }
  have hadd : ∀ {f₁ f₂ : F[X]}, f₁ ∈ Jset → f₂ ∈ Jset → f₁ + f₂ ∈ Jset := by
    rintro f₁ f₂ ⟨a, ha, hda⟩ ⟨b, hb, hdb⟩
    refine ⟨a + b, C.add_mem ha hb, ?_⟩
    rw [map_add, show f₁ + f₂ - (TauCeti.codewordToPoly a + TauCeti.codewordToPoly b) =
      (f₁ - TauCeti.codewordToPoly a) + (f₂ - TauCeti.codewordToPoly b) by ring]
    exact dvd_add hda hdb
  have hsmul : ∀ (c : F) {f : F[X]}, f ∈ Jset → Polynomial.C c * f ∈ Jset := by
    rintro c f ⟨a, ha, hda⟩
    refine ⟨c • a, C.smul_mem c ha, ?_⟩
    rw [map_smul, Algebra.smul_def, Polynomial.algebraMap_eq]
    rw [show Polynomial.C c * f - Polynomial.C c * TauCeti.codewordToPoly a =
      Polynomial.C c * (f - TauCeti.codewordToPoly a) by ring]
    exact dvd_mul_of_dvd_right hda _
  have hX : ∀ {f : F[X]}, f ∈ Jset → Polynomial.X * f ∈ Jset := by
    rintro f ⟨a, ha, hda⟩
    refine ⟨TauCeti.cyclicShift F n a, TauCeti.isCyclicCode_iff.mp hC _ ha, ?_⟩
    rw [TauCeti.codewordToPoly_cyclicShift]
    have hEq : Polynomial.X * f - (Polynomial.X * TauCeti.codewordToPoly a -
          Polynomial.C (a ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) * (X ^ n - 1)) =
        Polynomial.X * (f - TauCeti.codewordToPoly a) +
          Polynomial.C (a ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) * (X ^ n - 1) := by
      ring
    rw [hEq]
    exact dvd_add (dvd_mul_of_dvd_right hda _) (dvd_mul_left _ _)
  let J : Ideal F[X] :=
    { carrier := Jset
      zero_mem' := ⟨0, C.zero_mem, by simp⟩
      add_mem' := hadd
      smul_mem' := fun p f hf ↦ by
        change p * f ∈ Jset
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ => rw [add_mul]; exact hadd hp₁ hp₂
        | monomial m c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc]
          apply hsmul c
          induction m with
          | zero => simpa using hf
          | succ m ih => rw [pow_succ', mul_assoc]; exact hX ih }
  obtain ⟨g, hgJ⟩ := Submodule.IsPrincipal.principal J
  have hgJ' : J = Ideal.span {g} := hgJ
  have hXn_mem : (X ^ n - 1 : F[X]) ∈ J := ⟨0, C.zero_mem, by simp⟩
  have hg_dvd : g ∣ X ^ n - 1 := Ideal.mem_span_singleton.mp (hgJ' ▸ hXn_mem)
  refine ⟨g, hg_dvd, ?_⟩
  ext a
  rw [TauCeti.mem_cyclicCodeOfGenPoly]
  constructor
  · intro ha
    have haJ : TauCeti.codewordToPoly a ∈ J := ⟨a, ha, by simp⟩
    exact Ideal.mem_span_singleton.mp (hgJ' ▸ haJ)
  · intro hdvd
    have haJ : TauCeti.codewordToPoly a ∈ J := hgJ' ▸ (Ideal.mem_span_singleton.mpr hdvd)
    rcases haJ with ⟨b, hb, hdb⟩
    rw [← map_sub] at hdb
    have hzero : TauCeti.codewordToPoly (a - b) = 0 := by
      by_contra hne
      have hdeg := TauCeti.degree_codewordToPoly_lt (a - b)
      have hXn_deg : (X ^ n - 1 : F[X]).degree = (n : WithBot ℕ) := by
        simpa only [Polynomial.C_1] using Polynomial.degree_X_pow_sub_C (NeZero.pos n) (1 : F)
      have hle := Polynomial.degree_le_of_dvd hdb hne
      rw [hXn_deg] at hle
      exact not_le_of_gt hdeg hle
    have hab : a = b := sub_eq_zero.mp (TauCeti.codewordToPoly_injective (by simpa using hzero))
    exact hab ▸ hb

/-- A binary linear code `C ≤ Option (Fin n) → ZMod 2` is an **extended cyclic code** if it lies
in `singleParityCheckCode` and is invariant under `extCyclicShift (ZMod 2) n`. -/
def IsExtendedCyclicCode {n : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))) : Prop :=
  C ≤ TauCeti.singleParityCheckCode (ZMod 2) (Option (Fin n)) ∧
    ∀ v ∈ C, extCyclicShift (ZMod 2) n v ∈ C

theorem isExtendedCyclicCode_def {n : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))) :
    IsExtendedCyclicCode C ↔
      C ≤ TauCeti.singleParityCheckCode (ZMod 2) (Option (Fin n)) ∧
        ∀ v ∈ C, extCyclicShift (ZMod 2) n v ∈ C := Iff.rfl

theorem isExtendedCyclicCode_iff {n : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))) :
    IsExtendedCyclicCode C ↔
      C ≤ TauCeti.singleParityCheckCode (ZMod 2) (Option (Fin n)) ∧
        ∀ v ∈ C, extCyclicShift (ZMod 2) n v ∈ C := Iff.rfl

theorem IsExtendedCyclicCode.le_singleParityCheckCode {n : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} (hC : IsExtendedCyclicCode C) :
    C ≤ TauCeti.singleParityCheckCode (ZMod 2) (Option (Fin n)) := hC.1

theorem IsExtendedCyclicCode.extCyclicShift_mem {n : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} (hC : IsExtendedCyclicCode C)
    {v : Option (Fin n) → ZMod 2} (hv : v ∈ C) :
    extCyclicShift (ZMod 2) n v ∈ C := hC.2 v hv

theorem IsExtendedCyclicCode.extCyclicShift_pow_mem {n : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} (hC : IsExtendedCyclicCode C) (k : ℕ)
    {v : Option (Fin n) → ZMod 2} (hv : v ∈ C) :
    ((extCyclicShift (ZMod 2) n) ^ k) v ∈ C := by
  induction k with
  | zero => simpa using hv
  | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hC.extCyclicShift_mem ih

theorem IsExtendedCyclicCode.extCyclicShift_symm_mem {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} (hC : IsExtendedCyclicCode C)
    {v : Option (Fin n) → ZMod 2} (hv : v ∈ C) :
    (extCyclicShift (ZMod 2) n).symm v ∈ C := by
  have hk : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos n))
  have h1 : (extCyclicShift (ZMod 2) n).symm v =
      ((extCyclicShift (ZMod 2) n) ^ (n - 1)) v := by
    calc (extCyclicShift (ZMod 2) n).symm v
        = (1 : (Option (Fin n) → ZMod 2) ≃ₗ[ZMod 2] (Option (Fin n) → ZMod 2))
            ((extCyclicShift (ZMod 2) n).symm v) := rfl
      _ = ((extCyclicShift (ZMod 2) n) ^ n) ((extCyclicShift (ZMod 2) n).symm v) := by
            rw [extCyclicShift_pow_self]
      _ = ((extCyclicShift (ZMod 2) n) ^ (n - 1) * extCyclicShift (ZMod 2) n)
            ((extCyclicShift (ZMod 2) n).symm v) := by
            conv_lhs => arg 1; arg 2; rw [← hk]
            rw [pow_succ]
      _ = ((extCyclicShift (ZMod 2) n) ^ (n - 1)) v := by
            rw [mul_apply_eq_comp, LinearEquiv.apply_symm_apply]
  rw [h1]
  exact hC.extCyclicShift_pow_mem (n - 1) hv

theorem IsExtendedCyclicCode.extCyclicShift_symm_pow_mem {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} (hC : IsExtendedCyclicCode C) (b : ℕ)
    {v : Option (Fin n) → ZMod 2} (hv : v ∈ C) :
    ((extCyclicShift (ZMod 2) n).symm ^ b) v ∈ C := by
  induction b with
  | zero => simpa using hv
  | succ b ih => rw [pow_succ', mul_apply_eq_comp]; exact hC.extCyclicShift_symm_mem ih

theorem isExtendedCyclicCode_bot (n : ℕ) :
    IsExtendedCyclicCode (⊥ : TauCeti.LinearCode (ZMod 2) (Option (Fin n))) :=
  ⟨bot_le, fun v hv ↦ by
    rw [Submodule.mem_bot] at hv
    rw [hv, map_zero]
    exact Submodule.zero_mem _⟩

theorem isExtendedCyclicCode_singleParityCheckCode (n : ℕ) :
    IsExtendedCyclicCode (TauCeti.singleParityCheckCode (ZMod 2) (Option (Fin n))) := by
  refine ⟨le_rfl, fun v hv ↦ ?_⟩
  rw [TauCeti.mem_singleParityCheckCode] at hv ⊢
  change ∑ x : Option (Fin n), v ((extCyclicShiftPerm n).symm x) = 0
  rw [Equiv.sum_comp (extCyclicShiftPerm n).symm v]
  exact hv

theorem isExtendedCyclicCode_sup {n : ℕ}
    {C D : TauCeti.LinearCode (ZMod 2) (Option (Fin n))}
    (hC : IsExtendedCyclicCode C) (hD : IsExtendedCyclicCode D) :
    IsExtendedCyclicCode (C ⊔ D) := by
  refine ⟨sup_le hC.1 hD.1, fun v hv ↦ ?_⟩
  rcases Submodule.mem_sup.mp hv with ⟨a, ha, b, hb, rfl⟩
  rw [map_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (hC.2 a ha))
    (Submodule.mem_sup_right (hD.2 b hb))

theorem isExtendedCyclicCode_sInf {n : ℕ}
    {S : Set (TauCeti.LinearCode (ZMod 2) (Option (Fin n)))} (hS_ne : S.Nonempty)
    (hS : ∀ C ∈ S, IsExtendedCyclicCode C) :
    IsExtendedCyclicCode (sInf S) := by
  obtain ⟨C₀, hC₀⟩ := hS_ne
  refine ⟨fun v hv ↦ (hS C₀ hC₀).1 (Submodule.mem_sInf.mp hv C₀ hC₀), fun v hv ↦ ?_⟩
  rw [Submodule.mem_sInf] at hv ⊢
  exact fun C hC ↦ (hS C hC).2 v (hv C hC)

/-- Extended binary cyclic code determined by exponent set `S : Finset (ZMod n)`. -/
noncomputable def extendedCode {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ} (α : K)
    (S : Finset (ZMod n)) : TauCeti.LinearCode (ZMod 2) (Option (Fin n)) :=
  TauCeti.parityExtension (InformationTheory.Coding.cyclicCodeOfExponentSet (ZMod 2) α S)

theorem extendedCode_def {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ} (α : K)
    (S : Finset (ZMod n)) :
    extendedCode α S =
      TauCeti.parityExtension (InformationTheory.Coding.cyclicCodeOfExponentSet (ZMod 2) α S) :=
  (rfl)

/-- Extended minimal binary cyclic code associated to `s : ZMod n`. -/
noncomputable def extendedMinimalCode {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (α : K) (s : ZMod n) : TauCeti.LinearCode (ZMod 2) (Option (Fin n)) :=
  TauCeti.parityExtension (InformationTheory.Coding.minimalCyclicCode (ZMod 2) α s)

theorem extendedMinimalCode_def {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (α : K) (s : ZMod n) :
    extendedMinimalCode α s =
      TauCeti.parityExtension (InformationTheory.Coding.minimalCyclicCode (ZMod 2) α s) := (rfl)

theorem isExtendedCyclicCode_parityExtension {n : ℕ}
    {C₀ : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC₀ : TauCeti.IsCyclicCode C₀) :
    IsExtendedCyclicCode (TauCeti.parityExtension C₀) := by
  refine ⟨TauCeti.parityExtension_le_singleParityCheckCode C₀, fun v hv ↦ ?_⟩
  rcases (TauCeti.mem_parityExtension).mp hv with ⟨hcomp, hsum⟩
  rw [← TauCeti.parityExtend_comp_some hsum, extCyclicShift_parityExtend,
    TauCeti.parityExtension_def]
  exact Submodule.mem_map_of_mem (TauCeti.isCyclicCode_iff.mp hC₀ _ hcomp)

theorem isExtendedCyclicCode_extendedCode {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    [NeZero n] {α : K} (hα : IsPrimitiveRoot α n) (S : Finset (ZMod n)) :
    IsExtendedCyclicCode (extendedCode α S) :=
  isExtendedCyclicCode_parityExtension
    (InformationTheory.Coding.isCyclicCode_cyclicCodeOfExponentSet hα S)

theorem isExtendedCyclicCode_extendedMinimalCode {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n) (s : ZMod n) :
    IsExtendedCyclicCode (extendedMinimalCode α s) := by
  rw [extendedMinimalCode_def]
  exact isExtendedCyclicCode_parityExtension
    (InformationTheory.Coding.isCyclicCode_minimalCyclicCode (F := ZMod 2) hα s)

theorem finrank_extendedCode {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ} [NeZero n]
    {α : K} (hα : IsPrimitiveRoot α n) {S : Finset (ZMod n)}
    (hS : ∀ s ∈ S, (2 : ZMod n) * s ∈ S) :
    Module.finrank (ZMod 2) (extendedCode α S) = #S := by
  rw [extendedCode_def, TauCeti.finrank_parityExtension,
    InformationTheory.Coding.finrank_cyclicCodeOfExponentSet hα]
  simpa [ZMod.card] using hS

theorem extendedCode_le_iff {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ} [NeZero n]
    {α : K} (hα : IsPrimitiveRoot α n) {S₁ S₂ : Finset (ZMod n)}
    (hS₁ : ∀ s ∈ S₁, (2 : ZMod n) * s ∈ S₁) (hS₂ : ∀ s ∈ S₂, (2 : ZMod n) * s ∈ S₂) :
    extendedCode α S₁ ≤ extendedCode α S₂ ↔ S₁ ⊆ S₂ := by
  rw [extendedCode_def, extendedCode_def, TauCeti.parityExtension_le_parityExtension_iff,
    InformationTheory.Coding.cyclicCodeOfExponentSet_le_iff hα]
  · simpa [ZMod.card] using hS₁
  · simpa [ZMod.card] using hS₂

theorem existsUnique_exponentSet_of_isExtendedCyclicCode {K : Type*} [Field K]
    [Algebra (ZMod 2) K] {n : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n)
    {C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} (hC : IsExtendedCyclicCode C) :
    ∃! S : Finset (ZMod n),
      (∀ s ∈ S, (2 : ZMod n) * s ∈ S) ∧ C = extendedCode α S := by
  let C₀ : TauCeti.LinearCode (ZMod 2) (Fin n) := C.map (LinearMap.funLeft (ZMod 2) (ZMod 2) some)
  have hC₀_eq : TauCeti.parityExtension C₀ = C := by
    ext v
    rw [TauCeti.mem_parityExtension]
    constructor
    · rintro ⟨hv_map, hsum⟩
      rcases Submodule.mem_map.mp hv_map with ⟨w, hw, hweq⟩
      have hw_sum : ∑ j, w j = 0 := by
        have hw' := hC.1 hw
        rwa [TauCeti.mem_singleParityCheckCode] at hw'
      have hvw : v = w := by
        rw [← TauCeti.parityExtend_comp_some hsum, ← TauCeti.parityExtend_comp_some hw_sum]
        congr 1
        exact hweq.symm
      exact hvw ▸ hw
    · intro hv
      have hv_sum : ∑ j, v j = 0 := by
        have hv' := hC.1 hv
        rwa [TauCeti.mem_singleParityCheckCode] at hv'
      exact ⟨Submodule.mem_map_of_mem hv, hv_sum⟩
  have hC₀_cyc : TauCeti.IsCyclicCode C₀ := by
    intro a ha
    rcases Submodule.mem_map.mp ha with ⟨w, hw, rfl⟩
    refine Submodule.mem_map.mpr ⟨extCyclicShift (ZMod 2) n w, hC.2 w hw, ?_⟩
    ext i
    simp [TauCeti.cyclicShift_apply]
  obtain ⟨g, hg_dvd, hg_eq⟩ := exists_genPoly_of_isCyclicCode hC₀_cyc
  set S := InformationTheory.Coding.exponentSet n α g
  have hS_closed : ∀ s ∈ S, (2 : ZMod n) * s ∈ S := fun s hs ↦ by
    have hsub := InformationTheory.Coding.exponentSet_subset_of_mem_cyclotomicCoset
      (F := ZMod 2) hα g hs
    rw [ZMod.card] at hsub
    exact hsub (ZMod.natCast_mul_mem_cyclotomicCoset (ZMod.self_mem_cyclotomicCoset n 2 s))
  have hC_eq : C = extendedCode α S := by
    rw [← hC₀_eq, hg_eq, InformationTheory.Coding.cyclicCodeOfGenPoly_eq_cyclicCodeOfExponentSet
      (F := ZMod 2) hα hg_dvd, extendedCode_def]
  refine ⟨S, ⟨hS_closed, hC_eq⟩, ?_⟩
  rintro T ⟨hT_closed, hCT⟩
  have h_eq : extendedCode α T = extendedCode α S := hCT.symm.trans hC_eq
  exact Finset.Subset.antisymm ((extendedCode_le_iff hα hT_closed hS_closed).mp h_eq.le)
    ((extendedCode_le_iff hα hS_closed hT_closed).mp h_eq.ge)

/-- Canonical `2`-closed exponent set `S_C` of an extended binary cyclic code `C`. -/
noncomputable def extendedCodeExponentSet {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    [NeZero n] {α : K} (hα : IsPrimitiveRoot α n)
    {C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} (hC : IsExtendedCyclicCode C) :
    Finset (ZMod n) :=
  (existsUnique_exponentSet_of_isExtendedCyclicCode hα hC).exists.choose

theorem extendedCodeExponentSet_closed {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    [NeZero n] {α : K} (hα : IsPrimitiveRoot α n)
    {C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} (hC : IsExtendedCyclicCode C) :
    ∀ s ∈ extendedCodeExponentSet hα hC, (2 : ZMod n) * s ∈ extendedCodeExponentSet hα hC :=
  (existsUnique_exponentSet_of_isExtendedCyclicCode hα hC).exists.choose_spec.1

theorem extendedCode_extendedCodeExponentSet {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    [NeZero n] {α : K} (hα : IsPrimitiveRoot α n)
    {C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} (hC : IsExtendedCyclicCode C) :
    extendedCode α (extendedCodeExponentSet hα hC) = C :=
  (existsUnique_exponentSet_of_isExtendedCyclicCode hα hC).exists.choose_spec.2.symm

theorem extendedCodeExponentSet_extendedCode {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    [NeZero n] {α : K} (hα : IsPrimitiveRoot α n) {S : Finset (ZMod n)}
    (hS : ∀ s ∈ S, (2 : ZMod n) * s ∈ S) :
    extendedCodeExponentSet hα (isExtendedCyclicCode_extendedCode hα S) = S :=
  ((existsUnique_exponentSet_of_isExtendedCyclicCode hα
    (isExtendedCyclicCode_extendedCode hα S)).unique
    (existsUnique_exponentSet_of_isExtendedCyclicCode hα
      (isExtendedCyclicCode_extendedCode hα S)).exists.choose_spec ⟨hS, rfl⟩)

theorem eval_mattsonSolomonPoly_coordEquiv {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    {v : Option (Fin n) → ZMod 2}
    (hv : v ∈ TauCeti.singleParityCheckCode (ZMod 2) (Option (Fin n))) (x : Option (Fin n)) :
    (InformationTheory.Coding.mattsonSolomonPoly (F := ZMod 2) α (v ∘ some)).eval
        (coordEquiv hcard hα x) =
      algebraMap (ZMod 2) K (v x) := by
  have hn1 : (n : ZMod 2) = 1 := natCast_eq_one_of_card_eq_succ hcard
  rcases x with _ | i
  · rw [coordEquiv_none,
      InformationTheory.Coding.eval_zero_mattsonSolomonPoly_zmod_two]
    have hsum : ∑ j : Option (Fin n), v j = 0 := by
      rwa [TauCeti.mem_singleParityCheckCode] at hv
    rw [TauCeti.parityExtend_comp_some hsum]
  · rw [coordEquiv_some,
      InformationTheory.Coding.eval_pow_mattsonSolomonPoly_of_natCast_eq_one hα hn1]
    rfl

end ExtendedCyclicCodes

/-! ### 3. Binary supports, proper coverings, and exponent degrees -/

section BinarySupport

/-- Elements modulo `2 ^ m - 1` whose binary expansion is properly covered by `s`. -/
def properCoveredSet (m s : ℕ) : Finset (ZMod (2 ^ m - 1)) :=
  s.bitSupport.ssubsets.image fun V ↦ ((∑ j ∈ V, 2 ^ j : ℕ) : ZMod (2 ^ m - 1))

theorem properCoveredSet_def (m s : ℕ) :
    properCoveredSet m s =
      s.bitSupport.ssubsets.image fun V ↦ ((∑ j ∈ V, 2 ^ j : ℕ) : ZMod (2 ^ m - 1)) := (rfl)

@[simp]
theorem properCoveredSet_zero (m : ℕ) : properCoveredSet m 0 = ∅ := by
  ext k
  simp [properCoveredSet_def, Nat.bitSupport_zero, Finset.mem_ssubsets]

@[simp]
theorem mem_properCoveredSet_iff {m s : ℕ} {k : ZMod (2 ^ m - 1)} :
    k ∈ properCoveredSet m s ↔
      ∃ V ⊂ s.bitSupport, ((∑ j ∈ V, 2 ^ j : ℕ) : ZMod (2 ^ m - 1)) = k := by
  simp [properCoveredSet_def, Finset.mem_ssubsets]

theorem sum_two_pow_lt_of_ssubset {s : ℕ} {V : Finset ℕ} (hV : V ⊂ s.bitSupport) :
    ∑ j ∈ V, 2 ^ j < s := by
  obtain ⟨t, ht_in, ht_not⟩ := Finset.exists_of_ssubset hV
  have hsub : insert t V ⊆ s.bitSupport := Finset.insert_subset_iff.mpr ⟨ht_in, hV.subset⟩
  have hle : ∑ j ∈ insert t V, 2 ^ j ≤ s := Nat.sum_two_pow_le_of_subset_bitSupport hsub
  rw [Finset.sum_insert ht_not] at hle
  have hpow : 0 < 2 ^ t := Nat.two_pow_pos t
  omega

theorem val_lt_of_mem_properCoveredSet {m s : ℕ} (hs : s ≤ 2 ^ m - 1) {k : ZMod (2 ^ m - 1)}
    (hk : k ∈ properCoveredSet m s) :
    k.val < s := by
  rcases mem_properCoveredSet_iff.mp hk with ⟨V, hV, rfl⟩
  have hlt_s : ∑ j ∈ V, 2 ^ j < s := sum_two_pow_lt_of_ssubset hV
  have hlt_n : ∑ j ∈ V, 2 ^ j < 2 ^ m - 1 := lt_of_lt_of_le hlt_s hs
  rwa [ZMod.val_natCast_of_lt hlt_n]

theorem bitSupport_ssubset_of_mem_properCoveredSet {m s : ℕ} (hs : s ≤ 2 ^ m - 1)
    {k : ZMod (2 ^ m - 1)} (hk : k ∈ properCoveredSet m s) :
    k.val.bitSupport ⊂ s.bitSupport := by
  rcases mem_properCoveredSet_iff.mp hk with ⟨V, hV, rfl⟩
  have hlt_n : ∑ j ∈ V, 2 ^ j < 2 ^ m - 1 := lt_of_lt_of_le (sum_two_pow_lt_of_ssubset hV) hs
  rwa [ZMod.val_natCast_of_lt hlt_n, Nat.bitSupport_sum_two_pow]

theorem card_bitSupport_lt_of_mem_properCoveredSet {m s : ℕ} (hs : s ≤ 2 ^ m - 1)
    {k : ZMod (2 ^ m - 1)} (hk : k ∈ properCoveredSet m s) :
    k.val.bitSupport.card < s.bitSupport.card :=
  Finset.card_lt_card (bitSupport_ssubset_of_mem_properCoveredSet hs hk)

theorem card_bitSupport_two_mul_mod {m : ℕ} (hm : 1 ≤ m) (s : ZMod (2 ^ m - 1)) :
    ((2 : ZMod (2 ^ m - 1)) * s).val.bitSupport.card = s.val.bitSupport.card := by
  have hn_pos : 0 < 2 ^ m - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  have : NeZero (2 ^ m - 1) := ⟨hn_pos.ne'⟩
  have hs_lt : s.val < 2 ^ m - 1 := s.val_lt
  have hsub : s.val.bitSupport ⊆ Finset.range m :=
    Nat.lt_two_pow_iff_bitSupport_subset_range.mp (lt_of_lt_of_le hs_lt (Nat.sub_le _ _))
  have hval : ((2 : ZMod (2 ^ m - 1)) * s).val = (2 * s.val) % (2 ^ m - 1) := by
    have h2 : (2 : ZMod (2 ^ m - 1)) = ((2 : ℕ) : ZMod (2 ^ m - 1)) := rfl
    rw [h2, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  rw [hval]
  by_cases hm1 : m - 1 ∈ s.val.bitSupport
  · set V : Finset ℕ := s.val.bitSupport.erase (m - 1)
    have hV_sub : V ⊆ Finset.range (m - 1) := fun t ht ↦ by
      have ht_ne : t ≠ m - 1 := (Finset.mem_erase.mp ht).1
      have ht_m : t < m := Finset.mem_range.mp (hsub (Finset.mem_erase.mp ht).2)
      exact Finset.mem_range.mpr (by omega)
    have hs_eq : s.val = 2 ^ (m - 1) + ∑ j ∈ V, 2 ^ j := by
      have hsum := Nat.sum_two_pow_bitSupport s.val
      rw [← Finset.add_sum_erase s.val.bitSupport (fun j ↦ 2 ^ j) hm1] at hsum
      exact hsum.symm
    have hpow_m : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    have hsumV_lt : ∑ j ∈ V, 2 ^ j < 2 ^ (m - 1) - 1 := by
      have h1 : 2 ^ (m - 1) + ∑ j ∈ V, 2 ^ j < 2 ^ m - 1 := hs_eq ▸ hs_lt
      omega
    have h2s_eq : 2 * s.val = (2 ^ m - 1) + (1 + 2 * ∑ j ∈ V, 2 ^ j) := by
      rw [hs_eq]
      omega
    have hrem_lt : 1 + 2 * ∑ j ∈ V, 2 ^ j < 2 ^ m - 1 := by omega
    have hmod_eq : (2 * s.val) % (2 ^ m - 1) = 1 + 2 * ∑ j ∈ V, 2 ^ j := by
      rw [h2s_eq, Nat.add_mod_left, Nat.mod_eq_of_lt hrem_lt]
    rw [hmod_eq]
    have hsum_eq : 1 + 2 * ∑ j ∈ V, 2 ^ j = ∑ t ∈ insert 0 (V.image (· + 1)), 2 ^ t := by
      have h0 : 0 ∉ V.image (· + 1) := by
        rw [Finset.mem_image]
        rintro ⟨t, _, ht⟩
        omega
      rw [Finset.sum_insert h0, pow_zero, Finset.sum_image (fun a _ b _ h ↦ by omega)]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ']
    rw [hsum_eq, Nat.bitSupport_sum_two_pow]
    have h0 : 0 ∉ V.image (· + 1) := by
      rw [Finset.mem_image]
      rintro ⟨t, _, ht⟩
      omega
    rw [Finset.card_insert_of_notMem h0, Finset.card_image_of_injective _ (fun a b h ↦ by omega)]
    rw [Finset.card_erase_of_mem hm1]
    have hpos_card : 0 < s.val.bitSupport.card := Finset.card_pos.mpr ⟨m - 1, hm1⟩
    omega
  · have hV_sub : s.val.bitSupport ⊆ Finset.range (m - 1) := fun t ht ↦ by
      have ht_m : t < m := Finset.mem_range.mp (hsub ht)
      have ht_ne : t ≠ m - 1 := fun heq ↦ hm1 (heq ▸ ht)
      exact Finset.mem_range.mpr (by omega)
    have hlt_half : s.val < 2 ^ (m - 1) :=
      Nat.lt_two_pow_iff_bitSupport_subset_range.mpr hV_sub
    have hpow_m : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    have h2s_le : 2 * s.val ≤ 2 ^ m - 2 := by omega
    have h2s_lt : 2 * s.val < 2 ^ m - 1 := by omega
    rw [Nat.mod_eq_of_lt h2s_lt]
    have hsum_eq : 2 * s.val = ∑ t ∈ s.val.bitSupport.image (· + 1), 2 ^ t := by
      conv_lhs => rw [← Nat.sum_two_pow_bitSupport s.val]
      rw [Finset.mul_sum, Finset.sum_image (fun a _ b _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ']
    rw [hsum_eq, Nat.bitSupport_sum_two_pow]
    exact Finset.card_image_of_injective _ (fun a b h ↦ by omega)

/-- Maximum binary weight `deg(S) = max_{s ∈ S} wt(s̄)` for `S : Finset (ZMod (2 ^ m - 1))`. -/
def exponentDeg (m : ℕ) (S : Finset (ZMod (2 ^ m - 1))) : ℕ :=
  S.sup fun s ↦ s.val.bitSupport.card

theorem exponentDeg_def (m : ℕ) (S : Finset (ZMod (2 ^ m - 1))) :
    exponentDeg m S = S.sup fun s ↦ s.val.bitSupport.card := (rfl)

theorem exponentDeg_mono {m : ℕ} {S₁ S₂ : Finset (ZMod (2 ^ m - 1))} (h : S₁ ⊆ S₂) :
    exponentDeg m S₁ ≤ exponentDeg m S₂ :=
  Finset.sup_mono h

theorem exponentDeg_union (m : ℕ) (S₁ S₂ : Finset (ZMod (2 ^ m - 1))) :
    exponentDeg m (S₁ ∪ S₂) = max (exponentDeg m S₁) (exponentDeg m S₂) :=
  Finset.sup_union

theorem card_bitSupport_le_exponentDeg {m : ℕ} {S : Finset (ZMod (2 ^ m - 1))}
    {s : ZMod (2 ^ m - 1)} (hs : s ∈ S) :
    s.val.bitSupport.card ≤ exponentDeg m S :=
  Finset.le_sup (f := fun x : ZMod (2 ^ m - 1) ↦ x.val.bitSupport.card) hs

theorem exponentDeg_cosetClosure {m : ℕ} (hm : 1 ≤ m) (S : Finset (ZMod (2 ^ m - 1))) :
    exponentDeg m (InformationTheory.Coding.cosetClosure (2 ^ m - 1) 2 S) = exponentDeg m S := by
  have hn_pos : 0 < 2 ^ m - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  have : NeZero (2 ^ m - 1) := ⟨hn_pos.ne'⟩
  refine le_antisymm ?_
    (exponentDeg_mono (InformationTheory.Coding.subset_cosetClosure (2 ^ m - 1) 2 S))
  rw [exponentDeg_def]
  refine Finset.sup_le fun x hx ↦ ?_
  rcases InformationTheory.Coding.mem_cosetClosure_iff.mp hx with ⟨s, hs, hxs⟩
  rcases ZMod.mem_cyclotomicCoset.mp hxs with ⟨k, rfl⟩
  clear hx hxs
  have hcard : ∀ t : ZMod (2 ^ m - 1),
      (t * ((2 : ℕ) : ZMod (2 ^ m - 1)) ^ k).val.bitSupport.card =
        t.val.bitSupport.card := fun t ↦ by
    induction k generalizing t with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mul_assoc, mul_comm t ((2 : ℕ) : ZMod (2 ^ m - 1)), ih]
      simpa using card_bitSupport_two_mul_mod hm t
  rw [hcard s]
  exact card_bitSupport_le_exponentDeg hs

end BinarySupport

/-! ### 4. Directional derivatives, cyclic closures, descendants, and ascendants -/

section Derivatives

/-- Directional derivative `Δ_β` on extended binary vectors `Option (Fin n) → ZMod 2` via
`coordEquiv hcard hα`. -/
noncomputable def directionalDeriv {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) (β : K) :
    (Option (Fin n) → ZMod 2) →ₗ[ZMod 2] (Option (Fin n) → ZMod 2) where
  toFun v x := v ((coordEquiv hcard hα).symm (coordEquiv hcard hα x + β)) - v x
  map_add' u v := by ext x; simp only [Pi.add_apply]; ring
  map_smul' c v := by ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem directionalDeriv_def {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) (β : K)
    (v : Option (Fin n) → ZMod 2) (x : Option (Fin n)) :
    directionalDeriv hcard hα β v x =
      v ((coordEquiv hcard hα).symm (coordEquiv hcard hα x + β)) - v x := (rfl)

@[simp]
theorem directionalDeriv_apply {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) (β : K)
    (v : Option (Fin n) → ZMod 2) (x : Option (Fin n)) :
    directionalDeriv hcard hα β v x =
      v ((coordEquiv hcard hα).symm (coordEquiv hcard hα x + β)) - v x := (rfl)

@[simp]
theorem directionalDeriv_zero {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) :
    directionalDeriv hcard hα 0 = 0 := by
  ext v x
  simp

theorem directionalDeriv_mem_singleParityCheckCode {K : Type*} [Field K] [Fintype K] {n : ℕ}
    [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) (β : K)
    (v : Option (Fin n) → ZMod 2) :
    directionalDeriv hcard hα β v ∈ TauCeti.singleParityCheckCode (ZMod 2) (Option (Fin n)) := by
  rw [TauCeti.mem_singleParityCheckCode]
  simp only [directionalDeriv_apply, Finset.sum_sub_distrib]
  let e : Option (Fin n) ≃ Option (Fin n) :=
    (coordEquiv hcard hα).trans ((Equiv.addRight β).trans (coordEquiv hcard hα).symm)
  have hsum : ∑ x : Option (Fin n),
      v ((coordEquiv hcard hα).symm (coordEquiv hcard hα x + β)) =
      ∑ x : Option (Fin n), v x := by
    simpa [e] using Equiv.sum_comp e v
  rw [hsum, sub_self]

theorem eval_directionalDeriv_coordEquiv {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (β : K) {v : Option (Fin n) → ZMod 2}
    (hv : v ∈ TauCeti.singleParityCheckCode (ZMod 2) (Option (Fin n))) (x : Option (Fin n)) :
    algebraMap (ZMod 2) K (directionalDeriv hcard hα β v x) =
      (InformationTheory.Coding.mattsonSolomonPoly (F := ZMod 2) α (v ∘ some)).eval
          (coordEquiv hcard hα x + β) -
        (InformationTheory.Coding.mattsonSolomonPoly (F := ZMod 2) α (v ∘ some)).eval
          (coordEquiv hcard hα x) := by
  rw [directionalDeriv_apply, map_sub, eval_mattsonSolomonPoly_coordEquiv hcard hα hv x]
  have hy := eval_mattsonSolomonPoly_coordEquiv hcard hα hv
    ((coordEquiv hcard hα).symm (coordEquiv hcard hα x + β))
  rw [Equiv.apply_symm_apply] at hy
  rw [hy]

/-- Smallest extended binary cyclic code containing `W`. -/
noncomputable def cyclicClosure {n : ℕ} (W : Submodule (ZMod 2) (Option (Fin n) → ZMod 2)) :
    TauCeti.LinearCode (ZMod 2) (Option (Fin n)) :=
  sInf { E : TauCeti.LinearCode (ZMod 2) (Option (Fin n)) | IsExtendedCyclicCode E ∧ W ≤ E }

theorem cyclicClosure_def {n : ℕ} (W : Submodule (ZMod 2) (Option (Fin n) → ZMod 2)) :
    cyclicClosure W =
      sInf { E : TauCeti.LinearCode (ZMod 2) (Option (Fin n)) | IsExtendedCyclicCode E ∧ W ≤ E } :=
  (rfl)

theorem isExtendedCyclicCode_cyclicClosure {n : ℕ}
    {W : Submodule (ZMod 2) (Option (Fin n) → ZMod 2)}
    (hW : W ≤ TauCeti.singleParityCheckCode (ZMod 2) (Option (Fin n))) :
    IsExtendedCyclicCode (cyclicClosure W) :=
  isExtendedCyclicCode_sInf ⟨TauCeti.singleParityCheckCode (ZMod 2) (Option (Fin n)),
    isExtendedCyclicCode_singleParityCheckCode n, hW⟩ fun _ hE ↦ hE.1

theorem le_cyclicClosure {n : ℕ} (W : Submodule (ZMod 2) (Option (Fin n) → ZMod 2)) :
    W ≤ cyclicClosure W :=
  le_sInf fun _ hE ↦ hE.2

theorem cyclicClosure_le {n : ℕ} {W : Submodule (ZMod 2) (Option (Fin n) → ZMod 2)}
    {E : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} (hE : IsExtendedCyclicCode E) (hWE : W ≤ E) :
    cyclicClosure W ≤ E :=
  sInf_le ⟨hE, hWE⟩

theorem cyclicClosure_mono {n : ℕ} :
    Monotone (cyclicClosure (n := n)) := fun _ _ hW ↦
  sInf_le_sInf fun _ ⟨hE, h⟩ ↦ ⟨hE, le_trans hW h⟩

theorem finrank_cyclicClosure_le {n : ℕ} {W : Submodule (ZMod 2) (Option (Fin n) → ZMod 2)}
    {E : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} (hE : IsExtendedCyclicCode E) (hWE : W ≤ E) :
    Module.finrank (ZMod 2) (cyclicClosure W) ≤ Module.finrank (ZMod 2) E :=
  Submodule.finrank_mono (cyclicClosure_le hE hWE)

theorem eq_cyclicClosure_of_finrank_le {n : ℕ}
    {W : Submodule (ZMod 2) (Option (Fin n) → ZMod 2)}
    {E : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} (hE : IsExtendedCyclicCode E)
    (hWE : W ≤ E)
    (hdim : Module.finrank (ZMod 2) E ≤ Module.finrank (ZMod 2) (cyclicClosure W)) :
    E = cyclicClosure W :=
  Submodule.eq_of_le_of_finrank_le (cyclicClosure_le hE hWE) hdim |>.symm

theorem cyclicClosure_sup {n : ℕ} {W₁ W₂ : Submodule (ZMod 2) (Option (Fin n) → ZMod 2)}
    (h₁ : W₁ ≤ TauCeti.singleParityCheckCode (ZMod 2) (Option (Fin n)))
    (h₂ : W₂ ≤ TauCeti.singleParityCheckCode (ZMod 2) (Option (Fin n))) :
    cyclicClosure (W₁ ⊔ W₂) = cyclicClosure W₁ ⊔ cyclicClosure W₂ := by
  refine le_antisymm ?_ ?_
  · refine cyclicClosure_le
      (isExtendedCyclicCode_sup (isExtendedCyclicCode_cyclicClosure h₁)
        (isExtendedCyclicCode_cyclicClosure h₂)) ?_
    exact sup_le (le_trans (le_cyclicClosure W₁) le_sup_left)
      (le_trans (le_cyclicClosure W₂) le_sup_right)
  · have hsup_le : W₁ ⊔ W₂ ≤ TauCeti.singleParityCheckCode (ZMod 2) (Option (Fin n)) :=
      sup_le h₁ h₂
    refine sup_le (cyclicClosure_le (isExtendedCyclicCode_cyclicClosure hsup_le)
        (le_trans le_sup_left (le_cyclicClosure (W₁ ⊔ W₂))))
      (cyclicClosure_le (isExtendedCyclicCode_cyclicClosure hsup_le)
        (le_trans le_sup_right (le_cyclicClosure (W₁ ⊔ W₂))))

/-- Definition 3: Minimal derivative descendant `D_β(C)` in direction `β`. -/
noncomputable def minimalDerivativeDescendant {K : Type*} [Field K] [Fintype K] {n : ℕ}
    [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))) (β : K) :
    TauCeti.LinearCode (ZMod 2) (Option (Fin n)) :=
  C.map (directionalDeriv hcard hα β)

theorem minimalDerivativeDescendant_def {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))) (β : K) :
    minimalDerivativeDescendant hcard hα C β = C.map (directionalDeriv hcard hα β) := (rfl)

@[simp]
theorem mem_minimalDerivativeDescendant_iff {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    {C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} {β : K} {w : Option (Fin n) → ZMod 2} :
    w ∈ minimalDerivativeDescendant hcard hα C β ↔
      ∃ v ∈ C, directionalDeriv hcard hα β v = w :=
  Submodule.mem_map

theorem minimalDerivativeDescendant_le_singleParityCheckCode {K : Type*} [Field K] [Fintype K]
    {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))) (β : K) :
    minimalDerivativeDescendant hcard hα C β ≤
      TauCeti.singleParityCheckCode (ZMod 2) (Option (Fin n)) := by
  rintro w hw
  rcases (mem_minimalDerivativeDescendant_iff hcard hα).mp hw with ⟨v, _, rfl⟩
  exact directionalDeriv_mem_singleParityCheckCode hcard hα β v

theorem minimalDerivativeDescendant_mono {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    {C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} (hC : C₁ ≤ C₂) (β : K) :
    minimalDerivativeDescendant hcard hα C₁ β ≤ minimalDerivativeDescendant hcard hα C₂ β :=
  Submodule.map_mono hC

theorem minimalDerivativeDescendant_sup {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Option (Fin n))) (β : K) :
    minimalDerivativeDescendant hcard hα (C₁ ⊔ C₂) β =
      minimalDerivativeDescendant hcard hα C₁ β ⊔ minimalDerivativeDescendant hcard hα C₂ β :=
  Submodule.map_sup _ _ _

/-- Definition 1: Cyclic derivative descendant `D(C, β)` in direction `β`. -/
noncomputable def cyclicDerivativeDescendant {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))) (β : K) :
    TauCeti.LinearCode (ZMod 2) (Option (Fin n)) :=
  cyclicClosure (minimalDerivativeDescendant hcard hα C β)

theorem cyclicDerivativeDescendant_def {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))) (β : K) :
    cyclicDerivativeDescendant hcard hα C β =
      cyclicClosure (minimalDerivativeDescendant hcard hα C β) := (rfl)

theorem isExtendedCyclicCode_cyclicDerivativeDescendant {K : Type*} [Field K] [Fintype K]
    {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))) (β : K) :
    IsExtendedCyclicCode (cyclicDerivativeDescendant hcard hα C β) :=
  isExtendedCyclicCode_cyclicClosure
    (minimalDerivativeDescendant_le_singleParityCheckCode hcard hα C β)

theorem minimalDerivativeDescendant_le_cyclicDerivativeDescendant {K : Type*} [Field K]
    [Fintype K] {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K}
    (hα : IsPrimitiveRoot α n) (C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))) (β : K) :
    minimalDerivativeDescendant hcard hα C β ≤ cyclicDerivativeDescendant hcard hα C β :=
  le_cyclicClosure _

theorem cyclicDerivativeDescendant_le_of_isExtendedCyclicCode {K : Type*} [Field K] [Fintype K]
    {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    {C E : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} {β : K}
    (hE : IsExtendedCyclicCode E) (hCE : minimalDerivativeDescendant hcard hα C β ≤ E) :
    cyclicDerivativeDescendant hcard hα C β ≤ E :=
  cyclicClosure_le hE hCE

theorem cyclicDerivativeDescendant_mono {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    {C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} (hC : C₁ ≤ C₂) (β : K) :
    cyclicDerivativeDescendant hcard hα C₁ β ≤ cyclicDerivativeDescendant hcard hα C₂ β :=
  cyclicClosure_mono (minimalDerivativeDescendant_mono hcard hα hC β)

theorem cyclicDerivativeDescendant_sup {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Option (Fin n))) (β : K) :
    cyclicDerivativeDescendant hcard hα (C₁ ⊔ C₂) β =
      cyclicDerivativeDescendant hcard hα C₁ β ⊔ cyclicDerivativeDescendant hcard hα C₂ β := by
  rw [cyclicDerivativeDescendant_def, minimalDerivativeDescendant_sup]
  exact cyclicClosure_sup (minimalDerivativeDescendant_le_singleParityCheckCode hcard hα C₁ β)
    (minimalDerivativeDescendant_le_singleParityCheckCode hcard hα C₂ β)

@[simp]
theorem cyclicDerivativeDescendant_bot {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) (β : K) :
    cyclicDerivativeDescendant hcard hα ⊥ β = ⊥ := by
  apply le_antisymm _ bot_le
  exact cyclicDerivativeDescendant_le_of_isExtendedCyclicCode hcard hα
    (isExtendedCyclicCode_bot n) (by simp [minimalDerivativeDescendant_def])

/-- Definition 2: Cyclic derivative ascendant `A(C)`. -/
noncomputable def cyclicDerivativeAscendant {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))) :
    TauCeti.LinearCode (ZMod 2) (Option (Fin n)) :=
  sSup { E : TauCeti.LinearCode (ZMod 2) (Option (Fin n)) |
    IsExtendedCyclicCode E ∧ ∀ β : K, β ≠ 0 → cyclicDerivativeDescendant hcard hα E β ≤ C }

theorem cyclicDerivativeAscendant_def {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))) :
    cyclicDerivativeAscendant hcard hα C =
      sSup { E : TauCeti.LinearCode (ZMod 2) (Option (Fin n)) |
        IsExtendedCyclicCode E ∧ ∀ β : K, β ≠ 0 → cyclicDerivativeDescendant hcard hα E β ≤ C } :=
  (rfl)

private lemma cyclicDerivativeAscendant_mem_adm {K : Type*} [Field K] [Fintype K] {n : ℕ}
    [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))) :
    IsExtendedCyclicCode (cyclicDerivativeAscendant hcard hα C) ∧
      ∀ β : K, β ≠ 0 →
        cyclicDerivativeDescendant hcard hα (cyclicDerivativeAscendant hcard hα C) β ≤ C := by
  classical
  set ℱ : Set (TauCeti.LinearCode (ZMod 2) (Option (Fin n))) :=
    { E | IsExtendedCyclicCode E ∧ ∀ β : K, β ≠ 0 → cyclicDerivativeDescendant hcard hα E β ≤ C }
  have hfin : ℱ.Finite := Set.toFinite ℱ
  have hbot : (⊥ : TauCeti.LinearCode (ZMod 2) (Option (Fin n))) ∈ ℱ :=
    ⟨isExtendedCyclicCode_bot n, fun β _ ↦ by rw [cyclicDerivativeDescendant_bot]; exact bot_le⟩
  have hsup_cl : ∀ E₁ ∈ ℱ, ∀ E₂ ∈ ℱ, E₁ ⊔ E₂ ∈ ℱ := fun E₁ h₁ E₂ h₂ ↦
    ⟨isExtendedCyclicCode_sup h₁.1 h₂.1, fun β hβ ↦ by
      rw [cyclicDerivativeDescendant_sup]
      exact sup_le (h₁.2 β hβ) (h₂.2 β hβ)⟩
  have hsSup_eq : sSup ℱ = hfin.toFinset.sup id := by
    refine le_antisymm ?_ ?_
    · refine sSup_le fun E hE ↦ Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hE)
    · refine Finset.sup_le fun E hE ↦ le_sSup (hfin.mem_toFinset.mp hE)
  rw [cyclicDerivativeAscendant_def, hsSup_eq]
  refine hfin.toFinset.sup_induction hbot ?_ (fun E hE ↦ hfin.mem_toFinset.mp hE)
  exact fun _ ha _ hb ↦ hsup_cl _ ha _ hb

theorem isExtendedCyclicCode_cyclicDerivativeAscendant {K : Type*} [Field K] [Fintype K] {n : ℕ}
    [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))) :
    IsExtendedCyclicCode (cyclicDerivativeAscendant hcard hα C) :=
  (cyclicDerivativeAscendant_mem_adm hcard hα C).1

theorem cyclicDerivativeDescendant_cyclicDerivativeAscendant_le {K : Type*} [Field K] [Fintype K]
    {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))) {β : K} (hβ : β ≠ 0) :
    cyclicDerivativeDescendant hcard hα (cyclicDerivativeAscendant hcard hα C) β ≤ C :=
  (cyclicDerivativeAscendant_mem_adm hcard hα C).2 β hβ

theorem le_cyclicDerivativeAscendant_of_isExtendedCyclicCode {K : Type*} [Field K] [Fintype K]
    {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    {C E : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} (hE : IsExtendedCyclicCode E)
    (hDE : ∀ β : K, β ≠ 0 → cyclicDerivativeDescendant hcard hα E β ≤ C) :
    E ≤ cyclicDerivativeAscendant hcard hα C :=
  le_sSup ⟨hE, hDE⟩

theorem finrank_le_cyclicDerivativeAscendant {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    {C E : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} (hE : IsExtendedCyclicCode E)
    (hDE : ∀ β : K, β ≠ 0 → cyclicDerivativeDescendant hcard hα E β ≤ C) :
    Module.finrank (ZMod 2) E ≤ Module.finrank (ZMod 2) (cyclicDerivativeAscendant hcard hα C) :=
  Submodule.finrank_mono (le_cyclicDerivativeAscendant_of_isExtendedCyclicCode hcard hα hE hDE)

end Derivatives

end Papers.arxiv_2209_09051
