module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Shcherbacov, "Schroder T-quasigroups",
   arXiv:2206.12844, https://arxiv.org/abs/2206.12844. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.TQuasigroup.Basic
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Data.ZMod.Basic

/-!
# Schröder and Stein Quasigroup Identities and Product Preservation

Foundational definitions and structural lemmas for V. A. Shcherbacov's preprint
*"Schröder T-quasigroups"* (`arXiv:2206.12844`, CC0 1.0):

- Schröder's classical identity of generalized associativity `(y * z) \ x = z * (x * y)` and its
  multiplicative form `(y * z) * (z * (x * y)) = x`, their equivalence in quasigroups, and the
  specialization to the standard Schröder identity `(x * y) * (y * x) = x` in the idempotent case.
- Stein's third identity `(x * y) * (y * x) = y` and the identity `x * (y * (y * x)) = y`.
- Preservation of these identities under binary direct products `Q₁ × Q₂`, dependent products
  `∀ i, Q i` (`scoped instance instQuasigroupPi`, with division evaluation lemmas `pi_ldiv_apply`
  and `pi_rdiv_apply`), and the trivial one-element quasigroup `PUnit`
  (`scoped instance instQuasigroupPUnit`, with `punit_ldiv_eq` and `punit_rdiv_eq`).
- Unit-multiplier additive automorphisms `zmodMulAddEquiv` on `ZMod n` and mediality of their
  associated T-quasigroups.

## Source correspondence

`main.tex` (V. A. Shcherbacov, *"Schröder T-quasigroups"*,
`arXiv:2206.12844`, CC0 1.0):
- `\label{MAIN_QUAS_DEF}`: `Quasigroup.IsLeftQuasigroup` (`PaperLib.Algebra.TQuasigroup.Basic`).
- `\label{MAIN_QUAS_DEF1}`: `Quasigroup.IsRightQuasigroup`.
- `\label{Loop_Existenc}`: `Loop` (`PaperLib.Algebra.Loop.Basic`).
- `\label{MEDIAL_DEF}` (`\label{medial}`): `Quasigroup.IsMedial`.
- Section 1 T-quasigroup definition and mediality condition (lines 96--101):
  `Quasigroup.IsTQuasigroup`, `TQuasigroup`, `isMedial_of_tQuasigroup_comm`.
- `\label{Def-6}`: `Quasigroup.IsBirkhoffEquational`, `Quasigroup.isBirkhoffEquational`,
  `Quasigroup.ofBirkhoff`.
- `\label{classicaL}`: `IsClassicalSchroderGenAssoc`.
- `\label{SCH_1}` and line 138: `IsSchroderGenAssoc`,
  `isClassicalSchroderGenAssoc_iff_isSchroderGenAssoc`.
- `\label{2_61}` and lines 143--150: `IsSchroder`, `isSchroder_of_isIdempotent_isSchroderGenAssoc`.
- `\label{Belo-4}` (`\label{SROd1}`): `IsSteinThird`.
- Line 63 (`\label{SROd11}`): `IsXYYX`.
- `\label{direct-prod}` (lines 397--402): `*_prod` and `*_pi` preservation theorems.
-/

public section

namespace Papers.arxiv_2206_12844

open Quasigroup

/-! ### Schröder and Stein Identities -/

/-- A quasigroup `(Q, *)` satisfies **Schröder's classical identity of generalized
associativity** if `ldiv (y * z) x = z * (x * y)` for all `x, y, z : Q`. -/
def IsClassicalSchroderGenAssoc (Q : Type*) [Quasigroup Q] : Prop :=
  ∀ x y z : Q, Quasigroup.ldiv (y * z) x = z * (x * y)

/-- Definitional unfolding of `IsClassicalSchroderGenAssoc`. -/
theorem isClassicalSchroderGenAssoc_def (Q : Type*) [Quasigroup Q] :
    IsClassicalSchroderGenAssoc Q =
      (∀ x y z : Q, Quasigroup.ldiv (y * z) x = z * (x * y)) := by
  rfl

/-- Equational characterization of `IsClassicalSchroderGenAssoc`. -/
@[simp, grind =]
theorem isClassicalSchroderGenAssoc_iff {Q : Type*} [Quasigroup Q] :
    IsClassicalSchroderGenAssoc Q ↔
      ∀ x y z : Q, Quasigroup.ldiv (y * z) x = z * (x * y) := by
  rfl

/-- A magma `(Q, *)` satisfies **Schröder's identity of generalized associativity** if
`(y * z) * (z * (x * y)) = x` for all `x, y, z : Q`. -/
def IsSchroderGenAssoc (Q : Type*) [Mul Q] : Prop :=
  ∀ x y z : Q, (y * z) * (z * (x * y)) = x

/-- Definitional unfolding of `IsSchroderGenAssoc`. -/
theorem isSchroderGenAssoc_def (Q : Type*) [Mul Q] :
    IsSchroderGenAssoc Q = (∀ x y z : Q, (y * z) * (z * (x * y)) = x) := by
  rfl

/-- Equational characterization of `IsSchroderGenAssoc`. -/
@[simp, grind =]
theorem isSchroderGenAssoc_iff {Q : Type*} [Mul Q] :
    IsSchroderGenAssoc Q ↔ ∀ x y z : Q, (y * z) * (z * (x * y)) = x := by
  rfl

/-- In any quasigroup `Q`, Schröder's classical identity `ldiv (y * z) x = z * (x * y)` is
equivalent to the multiplicative generalized associativity identity
`(y * z) * (z * (x * y)) = x`. -/
theorem isClassicalSchroderGenAssoc_iff_isSchroderGenAssoc {Q : Type*} [Quasigroup Q] :
    IsClassicalSchroderGenAssoc Q ↔ IsSchroderGenAssoc Q := by
  exact forall₃_congr fun _ _ _ ↦ Quasigroup.ldiv_eq_iff

/-- A magma `(Q, *)` satisfies **Schröder's (second) identity** if `(x * y) * (y * x) = x` for
all `x, y : Q`. A quasigroup satisfying this identity is a **Schröder quasigroup**. -/
def IsSchroder (Q : Type*) [Mul Q] : Prop :=
  ∀ x y : Q, (x * y) * (y * x) = x

/-- Definitional unfolding of `IsSchroder`. -/
theorem isSchroder_def (Q : Type*) [Mul Q] :
    IsSchroder Q = (∀ x y : Q, (x * y) * (y * x) = x) := by
  rfl

/-- Equational characterization of `IsSchroder`. -/
@[simp, grind =]
theorem isSchroder_iff {Q : Type*} [Mul Q] :
    IsSchroder Q ↔ ∀ x y : Q, (x * y) * (y * x) = x := by
  rfl

/-- Every idempotent magma satisfying Schröder's identity of generalized associativity satisfies
the standard Schröder identity `(x * y) * (y * x) = x`. -/
theorem isSchroder_of_isIdempotent_isSchroderGenAssoc {Q : Type*} [Mul Q]
    (hid : IsIdempotent Q) (hsch : IsSchroderGenAssoc Q) : IsSchroder Q := by
  intro x y
  have h := hsch x x y
  rwa [hid x] at h

/-- A magma `(Q, *)` satisfies **Stein's third identity** if `(x * y) * (y * x) = y` for all
`x, y : Q`. -/
def IsSteinThird (Q : Type*) [Mul Q] : Prop :=
  ∀ x y : Q, (x * y) * (y * x) = y

/-- Definitional unfolding of `IsSteinThird`. -/
theorem isSteinThird_def (Q : Type*) [Mul Q] :
    IsSteinThird Q = (∀ x y : Q, (x * y) * (y * x) = y) := by
  rfl

/-- Equational characterization of `IsSteinThird`. -/
@[simp, grind =]
theorem isSteinThird_iff {Q : Type*} [Mul Q] :
    IsSteinThird Q ↔ ∀ x y : Q, (x * y) * (y * x) = y := by
  rfl

/-- A magma `(Q, *)` satisfies the identity `x * (y * (y * x)) = y` for all `x, y : Q`. -/
def IsXYYX (Q : Type*) [Mul Q] : Prop :=
  ∀ x y : Q, x * (y * (y * x)) = y

/-- Definitional unfolding of `IsXYYX`. -/
theorem isXYYX_def (Q : Type*) [Mul Q] :
    IsXYYX Q = (∀ x y : Q, x * (y * (y * x)) = y) := by
  rfl

/-- Equational characterization of `IsXYYX`. -/
@[simp, grind =]
theorem isXYYX_iff {Q : Type*} [Mul Q] :
    IsXYYX Q ↔ ∀ x y : Q, x * (y * (y * x)) = y := by
  rfl

/-- An affine T-quasigroup operation `x * y = φ x + ψ y + a` whose automorphisms `φ, ψ`
commute pointwise is medial. -/
theorem isMedial_of_tQuasigroup_comm {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} {a : Q} (h : IsAffineOp φ ψ a)
    (hcomm : ∀ x : Q, φ (ψ x) = ψ (φ x)) : IsMedial Q :=
  (isAffineOp_isMedial_iff h).mpr hcomm

/-! ### Direct Products -/

section Prod

/-- The direct product of two quasigroups satisfying Schröder's classical identity of
generalized associativity satisfies the same identity. -/
theorem isClassicalSchroderGenAssoc_prod {Q₁ Q₂ : Type*} [Quasigroup Q₁] [Quasigroup Q₂]
    (h₁ : IsClassicalSchroderGenAssoc Q₁) (h₂ : IsClassicalSchroderGenAssoc Q₂) :
    IsClassicalSchroderGenAssoc (Q₁ × Q₂) := by
  intro x y z
  exact Prod.ext (h₁ x.1 y.1 z.1) (h₂ x.2 y.2 z.2)

/-- The direct product of two magmas satisfying Schröder's identity of generalized associativity
satisfies the same identity. -/
theorem isSchroderGenAssoc_prod {Q₁ Q₂ : Type*} [Mul Q₁] [Mul Q₂]
    (h₁ : IsSchroderGenAssoc Q₁) (h₂ : IsSchroderGenAssoc Q₂) :
    IsSchroderGenAssoc (Q₁ × Q₂) := by
  intro x y z
  exact Prod.ext (h₁ x.1 y.1 z.1) (h₂ x.2 y.2 z.2)

/-- The direct product of two magmas satisfying Schröder's identity satisfies Schröder's
identity. -/
theorem isSchroder_prod {Q₁ Q₂ : Type*} [Mul Q₁] [Mul Q₂]
    (h₁ : IsSchroder Q₁) (h₂ : IsSchroder Q₂) :
    IsSchroder (Q₁ × Q₂) := by
  intro x y
  exact Prod.ext (h₁ x.1 y.1) (h₂ x.2 y.2)

/-- The direct product of two magmas satisfying Stein's third identity satisfies Stein's third
identity. -/
theorem isSteinThird_prod {Q₁ Q₂ : Type*} [Mul Q₁] [Mul Q₂]
    (h₁ : IsSteinThird Q₁) (h₂ : IsSteinThird Q₂) :
    IsSteinThird (Q₁ × Q₂) := by
  intro x y
  exact Prod.ext (h₁ x.1 y.1) (h₂ x.2 y.2)

/-- The direct product of two magmas satisfying `x * (y * (y * x)) = y` satisfies the same
identity. -/
theorem isXYYX_prod {Q₁ Q₂ : Type*} [Mul Q₁] [Mul Q₂]
    (h₁ : IsXYYX Q₁) (h₂ : IsXYYX Q₂) :
    IsXYYX (Q₁ × Q₂) := by
  intro x y
  exact Prod.ext (h₁ x.1 y.1) (h₂ x.2 y.2)

end Prod

/-! ### Dependent Product (`Pi`) and Trivial (`PUnit`) Quasigroups -/

section Pi

/-- Scoped coordinatewise `Quasigroup` instance on a dependent product `∀ i, Q i` of quasigroups,
extending `Pi.instMul`. -/
scoped instance instQuasigroupPi {ι : Type*} {Q : ι → Type*} [∀ i, Quasigroup (Q i)] :
    Quasigroup (∀ i, Q i) where
  ldiv f g i := Quasigroup.ldiv (f i) (g i)
  rdiv f g i := Quasigroup.rdiv (f i) (g i)
  mul_ldiv_cancel _ _ := funext fun _ ↦ Quasigroup.mul_ldiv_cancel _ _
  ldiv_mul_cancel _ _ := funext fun _ ↦ Quasigroup.ldiv_mul_cancel _ _
  rdiv_mul_cancel _ _ := funext fun _ ↦ Quasigroup.rdiv_mul_cancel _ _
  mul_rdiv_cancel _ _ := funext fun _ ↦ Quasigroup.mul_rdiv_cancel _ _

/-- Coordinatewise evaluation of `Quasigroup.ldiv` on a dependent product of quasigroups. -/
theorem pi_ldiv_apply {ι : Type*} {Q : ι → Type*} [∀ i, Quasigroup (Q i)]
    (f g : ∀ i, Q i) (i : ι) : Quasigroup.ldiv f g i = Quasigroup.ldiv (f i) (g i) := by
  rfl

/-- Coordinatewise evaluation of `Quasigroup.rdiv` on a dependent product of quasigroups. -/
theorem pi_rdiv_apply {ι : Type*} {Q : ι → Type*} [∀ i, Quasigroup (Q i)]
    (f g : ∀ i, Q i) (i : ι) : Quasigroup.rdiv f g i = Quasigroup.rdiv (f i) (g i) := by
  rfl

/-- A dependent product of quasigroups satisfying Schröder's classical identity of generalized
associativity satisfies the same identity. -/
theorem isClassicalSchroderGenAssoc_pi {ι : Type*} {Q : ι → Type*} [∀ i, Quasigroup (Q i)]
    (h : ∀ i, IsClassicalSchroderGenAssoc (Q i)) :
    IsClassicalSchroderGenAssoc (∀ i, Q i) := by
  intro x y z
  exact funext fun i ↦ h i (x i) (y i) (z i)

/-- A dependent product of magmas satisfying Schröder's identity of generalized associativity
satisfies the same identity. -/
theorem isSchroderGenAssoc_pi {ι : Type*} {Q : ι → Type*} [∀ i, Mul (Q i)]
    (h : ∀ i, IsSchroderGenAssoc (Q i)) : IsSchroderGenAssoc (∀ i, Q i) := by
  intro x y z
  exact funext fun i ↦ h i (x i) (y i) (z i)

/-- A dependent product of magmas satisfying Schröder's identity satisfies Schröder's
identity. -/
theorem isSchroder_pi {ι : Type*} {Q : ι → Type*} [∀ i, Mul (Q i)]
    (h : ∀ i, IsSchroder (Q i)) : IsSchroder (∀ i, Q i) := by
  intro x y
  exact funext fun i ↦ h i (x i) (y i)

/-- A dependent product of magmas satisfying Stein's third identity satisfies Stein's third
identity. -/
theorem isSteinThird_pi {ι : Type*} {Q : ι → Type*} [∀ i, Mul (Q i)]
    (h : ∀ i, IsSteinThird (Q i)) : IsSteinThird (∀ i, Q i) := by
  intro x y
  exact funext fun i ↦ h i (x i) (y i)

/-- A dependent product of magmas satisfying `x * (y * (y * x)) = y` satisfies the same
identity. -/
theorem isXYYX_pi {ι : Type*} {Q : ι → Type*} [∀ i, Mul (Q i)]
    (h : ∀ i, IsXYYX (Q i)) : IsXYYX (∀ i, Q i) := by
  intro x y
  exact funext fun i ↦ h i (x i) (y i)

/-- A dependent product of medial magmas is medial. -/
theorem isMedial_pi {ι : Type*} {Q : ι → Type*} [∀ i, Mul (Q i)]
    (h : ∀ i, IsMedial (Q i)) : IsMedial (∀ i, Q i) := by
  intro x y u v
  exact funext fun i ↦ h i (x i) (y i) (u i) (v i)

/-- A dependent product of idempotent magmas is idempotent. -/
theorem isIdempotent_pi {ι : Type*} {Q : ι → Type*} [∀ i, Mul (Q i)]
    (h : ∀ i, IsIdempotent (Q i)) : IsIdempotent (∀ i, Q i) := by
  intro x
  exact funext fun i ↦ h i (x i)

end Pi

section PUnit

/-- Scoped canonical `Quasigroup` instance on `PUnit`, extending `PUnit`'s multiplication. -/
scoped instance instQuasigroupPUnit : Quasigroup PUnit where
  ldiv _ _ := PUnit.unit
  rdiv _ _ := PUnit.unit
  mul_ldiv_cancel _ _ := rfl
  ldiv_mul_cancel _ _ := rfl
  rdiv_mul_cancel _ _ := rfl
  mul_rdiv_cancel _ _ := rfl

/-- Every left division in `PUnit` equals `PUnit.unit`. -/
theorem punit_ldiv_eq (x y : PUnit) : Quasigroup.ldiv x y = PUnit.unit := by
  rfl

/-- Every right division in `PUnit` equals `PUnit.unit`. -/
theorem punit_rdiv_eq (x y : PUnit) : Quasigroup.rdiv x y = PUnit.unit := by
  rfl

/-- `PUnit` satisfies Schröder's classical identity of generalized associativity. -/
theorem isClassicalSchroderGenAssoc_punit : IsClassicalSchroderGenAssoc PUnit := by
  intro _ _ _
  rfl

/-- `PUnit` satisfies Schröder's identity of generalized associativity. -/
theorem isSchroderGenAssoc_punit : IsSchroderGenAssoc PUnit := by
  intro _ _ _
  rfl

/-- `PUnit` satisfies Schröder's identity. -/
theorem isSchroder_punit : IsSchroder PUnit := by
  intro _ _
  rfl

/-- `PUnit` satisfies Stein's third identity. -/
theorem isSteinThird_punit : IsSteinThird PUnit := by
  intro _ _
  rfl

/-- `PUnit` satisfies `x * (y * (y * x)) = y`. -/
theorem isXYYX_punit : IsXYYX PUnit := by
  intro _ _
  rfl

/-- `PUnit` is medial. -/
theorem isMedial_punit : IsMedial PUnit := by
  intro _ _ _ _
  rfl

/-- `PUnit` is idempotent. -/
theorem isIdempotent_punit : IsIdempotent PUnit := by
  intro _
  rfl

end PUnit

/-! ### Reusable `ZMod` Multiplier Automorphisms -/

section ZModMul

/-- Left multiplication by a unit `u : (ZMod n)ˣ` as an additive automorphism of `ZMod n`. -/
@[expose]
def zmodMulAddEquiv {n : ℕ} (u : (ZMod n)ˣ) : ZMod n ≃+ ZMod n where
  toFun x := (u : ZMod n) * x
  invFun x := (↑u⁻¹ : ZMod n) * x
  left_inv x := by
    dsimp only
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv x := by
    dsimp only
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  map_add' := mul_add (u : ZMod n)

@[simp, grind =]
theorem zmodMulAddEquiv_apply {n : ℕ} (u : (ZMod n)ˣ) (x : ZMod n) :
    zmodMulAddEquiv u x = (u : ZMod n) * x :=
  rfl

@[simp, grind =]
theorem zmodMulAddEquiv_symm_apply {n : ℕ} (u : (ZMod n)ˣ) (x : ZMod n) :
    (zmodMulAddEquiv u).symm x = (↑u⁻¹ : ZMod n) * x :=
  rfl

/-- Iterating `zmodMulAddEquiv u` `k` times multiplies by `(u : ZMod n) ^ k`. -/
@[simp]
theorem zmodMulAddEquiv_iterate {n : ℕ} (u : (ZMod n)ˣ) (k : ℕ) (x : ZMod n) :
    ((zmodMulAddEquiv u)^[k]) x = (u : ZMod n) ^ k * x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', zmodMulAddEquiv_apply, ih, pow_succ', mul_assoc]

/-- Every T-quasigroup on `ZMod n` defined by unit multipliers `u` and `v` is medial. -/
theorem isMedial_tQuasigroup_zmodMul {n : ℕ} (u v : (ZMod n)ˣ) :
    IsMedial (TQuasigroup (zmodMulAddEquiv u) (zmodMulAddEquiv v) 0) :=
  TQuasigroup.isMedial_tQuasigroup_iff.mpr fun x ↦ by
    simp only [zmodMulAddEquiv_apply]
    exact mul_left_comm (u : ZMod n) (v : ZMod n) x

end ZModMul

end Papers.arxiv_2206_12844
