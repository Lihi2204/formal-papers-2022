module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Shcherbacov, "Schroder T-quasigroups",
   arXiv:2206.12844, https://arxiv.org/abs/2206.12844. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_12844.Defs

import Mathlib.Data.Fintype.EquivFin

/-!
# Finite Cayley-Table Quasigroups and Affine Field Magmas

Computable finite Cayley-table carrier `FinTableQuasigroup` on `Fin n` (with quasigroup
constructors `ofFinTable` and `ofFinTableAuto` and decidable equational reductions) and the
unrestricted affine field magma `FieldAffineMagma` (`x * y = a * x + (a + 1) * y`) used to
model and test the finite Cayley tables and `GF(2^r)` sharpness counterexamples in
V. A. Shcherbacov's preprint *"Schröder T-quasigroups"* (`arXiv:2206.12844`, CC0 1.0).
-/

public section

namespace Papers.arxiv_2206_12844

open Quasigroup

/-! ### Finite Cayley-Table Quasigroups -/

/-- Carrier wrapper on `Fin n` indexed by an explicit finite Cayley table `tbl : Fin n → Fin n →
Fin n`, avoiding a `Mul (Fin n)` typeclass diamond. -/
@[ext]
structure FinTableQuasigroup {n : ℕ} (tbl : Fin n → Fin n → Fin n) where
  /-- Underlying index in `Fin n`. -/
  val : Fin n

namespace FinTableQuasigroup

section Basic

variable {n : ℕ} {tbl : Fin n → Fin n → Fin n}

/-- Canonical constructor embedding `Fin n` into `FinTableQuasigroup tbl`. -/
@[expose]
def of (x : Fin n) : FinTableQuasigroup tbl :=
  ⟨x⟩

@[simp, grind =]
theorem val_of (x : Fin n) : (of (tbl := tbl) x).val = x :=
  rfl

@[simp, grind =]
theorem of_val (x : FinTableQuasigroup tbl) : of x.val = x :=
  rfl

variable (tbl) in
/-- Canonical bijection between `FinTableQuasigroup tbl` and `Fin n`. -/
@[expose]
def equiv : FinTableQuasigroup tbl ≃ Fin n where
  toFun x := x.val
  invFun := of
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equiv_apply (x : FinTableQuasigroup tbl) : equiv tbl x = x.val :=
  rfl

@[simp, grind =]
theorem equiv_symm_apply (x : Fin n) : (equiv tbl).symm x = of x :=
  rfl

/-- `FinTableQuasigroup tbl` is inhabited by `of 0` whenever `n ≠ 0`. -/
instance instInhabited [NeZero n] : Inhabited (FinTableQuasigroup tbl) :=
  ⟨of 0⟩

/-- `FinTableQuasigroup tbl` is finite. -/
instance instFinite : Finite (FinTableQuasigroup tbl) :=
  Finite.of_equiv (Fin n) (equiv tbl).symm

/-- `FinTableQuasigroup tbl` inherits `Fintype` from `Fin n`. -/
instance instFintype : Fintype (FinTableQuasigroup tbl) :=
  Fintype.ofEquiv (Fin n) (equiv tbl).symm

/-- `FinTableQuasigroup tbl` inherits `DecidableEq` from `Fin n`. -/
instance instDecidableEq : DecidableEq (FinTableQuasigroup tbl) :=
  (equiv tbl).decidableEq

/-- Cardinality of `FinTableQuasigroup tbl` equals `n`. -/
@[simp]
theorem card_finTableQuasigroup : Fintype.card (FinTableQuasigroup tbl) = n :=
  (Fintype.card_congr (equiv tbl)).trans (Fintype.card_fin n)

/-- Multiplication on `FinTableQuasigroup tbl` given by table lookup `tbl x.val y.val`. -/
instance instMul : Mul (FinTableQuasigroup tbl) where
  mul x y := ⟨tbl x.val y.val⟩

@[simp, grind =]
theorem val_mul (x y : FinTableQuasigroup tbl) : (x * y).val = tbl x.val y.val :=
  rfl

/-- Computable left-division table for a finite Cayley table `tbl : Fin n → Fin n → Fin n`:
searches row `x` for the first `z : Fin n` satisfying `tbl x z = y`, defaulting to `y`. -/
@[expose]
def ldivTable (tbl : Fin n → Fin n → Fin n) (x y : Fin n) : Fin n :=
  ((List.finRange n).find? (fun z ↦ tbl x z == y)).getD y

/-- Definitional unfolding of `FinTableQuasigroup.ldivTable`. -/
theorem ldivTable_def (tbl : Fin n → Fin n → Fin n) (x y : Fin n) :
    ldivTable tbl x y = ((List.finRange n).find? (fun z ↦ tbl x z == y)).getD y :=
  rfl

/-- Computable right-division table for a finite Cayley table `tbl : Fin n → Fin n → Fin n`:
searches column `y` for the first `z : Fin n` satisfying `tbl z y = x`, defaulting to `x`. -/
@[expose]
def rdivTable (tbl : Fin n → Fin n → Fin n) (x y : Fin n) : Fin n :=
  ((List.finRange n).find? (fun z ↦ tbl z y == x)).getD x

/-- Definitional unfolding of `FinTableQuasigroup.rdivTable`. -/
theorem rdivTable_def (tbl : Fin n → Fin n → Fin n) (x y : Fin n) :
    rdivTable tbl x y = ((List.finRange n).find? (fun z ↦ tbl z y == x)).getD x :=
  rfl

/-- Equational characterization of `IsSchroderGenAssoc` on `FinTableQuasigroup tbl` in terms of
raw `Fin n` table lookups. -/
theorem isSchroderGenAssoc_finTableQuasigroup_iff :
    IsSchroderGenAssoc (FinTableQuasigroup tbl) ↔
      ∀ x y z : Fin n, tbl (tbl y z) (tbl z (tbl x y)) = x := by
  simp only [isSchroderGenAssoc_iff]
  exact ⟨fun h x y z ↦ congrArg FinTableQuasigroup.val (h (of x) (of y) (of z)),
    fun h x y z ↦ FinTableQuasigroup.ext (h x.val y.val z.val)⟩

/-- Equational characterization of `IsSchroder` on `FinTableQuasigroup tbl` in terms of raw
`Fin n` table lookups. -/
theorem isSchroder_finTableQuasigroup_iff :
    IsSchroder (FinTableQuasigroup tbl) ↔
      ∀ x y : Fin n, tbl (tbl x y) (tbl y x) = x := by
  simp only [isSchroder_iff]
  exact ⟨fun h x y ↦ congrArg FinTableQuasigroup.val (h (of x) (of y)),
    fun h x y ↦ FinTableQuasigroup.ext (h x.val y.val)⟩

/-- Equational characterization of `IsSteinThird` on `FinTableQuasigroup tbl` in terms of raw
`Fin n` table lookups. -/
theorem isSteinThird_finTableQuasigroup_iff :
    IsSteinThird (FinTableQuasigroup tbl) ↔
      ∀ x y : Fin n, tbl (tbl x y) (tbl y x) = y := by
  simp only [isSteinThird_iff]
  exact ⟨fun h x y ↦ congrArg FinTableQuasigroup.val (h (of x) (of y)),
    fun h x y ↦ FinTableQuasigroup.ext (h x.val y.val)⟩

/-- Equational characterization of `IsXYYX` on `FinTableQuasigroup tbl` in terms of raw
`Fin n` table lookups. -/
theorem isXYYX_finTableQuasigroup_iff :
    IsXYYX (FinTableQuasigroup tbl) ↔
      ∀ x y : Fin n, tbl x (tbl y (tbl y x)) = y := by
  simp only [isXYYX_iff]
  exact ⟨fun h x y ↦ congrArg FinTableQuasigroup.val (h (of x) (of y)),
    fun h x y ↦ FinTableQuasigroup.ext (h x.val y.val)⟩

/-- Equational characterization of `Quasigroup.IsIdempotent` on `FinTableQuasigroup tbl` in
terms of raw `Fin n` table lookups. -/
theorem isIdempotent_finTableQuasigroup_iff :
    IsIdempotent (FinTableQuasigroup tbl) ↔ ∀ x : Fin n, tbl x x = x := by
  simp only [isIdempotent_iff]
  exact ⟨fun h x ↦ congrArg FinTableQuasigroup.val (h (of x)),
    fun h x ↦ FinTableQuasigroup.ext (h x.val)⟩

/-- Equational characterization of `Quasigroup.IsMedial` on `FinTableQuasigroup tbl` in terms
of raw `Fin n` table lookups. -/
theorem isMedial_finTableQuasigroup_iff :
    IsMedial (FinTableQuasigroup tbl) ↔
      ∀ x y u v : Fin n, tbl (tbl x y) (tbl u v) = tbl (tbl x u) (tbl y v) := by
  simp only [isMedial_iff]
  exact ⟨fun h x y u v ↦ congrArg FinTableQuasigroup.val (h (of x) (of y) (of u) (of v)),
    fun h x y u v ↦ FinTableQuasigroup.ext (h x.val y.val u.val v.val)⟩

/-- Existence of a left identity element in `FinTableQuasigroup tbl` in terms of `tbl`. -/
theorem hasLeftIdentity_finTableQuasigroup_iff :
    (∃ e : FinTableQuasigroup tbl, ∀ x : FinTableQuasigroup tbl, e * x = x) ↔
      ∃ e : Fin n, ∀ x : Fin n, tbl e x = x :=
  ⟨fun ⟨e, he⟩ ↦ ⟨e.val, fun x ↦ congrArg FinTableQuasigroup.val (he (of x))⟩,
    fun ⟨e, he⟩ ↦ ⟨of e, fun x ↦ FinTableQuasigroup.ext (he x.val)⟩⟩

/-- Existence of a right identity element in `FinTableQuasigroup tbl` in terms of `tbl`. -/
theorem hasRightIdentity_finTableQuasigroup_iff :
    (∃ e : FinTableQuasigroup tbl, ∀ x : FinTableQuasigroup tbl, x * e = x) ↔
      ∃ e : Fin n, ∀ x : Fin n, tbl x e = x :=
  ⟨fun ⟨e, he⟩ ↦ ⟨e.val, fun x ↦ congrArg FinTableQuasigroup.val (he (of x))⟩,
    fun ⟨e, he⟩ ↦ ⟨of e, fun x ↦ FinTableQuasigroup.ext (he x.val)⟩⟩

/-- Associativity of multiplication on `FinTableQuasigroup tbl` in terms of `tbl`. -/
theorem mul_assoc_finTableQuasigroup_iff :
    (∀ x y z : FinTableQuasigroup tbl, (x * y) * z = x * (y * z)) ↔
      ∀ x y z : Fin n, tbl (tbl x y) z = tbl x (tbl y z) :=
  ⟨fun h x y z ↦ congrArg FinTableQuasigroup.val (h (of x) (of y) (of z)),
    fun h x y z ↦ FinTableQuasigroup.ext (h x.val y.val z.val)⟩

/-- Left cancellation for `ldivTable` from right cancellation: since `Fin n` is finite,
surjectivity of `tbl x` implies injectivity, so `ldivTable tbl x (tbl x y) = y`. -/
theorem ldivTable_mul_cancel (hrow : ∀ x y : Fin n, tbl x (ldivTable tbl x y) = y)
    (x y : Fin n) : ldivTable tbl x (tbl x y) = y := by
  have hsurj : Function.Surjective (tbl x) := fun b ↦ ⟨ldivTable tbl x b, hrow x b⟩
  have hinj : Function.Injective (tbl x) := Finite.injective_iff_surjective.mpr hsurj
  exact hinj (hrow x (tbl x y))

/-- Right cancellation for `rdivTable` from left cancellation: since `Fin n` is finite,
surjectivity of `fun z ↦ tbl z y` implies injectivity, so `rdivTable tbl (tbl x y) y = x`. -/
theorem mul_rdivTable_cancel (hcol : ∀ x y : Fin n, tbl (rdivTable tbl x y) y = x)
    (x y : Fin n) : rdivTable tbl (tbl x y) y = x := by
  have hsurj : Function.Surjective (fun z ↦ tbl z y) := fun a ↦ ⟨rdivTable tbl a y, hcol a y⟩
  have hinj : Function.Injective (fun z ↦ tbl z y) := Finite.injective_iff_surjective.mpr hsurj
  exact hinj (hcol (tbl x y) y)

/-- Construct a `Quasigroup (FinTableQuasigroup tbl)` instance from explicit left and right
division tables `ldivTbl`, `rdivTbl` satisfying the four cancellation laws, sharing
`FinTableQuasigroup.instMul`. -/
@[expose, instance_reducible]
def ofFinTable (ldivTbl rdivTbl : Fin n → Fin n → Fin n)
    (hml : ∀ x y : Fin n, tbl x (ldivTbl x y) = y)
    (hlm : ∀ x y : Fin n, ldivTbl x (tbl x y) = y)
    (hrm : ∀ x y : Fin n, tbl (rdivTbl x y) y = x)
    (hmr : ∀ x y : Fin n, rdivTbl (tbl x y) y = x) :
    Quasigroup (FinTableQuasigroup tbl) where
  ldiv x y := ⟨ldivTbl x.val y.val⟩
  rdiv x y := ⟨rdivTbl x.val y.val⟩
  mul_ldiv_cancel x y := FinTableQuasigroup.ext (hml x.val y.val)
  ldiv_mul_cancel x y := FinTableQuasigroup.ext (hlm x.val y.val)
  rdiv_mul_cancel x y := FinTableQuasigroup.ext (hrm x.val y.val)
  mul_rdiv_cancel x y := FinTableQuasigroup.ext (hmr x.val y.val)

@[simp]
theorem ofFinTable_ldiv (ldivTbl rdivTbl : Fin n → Fin n → Fin n)
    (hml : ∀ x y : Fin n, tbl x (ldivTbl x y) = y)
    (hlm : ∀ x y : Fin n, ldivTbl x (tbl x y) = y)
    (hrm : ∀ x y : Fin n, tbl (rdivTbl x y) y = x)
    (hmr : ∀ x y : Fin n, rdivTbl (tbl x y) y = x)
    (x y : FinTableQuasigroup tbl) :
    @Quasigroup.ldiv (FinTableQuasigroup tbl)
      (ofFinTable ldivTbl rdivTbl hml hlm hrm hmr) x y =
        of (ldivTbl x.val y.val) :=
  rfl

@[simp]
theorem ofFinTable_rdiv (ldivTbl rdivTbl : Fin n → Fin n → Fin n)
    (hml : ∀ x y : Fin n, tbl x (ldivTbl x y) = y)
    (hlm : ∀ x y : Fin n, ldivTbl x (tbl x y) = y)
    (hrm : ∀ x y : Fin n, tbl (rdivTbl x y) y = x)
    (hmr : ∀ x y : Fin n, rdivTbl (tbl x y) y = x)
    (x y : FinTableQuasigroup tbl) :
    @Quasigroup.rdiv (FinTableQuasigroup tbl)
      (ofFinTable ldivTbl rdivTbl hml hlm hrm hmr) x y =
        of (rdivTbl x.val y.val) :=
  rfl

/-- Construct a `Quasigroup (FinTableQuasigroup tbl)` instance using the computable row/column
search divisions `ldivTable` and `rdivTable`, requiring only the two right-inverse (`O(n²)`)
checks `hrow` and `hcol`. -/
@[expose, instance_reducible]
def ofFinTableAuto
    (hrow : ∀ x y : Fin n, tbl x (ldivTable tbl x y) = y)
    (hcol : ∀ x y : Fin n, tbl (rdivTable tbl x y) y = x) :
    Quasigroup (FinTableQuasigroup tbl) :=
  ofFinTable (ldivTable tbl) (rdivTable tbl)
    hrow (ldivTable_mul_cancel hrow)
    hcol (mul_rdivTable_cancel hcol)

@[simp]
theorem ofFinTableAuto_ldiv
    (hrow : ∀ x y : Fin n, tbl x (ldivTable tbl x y) = y)
    (hcol : ∀ x y : Fin n, tbl (rdivTable tbl x y) y = x)
    (x y : FinTableQuasigroup tbl) :
    @Quasigroup.ldiv (FinTableQuasigroup tbl) (ofFinTableAuto hrow hcol) x y =
      of (ldivTable tbl x.val y.val) :=
  rfl

@[simp]
theorem ofFinTableAuto_rdiv
    (hrow : ∀ x y : Fin n, tbl x (ldivTable tbl x y) = y)
    (hcol : ∀ x y : Fin n, tbl (rdivTable tbl x y) y = x)
    (x y : FinTableQuasigroup tbl) :
    @Quasigroup.rdiv (FinTableQuasigroup tbl) (ofFinTableAuto hrow hcol) x y =
      of (rdivTable tbl x.val y.val) :=
  rfl

end Basic

end FinTableQuasigroup

/-! ### Unrestricted Affine Field Magma -/

/-- Magma `(K, *)` with multiplication `x * y = a * x + (a + 1) * y` over a ring `K`, modeling the
generalized construction for arbitrary `a : K` (including degenerate `a = 0` and `a = 1`). -/
@[ext]
structure FieldAffineMagma {K : Type*} (a : K) where
  /-- Underlying element of `K`. -/
  val : K

namespace FieldAffineMagma

section Basic

variable {K : Type*} {a : K}

/-- Canonical constructor embedding `K` into `FieldAffineMagma a`. -/
@[expose]
def of (x : K) : FieldAffineMagma a :=
  ⟨x⟩

@[simp, grind =]
theorem val_of (x : K) : (of (a := a) x).val = x :=
  rfl

@[simp, grind =]
theorem of_val (x : FieldAffineMagma a) : of x.val = x :=
  rfl

variable (a) in
/-- Canonical bijection between `FieldAffineMagma a` and `K`. -/
@[expose]
def equiv : FieldAffineMagma a ≃ K where
  toFun x := x.val
  invFun := of
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equiv_apply (x : FieldAffineMagma a) : equiv a x = x.val :=
  rfl

@[simp, grind =]
theorem equiv_symm_apply (x : K) : (equiv a).symm x = of x :=
  rfl

/-- `FieldAffineMagma a` is finite whenever `K` is finite. -/
instance instFinite [Finite K] : Finite (FieldAffineMagma a) :=
  Finite.of_equiv K (equiv a).symm

/-- `FieldAffineMagma a` inherits `Fintype` from `K`. -/
instance instFintype [Fintype K] : Fintype (FieldAffineMagma a) :=
  Fintype.ofEquiv K (equiv a).symm

/-- `FieldAffineMagma a` inherits `DecidableEq` from `K`. -/
instance instDecidableEq [DecidableEq K] : DecidableEq (FieldAffineMagma a) :=
  (equiv a).decidableEq

/-- Multiplication on `FieldAffineMagma a`: `x * y = a * x + (a + 1) * y`. -/
instance instMul [Semiring K] : Mul (FieldAffineMagma a) where
  mul x y := ⟨a * x.val + (a + 1) * y.val⟩

@[simp, grind =]
theorem val_mul [Semiring K] (x y : FieldAffineMagma a) :
    (x * y).val = a * x.val + (a + 1) * y.val :=
  rfl

/-- Cardinality of a finite `FieldAffineMagma a` equals the cardinality of `K`. -/
@[simp]
theorem card_fieldAffineMagma [Fintype K] :
    Fintype.card (FieldAffineMagma a) = Fintype.card K :=
  Fintype.card_congr (equiv a)

end Basic

end FieldAffineMagma

end Papers.arxiv_2206_12844
