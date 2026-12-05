module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Shcherbacov, "Schroder T-quasigroups",
   arXiv:2206.12844, https://arxiv.org/abs/2206.12844. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2206_12844.FinTable

import Mathlib.Tactic.Ring

/-!
# Order Spectrum and Small Cayley Tables for $x(y \cdot yx) = y$

Formalization of Subsection 1.3 and Example 5 (`\label{ex-5}`) of V. A. Shcherbacov's preprint
*"Schröder T-quasigroups"* (`arXiv:2206.12844`, CC0 1.0) on standard Lean axioms:

- Verification of the seven valid finite Cayley-table quasigroups of orders `3, 4, 5, 7, 8, 9, 11`
  satisfying `IsXYYX` (`x * (y * (y * x)) = y`).
- Verification that the printed order-`12` Cayley table (`xyyx12InvalidTbl`) is a quasigroup that
  fails `IsXYYX` at `(0, 0)`, paired with a valid order-`12` `IsXYYX` quasigroup built as the
  direct product `FinTableQuasigroup xyyx3Tbl × FinTableQuasigroup xyyx4Tbl`.
- Construction of the medial order-`23` T-quasigroup `x * y = 4 * x - 3 * y` on `ZMod 23`
  satisfying `IsXYYX`, and the multiplicative order spectrum
  `3^n₁ * 4^n₂ * 5^n₃ * 7^n₄ * 8^n₅ * 11^n₆ * 23^n₇` (`exists_isXYYX_card_eq_pow_prod`).

## Source correspondence

`main.tex` (`arXiv:2206.12844`, CC0 1.0):
- Subsection 1.3 Cayley tables (lines 290--393): `xyyx3Tbl`--`xyyx11Tbl`, `xyyx12InvalidTbl`,
  `isXYYX_xyyx3`--`isXYYX_xyyx11`, `not_isXYYX_xyyx12Invalid`, `isXYYX_xyyx3_prod_xyyx4`,
  `exists_isXYYX_card_eq_twelve`.
- `\label{ex-5}` (lines 729--736): `xyyx23Phi`, `xyyx23Psi`, `isMedial_tQuasigroup_xyyx23`,
  `isTQuasigroup_tQuasigroup_xyyx23`, `isXYYX_tQuasigroup_xyyx23`, `card_tQuasigroup_xyyx23`.
- Subsection 1.3 Lemma (lines 404--413): `exists_isXYYX_card_eq_pow_prod`.
-/

public section

namespace Papers.arxiv_2206_12844

open Quasigroup

/-! ### Private Algebraic and Table Helpers -/

private theorem isXYYX_tQuasigroup_zmodMul {n : ℕ} (u v : (ZMod n)ˣ)
    (h1 : (u : ZMod n) + (v : ZMod n) ^ 3 = 0)
    (h2 : (v : ZMod n) * (u : ZMod n) + (v : ZMod n) ^ 2 * (u : ZMod n) = 1) :
    IsXYYX (TQuasigroup (zmodMulAddEquiv u) (zmodMulAddEquiv v) 0) := by
  rw [isXYYX_iff]
  intro x y
  apply TQuasigroup.ext
  simp only [TQuasigroup.val_mul, zmodMulAddEquiv_apply, add_zero]
  have hval : (u : ZMod n) * x.val +
      (v : ZMod n) * ((u : ZMod n) * y.val +
        (v : ZMod n) * ((u : ZMod n) * y.val + (v : ZMod n) * x.val)) =
      ((u : ZMod n) + (v : ZMod n) ^ 3) * x.val +
        ((v : ZMod n) * (u : ZMod n) + (v : ZMod n) ^ 2 * (u : ZMod n)) * y.val := by
    ring
  rw [hval, h1, h2, zero_mul, one_mul, zero_add]

private theorem not_isXYYX_of_zero_zero {n : ℕ} [NeZero n]
    {tbl : Fin n → Fin n → Fin n} (h : tbl 0 (tbl 0 (tbl 0 0)) ≠ 0) :
    ¬ IsXYYX (FinTableQuasigroup tbl) := by
  intro hxy
  rw [isXYYX_iff] at hxy
  exact h (congrArg FinTableQuasigroup.val
    (hxy (FinTableQuasigroup.of 0) (FinTableQuasigroup.of 0)))

/-! ### Small Cayley Tables and Order-12 Product Repair -/

section XYYXTables

/-- Printed order-`3` Cayley table satisfying `x * (y * (y * x)) = y`. -/
@[expose]
def xyyx3Tbl : Fin 3 → Fin 3 → Fin 3
  | 0 => ![0, 1, 2]
  | 1 => ![2, 0, 1]
  | 2 => ![1, 2, 0]

/-- Printed order-`4` Cayley table satisfying `x * (y * (y * x)) = y`. -/
@[expose]
def xyyx4Tbl : Fin 4 → Fin 4 → Fin 4
  | 0 => ![0, 2, 3, 1]
  | 1 => ![1, 3, 2, 0]
  | 2 => ![2, 0, 1, 3]
  | 3 => ![3, 1, 0, 2]

/-- Printed order-`5` Cayley table satisfying `x * (y * (y * x)) = y`. -/
@[expose]
def xyyx5Tbl : Fin 5 → Fin 5 → Fin 5
  | 0 => ![0, 2, 4, 1, 3]
  | 1 => ![2, 1, 3, 4, 0]
  | 2 => ![4, 3, 2, 0, 1]
  | 3 => ![1, 4, 0, 3, 2]
  | 4 => ![3, 0, 1, 2, 4]

/-- Printed order-`7` Cayley table satisfying `x * (y * (y * x)) = y`. -/
@[expose]
def xyyx7Tbl : Fin 7 → Fin 7 → Fin 7
  | 0 => ![0, 2, 3, 1, 5, 6, 4]
  | 1 => ![4, 1, 6, 0, 3, 2, 5]
  | 2 => ![5, 0, 2, 4, 6, 1, 3]
  | 3 => ![6, 5, 0, 3, 1, 4, 2]
  | 4 => ![1, 6, 5, 2, 4, 3, 0]
  | 5 => ![2, 3, 4, 6, 0, 5, 1]
  | 6 => ![3, 4, 1, 5, 2, 0, 6]

/-- Printed order-`8` Cayley table satisfying `x * (y * (y * x)) = y`. -/
@[expose]
def xyyx8Tbl : Fin 8 → Fin 8 → Fin 8
  | 0 => ![0, 2, 4, 1, 6, 3, 7, 5]
  | 1 => ![6, 1, 5, 2, 0, 7, 3, 4]
  | 2 => ![7, 4, 2, 5, 3, 6, 0, 1]
  | 3 => ![4, 7, 0, 3, 5, 1, 2, 6]
  | 4 => ![5, 3, 6, 7, 4, 2, 1, 0]
  | 5 => ![2, 0, 7, 6, 1, 5, 4, 3]
  | 6 => ![3, 5, 1, 4, 7, 0, 6, 2]
  | 7 => ![1, 6, 3, 0, 2, 4, 5, 7]

/-- Printed order-`9` Cayley table satisfying `x * (y * (y * x)) = y`. -/
@[expose]
def xyyx9Tbl : Fin 9 → Fin 9 → Fin 9
  | 0 => ![0, 1, 2, 3, 4, 5, 6, 7, 8]
  | 1 => ![2, 0, 1, 8, 6, 4, 5, 3, 7]
  | 2 => ![1, 2, 0, 7, 5, 6, 4, 8, 3]
  | 3 => ![4, 5, 6, 0, 3, 7, 8, 1, 2]
  | 4 => ![3, 7, 8, 4, 0, 1, 2, 5, 6]
  | 5 => ![8, 3, 7, 6, 2, 0, 1, 4, 5]
  | 6 => ![7, 8, 3, 5, 1, 2, 0, 6, 4]
  | 7 => ![6, 4, 5, 2, 8, 3, 7, 0, 1]
  | 8 => ![5, 6, 4, 1, 7, 8, 3, 2, 0]

/-- Printed order-`11` Cayley table satisfying `x * (y * (y * x)) = y`. -/
@[expose]
def xyyx11Tbl : Fin 11 → Fin 11 → Fin 11
  | 0 => ![0, 2, 4, 1, 5, 3, 7, 9, 6, 10, 8]
  | 1 => ![8, 1, 7, 10, 0, 2, 9, 6, 3, 5, 4]
  | 2 => ![6, 8, 2, 4, 9, 0, 1, 10, 5, 7, 3]
  | 3 => ![10, 6, 0, 3, 1, 9, 8, 4, 7, 2, 5]
  | 4 => ![7, 5, 6, 0, 4, 10, 3, 2, 1, 8, 9]
  | 5 => ![9, 0, 3, 8, 7, 5, 2, 1, 10, 4, 6]
  | 6 => ![4, 10, 9, 5, 8, 1, 6, 3, 2, 0, 7]
  | 7 => ![5, 3, 8, 2, 10, 6, 4, 7, 9, 1, 0]
  | 8 => ![2, 7, 10, 9, 3, 4, 5, 0, 8, 6, 1]
  | 9 => ![3, 4, 1, 7, 6, 8, 10, 5, 0, 9, 2]
  | 10 => ![1, 9, 5, 6, 2, 7, 0, 8, 4, 3, 10]

/-- Printed order-`12` Cayley table, which is a quasigroup but fails `x * (y * (y * x)) = y`. -/
@[expose]
def xyyx12InvalidTbl : Fin 12 → Fin 12 → Fin 12
  | 0 => ![1, 0, 2, 3, 4, 7, 6, 5, 8, 11, 10, 9]
  | 1 => ![0, 1, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10]
  | 2 => ![2, 3, 0, 1, 6, 5, 4, 7, 10, 9, 8, 11]
  | 3 => ![3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8]
  | 4 => ![4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 3]
  | 5 => ![7, 4, 5, 6, 10, 8, 11, 9, 2, 0, 3, 1]
  | 6 => ![6, 7, 4, 5, 9, 11, 8, 10, 1, 3, 0, 2]
  | 7 => ![5, 6, 7, 4, 11, 10, 9, 8, 3, 2, 1, 0]
  | 8 => ![8, 9, 10, 11, 0, 2, 1, 3, 4, 5, 6, 7]
  | 9 => ![11, 8, 9, 10, 1, 0, 3, 2, 5, 6, 7, 4]
  | 10 => ![10, 11, 8, 9, 2, 3, 0, 1, 6, 7, 4, 5]
  | 11 => ![9, 10, 11, 8, 3, 1, 2, 0, 7, 4, 5, 6]

/-- `Quasigroup` instance on `FinTableQuasigroup xyyx3Tbl`. -/
instance instQuasigroupXyyx3 : Quasigroup (FinTableQuasigroup xyyx3Tbl) :=
  FinTableQuasigroup.ofFinTableAuto (by decide) (by decide)

/-- `Quasigroup` instance on `FinTableQuasigroup xyyx4Tbl`. -/
instance instQuasigroupXyyx4 : Quasigroup (FinTableQuasigroup xyyx4Tbl) :=
  FinTableQuasigroup.ofFinTableAuto (by decide) (by decide)

/-- `Quasigroup` instance on `FinTableQuasigroup xyyx5Tbl`. -/
instance instQuasigroupXyyx5 : Quasigroup (FinTableQuasigroup xyyx5Tbl) :=
  FinTableQuasigroup.ofFinTableAuto (by decide) (by decide)

/-- `Quasigroup` instance on `FinTableQuasigroup xyyx7Tbl`. -/
instance instQuasigroupXyyx7 : Quasigroup (FinTableQuasigroup xyyx7Tbl) :=
  FinTableQuasigroup.ofFinTableAuto (by decide) (by decide)

/-- `Quasigroup` instance on `FinTableQuasigroup xyyx8Tbl`. -/
instance instQuasigroupXyyx8 : Quasigroup (FinTableQuasigroup xyyx8Tbl) :=
  FinTableQuasigroup.ofFinTableAuto (by decide) (by decide)

/-- `Quasigroup` instance on `FinTableQuasigroup xyyx9Tbl`. -/
instance instQuasigroupXyyx9 : Quasigroup (FinTableQuasigroup xyyx9Tbl) :=
  FinTableQuasigroup.ofFinTableAuto (by decide) (by decide)

/-- `Quasigroup` instance on `FinTableQuasigroup xyyx11Tbl`. -/
instance instQuasigroupXyyx11 : Quasigroup (FinTableQuasigroup xyyx11Tbl) :=
  FinTableQuasigroup.ofFinTableAuto (by decide) (by decide)

/-- `Quasigroup` instance on `FinTableQuasigroup xyyx12InvalidTbl`. -/
instance instQuasigroupXyyx12Invalid : Quasigroup (FinTableQuasigroup xyyx12InvalidTbl) :=
  FinTableQuasigroup.ofFinTableAuto (by decide) (by decide)

/-- The order-`3` Cayley table `xyyx3Tbl` satisfies `IsXYYX`. -/
theorem isXYYX_xyyx3 : IsXYYX (FinTableQuasigroup xyyx3Tbl) :=
  FinTableQuasigroup.isXYYX_finTableQuasigroup_iff.mpr (by decide)

/-- The order-`4` Cayley table `xyyx4Tbl` satisfies `IsXYYX`. -/
theorem isXYYX_xyyx4 : IsXYYX (FinTableQuasigroup xyyx4Tbl) :=
  FinTableQuasigroup.isXYYX_finTableQuasigroup_iff.mpr (by decide)

/-- The order-`5` Cayley table `xyyx5Tbl` satisfies `IsXYYX`. -/
theorem isXYYX_xyyx5 : IsXYYX (FinTableQuasigroup xyyx5Tbl) :=
  FinTableQuasigroup.isXYYX_finTableQuasigroup_iff.mpr (by decide)

/-- The order-`7` Cayley table `xyyx7Tbl` satisfies `IsXYYX`. -/
theorem isXYYX_xyyx7 : IsXYYX (FinTableQuasigroup xyyx7Tbl) :=
  FinTableQuasigroup.isXYYX_finTableQuasigroup_iff.mpr (by decide)

/-- The order-`8` Cayley table `xyyx8Tbl` satisfies `IsXYYX`. -/
theorem isXYYX_xyyx8 : IsXYYX (FinTableQuasigroup xyyx8Tbl) :=
  FinTableQuasigroup.isXYYX_finTableQuasigroup_iff.mpr (by decide)

/-- The order-`9` Cayley table `xyyx9Tbl` satisfies `IsXYYX`. -/
theorem isXYYX_xyyx9 : IsXYYX (FinTableQuasigroup xyyx9Tbl) :=
  FinTableQuasigroup.isXYYX_finTableQuasigroup_iff.mpr (by decide)

/-- The order-`11` Cayley table `xyyx11Tbl` satisfies `IsXYYX`. -/
theorem isXYYX_xyyx11 : IsXYYX (FinTableQuasigroup xyyx11Tbl) :=
  FinTableQuasigroup.isXYYX_finTableQuasigroup_iff.mpr (by decide)

/-- The printed order-`12` Cayley table `xyyx12InvalidTbl` fails `IsXYYX` at `(0, 0)`, since
`0 * (0 * (0 * 0)) = 1 ≠ 0`. -/
theorem not_isXYYX_xyyx12Invalid : ¬ IsXYYX (FinTableQuasigroup xyyx12InvalidTbl) :=
  not_isXYYX_of_zero_zero (by decide)

/-- The direct product `FinTableQuasigroup xyyx3Tbl × FinTableQuasigroup xyyx4Tbl` is a valid
order-`12` quasigroup satisfying `IsXYYX`. -/
theorem isXYYX_xyyx3_prod_xyyx4 :
    IsXYYX (FinTableQuasigroup xyyx3Tbl × FinTableQuasigroup xyyx4Tbl) :=
  isXYYX_prod isXYYX_xyyx3 isXYYX_xyyx4

/-- The direct product `FinTableQuasigroup xyyx3Tbl × FinTableQuasigroup xyyx4Tbl` has cardinality
`12`. -/
theorem card_xyyx3_prod_xyyx4 :
    Fintype.card (FinTableQuasigroup xyyx3Tbl × FinTableQuasigroup xyyx4Tbl) = 12 := by
  simp only [Fintype.card_prod, FinTableQuasigroup.card_finTableQuasigroup]

/-- Existence of a genuine order-`12` quasigroup satisfying `IsXYYX`. -/
theorem exists_isXYYX_card_eq_twelve :
    ∃ (Q : Type) (_ : Fintype Q) (_ : Quasigroup Q), IsXYYX Q ∧ Fintype.card Q = 12 :=
  ⟨FinTableQuasigroup xyyx3Tbl × FinTableQuasigroup xyyx4Tbl, inferInstance, inferInstance,
    isXYYX_xyyx3_prod_xyyx4, card_xyyx3_prod_xyyx4⟩

end XYYXTables

/-! ### Order-23 T-Quasigroup and Multiplicative Order Spectrum -/

section XYYXSpectrum

/-- Left automorphism `φ(x) = 4 * x` on `ZMod 23` for the order-`23` medial `IsXYYX`
T-quasigroup. -/
@[expose]
def xyyx23Phi : ZMod 23 ≃+ ZMod 23 :=
  zmodMulAddEquiv ⟨4, 6, by decide, by decide⟩

/-- Definitional unfolding of `xyyx23Phi`. -/
theorem xyyx23Phi_def : xyyx23Phi = zmodMulAddEquiv ⟨4, 6, by decide, by decide⟩ :=
  rfl

@[simp, grind =]
theorem xyyx23Phi_apply (x : ZMod 23) : xyyx23Phi x = 4 * x :=
  rfl

@[simp, grind =]
theorem xyyx23Phi_symm_apply (x : ZMod 23) : xyyx23Phi.symm x = 6 * x :=
  rfl

/-- Right automorphism `ψ(y) = -3 * y = 20 * y` on `ZMod 23` for the order-`23` medial `IsXYYX`
T-quasigroup. -/
@[expose]
def xyyx23Psi : ZMod 23 ≃+ ZMod 23 :=
  zmodMulAddEquiv ⟨20, 15, by decide, by decide⟩

/-- Definitional unfolding of `xyyx23Psi`. -/
theorem xyyx23Psi_def : xyyx23Psi = zmodMulAddEquiv ⟨20, 15, by decide, by decide⟩ :=
  rfl

@[simp, grind =]
theorem xyyx23Psi_apply (x : ZMod 23) : xyyx23Psi x = 20 * x :=
  rfl

@[simp, grind =]
theorem xyyx23Psi_symm_apply (x : ZMod 23) : xyyx23Psi.symm x = 15 * x :=
  rfl

/-- The order-`23` T-quasigroup `x * y = 4 * x + 20 * y` on `ZMod 23` is medial. -/
theorem isMedial_tQuasigroup_xyyx23 : IsMedial (TQuasigroup xyyx23Phi xyyx23Psi 0) :=
  isMedial_tQuasigroup_zmodMul _ _

/-- The order-`23` T-quasigroup `x * y = 4 * x + 20 * y` on `ZMod 23` satisfies `IsTQuasigroup`. -/
theorem isTQuasigroup_tQuasigroup_xyyx23 : IsTQuasigroup (TQuasigroup xyyx23Phi xyyx23Psi 0) :=
  TQuasigroup.isTQuasigroup_tQuasigroup

/-- The order-`23` T-quasigroup `x * y = 4 * x + 20 * y` on `ZMod 23` satisfies `IsXYYX`. -/
theorem isXYYX_tQuasigroup_xyyx23 : IsXYYX (TQuasigroup xyyx23Phi xyyx23Psi 0) :=
  isXYYX_tQuasigroup_zmodMul _ _ (by decide) (by decide)

/-- The order-`23` T-quasigroup `TQuasigroup xyyx23Phi xyyx23Psi 0` has cardinality `23`. -/
theorem card_tQuasigroup_xyyx23 :
    Fintype.card (TQuasigroup xyyx23Phi xyyx23Psi 0) = 23 :=
  TQuasigroup.card_tQuasigroup.trans (ZMod.card 23)

/-- Multiplicative order spectrum for `IsXYYX`: for all natural numbers `n₁, ..., n₇`, there exists
a finite quasigroup `Q` satisfying `x * (y * (y * x)) = y` of cardinality
`3^n₁ * 4^n₂ * 5^n₃ * 7^n₄ * 8^n₅ * 11^n₆ * 23^n₇`. -/
theorem exists_isXYYX_card_eq_pow_prod (n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : Quasigroup Q),
      IsXYYX Q ∧
        Fintype.card Q = 3 ^ n₁ * 4 ^ n₂ * 5 ^ n₃ * 7 ^ n₄ * 8 ^ n₅ * 11 ^ n₆ * 23 ^ n₇ := by
  let Q :=
    (Fin n₁ → FinTableQuasigroup xyyx3Tbl) ×
    (Fin n₂ → FinTableQuasigroup xyyx4Tbl) ×
    (Fin n₃ → FinTableQuasigroup xyyx5Tbl) ×
    (Fin n₄ → FinTableQuasigroup xyyx7Tbl) ×
    (Fin n₅ → FinTableQuasigroup xyyx8Tbl) ×
    (Fin n₆ → FinTableQuasigroup xyyx11Tbl) ×
    (Fin n₇ → TQuasigroup xyyx23Phi xyyx23Psi 0)
  refine ⟨Q, inferInstance, inferInstance, ?_, ?_⟩
  · refine isXYYX_prod (isXYYX_pi fun _ ↦ isXYYX_xyyx3) ?_
    refine isXYYX_prod (isXYYX_pi fun _ ↦ isXYYX_xyyx4) ?_
    refine isXYYX_prod (isXYYX_pi fun _ ↦ isXYYX_xyyx5) ?_
    refine isXYYX_prod (isXYYX_pi fun _ ↦ isXYYX_xyyx7) ?_
    refine isXYYX_prod (isXYYX_pi fun _ ↦ isXYYX_xyyx8) ?_
    exact isXYYX_prod (isXYYX_pi fun _ ↦ isXYYX_xyyx11)
      (isXYYX_pi fun _ ↦ isXYYX_tQuasigroup_xyyx23)
  · simp only [Q, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      FinTableQuasigroup.card_finTableQuasigroup, card_tQuasigroup_xyyx23, mul_assoc]

end XYYXSpectrum

end Papers.arxiv_2206_12844
