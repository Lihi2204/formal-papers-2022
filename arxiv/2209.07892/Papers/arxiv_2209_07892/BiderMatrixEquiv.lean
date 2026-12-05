module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Mancini, "Biderivations of
   low-dimensional Leibniz algebras", arXiv:2209.07892, https://arxiv.org/abs/2209.07892v1, DOI:
   https://doi.org/10.1007/978-3-031-32707-0_8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07892.TableCore
import Mathlib.Tactic.Ring

/-!
# Matrix Representation of Biderivations as a Right Leibniz Algebra

This module establishes the correspondence between linear endomorphisms of `TableLeibniz F n c`
and `n × n` matrices in the standard basis, equips the submodule `biderMatrixSubmodule c` of
valid biderivation matrix pairs with its right Leibniz algebra bracket
`⁅(M₁, N₁), (M₂, N₂)⁆ = (M₁ M₂ - M₂ M₁, N₁ M₂ - M₂ N₁)`, constructs both the linear equivalence
`biderMatrixEquiv` and the right Leibniz algebra isomorphism `biderMatrixRightLeibnizEquiv`
between `RightLeibnizBiderivation F (TableLeibniz F n c)` and `biderMatrixSubmodule c`, and
computes the matrix representation `innerBiderMatrix` of inner biderivations.

## Main declarations

- `biderMatrixSubmodule`, `biderMatrixSubmodule_bracket`,
  `instRightLeibnizRingBiderMatrixSubmodule`, `instRightLeibnizAlgebraBiderMatrixSubmodule`:
  submodule and right Leibniz algebra structure on valid biderivation matrix pairs.
- `tableLinearOfMatrix`, `matrixOfTableLinear`, `tableLinearOfMatrix_mul`,
  `matrixOfTableLinear_comp`: ring-homomorphic matrix-to-endomorphism conversion on
  `TableLeibniz F n c`.
- `isDerMatrix_iff_isDerivation`, `isAntiDerMatrix_iff_isAntiDerivation`,
  `isBiderCompatMatrix_iff`: coordinate-to-operator equivalences.
- `biderOfMatrix`, `matrixOfBider`, `biderMatrixEquiv`, `biderMatrixRightLeibnizEquiv`,
  `innerBiderMatrix`, `biderMatrixEquiv_innerBideriv`: linear and right Leibniz algebra
  equivalences and inner biderivation matrices.

## Source correspondence

- `Biderivations_of_low-dimensional_Leibniz_algebras.tex`, lines 149–172, 196–220:
  `biderMatrixSubmodule`, `biderMatrixEquiv`, `biderMatrixRightLeibnizEquiv`, `innerBiderMatrix`.

## Notes

None.
-/

public section

namespace Papers.arxiv_2209_07892

open Finset Matrix

section BiderMatrixAlgebra

variable {F : Type*} [CommRing F] {n : ℕ}

/-- Submodule of valid biderivation matrix pairs `(M, N)` for structure constants `c`. -/
@[expose]
def biderMatrixSubmodule (c : Fin n → Fin n → Fin n → F) :
    Submodule F (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F) where
  carrier := {p | IsBiderMatrix c p.1 p.2}
  zero_mem' := ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  add_mem' {p q} hp hq := by
    refine ⟨fun i j l ↦ ?_, fun i j l ↦ ?_, fun i j l ↦ ?_⟩
    · simp only [Prod.fst_add, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      rw [hp.1 i j l, hq.1 i j l]
      ring
    · simp only [Prod.snd_add, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      rw [hp.2.1 i j l, hq.2.1 i j l]
      ring
    · simp only [Prod.fst_add, Prod.snd_add, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      rw [hp.2.2 i j l, hq.2.2 i j l]
  smul_mem' r {p} hp := by
    refine ⟨fun i j l ↦ ?_, fun i j l ↦ ?_, fun i j l ↦ ?_⟩
    · simp only [Prod.smul_fst, Matrix.smul_apply, smul_eq_mul]
      have h1 : (∑ m, c i j m * (r * p.1 l m)) = r * ∑ m, c i j m * p.1 l m := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      have h2 : (∑ m, r * p.1 m i * c m j l) = r * ∑ m, p.1 m i * c m j l := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      have h3 : (∑ m, r * p.1 m j * c i m l) = r * ∑ m, p.1 m j * c i m l := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [h1, h2, h3, hp.1 i j l, mul_add]
    · simp only [Prod.smul_snd, Matrix.smul_apply, smul_eq_mul]
      have h1 : (∑ m, c i j m * (r * p.2 l m)) = r * ∑ m, c i j m * p.2 l m := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      have h2 : (∑ m, r * p.2 m i * c m j l) = r * ∑ m, p.2 m i * c m j l := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      have h3 : (∑ m, r * p.2 m j * c m i l) = r * ∑ m, p.2 m j * c m i l := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [h1, h2, h3, hp.2.1 i j l, mul_sub]
    · simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, smul_eq_mul]
      have h1 : (∑ m, r * p.1 m j * c i m l) = r * ∑ m, p.1 m j * c i m l := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      have h2 : (∑ m, r * p.2 m j * c i m l) = r * ∑ m, p.2 m j * c i m l := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [h1, h2, hp.2.2 i j l]

@[simp] theorem mem_biderMatrixSubmodule_iff (c : Fin n → Fin n → Fin n → F)
    (p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F) :
    p ∈ biderMatrixSubmodule c ↔ IsBiderMatrix c p.1 p.2 := Iff.rfl

/-- Converts an `n × n` matrix `M` to an `F`-linear endomorphism of `TableLeibniz F n c`
via `M(e_j) = ∑_l M l j • e_l`. -/
@[expose]
def tableLinearOfMatrix (c : Fin n → Fin n → Fin n → F) (M : Matrix (Fin n) (Fin n) F) :
    TableLeibniz F n c →ₗ[F] TableLeibniz F n c where
  toFun x := ⟨fun l ↦ ∑ j : Fin n, M l j * x.val j⟩
  map_add' x y := by
    ext l; simp only [TableLeibniz.add_val, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    ext l
    simp only [TableLeibniz.smul_val, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

@[simp] theorem tableLinearOfMatrix_apply_val (c : Fin n → Fin n → Fin n → F)
    (M : Matrix (Fin n) (Fin n) F) (x : TableLeibniz F n c) (l : Fin n) :
    (tableLinearOfMatrix c M x).val l = ∑ j : Fin n, M l j * x.val j := by
  simp [tableLinearOfMatrix]

theorem tableLinearOfMatrix_basis_val (c : Fin n → Fin n → Fin n → F)
    (M : Matrix (Fin n) (Fin n) F) (j l : Fin n) :
    (tableLinearOfMatrix c M (TableLeibniz.basis c j)).val l = M l j := by
  simp only [tableLinearOfMatrix_apply_val, TableLeibniz.basis_val, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

theorem tableLinearOfMatrix_sub (c : Fin n → Fin n → Fin n → F)
    (M₁ M₂ : Matrix (Fin n) (Fin n) F) :
    tableLinearOfMatrix c (M₁ - M₂) =
      tableLinearOfMatrix c M₁ - tableLinearOfMatrix c M₂ := by
  ext x l
  simp only [LinearMap.sub_apply, TableLeibniz.sub_val, tableLinearOfMatrix_apply_val,
    Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem tableLinearOfMatrix_mul (c : Fin n → Fin n → Fin n → F)
    (M₁ M₂ : Matrix (Fin n) (Fin n) F) :
    tableLinearOfMatrix c (M₁ * M₂) =
      (tableLinearOfMatrix c M₁).comp (tableLinearOfMatrix c M₂) := by
  ext x l
  simp only [LinearMap.comp_apply, tableLinearOfMatrix_apply_val, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Extracts the matrix of an `F`-linear endomorphism of `TableLeibniz F n c` in the standard
basis. -/
@[expose]
noncomputable def matrixOfTableLinear (c : Fin n → Fin n → Fin n → F)
    (f : TableLeibniz F n c →ₗ[F] TableLeibniz F n c) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun l j ↦ (f (TableLeibniz.basis c j)).val l

@[simp] theorem matrixOfTableLinear_apply (c : Fin n → Fin n → Fin n → F)
    (f : TableLeibniz F n c →ₗ[F] TableLeibniz F n c) (l j : Fin n) :
    matrixOfTableLinear c f l j = (f (TableLeibniz.basis c j)).val l := by
  simp [matrixOfTableLinear]

@[simp] theorem matrixOfTableLinear_tableLinearOfMatrix (c : Fin n → Fin n → Fin n → F)
    (M : Matrix (Fin n) (Fin n) F) :
    matrixOfTableLinear c (tableLinearOfMatrix c M) = M := by
  ext l j; simp

@[simp] theorem tableLinearOfMatrix_matrixOfTableLinear (c : Fin n → Fin n → Fin n → F)
    (f : TableLeibniz F n c →ₗ[F] TableLeibniz F n c) :
    tableLinearOfMatrix c (matrixOfTableLinear c f) = f := by
  refine (TableLeibniz.basis c).ext fun j ↦ ?_
  ext l; simp

theorem matrixOfTableLinear_sub (c : Fin n → Fin n → Fin n → F)
    (f g : TableLeibniz F n c →ₗ[F] TableLeibniz F n c) :
    matrixOfTableLinear c (f - g) =
      matrixOfTableLinear c f - matrixOfTableLinear c g := by
  ext l j; simp

theorem matrixOfTableLinear_comp (c : Fin n → Fin n → Fin n → F)
    (f g : TableLeibniz F n c →ₗ[F] TableLeibniz F n c) :
    matrixOfTableLinear c (f.comp g) =
      matrixOfTableLinear c f * matrixOfTableLinear c g := by
  rw [← matrixOfTableLinear_tableLinearOfMatrix c
    (matrixOfTableLinear c f * matrixOfTableLinear c g),
    tableLinearOfMatrix_mul,
    tableLinearOfMatrix_matrixOfTableLinear,
    tableLinearOfMatrix_matrixOfTableLinear]

section BiderivationMatrixBridge

private theorem sum_single_mul (g : Fin n → F) (j : Fin n) :
    (∑ b : Fin n, (if b = j then (1 : F) else 0) * g b) = g j := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private theorem sum_basis_mul_left (f : Fin n → Fin n → F) (i : Fin n) :
    (∑ a : Fin n, ∑ b : Fin n, (if a = i then (1 : F) else 0) * f a b) = ∑ b : Fin n, f i b := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [ha]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private theorem sum_basis_mul_right (f : Fin n → Fin n → F) (j : Fin n) :
    (∑ a : Fin n, ∑ b : Fin n, (if b = j then (1 : F) else 0) * f a b) = ∑ a : Fin n, f a j := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact sum_single_mul (f a) j

private theorem tableBracket_add_left (c : Fin n → Fin n → Fin n → F)
    (x y z : TableLeibniz F n c) :
    ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  ext l
  simp only [TableLeibniz.bracket_val, TableLeibniz.add_val, add_mul, Finset.sum_add_distrib]

private theorem tableBracket_add_right (c : Fin n → Fin n → Fin n → F)
    (x y z : TableLeibniz F n c) :
    ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  ext l
  simp only [TableLeibniz.bracket_val, TableLeibniz.add_val, mul_add, add_mul,
    Finset.sum_add_distrib]

private theorem tableBracket_sub_left (c : Fin n → Fin n → Fin n → F)
    (x y z : TableLeibniz F n c) :
    ⁅x - y, z⁆ = ⁅x, z⁆ - ⁅y, z⁆ := by
  ext l
  simp only [TableLeibniz.bracket_val, TableLeibniz.sub_val, sub_mul, Finset.sum_sub_distrib]

private theorem tableBracket_sub_right (c : Fin n → Fin n → Fin n → F)
    (x y z : TableLeibniz F n c) :
    ⁅x, y - z⁆ = ⁅x, y⁆ - ⁅x, z⁆ := by
  ext l
  simp only [TableLeibniz.bracket_val, TableLeibniz.sub_val, mul_sub, sub_mul,
    Finset.sum_sub_distrib]

/-- A matrix `M` satisfies `IsDerMatrix c M` iff `tableLinearOfMatrix c M` is a derivation. -/
theorem isDerMatrix_iff_isDerivation (c : Fin n → Fin n → Fin n → F)
    (M : Matrix (Fin n) (Fin n) F) :
    IsDerMatrix c M ↔
      ∀ x y : TableLeibniz F n c,
        tableLinearOfMatrix c M ⁅x, y⁆ =
          ⁅tableLinearOfMatrix c M x, y⁆ + ⁅x, tableLinearOfMatrix c M y⁆ := by
  constructor
  · intro hM x y
    ext l
    simp only [TableLeibniz.add_val, TableLeibniz.bracket_val, tableLinearOfMatrix_apply_val]
    have h0 :
        (∑ m : Fin n, M l m * ∑ i : Fin n, ∑ j : Fin n, x.val i * y.val j * c i j m) =
          ∑ i : Fin n, ∑ j : Fin n, x.val i * y.val j * ∑ m : Fin n, c i j m * M l m := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    have h1 :
        (∑ m : Fin n, ∑ j : Fin n, (∑ i : Fin n, M m i * x.val i) * y.val j * c m j l) =
          ∑ i : Fin n, ∑ j : Fin n, x.val i * y.val j * ∑ m : Fin n, M m i * c m j l := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      conv_lhs =>
        rw [Finset.sum_comm]
        arg 2; ext j
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    have h2 :
        (∑ i : Fin n, ∑ m : Fin n, x.val i * (∑ j : Fin n, M m j * y.val j) * c i m l) =
          ∑ i : Fin n, ∑ j : Fin n, x.val i * y.val j * ∑ m : Fin n, M m j * c i m l := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [h0, h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hM i j l, mul_add]
  · intro hd i j l
    have h := congrArg (fun z : TableLeibniz F n c ↦ z.val l)
      (hd (TableLeibniz.basis c i) (TableLeibniz.basis c j))
    rw [tableLinearOfMatrix_apply_val] at h
    simp only [TableLeibniz.add_val, TableLeibniz.bracket_val,
      tableLinearOfMatrix_basis_val, TableLeibniz.basis_val] at h
    have h0 :
        (∑ m : Fin n, M l m *
          ∑ a : Fin n, ∑ b : Fin n,
            ((if a = i then (1 : F) else 0) * if b = j then 1 else 0) * c a b m) =
          ∑ m : Fin n, c i j m * M l m := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hinner :
          (∑ a : Fin n, ∑ b : Fin n,
            ((if a = i then (1 : F) else 0) * if b = j then 1 else 0) * c a b m) =
            ∑ a : Fin n, ∑ b : Fin n,
              (if a = i then (1 : F) else 0) * ((if b = j then (1 : F) else 0) * c a b m) :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hinner, sum_basis_mul_left, sum_single_mul, mul_comm]
    have h1 :
        (∑ a : Fin n, ∑ b : Fin n, M a i * (if b = j then 1 else 0) * c a b l) =
          ∑ a : Fin n, ∑ b : Fin n, (if b = j then (1 : F) else 0) * (M a i * c a b l) :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have h2 :
        (∑ a : Fin n, ∑ b : Fin n, (if a = i then 1 else 0) * M b j * c a b l) =
          ∑ a : Fin n, ∑ b : Fin n, (if a = i then (1 : F) else 0) * (M b j * c a b l) :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [h0, h1, h2, sum_basis_mul_right, sum_basis_mul_left] at h
    exact h

/-- A matrix `N` satisfies `IsAntiDerMatrix c N` iff `tableLinearOfMatrix c N` is an
anti-derivation. -/
theorem isAntiDerMatrix_iff_isAntiDerivation (c : Fin n → Fin n → Fin n → F)
    (N : Matrix (Fin n) (Fin n) F) :
    IsAntiDerMatrix c N ↔
      ∀ x y : TableLeibniz F n c,
        tableLinearOfMatrix c N ⁅x, y⁆ =
          ⁅tableLinearOfMatrix c N x, y⁆ - ⁅tableLinearOfMatrix c N y, x⁆ := by
  constructor
  · intro hN x y
    ext l
    simp only [TableLeibniz.sub_val, TableLeibniz.bracket_val, tableLinearOfMatrix_apply_val]
    have h0 :
        (∑ m : Fin n, N l m * ∑ i : Fin n, ∑ j : Fin n, x.val i * y.val j * c i j m) =
          ∑ i : Fin n, ∑ j : Fin n, x.val i * y.val j * ∑ m : Fin n, c i j m * N l m := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    have h1 :
        (∑ m : Fin n, ∑ j : Fin n, (∑ i : Fin n, N m i * x.val i) * y.val j * c m j l) =
          ∑ i : Fin n, ∑ j : Fin n, x.val i * y.val j * ∑ m : Fin n, N m i * c m j l := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      conv_lhs =>
        rw [Finset.sum_comm]
        arg 2; ext j
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    have h2 :
        (∑ m : Fin n, ∑ i : Fin n, (∑ j : Fin n, N m j * y.val j) * x.val i * c m i l) =
          ∑ i : Fin n, ∑ j : Fin n, x.val i * y.val j * ∑ m : Fin n, N m j * c m i l := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      conv_lhs =>
        rw [Finset.sum_comm]
        arg 2; ext i
        rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [h0, h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hN i j l, mul_sub]
  · intro hD i j l
    have h := congrArg (fun z : TableLeibniz F n c ↦ z.val l)
      (hD (TableLeibniz.basis c i) (TableLeibniz.basis c j))
    rw [tableLinearOfMatrix_apply_val] at h
    simp only [TableLeibniz.sub_val, TableLeibniz.bracket_val,
      tableLinearOfMatrix_basis_val, TableLeibniz.basis_val] at h
    have h0 :
        (∑ m : Fin n, N l m *
          ∑ a : Fin n, ∑ b : Fin n,
            ((if a = i then (1 : F) else 0) * if b = j then 1 else 0) * c a b m) =
          ∑ m : Fin n, c i j m * N l m := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hinner :
          (∑ a : Fin n, ∑ b : Fin n,
            ((if a = i then (1 : F) else 0) * if b = j then 1 else 0) * c a b m) =
            ∑ a : Fin n, ∑ b : Fin n,
              (if a = i then (1 : F) else 0) * ((if b = j then (1 : F) else 0) * c a b m) :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hinner, sum_basis_mul_left, sum_single_mul, mul_comm]
    have h1 :
        (∑ a : Fin n, ∑ b : Fin n, N a i * (if b = j then 1 else 0) * c a b l) =
          ∑ a : Fin n, ∑ b : Fin n, (if b = j then (1 : F) else 0) * (N a i * c a b l) :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have h2 :
        (∑ a : Fin n, ∑ b : Fin n, N a j * (if b = i then 1 else 0) * c a b l) =
          ∑ a : Fin n, ∑ b : Fin n, (if b = i then (1 : F) else 0) * (N a j * c a b l) :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [h0, h1, h2, sum_basis_mul_right, sum_basis_mul_right] at h
    exact h

/-- `IsBiderCompatMatrix c M N` holds iff `⁅x, tableLinearOfMatrix c M y⁆ =
⁅x, tableLinearOfMatrix c N y⁆` for all `x, y`. -/
theorem isBiderCompatMatrix_iff (c : Fin n → Fin n → Fin n → F)
    (M N : Matrix (Fin n) (Fin n) F) :
    IsBiderCompatMatrix c M N ↔
      ∀ x y : TableLeibniz F n c,
        ⁅x, tableLinearOfMatrix c M y⁆ = ⁅x, tableLinearOfMatrix c N y⁆ := by
  constructor
  · intro hMN x y
    ext l
    simp only [TableLeibniz.bracket_val, tableLinearOfMatrix_apply_val]
    have h1 :
        (∑ i : Fin n, ∑ j : Fin n, x.val i * (∑ m : Fin n, M j m * y.val m) * c i j l) =
          ∑ i : Fin n, ∑ m : Fin n, x.val i * y.val m * ∑ j : Fin n, M j m * c i j l := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have h2 :
        (∑ i : Fin n, ∑ j : Fin n, x.val i * (∑ m : Fin n, N j m * y.val m) * c i j l) =
          ∑ i : Fin n, ∑ m : Fin n, x.val i * y.val m * ∑ j : Fin n, N j m * c i j l := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [h1, h2]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hMN i m l]
  · intro hcompat i j l
    have h := congrArg (fun z : TableLeibniz F n c ↦ z.val l)
      (hcompat (TableLeibniz.basis c i) (TableLeibniz.basis c j))
    simp only [tableLinearOfMatrix_basis_val, TableLeibniz.bracket_val,
      TableLeibniz.basis_val] at h
    have h1 :
        (∑ a : Fin n, ∑ b : Fin n, (if a = i then (1 : F) else 0) * M b j * c a b l) =
          ∑ a : Fin n, ∑ b : Fin n, (if a = i then (1 : F) else 0) * (M b j * c a b l) :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have h2 :
        (∑ a : Fin n, ∑ b : Fin n, (if a = i then (1 : F) else 0) * N b j * c a b l) =
          ∑ a : Fin n, ∑ b : Fin n, (if a = i then (1 : F) else 0) * (N b j * c a b l) :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [h1, h2, sum_basis_mul_left, sum_basis_mul_left] at h
    exact h

/-- Valid biderivation matrix pairs are closed under the matrix biderivation bracket
`⁅(M₁, N₁), (M₂, N₂)⁆ = (M₁ M₂ - M₂ M₁, N₁ M₂ - M₂ N₁)`. -/
theorem isBiderMatrix_bracket (c : Fin n → Fin n → Fin n → F)
    {M₁ N₁ M₂ N₂ : Matrix (Fin n) (Fin n) F}
    (h₁ : IsBiderMatrix c M₁ N₁) (h₂ : IsBiderMatrix c M₂ N₂) :
    IsBiderMatrix c (M₁ * M₂ - M₂ * M₁) (N₁ * M₂ - M₂ * N₁) := by
  have hd₁ := (isDerMatrix_iff_isDerivation c M₁).mp h₁.1
  have hD₁ := (isAntiDerMatrix_iff_isAntiDerivation c N₁).mp h₁.2.1
  have hc₁ := (isBiderCompatMatrix_iff c M₁ N₁).mp h₁.2.2
  have hd₂ := (isDerMatrix_iff_isDerivation c M₂).mp h₂.1
  refine ⟨(isDerMatrix_iff_isDerivation c _).mpr fun x y ↦ ?_,
    (isAntiDerMatrix_iff_isAntiDerivation c _).mpr fun x y ↦ ?_,
    (isBiderCompatMatrix_iff c _ _).mpr fun x y ↦ ?_⟩
  · simp only [tableLinearOfMatrix_sub, tableLinearOfMatrix_mul, LinearMap.sub_apply,
      LinearMap.comp_apply, tableBracket_sub_left, tableBracket_sub_right]
    rw [hd₂ x y, map_add, hd₁, hd₁, hd₁ x y, map_add, hd₂, hd₂]
    abel
  · simp only [tableLinearOfMatrix_sub, tableLinearOfMatrix_mul, LinearMap.sub_apply,
      LinearMap.comp_apply, tableBracket_sub_left]
    rw [hd₂ x y, map_add, hD₁, hD₁, hD₁ x y, map_sub, hd₂, hd₂]
    abel
  · simp only [tableLinearOfMatrix_sub, tableLinearOfMatrix_mul, LinearMap.sub_apply,
      LinearMap.comp_apply, tableBracket_sub_right]
    have hfirst :
        ⁅x, tableLinearOfMatrix c M₁ (tableLinearOfMatrix c M₂ y)⁆ =
          ⁅x, tableLinearOfMatrix c N₁ (tableLinearOfMatrix c M₂ y)⁆ :=
      hc₁ x (tableLinearOfMatrix c M₂ y)
    have hsecond :
        ⁅x, tableLinearOfMatrix c M₂ (tableLinearOfMatrix c M₁ y)⁆ =
          ⁅x, tableLinearOfMatrix c M₂ (tableLinearOfMatrix c N₁ y)⁆ := by
      have ha := hd₂ x (tableLinearOfMatrix c M₁ y)
      have hb := hd₂ x (tableLinearOfMatrix c N₁ y)
      rw [hc₁ x y, hc₁ (tableLinearOfMatrix c M₂ x) y] at ha
      exact add_left_cancel (ha.symm.trans hb)
    rw [hfirst, hsecond]

instance instBracketBiderMatrixSubmodule (c : Fin n → Fin n → Fin n → F) :
    Bracket (biderMatrixSubmodule c) (biderMatrixSubmodule c) where
  bracket p q :=
    ⟨(p.1.1 * q.1.1 - q.1.1 * p.1.1, p.1.2 * q.1.1 - q.1.1 * p.1.2),
      isBiderMatrix_bracket c p.2 q.2⟩

@[simp] theorem biderMatrixSubmodule_bracket (c : Fin n → Fin n → Fin n → F)
    (p q : biderMatrixSubmodule c) :
    (⁅p, q⁆ : biderMatrixSubmodule c).1 =
      (p.1.1 * q.1.1 - q.1.1 * p.1.1, p.1.2 * q.1.1 - q.1.1 * p.1.2) := rfl

instance instRightLeibnizRingBiderMatrixSubmodule (c : Fin n → Fin n → Fin n → F) :
    RightLeibnizRing (biderMatrixSubmodule c) where
  add_lie p q r := by
    apply Subtype.ext
    apply Prod.ext
    · simp only [biderMatrixSubmodule_bracket, Submodule.coe_add, Prod.fst_add, add_mul, mul_add]
      abel
    · simp only [biderMatrixSubmodule_bracket, Submodule.coe_add, Prod.fst_add, Prod.snd_add,
        add_mul, mul_add]
      abel
  lie_add p q r := by
    apply Subtype.ext
    apply Prod.ext
    · simp only [biderMatrixSubmodule_bracket, Submodule.coe_add, Prod.fst_add, add_mul, mul_add]
      abel
    · simp only [biderMatrixSubmodule_bracket, Submodule.coe_add, Prod.fst_add, Prod.snd_add,
        add_mul, mul_add]
      abel
  lie_leibniz p q r := by
    apply Subtype.ext
    apply Prod.ext
    · simp only [biderMatrixSubmodule_bracket, Submodule.coe_sub, Prod.fst_sub, mul_sub, sub_mul,
        mul_assoc]
      abel
    · simp only [biderMatrixSubmodule_bracket, Submodule.coe_sub, Prod.snd_sub, mul_sub, sub_mul,
        mul_assoc]
      abel

instance instRightLeibnizAlgebraBiderMatrixSubmodule (c : Fin n → Fin n → Fin n → F) :
    RightLeibnizAlgebra F (biderMatrixSubmodule c) where
  smul_lie r p q := by
    apply Subtype.ext
    apply Prod.ext
    · simp only [biderMatrixSubmodule_bracket, Submodule.coe_smul, Prod.smul_fst,
        smul_mul_assoc, mul_smul_comm, smul_sub]
    · simp only [biderMatrixSubmodule_bracket, Submodule.coe_smul, Prod.smul_snd,
        smul_mul_assoc, mul_smul_comm, smul_sub]
  lie_smul r p q := by
    apply Subtype.ext
    apply Prod.ext
    · simp only [biderMatrixSubmodule_bracket, Submodule.coe_smul, Prod.smul_fst,
        smul_mul_assoc, mul_smul_comm, smul_sub]
    · simp only [biderMatrixSubmodule_bracket, Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd,
        smul_mul_assoc, mul_smul_comm, smul_sub]

/-- Constructs a `RightLeibnizBiderivation` from a pair of matrices satisfying `IsBiderMatrix`. -/
@[expose]
def biderOfMatrix (c : Fin n → Fin n → Fin n → F) [Fact (IsRightLeibnizTable c)]
    (M N : Matrix (Fin n) (Fin n) F) (hMN : IsBiderMatrix c M N) :
    RightLeibnizBiderivation F (TableLeibniz F n c) where
  der := ⟨tableLinearOfMatrix c M, (isDerMatrix_iff_isDerivation c M).mp hMN.1⟩
  antiDer :=
    ⟨tableLinearOfMatrix c N, (isAntiDerMatrix_iff_isAntiDerivation c N).mp hMN.2.1⟩
  compat' := (isBiderCompatMatrix_iff c M N).mp hMN.2.2

/-- Extracts the pair of matrices representing a biderivation in the standard basis. -/
@[expose]
noncomputable def matrixOfBider (c : Fin n → Fin n → Fin n → F) [Fact (IsRightLeibnizTable c)]
    (b : RightLeibnizBiderivation F (TableLeibniz F n c)) :
    Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F :=
  (matrixOfTableLinear c (b.der : TableLeibniz F n c →ₗ[F] TableLeibniz F n c),
   matrixOfTableLinear c (b.antiDer : TableLeibniz F n c →ₗ[F] TableLeibniz F n c))

theorem matrixOfBider_isBiderMatrix (c : Fin n → Fin n → Fin n → F)
    [Fact (IsRightLeibnizTable c)]
    (b : RightLeibnizBiderivation F (TableLeibniz F n c)) :
    IsBiderMatrix c (matrixOfBider c b).1 (matrixOfBider c b).2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isDerMatrix_iff_isDerivation c]
    intro x y
    simp only [matrixOfBider, tableLinearOfMatrix_matrixOfTableLinear]
    exact b.der.leibniz' x y
  · rw [isAntiDerMatrix_iff_isAntiDerivation c]
    intro x y
    simp only [matrixOfBider, tableLinearOfMatrix_matrixOfTableLinear]
    exact b.antiDer.antiLeibniz' x y
  · rw [isBiderCompatMatrix_iff]
    intro x y
    simp only [matrixOfBider, tableLinearOfMatrix_matrixOfTableLinear]
    exact b.compat x y

/-- Bijective `F`-linear equivalence between `RightLeibnizBiderivation F (TableLeibniz F n c)` and
the submodule `biderMatrixSubmodule c` of valid matrix pairs `IsBiderMatrix c M N`. -/
@[expose]
noncomputable def biderMatrixEquiv (c : Fin n → Fin n → Fin n → F)
    [Fact (IsRightLeibnizTable c)] :
    RightLeibnizBiderivation F (TableLeibniz F n c) ≃ₗ[F] biderMatrixSubmodule c where
  toFun b := ⟨matrixOfBider c b, matrixOfBider_isBiderMatrix c b⟩
  map_add' b₁ b₂ := by ext l j <;> simp [matrixOfBider]
  map_smul' r b := by ext l j <;> simp [matrixOfBider]
  invFun p := biderOfMatrix c p.1.1 p.1.2 p.2
  left_inv b := by
    ext x
    · simp only [biderOfMatrix, matrixOfBider, tableLinearOfMatrix_matrixOfTableLinear]
    · simp only [biderOfMatrix, matrixOfBider, tableLinearOfMatrix_matrixOfTableLinear]
  right_inv p := by ext l j <;> simp [matrixOfBider, biderOfMatrix]

@[simp] theorem biderMatrixEquiv_apply_fst (c : Fin n → Fin n → Fin n → F)
    [Fact (IsRightLeibnizTable c)]
    (b : RightLeibnizBiderivation F (TableLeibniz F n c)) :
    (biderMatrixEquiv c b).1.1 =
      matrixOfTableLinear c (b.der : TableLeibniz F n c →ₗ[F] TableLeibniz F n c) := by
  simp [biderMatrixEquiv, matrixOfBider]

@[simp] theorem biderMatrixEquiv_apply_snd (c : Fin n → Fin n → Fin n → F)
    [Fact (IsRightLeibnizTable c)]
    (b : RightLeibnizBiderivation F (TableLeibniz F n c)) :
    (biderMatrixEquiv c b).1.2 =
      matrixOfTableLinear c (b.antiDer : TableLeibniz F n c →ₗ[F] TableLeibniz F n c) := by
  simp [biderMatrixEquiv, matrixOfBider]

@[simp] theorem biderMatrixEquiv_symm_apply_der (c : Fin n → Fin n → Fin n → F)
    [Fact (IsRightLeibnizTable c)] (p : biderMatrixSubmodule c) :
    ((biderMatrixEquiv c).symm p).der =
      ⟨tableLinearOfMatrix c p.1.1,
        (isDerMatrix_iff_isDerivation c p.1.1).mp
          (by have hp : IsBiderMatrix c p.1.1 p.1.2 := p.2; exact hp.1)⟩ := by
  simp [biderMatrixEquiv, biderOfMatrix]

@[simp] theorem biderMatrixEquiv_symm_apply_antiDer (c : Fin n → Fin n → Fin n → F)
    [Fact (IsRightLeibnizTable c)] (p : biderMatrixSubmodule c) :
    ((biderMatrixEquiv c).symm p).antiDer =
      ⟨tableLinearOfMatrix c p.1.2,
        (isAntiDerMatrix_iff_isAntiDerivation c p.1.2).mp
          (by have hp : IsBiderMatrix c p.1.1 p.1.2 := p.2; exact hp.2.1)⟩ := by
  simp [biderMatrixEquiv, biderOfMatrix]

/-- Right Leibniz algebra isomorphism between `RightLeibnizBiderivation F (TableLeibniz F n c)`
and `biderMatrixSubmodule c` equipped with the matrix biderivation bracket. -/
@[expose]
noncomputable def biderMatrixRightLeibnizEquiv (c : Fin n → Fin n → Fin n → F)
    [Fact (IsRightLeibnizTable c)] :
    RightLeibnizEquiv F (RightLeibnizBiderivation F (TableLeibniz F n c))
      (biderMatrixSubmodule c) where
  toLinearEquiv := biderMatrixEquiv c
  map_lie' b₁ b₂ := by
    apply Subtype.ext
    apply Prod.ext
    · change (biderMatrixEquiv c ⁅b₁, b₂⁆).1.1 =
        (biderMatrixEquiv c b₁).1.1 * (biderMatrixEquiv c b₂).1.1 -
          (biderMatrixEquiv c b₂).1.1 * (biderMatrixEquiv c b₁).1.1
      simp only [biderMatrixEquiv_apply_fst, RightLeibnizBiderivation.bracket_der,
        RightLeibnizDerivation.toLinearMap_bracket, matrixOfTableLinear_sub,
        matrixOfTableLinear_comp]
    · change (biderMatrixEquiv c ⁅b₁, b₂⁆).1.2 =
        (biderMatrixEquiv c b₁).1.2 * (biderMatrixEquiv c b₂).1.1 -
          (biderMatrixEquiv c b₂).1.1 * (biderMatrixEquiv c b₁).1.2
      simp only [biderMatrixEquiv_apply_fst, biderMatrixEquiv_apply_snd,
        RightLeibnizBiderivation.bracket_antiDer, RightLeibnizAntiDerivation.toLinearMap_lieDeriv,
        matrixOfTableLinear_sub, matrixOfTableLinear_comp]

@[simp] theorem biderMatrixRightLeibnizEquiv_apply (c : Fin n → Fin n → Fin n → F)
    [Fact (IsRightLeibnizTable c)]
    (b : RightLeibnizBiderivation F (TableLeibniz F n c)) :
    biderMatrixRightLeibnizEquiv c b = biderMatrixEquiv c b := rfl

@[simp] theorem biderMatrixRightLeibnizEquiv_symm_apply (c : Fin n → Fin n → Fin n → F)
    [Fact (IsRightLeibnizTable c)] (p : biderMatrixSubmodule c) :
    (biderMatrixRightLeibnizEquiv c).symm p = (biderMatrixEquiv c).symm p := rfl

theorem biderMatrixRightLeibnizEquiv_bracket (c : Fin n → Fin n → Fin n → F)
    [Fact (IsRightLeibnizTable c)]
    (b₁ b₂ : RightLeibnizBiderivation F (TableLeibniz F n c)) :
    (biderMatrixRightLeibnizEquiv c ⁅b₁, b₂⁆).1 =
      ((biderMatrixRightLeibnizEquiv c b₁).1.1 * (biderMatrixRightLeibnizEquiv c b₂).1.1 -
         (biderMatrixRightLeibnizEquiv c b₂).1.1 * (biderMatrixRightLeibnizEquiv c b₁).1.1,
       (biderMatrixRightLeibnizEquiv c b₁).1.2 * (biderMatrixRightLeibnizEquiv c b₂).1.1 -
         (biderMatrixRightLeibnizEquiv c b₂).1.1 * (biderMatrixRightLeibnizEquiv c b₁).1.2) := by
  rw [RightLeibnizEquiv.map_lie, biderMatrixSubmodule_bracket]

/-- Explicit matrix pair `(M_u, N_u)` representing the inner biderivation `innerBideriv F _ u`
in the standard basis. -/
@[expose]
def innerBiderMatrix (c : Fin n → Fin n → Fin n → F) (u : TableLeibniz F n c) :
    Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F :=
  (Matrix.of fun l j ↦ -∑ k : Fin n, u.val k * c j k l,
   Matrix.of fun l j ↦ ∑ i : Fin n, u.val i * c i j l)

@[simp] theorem innerBiderMatrix_fst_apply (c : Fin n → Fin n → Fin n → F)
    (u : TableLeibniz F n c) (l j : Fin n) :
    (innerBiderMatrix c u).1 l j = -∑ k : Fin n, u.val k * c j k l := rfl

@[simp] theorem innerBiderMatrix_snd_apply (c : Fin n → Fin n → Fin n → F)
    (u : TableLeibniz F n c) (l j : Fin n) :
    (innerBiderMatrix c u).2 l j = ∑ i : Fin n, u.val i * c i j l := rfl

theorem biderMatrixEquiv_innerBideriv (c : Fin n → Fin n → Fin n → F)
    [Fact (IsRightLeibnizTable c)] (u : TableLeibniz F n c) :
    (biderMatrixEquiv c (RightLeibnizAlgebra.innerBideriv F (TableLeibniz F n c) u)).1 =
      innerBiderMatrix c u := by
  ext l j
  · simp [biderMatrixEquiv_apply_fst, matrixOfTableLinear_apply,
      RightLeibnizAlgebra.innerBideriv_apply_der, innerBiderMatrix]
  · simp [biderMatrixEquiv_apply_snd, matrixOfTableLinear_apply,
      RightLeibnizAlgebra.innerBideriv_apply_antiDer, innerBiderMatrix]

/-- A matrix pair `(M, N)` represents a biderivation of `TableLeibniz F n c` if and only if
`IsBiderMatrix c M N` holds. -/
theorem exists_biderMatrixEquiv_iff (c : Fin n → Fin n → Fin n → F)
    [Fact (IsRightLeibnizTable c)] (M N : Matrix (Fin n) (Fin n) F) :
    (∃ b : RightLeibnizBiderivation F (TableLeibniz F n c),
      (biderMatrixEquiv c b).1 = (M, N)) ↔ IsBiderMatrix c M N := by
  constructor
  · rintro ⟨b, hb⟩
    have h : IsBiderMatrix c (biderMatrixEquiv c b).1.1 (biderMatrixEquiv c b).1.2 :=
      (biderMatrixEquiv c b).2
    simpa [hb] using h
  · intro hMN
    refine ⟨(biderMatrixEquiv c).symm ⟨(M, N), hMN⟩, ?_⟩
    exact congrArg Subtype.val ((biderMatrixEquiv c).apply_symm_apply ⟨(M, N), hMN⟩)

end BiderivationMatrixBridge

end BiderMatrixAlgebra

end Papers.arxiv_2209_07892
