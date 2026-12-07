module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Mancini, "Biderivations of
   low-dimensional Leibniz algebras", arXiv:2209.07892, https://arxiv.org/abs/2209.07892v3, DOI:
   https://doi.org/10.1007/978-3-031-32707-0_8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Leibniz.Biderivation
public import PaperLib.Algebra.NonAssociative.Leibniz.RightIdeal
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Core Definitions and Structure Constants for Low-Dimensional Leibniz Algebras

This module defines the finite-dimensional structure-constant right Leibniz algebra carrier
`TableLeibniz F n c`, the coordinate matrix predicates `IsDerMatrix`, `IsAntiDerMatrix`,
`IsBiderCompatMatrix`, and `IsBiderMatrix`, the adjoint matrices `adMatrix` and `adLeftMatrix`,
and the explicit structure-constant tables for `𝔡₁`, the 2D algebras `L₁, L₂`, and all thirteen
3D right Leibniz algebras `L₁`–`L₁₅` in `arXiv:2209.07892v3`.
-/

public section

namespace Papers.arxiv_2209_07892

/-- The `n`-dimensional coordinate space `Fin n → F` equipped with structure constants
`c i j l` representing `⁅e_i, e_j⁆ = ∑ l, c i j l • e_l`. -/
@[ext]
structure TableLeibniz (F : Type*) (n : ℕ) (c : Fin n → Fin n → Fin n → F) where
  /-- Coordinate tuple with respect to the standard basis. -/
  val : Fin n → F

/-- Structure-constant right Leibniz identity:
`⁅⁅e_i, e_j⁆, e_k⁆ = ⁅⁅e_i, e_k⁆, e_j⁆ + ⁅e_i, ⁅e_j, e_k⁆⁆` in coordinates. -/
@[expose]
def IsRightLeibnizTable {F : Type*} [CommRing F] {n : ℕ}
    (c : Fin n → Fin n → Fin n → F) : Prop :=
  ∀ i j k l : Fin n,
    ∑ m : Fin n, c i j m * c m k l =
      ∑ m : Fin n, c i k m * c m j l + ∑ m : Fin n, c j k m * c i m l

namespace TableLeibniz

section BasicInstances

variable {F : Type*} [CommRing F] {n : ℕ} {c : Fin n → Fin n → Fin n → F}

instance instZero : Zero (TableLeibniz F n c) := ⟨⟨0⟩⟩
instance instAdd : Add (TableLeibniz F n c) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNeg : Neg (TableLeibniz F n c) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSub : Sub (TableLeibniz F n c) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance instSMul : SMul F (TableLeibniz F n c) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

instance instBracket : Bracket (TableLeibniz F n c) (TableLeibniz F n c) :=
  ⟨fun x y ↦ ⟨fun l ↦ ∑ i : Fin n, ∑ j : Fin n, x.val i * y.val j * c i j l⟩⟩

instance instAddCommGroup : AddCommGroup (TableLeibniz F n c) where
  add_assoc _ _ _ := by ext l; exact add_assoc _ _ _
  zero_add _ := by ext l; exact zero_add _
  add_zero _ := by ext l; exact add_zero _
  add_comm _ _ := by ext l; exact add_comm _ _
  neg_add_cancel _ := by ext l; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext l; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModule : Module F (TableLeibniz F n c) where
  one_smul _ := by ext l; exact one_mul _
  mul_smul _ _ _ := by ext l; exact mul_assoc _ _ _
  smul_zero _ := by ext l; exact mul_zero _
  smul_add _ _ _ := by ext l; exact mul_add _ _ _
  add_smul _ _ _ := by ext l; exact add_mul _ _ _
  zero_smul _ := by ext l; exact zero_mul _

/-- Linear equivalence between `TableLeibniz F n c` and `Fin n → F`. -/
@[expose]
def equivFun : TableLeibniz F n c ≃ₗ[F] (Fin n → F) where
  toFun := TableLeibniz.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := TableLeibniz.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Standard basis `e_0, …, e_{n-1}` of `TableLeibniz F n c`. -/
@[expose]
noncomputable def basis (c : Fin n → Fin n → Fin n → F) :
    Module.Basis (Fin n) F (TableLeibniz F n c) :=
  (Pi.basisFun F (Fin n)).map equivFun.symm

theorem basis_def (c : Fin n → Fin n → Fin n → F) :
    basis c = (Pi.basisFun F (Fin n)).map equivFun.symm := rfl

end BasicInstances

end TableLeibniz

section MatrixPredicates

variable {F : Type*} [CommRing F] {n : ℕ}

/-- Matrix condition for `M` (`f(e_j) = ∑_l M l j • e_l`) to be a derivation of
`TableLeibniz F n c`. -/
@[expose]
def IsDerMatrix (c : Fin n → Fin n → Fin n → F) (M : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i j l : Fin n,
    ∑ m : Fin n, c i j m * M l m =
      ∑ m : Fin n, M m i * c m j l + ∑ m : Fin n, M m j * c i m l

/-- Matrix condition for `N` to represent an anti-derivation of `TableLeibniz F n c`. -/
@[expose]
def IsAntiDerMatrix (c : Fin n → Fin n → Fin n → F) (N : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i j l : Fin n,
    ∑ m : Fin n, c i j m * N l m =
      ∑ m : Fin n, N m i * c m j l - ∑ m : Fin n, N m j * c m i l

/-- Matrix compatibility condition `[e_i, M e_j] = [e_i, N e_j]` for `(M, N)`. -/
@[expose]
def IsBiderCompatMatrix (c : Fin n → Fin n → Fin n → F)
    (M N : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i j l : Fin n,
    ∑ m : Fin n, M m j * c i m l = ∑ m : Fin n, N m j * c i m l

/-- Combined matrix predicate for a biderivation `(M, N)` of `TableLeibniz F n c`. -/
@[expose]
def IsBiderMatrix (c : Fin n → Fin n → Fin n → F)
    (M N : Matrix (Fin n) (Fin n) F) : Prop :=
  IsDerMatrix c M ∧ IsAntiDerMatrix c N ∧ IsBiderCompatMatrix c M N

end MatrixPredicates

section AdjointMatrices

/-- Matrix of right multiplication `ad_{e_j} = [-, e_j]`: `(adMatrix c j) l i = c i j l`. -/
@[expose]
def adMatrix {F : Type*} {n : ℕ} (c : Fin n → Fin n → Fin n → F) (j : Fin n) :
    Matrix (Fin n) (Fin n) F :=
  Matrix.of fun l i ↦ c i j l

@[simp] theorem adMatrix_apply {F : Type*} {n : ℕ} (c : Fin n → Fin n → Fin n → F)
    (j l i : Fin n) :
    adMatrix c j l i = c i j l := rfl

/-- Matrix of left multiplication `Ad_{e_i} = [e_i, -]`: `(adLeftMatrix c i) l j = c i j l`. -/
@[expose]
def adLeftMatrix {F : Type*} {n : ℕ} (c : Fin n → Fin n → Fin n → F) (i : Fin n) :
    Matrix (Fin n) (Fin n) F :=
  Matrix.of fun l j ↦ c i j l

@[simp] theorem adLeftMatrix_apply {F : Type*} {n : ℕ} (c : Fin n → Fin n → Fin n → F)
    (i l j : Fin n) :
    adLeftMatrix c i l j = c i j l := rfl

end AdjointMatrices

section AlgebraTables

/-- Structure constants for the 4D Dieudonné Leibniz algebra `𝔡₁`:
`[e₁, e₃] = [e₂, e₃] = -[e₃, e₁] = [e₃, e₂] = z`. -/
@[expose]
def dieudonne1Table (F : Type*) [Zero F] [One F] [Neg F] (i j l : Fin 4) : F :=
  if l = 3 then
    if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
    else if i = 2 ∧ j = 0 then -1
    else 0
  else 0

/-- Structure constants for the 2D nilpotent Leibniz algebra `L₁` (`[e₂, e₂] = e₁`). -/
@[expose]
def twoDimL1Table (F : Type*) [Zero F] [One F] (i j l : Fin 2) : F :=
  if i = 1 ∧ j = 1 ∧ l = 0 then 1 else 0

/-- Structure constants for the 2D solvable Leibniz algebra `L₂` (`[e₁, e₂] = [e₂, e₂] = e₁`). -/
@[expose]
def twoDimL2Table (F : Type*) [Zero F] [One F] (i j l : Fin 2) : F :=
  if (i = 0 ∧ j = 1 ∧ l = 0) ∨ (i = 1 ∧ j = 1 ∧ l = 0) then 1 else 0

/-- Structure constants for the 3D algebra `L₁`:
`[e₁, e₃] = -2e₁`, `[e₂, e₂] = e₁`, `[e₃, e₂] = -[e₂, e₃] = e₂`. -/
@[expose]
def threeDimL1Table (F : Type*) [Zero F] [One F] [Neg F] [OfNat F 2] (i j l : Fin 3) : F :=
  if i = 0 ∧ j = 2 ∧ l = 0 then -2
  else if i = 1 ∧ j = 1 ∧ l = 0 then 1
  else if i = 2 ∧ j = 1 ∧ l = 1 then 1
  else if i = 1 ∧ j = 2 ∧ l = 1 then -1
  else 0

/-- Structure constants for the 3D family `L₂(α)`:
`[e₁, e₃] = α e₁`, `[e₃, e₂] = -[e₂, e₃] = e₂`. -/
@[expose]
def threeDimL2Table (F : Type*) [Zero F] [One F] [Neg F] (α : F) (i j l : Fin 3) : F :=
  if i = 0 ∧ j = 2 ∧ l = 0 then α
  else if i = 2 ∧ j = 1 ∧ l = 1 then 1
  else if i = 1 ∧ j = 2 ∧ l = 1 then -1
  else 0

/-- Structure constants for the 3D algebra `L₃`:
`[e₃, e₂] = -[e₂, e₃] = e₂`, `[e₃, e₃] = -e₁`. -/
@[expose]
def threeDimL3Table (F : Type*) [Zero F] [One F] [Neg F] (i j l : Fin 3) : F :=
  if i = 2 ∧ j = 1 ∧ l = 1 then 1
  else if i = 1 ∧ j = 2 ∧ l = 1 then -1
  else if i = 2 ∧ j = 2 ∧ l = 0 then -1
  else 0

/-- Structure constants for the 3D algebra `L₄` (`[e₂, e₂] = [e₃, e₃] = e₁`). -/
@[expose]
def threeDimL4Table (F : Type*) [Zero F] [One F] (i j l : Fin 3) : F :=
  if (i = 1 ∧ j = 1 ∧ l = 0) ∨ (i = 2 ∧ j = 2 ∧ l = 0) then 1 else 0

/-- Structure constants for the 3D algebra `L₅` (`[e₂, e₂] = e₁`, `[e₃, e₃] = -e₁`). -/
@[expose]
def threeDimL5Table (F : Type*) [Zero F] [One F] [Neg F] (i j l : Fin 3) : F :=
  if i = 1 ∧ j = 1 ∧ l = 0 then 1
  else if i = 2 ∧ j = 2 ∧ l = 0 then -1
  else 0

/-- Structure constants for the 3D family `L₇(α)`:
`[e₂, e₂] = [e₂, e₃] = e₁`, `[e₃, e₃] = α e₁`. -/
@[expose]
def threeDimL7Table (F : Type*) [Zero F] [One F] (α : F) (i j l : Fin 3) : F :=
  if (i = 1 ∧ j = 1 ∧ l = 0) ∨ (i = 1 ∧ j = 2 ∧ l = 0) then 1
  else if i = 2 ∧ j = 2 ∧ l = 0 then α
  else 0

/-- Structure constants for the 3D algebra `L₈` (`[e₂, e₃] = e₁`). -/
@[expose]
def threeDimL8Table (F : Type*) [Zero F] [One F] (i j l : Fin 3) : F :=
  if i = 1 ∧ j = 2 ∧ l = 0 then 1 else 0

/-- Structure constants for the 3D algebra `L₉` (`[e₁, e₃] = e₂`, `[e₂, e₃] = e₁`). -/
@[expose]
def threeDimL9Table (F : Type*) [Zero F] [One F] (i j l : Fin 3) : F :=
  if (i = 0 ∧ j = 2 ∧ l = 1) ∨ (i = 1 ∧ j = 2 ∧ l = 0) then 1 else 0

/-- Structure constants for the 3D algebra `L₁₀` (`[e₁, e₃] = e₂`, `[e₂, e₃] = -e₁`). -/
@[expose]
def threeDimL10Table (F : Type*) [Zero F] [One F] [Neg F] (i j l : Fin 3) : F :=
  if i = 0 ∧ j = 2 ∧ l = 1 then 1
  else if i = 1 ∧ j = 2 ∧ l = 0 then -1
  else 0

/-- Structure constants for the 3D family `L₁₂(α)` (`[e₁, e₃] = e₂`, `[e₂, e₃] = α e₁ + e₂`). -/
@[expose]
def threeDimL12Table (F : Type*) [Zero F] [One F] (α : F) (i j l : Fin 3) : F :=
  if i = 0 ∧ j = 2 ∧ l = 1 then 1
  else if i = 1 ∧ j = 2 ∧ l = 0 then α
  else if i = 1 ∧ j = 2 ∧ l = 1 then 1
  else 0

/-- Structure constants for the 3D algebra `L₁₃` (`[e₁, e₃] = e₁`, `[e₂, e₃] = e₂`). -/
@[expose]
def threeDimL13Table (F : Type*) [Zero F] [One F] (i j l : Fin 3) : F :=
  if (i = 0 ∧ j = 2 ∧ l = 0) ∨ (i = 1 ∧ j = 2 ∧ l = 1) then 1 else 0

/-- Structure constants for the 3D algebra `L₁₄` (`[e₁, e₃] = e₂`, `[e₃, e₃] = e₁`). -/
@[expose]
def threeDimL14Table (F : Type*) [Zero F] [One F] (i j l : Fin 3) : F :=
  if (i = 0 ∧ j = 2 ∧ l = 1) ∨ (i = 2 ∧ j = 2 ∧ l = 0) then 1 else 0

/-- Structure constants for the 3D algebra `L₁₅` (`[e₁, e₃] = e₁ + e₂`, `[e₃, e₃] = e₁`). -/
@[expose]
def threeDimL15Table (F : Type*) [Zero F] [One F] (i j l : Fin 3) : F :=
  if (i = 0 ∧ j = 2 ∧ l = 0) ∨ (i = 0 ∧ j = 2 ∧ l = 1) ∨ (i = 2 ∧ j = 2 ∧ l = 0) then 1
  else 0

end AlgebraTables

end Papers.arxiv_2209_07892
