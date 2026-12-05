module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmay Singal, Che Chiang, Eugene Hsu,
   Eunsang Kim, Hsi-Sheng Goan, Min-Hsiu Hsieh, "Counting stabiliser codes for arbitrary
   dimension", arXiv:2209.01449 (v1), https://arxiv.org/abs/2209.01449, DOI:
   https://doi.org/10.22331/q-2023-07-06-1048. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Papers.arxiv_2209_01449.PauliStabilizer
public import Papers.arxiv_2209_01449.SubgroupStructure

import PaperLib.LinearAlgebra.GeneralLinearGroup.ZModCard
import PaperLib.LinearAlgebra.SymplecticGroup.PrimePowerCard
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Decomposition of $\mathrm{T}(2n, k, \mathbb{Z}_d)$ and Error-Coset Significance

This module formalizes Section 4 (`sec:decomposition_tnkd`) and Appendix D
(`app:sec:significance`, `thm:E`) of "Counting stabiliser codes for arbitrary dimension"
(`arXiv:2209.01449v1`) under standard Lean axioms:

- **Elementary factor subgroups**: `symUnipotentSubgroup` ($B_S$), `glCheckSubgroup`
  ($\mathrm{GL}(n - k, \mathbb{Z}_d)$), `spLogicalSubgroup` ($\mathrm{Sp}(2k, \mathbb{Z}_d)$),
  and the canonical error factor `canonicalErrorMatrix hk N L` ($M_E^{\mathrm{can}}$ with
  $K_E = L^T N$, valid for all $d$ without division by $2$).
- **Case-1 source discrepancy witnesses**: factor-of-$2$ discrepancy in Eq. (572),
  symplectic / closure / commutativity counterexamples for literal $B_A$ (Eqs. (584), (1111)),
  non-commutativity of the repaired unipotent kernel (`unipotentSubgroup_nonabelian`), and the
  missing $H K$ term in Eq. (1109).
- **Repaired unique 4-factor decomposition and order formula**: exact sequence for
  `unipotentSubgroup`, `tnkEquivProd`, `tnk_decomposition_unique`, the $k = 0$ specialization,
  and `natCard_tnkSubgroup`.
- **Appendix D (`thm:E`)**: column-block transformation laws and error-coset invariance modulo
  the stabilizer check column span.
-/

public section

namespace Papers.arxiv_2209_01449

open Matrix

/-- Scoped additive group structure on symmetric matrices `{K : Matrix m m R // K.IsSymm}`. -/
scoped instance instAddCommGroupMatrixIsSymm {m R : Type*} [AddCommGroup R] :
    AddCommGroup {K : Matrix m m R // K.IsSymm} where
  add A B := ⟨A.1 + B.1, A.2.add B.2⟩
  zero := ⟨0, Matrix.isSymm_zero⟩
  neg A := ⟨-A.1, A.2.neg⟩
  sub A B := ⟨A.1 - B.1, A.2.sub B.2⟩
  nsmul n A := ⟨n • A.1, A.2.smul n⟩
  zsmul z A := ⟨z • A.1, A.2.smul z⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  nsmul_zero _ := Subtype.ext (zero_smul ℕ _)
  nsmul_succ _ _ := Subtype.ext (succ_nsmul _ _)
  zsmul_zero' _ := Subtype.ext (zero_smul ℤ _)
  zsmul_succ' n a := Subtype.ext (by
    change ((n + 1 : ℕ) : ℤ) • a.1 = (n : ℤ) • a.1 + a.1; rw [Nat.cast_succ, add_smul, one_smul])
  zsmul_neg' n a := Subtype.ext (by
    change (Int.negSucc n) • a.1 = -(((n + 1 : ℕ) : ℤ) • a.1)
    rw [Int.negSucc_eq, neg_smul, Nat.cast_add, Nat.cast_one])
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)

@[scoped simp] theorem coe_zero_symmMatrix {m R : Type*} [AddCommGroup R] :
    ((0 : {K : Matrix m m R // K.IsSymm}) : Matrix m m R) = 0 := by rfl
@[scoped simp] theorem coe_add_symmMatrix {m R : Type*} [AddCommGroup R]
    (A B : {K : Matrix m m R // K.IsSymm}) :
    ((A + B : {K : Matrix m m R // K.IsSymm}) : Matrix m m R) = A.1 + B.1 := by rfl
@[scoped simp] theorem coe_neg_symmMatrix {m R : Type*} [AddCommGroup R]
    (A : {K : Matrix m m R // K.IsSymm}) :
    ((-A : {K : Matrix m m R // K.IsSymm}) : Matrix m m R) = -A.1 := by rfl

/-! ### Part 1: Elementary Factor Matrices and Subgroups -/

section SymUnipotent

/-- Lower-unipotent factor `M_T(K)` in 4×4 block form with `(3,1)` block `K`, diagonal blocks
`1`, and all other blocks `0`. -/
def symUnipotentMatrix {n k : ℕ} {R : Type*} [Zero R] [One R] (hk : k ≤ n)
    (K : Matrix (Fin (n - k)) (Fin (n - k)) R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  unindex4x4 hk (Matrix.fromBlocks (Matrix.fromBlocks 1 0 0 1) (Matrix.fromBlocks 0 0 0 0)
    (Matrix.fromBlocks K 0 0 0) (Matrix.fromBlocks 1 0 0 1))

theorem symUnipotentMatrix_def {n k : ℕ} {R : Type*} [Zero R] [One R] (hk : k ≤ n)
    (K : Matrix (Fin (n - k)) (Fin (n - k)) R) :
    symUnipotentMatrix hk K = unindex4x4 hk (Matrix.fromBlocks (Matrix.fromBlocks 1 0 0 1)
      (Matrix.fromBlocks 0 0 0 0) (Matrix.fromBlocks K 0 0 0)
      (Matrix.fromBlocks 1 0 0 1)) := by rfl
@[simp] theorem reindex4x4_symUnipotentMatrix {n k : ℕ} {R : Type*} [Zero R] [One R] (hk : k ≤ n)
    (K : Matrix (Fin (n - k)) (Fin (n - k)) R) :
    reindex4x4 hk (symUnipotentMatrix hk K) = Matrix.fromBlocks (Matrix.fromBlocks 1 0 0 1)
      (Matrix.fromBlocks 0 0 0 0) (Matrix.fromBlocks K 0 0 0) (Matrix.fromBlocks 1 0 0 1) := by
  rw [symUnipotentMatrix_def, reindex4x4_unindex4x4]
theorem symUnipotentMatrix_apply {n k : ℕ} {R : Type*} [Zero R] [One R] (hk : k ≤ n)
    (K : Matrix (Fin (n - k)) (Fin (n - k)) R) (i j : Fin n ⊕ Fin n) :
    symUnipotentMatrix hk K i j = reindex4x4 hk (symUnipotentMatrix hk K)
      ((sympBlockEquiv hk).symm i) ((sympBlockEquiv hk).symm j) := by
  rw [reindex4x4_symUnipotentMatrix, symUnipotentMatrix_def, unindex4x4_apply]
@[simp] theorem block₃₁_symUnipotentMatrix {n k : ℕ} {R : Type*} [Zero R] [One R] (hk : k ≤ n)
    (K : Matrix (Fin (n - k)) (Fin (n - k)) R) : block₃₁ hk (symUnipotentMatrix hk K) = K := by
  ext i j; rw [block₃₁_apply, reindex4x4_symUnipotentMatrix]; rfl
@[simp] theorem logicalSubmatrix_symUnipotentMatrix {n k : ℕ} {R : Type*} [Zero R] [One R]
    (hk : k ≤ n) (K : Matrix (Fin (n - k)) (Fin (n - k)) R) :
    logicalSubmatrix hk (symUnipotentMatrix hk K) = 1 := by
  rw [logicalSubmatrix_def]; ext (i | i) (j | j) <;> simp [-reindex4x4_apply, Matrix.one_apply]
@[simp] theorem symUnipotentMatrix_zero {n k : ℕ} {R : Type*} [Zero R] [One R] (hk : k ≤ n) :
    symUnipotentMatrix hk (0 : Matrix (Fin (n - k)) (Fin (n - k)) R) = 1 := by
  apply reindex4x4_injective hk; simp [Matrix.fromBlocks_one, Matrix.fromBlocks_zero]
theorem symUnipotentMatrix_mul {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (K₁ K₂ : Matrix (Fin (n - k)) (Fin (n - k)) R) :
    symUnipotentMatrix hk K₁ * symUnipotentMatrix hk K₂ = symUnipotentMatrix hk (K₁ + K₂) := by
  apply reindex4x4_injective hk
  simp [reindex4x4_mul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, add_comm]
theorem symUnipotentMatrix_injective {n k : ℕ} {R : Type*} [Zero R] [One R] (hk : k ≤ n) :
    Function.Injective (symUnipotentMatrix (R := R) hk) := fun _ _ h ↦ by
  simpa using congrArg (block₃₁ hk) h

/-- `symUnipotentMatrix hk K` is symplectic iff `K` is symmetric (`K.IsSymm`). -/
theorem symUnipotentMatrix_symplectic_iff {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (K : Matrix (Fin (n - k)) (Fin (n - k)) R) :
    symUnipotentMatrix hk K ∈ Matrix.symplecticGroup (Fin n) R ↔ K.IsSymm := by
  rw [← reindex4x4_mem_symplecticGroup_iff hk, reindex4x4_symUnipotentMatrix,
    SymplecticGroup.fromBlocks_mem_iff]
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
    Matrix.IsSymm, eq_comm]
theorem symUnipotentMatrix_mem_tnkSubgroup {d n k : ℕ} {hk : k ≤ n}
    {K : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d)} (hK : K.IsSymm) :
    (⟨symUnipotentMatrix hk K, (symUnipotentMatrix_symplectic_iff hk K).mpr hK⟩ :
      Matrix.symplecticGroup (Fin n) (ZMod d)) ∈ tnkSubgroup d n k hk :=
  (mem_tnkSubgroup_iff _).mpr ((isTnkMatrix_iff hk _).mpr
    (by refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> simp [-reindex4x4_apply]))

/-- Canonical element of `tnkSubgroup d n k hk` associated to a symmetric matrix `K`. -/
def symUnipotentElem {d n k : ℕ} (hk : k ≤ n)
    (K : {K : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d) // K.IsSymm}) :
    tnkSubgroup d n k hk :=
  ⟨⟨symUnipotentMatrix hk K.1, (symUnipotentMatrix_symplectic_iff hk K.1).mpr K.2⟩,
    symUnipotentMatrix_mem_tnkSubgroup K.2⟩

theorem symUnipotentElem_def {d n k : ℕ} (hk : k ≤ n)
    (K : {K : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d) // K.IsSymm}) :
    symUnipotentElem hk K = ⟨⟨symUnipotentMatrix hk K.1,
      (symUnipotentMatrix_symplectic_iff hk K.1).mpr K.2⟩,
      symUnipotentMatrix_mem_tnkSubgroup K.2⟩ := by rfl
@[simp] theorem coe_symUnipotentElem {d n k : ℕ} (hk : k ≤ n)
    (K : {K : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d) // K.IsSymm}) :
    ((symUnipotentElem hk K : Matrix.symplecticGroup (Fin n) (ZMod d)) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod d)) = symUnipotentMatrix hk K.1 := by rfl

/-- Symmetric unipotent subgroup $B_S(n, k, d) \le \mathrm{T}(2n, k, \mathbb{Z}_d)$. -/
def symUnipotentSubgroup (d n k : ℕ) (hk : k ≤ n) : Subgroup (tnkSubgroup d n k hk) where
  carrier := {M | ∃ K : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d),
    K.IsSymm ∧ M.1.1 = symUnipotentMatrix hk K}
  one_mem' := ⟨0, Matrix.isSymm_zero, (symUnipotentMatrix_zero hk).symm⟩
  mul_mem' := fun {a b} ⟨K₁, hK₁, h1⟩ ⟨K₂, hK₂, h2⟩ ↦ ⟨K₁ + K₂, hK₁.add hK₂, by
    change (a.1 * b.1).1 = _; rw [Submonoid.coe_mul, h1, h2, symUnipotentMatrix_mul]⟩
  inv_mem' := fun {M} ⟨K, hK, hM⟩ ↦ ⟨-K, hK.neg, by
    rw [← eq_inv_of_mul_eq_one_left (Subtype.ext (Subtype.ext (by
      change symUnipotentMatrix hk (-K) * M.1.1 = 1
      rw [hM, symUnipotentMatrix_mul, neg_add_cancel, symUnipotentMatrix_zero])) :
      symUnipotentElem hk ⟨-K, hK.neg⟩ * M = 1)]; rfl⟩

@[simp] theorem mem_symUnipotentSubgroup_iff {d n k : ℕ} {hk : k ≤ n} (M : tnkSubgroup d n k hk) :
    M ∈ symUnipotentSubgroup d n k hk ↔ ∃ K : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d),
      K.IsSymm ∧ M.1.1 = symUnipotentMatrix hk K := Iff.rfl

/-- Group isomorphism between `Multiplicative {K // K.IsSymm}` and `symUnipotentSubgroup`. -/
def symUnipotentSubgroupEquiv (d n k : ℕ) (hk : k ≤ n) :
    Multiplicative {K : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d) // K.IsSymm} ≃*
      symUnipotentSubgroup d n k hk where
  toFun x := ⟨symUnipotentElem hk (Multiplicative.toAdd x),
    ⟨(Multiplicative.toAdd x).1, (Multiplicative.toAdd x).2, rfl⟩⟩
  invFun M := Multiplicative.ofAdd ⟨block₃₁ hk M.1.1.1, by
    obtain ⟨K, hK, hM⟩ := (mem_symUnipotentSubgroup_iff M.1).mp M.2; simpa [hM] using hK⟩
  left_inv x := Multiplicative.toAdd.injective (Subtype.ext (by simp))
  right_inv M := Subtype.ext (Subtype.ext (Subtype.ext (by
    obtain ⟨K, _, hM⟩ := (mem_symUnipotentSubgroup_iff M.1).mp M.2
    change symUnipotentMatrix hk (block₃₁ hk M.1.1.1) = M.1.1.1; simp [hM])))
  map_mul' x y := Subtype.ext (Subtype.ext (Subtype.ext (by
    change symUnipotentMatrix hk (Multiplicative.toAdd x + Multiplicative.toAdd y).1 =
      symUnipotentMatrix hk (Multiplicative.toAdd x).1 *
        symUnipotentMatrix hk (Multiplicative.toAdd y).1
    rw [coe_add_symmMatrix, symUnipotentMatrix_mul])))

@[simp] theorem symUnipotentSubgroupEquiv_apply (d n k : ℕ) (hk : k ≤ n)
    (x : Multiplicative {K : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d) // K.IsSymm}) :
    (symUnipotentSubgroupEquiv d n k hk x : tnkSubgroup d n k hk) =
      symUnipotentElem hk (Multiplicative.toAdd x) := by rfl
@[simp] theorem symUnipotentSubgroupEquiv_symm_apply (d n k : ℕ) (hk : k ≤ n)
    (M : symUnipotentSubgroup d n k hk) :
    ((symUnipotentSubgroupEquiv d n k hk).symm M :
      Multiplicative {K : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d) // K.IsSymm}) =
      Multiplicative.ofAdd ⟨block₃₁ hk M.1.1.1, by
        obtain ⟨K, hK, hM⟩ := (mem_symUnipotentSubgroup_iff M.1).mp M.2
        simpa [hM] using hK⟩ := by rfl

/-- Exact order of `symUnipotentSubgroup d n k hk`: `d ^ ((n - k) * (n - k + 1) / 2)`. -/
theorem natCard_symUnipotentSubgroup {d n k : ℕ} (hd : d ≠ 0) (hk : k ≤ n) :
    Nat.card (symUnipotentSubgroup d n k hk) = d ^ ((n - k) * (n - k + 1) / 2) := by
  have : NeZero d := ⟨hd⟩
  rw [← Nat.card_congr (symUnipotentSubgroupEquiv d n k hk).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Matrix.natCard_isSymm, Nat.card_zmod,
    Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (n - k + 1) (n - k)]

end SymUnipotent

section GLCheck

/-- Check-matrix basis-change factor `M_S(A)` with `(1,1) = (Aᵀ)⁻¹`, `(3,3) = A`,
`(2,2) = (4,4) = 1`, and all other blocks `0`. -/
def glCheckMatrix {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n) (A : GL (Fin (n - k)) R) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  unindex4x4 hk (Matrix.fromBlocks (Matrix.fromBlocks (A⁻¹).1ᵀ 0 0 1) (Matrix.fromBlocks 0 0 0 0)
    (Matrix.fromBlocks 0 0 0 0) (Matrix.fromBlocks A.1 0 0 1))

theorem glCheckMatrix_def {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (A : GL (Fin (n - k)) R) :
    glCheckMatrix hk A = unindex4x4 hk (Matrix.fromBlocks (Matrix.fromBlocks (A⁻¹).1ᵀ 0 0 1)
      (Matrix.fromBlocks 0 0 0 0) (Matrix.fromBlocks 0 0 0 0)
      (Matrix.fromBlocks A.1 0 0 1)) := by rfl
@[simp] theorem reindex4x4_glCheckMatrix {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (A : GL (Fin (n - k)) R) :
    reindex4x4 hk (glCheckMatrix hk A) = Matrix.fromBlocks (Matrix.fromBlocks (A⁻¹).1ᵀ 0 0 1)
      (Matrix.fromBlocks 0 0 0 0) (Matrix.fromBlocks 0 0 0 0) (Matrix.fromBlocks A.1 0 0 1) := by
  rw [glCheckMatrix_def, reindex4x4_unindex4x4]
theorem glCheckMatrix_apply {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (A : GL (Fin (n - k)) R) (i j : Fin n ⊕ Fin n) :
    glCheckMatrix hk A i j = reindex4x4 hk (glCheckMatrix hk A)
      ((sympBlockEquiv hk).symm i) ((sympBlockEquiv hk).symm j) := by
  rw [reindex4x4_glCheckMatrix, glCheckMatrix_def, unindex4x4_apply]
@[simp] theorem block₁₁_glCheckMatrix {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (A : GL (Fin (n - k)) R) : block₁₁ hk (glCheckMatrix hk A) = (A⁻¹).1ᵀ := by
  ext i j; rw [block₁₁_apply, reindex4x4_glCheckMatrix]; rfl
@[simp] theorem block₃₃_glCheckMatrix {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (A : GL (Fin (n - k)) R) : block₃₃ hk (glCheckMatrix hk A) = A.1 := by
  ext i j; rw [block₃₃_apply, reindex4x4_glCheckMatrix]; rfl
theorem block₁₁_glCheckMatrix_eq_inv_transpose {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (A : GL (Fin (n - k)) R) : block₁₁ hk (glCheckMatrix hk A) = (A.1ᵀ)⁻¹ := by
  rw [block₁₁_glCheckMatrix]; refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.transpose_one]
@[simp] theorem logicalSubmatrix_glCheckMatrix {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (A : GL (Fin (n - k)) R) : logicalSubmatrix hk (glCheckMatrix hk A) = 1 := by
  rw [logicalSubmatrix_def]; ext (i | i) (j | j) <;> simp [-reindex4x4_apply, Matrix.one_apply]
@[simp] theorem glCheckMatrix_one {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n) :
    glCheckMatrix hk (1 : GL (Fin (n - k)) R) = 1 := by
  apply reindex4x4_injective hk; simp [Matrix.fromBlocks_one, Matrix.fromBlocks_zero]
theorem glCheckMatrix_mul {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (A B : GL (Fin (n - k)) R) :
    glCheckMatrix hk (A * B) = glCheckMatrix hk A * glCheckMatrix hk B := by
  apply reindex4x4_injective hk
  simp [reindex4x4_mul, Matrix.fromBlocks_multiply, _root_.mul_inv_rev, Units.val_mul,
    Matrix.transpose_mul]
theorem glCheckMatrix_injective {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n) :
    Function.Injective (glCheckMatrix (R := R) hk) := fun _ _ h ↦
  Units.ext (by simpa using congrArg (block₃₃ hk) h)
theorem glCheckMatrix_mem_symplecticGroup {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (A : GL (Fin (n - k)) R) : glCheckMatrix hk A ∈ Matrix.symplecticGroup (Fin n) R := by
  rw [← reindex4x4_mem_symplecticGroup_iff hk, reindex4x4_glCheckMatrix,
    SymplecticGroup.fromBlocks_mem_iff]
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
    -Matrix.transpose_mul]
theorem glCheckMatrix_mem_tnkSubgroup {d n k : ℕ} (hk : k ≤ n) (A : GL (Fin (n - k)) (ZMod d)) :
    (⟨glCheckMatrix hk A, glCheckMatrix_mem_symplecticGroup hk A⟩ :
      Matrix.symplecticGroup (Fin n) (ZMod d)) ∈ tnkSubgroup d n k hk :=
  (mem_tnkSubgroup_iff _).mpr ((isTnkMatrix_iff hk _).mpr
    (by refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> simp [-reindex4x4_apply]))

/-- Canonical element of `tnkSubgroup d n k hk` associated to `A : GL (Fin (n - k)) (ZMod d)`. -/
def glCheckElem {d n k : ℕ} (hk : k ≤ n) (A : GL (Fin (n - k)) (ZMod d)) :
    tnkSubgroup d n k hk :=
  ⟨⟨glCheckMatrix hk A, glCheckMatrix_mem_symplecticGroup hk A⟩,
    glCheckMatrix_mem_tnkSubgroup hk A⟩

theorem glCheckElem_def {d n k : ℕ} (hk : k ≤ n) (A : GL (Fin (n - k)) (ZMod d)) :
    glCheckElem hk A = ⟨⟨glCheckMatrix hk A, glCheckMatrix_mem_symplecticGroup hk A⟩,
      glCheckMatrix_mem_tnkSubgroup hk A⟩ := by rfl
@[simp] theorem coe_glCheckElem {d n k : ℕ} (hk : k ≤ n) (A : GL (Fin (n - k)) (ZMod d)) :
    ((glCheckElem hk A : Matrix.symplecticGroup (Fin n) (ZMod d)) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod d)) = glCheckMatrix hk A := by rfl

/-- Check-matrix basis-change subgroup $\mathrm{GL}(n - k, \mathbb{Z}_d)$. -/
def glCheckSubgroup (d n k : ℕ) (hk : k ≤ n) : Subgroup (tnkSubgroup d n k hk) where
  carrier := {M | ∃ A : GL (Fin (n - k)) (ZMod d), M.1.1 = glCheckMatrix hk A}
  one_mem' := ⟨1, (glCheckMatrix_one hk).symm⟩
  mul_mem' := fun {a b} ⟨A, hA⟩ ⟨B, hB⟩ ↦ ⟨A * B, by
    change (a.1 * b.1).1 = _; rw [Submonoid.coe_mul, hA, hB, glCheckMatrix_mul]⟩
  inv_mem' := fun {M} ⟨A, hA⟩ ↦ ⟨A⁻¹, by
    rw [← eq_inv_of_mul_eq_one_left (Subtype.ext (Subtype.ext (by
      change glCheckMatrix hk A⁻¹ * M.1.1 = 1
      rw [hA, ← glCheckMatrix_mul, inv_mul_cancel, glCheckMatrix_one])) :
      glCheckElem hk A⁻¹ * M = 1)]; rfl⟩

@[simp] theorem mem_glCheckSubgroup_iff {d n k : ℕ} {hk : k ≤ n} (M : tnkSubgroup d n k hk) :
    M ∈ glCheckSubgroup d n k hk ↔ ∃ A : GL (Fin (n - k)) (ZMod d),
      M.1.1 = glCheckMatrix hk A := Iff.rfl

/-- Group isomorphism `GL (Fin (n - k)) (ZMod d) ≃* glCheckSubgroup d n k hk`. -/
def glCheckSubgroupEquiv (d n k : ℕ) (hk : k ≤ n) :
    GL (Fin (n - k)) (ZMod d) ≃* glCheckSubgroup d n k hk where
  toFun A := ⟨glCheckElem hk A, ⟨A, rfl⟩⟩
  invFun M := ⟨block₃₃ hk M.1.1.1, (block₁₁ hk M.1.1.1)ᵀ,
    by obtain ⟨A, hA⟩ := (mem_glCheckSubgroup_iff M.1).mp M.2; simp [hA],
    by obtain ⟨A, hA⟩ := (mem_glCheckSubgroup_iff M.1).mp M.2; simp [hA]⟩
  left_inv A := Units.ext (by simp)
  right_inv M := Subtype.ext (Subtype.ext (Subtype.ext (by
    obtain ⟨A, hA⟩ := (mem_glCheckSubgroup_iff M.1).mp M.2
    change glCheckMatrix hk _ = M.1.1.1; rw [hA]; congr 1; apply Units.ext; simp [hA])))
  map_mul' A B := Subtype.ext (Subtype.ext (Subtype.ext (glCheckMatrix_mul hk A B)))

@[simp] theorem glCheckSubgroupEquiv_apply (d n k : ℕ) (hk : k ≤ n)
    (A : GL (Fin (n - k)) (ZMod d)) :
    (glCheckSubgroupEquiv d n k hk A : tnkSubgroup d n k hk) = glCheckElem hk A := by rfl
@[simp] theorem glCheckSubgroupEquiv_symm_apply (d n k : ℕ) (hk : k ≤ n)
    (M : glCheckSubgroup d n k hk) :
    ((glCheckSubgroupEquiv d n k hk).symm M : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d)) =
      block₃₃ hk M.1.1.1 := by rfl

/-- Exact order of `glCheckSubgroup d n k hk`. -/
theorem natCard_glCheckSubgroup (d n k : ℕ) (hk : k ≤ n) :
    Nat.card (glCheckSubgroup d n k hk) = Nat.card (GL (Fin (n - k)) (ZMod d)) :=
  (Nat.card_congr (glCheckSubgroupEquiv d n k hk).toEquiv).symm

end GLCheck

section SpLogical

/-- Logical symplectic factor `M_L(S)` with `(1,1) = (3,3) = 1`, `(2,2)/(2,4)/(4,2)/(4,4)` equal
to the blocks of `S : Matrix.symplecticGroup (Fin k) R`, and all other blocks `0`. -/
def spLogicalMatrix {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (S : Matrix.symplecticGroup (Fin k) R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  unindex4x4 hk (Matrix.fromBlocks (Matrix.fromBlocks 1 0 0 S.1.toBlocks₁₁)
    (Matrix.fromBlocks 0 0 0 S.1.toBlocks₁₂)
    (Matrix.fromBlocks 0 0 0 S.1.toBlocks₂₁) (Matrix.fromBlocks 1 0 0 S.1.toBlocks₂₂))

theorem spLogicalMatrix_def {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (S : Matrix.symplecticGroup (Fin k) R) :
    spLogicalMatrix hk S = unindex4x4 hk (Matrix.fromBlocks
      (Matrix.fromBlocks 1 0 0 S.1.toBlocks₁₁) (Matrix.fromBlocks 0 0 0 S.1.toBlocks₁₂)
      (Matrix.fromBlocks 0 0 0 S.1.toBlocks₂₁) (Matrix.fromBlocks 1 0 0 S.1.toBlocks₂₂)) := by
  rfl
@[simp] theorem reindex4x4_spLogicalMatrix {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (S : Matrix.symplecticGroup (Fin k) R) :
    reindex4x4 hk (spLogicalMatrix hk S) =
      Matrix.fromBlocks (Matrix.fromBlocks 1 0 0 S.1.toBlocks₁₁)
        (Matrix.fromBlocks 0 0 0 S.1.toBlocks₁₂)
        (Matrix.fromBlocks 0 0 0 S.1.toBlocks₂₁) (Matrix.fromBlocks 1 0 0 S.1.toBlocks₂₂) := by
  rw [spLogicalMatrix_def, reindex4x4_unindex4x4]
theorem spLogicalMatrix_apply {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (S : Matrix.symplecticGroup (Fin k) R) (i j : Fin n ⊕ Fin n) :
    spLogicalMatrix hk S i j = reindex4x4 hk (spLogicalMatrix hk S)
      ((sympBlockEquiv hk).symm i) ((sympBlockEquiv hk).symm j) := by
  rw [reindex4x4_spLogicalMatrix, spLogicalMatrix_def, unindex4x4_apply]

section
variable {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n) (S : Matrix.symplecticGroup (Fin k) R)
@[simp] theorem block₂₂_spLogicalMatrix : block₂₂ hk (spLogicalMatrix hk S) = S.1.toBlocks₁₁ := by
  ext i j; rw [block₂₂_apply, reindex4x4_spLogicalMatrix]; rfl
@[simp] theorem block₂₄_spLogicalMatrix : block₂₄ hk (spLogicalMatrix hk S) = S.1.toBlocks₁₂ := by
  ext i j; rw [block₂₄_apply, reindex4x4_spLogicalMatrix]; rfl
@[simp] theorem block₄₂_spLogicalMatrix : block₄₂ hk (spLogicalMatrix hk S) = S.1.toBlocks₂₁ := by
  ext i j; rw [block₄₂_apply, reindex4x4_spLogicalMatrix]; rfl
@[simp] theorem block₄₄_spLogicalMatrix : block₄₄ hk (spLogicalMatrix hk S) = S.1.toBlocks₂₂ := by
  ext i j; rw [block₄₄_apply, reindex4x4_spLogicalMatrix]; rfl
end

@[simp] theorem logicalSubmatrix_spLogicalMatrix {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (S : Matrix.symplecticGroup (Fin k) R) :
    logicalSubmatrix hk (spLogicalMatrix hk S) = S.1 := by
  rw [logicalSubmatrix_def]; simp [Matrix.fromBlocks_toBlocks]
@[simp] theorem spLogicalMatrix_one {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n) :
    spLogicalMatrix hk (1 : Matrix.symplecticGroup (Fin k) R) = 1 := by
  apply reindex4x4_injective hk; rw [reindex4x4_spLogicalMatrix, reindex4x4_one]
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
    Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.one_apply]
theorem spLogicalMatrix_mul {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (S₁ S₂ : Matrix.symplecticGroup (Fin k) R) :
    spLogicalMatrix hk (S₁ * S₂) = spLogicalMatrix hk S₁ * spLogicalMatrix hk S₂ := by
  apply reindex4x4_injective hk
  rw [reindex4x4_mul, reindex4x4_spLogicalMatrix, reindex4x4_spLogicalMatrix,
    reindex4x4_spLogicalMatrix]
  have hm : S₁.1 * S₂.1 =
      Matrix.fromBlocks (S₁.1.toBlocks₁₁ * S₂.1.toBlocks₁₁ + S₁.1.toBlocks₁₂ * S₂.1.toBlocks₂₁)
        (S₁.1.toBlocks₁₁ * S₂.1.toBlocks₁₂ + S₁.1.toBlocks₁₂ * S₂.1.toBlocks₂₂)
        (S₁.1.toBlocks₂₁ * S₂.1.toBlocks₁₁ + S₁.1.toBlocks₂₂ * S₂.1.toBlocks₂₁)
        (S₁.1.toBlocks₂₁ * S₂.1.toBlocks₁₂ + S₁.1.toBlocks₂₂ * S₂.1.toBlocks₂₂) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks S₁.1, ← Matrix.fromBlocks_toBlocks S₂.1,
      Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, congrArg Matrix.toBlocks₁₁ hm,
    congrArg Matrix.toBlocks₁₂ hm, congrArg Matrix.toBlocks₂₁ hm, congrArg Matrix.toBlocks₂₂ hm]
theorem spLogicalMatrix_injective {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n) :
    Function.Injective (spLogicalMatrix (R := R) hk) := fun _ _ h ↦
  Subtype.ext (by simpa using congrArg (logicalSubmatrix hk) h)
theorem spLogicalMatrix_mem_symplecticGroup {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (S : Matrix.symplecticGroup (Fin k) R) :
    spLogicalMatrix hk S ∈ Matrix.symplecticGroup (Fin n) R := by
  rw [← reindex4x4_mem_symplecticGroup_iff hk, reindex4x4_spLogicalMatrix,
    SymplecticGroup.fromBlocks_mem_iff]
  have hS : Matrix.fromBlocks S.1.toBlocks₁₁ S.1.toBlocks₁₂ S.1.toBlocks₂₁ S.1.toBlocks₂₂ ∈
      Matrix.symplecticGroup (Fin k) R := by rw [Matrix.fromBlocks_toBlocks]; exact S.2
  rw [SymplecticGroup.fromBlocks_mem_iff] at hS
  simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add, Matrix.transpose_one,
    Matrix.transpose_zero, hS.1, hS.2.1, true_and]
  rw [← Matrix.fromBlocks_one]; ext (i | i) (j | j) <;>
    first | (simp [Matrix.one_apply]; done) | simpa using congrFun (congrFun hS.2.2 i) j
theorem spLogicalMatrix_mem_tnkSubgroup {d n k : ℕ} (hk : k ≤ n)
    (S : Matrix.symplecticGroup (Fin k) (ZMod d)) :
    (⟨spLogicalMatrix hk S, spLogicalMatrix_mem_symplecticGroup hk S⟩ :
      Matrix.symplecticGroup (Fin n) (ZMod d)) ∈ tnkSubgroup d n k hk :=
  (mem_tnkSubgroup_iff _).mpr ((isTnkMatrix_iff hk _).mpr
    (by refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> simp [-reindex4x4_apply]))

/-- Canonical element of `tnkSubgroup d n k hk` associated to `S ∈ Sp(2k, ZMod d)`. -/
def spLogicalElem {d n k : ℕ} (hk : k ≤ n) (S : Matrix.symplecticGroup (Fin k) (ZMod d)) :
    tnkSubgroup d n k hk :=
  ⟨⟨spLogicalMatrix hk S, spLogicalMatrix_mem_symplecticGroup hk S⟩,
    spLogicalMatrix_mem_tnkSubgroup hk S⟩

theorem spLogicalElem_def {d n k : ℕ} (hk : k ≤ n) (S : Matrix.symplecticGroup (Fin k) (ZMod d)) :
    spLogicalElem hk S = ⟨⟨spLogicalMatrix hk S, spLogicalMatrix_mem_symplecticGroup hk S⟩,
      spLogicalMatrix_mem_tnkSubgroup hk S⟩ := by rfl
@[simp] theorem coe_spLogicalElem {d n k : ℕ} (hk : k ≤ n)
    (S : Matrix.symplecticGroup (Fin k) (ZMod d)) :
    ((spLogicalElem hk S : Matrix.symplecticGroup (Fin n) (ZMod d)) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod d)) = spLogicalMatrix hk S := by rfl

/-- Logical symplectic subgroup $\mathrm{Sp}(2k, \mathbb{Z}_d)$. -/
def spLogicalSubgroup (d n k : ℕ) (hk : k ≤ n) : Subgroup (tnkSubgroup d n k hk) where
  carrier := {M | ∃ S : Matrix.symplecticGroup (Fin k) (ZMod d), M.1.1 = spLogicalMatrix hk S}
  one_mem' := ⟨1, (spLogicalMatrix_one hk).symm⟩
  mul_mem' := fun {a b} ⟨S₁, h1⟩ ⟨S₂, h2⟩ ↦ ⟨S₁ * S₂, by
    change (a.1 * b.1).1 = _; rw [Submonoid.coe_mul, h1, h2, spLogicalMatrix_mul]⟩
  inv_mem' := fun {M} ⟨S, hM⟩ ↦ ⟨S⁻¹, by
    rw [← eq_inv_of_mul_eq_one_left (Subtype.ext (Subtype.ext (by
      change spLogicalMatrix hk S⁻¹ * M.1.1 = 1
      rw [hM, ← spLogicalMatrix_mul, inv_mul_cancel, spLogicalMatrix_one])) :
      spLogicalElem hk S⁻¹ * M = 1)]; rfl⟩

@[simp] theorem mem_spLogicalSubgroup_iff {d n k : ℕ} {hk : k ≤ n} (M : tnkSubgroup d n k hk) :
    M ∈ spLogicalSubgroup d n k hk ↔
      ∃ S : Matrix.symplecticGroup (Fin k) (ZMod d), M.1.1 = spLogicalMatrix hk S := Iff.rfl

/-- Group isomorphism `Matrix.symplecticGroup (Fin k) (ZMod d) ≃* spLogicalSubgroup d n k hk`. -/
def spLogicalSubgroupEquiv (d n k : ℕ) (hk : k ≤ n) :
    Matrix.symplecticGroup (Fin k) (ZMod d) ≃* spLogicalSubgroup d n k hk where
  toFun S := ⟨spLogicalElem hk S, ⟨S, rfl⟩⟩
  invFun M := ⟨logicalSubmatrix hk M.1.1.1, by
    obtain ⟨S, hS⟩ := (mem_spLogicalSubgroup_iff M.1).mp M.2; simp [hS]⟩
  left_inv S := Subtype.ext (by simp)
  right_inv M := Subtype.ext (Subtype.ext (Subtype.ext (by
    obtain ⟨S, hS⟩ := (mem_spLogicalSubgroup_iff M.1).mp M.2
    change spLogicalMatrix hk ⟨logicalSubmatrix hk M.1.1.1, _⟩ = M.1.1.1
    trans spLogicalMatrix hk S
    · congr 1; exact Subtype.ext (by
        change logicalSubmatrix hk M.1.1.1 = S.1; rw [hS, logicalSubmatrix_spLogicalMatrix])
    · exact hS.symm)))
  map_mul' S₁ S₂ := Subtype.ext (Subtype.ext (Subtype.ext (spLogicalMatrix_mul hk S₁ S₂)))

@[simp] theorem spLogicalSubgroupEquiv_apply (d n k : ℕ) (hk : k ≤ n)
    (S : Matrix.symplecticGroup (Fin k) (ZMod d)) :
    (spLogicalSubgroupEquiv d n k hk S : tnkSubgroup d n k hk) = spLogicalElem hk S := by rfl
@[simp] theorem spLogicalSubgroupEquiv_symm_apply (d n k : ℕ) (hk : k ≤ n)
    (M : spLogicalSubgroup d n k hk) :
    ((spLogicalSubgroupEquiv d n k hk).symm M :
      Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod d)) = logicalSubmatrix hk M.1.1.1 := by rfl

/-- Matrix-level commutativity of `glCheckMatrix hk A` and `spLogicalMatrix hk S`. -/
theorem commute_glCheckMatrix_spLogicalMatrix {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (A : GL (Fin (n - k)) R) (S : Matrix.symplecticGroup (Fin k) R) :
    Commute (glCheckMatrix hk A) (spLogicalMatrix hk S) := by
  rw [Commute, SemiconjBy]; apply reindex4x4_injective hk
  rw [reindex4x4_mul, reindex4x4_mul, reindex4x4_glCheckMatrix, reindex4x4_spLogicalMatrix]
  simp [Matrix.fromBlocks_multiply]

/-- Every element of `glCheckSubgroup` commutes with every element of `spLogicalSubgroup`. -/
theorem commute_glCheck_spLogical {d n k : ℕ} {hk : k ≤ n} {M N : tnkSubgroup d n k hk}
    (hM : M ∈ glCheckSubgroup d n k hk) (hN : N ∈ spLogicalSubgroup d n k hk) : Commute M N := by
  obtain ⟨A, hA⟩ := (mem_glCheckSubgroup_iff M).mp hM
  obtain ⟨S, hS⟩ := (mem_spLogicalSubgroup_iff N).mp hN
  refine Subtype.ext (Subtype.ext ?_); change M.1.1 * N.1.1 = N.1.1 * M.1.1
  rw [hA, hS]; exact (commute_glCheckMatrix_spLogicalMatrix hk A S).eq

/-- Exact order of `spLogicalSubgroup d n k hk`. -/
theorem natCard_spLogicalSubgroup (d n k : ℕ) (hk : k ≤ n) :
    Nat.card (spLogicalSubgroup d n k hk) = Nat.card (Matrix.symplecticGroup (Fin k) (ZMod d)) :=
  (Nat.card_congr (spLogicalSubgroupEquiv d n k hk).toEquiv).symm

end SpLogical

section CanonicalError

/-- Canonical error-coset factor `M_E^{can}(N, L)` with `(3,1) = Lᵀ * N`, `(2,1) = N`,
`(4,1) = L`, `(3,2) = Lᵀ`, `(3,4) = -Nᵀ`, diagonal blocks `1`, and all others `0`. Valid over
every commutative ring (including `ZMod d` for even `d`), with zero `1/2` division. -/
def canonicalErrorMatrix {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (N L : Matrix (Fin k) (Fin (n - k)) R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  unindex4x4 hk (Matrix.fromBlocks (Matrix.fromBlocks 1 0 N 1) (Matrix.fromBlocks 0 0 0 0)
    (Matrix.fromBlocks (Lᵀ * N) Lᵀ L 0) (Matrix.fromBlocks 1 (-Nᵀ) 0 1))

theorem canonicalErrorMatrix_def {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (N L : Matrix (Fin k) (Fin (n - k)) R) :
    canonicalErrorMatrix hk N L = unindex4x4 hk (Matrix.fromBlocks
      (Matrix.fromBlocks 1 0 N 1) (Matrix.fromBlocks 0 0 0 0)
      (Matrix.fromBlocks (Lᵀ * N) Lᵀ L 0) (Matrix.fromBlocks 1 (-Nᵀ) 0 1)) := by rfl
@[simp] theorem reindex4x4_canonicalErrorMatrix {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (N L : Matrix (Fin k) (Fin (n - k)) R) :
    reindex4x4 hk (canonicalErrorMatrix hk N L) = Matrix.fromBlocks
      (Matrix.fromBlocks 1 0 N 1) (Matrix.fromBlocks 0 0 0 0)
      (Matrix.fromBlocks (Lᵀ * N) Lᵀ L 0) (Matrix.fromBlocks 1 (-Nᵀ) 0 1) := by
  rw [canonicalErrorMatrix_def, reindex4x4_unindex4x4]
theorem canonicalErrorMatrix_apply {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (N L : Matrix (Fin k) (Fin (n - k)) R) (i j : Fin n ⊕ Fin n) :
    canonicalErrorMatrix hk N L i j = reindex4x4 hk (canonicalErrorMatrix hk N L)
      ((sympBlockEquiv hk).symm i) ((sympBlockEquiv hk).symm j) := by
  rw [reindex4x4_canonicalErrorMatrix, canonicalErrorMatrix_def, unindex4x4_apply]

section
variable {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n) (N L : Matrix (Fin k) (Fin (n - k)) R)
@[simp] theorem block₂₁_canonicalErrorMatrix : block₂₁ hk (canonicalErrorMatrix hk N L) = N := by
  ext i j; rw [block₂₁_apply, reindex4x4_canonicalErrorMatrix]; rfl
@[simp] theorem block₃₁_canonicalErrorMatrix :
    block₃₁ hk (canonicalErrorMatrix hk N L) = Lᵀ * N := by
  ext i j; rw [block₃₁_apply, reindex4x4_canonicalErrorMatrix]; rfl
@[simp] theorem block₃₂_canonicalErrorMatrix : block₃₂ hk (canonicalErrorMatrix hk N L) = Lᵀ := by
  ext i j; rw [block₃₂_apply, reindex4x4_canonicalErrorMatrix]; rfl
@[simp] theorem block₃₃_canonicalErrorMatrix : block₃₃ hk (canonicalErrorMatrix hk N L) = 1 := by
  ext i j; rw [block₃₃_apply, reindex4x4_canonicalErrorMatrix]; rfl
@[simp] theorem block₃₄_canonicalErrorMatrix :
    block₃₄ hk (canonicalErrorMatrix hk N L) = -Nᵀ := by
  ext i j; rw [block₃₄_apply, reindex4x4_canonicalErrorMatrix]; rfl
@[simp] theorem block₄₁_canonicalErrorMatrix : block₄₁ hk (canonicalErrorMatrix hk N L) = L := by
  ext i j; rw [block₄₁_apply, reindex4x4_canonicalErrorMatrix]; rfl
end

@[simp] theorem logicalSubmatrix_canonicalErrorMatrix {n k : ℕ} {R : Type*} [CommRing R]
    (hk : k ≤ n) (N L : Matrix (Fin k) (Fin (n - k)) R) :
    logicalSubmatrix hk (canonicalErrorMatrix hk N L) = 1 := by
  rw [logicalSubmatrix_def]; ext (i | i) (j | j) <;> simp [-reindex4x4_apply, Matrix.one_apply]
@[simp] theorem canonicalErrorMatrix_zero_zero {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n) :
    canonicalErrorMatrix hk (0 : Matrix (Fin k) (Fin (n - k)) R) 0 = 1 := by
  apply reindex4x4_injective hk; simp [Matrix.fromBlocks_one, Matrix.fromBlocks_zero]
theorem canonicalErrorMatrix_mul {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (N₁ L₁ N₂ L₂ : Matrix (Fin k) (Fin (n - k)) R) :
    canonicalErrorMatrix hk N₁ L₁ * canonicalErrorMatrix hk N₂ L₂ =
      symUnipotentMatrix hk (-(L₂ᵀ * N₁ + N₁ᵀ * L₂)) *
        canonicalErrorMatrix hk (N₁ + N₂) (L₁ + L₂) := by
  apply reindex4x4_injective hk
  simp only [reindex4x4_mul, reindex4x4_canonicalErrorMatrix, reindex4x4_symUnipotentMatrix,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    add_zero, zero_add, Matrix.fromBlocks_add, Matrix.neg_mul, Matrix.transpose_add,
    Matrix.add_mul, Matrix.mul_add]
  congr 1 <;> congr 1 <;> abel
theorem canonicalErrorMatrix_mem_symplecticGroup {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (N L : Matrix (Fin k) (Fin (n - k)) R) :
    canonicalErrorMatrix hk N L ∈ Matrix.symplecticGroup (Fin n) R := by
  rw [← reindex4x4_mem_symplecticGroup_iff hk, reindex4x4_canonicalErrorMatrix,
    SymplecticGroup.fromBlocks_mem_iff]
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
    add_comm]
theorem canonicalErrorMatrix_mem_tnkSubgroup {d n k : ℕ} (hk : k ≤ n)
    (N L : Matrix (Fin k) (Fin (n - k)) (ZMod d)) :
    (⟨canonicalErrorMatrix hk N L, canonicalErrorMatrix_mem_symplecticGroup hk N L⟩ :
      Matrix.symplecticGroup (Fin n) (ZMod d)) ∈ tnkSubgroup d n k hk :=
  (mem_tnkSubgroup_iff _).mpr ((isTnkMatrix_iff hk _).mpr
    (by refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> simp [-reindex4x4_apply]))

/-- Canonical element of `tnkSubgroup d n k hk` associated to `(N, L)`. -/
def canonicalErrorElem {d n k : ℕ} (hk : k ≤ n) (N L : Matrix (Fin k) (Fin (n - k)) (ZMod d)) :
    tnkSubgroup d n k hk :=
  ⟨⟨canonicalErrorMatrix hk N L, canonicalErrorMatrix_mem_symplecticGroup hk N L⟩,
    canonicalErrorMatrix_mem_tnkSubgroup hk N L⟩

theorem canonicalErrorElem_def {d n k : ℕ} (hk : k ≤ n)
    (N L : Matrix (Fin k) (Fin (n - k)) (ZMod d)) :
    canonicalErrorElem hk N L = ⟨⟨canonicalErrorMatrix hk N L,
      canonicalErrorMatrix_mem_symplecticGroup hk N L⟩,
      canonicalErrorMatrix_mem_tnkSubgroup hk N L⟩ := by rfl
@[simp] theorem coe_canonicalErrorElem {d n k : ℕ} (hk : k ≤ n)
    (N L : Matrix (Fin k) (Fin (n - k)) (ZMod d)) :
    ((canonicalErrorElem hk N L : Matrix.symplecticGroup (Fin n) (ZMod d)) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod d)) = canonicalErrorMatrix hk N L := by rfl

end CanonicalError

/-! ### Part 2: Case-1 Source Discrepancy Witnesses -/

section Discrepancies

/-- Literal Section 4 error factor `M_E(K_A, N, L)` with arbitrary `(3,1)` block `K_A`. -/
def literalErrorMatrix {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (K_A : Matrix (Fin (n - k)) (Fin (n - k)) R) (N L : Matrix (Fin k) (Fin (n - k)) R) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  unindex4x4 hk (Matrix.fromBlocks (Matrix.fromBlocks 1 0 N 1) (Matrix.fromBlocks 0 0 0 0)
    (Matrix.fromBlocks K_A Lᵀ L 0) (Matrix.fromBlocks 1 (-Nᵀ) 0 1))

theorem literalErrorMatrix_def {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (K_A : Matrix (Fin (n - k)) (Fin (n - k)) R) (N L : Matrix (Fin k) (Fin (n - k)) R) :
    literalErrorMatrix hk K_A N L = unindex4x4 hk (Matrix.fromBlocks
      (Matrix.fromBlocks 1 0 N 1) (Matrix.fromBlocks 0 0 0 0)
      (Matrix.fromBlocks K_A Lᵀ L 0) (Matrix.fromBlocks 1 (-Nᵀ) 0 1)) := by rfl
@[simp] theorem reindex4x4_literalErrorMatrix {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (K_A : Matrix (Fin (n - k)) (Fin (n - k)) R) (N L : Matrix (Fin k) (Fin (n - k)) R) :
    reindex4x4 hk (literalErrorMatrix hk K_A N L) = Matrix.fromBlocks
      (Matrix.fromBlocks 1 0 N 1) (Matrix.fromBlocks 0 0 0 0)
      (Matrix.fromBlocks K_A Lᵀ L 0) (Matrix.fromBlocks 1 (-Nᵀ) 0 1) := by
  rw [literalErrorMatrix_def, reindex4x4_unindex4x4]
@[simp] theorem block₃₁_literalErrorMatrix {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (K_A : Matrix (Fin (n - k)) (Fin (n - k)) R) (N L : Matrix (Fin k) (Fin (n - k)) R) :
    block₃₁ hk (literalErrorMatrix hk K_A N L) = K_A := by
  ext i j; rw [block₃₁_apply, reindex4x4_literalErrorMatrix]; rfl

/-- `literalErrorMatrix hk K_A N L` is symplectic iff `K_A - K_Aᵀ = Lᵀ * N - Nᵀ * L`. -/
theorem literalErrorMatrix_symplectic_iff {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (K_A : Matrix (Fin (n - k)) (Fin (n - k)) R) (N L : Matrix (Fin k) (Fin (n - k)) R) :
    literalErrorMatrix hk K_A N L ∈ Matrix.symplecticGroup (Fin n) R ↔
      K_A - K_Aᵀ = Lᵀ * N - Nᵀ * L := by
  rw [← reindex4x4_mem_symplecticGroup_iff hk, reindex4x4_literalErrorMatrix,
    SymplecticGroup.fromBlocks_mem_iff]
  simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, Matrix.mul_neg,
    Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_neg,
    Matrix.transpose_transpose, neg_zero, Matrix.fromBlocks_zero, sub_zero, neg_add_cancel,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj, and_true]
  rw [sub_eq_sub_iff_add_eq_add, add_comm K_Aᵀ]

/-- Using the literal symmetric/antisymmetric split `K_S = M₃₁ Aᵀ + A M₃₁ᵀ`,
`K_A = M₃₁ Aᵀ - A M₃₁ᵀ` in Eq. (572) yields `(3,1)` block `2 • M₃₁` instead of `M₃₁`. -/
theorem eq572_literal_product_block₃₁ {d n k : ℕ} (hk : k ≤ n) (M : tnkSubgroup d n k hk)
    (A : GL (Fin (n - k)) (ZMod d)) :
    let K_S := block₃₁ hk M.1.1 * A.1ᵀ + A.1 * (block₃₁ hk M.1.1)ᵀ
    let K_A := block₃₁ hk M.1.1 * A.1ᵀ - A.1 * (block₃₁ hk M.1.1)ᵀ
    let N := block₂₁ hk M.1.1 * A.1ᵀ
    let L := block₄₁ hk M.1.1 * A.1ᵀ
    block₃₁ hk (symUnipotentMatrix hk K_S * literalErrorMatrix hk K_A N L *
        glCheckMatrix hk A * spLogicalMatrix hk ⟨logicalSubmatrix hk M.1.1,
          (blockConditions_of_symplectic_of_isTnk M.1.2
            ((mem_tnkSubgroup_iff M.1).mp M.2)).2.2.2.1⟩) =
      (2 : ℕ) • block₃₁ hk M.1.1 := by
  intro K_S K_A N L
  have h31 : block₃₁ hk (symUnipotentMatrix hk K_S * literalErrorMatrix hk K_A N L *
      glCheckMatrix hk A * spLogicalMatrix hk ⟨logicalSubmatrix hk M.1.1,
        (blockConditions_of_symplectic_of_isTnk M.1.2
          ((mem_tnkSubgroup_iff M.1).mp M.2)).2.2.2.1⟩) = (K_S + K_A) * (A⁻¹).1ᵀ := by
    ext i j; rw [block₃₁_apply]
    simp only [reindex4x4_mul, reindex4x4_symUnipotentMatrix, reindex4x4_literalErrorMatrix,
      reindex4x4_glCheckMatrix, reindex4x4_spLogicalMatrix, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add,
      Matrix.fromBlocks_add, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₁, add_comm]
  have hAT : A.1ᵀ * (A⁻¹).1ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel]; simp
  rw [h31, show K_S + K_A = (2 : ℕ) • (block₃₁ hk M.1.1 * A.1ᵀ) by
    dsimp only [K_S, K_A]; rw [two_smul]; abel, smul_mul_assoc, Matrix.mul_assoc, hAT,
    Matrix.mul_one]

/-- Explicit Case-1 discrepancy witness for the factor-of-`2` discrepancy in Eq. (572) for
every `d ≥ 2` and `k < n`. -/
theorem eq572_factor_two_discrepancy {d n k : ℕ} (hd : 2 ≤ d) (hk : k < n) :
    ∃ M : tnkSubgroup d n k hk.le, ∃ A : GL (Fin (n - k)) (ZMod d),
      A.1 = block₃₃ hk.le M.1.1 ∧
      let K_S := block₃₁ hk.le M.1.1 * A.1ᵀ + A.1 * (block₃₁ hk.le M.1.1)ᵀ
      let K_A := block₃₁ hk.le M.1.1 * A.1ᵀ - A.1 * (block₃₁ hk.le M.1.1)ᵀ
      let N := block₂₁ hk.le M.1.1 * A.1ᵀ
      let L := block₄₁ hk.le M.1.1 * A.1ᵀ
      block₃₁ hk.le (symUnipotentMatrix hk.le K_S * literalErrorMatrix hk.le K_A N L *
          glCheckMatrix hk.le A * spLogicalMatrix hk.le ⟨logicalSubmatrix hk.le M.1.1,
            (blockConditions_of_symplectic_of_isTnk M.1.2
              ((mem_tnkSubgroup_iff M.1).mp M.2)).2.2.2.1⟩) ≠
        block₃₁ hk.le M.1.1 := by
  let M : tnkSubgroup d n k hk.le := symUnipotentElem hk.le ⟨1, Matrix.isSymm_one⟩
  refine ⟨M, 1, by ext i j; simp [M, -reindex4x4_apply, Matrix.one_apply], ?_⟩; dsimp only
  rw [eq572_literal_product_block₃₁ hk.le M 1]; intro heq; have : Fact (1 < d) := ⟨hd⟩
  let i₀ : Fin (n - k) := ⟨0, Nat.sub_pos_of_lt hk⟩
  have h0 := congrFun (congrFun heq i₀) i₀
  simp only [M, coe_symUnipotentElem, block₃₁_symUnipotentMatrix, Matrix.smul_apply,
    Matrix.one_apply_eq, two_smul] at h0
  exact absurd (add_eq_right.mp h0) one_ne_zero

/-- Counterexamples to literal `B_A` claims (`main.tex:584, 1111`): no antisymmetric `K_A` works
for `d = 2`, Eq. (1111) fails symplectic membership at `d = 3`, both Eq. (584) and Eq. (1111) fail
at `d = 5`, and even over `d = 3` literal `B_A` is neither closed under multiplication nor
commutative. -/
theorem literalBA_symplectic_counterexamples :
    (let hk : 1 ≤ 3 := by decide
     let N : Matrix (Fin 1) (Fin (3 - 1)) (ZMod 2) := !![1, 0]
     let L : Matrix (Fin 1) (Fin (3 - 1)) (ZMod 2) := !![0, 1]
     ∀ K_A : Matrix (Fin (3 - 1)) (Fin (3 - 1)) (ZMod 2), K_Aᵀ = -K_A →
       literalErrorMatrix hk K_A N L ∉ Matrix.symplecticGroup (Fin 3) (ZMod 2)) ∧
    (let hk : 1 ≤ 3 := by decide
     let N : Matrix (Fin 1) (Fin (3 - 1)) (ZMod 3) := !![1, 0]
     let L : Matrix (Fin 1) (Fin (3 - 1)) (ZMod 3) := !![0, 1]
     literalErrorMatrix hk (Lᵀ * N - Nᵀ * L) N L ∉ Matrix.symplecticGroup (Fin 3) (ZMod 3)) ∧
    (let hk : 1 ≤ 3 := by decide
     let N : Matrix (Fin 1) (Fin (3 - 1)) (ZMod 5) := !![1, 0]
     let L : Matrix (Fin 1) (Fin (3 - 1)) (ZMod 5) := !![0, 1]
     literalErrorMatrix hk (Nᵀ * L - Lᵀ * N) N L ∉ Matrix.symplecticGroup (Fin 3) (ZMod 5) ∧
       literalErrorMatrix hk (Lᵀ * N - Nᵀ * L) N L ∉ Matrix.symplecticGroup (Fin 3) (ZMod 5)) ∧
    (let hk : 1 ≤ 3 := by decide
     let N₁ : Matrix (Fin 1) (Fin (3 - 1)) (ZMod 3) := !![1, 0]
     let L₁ : Matrix (Fin 1) (Fin (3 - 1)) (ZMod 3) := 0
     let N₂ : Matrix (Fin 1) (Fin (3 - 1)) (ZMod 3) := 0
     let L₂ : Matrix (Fin 1) (Fin (3 - 1)) (ZMod 3) := !![1, 0]
     let M₁ := literalErrorMatrix hk (N₁ᵀ * L₁ - L₁ᵀ * N₁) N₁ L₁
     let M₂ := literalErrorMatrix hk (N₂ᵀ * L₂ - L₂ᵀ * N₂) N₂ L₂
     M₁ ∈ Matrix.symplecticGroup (Fin 3) (ZMod 3) ∧
       M₂ ∈ Matrix.symplecticGroup (Fin 3) (ZMod 3) ∧ M₁ * M₂ ≠ M₂ * M₁ ∧
       ∀ K_A : Matrix (Fin (3 - 1)) (Fin (3 - 1)) (ZMod 3), K_Aᵀ = -K_A →
         ∀ N L, M₁ * M₂ ≠ literalErrorMatrix hk K_A N L) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ K_A hAnti hSp; rw [literalErrorMatrix_symplectic_iff] at hSp
    have hK : K_A 1 0 = -K_A 0 1 := by simpa using congrFun (congrFun hAnti 0) 1
    have hL : (K_A - K_Aᵀ) 0 1 = 0 := by
      simp only [Matrix.sub_apply, Matrix.transpose_apply, hK]
      generalize K_A 0 1 = a; fin_cases a <;> decide
    have h01 := congrFun (congrFun hSp 0) 1; rw [hL] at h01; exact absurd h01 (by decide)
  · intro _ _ _ hSp; rw [literalErrorMatrix_symplectic_iff] at hSp
    exact absurd (congrFun (congrFun hSp 0) 1) (by decide)
  · rw [literalErrorMatrix_symplectic_iff]
    exact fun h ↦ absurd (congrFun (congrFun h 0) 1) (by decide)
  · rw [literalErrorMatrix_symplectic_iff]
    exact fun h ↦ absurd (congrFun (congrFun h 0) 1) (by decide)
  · rw [literalErrorMatrix_symplectic_iff]; simp
  · rw [literalErrorMatrix_symplectic_iff]; simp
  · intro hcomm
    have h00 := congrArg (fun M ↦ block₃₁ (by decide : 1 ≤ 3) M 0 0) hcomm
    simp only [block₃₁_apply, reindex4x4_mul, reindex4x4_literalErrorMatrix,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_apply₂₁] at h00
    exact absurd h00 (by decide)
  · intro K_A hAnti N L hEq
    have h00 := congrArg (fun M ↦ block₃₁ (by decide : 1 ≤ 3) M 0 0) hEq
    simp only [block₃₁_apply, reindex4x4_mul, reindex4x4_literalErrorMatrix,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₁] at h00
    have h2 : K_A 0 0 + K_A 0 0 = 0 :=
      eq_neg_iff_add_eq_zero.mp (by simpa using congrFun (congrFun hAnti 0) 0)
    have hdiag : K_A 0 0 = 0 := by
      rw [show K_A 0 0 = (3 : ZMod 3) * K_A 0 0 - (K_A 0 0 + K_A 0 0) by ring,
        show (3 : ZMod 3) = 0 from rfl, zero_mul, h2, sub_zero]
    rw [hdiag] at h00; exact absurd h00 (by decide)

end Discrepancies

/-! ### Part 3: Unipotent Kernel, Exact Sequence, Decomposition, and Order -/

section Decomposition

private theorem isTnk_of_mem {d n k : ℕ} {hk : k ≤ n} (M : tnkSubgroup d n k hk) :
    IsTnkMatrix hk M.1.1 := (mem_tnkSubgroup_iff M.1).mp M.2

/-- Invertible `(3,3)` block of an element of `tnkSubgroup d n k hk`, with inverse `(M₁₁)ᵀ`. -/
def block₃₃GL {d n k : ℕ} {hk : k ≤ n} (M : tnkSubgroup d n k hk) : GL (Fin (n - k)) (ZMod d) :=
  have h1 : block₃₃ hk M.1.1 * (block₁₁ hk M.1.1)ᵀ = 1 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose
      (blockConditions_of_symplectic_of_isTnk M.1.2 (isTnk_of_mem M)).1
  ⟨block₃₃ hk M.1.1, (block₁₁ hk M.1.1)ᵀ, h1, mul_eq_one_comm.mp h1⟩

@[simp] theorem coe_block₃₃GL {d n k : ℕ} {hk : k ≤ n} (M : tnkSubgroup d n k hk) :
    (block₃₃GL M : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d)) = block₃₃ hk M.1.1 := by rfl
theorem val_inv_block₃₃GL {d n k : ℕ} {hk : k ≤ n} (M : tnkSubgroup d n k hk) :
    ((block₃₃GL M)⁻¹).1 = (block₁₁ hk M.1.1)ᵀ := by rfl

/-- Group homomorphism `tnkSubgroup d n k hk →* GL (Fin (n - k)) (ZMod d)` extracting `A`. -/
def block₃₃Hom (d n k : ℕ) (hk : k ≤ n) :
    tnkSubgroup d n k hk →* GL (Fin (n - k)) (ZMod d) where
  toFun := block₃₃GL
  map_one' := Units.ext (by ext; simp [-reindex4x4_apply, Matrix.one_apply])
  map_mul' M N := Units.ext (block₃₃_mul_of_isTnk (isTnk_of_mem M) (isTnk_of_mem N))

@[simp] theorem block₃₃Hom_apply {d n k : ℕ} {hk : k ≤ n} (M : tnkSubgroup d n k hk) :
    block₃₃Hom d n k hk M = block₃₃GL M := by rfl

private theorem logicalSubmatrix_mul_of_tnk {n k : ℕ} {R : Type*} [CommRing R] {hk : k ≤ n}
    {M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R}
    (hM : IsTnkMatrix hk M) (hN12 : block₁₂ hk N = 0) (hN14 : block₁₄ hk N = 0) :
    logicalSubmatrix hk (M * N) = logicalSubmatrix hk M * logicalSubmatrix hk N := by
  obtain ⟨hM13, hM23, hM43⟩ := (isTnkMatrix_iff hk M).mp hM
  have hmul := reindex4x4_mul hk M N
  rw [reindex4x4_eq_fromBlocks hk M, reindex4x4_eq_fromBlocks hk N, hM13, hM23, hM43,
    hN12, hN14, Matrix.fromBlocks_multiply] at hmul
  rw [logicalSubmatrix_def, logicalSubmatrix_def, logicalSubmatrix_def,
    Matrix.fromBlocks_multiply]
  ext a b
  have e := congrFun (congrFun hmul
    (Sum.elim (fun i ↦ Sum.inl (Sum.inr i)) (fun i ↦ Sum.inr (Sum.inr i)) a))
    (Sum.elim (fun j ↦ Sum.inl (Sum.inr j)) (fun j ↦ Sum.inr (Sum.inr j)) b)
  rcases a with i | i <;> rcases b with j | j <;> simpa [Matrix.fromBlocks_multiply] using e

/-- Group homomorphism `tnkSubgroup d n k hk →* Matrix.symplecticGroup (Fin k) (ZMod d)`
extracting the `2k × 2k` logical submatrix. -/
def logicalSubmatrixHom (d n k : ℕ) (hk : k ≤ n) :
    tnkSubgroup d n k hk →* Matrix.symplecticGroup (Fin k) (ZMod d) where
  toFun M := ⟨logicalSubmatrix hk M.1.1,
    (blockConditions_of_symplectic_of_isTnk M.1.2 (isTnk_of_mem M)).2.2.2.1⟩
  map_one' := Subtype.ext (by
    change logicalSubmatrix hk (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod d)) = 1
    rw [logicalSubmatrix_def]; ext (i | i) (j | j) <;> simp [-reindex4x4_apply, Matrix.one_apply])
  map_mul' M N := Subtype.ext (by
    have hN := blockConditions_of_symplectic_of_isTnk N.1.2 (isTnk_of_mem N)
    exact logicalSubmatrix_mul_of_tnk (isTnk_of_mem M) hN.2.1 hN.2.2.1)

@[simp] theorem logicalSubmatrixHom_apply {d n k : ℕ} {hk : k ≤ n} (M : tnkSubgroup d n k hk) :
    ((logicalSubmatrixHom d n k hk M : Matrix.symplecticGroup (Fin k) (ZMod d)) :
      Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod d)) = logicalSubmatrix hk M.1.1 := by rfl

/-- Repaired unipotent kernel `U ≤ tnkSubgroup d n k hk` (`A = 1`, `S_L = 1`). -/
def unipotentSubgroup (d n k : ℕ) (hk : k ≤ n) : Subgroup (tnkSubgroup d n k hk) :=
  (block₃₃Hom d n k hk).ker ⊓ (logicalSubmatrixHom d n k hk).ker

theorem unipotentSubgroup_def (d n k : ℕ) (hk : k ≤ n) : unipotentSubgroup d n k hk =
    (block₃₃Hom d n k hk).ker ⊓ (logicalSubmatrixHom d n k hk).ker := by rfl
@[simp] theorem mem_unipotentSubgroup_iff {d n k : ℕ} {hk : k ≤ n} (M : tnkSubgroup d n k hk) :
    M ∈ unipotentSubgroup d n k hk ↔
      block₃₃ hk M.1.1 = 1 ∧ logicalSubmatrix hk M.1.1 = 1 := by
  rw [unipotentSubgroup_def, Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker,
    Units.ext_iff, Subtype.ext_iff]; rfl

private theorem logical_eq_one_blocks {n k : ℕ} {R : Type*} [Zero R] [One R] {hk : k ≤ n}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R} (h : logicalSubmatrix hk M = 1) :
    block₂₂ hk M = 1 ∧ block₂₄ hk M = 0 ∧ block₄₂ hk M = 0 ∧ block₄₄ hk M = 1 := by
  rw [logicalSubmatrix_def, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at h; exact h

private theorem reindex4x4_eq_of_mem_unipotent {d n k : ℕ} {hk : k ≤ n}
    {U : tnkSubgroup d n k hk} (hU : U ∈ unipotentSubgroup d n k hk) :
    reindex4x4 hk U.1.1 =
      Matrix.fromBlocks (Matrix.fromBlocks 1 0 (block₂₁ hk U.1.1) 1) (Matrix.fromBlocks 0 0 0 0)
        (Matrix.fromBlocks (block₃₁ hk U.1.1) (block₃₂ hk U.1.1) (block₄₁ hk U.1.1) 0)
        (Matrix.fromBlocks 1 (block₃₄ hk U.1.1) 0 1) := by
  obtain ⟨h33, hLog⟩ := (mem_unipotentSubgroup_iff U).mp hU
  obtain ⟨h13, h23, h43⟩ := (isTnkMatrix_iff hk U.1.1).mp (isTnk_of_mem U)
  have hcond := blockConditions_of_symplectic_of_isTnk U.1.2 (isTnk_of_mem U)
  have h11 : block₁₁ hk U.1.1 = 1 := by simpa [h33] using hcond.1
  rcases logical_eq_one_blocks hLog with ⟨h22, h24, h42, h44⟩
  rw [reindex4x4_eq_fromBlocks hk U.1.1, h13, h23, h43, h11, hcond.2.1, hcond.2.2.1,
    h22, h24, h33, h42, h44]

theorem symUnipotentSubgroup_le_unipotentSubgroup (d n k : ℕ) (hk : k ≤ n) :
    symUnipotentSubgroup d n k hk ≤ unipotentSubgroup d n k hk := fun _ hM ↦ by
  obtain ⟨K, _, hK⟩ := (mem_symUnipotentSubgroup_iff _).mp hM
  rw [mem_unipotentSubgroup_iff, hK]
  exact ⟨by ext; simp [-reindex4x4_apply, Matrix.one_apply], by simp⟩

/-- Every matrix `symUnipotentMatrix hk K` commutes with every element of `unipotentSubgroup`. -/
theorem commute_symUnipotentMatrix_of_mem_unipotent {d n k : ℕ} {hk : k ≤ n}
    (K : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d)) {U : tnkSubgroup d n k hk}
    (hU : U ∈ unipotentSubgroup d n k hk) : Commute (symUnipotentMatrix hk K) U.1.1 := by
  rw [Commute, SemiconjBy]; apply reindex4x4_injective hk
  rw [reindex4x4_mul, reindex4x4_mul, reindex4x4_symUnipotentMatrix,
    reindex4x4_eq_of_mem_unipotent hU]
  simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, add_comm]

/-- Every element of `symUnipotentSubgroup` is central in `unipotentSubgroup`. -/
theorem symUnipotentSubgroup_central_in_unipotentSubgroup {d n k : ℕ} {hk : k ≤ n}
    {S U : tnkSubgroup d n k hk}
    (hS : S ∈ symUnipotentSubgroup d n k hk) (hU : U ∈ unipotentSubgroup d n k hk) :
    Commute S U := by
  obtain ⟨K, _, hK⟩ := (mem_symUnipotentSubgroup_iff S).mp hS
  refine Subtype.ext (Subtype.ext ?_); change S.1.1 * U.1.1 = U.1.1 * S.1.1
  rw [hK]; exact (commute_symUnipotentMatrix_of_mem_unipotent K hU).eq

/-- Quotient homomorphism from `unipotentSubgroup` onto `Multiplicative (Mat × Mat)` extracting
`(block₂₁, block₄₁)`. -/
def unipotentKernelHom (d n k : ℕ) (hk : k ≤ n) :
    unipotentSubgroup d n k hk →*
      Multiplicative (Matrix (Fin k) (Fin (n - k)) (ZMod d) ×
        Matrix (Fin k) (Fin (n - k)) (ZMod d)) where
  toFun U := Multiplicative.ofAdd (block₂₁ hk U.1.1.1, block₄₁ hk U.1.1.1)
  map_one' := Multiplicative.toAdd.injective
    (Prod.ext (by ext; simp [-reindex4x4_apply]) (by ext; simp [-reindex4x4_apply]))
  map_mul' U V := Multiplicative.toAdd.injective (by
    have hmul := reindex4x4_mul hk U.1.1.1 V.1.1.1
    rw [reindex4x4_eq_of_mem_unipotent U.2, reindex4x4_eq_of_mem_unipotent V.2] at hmul
    refine Prod.ext ?_ ?_ <;> ext i j
    · simpa [Matrix.fromBlocks_multiply, add_comm] using
        congrFun (congrFun hmul (Sum.inl (Sum.inr i))) (Sum.inl (Sum.inl j))
    · simpa [Matrix.fromBlocks_multiply, add_comm] using
        congrFun (congrFun hmul (Sum.inr (Sum.inr i))) (Sum.inl (Sum.inl j)))

@[simp] theorem unipotentKernelHom_apply (d n k : ℕ) (hk : k ≤ n)
    (U : unipotentSubgroup d n k hk) :
    unipotentKernelHom d n k hk U =
      Multiplicative.ofAdd (block₂₁ hk U.1.1.1, block₄₁ hk U.1.1.1) := by rfl

theorem canonicalErrorElem_mem_unipotentSubgroup {d n k : ℕ} (hk : k ≤ n)
    (N L : Matrix (Fin k) (Fin (n - k)) (ZMod d)) :
    canonicalErrorElem hk N L ∈ unipotentSubgroup d n k hk :=
  (mem_unipotentSubgroup_iff _).mpr
    ⟨block₃₃_canonicalErrorMatrix hk N L, logicalSubmatrix_canonicalErrorMatrix hk N L⟩
theorem unipotentKernelHom_section (d n k : ℕ) (hk : k ≤ n)
    (N L : Matrix (Fin k) (Fin (n - k)) (ZMod d)) :
    unipotentKernelHom d n k hk
        ⟨canonicalErrorElem hk N L, canonicalErrorElem_mem_unipotentSubgroup hk N L⟩ =
      Multiplicative.ofAdd (N, L) := by simp
theorem unipotentKernelHom_surjective (d n k : ℕ) (hk : k ≤ n) :
    Function.Surjective (unipotentKernelHom d n k hk) := fun x ↦
  ⟨⟨canonicalErrorElem hk (Multiplicative.toAdd x).1 (Multiplicative.toAdd x).2,
      canonicalErrorElem_mem_unipotentSubgroup hk _ _⟩, by simp⟩

theorem mem_ker_unipotentKernelHom_iff {d n k : ℕ} {hk : k ≤ n}
    (U : unipotentSubgroup d n k hk) :
    U ∈ (unipotentKernelHom d n k hk).ker ↔ U.1 ∈ symUnipotentSubgroup d n k hk := by
  rw [MonoidHom.mem_ker, unipotentKernelHom_apply, ← ofAdd_zero,
    Multiplicative.ofAdd.injective.eq_iff, Prod.mk.injEq, mem_symUnipotentSubgroup_iff]
  change (block₂₁ hk U.1.1.1 = 0 ∧ block₄₁ hk U.1.1.1 = 0) ↔ _
  refine ⟨fun ⟨h21, h41⟩ ↦ ?_, fun ⟨K, _, hK⟩ ↦
    ⟨by ext; rw [hK]; simp [-reindex4x4_apply], by ext; rw [hK]; simp [-reindex4x4_apply]⟩⟩
  have hcond := blockConditions_of_symplectic_of_isTnk U.1.1.2 (isTnk_of_mem U.1)
  have h32 : block₃₂ hk U.1.1.1 = 0 := by simpa [h21, h41] using hcond.2.2.2.2.2.1
  have h34 : block₃₄ hk U.1.1.1 = 0 := by simpa [h21, h41] using hcond.2.2.2.2.2.2
  have hsymm : (block₃₁ hk U.1.1.1).IsSymm := (sub_eq_zero.mp (by
    simpa [((mem_unipotentSubgroup_iff U.1).mp U.2).1, h21, h41] using hcond.2.2.2.2.1)).symm
  refine ⟨block₃₁ hk U.1.1.1, hsymm, reindex4x4_injective hk ?_⟩
  rw [reindex4x4_eq_of_mem_unipotent U.2, reindex4x4_symUnipotentMatrix, h21, h41, h32, h34]
theorem ker_unipotentKernelHom (d n k : ℕ) (hk : k ≤ n) :
    (unipotentKernelHom d n k hk).ker =
      (symUnipotentSubgroup d n k hk).subgroupOf (unipotentSubgroup d n k hk) := by
  ext U; exact mem_ker_unipotentKernelHom_iff U

private theorem canonical_single_block₃₁ {d n k : ℕ} (hk : k ≤ n) (i0 : Fin k)
    (j0 j1 : Fin (n - k)) :
    let N₁ : Matrix (Fin k) (Fin (n - k)) (ZMod d) := Matrix.single i0 j0 1
    let L₂ : Matrix (Fin k) (Fin (n - k)) (ZMod d) := Matrix.single i0 j1 1
    block₃₁ hk ((canonicalErrorElem hk N₁ 0).1.1 * (canonicalErrorElem hk 0 L₂).1.1) j0 j1 =
      -(1 : ZMod d) ∧
    block₃₁ hk ((canonicalErrorElem hk 0 L₂).1.1 * (canonicalErrorElem hk N₁ 0).1.1) j0 j1 =
      if j1 = j0 then (1 : ZMod d) else 0 := by
  intro N₁ L₂
  have hmul (A B : Matrix (Fin k) (Fin (n - k)) (ZMod d)) :
      block₃₁ hk (canonicalErrorMatrix hk A 0 * canonicalErrorMatrix hk 0 B) = -(Aᵀ * B) ∧
      block₃₁ hk (canonicalErrorMatrix hk 0 B * canonicalErrorMatrix hk A 0) = Bᵀ * A := by
    simp only [canonicalErrorMatrix_mul, add_zero, zero_add, Matrix.transpose_zero,
      Matrix.mul_zero, neg_zero]
    constructor <;> ext i j <;> rw [block₃₁_apply, reindex4x4_mul, reindex4x4_symUnipotentMatrix,
      reindex4x4_canonicalErrorMatrix] <;> simp [Matrix.fromBlocks_multiply, add_comm]
  rcases hmul N₁ L₂ with ⟨hL, hR⟩
  change block₃₁ hk (canonicalErrorMatrix hk N₁ 0 * canonicalErrorMatrix hk 0 L₂) j0 j1 = _ ∧
    block₃₁ hk (canonicalErrorMatrix hk 0 L₂ * canonicalErrorMatrix hk N₁ 0) j0 j1 = _
  rw [hL, hR, Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply]
  by_cases hj : j1 = j0 <;> simp [hj, N₁, L₂, Matrix.single_apply]

/-- The repaired unipotent kernel `unipotentSubgroup d n k hk` is non-abelian whenever
`(2 ≤ d ∧ 1 ≤ k ∧ 2 ≤ n - k) ∨ (3 ≤ d ∧ 1 ≤ k ∧ 1 ≤ n - k)`. -/
theorem unipotentSubgroup_nonabelian {d n k : ℕ} (hk : k ≤ n)
    (hcond : (2 ≤ d ∧ 1 ≤ k ∧ 2 ≤ n - k) ∨ (3 ≤ d ∧ 1 ≤ k ∧ 1 ≤ n - k)) :
    ∃ U₁ U₂ : unipotentSubgroup d n k hk, U₁ * U₂ ≠ U₂ * U₁ := by
  have hstep : ∀ (hd : 2 ≤ d) (hk1 : 1 ≤ k) (j0 j1 : Fin (n - k)),
      (j1 ≠ j0 ∨ (j1 = j0 ∧ 3 ≤ d)) →
      ∃ U₁ U₂ : unipotentSubgroup d n k hk, U₁ * U₂ ≠ U₂ * U₁ := by
    intro hd hk1 j0 j1 hdisj; have : Fact (1 < d) := ⟨hd⟩; let i0 : Fin k := ⟨0, hk1⟩
    refine ⟨⟨canonicalErrorElem hk (Matrix.single i0 j0 1) 0,
        canonicalErrorElem_mem_unipotentSubgroup hk _ 0⟩,
      ⟨canonicalErrorElem hk 0 (Matrix.single i0 j1 1),
        canonicalErrorElem_mem_unipotentSubgroup hk 0 _⟩, fun heq ↦ ?_⟩
    have h31 := congrArg (fun U : unipotentSubgroup d n k hk ↦ block₃₁ hk U.1.1.1 j0 j1) heq
    rcases canonical_single_block₃₁ hk i0 j0 j1 with ⟨hL, hR⟩
    change block₃₁ hk ((canonicalErrorElem hk _ 0).1.1 * _) j0 j1 =
      block₃₁ hk ((canonicalErrorElem hk 0 _).1.1 * _) j0 j1 at h31
    rw [hL, hR] at h31; rcases hdisj with hne | ⟨rfl, hd3⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, neg_eq_zero] at h31
      exact absurd h31 one_ne_zero
    · simp only [↓reduceIte] at h31
      have h2 : ((2 : ℕ) : ZMod d) = 0 := by
        rw [Nat.cast_ofNat, show (2 : ZMod d) = 1 - (-1) by ring, h31, sub_self]
      have hv := congrArg ZMod.val h2; rw [ZMod.val_zero, ZMod.val_natCast_of_lt hd3] at hv; omega
  rcases hcond with ⟨hd, hk1, hnk⟩ | ⟨hd, hk1, hnk⟩
  · exact hstep hd hk1 ⟨0, by omega⟩ ⟨1, hnk⟩ (Or.inl (by simp [Fin.ext_iff]))
  · exact hstep (by omega) hk1 ⟨0, hnk⟩ ⟨0, hnk⟩ (Or.inr ⟨rfl, hd⟩)

private theorem isSymm_unipotentK {d n k : ℕ} {hk : k ≤ n} (U : unipotentSubgroup d n k hk) :
    (block₃₁ hk U.1.1.1 - (block₄₁ hk U.1.1.1)ᵀ * block₂₁ hk U.1.1.1).IsSymm := by
  have h31 := (blockConditions_of_symplectic_of_isTnk U.1.1.2 (isTnk_of_mem U.1)).2.2.2.2.1
  simp only [((mem_unipotentSubgroup_iff U.1).mp U.2).1, Matrix.transpose_one, Matrix.mul_one,
    Matrix.one_mul] at h31
  rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
  exact sub_eq_zero.mp (calc _ = -(block₃₁ hk U.1.1.1 - (block₃₁ hk U.1.1.1)ᵀ -
      ((block₄₁ hk U.1.1.1)ᵀ * block₂₁ hk U.1.1.1 -
        (block₂₁ hk U.1.1.1)ᵀ * block₄₁ hk U.1.1.1)) := by abel
    _ = 0 := by rw [h31, sub_self, neg_zero])

/-- Explicit product parametrization of `unipotentSubgroup d n k hk` by `(K, (N, L))`. -/
def unipotentEquivProd (d n k : ℕ) (hk : k ≤ n) :
    unipotentSubgroup d n k hk ≃
      {K : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d) // K.IsSymm} ×
        (Matrix (Fin k) (Fin (n - k)) (ZMod d) × Matrix (Fin k) (Fin (n - k)) (ZMod d)) where
  toFun U :=
    (⟨block₃₁ hk U.1.1.1 - (block₄₁ hk U.1.1.1)ᵀ * block₂₁ hk U.1.1.1, isSymm_unipotentK U⟩,
      (block₂₁ hk U.1.1.1, block₄₁ hk U.1.1.1))
  invFun p := ⟨symUnipotentElem hk p.1 * canonicalErrorElem hk p.2.1 p.2.2,
    mul_mem (symUnipotentSubgroup_le_unipotentSubgroup d n k hk ⟨p.1.1, p.1.2, rfl⟩)
      (canonicalErrorElem_mem_unipotentSubgroup hk p.2.1 p.2.2)⟩
  left_inv U := Subtype.ext (Subtype.ext (Subtype.ext (by
    have hU := (mem_unipotentSubgroup_iff U.1).mp U.2
    have hcond := blockConditions_of_symplectic_of_isTnk U.1.1.2 (isTnk_of_mem U.1)
    rcases logical_eq_one_blocks hU.2 with ⟨h22, h24, h42, h44⟩
    have h32 : block₃₂ hk U.1.1.1 = (block₄₁ hk U.1.1.1)ᵀ := by
      simpa [hU.1, h22, h42] using hcond.2.2.2.2.2.1
    have h34 : block₃₄ hk U.1.1.1 = -(block₂₁ hk U.1.1.1)ᵀ := by
      simpa [hU.1, h24, h44] using hcond.2.2.2.2.2.2
    apply reindex4x4_injective hk
    change reindex4x4 hk (symUnipotentMatrix hk _ * canonicalErrorMatrix hk _ _) =
      reindex4x4 hk U.1.1.1
    rw [reindex4x4_mul, reindex4x4_symUnipotentMatrix, reindex4x4_canonicalErrorMatrix,
      reindex4x4_eq_of_mem_unipotent U.2, h32, h34]
    simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add])))
  right_inv := fun ⟨⟨K, hK⟩, ⟨N, L⟩⟩ ↦ by
    have hprod : reindex4x4 hk (symUnipotentMatrix hk K * canonicalErrorMatrix hk N L) =
        Matrix.fromBlocks (Matrix.fromBlocks 1 0 N 1) (Matrix.fromBlocks 0 0 0 0)
          (Matrix.fromBlocks (K + Lᵀ * N) Lᵀ L 0) (Matrix.fromBlocks 1 (-Nᵀ) 0 1) := by
      rw [reindex4x4_mul, reindex4x4_symUnipotentMatrix, reindex4x4_canonicalErrorMatrix]
      simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    have hb : block₂₁ hk (symUnipotentMatrix hk K * canonicalErrorMatrix hk N L) = N ∧
        block₄₁ hk (symUnipotentMatrix hk K * canonicalErrorMatrix hk N L) = L ∧
        block₃₁ hk (symUnipotentMatrix hk K * canonicalErrorMatrix hk N L) = K + Lᵀ * N := by
      refine ⟨?_, ?_, ?_⟩ <;> ext <;>
        simp only [block₂₁_apply, block₄₁_apply, block₃₁_apply, hprod] <;> rfl
    refine Prod.ext (Subtype.ext ?_) (Prod.ext hb.1 hb.2.1)
    change block₃₁ hk (symUnipotentMatrix hk K * canonicalErrorMatrix hk N L) -
      (block₄₁ hk (symUnipotentMatrix hk K * canonicalErrorMatrix hk N L))ᵀ *
        block₂₁ hk (symUnipotentMatrix hk K * canonicalErrorMatrix hk N L) = K
    rw [hb.2.2, hb.2.1, hb.1, add_sub_cancel_right]

@[simp] theorem fst_coe_unipotentEquivProd (d n k : ℕ) (hk : k ≤ n)
    (U : unipotentSubgroup d n k hk) :
    ((unipotentEquivProd d n k hk U).1 : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d)) =
      block₃₁ hk U.1.1.1 - (block₄₁ hk U.1.1.1)ᵀ * block₂₁ hk U.1.1.1 := by rfl
@[simp] theorem snd_unipotentEquivProd (d n k : ℕ) (hk : k ≤ n)
    (U : unipotentSubgroup d n k hk) :
    (unipotentEquivProd d n k hk U).2 = (block₂₁ hk U.1.1.1, block₄₁ hk U.1.1.1) := by rfl
@[simp] theorem unipotentEquivProd_symm_apply (d n k : ℕ) (hk : k ≤ n)
    (K : {K : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d) // K.IsSymm})
    (N L : Matrix (Fin k) (Fin (n - k)) (ZMod d)) :
    ((unipotentEquivProd d n k hk).symm (K, (N, L)) : tnkSubgroup d n k hk) =
      symUnipotentElem hk K * canonicalErrorElem hk N L := by rfl

private theorem natCard_matrix_zmod {d m p : ℕ} (hd : d ≠ 0) :
    Nat.card (Matrix (Fin m) (Fin p) (ZMod d)) = d ^ (m * p) := by
  have : NeZero d := ⟨hd⟩
  rw [Nat.card_congr Matrix.of.symm, Nat.card_fun, Nat.card_fun]
  simp [Nat.card_eq_fintype_card, ← pow_mul, mul_comm]

/-- Exact order of `unipotentSubgroup d n k hk`. -/
theorem natCard_unipotentSubgroup {d n k : ℕ} (hd : d ≠ 0) (hk : k ≤ n) :
    Nat.card (unipotentSubgroup d n k hk) =
      d ^ ((n - k) * (n - k + 1) / 2) * d ^ (2 * k * (n - k)) := by
  have : NeZero d := ⟨hd⟩
  rw [Nat.card_congr (unipotentEquivProd d n k hk), Nat.card_prod, Nat.card_prod,
    Matrix.natCard_isSymm, Nat.card_zmod, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm (n - k + 1) (n - k), natCard_matrix_zmod hd, ← pow_add,
    show k * (n - k) + k * (n - k) = 2 * k * (n - k) by ring]

private theorem reindex4x4_four_factor_prod {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (K : Matrix (Fin (n - k)) (Fin (n - k)) R) (N L : Matrix (Fin k) (Fin (n - k)) R)
    (A : GL (Fin (n - k)) R) (S : Matrix.symplecticGroup (Fin k) R) :
    reindex4x4 hk (symUnipotentMatrix hk K * canonicalErrorMatrix hk N L *
        glCheckMatrix hk A * spLogicalMatrix hk S) = Matrix.fromBlocks
      (Matrix.fromBlocks (A⁻¹).1ᵀ 0 (N * (A⁻¹).1ᵀ) S.1.toBlocks₁₁)
      (Matrix.fromBlocks 0 0 0 S.1.toBlocks₁₂)
      (Matrix.fromBlocks ((K + Lᵀ * N) * (A⁻¹).1ᵀ)
        (Lᵀ * S.1.toBlocks₁₁ - Nᵀ * S.1.toBlocks₂₁) (L * (A⁻¹).1ᵀ) S.1.toBlocks₂₁)
      (Matrix.fromBlocks A.1 (Lᵀ * S.1.toBlocks₁₂ - Nᵀ * S.1.toBlocks₂₂) 0 S.1.toBlocks₂₂) := by
  simp only [reindex4x4_mul, reindex4x4_symUnipotentMatrix, reindex4x4_canonicalErrorMatrix,
    reindex4x4_glCheckMatrix, reindex4x4_spLogicalMatrix, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add,
    Matrix.fromBlocks_add, Matrix.neg_mul]
  congr 1 <;> congr 1 <;> simp [sub_eq_add_neg]

private theorem isSymm_tnkK {d n k : ℕ} {hk : k ≤ n} (M : tnkSubgroup d n k hk) :
    (block₃₁ hk M.1.1 * (block₃₃GL M).1ᵀ -
      (block₄₁ hk M.1.1 * (block₃₃GL M).1ᵀ)ᵀ * (block₂₁ hk M.1.1 * (block₃₃GL M).1ᵀ)).IsSymm := by
  have h31 := (blockConditions_of_symplectic_of_isTnk M.1.2 (isTnk_of_mem M)).2.2.2.2.1
  set K := block₃₁ hk M.1.1 * (block₃₃GL M).1ᵀ -
    (block₄₁ hk M.1.1 * (block₃₃GL M).1ᵀ)ᵀ * (block₂₁ hk M.1.1 * (block₃₃GL M).1ᵀ)
  have hK_eq : K - Kᵀ = (block₃₁ hk M.1.1 * (block₃₃ hk M.1.1)ᵀ -
      block₃₃ hk M.1.1 * (block₃₁ hk M.1.1)ᵀ) -
      block₃₃ hk M.1.1 * ((block₄₁ hk M.1.1)ᵀ * block₂₁ hk M.1.1 -
        (block₂₁ hk M.1.1)ᵀ * block₄₁ hk M.1.1) * (block₃₃ hk M.1.1)ᵀ := by
    dsimp only [K]; simp only [coe_block₃₃GL, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  exact (sub_eq_zero.mp (by rw [hK_eq, h31, sub_self])).symm

/-- Unique 4-factor decomposition equivalence for `tnkSubgroup d n k hk`:
`M = symUnipotentMatrix K * canonicalErrorMatrix N L * glCheckMatrix A * spLogicalMatrix S`. -/
def tnkEquivProd (d n k : ℕ) (hk : k ≤ n) :
    tnkSubgroup d n k hk ≃
      {K : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d) // K.IsSymm} ×
        (Matrix (Fin k) (Fin (n - k)) (ZMod d) × Matrix (Fin k) (Fin (n - k)) (ZMod d)) ×
        GL (Fin (n - k)) (ZMod d) × Matrix.symplecticGroup (Fin k) (ZMod d) where
  toFun M :=
    let A := block₃₃GL M
    let N := block₂₁ hk M.1.1 * A.1ᵀ; let L := block₄₁ hk M.1.1 * A.1ᵀ
    (⟨block₃₁ hk M.1.1 * A.1ᵀ - Lᵀ * N, isSymm_tnkK M⟩, (N, L), A, logicalSubmatrixHom d n k hk M)
  invFun p := symUnipotentElem hk p.1 * canonicalErrorElem hk p.2.1.1 p.2.1.2 *
    glCheckElem hk p.2.2.1 * spLogicalElem hk p.2.2.2
  left_inv M := Subtype.ext (Subtype.ext (by
    apply reindex4x4_injective hk
    change reindex4x4 hk (symUnipotentMatrix hk _ * canonicalErrorMatrix hk _ _ *
        glCheckMatrix hk _ * spLogicalMatrix hk _) = reindex4x4 hk M.1.1
    rw [reindex4x4_four_factor_prod]
    obtain ⟨h13, h23, h43⟩ := (isTnkMatrix_iff hk M.1.1).mp (isTnk_of_mem M)
    have hcond := blockConditions_of_symplectic_of_isTnk M.1.2 (isTnk_of_mem M)
    have hAAT : (block₃₃ hk M.1.1)ᵀ * block₁₁ hk M.1.1 = 1 := mul_eq_one_comm.mp hcond.1
    have hsub (X Y : Matrix (Fin k) (Fin k) (ZMod d)) :
        (block₄₁ hk M.1.1 * (block₃₃ hk M.1.1)ᵀ)ᵀ * X -
          (block₂₁ hk M.1.1 * (block₃₃ hk M.1.1)ᵀ)ᵀ * Y =
        block₃₃ hk M.1.1 * ((block₄₁ hk M.1.1)ᵀ * X - (block₂₁ hk M.1.1)ᵀ * Y) := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        Matrix.mul_sub]
    rw [reindex4x4_eq_fromBlocks hk M.1.1, h13, h23, h43, hcond.2.1, hcond.2.2.1]
    simp only [coe_block₃₃GL, logicalSubmatrixHom_apply, logicalSubmatrix_def,
      Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂, val_inv_block₃₃GL,
      Matrix.transpose_transpose, Matrix.mul_assoc, hAAT, Matrix.mul_one, sub_add_cancel, hsub,
      hcond.2.2.2.2.2.1.symm, hcond.2.2.2.2.2.2.symm]))
  right_inv := fun ⟨⟨K, hK⟩, ⟨N, L⟩, A, S⟩ ↦ by
    let P : tnkSubgroup d n k hk := symUnipotentElem hk ⟨K, hK⟩ *
      canonicalErrorElem hk N L * glCheckElem hk A * spLogicalElem hk S
    have hP : reindex4x4 hk P.1.1 = _ := reindex4x4_four_factor_prod hk K N L A S
    have hb : block₃₃ hk P.1.1 = A.1 ∧ block₂₁ hk P.1.1 = N * (A⁻¹).1ᵀ ∧
        block₄₁ hk P.1.1 = L * (A⁻¹).1ᵀ ∧ block₃₁ hk P.1.1 = (K + Lᵀ * N) * (A⁻¹).1ᵀ := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;>
        simp only [block₃₃_apply, block₂₁_apply, block₄₁_apply, block₃₁_apply, hP] <;> rfl
    have hLog : logicalSubmatrix hk P.1.1 = S.1 := by
      rw [logicalSubmatrix_def, ← Matrix.fromBlocks_toBlocks S.1]
      congr 1 <;> ext <;> simp only [block₂₂_apply, block₂₄_apply, block₄₂_apply,
        block₄₄_apply, hP] <;> rfl
    have hAT : (A⁻¹).1ᵀ * A.1ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel]; simp
    have hN : block₂₁ hk P.1.1 * (block₃₃ hk P.1.1)ᵀ = N := by
      rw [hb.2.1, hb.1, Matrix.mul_assoc, hAT, Matrix.mul_one]
    have hL : block₄₁ hk P.1.1 * (block₃₃ hk P.1.1)ᵀ = L := by
      rw [hb.2.2.1, hb.1, Matrix.mul_assoc, hAT, Matrix.mul_one]
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Prod.ext hN hL)
      (Prod.ext (Units.ext hb.1) (Subtype.ext hLog)))
    change block₃₁ hk P.1.1 * (block₃₃ hk P.1.1)ᵀ -
      (block₄₁ hk P.1.1 * (block₃₃ hk P.1.1)ᵀ)ᵀ * (block₂₁ hk P.1.1 * (block₃₃ hk P.1.1)ᵀ) = K
    rw [hN, hL, hb.2.2.2, hb.1, Matrix.mul_assoc, hAT, Matrix.mul_one, add_sub_cancel_right]

@[simp] theorem fst_coe_tnkEquivProd (d n k : ℕ) (hk : k ≤ n) (M : tnkSubgroup d n k hk) :
    ((tnkEquivProd d n k hk M).1 : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d)) =
      block₃₁ hk M.1.1 * (block₃₃GL M).1ᵀ -
        (block₄₁ hk M.1.1 * (block₃₃GL M).1ᵀ)ᵀ * (block₂₁ hk M.1.1 * (block₃₃GL M).1ᵀ) := by rfl
@[simp] theorem snd_tnkEquivProd (d n k : ℕ) (hk : k ≤ n) (M : tnkSubgroup d n k hk) :
    (tnkEquivProd d n k hk M).2 =
      ((block₂₁ hk M.1.1 * (block₃₃GL M).1ᵀ, block₄₁ hk M.1.1 * (block₃₃GL M).1ᵀ),
        block₃₃GL M, logicalSubmatrixHom d n k hk M) := by rfl
@[simp] theorem tnkEquivProd_symm_apply (d n k : ℕ) (hk : k ≤ n)
    (K : {K : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d) // K.IsSymm})
    (N L : Matrix (Fin k) (Fin (n - k)) (ZMod d))
    (A : GL (Fin (n - k)) (ZMod d)) (S : Matrix.symplecticGroup (Fin k) (ZMod d)) :
    (tnkEquivProd d n k hk).symm (K, (N, L), A, S) =
      symUnipotentElem hk K * canonicalErrorElem hk N L *
        glCheckElem hk A * spLogicalElem hk S := by rfl

/-- Uniqueness of the 4-factor decomposition `eq:cor_decomposition_uniqueness`: every
`M ∈ tnkSubgroup d n k hk` decomposes uniquely as `M_T(K) * M_E^{can}(N, L) * M_S(A) * M_L(S)`. -/
theorem tnk_decomposition_unique {d n k : ℕ} (hk : k ≤ n) (M : tnkSubgroup d n k hk) :
    ∃! p : {K : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d) // K.IsSymm} ×
        (Matrix (Fin k) (Fin (n - k)) (ZMod d) × Matrix (Fin k) (Fin (n - k)) (ZMod d)) ×
        GL (Fin (n - k)) (ZMod d) × Matrix.symplecticGroup (Fin k) (ZMod d),
      M.1.1 = symUnipotentMatrix hk p.1.1 * canonicalErrorMatrix hk p.2.1.1 p.2.1.2 *
        glCheckMatrix hk p.2.2.1 * spLogicalMatrix hk p.2.2.2 := by
  refine ⟨tnkEquivProd d n k hk M, ?_, fun p hp ↦ ?_⟩
  · exact congrArg (fun x : tnkSubgroup d n k hk ↦ x.1.1)
      ((tnkEquivProd d n k hk).symm_apply_apply M).symm
  · rw [show M = (tnkEquivProd d n k hk).symm p from Subtype.ext (Subtype.ext hp),
      Equiv.apply_symm_apply]

/-! #### `k = 0` Specialization (`rem:kis0_decomposition`) -/

@[simp] theorem canonicalErrorMatrix_zero {n : ℕ} {R : Type*} [CommRing R] (hk : 0 ≤ n)
    (N L : Matrix (Fin 0) (Fin (n - 0)) R) : canonicalErrorMatrix hk N L = 1 := by
  rw [show N = 0 from by ext i; exact Fin.elim0 i, show L = 0 from by ext i; exact Fin.elim0 i,
    canonicalErrorMatrix_zero_zero]
@[simp] theorem spLogicalMatrix_zero {n : ℕ} {R : Type*} [CommRing R] (hk : 0 ≤ n)
    (S : Matrix.symplecticGroup (Fin 0) R) : spLogicalMatrix hk S = 1 := by
  rw [show S = 1 from Subtype.ext (by ext (i | i) <;> exact Fin.elim0 i), spLogicalMatrix_one]
theorem spLogicalSubgroup_zero {d n : ℕ} (hk : 0 ≤ n) : spLogicalSubgroup d n 0 hk = ⊥ := by
  rw [eq_bot_iff]; rintro M ⟨S, hS⟩; rw [Subgroup.mem_bot]
  exact Subtype.ext (Subtype.ext (by simpa [spLogicalMatrix_zero] using hS))
theorem unipotentSubgroup_zero {d n : ℕ} (hk : 0 ≤ n) :
    unipotentSubgroup d n 0 hk = symUnipotentSubgroup d n 0 hk := by
  refine le_antisymm (fun M hM ↦ (mem_ker_unipotentKernelHom_iff ⟨M, hM⟩).mp ?_)
    (symUnipotentSubgroup_le_unipotentSubgroup d n 0 hk)
  rw [MonoidHom.mem_ker, unipotentKernelHom_apply, ← ofAdd_zero,
    Multiplicative.ofAdd.injective.eq_iff]
  ext1 <;> ext i <;> exact Fin.elim0 i
theorem tnk_decomposition_zero {d n : ℕ} (hk : 0 ≤ n) (M : tnkSubgroup d n 0 hk) :
    ∃! p : {K : Matrix (Fin (n - 0)) (Fin (n - 0)) (ZMod d) // K.IsSymm} ×
        GL (Fin (n - 0)) (ZMod d),
      M.1.1 = symUnipotentMatrix hk p.1.1 * glCheckMatrix hk p.2 := by
  obtain ⟨⟨K, ⟨N, L⟩, A, S⟩, hM, huniq⟩ := tnk_decomposition_unique hk M
  refine ⟨(K, A), by simpa using hM, fun ⟨K', A'⟩ h' ↦ ?_⟩
  rcases huniq (K', (0, 0), A', 1) (by simpa using h') with ⟨rfl, _, rfl, _⟩; rfl

/-! #### Exact Order of `tnkSubgroup d n k hk` -/

theorem finite_tnkSubgroup {d n k : ℕ} (hd : d ≠ 0) (hk : k ≤ n) :
    Finite (tnkSubgroup d n k hk) := by
  have : NeZero d := ⟨hd⟩; exact Finite.of_equiv _ (tnkEquivProd d n k hk).symm

/-- Exact cardinality of `tnkSubgroup d n k hk` for `d ≠ 0` and `k ≤ n`. -/
theorem natCard_tnkSubgroup {d n k : ℕ} (hd : d ≠ 0) (hk : k ≤ n) :
    Nat.card (tnkSubgroup d n k hk) =
      d ^ ((n - k) * (n - k + 1) / 2) * d ^ (2 * k * (n - k)) *
        Nat.card (GL (Fin (n - k)) (ZMod d)) *
        Nat.card (Matrix.symplecticGroup (Fin k) (ZMod d)) := by
  have : NeZero d := ⟨hd⟩
  rw [Nat.card_congr (tnkEquivProd d n k hk), Nat.card_prod, Nat.card_prod, Nat.card_prod,
    Nat.card_prod, Matrix.natCard_isSymm, Nat.card_zmod, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm (n - k + 1) (n - k), natCard_matrix_zmod hd, ← pow_add,
    show k * (n - k) + k * (n - k) = 2 * k * (n - k) by ring, ← mul_assoc, ← mul_assoc]
theorem natCard_tnkSubgroup_pos {d n k : ℕ} (hd : d ≠ 0) (hk : k ≤ n) :
    0 < Nat.card (tnkSubgroup d n k hk) :=
  have : Finite (tnkSubgroup d n k hk) := finite_tnkSubgroup hd hk; Nat.card_pos

end Decomposition

/-! ### Part 4: Appendix D (`app:sec:significance`, `thm:E`) -/

section AppendixDSignificance

section ColumnBlockLaws
variable {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
  (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)

theorem errorColsBlock_mul_glCheckMatrix (A : GL (Fin (n - k)) R) :
    errorColsBlock hk (M * glCheckMatrix hk A) = errorColsBlock hk M * (A⁻¹).1ᵀ := by
  rw [errorColsBlock_mul]; ext i j; simp [-reindex4x4_apply, Matrix.mul_apply]
theorem logicalXColsBlock_mul_glCheckMatrix (A : GL (Fin (n - k)) R) :
    logicalXColsBlock hk (M * glCheckMatrix hk A) = logicalXColsBlock hk M := by
  rw [logicalXColsBlock_mul]; ext; simp [-reindex4x4_apply, Matrix.mul_apply, Matrix.one_apply]
theorem checkColsBlock_mul_glCheckMatrix (A : GL (Fin (n - k)) R) :
    checkColsBlock hk (M * glCheckMatrix hk A) = checkColsBlock hk M * A.1 := by
  rw [checkColsBlock_mul]; ext i j; simp [-reindex4x4_apply, Matrix.mul_apply]
theorem logicalZColsBlock_mul_glCheckMatrix (A : GL (Fin (n - k)) R) :
    logicalZColsBlock hk (M * glCheckMatrix hk A) = logicalZColsBlock hk M := by
  rw [logicalZColsBlock_mul]; ext; simp [-reindex4x4_apply, Matrix.mul_apply, Matrix.one_apply]
theorem errorColsBlock_mul_spLogicalMatrix (S : Matrix.symplecticGroup (Fin k) R) :
    errorColsBlock hk (M * spLogicalMatrix hk S) = errorColsBlock hk M := by
  rw [errorColsBlock_mul]; ext; simp [-reindex4x4_apply, Matrix.mul_apply, Matrix.one_apply]
theorem logicalXColsBlock_mul_spLogicalMatrix (S : Matrix.symplecticGroup (Fin k) R) :
    logicalXColsBlock hk (M * spLogicalMatrix hk S) =
      logicalXColsBlock hk M * S.1.toBlocks₁₁ + logicalZColsBlock hk M * S.1.toBlocks₂₁ := by
  rw [logicalXColsBlock_mul]; ext i j; simp [-reindex4x4_apply, Matrix.mul_apply]
theorem checkColsBlock_mul_spLogicalMatrix (S : Matrix.symplecticGroup (Fin k) R) :
    checkColsBlock hk (M * spLogicalMatrix hk S) = checkColsBlock hk M := by
  rw [checkColsBlock_mul]; ext; simp [-reindex4x4_apply, Matrix.mul_apply, Matrix.one_apply]
theorem logicalZColsBlock_mul_spLogicalMatrix (S : Matrix.symplecticGroup (Fin k) R) :
    logicalZColsBlock hk (M * spLogicalMatrix hk S) =
      logicalXColsBlock hk M * S.1.toBlocks₁₂ + logicalZColsBlock hk M * S.1.toBlocks₂₂ := by
  rw [logicalZColsBlock_mul]; ext i j; simp [-reindex4x4_apply, Matrix.mul_apply]
theorem errorColsBlock_mul_symUnipotentMatrix (K : Matrix (Fin (n - k)) (Fin (n - k)) R) :
    errorColsBlock hk (M * symUnipotentMatrix hk K) =
      errorColsBlock hk M + checkColsBlock hk M * K := by
  rw [errorColsBlock_mul]; ext; simp [-reindex4x4_apply, Matrix.mul_apply, Matrix.one_apply]
theorem logicalXColsBlock_mul_symUnipotentMatrix (K : Matrix (Fin (n - k)) (Fin (n - k)) R) :
    logicalXColsBlock hk (M * symUnipotentMatrix hk K) = logicalXColsBlock hk M := by
  rw [logicalXColsBlock_mul]; ext; simp [-reindex4x4_apply, Matrix.mul_apply, Matrix.one_apply]
theorem checkColsBlock_mul_symUnipotentMatrix (K : Matrix (Fin (n - k)) (Fin (n - k)) R) :
    checkColsBlock hk (M * symUnipotentMatrix hk K) = checkColsBlock hk M := by
  rw [checkColsBlock_mul]; ext; simp [-reindex4x4_apply, Matrix.mul_apply, Matrix.one_apply]
theorem logicalZColsBlock_mul_symUnipotentMatrix (K : Matrix (Fin (n - k)) (Fin (n - k)) R) :
    logicalZColsBlock hk (M * symUnipotentMatrix hk K) = logicalZColsBlock hk M := by
  rw [logicalZColsBlock_mul]; ext; simp [-reindex4x4_apply, Matrix.mul_apply, Matrix.one_apply]
theorem errorColsBlock_mul_canonicalErrorMatrix (N L : Matrix (Fin k) (Fin (n - k)) R) :
    errorColsBlock hk (M * canonicalErrorMatrix hk N L) =
      errorColsBlock hk M + logicalXColsBlock hk M * N +
        logicalZColsBlock hk M * L + checkColsBlock hk M * (Lᵀ * N) := by
  rw [errorColsBlock_mul]; ext; simp [-reindex4x4_apply, Matrix.mul_apply, Matrix.one_apply]; abel
theorem logicalXColsBlock_mul_canonicalErrorMatrix (N L : Matrix (Fin k) (Fin (n - k)) R) :
    logicalXColsBlock hk (M * canonicalErrorMatrix hk N L) =
      logicalXColsBlock hk M + checkColsBlock hk M * Lᵀ := by
  rw [logicalXColsBlock_mul]; ext; simp [-reindex4x4_apply, Matrix.mul_apply, Matrix.one_apply]
theorem checkColsBlock_mul_canonicalErrorMatrix (N L : Matrix (Fin k) (Fin (n - k)) R) :
    checkColsBlock hk (M * canonicalErrorMatrix hk N L) = checkColsBlock hk M := by
  rw [checkColsBlock_mul]; ext i j; simp [-reindex4x4_apply, Matrix.mul_apply]
theorem logicalZColsBlock_mul_canonicalErrorMatrix (N L : Matrix (Fin k) (Fin (n - k)) R) :
    logicalZColsBlock hk (M * canonicalErrorMatrix hk N L) =
      logicalZColsBlock hk M - checkColsBlock hk M * Nᵀ := by
  rw [logicalZColsBlock_mul]; ext i j
  simp [-reindex4x4_apply, Matrix.mul_apply, Matrix.one_apply, sub_eq_add_neg, add_comm]
end ColumnBlockLaws

/-- Witness showing the missing `H * (Lᵀ * N)` term in Eq. (1109) for all `d ≥ 2`, `1 ≤ k`, and
`1 ≤ n - k`. -/
theorem eq1109_missing_HK_term {d n k : ℕ} (hd : 2 ≤ d) (hk : k ≤ n) (hk1 : 1 ≤ k)
    (hnk : 1 ≤ n - k) :
    ∃ (M : tnkSubgroup d n k hk) (N L : Matrix (Fin k) (Fin (n - k)) (ZMod d)),
      errorColsBlock hk (M.1.1 * canonicalErrorMatrix hk N L) =
        errorColsBlock hk M.1.1 + logicalXColsBlock hk M.1.1 * N +
          logicalZColsBlock hk M.1.1 * L + checkColsBlock hk M.1.1 * (Lᵀ * N) ∧
      errorColsBlock hk (M.1.1 * canonicalErrorMatrix hk N L) ≠
        errorColsBlock hk M.1.1 + logicalXColsBlock hk M.1.1 * N +
          logicalZColsBlock hk M.1.1 * L := by
  let S : Matrix (Fin k) (Fin (n - k)) (ZMod d) := Matrix.single ⟨0, hk1⟩ ⟨0, hnk⟩ 1
  let M0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod d) := 1
  refine ⟨1, S, S, errorColsBlock_mul_canonicalErrorMatrix hk 1 S S, fun h ↦ ?_⟩
  have he := congrArg (fun E ↦ E (sympBlockEquiv hk (Sum.inr (Sum.inl ⟨0, hnk⟩))) ⟨0, hnk⟩) h
  have : Fact (1 < d) := ⟨hd⟩
  have hLHS : (checkColsBlock hk M0 * (Sᵀ * S))
      (sympBlockEquiv hk (Sum.inr (Sum.inl ⟨0, hnk⟩))) ⟨0, hnk⟩ = (1 : ZMod d) := by
    rw [Matrix.mul_apply]
    simp [checkColsBlock_apply, M0, Matrix.one_apply, Matrix.mul_apply, S,
      Matrix.single_apply, eq_comm]
  have hM1 : (1 : tnkSubgroup d n k hk).1.1 = M0 := rfl
  rw [hM1, errorColsBlock_mul_canonicalErrorMatrix, Matrix.add_apply, hLHS] at he
  exact absurd (add_eq_left.mp he) one_ne_zero

/-- The `ZMod d`-submodule spanned by the columns of `checkColsBlock hk M`. -/
def checkColSpan {d n k : ℕ} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod d)) :
    Submodule (ZMod d) ((Fin n ⊕ Fin n) → ZMod d) :=
  Submodule.span (ZMod d) (Set.range fun j i ↦ checkColsBlock hk M i j)

theorem checkColSpan_def {d n k : ℕ} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod d)) : checkColSpan hk M =
      Submodule.span (ZMod d) (Set.range fun j i ↦ checkColsBlock hk M i j) := by rfl
theorem mem_checkColSpan_iff {d n k : ℕ} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod d)) (v : (Fin n ⊕ Fin n) → ZMod d) :
    v ∈ checkColSpan hk M ↔ ∃ c : Fin (n - k) → ZMod d, checkColsBlock hk M *ᵥ c = v := by
  rw [checkColSpan_def, Submodule.mem_span_range_iff_exists_fun]
  exact exists_congr fun c ↦ by
    rw [show (∑ j, c j • fun i ↦ checkColsBlock hk M i j) = checkColsBlock hk M *ᵥ c from by
      ext i; simp [Matrix.mulVec, dotProduct, mul_comm]]
theorem checkColSpan_mul_glCheckMatrix {d n k : ℕ} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod d)) (A : GL (Fin (n - k)) (ZMod d)) :
    checkColSpan hk (M * glCheckMatrix hk A) = checkColSpan hk M := by
  ext v; simp only [mem_checkColSpan_iff, checkColsBlock_mul_glCheckMatrix]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨A.1 *ᵥ c, by rwa [Matrix.mulVec_mulVec]⟩, fun ⟨c, hc⟩ ↦
    ⟨(A⁻¹).1 *ᵥ c, by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.mul_one, hc]⟩⟩
@[simp] theorem checkColSpan_mul_spLogicalMatrix {d n k : ℕ} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod d))
    (S : Matrix.symplecticGroup (Fin k) (ZMod d)) :
    checkColSpan hk (M * spLogicalMatrix hk S) = checkColSpan hk M := by
  rw [checkColSpan_def, checkColsBlock_mul_spLogicalMatrix, ← checkColSpan_def]
@[simp] theorem checkColSpan_mul_symUnipotentMatrix {d n k : ℕ} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod d))
    (K : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d)) :
    checkColSpan hk (M * symUnipotentMatrix hk K) = checkColSpan hk M := by
  rw [checkColSpan_def, checkColsBlock_mul_symUnipotentMatrix, ← checkColSpan_def]
@[simp] theorem checkColSpan_mul_canonicalErrorMatrix {d n k : ℕ} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod d))
    (N L : Matrix (Fin k) (Fin (n - k)) (ZMod d)) :
    checkColSpan hk (M * canonicalErrorMatrix hk N L) = checkColSpan hk M := by
  rw [checkColSpan_def, checkColsBlock_mul_canonicalErrorMatrix, ← checkColSpan_def]

/-- The `j`-th column vector of `errorColsBlock hk M`. -/
def errorCol {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (j : Fin (n - k)) : (Fin n ⊕ Fin n) → R :=
  fun i ↦ errorColsBlock hk M i j

theorem errorCol_def {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    errorCol hk M = fun j i ↦ errorColsBlock hk M i j := by rfl
@[simp] theorem errorCol_apply {n k : ℕ} {R : Type*} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (j : Fin (n - k)) (i : Fin n ⊕ Fin n) :
    errorCol hk M j i = errorColsBlock hk M i j := by rfl

private theorem checkMul_col_mem {d n k : ℕ} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod d))
    (X : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d)) (j : Fin (n - k)) :
    (fun i ↦ (checkColsBlock hk M * X) i j) ∈ checkColSpan hk M :=
  (mem_checkColSpan_iff hk M _).mpr ⟨fun r ↦ X r j, by
    ext i; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]⟩

/-- Theorem `thm:E` (stabilizer invariance): right-multiplying `M` by `symUnipotentMatrix hk K`
shifts each error column by an element of `checkColSpan hk M`. -/
theorem thmE_symUnipotent_errorCoset {d n k : ℕ} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod d))
    (K : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d)) (j : Fin (n - k)) :
    errorCol hk (M * symUnipotentMatrix hk K) j - errorCol hk M j ∈ checkColSpan hk M := by
  convert checkMul_col_mem hk M K j using 1; ext i
  rw [Pi.sub_apply, errorCol_apply, errorCol_apply, errorColsBlock_mul_symUnipotentMatrix,
    Matrix.add_apply, add_sub_cancel_left]

/-- Theorem `thm:E` (`gOp` form for `M_T`): right-multiplying `M` by `symUnipotentMatrix hk K`
multiplies each error operator `gOp d n (errorCol hk M j)` by a stabilizer operator `gOp d n s`
(`s ∈ checkColSpan hk M`) up to a nonzero phase scalar. -/
theorem thmE_symUnipotent_gOp {d n k : ℕ} [NeZero d] (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod d))
    (K : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d)) (j : Fin (n - k)) :
    ∃ s ∈ checkColSpan hk M, ∃ c : ℂ, c ≠ 0 ∧
      gOp d n (errorCol hk (M * symUnipotentMatrix hk K) j) =
        c • (gOp d n (errorCol hk M j) * gOp d n s) := by
  let s := errorCol hk (M * symUnipotentMatrix hk K) j - errorCol hk M j
  have hω : WeylHeisenberg.rootOfUnity (errorCol hk M j ⬝ᵥ (phaseUpperMat n (ZMod d) *ᵥ s)) ≠ 0 :=
    by rw [WeylHeisenberg.rootOfUnity_def]; exact Complex.exp_ne_zero _
  refine ⟨s, thmE_symUnipotent_errorCoset hk M K j, _, inv_ne_zero hω, ?_⟩
  rw [gOp_mul, smul_smul, inv_mul_cancel₀ hω, one_smul,
    show errorCol hk M j + s = errorCol hk (M * symUnipotentMatrix hk K) j by dsimp [s]; abel]

/-- Theorem `thm:E` (error-coset shift): right-multiplying `M` by `canonicalErrorMatrix hk N L`
shifts each error column by `col_j (L_X * N + L_Z * L)` modulo `checkColSpan hk M`. -/
theorem thmE_canonicalError_errorCoset {d n k : ℕ} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod d))
    (N L : Matrix (Fin k) (Fin (n - k)) (ZMod d)) (j : Fin (n - k)) :
    errorCol hk (M * canonicalErrorMatrix hk N L) j - (errorCol hk M j +
        fun i ↦ (logicalXColsBlock hk M * N + logicalZColsBlock hk M * L) i j) ∈
      checkColSpan hk M := by
  convert checkMul_col_mem hk M (Lᵀ * N) j using 1; ext i
  rw [Pi.sub_apply, Pi.add_apply, errorCol_apply, errorCol_apply,
    errorColsBlock_mul_canonicalErrorMatrix]
  simp only [Matrix.add_apply]; ring

/-- Theorem `thm:E` (`gOp` form for `M_E^{can}`): right-multiplying `M` by
`canonicalErrorMatrix hk N L` multiplies each error operator `gOp d n (errorCol hk M j)` by the
logical Pauli `gOp d n h_j` (`h_j = col_j (L_X * N + L_Z * L)`) and a stabilizer `gOp d n s`
(`s ∈ checkColSpan hk M`) up to a nonzero phase scalar. -/
theorem thmE_canonicalError_gOp {d n k : ℕ} [NeZero d] (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod d))
    (N L : Matrix (Fin k) (Fin (n - k)) (ZMod d)) (j : Fin (n - k)) :
    ∃ s ∈ checkColSpan hk M, ∃ c : ℂ, c ≠ 0 ∧
      gOp d n (errorCol hk (M * canonicalErrorMatrix hk N L) j) =
        c • (gOp d n (errorCol hk M j) *
          gOp d n (fun i ↦ (logicalXColsBlock hk M * N + logicalZColsBlock hk M * L) i j) *
          gOp d n s) := by
  let h : (Fin n ⊕ Fin n) → ZMod d :=
    fun i ↦ (logicalXColsBlock hk M * N + logicalZColsBlock hk M * L) i j
  let s := errorCol hk (M * canonicalErrorMatrix hk N L) j - (errorCol hk M j + h)
  have hexp : ∀ r : ZMod d, WeylHeisenberg.rootOfUnity r ≠ 0 := fun r ↦ by
    rw [WeylHeisenberg.rootOfUnity_def]; exact Complex.exp_ne_zero _
  have hω := mul_ne_zero (hexp (errorCol hk M j ⬝ᵥ (phaseUpperMat n (ZMod d) *ᵥ h)))
    (hexp ((errorCol hk M j + h) ⬝ᵥ (phaseUpperMat n (ZMod d) *ᵥ s)))
  refine ⟨s, thmE_canonicalError_errorCoset hk M N L j, _, inv_ne_zero hω, ?_⟩
  change _ = _ • (gOp d n (errorCol hk M j) * gOp d n h * gOp d n s)
  rw [gOp_mul, smul_mul_assoc, gOp_mul, smul_smul, smul_smul, mul_assoc (_⁻¹), inv_mul_cancel₀ hω,
    one_smul, show errorCol hk M j + h + s = errorCol hk (M * canonicalErrorMatrix hk N L) j by
      dsimp only [s]; abel]

/-- Theorem `thm:E` combined coset invariance: further right-multiplying
`M * canonicalErrorMatrix hk N L` by `symUnipotentMatrix hk K` leaves the error coset modulo
`checkColSpan hk M` invariant. -/
theorem thmE_canonicalError_symUnipotent_invariant {d n k : ℕ} (hk : k ≤ n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod d))
    (N L : Matrix (Fin k) (Fin (n - k)) (ZMod d))
    (K : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod d)) (j : Fin (n - k)) :
    errorCol hk (M * canonicalErrorMatrix hk N L * symUnipotentMatrix hk K) j -
        errorCol hk (M * canonicalErrorMatrix hk N L) j ∈ checkColSpan hk M := by
  rw [← checkColSpan_mul_canonicalErrorMatrix hk M N L]
  exact thmE_symUnipotent_errorCoset hk (M * canonicalErrorMatrix hk N L) K j

end AppendixDSignificance

end Papers.arxiv_2209_01449
