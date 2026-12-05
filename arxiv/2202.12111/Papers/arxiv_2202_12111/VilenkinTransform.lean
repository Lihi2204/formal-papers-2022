module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paskal Piperkov, Iliya Bouyukliev, Stefka
   Bouyuklieva, "An Algorithm for Computing the Covering Radius of a Linear Code Based on
   Vilenkin-Chrestenson Transform", arXiv:2202.12111 (v1), https://arxiv.org/abs/2202.12111.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Vilenkin-Chrestenson Matrix and Transform

This module formalizes the Vilenkin-Chrestenson kernel, recursive Vilenkin-Chrestenson
matrices, the Vilenkin-Chrestenson transform, the lexicographical truth-table identity, the
character-orthogonality lemma, and the double-transform power formula in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2202_12111.zmodFinEquiv`, `Papers.arxiv_2202_12111.lexIndex`:
  Value-preserving equivalence `ZMod q ≃ Fin q` and lexicographical enumeration
  `(Fin s → ZMod q) ≃ Fin (q ^ s)`.
* `Papers.arxiv_2202_12111.vilenkinKernel`: The Vilenkin-Chrestenson kernel
  `v_ω(x) = ξ^(ω · x)` on `Fin s → ZMod q`, together with `vilenkinKernel_eq_zmodChar`,
  symmetry, additivity, scalar homogeneity, and concatenation identities.
* `Papers.arxiv_2202_12111.vilenkinBaseMatrix`, `Papers.arxiv_2202_12111.vilenkinMatrixRec`:
  The base matrix `V_1` and recursive Kronecker-product matrices `V_s`, together with
  `vilenkinMatrixRec_lexIndex`, `vilenkinMatrixRec_transpose`, and `vilenkinMatrixRec_one`.
* `Papers.arxiv_2202_12111.vilenkinTransform`, `Papers.arxiv_2202_12111.truthTable`:
  The Vilenkin-Chrestenson transform, linearity lemmas, and the matrix-vector identity
  `truthTable_vilenkinTransform`.
* `Papers.arxiv_2202_12111.sum_vilenkinKernel_eq`,
  `Papers.arxiv_2202_12111.vilenkinTransform_vilenkinTransform_pow`:
  Orthogonality of Vilenkin-Chrestenson characters for primitive roots of unity and the
  double-transform power identity.

## Source correspondence

* Section 2.2 (Vilenkin-Chrestenson transform): `vilenkinBaseMatrix`, `vilenkinMatrixRec`,
  `vilenkinKernel`, elementary kernel identities, `vilenkinTransform`, `truthTable`, and
  `truthTable_vilenkinTransform`.
* Section 4 (Covering radius of a linear code over a prime field): `sum_vilenkinKernel_base`,
  `sum_vilenkinKernel_succ`, `sum_vilenkinKernel_eq` (the orthogonality lemma, generalized from
  prime `q` to any positive modulus `[NeZero q]`), and `vilenkinTransform_vilenkinTransform_pow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_12111

open scoped Kronecker Matrix

/-! ### 1. Coordinate and Lexicographical Index Equivalences -/

/-- Canonical equivalence between `ZMod q` and `Fin q` preserving `.val`. -/
def zmodFinEquiv (q : ℕ) [NeZero q] : ZMod q ≃ Fin q where
  toFun a := ⟨a.val, ZMod.val_lt a⟩
  invFun i := (i : ZMod q)
  left_inv a := by simp
  right_inv i := by ext; simp [ZMod.val_natCast_of_lt i.isLt]

/-- `zmodFinEquiv` preserves the canonical representative in `ℕ`. -/
@[simp, grind =]
theorem zmodFinEquiv_val (q : ℕ) [NeZero q] (a : ZMod q) :
    (zmodFinEquiv q a).val = a.val :=
  rfl

/-- The inverse of `zmodFinEquiv` casts `Fin q` naturally into `ZMod q`. -/
@[simp]
theorem zmodFinEquiv_symm_apply (q : ℕ) [NeZero q] (i : Fin q) :
    (zmodFinEquiv q).symm i = (i : ZMod q) :=
  rfl

/-- The inverse of `zmodFinEquiv` preserves `.val`. -/
@[grind =]
theorem zmodFinEquiv_symm_val (q : ℕ) [NeZero q] (i : Fin q) :
    ((zmodFinEquiv q).symm i).val = i.val :=
  ZMod.val_natCast_of_lt i.isLt

/-- Lexicographical enumeration `(Fin s → ZMod q) ≃ Fin (q ^ s)` defined recursively by
splitting `(ω 0, Fin.tail ω)` via `finProdFinEquiv`. -/
def lexIndex {q : ℕ} [NeZero q] : (s : ℕ) → (Fin s → ZMod q) ≃ Fin (q ^ s)
  | 0 =>
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ Fin.elim0
      left_inv := fun _ ↦ funext fun i ↦ i.elim0
      right_inv := fun _ ↦ (finCongr (pow_zero q)).injective (Subsingleton.elim _ _) }
  | s + 1 =>
    (Fin.consEquiv fun _ : Fin (s + 1) ↦ ZMod q).symm.trans
      ((Equiv.prodCongr (zmodFinEquiv q) (lexIndex s)).trans
        (finProdFinEquiv.trans (finCongr (pow_succ' q s).symm)))

/-- In dimension `0`, `lexIndex 0` maps the unique vector to `0`. -/
theorem lexIndex_zero {q : ℕ} [NeZero q] (ω : Fin 0 → ZMod q) : lexIndex 0 ω = 0 :=
  rfl

/-- Recursive unfolding of `lexIndex` at `s + 1`. -/
theorem lexIndex_succ {q : ℕ} [NeZero q] (s : ℕ) (ω : Fin (s + 1) → ZMod q) :
    lexIndex (s + 1) ω =
      (finProdFinEquiv.trans (finCongr (pow_succ' q s).symm))
        (zmodFinEquiv q (ω 0), lexIndex s (Fin.tail ω)) :=
  rfl

/-- `lexIndex` applied to `Fin.cons u ω`. -/
@[simp]
theorem lexIndex_cons {q : ℕ} [NeZero q] (s : ℕ) (u : ZMod q) (ω : Fin s → ZMod q) :
    lexIndex (s + 1) (Fin.cons u ω) =
      (finProdFinEquiv.trans (finCongr (pow_succ' q s).symm))
        (zmodFinEquiv q u, lexIndex s ω) := by
  simp [lexIndex_succ]

/-! ### 2. Vilenkin-Chrestenson Kernel -/

/-- The Vilenkin-Chrestenson kernel `v_ω(x) = ξ ^ (∑ i, ω_i * x_i)` on `Fin s → ZMod q`,
identifying coordinates in `ZMod q` with `{0, ..., q - 1}` via `zmodFinEquiv`. -/
def vilenkinKernel (ξ : ℂ) (q : ℕ) [NeZero q] {s : ℕ}
    (ω x : Fin s → ZMod q) : ℂ :=
  ξ ^ (∑ i : Fin s, (zmodFinEquiv q (ω i)).val * (zmodFinEquiv q (x i)).val)

/-- Definitional expansion of `vilenkinKernel`. -/
theorem vilenkinKernel_def (ξ : ℂ) (q : ℕ) [NeZero q] {s : ℕ}
    (ω x : Fin s → ZMod q) :
    vilenkinKernel ξ q ω x = ξ ^ (∑ i : Fin s, (ω i).val * (x i).val) :=
  rfl

/-- When `ξ ^ q = 1`, `vilenkinKernel ξ q ω x` agrees with `AddChar.zmodChar q hξ (ω ⬝ᵥ x)`. -/
theorem vilenkinKernel_eq_zmodChar (ξ : ℂ) (q : ℕ) [NeZero q] (hξ : ξ ^ q = 1)
    {s : ℕ} (ω x : Fin s → ZMod q) :
    vilenkinKernel ξ q ω x = AddChar.zmodChar q hξ (ω ⬝ᵥ x) := by
  have hdot : ω ⬝ᵥ x = ((∑ i : Fin s, (ω i).val * (x i).val : ℕ) : ZMod q) := by
    simp [dotProduct, Nat.cast_sum, Nat.cast_mul]
  rw [vilenkinKernel_def, hdot, AddChar.zmodChar_apply']

/-- Symmetry of the Vilenkin-Chrestenson kernel: `v_ω(x) = v_x(ω)`. -/
theorem vilenkinKernel_comm (ξ : ℂ) (q : ℕ) [NeZero q] {s : ℕ}
    (ω x : Fin s → ZMod q) :
    vilenkinKernel ξ q ω x = vilenkinKernel ξ q x ω := by
  simp only [vilenkinKernel_def, mul_comm]

/-- Right additivity of the Vilenkin-Chrestenson kernel when `ξ ^ q = 1`. -/
theorem vilenkinKernel_add_right (ξ : ℂ) (q : ℕ) [NeZero q] (hξ : ξ ^ q = 1)
    {s : ℕ} (ω x y : Fin s → ZMod q) :
    vilenkinKernel ξ q ω x * vilenkinKernel ξ q ω y = vilenkinKernel ξ q ω (x + y) := by
  simp only [vilenkinKernel_eq_zmodChar ξ q hξ, dotProduct_add, AddChar.map_add_eq_mul]

/-- Left additivity of the Vilenkin-Chrestenson kernel when `ξ ^ q = 1`. -/
theorem vilenkinKernel_add_left (ξ : ℂ) (q : ℕ) [NeZero q] (hξ : ξ ^ q = 1)
    {s : ℕ} (ω η x : Fin s → ZMod q) :
    vilenkinKernel ξ q ω x * vilenkinKernel ξ q η x = vilenkinKernel ξ q (ω + η) x := by
  simp only [vilenkinKernel_eq_zmodChar ξ q hξ, add_dotProduct, AddChar.map_add_eq_mul]

/-- Scalar symmetry `v_{u • ω}(x) = v_ω(u • x)` when `ξ ^ q = 1`. -/
theorem vilenkinKernel_smul_left (ξ : ℂ) (q : ℕ) [NeZero q] (hξ : ξ ^ q = 1)
    {s : ℕ} (u : ZMod q) (ω x : Fin s → ZMod q) :
    vilenkinKernel ξ q (u • ω) x = vilenkinKernel ξ q ω (u • x) := by
  simp only [vilenkinKernel_eq_zmodChar ξ q hξ, smul_dotProduct, dotProduct_smul]

/-- Value of the Vilenkin-Chrestenson kernel at `0` on the right. -/
@[simp]
theorem vilenkinKernel_zero_right (ξ : ℂ) (q : ℕ) [NeZero q] {s : ℕ}
    (ω : Fin s → ZMod q) :
    vilenkinKernel ξ q ω 0 = 1 := by
  simp [vilenkinKernel_def]

/-- Value of the Vilenkin-Chrestenson kernel at `0` on the left. -/
@[simp]
theorem vilenkinKernel_zero_left (ξ : ℂ) (q : ℕ) [NeZero q] {s : ℕ}
    (x : Fin s → ZMod q) :
    vilenkinKernel ξ q 0 x = 1 := by
  simp [vilenkinKernel_def]

/-- Value of the Vilenkin-Chrestenson kernel on length-`1` vectors. -/
@[simp]
theorem vilenkinKernel_singleton (ξ : ℂ) (q : ℕ) [NeZero q] (u v : ZMod q) :
    vilenkinKernel ξ q ![u] ![v] = ξ ^ (u.val * v.val) := by
  simp [vilenkinKernel_def]

/-- Splitting `vilenkinKernel` under `Fin.cons`. -/
theorem vilenkinKernel_cons (ξ : ℂ) (q : ℕ) [NeZero q] {s : ℕ} (u v : ZMod q)
    (ω x : Fin s → ZMod q) :
    vilenkinKernel ξ q (Fin.cons u ω) (Fin.cons v x) =
      ξ ^ (u.val * v.val) * vilenkinKernel ξ q ω x := by
  simp [vilenkinKernel_def, Fin.sum_univ_succ, pow_add]

/-- Splitting `vilenkinKernel` under `Fin.cons` into length-`1` and length-`s` kernels. -/
theorem vilenkinKernel_cons_eq_mul (ξ : ℂ) (q : ℕ) [NeZero q] {s : ℕ}
    (u v : ZMod q) (ω x : Fin s → ZMod q) :
    vilenkinKernel ξ q (Fin.cons u ω) (Fin.cons v x) =
      vilenkinKernel ξ q ![u] ![v] * vilenkinKernel ξ q ω x := by
  rw [vilenkinKernel_cons, vilenkinKernel_singleton]

/-- Product of `vilenkinKernel` values over a finite index set equals the kernel at the sum. -/
theorem vilenkinKernel_prod (ξ : ℂ) (q : ℕ) [NeZero q] (hξ : ξ ^ q = 1)
    {s : ℕ} {ι : Type*} (ω : Fin s → ZMod q) (t : Finset ι)
    (xs : ι → Fin s → ZMod q) :
    ∏ i ∈ t, vilenkinKernel ξ q ω (xs i) = vilenkinKernel ξ q ω (∑ i ∈ t, xs i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, vilenkinKernel_add_right ξ q hξ]

/-! ### 3. Recursive Vilenkin-Chrestenson Matrices -/

/-- The base `q × q` Vilenkin-Chrestenson matrix `V_1` with `(i, j)`-entry `ξ ^ (i * j)`. -/
def vilenkinBaseMatrix (ξ : ℂ) (q : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j ↦ ξ ^ (i.val * j.val)

/-- Entry formula for `vilenkinBaseMatrix`. -/
@[simp, grind =]
theorem vilenkinBaseMatrix_apply (ξ : ℂ) (q : ℕ) (i j : Fin q) :
    vilenkinBaseMatrix ξ q i j = ξ ^ (i.val * j.val) :=
  rfl

/-- Symmetry of the base matrix `V_1`. -/
theorem vilenkinBaseMatrix_transpose (ξ : ℂ) (q : ℕ) :
    (vilenkinBaseMatrix ξ q)ᵀ = vilenkinBaseMatrix ξ q := by
  ext i j
  simp [mul_comm]

/-- Recursive `q ^ s × q ^ s` Vilenkin-Chrestenson matrix `V_s`, defined by `V_0 = (1)` and
`V_{s+1} = V_1 ⊗ V_s` via `finProdFinEquiv`. -/
def vilenkinMatrixRec (ξ : ℂ) (q : ℕ) :
    (s : ℕ) → Matrix (Fin (q ^ s)) (Fin (q ^ s)) ℂ
  | 0 => Matrix.of fun _ _ ↦ 1
  | s + 1 =>
    let e := finProdFinEquiv.trans (finCongr (pow_succ' q s).symm)
    Matrix.reindex e e (vilenkinBaseMatrix ξ q ⊗ₖ vilenkinMatrixRec ξ q s)

/-- Base case `s = 0` of `vilenkinMatrixRec`. -/
@[simp]
theorem vilenkinMatrixRec_zero (ξ : ℂ) (q : ℕ) (i j : Fin (q ^ 0)) :
    vilenkinMatrixRec ξ q 0 i j = 1 :=
  rfl

/-- Recursive step `s + 1` of `vilenkinMatrixRec`. -/
theorem vilenkinMatrixRec_succ (ξ : ℂ) (q : ℕ) (s : ℕ) :
    vilenkinMatrixRec ξ q (s + 1) =
      Matrix.reindex (finProdFinEquiv.trans (finCongr (pow_succ' q s).symm))
        (finProdFinEquiv.trans (finCongr (pow_succ' q s).symm))
        (vilenkinBaseMatrix ξ q ⊗ₖ vilenkinMatrixRec ξ q s) :=
  rfl

/-- The `(lexIndex s ω, lexIndex s x)`-entry of `vilenkinMatrixRec ξ q s` equals
`vilenkinKernel ξ q ω x`. -/
theorem vilenkinMatrixRec_lexIndex (ξ : ℂ) (q : ℕ) [NeZero q] (s : ℕ)
    (ω x : Fin s → ZMod q) :
    vilenkinMatrixRec ξ q s (lexIndex s ω) (lexIndex s x) = vilenkinKernel ξ q ω x := by
  induction s with
  | zero => simp [vilenkinMatrixRec, vilenkinKernel_def]; rfl
  | succ s ih =>
    rw [vilenkinMatrixRec_succ, lexIndex_succ, lexIndex_succ]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.kroneckerMap_apply, vilenkinBaseMatrix_apply, zmodFinEquiv_val, ih]
    conv_rhs => rw [← Fin.cons_self_tail ω, ← Fin.cons_self_tail x, vilenkinKernel_cons]

/-- Symmetry of every recursive Vilenkin-Chrestenson matrix `V_s`. -/
theorem vilenkinMatrixRec_transpose (ξ : ℂ) (q : ℕ) (s : ℕ) :
    (vilenkinMatrixRec ξ q s)ᵀ = vilenkinMatrixRec ξ q s := by
  induction s with
  | zero => ext i j; rfl
  | succ s ih =>
    ext i j
    simp only [Matrix.transpose_apply, vilenkinMatrixRec_succ, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    have hbase := congrArg (fun M : Matrix (Fin q) (Fin q) ℂ ↦
      M ((finProdFinEquiv.trans (finCongr (pow_succ' q s).symm)).symm j).1
        ((finProdFinEquiv.trans (finCongr (pow_succ' q s).symm)).symm i).1)
      (vilenkinBaseMatrix_transpose ξ q)
    have hrec := congrArg (fun M : Matrix (Fin (q ^ s)) (Fin (q ^ s)) ℂ ↦
      M ((finProdFinEquiv.trans (finCongr (pow_succ' q s).symm)).symm j).2
        ((finProdFinEquiv.trans (finCongr (pow_succ' q s).symm)).symm i).2) ih
    dsimp only [Matrix.transpose_apply] at hbase hrec
    rw [hbase, hrec]

/-- Under `finCongr (pow_one q)`, `vilenkinMatrixRec ξ q 1` equals `vilenkinBaseMatrix ξ q`. -/
theorem vilenkinMatrixRec_one (ξ : ℂ) (q : ℕ) :
    Matrix.reindex (finCongr (pow_one q)) (finCongr (pow_one q))
      (vilenkinMatrixRec ξ q 1) = vilenkinBaseMatrix ξ q := by
  ext i j
  have hcoord : ∀ k : Fin q,
      finProdFinEquiv.symm
        (finCongr (pow_succ' q 0) (finCongr (pow_one q).symm k)) = (k, 0) := by
    intro k
    apply finProdFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    ext
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast, Fin.val_zero,
      pow_zero, one_mul, zero_add]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, vilenkinMatrixRec_succ,
    Equiv.symm_trans_apply, finCongr_symm, hcoord, Matrix.kroneckerMap_apply,
    vilenkinMatrixRec_zero, mul_one]

/-! ### 4. Vilenkin-Chrestenson Transform and Truth Table -/

/-- The Vilenkin-Chrestenson transform `ĥ(ω) = ∑ x, h(x) v_ω(x)` of `h : (Fin s → ZMod q) → ℂ`. -/
def vilenkinTransform (ξ : ℂ) (q : ℕ) [NeZero q] {s : ℕ}
    (h : (Fin s → ZMod q) → ℂ) (ω : Fin s → ZMod q) : ℂ :=
  ∑ x : Fin s → ZMod q, h x * vilenkinKernel ξ q ω x

/-- Definitional expansion of `vilenkinTransform`. -/
theorem vilenkinTransform_def (ξ : ℂ) (q : ℕ) [NeZero q] {s : ℕ}
    (h : (Fin s → ZMod q) → ℂ) (ω : Fin s → ZMod q) :
    vilenkinTransform ξ q h ω = ∑ x : Fin s → ZMod q, h x * vilenkinKernel ξ q ω x :=
  rfl

/-- The Vilenkin-Chrestenson transform of `0` is `0`. -/
@[simp]
theorem vilenkinTransform_zero (ξ : ℂ) (q : ℕ) [NeZero q] {s : ℕ} :
    vilenkinTransform ξ q (0 : (Fin s → ZMod q) → ℂ) = 0 := by
  ext ω
  simp [vilenkinTransform_def]

/-- Additivity of the Vilenkin-Chrestenson transform. -/
theorem vilenkinTransform_add (ξ : ℂ) (q : ℕ) [NeZero q] {s : ℕ}
    (h₁ h₂ : (Fin s → ZMod q) → ℂ) :
    vilenkinTransform ξ q (h₁ + h₂) =
      vilenkinTransform ξ q h₁ + vilenkinTransform ξ q h₂ := by
  ext ω
  simp [vilenkinTransform_def, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of the Vilenkin-Chrestenson transform. -/
theorem vilenkinTransform_smul (ξ : ℂ) (q : ℕ) [NeZero q] {s : ℕ}
    (c : ℂ) (h : (Fin s → ZMod q) → ℂ) :
    vilenkinTransform ξ q (c • h) = c • vilenkinTransform ξ q h := by
  ext ω
  simp [vilenkinTransform_def, mul_assoc, Finset.mul_sum]

/-- Compatibility of `vilenkinTransform` with finite sums of functions. -/
theorem vilenkinTransform_sum (ξ : ℂ) (q : ℕ) [NeZero q] {s : ℕ} {ι : Type*}
    (t : Finset ι) (f : ι → (Fin s → ZMod q) → ℂ) :
    vilenkinTransform ξ q (∑ i ∈ t, f i) = ∑ i ∈ t, vilenkinTransform ξ q (f i) := by
  ext ω
  simp only [vilenkinTransform_def, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- The lexicographical truth table `TT(h) : Fin (q ^ s) → ℂ` of `h : (Fin s → ZMod q) → ℂ`. -/
def truthTable {q : ℕ} [NeZero q] {s : ℕ} (h : (Fin s → ZMod q) → ℂ) :
    Fin (q ^ s) → ℂ :=
  fun i ↦ h ((lexIndex s).symm i)

/-- Definitional expansion of `truthTable`. -/
theorem truthTable_def {q : ℕ} [NeZero q] {s : ℕ} (h : (Fin s → ZMod q) → ℂ)
    (i : Fin (q ^ s)) :
    truthTable h i = h ((lexIndex s).symm i) :=
  rfl

/-- Evaluating the truth table at `lexIndex s x` recovers `h x`. -/
@[simp, grind =]
theorem truthTable_lexIndex {q : ℕ} [NeZero q] {s : ℕ}
    (h : (Fin s → ZMod q) → ℂ) (x : Fin s → ZMod q) :
    truthTable h (lexIndex s x) = h x := by
  simp [truthTable_def]

/-- Matrix-vector identity `TT(ĥ) = V_s · TT(h)`. -/
theorem truthTable_vilenkinTransform (ξ : ℂ) (q : ℕ) [NeZero q] {s : ℕ}
    (h : (Fin s → ZMod q) → ℂ) :
    truthTable (vilenkinTransform ξ q h) = vilenkinMatrixRec ξ q s *ᵥ truthTable h := by
  ext i
  rw [truthTable_def, vilenkinTransform_def, Matrix.mulVec_apply_eq_sum]
  rw [Fintype.sum_equiv (lexIndex s).symm
    (fun j ↦ vilenkinMatrixRec ξ q s i j * truthTable h j)
    (fun x ↦ h x * vilenkinKernel ξ q ((lexIndex s).symm i) x)]
  intro j
  conv_lhs =>
    rw [← (lexIndex s).apply_symm_apply i, ← (lexIndex s).apply_symm_apply j,
      vilenkinMatrixRec_lexIndex, truthTable_lexIndex, mul_comm]

/-! ### 5. Orthogonality Lemma and Double-Transform Power Identity -/

/-- One-dimensional character orthogonality over `ZMod q` for a primitive `q`-th root of unity. -/
theorem sum_zmod_pow_mul (ξ : ℂ) (q : ℕ) [NeZero q] (hξ : IsPrimitiveRoot ξ q)
    (u : ZMod q) :
    ∑ i : ZMod q, ξ ^ (i.val * u.val) = if u = 0 then (q : ℂ) else 0 := by
  have hψ : (AddChar.zmodChar q hξ.pow_eq_one).IsPrimitive :=
    AddChar.zmodChar_primitive_of_primitive_root q hξ
  have hsum := AddChar.sum_mulShift u hψ
  simp only [ZMod.card, apply_ite Nat.cast, Nat.cast_zero] at hsum
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum
  rw [AddChar.zmodChar_apply, ZMod.val_mul, ← pow_eq_pow_mod _ hξ.pow_eq_one]

/-- Base case `s = 1` of the Vilenkin-Chrestenson kernel orthogonality sum. -/
theorem sum_vilenkinKernel_base (ξ : ℂ) (q : ℕ) [NeZero q] (hξ : IsPrimitiveRoot ξ q)
    (x : Fin 1 → ZMod q) :
    ∑ ω : Fin 1 → ZMod q, vilenkinKernel ξ q ω x = if x = 0 then (q : ℂ) else 0 := by
  have heq : x = 0 ↔ x 0 = 0 := by simp [funext_iff, Fin.forall_fin_one]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod q))
    (fun ω ↦ vilenkinKernel ξ q ω x)
    (fun i : ZMod q ↦ ξ ^ (i.val * (x 0).val))
    (fun ω ↦ by simp [vilenkinKernel_def]),
    sum_zmod_pow_mul ξ q hξ]
  simp [heq]

/-- Inductive factorization of the Vilenkin-Chrestenson kernel sum over `Fin (s + 1) → ZMod q`. -/
theorem sum_vilenkinKernel_succ (ξ : ℂ) (q : ℕ) [NeZero q] (s : ℕ)
    (x : Fin (s + 1) → ZMod q) :
    ∑ ω : Fin (s + 1) → ZMod q, vilenkinKernel ξ q ω x =
      (∑ i : ZMod q, ξ ^ (i.val * (x 0).val)) *
        ∑ ω' : Fin s → ZMod q, vilenkinKernel ξ q ω' (Fin.tail x) := by
  rw [Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (s + 1) ↦ ZMod q).symm
    (fun ω ↦ vilenkinKernel ξ q ω x)
    (fun p : ZMod q × (Fin s → ZMod q) ↦
      ξ ^ (p.1.val * (x 0).val) * vilenkinKernel ξ q p.2 (Fin.tail x))]
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  · intro ω
    simp only [Fin.consEquiv_symm_apply]
    conv_lhs => rw [← Fin.cons_self_tail ω, ← Fin.cons_self_tail x, vilenkinKernel_cons]

/-- Orthogonality of Vilenkin-Chrestenson characters: for any primitive `q`-th root of unity `ξ`,
the sum `∑ ω, v_ω(x)` equals `q ^ s` if `x = 0` and `0` otherwise. -/
theorem sum_vilenkinKernel_eq (ξ : ℂ) (q : ℕ) [NeZero q] (hξ : IsPrimitiveRoot ξ q)
    (s : ℕ) (x : Fin s → ZMod q) :
    ∑ ω : Fin s → ZMod q, vilenkinKernel ξ q ω x = if x = 0 then (q : ℂ) ^ s else 0 := by
  induction s with
  | zero =>
    have hx : x = 0 := funext fun i ↦ i.elim0
    simp [vilenkinKernel_def, hx]
  | succ s ih =>
    rw [sum_vilenkinKernel_succ, sum_zmod_pow_mul ξ q hξ, ih]
    have hx : x = 0 ↔ x 0 = 0 ∧ Fin.tail x = 0 := by
      rw [funext_iff, Fin.forall_fin_succ, funext_iff]
      rfl
    by_cases h0 : x 0 = 0 <;> by_cases htail : Fin.tail x = 0
    · have hxeq : x = 0 := hx.mpr ⟨h0, htail⟩
      simp only [h0, ↓reduceIte, htail]
      simp [hxeq, pow_succ']
    · have hxne : x ≠ 0 := fun h ↦ htail (hx.mp h).2
      simp [htail, hxne]
    · have hxne : x ≠ 0 := fun h ↦ h0 (hx.mp h).1
      simp [h0, hxne]
    · have hxne : x ≠ 0 := fun h ↦ h0 (hx.mp h).1
      simp [h0, hxne]

/-- Double-transform power identity: for any `j : ℕ`, the Vilenkin-Chrestenson transform of
`ω ↦ (ĥ(ω)) ^ j` at `y` counts `j`-tuples `(x_1, ..., x_j)` summing to `-y`, weighted by
`q ^ s * ∏ i, h(x_i)`. -/
theorem vilenkinTransform_vilenkinTransform_pow (ξ : ℂ) (q : ℕ) [NeZero q]
    (hξ : IsPrimitiveRoot ξ q) {s : ℕ} (h : (Fin s → ZMod q) → ℂ) (j : ℕ)
    (y : Fin s → ZMod q) :
    vilenkinTransform ξ q (fun ω ↦ (vilenkinTransform ξ q h ω) ^ j) y =
      (q : ℂ) ^ s * ∑ xs : Fin j → (Fin s → ZMod q),
        if (∑ i : Fin j, xs i) + y = 0 then ∏ i : Fin j, h (xs i) else 0 := by
  have hpow (ω : Fin s → ZMod q) :
      (vilenkinTransform ξ q h ω) ^ j =
        ∑ xs : Fin j → (Fin s → ZMod q),
          (∏ i : Fin j, h (xs i)) * vilenkinKernel ξ q ω (∑ i : Fin j, xs i) := by
    rw [vilenkinTransform_def, Finset.sum_pow', Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun xs _ ↦ ?_
    rw [Finset.prod_mul_distrib, vilenkinKernel_prod ξ q hξ.pow_eq_one]
  simp_rw [hpow]
  rw [vilenkinTransform_def]
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  calc
    ∑ xs : Fin j → (Fin s → ZMod q), ∑ ω : Fin s → ZMod q,
        (∏ i : Fin j, h (xs i)) *
          (vilenkinKernel ξ q ω (∑ i : Fin j, xs i) * vilenkinKernel ξ q y ω)
      = ∑ xs : Fin j → (Fin s → ZMod q), (∏ i : Fin j, h (xs i)) *
          ∑ ω : Fin s → ZMod q, vilenkinKernel ξ q ω ((∑ i : Fin j, xs i) + y) := by
        refine Finset.sum_congr rfl fun xs _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [vilenkinKernel_comm ξ q y ω, vilenkinKernel_add_right ξ q hξ.pow_eq_one]
    _ = ∑ xs : Fin j → (Fin s → ZMod q), (∏ i : Fin j, h (xs i)) *
          (if (∑ i : Fin j, xs i) + y = 0 then (q : ℂ) ^ s else 0) := by
        refine Finset.sum_congr rfl fun xs _ ↦ ?_
        rw [sum_vilenkinKernel_eq ξ q hξ]
    _ = (q : ℂ) ^ s * ∑ xs : Fin j → (Fin s → ZMod q),
          if (∑ i : Fin j, xs i) + y = 0 then ∏ i : Fin j, h (xs i) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun xs _ ↦ ?_
        split_ifs <;> ring

end Papers.arxiv_2202_12111

end
