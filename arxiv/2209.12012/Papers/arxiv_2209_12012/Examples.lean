module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
"p-adic Magic Contractions, p-adic von Neumann Inequality and p-adic Sz.-Nagy Dilation",
arXiv:2209.12012 (v1), https://arxiv.org/abs/2209.12012. Original paper copyright (c) 2022
K. Mahesh Krishna, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2209_12012.MatrixBridge
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Finite-Field and Commutative-Ring Examples of Matrix Magic Contractions

This module formalizes the concrete finite-field and commutative-ring examples and counterexamples
of matrix magic contractions and Halmos dilations from K. Mahesh Krishna, *p-adic Magic
Contractions, p-adic von Neumann Inequality and p-adic Sz.-Nagy Dilation* (`arXiv:2209.12012v1`).
All results are proved under standard Lean axioms.

## Main declarations

- **Example over `ZMod 3`**: `zmodThreeExampleT`, `zmodThreeExampleDefect`,
  `zmodThreeExampleT_sq`, `isTransposeMagicDefectPair_zmodThreeExample`,
  `isTransposeMagicContraction_zmodThreeExample`.
- **Example over `ZMod 2` with non-unique defect matrices and Halmos dilations**:
  `zmodTwoExampleT`, `zmodTwoDefectSwap`, `isTransposeMagicDefectPair_zmodTwoExample_swap`,
  `isTransposeMagicDefectPair_zmodTwoExample_one`, `isTransposeMagicContraction_zmodTwoExample`,
  `zmodTwoDefectSwap_ne_one`, `zmodTwoHalmosSwap`, `zmodTwoHalmosOne`,
  `zmodTwoHalmosSwap_orthogonal`, `zmodTwoHalmosOne_orthogonal`,
  `zmodTwoHalmosSwap_ne_zmodTwoHalmosOne`.
- **Congruence family over `ZMod p` (`2 ≤ p`)**: `zmodPExampleT`, `zmodPExampleDefect`,
  `zmodPExampleT_sq`, `isTransposeMagicDefectPair_zmodPExample`,
  `isTransposeMagicContraction_zmodPExample`, `zmodPExample_witness_three`,
  `zmodPExample_witness_seven`.
- **Counterexamples over `ZMod 5` and odd prime fields `ZMod p` via Euler's criterion**:
  `isTransposeMagicContraction_fin_one_iff`, `not_exists_sq_eq_one_sub_two_sq_zmod_five`,
  `not_isTransposeMagicContraction_two_zmod_five`, `not_isSquare_one_sub_sq_of_pow_ne_one`,
  `not_isTransposeMagicContraction_of_pow_ne_one`.
- **Examples over `ℂ` and arbitrary commutative rings**:
  `isTransposeMagicDefectPair_fin_one_of_sq_add_sq_eq_one`,
  `isTransposeMagicContraction_fin_one_of_sq_add_sq_eq_one`, `finTwoHalmosScalar`,
  `finTwoHalmosScalar_mul_transpose`, `transpose_mul_finTwoHalmosScalar`,
  `complex_exists_sq_add_sq_eq_one`, `isTransposeMagicContraction_complex_fin_one`.
-/

public section

namespace Papers.arxiv_2209_12012

open Matrix
open scoped Matrix

/-! ### Example over `ZMod 3` -/

section ExampleZModThree

/-- The `2 × 2` all-twos matrix `[[2, 2], [2, 2]]` over `ZMod 3`. -/
def zmodThreeExampleT : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  Matrix.of fun _ _ ↦ 2

/-- Definitional unfolding equality for `zmodThreeExampleT`. -/
theorem zmodThreeExampleT_def :
    zmodThreeExampleT = Matrix.of fun _ _ ↦ (2 : ZMod 3) := by
  unfold zmodThreeExampleT; rfl

@[simp, grind =]
theorem zmodThreeExampleT_apply (i j : Fin 2) :
    zmodThreeExampleT i j = 2 := by
  rw [zmodThreeExampleT_def]; rfl

/-- The symmetric `2 × 2` defect matrix `[[2, 1], [1, 2]]` over `ZMod 3`. -/
def zmodThreeExampleDefect : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

/-- Definitional unfolding equality for `zmodThreeExampleDefect`. -/
theorem zmodThreeExampleDefect_def :
    zmodThreeExampleDefect = Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ZMod 3) else 1 := by
  unfold zmodThreeExampleDefect; rfl

@[simp, grind =]
theorem zmodThreeExampleDefect_apply (i j : Fin 2) :
    zmodThreeExampleDefect i j = if i = j then 2 else 1 := by
  rw [zmodThreeExampleDefect_def]; rfl

/-- Idempotence `T ^ 2 = T` of `zmodThreeExampleT` over `ZMod 3`. -/
theorem zmodThreeExampleT_sq : zmodThreeExampleT ^ 2 = zmodThreeExampleT := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- `zmodThreeExampleDefect` forms a symmetric transpose magic defect pair for `zmodThreeExampleT`
over `ZMod 3`. -/
theorem isTransposeMagicDefectPair_zmodThreeExample :
    IsTransposeMagicDefectPair zmodThreeExampleT zmodThreeExampleDefect zmodThreeExampleDefect := by
  rw [isTransposeMagicDefectPair_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;> decide)

/-- `zmodThreeExampleT` is a transpose magic contraction over `ZMod 3`. -/
theorem isTransposeMagicContraction_zmodThreeExample :
    IsTransposeMagicContraction zmodThreeExampleT :=
  (isTransposeMagicContraction_def _).mpr
    ⟨zmodThreeExampleDefect, zmodThreeExampleDefect, isTransposeMagicDefectPair_zmodThreeExample⟩

end ExampleZModThree

/-! ### Example over `ZMod 2` with non-unique Halmos dilations -/

section ExampleZModTwo

/-- The `2 × 2` all-ones matrix `[[1, 1], [1, 1]]` over `ZMod 2`. -/
def zmodTwoExampleT : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding equality for `zmodTwoExampleT`. -/
theorem zmodTwoExampleT_def :
    zmodTwoExampleT = Matrix.of fun _ _ ↦ (1 : ZMod 2) := by
  unfold zmodTwoExampleT; rfl

@[simp, grind =]
theorem zmodTwoExampleT_apply (i j : Fin 2) :
    zmodTwoExampleT i j = 1 := by
  rw [zmodTwoExampleT_def]; rfl

/-- Off-diagonal swap matrix `[[0, 1], [1, 0]]` over `ZMod 2`, serving as a first defect matrix for
`zmodTwoExampleT`. -/
def zmodTwoDefectSwap : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Definitional unfolding equality for `zmodTwoDefectSwap`. -/
theorem zmodTwoDefectSwap_def :
    zmodTwoDefectSwap = Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ZMod 2) else 1 := by
  unfold zmodTwoDefectSwap; rfl

@[simp, grind =]
theorem zmodTwoDefectSwap_apply (i j : Fin 2) :
    zmodTwoDefectSwap i j = if i = j then 0 else 1 := by
  rw [zmodTwoDefectSwap_def]; rfl

/-- `zmodTwoDefectSwap` forms a symmetric transpose magic defect pair for `zmodTwoExampleT` over
`ZMod 2`. -/
theorem isTransposeMagicDefectPair_zmodTwoExample_swap :
    IsTransposeMagicDefectPair zmodTwoExampleT zmodTwoDefectSwap zmodTwoDefectSwap := by
  rw [isTransposeMagicDefectPair_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;> decide)

/-- The `2 × 2` identity matrix `1` also forms a symmetric transpose magic defect pair for
`zmodTwoExampleT` over `ZMod 2`. -/
theorem isTransposeMagicDefectPair_zmodTwoExample_one :
    IsTransposeMagicDefectPair zmodTwoExampleT 1 1 := by
  rw [isTransposeMagicDefectPair_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;> decide)

/-- `zmodTwoExampleT` is a transpose magic contraction over `ZMod 2`. -/
theorem isTransposeMagicContraction_zmodTwoExample :
    IsTransposeMagicContraction zmodTwoExampleT :=
  (isTransposeMagicContraction_def _).mpr
    ⟨zmodTwoDefectSwap, zmodTwoDefectSwap, isTransposeMagicDefectPair_zmodTwoExample_swap⟩

/-- Non-uniqueness of self-adjoint defect matrices: `zmodTwoDefectSwap ≠ 1` in
`Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
theorem zmodTwoDefectSwap_ne_one : zmodTwoDefectSwap ≠ 1 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  revert h00
  decide

/-- First `4 × 4` block Halmos dilation of `zmodTwoExampleT` over `ZMod 2`, built from
`zmodTwoDefectSwap`. -/
def zmodTwoHalmosSwap : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2) :=
  transposeHalmosBlock zmodTwoExampleT zmodTwoDefectSwap zmodTwoDefectSwap

/-- Definitional unfolding equality for `zmodTwoHalmosSwap`. -/
theorem zmodTwoHalmosSwap_def :
    zmodTwoHalmosSwap =
      transposeHalmosBlock zmodTwoExampleT zmodTwoDefectSwap zmodTwoDefectSwap := by
  unfold zmodTwoHalmosSwap; rfl

@[simp, grind =]
theorem zmodTwoHalmosSwap_apply_inl_inl (i j : Fin 2) :
    zmodTwoHalmosSwap (Sum.inl i) (Sum.inl j) = zmodTwoExampleT i j := by
  rw [zmodTwoHalmosSwap_def, transposeHalmosBlock_apply_inl_inl]

@[simp, grind =]
theorem zmodTwoHalmosSwap_apply_inl_inr (i j : Fin 2) :
    zmodTwoHalmosSwap (Sum.inl i) (Sum.inr j) = zmodTwoDefectSwap i j := by
  rw [zmodTwoHalmosSwap_def, transposeHalmosBlock_apply_inl_inr]

@[simp, grind =]
theorem zmodTwoHalmosSwap_apply_inr_inl (i j : Fin 2) :
    zmodTwoHalmosSwap (Sum.inr i) (Sum.inl j) = zmodTwoDefectSwap i j := by
  rw [zmodTwoHalmosSwap_def, transposeHalmosBlock_apply_inr_inl]

@[simp, grind =]
theorem zmodTwoHalmosSwap_apply_inr_inr (i j : Fin 2) :
    zmodTwoHalmosSwap (Sum.inr i) (Sum.inr j) = (-zmodTwoExampleTᵀ) i j := by
  rw [zmodTwoHalmosSwap_def, transposeHalmosBlock_apply_inr_inr]

/-- Second `4 × 4` block Halmos dilation of `zmodTwoExampleT` over `ZMod 2`, built from `1`. -/
def zmodTwoHalmosOne : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2) :=
  transposeHalmosBlock zmodTwoExampleT 1 1

/-- Definitional unfolding equality for `zmodTwoHalmosOne`. -/
theorem zmodTwoHalmosOne_def :
    zmodTwoHalmosOne = transposeHalmosBlock zmodTwoExampleT 1 1 := by
  unfold zmodTwoHalmosOne; rfl

@[simp, grind =]
theorem zmodTwoHalmosOne_apply_inl_inl (i j : Fin 2) :
    zmodTwoHalmosOne (Sum.inl i) (Sum.inl j) = zmodTwoExampleT i j := by
  rw [zmodTwoHalmosOne_def, transposeHalmosBlock_apply_inl_inl]

@[simp, grind =]
theorem zmodTwoHalmosOne_apply_inl_inr (i j : Fin 2) :
    zmodTwoHalmosOne (Sum.inl i) (Sum.inr j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j := by
  rw [zmodTwoHalmosOne_def, transposeHalmosBlock_apply_inl_inr]

@[simp, grind =]
theorem zmodTwoHalmosOne_apply_inr_inl (i j : Fin 2) :
    zmodTwoHalmosOne (Sum.inr i) (Sum.inl j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j := by
  rw [zmodTwoHalmosOne_def, transposeHalmosBlock_apply_inr_inl]

@[simp, grind =]
theorem zmodTwoHalmosOne_apply_inr_inr (i j : Fin 2) :
    zmodTwoHalmosOne (Sum.inr i) (Sum.inr j) = (-zmodTwoExampleTᵀ) i j := by
  rw [zmodTwoHalmosOne_def, transposeHalmosBlock_apply_inr_inr]

/-- Two-sided orthogonality `U * Uᵀ = 1 ∧ Uᵀ * U = 1` of `zmodTwoHalmosSwap`. -/
theorem zmodTwoHalmosSwap_orthogonal :
    zmodTwoHalmosSwap * zmodTwoHalmosSwapᵀ = 1 ∧ zmodTwoHalmosSwapᵀ * zmodTwoHalmosSwap = 1 :=
  ⟨isTransposeMagicDefectPair_zmodTwoExample_swap.transposeHalmosBlock_mul_transpose,
    isTransposeMagicDefectPair_zmodTwoExample_swap.transpose_mul_transposeHalmosBlock⟩

/-- Two-sided orthogonality `U * Uᵀ = 1 ∧ Uᵀ * U = 1` of `zmodTwoHalmosOne`. -/
theorem zmodTwoHalmosOne_orthogonal :
    zmodTwoHalmosOne * zmodTwoHalmosOneᵀ = 1 ∧ zmodTwoHalmosOneᵀ * zmodTwoHalmosOne = 1 :=
  ⟨isTransposeMagicDefectPair_zmodTwoExample_one.transposeHalmosBlock_mul_transpose,
    isTransposeMagicDefectPair_zmodTwoExample_one.transpose_mul_transposeHalmosBlock⟩

/-- The two orthogonal Halmos dilations `zmodTwoHalmosSwap` and `zmodTwoHalmosOne` of
`zmodTwoExampleT` are distinct. -/
theorem zmodTwoHalmosSwap_ne_zmodTwoHalmosOne : zmodTwoHalmosSwap ≠ zmodTwoHalmosOne := by
  intro h
  apply zmodTwoDefectSwap_ne_one
  rw [zmodTwoHalmosSwap_def, zmodTwoHalmosOne_def, transposeHalmosBlock_def,
    transposeHalmosBlock_def] at h
  exact (Matrix.fromBlocks_inj.mp h).2.1

end ExampleZModTwo

/-! ### Congruence family over `ZMod p` for `2 ≤ p` -/

section ExampleZModP

/-- The `2 × 2` constant matrix over `ZMod p` with every entry equal to `p - 1`. -/
def zmodPExampleT (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  Matrix.of fun _ _ ↦ ((p - 1 : ℕ) : ZMod p)

/-- Definitional unfolding equality for `zmodPExampleT`. -/
theorem zmodPExampleT_def (p : ℕ) :
    zmodPExampleT p = Matrix.of fun _ _ ↦ ((p - 1 : ℕ) : ZMod p) := by
  unfold zmodPExampleT; rfl

@[simp, grind =]
theorem zmodPExampleT_apply (p : ℕ) (i j : Fin 2) :
    zmodPExampleT p i j = ((p - 1 : ℕ) : ZMod p) := by
  rw [zmodPExampleT_def]; rfl

/-- Symmetric `2 × 2` matrix `[[a, b], [b, a]]` over `ZMod p`. -/
def zmodPExampleDefect (p a b : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  Matrix.of fun i j ↦ if i = j then (a : ZMod p) else (b : ZMod p)

/-- Definitional unfolding equality for `zmodPExampleDefect`. -/
theorem zmodPExampleDefect_def (p a b : ℕ) :
    zmodPExampleDefect p a b =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (a : ZMod p) else (b : ZMod p) := by
  unfold zmodPExampleDefect; rfl

@[simp, grind =]
theorem zmodPExampleDefect_apply (p a b : ℕ) (i j : Fin 2) :
    zmodPExampleDefect p a b i j = if i = j then (a : ZMod p) else (b : ZMod p) := by
  rw [zmodPExampleDefect_def]; rfl

private lemma zmod_natCast_sub_one {p : ℕ} (hp : 2 ≤ p) :
    ((p - 1 : ℕ) : ZMod p) = -1 := by
  have h1 : (p - 1) + 1 = p := by omega
  have hcast : (((p - 1) + 1 : ℕ) : ZMod p) = (p : ZMod p) := congrArg Nat.cast h1
  rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at hcast
  exact eq_neg_of_add_eq_zero_left hcast

private lemma zmod_natCast_sub_two {p : ℕ} (hp : 2 ≤ p) :
    ((p - 2 : ℕ) : ZMod p) = -2 := by
  have h2 : (p - 2) + 2 = p := by omega
  have hcast : (((p - 2) + 2 : ℕ) : ZMod p) = (p : ZMod p) := congrArg Nat.cast h2
  rw [Nat.cast_add, Nat.cast_ofNat, ZMod.natCast_self] at hcast
  exact eq_neg_of_add_eq_zero_left hcast

/-- For `2 ≤ p`, squaring `zmodPExampleT p` yields the `2 × 2` all-twos matrix over `ZMod p`. -/
theorem zmodPExampleT_sq {p : ℕ} (hp : 2 ≤ p) :
    zmodPExampleT p ^ 2 = Matrix.of fun _ _ ↦ (2 : ZMod p) := by
  ext i j
  rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [zmodPExampleT_apply, zmod_natCast_sub_one hp, of_apply]
  ring

/-- For `2 ≤ p` and `a, b : ℕ` satisfying `a ^ 2 + b ^ 2 ≡ p - 1 [MOD p]` and
`2 * a * b ≡ p - 2 [MOD p]`, the matrix `zmodPExampleDefect p a b` forms a symmetric transpose
magic defect pair for `zmodPExampleT p` over `ZMod p`. -/
theorem isTransposeMagicDefectPair_zmodPExample {p a b : ℕ} (hp : 2 ≤ p)
    (hab_sq : a ^ 2 + b ^ 2 ≡ p - 1 [MOD p]) (hab_mul : 2 * a * b ≡ p - 2 [MOD p]) :
    IsTransposeMagicDefectPair (zmodPExampleT p)
      (zmodPExampleDefect p a b) (zmodPExampleDefect p a b) := by
  have hsq_cast : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = -1 := by
    have h := (ZMod.natCast_eq_natCast_iff (a ^ 2 + b ^ 2) (p - 1) p).mpr hab_sq
    simpa only [Nat.cast_add, Nat.cast_pow, zmod_natCast_sub_one hp] using h
  have hmul_cast : 2 * (a : ZMod p) * (b : ZMod p) = -2 := by
    have h := (ZMod.natCast_eq_natCast_iff (2 * a * b) (p - 2) p).mpr hab_mul
    simpa only [Nat.cast_mul, Nat.cast_ofNat, zmod_natCast_sub_two hp] using h
  have htrT : (zmodPExampleT p)ᵀ = zmodPExampleT p := by
    ext i j
    simp
  have htrM : (zmodPExampleDefect p a b)ᵀ = zmodPExampleDefect p a b := by
    ext i j
    simp [eq_comm]
  have hdefect_sq : zmodPExampleDefect p a b ^ 2 = 1 - (zmodPExampleT p)ᵀ * zmodPExampleT p := by
    rw [htrT, ← sq, zmodPExampleT_sq hp]
    ext i j
    rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [zmodPExampleDefect_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        one_ne_zero, zero_ne_one, ↓reduceIte, Matrix.sub_apply,
        Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, not_false_eq_true, of_apply]
    · linear_combination hsq_cast
    · linear_combination hmul_cast
    · linear_combination hmul_cast
    · linear_combination hsq_cast
  have hcomm : zmodPExampleT p * zmodPExampleDefect p a b =
      zmodPExampleDefect p a b * zmodPExampleT p := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [zmodPExampleT_apply, zmod_natCast_sub_one hp, zmodPExampleDefect_apply,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte] <;> ring
  rw [isTransposeMagicDefectPair_iff]
  refine ⟨htrM, htrM, hdefect_sq, ?_, hcomm⟩
  simpa only [htrT] using hdefect_sq

/-- Under the congruence hypotheses `2 ≤ p`, `a ^ 2 + b ^ 2 ≡ p - 1 [MOD p]`, and
`2 * a * b ≡ p - 2 [MOD p]`, `zmodPExampleT p` is a transpose magic contraction over `ZMod p`. -/
theorem isTransposeMagicContraction_zmodPExample {p a b : ℕ} (hp : 2 ≤ p)
    (hab_sq : a ^ 2 + b ^ 2 ≡ p - 1 [MOD p]) (hab_mul : 2 * a * b ≡ p - 2 [MOD p]) :
    IsTransposeMagicContraction (zmodPExampleT p) :=
  (isTransposeMagicContraction_def _).mpr
    ⟨zmodPExampleDefect p a b, zmodPExampleDefect p a b,
      isTransposeMagicDefectPair_zmodPExample hp hab_sq hab_mul⟩

/-- Concrete instantiation of the `ZMod p` congruence family at `(p, a, b) = (3, 2, 1)`. -/
theorem zmodPExample_witness_three :
    2 ≤ 3 ∧ 2 ^ 2 + 1 ^ 2 ≡ 3 - 1 [MOD 3] ∧ 2 * 2 * 1 ≡ 3 - 2 [MOD 3] ∧
      IsTransposeMagicDefectPair (zmodPExampleT 3)
        (zmodPExampleDefect 3 2 1) (zmodPExampleDefect 3 2 1) :=
  ⟨by decide, by decide, by decide,
    isTransposeMagicDefectPair_zmodPExample (by decide) (by decide) (by decide)⟩

/-- Concrete instantiation of the `ZMod p` congruence family at `(p, a, b) = (7, 5, 4)`. -/
theorem zmodPExample_witness_seven :
    2 ≤ 7 ∧ 5 ^ 2 + 4 ^ 2 ≡ 7 - 1 [MOD 7] ∧ 2 * 5 * 4 ≡ 7 - 2 [MOD 7] ∧
      IsTransposeMagicDefectPair (zmodPExampleT 7)
        (zmodPExampleDefect 7 5 4) (zmodPExampleDefect 7 5 4) :=
  ⟨by decide, by decide, by decide,
    isTransposeMagicDefectPair_zmodPExample (by decide) (by decide) (by decide)⟩

end ExampleZModP

/-! ### Scalar matrices, counterexamples over `ZMod 5` and `ZMod p`, and `ℂ` -/

section ScalarMatricesAndCounterexamples

/-- Over any commutative ring `R`, the `1 × 1` scalar matrix `(a)` is a transpose magic contraction
if and only if `1 - a ^ 2` is a square in `R`. -/
theorem isTransposeMagicContraction_fin_one_iff {R : Type*} [CommRing R] (a : R) :
    IsTransposeMagicContraction (Matrix.of fun _ _ : Fin 1 ↦ a) ↔ IsSquare (1 - a ^ 2) := by
  rw [isTransposeMagicContraction_iff]
  constructor
  · rintro ⟨M_T, -, -, -, hsq, -, -⟩
    have h00 := congrFun (congrFun hsq 0) 0
    simp only [sq, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, transpose_apply, of_apply] at h00
    exact ⟨M_T 0 0, by linear_combination -h00⟩
  · rintro ⟨b, hb⟩
    refine ⟨Matrix.of fun _ _ : Fin 1 ↦ b, Matrix.of fun _ _ : Fin 1 ↦ b,
      ?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · simp only [sq, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, of_apply, transpose_apply]
      linear_combination -hb
    · simp only [sq, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, of_apply, transpose_apply]
      linear_combination -hb
    · simp [Matrix.mul_apply, mul_comm]

/-- In `ZMod 5`, `1 - 2 ^ 2 = 2` has no square root. -/
theorem not_exists_sq_eq_one_sub_two_sq_zmod_five :
    ¬ ∃ m : ZMod 5, m ^ 2 = 1 - (2 : ZMod 5) ^ 2 := by
  decide

/-- The `1 × 1` matrix `(2)` over `ZMod 5` is not a transpose magic contraction. -/
theorem not_isTransposeMagicContraction_two_zmod_five :
    ¬ IsTransposeMagicContraction (Matrix.of fun _ _ : Fin 1 ↦ (2 : ZMod 5)) := by
  rw [isTransposeMagicContraction_fin_one_iff]
  rintro ⟨m, hm⟩
  exact not_exists_sq_eq_one_sub_two_sq_zmod_five ⟨m, by simpa only [sq] using hm.symm⟩

/-- For an odd prime `p` and `a : ZMod p` with `1 - a ^ 2 ≠ 0` and
`(1 - a ^ 2) ^ ((p - 1) / 2) ≠ 1`, Euler's criterion implies that `1 - a ^ 2` is not a square in
`ZMod p`. -/
theorem not_isSquare_one_sub_sq_of_pow_ne_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a : ZMod p} (ha0 : 1 - a ^ 2 ≠ 0) (hpow : (1 - a ^ 2) ^ ((p - 1) / 2) ≠ 1) :
    ¬ IsSquare (1 - a ^ 2) := by
  have hdiv : (p - 1) / 2 = p / 2 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp
    · omega
  rw [ZMod.euler_criterion p ha0, ← hdiv]
  exact hpow

/-- For an odd prime `p` and `a : ZMod p` with `1 - a ^ 2 ≠ 0` and
`(1 - a ^ 2) ^ ((p - 1) / 2) ≠ 1`, the `1 × 1` scalar matrix `(a)` over `ZMod p` is not a transpose
magic contraction. -/
theorem not_isTransposeMagicContraction_of_pow_ne_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a : ZMod p} (ha0 : 1 - a ^ 2 ≠ 0) (hpow : (1 - a ^ 2) ^ ((p - 1) / 2) ≠ 1) :
    ¬ IsTransposeMagicContraction (Matrix.of fun _ _ : Fin 1 ↦ a) := by
  rw [isTransposeMagicContraction_fin_one_iff]
  exact not_isSquare_one_sub_sq_of_pow_ne_one hp ha0 hpow

/-- Over any commutative ring `R`, if `a ^ 2 + b ^ 2 = 1`, then `(b)` forms a symmetric transpose
magic defect pair for the `1 × 1` scalar matrix `(a)`. -/
theorem isTransposeMagicDefectPair_fin_one_of_sq_add_sq_eq_one {R : Type*} [CommRing R]
    {a b : R} (hab : a ^ 2 + b ^ 2 = 1) :
    IsTransposeMagicDefectPair (Matrix.of fun _ _ : Fin 1 ↦ a)
      (Matrix.of fun _ _ : Fin 1 ↦ b) (Matrix.of fun _ _ : Fin 1 ↦ b) := by
  rw [isTransposeMagicDefectPair_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · simp only [sq, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, of_apply, transpose_apply]
    linear_combination hab
  · simp only [sq, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, of_apply, transpose_apply]
    linear_combination hab
  · simp [Matrix.mul_apply, mul_comm]

/-- Over any commutative ring `R`, if `a ^ 2 + b ^ 2 = 1`, then the `1 × 1` scalar matrix `(a)` is
a transpose magic contraction. -/
theorem isTransposeMagicContraction_fin_one_of_sq_add_sq_eq_one {R : Type*} [CommRing R]
    {a b : R} (hab : a ^ 2 + b ^ 2 = 1) :
    IsTransposeMagicContraction (Matrix.of fun _ _ : Fin 1 ↦ a) :=
  (isTransposeMagicContraction_def _).mpr
    ⟨Matrix.of fun _ _ : Fin 1 ↦ b, Matrix.of fun _ _ : Fin 1 ↦ b,
      isTransposeMagicDefectPair_fin_one_of_sq_add_sq_eq_one hab⟩

/-- Explicit `2 × 2` Halmos dilation matrix `[[a, b], [b, -a]]` associated with scalars `a, b`. -/
def finTwoHalmosScalar {R : Type*} [Neg R] (a b : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then if j = 0 then a else b else if j = 0 then b else -a

/-- Definitional unfolding equality for `finTwoHalmosScalar`. -/
theorem finTwoHalmosScalar_def {R : Type*} [Neg R] (a b : R) :
    finTwoHalmosScalar a b =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then if j = 0 then a else b else if j = 0 then b else -a := by
  unfold finTwoHalmosScalar; rfl

@[simp, grind =]
theorem finTwoHalmosScalar_apply {R : Type*} [Neg R] (a b : R) (i j : Fin 2) :
    finTwoHalmosScalar a b i j =
      if i = 0 then if j = 0 then a else b else if j = 0 then b else -a := by
  rw [finTwoHalmosScalar_def]; rfl

/-- Right orthogonality `U * Uᵀ = 1` of `finTwoHalmosScalar a b` whenever `a ^ 2 + b ^ 2 = 1` in a
commutative ring `R`. -/
theorem finTwoHalmosScalar_mul_transpose {R : Type*} [CommRing R] {a b : R}
    (hab : a ^ 2 + b ^ 2 = 1) :
    finTwoHalmosScalar a b * (finTwoHalmosScalar a b)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [finTwoHalmosScalar_apply, transpose_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      one_ne_zero, zero_ne_one, ↓reduceIte, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
      not_false_eq_true]
  · linear_combination hab
  · ring
  · ring
  · linear_combination hab

/-- Left orthogonality `Uᵀ * U = 1` of `finTwoHalmosScalar a b` whenever `a ^ 2 + b ^ 2 = 1` in a
commutative ring `R`. -/
theorem transpose_mul_finTwoHalmosScalar {R : Type*} [CommRing R] {a b : R}
    (hab : a ^ 2 + b ^ 2 = 1) :
    (finTwoHalmosScalar a b)ᵀ * finTwoHalmosScalar a b = 1 := by
  have hsymm : (finTwoHalmosScalar a b)ᵀ = finTwoHalmosScalar a b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hsymm]
  exact (hsymm ▸ finTwoHalmosScalar_mul_transpose hab)

/-- For every complex number `a : ℂ`, there exists `b : ℂ` satisfying `a ^ 2 + b ^ 2 = 1`. -/
theorem complex_exists_sq_add_sq_eq_one (a : ℂ) : ∃ b : ℂ, a ^ 2 + b ^ 2 = 1 := by
  obtain ⟨b, hb⟩ := IsAlgClosed.isSquare (1 - a ^ 2)
  exact ⟨b, by linear_combination -hb⟩

/-- Every `1 × 1` complex matrix `(a)` is a magic contraction with respect to the identity
involution (`IsTransposeMagicContraction`). -/
theorem isTransposeMagicContraction_complex_fin_one (a : ℂ) :
    IsTransposeMagicContraction (Matrix.of fun _ _ : Fin 1 ↦ a) := by
  obtain ⟨b, hab⟩ := complex_exists_sq_add_sq_eq_one a
  exact isTransposeMagicContraction_fin_one_of_sq_add_sq_eq_one hab

end ScalarMatricesAndCounterexamples

end Papers.arxiv_2209_12012
