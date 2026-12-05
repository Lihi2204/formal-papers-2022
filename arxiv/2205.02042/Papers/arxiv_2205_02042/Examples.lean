module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, Bharat Kumar, Deepmala, A. K.
   Das, "Solution of Tensor Complementarity Problem Using Homotopy Function", arXiv:2205.02042,
   https://arxiv.org/abs/2205.02042. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.Tensor
public import PaperLib.Optimization.Complementarity.ColumnCompetent
public import PaperLib.LinearAlgebra.StructuredTensor.Dominance
public import PaperLib.Optimization.Complementarity.Copositive
public import PaperLib.Optimization.Complementarity.TensorSymmetrization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Numerical Examples for Tensor Complementarity Problems (`arXiv:2205.02042`, Section 4)

Formal verification under standard Lean axioms of the six two-dimensional tensor complementarity
problems `TCP(A, q)` and their tensor-class classifications from Section 4 of Dutta, Kumar,
Deepmala, and Das (`arXiv:2205.02042`), using 0-indexed coordinates `0, 1 : Fin 2` corresponding
to 1-based indices `1, 2`:

1. **Example 1** (`example1_isColumnSufficientTensor`, `example1_residual`,
   `example1_isTCPSolution`): order-4 column sufficient tensor with exact solution
   `x = (2^{-1/3}, 2^{-1/3}) ≈ (0.7937, 0.7937)` and residual `w = (0, 0)`.
2. **Example 2** (`example2_isColumnCompetent`, `example2_not_isColumnAdequate`,
   `example2_not_exists_isTCPSolution`, `example2_iterate_residual`): order-3 column competent
   (not column adequate) tensor with `q = (-2, 1)` admitting no `TCP(A, q)` solution (`2 x₀ x₁ +
   x₁² - 2 ≥ 0` forces `x₁ > 0`, making `x₁ (2 x₀ x₁ + x₁² + 1) > 0`).
3. **Example 3** (`example3_isColumnAdequate`, `example3_residual`, `example3_isTCPSolution`):
   order-4 column adequate tensor with exact solution `x = (1, 2)` and residual `w = (0, 0)`.
4. **Example 4** (`example4_isP0Tensor`, `example4_residual`, `example4_isTCPSolution`):
   order-4 `P₀`-tensor with exact solution `x = (√2 c, c) ≈ (0.717516, 0.50735)` where
   `c = (4√2 + 2)^{-1/3}` and `w = (0, 0)`.
5. **Example 5** (`example5_isStrictlySemipositiveTensor`, `example5_isSemipositiveTensor`,
   `example5_not_strictlySemipositive_partialSymm_mat`, `example5_residual`,
   `example5_isTCPSolution`): order-3 strictly semipositive (hence semipositive) tensor whose
   partially symmetrized Jacobian matrix at `(1, 0)` fails strict semipositivity, with exact
   solution `x = (r / (1 + t), r t / (1 + t)) ≈ (0.901703, 0.3230419)` where `r = √(3/2)` and
   `t = (√21 - 1) / 10`, and residual `w = (0, 0)`.
6. **Example 6** (`example6_isSemipositiveTensor`, `example6_not_isStrictlySemipositiveTensor`,
   `example6_residual`, `example6_isTCPSolution`): order-3 semipositive (not strictly
   semipositive) tensor with exact solution `x = (√2, 0) ≈ (1.414214, 0)` and residual
   `w = (0, 1)`.

## Main declarations

- **Contraction bridge and tensor classes**: `vecContract_eq_tensorMulVec`,
  `IsColumnSufficientTensor`, `IsSemipositiveTensor`, `IsStrictlySemipositiveTensor`,
  `IsStrictlySemipositiveTensor.isSemipositiveTensor`
- **Example 1**: `example1Tensor`, `example1Vec`, `example1_isColumnSufficientTensor`,
  `example1_residual`, `example1_isTCPSolution`
- **Example 2**: `example2Tensor`, `example2Vec`, `example2_isColumnCompetent`,
  `example2_not_isColumnAdequate`, `example2_iterate_residual`, `example2_not_exists_isTCPSolution`
- **Example 3**: `example3Tensor`, `example3Vec`, `example3_isColumnAdequate`,
  `example3_residual`, `example3_isTCPSolution`
- **Example 4**: `example4Tensor`, `example4Vec`, `example4_isP0Tensor`, `example4_residual`,
  `example4_isTCPSolution`
- **Example 5**: `example5Tensor`, `example5Vec`, `example5_isStrictlySemipositiveTensor`,
  `example5_isSemipositiveTensor`, `example5_not_strictlySemipositive_partialSymm_mat`,
  `example5_residual`, `example5_isTCPSolution`
- **Example 6**: `example6Tensor`, `example6Vec`, `example6_isSemipositiveTensor`,
  `example6_not_isStrictlySemipositiveTensor`, `example6_residual`, `example6_isTCPSolution`

## Source correspondence

Anchored to `output.tex` (Section 4, Numerical Examples, lines
522–596, `\begin{examp}` 1–6).

## Formalization Notes

In Example 2 (`output.tex`, lines 536–547), `TCP(example2Tensor, example2Vec)` has no exact
solution (`example2_not_exists_isTCPSolution`); the paper's 51-iteration numerical iterate
`z = (1697.278, 0)` has residual `A z² + q = (-2, 1)` rather than `w = (0, 3)`.
-/

public section

namespace Papers.arxiv_2205_02042

open Complementarity Matrix

/-! ### Contraction Bridge and Structured Tensor Classes -/

private def equivConsSubFin {m n : ℕ} (hm : 1 ≤ m) :
    (Fin n × (Fin (m - 1) → Fin n)) ≃ (Fin m → Fin n) where
  toFun p := Fin.cons p.1 p.2 ∘ Fin.cast (Nat.sub_add_cancel hm).symm
  invFun idx := let idx' := idx ∘ Fin.cast (Nat.sub_add_cancel hm); (idx' 0, Fin.tail idx')
  left_inv p := by
    rcases p with ⟨i, α⟩
    exact Prod.ext rfl (funext fun j ↦ by simp [Function.comp_apply, Fin.tail])
  right_inv idx := funext fun j ↦ by
    simpa [Function.comp_apply] using congrFun
      (Fin.cons_self_tail (idx ∘ Fin.cast (Nat.sub_add_cancel hm)))
      (j.cast (Nat.sub_add_cancel hm).symm)

private lemma equivConsSubFin_zero {m n : ℕ} (hm : 1 ≤ m) (j : Fin n)
    (α : Fin (m - 1) → Fin n) :
    equivConsSubFin hm (j, α) ⟨0, hm⟩ = j := by
  simp only [equivConsSubFin, Equiv.coe_fn_mk, Function.comp_apply]
  have h0 : Fin.cast (Nat.sub_add_cancel hm).symm ⟨0, hm⟩ = (0 : Fin (m - 1 + 1)) :=
    Fin.ext rfl
  rw [h0, Fin.cons_zero]

private lemma prod_erase_equivConsSubFin {m n : ℕ} (hm : 1 ≤ m) (x : Fin n → ℝ)
    (j : Fin n) (α : Fin (m - 1) → Fin n) :
    (∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (equivConsSubFin hm (j, α) k)) =
      ∏ k : Fin (m - 1), x (α k) := by
  refine (Finset.prod_bij (fun (k : Fin (m - 1)) _ ↦ Fin.cast (Nat.sub_add_cancel hm) k.succ)
    (fun k _ ↦ Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp), Finset.mem_univ _⟩)
    (fun k₁ _ k₂ _ h ↦ Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
    (fun l hl ↦ ?_)
    (fun k _ ↦ ?_)).symm
  · have hne : (l : ℕ) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hl).1 (Fin.ext h0)
    exact ⟨⟨l.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
  · simp only [equivConsSubFin, Equiv.coe_fn_mk, Function.comp_apply]
    have hc : Fin.cast (Nat.sub_add_cancel hm).symm (Fin.cast (Nat.sub_add_cancel hm) k.succ) =
        k.succ := Fin.ext rfl
    rw [hc, Fin.cons_succ]

/-- Equivalence between `CubicTensor.vecContract` and `Complementarity.tensorMulVec`. -/
theorem vecContract_eq_tensorMulVec {m n : ℕ} (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    A.vecContract x = tensorMulVec A x := by
  by_cases hm : 1 ≤ m
  · ext i
    rw [CubicTensor.vecContract_apply_of_pos hm, tensorMulVec_apply hm,
      ← Equiv.sum_comp (equivConsSubFin hm)]
    simp only [Fintype.sum_prod_type, equivConsSubFin_zero]
    have hsum : ∀ j : Fin n,
        (∑ α : Fin (m - 1) → Fin n,
          if j = i then A (equivConsSubFin hm (j, α)) *
            ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (equivConsSubFin hm (j, α) k)
          else 0) =
        if j = i then ∑ α : Fin (m - 1) → Fin n,
          A (equivConsSubFin hm (j, α)) * ∏ k : Fin (m - 1), x (α k) else 0 := fun j ↦ by
      split_ifs with hji
      · refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [prod_erase_equivConsSubFin hm x j α]
      · simp
    simp only [hsum]
    rw [Finset.sum_eq_single i]
    · simp [equivConsSubFin]
    · intro j _ hj
      simp [hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · obtain rfl : m = 0 := by omega
    ext i
    simp [CubicTensor.vecContract_apply, tensorMulVec_zero_order]

/-- A real tensor `A` is **column sufficient** if `x i * (A x^{m - 1}) i ≤ 0` for all `i`
implies `x i * (A x^{m - 1}) i = 0` for all `i`. -/
def IsColumnSufficientTensor {m : ℕ} {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) : Prop :=
  ∀ x : ι → ℝ, (∀ i, x i * Complementarity.tensorMulVec A x i ≤ 0) →
    ∀ i, x i * Complementarity.tensorMulVec A x i = 0

/-- Definitional expansion of `IsColumnSufficientTensor`. -/
theorem isColumnSufficientTensor_def {m : ℕ} {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) :
    IsColumnSufficientTensor A ↔
      ∀ x : ι → ℝ, (∀ i, x i * Complementarity.tensorMulVec A x i ≤ 0) →
        ∀ i, x i * Complementarity.tensorMulVec A x i = 0 :=
  Iff.rfl

/-- Logical equivalence unfolding `IsColumnSufficientTensor`. -/
@[simp]
theorem isColumnSufficientTensor_iff {m : ℕ} {ι : Type*} [Fintype ι]
    {A : (Fin m → ι) → ℝ} :
    IsColumnSufficientTensor A ↔
      ∀ x : ι → ℝ, (∀ i, x i * Complementarity.tensorMulVec A x i ≤ 0) →
        ∀ i, x i * Complementarity.tensorMulVec A x i = 0 :=
  Iff.rfl

/-- A real tensor `A` is **semipositive** if every nonzero `x ≥ 0` admits a coordinate `i` with
`0 < x i` and `0 ≤ (A x^{m - 1}) i`. -/
def IsSemipositiveTensor {m : ℕ} {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) : Prop :=
  ∀ x ∈ Complementarity.nonnegOrthant ι, x ≠ 0 →
    ∃ i : ι, 0 < x i ∧ 0 ≤ Complementarity.tensorMulVec A x i

/-- Definitional expansion of `IsSemipositiveTensor`. -/
theorem isSemipositiveTensor_def {m : ℕ} {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) :
    IsSemipositiveTensor A ↔
      ∀ x ∈ Complementarity.nonnegOrthant ι, x ≠ 0 →
        ∃ i : ι, 0 < x i ∧ 0 ≤ Complementarity.tensorMulVec A x i :=
  Iff.rfl

/-- Logical equivalence unfolding `IsSemipositiveTensor`. -/
@[simp]
theorem isSemipositiveTensor_iff {m : ℕ} {ι : Type*} [Fintype ι] {A : (Fin m → ι) → ℝ} :
    IsSemipositiveTensor A ↔
      ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 →
        ∃ i : ι, 0 < x i ∧ 0 ≤ Complementarity.tensorMulVec A x i :=
  Iff.rfl

/-- A real tensor `A` is **strictly semipositive** if every nonzero `x ≥ 0` admits a coordinate
`i` with `0 < x i` and `0 < (A x^{m - 1}) i`. -/
def IsStrictlySemipositiveTensor {m : ℕ} {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) : Prop :=
  ∀ x ∈ Complementarity.nonnegOrthant ι, x ≠ 0 →
    ∃ i : ι, 0 < x i ∧ 0 < Complementarity.tensorMulVec A x i

/-- Definitional expansion of `IsStrictlySemipositiveTensor`. -/
theorem isStrictlySemipositiveTensor_def {m : ℕ} {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) :
    IsStrictlySemipositiveTensor A ↔
      ∀ x ∈ Complementarity.nonnegOrthant ι, x ≠ 0 →
        ∃ i : ι, 0 < x i ∧ 0 < Complementarity.tensorMulVec A x i :=
  Iff.rfl

/-- Logical equivalence unfolding `IsStrictlySemipositiveTensor`. -/
@[simp]
theorem isStrictlySemipositiveTensor_iff {m : ℕ} {ι : Type*} [Fintype ι]
    {A : (Fin m → ι) → ℝ} :
    IsStrictlySemipositiveTensor A ↔
      ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 →
        ∃ i : ι, 0 < x i ∧ 0 < Complementarity.tensorMulVec A x i :=
  Iff.rfl

/-- Every strictly semipositive tensor is semipositive. -/
theorem IsStrictlySemipositiveTensor.isSemipositiveTensor {m : ℕ} {ι : Type*} [Fintype ι]
    {A : (Fin m → ι) → ℝ} (hA : IsStrictlySemipositiveTensor A) : IsSemipositiveTensor A :=
  fun x hx hne ↦ let ⟨i, hxi, hAi⟩ := hA x hx hne; ⟨i, hxi, hAi.le⟩

/-! ### Contraction Expansion Helpers on `Fin 2` -/

private def fin2PairEquiv : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) where
  toFun p := ![p.1, p.2]
  invFun α := (α 0, α 1)
  left_inv p := by rcases p with ⟨a, b⟩; rfl
  right_inv α := funext fun j ↦ by fin_cases j <;> rfl

private def fin2TripleEquiv : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun α := (α 0, α 1, α 2)
  left_inv p := by rcases p with ⟨a, b, c⟩; rfl
  right_inv α := funext fun j ↦ by fin_cases j <;> rfl

private def fin2PermEquiv : Fin 2 ≃ Equiv.Perm (Fin 2) where
  toFun a := if a = 0 then 1 else Equiv.swap 0 1
  invFun σ := σ 0
  left_inv a := by fin_cases a <;> rfl
  right_inv σ := by
    ext i
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have h0_lt := (σ 0).isLt
    have h1_lt := (σ 1).isLt
    rcases (by omega : (σ 0 : ℕ) = 0 ∨ (σ 0 : ℕ) = 1) with h0 | h0
    · have hs0 : σ 0 = 0 := Fin.ext h0
      have hs1 : σ 1 = 1 := Fin.ext (by omega)
      simp only [hs0, ↓reduceIte, Equiv.Perm.coe_one, id_eq]
      rcases (by omega : (i : ℕ) = 0 ∨ (i : ℕ) = 1) with hi | hi
      · rw [show i = 0 from Fin.ext hi, hs0]
      · rw [show i = 1 from Fin.ext hi, hs1]
    · have hs0 : σ 0 = 1 := Fin.ext h0
      have hs1 : σ 1 = 0 := Fin.ext (by omega)
      simp only [hs0, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rcases (by omega : (i : ℕ) = 0 ∨ (i : ℕ) = 1) with hi | hi
      · rw [show i = 0 from Fin.ext hi, hs0]; rfl
      · rw [show i = 1 from Fin.ext hi, hs1]; rfl

private lemma partialSymmetrize_order3_fin2 (A : (Fin 3 → Fin 2) → ℝ) (i j k : Fin 2) :
    partialSymmetrize A ![i, j, k] = (1 / 2 : ℝ) * (A ![i, j, k] + A ![i, k, j]) := by
  rw [partialSymmetrize_apply (by decide : 1 ≤ 3), ← Equiv.sum_comp fin2PermEquiv,
    Fin.sum_univ_two]
  have hid0 :
      (Fin.cons (![i, j, k] (Fin.cast (Nat.sub_add_cancel (by decide : 1 ≤ 3)) 0))
          (fun l ↦ ![i, j, k]
            (Fin.cast (Nat.sub_add_cancel (by decide : 1 ≤ 3)) (fin2PermEquiv 0 l).succ)) ∘
        Fin.cast (Nat.sub_add_cancel (by decide : 1 ≤ 3)).symm) = ![i, j, k] :=
    funext fun a ↦ by fin_cases a <;> rfl
  have hid1 :
      (Fin.cons (![i, j, k] (Fin.cast (Nat.sub_add_cancel (by decide : 1 ≤ 3)) 0))
          (fun l ↦ ![i, j, k]
            (Fin.cast (Nat.sub_add_cancel (by decide : 1 ≤ 3)) (fin2PermEquiv 1 l).succ)) ∘
        Fin.cast (Nat.sub_add_cancel (by decide : 1 ≤ 3)).symm) = ![i, k, j] :=
    funext fun a ↦ by fin_cases a <;> rfl
  simp only [hid0, hid1]
  norm_num

private lemma tensorMulMat_order3_fin2 (A : (Fin 3 → Fin 2) → ℝ) (x : Fin 2 → ℝ) (i j : Fin 2) :
    tensorMulMat A x i j = A ![i, j, 0] * x 0 + A ![i, j, 1] * x 1 := by
  rw [tensorMulMat_apply (by decide : 2 ≤ 3)]
  let e : Fin 2 ≃ (Fin 1 → Fin 2) :=
    ⟨fun a _ ↦ a, fun α ↦ α 0, fun _ ↦ rfl, fun α ↦ funext fun k ↦ by fin_cases k; rfl⟩
  rw [← Equiv.sum_comp e, Fin.sum_univ_two]
  have hidx : ∀ (a : Fin 2) (h : 3 = 3 - 2 + 1 + 1),
      (Fin.cons i (Fin.cons j (fun _ : Fin 1 ↦ a)) ∘ Fin.cast h) = ![i, j, a] := fun a _ ↦
    funext fun k ↦ by fin_cases k <;> rfl
  simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  rw [hidx 0, hidx 1]

private lemma tensorMulVec_order3_fin2 (A : (Fin 3 → Fin 2) → ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    tensorMulVec A x i =
      A ![i, 0, 0] * (x 0 * x 0) + A ![i, 0, 1] * (x 0 * x 1) +
        A ![i, 1, 0] * (x 1 * x 0) + A ![i, 1, 1] * (x 1 * x 1) := by
  rw [tensorMulVec_apply (by decide : 1 ≤ 3), ← Equiv.sum_comp fin2PairEquiv]
  have hidx : ∀ a b : Fin 2,
      (Fin.cons i ![a, b] ∘
        Fin.cast (Nat.sub_add_cancel (by decide : 1 ≤ 3)).symm) = ![i, a, b] := fun a b ↦
    funext fun j ↦ by fin_cases j <;> rfl
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.prod_univ_succ, Fin.prod_univ_zero,
    fin2PairEquiv, Equiv.coe_fn_mk, hidx, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.succ_zero_eq_one, mul_one]
  ring

private lemma tensorMulVec_order4_fin2 (A : (Fin 4 → Fin 2) → ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    tensorMulVec A x i =
      A ![i, 0, 0, 0] * (x 0 * x 0 * x 0) + A ![i, 0, 0, 1] * (x 0 * x 0 * x 1) +
        A ![i, 0, 1, 0] * (x 0 * x 1 * x 0) + A ![i, 0, 1, 1] * (x 0 * x 1 * x 1) +
        A ![i, 1, 0, 0] * (x 1 * x 0 * x 0) + A ![i, 1, 0, 1] * (x 1 * x 0 * x 1) +
        A ![i, 1, 1, 0] * (x 1 * x 1 * x 0) + A ![i, 1, 1, 1] * (x 1 * x 1 * x 1) := by
  rw [tensorMulVec_apply (by decide : 1 ≤ 4), ← Equiv.sum_comp fin2TripleEquiv]
  have hidx : ∀ a b c : Fin 2,
      (Fin.cons i ![a, b, c] ∘
        Fin.cast (Nat.sub_add_cancel (by decide : 1 ≤ 4)).symm) = ![i, a, b, c] := fun a b c ↦
    funext fun j ↦ by fin_cases j <;> rfl
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.prod_univ_succ, Fin.prod_univ_zero,
    fin2TripleEquiv, Equiv.coe_fn_mk, hidx, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.vecHead,
    Matrix.vecTail, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, mul_one]
  ring

/-! ### Example 1 (`output.tex`, Section 4, Example 1) -/

/-- Order-4 dimension-2 tensor `A ∈ T_{4,2}` with `a_{1112} = -2`, `a_{2111} = 1`, `a_{2222} = 1`,
and all other entries `0`. -/
@[expose] def example1Tensor : (Fin 4 → Fin 2) → ℝ := fun α ↦
  if α = ![0, 0, 0, 1] then -2
  else if α = ![1, 0, 0, 0] ∨ α = ![1, 1, 1, 1] then 1
  else 0

theorem example1Tensor_def :
    example1Tensor = fun α ↦
      if α = ![0, 0, 0, 1] then -2
      else if α = ![1, 0, 0, 0] ∨ α = ![1, 1, 1, 1] then 1
      else 0 := rfl

@[simp] theorem example1Tensor_apply (α : Fin 4 → Fin 2) :
    example1Tensor α =
      if α = ![0, 0, 0, 1] then -2
      else if α = ![1, 0, 0, 0] ∨ α = ![1, 1, 1, 1] then 1
      else 0 := rfl

/-- Right-hand side vector `q = (1, -1)ᵀ` paired with `example1Tensor`. -/
@[expose] def example1Vec : Fin 2 → ℝ := ![1, -1]

theorem example1Vec_def : example1Vec = ![1, -1] := rfl

@[simp] theorem example1Vec_apply (i : Fin 2) : example1Vec i = (![1, -1] : Fin 2 → ℝ) i := rfl

private lemma tensorMulVec_example1Tensor (x : Fin 2 → ℝ) :
    tensorMulVec example1Tensor x 0 = -2 * x 0 ^ 2 * x 1 ∧
      tensorMulVec example1Tensor x 1 = x 0 ^ 3 + x 1 ^ 3 := by
  constructor
  · rw [tensorMulVec_order4_fin2]
    norm_num [example1Tensor]
    ring
  · rw [tensorMulVec_order4_fin2]
    norm_num [example1Tensor]
    ring

/-- `example1Tensor` is a column sufficient tensor. -/
theorem example1_isColumnSufficientTensor : IsColumnSufficientTensor example1Tensor := by
  rw [isColumnSufficientTensor_iff]
  intro x hx
  have hmul := tensorMulVec_example1Tensor x
  have h0 : x 0 * (-2 * x 0 ^ 2 * x 1) ≤ 0 := by simpa [hmul.1] using hx 0
  have h1 : x 1 * (x 0 ^ 3 + x 1 ^ 3) ≤ 0 := by simpa [hmul.2] using hx 1
  have hprod : 0 ≤ x 0 ^ 3 * x 1 := by linarith
  have hpow4 : (x 1 ^ 2) ^ 2 ≤ 0 := by linarith
  have hpow4_eq : (x 1 ^ 2) ^ 2 = 0 := le_antisymm hpow4 (sq_nonneg (x 1 ^ 2))
  have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (sq_eq_zero_iff.mp hpow4_eq)
  rw [Fin.forall_fin_two]
  constructor
  · simp [hmul.1, hx1]
  · simp [hmul.2, hx1]

/-- Exact residual `w = A z³ + q = 0` at `z = (2^{-1/3}, 2^{-1/3})` for
`(example1Tensor, example1Vec)`. -/
theorem example1_residual :
    tensorMulVec example1Tensor ![((2 : ℝ) ^ (-(1 : ℝ) / 3)), ((2 : ℝ) ^ (-(1 : ℝ) / 3))] +
        example1Vec = 0 := by
  set c : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 3)
  have hc_cube : c ^ 3 = 1 / 2 := by
    rw [← Real.rpow_natCast c 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hmul := tensorMulVec_example1Tensor ![c, c]
  ext i
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · simp only [Pi.add_apply, Pi.zero_apply, hmul.1, example1Vec_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h0 : -2 * c ^ 2 * c + 1 = -2 * c ^ 3 + 1 := by ring
    linarith
  · simp only [Pi.add_apply, Pi.zero_apply, hmul.2, example1Vec_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith

/-- For `example1Tensor` and `example1Vec`, `z = (2^{-1/3}, 2^{-1/3})` is an exact
solution of `TCP(example1Tensor, example1Vec)` with residual `w = (0, 0)`. -/
theorem example1_isTCPSolution :
    IsTCPSolution example1Tensor example1Vec
      ![((2 : ℝ) ^ (-(1 : ℝ) / 3)), ((2 : ℝ) ^ (-(1 : ℝ) / 3))] := by
  set c : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 3)
  have hc_nonneg : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
  rw [isTCPSolution_iff, example1_residual, Fin.forall_fin_two, Fin.forall_fin_two,
    Fin.forall_fin_two]
  simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_zero, le_refl, and_self, and_true]
  exact hc_nonneg

/-! ### Example 2 (`output.tex`, Section 4, Example 2) -/

/-- Order-3 dimension-2 tensor `A ∈ T_{3,2}`: `a_{112} = a_{121} = a_{122} = 1`,
`a_{212} = a_{221} = a_{222} = 1`, and `a_{111} = a_{211} = 0`. -/
@[expose] def example2Tensor : (Fin 3 → Fin 2) → ℝ := fun α ↦
  if α = ![0, 0, 1] ∨ α = ![0, 1, 0] ∨ α = ![0, 1, 1] ∨
      α = ![1, 0, 1] ∨ α = ![1, 1, 0] ∨ α = ![1, 1, 1] then 1
  else 0

theorem example2Tensor_def :
    example2Tensor = fun α ↦
      if α = ![0, 0, 1] ∨ α = ![0, 1, 0] ∨ α = ![0, 1, 1] ∨
          α = ![1, 0, 1] ∨ α = ![1, 1, 0] ∨ α = ![1, 1, 1] then 1
      else 0 := rfl

@[simp] theorem example2Tensor_apply (α : Fin 3 → Fin 2) :
    example2Tensor α =
      if α = ![0, 0, 1] ∨ α = ![0, 1, 0] ∨ α = ![0, 1, 1] ∨
          α = ![1, 0, 1] ∨ α = ![1, 1, 0] ∨ α = ![1, 1, 1] then 1
      else 0 := rfl

/-- Right-hand side vector `q = (-2, 1)ᵀ` associated with `example2Tensor`. -/
@[expose] def example2Vec : Fin 2 → ℝ := ![-2, 1]

theorem example2Vec_def : example2Vec = ![-2, 1] := rfl

@[simp] theorem example2Vec_apply (i : Fin 2) : example2Vec i = (![-2, 1] : Fin 2 → ℝ) i := rfl

private lemma tensorMulVec_example2Tensor (x : Fin 2 → ℝ) :
    tensorMulVec example2Tensor x 0 = 2 * x 0 * x 1 + x 1 ^ 2 ∧
      tensorMulVec example2Tensor x 1 = 2 * x 0 * x 1 + x 1 ^ 2 := by
  constructor
  · rw [tensorMulVec_order3_fin2]
    norm_num [example2Tensor]
    ring
  · rw [tensorMulVec_order3_fin2]
    norm_num [example2Tensor]
    ring

/-- `example2Tensor` is a column competent tensor. -/
theorem example2_isColumnCompetent : CubicTensor.IsColumnCompetent example2Tensor := by
  rw [CubicTensor.isColumnCompetent_iff]
  intro x hx
  have hmul := tensorMulVec_example2Tensor x
  have h1 := hx 1
  rw [vecContract_eq_tensorMulVec, hmul.2] at h1
  have hu : 2 * x 0 * x 1 + x 1 ^ 2 = 0 := by
    rcases mul_eq_zero.mp h1 with hx1 | hu
    · simp [hx1]
    · exact hu
  ext i
  rw [vecContract_eq_tensorMulVec]
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · simp [hmul.1, hu]
  · simp [hmul.2, hu]

/-- `example2Tensor` is not column adequate, witnessed by `x = (0, -1)`. -/
theorem example2_not_isColumnAdequate : ¬ CubicTensor.IsColumnAdequate example2Tensor := by
  rw [CubicTensor.isColumnAdequate_iff]
  intro h
  have hmul := tensorMulVec_example2Tensor ![0, -1]
  have hle : ∀ i : Fin 2,
      (![0, -1] : Fin 2 → ℝ) i * CubicTensor.vecContract example2Tensor ![0, -1] i ≤ 0 := by
    rw [Fin.forall_fin_two, vecContract_eq_tensorMulVec]
    constructor
    · simp [hmul.1]
    · simp [hmul.2]
  have h0 := congrFun (h ![0, -1] hle) 0
  rw [vecContract_eq_tensorMulVec, hmul.1] at h0
  norm_num at h0

/-- Unsolvability of `TCP(example2Tensor, example2Vec)`:
`(A x² + q)₀ = 2 x₀ x₁ + x₁² - 2 ≥ 0` forces `x₁ > 0`, which contradicts
`x₁ (A x² + q)₁ = x₁ (2 x₀ x₁ + x₁² + 1) = 0`. -/
theorem example2_not_exists_isTCPSolution :
    ¬ ∃ x, IsTCPSolution example2Tensor example2Vec x := by
  rintro ⟨x, hx⟩
  rw [isTCPSolution_iff] at hx
  rcases hx with ⟨hx_nn, hw_nn, hcomp⟩
  have hmul := tensorMulVec_example2Tensor x
  have hw0 : 0 ≤ 2 * x 0 * x 1 + x 1 ^ 2 + -2 := by
    simpa [Pi.add_apply, hmul.1, example2Vec_apply] using hw_nn 0
  have hx1_ne : x 1 ≠ 0 := fun h0 ↦ by
    rw [h0] at hw0
    linarith
  have hx1_pos : 0 < x 1 := lt_of_le_of_ne (hx_nn 1) hx1_ne.symm
  have hc1 : x 1 * (2 * x 0 * x 1 + x 1 ^ 2 + 1) = 0 := by
    simpa [Pi.add_apply, hmul.2, example2Vec_apply] using hcomp 1
  rcases mul_eq_zero.mp hc1 with h1 | h2
  · exact hx1_ne h1
  · linarith

/-- At `z = (1697.278, 0)`, the exact residual `A z² + q` for `(example2Tensor, example2Vec)`
equals `(-2, 1)` rather than `(0, 3)`. -/
theorem example2_iterate_residual :
    tensorMulVec example2Tensor ![(1697.278 : ℝ), 0] + example2Vec = ![(-2 : ℝ), 1] ∧
      tensorMulVec example2Tensor ![(1697.278 : ℝ), 0] + example2Vec ≠ ![(0 : ℝ), 3] := by
  have hmul := tensorMulVec_example2Tensor ![(1697.278 : ℝ), 0]
  have hres : tensorMulVec example2Tensor ![(1697.278 : ℝ), 0] + example2Vec = ![(-2 : ℝ), 1] := by
    ext i
    fin_cases i <;>
      simp [Pi.add_apply, hmul.1, hmul.2, example2Vec_apply]
  refine ⟨hres, ?_⟩
  rw [hres]
  intro heq
  have h0 := congrFun heq 0
  norm_num at h0

/-! ### Example 3 (`output.tex`, Section 4, Example 3) -/

/-- Order-4 dimension-2 tensor `A ∈ T_{4,2}` with `a_{1111} = 1`, `a_{1112} = -1`, `a_{2111} = 1`,
and all other entries `0`. -/
@[expose] def example3Tensor : (Fin 4 → Fin 2) → ℝ := fun α ↦
  if α = ![0, 0, 0, 1] then -1
  else if α = ![0, 0, 0, 0] ∨ α = ![1, 0, 0, 0] then 1
  else 0

theorem example3Tensor_def :
    example3Tensor = fun α ↦
      if α = ![0, 0, 0, 1] then -1
      else if α = ![0, 0, 0, 0] ∨ α = ![1, 0, 0, 0] then 1
      else 0 := rfl

@[simp] theorem example3Tensor_apply (α : Fin 4 → Fin 2) :
    example3Tensor α =
      if α = ![0, 0, 0, 1] then -1
      else if α = ![0, 0, 0, 0] ∨ α = ![1, 0, 0, 0] then 1
      else 0 := rfl

/-- Right-hand side vector `q = (1, -1)ᵀ` paired with `example3Tensor`. -/
@[expose] def example3Vec : Fin 2 → ℝ := ![1, -1]

theorem example3Vec_def : example3Vec = ![1, -1] := rfl

@[simp] theorem example3Vec_apply (i : Fin 2) : example3Vec i = (![1, -1] : Fin 2 → ℝ) i := rfl

private lemma tensorMulVec_example3Tensor (x : Fin 2 → ℝ) :
    tensorMulVec example3Tensor x 0 = x 0 ^ 3 - x 0 ^ 2 * x 1 ∧
      tensorMulVec example3Tensor x 1 = x 0 ^ 3 := by
  constructor
  · rw [tensorMulVec_order4_fin2]
    norm_num [example3Tensor]
    ring
  · rw [tensorMulVec_order4_fin2]
    norm_num [example3Tensor]
    ring

/-- `example3Tensor` is a column adequate tensor. -/
theorem example3_isColumnAdequate : CubicTensor.IsColumnAdequate example3Tensor := by
  rw [CubicTensor.isColumnAdequate_iff]
  intro x hx
  have hmul := tensorMulVec_example3Tensor x
  have h0 := hx 0
  rw [vecContract_eq_tensorMulVec, hmul.1] at h0
  have h1 := hx 1
  rw [vecContract_eq_tensorMulVec, hmul.2] at h1
  have hsum : (x 0 ^ 2) ^ 2 ≤ 0 := by linarith
  have hsum_eq : (x 0 ^ 2) ^ 2 = 0 := le_antisymm hsum (sq_nonneg (x 0 ^ 2))
  have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (sq_eq_zero_iff.mp hsum_eq)
  ext i
  rw [vecContract_eq_tensorMulVec]
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · simp [hmul.1, hx0]
  · simp [hmul.2, hx0]

/-- Residual vector `w = A z³ + q = 0` at `z = (1, 2)` for `(example3Tensor, example3Vec)`. -/
theorem example3_residual :
    tensorMulVec example3Tensor ![1, 2] + example3Vec = 0 := by
  have hmul := tensorMulVec_example3Tensor ![1, 2]
  ext i
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · simp only [Pi.add_apply, Pi.zero_apply, hmul.1, example3Vec_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · simp only [Pi.add_apply, Pi.zero_apply, hmul.2, example3Vec_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num

/-- Exact solution `z = (1, 2)` of `TCP(example3Tensor, example3Vec)` with residual
`w = (0, 0)`. -/
theorem example3_isTCPSolution :
    IsTCPSolution example3Tensor example3Vec ![1, 2] := by
  rw [isTCPSolution_iff, example3_residual, Fin.forall_fin_two, Fin.forall_fin_two,
    Fin.forall_fin_two]
  simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_zero, le_refl, and_self, and_true]
  norm_num

/-! ### Example 4 (`output.tex`, Section 4, Example 4) -/

/-- Order-4 dimension-2 `P₀`-tensor `A ∈ T_{4,2}` with `a_{1111} = 2`, `a_{1112} = 1`,
`a_{2122} = 4`, `a_{2222} = 2`, and all other entries `0`. -/
@[expose] def example4Tensor : (Fin 4 → Fin 2) → ℝ := fun α ↦
  if α = ![0, 0, 0, 0] ∨ α = ![1, 1, 1, 1] then 2
  else if α = ![0, 0, 0, 1] then 1
  else if α = ![1, 0, 1, 1] then 4
  else 0

theorem example4Tensor_def :
    example4Tensor = fun α ↦
      if α = ![0, 0, 0, 0] ∨ α = ![1, 1, 1, 1] then 2
      else if α = ![0, 0, 0, 1] then 1
      else if α = ![1, 0, 1, 1] then 4
      else 0 := rfl

@[simp] theorem example4Tensor_apply (α : Fin 4 → Fin 2) :
    example4Tensor α =
      if α = ![0, 0, 0, 0] ∨ α = ![1, 1, 1, 1] then 2
      else if α = ![0, 0, 0, 1] then 1
      else if α = ![1, 0, 1, 1] then 4
      else 0 := rfl

/-- Right-hand side vector `q = (-1, -1)ᵀ` paired with `example4Tensor`. -/
@[expose] def example4Vec : Fin 2 → ℝ := ![-1, -1]

theorem example4Vec_def : example4Vec = ![-1, -1] := rfl

@[simp] theorem example4Vec_apply (i : Fin 2) : example4Vec i = (![-1, -1] : Fin 2 → ℝ) i := rfl

private lemma tensorMulVec_example4Tensor (x : Fin 2 → ℝ) :
    tensorMulVec example4Tensor x 0 = 2 * x 0 ^ 3 + x 0 ^ 2 * x 1 ∧
      tensorMulVec example4Tensor x 1 = 4 * x 0 * x 1 ^ 2 + 2 * x 1 ^ 3 := by
  constructor
  · rw [tensorMulVec_order4_fin2]
    norm_num [example4Tensor]
    ring
  · rw [tensorMulVec_order4_fin2]
    norm_num [example4Tensor]
    ring

/-- `example4Tensor` is a `P₀`-tensor. -/
theorem example4_isP0Tensor : CubicTensor.IsP0Tensor example4Tensor := by
  rw [CubicTensor.isP0Tensor_iff]
  intro x hx_ne
  have hmul := tensorMulVec_example4Tensor x
  by_cases hx0 : x 0 = 0
  · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx_ne (funext fun i ↦ by fin_cases i <;> assumption)
    refine ⟨1, hx1, ?_⟩
    rw [vecContract_eq_tensorMulVec, hmul.2, hx0]
    nlinarith [sq_nonneg (x 1 ^ 2)]
  · by_cases hx1 : x 1 = 0
    · refine ⟨0, hx0, ?_⟩
      rw [vecContract_eq_tensorMulVec, hmul.1, hx1]
      nlinarith [sq_nonneg (x 0 ^ 2)]
    · by_contra hno
      push Not at hno
      have h0 := hno 0 hx0
      rw [vecContract_eq_tensorMulVec, hmul.1] at h0
      have h1 := hno 1 hx1
      rw [vecContract_eq_tensorMulVec, hmul.2] at h1
      have h0' : x 0 ^ 2 * (x 0 * (2 * x 0 + x 1)) < 0 := by linarith
      have h1' : (2 * x 1 ^ 2) * (x 1 * (2 * x 0 + x 1)) < 0 := by linarith
      have ha : x 0 * (2 * x 0 + x 1) < 0 := by nlinarith [sq_pos_of_ne_zero hx0]
      have hb : x 1 * (2 * x 0 + x 1) < 0 := by nlinarith [sq_pos_of_ne_zero hx1]
      nlinarith [sq_nonneg (2 * x 0 + x 1)]

/-- Residual vector `w = A z³ + q = 0` at the exact solution of Example 4. -/
theorem example4_residual :
    let c := (4 * Real.sqrt 2 + 2) ^ (-(1 : ℝ) / 3)
    tensorMulVec example4Tensor ![Real.sqrt 2 * c, c] + example4Vec = 0 := by
  dsimp only
  set s : ℝ := Real.sqrt 2
  set b : ℝ := 4 * s + 2
  set c : ℝ := b ^ (-(1 : ℝ) / 3)
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb_pos : 0 < b := by positivity
  have hc_cube : c ^ 3 = b⁻¹ := by
    rw [← Real.rpow_natCast c 3, ← Real.rpow_mul hb_pos.le]
    norm_num [Real.rpow_neg_one]
  have hbc : b * c ^ 3 = 1 := by
    rw [hc_cube, mul_inv_cancel₀ hb_pos.ne']
  have hmul := tensorMulVec_example4Tensor ![s * c, c]
  ext i
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · simp only [Pi.add_apply, Pi.zero_apply, hmul.1, example4Vec_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hid : 2 * (s * c) ^ 3 + (s * c) ^ 2 * c = (2 * s * s ^ 2 + s ^ 2) * c ^ 3 := by ring
    rw [hid, hs_sq]
    have hid2 : (2 * s * 2 + 2) * c ^ 3 = b * c ^ 3 := by simp only [b]; ring
    rw [hid2, hbc]
    ring
  · simp only [Pi.add_apply, Pi.zero_apply, hmul.2, example4Vec_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hid : 4 * (s * c) * c ^ 2 + 2 * c ^ 3 = b * c ^ 3 := by simp only [b]; ring
    rw [hid, hbc]
    ring

/-- For `c = (4√2 + 2)^{-1/3}`, `z = (√2 c, c)` is an exact solution of
`TCP(example4Tensor, example4Vec)` with `w = (0, 0)`. -/
theorem example4_isTCPSolution :
    let c := (4 * Real.sqrt 2 + 2) ^ (-(1 : ℝ) / 3)
    IsTCPSolution example4Tensor example4Vec ![Real.sqrt 2 * c, c] := by
  dsimp only
  set s : ℝ := Real.sqrt 2
  set b : ℝ := 4 * s + 2
  set c : ℝ := b ^ (-(1 : ℝ) / 3)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg 2
  have hb_pos : 0 < b := by positivity
  have hc_nonneg : 0 ≤ c := Real.rpow_nonneg hb_pos.le _
  have hres := example4_residual
  dsimp only at hres
  rw [isTCPSolution_iff, hres, Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_zero, le_refl, and_self, and_true]
  exact ⟨mul_nonneg hs_nonneg hc_nonneg, hc_nonneg⟩

/-! ### Example 5 (`output.tex`, Section 4, Example 5) -/

/-- Order-3 dimension-2 strictly semipositive tensor `A ∈ T_{3,2}` with
`a_{111} = a_{122} = a_{222} = 1`, `a_{121} = 2`, `a_{211} = a_{221} = -1`, and others `0`. -/
@[expose] def example5Tensor : (Fin 3 → Fin 2) → ℝ := fun α ↦
  if α = ![0, 0, 0] ∨ α = ![0, 1, 1] ∨ α = ![1, 1, 1] then 1
  else if α = ![0, 1, 0] then 2
  else if α = ![1, 0, 0] ∨ α = ![1, 1, 0] then -1
  else 0

theorem example5Tensor_def :
    example5Tensor = fun α ↦
      if α = ![0, 0, 0] ∨ α = ![0, 1, 1] ∨ α = ![1, 1, 1] then 1
      else if α = ![0, 1, 0] then 2
      else if α = ![1, 0, 0] ∨ α = ![1, 1, 0] then -1
      else 0 := rfl

@[simp] theorem example5Tensor_apply (α : Fin 3 → Fin 2) :
    example5Tensor α =
      if α = ![0, 0, 0] ∨ α = ![0, 1, 1] ∨ α = ![1, 1, 1] then 1
      else if α = ![0, 1, 0] then 2
      else if α = ![1, 0, 0] ∨ α = ![1, 1, 0] then -1
      else 0 := rfl

/-- Right-hand side vector `q = (-1.5, 1)ᵀ` paired with `example5Tensor`. -/
@[expose] noncomputable def example5Vec : Fin 2 → ℝ := ![-(3 / 2), 1]

theorem example5Vec_def : example5Vec = ![-(3 / 2), 1] := rfl

@[simp] theorem example5Vec_apply (i : Fin 2) :
    example5Vec i = (![-(3 / 2), 1] : Fin 2 → ℝ) i := rfl

private lemma tensorMulVec_example5Tensor (x : Fin 2 → ℝ) :
    tensorMulVec example5Tensor x 0 = x 0 ^ 2 + 2 * x 0 * x 1 + x 1 ^ 2 ∧
      tensorMulVec example5Tensor x 1 = -x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2 := by
  constructor
  · rw [tensorMulVec_order3_fin2]
    norm_num [example5Tensor]
    ring
  · rw [tensorMulVec_order3_fin2]
    norm_num [example5Tensor]
    ring

/-- `example5Tensor` is a strictly semipositive tensor. -/
theorem example5_isStrictlySemipositiveTensor :
    IsStrictlySemipositiveTensor example5Tensor := by
  rw [isStrictlySemipositiveTensor_iff]
  intro x hx hx_ne
  have hmul := tensorMulVec_example5Tensor x
  by_cases hx0 : 0 < x 0
  · refine ⟨0, hx0, ?_⟩
    rw [hmul.1]
    have hsq : x 0 ^ 2 + 2 * x 0 * x 1 + x 1 ^ 2 = (x 0 + x 1) ^ 2 := by ring
    rw [hsq]
    exact sq_pos_of_pos (add_pos_of_pos_of_nonneg hx0 (hx 1))
  · have hx0_zero : x 0 = 0 := le_antisymm (not_lt.mp hx0) (hx 0)
    have hx1_ne : x 1 ≠ 0 := fun h1 ↦ hx_ne (funext fun i ↦ by fin_cases i <;> assumption)
    have hx1_pos : 0 < x 1 := lt_of_le_of_ne (hx 1) hx1_ne.symm
    refine ⟨1, hx1_pos, ?_⟩
    rw [hmul.2, hx0_zero]
    nlinarith [sq_pos_of_pos hx1_pos]

/-- `example5Tensor` is a semipositive tensor. -/
theorem example5_isSemipositiveTensor : IsSemipositiveTensor example5Tensor :=
  example5_isStrictlySemipositiveTensor.isSemipositiveTensor

/-- At `x = (1, 0)`, the partially symmetrized Jacobian matrix
`tensorMulMat (partialSymmetrize example5Tensor) ![1, 0]` sends `y = (0, 1)` to second coordinate
`-1 / 2 < 0`, so it fails strict semipositivity (and hence `example5Tensor` is not strong
strictly semipositive). -/
theorem example5_not_strictlySemipositive_partialSymm_mat :
    (tensorMulMat (partialSymmetrize example5Tensor) ![1, 0] *ᵥ ![0, 1]) 1 = -(1 / 2) ∧
      (tensorMulMat (partialSymmetrize example5Tensor) ![1, 0] *ᵥ ![0, 1]) 1 < 0 ∧
      ¬ IsStrictlySemipositiveTensor
        (tensorOfMatrix (tensorMulMat (partialSymmetrize example5Tensor) ![1, 0])) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := tensorMulMat (partialSymmetrize example5Tensor) ![1, 0]
  have hM11 : M 1 1 = -(1 / 2) := by
    change tensorMulMat (partialSymmetrize example5Tensor) ![1, 0] 1 1 = -(1 / 2)
    rw [tensorMulMat_order3_fin2, partialSymmetrize_order3_fin2, partialSymmetrize_order3_fin2]
    norm_num [example5Tensor]
  have hmul1 : (M *ᵥ ![0, 1]) 1 = -(1 / 2) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_add, mul_one, hM11]
  refine ⟨hmul1, by linarith, ?_⟩
  rw [isStrictlySemipositiveTensor_iff]
  intro h
  have hne : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun heq ↦ by simpa using congrFun heq 1
  obtain ⟨i, hxi, hMi⟩ := h ![0, 1] (fun j ↦ by fin_cases j <;> norm_num) hne
  rw [tensorMulVec_tensorOfMatrix] at hMi
  rcases (by omega : (i : ℕ) = 0 ∨ (i : ℕ) = 1) with hi | hi
  · rw [show i = 0 from Fin.ext hi] at hxi
    norm_num at hxi
  · rw [show i = 1 from Fin.ext hi] at hMi
    change 0 < (M *ᵥ ![0, 1]) 1 at hMi
    linarith

/-- Residual vector `w = A z² + q = 0` at the exact solution of Example 5. -/
theorem example5_residual :
    let r := Real.sqrt (3 / 2)
    let t := (Real.sqrt 21 - 1) / 10
    tensorMulVec example5Tensor ![r / (1 + t), r * t / (1 + t)] + example5Vec = 0 := by
  dsimp only
  set r : ℝ := Real.sqrt (3 / 2)
  set s21 : ℝ := Real.sqrt 21
  set t : ℝ := (s21 - 1) / 10
  have hr_sq : r ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hs21_sq : s21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have ht_pos : 0 < t := by
    have hlt : (1 : ℝ) < s21 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simp only [t]
    linarith
  have h1t_pos : 0 < 1 + t := by linarith
  have ht_quad : 5 * t ^ 2 + t - 1 = 0 := by
    have hid : 5 * t ^ 2 + t - 1 = (s21 ^ 2 - 21) / 20 := by simp only [t]; ring
    rw [hid, hs21_sq]
    norm_num
  have hmul := tensorMulVec_example5Tensor ![r / (1 + t), r * t / (1 + t)]
  ext i
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · simp only [Pi.add_apply, Pi.zero_apply, hmul.1, example5Vec_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsum : r / (1 + t) + r * t / (1 + t) = r := by
      field_simp [h1t_pos.ne']
    have hid : (r / (1 + t)) ^ 2 + 2 * (r / (1 + t)) * (r * t / (1 + t)) +
        (r * t / (1 + t)) ^ 2 = (r / (1 + t) + r * t / (1 + t)) ^ 2 := by ring
    rw [hid, hsum, hr_sq]
    norm_num
  · simp only [Pi.add_apply, Pi.zero_apply, hmul.2, example5Vec_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hid : -(r / (1 + t)) ^ 2 - (r / (1 + t)) * (r * t / (1 + t)) +
        (r * t / (1 + t)) ^ 2 + 1 =
        (r ^ 2 * (t ^ 2 - t - 1) + (1 + t) ^ 2) / (1 + t) ^ 2 := by
      field_simp [h1t_pos.ne']
      ring
    rw [hid, hr_sq]
    have hnum : 3 / 2 * (t ^ 2 - t - 1) + (1 + t) ^ 2 = (5 * t ^ 2 + t - 1) / 2 := by ring
    rw [hnum, ht_quad]
    norm_num

/-- For `r = √(3/2)` and `t = (√21 - 1) / 10`, `z = (r / (1 + t), r t / (1 + t))` is an exact
solution of `TCP(example5Tensor, example5Vec)` with residual `w = (0, 0)`. -/
theorem example5_isTCPSolution :
    let r := Real.sqrt (3 / 2)
    let t := (Real.sqrt 21 - 1) / 10
    IsTCPSolution example5Tensor example5Vec ![r / (1 + t), r * t / (1 + t)] := by
  dsimp only
  set r : ℝ := Real.sqrt (3 / 2)
  set s21 : ℝ := Real.sqrt 21
  set t : ℝ := (s21 - 1) / 10
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have ht_pos : 0 < t := by
    have hlt : (1 : ℝ) < s21 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simp only [t]
    linarith
  have h1t_pos : 0 < 1 + t := by linarith
  have hres := example5_residual
  dsimp only at hres
  rw [isTCPSolution_iff, hres, Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_zero, le_refl, and_self, and_true]
  exact ⟨div_nonneg hr_nonneg h1t_pos.le,
    div_nonneg (mul_nonneg hr_nonneg ht_pos.le) h1t_pos.le⟩

/-! ### Example 6 (`output.tex`, Section 4, Example 6) -/

/-- Order-3 dimension-2 semipositive tensor `A ∈ T_{3,2}` with
`a_{111} = a_{122} = a_{222} = a_{211} = 1`, `a_{112} = -3`, `a_{212} = -2`, and others `0`. -/
@[expose] def example6Tensor : (Fin 3 → Fin 2) → ℝ := fun α ↦
  if α = ![0, 0, 0] ∨ α = ![0, 1, 1] ∨ α = ![1, 1, 1] ∨ α = ![1, 0, 0] then 1
  else if α = ![0, 0, 1] then -3
  else if α = ![1, 0, 1] then -2
  else 0

theorem example6Tensor_def :
    example6Tensor = fun α ↦
      if α = ![0, 0, 0] ∨ α = ![0, 1, 1] ∨ α = ![1, 1, 1] ∨ α = ![1, 0, 0] then 1
      else if α = ![0, 0, 1] then -3
      else if α = ![1, 0, 1] then -2
      else 0 := rfl

@[simp] theorem example6Tensor_apply (α : Fin 3 → Fin 2) :
    example6Tensor α =
      if α = ![0, 0, 0] ∨ α = ![0, 1, 1] ∨ α = ![1, 1, 1] ∨ α = ![1, 0, 0] then 1
      else if α = ![0, 0, 1] then -3
      else if α = ![1, 0, 1] then -2
      else 0 := rfl

/-- Right-hand side vector `q = (-2, -1)ᵀ` paired with `example6Tensor`. -/
@[expose] def example6Vec : Fin 2 → ℝ := ![-2, -1]

theorem example6Vec_def : example6Vec = ![-2, -1] := rfl

@[simp] theorem example6Vec_apply (i : Fin 2) : example6Vec i = (![-2, -1] : Fin 2 → ℝ) i := rfl

private lemma tensorMulVec_example6Tensor (x : Fin 2 → ℝ) :
    tensorMulVec example6Tensor x 0 = x 0 ^ 2 - 3 * x 0 * x 1 + x 1 ^ 2 ∧
      tensorMulVec example6Tensor x 1 = x 0 ^ 2 - 2 * x 0 * x 1 + x 1 ^ 2 := by
  constructor
  · rw [tensorMulVec_order3_fin2]
    norm_num [example6Tensor]
    ring
  · rw [tensorMulVec_order3_fin2]
    norm_num [example6Tensor]
    ring

/-- `example6Tensor` is a semipositive tensor. -/
theorem example6_isSemipositiveTensor : IsSemipositiveTensor example6Tensor := by
  rw [isSemipositiveTensor_iff]
  intro x hx hx_ne
  have hmul := tensorMulVec_example6Tensor x
  by_cases hx1 : 0 < x 1
  · refine ⟨1, hx1, ?_⟩
    rw [hmul.2]
    have hsq : x 0 ^ 2 - 2 * x 0 * x 1 + x 1 ^ 2 = (x 0 - x 1) ^ 2 := by ring
    rw [hsq]
    exact sq_nonneg _
  · have hx1_zero : x 1 = 0 := le_antisymm (not_lt.mp hx1) (hx 1)
    have hx0_ne : x 0 ≠ 0 := fun h0 ↦ hx_ne (funext fun i ↦ by fin_cases i <;> assumption)
    have hx0_pos : 0 < x 0 := lt_of_le_of_ne (hx 0) hx0_ne.symm
    refine ⟨0, hx0_pos, ?_⟩
    rw [hmul.1, hx1_zero]
    nlinarith [sq_nonneg (x 0)]

/-- `example6Tensor` is not strictly semipositive, witnessed by `x = (1, 1)` where
`A x² = (-1, 0)`. -/
theorem example6_not_isStrictlySemipositiveTensor :
    ¬ IsStrictlySemipositiveTensor example6Tensor := by
  rw [isStrictlySemipositiveTensor_iff]
  intro h
  have hne : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun heq ↦ by simpa using congrFun heq 0
  obtain ⟨i, -, hAi⟩ := h ![1, 1] (fun j ↦ by fin_cases j <;> norm_num) hne
  have hmul := tensorMulVec_example6Tensor ![1, 1]
  rcases (by omega : (i : ℕ) = 0 ∨ (i : ℕ) = 1) with hi | hi
  · rw [show i = 0 from Fin.ext hi, hmul.1] at hAi
    norm_num at hAi
  · rw [show i = 1 from Fin.ext hi, hmul.2] at hAi
    norm_num at hAi

/-- Residual vector `w = A z² + q = (0, 1)` at `z = (√2, 0)` for `(example6Tensor, example6Vec)`. -/
theorem example6_residual :
    tensorMulVec example6Tensor ![Real.sqrt 2, 0] + example6Vec = ![0, 1] := by
  have hmul := tensorMulVec_example6Tensor ![Real.sqrt 2, 0]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · simp only [Pi.add_apply, hmul.1, example6Vec_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  · simp only [Pi.add_apply, hmul.2, example6Vec_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith

/-- Exact solution `z = (√2, 0)` of `TCP(example6Tensor, example6Vec)` with residual
`w = (0, 1)`. -/
theorem example6_isTCPSolution :
    IsTCPSolution example6Tensor example6Vec ![Real.sqrt 2, 0] := by
  rw [isTCPSolution_iff, example6_residual, Fin.forall_fin_two, Fin.forall_fin_two,
    Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_zero, zero_mul, le_refl, zero_le_one, and_self, and_true]
  exact Real.sqrt_nonneg 2

end Papers.arxiv_2205_02042
