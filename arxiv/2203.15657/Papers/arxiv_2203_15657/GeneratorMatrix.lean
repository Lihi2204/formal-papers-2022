module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipak K. Bhunia, Cristina
   Fernández-Córdoba, Mercè Villanueva, "Construction and Linearity of Z_pZ_{p^2}-Linear
   Generalized Hadamard Codes", arXiv:2203.15657 (v1), https://arxiv.org/abs/2203.15657.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15657.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Recursive Generator Matrices for $\mathbb{Z}_p\mathbb{Z}_{p^2}$-Linear GH Codes

This module formalizes the recursive generator matrices $A_{p, a}^{t_1, t_2}$ and $A_p^{t_1, t_2}$,
their base blocks (`baseLeftMatrix`, `baseRightMatrix`), the two inductive step constructors
(`stepTwoLeft`, `stepTwoRight`, `stepOneLeft`, `stepOneRight`), the two-stage matrix builders
(`stageOneLeft`, `stageOneRightWith`, `stageTwoLeft`, `stageTwoRightWith`), and structural
row/column lemmas needed downstream (`genMatrixLeftWith_row_zero`, `genMatrixRightWith_row_zero`,
`genMatrixLeftWith_col_zero`, `genMatrixRightWith_order_p_row_dvd`, `distinguishedRightCol`,
`genMatrixRightWith_distinguishedRightCol`).

## Main declarations

* `baseLeftMatrix`, `baseRightMatrix`, `stepTwoLeftEquiv`, `stepTwoRightEquiv`,
  `stepOneLeftEquiv`, `stepOneRightEquiv`.
* `stepTwoLeft`, `stepTwoRight`, `stepOneLeft`, `liftMulP`, `stepOneRight`.
* `stageOneLeft`, `stageOneRightWith`, `stageTwoLeft`, `stageTwoRightWith`.
* `genMatrixLeftWith`, `genMatrixRightWith`, `genMatrixLeft`, `genMatrixRight`,
  `genMatrixLeftWith_succ_right`, `genMatrixRightWith_succ_right`,
  `genMatrixLeftWith_succ_left_one`, `genMatrixRightWith_succ_left_one`.
* `genMatrixLeftWith_row_zero`, `genMatrixRightWith_row_zero`, `genMatrixLeftWith_col_zero`,
  `genMatrixRightWith_order_p_row_dvd`, `distinguishedRightCol`,
  `genMatrixRightWith_distinguishedRightCol`.

## Source correspondence

* `arXiv:2203.15657v1`:
  * Section 3: `baseLeftMatrix`, `baseRightMatrix`, `stepTwoLeft`,
    `stepTwoRight`, `stepOneLeft`, `stepOneRight`, `genMatrixLeft`, `genMatrixRight`,
    `genMatrixLeftWith_row_zero`, `genMatrixRightWith_row_zero`.
  * Section 4:
    `genMatrixLeftWith`, `genMatrixRightWith`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_15657

open Finset Function Matrix

/-! ### 1. Base and inductive block-matrix constructors -/

section MatrixBuilders

/-- Left block of the starting matrix $A_{p, a}^{1, 1}$ over $\mathbb{Z}_p$:
row $0$ is $(1, \dots, 1)$ and row $1$ is $(0, 1, \dots, p - 1)$. -/
def baseLeftMatrix (p : ℕ) : Matrix (Fin 2) (Fin (alpha1 p 1 1)) (ZMod p) :=
  Matrix.of fun r c ↦ if r.val = 0 then 1 else (c.val : ZMod p)

/-- Definitional unfolding of `baseLeftMatrix`. -/
theorem baseLeftMatrix_def (p : ℕ) :
    baseLeftMatrix p =
      Matrix.of fun r (c : Fin (alpha1 p 1 1)) ↦ if r.val = 0 then 1 else (c.val : ZMod p) :=
  (rfl)

@[simp, grind =]
theorem baseLeftMatrix_apply (p : ℕ) (r : Fin 2) (c : Fin (alpha1 p 1 1)) :
    baseLeftMatrix p r c = if r.val = 0 then 1 else (c.val : ZMod p) :=
  (rfl)

/-- Right block of the starting matrix $A_{p, a}^{1, 1}$ over $\mathbb{Z}_{p^2}$:
row $0$ is $(p, \dots, p)$ and row $1$ is $(a_0, \dots, a_{p - 2})$. -/
def baseRightMatrix (p : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2)) :
    Matrix (Fin 2) (Fin (alpha2 p 1 1)) (ZMod (p ^ 2)) :=
  Matrix.of fun r c ↦
    if r.val = 0 then (p : ZMod (p ^ 2))
    else a (finCongr (alpha2_one_one p) c)

/-- Definitional unfolding of `baseRightMatrix`. -/
theorem baseRightMatrix_def (p : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2)) :
    baseRightMatrix p a =
      Matrix.of fun r (c : Fin (alpha2 p 1 1)) ↦
        if r.val = 0 then (p : ZMod (p ^ 2))
        else a (finCongr (alpha2_one_one p) c) :=
  (rfl)

@[simp, grind =]
theorem baseRightMatrix_apply (p : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2))
    (r : Fin 2) (c : Fin (alpha2 p 1 1)) :
    baseRightMatrix p a r c =
      if r.val = 0 then (p : ZMod (p ^ 2))
      else a (finCongr (alpha2_one_one p) c) :=
  (rfl)

/-- Left block column equivalence for the $t_2 \mapsto t_2 + 1$ step (`eq:ZpZp2recGenMatrix2`). -/
def stepTwoLeftEquiv (p α₁ : ℕ) : Fin p × Fin α₁ ≃ Fin (p * α₁) :=
  finProdFinEquiv

@[simp, grind =]
theorem stepTwoLeftEquiv_val (p α₁ : ℕ) (b : Fin p) (c : Fin α₁) :
    (stepTwoLeftEquiv p α₁ (b, c) : ℕ) = α₁ * b.val + c.val := by
  simp [stepTwoLeftEquiv, Nat.add_comm]

/-- Right block column equivalence for the $t_2 \mapsto t_2 + 1$ step (`eq:ZpZp2recGenMatrix2`). -/
def stepTwoRightEquiv (p α₂ : ℕ) : Fin p × Fin α₂ ≃ Fin (p * α₂) :=
  finProdFinEquiv

@[simp, grind =]
theorem stepTwoRightEquiv_val (p α₂ : ℕ) (b : Fin p) (c : Fin α₂) :
    (stepTwoRightEquiv p α₂ (b, c) : ℕ) = α₂ * b.val + c.val := by
  simp [stepTwoRightEquiv, Nat.add_comm]

/-- Left block column equivalence for the $t_1 \mapsto t_1 + 1$ step (`eq:ZpZp2recGenMatrix1`). -/
def stepOneLeftEquiv (p α₁ : ℕ) : Fin p × Fin α₁ ≃ Fin (p * α₁) :=
  finProdFinEquiv

@[simp, grind =]
theorem stepOneLeftEquiv_val (p α₁ : ℕ) (b : Fin p) (c : Fin α₁) :
    (stepOneLeftEquiv p α₁ (b, c) : ℕ) = α₁ * b.val + c.val := by
  simp [stepOneLeftEquiv, Nat.add_comm]

/-- Right block column equivalence for the $t_1 \mapsto t_1 + 1$ step (`eq:ZpZp2recGenMatrix1`),
concatenating $p - 1$ blocks of size $\alpha_1$ and $p^2$ blocks of size $\alpha_2$. -/
def stepOneRightEquiv (p α₁ α₂ : ℕ) :
    (Fin (p - 1) × Fin α₁) ⊕ (Fin (p ^ 2) × Fin α₂) ≃
      Fin ((p - 1) * α₁ + p ^ 2 * α₂) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

@[simp, grind =]
theorem stepOneRightEquiv_inl_val (p α₁ α₂ : ℕ) (b : Fin (p - 1)) (c : Fin α₁) :
    (stepOneRightEquiv p α₁ α₂ (Sum.inl (b, c)) : ℕ) = α₁ * b.val + c.val := by
  simp [stepOneRightEquiv, Nat.add_comm]

@[simp, grind =]
theorem stepOneRightEquiv_inr_val (p α₁ α₂ : ℕ) (b : Fin (p ^ 2)) (c : Fin α₂) :
    (stepOneRightEquiv p α₁ α₂ (Sum.inr (b, c)) : ℕ) =
      (p - 1) * α₁ + (α₂ * b.val + c.val) := by
  simp [stepOneRightEquiv, Nat.add_comm]

/-- Left block construction `stepTwoLeft` appending an order-$p$ row `(0, 1, ..., p - 1)` across
$p$ copies of `A₁`. -/
def stepTwoLeft {p m α₁ : ℕ} (A₁ : Matrix (Fin m) (Fin α₁) (ZMod p)) :
    Matrix (Fin (m + 1)) (Fin (p * α₁)) (ZMod p) :=
  Matrix.of fun r col ↦
    let bc := (stepTwoLeftEquiv p α₁).symm col
    if h : r.val < m then A₁ ⟨r.val, h⟩ bc.2 else (bc.1.val : ZMod p)

@[simp, grind =]
theorem stepTwoLeft_castSucc {p m α₁ : ℕ} (A₁ : Matrix (Fin m) (Fin α₁) (ZMod p))
    (r : Fin m) (b : Fin p) (c : Fin α₁) :
    stepTwoLeft A₁ r.castSucc (stepTwoLeftEquiv p α₁ (b, c)) = A₁ r c := by
  simp [stepTwoLeft, r.isLt]

@[simp, grind =]
theorem stepTwoLeft_last {p m α₁ : ℕ} (A₁ : Matrix (Fin m) (Fin α₁) (ZMod p))
    (b : Fin p) (c : Fin α₁) :
    stepTwoLeft A₁ (Fin.last m) (stepTwoLeftEquiv p α₁ (b, c)) = (b.val : ZMod p) := by
  simp [stepTwoLeft]

/-- Right block construction `stepTwoRight` appending an order-$p$ row `(p*0, p*1, ..., p*(p-1))`
across $p$ copies of `A₂`. -/
def stepTwoRight {p m α₂ : ℕ} (A₂ : Matrix (Fin m) (Fin α₂) (ZMod (p ^ 2))) :
    Matrix (Fin (m + 1)) (Fin (p * α₂)) (ZMod (p ^ 2)) :=
  Matrix.of fun r col ↦
    let bc := (stepTwoRightEquiv p α₂).symm col
    if h : r.val < m then A₂ ⟨r.val, h⟩ bc.2
    else (p : ZMod (p ^ 2)) * (bc.1.val : ZMod (p ^ 2))

@[simp, grind =]
theorem stepTwoRight_castSucc {p m α₂ : ℕ} (A₂ : Matrix (Fin m) (Fin α₂) (ZMod (p ^ 2)))
    (r : Fin m) (b : Fin p) (c : Fin α₂) :
    stepTwoRight A₂ r.castSucc (stepTwoRightEquiv p α₂ (b, c)) = A₂ r c := by
  simp [stepTwoRight, r.isLt]

@[simp, grind =]
theorem stepTwoRight_last {p m α₂ : ℕ} (A₂ : Matrix (Fin m) (Fin α₂) (ZMod (p ^ 2)))
    (b : Fin p) (c : Fin α₂) :
    stepTwoRight A₂ (Fin.last m) (stepTwoRightEquiv p α₂ (b, c)) =
      (p : ZMod (p ^ 2)) * (b.val : ZMod (p ^ 2)) := by
  simp [stepTwoRight]

/-- Left block construction `stepOneLeft` appending an order-$p^2$ row `(0, 1, ..., p - 1)` across
$p$ copies of `A₁`. -/
def stepOneLeft {p m α₁ : ℕ} (A₁ : Matrix (Fin m) (Fin α₁) (ZMod p)) :
    Matrix (Fin (m + 1)) (Fin (p * α₁)) (ZMod p) :=
  Matrix.of fun r col ↦
    let bc := (stepOneLeftEquiv p α₁).symm col
    if h : r.val < m then A₁ ⟨r.val, h⟩ bc.2 else (bc.1.val : ZMod p)

@[simp, grind =]
theorem stepOneLeft_castSucc {p m α₁ : ℕ} (A₁ : Matrix (Fin m) (Fin α₁) (ZMod p))
    (r : Fin m) (b : Fin p) (c : Fin α₁) :
    stepOneLeft A₁ r.castSucc (stepOneLeftEquiv p α₁ (b, c)) = A₁ r c := by
  simp [stepOneLeft, r.isLt]

@[simp, grind =]
theorem stepOneLeft_last {p m α₁ : ℕ} (A₁ : Matrix (Fin m) (Fin α₁) (ZMod p))
    (b : Fin p) (c : Fin α₁) :
    stepOneLeft A₁ (Fin.last m) (stepOneLeftEquiv p α₁ (b, c)) = (b.val : ZMod p) := by
  simp [stepOneLeft]

/-- Lifting an element $x \in \mathbb{Z}_p$ to $p \cdot x \in \mathbb{Z}_{p^2}$, with row $0$
mapped to $p \in \mathbb{Z}_{p^2}$ in the `p * A₁` block of `eq:ZpZp2recGenMatrix1`. -/
def liftMulP (p : ℕ) (x : ZMod p) : ZMod (p ^ 2) :=
  (p : ZMod (p ^ 2)) * (x.val : ZMod (p ^ 2))

/-- Definitional expansion of `liftMulP`. -/
theorem liftMulP_apply (p : ℕ) (x : ZMod p) :
    liftMulP p x = (p : ZMod (p ^ 2)) * (x.val : ZMod (p ^ 2)) :=
  (rfl)

@[simp]
theorem liftMulP_zero (p : ℕ) : liftMulP p 0 = 0 := by
  simp [liftMulP_apply]

@[simp]
theorem liftMulP_one {p : ℕ} [Fact p.Prime] :
    liftMulP p 1 = (p : ZMod (p ^ 2)) := by
  have hp : p.Prime := Fact.out
  have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
  simp [liftMulP_apply, h1]

/-- Right block construction `stepOneRight` appending an order-$p^2$ row across $p - 1$ copies of
`p A₁` (with bottom entries `1, ..., p - 1`) and $p^2$ copies of `A₂` (with bottom entries
`0, 1, ..., p^2 - 1`). -/
def stepOneRight {p m α₁ α₂ : ℕ}
    (A₁ : Matrix (Fin m) (Fin α₁) (ZMod p))
    (A₂ : Matrix (Fin m) (Fin α₂) (ZMod (p ^ 2))) :
    Matrix (Fin (m + 1)) (Fin ((p - 1) * α₁ + p ^ 2 * α₂)) (ZMod (p ^ 2)) :=
  Matrix.of fun r col ↦
    match (stepOneRightEquiv p α₁ α₂).symm col with
    | Sum.inl (b, c) =>
      if h : r.val < m then liftMulP p (A₁ ⟨r.val, h⟩ c)
      else ((b.val + 1 : ℕ) : ZMod (p ^ 2))
    | Sum.inr (b, c) =>
      if h : r.val < m then A₂ ⟨r.val, h⟩ c
      else (b.val : ZMod (p ^ 2))

@[simp, grind =]
theorem stepOneRight_castSucc_inl {p m α₁ α₂ : ℕ}
    (A₁ : Matrix (Fin m) (Fin α₁) (ZMod p))
    (A₂ : Matrix (Fin m) (Fin α₂) (ZMod (p ^ 2)))
    (r : Fin m) (b : Fin (p - 1)) (c : Fin α₁) :
    stepOneRight A₁ A₂ r.castSucc (stepOneRightEquiv p α₁ α₂ (Sum.inl (b, c))) =
      liftMulP p (A₁ r c) := by
  simp [stepOneRight, r.isLt]

@[simp, grind =]
theorem stepOneRight_last_inl {p m α₁ α₂ : ℕ}
    (A₁ : Matrix (Fin m) (Fin α₁) (ZMod p))
    (A₂ : Matrix (Fin m) (Fin α₂) (ZMod (p ^ 2)))
    (b : Fin (p - 1)) (c : Fin α₁) :
    stepOneRight A₁ A₂ (Fin.last m) (stepOneRightEquiv p α₁ α₂ (Sum.inl (b, c))) =
      ((b.val + 1 : ℕ) : ZMod (p ^ 2)) := by
  simp [stepOneRight]

@[simp, grind =]
theorem stepOneRight_castSucc_inr {p m α₁ α₂ : ℕ}
    (A₁ : Matrix (Fin m) (Fin α₁) (ZMod p))
    (A₂ : Matrix (Fin m) (Fin α₂) (ZMod (p ^ 2)))
    (r : Fin m) (b : Fin (p ^ 2)) (c : Fin α₂) :
    stepOneRight A₁ A₂ r.castSucc (stepOneRightEquiv p α₁ α₂ (Sum.inr (b, c))) =
      A₂ r c := by
  simp [stepOneRight, r.isLt]

@[simp, grind =]
theorem stepOneRight_last_inr {p m α₁ α₂ : ℕ}
    (A₁ : Matrix (Fin m) (Fin α₁) (ZMod p))
    (A₂ : Matrix (Fin m) (Fin α₂) (ZMod (p ^ 2)))
    (b : Fin (p ^ 2)) (c : Fin α₂) :
    stepOneRight A₁ A₂ (Fin.last m) (stepOneRightEquiv p α₁ α₂ (Sum.inr (b, c))) =
      (b.val : ZMod (p ^ 2)) := by
  simp [stepOneRight]

/-! ### 2. Two-stage recursive construction of $A_{p, a}^{t_1, t_2}$ and $A_p^{t_1, t_2}$ -/

/-- Stage-1 left submatrix $(A_{p, a}^{k + 1, 1})_1$ obtained by applying $k$ steps of
`stepOneLeft` starting from `baseLeftMatrix p`. -/
def stageOneLeft (p : ℕ) : ∀ k : ℕ, Matrix (Fin (k + 2)) (Fin (alpha1 p (k + 1) 1)) (ZMod p)
  | 0 => baseLeftMatrix p
  | k + 1 =>
    (stepOneLeft (stageOneLeft p k)).submatrix id
      (finCongr (alpha1_succ_left p (k + 1) 1 (Nat.succ_pos k) le_rfl))

/-- Stage-1 right submatrix $(A_{p, a}^{k + 1, 1})_2$ obtained by applying $k$ steps of
`stepOneRight` starting from `(baseLeftMatrix p, baseRightMatrix p a)`. -/
def stageOneRightWith (p : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2)) :
    ∀ k : ℕ, Matrix (Fin (k + 2)) (Fin (alpha2 p (k + 1) 1)) (ZMod (p ^ 2))
  | 0 => baseRightMatrix p a
  | k + 1 =>
    (stepOneRight (stageOneLeft p k) (stageOneRightWith p a k)).submatrix id
      (finCongr (alpha2_succ_left p (k + 1) 1 (Nat.succ_pos k) le_rfl))

/-- Stage-2 left submatrix $(A_{p, a}^{k + 1, l + 1})_1$ obtained by applying $l$ steps of
`stepTwoLeft` to `stageOneLeft p k`. -/
def stageTwoLeft (p k : ℕ) :
    ∀ l : ℕ, Matrix (Fin (k + 2 + l)) (Fin (alpha1 p (k + 1) (l + 1))) (ZMod p)
  | 0 => stageOneLeft p k
  | l + 1 =>
    (stepTwoLeft (stageTwoLeft p k l)).submatrix id
      (finCongr (alpha1_succ_right p (k + 1) (l + 1) (Nat.succ_pos k) (Nat.succ_pos l)))

/-- Stage-2 right submatrix $(A_{p, a}^{k + 1, l + 1})_2$ obtained by applying $l$ steps of
`stepTwoRight` to `stageOneRightWith p a k`. -/
def stageTwoRightWith (p : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2)) (k : ℕ) :
    ∀ l : ℕ, Matrix (Fin (k + 2 + l)) (Fin (alpha2 p (k + 1) (l + 1))) (ZMod (p ^ 2))
  | 0 => stageOneRightWith p a k
  | l + 1 =>
    (stepTwoRight (stageTwoRightWith p a k l)).submatrix id
      (finCongr (alpha2_succ_right p (k + 1) (l + 1) (Nat.succ_pos k) (Nat.succ_pos l)))

/-- Left submatrix $(A_{p, a}^{t_1, t_2})_1$ of size $(t_1 + t_2) \times \alpha_1(p, t_1, t_2)$
over $\mathbb{Z}_p$ (for $t_1, t_2 \ge 1$). -/
def genMatrixLeftWith (p t₁ t₂ : ℕ) (_a : Fin (p - 1) → ZMod (p ^ 2)) :
    Matrix (Fin (t₁ + t₂)) (Fin (alpha1 p t₁ t₂)) (ZMod p) :=
  if h : 1 ≤ t₁ ∧ 1 ≤ t₂ then
    (stageTwoLeft p (t₁ - 1) (t₂ - 1)).submatrix
      (finCongr (by omega))
      (finCongr (by congr 2 <;> omega))
  else 0

/-- Right submatrix $(A_{p, a}^{t_1, t_2})_2$ of size $(t_1 + t_2) \times \alpha_2(p, t_1, t_2)$
over $\mathbb{Z}_{p^2}$ (for $t_1, t_2 \ge 1$). -/
def genMatrixRightWith (p t₁ t₂ : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2)) :
    Matrix (Fin (t₁ + t₂)) (Fin (alpha2 p t₁ t₂)) (ZMod (p ^ 2)) :=
  if h : 1 ≤ t₁ ∧ 1 ≤ t₂ then
    (stageTwoRightWith p a (t₁ - 1) (t₂ - 1)).submatrix
      (finCongr (by omega))
      (finCongr (by congr 1 <;> omega))
  else 0

/-- Standard left generator submatrix $(A_p^{t_1, t_2})_1$ for $a = (1, 2, \dots, p - 1)$. -/
def genMatrixLeft (p t₁ t₂ : ℕ) :
    Matrix (Fin (t₁ + t₂)) (Fin (alpha1 p t₁ t₂)) (ZMod p) :=
  genMatrixLeftWith p t₁ t₂ (standardGenTuple p)

/-- Standard right generator submatrix $(A_p^{t_1, t_2})_2$ for $a = (1, 2, \dots, p - 1)$. -/
def genMatrixRight (p t₁ t₂ : ℕ) :
    Matrix (Fin (t₁ + t₂)) (Fin (alpha2 p t₁ t₂)) (ZMod (p ^ 2)) :=
  genMatrixRightWith p t₁ t₂ (standardGenTuple p)

/-- Definitional expansion of `genMatrixLeft` in terms of `genMatrixLeftWith`. -/
theorem genMatrixLeft_def (p t₁ t₂ : ℕ) :
    genMatrixLeft p t₁ t₂ = genMatrixLeftWith p t₁ t₂ (standardGenTuple p) :=
  (rfl)

/-- Definitional expansion of `genMatrixRight` in terms of `genMatrixRightWith`. -/
theorem genMatrixRight_def (p t₁ t₂ : ℕ) :
    genMatrixRight p t₁ t₂ = genMatrixRightWith p t₁ t₂ (standardGenTuple p) :=
  (rfl)

/-- Notice that `genMatrixLeftWith` is independent of the tuple `a`. -/
theorem genMatrixLeftWith_eq_genMatrixLeft (p t₁ t₂ : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2)) :
    genMatrixLeftWith p t₁ t₂ a = genMatrixLeft p t₁ t₂ :=
  (rfl)

@[simp]
theorem genMatrixRightWith_standard (p t₁ t₂ : ℕ) :
    genMatrixRightWith p t₁ t₂ (standardGenTuple p) = genMatrixRight p t₁ t₂ :=
  (rfl)

@[simp]
theorem genMatrixLeftWith_one_one (p : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2)) :
    genMatrixLeftWith p 1 1 a = baseLeftMatrix p := by
  ext r c
  simp [genMatrixLeftWith, stageTwoLeft, stageOneLeft]

@[simp]
theorem genMatrixRightWith_one_one (p : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2)) :
    genMatrixRightWith p 1 1 a = baseRightMatrix p a := by
  ext r c
  simp [genMatrixRightWith, stageTwoRightWith, stageOneRightWith]

@[simp]
theorem genMatrixLeft_one_one (p : ℕ) :
    genMatrixLeft p 1 1 = baseLeftMatrix p :=
  genMatrixLeftWith_one_one p (standardGenTuple p)

@[simp]
theorem genMatrixRight_one_one (p : ℕ) :
    genMatrixRight p 1 1 = baseRightMatrix p (standardGenTuple p) :=
  genMatrixRightWith_one_one p (standardGenTuple p)

/-- Step identity for `genMatrixLeftWith` when $t_2 \mapsto t_2 + 1$ ($t_1, t_2 \ge 1$). -/
theorem genMatrixLeftWith_succ_right (p t₁ t₂ : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2))
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    genMatrixLeftWith p t₁ (t₂ + 1) a =
      (stepTwoLeft (genMatrixLeftWith p t₁ t₂ a)).submatrix
        (finCongr (by omega))
        (finCongr (alpha1_succ_right p t₁ t₂ ht₁ ht₂)) := by
  obtain ⟨k, rfl⟩ : ∃ k, t₁ = k + 1 := ⟨t₁ - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, t₂ = l + 1 := ⟨t₂ - 1, by omega⟩
  have hpos1 : 1 ≤ k + 1 ∧ 1 ≤ l + 1 + 1 := ⟨by omega, by omega⟩
  have hpos2 : 1 ≤ k + 1 ∧ 1 ≤ l + 1 := ⟨by omega, by omega⟩
  ext r col
  simp only [genMatrixLeftWith, hpos1, hpos2, and_self, ↓reduceDIte, Matrix.submatrix_apply,
    finCongr_apply]
  change stageTwoLeft p k (l + 1) _ _ =
    stepTwoLeft ((stageTwoLeft p k l).submatrix (finCongr _) (finCongr _)) _ _
  simp only [stageTwoLeft, stepTwoLeft, Matrix.submatrix_apply, id_eq, finCongr_apply,
    Fin.cast_cast, Fin.val_cast, Matrix.of_apply]
  split_ifs with h1 h2
  · congr 1
  · omega
  · omega
  · rfl

/-- Step identity for `genMatrixRightWith` when $t_2 \mapsto t_2 + 1$ ($t_1, t_2 \ge 1$). -/
theorem genMatrixRightWith_succ_right (p t₁ t₂ : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2))
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    genMatrixRightWith p t₁ (t₂ + 1) a =
      (stepTwoRight (genMatrixRightWith p t₁ t₂ a)).submatrix
        (finCongr (by omega))
        (finCongr (alpha2_succ_right p t₁ t₂ ht₁ ht₂)) := by
  obtain ⟨k, rfl⟩ : ∃ k, t₁ = k + 1 := ⟨t₁ - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, t₂ = l + 1 := ⟨t₂ - 1, by omega⟩
  have hpos1 : 1 ≤ k + 1 ∧ 1 ≤ l + 1 + 1 := ⟨by omega, by omega⟩
  have hpos2 : 1 ≤ k + 1 ∧ 1 ≤ l + 1 := ⟨by omega, by omega⟩
  ext r col
  simp only [genMatrixRightWith, hpos1, hpos2, and_self, ↓reduceDIte, Matrix.submatrix_apply,
    finCongr_apply]
  change stageTwoRightWith p a k (l + 1) _ _ =
    stepTwoRight ((stageTwoRightWith p a k l).submatrix (finCongr _) (finCongr _)) _ _
  simp only [stageTwoRightWith, stepTwoRight, Matrix.submatrix_apply, id_eq, finCongr_apply,
    Fin.cast_cast, Fin.val_cast, Matrix.of_apply]
  split_ifs with h1 h2
  · congr 1
  · omega
  · omega
  · rfl

/-- Step identity for `genMatrixLeftWith` at $t_2 = 1$ when $t_1 \mapsto t_1 + 1$
($t_1 \ge 1$). -/
theorem genMatrixLeftWith_succ_left_one (p t₁ : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2))
    (ht₁ : 1 ≤ t₁) :
    genMatrixLeftWith p (t₁ + 1) 1 a =
      (stepOneLeft (genMatrixLeftWith p t₁ 1 a)).submatrix
        (finCongr (by omega))
        (finCongr (alpha1_succ_left p t₁ 1 ht₁ le_rfl)) := by
  obtain ⟨k, rfl⟩ : ∃ k, t₁ = k + 1 := ⟨t₁ - 1, by omega⟩
  have hpos1 : 1 ≤ k + 1 + 1 ∧ 1 ≤ 1 := ⟨by omega, le_rfl⟩
  have hpos2 : 1 ≤ k + 1 ∧ 1 ≤ 1 := ⟨by omega, le_rfl⟩
  ext r col
  simp only [genMatrixLeftWith, hpos1, hpos2, and_self, ↓reduceDIte, Matrix.submatrix_apply,
    finCongr_apply]
  change stageOneLeft p (k + 1) _ _ =
    stepOneLeft ((stageOneLeft p k).submatrix (finCongr _) (finCongr _)) _ _
  simp only [stageOneLeft, stepOneLeft, Matrix.submatrix_apply, id_eq, finCongr_apply,
    Fin.cast_cast, Fin.val_cast, Matrix.of_apply]
  split_ifs with h1
  · congr 1
  · rfl

/-- Step identity for `genMatrixRightWith` at $t_2 = 1$ when $t_1 \mapsto t_1 + 1$
($t_1 \ge 1$). -/
theorem genMatrixRightWith_succ_left_one (p t₁ : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2))
    (ht₁ : 1 ≤ t₁) :
    genMatrixRightWith p (t₁ + 1) 1 a =
      (stepOneRight (genMatrixLeftWith p t₁ 1 a) (genMatrixRightWith p t₁ 1 a)).submatrix
        (finCongr (by omega))
        (finCongr (alpha2_succ_left p t₁ 1 ht₁ le_rfl)) := by
  obtain ⟨k, rfl⟩ : ∃ k, t₁ = k + 1 := ⟨t₁ - 1, by omega⟩
  have hpos1 : 1 ≤ k + 1 + 1 ∧ 1 ≤ 1 := ⟨by omega, le_rfl⟩
  have hpos2 : 1 ≤ k + 1 ∧ 1 ≤ 1 := ⟨by omega, le_rfl⟩
  ext r col
  simp only [genMatrixLeftWith, genMatrixRightWith, hpos1, hpos2, and_self, ↓reduceDIte,
    Matrix.submatrix_apply, finCongr_apply]
  change stageOneRightWith p a (k + 1) _ _ =
    stepOneRight ((stageOneLeft p k).submatrix (finCongr _) (finCongr _))
      ((stageOneRightWith p a k).submatrix (finCongr _) (finCongr _)) _ _
  simp only [stageOneRightWith, stepOneRight, Matrix.submatrix_apply, id_eq, finCongr_apply,
    Fin.cast_cast, Fin.val_cast, Matrix.of_apply]
  rcases (stepOneRightEquiv p (alpha1 p (k + 1) 1) (alpha2 p (k + 1) 1)).symm (Fin.cast _ col)
    with ⟨b, c⟩ | ⟨b, c⟩
  · dsimp only
    split_ifs with h1
    · congr 2
    · rfl
  · dsimp only
    split_ifs with h1
    · congr 1
    · rfl

end MatrixBuilders

/-! ### 3. Structural properties of rows and columns -/

section StructuralLemmas

/-- Row `0` of `genMatrixLeftWith` is identically `1` for $t_1, t_2 \ge 1$. -/
theorem genMatrixLeftWith_row_zero (p t₁ t₂ : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2))
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (r : Fin (t₁ + t₂)) (hr : r.val = 0)
    (c : Fin (alpha1 p t₁ t₂)) :
    genMatrixLeftWith p t₁ t₂ a r c = 1 := by
  induction t₂, ht₂ using Nat.le_induction with
  | base =>
    induction t₁, ht₁ using Nat.le_induction with
    | base =>
      simp [genMatrixLeftWith_one_one, baseLeftMatrix_apply, hr]
    | succ t₁ ht₁ ih₁ =>
      rw [genMatrixLeftWith_succ_left_one p t₁ a ht₁]
      simp only [Matrix.submatrix_apply]
      let col' := finCongr (alpha1_succ_left p t₁ 1 ht₁ le_rfl) c
      obtain ⟨⟨b, c'⟩, hcol'⟩ := (stepOneLeftEquiv p (alpha1 p t₁ 1)).surjective col'
      change stepOneLeft (genMatrixLeftWith p t₁ 1 a) (finCongr _ r) col' = 1
      rw [← hcol']
      let r' : Fin (t₁ + 1) := ⟨0, by omega⟩
      have hr_eq : finCongr (by omega : t₁ + 1 + 1 = (t₁ + 1) + 1) r = r'.castSucc :=
        Fin.ext (by simp [r', hr])
      rw [hr_eq, stepOneLeft_castSucc]
      exact ih₁ r' rfl c'
  | succ t₂ ht₂ ih₂ =>
    rw [genMatrixLeftWith_succ_right p t₁ t₂ a ht₁ ht₂]
    simp only [Matrix.submatrix_apply]
    let col' := finCongr (alpha1_succ_right p t₁ t₂ ht₁ ht₂) c
    obtain ⟨⟨b, c'⟩, hcol'⟩ := (stepTwoLeftEquiv p (alpha1 p t₁ t₂)).surjective col'
    change stepTwoLeft (genMatrixLeftWith p t₁ t₂ a) (finCongr _ r) col' = 1
    rw [← hcol']
    let r' : Fin (t₁ + t₂) := ⟨0, by omega⟩
    have hr_eq : finCongr (by omega : t₁ + (t₂ + 1) = (t₁ + t₂) + 1) r = r'.castSucc :=
      Fin.ext (by simp [r', hr])
    rw [hr_eq, stepTwoLeft_castSucc]
    exact ih₂ r' rfl c'

/-- Row `0` of `genMatrixRightWith` is identically `(p : ZMod (p ^ 2))` for $p$ prime and
$t_1, t_2 \ge 1$. -/
theorem genMatrixRightWith_row_zero {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (a : Fin (p - 1) → ZMod (p ^ 2)) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (r : Fin (t₁ + t₂)) (hr : r.val = 0) (c : Fin (alpha2 p t₁ t₂)) :
    genMatrixRightWith p t₁ t₂ a r c = (p : ZMod (p ^ 2)) := by
  induction t₂, ht₂ using Nat.le_induction with
  | base =>
    induction t₁, ht₁ using Nat.le_induction with
    | base =>
      simp [genMatrixRightWith_one_one, baseRightMatrix_apply, hr]
    | succ t₁ ht₁ ih₁ =>
      rw [genMatrixRightWith_succ_left_one p t₁ a ht₁]
      simp only [Matrix.submatrix_apply]
      let col' := finCongr (alpha2_succ_left p t₁ 1 ht₁ le_rfl) c
      obtain ⟨s, hcol'⟩ := (stepOneRightEquiv p (alpha1 p t₁ 1) (alpha2 p t₁ 1)).surjective col'
      change stepOneRight _ _ (finCongr _ r) col' = (p : ZMod (p ^ 2))
      rw [← hcol']
      let r' : Fin (t₁ + 1) := ⟨0, by omega⟩
      have hr_eq : finCongr (by omega : t₁ + 1 + 1 = (t₁ + 1) + 1) r = r'.castSucc :=
        Fin.ext (by simp [r', hr])
      rw [hr_eq]
      rcases s with ⟨b, c₁⟩ | ⟨b, c₂⟩
      · rw [stepOneRight_castSucc_inl,
          genMatrixLeftWith_row_zero p t₁ 1 a ht₁ le_rfl r' rfl c₁, liftMulP_one]
      · rw [stepOneRight_castSucc_inr]
        exact ih₁ r' rfl c₂
  | succ t₂ ht₂ ih₂ =>
    rw [genMatrixRightWith_succ_right p t₁ t₂ a ht₁ ht₂]
    simp only [Matrix.submatrix_apply]
    let col' := finCongr (alpha2_succ_right p t₁ t₂ ht₁ ht₂) c
    obtain ⟨⟨b, c'⟩, hcol'⟩ := (stepTwoRightEquiv p (alpha2 p t₁ t₂)).surjective col'
    change stepTwoRight (genMatrixRightWith p t₁ t₂ a) (finCongr _ r) col' = (p : ZMod (p ^ 2))
    rw [← hcol']
    let r' : Fin (t₁ + t₂) := ⟨0, by omega⟩
    have hr_eq : finCongr (by omega : t₁ + (t₂ + 1) = (t₁ + t₂) + 1) r = r'.castSucc :=
      Fin.ext (by simp [r', hr])
    rw [hr_eq, stepTwoRight_castSucc]
    exact ih₂ r' rfl c'

/-- Column `0` of `genMatrixLeftWith` has `1` in row `0` and `0` in all rows `r ≥ 1`
(for $2 \le p$ and $t_1, t_2 \ge 1$). -/
theorem genMatrixLeftWith_col_zero (p t₁ t₂ : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2))
    (hp : 2 ≤ p) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (r : Fin (t₁ + t₂)) (c : Fin (alpha1 p t₁ t₂)) (hc : c.val = 0) :
    genMatrixLeftWith p t₁ t₂ a r c = if r.val = 0 then 1 else 0 := by
  induction t₂, ht₂ using Nat.le_induction with
  | base =>
    induction t₁, ht₁ using Nat.le_induction with
    | base =>
      simp [genMatrixLeftWith_one_one, baseLeftMatrix_apply, hc]
    | succ t₁ ht₁ ih₁ =>
      rw [genMatrixLeftWith_succ_left_one p t₁ a ht₁]
      simp only [Matrix.submatrix_apply]
      let b0 : Fin p := ⟨0, by omega⟩
      let c0 : Fin (alpha1 p t₁ 1) := ⟨0, alpha1_pos p t₁ 1 hp⟩
      have hcol : finCongr (alpha1_succ_left p t₁ 1 ht₁ le_rfl) c =
          stepOneLeftEquiv p (alpha1 p t₁ 1) (b0, c0) := by
        apply Fin.ext
        simp [stepOneLeftEquiv, b0, c0, hc]
      change stepOneLeft (genMatrixLeftWith p t₁ 1 a) (finCongr _ r) (finCongr _ c) = _
      rw [hcol]
      let r_cast := finCongr (by omega : t₁ + 1 + 1 = (t₁ + 1) + 1) r
      change stepOneLeft (genMatrixLeftWith p t₁ 1 a) r_cast
          (stepOneLeftEquiv p (alpha1 p t₁ 1) (b0, c0)) =
        if r_cast.val = 0 then 1 else 0
      refine Fin.lastCases (motive := fun x ↦
          stepOneLeft (genMatrixLeftWith p t₁ 1 a) x
              (stepOneLeftEquiv p (alpha1 p t₁ 1) (b0, c0)) =
            if x.val = 0 then 1 else 0) ?_ ?_ r_cast
      · simp [stepOneLeft_last, b0]
      · intro r'
        rw [stepOneLeft_castSucc, ih₁ r' c0 rfl]
        simp
  | succ t₂ ht₂ ih₂ =>
    rw [genMatrixLeftWith_succ_right p t₁ t₂ a ht₁ ht₂]
    simp only [Matrix.submatrix_apply]
    let b0 : Fin p := ⟨0, by omega⟩
    let c0 : Fin (alpha1 p t₁ t₂) := ⟨0, alpha1_pos p t₁ t₂ hp⟩
    have hcol : finCongr (alpha1_succ_right p t₁ t₂ ht₁ ht₂) c =
        stepTwoLeftEquiv p (alpha1 p t₁ t₂) (b0, c0) := by
      apply Fin.ext
      simp [stepTwoLeftEquiv, b0, c0, hc]
    change stepTwoLeft (genMatrixLeftWith p t₁ t₂ a) (finCongr _ r) (finCongr _ c) = _
    rw [hcol]
    let r_cast := finCongr (by omega : t₁ + (t₂ + 1) = (t₁ + t₂) + 1) r
    change stepTwoLeft (genMatrixLeftWith p t₁ t₂ a) r_cast
        (stepTwoLeftEquiv p (alpha1 p t₁ t₂) (b0, c0)) =
      if r_cast.val = 0 then 1 else 0
    refine Fin.lastCases (motive := fun x ↦
        stepTwoLeft (genMatrixLeftWith p t₁ t₂ a) x
            (stepTwoLeftEquiv p (alpha1 p t₁ t₂) (b0, c0)) =
          if x.val = 0 then 1 else 0) ?_ ?_ r_cast
    · simp [stepTwoLeft_last, b0]
      omega
    · intro r'
      rw [stepTwoLeft_castSucc, ih₂ r' c0 rfl]
      simp

/-- Every order-$p$ row (`r = 0` or `r ≥ t₁ + 1`) of `genMatrixRightWith` lies in
$p\mathbb{Z}_{p^2}$ (for $p$ prime and $t_1, t_2 \ge 1$). -/
theorem genMatrixRightWith_order_p_row_dvd {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (a : Fin (p - 1) → ZMod (p ^ 2)) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (r : Fin (t₁ + t₂)) (hr : r.val = 0 ∨ t₁ + 1 ≤ r.val) (c : Fin (alpha2 p t₁ t₂)) :
    ∃ z : ZMod p,
      genMatrixRightWith p t₁ t₂ a r c = (p : ZMod (p ^ 2)) * (z.val : ZMod (p ^ 2)) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  rcases hr with hr0 | hr_ge
  · refine ⟨1, ?_⟩
    rw [genMatrixRightWith_row_zero t₁ t₂ a ht₁ ht₂ r hr0 c]
    have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
    simp [h1]
  · induction t₂, ht₂ using Nat.le_induction with
    | base => omega
    | succ t₂ ht₂ ih₂ =>
      rw [genMatrixRightWith_succ_right p t₁ t₂ a ht₁ ht₂]
      simp only [Matrix.submatrix_apply]
      let col' := finCongr (alpha2_succ_right p t₁ t₂ ht₁ ht₂) c
      obtain ⟨⟨b, c'⟩, hcol'⟩ := (stepTwoRightEquiv p (alpha2 p t₁ t₂)).surjective col'
      change ∃ z : ZMod p, stepTwoRight (genMatrixRightWith p t₁ t₂ a) (finCongr _ r) col' = _
      rw [← hcol']
      by_cases hlt : r.val < t₁ + t₂
      · let r' : Fin (t₁ + t₂) := ⟨r.val, hlt⟩
        have hr_eq : finCongr (by omega : t₁ + (t₂ + 1) = (t₁ + t₂) + 1) r = r'.castSucc :=
          Fin.ext rfl
        rw [hr_eq, stepTwoRight_castSucc]
        exact ih₂ r' c' (by simpa [r'] using hr_ge)
      · have hr_eq : finCongr (by omega : t₁ + (t₂ + 1) = (t₁ + t₂) + 1) r =
            Fin.last (t₁ + t₂) := Fin.ext (by simp; omega)
        rw [hr_eq, stepTwoRight_last]
        refine ⟨(b.val : ZMod p), ?_⟩
        rw [ZMod.val_natCast_of_lt b.isLt]

/-- Distinguished embedding of `Fin (p - 1)` into `Fin (alpha2 p t₁ t₂)` selecting the zeroth
copy of the starting right block $(A_{p, a}^{1, 1})_2$. -/
def distinguishedRightCol (p : ℕ) (hp : 2 ≤ p) :
    ∀ t₁ t₂ : ℕ, 1 ≤ t₁ → 1 ≤ t₂ → Fin (p - 1) → Fin (alpha2 p t₁ t₂)
  | 0, _, ht₁, _, _ => absurd ht₁ (by omega)
  | _, 0, _, ht₂, _ => absurd ht₂ (by omega)
  | 1, 1, _, _, k => (finCongr (alpha2_one_one p)).symm k
  | t₁ + 2, 1, _, _, k =>
    finCongr (alpha2_succ_left p (t₁ + 1) 1 (by omega) le_rfl).symm
      (stepOneRightEquiv p (alpha1 p (t₁ + 1) 1) (alpha2 p (t₁ + 1) 1)
        (Sum.inr (⟨0, pow_pos (by omega) 2⟩,
          distinguishedRightCol p hp (t₁ + 1) 1 (by omega) le_rfl k)))
  | t₁ + 1, t₂ + 2, _, _, k =>
    finCongr (alpha2_succ_right p (t₁ + 1) (t₂ + 1) (by omega) (by omega)).symm
      (stepTwoRightEquiv p (alpha2 p (t₁ + 1) (t₂ + 1))
        (⟨0, by omega⟩, distinguishedRightCol p hp (t₁ + 1) (t₂ + 1) (by omega) (by omega) k))

/-- Along `distinguishedRightCol`, row `0` equals `p`, row `1` equals `a k`, and all rows `r ≥ 2`
vanish. -/
theorem genMatrixRightWith_distinguishedRightCol {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (a : Fin (p - 1) → ZMod (p ^ 2)) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (r : Fin (t₁ + t₂)) (k : Fin (p - 1)) :
    genMatrixRightWith p t₁ t₂ a r
        (distinguishedRightCol p (Fact.out : p.Prime).two_le t₁ t₂ ht₁ ht₂ k) =
      if r.val = 0 then (p : ZMod (p ^ 2))
      else if r.val = 1 then a k else 0 := by
  have hp : p.Prime := Fact.out
  induction t₂, ht₂ using Nat.le_induction with
  | base =>
    induction t₁, ht₁ using Nat.le_induction with
    | base =>
      rw [distinguishedRightCol, genMatrixRightWith_one_one, baseRightMatrix_apply]
      have hr2 : r.val < 2 := r.isLt
      by_cases hr0 : r.val = 0
      · simp [hr0]
      · have hr1 : r.val = 1 := by omega
        simp [hr1]
    | succ t₁ ht₁ ih₁ =>
      obtain ⟨m, rfl⟩ : ∃ m, t₁ = m + 1 := ⟨t₁ - 1, by omega⟩
      rw [distinguishedRightCol, genMatrixRightWith_succ_left_one p (m + 1) a ht₁]
      simp only [Matrix.submatrix_apply]
      by_cases hlt : r.val < (m + 1) + 1
      · let r' : Fin ((m + 1) + 1) := ⟨r.val, hlt⟩
        have hr_eq : finCongr (by omega : (m + 1) + 1 + 1 = ((m + 1) + 1) + 1) r = r'.castSucc :=
          Fin.ext rfl
        rw [hr_eq]
        simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, stepOneRight_castSucc_inr]
        simpa [r'] using ih₁ r'
      · have hr_eq : finCongr (by omega : (m + 1) + 1 + 1 = ((m + 1) + 1) + 1) r =
            Fin.last ((m + 1) + 1) := by
          apply Fin.ext
          simp only [finCongr_apply, Fin.val_cast, Fin.val_last]
          omega
        rw [hr_eq]
        simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, stepOneRight_last_inr]
        have hr0 : r.val ≠ 0 := by omega
        have hr1 : r.val ≠ 1 := by omega
        simp [hr0, hr1]
  | succ t₂ ht₂ ih₂ =>
    obtain ⟨n₁, rfl⟩ : ∃ n₁, t₁ = n₁ + 1 := ⟨t₁ - 1, by omega⟩
    obtain ⟨n₂, rfl⟩ : ∃ n₂, t₂ = n₂ + 1 := ⟨t₂ - 1, by omega⟩
    rw [distinguishedRightCol, genMatrixRightWith_succ_right p (n₁ + 1) (n₂ + 1) a ht₁ ht₂]
    simp only [Matrix.submatrix_apply]
    by_cases hlt : r.val < (n₁ + 1) + (n₂ + 1)
    · let r' : Fin ((n₁ + 1) + (n₂ + 1)) := ⟨r.val, hlt⟩
      have hr_eq : finCongr (by omega : (n₁ + 1) + (n₂ + 1 + 1) = ((n₁ + 1) + (n₂ + 1)) + 1) r =
          r'.castSucc := Fin.ext rfl
      rw [hr_eq]
      simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, stepTwoRight_castSucc]
      simpa [r'] using ih₂ r'
    · have hr_eq : finCongr (by omega : (n₁ + 1) + (n₂ + 1 + 1) = ((n₁ + 1) + (n₂ + 1)) + 1) r =
          Fin.last ((n₁ + 1) + (n₂ + 1)) := by
        apply Fin.ext
        simp only [finCongr_apply, Fin.val_cast, Fin.val_last]
        omega
      rw [hr_eq]
      simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, stepTwoRight_last]
      have hr0 : r.val ≠ 0 := by omega
      have hr1 : r.val ≠ 1 := by omega
      simp [hr0, hr1]

end StructuralLemmas

end Papers.arxiv_2203_15657
