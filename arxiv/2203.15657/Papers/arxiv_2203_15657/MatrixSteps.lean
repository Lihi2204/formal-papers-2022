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

public import Papers.arxiv_2203_15657.GeneratorMatrix

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Scalar `liftMulP` Algebra and Generator-Matrix Step Identities

This module establishes algebraic identities for `liftMulP` (multiplication by $p$ into
$\mathbb{Z}_{p^2}$) and clean entrywise recurrence lemmas for the recursive generator matrices
`genMatrixLeftWith` and `genMatrixRightWith` under $t_2 \mapsto t_2 + 1$ and
$(t_1, 1) \mapsto (t_1 + 1, 1)$.

## Main declarations

* `liftMulP_add`, `liftMulP_mul_cast`, `liftMulP_zmod_val_mul`, `liftMulPHom`.
* `genMatrixLeftWith_stepTwo_row`, `genMatrixLeftWith_stepTwo_last`,
  `genMatrixRightWith_stepTwo_row`, `genMatrixRightWith_stepTwo_last`.
* `genMatrixLeftWith_stepOne_row`, `genMatrixLeftWith_stepOne_last`,
  `genMatrixRightWith_stepOne_row_inl`, `genMatrixRightWith_stepOne_last_inl`,
  `genMatrixRightWith_stepOne_row_inr`, `genMatrixRightWith_stepOne_last_inr`.

## Source correspondence

* `arXiv:2203.15657v1`:
  * Section 3:
    `genMatrixLeftWith_stepTwo_row`, `genMatrixLeftWith_stepTwo_last`,
    `genMatrixRightWith_stepTwo_row`, `genMatrixRightWith_stepTwo_last`,
    `genMatrixLeftWith_stepOne_row`, `genMatrixLeftWith_stepOne_last`,
    `genMatrixRightWith_stepOne_row_inl`, `genMatrixRightWith_stepOne_last_inl`,
    `genMatrixRightWith_stepOne_row_inr`, `genMatrixRightWith_stepOne_last_inr`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_15657

open Matrix

/-! ### 1. Algebraic properties of `liftMulP` -/

section LiftMulP

/-- Additive step lemma for `liftMulP`. -/
theorem liftMulP_add {p : ℕ} [Fact p.Prime] (x y : ZMod p) :
    liftMulP p (x + y) = liftMulP p x + liftMulP p y := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hdiv : x.val + y.val = p * ((x.val + y.val) / p) + (x + y).val := by
    rw [ZMod.val_add]
    exact (Nat.div_add_mod _ p).symm
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    have h := ZMod.natCast_self (p ^ 2)
    push_cast at h
    simpa [sq] using h
  have hcast := congrArg (fun n : ℕ ↦ (p : ZMod (p ^ 2)) * (n : ZMod (p ^ 2))) hdiv
  push_cast at hcast
  simp only [mul_add, ← mul_assoc, hp2, zero_mul, zero_add] at hcast
  rw [liftMulP_apply, liftMulP_apply, liftMulP_apply]
  exact hcast.symm

/-- `liftMulP` bundled as an additive monoid homomorphism $\mathbb{Z}_p \to+ \mathbb{Z}_{p^2}$. -/
def liftMulPHom (p : ℕ) [Fact p.Prime] : ZMod p →+ ZMod (p ^ 2) where
  toFun := liftMulP p
  map_zero' := liftMulP_zero p
  map_add' := liftMulP_add

@[simp, grind =]
theorem liftMulPHom_apply (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    liftMulPHom p x = liftMulP p x :=
  (rfl)

/-- Scalar multiplication identity for `liftMulP` against `ZMod (p ^ 2)`. -/
theorem liftMulP_mul_cast {p : ℕ} [Fact p.Prime] (c : ZMod (p ^ 2)) (x : ZMod p) :
    c * liftMulP p x = liftMulP p ((c.val : ZMod p) * x) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hc : c = (c.val : ZMod (p ^ 2)) := (ZMod.natCast_zmod_val c).symm
  have hdiv1 : c.val = p * (c.val / p) + (c.val : ZMod p).val := by
    rw [ZMod.val_natCast]
    exact (Nat.div_add_mod _ p).symm
  have hdiv2 : (c.val : ZMod p).val * x.val =
      p * (((c.val : ZMod p).val * x.val) / p) + ((c.val : ZMod p) * x).val := by
    rw [ZMod.val_mul]
    exact (Nat.div_add_mod _ p).symm
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    have h := ZMod.natCast_self (p ^ 2)
    push_cast at h
    simpa [sq] using h
  have h1 := congrArg (fun n : ℕ ↦ (n : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * x.val)) hdiv1
  have h2 := congrArg (fun n : ℕ ↦ (p : ZMod (p ^ 2)) * (n : ZMod (p ^ 2))) hdiv2
  push_cast at h1 h2
  have h1' : c * liftMulP p x =
      (p : ZMod (p ^ 2)) * (((c.val : ZMod p).val : ZMod (p ^ 2)) * (x.val : ZMod (p ^ 2))) := by
    calc c * liftMulP p x
        = (c.val : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (x.val : ZMod (p ^ 2))) := by
            rw [liftMulP_apply, ← hc]
      _ = ((p : ZMod (p ^ 2)) * (c.val / p : ZMod (p ^ 2)) +
              ((c.val : ZMod p).val : ZMod (p ^ 2))) *
            ((p : ZMod (p ^ 2)) * (x.val : ZMod (p ^ 2))) := h1
      _ = ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (c.val / p : ZMod (p ^ 2)) *
              (x.val : ZMod (p ^ 2)) +
            (p : ZMod (p ^ 2)) * (((c.val : ZMod p).val : ZMod (p ^ 2)) *
              (x.val : ZMod (p ^ 2))) := by ring
      _ = (p : ZMod (p ^ 2)) *
            (((c.val : ZMod p).val : ZMod (p ^ 2)) * (x.val : ZMod (p ^ 2))) := by
          rw [hp2, zero_mul, zero_mul, zero_add]
  have h2' : (p : ZMod (p ^ 2)) *
        (((c.val : ZMod p).val : ZMod (p ^ 2)) * (x.val : ZMod (p ^ 2))) =
      liftMulP p ((c.val : ZMod p) * x) := by
    rw [liftMulP_apply, h2, mul_add, ← mul_assoc, hp2, zero_mul, zero_add]
  exact h1'.trans h2'

/-- Scalar multiplication of `liftMulP p y` by `(x.val : ZMod (p ^ 2))`. -/
theorem liftMulP_zmod_val_mul {p : ℕ} [Fact p.Prime] (x y : ZMod p) :
    (x.val : ZMod (p ^ 2)) * liftMulP p y = liftMulP p (x * y) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hlt : x.val < p ^ 2 :=
    x.val_lt.trans (by rw [sq]; exact lt_mul_of_one_lt_right hp.pos hp.one_lt)
  rw [liftMulP_mul_cast, ZMod.val_natCast_of_lt hlt, ZMod.natCast_zmod_val]

end LiftMulP

/-! ### 2. Entrywise generator-matrix step identities -/

section MatrixStepIdentities

/-- Entrywise step identity for `genMatrixLeftWith` at `t₂ + 1` (row `< t₁ + t₂`). -/
theorem genMatrixLeftWith_stepTwo_row (p t₁ t₂ : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2))
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (r : Fin (t₁ + t₂)) (b : Fin p) (c : Fin (alpha1 p t₁ t₂)) :
    genMatrixLeftWith p t₁ (t₂ + 1) a ⟨r.val, by omega⟩
        (finCongr (alpha1_succ_right p t₁ t₂ ht₁ ht₂).symm
          (stepTwoLeftEquiv p (alpha1 p t₁ t₂) (b, c))) =
      genMatrixLeftWith p t₁ t₂ a r c := by
  rw [genMatrixLeftWith_succ_right p t₁ t₂ a ht₁ ht₂]
  simp only [Matrix.submatrix_apply, finCongr_apply]
  have hr : Fin.cast (by omega : t₁ + (t₂ + 1) = (t₁ + t₂) + 1) ⟨r.val, by omega⟩ = r.castSucc :=
    Fin.ext rfl
  have hc : Fin.cast (alpha1_succ_right p t₁ t₂ ht₁ ht₂)
      (Fin.cast (alpha1_succ_right p t₁ t₂ ht₁ ht₂).symm
        (stepTwoLeftEquiv p (alpha1 p t₁ t₂) (b, c))) =
      stepTwoLeftEquiv p (alpha1 p t₁ t₂) (b, c) := Fin.ext rfl
  rw [hr, hc, stepTwoLeft_castSucc]

/-- Entrywise step identity for `genMatrixLeftWith` at `t₂ + 1` (bottom row `t₁ + t₂`). -/
theorem genMatrixLeftWith_stepTwo_last (p t₁ t₂ : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2))
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (b : Fin p) (c : Fin (alpha1 p t₁ t₂)) :
    genMatrixLeftWith p t₁ (t₂ + 1) a ⟨t₁ + t₂, by omega⟩
        (finCongr (alpha1_succ_right p t₁ t₂ ht₁ ht₂).symm
          (stepTwoLeftEquiv p (alpha1 p t₁ t₂) (b, c))) =
      (b.val : ZMod p) := by
  rw [genMatrixLeftWith_succ_right p t₁ t₂ a ht₁ ht₂]
  simp only [Matrix.submatrix_apply, finCongr_apply]
  have hr : Fin.cast (by omega : t₁ + (t₂ + 1) = (t₁ + t₂) + 1) ⟨t₁ + t₂, by omega⟩ =
      Fin.last (t₁ + t₂) := Fin.ext rfl
  have hc : Fin.cast (alpha1_succ_right p t₁ t₂ ht₁ ht₂)
      (Fin.cast (alpha1_succ_right p t₁ t₂ ht₁ ht₂).symm
        (stepTwoLeftEquiv p (alpha1 p t₁ t₂) (b, c))) =
      stepTwoLeftEquiv p (alpha1 p t₁ t₂) (b, c) := Fin.ext rfl
  rw [hr, hc, stepTwoLeft_last]

/-- Entrywise step identity for `genMatrixRightWith` at `t₂ + 1` (row `< t₁ + t₂`). -/
theorem genMatrixRightWith_stepTwo_row (p t₁ t₂ : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2))
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (r : Fin (t₁ + t₂)) (b : Fin p) (c : Fin (alpha2 p t₁ t₂)) :
    genMatrixRightWith p t₁ (t₂ + 1) a ⟨r.val, by omega⟩
        (finCongr (alpha2_succ_right p t₁ t₂ ht₁ ht₂).symm
          (stepTwoRightEquiv p (alpha2 p t₁ t₂) (b, c))) =
      genMatrixRightWith p t₁ t₂ a r c := by
  rw [genMatrixRightWith_succ_right p t₁ t₂ a ht₁ ht₂]
  simp only [Matrix.submatrix_apply, finCongr_apply]
  have hr : Fin.cast (by omega : t₁ + (t₂ + 1) = (t₁ + t₂) + 1) ⟨r.val, by omega⟩ = r.castSucc :=
    Fin.ext rfl
  have hc : Fin.cast (alpha2_succ_right p t₁ t₂ ht₁ ht₂)
      (Fin.cast (alpha2_succ_right p t₁ t₂ ht₁ ht₂).symm
        (stepTwoRightEquiv p (alpha2 p t₁ t₂) (b, c))) =
      stepTwoRightEquiv p (alpha2 p t₁ t₂) (b, c) := Fin.ext rfl
  rw [hr, hc, stepTwoRight_castSucc]

/-- Entrywise step identity for `genMatrixRightWith` at `t₂ + 1` (bottom row `t₁ + t₂`). -/
theorem genMatrixRightWith_stepTwo_last (p t₁ t₂ : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2))
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (b : Fin p) (c : Fin (alpha2 p t₁ t₂)) :
    genMatrixRightWith p t₁ (t₂ + 1) a ⟨t₁ + t₂, by omega⟩
        (finCongr (alpha2_succ_right p t₁ t₂ ht₁ ht₂).symm
          (stepTwoRightEquiv p (alpha2 p t₁ t₂) (b, c))) =
      (p : ZMod (p ^ 2)) * (b.val : ZMod (p ^ 2)) := by
  rw [genMatrixRightWith_succ_right p t₁ t₂ a ht₁ ht₂]
  simp only [Matrix.submatrix_apply, finCongr_apply]
  have hr : Fin.cast (by omega : t₁ + (t₂ + 1) = (t₁ + t₂) + 1) ⟨t₁ + t₂, by omega⟩ =
      Fin.last (t₁ + t₂) := Fin.ext rfl
  have hc : Fin.cast (alpha2_succ_right p t₁ t₂ ht₁ ht₂)
      (Fin.cast (alpha2_succ_right p t₁ t₂ ht₁ ht₂).symm
        (stepTwoRightEquiv p (alpha2 p t₁ t₂) (b, c))) =
      stepTwoRightEquiv p (alpha2 p t₁ t₂) (b, c) := Fin.ext rfl
  rw [hr, hc, stepTwoRight_last]

/-- Entrywise step identity for `genMatrixLeftWith` at `(t₁ + 1, 1)` (row `< t₁ + 1`). -/
theorem genMatrixLeftWith_stepOne_row (p t₁ : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2))
    (ht₁ : 1 ≤ t₁) (r : Fin (t₁ + 1)) (b : Fin p) (c : Fin (alpha1 p t₁ 1)) :
    genMatrixLeftWith p (t₁ + 1) 1 a ⟨r.val, by omega⟩
        (finCongr (alpha1_succ_left p t₁ 1 ht₁ le_rfl).symm
          (stepOneLeftEquiv p (alpha1 p t₁ 1) (b, c))) =
      genMatrixLeftWith p t₁ 1 a r c := by
  rw [genMatrixLeftWith_succ_left_one p t₁ a ht₁]
  simp only [Matrix.submatrix_apply, finCongr_apply]
  have hr : Fin.cast (by omega : t₁ + 1 + 1 = (t₁ + 1) + 1) ⟨r.val, by omega⟩ = r.castSucc :=
    Fin.ext rfl
  have hc : Fin.cast (alpha1_succ_left p t₁ 1 ht₁ le_rfl)
      (Fin.cast (alpha1_succ_left p t₁ 1 ht₁ le_rfl).symm
        (stepOneLeftEquiv p (alpha1 p t₁ 1) (b, c))) =
      stepOneLeftEquiv p (alpha1 p t₁ 1) (b, c) := Fin.ext rfl
  rw [hr, hc, stepOneLeft_castSucc]

/-- Entrywise step identity for `genMatrixLeftWith` at `(t₁ + 1, 1)` (bottom row `t₁ + 1`). -/
theorem genMatrixLeftWith_stepOne_last (p t₁ : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2))
    (ht₁ : 1 ≤ t₁) (b : Fin p) (c : Fin (alpha1 p t₁ 1)) :
    genMatrixLeftWith p (t₁ + 1) 1 a ⟨t₁ + 1, by omega⟩
        (finCongr (alpha1_succ_left p t₁ 1 ht₁ le_rfl).symm
          (stepOneLeftEquiv p (alpha1 p t₁ 1) (b, c))) =
      (b.val : ZMod p) := by
  rw [genMatrixLeftWith_succ_left_one p t₁ a ht₁]
  simp only [Matrix.submatrix_apply, finCongr_apply]
  have hr : Fin.cast (by omega : t₁ + 1 + 1 = (t₁ + 1) + 1) ⟨t₁ + 1, by omega⟩ =
      Fin.last (t₁ + 1) := Fin.ext rfl
  have hc : Fin.cast (alpha1_succ_left p t₁ 1 ht₁ le_rfl)
      (Fin.cast (alpha1_succ_left p t₁ 1 ht₁ le_rfl).symm
        (stepOneLeftEquiv p (alpha1 p t₁ 1) (b, c))) =
      stepOneLeftEquiv p (alpha1 p t₁ 1) (b, c) := Fin.ext rfl
  rw [hr, hc, stepOneLeft_last]

/-- Entrywise step identity for `genMatrixRightWith` at `(t₁ + 1, 1)` on the `p A₁` block
(row `< t₁ + 1`). -/
theorem genMatrixRightWith_stepOne_row_inl (p t₁ : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2))
    (ht₁ : 1 ≤ t₁) (r : Fin (t₁ + 1)) (b : Fin (p - 1)) (c : Fin (alpha1 p t₁ 1)) :
    genMatrixRightWith p (t₁ + 1) 1 a ⟨r.val, by omega⟩
        (finCongr (alpha2_succ_left p t₁ 1 ht₁ le_rfl).symm
          (stepOneRightEquiv p (alpha1 p t₁ 1) (alpha2 p t₁ 1) (Sum.inl (b, c)))) =
      liftMulP p (genMatrixLeftWith p t₁ 1 a r c) := by
  rw [genMatrixRightWith_succ_left_one p t₁ a ht₁]
  simp only [Matrix.submatrix_apply, finCongr_apply]
  have hr : Fin.cast (by omega : t₁ + 1 + 1 = (t₁ + 1) + 1) ⟨r.val, by omega⟩ = r.castSucc :=
    Fin.ext rfl
  have hc : Fin.cast (alpha2_succ_left p t₁ 1 ht₁ le_rfl)
      (Fin.cast (alpha2_succ_left p t₁ 1 ht₁ le_rfl).symm
        (stepOneRightEquiv p (alpha1 p t₁ 1) (alpha2 p t₁ 1) (Sum.inl (b, c)))) =
      stepOneRightEquiv p (alpha1 p t₁ 1) (alpha2 p t₁ 1) (Sum.inl (b, c)) := Fin.ext rfl
  rw [hr, hc, stepOneRight_castSucc_inl]

/-- Entrywise step identity for `genMatrixRightWith` at `(t₁ + 1, 1)` on the `p A₁` block
(bottom row `t₁ + 1`). -/
theorem genMatrixRightWith_stepOne_last_inl (p t₁ : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2))
    (ht₁ : 1 ≤ t₁) (b : Fin (p - 1)) (c : Fin (alpha1 p t₁ 1)) :
    genMatrixRightWith p (t₁ + 1) 1 a ⟨t₁ + 1, by omega⟩
        (finCongr (alpha2_succ_left p t₁ 1 ht₁ le_rfl).symm
          (stepOneRightEquiv p (alpha1 p t₁ 1) (alpha2 p t₁ 1) (Sum.inl (b, c)))) =
      ((b.val + 1 : ℕ) : ZMod (p ^ 2)) := by
  rw [genMatrixRightWith_succ_left_one p t₁ a ht₁]
  simp only [Matrix.submatrix_apply, finCongr_apply]
  have hr : Fin.cast (by omega : t₁ + 1 + 1 = (t₁ + 1) + 1) ⟨t₁ + 1, by omega⟩ =
      Fin.last (t₁ + 1) := Fin.ext rfl
  have hc : Fin.cast (alpha2_succ_left p t₁ 1 ht₁ le_rfl)
      (Fin.cast (alpha2_succ_left p t₁ 1 ht₁ le_rfl).symm
        (stepOneRightEquiv p (alpha1 p t₁ 1) (alpha2 p t₁ 1) (Sum.inl (b, c)))) =
      stepOneRightEquiv p (alpha1 p t₁ 1) (alpha2 p t₁ 1) (Sum.inl (b, c)) := Fin.ext rfl
  rw [hr, hc, stepOneRight_last_inl]

/-- Entrywise step identity for `genMatrixRightWith` at `(t₁ + 1, 1)` on the `A₂` block
(row `< t₁ + 1`). -/
theorem genMatrixRightWith_stepOne_row_inr (p t₁ : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2))
    (ht₁ : 1 ≤ t₁) (r : Fin (t₁ + 1)) (b : Fin (p ^ 2)) (c : Fin (alpha2 p t₁ 1)) :
    genMatrixRightWith p (t₁ + 1) 1 a ⟨r.val, by omega⟩
        (finCongr (alpha2_succ_left p t₁ 1 ht₁ le_rfl).symm
          (stepOneRightEquiv p (alpha1 p t₁ 1) (alpha2 p t₁ 1) (Sum.inr (b, c)))) =
      genMatrixRightWith p t₁ 1 a r c := by
  rw [genMatrixRightWith_succ_left_one p t₁ a ht₁]
  simp only [Matrix.submatrix_apply, finCongr_apply]
  have hr : Fin.cast (by omega : t₁ + 1 + 1 = (t₁ + 1) + 1) ⟨r.val, by omega⟩ = r.castSucc :=
    Fin.ext rfl
  have hc : Fin.cast (alpha2_succ_left p t₁ 1 ht₁ le_rfl)
      (Fin.cast (alpha2_succ_left p t₁ 1 ht₁ le_rfl).symm
        (stepOneRightEquiv p (alpha1 p t₁ 1) (alpha2 p t₁ 1) (Sum.inr (b, c)))) =
      stepOneRightEquiv p (alpha1 p t₁ 1) (alpha2 p t₁ 1) (Sum.inr (b, c)) := Fin.ext rfl
  rw [hr, hc, stepOneRight_castSucc_inr]

/-- Entrywise step identity for `genMatrixRightWith` at `(t₁ + 1, 1)` on the `A₂` block
(bottom row `t₁ + 1`). -/
theorem genMatrixRightWith_stepOne_last_inr (p t₁ : ℕ) (a : Fin (p - 1) → ZMod (p ^ 2))
    (ht₁ : 1 ≤ t₁) (b : Fin (p ^ 2)) (c : Fin (alpha2 p t₁ 1)) :
    genMatrixRightWith p (t₁ + 1) 1 a ⟨t₁ + 1, by omega⟩
        (finCongr (alpha2_succ_left p t₁ 1 ht₁ le_rfl).symm
          (stepOneRightEquiv p (alpha1 p t₁ 1) (alpha2 p t₁ 1) (Sum.inr (b, c)))) =
      (b.val : ZMod (p ^ 2)) := by
  rw [genMatrixRightWith_succ_left_one p t₁ a ht₁]
  simp only [Matrix.submatrix_apply, finCongr_apply]
  have hr : Fin.cast (by omega : t₁ + 1 + 1 = (t₁ + 1) + 1) ⟨t₁ + 1, by omega⟩ =
      Fin.last (t₁ + 1) := Fin.ext rfl
  have hc : Fin.cast (alpha2_succ_left p t₁ 1 ht₁ le_rfl)
      (Fin.cast (alpha2_succ_left p t₁ 1 ht₁ le_rfl).symm
        (stepOneRightEquiv p (alpha1 p t₁ 1) (alpha2 p t₁ 1) (Sum.inr (b, c)))) =
      stepOneRightEquiv p (alpha1 p t₁ 1) (alpha2 p t₁ 1) (Sum.inr (b, c)) := Fin.ext rfl
  rw [hr, hc, stepOneRight_last_inr]

end MatrixStepIdentities

end Papers.arxiv_2203_15657
