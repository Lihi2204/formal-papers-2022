module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Chang Hung, "Generalization of
   Completely Monotone Conjecture for Tsallis entropy", arXiv:2212.09269v1,
   https://arxiv.org/abs/2212.09269. Original paper Copyright (c) 2022 Li-Chang Hung, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09269.Algorithm

/-!
# Symbolic Differentiation Rules for `dtHatOp` and `ibpOp`

Derivation decomposition and closed-form iterates for the rescaled heat operator `dtHatOp` and
spatial integration-by-parts operator `ibpOp` from Section 3 of Li-Chang Hung, *"Generalization of
Completely Monotone Conjecture for Tsallis entropy"* (`arXiv:2212.09269v1`), used across
Sections 4–7 (`n = 2, 3, 4, 5`).

## Main declarations

* `stepDeriv`, `ibpOp_eq_add_stepDeriv`, `dtHatOp_eq_add_stepDeriv`
* `ibpOp_add`, `ibpOp_sub`, `ibpOp_C_mul`, `ibpOp_sum`
* `dtHatOp_iter_two_one`, `dtHatOp_iter_three_one`, `dtHatOp_iter_four_one`,
  `dtHatOp_iter_five_one`
* `dtHatOp_one_iter_one_X1_sq`, `dtHatOp_one_iter_two_X1_sq`, `dtHatOp_one_iter_three_X1_sq`

## Source correspondence (`arXiv:2212.09269v1`)

* Section 3 Steps (3)–(5) (`main.tex:847-892`): explicit symbolic evaluation of `S_0(ξ)` and
  `T_j(ξ)` for orders `n = 2, 3, 4, 5` and Shannon limits `α = 1`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2212_09269

open MvPolynomial

noncomputable section

section StepDeriv

/-- Coordinate shift derivation `P ↦ ∑ i ∈ P.vars, (X (i + k) - X k * X i) * pderiv i P` on
`MvPolynomial ℕ ℝ`, capturing the pure derivative part of `ibpOp` (`k = 1`) and `dtHatOp`
(`k = 2`). -/
def stepDeriv (k : ℕ) (P : MvPolynomial ℕ ℝ) : MvPolynomial ℕ ℝ :=
  ∑ i ∈ P.vars, (X (i + k) - X k * X i) * pderiv i P

/-- Unfolding lemma for `stepDeriv`. -/
theorem stepDeriv_def (k : ℕ) (P : MvPolynomial ℕ ℝ) :
    stepDeriv k P = ∑ i ∈ P.vars, (X (i + k) - X k * X i) * pderiv i P := rfl

private lemma stepDeriv_eq_sum_of_subset (k : ℕ) {P : MvPolynomial ℕ ℝ} {s : Finset ℕ}
    (hs : P.vars ⊆ s) :
    stepDeriv k P = ∑ i ∈ s, (X (i + k) - X k * X i) * pderiv i P :=
  Finset.sum_subset hs fun _ _ hi ↦ by simp [pderiv_eq_zero_of_notMem_vars hi]

/-- Decomposition of `ibpOp α Q` into multiplication plus `stepDeriv 1 Q`. -/
theorem ibpOp_eq_add_stepDeriv (α : ℝ) (Q : MvPolynomial ℕ ℝ) :
    ibpOp α Q = C α * X 1 * Q + stepDeriv 1 Q := rfl

/-- Decomposition of `dtHatOp α P` into multiplication plus `stepDeriv 2 P`. -/
theorem dtHatOp_eq_add_stepDeriv (α : ℝ) (P : MvPolynomial ℕ ℝ) :
    dtHatOp α P = C α * X 2 * P + stepDeriv 2 P := rfl

@[simp] theorem stepDeriv_C (k : ℕ) (c : ℝ) : stepDeriv k (C c) = 0 := by
  simp [stepDeriv_def]

@[simp] theorem stepDeriv_zero (k : ℕ) : stepDeriv k 0 = 0 := by
  simpa using stepDeriv_C k 0

@[simp] theorem stepDeriv_one (k : ℕ) : stepDeriv k 1 = 0 := by
  simpa using stepDeriv_C k 1

@[simp] theorem stepDeriv_ofNat (k n : ℕ) [n.AtLeastTwo] :
    stepDeriv k (ofNat(n) : MvPolynomial ℕ ℝ) = 0 := by
  rw [show (ofNat(n) : MvPolynomial ℕ ℝ) = C (n : ℝ) from (map_natCast C n).symm, stepDeriv_C]

@[simp] theorem stepDeriv_X (k i : ℕ) :
    stepDeriv k (X i) = X (i + k) - X k * X i := by
  simp [stepDeriv_def, vars_X]

@[simp] theorem stepDeriv_add (k : ℕ) (A B : MvPolynomial ℕ ℝ) :
    stepDeriv k (A + B) = stepDeriv k A + stepDeriv k B := by
  classical
  let s := A.vars ∪ B.vars
  rw [stepDeriv_eq_sum_of_subset k (vars_add_subset A B),
    stepDeriv_eq_sum_of_subset k Finset.subset_union_left (s := s),
    stepDeriv_eq_sum_of_subset k Finset.subset_union_right (s := s), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_add, mul_add]

@[simp] theorem stepDeriv_mul (k : ℕ) (A B : MvPolynomial ℕ ℝ) :
    stepDeriv k (A * B) = A * stepDeriv k B + B * stepDeriv k A := by
  classical
  let s := A.vars ∪ B.vars
  rw [stepDeriv_eq_sum_of_subset k (vars_mul A B),
    stepDeriv_eq_sum_of_subset k Finset.subset_union_right (s := s),
    stepDeriv_eq_sum_of_subset k Finset.subset_union_left (s := s),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

@[simp] theorem stepDeriv_neg (k : ℕ) (A : MvPolynomial ℕ ℝ) :
    stepDeriv k (-A) = -stepDeriv k A := by
  rw [show -A = C (-1) * A by simp, stepDeriv_mul, stepDeriv_C]
  simp

@[simp] theorem stepDeriv_sub (k : ℕ) (A B : MvPolynomial ℕ ℝ) :
    stepDeriv k (A - B) = stepDeriv k A - stepDeriv k B := by
  rw [sub_eq_add_neg, stepDeriv_add, stepDeriv_neg, sub_eq_add_neg]

@[simp] theorem stepDeriv_pow (k : ℕ) (A : MvPolynomial ℕ ℝ) :
    ∀ m : ℕ, stepDeriv k (A ^ m) = C (m : ℝ) * A ^ (m - 1) * stepDeriv k A
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, stepDeriv_mul, stepDeriv_pow k A m]
    cases m with
    | zero =>
      simp only [Nat.reduceSub, pow_zero, Nat.cast_zero, map_zero, zero_mul, mul_zero, add_zero,
        one_mul, zero_add, Nat.cast_one, map_one]
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
      rw [pow_succ A m]
      ring

/-- Additivity of `ibpOp α`. -/
theorem ibpOp_add (α : ℝ) (A B : MvPolynomial ℕ ℝ) :
    ibpOp α (A + B) = ibpOp α A + ibpOp α B := by
  simp only [ibpOp_eq_add_stepDeriv, stepDeriv_add]; ring

/-- Subtraction law for `ibpOp α`. -/
theorem ibpOp_sub (α : ℝ) (A B : MvPolynomial ℕ ℝ) :
    ibpOp α (A - B) = ibpOp α A - ibpOp α B := by
  simp only [ibpOp_eq_add_stepDeriv, stepDeriv_sub]; ring

/-- Scalar linearity of `ibpOp α` with respect to `MvPolynomial.C c`. -/
theorem ibpOp_C_mul (α c : ℝ) (A : MvPolynomial ℕ ℝ) :
    ibpOp α (C c * A) = C c * ibpOp α A := by
  simp only [ibpOp_eq_add_stepDeriv, stepDeriv_mul, stepDeriv_C]; ring

/-- Finite-sum linearity of `ibpOp α`. -/
theorem ibpOp_sum {ι : Type*} (α : ℝ) (s : Finset ι) (f : ι → MvPolynomial ℕ ℝ) :
    ibpOp α (∑ j ∈ s, f j) = ∑ j ∈ s, ibpOp α (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ibpOp_eq_add_stepDeriv]
  | insert a s ha ih => rw [Finset.sum_insert ha, ibpOp_add, ih, Finset.sum_insert ha]

/-- Explicit formula for `ibpOp α` on a product of coordinate powers: avoids computing `vars`. -/
theorem ibpOp_monomial_fin {m : ℕ} (α : ℝ) (p : Fin m → ℕ) :
    ibpOp α (ibpMonomial m p) =
      C α * X 1 * (∏ i : Fin m, X (i.1 + 1) ^ (p i)) +
        stepDeriv 1 (∏ i : Fin m, X (i.1 + 1) ^ (p i)) := by
  rw [ibpMonomial_def, ibpOp_eq_add_stepDeriv]

end StepDeriv

section IteratedDtHat

/-- Second rescaled time derivative `(dtHatOp α)^[2] 1`. -/
theorem dtHatOp_iter_two_one (α : ℝ) :
    (dtHatOp α)^[2] 1 = C (α * (α - 1)) * X 2 ^ 2 + C α * X 4 := by
  change dtHatOp α (dtHatOp α 1) = _
  simp only [dtHatOp_eq_add_stepDeriv, stepDeriv_one, mul_one, add_zero, stepDeriv_mul,
    stepDeriv_C, stepDeriv_X]
  simp only [map_sub, map_mul, map_one]
  ring

/-- Third rescaled time derivative `(dtHatOp α)^[3] 1`. -/
theorem dtHatOp_iter_three_one (α : ℝ) :
    (dtHatOp α)^[3] 1 =
      C (α * (α - 1) * (α - 2)) * X 2 ^ 3 + C (3 * α * (α - 1)) * X 2 * X 4 + C α * X 6 := by
  change dtHatOp α ((dtHatOp α)^[2] 1) = _
  rw [dtHatOp_iter_two_one]
  simp only [dtHatOp_eq_add_stepDeriv, stepDeriv_add, stepDeriv_mul, stepDeriv_pow, stepDeriv_C,
    stepDeriv_X]
  simp only [Nat.cast_ofNat, map_ofNat, map_sub, map_mul, map_one]
  ring

/-- Fourth rescaled time derivative `(dtHatOp α)^[4] 1`. -/
theorem dtHatOp_iter_four_one (α : ℝ) :
    (dtHatOp α)^[4] 1 =
      C (α * (α - 1) * (α - 2) * (α - 3)) * X 2 ^ 4 +
        C (6 * α * (α - 1) * (α - 2)) * X 2 ^ 2 * X 4 +
        C (3 * α * (α - 1)) * X 4 ^ 2 +
        C (4 * α * (α - 1)) * X 2 * X 6 +
        C α * X 8 := by
  change dtHatOp α ((dtHatOp α)^[3] 1) = _
  rw [dtHatOp_iter_three_one]
  simp only [dtHatOp_eq_add_stepDeriv, stepDeriv_add, stepDeriv_mul, stepDeriv_pow, stepDeriv_C,
    stepDeriv_X]
  simp only [Nat.cast_ofNat, map_ofNat, map_sub, map_mul, map_one]
  ring

/-- Fifth rescaled time derivative `(dtHatOp α)^[5] 1`. -/
theorem dtHatOp_iter_five_one (α : ℝ) :
    (dtHatOp α)^[5] 1 =
      C (α * (α - 1) * (α - 2) * (α - 3) * (α - 4)) * X 2 ^ 5 +
        C (10 * α * (α - 1) * (α - 2) * (α - 3)) * X 2 ^ 3 * X 4 +
        C (15 * α * (α - 1) * (α - 2)) * X 2 * X 4 ^ 2 +
        C (10 * α * (α - 1) * (α - 2)) * X 2 ^ 2 * X 6 +
        C (10 * α * (α - 1)) * X 4 * X 6 +
        C (5 * α * (α - 1)) * X 2 * X 8 +
        C α * X 10 := by
  change dtHatOp α ((dtHatOp α)^[4] 1) = _
  rw [dtHatOp_iter_four_one]
  simp only [dtHatOp_eq_add_stepDeriv, stepDeriv_add, stepDeriv_mul, stepDeriv_pow, stepDeriv_C,
    stepDeriv_X]
  simp only [Nat.cast_ofNat, map_ofNat, map_sub, map_mul, map_one]
  ring

/-- First Shannon rescaled derivative `(dtHatOp 1)^[1] (X 1 ^ 2)` (for `n = 2` Shannon limit). -/
theorem dtHatOp_one_iter_one_X1_sq :
    (dtHatOp 1)^[1] (X 1 ^ 2) = 2 * X 1 * X 3 - X 1 ^ 2 * X 2 := by
  change dtHatOp 1 (X 1 ^ 2) = _
  simp only [dtHatOp_eq_add_stepDeriv, stepDeriv_pow, stepDeriv_X, Nat.cast_ofNat, map_ofNat,
    map_one]
  ring

/-- Second Shannon rescaled derivative `(dtHatOp 1)^[2] (X 1 ^ 2)` (for `n = 3` Shannon limit). -/
theorem dtHatOp_one_iter_two_X1_sq :
    (dtHatOp 1)^[2] (X 1 ^ 2) =
      2 * X 3 ^ 2 + 2 * X 1 * X 5 - 4 * X 1 * X 2 * X 3 - X 1 ^ 2 * X 4 +
        2 * X 1 ^ 2 * X 2 ^ 2 := by
  change dtHatOp 1 ((dtHatOp 1)^[1] (X 1 ^ 2)) = _
  rw [dtHatOp_one_iter_one_X1_sq]
  simp only [dtHatOp_eq_add_stepDeriv, stepDeriv_sub, stepDeriv_mul, stepDeriv_pow,
    stepDeriv_ofNat, stepDeriv_X, Nat.cast_ofNat, map_ofNat, map_one]
  ring

/-- Third Shannon rescaled derivative `(dtHatOp 1)^[3] (X 1 ^ 2)` (for `n = 4` Shannon limit). -/
theorem dtHatOp_one_iter_three_X1_sq :
    (dtHatOp 1)^[3] (X 1 ^ 2) =
      6 * X 3 * X 5 + 2 * X 1 * X 7 - 6 * X 2 * X 3 ^ 2 - 6 * X 1 * X 2 * X 5 -
        6 * X 1 * X 3 * X 4 + 12 * X 1 * X 2 ^ 2 * X 3 - X 1 ^ 2 * X 6 +
        6 * X 1 ^ 2 * X 2 * X 4 - 6 * X 1 ^ 2 * X 2 ^ 3 := by
  change dtHatOp 1 ((dtHatOp 1)^[2] (X 1 ^ 2)) = _
  rw [dtHatOp_one_iter_two_X1_sq]
  simp only [dtHatOp_eq_add_stepDeriv, stepDeriv_add, stepDeriv_sub, stepDeriv_mul, stepDeriv_pow,
    stepDeriv_ofNat, stepDeriv_X, Nat.cast_ofNat, map_ofNat, map_one]
  ring

end IteratedDtHat

end
end Papers.arxiv_2212_09269
