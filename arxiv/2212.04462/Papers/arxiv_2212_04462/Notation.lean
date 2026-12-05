module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razin A. Shaikh, Quanlong Wang, Richie
   Yeung, "How to Sum and Exponentiate Hamiltonians in ZXW Calculus", arXiv:2212.04462,
   https://arxiv.org/abs/2212.04462, DOI: https://doi.org/10.4204/EPTCS.394.14. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2212_04462.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# ZXW Calculus: Derived Notation, `m`-Leg `W`-Spider, and Quantum Gate Bridges

This module formalizes Section 2.2 (all 5 derived notations) and the Section 2.4 Remark
(the `m`-legged `W`-spider, ) of `arXiv:2212.04462`, together
with exact semantic formulas and bridges to `Cslib.Quantum` (`pauliX`, `pauliZ`, `Gate.not`,
`Gate.pauliZ`, `Gate.cnot`, `ket`).

## Main definitions

- `ZXWDiag.scalarDiag`, `ZXWDiag.scaleDiag`: scalar diagrams via `zBox 0 0 (c - 1)`.
- `ZXWDiag.greenSpider`: original ZX green spider `Z(n, m, α) = zBox n m (exp (I * α))`.
- `ZXWDiag.triangle`, `ZXWDiag.triangleInv`, `ZXWDiag.triangleT`, `ZXWDiag.triangleInvT`:
  triangle `[[1, 1], [0, 1]]`, inverse triangle `[[1, -1], [0, 1]]`, and their transposes.
- `ZXWDiag.redSpider`, `ZXWDiag.pinkSpider`: Hadamard-conjugated green spider and its
  integer-rescaled algebraic counterpart (`τ ∈ {0, π}`).
- `ZXWDiag.sGate`, `ZXWDiag.sDagGate`, `ZXWDiag.vGate`, `ZXWDiag.vDagGate`: phase and `V = HSH`
  / `V† = HS†H` gates.
- `ZXWDiag.andGate`: `n`-input classical AND gate `△⁻¹ ∘ Z(n, 1, 0) ∘ △^{⊗n}`.
- `ZXWDiag.ket0`, `ZXWDiag.ket1`, `ZXWDiag.bra0`, `ZXWDiag.bra1`, `ZXWDiag.ket0N`,
  `ZXWDiag.pauliXDiag`, `ZXWDiag.pauliYDiag`, `ZXWDiag.pauliZDiag`, `ZXWDiag.hBoxDiag`,
  `ZXWDiag.czDiag`, `ZXWDiag.cnotDiag`.
- `ZXWDiag.wSpider`, `ZXWDiag.wSpiderT`: `m`-legged `W`-spider and its transpose.

## Main results

- `ZXWDiag.interp_triangle`, `ZXWDiag.interp_triangleInv`, `ZXWDiag.interp_pinkSpider`,
  `ZXWDiag.interp_andGate`: exact matrix interpretations of all Section 2.2 notations.
- `ZXWDiag.interp_pauliXDiag_eq_cslib_not`, `ZXWDiag.interp_pauliZDiag_eq_cslib_pauliZ`,
  `ZXWDiag.interp_cnotDiag_eq_cslib_cnot`: exact bridges to `Cslib.Quantum`.
- `ZXWDiag.interp_wSpider`, `ZXWDiag.interp_wSpider_ket0`, `ZXWDiag.interp_wSpider_ket1`:
  Remark (`mlegsblackspider0and1eq`).
-/

public section

namespace Papers.arxiv_2212_04462

open Matrix

namespace ZXWDiag

/-- Scalar diagram `0 → 0` evaluating to `c : ℂ` (`zBox 0 0 (c - 1)`). -/
def scalarDiag (c : ℂ) : ZXWDiag 0 0 := .zBox 0 0 (c - 1)

theorem interp_scalarDiag (c : ℂ) (y x : Fin 0 → Bool) :
    (scalarDiag c).interp y x = c := by
  simp only [scalarDiag, interp_zBox, zBoxMatrix_apply, IsEmpty.forall_iff, and_self, ↓reduceIte]
  ring

/-- Multiply any diagram `d : ZXWDiag n m` by a complex scalar `c`. -/
def scaleDiag {n m : ℕ} (c : ℂ) (d : ZXWDiag n m) : ZXWDiag n m :=
  ((scalarDiag c).tens d).cast (Nat.zero_add n) (Nat.zero_add m)

@[simp]
theorem interp_scaleDiag {n m : ℕ} (c : ℂ) (d : ZXWDiag n m) :
    (scaleDiag c d).interp = c • d.interp := by
  ext y x
  simp only [scaleDiag, interp_cast, qCast_apply, interp_tens, qKron_apply, interp_scalarDiag,
    Matrix.smul_apply, smul_eq_mul]
  congr 1
  congr 1
  · funext i; congr 1; exact Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd, Nat.zero_add])
  · funext j; congr 1; exact Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd, Nat.zero_add])

/-- Section 2.2 (1): Original ZX green spider with phase `α : ℝ`. -/
noncomputable def greenSpider (n m : ℕ) (α : ℝ) : ZXWDiag n m :=
  .zBox n m (Complex.exp (Complex.I * α))

theorem interp_greenSpider (n m : ℕ) (α : ℝ) (y : Fin m → Bool) (x : Fin n → Bool) :
    (greenSpider n m α).interp y x =
      (if (∀ i, y i = false) ∧ (∀ j, x j = false) then (1 : ℂ) else 0) +
      (if (∀ i, y i = true) ∧ (∀ j, x j = true) then Complex.exp (Complex.I * α) else 0) := by
  simp only [greenSpider, interp_zBox, zBoxMatrix_apply]

/-- Section 2.2 (2): The triangle `△ = [[1, 1], [0, 1]]`, expressed via `W` and a green spider
`⟨0| + ⟨1|`. -/
def triangle : ZXWDiag 1 1 :=
  ((ZXWDiag.id.tens (.zBox 1 0 1)).cast rfl (Nat.add_zero 1)).comp .w1to2

theorem interp_triangle (y x : Fin 1 → Bool) :
    triangle.interp y x =
      match y 0, x 0 with
      | false, false => 1
      | false, true => 1
      | true, false => 0
      | true, true => 1 := by
  rw [triangle, interp_comp, Matrix.mul_apply, sum_fin2_bool]
  simp only [interp_cast, qCast_apply, interp_tens, qKron_apply, interp_id, interp_zBox,
    zBoxMatrix_apply, interp_w1to2, w1to2Matrix_apply, Matrix.one_apply, IsEmpty.forall_iff,
    true_and, funext_iff, Fin.forall_fin_one]
  cases hy0 : y 0 <;> cases x 0 <;> simp [hy0]

/-- Section 2.2 (2): Inverse triangle `△⁻¹ = [[1, -1], [0, 1]]`, expressed via `Z(π) ∘ △ ∘ Z(π)`. -/
def triangleInv : ZXWDiag 1 1 :=
  (ZXWDiag.zBox 1 1 (-1)).comp (triangle.comp (ZXWDiag.zBox 1 1 (-1)))

theorem interp_triangleInv (y x : Fin 1 → Bool) :
    triangleInv.interp y x =
      match y 0, x 0 with
      | false, false => 1
      | false, true => -1
      | true, false => 0
      | true, true => 1 := by
  simp only [triangleInv, interp_comp, Matrix.mul_apply, sum_fin1_bool, interp_zBox,
    zBoxMatrix_apply, interp_triangle]
  cases hy0 : y 0 <;> cases hx0 : x 0 <;>
    simp [Fin.forall_fin_one, hy0, hx0]

/-- Section 2.2 (2): Transposed triangle `△ᵀ = [[1, 0], [1, 1]]`. -/
def triangleT : ZXWDiag 1 1 := triangle.transpose

theorem interp_triangleT (y x : Fin 1 → Bool) :
    triangleT.interp y x =
      match y 0, x 0 with
      | false, false => 1
      | false, true => 0
      | true, false => 1
      | true, true => 1 := by
  rw [triangleT, interp_transpose, Matrix.transpose_apply, interp_triangle]
  cases y 0 <;> cases x 0 <;> rfl

/-- Section 2.2 (2): Transposed inverse triangle `(△⁻¹)ᵀ = [[1, 0], [-1, 1]]`. -/
def triangleInvT : ZXWDiag 1 1 := triangleInv.transpose

theorem interp_triangleInvT (y x : Fin 1 → Bool) :
    triangleInvT.interp y x =
      match y 0, x 0 with
      | false, false => 1
      | false, true => 0
      | true, false => -1
      | true, true => 1 := by
  rw [triangleInvT, interp_transpose, Matrix.transpose_apply, interp_triangleInv]
  cases y 0 <;> cases x 0 <;> rfl

/-- Section 2.2 (3): Original ZX red spider `H^{⊗m} ∘ Z(n, m, α) ∘ H^{⊗n}`. -/
noncomputable def redSpider (n m : ℕ) (α : ℝ) : ZXWDiag n m :=
  (tensPow .hadamard m).comp ((greenSpider n m α).comp (tensPow .hadamard n))

private theorem prod_hadamard_false (m : ℕ) (y : Fin m → Bool) :
    (∏ i : Fin m, hadamardMatrix (fun _ ↦ y i) (fun _ ↦ false)) =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ m) := by
  have h1 : ∀ i : Fin m,
      hadamardMatrix (fun _ ↦ y i) (fun _ ↦ false) = ((Real.sqrt 2)⁻¹ : ℝ) := fun i ↦ by
    rw [hadamardMatrix_apply]
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, one_mul]
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_inv]

private theorem prod_hadamard_true (m : ℕ) (y : Fin m → Bool) :
    (∏ i : Fin m, hadamardMatrix (fun _ ↦ y i) (fun _ ↦ true)) =
      (if xorBits y then (-1 : ℂ) else 1) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ m) := by
  have h1 : ∀ i : Fin m,
      hadamardMatrix (fun _ ↦ y i) (fun _ ↦ true) =
        (if y i then (-1 : ℂ) else 1) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := fun i ↦ by
    rw [hadamardMatrix_apply]
    simp only [Bool.and_true, Complex.ofReal_inv]
  simp_rw [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    prod_sign_eq_xorBits]

private theorem prod_hadamard_false_left (n : ℕ) (x : Fin n → Bool) :
    (∏ j : Fin n, hadamardMatrix (fun _ ↦ false) (fun _ ↦ x j)) =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ n) := by
  have h1 : ∀ j : Fin n,
      hadamardMatrix (fun _ ↦ false) (fun _ ↦ x j) = ((Real.sqrt 2)⁻¹ : ℝ) := fun j ↦ by
    rw [hadamardMatrix_apply]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul]
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_inv]

private theorem prod_hadamard_true_left (n : ℕ) (x : Fin n → Bool) :
    (∏ j : Fin n, hadamardMatrix (fun _ ↦ true) (fun _ ↦ x j)) =
      (if xorBits x then (-1 : ℂ) else 1) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ n) := by
  have h1 : ∀ j : Fin n,
      hadamardMatrix (fun _ ↦ true) (fun _ ↦ x j) =
        hadamardMatrix (fun _ ↦ x j) (fun _ ↦ true) := fun j ↦ by
    rw [hadamardMatrix_apply, hadamardMatrix_apply, Bool.and_comm]
  simp_rw [h1]
  exact prod_hadamard_true n x

theorem interp_redSpider (n m : ℕ) (α : ℝ) (y : Fin m → Bool) (x : Fin n → Bool) :
    (redSpider n m α).interp y x =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ (n + m)) *
      (1 + Complex.exp (Complex.I * α) *
        (if xorBits y then (-1 : ℂ) else 1) * (if xorBits x then (-1 : ℂ) else 1)) := by
  simp only [redSpider, interp_comp, interp_tensPow, interp_hadamard]
  rw [Matrix.mul_apply]
  have hinner : ∀ w : Fin m → Bool,
      ((greenSpider n m α).interp * qTensorPi (fun _ : Fin n ↦ hadamardMatrix)) w x =
      (if ∀ i, w i = false then (1 : ℂ) else 0) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ n) +
      (if ∀ i, w i = true then Complex.exp (Complex.I * α) else 0) *
        ((if xorBits x then (-1 : ℂ) else 1) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ n)) := by
    intro w
    rw [Matrix.mul_apply]
    have hsplit : ∀ z : Fin n → Bool,
        (greenSpider n m α).interp w z * qTensorPi (fun _ : Fin n ↦ hadamardMatrix) z x =
        (if z = fun _ ↦ false then
          (if ∀ i, w i = false then (1 : ℂ) else 0) *
            qTensorPi (fun _ : Fin n ↦ hadamardMatrix) z x else 0) +
        (if z = fun _ ↦ true then
          (if ∀ i, w i = true then Complex.exp (Complex.I * α) else 0) *
            qTensorPi (fun _ : Fin n ↦ hadamardMatrix) z x else 0) := by
      intro z
      rw [interp_greenSpider, add_mul]
      congr 1
      · by_cases hz : z = fun _ ↦ false
        · subst hz
          simp only [implies_true, and_true, ↓reduceIte]
        · have hnot : ¬∀ j, z j = false := fun hall ↦ hz (funext hall)
          simp only [hz, hnot, and_false, ↓reduceIte, zero_mul]
      · by_cases hz : z = fun _ ↦ true
        · subst hz
          simp only [implies_true, and_true, ↓reduceIte]
        · have hnot : ¬∀ j, z j = true := fun hall ↦ hz (funext hall)
          simp only [hz, hnot, and_false, ↓reduceIte, zero_mul]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (fun _ : Fin n ↦ false),
      Finset.sum_ite_eq' Finset.univ (fun _ : Fin n ↦ true)]
    simp only [Finset.mem_univ, ↓reduceIte, qTensorPi_apply, prod_hadamard_false_left,
      prod_hadamard_true_left]
  simp_rw [hinner]
  have houter : ∀ w : Fin m → Bool,
      qTensorPi (fun _ : Fin m ↦ hadamardMatrix) y w *
        ((if ∀ i, w i = false then (1 : ℂ) else 0) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ n) +
         (if ∀ i, w i = true then Complex.exp (Complex.I * α) else 0) *
          ((if xorBits x then (-1 : ℂ) else 1) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ n))) =
      (if w = fun _ ↦ false then
        qTensorPi (fun _ : Fin m ↦ hadamardMatrix) y w * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ n) else 0) +
      (if w = fun _ ↦ true then
        qTensorPi (fun _ : Fin m ↦ hadamardMatrix) y w *
          (Complex.exp (Complex.I * α) *
            ((if xorBits x then (-1 : ℂ) else 1) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ n))) else 0) := by
    intro w
    rw [mul_add]
    congr 1
    · by_cases hw : w = fun _ ↦ false
      · subst hw
        simp only [implies_true, ↓reduceIte, one_mul]
      · have hnot : ¬∀ i, w i = false := fun hall ↦ hw (funext hall)
        simp only [hw, hnot, ↓reduceIte, zero_mul, mul_zero]
    · by_cases hw : w = fun _ ↦ true
      · subst hw
        simp only [implies_true, ↓reduceIte]
      · have hnot : ¬∀ i, w i = true := fun hall ↦ hw (funext hall)
        simp only [hw, hnot, ↓reduceIte, zero_mul, mul_zero]
  simp_rw [houter]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (fun _ : Fin m ↦ false),
    Finset.sum_ite_eq' Finset.univ (fun _ : Fin m ↦ true)]
  simp only [Finset.mem_univ, ↓reduceIte, qTensorPi_apply, prod_hadamard_false, prod_hadamard_true]
  rw [pow_add]
  ring

/-- Section 2.2 (3): Pink spider (algebraic equivalent of the red spider for `τ ∈ {0, π}`,
rescaled to have integer matrix entries `∑_{⊕y ⊕ ⊕x = p} |y⟩⟨x|`). -/
noncomputable def pinkSpider (n m : ℕ) (p : Bool) : ZXWDiag n m :=
  scaleDiag (((Real.sqrt 2 : ℂ) ^ (n + m)) / 2) (redSpider n m (if p then Real.pi else 0))

theorem interp_pinkSpider (n m : ℕ) (p : Bool) (y : Fin m → Bool) (x : Fin n → Bool) :
    (pinkSpider n m p).interp y x = if (xorBits y ^^ xorBits x) = p then 1 else 0 := by
  simp only [pinkSpider, interp_scaleDiag, Matrix.smul_apply, smul_eq_mul, interp_redSpider]
  have hsqrt : ((Real.sqrt 2 : ℂ) ^ (n + m)) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ (n + m)) = 1 := by
    rw [← mul_pow]
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
    rw [mul_inv_cancel₀ hne, one_pow]
  have hstep :
      (((Real.sqrt 2 : ℂ) ^ (n + m)) / 2) *
        ((((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ (n + m)) *
          (1 + Complex.exp (Complex.I * (if p then Real.pi else 0)) *
            (if xorBits y then (-1 : ℂ) else 1) * (if xorBits x then (-1 : ℂ) else 1))) =
      (1 / 2 : ℂ) *
        (1 + Complex.exp (Complex.I * (if p then Real.pi else 0)) *
          (if xorBits y then (-1 : ℂ) else 1) * (if xorBits x then (-1 : ℂ) else 1)) := by
    have hmul :
        (((Real.sqrt 2 : ℂ) ^ (n + m)) / 2) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ (n + m)) = 1 / 2 := by
      calc (((Real.sqrt 2 : ℂ) ^ (n + m)) / 2) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ (n + m))
          = (((Real.sqrt 2 : ℂ) ^ (n + m)) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ (n + m))) / 2 := by ring
        _ = 1 / 2 := by rw [hsqrt]
    rw [← mul_assoc, hmul]
  rw [hstep]
  have hexp_pi : Complex.exp (Complex.I * ↑Real.pi) = -1 := by
    rw [mul_comm]
    exact Complex.exp_pi_mul_I
  cases p <;> cases xorBits y <;> cases xorBits x <;>
    simp [hexp_pi] <;> ring

/-- Phase gate `S = Z(π/2) = diag(1, i)`. -/
noncomputable def sGate : ZXWDiag 1 1 := greenSpider 1 1 (Real.pi / 2)

/-- Inverse phase gate `S† = Z(-π/2) = diag(1, -i)`. -/
noncomputable def sDagGate : ZXWDiag 1 1 := greenSpider 1 1 (-(Real.pi / 2))

theorem interp_sGate (y x : Fin 1 → Bool) :
    sGate.interp y x =
      match y 0, x 0 with
      | false, false => 1
      | true, true => Complex.I
      | _, _ => 0 := by
  rw [sGate, interp_greenSpider]
  have hexp : Complex.exp (Complex.I * ↑(Real.pi / 2)) = Complex.I := by
    have hmul : Complex.I * ↑(Real.pi / 2) = ↑Real.pi / 2 * Complex.I := by push_cast; ring
    rw [hmul, Complex.exp_pi_div_two_mul_I]
  rw [hexp]
  cases hy : y 0 <;> cases hx : x 0 <;> simp [Fin.forall_fin_one, hy, hx]

theorem interp_sDagGate (y x : Fin 1 → Bool) :
    sDagGate.interp y x =
      match y 0, x 0 with
      | false, false => 1
      | true, true => -Complex.I
      | _, _ => 0 := by
  rw [sDagGate, interp_greenSpider]
  have hexp : Complex.exp (Complex.I * ↑(-(Real.pi / 2))) = -Complex.I := by
    have hmul : Complex.I * ↑(-(Real.pi / 2)) = -(↑Real.pi / 2 * Complex.I) := by push_cast; ring
    rw [hmul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [hexp]
  cases hy : y 0 <;> cases hx : x 0 <;> simp [Fin.forall_fin_one, hy, hx]

/-- Section 2.2 (4): Plus gate `V = H S H`. -/
noncomputable def vGate : ZXWDiag 1 1 :=
  ZXWDiag.hadamard.comp (sGate.comp ZXWDiag.hadamard)

/-- Section 2.2 (4): Minus gate `V† = H S† H`. -/
noncomputable def vDagGate : ZXWDiag 1 1 :=
  ZXWDiag.hadamard.comp (sDagGate.comp ZXWDiag.hadamard)

private theorem inv_sqrt2_mul_self_complex :
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = 1 / 2 := by
  have hr : ((Real.sqrt 2 : ℝ)⁻¹ : ℝ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℝ) = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hc := congrArg (Complex.ofReal : ℝ → ℂ) hr
  simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] using hc

theorem interp_vGate (y x : Fin 1 → Bool) :
    vGate.interp y x =
      if y 0 = x 0 then (1 + Complex.I) / 2 else (1 - Complex.I) / 2 := by
  simp only [vGate, interp_comp, Matrix.mul_apply, sum_fin1_bool, interp_hadamard,
    hadamardMatrix_apply, interp_sGate, Complex.ofReal_inv]
  have hsq := inv_sqrt2_mul_self_complex
  cases hy : y 0 <;> cases hx : x 0
  · simp; linear_combination (1 + Complex.I) * hsq
  · simp; linear_combination (1 - Complex.I) * hsq
  · simp; linear_combination (1 - Complex.I) * hsq
  · simp; linear_combination (1 + Complex.I) * hsq

theorem interp_vDagGate (y x : Fin 1 → Bool) :
    vDagGate.interp y x =
      if y 0 = x 0 then (1 - Complex.I) / 2 else (1 + Complex.I) / 2 := by
  simp only [vDagGate, interp_comp, Matrix.mul_apply, sum_fin1_bool, interp_hadamard,
    hadamardMatrix_apply, interp_sDagGate, Complex.ofReal_inv]
  have hsq := inv_sqrt2_mul_self_complex
  cases hy : y 0 <;> cases hx : x 0
  · simp; linear_combination (1 - Complex.I) * hsq
  · simp; linear_combination (1 + Complex.I) * hsq
  · simp; linear_combination (1 + Complex.I) * hsq
  · simp; linear_combination (1 - Complex.I) * hsq

/-- `V†` is the conjugate transpose (and inverse) of `V`. -/
theorem vDagGate_eq_conjTranspose : vDagGate.interp = vGate.interpᴴ := by
  ext y x
  rw [Matrix.conjTranspose_apply, interp_vDagGate, interp_vGate]
  cases y 0 <;> cases x 0 <;> simp <;> ring

theorem vDagGate_mul_vGate : vDagGate.interp * vGate.interp = 1 := by
  ext y x
  rw [Matrix.mul_apply, sum_fin1_bool, Matrix.one_apply]
  simp only [interp_vDagGate, interp_vGate]
  have h1 : (1 - Complex.I) / 2 * ((1 + Complex.I) / 2) +
      (1 + Complex.I) / 2 * ((1 - Complex.I) / 2) = 1 := by
    calc (1 - Complex.I) / 2 * ((1 + Complex.I) / 2) +
          (1 + Complex.I) / 2 * ((1 - Complex.I) / 2)
        = (1 - Complex.I ^ 2) / 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  have h0 : (1 - Complex.I) / 2 * ((1 - Complex.I) / 2) +
      (1 + Complex.I) / 2 * ((1 + Complex.I) / 2) = 0 := by
    calc (1 - Complex.I) / 2 * ((1 - Complex.I) / 2) +
          (1 + Complex.I) / 2 * ((1 + Complex.I) / 2)
        = (1 + Complex.I ^ 2) / 2 := by ring
      _ = 0 := by rw [Complex.I_sq]; norm_num
  cases hy : y 0 <;> cases hx : x 0
  · have heq : y = x := funext fun i ↦ by rw [Fin.eq_zero i, hy, hx]
    simp only [heq, ↓reduceIte, Bool.false_eq_true]
    exact h1
  · have hne : y ≠ x := fun h ↦ by
      have := congrFun h 0; rw [hy, hx] at this; exact Bool.noConfusion this
    simp only [hne, ↓reduceIte, Bool.false_eq_true]
    exact h0
  · have hne : y ≠ x := fun h ↦ by
      have := congrFun h 0; rw [hy, hx] at this; exact Bool.noConfusion this
    simp only [hne, ↓reduceIte, Bool.true_eq_false]
    rw [add_comm]; exact h0
  · have heq : y = x := funext fun i ↦ by rw [Fin.eq_zero i, hy, hx]
    simp only [heq, ↓reduceIte, Bool.true_eq_false]
    rw [add_comm]; exact h1

theorem vGate_mul_vDagGate : vGate.interp * vDagGate.interp = 1 := by
  ext y x
  rw [Matrix.mul_apply, sum_fin1_bool, Matrix.one_apply]
  simp only [interp_vDagGate, interp_vGate]
  have h1 : (1 + Complex.I) / 2 * ((1 - Complex.I) / 2) +
      (1 - Complex.I) / 2 * ((1 + Complex.I) / 2) = 1 := by
    calc (1 + Complex.I) / 2 * ((1 - Complex.I) / 2) +
          (1 - Complex.I) / 2 * ((1 + Complex.I) / 2)
        = (1 - Complex.I ^ 2) / 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  have h0 : (1 + Complex.I) / 2 * ((1 + Complex.I) / 2) +
      (1 - Complex.I) / 2 * ((1 - Complex.I) / 2) = 0 := by
    calc (1 + Complex.I) / 2 * ((1 + Complex.I) / 2) +
          (1 - Complex.I) / 2 * ((1 - Complex.I) / 2)
        = (1 + Complex.I ^ 2) / 2 := by ring
      _ = 0 := by rw [Complex.I_sq]; norm_num
  cases hy : y 0 <;> cases hx : x 0
  · have heq : y = x := funext fun i ↦ by rw [Fin.eq_zero i, hy, hx]
    simp only [heq, ↓reduceIte, Bool.false_eq_true]
    exact h1
  · have hne : y ≠ x := fun h ↦ by
      have := congrFun h 0; rw [hy, hx] at this; exact Bool.noConfusion this
    simp only [hne, ↓reduceIte, Bool.false_eq_true]
    exact h0
  · have hne : y ≠ x := fun h ↦ by
      have := congrFun h 0; rw [hy, hx] at this; exact Bool.noConfusion this
    simp only [hne, ↓reduceIte, Bool.true_eq_false]
    rw [add_comm]; exact h0
  · have heq : y = x := funext fun i ↦ by rw [Fin.eq_zero i, hy, hx]
    simp only [heq, ↓reduceIte, Bool.true_eq_false]
    rw [add_comm]; exact h1

/-- Section 2.2 (5): The `n`-input classical AND box `△⁻¹ ∘ Z(n, 1, 0) ∘ △^{⊗n}`. -/
def andGate (n : ℕ) : ZXWDiag n 1 :=
  triangleInv.comp ((ZXWDiag.zBox n 1 1).comp (tensPow triangle n))

theorem interp_andGate (n : ℕ) (y : Fin 1 → Bool) (x : Fin n → Bool) :
    (andGate n).interp y x = if y 0 = decide (∀ i, x i = true) then 1 else 0 := by
  simp only [andGate, interp_comp, interp_tensPow]
  have hmid : ∀ w : Fin 1 → Bool,
      ((ZXWDiag.zBox n 1 1).interp * qTensorPi (fun _ : Fin n ↦ triangle.interp)) w x =
      if w 0 = false then 1 else if ∀ i, x i = true then 1 else 0 := by
    intro w
    rw [Matrix.mul_apply]
    have hsplit : ∀ z : Fin n → Bool,
        (ZXWDiag.zBox n 1 1).interp w z * qTensorPi (fun _ : Fin n ↦ triangle.interp) z x =
        (if z = fun _ ↦ false then
          (if w 0 = false then (1 : ℂ) else 0) * qTensorPi (fun _ : Fin n ↦ triangle.interp) z x
         else 0) +
        (if z = fun _ ↦ true then
          (if w 0 = true then (1 : ℂ) else 0) * qTensorPi (fun _ : Fin n ↦ triangle.interp) z x
         else 0) := by
      intro z
      rw [interp_zBox, zBoxMatrix_apply, add_mul]
      congr 1
      · by_cases hz : z = fun _ ↦ false
        · subst hz
          simp only [implies_true, and_true, Fin.forall_fin_one, ↓reduceIte]
        · have hnot : ¬∀ j, z j = false := fun hall ↦ hz (funext hall)
          simp only [hz, hnot, and_false, ↓reduceIte, zero_mul]
      · by_cases hz : z = fun _ ↦ true
        · subst hz
          simp only [implies_true, and_true, Fin.forall_fin_one, ↓reduceIte]
        · have hnot : ¬∀ j, z j = true := fun hall ↦ hz (funext hall)
          simp only [hz, hnot, and_false, ↓reduceIte, zero_mul]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (fun _ : Fin n ↦ false),
      Finset.sum_ite_eq' Finset.univ (fun _ : Fin n ↦ true)]
    simp only [Finset.mem_univ, ↓reduceIte, qTensorPi_apply]
    have hp0 : (∏ i : Fin n, triangle.interp (fun _ ↦ false) (fun _ ↦ x i)) = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [interp_triangle]
      cases x i <;> rfl
    have hp1 : (∏ i : Fin n, triangle.interp (fun _ ↦ true) (fun _ ↦ x i)) =
        if ∀ i, x i = true then (1 : ℂ) else 0 := by
      by_cases hall : ∀ i, x i = true
      · simp only [hall, implies_true, ↓reduceIte]
        refine Finset.prod_eq_one fun i _ ↦ ?_
        rw [interp_triangle]
      · simp only [hall, ↓reduceIte]
        push Not at hall
        rcases hall with ⟨i, hi⟩
        have hfalse : x i = false := by cases hxi : x i <;> simp_all
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [interp_triangle, hfalse]
    rw [hp0, hp1, mul_one]
    cases hw : w 0 <;> simp
  rw [Matrix.mul_apply, sum_fin1_bool]
  rw [hmid, hmid, interp_triangleInv, interp_triangleInv]
  by_cases hall : ∀ i, x i = true <;> cases hy : y 0 <;>
    simp [hall]

/-- Computational basis state `|0⟩` as the pink `0` spider `0 → 1`. -/
noncomputable def ket0 : ZXWDiag 0 1 := pinkSpider 0 1 false

/-- Computational basis state `|1⟩` as the pink `π` spider `0 → 1`. -/
noncomputable def ket1 : ZXWDiag 0 1 := pinkSpider 0 1 true

/-- Computational basis effect `⟨0|` as the pink `0` spider `1 → 0`. -/
noncomputable def bra0 : ZXWDiag 1 0 := pinkSpider 1 0 false

/-- Computational basis effect `⟨1|` as the pink `π` spider `1 → 0`. -/
noncomputable def bra1 : ZXWDiag 1 0 := pinkSpider 1 0 true

theorem interp_ket0 (y : Fin 1 → Bool) (x : Fin 0 → Bool) :
    ket0.interp y x = if y 0 = false then 1 else 0 := by
  rw [ket0, interp_pinkSpider, xorBits_one, xorBits_zero, Bool.xor_false]

theorem interp_ket1 (y : Fin 1 → Bool) (x : Fin 0 → Bool) :
    ket1.interp y x = if y 0 = true then 1 else 0 := by
  rw [ket1, interp_pinkSpider, xorBits_one, xorBits_zero, Bool.xor_false]

theorem interp_bra0 (y : Fin 0 → Bool) (x : Fin 1 → Bool) :
    bra0.interp y x = if x 0 = false then 1 else 0 := by
  rw [bra0, interp_pinkSpider, xorBits_zero, xorBits_one, Bool.false_xor]

theorem interp_bra1 (y : Fin 0 → Bool) (x : Fin 1 → Bool) :
    bra1.interp y x = if x 0 = true then 1 else 0 := by
  rw [bra1, interp_pinkSpider, xorBits_zero, xorBits_one, Bool.false_xor]

/-- `n`-qubit all-zeros computational basis state `|0⟩^{⊗n}`. -/
noncomputable def ket0N : (n : ℕ) → ZXWDiag 0 n
  | 0 => .empty
  | n + 1 => (ket0N n).tens ket0

theorem interp_ket0N (n : ℕ) (y : Fin n → Bool) (x : Fin 0 → Bool) :
    (ket0N n).interp y x = if ∀ i, y i = false then 1 else 0 := by
  induction n generalizing x with
  | zero =>
    have hx : x = y := funext fun i ↦ Fin.elim0 i
    subst hx
    simp only [ket0N, interp_empty, Matrix.one_apply_eq, IsEmpty.forall_iff, ↓reduceIte]
  | succ n ih =>
    simp only [ket0N, interp_tens, qKron_apply, interp_ket0]
    rw [ih]
    have hlast : Fin.natAdd n (0 : Fin 1) = Fin.last n :=
      Fin.ext (by simp only [Fin.val_natAdd, Fin.val_zero, Nat.add_zero, Fin.val_last])
    have hiff :
        ((∀ i : Fin n, y (Fin.castAdd 1 i) = false) ∧ y (Fin.natAdd n 0) = false) ↔
        (∀ i : Fin (n + 1), y i = false) := by
      constructor
      · rintro ⟨h1, h2⟩ i
        refine Fin.lastCases ?_ (fun j ↦ h1 j) i
        rw [← hlast]; exact h2
      · intro hall
        exact ⟨fun i ↦ hall (Fin.castAdd 1 i), hall (Fin.natAdd n 0)⟩
    by_cases h : ∀ i : Fin (n + 1), y i = false
    · rcases hiff.mpr h with ⟨h1, h2⟩
      simp only [h1, h2, h, implies_true, ↓reduceIte, mul_one]
    · by_cases h1 : ∀ i : Fin n, y (Fin.castAdd 1 i) = false
      · have h2 : y (Fin.natAdd n 0) ≠ false := fun h2 ↦ h (hiff.mp ⟨h1, h2⟩)
        have h2t : y (Fin.natAdd n 0) = true := by cases hyt : y (Fin.natAdd n 0) <;> simp_all
        simp only [h2t, Bool.true_eq_false, h, ↓reduceIte, mul_zero]
      · simp only [h1, h, ↓reduceIte, zero_mul]

/-- Bridge: `ket0N n` agrees entrywise with `Cslib.Quantum.ket (fun _ ↦ false)`. -/
theorem interp_ket0N_eq_cslib_ket (n : ℕ) (y : Fin n → Bool) (x : Fin 0 → Bool) :
    (ket0N n).interp y x = (Cslib.Quantum.ket (fun _ : Fin n ↦ false)).ofLp y := by
  rw [interp_ket0N, Cslib.Quantum.ket_apply]
  have hiff : (∀ i : Fin n, y i = false) ↔ y = (fun _ : Fin n ↦ false) := funext_iff.symm
  simp only [hiff]

/-- `n`-qubit all-ones computational basis state `|1⟩^{⊗n}`. -/
noncomputable def ket1N : (n : ℕ) → ZXWDiag 0 n
  | 0 => .empty
  | n + 1 => (ket1N n).tens ket1

theorem interp_ket1N (n : ℕ) (y : Fin n → Bool) (x : Fin 0 → Bool) :
    (ket1N n).interp y x = if ∀ i, y i = true then 1 else 0 := by
  induction n generalizing x with
  | zero =>
    have hx : x = y := funext fun i ↦ Fin.elim0 i
    subst hx
    simp only [ket1N, interp_empty, Matrix.one_apply_eq, IsEmpty.forall_iff, ↓reduceIte]
  | succ n ih =>
    simp only [ket1N, interp_tens, qKron_apply, interp_ket1]
    rw [ih]
    have hlast : Fin.natAdd n (0 : Fin 1) = Fin.last n :=
      Fin.ext (by simp only [Fin.val_natAdd, Fin.val_zero, Nat.add_zero, Fin.val_last])
    have hiff :
        ((∀ i : Fin n, y (Fin.castAdd 1 i) = true) ∧ y (Fin.natAdd n 0) = true) ↔
        (∀ i : Fin (n + 1), y i = true) := by
      constructor
      · rintro ⟨h1, h2⟩ i
        refine Fin.lastCases ?_ (fun j ↦ h1 j) i
        rw [← hlast]; exact h2
      · intro hall
        exact ⟨fun i ↦ hall (Fin.castAdd 1 i), hall (Fin.natAdd n 0)⟩
    by_cases h : ∀ i : Fin (n + 1), y i = true
    · rcases hiff.mpr h with ⟨h1, h2⟩
      simp only [h1, h2, h, implies_true, ↓reduceIte, mul_one]
    · by_cases h1 : ∀ i : Fin n, y (Fin.castAdd 1 i) = true
      · have h2 : y (Fin.natAdd n 0) ≠ true := fun h2 ↦ h (hiff.mp ⟨h1, h2⟩)
        have h2f : y (Fin.natAdd n 0) = false := by cases hyt : y (Fin.natAdd n 0) <;> simp_all
        simp only [h2f, Bool.false_eq_true, h, ↓reduceIte, mul_zero]
      · simp only [h1, h, ↓reduceIte, zero_mul]

/-- Pauli `X` gate in ZXW (`pinkSpider 1 1 true`). -/
noncomputable def pauliXDiag : ZXWDiag 1 1 := pinkSpider 1 1 true

/-- Pauli `Z` gate in ZXW (`zBox 1 1 (-1)` = `greenSpider 1 1 π`). -/
def pauliZDiag : ZXWDiag 1 1 := ZXWDiag.zBox 1 1 (-1)

/-- Pauli `Y` gate in ZXW (`V† Z V`, Section 2.2 (4) and Theorem 5.2). -/
noncomputable def pauliYDiag : ZXWDiag 1 1 :=
  vDagGate.comp (pauliZDiag.comp vGate)

theorem interp_pauliXDiag (y x : Fin 1 → Bool) :
    pauliXDiag.interp y x = if y 0 = !x 0 then 1 else 0 := by
  rw [pauliXDiag, interp_pinkSpider, xorBits_one, xorBits_one]
  cases y 0 <;> cases x 0 <;> rfl

theorem interp_pauliZDiag (y x : Fin 1 → Bool) :
    pauliZDiag.interp y x = if y 0 = x 0 then (if y 0 then -1 else 1) else 0 := by
  rw [pauliZDiag, interp_zBox, zBoxMatrix_apply]
  cases hy : y 0 <;> cases hx : x 0 <;> simp [Fin.forall_fin_one, hy, hx]

theorem interp_pauliYDiag (y x : Fin 1 → Bool) :
    pauliYDiag.interp y x =
      match y 0, x 0 with
      | false, true => -Complex.I
      | true, false => Complex.I
      | _, _ => 0 := by
  simp only [pauliYDiag, interp_comp, Matrix.mul_apply, sum_fin1_bool, interp_vDagGate,
    interp_pauliZDiag, interp_vGate]
  cases hy : y 0 <;> cases hx : x 0 <;> simp <;> ring_nf

/-- Bridge: `pauliXDiag` equals `Cslib.Quantum.Gate.not`. -/
theorem interp_pauliXDiag_eq_cslib_not :
    pauliXDiag.interp = (Cslib.Quantum.Gate.not : QMatrix 1 1) := by
  ext y x
  rw [interp_pauliXDiag, Cslib.Quantum.Gate.not_apply]
  have hiff : y = (fun _ : Fin 1 ↦ !x 0) ↔ y 0 = !x 0 := by
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext i; rw [Fin.eq_zero i]; exact h
  simp only [hiff]

/-- Bridge: `pauliXDiag` equals `Cslib.Quantum.pauliX` reindexed along `Fin 1 → Bool ≃ Bool`. -/
theorem interp_pauliXDiag_eq_cslib_pauliX (y x : Fin 1 → Bool) :
    pauliXDiag.interp y x = Cslib.Quantum.pauliX (y 0) (x 0) := by
  rw [interp_pauliXDiag, Cslib.Quantum.pauliX_apply]

/-- Bridge: `pauliZDiag` equals `Cslib.Quantum.Gate.pauliZ`. -/
theorem interp_pauliZDiag_eq_cslib_pauliZ :
    pauliZDiag.interp = (Cslib.Quantum.Gate.pauliZ : QMatrix 1 1) := by
  ext y x
  rw [interp_pauliZDiag, Cslib.Quantum.Gate.pauliZ_apply]

/-- Bridge: `pauliZDiag` equals `Cslib.Quantum.pauliZ` reindexed along `Fin 1 → Bool ≃ Bool`. -/
theorem interp_pauliZDiag_eq_cslib_pauliZ_bool (y x : Fin 1 → Bool) :
    pauliZDiag.interp y x = Cslib.Quantum.pauliZ (y 0) (x 0) := by
  rw [interp_pauliZDiag, Cslib.Quantum.pauliZ_apply]

/-- Algebraic Hadamard box `√2 · H = [[1, 1], [1, -1]]`. -/
noncomputable def hBoxDiag : ZXWDiag 1 1 :=
  scaleDiag (Real.sqrt 2 : ℂ) ZXWDiag.hadamard

theorem interp_hBoxDiag (y x : Fin 1 → Bool) :
    hBoxDiag.interp y x = if y 0 && x 0 then -1 else 1 := by
  rw [hBoxDiag, interp_scaleDiag, Matrix.smul_apply, smul_eq_mul, interp_hadamard,
    hadamardMatrix_apply, Complex.ofReal_inv]
  have hmul : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 := by
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
    exact mul_inv_cancel₀ hne
  calc (Real.sqrt 2 : ℂ) * ((if y 0 && x 0 then -1 else 1) * (Real.sqrt 2 : ℂ)⁻¹)
      = (if y 0 && x 0 then -1 else 1) * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) := by ring
    _ = if y 0 && x 0 then -1 else 1 := by rw [hmul, mul_one]

/-- Controlled-`Z` gate `CZ` in ZXW: `|b₀, b₁⟩ ↦ (-1)^{b₀ ∧ b₁} |b₀, b₁⟩`, constructed from
two green copy spiders joined by a Hadamard box edge `hBoxDiag` and `cup`. -/
noncomputable def czDiag : ZXWDiag 2 2 :=
  let step1 : ZXWDiag 2 4 := (ZXWDiag.zBox 1 2 1).tens (ZXWDiag.zBox 1 2 1)
  let step2 : ZXWDiag 4 4 :=
    ((ZXWDiag.id.tens hBoxDiag).tens (ZXWDiag.id.tens ZXWDiag.id))
  let step3 : ZXWDiag 4 2 :=
    ((ZXWDiag.id.tens ZXWDiag.cup).tens ZXWDiag.id).cast (by omega) (by omega)
  step3.comp (step2.comp step1)

theorem interp_czDiag (y x : Fin 2 → Bool) :
    czDiag.interp y x = if y = x then (if x 0 && x 1 then -1 else 1) else 0 := by
  rw [czDiag, interp_comp, interp_comp, Matrix.mul_apply]
  have hs1 : ∀ w : Fin 4 → Bool,
      ((ZXWDiag.zBox 1 2 1).tens (ZXWDiag.zBox 1 2 1)).interp w x =
      if w 0 = x 0 ∧ w 1 = x 0 ∧ w 2 = x 1 ∧ w 3 = x 1 then 1 else 0 := by
    intro w
    rw [interp_tens, qKron_apply, interp_zBox, zBoxMatrix_apply, zBoxMatrix_apply]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hw0 : w 0 <;> cases hw1 : w 1 <;>
      cases hw2 : w 2 <;> cases hw3 : w 3 <;>
      simp [Fin.forall_fin_one, Fin.forall_fin_two, hx0, hx1, hw0, hw1, hw2, hw3]
  let w0 : Fin 4 → Bool := ![x 0, x 0, x 1, x 1]
  have hs1' : ∀ w : Fin 4 → Bool,
      ((ZXWDiag.zBox 1 2 1).tens (ZXWDiag.zBox 1 2 1)).interp w x =
      if w = w0 then 1 else 0 := by
    intro w
    rw [hs1]
    have hiff : (w 0 = x 0 ∧ w 1 = x 0 ∧ w 2 = x 1 ∧ w 3 = x 1) ↔ w = w0 := by
      constructor
      · rintro ⟨h0, h1, h2, h3⟩; funext i; fin_cases i <;> simpa only [w0]
      · intro h; subst h; simp only [w0, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, and_self]
    simp only [hiff]
  have hs21 : ∀ u : Fin 4 → Bool,
      (((ZXWDiag.id.tens hBoxDiag).tens (ZXWDiag.id.tens ZXWDiag.id)).interp *
        ((ZXWDiag.zBox 1 2 1).tens (ZXWDiag.zBox 1 2 1)).interp) u x =
      (if u 0 = x 0 ∧ u 2 = x 1 ∧ u 3 = x 1 then
        (if u 1 && x 0 then -1 else 1) else 0) := by
    intro u
    rw [Matrix.mul_apply]
    simp_rw [hs1']
    have : ∀ w : Fin 4 → Bool,
        ((ZXWDiag.id.tens hBoxDiag).tens (ZXWDiag.id.tens ZXWDiag.id)).interp u w *
          (if w = w0 then 1 else 0) =
        if w = w0 then
          ((ZXWDiag.id.tens hBoxDiag).tens (ZXWDiag.id.tens ZXWDiag.id)).interp u w0 else 0 := by
      intro w; by_cases hw : w = w0 <;> simp [hw]
    simp_rw [this]
    rw [Finset.sum_ite_eq' Finset.univ w0]
    simp only [Finset.mem_univ, ↓reduceIte, interp_tens, qKron_apply, interp_id, interp_hBoxDiag,
      Matrix.one_apply]
    have h0 : (fun i : Fin 1 ↦ u (Fin.castAdd 2 (Fin.castAdd 1 i))) =
        (fun i : Fin 1 ↦ w0 (Fin.castAdd 2 (Fin.castAdd 1 i))) ↔ u 0 = x 0 := by
      simp [funext_iff, Fin.forall_fin_one, w0]
    have h2 : (fun i : Fin 1 ↦ u (Fin.natAdd 2 (Fin.castAdd 1 i))) =
        (fun i : Fin 1 ↦ w0 (Fin.natAdd 2 (Fin.castAdd 1 i))) ↔ u 2 = x 1 := by
      simp [funext_iff, Fin.forall_fin_one, w0]
    have h3 : (fun i : Fin 1 ↦ u (Fin.natAdd 2 (Fin.natAdd 1 i))) =
        (fun i : Fin 1 ↦ w0 (Fin.natAdd 2 (Fin.natAdd 1 i))) ↔ u 3 = x 1 := by
      constructor
      · intro h; exact congrFun h 0
      · intro h; funext i; fin_cases i; exact h
    have hw01 : w0 (Fin.castAdd 2 (Fin.natAdd 1 (0 : Fin 1))) = x 0 := rfl
    have hu1 : u (Fin.castAdd 2 (Fin.natAdd 1 (0 : Fin 1))) = u 1 := rfl
    rw [hw01, hu1]
    simp only [h0, h2, h3]
    by_cases hu0 : u 0 = x 0 <;> by_cases hu2 : u 2 = x 1 <;> by_cases hu3 : u 3 = x 1 <;>
      simp [hu0, hu2, hu3]
  simp_rw [hs21]
  let u0 : Fin 4 → Bool := ![x 0, x 1, x 1, x 1]
  have hs3 : ∀ u : Fin 4 → Bool,
      ((((ZXWDiag.id.tens ZXWDiag.cup).tens ZXWDiag.id).cast (by omega) (by omega)).interp y u) *
        (if u 0 = x 0 ∧ u 2 = x 1 ∧ u 3 = x 1 then (if u 1 && x 0 then -1 else 1) else 0) =
      if u = u0 then (if y = x then (if x 0 && x 1 then -1 else 1) else 0) else 0 := by
    intro u
    rw [interp_cast, qCast_apply, interp_tens, qKron_apply, interp_tens, qKron_apply, interp_id,
      interp_cup, cupMatrix_apply, Matrix.one_apply, Matrix.one_apply]
    have hy0 : (fun i : Fin 1 ↦ y (Fin.cast (by omega) (Fin.castAdd 1 (Fin.castAdd 0 i)))) =
        (fun i : Fin 1 ↦ u (Fin.cast (by omega) (Fin.castAdd 1 (Fin.castAdd 2 i)))) ↔
        y 0 = u 0 := by
      simp [funext_iff, Fin.forall_fin_one]
    have hy1 : (fun i : Fin 1 ↦ y (Fin.cast (by omega) (Fin.natAdd (1 + 0) i))) =
        (fun i : Fin 1 ↦ u (Fin.cast (by omega) (Fin.natAdd (1 + 2) i))) ↔
        y 1 = u 3 := by
      constructor
      · intro h; exact congrFun h 0
      · intro h; funext i; fin_cases i; exact h
    have hcup : u (Fin.cast (by omega) (Fin.castAdd 1 (Fin.natAdd 1 (0 : Fin 2)))) =
        u (Fin.cast (by omega) (Fin.castAdd 1 (Fin.natAdd 1 (1 : Fin 2)))) ↔ u 1 = u 2 := by
      rfl
    have hu_eq : u = u0 ↔ u 0 = x 0 ∧ u 1 = x 1 ∧ u 2 = x 1 ∧ u 3 = x 1 := by
      constructor
      · intro h; subst h; simp [u0]
      · rintro ⟨a, b, c, d⟩; funext i; fin_cases i <;> simpa [u0]
    have hyx : y = x ↔ y 0 = x 0 ∧ y 1 = x 1 := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨a, b⟩; funext i; fin_cases i <;> assumption
    by_cases hu : u = u0
    · rcases hu_eq.mp hu with ⟨a, b, c, d⟩
      simp only [hy0, hy1, hcup, a, b, c, d, hyx, ↓reduceIte, mul_one, Bool.and_comm]
      rw [hu]; simp only [↓reduceIte]
      by_cases h0 : y 0 = x 0 <;> by_cases h1 : y 1 = x 1 <;> simp [h0, h1]
    · simp only [hu, ↓reduceIte]
      by_cases h023 : u 0 = x 0 ∧ u 2 = x 1 ∧ u 3 = x 1
      · rcases h023 with ⟨a, c, d⟩
        have hb : u 1 ≠ u 2 := fun h12 ↦ hu (hu_eq.mpr ⟨a, h12.trans c, c, d⟩)
        simp only [hcup, hb, ↓reduceIte, mul_zero, zero_mul]
      · simp only [h023, ↓reduceIte, mul_zero]
  simp_rw [hs3]
  rw [Finset.sum_ite_eq' Finset.univ u0]
  simp only [Finset.mem_univ, ↓reduceIte]

/-- Controlled-NOT gate `CNOT` (`|a, b⟩ ↦ |a, b ⊕ a⟩`) in ZXW: green copy spider on wire 0,
pink XOR spider on wire 1. -/
noncomputable def cnotDiag : ZXWDiag 2 2 :=
  let step1 : ZXWDiag 2 3 := (ZXWDiag.zBox 1 2 1).tens ZXWDiag.id
  let step2 : ZXWDiag 3 2 := ZXWDiag.id.tens (pinkSpider 2 1 false)
  step2.comp step1

theorem interp_cnotDiag (y x : Fin 2 → Bool) :
    cnotDiag.interp y x = if y 0 = x 0 ∧ y 1 = (x 1 ^^ x 0) then 1 else 0 := by
  simp only [cnotDiag, interp_comp, Matrix.mul_apply]
  let w0 : Fin 3 → Bool := ![x 0, x 0, x 1]
  have hs1 : ∀ w : Fin 3 → Bool,
      ((ZXWDiag.zBox 1 2 1).tens ZXWDiag.id).interp w x = if w = w0 then 1 else 0 := by
    intro w
    rw [interp_tens, qKron_apply, interp_zBox, zBoxMatrix_apply, interp_id, Matrix.one_apply]
    have hiff : (w = w0) ↔ w 0 = x 0 ∧ w 1 = x 0 ∧ w 2 = x 1 := by
      constructor
      · intro h; subst h; simp [w0]
      · rintro ⟨a, b, c⟩; funext i; fin_cases i <;> simpa [w0]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hw0 : w 0 <;> cases hw1 : w 1 <;>
      cases hw2 : w 2 <;>
      simp [hiff, Fin.forall_fin_one, Fin.forall_fin_two, funext_iff, hx0, hx1, hw0, hw1, hw2]
  simp_rw [hs1]
  have hterm : ∀ w : Fin 3 → Bool,
      (ZXWDiag.id.tens (pinkSpider 2 1 false)).interp y w * (if w = w0 then 1 else 0) =
      if w = w0 then (ZXWDiag.id.tens (pinkSpider 2 1 false)).interp y w0 else 0 := by
    intro w; by_cases hw : w = w0 <;> simp [hw]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ w0]
  simp only [Finset.mem_univ, ↓reduceIte, interp_tens, qKron_apply, interp_id, Matrix.one_apply,
    interp_pinkSpider, xorBits_one, xorBits_two]
  have hy0 : (fun i : Fin 1 ↦ y (Fin.castAdd 1 i)) = (fun i : Fin 1 ↦ w0 (Fin.castAdd 2 i)) ↔
      y 0 = x 0 := by
    simp [funext_iff, Fin.forall_fin_one, w0]
  have hy1 : y (Fin.natAdd 1 (0 : Fin 1)) = y 1 := rfl
  have hw01 : w0 (Fin.natAdd 1 (0 : Fin 2)) = x 0 := rfl
  have hw02 : w0 (Fin.natAdd 1 (1 : Fin 2)) = x 1 := rfl
  rw [hy1, hw01, hw02]
  cases hy0v : y 0 <;> cases y 1 <;> cases hx0v : x 0 <;> cases x 1 <;>
    simp [hy0, hy0v, hx0v]

/-- Bridge: `cnotDiag` equals `Cslib.Quantum.Gate.cnot`. -/
theorem interp_cnotDiag_eq_cslib_cnot :
    cnotDiag.interp = (Cslib.Quantum.Gate.cnot : QMatrix 2 2) := by
  ext y x
  rw [interp_cnotDiag, Cslib.Quantum.Gate.cnot_apply]
  have hiff : (y 0 = x 0 ∧ y 1 = (x 1 ^^ x 0)) ↔ y = Function.update x 1 (x 1 ^^ x 0) := by
    constructor
    · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [Function.update, h0, h1]
    · intro h; rw [h]; simp [Function.update]
  simp only [hiff]

/-- Section 2.4 Remark: The `m`-legged `W`-spider
`W_m : 1 → m`, inductively defined from `w1to2` (via coassociativity `(Aso)`). -/
noncomputable def wSpider : (m : ℕ) → ZXWDiag 1 m
  | 0 => bra0
  | 1 => ZXWDiag.id
  | m + 2 => ((wSpider (m + 1)).tens ZXWDiag.id).comp ZXWDiag.w1to2

/-- Section 2.4 Remark: Exact matrix interpretation of the `m`-legged `W`-spider:
`|0...0⟩⟨0| + ∑_{k=1}^m |0...0 1 0...0⟩⟨1|`. -/
theorem interp_wSpider (m : ℕ) (y : Fin m → Bool) (x : Fin 1 → Bool) :
    (wSpider m).interp y x =
      if x 0 = false then (if bitWeight y = 0 then 1 else 0)
      else (if bitWeight y = 1 then 1 else 0) := by
  induction m generalizing x with
  | zero =>
    rw [wSpider, interp_bra0, bitWeight_zero]
    cases hx : x 0 <;> simp
  | succ m ih =>
    cases m with
    | zero =>
      rw [wSpider, interp_id, Matrix.one_apply, bitWeight_one]
      have hyx : y = x ↔ y 0 = x 0 := by
        constructor
        · intro h; exact congrFun h 0
        · intro h; funext i; rw [Fin.eq_zero i]; exact h
      cases hy : y 0 <;> cases hx : x 0 <;> simp [hyx, hy, hx]
    | succ m =>
      rw [wSpider, interp_comp, Matrix.mul_apply, sum_fin2_bool]
      simp only [interp_tens, qKron_apply, interp_id, interp_w1to2, w1to2Matrix_apply,
        Matrix.one_apply]
      simp_rw [ih]
      have hbw : bitWeight y =
          bitWeight (fun i : Fin (m + 1) ↦ y (Fin.castAdd 1 i)) +
          (if y (Fin.natAdd (m + 1) 0) = true then 1 else 0) := by
        rw [bitWeight_append (m₁ := m + 1) (m₂ := 1) y, bitWeight_one]
      have hl_eq : ∀ a b : Bool,
          ((fun j : Fin 1 ↦ y (Fin.natAdd (m + 1) j)) =
            fun j : Fin 1 ↦ ![a, b] (Fin.natAdd 1 j)) ↔
          y (Fin.natAdd (m + 1) 0) = b := fun a b ↦ by
        constructor
        · intro h; exact congrFun h 0
        · intro h; funext j; fin_cases j; exact h
      simp only [hl_eq]
      set bw := bitWeight (fun i : Fin (m + 1) ↦ y (Fin.castAdd 1 i))
      cases hx : x 0 <;> cases hyl : y (Fin.natAdd (m + 1) 0)
      · rw [hbw, hyl]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        by_cases h0 : bw = 0 <;> simp [h0]
      · rw [hbw, hyl]; simp only [↓reduceIte]
        by_cases h0 : bw = 0 <;> simp [h0]
      · rw [hbw, hyl]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        by_cases h1 : bw = 1 <;> simp [h1]
      · rw [hbw, hyl]; simp only [↓reduceIte]
        by_cases h0 : bw = 0 <;> simp [h0]

/-- Section 2.4 Remark: `W_m |0⟩ = |0...0⟩`. -/
theorem interp_wSpider_ket0 (m : ℕ) :
    ((wSpider m).comp ket0).interp = (ket0N m).interp := by
  ext y x
  rw [interp_comp, Matrix.mul_apply, sum_fin1_bool, interp_ket0, interp_ket0, interp_wSpider,
    interp_wSpider, interp_ket0N]
  simp only [↓reduceIte, Bool.true_eq_false, mul_one, mul_zero, add_zero, bitWeight_eq_zero_iff]

/-- Section 2.4 Remark:
`W_m |1⟩ = ∑_{k : Fin m} |0...0 1 0...0⟩` (uniform sum over weight-1 bitstrings). -/
theorem interp_wSpider_ket1 (m : ℕ) (y : Fin m → Bool) (x : Fin 0 → Bool) :
    ((wSpider m).comp ket1).interp y x = if bitWeight y = 1 then 1 else 0 := by
  rw [interp_comp, Matrix.mul_apply, sum_fin1_bool, interp_ket1, interp_ket1, interp_wSpider,
    interp_wSpider]
  simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, mul_one, zero_add]

/-- Transposed `m`-legged `W`-spider `W_mᵀ : m → 1`. -/
noncomputable def wSpiderT (m : ℕ) : ZXWDiag m 1 := (wSpider m).transpose

theorem interp_wSpiderT (m : ℕ) (y : Fin 1 → Bool) (x : Fin m → Bool) :
    (wSpiderT m).interp y x =
      if y 0 = false then (if bitWeight x = 0 then 1 else 0)
      else (if bitWeight x = 1 then 1 else 0) := by
  rw [wSpiderT, interp_transpose, Matrix.transpose_apply, interp_wSpider]

end ZXWDiag

end Papers.arxiv_2212_04462
