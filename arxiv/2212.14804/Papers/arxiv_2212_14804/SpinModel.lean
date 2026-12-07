module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Šindelka, Pavel Stránský, Pavel
   Cejnar, "Equations of motion governing the dynamics of the exceptional points of
   parameterically dependent nonhermitian Hamiltonians", arXiv:2212.14804 (v2),
   https://arxiv.org/abs/2212.14804, DOI: https://doi.org/10.1088/1751-8121/acc0ea. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2212_14804.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coupled Two-Spin Toy Model (Section 3.1)

Formalization of Section 3.1 ("Introducing the toy model") of Šindelka, Stránský, and Cejnar
(2022), `arXiv:2212.14804v2`, under standard Lean axioms.

## Main declarations

* `spinM`, `gammaPlus`, `gammaMinus`: magnetic quantum numbers and Condon–Shortley coefficients.
* `spinZ`, `spinPlus`, `spinMinus`, `spinX`, `spinY`: single spin-$n/2$ angular momentum
  operators, $\mathfrak{su}(2)$ commutation relations, and Casimir eigenvalue identity.
* `rotX`, `rotY`: $\pi$-rotation matrix exponentials and their conjugation action.
* `opI1`–`opJMinus`, `toyH0`, `toyV0`, `toyV1`, `toyV`, `toyHamiltonian`: coupled two-spin
  Hamiltonian $\hat{H}(\lambda, \delta)$, explicit Condon–Shortley matrix elements, complex
  symmetry, parity conservation (`toyParityOp`), unitary reflection symmetries (`toyU`, `toyU'`),
  and exact $\delta = 0$ integrability for $J_T = 1/2$.

## Source correspondence

* `jpa-paper.tex:535-695`
-/

public section

namespace Papers.arxiv_2212_14804

open scoped Matrix Kronecker

section SingleSpin

/-- Magnetic quantum number $m = a - n/2$ for basis index `a : Fin (n + 1)` of spin $n/2$. -/
noncomputable def spinM (n : ℕ) (a : Fin (n + 1)) : ℝ := (a : ℝ) - (n : ℝ) / 2

/-- Condon–Shortley raising coefficient $\gamma_+(l, m) = \sqrt{l(l+1) - m(m+1)}$. -/
noncomputable def gammaPlus (l m : ℝ) : ℝ := Real.sqrt (l * (l + 1) - m * (m + 1))

/-- Condon–Shortley lowering coefficient $\gamma_-(l, m) = \sqrt{l(l+1) - m(m-1)}$. -/
noncomputable def gammaMinus (l m : ℝ) : ℝ := Real.sqrt (l * (l + 1) - m * (m - 1))

theorem spinM_def (n : ℕ) (a : Fin (n + 1)) : spinM n a = (a : ℝ) - (n : ℝ) / 2 := by
  rw [spinM]

theorem gammaPlus_def (l m : ℝ) : gammaPlus l m = Real.sqrt (l * (l + 1) - m * (m + 1)) := by
  rw [gammaPlus]

theorem gammaMinus_def (l m : ℝ) : gammaMinus l m = Real.sqrt (l * (l + 1) - m * (m - 1)) := by
  rw [gammaMinus]

private lemma gammaMinus_add_one (l m : ℝ) : gammaMinus l (m + 1) = gammaPlus l m := by
  simp only [gammaMinus, gammaPlus]; congr 1; ring

private lemma spinM_step {n : ℕ} {a b : Fin (n + 1)} (h : (a : ℕ) = (b : ℕ) + 1) :
    spinM n a = spinM n b + 1 := by
  have hc : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) + 1 := by exact_mod_cast h
  simp only [spinM]; linarith

private lemma spin_sq_nonneg_plus (n : ℕ) (a : Fin (n + 1)) :
    0 ≤ ((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) - spinM n a * (spinM n a + 1) := by
  have ha : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ a.isLt
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
  have hfac : ((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) - spinM n a * (spinM n a + 1) =
      ((n : ℝ) - (a : ℝ)) * ((a : ℝ) + 1) := by simp only [spinM]; ring
  rw [hfac]; exact mul_nonneg (sub_nonneg.mpr ha) (by linarith)

/-- Third spin component $S_z$ for spin $n/2$ in the $|l, m\rangle$ eigenbasis. -/
noncomputable def spinZ (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal fun a ↦ (spinM n a : ℂ)

/-- Spin raising operator $S_+$ for spin $n/2$ in the Condon–Shortley basis. -/
noncomputable def spinPlus (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun a b ↦
    if (a : ℕ) = (b : ℕ) + 1 then (gammaPlus ((n : ℝ) / 2) (spinM n b) : ℂ) else 0

/-- Spin lowering operator $S_-$ for spin $n/2$ in the Condon–Shortley basis. -/
noncomputable def spinMinus (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun a b ↦
    if (b : ℕ) = (a : ℕ) + 1 then (gammaMinus ((n : ℝ) / 2) (spinM n b) : ℂ) else 0

/-- First spin component $S_x = \frac{1}{2}(S_+ + S_-)$ for spin $n/2$. -/
noncomputable def spinX (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (1 / 2 : ℂ) • (spinPlus n + spinMinus n)

/-- Second spin component $S_y = -\frac{i}{2}(S_+ - S_-)$ for spin $n/2$. -/
noncomputable def spinY (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (-(Complex.I / 2)) • (spinPlus n - spinMinus n)

@[simp]
theorem spinZ_apply (n : ℕ) (a b : Fin (n + 1)) :
    spinZ n a b = if a = b then (spinM n a : ℂ) else 0 := by
  simp [spinZ, Matrix.diagonal]

@[simp]
theorem spinPlus_apply (n : ℕ) (a b : Fin (n + 1)) :
    spinPlus n a b =
      if (a : ℕ) = (b : ℕ) + 1 then (gammaPlus ((n : ℝ) / 2) (spinM n b) : ℂ) else 0 := by
  simp [spinPlus]

@[simp]
theorem spinMinus_apply (n : ℕ) (a b : Fin (n + 1)) :
    spinMinus n a b =
      if (b : ℕ) = (a : ℕ) + 1 then (gammaMinus ((n : ℝ) / 2) (spinM n b) : ℂ) else 0 := by
  simp [spinMinus]

theorem spinX_def (n : ℕ) : spinX n = (1 / 2 : ℂ) • (spinPlus n + spinMinus n) := by rw [spinX]

theorem spinY_def (n : ℕ) : spinY n = (-(Complex.I / 2)) • (spinPlus n - spinMinus n) := by
  rw [spinY]

/-- Raising operator expressed as $S_+ = S_x + i S_y$. -/
theorem spinPlus_eq (n : ℕ) : spinPlus n = spinX n + Complex.I • spinY n := by
  ext a b
  simp only [spinX, spinY, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  calc
    spinPlus n a b = (1 / 2 : ℂ) * (spinPlus n a b + spinMinus n a b) +
        Complex.I * (-(Complex.I / 2) * (spinPlus n a b - spinMinus n a b)) +
        ((spinPlus n a b - spinMinus n a b) / 2) * (Complex.I ^ 2 + 1) := by ring
    _ = _ := by rw [hI]; ring

/-- Lowering operator expressed as $S_- = S_x - i S_y$. -/
theorem spinMinus_eq (n : ℕ) : spinMinus n = spinX n - Complex.I • spinY n := by
  ext a b
  simp only [spinX, spinY, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  calc
    spinMinus n a b = (1 / 2 : ℂ) * (spinPlus n a b + spinMinus n a b) -
        Complex.I * (-(Complex.I / 2) * (spinPlus n a b - spinMinus n a b)) -
        ((spinPlus n a b - spinMinus n a b) / 2) * (Complex.I ^ 2 + 1) := by ring
    _ = _ := by rw [hI]; ring

/-- Transpose duality $S_- = S_+^T$. -/
theorem spinMinus_eq_transpose_spinPlus (n : ℕ) : spinMinus n = (spinPlus n)ᵀ := by
  ext a b
  simp only [spinMinus_apply, Matrix.transpose_apply, spinPlus_apply]
  split_ifs with h
  · rw [spinM_step h, gammaMinus_add_one]
  · rfl

/-- Adjoint duality $S_- = S_+^\dagger$. -/
theorem spinMinus_eq_conjTranspose_spinPlus (n : ℕ) : spinMinus n = (spinPlus n)ᴴ := by
  ext a b
  simp only [spinMinus_apply, Matrix.conjTranspose_apply, spinPlus_apply]
  split_ifs with h
  · rw [spinM_step h, gammaMinus_add_one, Complex.star_def, Complex.conj_ofReal]
  · simp

theorem isSymm_spinZ (n : ℕ) : (spinZ n).IsSymm := Matrix.isSymm_diagonal _

theorem isHermitian_spinZ (n : ℕ) : (spinZ n).IsHermitian := by
  rw [Matrix.IsHermitian]; ext a b
  simp only [Matrix.conjTranspose_apply, spinZ_apply]
  by_cases h : b = a
  · subst h; simp
  · simp [h, Ne.symm h]

theorem isSymm_spinX (n : ℕ) : (spinX n).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, spinX, Matrix.smul_apply, Matrix.add_apply,
    spinPlus_apply, spinMinus_apply]
  by_cases h1 : (b : ℕ) = (a : ℕ) + 1
  · have h3 : (a : ℕ) ≠ (a : ℕ) + 1 + 1 := by omega
    simp only [h1, h3, ↓reduceIte, spinM_step h1, gammaMinus_add_one, add_zero, zero_add]
  · by_cases h2 : (a : ℕ) = (b : ℕ) + 1
    · have h3 : (b : ℕ) ≠ (b : ℕ) + 1 + 1 := by omega
      simp only [h2, h3, ↓reduceIte, spinM_step h2, gammaMinus_add_one, add_zero, zero_add]
    · simp only [h1, h2, ↓reduceIte, add_zero, smul_zero]

theorem isHermitian_spinX (n : ℕ) : (spinX n).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, spinX, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    star_mul', star_add, spinPlus_apply, spinMinus_apply]
  have hh : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  rw [hh]
  by_cases h1 : (b : ℕ) = (a : ℕ) + 1
  · have h3 : (a : ℕ) ≠ (a : ℕ) + 1 + 1 := by omega
    simp only [h1, h3, ↓reduceIte, spinM_step h1, gammaMinus_add_one, Complex.star_def,
      Complex.conj_ofReal, star_zero, add_zero, zero_add]
  · by_cases h2 : (a : ℕ) = (b : ℕ) + 1
    · have h3 : (b : ℕ) ≠ (b : ℕ) + 1 + 1 := by omega
      simp only [h2, h3, ↓reduceIte, spinM_step h2, gammaMinus_add_one, Complex.star_def,
        Complex.conj_ofReal, star_zero, add_zero, zero_add]
    · simp only [h1, h2, ↓reduceIte, add_zero, star_zero, mul_zero]

theorem isHermitian_spinY (n : ℕ) : (spinY n).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, spinY, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    star_mul', star_sub, spinPlus_apply, spinMinus_apply]
  have hs : star (-(Complex.I / 2)) = Complex.I / 2 := by
    rw [star_neg, star_div₀, Complex.star_def, Complex.conj_I, map_ofNat, neg_div, neg_neg]
  rw [hs]
  by_cases h1 : (b : ℕ) = (a : ℕ) + 1
  · have h3 : (a : ℕ) ≠ (a : ℕ) + 1 + 1 := by omega
    simp only [h1, h3, ↓reduceIte, spinM_step h1, gammaMinus_add_one, Complex.star_def,
      Complex.conj_ofReal, star_zero, sub_zero, zero_sub]
    ring
  · by_cases h2 : (a : ℕ) = (b : ℕ) + 1
    · have h3 : (b : ℕ) ≠ (b : ℕ) + 1 + 1 := by omega
      simp only [h2, h3, ↓reduceIte, spinM_step h2, gammaMinus_add_one, Complex.star_def,
        Complex.conj_ofReal, star_zero, sub_zero, zero_sub]
      ring
    · simp only [h1, h2, ↓reduceIte, sub_zero, star_zero, mul_zero]

private lemma spinZ_mul_apply (n : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (a b : Fin (n + 1)) : (spinZ n * M) a b = (spinM n a : ℂ) * M a b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · simp [spinZ_apply]
  · intro c _ hc; simp [spinZ_apply, hc.symm]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma mul_spinZ_apply (n : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (a b : Fin (n + 1)) : (M * spinZ n) a b = M a b * (spinM n b : ℂ) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · simp [spinZ_apply]
  · intro c _ hc; simp [spinZ_apply, hc]
  · intro h; exact absurd (Finset.mem_univ b) h

/-- Commutation relation $[S_z, S_+] = S_+$. -/
theorem comm_spinZ_spinPlus (n : ℕ) :
    spinZ n * spinPlus n - spinPlus n * spinZ n = spinPlus n := by
  ext a b
  rw [Matrix.sub_apply, spinZ_mul_apply, mul_spinZ_apply, spinPlus_apply]
  split_ifs with h
  · rw [spinM_step h]; push_cast; ring
  · ring

/-- Commutation relation $[S_z, S_-] = -S_-$. -/
theorem comm_spinZ_spinMinus (n : ℕ) :
    spinZ n * spinMinus n - spinMinus n * spinZ n = -spinMinus n := by
  ext a b
  rw [Matrix.sub_apply, Matrix.neg_apply, spinZ_mul_apply, mul_spinZ_apply, spinMinus_apply]
  split_ifs with h
  · rw [spinM_step h]; push_cast; ring
  · ring

private lemma spinPlus_mul_spinMinus_apply (n : ℕ) (a b : Fin (n + 1)) :
    (spinPlus n * spinMinus n) a b =
      if a = b then
        ((((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) - spinM n a * (spinM n a - 1)) : ℂ)
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases ha0 : (a : ℕ) = 0
  · rw [Finset.sum_eq_zero fun c _ ↦ by simp [spinPlus_apply, ha0]]
    split_ifs with hab
    · subst hab
      have hz : ((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) - spinM n a * (spinM n a - 1) = 0 := by
        simp [spinM, ha0]; ring
      rw [← Complex.ofReal_zero, ← hz]; push_cast; rfl
    · rfl
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ha0
    let c₀ : Fin (n + 1) := ⟨k, by omega⟩
    rw [Finset.sum_eq_single c₀]
    · have hac : (a : ℕ) = (c₀ : ℕ) + 1 := hk
      simp only [spinPlus_apply, hac, ↓reduceIte, spinMinus_apply]
      split_ifs with hbc hab hab
      · subst hab; rw [spinM_step hac, gammaMinus_add_one]
        have hsq : gammaPlus ((n : ℝ) / 2) (spinM n c₀) *
            gammaPlus ((n : ℝ) / 2) (spinM n c₀) =
            ((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) - (spinM n c₀ + 1) * (spinM n c₀ + 1 - 1) := by
          rw [gammaPlus, Real.mul_self_sqrt (spin_sq_nonneg_plus n c₀)]; ring
        exact_mod_cast hsq
      · exact absurd (Fin.ext (hac.trans hbc.symm)) hab
      · subst hab; exact absurd hac hbc
      · simp
    · intro c _ hc
      have hne : (a : ℕ) ≠ (c : ℕ) + 1 := fun h ↦ hc (Fin.ext (by change (c : ℕ) = k; omega))
      simp [spinPlus_apply, hne]
    · intro h; exact absurd (Finset.mem_univ c₀) h

private lemma spinMinus_mul_spinPlus_apply (n : ℕ) (a b : Fin (n + 1)) :
    (spinMinus n * spinPlus n) a b =
      if a = b then
        ((((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) - spinM n a * (spinM n a + 1)) : ℂ)
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases han : (a : ℕ) = n
  · rw [Finset.sum_eq_zero fun c _ ↦ by
      have hne : (c : ℕ) ≠ (a : ℕ) + 1 := by omega
      simp [spinMinus_apply, hne]]
    split_ifs with hab
    · subst hab
      have hz : ((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) - spinM n a * (spinM n a + 1) = 0 := by
        simp [spinM, han]; ring
      rw [← Complex.ofReal_zero, ← hz]; push_cast; rfl
    · rfl
  · let c₀ : Fin (n + 1) := ⟨(a : ℕ) + 1, by omega⟩
    rw [Finset.sum_eq_single c₀]
    · have hca : (c₀ : ℕ) = (a : ℕ) + 1 := rfl
      simp only [spinMinus_apply, hca, ↓reduceIte, spinPlus_apply]
      split_ifs with hcb hab hab
      · subst hab; rw [spinM_step hca, gammaMinus_add_one]
        have hsq : gammaPlus ((n : ℝ) / 2) (spinM n a) * gammaPlus ((n : ℝ) / 2) (spinM n a) =
            ((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) - spinM n a * (spinM n a + 1) := by
          rw [gammaPlus, Real.mul_self_sqrt (spin_sq_nonneg_plus n a)]
        exact_mod_cast hsq
      · exact absurd (Fin.ext (by omega)) hab
      · subst hab; exact absurd hca hcb
      · simp
    · intro c _ hc
      have hne : (c : ℕ) ≠ (a : ℕ) + 1 := fun h ↦ hc (Fin.ext h)
      simp [spinMinus_apply, hne]
    · intro h; exact absurd (Finset.mem_univ c₀) h

/-- Commutation relation $[S_+, S_-] = 2 S_z$. -/
theorem comm_spinPlus_spinMinus (n : ℕ) :
    spinPlus n * spinMinus n - spinMinus n * spinPlus n = (2 : ℂ) • spinZ n := by
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, spinPlus_mul_spinMinus_apply,
    spinMinus_mul_spinPlus_apply, spinZ_apply]
  split_ifs <;> [push_cast; skip] <;> ring

/-- Commutation relation $[S_x, S_y] = i S_z$. -/
theorem comm_spinX_spinY (n : ℕ) :
    spinX n * spinY n - spinY n * spinX n = Complex.I • spinZ n := by
  have hrel : spinX n * spinY n - spinY n * spinX n =
      (Complex.I / 2) • (spinPlus n * spinMinus n - spinMinus n * spinPlus n) := by
    simp only [spinX, spinY, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub]
    ext a b; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hrel, comm_spinPlus_spinMinus, smul_smul]; congr 1; ring

/-- Commutation relation $[S_y, S_z] = i S_x$. -/
theorem comm_spinY_spinZ (n : ℕ) :
    spinY n * spinZ n - spinZ n * spinY n = Complex.I • spinX n := by
  have hrel : spinY n * spinZ n - spinZ n * spinY n =
      (Complex.I / 2) •
        ((spinZ n * spinPlus n - spinPlus n * spinZ n) -
          (spinZ n * spinMinus n - spinMinus n * spinZ n)) := by
    simp only [spinY, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub]
    ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hrel, comm_spinZ_spinPlus, comm_spinZ_spinMinus, sub_neg_eq_add, spinX, smul_smul]
  congr 1; ring

/-- Commutation relation $[S_z, S_x] = i S_y$. -/
theorem comm_spinZ_spinX (n : ℕ) :
    spinZ n * spinX n - spinX n * spinZ n = Complex.I • spinY n := by
  have hrel : spinZ n * spinX n - spinX n * spinZ n =
      (1 / 2 : ℂ) •
        ((spinZ n * spinPlus n - spinPlus n * spinZ n) +
          (spinZ n * spinMinus n - spinMinus n * spinZ n)) := by
    simp only [spinX, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add]
    ext a b; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hrel, comm_spinZ_spinPlus, comm_spinZ_spinMinus, ← sub_eq_add_neg, spinY, smul_smul]
  congr 1; linear_combination (1 / 2 : ℂ) * Complex.I_mul_I

/-- Casimir eigenvalue identity $S_x^2 + S_y^2 + S_z^2 = l(l+1) \cdot 1$ for $l = n/2$. -/
theorem spin_casimir (n : ℕ) :
    spinX n * spinX n + spinY n * spinY n + spinZ n * spinZ n =
      ((((n : ℝ) / 2) * ((n : ℝ) / 2 + 1)) : ℂ) • 1 := by
  have hxy : spinX n * spinX n + spinY n * spinY n =
      (1 / 2 : ℂ) • (spinPlus n * spinMinus n + spinMinus n * spinPlus n) := by
    simp only [spinX, spinY, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub]
    ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    set pp := (spinPlus n * spinPlus n) a b
    set mp := (spinMinus n * spinPlus n) a b
    set pm := (spinPlus n * spinMinus n) a b
    set mm := (spinMinus n * spinMinus n) a b
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (pp + mp) + (1 / 2 : ℂ) * (pm + mm)) +
        -(Complex.I / 2) * (-(Complex.I / 2) * (pp - mp) - -(Complex.I / 2) * (pm - mm))
          = (1 / 2 : ℂ) * (pm + mp) + ((pp - mp - pm + mm) / 4) * (Complex.I ^ 2 + 1) := by ring
      _ = (1 / 2 : ℂ) * (pm + mp) := by rw [hI2]; ring
  have hzz : ∀ a b : Fin (n + 1), (spinZ n * spinZ n) a b =
      if a = b then (spinM n a : ℂ) * (spinM n a : ℂ) else 0 := by
    intro a b
    rw [Matrix.mul_apply]
    simp only [spinZ_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    split_ifs with h
    · subst h; rfl
    · simp
  rw [hxy]; ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, spinPlus_mul_spinMinus_apply,
    spinMinus_mul_spinPlus_apply, hzz, Matrix.one_apply]
  split_ifs
  · push_cast; ring
  · ring

end SingleSpin

section PiRotations

/-- Rotation by $\pi$ around the first axis: $e^{-i\pi S_x}$. -/
noncomputable def rotX (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  NormedSpace.exp (-(Complex.I * (Real.pi : ℂ)) • spinX n)

/-- Rotation by $\pi$ around the second axis: $e^{-i\pi S_y}$. -/
noncomputable def rotY (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  NormedSpace.exp (-(Complex.I * (Real.pi : ℂ)) • spinY n)

theorem rotX_def (n : ℕ) :
    rotX n = NormedSpace.exp (-(Complex.I * (Real.pi : ℂ)) • spinX n) := by rw [rotX]

theorem rotY_def (n : ℕ) :
    rotY n = NormedSpace.exp (-(Complex.I * (Real.pi : ℂ)) • spinY n) := by rw [rotY]

private lemma exp_conjTranspose_neg_I_smul {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) (θ : ℝ) :
    (NormedSpace.exp (-(Complex.I * (θ : ℂ)) • A))ᴴ =
      NormedSpace.exp ((Complex.I * (θ : ℂ)) • A) := by
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hA.eq]; congr 1; simp

private lemma exp_neg_I_unitary_left {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) (θ : ℝ) :
    (NormedSpace.exp (-(Complex.I * (θ : ℂ)) • A))ᴴ *
      NormedSpace.exp (-(Complex.I * (θ : ℂ)) • A) = 1 := by
  rw [exp_conjTranspose_neg_I_smul hA θ,
    ← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _)]
  simp

private lemma exp_neg_I_unitary_right {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) (θ : ℝ) :
    NormedSpace.exp (-(Complex.I * (θ : ℂ)) • A) *
      (NormedSpace.exp (-(Complex.I * (θ : ℂ)) • A))ᴴ = 1 := by
  rw [exp_conjTranspose_neg_I_smul hA θ,
    ← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _)]
  simp

theorem rotX_conjTranspose_mul_self (n : ℕ) : (rotX n)ᴴ * rotX n = 1 :=
  exp_neg_I_unitary_left (isHermitian_spinX n) Real.pi

theorem rotX_mul_conjTranspose_self (n : ℕ) : rotX n * (rotX n)ᴴ = 1 :=
  exp_neg_I_unitary_right (isHermitian_spinX n) Real.pi

theorem rotY_conjTranspose_mul_self (n : ℕ) : (rotY n)ᴴ * rotY n = 1 :=
  exp_neg_I_unitary_left (isHermitian_spinY n) Real.pi

theorem rotY_mul_conjTranspose_self (n : ℕ) : rotY n * (rotY n)ᴴ = 1 :=
  exp_neg_I_unitary_right (isHermitian_spinY n) Real.pi

open scoped Matrix.Norms.Operator in
private lemma exp_pi_conj_neg {m : ℕ} {A B C : Matrix (Fin m) (Fin m) ℂ}
    (hAB : A * B - B * A = Complex.I • C) (hAC : A * C - C * A = -(Complex.I • B)) :
    NormedSpace.exp ((Complex.I * (Real.pi : ℂ)) • A) * B *
      NormedSpace.exp (-(Complex.I * (Real.pi : ℂ)) • A) = -B := by
  let E : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t ↦ NormedSpace.exp (t • (Complex.I • A))
  let Em : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t ↦ NormedSpace.exp (t • (-(Complex.I • A)))
  let M : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t ↦ Real.cos t • B + Real.sin t • C
  let F : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t ↦ E t * M t * Em t
  have hderiv : ∀ t : ℝ, HasDerivAt F 0 t := by
    intro t
    have hE := hasDerivAt_exp_smul_const (Complex.I • A) t
    have hEm := hasDerivAt_exp_smul_const' (-(Complex.I • A)) t
    have hM : HasDerivAt M ((-Real.sin t) • B + (Real.cos t) • C) t :=
      ((Real.hasDerivAt_cos t).smul_const B).add ((Real.hasDerivAt_sin t).smul_const C)
    have hF : HasDerivAt F
        ((E t * (Complex.I • A) * M t + E t * ((-Real.sin t) • B + (Real.cos t) • C)) * Em t +
          E t * M t * (-(Complex.I • A) * Em t)) t := (hE.mul hM).mul hEm
    have hbr : (Complex.I • A) * M t + ((-Real.sin t) • B + (Real.cos t) • C) +
        M t * (-(Complex.I • A)) = 0 := by
      have hcomm : (Complex.I • A) * M t + ((-Real.sin t) • B + (Real.cos t) • C) +
          M t * (-(Complex.I • A)) =
          (Complex.I * (Real.cos t : ℂ)) • (A * B - B * A) +
            (Complex.I * (Real.sin t : ℂ)) • (A * C - C * A) +
            ((Real.cos t : ℂ) • C - (Real.sin t : ℂ) • B) := by
        simp only [M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.smul_mul,
          Matrix.mul_smul]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
          Complex.real_smul, Complex.ofReal_neg, smul_eq_mul]
        ring
      rw [hcomm, hAB, hAC]; ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, smul_eq_mul]
      linear_combination ((Real.cos t : ℂ) * C i j - (Real.sin t : ℂ) * B i j) * Complex.I_mul_I
    have hzero : (E t * (Complex.I • A) * M t + E t * ((-Real.sin t) • B + (Real.cos t) • C)) *
        Em t + E t * M t * (-(Complex.I • A) * Em t) = 0 := by
      calc
        _ = E t * ((Complex.I • A) * M t + ((-Real.sin t) • B + (Real.cos t) • C) +
              M t * (-(Complex.I • A))) * Em t := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hbr]; simp
    rwa [hzero] at hF
  have hconst : F Real.pi = F 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
      (fun t ↦ (hderiv t).deriv) Real.pi 0
  have hsm1 : Real.pi • (Complex.I • A) = (Complex.I * (Real.pi : ℂ)) • A := by
    ext i j; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; ring
  have hF0 : F 0 = B := by simp [F, E, Em, M]
  have hFpi : F Real.pi =
      -(NormedSpace.exp ((Complex.I * (Real.pi : ℂ)) • A) * B *
        NormedSpace.exp (-(Complex.I * (Real.pi : ℂ)) • A)) := by
    simp [F, E, Em, M, hsm1]
  rw [hFpi, hF0] at hconst
  exact neg_eq_iff_eq_neg.mp hconst

private lemma neg_comm_of_comm {m : ℕ} {A B C : Matrix (Fin m) (Fin m) ℂ}
    (h : A * B - B * A = C) : B * A - A * B = -C := by rw [← neg_sub, h]

theorem rotX_conj_spinX (n : ℕ) : (rotX n)ᴴ * spinX n * rotX n = spinX n := by
  have hcomm : Commute (spinX n) (rotX n) := by
    rw [rotX]; exact ((Commute.refl (spinX n)).smul_right _).exp_right
  rw [Matrix.mul_assoc, hcomm.eq, ← Matrix.mul_assoc, rotX_conjTranspose_mul_self, Matrix.one_mul]

theorem rotX_conj_spinY (n : ℕ) : (rotX n)ᴴ * spinY n * rotX n = -spinY n := by
  rw [rotX, exp_conjTranspose_neg_I_smul (isHermitian_spinX n) Real.pi]
  exact exp_pi_conj_neg (comm_spinX_spinY n) (neg_comm_of_comm (comm_spinZ_spinX n))

theorem rotX_conj_spinZ (n : ℕ) : (rotX n)ᴴ * spinZ n * rotX n = -spinZ n := by
  rw [rotX, exp_conjTranspose_neg_I_smul (isHermitian_spinX n) Real.pi]
  refine exp_pi_conj_neg (C := -spinY n) ?_ ?_
  · rw [smul_neg]; exact neg_comm_of_comm (comm_spinZ_spinX n)
  · have h := comm_spinX_spinY n
    ext a b
    have hab := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ ↦ M a b) h
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul] at hab ⊢
    linear_combination -hab

theorem rotX_conj_spinPlus (n : ℕ) : (rotX n)ᴴ * spinPlus n * rotX n = spinMinus n := by
  rw [spinPlus_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    rotX_conj_spinX, rotX_conj_spinY, smul_neg, ← sub_eq_add_neg, ← spinMinus_eq]

theorem rotX_conj_spinMinus (n : ℕ) : (rotX n)ᴴ * spinMinus n * rotX n = spinPlus n := by
  rw [spinMinus_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    rotX_conj_spinX, rotX_conj_spinY, smul_neg, sub_neg_eq_add, ← spinPlus_eq]

theorem rotY_conj_spinX (n : ℕ) : (rotY n)ᴴ * spinX n * rotY n = -spinX n := by
  rw [rotY, exp_conjTranspose_neg_I_smul (isHermitian_spinY n) Real.pi]
  refine exp_pi_conj_neg (C := -spinZ n) ?_ ?_
  · rw [smul_neg]; exact neg_comm_of_comm (comm_spinX_spinY n)
  · have h := comm_spinY_spinZ n
    ext a b
    have hab := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ ↦ M a b) h
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul] at hab ⊢
    linear_combination -hab

theorem rotY_conj_spinY (n : ℕ) : (rotY n)ᴴ * spinY n * rotY n = spinY n := by
  have hcomm : Commute (spinY n) (rotY n) := by
    rw [rotY]; exact ((Commute.refl (spinY n)).smul_right _).exp_right
  rw [Matrix.mul_assoc, hcomm.eq, ← Matrix.mul_assoc, rotY_conjTranspose_mul_self, Matrix.one_mul]

theorem rotY_conj_spinZ (n : ℕ) : (rotY n)ᴴ * spinZ n * rotY n = -spinZ n := by
  rw [rotY, exp_conjTranspose_neg_I_smul (isHermitian_spinY n) Real.pi]
  exact exp_pi_conj_neg (comm_spinY_spinZ n) (neg_comm_of_comm (comm_spinX_spinY n))

theorem rotY_conj_spinPlus (n : ℕ) : (rotY n)ᴴ * spinPlus n * rotY n = -spinMinus n := by
  rw [spinPlus_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    rotY_conj_spinX, rotY_conj_spinY, spinMinus_eq]; abel

theorem rotY_conj_spinMinus (n : ℕ) : (rotY n)ᴴ * spinMinus n * rotY n = -spinPlus n := by
  rw [spinMinus_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    rotY_conj_spinX, rotY_conj_spinY, spinPlus_eq]; abel

end PiRotations

section ToyModel

/-- Operator space on the coupled two-spin sector $(I_T, J_T) = (n_I/2, n_J/2)$. -/
abbrev TwoSpinMat (nI nJ : ℕ) :=
  Matrix (Fin (nI + 1) × Fin (nJ + 1)) (Fin (nI + 1) × Fin (nJ + 1)) ℂ

/-- Spin-$I$ operator $\hat{I}_1 = S_x \otimes 1$. -/
noncomputable def opI1 (nI nJ : ℕ) : TwoSpinMat nI nJ := spinX nI ⊗ₖ 1
/-- Spin-$I$ operator $\hat{I}_2 = S_y \otimes 1$. -/
noncomputable def opI2 (nI nJ : ℕ) : TwoSpinMat nI nJ := spinY nI ⊗ₖ 1
/-- Spin-$I$ operator $\hat{I}_3 = S_z \otimes 1$. -/
noncomputable def opI3 (nI nJ : ℕ) : TwoSpinMat nI nJ := spinZ nI ⊗ₖ 1
/-- Spin-$I$ raising operator $\hat{I}_+ = S_+ \otimes 1$. -/
noncomputable def opIPlus (nI nJ : ℕ) : TwoSpinMat nI nJ := spinPlus nI ⊗ₖ 1
/-- Spin-$I$ lowering operator $\hat{I}_- = S_- \otimes 1$. -/
noncomputable def opIMinus (nI nJ : ℕ) : TwoSpinMat nI nJ := spinMinus nI ⊗ₖ 1

/-- Spin-$J$ operator $\hat{J}_1 = 1 \otimes S_x$. -/
noncomputable def opJ1 (nI nJ : ℕ) : TwoSpinMat nI nJ := 1 ⊗ₖ spinX nJ
/-- Spin-$J$ operator $\hat{J}_2 = 1 \otimes S_y$. -/
noncomputable def opJ2 (nI nJ : ℕ) : TwoSpinMat nI nJ := 1 ⊗ₖ spinY nJ
/-- Spin-$J$ operator $\hat{J}_3 = 1 \otimes S_z$. -/
noncomputable def opJ3 (nI nJ : ℕ) : TwoSpinMat nI nJ := 1 ⊗ₖ spinZ nJ
/-- Spin-$J$ raising operator $\hat{J}_+ = 1 \otimes S_+$. -/
noncomputable def opJPlus (nI nJ : ℕ) : TwoSpinMat nI nJ := 1 ⊗ₖ spinPlus nJ
/-- Spin-$J$ lowering operator $\hat{J}_- = 1 \otimes S_-$. -/
noncomputable def opJMinus (nI nJ : ℕ) : TwoSpinMat nI nJ := 1 ⊗ₖ spinMinus nJ

/-- Unperturbed Hamiltonian $\hat{H}_0 = \omega (\hat{I}_3 + \hat{J}_3)$. -/
noncomputable def toyH0 (nI nJ : ℕ) (ω : ℝ) : TwoSpinMat nI nJ :=
  (ω : ℂ) • (opI3 nI nJ + opJ3 nI nJ)

/-- Integrable coupling $\hat{V}_0 = \hat{I}_+ \hat{J}_- + \hat{I}_- \hat{J}_+$. -/
noncomputable def toyV0 (nI nJ : ℕ) : TwoSpinMat nI nJ :=
  opIPlus nI nJ * opJMinus nI nJ + opIMinus nI nJ * opJPlus nI nJ

/-- Counter-rotating coupling $\hat{V}_1 = \hat{I}_+ \hat{J}_+ + \hat{I}_- \hat{J}_-$. -/
noncomputable def toyV1 (nI nJ : ℕ) : TwoSpinMat nI nJ :=
  opIPlus nI nJ * opJPlus nI nJ + opIMinus nI nJ * opJMinus nI nJ

/-- Full interaction $\hat{V} = \hat{V}_0 + \hat{V}_1$. -/
noncomputable def toyV (nI nJ : ℕ) : TwoSpinMat nI nJ := toyV0 nI nJ + toyV1 nI nJ

/-- Augmented toy-model Hamiltonian
$\hat{H}(\lambda, \delta) = \hat{H}_0 + \lambda \hat{V}_0 + \lambda \delta \hat{V}_1$. -/
noncomputable def toyHamiltonian (nI nJ : ℕ) (ω : ℝ) (lam : ℂ) (delta : ℝ) : TwoSpinMat nI nJ :=
  toyH0 nI nJ ω + lam • toyV0 nI nJ + (lam * (delta : ℂ)) • toyV1 nI nJ

theorem toyH0_def (nI nJ : ℕ) (ω : ℝ) :
    toyH0 nI nJ ω = (ω : ℂ) • (opI3 nI nJ + opJ3 nI nJ) := by rw [toyH0]

theorem toyV0_def (nI nJ : ℕ) :
    toyV0 nI nJ = opIPlus nI nJ * opJMinus nI nJ + opIMinus nI nJ * opJPlus nI nJ := by rw [toyV0]

theorem toyV1_def (nI nJ : ℕ) :
    toyV1 nI nJ = opIPlus nI nJ * opJPlus nI nJ + opIMinus nI nJ * opJMinus nI nJ := by rw [toyV1]

theorem toyHamiltonian_def (nI nJ : ℕ) (ω : ℝ) (lam : ℂ) (delta : ℝ) :
    toyHamiltonian nI nJ ω lam delta =
      toyH0 nI nJ ω + lam • toyV0 nI nJ + (lam * (delta : ℂ)) • toyV1 nI nJ := by
  rw [toyHamiltonian]

private lemma kron_mul_one_right {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ B) = A ⊗ₖ B := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

private lemma neg_kronecker {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by ext ⟨i, j⟩ ⟨i', j'⟩; simp

private lemma kronecker_neg {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by ext ⟨i, j⟩ ⟨i', j'⟩; simp

private lemma toyV0_eq_kron (nI nJ : ℕ) :
    toyV0 nI nJ = spinPlus nI ⊗ₖ spinMinus nJ + spinMinus nI ⊗ₖ spinPlus nJ := by
  simp only [toyV0, opIPlus, opIMinus, opJPlus, opJMinus, kron_mul_one_right]

private lemma toyV1_eq_kron (nI nJ : ℕ) :
    toyV1 nI nJ = spinPlus nI ⊗ₖ spinPlus nJ + spinMinus nI ⊗ₖ spinMinus nJ := by
  simp only [toyV1, opIPlus, opIMinus, opJPlus, opJMinus, kron_mul_one_right]

/-- Factorization identity $\hat{V} = 4 \hat{I}_1 \hat{J}_1$. -/
theorem toyV_eq_four_I1_J1 (nI nJ : ℕ) :
    toyV nI nJ = (4 : ℂ) • (opI1 nI nJ * opJ1 nI nJ) := by
  have h3 : opI1 nI nJ * opJ1 nI nJ = spinX nI ⊗ₖ spinX nJ := kron_mul_one_right _ _
  rw [toyV, toyV0_eq_kron, toyV1_eq_kron, h3, spinX, spinX, Matrix.smul_kronecker,
    Matrix.kronecker_smul, Matrix.add_kronecker, Matrix.kronecker_add, Matrix.kronecker_add]
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma toyH0_apply (nI nJ : ℕ) (ω : ℝ) (a a' : Fin (nI + 1)) (b b' : Fin (nJ + 1)) :
    toyH0 nI nJ ω (a, b) (a', b') =
      if a = a' ∧ b = b' then (ω : ℂ) * ((spinM nI a : ℂ) + (spinM nJ b : ℂ)) else 0 := by
  simp only [toyH0, opI3, opJ3, Matrix.smul_apply, Matrix.add_apply, Matrix.kronecker_apply,
    spinZ_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp_all

private lemma toyV0_apply (nI nJ : ℕ) (a a' : Fin (nI + 1)) (b b' : Fin (nJ + 1)) :
    toyV0 nI nJ (a, b) (a', b') =
      (if (a : ℕ) = (a' : ℕ) + 1 ∧ (b' : ℕ) = (b : ℕ) + 1 then
        (gammaPlus ((nI : ℝ) / 2) (spinM nI a') : ℂ) *
          (gammaMinus ((nJ : ℝ) / 2) (spinM nJ b') : ℂ) else 0) +
      (if (a' : ℕ) = (a : ℕ) + 1 ∧ (b : ℕ) = (b' : ℕ) + 1 then
        (gammaMinus ((nI : ℝ) / 2) (spinM nI a') : ℂ) *
          (gammaPlus ((nJ : ℝ) / 2) (spinM nJ b') : ℂ) else 0) := by
  rw [toyV0_eq_kron]
  simp only [Matrix.add_apply, Matrix.kronecker_apply, spinPlus_apply, spinMinus_apply]
  congr 1 <;> split_ifs <;> simp_all

private lemma toyV1_apply (nI nJ : ℕ) (a a' : Fin (nI + 1)) (b b' : Fin (nJ + 1)) :
    toyV1 nI nJ (a, b) (a', b') =
      (if (a : ℕ) = (a' : ℕ) + 1 ∧ (b : ℕ) = (b' : ℕ) + 1 then
        (gammaPlus ((nI : ℝ) / 2) (spinM nI a') : ℂ) *
          (gammaPlus ((nJ : ℝ) / 2) (spinM nJ b') : ℂ) else 0) +
      (if (a' : ℕ) = (a : ℕ) + 1 ∧ (b' : ℕ) = (b : ℕ) + 1 then
        (gammaMinus ((nI : ℝ) / 2) (spinM nI a') : ℂ) *
          (gammaMinus ((nJ : ℝ) / 2) (spinM nJ b') : ℂ) else 0) := by
  rw [toyV1_eq_kron]
  simp only [Matrix.add_apply, Matrix.kronecker_apply, spinPlus_apply, spinMinus_apply]
  congr 1 <;> split_ifs <;> simp_all

/-- Explicit Condon–Shortley matrix elements of $\hat{H}(\lambda, \delta)$. -/
theorem toyHamiltonian_apply (nI nJ : ℕ) (ω : ℝ) (lam : ℂ) (delta : ℝ)
    (a a' : Fin (nI + 1)) (b b' : Fin (nJ + 1)) :
    toyHamiltonian nI nJ ω lam delta (a, b) (a', b') =
      (if a = a' ∧ b = b' then (ω : ℂ) * ((spinM nI a : ℂ) + (spinM nJ b : ℂ)) else 0) +
      (if (a : ℕ) = (a' : ℕ) + 1 ∧ (b' : ℕ) = (b : ℕ) + 1 then
        lam * (gammaPlus ((nI : ℝ) / 2) (spinM nI a') : ℂ) *
          (gammaMinus ((nJ : ℝ) / 2) (spinM nJ b') : ℂ) else 0) +
      (if (a' : ℕ) = (a : ℕ) + 1 ∧ (b : ℕ) = (b' : ℕ) + 1 then
        lam * (gammaMinus ((nI : ℝ) / 2) (spinM nI a') : ℂ) *
          (gammaPlus ((nJ : ℝ) / 2) (spinM nJ b') : ℂ) else 0) +
      (if (a : ℕ) = (a' : ℕ) + 1 ∧ (b : ℕ) = (b' : ℕ) + 1 then
        lam * (delta : ℂ) * (gammaPlus ((nI : ℝ) / 2) (spinM nI a') : ℂ) *
          (gammaPlus ((nJ : ℝ) / 2) (spinM nJ b') : ℂ) else 0) +
      (if (a' : ℕ) = (a : ℕ) + 1 ∧ (b' : ℕ) = (b : ℕ) + 1 then
        lam * (delta : ℂ) * (gammaMinus ((nI : ℝ) / 2) (spinM nI a') : ℂ) *
          (gammaMinus ((nJ : ℝ) / 2) (spinM nJ b') : ℂ) else 0) := by
  rw [toyHamiltonian, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, toyH0_apply, toyV0_apply, toyV1_apply]
  simp only [mul_add, mul_ite, mul_zero, mul_assoc, add_assoc]

private lemma isSymm_toyH0 (nI nJ : ℕ) (ω : ℝ) : (toyH0 nI nJ ω).IsSymm := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.transpose_apply, toyH0_apply, toyH0_apply]
  by_cases h1 : a' = a ∧ b' = b
  · rcases h1 with ⟨rfl, rfl⟩; simp
  · have h2 : ¬(a = a' ∧ b = b') := fun h ↦ h1 ⟨h.1.symm, h.2.symm⟩
    simp [h1, h2]

private lemma isSymm_toyV0 (nI nJ : ℕ) : (toyV0 nI nJ).IsSymm := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.transpose_apply, toyV0_apply, toyV0_apply, add_comm]
  congr 1
  · split_ifs with h
    · rw [spinM_step h.1, spinM_step h.2, gammaMinus_add_one, gammaMinus_add_one, mul_comm]
    · rfl
  · split_ifs with h
    · rw [spinM_step h.1, spinM_step h.2, gammaMinus_add_one, gammaMinus_add_one, mul_comm]
    · rfl

private lemma isSymm_toyV1 (nI nJ : ℕ) : (toyV1 nI nJ).IsSymm := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.transpose_apply, toyV1_apply, toyV1_apply, add_comm]
  congr 1
  · split_ifs with h
    · rw [spinM_step h.1, spinM_step h.2, gammaMinus_add_one, gammaMinus_add_one]
    · rfl
  · split_ifs with h
    · rw [spinM_step h.1, spinM_step h.2, gammaMinus_add_one, gammaMinus_add_one]
    · rfl

/-- $\hat{H}(\lambda, \delta)$ is complex symmetric for all $\lambda \in \mathbb{C}$,
$\delta \in \mathbb{R}$. -/
theorem isSymm_toyHamiltonian (nI nJ : ℕ) (ω : ℝ) (lam : ℂ) (delta : ℝ) :
    (toyHamiltonian nI nJ ω lam delta).IsSymm :=
  ((isSymm_toyH0 nI nJ ω).add ((isSymm_toyV0 nI nJ).smul lam)).add
    ((isSymm_toyV1 nI nJ).smul (lam * (delta : ℂ)))

private lemma isHermitian_toyH0 (nI nJ : ℕ) (ω : ℝ) : (toyH0 nI nJ ω).IsHermitian := by
  rw [Matrix.IsHermitian]; ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.conjTranspose_apply, toyH0_apply, toyH0_apply]
  by_cases h : a' = a ∧ b' = b
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, Complex.star_def, map_mul, map_add, Complex.conj_ofReal]
  · have h2 : ¬(a = a' ∧ b = b') := fun h' ↦ h ⟨h'.1.symm, h'.2.symm⟩
    simp [h, h2]

private lemma isHermitian_toyV0 (nI nJ : ℕ) : (toyV0 nI nJ).IsHermitian := by
  rw [Matrix.IsHermitian]; ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.conjTranspose_apply, (isSymm_toyV0 nI nJ).apply (a', b') (a, b), toyV0_apply]
  simp only [Complex.star_def, map_add]
  congr 1 <;> split_ifs <;> simp [map_mul, Complex.conj_ofReal]

private lemma isHermitian_toyV1 (nI nJ : ℕ) : (toyV1 nI nJ).IsHermitian := by
  rw [Matrix.IsHermitian]; ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.conjTranspose_apply, (isSymm_toyV1 nI nJ).apply (a', b') (a, b), toyV1_apply]
  simp only [Complex.star_def, map_add]
  congr 1 <;> split_ifs <;> simp [map_mul, Complex.conj_ofReal]

/-- $\hat{H}(r, \delta)$ is Hermitian whenever $\lambda = r \in \mathbb{R}$. -/
theorem isHermitian_toyHamiltonian_of_real (nI nJ : ℕ) (ω r delta : ℝ) :
    (toyHamiltonian nI nJ ω (r : ℂ) delta).IsHermitian := by
  rw [Matrix.IsHermitian, toyHamiltonian_def, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, (isHermitian_toyH0 nI nJ ω).eq,
    (isHermitian_toyV0 nI nJ).eq, (isHermitian_toyV1 nI nJ).eq]
  simp [Complex.conj_ofReal]

/-- Diagonal parity operator $(-1)^{a + b}$ matching parity of $I_3 + J_3$ for even $n_I + n_J$. -/
def toyParityOp (nI nJ : ℕ) : TwoSpinMat nI nJ :=
  Matrix.diagonal fun p ↦ (-1 : ℂ) ^ ((p.1 : ℕ) + (p.2 : ℕ))

@[simp]
theorem toyParityOp_apply (nI nJ : ℕ) (p q : Fin (nI + 1) × Fin (nJ + 1)) :
    toyParityOp nI nJ p q = if p = q then (-1 : ℂ) ^ ((p.1 : ℕ) + (p.2 : ℕ)) else 0 := by
  simp [toyParityOp, Matrix.diagonal]

/-- Block-diagonal vanishing between opposite parity sectors. -/
theorem toyHamiltonian_apply_eq_zero_of_parity_ne (nI nJ : ℕ) (ω : ℝ) (lam : ℂ) (delta : ℝ)
    {p q : Fin (nI + 1) × Fin (nJ + 1)}
    (hpq : ((p.1 : ℕ) + (p.2 : ℕ)) % 2 ≠ ((q.1 : ℕ) + (q.2 : ℕ)) % 2) :
    toyHamiltonian nI nJ ω lam delta p q = 0 := by
  rcases p with ⟨a, b⟩; rcases q with ⟨a', b'⟩
  dsimp only at hpq
  rw [toyHamiltonian_apply]
  have h1 : ¬(a = a' ∧ b = b') := by rintro ⟨rfl, rfl⟩; exact hpq rfl
  have h2 : ¬((a : ℕ) = (a' : ℕ) + 1 ∧ (b' : ℕ) = (b : ℕ) + 1) := by intro h; omega
  have h3 : ¬((a' : ℕ) = (a : ℕ) + 1 ∧ (b : ℕ) = (b' : ℕ) + 1) := by intro h; omega
  have h4 : ¬((a : ℕ) = (a' : ℕ) + 1 ∧ (b : ℕ) = (b' : ℕ) + 1) := by intro h; omega
  have h5 : ¬((a' : ℕ) = (a : ℕ) + 1 ∧ (b' : ℕ) = (b : ℕ) + 1) := by intro h; omega
  simp [h1, h2, h3, h4, h5]

/-- Parity conservation $[\hat{H}(\lambda, \delta), \hat{P}] = 0$. -/
theorem comm_toyHamiltonian_parity (nI nJ : ℕ) (ω : ℝ) (lam : ℂ) (delta : ℝ) :
    toyHamiltonian nI nJ ω lam delta * toyParityOp nI nJ =
      toyParityOp nI nJ * toyHamiltonian nI nJ ω lam delta := by
  ext p q
  simp only [Matrix.mul_apply, toyParityOp_apply, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases hpq : ((p.1 : ℕ) + (p.2 : ℕ)) % 2 = ((q.1 : ℕ) + (q.2 : ℕ)) % 2
  · have hsign : (-1 : ℂ) ^ ((q.1 : ℕ) + (q.2 : ℕ)) = (-1 : ℂ) ^ ((p.1 : ℕ) + (p.2 : ℕ)) := by
      rw [← Nat.div_add_mod ((q.1 : ℕ) + (q.2 : ℕ)) 2,
        ← Nat.div_add_mod ((p.1 : ℕ) + (p.2 : ℕ)) 2, hpq, pow_add, pow_add, pow_mul, pow_mul]
      norm_num
    rw [hsign, mul_comm]
  · rw [toyHamiltonian_apply_eq_zero_of_parity_ne nI nJ ω lam delta hpq, zero_mul, mul_zero]

/-- Unitary reflection operator $\hat{U} = e^{-i\pi \hat{I}_1} e^{-i\pi \hat{J}_2}$. -/
noncomputable def toyU (nI nJ : ℕ) : TwoSpinMat nI nJ :=
  NormedSpace.exp (-(Complex.I * (Real.pi : ℂ)) • opI1 nI nJ) *
    NormedSpace.exp (-(Complex.I * (Real.pi : ℂ)) • opJ2 nI nJ)

/-- Swapped unitary reflection operator $\hat{U}' = e^{-i\pi \hat{I}_2} e^{-i\pi \hat{J}_1}$. -/
noncomputable def toyU' (nI nJ : ℕ) : TwoSpinMat nI nJ :=
  NormedSpace.exp (-(Complex.I * (Real.pi : ℂ)) • opI2 nI nJ) *
    NormedSpace.exp (-(Complex.I * (Real.pi : ℂ)) • opJ1 nI nJ)

open scoped Matrix.Norms.Operator in
private lemma exp_kronecker_one {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    NormedSpace.exp (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      NormedSpace.exp A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by
  let f : Matrix (Fin m) (Fin m) ℂ →+* Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
    { toFun := fun X ↦ X ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)
      map_one' := Matrix.one_kronecker_one
      map_mul' := fun X Y ↦ by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      map_zero' := Matrix.zero_kronecker _
      map_add' := fun X Y ↦ Matrix.add_kronecker X Y _ }
  have hcont : Continuous f := by
    refine continuous_matrix fun p q ↦ ?_
    have h1 : Continuous fun X : Matrix (Fin m) (Fin m) ℂ ↦ X p.1 q.1 :=
      (continuous_apply q.1).comp (continuous_apply p.1)
    exact h1.mul continuous_const
  exact (NormedSpace.map_exp f hcont A).symm

open scoped Matrix.Norms.Operator in
private lemma exp_one_kronecker {m n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    NormedSpace.exp ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ B) =
      (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ NormedSpace.exp B := by
  let f : Matrix (Fin n) (Fin n) ℂ →+* Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
    { toFun := fun Y ↦ (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ Y
      map_one' := Matrix.one_kronecker_one
      map_mul' := fun X Y ↦ by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      map_zero' := Matrix.kronecker_zero _
      map_add' := fun X Y ↦ Matrix.kronecker_add _ X Y }
  have hcont : Continuous f := by
    refine continuous_matrix fun p q ↦ ?_
    have h2 : Continuous fun Y : Matrix (Fin n) (Fin n) ℂ ↦ Y p.2 q.2 :=
      (continuous_apply q.2).comp (continuous_apply p.2)
    exact continuous_const.mul h2
  exact (NormedSpace.map_exp f hcont B).symm

theorem toyU_eq_kronecker (nI nJ : ℕ) : toyU nI nJ = rotX nI ⊗ₖ rotY nJ := by
  rw [toyU, opI1, opJ2, ← Matrix.smul_kronecker, ← Matrix.kronecker_smul,
    exp_kronecker_one, exp_one_kronecker, ← rotX, ← rotY, kron_mul_one_right]

theorem toyU'_eq_kronecker (nI nJ : ℕ) : toyU' nI nJ = rotY nI ⊗ₖ rotX nJ := by
  rw [toyU', opI2, opJ1, ← Matrix.smul_kronecker, ← Matrix.kronecker_smul,
    exp_kronecker_one, exp_one_kronecker, ← rotY, ← rotX, kron_mul_one_right]

theorem toyU_conjTranspose_mul_self (nI nJ : ℕ) : (toyU nI nJ)ᴴ * toyU nI nJ = 1 := by
  rw [toyU_eq_kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    rotX_conjTranspose_mul_self, rotY_conjTranspose_mul_self, Matrix.one_kronecker_one]

theorem toyU_mul_conjTranspose_self (nI nJ : ℕ) : toyU nI nJ * (toyU nI nJ)ᴴ = 1 := by
  rw [toyU_eq_kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    rotX_mul_conjTranspose_self, rotY_mul_conjTranspose_self, Matrix.one_kronecker_one]

theorem toyU'_conjTranspose_mul_self (nI nJ : ℕ) : (toyU' nI nJ)ᴴ * toyU' nI nJ = 1 := by
  rw [toyU'_eq_kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    rotY_conjTranspose_mul_self, rotX_conjTranspose_mul_self, Matrix.one_kronecker_one]

theorem toyU'_mul_conjTranspose_self (nI nJ : ℕ) : toyU' nI nJ * (toyU' nI nJ)ᴴ = 1 := by
  rw [toyU'_eq_kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    rotY_mul_conjTranspose_self, rotX_mul_conjTranspose_self, Matrix.one_kronecker_one]

private lemma kron_conj {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) (V : Matrix (Fin n) (Fin n) ℂ)
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    (U ⊗ₖ V)ᴴ * (A ⊗ₖ B) * (U ⊗ₖ V) = (Uᴴ * A * U) ⊗ₖ (Vᴴ * B * V) := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

theorem toyU_conj_I1 (nI nJ : ℕ) : (toyU nI nJ)ᴴ * opI1 nI nJ * toyU nI nJ = opI1 nI nJ := by
  rw [toyU_eq_kronecker, opI1, kron_conj, rotX_conj_spinX, Matrix.mul_one,
    rotY_conjTranspose_mul_self]

theorem toyU_conj_I2 (nI nJ : ℕ) : (toyU nI nJ)ᴴ * opI2 nI nJ * toyU nI nJ = -opI2 nI nJ := by
  rw [toyU_eq_kronecker, opI2, kron_conj, rotX_conj_spinY, Matrix.mul_one,
    rotY_conjTranspose_mul_self, neg_kronecker]

theorem toyU_conj_I3 (nI nJ : ℕ) : (toyU nI nJ)ᴴ * opI3 nI nJ * toyU nI nJ = -opI3 nI nJ := by
  rw [toyU_eq_kronecker, opI3, kron_conj, rotX_conj_spinZ, Matrix.mul_one,
    rotY_conjTranspose_mul_self, neg_kronecker]

theorem toyU_conj_J1 (nI nJ : ℕ) : (toyU nI nJ)ᴴ * opJ1 nI nJ * toyU nI nJ = -opJ1 nI nJ := by
  rw [toyU_eq_kronecker, opJ1, kron_conj, Matrix.mul_one, rotX_conjTranspose_mul_self,
    rotY_conj_spinX, kronecker_neg]

theorem toyU_conj_J2 (nI nJ : ℕ) : (toyU nI nJ)ᴴ * opJ2 nI nJ * toyU nI nJ = opJ2 nI nJ := by
  rw [toyU_eq_kronecker, opJ2, kron_conj, Matrix.mul_one, rotX_conjTranspose_mul_self,
    rotY_conj_spinY]

theorem toyU_conj_J3 (nI nJ : ℕ) : (toyU nI nJ)ᴴ * opJ3 nI nJ * toyU nI nJ = -opJ3 nI nJ := by
  rw [toyU_eq_kronecker, opJ3, kron_conj, Matrix.mul_one, rotX_conjTranspose_mul_self,
    rotY_conj_spinZ, kronecker_neg]

theorem toyU_conj_IPlus (nI nJ : ℕ) :
    (toyU nI nJ)ᴴ * opIPlus nI nJ * toyU nI nJ = opIMinus nI nJ := by
  rw [toyU_eq_kronecker, opIPlus, opIMinus, kron_conj, rotX_conj_spinPlus, Matrix.mul_one,
    rotY_conjTranspose_mul_self]

theorem toyU_conj_IMinus (nI nJ : ℕ) :
    (toyU nI nJ)ᴴ * opIMinus nI nJ * toyU nI nJ = opIPlus nI nJ := by
  rw [toyU_eq_kronecker, opIMinus, opIPlus, kron_conj, rotX_conj_spinMinus, Matrix.mul_one,
    rotY_conjTranspose_mul_self]

theorem toyU_conj_JPlus (nI nJ : ℕ) :
    (toyU nI nJ)ᴴ * opJPlus nI nJ * toyU nI nJ = -opJMinus nI nJ := by
  rw [toyU_eq_kronecker, opJPlus, opJMinus, kron_conj, Matrix.mul_one,
    rotX_conjTranspose_mul_self, rotY_conj_spinPlus, kronecker_neg]

theorem toyU_conj_JMinus (nI nJ : ℕ) :
    (toyU nI nJ)ᴴ * opJMinus nI nJ * toyU nI nJ = -opJPlus nI nJ := by
  rw [toyU_eq_kronecker, opJMinus, opJPlus, kron_conj, Matrix.mul_one,
    rotX_conjTranspose_mul_self, rotY_conj_spinMinus, kronecker_neg]

/-- Spectral reflection identity $\hat{U}^\dagger \hat{H}(\lambda, \delta) \hat{U} =
-\hat{H}(\lambda, \delta)$. -/
theorem toyU_conj_toyHamiltonian (nI nJ : ℕ) (ω : ℝ) (lam : ℂ) (delta : ℝ) :
    (toyU nI nJ)ᴴ * toyHamiltonian nI nJ ω lam delta * toyU nI nJ =
      -toyHamiltonian nI nJ ω lam delta := by
  have hH0 : (toyU nI nJ)ᴴ * toyH0 nI nJ ω * toyU nI nJ = -toyH0 nI nJ ω := by
    rw [toyH0, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      toyU_conj_I3, toyU_conj_J3, ← neg_add, smul_neg]
  have hV0 : (toyU nI nJ)ᴴ * toyV0 nI nJ * toyU nI nJ = -toyV0 nI nJ := by
    rw [toyU_eq_kronecker, toyV0_eq_kron, Matrix.mul_add, Matrix.add_mul, kron_conj, kron_conj,
      rotX_conj_spinPlus, rotX_conj_spinMinus, rotY_conj_spinMinus, rotY_conj_spinPlus,
      kronecker_neg, kronecker_neg]
    abel
  have hV1 : (toyU nI nJ)ᴴ * toyV1 nI nJ * toyU nI nJ = -toyV1 nI nJ := by
    rw [toyU_eq_kronecker, toyV1_eq_kron, Matrix.mul_add, Matrix.add_mul, kron_conj, kron_conj,
      rotX_conj_spinPlus, rotX_conj_spinMinus, rotY_conj_spinPlus, rotY_conj_spinMinus,
      kronecker_neg, kronecker_neg]
    abel
  rw [toyHamiltonian, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hH0, hV0, hV1]
  simp only [smul_neg, neg_add]

/-- Swapped unitary reflection identity $\hat{U}'^\dagger \hat{H}(\lambda, \delta) \hat{U}' =
-\hat{H}(\lambda, \delta)$. -/
theorem toyU'_conj_toyHamiltonian (nI nJ : ℕ) (ω : ℝ) (lam : ℂ) (delta : ℝ) :
    (toyU' nI nJ)ᴴ * toyHamiltonian nI nJ ω lam delta * toyU' nI nJ =
      -toyHamiltonian nI nJ ω lam delta := by
  have hH0 : (toyU' nI nJ)ᴴ * toyH0 nI nJ ω * toyU' nI nJ = -toyH0 nI nJ ω := by
    rw [toyU'_eq_kronecker, toyH0, opI3, opJ3, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, kron_conj, kron_conj, rotY_conj_spinZ, rotX_conj_spinZ, Matrix.mul_one,
      Matrix.mul_one, rotX_conjTranspose_mul_self, rotY_conjTranspose_mul_self,
      neg_kronecker, kronecker_neg, ← neg_add, smul_neg]
  have hV0 : (toyU' nI nJ)ᴴ * toyV0 nI nJ * toyU' nI nJ = -toyV0 nI nJ := by
    rw [toyU'_eq_kronecker, toyV0_eq_kron, Matrix.mul_add, Matrix.add_mul, kron_conj, kron_conj,
      rotY_conj_spinPlus, rotY_conj_spinMinus, rotX_conj_spinMinus, rotX_conj_spinPlus,
      neg_kronecker, neg_kronecker]
    abel
  have hV1 : (toyU' nI nJ)ᴴ * toyV1 nI nJ * toyU' nI nJ = -toyV1 nI nJ := by
    rw [toyU'_eq_kronecker, toyV1_eq_kron, Matrix.mul_add, Matrix.add_mul, kron_conj, kron_conj,
      rotY_conj_spinPlus, rotY_conj_spinMinus, rotX_conj_spinPlus, rotX_conj_spinMinus,
      neg_kronecker, neg_kronecker]
    abel
  rw [toyHamiltonian, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hH0, hV0, hV1]
  simp only [smul_neg, neg_add]

/-- Spectrum reflection: if $v \ne 0$ is an eigenvector of $\hat{H}(\lambda, \delta)$ with
eigenvalue $E$, then $\hat{U} v \ne 0$ is an eigenvector with eigenvalue $-E$. -/
theorem toyHamiltonian_neg_eigenvector (nI nJ : ℕ) (ω : ℝ) (lam : ℂ) (delta : ℝ)
    {v : Fin (nI + 1) × Fin (nJ + 1) → ℂ} {E : ℂ}
    (hv : toyHamiltonian nI nJ ω lam delta *ᵥ v = E • v) (hv0 : v ≠ 0) :
    toyHamiltonian nI nJ ω lam delta *ᵥ (toyU nI nJ *ᵥ v) = (-E) • (toyU nI nJ *ᵥ v) ∧
      toyU nI nJ *ᵥ v ≠ 0 := by
  have hHU : toyHamiltonian nI nJ ω lam delta * toyU nI nJ =
      -(toyU nI nJ * toyHamiltonian nI nJ ω lam delta) := by
    calc
      toyHamiltonian nI nJ ω lam delta * toyU nI nJ
          = (toyU nI nJ * (toyU nI nJ)ᴴ) * (toyHamiltonian nI nJ ω lam delta * toyU nI nJ) := by
        rw [toyU_mul_conjTranspose_self, Matrix.one_mul]
      _ = toyU nI nJ * ((toyU nI nJ)ᴴ * toyHamiltonian nI nJ ω lam delta * toyU nI nJ) := by
        simp only [Matrix.mul_assoc]
      _ = -(toyU nI nJ * toyHamiltonian nI nJ ω lam delta) := by
        rw [toyU_conj_toyHamiltonian, Matrix.mul_neg]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, hHU, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hv,
      Matrix.mulVec_smul, neg_smul]
  · intro hzero; apply hv0
    have h1 := congrArg (fun w ↦ (toyU nI nJ)ᴴ *ᵥ w) hzero
    simpa [Matrix.mulVec_mulVec, toyU_conjTranspose_mul_self] using h1

end ToyModel

section DeltaZeroIntegrability

/-- Commutation relation $[\hat{H}_0, \hat{V}_0] = 0$. -/
theorem comm_toyH0_toyV0 (nI nJ : ℕ) (ω : ℝ) :
    toyH0 nI nJ ω * toyV0 nI nJ = toyV0 nI nJ * toyH0 nI nJ ω := by
  have h1 : (opI3 nI nJ + opJ3 nI nJ) * (spinPlus nI ⊗ₖ spinMinus nJ) =
      (spinPlus nI ⊗ₖ spinMinus nJ) * (opI3 nI nJ + opJ3 nI nJ) := by
    have hIp : spinZ nI * spinPlus nI = spinPlus nI * spinZ nI + spinPlus nI :=
      sub_eq_iff_eq_add'.mp (comm_spinZ_spinPlus nI)
    have hJm : spinZ nJ * spinMinus nJ = spinMinus nJ * spinZ nJ + -spinMinus nJ :=
      (sub_eq_iff_eq_add.mp (comm_spinZ_spinMinus nJ)).trans (add_comm _ _)
    simp only [opI3, opJ3, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, hIp, hJm, Matrix.add_kronecker, Matrix.kronecker_add,
      kronecker_neg]
    abel
  have h2 : (opI3 nI nJ + opJ3 nI nJ) * (spinMinus nI ⊗ₖ spinPlus nJ) =
      (spinMinus nI ⊗ₖ spinPlus nJ) * (opI3 nI nJ + opJ3 nI nJ) := by
    have hIm : spinZ nI * spinMinus nI = spinMinus nI * spinZ nI + -spinMinus nI :=
      (sub_eq_iff_eq_add.mp (comm_spinZ_spinMinus nI)).trans (add_comm _ _)
    have hJp : spinZ nJ * spinPlus nJ = spinPlus nJ * spinZ nJ + spinPlus nJ :=
      sub_eq_iff_eq_add'.mp (comm_spinZ_spinPlus nJ)
    simp only [opI3, opJ3, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, hIm, hJp, Matrix.add_kronecker, Matrix.kronecker_add,
      neg_kronecker]
    abel
  rw [toyH0_def, toyV0_eq_kron, Matrix.smul_mul (ω : ℂ), Matrix.mul_smul _ (ω : ℂ),
    Matrix.mul_add (opI3 nI nJ + opJ3 nI nJ), Matrix.add_mul _ _ (opI3 nI nJ + opJ3 nI nJ),
    h1, h2]

/-- Conservation of $\hat{K} = \hat{I}_3 + \hat{J}_3$ at $\delta = 0$. -/
theorem comm_K_toyHamiltonian_zero (nI nJ : ℕ) (ω : ℝ) (lam : ℂ) :
    (opI3 nI nJ + opJ3 nI nJ) * toyHamiltonian nI nJ ω lam 0 =
      toyHamiltonian nI nJ ω lam 0 * (opI3 nI nJ + opJ3 nI nJ) := by
  have hK : (opI3 nI nJ + opJ3 nI nJ) * toyV0 nI nJ =
      toyV0 nI nJ * (opI3 nI nJ + opJ3 nI nJ) := by
    have h := comm_toyH0_toyV0 nI nJ 1
    simpa [toyH0_def] using h
  have hH0 : (opI3 nI nJ + opJ3 nI nJ) * toyH0 nI nJ ω =
      toyH0 nI nJ ω * (opI3 nI nJ + opJ3 nI nJ) := by
    rw [toyH0_def, Matrix.mul_smul _ (ω : ℂ), Matrix.smul_mul (ω : ℂ)]
  rw [toyHamiltonian_def, Complex.ofReal_zero, mul_zero, zero_smul, add_zero,
    Matrix.mul_add (opI3 nI nJ + opJ3 nI nJ), Matrix.add_mul _ _ (opI3 nI nJ + opJ3 nI nJ),
    hH0, Matrix.mul_smul _ lam, Matrix.smul_mul lam, hK]

private lemma mulVec_single_one_apply {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (p q : α) : (M *ᵥ Pi.single q (1 : ℂ)) p = M p q := by
  rw [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, mul_one, Matrix.col_apply]

private lemma gammaPlus_half_neg_half : gammaPlus ((1 : ℝ) / 2) (spinM 1 0) = 1 := by
  rw [gammaPlus, spinM]; norm_num

private lemma gammaMinus_half_pos_half : gammaMinus ((1 : ℝ) / 2) (spinM 1 1) = 1 := by
  rw [gammaMinus, spinM]; norm_num

/-- Lowest extreme state $|0, 0\rangle$ at $\delta = 0$, $J_T = 1/2$ has $\lambda$-independent
eigenvalue $-\omega (n_I + 1) / 2$. -/
theorem toyHamiltonian_zero_extreme_lo (nI : ℕ) (ω : ℝ) (lam : ℂ) :
    toyHamiltonian nI 1 ω lam 0 *ᵥ Pi.single ((0 : Fin (nI + 1)), (0 : Fin 2)) (1 : ℂ) =
      (-(ω * ((nI : ℝ) + 1) / 2) : ℂ) •
        Pi.single ((0 : Fin (nI + 1)), (0 : Fin 2)) (1 : ℂ) := by
  ext ⟨a, b⟩
  rw [mulVec_single_one_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, toyHamiltonian_apply]
  have h2 : ¬((a : ℕ) = ((0 : Fin (nI + 1)) : ℕ) + 1 ∧ ((0 : Fin 2) : ℕ) = (b : ℕ) + 1) := by
    intro h; simp only [Fin.val_zero] at h; omega
  have h3 : ¬(((0 : Fin (nI + 1)) : ℕ) = (a : ℕ) + 1 ∧ (b : ℕ) = ((0 : Fin 2) : ℕ) + 1) := by
    intro h; simp only [Fin.val_zero] at h; omega
  simp only [h2, h3, ↓reduceIte, Complex.ofReal_zero, mul_zero, zero_mul, add_zero, ite_self,
    Prod.mk.injEq]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    simp only [spinM, Fin.val_zero, Nat.cast_zero, zero_sub]; push_cast; ring
  · ring

/-- Highest extreme state $|n_I, 1\rangle$ at $\delta = 0$, $J_T = 1/2$ has $\lambda$-independent
eigenvalue $+\omega (n_I + 1) / 2$. -/
theorem toyHamiltonian_zero_extreme_hi (nI : ℕ) (ω : ℝ) (lam : ℂ) :
    toyHamiltonian nI 1 ω lam 0 *ᵥ Pi.single (Fin.last nI, (1 : Fin 2)) (1 : ℂ) =
      ((ω * ((nI : ℝ) + 1) / 2) : ℂ) • Pi.single (Fin.last nI, (1 : Fin 2)) (1 : ℂ) := by
  ext ⟨a, b⟩
  rw [mulVec_single_one_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, toyHamiltonian_apply]
  have h2 : ¬((a : ℕ) = (Fin.last nI : ℕ) + 1 ∧ ((1 : Fin 2) : ℕ) = (b : ℕ) + 1) := by
    intro h; have := a.isLt; simp only [Fin.val_last] at h; omega
  have h3 : ¬((Fin.last nI : ℕ) = (a : ℕ) + 1 ∧ (b : ℕ) = ((1 : Fin 2) : ℕ) + 1) := by
    intro h; have := b.isLt; simp only [Fin.val_one] at h; omega
  simp only [h2, h3, ↓reduceIte, Complex.ofReal_zero, mul_zero, zero_mul, add_zero, ite_self,
    Prod.mk.injEq]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    simp only [spinM, Fin.val_last, Fin.val_one, Nat.cast_one]; push_cast; ring
  · ring

/-- Normalized pair eigenstates $(|a+1, 0\rangle \pm |a, 1\rangle) / \sqrt{2}$ for an interior
doublet `a : Fin nI` at $J_T = 1/2$, $\delta = 0$. -/
noncomputable def toyDeltaZeroPairVec (nI : ℕ) (a : Fin nI) (sgn : Bool) :
    Fin (nI + 1) × Fin 2 → ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    (Pi.single (a.succ, (0 : Fin 2)) (1 : ℂ) +
      (if sgn then (1 : ℂ) else -1) • Pi.single (a.castSucc, (1 : Fin 2)) (1 : ℂ))

theorem toyDeltaZeroPairVec_ne_zero (nI : ℕ) (a : Fin nI) (sgn : Bool) :
    toyDeltaZeroPairVec nI a sgn ≠ 0 := by
  intro h
  have h0 := congrFun h (a.succ, (0 : Fin 2))
  have hne : (a.succ, (0 : Fin 2)) ≠ (a.castSucc, (1 : Fin 2)) := by simp
  simp only [toyDeltaZeroPairVec, Pi.smul_apply, Pi.add_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne hne, smul_eq_mul, mul_zero, add_zero, mul_one, Pi.zero_apply, inv_eq_zero,
    Complex.ofReal_eq_zero] at h0
  exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne' h0

/-- Exact linear-in-$\lambda$ eigenvalue equation for each interior doublet at $\delta = 0$,
$J_T = 1/2$: $E_\pm(\lambda) = \omega(a + \frac{1}{2} - \frac{n_I}{2}) \pm
\lambda \gamma_+(\frac{n_I}{2}, a - \frac{n_I}{2})$. -/
theorem toyHamiltonian_zero_pair_eigenvector (nI : ℕ) (ω : ℝ) (lam : ℂ)
    (a : Fin nI) (sgn : Bool) :
    toyHamiltonian nI 1 ω lam 0 *ᵥ toyDeltaZeroPairVec nI a sgn =
      (((ω * ((a : ℝ) + 1 / 2 - (nI : ℝ) / 2)) : ℂ) +
        (if sgn then (1 : ℂ) else -1) * lam *
          (gammaPlus ((nI : ℝ) / 2) ((a : ℝ) - (nI : ℝ) / 2) : ℂ)) •
        toyDeltaZeroPairVec nI a sgn := by
  set s : ℂ := if sgn then 1 else -1
  set E₀ : ℂ := (ω * ((a : ℝ) + 1 / 2 - (nI : ℝ) / 2) : ℂ)
  set g : ℂ := (gammaPlus ((nI : ℝ) / 2) ((a : ℝ) - (nI : ℝ) / 2) : ℂ)
  have hv1 : toyHamiltonian nI 1 ω lam 0 *ᵥ Pi.single (a.succ, (0 : Fin 2)) (1 : ℂ) =
      E₀ • Pi.single (a.succ, (0 : Fin 2)) (1 : ℂ) +
        (lam * g) • Pi.single (a.castSucc, (1 : Fin 2)) (1 : ℂ) := by
    ext ⟨x, y⟩
    rw [mulVec_single_one_apply, toyHamiltonian_apply]
    have h2 : ¬((x : ℕ) = (a.succ : ℕ) + 1 ∧ ((0 : Fin 2) : ℕ) = (y : ℕ) + 1) := by
      intro h; omega
    simp only [h2, ↓reduceIte, Complex.ofReal_zero, mul_zero, zero_mul, add_zero, ite_self,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq]
    have hcond : ((a.succ : ℕ) = (x : ℕ) + 1 ∧ (y : ℕ) = ((0 : Fin 2) : ℕ) + 1) ↔
        (x = a.castSucc ∧ y = (1 : Fin 2)) := by
      constructor
      · rintro ⟨hx, hy⟩
        exact ⟨Fin.ext (by simp at hx ⊢; omega), Fin.ext (by simp at hy ⊢; omega)⟩
      · rintro ⟨rfl, rfl⟩; simp
    rw [if_congr hcond rfl rfl]
    split_ifs with hA hB hB
    · rcases hA with ⟨rfl, rfl⟩; exact absurd hB.2 (by decide)
    · rcases hA with ⟨rfl, rfl⟩
      simp only [E₀, spinM, Fin.val_succ, Fin.val_zero, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      push_cast; ring
    · rcases hB with ⟨rfl, rfl⟩
      have hstep : spinM nI a.succ = ((a : ℝ) - (nI : ℝ) / 2) + 1 := by
        simp only [spinM, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
      rw [hstep, gammaMinus_add_one, Nat.cast_one, gammaPlus_half_neg_half]
      simp only [g]; push_cast; ring
    · ring
  have hv2 : toyHamiltonian nI 1 ω lam 0 *ᵥ Pi.single (a.castSucc, (1 : Fin 2)) (1 : ℂ) =
      E₀ • Pi.single (a.castSucc, (1 : Fin 2)) (1 : ℂ) +
        (lam * g) • Pi.single (a.succ, (0 : Fin 2)) (1 : ℂ) := by
    ext ⟨x, y⟩
    rw [mulVec_single_one_apply, toyHamiltonian_apply]
    have h3 : ¬((a.castSucc : ℕ) = (x : ℕ) + 1 ∧ (y : ℕ) = ((1 : Fin 2) : ℕ) + 1) := by
      intro h; have := y.isLt; simp only [Fin.val_one] at h; omega
    simp only [h3, ↓reduceIte, Complex.ofReal_zero, mul_zero, zero_mul, add_zero, ite_self,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq]
    have hcond : ((x : ℕ) = (a.castSucc : ℕ) + 1 ∧ ((1 : Fin 2) : ℕ) = (y : ℕ) + 1) ↔
        (x = a.succ ∧ y = (0 : Fin 2)) := by
      constructor
      · rintro ⟨hx, hy⟩
        exact ⟨Fin.ext (by simp at hx ⊢; omega), Fin.ext (by simp at hy ⊢; omega)⟩
      · rintro ⟨rfl, rfl⟩; simp
    rw [if_congr hcond rfl rfl]
    split_ifs with hA hB hB
    · rcases hA with ⟨rfl, rfl⟩; exact absurd hB.2 (by decide)
    · rcases hA with ⟨rfl, rfl⟩
      simp only [E₀, spinM, Fin.val_castSucc, Fin.val_one, Nat.cast_one]; push_cast; ring
    · rcases hB with ⟨rfl, rfl⟩
      rw [Nat.cast_one, gammaMinus_half_pos_half]
      simp only [g, spinM, Fin.val_castSucc]; push_cast; ring
    · ring
  have hs2 : s ^ 2 = 1 := by cases sgn <;> simp [s]
  rw [toyDeltaZeroPairVec, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hv1, hv2]
  ext p
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  set u : ℂ := Pi.single (M := fun _ ↦ ℂ) (a.succ, (0 : Fin 2)) (1 : ℂ) p
  set v : ℂ := Pi.single (M := fun _ ↦ ℂ) (a.castSucc, (1 : Fin 2)) (1 : ℂ) p
  calc
    (Real.sqrt 2 : ℂ)⁻¹ * ((E₀ * u + lam * g * v) + s * (E₀ * v + lam * g * u))
        = (E₀ + s * lam * g) * ((Real.sqrt 2 : ℂ)⁻¹ * (u + s * v)) -
            ((Real.sqrt 2 : ℂ)⁻¹ * lam * g * v) * (s ^ 2 - 1) := by ring
    _ = (E₀ + s * lam * g) * ((Real.sqrt 2 : ℂ)⁻¹ * (u + s * v)) := by rw [hs2]; ring

end DeltaZeroIntegrability

end Papers.arxiv_2212_14804
