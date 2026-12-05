module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Rogerson, Frank Pollmann, Ananda Roy,
   "Entanglement entropy and negativity in the Ising model with defects", arXiv:2204.03601 (v1),
   https://arxiv.org/abs/2204.03601, DOI: https://doi.org/10.1007/JHEP06(2022)165. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Papers.arxiv_2204_03601.MajoranaZeroModes
public import Papers.arxiv_2204_03601.SpinChain

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex Dirac Zero Mode and Exact Two-Fold Parity Degeneracy

This module formalizes the normalized complex Dirac zero mode built from the localized and
delocalized Majorana zero modes, its nilpotency and canonical anticommutation relations, and the
exact two-fold $\mathbb{Z}_2$ parity degeneracy of the duality-defect Ising chain from Section 2
(`sec:defects`) of Rogerson, Pollmann, and Roy, *Entanglement entropy and negativity in the Ising
model with defects* (`arXiv:2204.03601v1`).

## Main declarations

- Normalization and complex Dirac zero mode:
  `Papers.arxiv_2204_03601.delocalizedZeroModeNormSq`, `zero_lt_delocalizedZeroModeNormSq`,
  `Papers.arxiv_2204_03601.diracZeroMode`, `diracZeroMode_mul_self`,
  `diracZeroMode_conjTranspose_mul_self`, `diracZeroMode_mul_conjTranspose`, and
  `diracZeroMode_car`.
- Symmetry, parity eigenspace isomorphism, and $L = 2$ non-degenerate witness:
  `commute_diracZeroMode_dualityDefectHamiltonian`, `diracZeroMode_anticomm_parityOp`,
  `Papers.arxiv_2204_03601.dualityDefectEvenParitySubspace`,
  `Papers.arxiv_2204_03601.dualityDefectOddParitySubspace`,
  `Papers.arxiv_2204_03601.dualityDefect_parity_eigenspace_equiv`, and
  `exists_dualityDefect_zeroMode_witness`.

## Source correspondence

- Section 2, Eqs. (2.7)–(2.8) and Figure 2 (`sec:defects`): `delocalizedZeroModeNormSq`,
  `diracZeroMode`, `diracZeroMode_mul_self`, `diracZeroMode_conjTranspose_mul_self`,
  `diracZeroMode_mul_conjTranspose`, `diracZeroMode_car`,
  `commute_diracZeroMode_dualityDefectHamiltonian`, `diracZeroMode_anticomm_parityOp`,
  `dualityDefectEvenParitySubspace`, `dualityDefectOddParitySubspace`,
  `dualityDefect_parity_eigenspace_equiv`, and `exists_dualityDefect_zeroMode_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2204_03601

private lemma anticomm_smul_add_dirac {L : ℕ} (b : ℂ)
    (x y z : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ)
    (hx : x * z + z * x = 0) (hy : y * z + z * y = 0) :
    (b • x + y) * z + z * (b • x + y) = 0 := by
  calc (b • x + y) * z + z * (b • x + y)
      = b • (x * z + z * x) + (y * z + z * y) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add]; abel
    _ = 0 := by rw [hx, hy, smul_zero, add_zero]

/-! ### Section 6: Complex Dirac Zero Mode and Exact Two-Fold Parity Degeneracy -/

section DiracZeroModeAndDegeneracy

/-- Euclidean norm squared $(j + 1) b^2 + (L - (j + 1))$ of the delocalized Majorana zero mode
coefficients for real defect strength $b \in \mathbb{R}$. -/
def delocalizedZeroModeNormSq (L : ℕ) (j : Fin (L - 1)) (b : ℝ) : ℝ :=
  (j.1 + 1 : ℝ) * b ^ 2 + (L - (j.1 + 1) : ℝ)

/-- Definitional expansion of `delocalizedZeroModeNormSq`. -/
lemma delocalizedZeroModeNormSq_def (L : ℕ) (j : Fin (L - 1)) (b : ℝ) :
    delocalizedZeroModeNormSq L j b = (j.1 + 1 : ℝ) * b ^ 2 + (L - (j.1 + 1) : ℝ) := rfl

/-- Strict positivity of `delocalizedZeroModeNormSq L j b` for every $L$, $j$, and
$b \in \mathbb{R}$. -/
lemma zero_lt_delocalizedZeroModeNormSq (L : ℕ) (j : Fin (L - 1)) (b : ℝ) :
    0 < delocalizedZeroModeNormSq L j b := by
  rw [delocalizedZeroModeNormSq_def]
  have hj : j.1 < L - 1 := j.isLt
  have h1 : (0 : ℝ) ≤ (j.1 + 1 : ℝ) * b ^ 2 := by positivity
  have h2 : (1 : ℝ) ≤ (L : ℝ) - ((j.1 : ℝ) + 1) := by
    have hL : (j.1 + 2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : j.1 + 2 ≤ L)
    linarith
  linarith

/-- Normalized complex Dirac zero mode
$d = \frac{1}{2}\bigl(\gamma_{2j+1} + i \Lambda(b) / \|\Lambda(b)\|\bigr)$
combining the localized and delocalized Majorana zero modes. -/
def diracZeroMode (L : ℕ) (j : Fin (L - 1)) (b : ℝ) :
    Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ :=
  (1 / 2 : ℂ) • (localizedZeroMode L j +
    (Complex.I / (Real.sqrt (delocalizedZeroModeNormSq L j b) : ℂ)) • delocalizedZeroMode L j b)

/-- Definitional expansion of `diracZeroMode`. -/
lemma diracZeroMode_def (L : ℕ) (j : Fin (L - 1)) (b : ℝ) :
    diracZeroMode L j b =
      (1 / 2 : ℂ) • (localizedZeroMode L j +
        (Complex.I / (Real.sqrt (delocalizedZeroModeNormSq L j b) : ℂ)) •
          delocalizedZeroMode L j b) := rfl

private lemma delocalizedZeroMode_mul_self_real (L : ℕ) (j : Fin (L - 1)) (b : ℝ) :
    delocalizedZeroMode L j b * delocalizedZeroMode L j b =
      (delocalizedZeroModeNormSq L j b : ℂ) • 1 := by
  rw [delocalizedZeroMode_mul_self, delocalizedZeroModeNormSq_def]
  congr 1
  push_cast
  ring

private lemma diracZeroMode_conjTranspose_eq (L : ℕ) (j : Fin (L - 1)) (b : ℝ) :
    (diracZeroMode L j b)ᴴ =
      (1 / 2 : ℂ) • (localizedZeroMode L j +
        (-(Complex.I / (Real.sqrt (delocalizedZeroModeNormSq L j b) : ℂ))) •
          delocalizedZeroMode L j b) := by
  rw [diracZeroMode_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, (localizedZeroMode_isHermitian L j).eq,
    (delocalizedZeroMode_isHermitian L j b).eq]
  have h12 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  have hIc :
      star (Complex.I / (Real.sqrt (delocalizedZeroModeNormSq L j b) : ℂ)) =
        -(Complex.I / (Real.sqrt (delocalizedZeroModeNormSq L j b) : ℂ)) := by
    simp [div_eq_mul_inv, neg_mul]
  rw [h12, hIc]

private lemma dirac_pair_mul (L : ℕ) (j : Fin (L - 1)) (b : ℝ) (c₁ c₂ : ℂ) :
    ((1 / 2 : ℂ) • (localizedZeroMode L j + c₁ • delocalizedZeroMode L j b)) *
        ((1 / 2 : ℂ) • (localizedZeroMode L j + c₂ • delocalizedZeroMode L j b)) =
      (1 / 4 : ℂ) • (1 + (c₂ - c₁) • (localizedZeroMode L j * delocalizedZeroMode L j b) +
        (c₁ * c₂ * (delocalizedZeroModeNormSq L j b : ℂ)) • 1) := by
  set γ := localizedZeroMode L j; set Λ := delocalizedZeroMode L j b
  have hΛγ : Λ * γ = -(γ * Λ) :=
    eq_neg_of_add_eq_zero_right (localizedZeroMode_anticomm_delocalizedZeroMode L j b)
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    show (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 by norm_num]
  congr 1
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  rw [localizedZeroMode_mul_self, hΛγ, smul_neg, delocalizedZeroMode_mul_self_real, smul_smul,
    sub_smul, smul_add, smul_smul, ← mul_assoc c₂ c₁, mul_comm c₂ c₁]; abel

private lemma dirac_norm_inv_sq (L : ℕ) (j : Fin (L - 1)) (b : ℝ) :
    (Complex.I / (Real.sqrt (delocalizedZeroModeNormSq L j b) : ℂ)) *
      (Complex.I / (Real.sqrt (delocalizedZeroModeNormSq L j b) : ℂ)) *
      (delocalizedZeroModeNormSq L j b : ℂ) = -1 := by
  set s : ℂ := (Real.sqrt (delocalizedZeroModeNormSq L j b) : ℂ)
  have hs_ne : s ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (zero_lt_delocalizedZeroModeNormSq L j b))
  have hs_sq : s * s = (delocalizedZeroModeNormSq L j b : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (zero_lt_delocalizedZeroModeNormSq L j b).le]
  calc (Complex.I / s) * (Complex.I / s) * (delocalizedZeroModeNormSq L j b : ℂ)
      = (Complex.I * Complex.I) * ((delocalizedZeroModeNormSq L j b : ℂ) / (s * s)) := by ring
    _ = -1 := by
      rw [Complex.I_mul_I, hs_sq, div_self (by rw [← hs_sq]; exact mul_ne_zero hs_ne hs_ne)]; ring

/-- Nilpotency of the complex Dirac zero mode: $d^2 = 0$. -/
theorem diracZeroMode_mul_self (L : ℕ) (j : Fin (L - 1)) (b : ℝ) :
    diracZeroMode L j b * diracZeroMode L j b = 0 := by
  rw [diracZeroMode_def, dirac_pair_mul, sub_self, zero_smul, add_zero, dirac_norm_inv_sq,
    neg_one_smul, add_neg_cancel, smul_zero]

/-- Number-operator identity
$d^\dagger d = \frac{1}{2}(I + i \gamma_{2j+1} \Lambda(b) / \|\Lambda(b)\|)$
for the complex Dirac zero mode. -/
theorem diracZeroMode_conjTranspose_mul_self (L : ℕ) (j : Fin (L - 1)) (b : ℝ) :
    (diracZeroMode L j b)ᴴ * diracZeroMode L j b =
      (1 / 2 : ℂ) • (1 + (Complex.I / (Real.sqrt (delocalizedZeroModeNormSq L j b) : ℂ)) •
        (localizedZeroMode L j * delocalizedZeroMode L j b)) := by
  set c : ℂ := Complex.I / (Real.sqrt (delocalizedZeroModeNormSq L j b) : ℂ)
  have hcoeff : (-c) * c * (delocalizedZeroModeNormSq L j b : ℂ) = 1 := by
    rw [neg_mul, neg_mul, dirac_norm_inv_sq, neg_neg]
  rw [diracZeroMode_conjTranspose_eq, diracZeroMode_def, dirac_pair_mul, hcoeff, one_smul,
    sub_neg_eq_add, show c + c = 2 * c by ring, ← smul_smul, add_right_comm, ← two_smul ℂ,
    ← smul_add, smul_smul, show (1 / 4 : ℂ) * 2 = 1 / 2 by norm_num]

/-- Complementary CAR product identity
$d d^\dagger = \frac{1}{2}(I - i \gamma_{2j+1} \Lambda(b) / \|\Lambda(b)\|)$
for the complex Dirac zero mode. -/
theorem diracZeroMode_mul_conjTranspose (L : ℕ) (j : Fin (L - 1)) (b : ℝ) :
    diracZeroMode L j b * (diracZeroMode L j b)ᴴ =
      (1 / 2 : ℂ) • (1 - (Complex.I / (Real.sqrt (delocalizedZeroModeNormSq L j b) : ℂ)) •
        (localizedZeroMode L j * delocalizedZeroMode L j b)) := by
  set c : ℂ := Complex.I / (Real.sqrt (delocalizedZeroModeNormSq L j b) : ℂ)
  have hcoeff : c * (-c) * (delocalizedZeroModeNormSq L j b : ℂ) = 1 := by
    rw [mul_neg, neg_mul, dirac_norm_inv_sq, neg_neg]
  rw [diracZeroMode_conjTranspose_eq, diracZeroMode_def, dirac_pair_mul, hcoeff, one_smul,
    show -c - c = -(2 * c) by ring, neg_smul, ← smul_smul, add_right_comm, ← two_smul ℂ,
    ← sub_eq_add_neg, ← smul_sub, smul_smul, show (1 / 4 : ℂ) * 2 = 1 / 2 by norm_num]

/-- Canonical anticommutation relation $\{d, d^\dagger\} = I$ for the complex Dirac zero mode. -/
theorem diracZeroMode_car (L : ℕ) (j : Fin (L - 1)) (b : ℝ) :
    diracZeroMode L j b * (diracZeroMode L j b)ᴴ +
      (diracZeroMode L j b)ᴴ * diracZeroMode L j b = 1 := by
  rw [diracZeroMode_mul_conjTranspose, diracZeroMode_conjTranspose_mul_self, ← smul_add,
    sub_add_add_cancel, ← two_smul ℂ, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]

/-- The complex Dirac zero mode commutes with `dualityDefectHamiltonian L j b` for every
$b \in \mathbb{R}$. -/
theorem commute_diracZeroMode_dualityDefectHamiltonian (L : ℕ) (j : Fin (L - 1)) (b : ℝ) :
    Commute (diracZeroMode L j b) (dualityDefectHamiltonian L j b) := by
  rw [diracZeroMode_def]
  exact ((commute_localizedZeroMode_dualityDefectHamiltonian L j b).add_left
    ((commute_delocalizedZeroMode_dualityDefectHamiltonian L j b).smul_left _)).smul_left _

/-- The complex Dirac zero mode anticommutes with the $\mathbb{Z}_2$ parity operator:
$\{d, P\} = 0$. -/
theorem diracZeroMode_anticomm_parityOp (L : ℕ) (j : Fin (L - 1)) (b : ℝ) :
    diracZeroMode L j b * parityOp L + parityOp L * diracZeroMode L j b = 0 := by
  rw [← jwParityCharge_eq_parityOp, diracZeroMode_def, Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
  have h0 : (localizedZeroMode L j + (Complex.I /
        (Real.sqrt (delocalizedZeroModeNormSq L j b) : ℂ)) • delocalizedZeroMode L j b) *
      jwParityCharge L + jwParityCharge L * (localizedZeroMode L j + (Complex.I /
        (Real.sqrt (delocalizedZeroModeNormSq L j b) : ℂ)) • delocalizedZeroMode L j b) = 0 := by
    rw [add_comm (localizedZeroMode L j)]
    exact anticomm_smul_add_dirac _ _ _ _ (delocalizedZeroMode_anticomm_jwParityCharge L j b)
      (localizedZeroMode_anticomm_jwParityCharge L j)
  rw [h0, smul_zero]

/-- Even-parity ($P v = v$) $E$-eigenspace of `dualityDefectHamiltonian L j b`. -/
def dualityDefectEvenParitySubspace (L : ℕ) (j : Fin (L - 1)) (b E : ℂ) :
    Submodule ℂ ((Fin L → Fin 2) → ℂ) where
  carrier := {v | dualityDefectHamiltonian L j b *ᵥ v = E • v ∧ parityOp L *ᵥ v = v}
  zero_mem' := by simp
  add_mem' {u v} hu hv :=
    ⟨by rw [Matrix.mulVec_add, hu.1, hv.1, smul_add], by rw [Matrix.mulVec_add, hu.2, hv.2]⟩
  smul_mem' c {v} hv :=
    ⟨by rw [Matrix.mulVec_smul, hv.1, smul_comm], by rw [Matrix.mulVec_smul, hv.2]⟩

/-- Definitional characterization of `dualityDefectEvenParitySubspace`. -/
lemma dualityDefectEvenParitySubspace_def (L : ℕ) (j : Fin (L - 1)) (b E : ℂ) :
    (dualityDefectEvenParitySubspace L j b E : Set ((Fin L → Fin 2) → ℂ)) =
      {v | dualityDefectHamiltonian L j b *ᵥ v = E • v ∧ parityOp L *ᵥ v = v} := rfl

/-- Odd-parity ($P v = -v$) $E$-eigenspace of `dualityDefectHamiltonian L j b`. -/
def dualityDefectOddParitySubspace (L : ℕ) (j : Fin (L - 1)) (b E : ℂ) :
    Submodule ℂ ((Fin L → Fin 2) → ℂ) where
  carrier := {v | dualityDefectHamiltonian L j b *ᵥ v = E • v ∧ parityOp L *ᵥ v = -v}
  zero_mem' := by simp
  add_mem' {u v} hu hv := ⟨by rw [Matrix.mulVec_add, hu.1, hv.1, smul_add],
    by rw [Matrix.mulVec_add, hu.2, hv.2, neg_add]⟩
  smul_mem' c {v} hv :=
    ⟨by rw [Matrix.mulVec_smul, hv.1, smul_comm], by rw [Matrix.mulVec_smul, hv.2, smul_neg]⟩

/-- Definitional characterization of `dualityDefectOddParitySubspace`. -/
lemma dualityDefectOddParitySubspace_def (L : ℕ) (j : Fin (L - 1)) (b E : ℂ) :
    (dualityDefectOddParitySubspace L j b E : Set ((Fin L → Fin 2) → ℂ)) =
      {v | dualityDefectHamiltonian L j b *ᵥ v = E • v ∧ parityOp L *ᵥ v = -v} := rfl

private lemma localizedZeroMode_mul_parityOp (L : ℕ) (j : Fin (L - 1)) :
    parityOp L * localizedZeroMode L j = -(localizedZeroMode L j * parityOp L) := by
  have h := localizedZeroMode_anticomm_jwParityCharge L j
  rw [jwParityCharge_eq_parityOp] at h; exact eq_neg_of_add_eq_zero_right h

/-- Explicit $\mathbb{C}$-linear isomorphism between the $+1$ and $-1$ parity eigenspaces of
`dualityDefectHamiltonian L j b` at any energy $E \in \mathbb{C}$ and defect strength
$b \in \mathbb{C}$, implemented by left multiplication by `localizedZeroMode L j`. -/
def dualityDefect_parity_eigenspace_equiv (L : ℕ) (j : Fin (L - 1)) (b E : ℂ) :
    ↥(dualityDefectEvenParitySubspace L j b E) ≃ₗ[ℂ]
      ↥(dualityDefectOddParitySubspace L j b E) where
  toFun v := ⟨localizedZeroMode L j *ᵥ v.1, by
    refine ⟨?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, ← (commute_localizedZeroMode_dualityDefectHamiltonian L j b).eq,
        ← Matrix.mulVec_mulVec, v.2.1, Matrix.mulVec_smul]
    · rw [Matrix.mulVec_mulVec, localizedZeroMode_mul_parityOp, Matrix.neg_mulVec,
        ← Matrix.mulVec_mulVec, v.2.2]⟩
  map_add' u v := Subtype.ext (Matrix.mulVec_add _ u.1 v.1)
  map_smul' c v := Subtype.ext (Matrix.mulVec_smul _ c v.1)
  invFun w := ⟨localizedZeroMode L j *ᵥ w.1, by
    refine ⟨?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, ← (commute_localizedZeroMode_dualityDefectHamiltonian L j b).eq,
        ← Matrix.mulVec_mulVec, w.2.1, Matrix.mulVec_smul]
    · rw [Matrix.mulVec_mulVec, localizedZeroMode_mul_parityOp, Matrix.neg_mulVec,
        ← Matrix.mulVec_mulVec, w.2.2, Matrix.mulVec_neg, neg_neg]⟩
  left_inv v := Subtype.ext (by
    change localizedZeroMode L j *ᵥ (localizedZeroMode L j *ᵥ v.1) = v.1
    rw [Matrix.mulVec_mulVec, localizedZeroMode_mul_self, Matrix.one_mulVec])
  right_inv w := Subtype.ext (by
    change localizedZeroMode L j *ᵥ (localizedZeroMode L j *ᵥ w.1) = w.1
    rw [Matrix.mulVec_mulVec, localizedZeroMode_mul_self, Matrix.one_mulVec])

/-- Forward action of `dualityDefect_parity_eigenspace_equiv`. -/
@[simp] lemma dualityDefect_parity_eigenspace_equiv_apply
    (L : ℕ) (j : Fin (L - 1)) (b E : ℂ) (v : ↥(dualityDefectEvenParitySubspace L j b E)) :
    (dualityDefect_parity_eigenspace_equiv L j b E v).1 = localizedZeroMode L j *ᵥ v.1 := rfl

/-- Inverse action of `dualityDefect_parity_eigenspace_equiv`. -/
@[simp] lemma dualityDefect_parity_eigenspace_equiv_symm_apply
    (L : ℕ) (j : Fin (L - 1)) (b E : ℂ) (w : ↥(dualityDefectOddParitySubspace L j b E)) :
    ((dualityDefect_parity_eigenspace_equiv L j b E).symm w).1 =
      localizedZeroMode L j *ᵥ w.1 := rfl

private lemma diracZeroMode_conjTranspose_mul_self_zero (L : ℕ) (j : Fin (L - 1)) (b : ℝ) :
    (diracZeroMode L j b)ᴴ * (diracZeroMode L j b)ᴴ = 0 := by
  rw [← Matrix.conjTranspose_mul, diracZeroMode_mul_self, Matrix.conjTranspose_zero]

private lemma commute_diracZeroMode_conjTranspose_dualityDefectHamiltonian
    (L : ℕ) (j : Fin (L - 1)) (b : ℝ) :
    Commute (diracZeroMode L j b)ᴴ (dualityDefectHamiltonian L j b) := by
  have h := congrArg Matrix.conjTranspose (commute_diracZeroMode_dualityDefectHamiltonian L j b).eq
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (isHermitian_dualityDefectHamiltonian L j b).eq] at h
  exact h.symm

private lemma diracZeroMode_conjTranspose_anticomm_parityOp
    (L : ℕ) (j : Fin (L - 1)) (b : ℝ) :
    (diracZeroMode L j b)ᴴ * parityOp L + parityOp L * (diracZeroMode L j b)ᴴ = 0 := by
  have h := congrArg Matrix.conjTranspose (diracZeroMode_anticomm_parityOp L j b)
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (parityOp_isHermitian L).eq, Matrix.conjTranspose_zero, add_comm] at h
  exact h

private lemma sum_fin2_pi (f : (Fin 2 → Fin 2) → ℂ) :
    (∑ σ : Fin 2 → Fin 2, f σ) =
      f ![0, 0] + f ![0, 1] + (f ![1, 0] + f ![1, 1]) := by
  let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun s ↦ (s 0, s 1)
      left_inv := fun ⟨_a, _b⟩ ↦ rfl
      right_inv := fun s ↦ by ext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e _ _ fun _p ↦ rfl, Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two]; rfl

/-- Explicit non-degenerate $L = 2$ witness at nonzero duality-defect coupling $b = 3/4$: exhibits
nonzero $+1$-parity and $-1$-parity eigenstates at energy $E = -5/4$ toggled by the complex Dirac
zero-mode creation and annihilation operators. -/
theorem exists_dualityDefect_zeroMode_witness :
    let j : Fin (2 - 1) := ⟨0, by decide⟩
    ∃ vEven vOdd : (Fin 2 → Fin 2) → ℂ,
      vEven ≠ 0 ∧ vOdd ≠ 0 ∧
      dualityDefectHamiltonian 2 j (3 / 4 : ℝ) *ᵥ vEven = (-5 / 4 : ℂ) • vEven ∧
      parityOp 2 *ᵥ vEven = vEven ∧
      dualityDefectHamiltonian 2 j (3 / 4 : ℝ) *ᵥ vOdd = (-5 / 4 : ℂ) • vOdd ∧
      parityOp 2 *ᵥ vOdd = -vOdd ∧
      diracZeroMode 2 j (3 / 4) *ᵥ vEven = 0 ∧
      (diracZeroMode 2 j (3 / 4))ᴴ *ᵥ vEven = vOdd ∧
      diracZeroMode 2 j (3 / 4) *ᵥ vOdd = vEven ∧
      (diracZeroMode 2 j (3 / 4))ᴴ *ᵥ vOdd = 0 := by
  intro j
  let s00 : Fin 2 → Fin 2 := ![0, 0]
  let s11 : Fin 2 → Fin 2 := ![1, 1]
  let vEven : (Fin 2 → Fin 2) → ℂ := fun σ ↦
    if σ = s00 then 3 else if σ = s11 then Complex.I else 0
  let vOdd : (Fin 2 → Fin 2) → ℂ := (diracZeroMode 2 j (3 / 4))ᴴ *ᵥ vEven
  have hvEven_ne : vEven ≠ 0 := fun h ↦ by have h0 := congrFun h s00; simp [vEven] at h0
  have hvEven_H : dualityDefectHamiltonian 2 j (3 / 4 : ℝ) *ᵥ vEven = (-5 / 4 : ℂ) • vEven := by
    ext a
    obtain ⟨a0, a1, rfl⟩ : ∃ a0 a1 : Fin 2, a = ![a0, a1] :=
      ⟨a 0, a 1, by ext i; fin_cases i <;> rfl⟩
    rw [dualityDefectHamiltonian_def,
      show (Finset.univ.erase j : Finset (Fin 1)) = ∅ from by ext i; fin_cases i; simp [j],
      Finset.sum_empty, neg_zero, zero_sub,
      show Finset.univ.erase (bondRight j) = {⟨0, by decide⟩} from by
        ext i; fin_cases i <;> simp [j],
      Finset.sum_singleton]
    have hmul : sigmaX 2 (bondLeft j) * sigmaY 2 (bondRight j) =
        tensorSite ![pauliX, pauliY] := by
      rw [sigmaX_def, sigmaY_def, siteOp_def, siteOp_def, tensorSite_mul]
      congr 1; funext k; fin_cases k <;> simp [j]
    have hZ0 : sigmaZ 2 ⟨0, by decide⟩ =
        tensorSite
          ![pauliZ, (1 : Matrix (Fin 2) (Fin 2) ℂ)] := by
      rw [sigmaZ_def, siteOp_def]
      congr 1; funext k; fin_cases k <;> simp
    rw [hmul, hZ0]
    simp only [Matrix.mulVec, dotProduct, sum_fin2_pi, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, tensorSite_apply,
      Fin.prod_univ_two, pauliX_def, pauliY_def,
      pauliZ_def]
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    fin_cases a0 <;> fin_cases a1 <;> simp [vEven, s00, s11] <;> ring_nf
    norm_num [Complex.I_sq, hI3]
  have hvEven_P : parityOp 2 *ᵥ vEven = vEven := by
    ext a
    obtain ⟨a0, a1, rfl⟩ : ∃ a0 a1 : Fin 2, a = ![a0, a1] :=
      ⟨a 0, a 1, by ext i; fin_cases i <;> rfl⟩
    simp only [parityOp_def, Matrix.mulVec, dotProduct, tensorSite_apply,
      pauliZ_def, sum_fin2_pi, Fin.prod_univ_two]
    fin_cases a0 <;> fin_cases a1 <;> simp [vEven, s00, s11]
  have hsqrt : Real.sqrt (delocalizedZeroModeNormSq 2 j (3 / 4)) = 5 / 4 := by
    rw [show delocalizedZeroModeNormSq 2 j (3 / 4) = (5 / 4 : ℝ) ^ 2 from by
      rw [delocalizedZeroModeNormSq_def]; simp [j]; norm_num, Real.sqrt_sq (by norm_num)]
  have hvEven_d : diracZeroMode 2 j (3 / 4) *ᵥ vEven = 0 := by
    ext a
    obtain ⟨a0, a1, rfl⟩ : ∃ a0 a1 : Fin 2, a = ![a0, a1] :=
      ⟨a 0, a 1, by ext i; fin_cases i <;> rfl⟩
    rw [diracZeroMode_def, hsqrt, localizedZeroMode_def, delocalizedZeroMode_def,
      show (Finset.univ.filter (fun k : Fin 2 ↦ k.1 ≤ j.1)) = {⟨0, by decide⟩} from by
        ext k; fin_cases k <;> simp [j],
      show (Finset.univ.filter (fun k : Fin 2 ↦ j.1 < k.1)) = {⟨1, by decide⟩} from by
        ext k; fin_cases k <;> simp [j],
      Finset.sum_singleton, Finset.sum_singleton]
    have hg0 : jwGammaOdd 2 ⟨0, by decide⟩ =
        tensorSite
          ![pauliX, (1 : Matrix (Fin 2) (Fin 2) ℂ)] := by
      rw [jwGammaOdd_def, jwGamma_def, majoranaMatrix_def]
      congr 1; funext k; fin_cases k <;> simp [majoranaSiteFactor_def]
    have hg2 : jwGammaOdd 2 (bondRight j) =
        tensorSite ![pauliZ, pauliX] := by
      rw [jwGammaOdd_def, jwGamma_def, majoranaMatrix_def]
      congr 1; funext k; fin_cases k <;> simp [j, majoranaSiteFactor_def]
    have hg3 : jwGammaEven 2 ⟨1, by decide⟩ =
        tensorSite ![pauliZ, pauliY] := by
      rw [jwGammaEven_def, jwGamma_def, majoranaMatrix_def]
      congr 1; funext k; fin_cases k <;> simp [majoranaSiteFactor_def]
    rw [hg0, hg2, hg3]
    simp only [Matrix.mulVec, dotProduct, sum_fin2_pi, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul, Pi.zero_apply, tensorSite_apply, Fin.prod_univ_two,
      pauliX_def, pauliY_def, pauliZ_def]
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    fin_cases a0 <;> fin_cases a1 <;> simp [vEven, s00, s11] <;>
      ring_nf <;> simp [Complex.I_sq, hI3]
  have hvOdd_d : diracZeroMode 2 j (3 / 4) *ᵥ vOdd = vEven := by
    have hcar := congrArg (· *ᵥ vEven) (diracZeroMode_car 2 j (3 / 4))
    rw [Matrix.add_mulVec, show (diracZeroMode 2 j (3 / 4) * (diracZeroMode 2 j (3 / 4))ᴴ) *ᵥ
        vEven = diracZeroMode 2 j (3 / 4) *ᵥ vOdd from by rw [Matrix.mulVec_mulVec],
      show ((diracZeroMode 2 j (3 / 4))ᴴ * diracZeroMode 2 j (3 / 4)) *ᵥ vEven =
        (diracZeroMode 2 j (3 / 4))ᴴ *ᵥ (diracZeroMode 2 j (3 / 4) *ᵥ vEven) from by
        rw [Matrix.mulVec_mulVec],
      hvEven_d, Matrix.mulVec_zero, add_zero, Matrix.one_mulVec] at hcar
    exact hcar
  have hvOdd_ne : vOdd ≠ 0 :=
    fun h ↦ by rw [h, Matrix.mulVec_zero] at hvOdd_d; exact hvEven_ne hvOdd_d.symm
  have hvOdd_H : dualityDefectHamiltonian 2 j (3 / 4 : ℝ) *ᵥ vOdd = (-5 / 4 : ℂ) • vOdd := by
    rw [Matrix.mulVec_mulVec,
      ← (commute_diracZeroMode_conjTranspose_dualityDefectHamiltonian 2 j (3 / 4)).eq,
      ← Matrix.mulVec_mulVec, hvEven_H, Matrix.mulVec_smul]
  have hvOdd_P : parityOp 2 *ᵥ vOdd = -vOdd := by
    have hp := congrArg (· *ᵥ vEven)
      (diracZeroMode_conjTranspose_anticomm_parityOp 2 j (3 / 4))
    rw [Matrix.add_mulVec, show ((diracZeroMode 2 j (3 / 4))ᴴ * parityOp 2) *ᵥ vEven =
        (diracZeroMode 2 j (3 / 4))ᴴ *ᵥ (parityOp 2 *ᵥ vEven) from by rw [Matrix.mulVec_mulVec],
      show (parityOp 2 * (diracZeroMode 2 j (3 / 4))ᴴ) *ᵥ vEven = parityOp 2 *ᵥ vOdd from by
        rw [Matrix.mulVec_mulVec],
      hvEven_P, Matrix.zero_mulVec] at hp
    exact eq_neg_of_add_eq_zero_right hp
  have hvOdd_dag : (diracZeroMode 2 j (3 / 4))ᴴ *ᵥ vOdd = 0 := by
    rw [Matrix.mulVec_mulVec, diracZeroMode_conjTranspose_mul_self_zero, Matrix.zero_mulVec]
  exact ⟨vEven, vOdd, hvEven_ne, hvOdd_ne, hvEven_H, hvEven_P, hvOdd_H, hvOdd_P,
    hvEven_d, rfl, hvOdd_d, hvOdd_dag⟩

end DiracZeroModeAndDegeneracy

end Papers.arxiv_2204_03601

end

end
