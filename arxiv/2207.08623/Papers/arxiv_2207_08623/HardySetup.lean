module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Lal Bera, Manabendra Nath Bera,
   "Quantum Bayes' Rule Affirms Consistency in Measurement Inferences in Quantum Mechanics",
   arXiv:2207.08623 (v1), https://arxiv.org/abs/2207.08623. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08623.CausalRelations

/-!
# Hardy's Nonlocal Setup: Basis Expansion and Commuting Local Evolutions (`arXiv:2207.08623v1`)

This module formalizes the state preparation, orthonormal basis transformation, local unitaries,
and commuting evolution sequences of Section 5 (lines 333–356) of Mohit Lal Bera and Manabendra
Nath Bera, *Quantum Bayes' Rule Affirms Consistency in Measurement Inferences in Quantum Mechanics*
(`arXiv:2207.08623v1`), proved under standard Lean axioms:

1. Entangled two-qubit state $|\psi_{MN}\rangle$ (`hardyStateMN`), orthonormal basis vectors
   $|0_X\rangle, |1_X\rangle$ (`hardyKet0`, `hardyKet1`, `hardyKet0_hardyKet1_orthonormal`), and
   the repaired basis expansion $|\alpha|\,|0_M\rangle|0_N\rangle -
   |\beta|\,|1_M\rangle|1_N\rangle = -|\psi_{MN}\rangle$ (`hardy_repaired_basis_expansion`).
2. Local single-qubit unitaries $U_M, U_N$ (`hardyLocalU`, `hardyLocalU_unitary`) and commuting
   evolution sequences to $|\psi_{RN}\rangle$, $|\psi_{MS}\rangle$, and $|\psi_{RS}\rangle$
   (`hardyStateRN`, `hardyStateMS`, `hardyStateRS`, `hardy_commuting_evolutions`,
   `hardyStateRN_eq`, `hardyStateMS_eq`, `hardyStateRS_eq`).

## Main declarations

* `Papers.arxiv_2207_08623.hardyCoeffA`, `Papers.arxiv_2207_08623.hardyCoeffB`,
  `Papers.arxiv_2207_08623.hardyKet0`, `Papers.arxiv_2207_08623.hardyKet1`,
  `Papers.arxiv_2207_08623.hardyStateMN`,
  `Papers.arxiv_2207_08623.hardy_repaired_basis_expansion`: initial state and basis transform.
* `Papers.arxiv_2207_08623.hardyParamA`, `Papers.arxiv_2207_08623.hardyParamB`,
  `Papers.arxiv_2207_08623.hardyNormN`, `Papers.arxiv_2207_08623.hardyLocalU`,
  `Papers.arxiv_2207_08623.hardyStateRN`, `Papers.arxiv_2207_08623.hardyStateMS`,
  `Papers.arxiv_2207_08623.hardyStateRS`,
  `Papers.arxiv_2207_08623.hardy_commuting_evolutions`: local unitaries and updated states.

## Source correspondence

* `QuantumBayesTheorem_arXiv_V24.tex`, Section 5, Eqs. (32)–(33) (lines 335–341): `hardyKet0`,
  `hardyKet1`, `hardyStateMN`, `innerAmp_hardyStateMN_self`,
  `isDensityMatrix_pureProj_hardyStateMN`, `hardy_repaired_basis_expansion`.
* `QuantumBayesTheorem_arXiv_V24.tex`, Section 5, local unitaries and updated states
  (lines 342–356): `hardyParamA`, `hardyParamB`, `hardyNormN`, `hardyLocalU`,
  `hardy_commuting_evolutions`, `hardyStateRN_eq`, `hardyStateMS_eq`, `hardyStateRS_eq`,
  `innerAmp_hardyStateRS_self`, `isDensityMatrix_pureProj_hardyStateRS`.

## Formalization Notes

* In Section 5 (lines 335–341 of `arXiv:2207.08623v1`), substituting $|0_X\rangle, |1_X\rangle$
  with $A = \sqrt{\alpha}/\sqrt{|\alpha|+|\beta|}$ and $B = i\sqrt{\beta}/\sqrt{|\alpha|+|\beta|}$
  into $\alpha|0_M\rangle|0_N\rangle + \beta|1_M\rangle|1_N\rangle$ for $\alpha, \beta > 0$ leaves
  a nonzero $|u_M\rangle|u_N\rangle$ coordinate; opposite signs $\alpha > 0 > \beta$ with
  $|\alpha|, |\beta|$ under the square roots recover Eq. (33) up to the stated factor $-1$
  (`hardy_repaired_basis_expansion`; see `Errata.lean` and `README.md#formalization-notes`).
-/

public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2207_08623

/-! ### Initial State $|\psi_{MN}\rangle$ and Basis Expansion -/

/-- The Hardy basis-change coefficient
$A(\alpha, \beta) = \sqrt{|\alpha|} / \sqrt{|\alpha| + |\beta|}$. -/
noncomputable def hardyCoeffA (α β : ℝ) : ℂ :=
  ((√|α| / √(|α| + |β|) : ℝ) : ℂ)

lemma hardyCoeffA_def (α β : ℝ) :
    hardyCoeffA α β = ((√|α| / √(|α| + |β|) : ℝ) : ℂ) := by rfl

/-- The Hardy basis-change coefficient
$B(\alpha, \beta) = i\sqrt{|\beta|} / \sqrt{|\alpha| + |\beta|}$. -/
noncomputable def hardyCoeffB (α β : ℝ) : ℂ :=
  Complex.I * ((√|β| / √(|α| + |β|) : ℝ) : ℂ)

lemma hardyCoeffB_def (α β : ℝ) :
    hardyCoeffB α β = Complex.I * ((√|β| / √(|α| + |β|) : ℝ) : ℂ) := by rfl

/-- The basis vector $|0_X\rangle = B|u_X\rangle + iA^*|v_X\rangle$, expressed in the
$\{|u_X\rangle = |0\rangle, |v_X\rangle = |1\rangle\}$ basis on $\mathrm{Fin}\,2 \to \mathbb{C}$. -/
noncomputable def hardyKet0 (α β : ℝ) : Fin 2 → ℂ :=
  hardyCoeffB α β • ket0 + (Complex.I * star (hardyCoeffA α β)) • ket1

lemma hardyKet0_def (α β : ℝ) :
    hardyKet0 α β = hardyCoeffB α β • ket0 + (Complex.I * star (hardyCoeffA α β)) • ket1 := by rfl

/-- The basis vector $|1_X\rangle = iA|u_X\rangle + B^*|v_X\rangle$, expressed in the
$\{|u_X\rangle = |0\rangle, |v_X\rangle = |1\rangle\}$ basis on $\mathrm{Fin}\,2 \to \mathbb{C}$. -/
noncomputable def hardyKet1 (α β : ℝ) : Fin 2 → ℂ :=
  (Complex.I * hardyCoeffA α β) • ket0 + star (hardyCoeffB α β) • ket1

lemma hardyKet1_def (α β : ℝ) :
    hardyKet1 α β = (Complex.I * hardyCoeffA α β) • ket0 + star (hardyCoeffB α β) • ket1 := by rfl

/-- Orthonormality of the basis $\{|0_X\rangle, |1_X\rangle\}$ when $0 < |\alpha| + |\beta|$. -/
theorem hardyKet0_hardyKet1_orthonormal {α β : ℝ} (hsum : 0 < |α| + |β|) :
    innerAmp (hardyKet0 α β) (hardyKet0 α β) = 1 ∧
      innerAmp (hardyKet1 α β) (hardyKet1 α β) = 1 ∧
      innerAmp (hardyKet0 α β) (hardyKet1 α β) = 0 := by
  set aR : ℂ := ((√|α| / √(|α| + |β|) : ℝ) : ℂ)
  set bR : ℂ := ((√|β| / √(|α| + |β|) : ℝ) : ℂ)
  have hsq :
      (√|α| / √(|α| + |β|)) * (√|α| / √(|α| + |β|)) +
        (√|β| / √(|α| + |β|)) * (√|β| / √(|α| + |β|)) = 1 := by
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div, Real.mul_self_sqrt (abs_nonneg α),
      Real.mul_self_sqrt (abs_nonneg β), Real.mul_self_sqrt hsum.le, div_self hsum.ne']
  have hsqC : aR * aR + bR * bR = 1 := by
    change ((√|α| / √(|α| + |β|) : ℝ) : ℂ) * ((√|α| / √(|α| + |β|) : ℝ) : ℂ) +
        ((√|β| / √(|α| + |β|) : ℝ) : ℂ) * ((√|β| / √(|α| + |β|) : ℝ) : ℂ) = 1
    exact_mod_cast hsq
  have haS : (starRingEnd ℂ) aR = aR := Complex.conj_ofReal _
  have hbS : (starRingEnd ℂ) bR = bR := Complex.conj_ofReal _
  have hc0 : hardyKet0 α β 0 = Complex.I * bR := by simp [hardyKet0_def, hardyCoeffB_def, bR]
  have hc1 : hardyKet0 α β 1 = Complex.I * aR := by simp [hardyKet0_def, hardyCoeffA_def, aR]
  have hd0 : hardyKet1 α β 0 = Complex.I * aR := by simp [hardyKet1_def, hardyCoeffA_def, aR]
  have hd1 : hardyKet1 α β 1 = -Complex.I * bR := by
    simp [hardyKet1_def, hardyCoeffB_def, bR, star_mul', Complex.conj_I]
  refine ⟨?_, ?_, ?_⟩
  · simp only [innerAmp_def, dotProduct, Fin.sum_univ_two, Pi.star_apply, hc0, hc1,
      Complex.star_def, map_mul, Complex.conj_I, haS, hbS]
    linear_combination hsqC - (aR ^ 2 + bR ^ 2) * Complex.I_mul_I
  · simp only [innerAmp_def, dotProduct, Fin.sum_univ_two, Pi.star_apply, hd0, hd1,
      Complex.star_def, map_mul, map_neg, Complex.conj_I, haS, hbS]
    linear_combination hsqC - (aR ^ 2 + bR ^ 2) * Complex.I_mul_I
  · simp only [innerAmp_def, dotProduct, Fin.sum_univ_two, Pi.star_apply, hc0, hc1, hd0, hd1,
      Complex.star_def, map_mul, Complex.conj_I, haS, hbS]
    ring

/-- The entangled two-qubit Hardy state $|\psi_{MN}\rangle =
\sqrt{|\alpha\beta|}(|u_M\rangle|v_N\rangle + |v_M\rangle|u_N\rangle) +
(|\alpha| - |\beta|)|v_M\rangle|v_N\rangle$ in the
$\{|u\rangle = |0\rangle, |v\rangle = |1\rangle\}$ basis. -/
noncomputable def hardyStateMN (α β : ℝ) : Fin 2 × Fin 2 → ℂ :=
  ((√|α * β| : ℝ) : ℂ) • (vecTensor ket0 ket1 + vecTensor ket1 ket0) +
    ((|α| - |β| : ℝ) : ℂ) • vecTensor ket1 ket1

lemma hardyStateMN_def (α β : ℝ) :
    hardyStateMN α β =
      ((√|α * β| : ℝ) : ℂ) • (vecTensor ket0 ket1 + vecTensor ket1 ket0) +
        ((|α| - |β| : ℝ) : ℂ) • vecTensor ket1 ket1 := by rfl

/-- Normalization $\langle\psi_{MN}|\psi_{MN}\rangle = 1$ of `hardyStateMN` whenever
$\alpha^2 + \beta^2 = 1$. -/
theorem innerAmp_hardyStateMN_self {α β : ℝ} (hnorm : α ^ 2 + β ^ 2 = 1) :
    innerAmp (hardyStateMN α β) (hardyStateMN α β) = 1 := by
  simp only [innerAmp_def, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
    hardyStateMN, Pi.add_apply, Pi.smul_apply, vecTensor_apply, ket0_zero, ket0_one, ket1_zero,
    ket1_one, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add, Complex.star_def,
    Complex.conj_ofReal]
  have hreal :
      √|α * β| * √|α * β| + (√|α * β| * √|α * β| + (|α| - |β|) * (|α| - |β|)) = 1 := by
    rw [Real.mul_self_sqrt (abs_nonneg _), abs_mul]
    calc
      |α| * |β| + (|α| * |β| + (|α| - |β|) * (|α| - |β|)) = |α| ^ 2 + |β| ^ 2 := by ring
      _ = 1 := by rw [sq_abs, sq_abs, hnorm]
  exact_mod_cast hreal

/-- When $\alpha^2 + \beta^2 = 1$, `pureProj (hardyStateMN α β)` is a canonical
`Matrix.IsDensityMatrix`. -/
theorem isDensityMatrix_pureProj_hardyStateMN {α β : ℝ} (hnorm : α ^ 2 + β ^ 2 = 1) :
    (pureProj (hardyStateMN α β)).IsDensityMatrix :=
  isDensityMatrix_pureProj ((innerAmp_def _ _).symm.trans (innerAmp_hardyStateMN_self hnorm))

/-- Repaired basis-expansion identity for Hardy's initial state: for any $\alpha, \beta \in
\mathbb{R}$ with $0 < |\alpha| + |\beta|$,
$|\alpha|\,|0_M\rangle|0_N\rangle - |\beta|\,|1_M\rangle|1_N\rangle = -|\psi_{MN}\rangle$. -/
theorem hardy_repaired_basis_expansion {α β : ℝ} (hsum : 0 < |α| + |β|) :
    ((|α| : ℝ) : ℂ) • vecTensor (hardyKet0 α β) (hardyKet0 α β) -
      ((|β| : ℝ) : ℂ) • vecTensor (hardyKet1 α β) (hardyKet1 α β) =
      - hardyStateMN α β := by
  have h00 :
      (|α| : ℝ) * ((√|β| / √(|α| + |β|)) * (√|β| / √(|α| + |β|))) -
        (|β| : ℝ) * ((√|α| / √(|α| + |β|)) * (√|α| / √(|α| + |β|))) = 0 := by
    rw [div_mul_div_comm, div_mul_div_comm, Real.mul_self_sqrt (abs_nonneg β),
      Real.mul_self_sqrt (abs_nonneg α)]
    ring
  have h01 :
      (|α| : ℝ) * ((√|β| / √(|α| + |β|)) * (√|α| / √(|α| + |β|))) +
        (|β| : ℝ) * ((√|α| / √(|α| + |β|)) * (√|β| / √(|α| + |β|))) = √|α * β| := by
    rw [div_mul_div_comm, div_mul_div_comm, Real.mul_self_sqrt hsum.le,
      show |α| * (√|β| * √|α| / (|α| + |β|)) + |β| * (√|α| * √|β| / (|α| + |β|)) =
        (|α| + |β|) * (√|α| * √|β|) / (|α| + |β|) by ring,
      mul_div_cancel_left₀ _ hsum.ne', ← Real.sqrt_mul (abs_nonneg α), ← abs_mul]
  have h11 :
      (|α| : ℝ) * ((√|α| / √(|α| + |β|)) * (√|α| / √(|α| + |β|))) -
        (|β| : ℝ) * ((√|β| / √(|α| + |β|)) * (√|β| / √(|α| + |β|))) = |α| - |β| := by
    rw [div_mul_div_comm, div_mul_div_comm, Real.mul_self_sqrt (abs_nonneg α),
      Real.mul_self_sqrt (abs_nonneg β), Real.mul_self_sqrt hsum.le,
      show |α| * (|α| / (|α| + |β|)) - |β| * (|β| / (|α| + |β|)) =
        (|α| + |β|) * (|α| - |β|) / (|α| + |β|) by ring,
      mul_div_cancel_left₀ _ hsum.ne']
  set aR : ℂ := ((√|α| / √(|α| + |β|) : ℝ) : ℂ)
  set bR : ℂ := ((√|β| / √(|α| + |β|) : ℝ) : ℂ)
  have h00C : ((|α| : ℝ) : ℂ) * (bR * bR) - ((|β| : ℝ) : ℂ) * (aR * aR) = 0 := by
    dsimp only [aR, bR]; exact_mod_cast h00
  have h01C :
      ((|α| : ℝ) : ℂ) * (bR * aR) + ((|β| : ℝ) : ℂ) * (aR * bR) = ((√|α * β| : ℝ) : ℂ) := by
    dsimp only [aR, bR]; exact_mod_cast h01
  have h11C :
      ((|α| : ℝ) : ℂ) * (aR * aR) - ((|β| : ℝ) : ℂ) * (bR * bR) = ((|α| - |β| : ℝ) : ℂ) := by
    dsimp only [aR, bR]; exact_mod_cast h11
  have hc0 : hardyKet0 α β 0 = Complex.I * bR := by simp [hardyKet0_def, hardyCoeffB_def, bR]
  have hc1 : hardyKet0 α β 1 = Complex.I * aR := by simp [hardyKet0_def, hardyCoeffA_def, aR]
  have hd0 : hardyKet1 α β 0 = Complex.I * aR := by simp [hardyKet1_def, hardyCoeffA_def, aR]
  have hd1 : hardyKet1 α β 1 = -Complex.I * bR := by
    simp [hardyKet1_def, hardyCoeffB_def, bR, star_mul', Complex.conj_I]
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
      Pi.add_apply, vecTensor_apply, hc0, hc1, hd0, hd1, hardyStateMN, ket0_zero, ket0_one,
      ket1_zero, ket1_one, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  · linear_combination -h00C + (((|α| : ℝ) : ℂ) * bR ^ 2 - ((|β| : ℝ) : ℂ) * aR ^ 2) *
      Complex.I_mul_I
  · linear_combination -h01C +
      (((|α| : ℝ) : ℂ) * bR * aR + ((|β| : ℝ) : ℂ) * aR * bR) * Complex.I_mul_I
  · linear_combination -h01C +
      (((|α| : ℝ) : ℂ) * bR * aR + ((|β| : ℝ) : ℂ) * aR * bR) * Complex.I_mul_I
  · linear_combination -h11C + (((|α| : ℝ) : ℂ) * aR ^ 2 - ((|β| : ℝ) : ℂ) * bR ^ 2) *
      Complex.I_mul_I

/-- Opposite-sign specialization ($\alpha > 0 > \beta$) of the Hardy basis expansion: using
$|\alpha|, |\beta|$ inside the real square roots of $A, B$ and $\sqrt{|\alpha\beta|}$, the sum
$\alpha|0_M\rangle|0_N\rangle + \beta|1_M\rangle|1_N\rangle$ equals $-|\psi_{MN}\rangle$. -/
theorem hardy_repaired_basis_expansion_of_pos_neg {α β : ℝ} (hα : 0 < α) (hβ : β < 0) :
    (α : ℂ) • vecTensor (hardyKet0 α β) (hardyKet0 α β) +
      (β : ℂ) • vecTensor (hardyKet1 α β) (hardyKet1 α β) =
      - hardyStateMN α β := by
  have hsum : 0 < |α| + |β| := add_pos (abs_pos.mpr hα.ne') (abs_pos.mpr hβ.ne)
  have h := hardy_repaired_basis_expansion hsum
  rw [abs_of_pos hα, abs_of_neg hβ, Complex.ofReal_neg, neg_smul, sub_neg_eq_add] at h
  exact h

/-! ### Local Unitaries $U_M, U_N$ and Commuting Updated States -/

/-- The Hardy unitary coefficient
$a(\alpha, \beta) = \sqrt{|\alpha\beta|} / \sqrt{1 - |\alpha\beta|}$. -/
noncomputable def hardyParamA (α β : ℝ) : ℝ :=
  √|α * β| / √(1 - |α * β|)

lemma hardyParamA_def (α β : ℝ) :
    hardyParamA α β = √|α * β| / √(1 - |α * β|) := by rfl

/-- The Hardy unitary coefficient
$b(\alpha, \beta) = (|\alpha| - |\beta|) / \sqrt{1 - |\alpha\beta|}$. -/
noncomputable def hardyParamB (α β : ℝ) : ℝ :=
  (|α| - |β|) / √(1 - |α * β|)

lemma hardyParamB_def (α β : ℝ) :
    hardyParamB α β = (|α| - |β|) / √(1 - |α * β|) := by rfl

/-- The Hardy normalization constant
$n(\alpha, \beta) = (1 - |\alpha\beta|) / (|\alpha| - |\beta|)$. -/
noncomputable def hardyNormN (α β : ℝ) : ℝ :=
  (1 - |α * β|) / (|α| - |β|)

lemma hardyNormN_def (α β : ℝ) :
    hardyNormN α β = (1 - |α * β|) / (|α| - |β|) := by rfl

/-- For $\alpha^2 + \beta^2 = 1$, $1 - |\alpha\beta|$ is strictly positive. -/
lemma hardy_one_sub_abs_mul_pos {α β : ℝ} (hnorm : α ^ 2 + β ^ 2 = 1) :
    0 < 1 - |α * β| := by
  have h1 : (|α| - |β|) ^ 2 + |α| ^ 2 + |β| ^ 2 = 2 * (1 - |α * β|) := by
    calc
      (|α| - |β|) ^ 2 + |α| ^ 2 + |β| ^ 2 = 2 * (|α| ^ 2 + |β| ^ 2 - |α| * |β|) := by ring
      _ = 2 * (1 - |α * β|) := by rw [sq_abs, sq_abs, hnorm, ← abs_mul]
  have h2 : 0 < (|α| - |β|) ^ 2 + |α| ^ 2 + |β| ^ 2 := by
    have hsq : |α| ^ 2 + |β| ^ 2 = 1 := by rw [sq_abs, sq_abs, hnorm]
    have hnn : 0 ≤ (|α| - |β|) ^ 2 := sq_nonneg _
    linarith
  linarith

/-- For $\alpha^2 + \beta^2 = 1$, the Hardy unitary parameters satisfy $a^2 + b^2 = 1$. -/
theorem hardyParamA_sq_add_hardyParamB_sq {α β : ℝ} (hnorm : α ^ 2 + β ^ 2 = 1) :
    hardyParamA α β ^ 2 + hardyParamB α β ^ 2 = 1 := by
  have hpos : 0 < 1 - |α * β| := hardy_one_sub_abs_mul_pos hnorm
  rw [hardyParamA_def, hardyParamB_def, div_pow, div_pow, ← add_div,
    Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt hpos.le]
  have hnum : |α * β| + (|α| - |β|) ^ 2 = 1 - |α * β| := by
    calc
      |α * β| + (|α| - |β|) ^ 2 = |α| ^ 2 + |β| ^ 2 - |α| * |β| := by
        rw [abs_mul]; ring
      _ = 1 - |α * β| := by rw [sq_abs, sq_abs, hnorm, abs_mul]
  rw [hnum, div_self hpos.ne']

/-- Nonvanishing of $a$, $b$, and $n$ under the standing Hardy assumptions $\alpha \neq 0$,
$\beta \neq 0$, $|\alpha| \neq |\beta|$, and $\alpha^2 + \beta^2 = 1$. -/
theorem hardy_params_ne_zero {α β : ℝ} (hα0 : α ≠ 0) (hβ0 : β ≠ 0)
    (hne : |α| ≠ |β|) (hnorm : α ^ 2 + β ^ 2 = 1) :
    hardyParamA α β ≠ 0 ∧ hardyParamB α β ≠ 0 ∧ hardyNormN α β ≠ 0 := by
  have hpos : 0 < 1 - |α * β| := hardy_one_sub_abs_mul_pos hnorm
  have hab : 0 < |α * β| := abs_pos.mpr (mul_ne_zero hα0 hβ0)
  have hsub : |α| - |β| ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨div_ne_zero (Real.sqrt_ne_zero'.mpr hab) (Real.sqrt_ne_zero'.mpr hpos),
    div_ne_zero hsub (Real.sqrt_ne_zero'.mpr hpos),
    div_ne_zero hpos.ne' hsub⟩

/-- Product identities linking the normalization factor $n$ and the parameters $a, b$:
$n b = \sqrt{1 - |\alpha\beta|}$, $n a b = \sqrt{|\alpha\beta|}$, and
$n b^2 = |\alpha| - |\beta|$. -/
theorem hardyNormN_mul_identities {α β : ℝ} (hne : |α| ≠ |β|) (hnorm : α ^ 2 + β ^ 2 = 1) :
    hardyNormN α β * hardyParamB α β = √(1 - |α * β|) ∧
      hardyNormN α β * hardyParamA α β * hardyParamB α β = √|α * β| ∧
      hardyNormN α β * hardyParamB α β ^ 2 = |α| - |β| := by
  have hpos : 0 < 1 - |α * β| := hardy_one_sub_abs_mul_pos hnorm
  have hsub : |α| - |β| ≠ 0 := sub_ne_zero.mpr hne
  have hsqrt : √(1 - |α * β|) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hnb : hardyNormN α β * hardyParamB α β = √(1 - |α * β|) := by
    rw [hardyNormN_def, hardyParamB_def, div_mul_div_cancel₀ hsub]
    rw [div_eq_iff hsqrt, Real.mul_self_sqrt hpos.le]
  refine ⟨hnb, ?_, ?_⟩
  · rw [mul_right_comm, hnb, hardyParamA_def, mul_div_cancel₀ _ hsqrt]
  · rw [sq, ← mul_assoc, hnb, hardyParamB_def, mul_div_cancel₀ _ hsqrt]

/-- The local single-qubit Hardy unitary $U(a, b)$ in the bases
$\{|u\rangle = |0\rangle, |v\rangle = |1\rangle\}$ and
$\{|c\rangle = |0\rangle, |d\rangle = |1\rangle\}$, sending
$|u\rangle \mapsto a|c\rangle - b|d\rangle$ and $|v\rangle \mapsto b|c\rangle + a|d\rangle$ for real
parameters $a, b$. -/
def hardyLocalU (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (a : ℂ) • ketBra ket0 ket0 - (b : ℂ) • ketBra ket1 ket0 +
    (b : ℂ) • ketBra ket0 ket1 + (a : ℂ) • ketBra ket1 ket1

lemma hardyLocalU_def (a b : ℝ) :
    hardyLocalU a b =
      (a : ℂ) • ketBra ket0 ket0 - (b : ℂ) • ketBra ket1 ket0 +
        (b : ℂ) • ketBra ket0 ket1 + (a : ℂ) • ketBra ket1 ket1 := by rfl

@[simp, grind =]
lemma hardyLocalU_mulVec_ket0 (a b : ℝ) :
    hardyLocalU a b *ᵥ ket0 = (a : ℂ) • ket0 - (b : ℂ) • ket1 := by
  ext i
  fin_cases i <;>
    simp [hardyLocalU, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one]

@[simp, grind =]
lemma hardyLocalU_mulVec_ket1 (a b : ℝ) :
    hardyLocalU a b *ᵥ ket1 = (b : ℂ) • ket0 + (a : ℂ) • ket1 := by
  ext i
  fin_cases i <;>
    simp [hardyLocalU, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one]

/-- Action of $U(a, b)$ on $a|u\rangle + b|v\rangle$ when $a^2 + b^2 = 1$:
$U(a, b)(a|u\rangle + b|v\rangle) = |c\rangle$. -/
lemma hardyLocalU_mulVec_comb {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    hardyLocalU a b *ᵥ ((a : ℂ) • ket0 + (b : ℂ) • ket1) = ket0 := by
  have habC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hardyLocalU_mulVec_ket0,
    hardyLocalU_mulVec_ket1]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, ket0_zero, ket1_zero,
      smul_eq_mul, mul_one, mul_zero, sub_zero, add_zero]
    linear_combination habC
  · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, ket0_one, ket1_one,
      smul_eq_mul, mul_zero, mul_one, zero_sub, zero_add]
    ring

@[simp, grind =]
lemma hardyLocalU_conjTranspose_mulVec_ket0 (a b : ℝ) :
    (hardyLocalU a b)ᴴ *ᵥ ket0 = (a : ℂ) • ket0 + (b : ℂ) • ket1 := by
  ext i
  fin_cases i <;>
    simp [hardyLocalU, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one]

@[simp, grind =]
lemma hardyLocalU_conjTranspose_mulVec_ket1 (a b : ℝ) :
    (hardyLocalU a b)ᴴ *ᵥ ket1 = -(b : ℂ) • ket0 + (a : ℂ) • ket1 := by
  ext i
  fin_cases i <;>
    simp [hardyLocalU, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one]

/-- Unitarity of $U(a, b)$ when $a^2 + b^2 = 1$. -/
theorem hardyLocalU_unitary {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    (hardyLocalU a b)ᴴ * hardyLocalU a b = 1 ∧ hardyLocalU a b * (hardyLocalU a b)ᴴ = 1 := by
  have habC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
  refine ⟨matrix_fin2_eq_of_mulVec_ket ?_ ?_, matrix_fin2_eq_of_mulVec_ket ?_ ?_⟩
  · rw [← Matrix.mulVec_mulVec, hardyLocalU_mulVec_ket0, Matrix.one_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hardyLocalU_conjTranspose_mulVec_ket0,
      hardyLocalU_conjTranspose_mulVec_ket1]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, ket0_zero,
        ket1_zero, smul_eq_mul, mul_one, mul_zero, add_zero, mul_neg]
      linear_combination habC
    · simp only [Fin.mk_one, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, ket0_one,
        ket1_one, smul_eq_mul, mul_zero, mul_one, zero_add]
      ring
  · rw [← Matrix.mulVec_mulVec, hardyLocalU_mulVec_ket1, Matrix.one_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hardyLocalU_conjTranspose_mulVec_ket0,
      hardyLocalU_conjTranspose_mulVec_ket1]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, ket0_zero, ket1_zero,
        smul_eq_mul, mul_one, mul_zero, add_zero, mul_neg]
      ring
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, ket0_one,
        ket1_one, smul_eq_mul, mul_zero, mul_one, zero_add]
      linear_combination habC
  · rw [← Matrix.mulVec_mulVec, hardyLocalU_conjTranspose_mulVec_ket0, Matrix.one_mulVec,
      hardyLocalU_mulVec_comb hab]
  · rw [← Matrix.mulVec_mulVec, hardyLocalU_conjTranspose_mulVec_ket1, Matrix.one_mulVec,
      Matrix.mulVec_add, neg_smul, Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hardyLocalU_mulVec_ket0, hardyLocalU_mulVec_ket1]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, ket0_zero,
        ket1_zero, smul_eq_mul, mul_one, mul_zero, sub_zero, add_zero]
      ring
    · simp only [Fin.mk_one, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, ket0_one,
        ket1_one, smul_eq_mul, mul_zero, mul_one, zero_sub, zero_add, mul_neg, neg_neg]
      linear_combination habC

/-- The intermediate Hardy state $|\psi_{RN}\rangle = (U_M \otimes I_N)|\psi_{MN}\rangle$. -/
noncomputable def hardyStateRN (α β : ℝ) : Fin 2 × Fin 2 → ℂ :=
  (hardyLocalU (hardyParamA α β) (hardyParamB α β) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ
    hardyStateMN α β

lemma hardyStateRN_def (α β : ℝ) :
    hardyStateRN α β =
      (hardyLocalU (hardyParamA α β) (hardyParamB α β) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ
        hardyStateMN α β := by rfl

/-- The intermediate Hardy state $|\psi_{MS}\rangle = (I_M \otimes U_N)|\psi_{MN}\rangle$. -/
noncomputable def hardyStateMS (α β : ℝ) : Fin 2 × Fin 2 → ℂ :=
  ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ hardyLocalU (hardyParamA α β) (hardyParamB α β)) *ᵥ
    hardyStateMN α β

lemma hardyStateMS_def (α β : ℝ) :
    hardyStateMS α β =
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ hardyLocalU (hardyParamA α β) (hardyParamB α β)) *ᵥ
        hardyStateMN α β := by rfl

/-- The final Hardy state $|\psi_{RS}\rangle = (U_M \otimes U_N)|\psi_{MN}\rangle$. -/
noncomputable def hardyStateRS (α β : ℝ) : Fin 2 × Fin 2 → ℂ :=
  (hardyLocalU (hardyParamA α β) (hardyParamB α β) ⊗ₖ
    hardyLocalU (hardyParamA α β) (hardyParamB α β)) *ᵥ hardyStateMN α β

lemma hardyStateRS_def (α β : ℝ) :
    hardyStateRS α β =
      (hardyLocalU (hardyParamA α β) (hardyParamB α β) ⊗ₖ
        hardyLocalU (hardyParamA α β) (hardyParamB α β)) *ᵥ hardyStateMN α β := by rfl

/-- Normalization $\langle\psi_{RS}|\psi_{RS}\rangle = 1$ of `hardyStateRS` whenever
$\alpha^2 + \beta^2 = 1$. -/
theorem innerAmp_hardyStateRS_self {α β : ℝ} (hnorm : α ^ 2 + β ^ 2 = 1) :
    innerAmp (hardyStateRS α β) (hardyStateRS α β) = 1 := by
  have hU := (hardyLocalU_unitary (hardyParamA_sq_add_hardyParamB_sq hnorm)).1
  rw [innerAmp_def, hardyStateRS_def, Matrix.star_mulVec, dotProduct_mulVec,
    Matrix.vecMul_vecMul, kronecker_conjTranspose, ← Matrix.mul_kronecker_mul, hU,
    Matrix.one_kronecker_one, Matrix.vecMul_one, ← innerAmp_def,
    innerAmp_hardyStateMN_self hnorm]

/-- When $\alpha^2 + \beta^2 = 1$, `pureProj (hardyStateRS α β)` is a canonical
`Matrix.IsDensityMatrix`. -/
theorem isDensityMatrix_pureProj_hardyStateRS {α β : ℝ} (hnorm : α ^ 2 + β ^ 2 = 1) :
    (pureProj (hardyStateRS α β)).IsDensityMatrix :=
  isDensityMatrix_pureProj ((innerAmp_def _ _).symm.trans (innerAmp_hardyStateRS_self hnorm))

/-- Both two-step local evolution sequences
$|\psi_{MN}\rangle \xrightarrow{U_M \otimes I} |\psi_{RN}\rangle \xrightarrow{I \otimes U_N}
|\psi_{RS}\rangle$ and
$|\psi_{MN}\rangle \xrightarrow{I \otimes U_N} |\psi_{MS}\rangle \xrightarrow{U_M \otimes I}
|\psi_{RS}\rangle$ produce the same final state $|\psi_{RS}\rangle$. -/
theorem hardy_commuting_evolutions (α β : ℝ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ hardyLocalU (hardyParamA α β) (hardyParamB α β)) *ᵥ
        hardyStateRN α β =
      hardyStateRS α β ∧
    (hardyLocalU (hardyParamA α β) (hardyParamB α β) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ
        hardyStateMS α β =
      hardyStateRS α β := by
  refine ⟨?_, ?_⟩
  · rw [hardyStateRN_def, hardyStateRS_def, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  · rw [hardyStateMS_def, hardyStateRS_def, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]

/-- Factored decomposition of $|\psi_{MN}\rangle$ in terms of $n$, $a$, and $b$:
$|\psi_{MN}\rangle = n[(a|u_M\rangle + b|v_M\rangle)(a|u_N\rangle + b|v_N\rangle) -
a^2|u_M\rangle|u_N\rangle]$. -/
lemma hardyStateMN_eq_factored {α β : ℝ} (hne : |α| ≠ |β|) (hnorm : α ^ 2 + β ^ 2 = 1) :
    hardyStateMN α β =
      (hardyNormN α β : ℂ) •
        (vecTensor ((hardyParamA α β : ℂ) • ket0 + (hardyParamB α β : ℂ) • ket1)
            ((hardyParamA α β : ℂ) • ket0 + (hardyParamB α β : ℂ) • ket1) -
          ((hardyParamA α β : ℂ) ^ 2) • vecTensor ket0 ket0) := by
  obtain ⟨_, hnab, hnb2⟩ := hardyNormN_mul_identities hne hnorm
  have hnabC :
      (hardyNormN α β : ℂ) * (hardyParamA α β : ℂ) * (hardyParamB α β : ℂ) =
        ((√|α * β| : ℝ) : ℂ) := by
    exact_mod_cast hnab
  have hnb2C :
      (hardyNormN α β : ℂ) * (hardyParamB α β : ℂ) ^ 2 = ((|α| - |β| : ℝ) : ℂ) := by
    exact_mod_cast hnb2
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, hardyStateMN, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      vecTensor_apply, ket0_zero, ket0_one, ket1_zero, ket1_one, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add]
  · ring
  · linear_combination -hnabC
  · linear_combination -hnabC
  · linear_combination -hnb2C

/-- Closed-form expression for $|\psi_{RN}\rangle$:
$|\psi_{RN}\rangle = n[|c_R\rangle(a|u_N\rangle + b|v_N\rangle) -
a^2(a^*|c_R\rangle - b|d_R\rangle)|u_N\rangle]$. -/
theorem hardyStateRN_eq {α β : ℝ} (hne : |α| ≠ |β|) (hnorm : α ^ 2 + β ^ 2 = 1) :
    hardyStateRN α β =
      (hardyNormN α β : ℂ) •
        (vecTensor ket0 ((hardyParamA α β : ℂ) • ket0 + (hardyParamB α β : ℂ) • ket1) -
          ((hardyParamA α β : ℂ) ^ 2) •
            vecTensor ((hardyParamA α β : ℂ) • ket0 - (hardyParamB α β : ℂ) • ket1) ket0) := by
  rw [hardyStateRN_def, hardyStateMN_eq_factored hne hnorm, Matrix.mulVec_smul,
    Matrix.mulVec_sub, Matrix.mulVec_smul, kroneckerMap_mulVec_vecTensor,
    kroneckerMap_mulVec_vecTensor, Matrix.one_mulVec, Matrix.one_mulVec,
    hardyLocalU_mulVec_comb (hardyParamA_sq_add_hardyParamB_sq hnorm), hardyLocalU_mulVec_ket0]

/-- Closed-form expression for $|\psi_{MS}\rangle$:
$|\psi_{MS}\rangle = n[(a|u_M\rangle + b|v_M\rangle)|c_S\rangle -
a^2|u_M\rangle(a^*|c_S\rangle - b|d_S\rangle)]$. -/
theorem hardyStateMS_eq {α β : ℝ} (hne : |α| ≠ |β|) (hnorm : α ^ 2 + β ^ 2 = 1) :
    hardyStateMS α β =
      (hardyNormN α β : ℂ) •
        (vecTensor ((hardyParamA α β : ℂ) • ket0 + (hardyParamB α β : ℂ) • ket1) ket0 -
          ((hardyParamA α β : ℂ) ^ 2) •
            vecTensor ket0 ((hardyParamA α β : ℂ) • ket0 - (hardyParamB α β : ℂ) • ket1)) := by
  rw [hardyStateMS_def, hardyStateMN_eq_factored hne hnorm, Matrix.mulVec_smul,
    Matrix.mulVec_sub, Matrix.mulVec_smul, kroneckerMap_mulVec_vecTensor,
    kroneckerMap_mulVec_vecTensor, Matrix.one_mulVec, Matrix.one_mulVec,
    hardyLocalU_mulVec_comb (hardyParamA_sq_add_hardyParamB_sq hnorm), hardyLocalU_mulVec_ket0]

/-- Closed-form expression for $|\psi_{RS}\rangle$:
$|\psi_{RS}\rangle = n[|c_R\rangle|c_S\rangle -
a^2(a^*|c_R\rangle - b|d_R\rangle)(a^*|c_S\rangle - b|d_S\rangle)]$. -/
theorem hardyStateRS_eq {α β : ℝ} (hne : |α| ≠ |β|) (hnorm : α ^ 2 + β ^ 2 = 1) :
    hardyStateRS α β =
      (hardyNormN α β : ℂ) •
        (vecTensor ket0 ket0 -
          ((hardyParamA α β : ℂ) ^ 2) •
            vecTensor ((hardyParamA α β : ℂ) • ket0 - (hardyParamB α β : ℂ) • ket1)
              ((hardyParamA α β : ℂ) • ket0 - (hardyParamB α β : ℂ) • ket1)) := by
  rw [hardyStateRS_def, hardyStateMN_eq_factored hne hnorm, Matrix.mulVec_smul,
    Matrix.mulVec_sub, Matrix.mulVec_smul, kroneckerMap_mulVec_vecTensor,
    kroneckerMap_mulVec_vecTensor,
    hardyLocalU_mulVec_comb (hardyParamA_sq_add_hardyParamB_sq hnorm), hardyLocalU_mulVec_ket0]

end Papers.arxiv_2207_08623
