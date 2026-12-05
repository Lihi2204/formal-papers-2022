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
# Section 3, Example 2: Entangled Initial State under Local Evolution (`arXiv:2207.08623v1`)

This module formalizes Section 3, Example 2 and Figure 2 (lines 238–273) of Mohit Lal Bera and
Manabendra Nath Bera, *Quantum Bayes' Rule Affirms Consistency in Measurement Inferences in Quantum
Mechanics* (`arXiv:2207.08623v1`), proved under standard Lean axioms:

1. Initially entangled two-qubit state $|\psi_{SA}\rangle = \frac{1}{\sqrt{3}}(i|0_S\rangle
   |1_A\rangle + i|1_S\rangle|0_A\rangle + |1_S\rangle|1_A\rangle)$ (`ex2InitSA`, normalized and
   bridged to `Matrix.IsDensityMatrix`), local single-qubit unitary $U_A$ (`ex2UnitaryA`, in
   `Matrix.unitaryGroup`), global unitary $I_S \otimes U_A$ (`ex2GlobalU`), and final state
   $|\phi_{SB}\rangle = \frac{1}{\sqrt{6}}(2i|1_S\rangle|0_B\rangle - |0_S\rangle|0_B\rangle +
   i|0_S\rangle|1_B\rangle)$ (`ex2FinalSB`, `ex2FinalSB_eq`).
2. All six classical stochastic transition probabilities in Figure 2(b)
   (`ex2_fig2_transition_probs`), each equal to $1/2$.
3. Classical Bayes' retrodiction $P(0_S 1_A | 0_S 1_B) = 1$ (`ex2_classicalBayesRetrodiction`),
   contrasted with the QCR backward state $(I_S \otimes U_A^\dagger)(|0_S\rangle|1_B\rangle) =
   \frac{1}{\sqrt{2}}(|0_S\rangle|1_A\rangle - i|0_S\rangle|0_A\rangle) \neq |0_S\rangle|1_A\rangle$
   (`ex2_not_infersDeterministically`, `ex2_bornProb_bwd_ket0_ket1`).
4. Forward prediction comparison for $|1_S\rangle|1_B\rangle$ (lines 267–272): classical incoherent
   mixture prediction $1/3$ (`ex2_classical_prediction_ket1_ket1`) vs. coherent destructive
   interference $P(1_S 1_B) = 0$ (`ex2_bornProb_final_ket1_ket1`).

## Main declarations

* `Papers.arxiv_2207_08623.ex2InitSA`, `Papers.arxiv_2207_08623.ex2UnitaryA`,
  `Papers.arxiv_2207_08623.ex2GlobalU`, `Papers.arxiv_2207_08623.ex2FinalSB`,
  `Papers.arxiv_2207_08623.ex2FinalSB_eq`: initial state, local/global unitaries, and final state.
* `Papers.arxiv_2207_08623.ex2_fig2_transition_probs`: six classical transition probabilities.
* `Papers.arxiv_2207_08623.ex2_classicalBayesRetrodiction`,
  `Papers.arxiv_2207_08623.ex2_isClassicalDeterministicInference`,
  `Papers.arxiv_2207_08623.ex2_not_infersDeterministically`: Eq. (22) CCR vs. QCR retrodiction.
* `Papers.arxiv_2207_08623.ex2_classical_prediction_ket1_ket1`,
  `Papers.arxiv_2207_08623.ex2_bornProb_final_ket1_ket1`: CCR vs. QCR forward prediction.

## Source correspondence

* `QuantumBayesTheorem_arXiv_V24.tex`, Section 3, Example 2, Eq. (19) (,
  line 240): `ex2InitSA`, `innerAmp_ex2InitSA_self`.
* `QuantumBayesTheorem_arXiv_V24.tex`, Section 3, Example 2, Eqs. (20)–(21) (lines 244–249):
  `ex2UnitaryA`, `ex2GlobalU`, `ex2FinalSB_eq`.
* `QuantumBayesTheorem_arXiv_V24.tex`, Section 3, Figure 2 (, lines 262–265):
  `ex2_fig2_transition_probs`.
* `QuantumBayesTheorem_arXiv_V24.tex`, Section 3, Example 2, Eq. (22) & QCR comparison (lines
  252–260): `ex2_classicalBayesRetrodiction`, `ex2_isClassicalDeterministicInference`,
  `ex2GlobalU_conjTranspose_mulVec_ket0_ket1`, `ex2_partialTraceRight_condStateBwd_ne`,
  `ex2_not_infersDeterministically`, `ex2_bornProb_bwd_ket0_ket1`.
* `QuantumBayesTheorem_arXiv_V24.tex`, Section 3, Example 2, prediction comparison (lines 267–272):
  `ex2_classical_prediction_ket1_ket1`, `ex2_bornProb_final_ket1_ket1`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2207_08623

private lemma inv_sqrt_two_sq_real : (1 / √2 : ℝ) * (1 / √2 : ℝ) = 1 / 2 := by
  rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]

private lemma inv_sqrt_two_sq_complex :
    ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  calc
    ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = (((1 / √2 : ℝ) * (1 / √2 : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    _ = (1 / 2 : ℂ) := by rw [inv_sqrt_two_sq_real]; push_cast; rfl

/-- Initially entangled two-qubit state
$|\psi_{SA}\rangle = \frac{1}{\sqrt{3}}(i|0_S\rangle|1_A\rangle + i|1_S\rangle|0_A\rangle +
|1_S\rangle|1_A\rangle)$ of Example 2. -/
noncomputable def ex2InitSA : Fin 2 × Fin 2 → ℂ :=
  ((1 / √3 : ℝ) : ℂ) •
    (Complex.I • vecTensor ket0 ket1 + Complex.I • vecTensor ket1 ket0 + vecTensor ket1 ket1)

lemma ex2InitSA_def :
    ex2InitSA =
      ((1 / √3 : ℝ) : ℂ) •
        (Complex.I • vecTensor ket0 ket1 + Complex.I • vecTensor ket1 ket0 +
          vecTensor ket1 ket1) := by rfl

/-- Normalization $\langle\psi_{SA}|\psi_{SA}\rangle = 1$ of the initial state of Example 2. -/
lemma innerAmp_ex2InitSA_self : innerAmp ex2InitSA ex2InitSA = 1 := by
  have h3 : ((1 / √3 : ℝ) : ℂ) * ((1 / √3 : ℝ) : ℂ) = (1 / 3 : ℂ) := by
    calc
      ((1 / √3 : ℝ) : ℂ) * ((1 / √3 : ℝ) : ℂ) = (((1 / √3 : ℝ) * (1 / √3 : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      _ = (1 / 3 : ℂ) := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
  simp only [innerAmp_def, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
    ex2InitSA, Pi.smul_apply, Pi.add_apply, vecTensor_apply, ket0_zero, ket0_one, ket1_zero,
    ket1_one, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add, star_mul',
    Complex.star_def, Complex.conj_I, Complex.conj_ofReal, map_one]
  linear_combination (1 - Complex.I * Complex.I * 2) * h3 - (2 / 3 : ℂ) * Complex.I_mul_I

/-- `pureProj ex2InitSA` is a canonical `Matrix.IsDensityMatrix`. -/
lemma isDensityMatrix_pureProj_ex2InitSA : (pureProj ex2InitSA).IsDensityMatrix :=
  isDensityMatrix_pureProj ((innerAmp_def _ _).symm.trans innerAmp_ex2InitSA_self)

/-- Local single-qubit unitary $U_A : \mathcal{H}_A \to \mathcal{H}_B$ of Example 2,
sending $|0_A\rangle \mapsto \frac{1}{\sqrt{2}}(|0_B\rangle + i|1_B\rangle)$ and
$|1_A\rangle \mapsto \frac{1}{\sqrt{2}}(i|0_B\rangle + |1_B\rangle)$. -/
noncomputable def ex2UnitaryA : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / √2 : ℝ) : ℂ) •
    (ketBra ket0 ket0 + Complex.I • ketBra ket1 ket0 +
      Complex.I • ketBra ket0 ket1 + ketBra ket1 ket1)

lemma ex2UnitaryA_def :
    ex2UnitaryA =
      ((1 / √2 : ℝ) : ℂ) •
        (ketBra ket0 ket0 + Complex.I • ketBra ket1 ket0 +
          Complex.I • ketBra ket0 ket1 + ketBra ket1 ket1) := by rfl

@[simp, grind =]
lemma ex2UnitaryA_mulVec_ket0 :
    ex2UnitaryA *ᵥ ket0 = ((1 / √2 : ℝ) : ℂ) • (ket0 + Complex.I • ket1) := by
  ext i
  fin_cases i <;>
    simp [ex2UnitaryA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one]

@[simp, grind =]
lemma ex2UnitaryA_mulVec_ket1 :
    ex2UnitaryA *ᵥ ket1 = ((1 / √2 : ℝ) : ℂ) • (Complex.I • ket0 + ket1) := by
  ext i
  fin_cases i <;>
    simp [ex2UnitaryA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one]

@[simp, grind =]
lemma ex2UnitaryA_conjTranspose_mulVec_ket0 :
    ex2UnitaryAᴴ *ᵥ ket0 = ((1 / √2 : ℝ) : ℂ) • (ket0 - Complex.I • ket1) := by
  ext i
  fin_cases i <;>
    simp [ex2UnitaryA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg,
      Fin.zero_eta, Fin.mk_one]

@[simp, grind =]
lemma ex2UnitaryA_conjTranspose_mulVec_ket1 :
    ex2UnitaryAᴴ *ᵥ ket1 = ((1 / √2 : ℝ) : ℂ) • (ket1 - Complex.I • ket0) := by
  ext i
  fin_cases i <;>
    simp [ex2UnitaryA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg,
      Fin.zero_eta, Fin.mk_one]

@[simp, grind =]
lemma ex2UnitaryA_conjTranspose_mul_self : ex2UnitaryAᴴ * ex2UnitaryA = 1 := by
  refine matrix_fin2_eq_of_mulVec_ket ?_ ?_
  · rw [← Matrix.mulVec_mulVec, ex2UnitaryA_mulVec_ket0, Matrix.one_mulVec, Matrix.mulVec_smul,
      Matrix.mulVec_add, Matrix.mulVec_smul, ex2UnitaryA_conjTranspose_mulVec_ket0,
      ex2UnitaryA_conjTranspose_mulVec_ket1]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, ket0_zero, ket1_zero,
        smul_eq_mul, mul_zero, sub_zero, zero_sub]
      linear_combination (1 - Complex.I * Complex.I) * inv_sqrt_two_sq_complex -
        (1 / 2 : ℂ) * Complex.I_mul_I
    · simp only [Fin.mk_one, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, ket0_one, ket1_one,
        smul_eq_mul, mul_one, mul_zero, zero_sub, sub_zero]
      ring
  · rw [← Matrix.mulVec_mulVec, ex2UnitaryA_mulVec_ket1, Matrix.one_mulVec, Matrix.mulVec_smul,
      Matrix.mulVec_add, Matrix.mulVec_smul, ex2UnitaryA_conjTranspose_mulVec_ket0,
      ex2UnitaryA_conjTranspose_mulVec_ket1]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, ket0_zero, ket1_zero,
        smul_eq_mul, mul_one, mul_zero, sub_zero, zero_sub]
      ring
    · simp only [Fin.mk_one, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, ket0_one, ket1_one,
        smul_eq_mul, mul_zero, mul_one, zero_sub, sub_zero]
      linear_combination (1 - Complex.I * Complex.I) * inv_sqrt_two_sq_complex -
        (1 / 2 : ℂ) * Complex.I_mul_I

/-- `ex2UnitaryA` belongs to canonical `Matrix.unitaryGroup (Fin 2) ℂ`. -/
lemma ex2UnitaryA_mem_unitaryGroup : ex2UnitaryA ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr ex2UnitaryA_conjTranspose_mul_self

/-- Composite two-qubit evolution $I_S \otimes U_A$ of Example 2. -/
noncomputable def ex2GlobalU : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ex2UnitaryA

lemma ex2GlobalU_def : ex2GlobalU = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ex2UnitaryA := by rfl

lemma ex2GlobalU_mulVec_vecTensor (u v : Fin 2 → ℂ) :
    ex2GlobalU *ᵥ vecTensor u v = vecTensor u (ex2UnitaryA *ᵥ v) := by
  rw [ex2GlobalU_def, kroneckerMap_mulVec_vecTensor, Matrix.one_mulVec]

/-- Evolved composite state $|\phi_{SB}\rangle = (I_S \otimes U_A)|\psi_{SA}\rangle$ of
Example 2. -/
noncomputable def ex2FinalSB : Fin 2 × Fin 2 → ℂ :=
  ex2GlobalU *ᵥ ex2InitSA

lemma ex2FinalSB_def : ex2FinalSB = ex2GlobalU *ᵥ ex2InitSA := by rfl

private lemma inv_sqrt3_mul_inv_sqrt2_complex :
    ((1 / √3 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = ((1 / √6 : ℝ) : ℂ) := by
  have h : (1 / √3 : ℝ) * (1 / √2 : ℝ) = 1 / √6 := by
    rw [one_div_mul_one_div, ← Real.sqrt_mul (by norm_num)]; norm_num
  exact_mod_cast h

/-- Closed-form expansion $|\phi_{SB}\rangle = \frac{1}{\sqrt{6}}(2i|1_S\rangle|0_B\rangle -
|0_S\rangle|0_B\rangle + i|0_S\rangle|1_B\rangle)$ of the evolved state in Example 2. -/
theorem ex2FinalSB_eq :
    ex2FinalSB =
      ((1 / √6 : ℝ) : ℂ) •
        ((2 * Complex.I) • vecTensor ket1 ket0 - vecTensor ket0 ket0 +
          Complex.I • vecTensor ket0 ket1) := by
  ext ⟨i, j⟩
  rw [ex2FinalSB_def, ex2InitSA_def, Matrix.mulVec_smul, Matrix.mulVec_add,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ex2GlobalU_mulVec_vecTensor,
    ex2GlobalU_mulVec_vecTensor, ex2GlobalU_mulVec_vecTensor,
    ex2UnitaryA_mulVec_ket0, ex2UnitaryA_mulVec_ket1]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      vecTensor_apply, ket0_zero, ket0_one, ket1_zero, ket1_one, smul_eq_mul, mul_zero,
      mul_one, one_mul, zero_mul, add_zero, zero_add, sub_zero]
  · linear_combination -inv_sqrt3_mul_inv_sqrt2_complex +
      ((1 / √3 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) * Complex.I_mul_I
  · linear_combination Complex.I * inv_sqrt3_mul_inv_sqrt2_complex
  · linear_combination 2 * Complex.I * inv_sqrt3_mul_inv_sqrt2_complex
  · linear_combination ((1 / √3 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) * Complex.I_mul_I

/-- All six classical transition probabilities $P(0_S 0_B | 0_S 1_A)$, $P(0_S 1_B | 0_S 1_A)$,
$P(1_S 0_B | 1_S 0_A)$, $P(1_S 1_B | 1_S 0_A)$, $P(1_S 0_B | 1_S 1_A)$, and
$P(1_S 1_B | 1_S 1_A)$ under $I_S \otimes U_A$ in Example 2 equal $1/2$. -/
theorem ex2_fig2_transition_probs :
    bornProb (vecTensor ket0 ket0) (ex2GlobalU *ᵥ vecTensor ket0 ket1) = 1 / 2 ∧
      bornProb (vecTensor ket0 ket1) (ex2GlobalU *ᵥ vecTensor ket0 ket1) = 1 / 2 ∧
      bornProb (vecTensor ket1 ket0) (ex2GlobalU *ᵥ vecTensor ket1 ket0) = 1 / 2 ∧
      bornProb (vecTensor ket1 ket1) (ex2GlobalU *ᵥ vecTensor ket1 ket0) = 1 / 2 ∧
      bornProb (vecTensor ket1 ket0) (ex2GlobalU *ᵥ vecTensor ket1 ket1) = 1 / 2 ∧
      bornProb (vecTensor ket1 ket1) (ex2GlobalU *ᵥ vecTensor ket1 ket1) = 1 / 2 := by
  have h01 : bornProb ket0 (ex2UnitaryA *ᵥ ket1) = 1 / 2 := by
    have hamp : innerAmp ket0 (ex2UnitaryA *ᵥ ket1) = ((1 / √2 : ℝ) : ℂ) * Complex.I := by
      simp [innerAmp_def, dotProduct, Fin.sum_univ_two]
    rw [bornProb_def, hamp, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one,
      inv_sqrt_two_sq_real]
  have h11 : bornProb ket1 (ex2UnitaryA *ᵥ ket1) = 1 / 2 := by
    have hamp : innerAmp ket1 (ex2UnitaryA *ᵥ ket1) = ((1 / √2 : ℝ) : ℂ) := by
      simp [innerAmp_def, dotProduct, Fin.sum_univ_two]
    rw [bornProb_def, hamp, Complex.normSq_ofReal, inv_sqrt_two_sq_real]
  have h00 : bornProb ket0 (ex2UnitaryA *ᵥ ket0) = 1 / 2 := by
    have hamp : innerAmp ket0 (ex2UnitaryA *ᵥ ket0) = ((1 / √2 : ℝ) : ℂ) := by
      simp [innerAmp_def, dotProduct, Fin.sum_univ_two]
    rw [bornProb_def, hamp, Complex.normSq_ofReal, inv_sqrt_two_sq_real]
  have h10 : bornProb ket1 (ex2UnitaryA *ᵥ ket0) = 1 / 2 := by
    have hamp : innerAmp ket1 (ex2UnitaryA *ᵥ ket0) = ((1 / √2 : ℝ) : ℂ) * Complex.I := by
      simp [innerAmp_def, dotProduct, Fin.sum_univ_two]
    rw [bornProb_def, hamp, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one,
      inv_sqrt_two_sq_real]
  have h0 : bornProb ket0 ket0 = 1 := by
    rw [bornProb_def, innerAmp_ket0_ket0, Complex.normSq_one]
  have h1 : bornProb ket1 ket1 = 1 := by
    rw [bornProb_def, innerAmp_ket1_ket1, Complex.normSq_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ex2GlobalU_mulVec_vecTensor, bornProb_vecTensor, h0, h01, one_mul]
  · rw [ex2GlobalU_mulVec_vecTensor, bornProb_vecTensor, h0, h11, one_mul]
  · rw [ex2GlobalU_mulVec_vecTensor, bornProb_vecTensor, h1, h00, one_mul]
  · rw [ex2GlobalU_mulVec_vecTensor, bornProb_vecTensor, h1, h10, one_mul]
  · rw [ex2GlobalU_mulVec_vecTensor, bornProb_vecTensor, h1, h01, one_mul]
  · rw [ex2GlobalU_mulVec_vecTensor, bornProb_vecTensor, h1, h11, one_mul]

/-- Initial Born probabilities in $|\psi_{SA}\rangle$:
$P(0_S 1_A) = P(1_S 0_A) = P(1_S 1_A) = 1/3$. -/
theorem ex2_bornProb_init :
    bornProb (vecTensor ket0 ket1) ex2InitSA = 1 / 3 ∧
      bornProb (vecTensor ket1 ket0) ex2InitSA = 1 / 3 ∧
      bornProb (vecTensor ket1 ket1) ex2InitSA = 1 / 3 := by
  have h3 : (1 / √3 : ℝ) * (1 / √3 : ℝ) = 1 / 3 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  have hamp01 : innerAmp (vecTensor ket0 ket1) ex2InitSA = ((1 / √3 : ℝ) : ℂ) * Complex.I := by
    simp [ex2InitSA, innerAmp_def, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hamp10 : innerAmp (vecTensor ket1 ket0) ex2InitSA = ((1 / √3 : ℝ) : ℂ) * Complex.I := by
    simp [ex2InitSA, innerAmp_def, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hamp11 : innerAmp (vecTensor ket1 ket1) ex2InitSA = ((1 / √3 : ℝ) : ℂ) := by
    simp [ex2InitSA, innerAmp_def, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [bornProb_def, hamp01, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I,
      mul_one, h3]
  · rw [bornProb_def, hamp10, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I,
      mul_one, h3]
  · rw [bornProb_def, hamp11, Complex.normSq_ofReal, h3]

/-- Final Born probability $P(0_S 1_B) = 1/6$ in $|\phi_{SB}\rangle$. -/
theorem ex2_bornProb_final_ket0_ket1 :
    bornProb (vecTensor ket0 ket1) ex2FinalSB = 1 / 6 := by
  have h6 : (1 / √6 : ℝ) * (1 / √6 : ℝ) = 1 / 6 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  have hamp : innerAmp (vecTensor ket0 ket1) ex2FinalSB = ((1 / √6 : ℝ) : ℂ) * Complex.I := by
    rw [ex2FinalSB_eq]
    simp [innerAmp_def, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [bornProb_def, hamp, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one, h6]

/-- Classical Bayes' retrodiction $P(0_S 1_A | 0_S 1_B) = 1$ in Example 2. -/
theorem ex2_classicalBayesRetrodiction :
    classicalBayesRetrodiction
      (bornProb (vecTensor ket0 ket1) (ex2GlobalU *ᵥ vecTensor ket0 ket1))
      (bornProb (vecTensor ket0 ket1) ex2InitSA)
      (bornProb (vecTensor ket0 ket1) ex2FinalSB) = 1 := by
  rw [ex2_fig2_transition_probs.2.1, ex2_bornProb_init.1, ex2_bornProb_final_ket0_ket1,
    classicalBayesRetrodiction_apply]
  norm_num

/-- Under CCR, observing $|0_S\rangle|1_B\rangle$ deterministically infers
$|0_S\rangle|1_A\rangle$. -/
theorem ex2_isClassicalDeterministicInference :
    IsClassicalDeterministicInference
      (bornProb (vecTensor ket0 ket1) (ex2GlobalU *ᵥ vecTensor ket0 ket1))
      (bornProb (vecTensor ket0 ket1) ex2InitSA)
      (bornProb (vecTensor ket0 ket1) ex2FinalSB) := by
  rw [isClassicalDeterministicInference_iff]
  refine ⟨?_, ex2_classicalBayesRetrodiction⟩
  rw [ex2_bornProb_final_ket0_ket1]
  norm_num

/-- Inverse evolution $(I_S \otimes U_A^\dagger)(|0_S\rangle|1_B\rangle) =
\frac{1}{\sqrt{2}}(|0_S\rangle|1_A\rangle - i|0_S\rangle|0_A\rangle)$ in Example 2. -/
theorem ex2GlobalU_conjTranspose_mulVec_ket0_ket1 :
    ex2GlobalUᴴ *ᵥ vecTensor ket0 ket1 =
      ((1 / √2 : ℝ) : ℂ) • (vecTensor ket0 ket1 - Complex.I • vecTensor ket0 ket0) := by
  rw [ex2GlobalU_def, kronecker_conjTranspose, conjTranspose_one,
    kroneckerMap_mulVec_vecTensor, Matrix.one_mulVec, ex2UnitaryA_conjTranspose_mulVec_ket1,
    vecTensor_smul_right, vecTensor_sub_right, vecTensor_smul_right]

/-- In Example 2,
$(I_S \otimes U_A^\dagger)(|0_S\rangle|1_B\rangle) \neq |0_S\rangle|1_A\rangle$. -/
theorem ex2GlobalU_conjTranspose_mulVec_ket0_ket1_ne :
    ex2GlobalUᴴ *ᵥ vecTensor ket0 ket1 ≠ vecTensor ket0 ket1 := by
  rw [ex2GlobalU_conjTranspose_mulVec_ket0_ket1]
  intro h
  have h00 := congrFun h (0, 0)
  simp only [Pi.smul_apply, Pi.sub_apply, vecTensor_apply, ket0_zero, ket1_zero, mul_zero,
    mul_one, zero_sub, smul_eq_mul, mul_neg] at h00
  have hne : ((1 / √2 : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
      Complex.I_ne_zero
  exact hne (neg_eq_zero.mp h00)

/-- Quantum Bayes' rule refutation in Example 2:
$\mathrm{Tr}_{SB}[\mathcal{P}_{SA|SB}^{(I_S \otimes U_A)^\dagger} \star
(|0_S\rangle\langle 0_S| \otimes |1_B\rangle\langle 1_B|)] \neq
|0_S\rangle\langle 0_S| \otimes |1_A\rangle\langle 1_A|$. -/
theorem ex2_partialTraceRight_condStateBwd_ne :
    Matrix.partialTraceRight
      (starProdRight (condStateBwd (isoChannel ex2GlobalUᴴ))
        (pureProj (vecTensor ket0 ket1))) ≠
      pureProj (vecTensor ket0 ket1) := by
  rw [partialTraceRight_starProdRight_condStateBwd_pureProj,
    ex2GlobalU_conjTranspose_mulVec_ket0_ket1]
  refine pureProj_ne_of_apply_eq_zero (i := (0, 0)) ?_ (by simp)
  simp only [Pi.smul_apply, Pi.sub_apply, vecTensor_apply, ket0_zero, ket1_zero, mul_zero,
    mul_one, zero_sub, smul_eq_mul, mul_neg, neg_ne_zero]
  exact mul_ne_zero (by exact_mod_cast one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
    Complex.I_ne_zero

/-- Under QCR, observing $|0_S\rangle|1_B\rangle$ in Example 2 does not deterministically infer
$|0_S\rangle|1_A\rangle$. -/
theorem ex2_not_infersDeterministically :
    ¬ InfersDeterministically (isoChannel ex2GlobalUᴴ)
      (pureProj (vecTensor ket0 ket1)) (pureProj (vecTensor ket0 ket1)) := by
  intro h
  rw [infersDeterministically_iff] at h
  exact ex2_partialTraceRight_condStateBwd_ne h.symm

/-- Born overlap probability $1/2$ between $(I_S \otimes U_A^\dagger)(|0_S\rangle|1_B\rangle)$ and
$|0_S\rangle|1_A\rangle$. -/
theorem ex2_bornProb_bwd_ket0_ket1 :
    bornProb (vecTensor ket0 ket1) (ex2GlobalUᴴ *ᵥ vecTensor ket0 ket1) = 1 / 2 := by
  have hamp :
      innerAmp (vecTensor ket0 ket1) (ex2GlobalUᴴ *ᵥ vecTensor ket0 ket1) =
        ((1 / √2 : ℝ) : ℂ) := by
    rw [ex2GlobalU_conjTranspose_mulVec_ket0_ket1]
    simp [innerAmp_def, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [bornProb_def, hamp, Complex.normSq_ofReal, inv_sqrt_two_sq_real]

/-- Classical incoherent mixture prediction $P(1_S 1_B | 1_S 0_A) P(1_S 0_A) +
P(1_S 1_B | 1_S 1_A) P(1_S 1_A) = 1/3$ for $|1_S\rangle|1_B\rangle$ in Example 2. -/
theorem ex2_classical_prediction_ket1_ket1 :
    bornProb (vecTensor ket1 ket1) (ex2GlobalU *ᵥ vecTensor ket1 ket0) *
        bornProb (vecTensor ket1 ket0) ex2InitSA +
      bornProb (vecTensor ket1 ket1) (ex2GlobalU *ᵥ vecTensor ket1 ket1) *
        bornProb (vecTensor ket1 ket1) ex2InitSA = 1 / 3 := by
  rw [ex2_fig2_transition_probs.2.2.2.1, ex2_fig2_transition_probs.2.2.2.2.2,
    ex2_bornProb_init.2.1, ex2_bornProb_init.2.2]
  norm_num

/-- Quantum destructive interference $P(1_S 1_B) = |\langle 1_S 1_B | \phi_{SB}\rangle|^2 = 0$
in Example 2. -/
theorem ex2_bornProb_final_ket1_ket1 :
    bornProb (vecTensor ket1 ket1) ex2FinalSB = 0 := by
  rw [bornProb_eq_zero_iff, ex2FinalSB_eq]
  simp [innerAmp_def, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

end Papers.arxiv_2207_08623
