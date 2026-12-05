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
# Section 3, Example 1: Controlled-Hadamard Global Evolution vs. CCR (`arXiv:2207.08623v1`)

This module formalizes Section 3, Example 1 and Figure 1 (lines 212–236) of Mohit Lal Bera and
Manabendra Nath Bera, *Quantum Bayes' Rule Affirms Consistency in Measurement Inferences in Quantum
Mechanics* (`arXiv:2207.08623v1`), proved under standard Lean axioms:

1. Single-qubit Hadamard unitary $H$ (`hadamardU`, in `Matrix.unitaryGroup`) and two-qubit
   controlled-Hadamard unitary $V = |0\rangle\langle 0| \otimes I_2 + |1\rangle\langle 1| \otimes H$
   (`ex1Unitary`, in `Matrix.unitaryGroup`), sending $|0_S\rangle|0_A\rangle \mapsto
   |0_R\rangle|0_B\rangle$ and $|1_S\rangle|0_A\rangle \mapsto |1_R\rangle|+_B\rangle$.
2. Initial state $|\phi_S(r)\rangle|0_A\rangle$ (`ex1InitS`, `ex1InitSA`) for $0 < r < 1$ and final
   state $|\phi_{RB}(r)\rangle$ (`ex1FinalRB`) with both decompositions Eqs. (16)–(17)
   (`ex1FinalRB_eq_ket0_ketPlus`, `ex1FinalRB_eq_computational`).
3. Deterministic predictions for $|0_S\rangle \to |0_B\rangle$ and $|1_S\rangle \to |+_B\rangle$
   paired with the refutations of backward deterministic inference from $|0_B\rangle$ or
   $|+_B\rangle$ (`ex1_not_infers_ket0_from_ket0B`, `ex1_not_infers_ket1_from_ketPlusB`).
4. All six classical stochastic transitions in Figure 1(b), classical Bayes' retrodiction
   $P(1_S 0_A | 1_R 1_B) = 1$ (`ex1_classicalBayesRetrodiction`), and the QCR refutation
   $V^\dagger(|1_R\rangle|1_B\rangle) = |1_S\rangle|-_A\rangle \neq |1_S\rangle|0_A\rangle$
   (`ex1_not_infersDeterministically`, `ex1_bornProb_bwd_ket1_ket0`).

## Main declarations

* `Papers.arxiv_2207_08623.hadamardU`, `Papers.arxiv_2207_08623.ex1Unitary`,
  `Papers.arxiv_2207_08623.ex1InitS`, `Papers.arxiv_2207_08623.ex1InitSA`,
  `Papers.arxiv_2207_08623.ex1FinalRB`: Hadamard and controlled-Hadamard unitaries and Example 1
  states.
* `Papers.arxiv_2207_08623.ex1_predicts_ket0_ket0`,
  `Papers.arxiv_2207_08623.ex1_predicts_ket1_ketPlus`,
  `Papers.arxiv_2207_08623.ex1_not_infers_ket0_from_ket0B`,
  `Papers.arxiv_2207_08623.ex1_not_infers_ket1_from_ketPlusB`: asymmetric local prediction vs.
  non-inference.
* `Papers.arxiv_2207_08623.ex1_classicalBayesRetrodiction`,
  `Papers.arxiv_2207_08623.ex1_isClassicalDeterministicInference`,
  `Papers.arxiv_2207_08623.ex1_not_infersDeterministically`: Eq. (18) CCR retrodiction vs. QCR
  refutation.

## Source correspondence

* `QuantumBayesTheorem_arXiv_V24.tex`, Section 3, Figure 1 (, lines 212–215):
  `ex1_bornProb_transition_ket0_ket0`, `ex1_bornProb_transition_ket0_ket1`,
  `ex1_bornProb_transition_ket1_ket0_to_ket1_ket0`,
  `ex1_bornProb_transition_ket1_ket0_to_ket1_ket1`,
  `ex1_bornProb_transition_ket1_ket1_to_ket1_ket0`,
  `ex1_bornProb_transition_ket1_ket1_to_ket1_ket1`.
* `QuantumBayesTheorem_arXiv_V24.tex`, Section 3, Example 1, Eqs. (15)–(17) (,
  , , lines 217–226): `ex1Unitary`,
  `ex1FinalRB_eq_ket0_ketPlus`, `ex1FinalRB_eq_computational`, `ex1_predicts_ket0_ket0`,
  `ex1_predicts_ket1_ketPlus`, `ex1_not_infers_ket0_from_ket0B`,
  `ex1_not_infers_ket1_from_ketPlusB`.
* `QuantumBayesTheorem_arXiv_V24.tex`, Section 3, Example 1, Eq. (18) & QCR refutation (lines
  228–236): `ex1_classicalBayesRetrodiction`, `ex1_isClassicalDeterministicInference`,
  `ex1Unitary_conjTranspose_mulVec_ket1_ket1`, `ex1_partialTraceRight_condStateBwd_ne`,
  `ex1_not_infersDeterministically`, `ex1_bornProb_bwd_ket1_ket0`.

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

private lemma inv_sqrt_two_add_self_complex :
    ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) + ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = 1 := by
  rw [inv_sqrt_two_sq_complex]; norm_num

/-! ### Single-Qubit Hadamard Unitary -/

/-- The single-qubit Hadamard unitary matrix $H = |+\rangle\langle 0| + |-\rangle\langle 1|$ on
$\mathrm{Fin}\,2 \to \mathbb{C}$, sending $|0\rangle \mapsto |+\rangle$ and
$|1\rangle \mapsto |-\rangle$. -/
noncomputable def hadamardU : Matrix (Fin 2) (Fin 2) ℂ :=
  ketBra ketPlus ket0 + ketBra ketMinus ket1

lemma hadamardU_def : hadamardU = ketBra ketPlus ket0 + ketBra ketMinus ket1 := by rfl

@[simp, grind =]
lemma hadamardU_conjTranspose : hadamardUᴴ = hadamardU := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardU, ketBra_apply, Fin.zero_eta, Fin.mk_one]

@[simp, grind =]
lemma hadamardU_mulVec_ket0 : hadamardU *ᵥ ket0 = ketPlus := by
  ext i
  fin_cases i <;>
    simp [hadamardU, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one]

@[simp, grind =]
lemma hadamardU_mulVec_ket1 : hadamardU *ᵥ ket1 = ketMinus := by
  ext i
  fin_cases i <;>
    simp [hadamardU, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one]

@[simp, grind =]
lemma hadamardU_mulVec_ketPlus : hadamardU *ᵥ ketPlus = ket0 := by
  rw [ketPlus_def, Matrix.mulVec_smul, Matrix.mulVec_add, hadamardU_mulVec_ket0,
    hadamardU_mulVec_ket1]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Pi.smul_apply, Pi.add_apply, ketPlus_zero, ketMinus_zero,
      smul_eq_mul, ket0_zero]
    linear_combination 2 * inv_sqrt_two_sq_complex
  · simp [Fin.mk_one]

@[simp, grind =]
lemma hadamardU_mulVec_ketMinus : hadamardU *ᵥ ketMinus = ket1 := by
  rw [ketMinus_def, Matrix.mulVec_smul, Matrix.mulVec_sub, hadamardU_mulVec_ket0,
    hadamardU_mulVec_ket1]
  ext i
  fin_cases i
  · simp [Fin.zero_eta]
  · simp only [Fin.mk_one, Pi.smul_apply, Pi.sub_apply, ketPlus_one, ketMinus_one,
      smul_eq_mul, ket1_one, sub_neg_eq_add]
    linear_combination 2 * inv_sqrt_two_sq_complex

private lemma pureProj_ket0_add_pureProj_ket1 :
    pureProj ket0 + pureProj ket1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pureProj_apply, Fin.zero_eta, Fin.mk_one]

private lemma pureProj_ketPlus_add_pureProj_ketMinus :
    pureProj ketPlus + pureProj ketMinus = 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.add_apply, pureProj_apply, ketPlus_zero, ketMinus_zero,
      Complex.star_def, Complex.conj_ofReal, Matrix.one_apply]
    exact inv_sqrt_two_add_self_complex
  · simp [Fin.zero_eta, Fin.mk_one, pureProj_apply]
  · simp [Fin.zero_eta, Fin.mk_one, pureProj_apply]
  · simp only [Fin.mk_one, Matrix.add_apply, pureProj_apply, ketPlus_one, ketMinus_one,
      star_neg, Complex.star_def, Complex.conj_ofReal, neg_mul_neg, Matrix.one_apply]
    exact inv_sqrt_two_add_self_complex

@[simp, grind =]
lemma hadamardU_mul_self : hadamardU * hadamardU = 1 := by
  have h1 : hadamardU * hadamardU = hadamardU * hadamardUᴴ := by rw [hadamardU_conjTranspose]
  rw [h1, hadamardU_def]
  simp only [conjTranspose_add, ketBra_conjTranspose, Matrix.add_mul, Matrix.mul_add,
    ketBra_mul_ketBra, ← innerAmp_def, innerAmp_ket0_ket0, innerAmp_ket0_ket1,
    innerAmp_ket1_ket0, innerAmp_ket1_ket1, one_smul, zero_smul, add_zero, zero_add,
    ← pureProj_def]
  exact pureProj_ketPlus_add_pureProj_ketMinus

@[grind =]
lemma hadamardU_conjTranspose_mul_self : hadamardUᴴ * hadamardU = 1 := by
  rw [hadamardU_conjTranspose, hadamardU_mul_self]

/-- `hadamardU` belongs to canonical `Matrix.unitaryGroup (Fin 2) ℂ`. -/
lemma hadamardU_mem_unitaryGroup : hadamardU ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr hadamardU_conjTranspose_mul_self

/-! ### Controlled-Hadamard Global Unitary $V$ and Evolved States -/

/-- The global two-qubit controlled-Hadamard unitary
$V = |0\rangle\langle 0| \otimes I_2 + |1\rangle\langle 1| \otimes H$ on
$(\mathrm{Fin}\,2 \times \mathrm{Fin}\,2) \to \mathbb{C}$. -/
noncomputable def ex1Unitary : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  pureProj ket0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + pureProj ket1 ⊗ₖ hadamardU

lemma ex1Unitary_def :
    ex1Unitary = pureProj ket0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + pureProj ket1 ⊗ₖ hadamardU := by
  rfl

@[simp, grind =]
lemma ex1Unitary_conjTranspose : ex1Unitaryᴴ = ex1Unitary := by
  rw [ex1Unitary_def, conjTranspose_add, kronecker_conjTranspose, kronecker_conjTranspose,
    pureProj_conjTranspose, pureProj_conjTranspose, conjTranspose_one, hadamardU_conjTranspose]

private lemma pureProj_ket0_mul_pureProj_ket0 : pureProj ket0 * pureProj ket0 = pureProj ket0 := by
  rw [pureProj_def, ketBra_mul_ketBra, ← innerAmp_def, innerAmp_ket0_ket0, one_smul]

private lemma pureProj_ket1_mul_pureProj_ket1 : pureProj ket1 * pureProj ket1 = pureProj ket1 := by
  rw [pureProj_def, ketBra_mul_ketBra, ← innerAmp_def, innerAmp_ket1_ket1, one_smul]

private lemma pureProj_ket0_mul_pureProj_ket1 : pureProj ket0 * pureProj ket1 = 0 := by
  rw [pureProj_def, pureProj_def, ketBra_mul_ketBra, ← innerAmp_def, innerAmp_ket0_ket1, zero_smul]

private lemma pureProj_ket1_mul_pureProj_ket0 : pureProj ket1 * pureProj ket0 = 0 := by
  rw [pureProj_def, pureProj_def, ketBra_mul_ketBra, ← innerAmp_def, innerAmp_ket1_ket0, zero_smul]

@[simp, grind =]
lemma ex1Unitary_mul_self : ex1Unitary * ex1Unitary = 1 := by
  rw [ex1Unitary_def, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    pureProj_ket0_mul_pureProj_ket0, pureProj_ket1_mul_pureProj_ket1,
    pureProj_ket0_mul_pureProj_ket1, pureProj_ket1_mul_pureProj_ket0,
    hadamardU_mul_self, Matrix.mul_one, Matrix.zero_kronecker, Matrix.zero_kronecker,
    add_zero, zero_add, ← Matrix.add_kronecker, pureProj_ket0_add_pureProj_ket1,
    Matrix.one_kronecker_one]

@[grind =]
lemma ex1Unitary_conjTranspose_mul_self : ex1Unitaryᴴ * ex1Unitary = 1 := by
  rw [ex1Unitary_conjTranspose, ex1Unitary_mul_self]

/-- `ex1Unitary` belongs to canonical `Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ`. -/
lemma ex1Unitary_mem_unitaryGroup : ex1Unitary ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr ex1Unitary_conjTranspose_mul_self

lemma ex1Unitary_mulVec_ket0 (v : Fin 2 → ℂ) :
    ex1Unitary *ᵥ vecTensor ket0 v = vecTensor ket0 v := by
  have h0 : pureProj ket0 *ᵥ ket0 = ket0 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta,
      Fin.mk_one]
  have h1 : pureProj ket1 *ᵥ ket0 = 0 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta,
      Fin.mk_one]
  have hzero : vecTensor (0 : Fin 2 → ℂ) (hadamardU *ᵥ v) = 0 := by ext p; simp
  rw [ex1Unitary_def, Matrix.add_mulVec, kroneckerMap_mulVec_vecTensor,
    kroneckerMap_mulVec_vecTensor, h0, h1, Matrix.one_mulVec, hzero, add_zero]

lemma ex1Unitary_mulVec_ket1 (v : Fin 2 → ℂ) :
    ex1Unitary *ᵥ vecTensor ket1 v = vecTensor ket1 (hadamardU *ᵥ v) := by
  have h0 : pureProj ket0 *ᵥ ket1 = 0 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta,
      Fin.mk_one]
  have h1 : pureProj ket1 *ᵥ ket1 = ket1 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta,
      Fin.mk_one]
  have hzero : vecTensor (0 : Fin 2 → ℂ) v = 0 := by ext p; simp
  rw [ex1Unitary_def, Matrix.add_mulVec, kroneckerMap_mulVec_vecTensor,
    kroneckerMap_mulVec_vecTensor, h0, h1, Matrix.one_mulVec, hzero, zero_add]

/-- Forward evolution $V(|0_S\rangle|0_A\rangle) = |0_R\rangle|0_B\rangle$ under the
controlled-Hadamard unitary $V$. -/
@[simp, grind =]
theorem ex1Unitary_mulVec_ket0_ket0 :
    ex1Unitary *ᵥ vecTensor ket0 ket0 = vecTensor ket0 ket0 :=
  ex1Unitary_mulVec_ket0 ket0

/-- Forward evolution $V(|0_S\rangle|1_A\rangle) = |0_R\rangle|1_B\rangle$ under the
controlled-Hadamard unitary $V$. -/
@[simp, grind =]
theorem ex1Unitary_mulVec_ket0_ket1 :
    ex1Unitary *ᵥ vecTensor ket0 ket1 = vecTensor ket0 ket1 :=
  ex1Unitary_mulVec_ket0 ket1

/-- Forward evolution $V(|1_S\rangle|0_A\rangle) = |1_R\rangle|+_B\rangle$ under the
controlled-Hadamard unitary $V$. -/
@[simp, grind =]
theorem ex1Unitary_mulVec_ket1_ket0 :
    ex1Unitary *ᵥ vecTensor ket1 ket0 = vecTensor ket1 ketPlus := by
  rw [ex1Unitary_mulVec_ket1, hadamardU_mulVec_ket0]

/-- Forward evolution $V(|1_S\rangle|1_A\rangle) = |1_R\rangle|-_B\rangle$ under the
controlled-Hadamard unitary $V$. -/
@[simp, grind =]
theorem ex1Unitary_mulVec_ket1_ket1 :
    ex1Unitary *ᵥ vecTensor ket1 ket1 = vecTensor ket1 ketMinus := by
  rw [ex1Unitary_mulVec_ket1, hadamardU_mulVec_ket1]

/-- Initial system state $|\phi_S(r)\rangle = \sqrt{1-r}|0_S\rangle + \sqrt{r}|1_S\rangle$. -/
noncomputable def ex1InitS (r : ℝ) : Fin 2 → ℂ :=
  ((√(1 - r) : ℝ) : ℂ) • ket0 + ((√r : ℝ) : ℂ) • ket1

lemma ex1InitS_def (r : ℝ) :
    ex1InitS r = ((√(1 - r) : ℝ) : ℂ) • ket0 + ((√r : ℝ) : ℂ) • ket1 := by rfl

@[simp, grind =] lemma ex1InitS_zero (r : ℝ) : ex1InitS r 0 = ((√(1 - r) : ℝ) : ℂ) := by
  simp [ex1InitS]
@[simp, grind =] lemma ex1InitS_one (r : ℝ) : ex1InitS r 1 = ((√r : ℝ) : ℂ) := by
  simp [ex1InitS]

lemma innerAmp_ex1InitS_self {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    innerAmp (ex1InitS r) (ex1InitS r) = 1 := by
  simp only [innerAmp_def, dotProduct, Fin.sum_univ_two, Pi.star_apply, ex1InitS_zero,
    ex1InitS_one, Complex.star_def, Complex.conj_ofReal]
  norm_cast
  rw [Real.mul_self_sqrt (sub_nonneg.mpr hr1), Real.mul_self_sqrt hr0, sub_add_cancel]

/-- Initial composite system-apparatus state $|\phi_S(r)\rangle|0_A\rangle$ of Example 1. -/
noncomputable def ex1InitSA (r : ℝ) : Fin 2 × Fin 2 → ℂ :=
  vecTensor (ex1InitS r) ket0

lemma ex1InitSA_def (r : ℝ) : ex1InitSA r = vecTensor (ex1InitS r) ket0 := by rfl

/-- Evolved composite state $|\phi_{RB}(r)\rangle = V(|\phi_S(r)\rangle|0_A\rangle)$. -/
noncomputable def ex1FinalRB (r : ℝ) : Fin 2 × Fin 2 → ℂ :=
  ex1Unitary *ᵥ ex1InitSA r

lemma ex1FinalRB_def (r : ℝ) : ex1FinalRB r = ex1Unitary *ᵥ ex1InitSA r := by rfl

/-- Decomposition $|\phi_{RB}(r)\rangle = \sqrt{1-r}|0_R\rangle|0_B\rangle +
\sqrt{r}|1_R\rangle|+_B\rangle$ of the evolved state under $V$. -/
theorem ex1FinalRB_eq_ket0_ketPlus (r : ℝ) :
    ex1FinalRB r =
      ((√(1 - r) : ℝ) : ℂ) • vecTensor ket0 ket0 +
        ((√r : ℝ) : ℂ) • vecTensor ket1 ketPlus := by
  rw [ex1FinalRB_def, ex1InitSA_def, ex1InitS_def, vecTensor_add_left, vecTensor_smul_left,
    vecTensor_smul_left, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    ex1Unitary_mulVec_ket0_ket0, ex1Unitary_mulVec_ket1_ket0]

/-- Computational-basis decomposition $|\phi_{RB}(r)\rangle = (\sqrt{1-r}|0_R\rangle +
\sqrt{r/2}|1_R\rangle)|0_B\rangle + \sqrt{r/2}|1_R\rangle|1_B\rangle$ for $0 \le r$. -/
theorem ex1FinalRB_eq_computational {r : ℝ} (hr : 0 ≤ r) :
    ex1FinalRB r =
      vecTensor (((√(1 - r) : ℝ) : ℂ) • ket0 + ((√(r / 2) : ℝ) : ℂ) • ket1) ket0 +
        ((√(r / 2) : ℝ) : ℂ) • vecTensor ket1 ket1 := by
  have hsqrt : ((√r : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = ((√(r / 2) : ℝ) : ℂ) := by
    norm_cast; rw [mul_one_div, ← Real.sqrt_div hr]
  rw [ex1FinalRB_eq_ket0_ketPlus, ketPlus_def, vecTensor_smul_right, smul_smul, hsqrt,
    vecTensor_add_right, smul_add, vecTensor_add_left, vecTensor_smul_left, vecTensor_smul_left,
    add_assoc]

/-! ### Asymmetric Local Prediction vs. Inference & CCR vs. QCR -/

/-- Under the controlled-Hadamard evolution $V$ with ancilla $|0_A\rangle$, $|0_S\rangle$
deterministically predicts $|0_B\rangle$ across subsystems. -/
theorem ex1_predicts_ket0_ket0 :
    PredictsDeterministically (isoChannel ex1Unitary)
        (pureProj (vecTensor ket0 ket0)) (pureProj (vecTensor ket0 ket0)) ∧
      PredictsCrossSystem (Equiv.refl (Fin 2)) (isoChannel ex1Unitary) ket0
        (pureProj ket0) (pureProj (vecTensor ket0 ket0)) (pureProj ket0) := by
  have h0 : star ket0 ⬝ᵥ ket0 = 1 := by rw [← innerAmp_def, innerAmp_ket0_ket0]
  exact ⟨predictsDeterministically_pureProj_of_mulVec_eq ex1Unitary
      ex1Unitary_mulVec_ket0_ket0.symm,
    predictsCrossSystem_of_mulVec_eq ex1Unitary ket0 ex1Unitary_mulVec_ket0_ket0 rfl h0 h0⟩

/-- Under the controlled-Hadamard evolution $V$ with ancilla $|0_A\rangle$, $|1_S\rangle$
deterministically predicts $|+_B\rangle$ across subsystems. -/
theorem ex1_predicts_ket1_ketPlus :
    PredictsDeterministically (isoChannel ex1Unitary)
        (pureProj (vecTensor ket1 ket0)) (pureProj (vecTensor ket1 ketPlus)) ∧
      PredictsCrossSystem (Equiv.refl (Fin 2)) (isoChannel ex1Unitary) ket0
        (pureProj ket1) (pureProj (vecTensor ket1 ketPlus)) (pureProj ketPlus) := by
  have h1 : star ket1 ⬝ᵥ ket1 = 1 := by rw [← innerAmp_def, innerAmp_ket1_ket1]
  have hp : star ketPlus ⬝ᵥ ketPlus = 1 := by rw [← innerAmp_def, innerAmp_ketPlus_ketPlus]
  exact ⟨predictsDeterministically_pureProj_of_mulVec_eq ex1Unitary
      ex1Unitary_mulVec_ket1_ket0.symm,
    predictsCrossSystem_of_mulVec_eq ex1Unitary ket0 ex1Unitary_mulVec_ket1_ket0 rfl h1 hp⟩

/-- For $0 < r$, a local observation of $|0_B\rangle$ on $|\phi_{RB}(r)\rangle$ collapses $R$ to
the superposition proportional to $\sqrt{1-r}|0_R\rangle + \sqrt{r/2}|1_R\rangle$, whose normalized
post-measurement state does not cross-system infer $|0_S\rangle\langle 0_S|$. -/
theorem ex1_not_infers_ket0_from_ket0B {r : ℝ} (hr0 : 0 < r) :
    let uR : Fin 2 → ℂ := ((√(1 - r) : ℝ) : ℂ) • ket0 + ((√(r / 2) : ℝ) : ℂ) • ket1
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pureProj ket0) *ᵥ ex1FinalRB r = vecTensor uR ket0 ∧
      ∀ c : ℂ, ¬ InfersCrossSystem (Equiv.refl (Fin 2)) (isoChannel ex1Unitaryᴴ) ket0
        (pureProj (c • vecTensor uR ket0)) (pureProj ket0) (pureProj ket0) := by
  intro uR
  refine ⟨?_, fun c hinf ↦ ?_⟩
  · rw [ex1FinalRB_eq_computational hr0.le, Matrix.mulVec_add, Matrix.mulVec_smul,
      kroneckerMap_mulVec_vecTensor, kroneckerMap_mulVec_vecTensor, Matrix.one_mulVec,
      Matrix.one_mulVec, pureProj_def, ketBra_mulVec, ketBra_mulVec,
      ← innerAmp_def, ← innerAmp_def, innerAmp_ket0_ket0, innerAmp_ket0_ket1,
      one_smul, zero_smul]
    have hz : vecTensor ket1 (0 : Fin 2 → ℂ) = 0 := by ext p; simp
    rw [hz, smul_zero, add_zero]
  · rw [infersCrossSystem_iff] at hinf
    have htrR := hinf.2.2
    rw [Equiv.coe_refl, submatrix_id_id] at htrR
    have h11 := congrFun (congrFun htrR 1) 1
    simp only [partialTraceRight_apply, Fin.sum_univ_two, pureProj_apply, ket0_one, mul_zero,
      Pi.smul_apply, vecTensor_apply, ket0_zero, uR, Pi.add_apply, ket1_one, smul_eq_mul,
      zero_add, mul_one] at h11
    have hc0 : c ≠ 0 := by
      intro hc
      have hB := hinf.2.1
      have h00 := congrFun (congrFun hB 0) 0
      simp [hc, partialTraceLeft_apply] at h00
    have hr2 : ((√(r / 2) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.mpr (by linarith)
    have hmul : c * ((√(r / 2) : ℝ) : ℂ) ≠ 0 := mul_ne_zero hc0 hr2
    have hprod : (c * ((√(r / 2) : ℝ) : ℂ)) * star (c * ((√(r / 2) : ℝ) : ℂ)) = 0 := by
      simpa [star_mul', mul_assoc] using h11.symm
    exact (mul_eq_zero.mp hprod).elim hmul (star_eq_zero.mp · |> hmul)

/-- For $r < 1$, a local observation of $|+_B\rangle$ on $|\phi_{RB}(r)\rangle$ collapses $R$ to a
nontrivial superposition $\frac{\sqrt{1-r}}{\sqrt{2}}|0_R\rangle + \sqrt{r}|1_R\rangle$, whose
normalized post-measurement state does not cross-system infer $|1_S\rangle\langle 1_S|$. -/
theorem ex1_not_infers_ket1_from_ketPlusB {r : ℝ} (hr1 : r < 1) :
    let wR : Fin 2 → ℂ :=
      (((√(1 - r) * (1 / √2)) : ℝ) : ℂ) • ket0 + ((√r : ℝ) : ℂ) • ket1
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pureProj ketPlus) *ᵥ ex1FinalRB r =
        vecTensor wR ketPlus ∧
      ∀ c : ℂ, ¬ InfersCrossSystem (Equiv.refl (Fin 2)) (isoChannel ex1Unitaryᴴ) ket0
        (pureProj (c • vecTensor wR ketPlus)) (pureProj ketPlus) (pureProj ket1) := by
  intro wR
  refine ⟨?_, fun c hinf ↦ ?_⟩
  · rw [ex1FinalRB_eq_ket0_ketPlus, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      kroneckerMap_mulVec_vecTensor, kroneckerMap_mulVec_vecTensor, Matrix.one_mulVec,
      Matrix.one_mulVec, pureProj_def, ketBra_mulVec, ketBra_mulVec,
      ← innerAmp_def, ← innerAmp_def, innerAmp_ketPlus_ketPlus, one_smul]
    have hp0 : innerAmp ketPlus ket0 = ((1 / √2 : ℝ) : ℂ) := by
      simp [innerAmp_def, dotProduct, Fin.sum_univ_two]
    rw [hp0, vecTensor_smul_right, smul_smul, ← vecTensor_smul_left, ← vecTensor_smul_left,
      ← vecTensor_add_left]
    congr 2
    push_cast; rfl
  · rw [infersCrossSystem_iff] at hinf
    have htrR := hinf.2.2
    rw [Equiv.coe_refl, submatrix_id_id] at htrR
    have hc0 : c ≠ 0 := by
      intro hc
      have hB := hinf.2.1
      have hB0 := congrFun (congrFun hB 0) 0
      simp only [hc, zero_smul, pureProj_apply, Pi.zero_apply, zero_mul, partialTraceLeft_apply,
        Fin.sum_univ_two, add_zero, ketPlus_zero, Complex.star_def, Complex.conj_ofReal] at hB0
      have hne : ((1 / √2 : ℝ) : ℂ) ≠ 0 :=
        by exact_mod_cast one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
      exact mul_ne_zero hne hne hB0
    have hw0 : wR 0 ≠ 0 := by
      simp only [wR, Pi.add_apply, Pi.smul_apply, ket0_zero, ket1_zero, smul_eq_mul, mul_one,
        mul_zero, add_zero]
      exact_mod_cast mul_ne_zero (Real.sqrt_ne_zero'.mpr (by linarith))
        (one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
    have hp_norm : star ketPlus ⬝ᵥ ketPlus = 1 := by
      rw [← innerAmp_def, innerAmp_ketPlus_ketPlus]
    have hsc : pureProj (c • vecTensor wR ketPlus) = pureProj (vecTensor (c • wR) ketPlus) := by
      rw [vecTensor_smul_left]
    rw [hsc, partialTraceRight_pureProj_vecTensor hp_norm] at htrR
    have hcw0 : (c • wR) 0 ≠ 0 := mul_ne_zero hc0 hw0
    exact pureProj_ne_of_apply_eq_zero (i := 0) hcw0 (by simp) htrR.symm

/-- Classical transition probability $P(0_R 0_B | 0_S 0_A) = 1$ under $V$. -/
theorem ex1_bornProb_transition_ket0_ket0 :
    bornProb (vecTensor ket0 ket0) (ex1Unitary *ᵥ vecTensor ket0 ket0) = 1 := by
  rw [ex1Unitary_mulVec_ket0_ket0, bornProb_vecTensor, bornProb_def, innerAmp_ket0_ket0,
    Complex.normSq_one, mul_one]

/-- Classical transition probability $P(0_R 1_B | 0_S 1_A) = 1$ under $V$. -/
theorem ex1_bornProb_transition_ket0_ket1 :
    bornProb (vecTensor ket0 ket1) (ex1Unitary *ᵥ vecTensor ket0 ket1) = 1 := by
  rw [ex1Unitary_mulVec_ket0_ket1, bornProb_vecTensor, bornProb_def, bornProb_def,
    innerAmp_ket0_ket0, innerAmp_ket1_ket1, Complex.normSq_one, mul_one]

/-- Classical transition probability $P(1_R 0_B | 1_S 0_A) = 1/2$ under $V$. -/
theorem ex1_bornProb_transition_ket1_ket0_to_ket1_ket0 :
    bornProb (vecTensor ket1 ket0) (ex1Unitary *ᵥ vecTensor ket1 ket0) = 1 / 2 := by
  rw [ex1Unitary_mulVec_ket1_ket0, bornProb_vecTensor, bornProb_def, bornProb_def,
    innerAmp_ket1_ket1, innerAmp_ket0_ketPlus, Complex.normSq_one, one_mul,
    Complex.normSq_ofReal, inv_sqrt_two_sq_real]

/-- Classical transition probability $P(1_R 1_B | 1_S 0_A) = 1/2$ under $V$. -/
theorem ex1_bornProb_transition_ket1_ket0_to_ket1_ket1 :
    bornProb (vecTensor ket1 ket1) (ex1Unitary *ᵥ vecTensor ket1 ket0) = 1 / 2 := by
  rw [ex1Unitary_mulVec_ket1_ket0, bornProb_vecTensor, bornProb_def, bornProb_def,
    innerAmp_ket1_ket1, innerAmp_ket1_ketPlus, Complex.normSq_one, one_mul,
    Complex.normSq_ofReal, inv_sqrt_two_sq_real]

/-- Classical transition probability $P(1_R 0_B | 1_S 1_A) = 1/2$ under $V$. -/
theorem ex1_bornProb_transition_ket1_ket1_to_ket1_ket0 :
    bornProb (vecTensor ket1 ket0) (ex1Unitary *ᵥ vecTensor ket1 ket1) = 1 / 2 := by
  rw [ex1Unitary_mulVec_ket1_ket1, bornProb_vecTensor, bornProb_def, bornProb_def,
    innerAmp_ket1_ket1, innerAmp_ket0_ketMinus, Complex.normSq_one, one_mul,
    Complex.normSq_ofReal, inv_sqrt_two_sq_real]

/-- Classical transition probability $P(1_R 1_B | 1_S 1_A) = 1/2$ under $V$. -/
theorem ex1_bornProb_transition_ket1_ket1_to_ket1_ket1 :
    bornProb (vecTensor ket1 ket1) (ex1Unitary *ᵥ vecTensor ket1 ket1) = 1 / 2 := by
  have hamp : innerAmp ket1 ketMinus = -((1 / √2 : ℝ) : ℂ) := by
    simp [innerAmp_def, dotProduct, Fin.sum_univ_two]
  rw [ex1Unitary_mulVec_ket1_ket1, bornProb_vecTensor, bornProb_def, bornProb_def,
    innerAmp_ket1_ket1, hamp, Complex.normSq_one, one_mul, Complex.normSq_neg,
    Complex.normSq_ofReal, inv_sqrt_two_sq_real]

/-- Initial Born probability $P(1_S 0_A) = r$ for $0 \le r$. -/
theorem ex1_bornProb_init_ket1_ket0 {r : ℝ} (hr : 0 ≤ r) :
    bornProb (vecTensor ket1 ket0) (ex1InitSA r) = r := by
  have hamp : innerAmp ket1 (ex1InitS r) = ((√r : ℝ) : ℂ) := by
    simp [innerAmp_def, dotProduct, Fin.sum_univ_two]
  rw [ex1InitSA_def, bornProb_vecTensor, bornProb_def, bornProb_def, hamp, innerAmp_ket0_ket0,
    Complex.normSq_one, mul_one, Complex.normSq_ofReal, Real.mul_self_sqrt hr]

/-- Final Born probability $P(1_R 1_B) = r / 2$ for $0 \le r$. -/
theorem ex1_bornProb_final_ket1_ket1 {r : ℝ} (hr : 0 ≤ r) :
    bornProb (vecTensor ket1 ket1) (ex1FinalRB r) = r / 2 := by
  have hamp : innerAmp (vecTensor ket1 ket1) (ex1FinalRB r) =
      ((√r : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) := by
    rw [ex1FinalRB_eq_ket0_ketPlus]
    simp [innerAmp_def, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [bornProb_def, hamp, ← Complex.ofReal_mul, Complex.normSq_ofReal]
  calc
    (√r * (1 / √2)) * (√r * (1 / √2)) = (√r * √r) * ((1 / √2) * (1 / √2)) := by ring
    _ = r / 2 := by rw [Real.mul_self_sqrt hr, inv_sqrt_two_sq_real]; ring

/-- Classical Bayes' retrodiction in Example 1: for $0 < r$,
$P(1_S 0_A | 1_R 1_B) = P(1_R 1_B | 1_S 0_A)\,P(1_S 0_A) / P(1_R 1_B) = 1$. -/
theorem ex1_classicalBayesRetrodiction {r : ℝ} (hr : 0 < r) :
    classicalBayesRetrodiction
      (bornProb (vecTensor ket1 ket1) (ex1Unitary *ᵥ vecTensor ket1 ket0))
      (bornProb (vecTensor ket1 ket0) (ex1InitSA r))
      (bornProb (vecTensor ket1 ket1) (ex1FinalRB r)) = 1 := by
  rw [ex1_bornProb_transition_ket1_ket0_to_ket1_ket1, ex1_bornProb_init_ket1_ket0 hr.le,
    ex1_bornProb_final_ket1_ket1 hr.le, classicalBayesRetrodiction_apply]
  have hr2 : r / 2 ≠ 0 := div_ne_zero hr.ne' (by norm_num)
  rw [show (1 / 2 : ℝ) * r = r / 2 by ring, div_self hr2]

/-- Under CCR, observing $|1_R\rangle|1_B\rangle$ in Example 1 deterministically infers
$|1_S\rangle|0_A\rangle$ for every $0 < r$. -/
theorem ex1_isClassicalDeterministicInference {r : ℝ} (hr : 0 < r) :
    IsClassicalDeterministicInference
      (bornProb (vecTensor ket1 ket1) (ex1Unitary *ᵥ vecTensor ket1 ket0))
      (bornProb (vecTensor ket1 ket0) (ex1InitSA r))
      (bornProb (vecTensor ket1 ket1) (ex1FinalRB r)) := by
  rw [isClassicalDeterministicInference_iff]
  refine ⟨?_, ex1_classicalBayesRetrodiction hr⟩
  rw [ex1_bornProb_final_ket1_ket1 hr.le]
  linarith

/-- Inverse action $V^\dagger(|1_R\rangle|1_B\rangle) = |1_S\rangle|-_A\rangle$ of $V^\dagger$. -/
@[grind =]
theorem ex1Unitary_conjTranspose_mulVec_ket1_ket1 :
    ex1Unitaryᴴ *ᵥ vecTensor ket1 ket1 = vecTensor ket1 ketMinus := by
  rw [ex1Unitary_conjTranspose, ex1Unitary_mulVec_ket1_ket1]

/-- In Example 1, $V^\dagger(|1_R\rangle|1_B\rangle) \neq |1_S\rangle|0_A\rangle$. -/
theorem ex1Unitary_conjTranspose_mulVec_ket1_ket1_ne :
    ex1Unitaryᴴ *ᵥ vecTensor ket1 ket1 ≠ vecTensor ket1 ket0 := by
  rw [ex1Unitary_conjTranspose_mulVec_ket1_ket1]
  intro h
  have h1 := congrFun h (1, 1)
  simp only [vecTensor_apply, ket1_one, ketMinus_one, one_mul, ket0_one] at h1
  have hne : ((1 / √2 : ℝ) : ℂ) ≠ 0 :=
    by exact_mod_cast one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  exact hne (neg_eq_zero.mp h1)

/-- Quantum Bayes' rule refutation in Example 1:
$\mathrm{Tr}_{RB}[\mathcal{P}_{SA|RB}^{V^\dagger} \star (|1_R\rangle\langle 1_R| \otimes
|1_B\rangle\langle 1_B|)] \neq |1_S\rangle\langle 1_S| \otimes |0_A\rangle\langle 0_A|$. -/
theorem ex1_partialTraceRight_condStateBwd_ne :
    Matrix.partialTraceRight
      (starProdRight (condStateBwd (isoChannel ex1Unitaryᴴ))
        (pureProj (vecTensor ket1 ket1))) ≠
      pureProj (vecTensor ket1 ket0) := by
  rw [partialTraceRight_starProdRight_condStateBwd_pureProj,
    ex1Unitary_conjTranspose_mulVec_ket1_ket1]
  refine pureProj_ne_of_apply_eq_zero (i := (1, 1)) ?_ (by simp)
  simp only [vecTensor_apply, ket1_one, ketMinus_one, one_mul, neg_ne_zero]
  exact_mod_cast one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))

/-- Under QCR, $|1_R\rangle|1_B\rangle$ in Example 1 neither deterministically infers
$|1_S\rangle|0_A\rangle$ globally nor cross-system infers $|1_S\rangle$ from $|1_B\rangle$. -/
theorem ex1_not_infersDeterministically :
    ¬ InfersDeterministically (isoChannel ex1Unitaryᴴ)
        (pureProj (vecTensor ket1 ket1)) (pureProj (vecTensor ket1 ket0)) ∧
      ¬ InfersCrossSystem (Equiv.refl (Fin 2)) (isoChannel ex1Unitaryᴴ) ket0
        (pureProj (vecTensor ket1 ket1)) (pureProj ket1) (pureProj ket1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [infersDeterministically_iff] at h
    exact ex1_partialTraceRight_condStateBwd_ne h.symm
  · rw [infersCrossSystem_iff] at h
    apply ex1_partialTraceRight_condStateBwd_ne
    rw [← h.1, pureProj_vecTensor]

/-- Born overlap probability $|\langle 1_S 0_A | V^\dagger | 1_R 1_B \rangle|^2 = 1/2$. -/
theorem ex1_bornProb_bwd_ket1_ket0 :
    bornProb (vecTensor ket1 ket0) (ex1Unitaryᴴ *ᵥ vecTensor ket1 ket1) = 1 / 2 := by
  rw [ex1Unitary_conjTranspose_mulVec_ket1_ket1, bornProb_vecTensor, bornProb_def, bornProb_def,
    innerAmp_ket1_ket1, innerAmp_ket0_ketMinus, Complex.normSq_one, one_mul,
    Complex.normSq_ofReal, inv_sqrt_two_sq_real]

end Papers.arxiv_2207_08623
