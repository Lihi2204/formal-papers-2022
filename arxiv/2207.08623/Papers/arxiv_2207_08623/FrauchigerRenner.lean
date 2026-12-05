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

public import Papers.arxiv_2207_08623.Example1

/-!
# Frauchiger–Renner's Paradox and Quantum Causal Relations (`arXiv:2207.08623v1`)

This module formalizes Section 4 of Mohit Lal Bera and Manabendra Nath Bera, *Quantum Bayes' Rule
Affirms Consistency in Measurement Inferences in Quantum Mechanics* (`arXiv:2207.08623v1`), proved
under standard Lean axioms:

1. Step (F0) initial qubit state $|\psi_R\rangle$ (`frInitR`), the two-stage step-(F1) isometry
   $V_1 = V_1^{(2)} \circ V_1^{(1)}$ (`frStage1V1`, `frStage2V1`, `frIsometryV1`,
   `frIsometryV1_eq_comp`), and the step-(F1) composite state $|\psi_{\bar{L}S}\rangle$
   (`frStateLS`, `frStateLS_eq_s1_1`, `frStateLS_eq_s1_2`).
2. Step (F2) Hadamard unitary $V_2$ (`frUnitaryV2`), global evolution $I_{\bar{L}} \otimes V_2$
   (`frGlobalV2`), and final state $|\psi_{\bar{L}L}\rangle$ (`frStateLL`, `frStateLL_eq_s2`).
3. Arguments (A1)–(A6) (`fr_arg_A1`, `fr_arg_A2`, `fr_isClassicalDeterministicInference`,
   `fr_args_A4_A5`, `fr_arg_A6`) and the classical Bayes' retrodiction
   $P(\bar{t}_{\bar{L}}\downarrow_S \mid \bar{t}_{\bar{L}}\uparrow_S) = 1$
   (`fr_classicalBayesRetrodiction`), contrasted with the quantum Bayes' rule refutation of (A3)
   (`fr_partialTraceRight_condStateBwd_ne`, `fr_not_infersDeterministically`), the step-(F2) action
   on the retrodicted cause $|\bar{t}_{\bar{L}}\rangle|\leftarrow_S\rangle$
   (`frGlobalV2_mulVec_ket1_ketMinus`, `fr_vecTensor_ket1_ket1_eq_superposition`), and full
   coherent superposition recovery (`fr_coherent_superposition_recovery`).

## Main declarations

* `Papers.arxiv_2207_08623.frInitR`, `Papers.arxiv_2207_08623.frStage1V1`,
  `Papers.arxiv_2207_08623.frStage2V1`, `Papers.arxiv_2207_08623.frIsometryV1`,
  `Papers.arxiv_2207_08623.frIsometryV1_eq_comp`: step-(F0) state and two-stage step-(F1)
  isometry.
* `Papers.arxiv_2207_08623.frStateLS`, `Papers.arxiv_2207_08623.frStateLS_eq_s1_1`,
  `Papers.arxiv_2207_08623.frStateLS_eq_s1_2`, `Papers.arxiv_2207_08623.frStateLL`,
  `Papers.arxiv_2207_08623.frStateLL_eq_s2`: step-(F1) and step-(F2) composite states.
* `Papers.arxiv_2207_08623.fr_arg_A1`, `Papers.arxiv_2207_08623.fr_arg_A2`,
  `Papers.arxiv_2207_08623.fr_classicalBayesRetrodiction`,
  `Papers.arxiv_2207_08623.fr_isClassicalDeterministicInference`,
  `Papers.arxiv_2207_08623.fr_args_A4_A5`, `Papers.arxiv_2207_08623.fr_arg_A6`: CCR paradox
  arguments (A1)–(A6).
* `Papers.arxiv_2207_08623.fr_partialTraceRight_condStateBwd_ne`,
  `Papers.arxiv_2207_08623.fr_not_infersDeterministically`,
  `Papers.arxiv_2207_08623.frGlobalV2_mulVec_ket1_ketMinus`,
  `Papers.arxiv_2207_08623.fr_vecTensor_ket1_ket1_eq_superposition`,
  `Papers.arxiv_2207_08623.fr_coherent_superposition_recovery`: QCR resolution.

## Source correspondence

* `QuantumBayesTheorem_arXiv_V24.tex`, Section 4, Eq. (23) (, line 283): `frInitR`,
  `innerAmp_frInitR_self`.
* `QuantumBayesTheorem_arXiv_V24.tex`, Section 4, Eqs. (24)–(26) (,
  , lines 287–296): `frIsometryV1`, `frStateLS_eq_s1_1`, `frStateLS_eq_s1_2`,
  `fr_ket0_eq_ketPlus_add_ketMinus`, `fr_ket1_eq_ketPlus_sub_ketMinus`.
* `QuantumBayesTheorem_arXiv_V24.tex`, Section 4, Eqs. (27)–(28) (, lines 299–306):
  `frUnitaryV2`, `frGlobalV2`, `frStateLL_eq_s2`.
* `QuantumBayesTheorem_arXiv_V24.tex`, Section 4, arguments (A1)–(A6), Eqs. (29)–(31), and QCR
  resolution (lines 307–330): `fr_arg_A1`, `fr_arg_A2`, `fr_classicalBayesRetrodiction`,
  `fr_isClassicalDeterministicInference`, `fr_args_A4_A5`, `fr_arg_A6`,
  `frStage2V1_conjTranspose_mulVec_ket1_ket1`, `fr_partialTraceRight_condStateBwd_ne`,
  `fr_not_infersDeterministically`, `fr_bornProb_bwd_ket1_ket0`,
  `frGlobalV2_mulVec_ket1_ketMinus`, `fr_vecTensor_ket1_ket1_eq_superposition`,
  `fr_coherent_superposition_recovery`.

## Formalization Notes

* In Section 4 (line 330 of `arXiv:2207.08623v1`), the closing sentence writes that the coherent
  superposition $|\psi_{\bar{L}S}\rangle$ yields $|\bar{o}_{\bar{L}}\rangle|o_L\rangle$ with
  probability $1/12$ "upon application of $V_2 \circ V_1^{(2)\dagger}$", omitting the forward
  re-evolution $V_1^{(2)}$ between the QCR cause-recovery $(V_1^{(2)})^\dagger$ and step (F2)
  ($I_{\bar{L}} \otimes V_2$). Applying $(I_{\bar{L}} \otimes V_2) \circ V_1^{(2)} \circ
  (V_1^{(2)})^\dagger = I_{\bar{L}} \otimes V_2$ recovers $|\psi_{\bar{L}L}\rangle$ with
  $P(\bar{o}_{\bar{L}} o_L) = 1/12$ (`fr_coherent_superposition_recovery`), whereas the literal
  product $(I_{\bar{L}} \otimes V_2)\,(V_1^{(2)})^\dagger |\psi_{\bar{L}S}\rangle$ has Born
  probability $(\sqrt{2} - 1)^2 / 12 \neq 1/12$ (proved in `Errata.lean` and documented in
  `README.md#formalization-notes`).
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

/-! ### Step (F0) and Basis Relations -/

/-- Basis relation $|\bar{h}_{\bar{L}}\rangle = \frac{1}{\sqrt{2}}(|\bar{f}_{\bar{L}}\rangle +
|\bar{o}_{\bar{L}}\rangle)$ for $|0\rangle$ in terms of $|+\rangle$ and $|-\rangle$. -/
lemma fr_ket0_eq_ketPlus_add_ketMinus :
    ket0 = ((1 / √2 : ℝ) : ℂ) • (ketPlus + ketMinus) := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, ket0_zero, Pi.smul_apply, Pi.add_apply, ketPlus_zero, ketMinus_zero,
      smul_eq_mul]
    linear_combination -2 * inv_sqrt_two_sq_complex
  · simp

/-- Basis relation $|\bar{t}_{\bar{L}}\rangle = \frac{1}{\sqrt{2}}(|\bar{f}_{\bar{L}}\rangle -
|\bar{o}_{\bar{L}}\rangle)$ for $|1\rangle$ in terms of $|+\rangle$ and $|-\rangle$. -/
lemma fr_ket1_eq_ketPlus_sub_ketMinus :
    ket1 = ((1 / √2 : ℝ) : ℂ) • (ketPlus - ketMinus) := by
  ext i
  fin_cases i
  · simp
  · simp only [Fin.mk_one, ket1_one, Pi.smul_apply, Pi.sub_apply, ketPlus_one, ketMinus_one,
      smul_eq_mul, sub_neg_eq_add]
    linear_combination -2 * inv_sqrt_two_sq_complex

/-- Step (F0): initial state $|\psi_R\rangle = \frac{1}{\sqrt{3}}|h_R\rangle +
\sqrt{\frac{2}{3}}|t_R\rangle$ of qubit $R$ in the Frauchiger–Renner setup. -/
noncomputable def frInitR : Fin 2 → ℂ :=
  ((1 / √3 : ℝ) : ℂ) • ket0 + ((√(2 / 3) : ℝ) : ℂ) • ket1

lemma frInitR_def :
    frInitR = ((1 / √3 : ℝ) : ℂ) • ket0 + ((√(2 / 3) : ℝ) : ℂ) • ket1 := by rfl

@[simp, grind =]
lemma frInitR_zero : frInitR 0 = ((1 / √3 : ℝ) : ℂ) := by simp [frInitR]

@[simp, grind =]
lemma frInitR_one : frInitR 1 = ((√(2 / 3) : ℝ) : ℂ) := by simp [frInitR]

/-- Normalization $\langle\psi_R|\psi_R\rangle = 1$ of `frInitR`. -/
lemma innerAmp_frInitR_self : innerAmp frInitR frInitR = 1 := by
  simp only [innerAmp_def, dotProduct, Fin.sum_univ_two, Pi.star_apply, frInitR_zero,
    frInitR_one, Complex.star_def, Complex.conj_ofReal]
  norm_cast
  rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt (by norm_num)]
  norm_num

/-! ### Step (F1): Two-Stage Isometry $V_1 = V_1^{(2)} \circ V_1^{(1)}$ -/

/-- Stage-1 embedding isometry $V_1^{(1)} : \mathcal{H}_R \to \mathcal{H}_{\bar{L}} \otimes
\mathcal{H}_S$ of step (F1), mapping $|h_R\rangle \mapsto |\bar{h}_{\bar{L}}\rangle
|\downarrow_S\rangle$ and $|t_R\rangle \mapsto |\bar{t}_{\bar{L}}\rangle|\downarrow_S\rangle$. -/
def frStage1V1 : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  ketBra (vecTensor ket0 ket0) ket0 + ketBra (vecTensor ket1 ket0) ket1

lemma frStage1V1_def :
    frStage1V1 = ketBra (vecTensor ket0 ket0) ket0 + ketBra (vecTensor ket1 ket0) ket1 := by rfl

/-- Action of $V_1^{(1)}$ on any single-qubit state $|\psi_R\rangle$:
$V_1^{(1)}|\psi_R\rangle = |\psi_{\bar{L}}\rangle|\downarrow_S\rangle$. -/
@[simp, grind =]
lemma frStage1V1_mulVec (ψ : Fin 2 → ℂ) :
    frStage1V1 *ᵥ ψ = vecTensor ψ ket0 := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [frStage1V1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one]

/-- Stage-1 isometry property $(V_1^{(1)})^\dagger V_1^{(1)} = I_2$. -/
@[simp, grind =]
lemma frStage1V1_conjTranspose_mul_self : frStage1V1ᴴ * frStage1V1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frStage1V1, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.zero_eta, Fin.mk_one]

/-- Stage-2 unitary $V_1^{(2)}$ on $\mathcal{H}_{\bar{L}} \otimes \mathcal{H}_S$ in step (F1),
sending $|\bar{h}_{\bar{L}}\rangle|\downarrow_S\rangle \mapsto
|\bar{h}_{\bar{L}}\rangle|\downarrow_S\rangle$ and $|\bar{t}_{\bar{L}}\rangle|\downarrow_S\rangle
\mapsto |\bar{t}_{\bar{L}}\rangle|\rightarrow_S\rangle$. -/
noncomputable def frStage2V1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ex1Unitary

lemma frStage2V1_def : frStage2V1 = ex1Unitary := by rfl

@[simp, grind =]
lemma frStage2V1_conjTranspose : frStage2V1ᴴ = frStage2V1 :=
  ex1Unitary_conjTranspose

@[simp, grind =]
lemma frStage2V1_mulVec_ket0_ket0 :
    frStage2V1 *ᵥ vecTensor ket0 ket0 = vecTensor ket0 ket0 :=
  ex1Unitary_mulVec_ket0_ket0

@[simp, grind =]
lemma frStage2V1_mulVec_ket1_ket0 :
    frStage2V1 *ᵥ vecTensor ket1 ket0 = vecTensor ket1 ketPlus :=
  ex1Unitary_mulVec_ket1_ket0

@[simp, grind =]
lemma frStage2V1_mulVec_ket1_ket1 :
    frStage2V1 *ᵥ vecTensor ket1 ket1 = vecTensor ket1 ketMinus :=
  ex1Unitary_mulVec_ket1_ket1

/-- Step (F1) isometry $V_1 : \mathcal{H}_R \to \mathcal{H}_{\bar{L}} \otimes \mathcal{H}_S$,
mapping $|h_R\rangle \mapsto |\bar{h}_{\bar{L}}\rangle|\downarrow_S\rangle$ and
$|t_R\rangle \mapsto |\bar{t}_{\bar{L}}\rangle|\rightarrow_S\rangle$. -/
noncomputable def frIsometryV1 : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  ketBra (vecTensor ket0 ket0) ket0 + ketBra (vecTensor ket1 ketPlus) ket1

lemma frIsometryV1_def :
    frIsometryV1 = ketBra (vecTensor ket0 ket0) ket0 + ketBra (vecTensor ket1 ketPlus) ket1 := by
  rfl

/-- Two-stage factorization $V_1 = V_1^{(2)} \circ V_1^{(1)}$ of the step-(F1) isometry. -/
theorem frIsometryV1_eq_comp : frIsometryV1 = frStage2V1 * frStage1V1 := by
  rw [frIsometryV1_def, frStage1V1_def, Matrix.mul_add, mul_ketBra, mul_ketBra,
    frStage2V1_mulVec_ket0_ket0, frStage2V1_mulVec_ket1_ket0]

@[simp, grind =]
lemma frIsometryV1_mulVec_ket0 :
    frIsometryV1 *ᵥ ket0 = vecTensor ket0 ket0 := by
  rw [frIsometryV1_eq_comp, ← Matrix.mulVec_mulVec, frStage1V1_mulVec,
    frStage2V1_mulVec_ket0_ket0]

@[simp, grind =]
lemma frIsometryV1_mulVec_ket1 :
    frIsometryV1 *ᵥ ket1 = vecTensor ket1 ketPlus := by
  rw [frIsometryV1_eq_comp, ← Matrix.mulVec_mulVec, frStage1V1_mulVec,
    frStage2V1_mulVec_ket1_ket0]

/-- The step-(F1) operator $V_1$ is an isometry: $V_1^\dagger V_1 = I_2$. -/
@[simp, grind =]
lemma frIsometryV1_conjTranspose_mul_self : frIsometryV1ᴴ * frIsometryV1 = 1 := by
  rw [frIsometryV1_eq_comp, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc frStage2V1ᴴ, frStage2V1_def, ex1Unitary_conjTranspose_mul_self,
    Matrix.one_mul, frStage1V1_conjTranspose_mul_self]

/-- The composite state $|\psi_{\bar{L}S}\rangle = V_1|\psi_R\rangle$ after step (F1) in the
Frauchiger–Renner setup. -/
noncomputable def frStateLS : Fin 2 × Fin 2 → ℂ :=
  frIsometryV1 *ᵥ frInitR

lemma frStateLS_def : frStateLS = frIsometryV1 *ᵥ frInitR := by rfl

/-- Step (F1) state $|\psi_{\bar{L}S}\rangle$ comes from applying $V_1^{(2)}$ to
$V_1^{(1)}|\psi_R\rangle$. -/
lemma frStateLS_eq_stage2_mulVec :
    frStateLS = frStage2V1 *ᵥ (frStage1V1 *ᵥ frInitR) := by
  rw [frStateLS_def, frIsometryV1_eq_comp, Matrix.mulVec_mulVec]

private lemma sqrt_two_div_three_mul_inv_sqrt_two :
    ((√(2 / 3) : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = ((1 / √3 : ℝ) : ℂ) := by
  have h : √(2 / 3) * (1 / √2) = 1 / √3 := by
    have hsq : (√(2 / 3) * (1 / √2)) ^ 2 = (1 / √3) ^ 2 := by
      calc
        (√(2 / 3) * (1 / √2)) ^ 2 = (√(2 / 3) * √(2 / 3)) / (√2 * √2) := by ring
        _ = (2 / 3) / 2 := by
          rw [Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt (by norm_num)]
        _ = 1 / 3 := by norm_num
        _ = 1 / (√3 * √3) := by rw [Real.mul_self_sqrt (by norm_num)]
        _ = (1 / √3) ^ 2 := by ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  exact_mod_cast h

private lemma inv_sqrt3_mul_inv_sqrt2 :
    ((1 / √3 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = ((1 / √6 : ℝ) : ℂ) := by
  have h : (1 / √3 : ℝ) * (1 / √2 : ℝ) = 1 / √6 := by
    rw [one_div_mul_one_div, ← Real.sqrt_mul (by norm_num)]
    norm_num
  exact_mod_cast h

private lemma two_mul_inv_sqrt6 :
    (2 : ℂ) * ((1 / √6 : ℝ) : ℂ) = ((√(2 / 3) : ℝ) : ℂ) := by
  have h : (2 : ℝ) * (1 / √6) = √(2 / 3) := by
    have hpos : (0 : ℝ) ≤ 2 * (1 / √6) := by positivity
    rw [← Real.sqrt_sq hpos]
    congr 1
    calc
      (2 * (1 / √6)) ^ 2 = 4 / (√6 * √6) := by ring
      _ = 2 / 3 := by rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  exact_mod_cast h

private lemma inv_sqrt6_mul_inv_sqrt2 :
    ((1 / √6 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = ((1 / √12 : ℝ) : ℂ) := by
  have h : (1 / √6 : ℝ) * (1 / √2 : ℝ) = 1 / √12 := by
    rw [one_div_mul_one_div, ← Real.sqrt_mul (by norm_num)]
    norm_num
  exact_mod_cast h

private lemma inv_sqrt3_mul_inv_two :
    ((1 / √3 : ℝ) : ℂ) * (1 / 2 : ℂ) = ((1 / √12 : ℝ) : ℂ) := by
  calc
    ((1 / √3 : ℝ) : ℂ) * (1 / 2 : ℂ) =
        ((1 / √3 : ℝ) : ℂ) * (((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ)) := by
      rw [inv_sqrt_two_sq_complex]
    _ = ((1 / √6 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) := by
      rw [← mul_assoc, inv_sqrt3_mul_inv_sqrt2]
    _ = ((1 / √12 : ℝ) : ℂ) := inv_sqrt6_mul_inv_sqrt2

/-- Computational-basis decomposition of $|\psi_{\bar{L}S}\rangle$ in step (F1):
$|\psi_{\bar{L}S}\rangle = \frac{1}{\sqrt{3}}(|\bar{h}_{\bar{L}}\rangle|\downarrow_S\rangle +
|\bar{t}_{\bar{L}}\rangle|\downarrow_S\rangle + |\bar{t}_{\bar{L}}\rangle|\uparrow_S\rangle)$. -/
theorem frStateLS_eq_s1_1 :
    frStateLS =
      ((1 / √3 : ℝ) : ℂ) •
        (vecTensor ket0 ket0 + vecTensor ket1 ket0 + vecTensor ket1 ket1) := by
  rw [frStateLS_def, frInitR_def, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    frIsometryV1_mulVec_ket0, frIsometryV1_mulVec_ket1, ketPlus_def, vecTensor_smul_right,
    smul_smul, sqrt_two_div_three_mul_inv_sqrt_two, vecTensor_add_right, ← smul_add, add_assoc]

/-- Decomposition of $|\psi_{\bar{L}S}\rangle$ in step (F1) in the
$\{|\bar{f}_{\bar{L}}\rangle, |\bar{o}_{\bar{L}}\rangle\}$ basis:
$|\psi_{\bar{L}S}\rangle = \sqrt{\frac{2}{3}}|\bar{f}_{\bar{L}}\rangle|\downarrow_S\rangle +
\frac{1}{\sqrt{6}}|\bar{f}_{\bar{L}}\rangle|\uparrow_S\rangle -
\frac{1}{\sqrt{6}}|\bar{o}_{\bar{L}}\rangle|\uparrow_S\rangle$. -/
theorem frStateLS_eq_s1_2 :
    frStateLS =
      ((√(2 / 3) : ℝ) : ℂ) • vecTensor ketPlus ket0 +
        ((1 / √6 : ℝ) : ℂ) • vecTensor ketPlus ket1 -
        ((1 / √6 : ℝ) : ℂ) • vecTensor ketMinus ket1 := by
  rw [frStateLS_eq_s1_1]
  set c2 : ℂ := ((1 / √2 : ℝ) : ℂ)
  set c3 : ℂ := ((1 / √3 : ℝ) : ℂ)
  set c6 : ℂ := ((1 / √6 : ℝ) : ℂ)
  set c23 : ℂ := ((√(2 / 3) : ℝ) : ℂ)
  have h23 : c23 * c2 = c3 := sqrt_two_div_three_mul_inv_sqrt_two
  have h26 : (2 : ℂ) * c6 = c23 := two_mul_inv_sqrt6
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      vecTensor_apply, ket0_zero, ket0_one, ket1_zero, ket1_one, ketPlus_zero, ketPlus_one,
      ketMinus_zero, ketMinus_one, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, sub_zero,
      mul_neg]
  · linear_combination -h23
  · ring
  · linear_combination -h23
  · linear_combination -h23 - c2 * h26

/-! ### Step (F2): Unitary $V_2$ and Final State $|\psi_{\bar{L}L}\rangle$ -/

/-- Step (F2) unitary $V_2 : \mathcal{H}_S \to \mathcal{H}_L$, sending
$|\downarrow_S\rangle \mapsto \frac{1}{\sqrt{2}}(|f_L\rangle + |o_L\rangle)$ and
$|\uparrow_S\rangle \mapsto \frac{1}{\sqrt{2}}(|f_L\rangle - |o_L\rangle)$. -/
noncomputable def frUnitaryV2 : Matrix (Fin 2) (Fin 2) ℂ :=
  hadamardU

lemma frUnitaryV2_def : frUnitaryV2 = hadamardU := by rfl

/-- Action of $V_2$ on $|\downarrow_S\rangle$ and $|\uparrow_S\rangle$. -/
lemma frUnitaryV2_mulVec_basis :
    frUnitaryV2 *ᵥ ket0 = ((1 / √2 : ℝ) : ℂ) • (ket0 + ket1) ∧
      frUnitaryV2 *ᵥ ket1 = ((1 / √2 : ℝ) : ℂ) • (ket0 - ket1) := by
  rw [frUnitaryV2_def, hadamardU_mulVec_ket0, hadamardU_mulVec_ket1, ← ketPlus_def, ← ketMinus_def]
  exact ⟨rfl, rfl⟩

/-- Action of $V_2$ on $|\rightarrow_S\rangle$ and $|\leftarrow_S\rangle$:
$V_2|\rightarrow_S\rangle = |f_L\rangle$ and $V_2|\leftarrow_S\rangle = |o_L\rangle$. -/
lemma frUnitaryV2_mulVec_ketPlus_ketMinus :
    frUnitaryV2 *ᵥ ketPlus = ket0 ∧ frUnitaryV2 *ᵥ ketMinus = ket1 :=
  ⟨hadamardU_mulVec_ketPlus, hadamardU_mulVec_ketMinus⟩

/-- The global step-(F2) unitary $I_{\bar{L}} \otimes V_2$ on $\mathcal{H}_{\bar{L}} \otimes
\mathcal{H}_S$. -/
noncomputable def frGlobalV2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ frUnitaryV2

lemma frGlobalV2_def : frGlobalV2 = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ frUnitaryV2 := by rfl

lemma frGlobalV2_mulVec_vecTensor (u v : Fin 2 → ℂ) :
    frGlobalV2 *ᵥ vecTensor u v = vecTensor u (frUnitaryV2 *ᵥ v) := by
  rw [frGlobalV2_def, kroneckerMap_mulVec_vecTensor, Matrix.one_mulVec]

/-- The final state $|\psi_{\bar{L}L}\rangle = (I_{\bar{L}} \otimes V_2)|\psi_{\bar{L}S}\rangle$
after step (F2) in the Frauchiger–Renner setup. -/
noncomputable def frStateLL : Fin 2 × Fin 2 → ℂ :=
  frGlobalV2 *ᵥ frStateLS

lemma frStateLL_def : frStateLL = frGlobalV2 *ᵥ frStateLS := by rfl

/-- Closed-form expression for the step-(F2) final state $|\psi_{\bar{L}L}\rangle$:
$|\psi_{\bar{L}L}\rangle = \frac{1}{\sqrt{12}}(|\bar{o}_{\bar{L}}\rangle(|o_L\rangle - |f_L\rangle)
+ |\bar{f}_{\bar{L}}\rangle(|o_L\rangle + 3|f_L\rangle))$. -/
theorem frStateLL_eq_s2 :
    frStateLL =
      ((1 / √12 : ℝ) : ℂ) •
        (vecTensor ketMinus (ket1 - ket0) +
          vecTensor ketPlus (ket1 + (3 : ℂ) • ket0)) := by
  rw [frStateLL_def, frStateLS_eq_s1_1, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_add,
    frGlobalV2_mulVec_vecTensor, frGlobalV2_mulVec_vecTensor, frGlobalV2_mulVec_vecTensor,
    frUnitaryV2_def, hadamardU_mulVec_ket0, hadamardU_mulVec_ket1]
  set c3 : ℂ := ((1 / √3 : ℝ) : ℂ)
  set c12 : ℂ := ((1 / √12 : ℝ) : ℂ)
  have h32 : c3 * (1 / 2 : ℂ) = c12 := inv_sqrt3_mul_inv_two
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      vecTensor_apply, ket0_zero, ket0_one, ket1_zero, ket1_one, ketPlus_zero, ketPlus_one,
      ketMinus_zero, ketMinus_one, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, sub_zero,
      zero_sub, mul_neg]
  · linear_combination 2 * ((1 / √2 : ℝ) : ℂ) * h32
  · linear_combination 2 * ((1 / √2 : ℝ) : ℂ) * h32
  · linear_combination 4 * ((1 / √2 : ℝ) : ℂ) * h32
  · ring

/-! ### Paradox Chain (A1)–(A6) and Quantum Bayes' Rule Resolution -/

/-- Argument (A1): in $|\psi_{\bar{L}S}\rangle$, the state $|\bar{o}_{\bar{L}}\rangle$ has zero
overlap with $|\downarrow_S\rangle$ and positive Born probability $1/6$ with
$|\uparrow_S\rangle$. -/
theorem fr_arg_A1 :
    bornProb (vecTensor ketMinus ket0) frStateLS = 0 ∧
      bornProb (vecTensor ketMinus ket1) frStateLS = 1 / 6 := by
  have h1 : innerAmp (vecTensor ketMinus ket0) frStateLS = 0 := by
    rw [frStateLS_eq_s1_2]
    set a := ((√(2 / 3) : ℝ) : ℂ)
    set b := ((1 / √6 : ℝ) : ℂ)
    have h00 : innerAmp (vecTensor ketMinus ket0) (vecTensor ketPlus ket0) = 0 := by
      rw [innerAmp_vecTensor, innerAmp_ketMinus_ketPlus, zero_mul]
    have h01 : innerAmp (vecTensor ketMinus ket0) (vecTensor ketPlus ket1) = 0 := by
      rw [innerAmp_vecTensor, innerAmp_ketMinus_ketPlus, zero_mul]
    have h11 : innerAmp (vecTensor ketMinus ket0) (vecTensor ketMinus ket1) = 0 := by
      rw [innerAmp_vecTensor, innerAmp_ket0_ket1, mul_zero]
    simp only [innerAmp_def, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h00 h01 h11 ⊢
    linear_combination a * h00 + b * h01 - b * h11
  have h2 : innerAmp (vecTensor ketMinus ket1) frStateLS = -((1 / √6 : ℝ) : ℂ) := by
    rw [frStateLS_eq_s1_2]
    set a := ((√(2 / 3) : ℝ) : ℂ)
    set b := ((1 / √6 : ℝ) : ℂ)
    have h00 : innerAmp (vecTensor ketMinus ket1) (vecTensor ketPlus ket0) = 0 := by
      rw [innerAmp_vecTensor, innerAmp_ketMinus_ketPlus, zero_mul]
    have h01 : innerAmp (vecTensor ketMinus ket1) (vecTensor ketPlus ket1) = 0 := by
      rw [innerAmp_vecTensor, innerAmp_ketMinus_ketPlus, zero_mul]
    have h11 : innerAmp (vecTensor ketMinus ket1) (vecTensor ketMinus ket1) = 1 := by
      rw [innerAmp_vecTensor, innerAmp_ketMinus_ketMinus, innerAmp_ket1_ket1, mul_one]
    simp only [innerAmp_def, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h00 h01 h11 ⊢
    linear_combination a * h00 + b * h01 - b * h11
  refine ⟨(bornProb_eq_zero_iff _ _).mpr h1, ?_⟩
  rw [bornProb_def, h2, Complex.normSq_neg, Complex.normSq_ofReal, one_div_mul_one_div,
    Real.mul_self_sqrt (by norm_num)]

/-- Argument (A2): in $|\psi_{\bar{L}S}\rangle$, the state $|\uparrow_S\rangle$ never occurs with
$|\bar{h}_{\bar{L}}\rangle$ and occurs with $|\bar{t}_{\bar{L}}\rangle$ with Born probability
$P(\bar{t}_{\bar{L}}\uparrow_S) = 1/3$. -/
theorem fr_arg_A2 :
    bornProb (vecTensor ket0 ket1) frStateLS = 0 ∧
      bornProb (vecTensor ket1 ket1) frStateLS = 1 / 3 := by
  have h1 : innerAmp (vecTensor ket0 ket1) frStateLS = 0 := by
    rw [frStateLS_eq_s1_1]
    simp [innerAmp_def, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h2 : innerAmp (vecTensor ket1 ket1) frStateLS = ((1 / √3 : ℝ) : ℂ) := by
    rw [frStateLS_eq_s1_1]
    simp [innerAmp_def, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  refine ⟨(bornProb_eq_zero_iff _ _).mpr h1, ?_⟩
  rw [bornProb_def, h2, Complex.normSq_ofReal, one_div_mul_one_div,
    Real.mul_self_sqrt (by norm_num)]

/-- Prior Born probability $P(\bar{t}_{\bar{L}}\downarrow_S) = 2/3$ in the state
$V_1^{(1)}|\psi_R\rangle$ before the application of $V_1^{(2)}$. -/
theorem fr_bornProb_before_stage2 :
    bornProb (vecTensor ket1 ket0) (frStage1V1 *ᵥ frInitR) = 2 / 3 := by
  have hamp : innerAmp (vecTensor ket1 ket0) (frStage1V1 *ᵥ frInitR) = ((√(2 / 3) : ℝ) : ℂ) := by
    rw [frStage1V1_mulVec]
    simp [innerAmp_def, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [bornProb_def, hamp, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]

/-- Classical transition probability
$P(\bar{t}_{\bar{L}}\uparrow_S \mid \bar{t}_{\bar{L}}\downarrow_S) = 1/2$ under $V_1^{(2)}$. -/
theorem fr_bornProb_transition_stage2 :
    bornProb (vecTensor ket1 ket1) (frStage2V1 *ᵥ vecTensor ket1 ket0) = 1 / 2 :=
  ex1_bornProb_transition_ket1_ket0_to_ket1_ket1

/-- Classical Bayes' retrodiction in the Frauchiger–Renner setup:
$P(\bar{t}_{\bar{L}}\downarrow_S \mid \bar{t}_{\bar{L}}\uparrow_S) =
P(\bar{t}_{\bar{L}}\uparrow_S \mid \bar{t}_{\bar{L}}\downarrow_S)\,
P(\bar{t}_{\bar{L}}\downarrow_S) / P(\bar{t}_{\bar{L}}\uparrow_S) = 1$. -/
theorem fr_classicalBayesRetrodiction :
    classicalBayesRetrodiction
      (bornProb (vecTensor ket1 ket1) (frStage2V1 *ᵥ vecTensor ket1 ket0))
      (bornProb (vecTensor ket1 ket0) (frStage1V1 *ᵥ frInitR))
      (bornProb (vecTensor ket1 ket1) frStateLS) = 1 := by
  rw [fr_bornProb_transition_stage2, fr_bornProb_before_stage2, fr_arg_A2.2,
    classicalBayesRetrodiction_apply]
  norm_num

/-- Under the classical causal relation (CCR), observing
$|\bar{t}_{\bar{L}}\rangle|\uparrow_S\rangle$ in $|\psi_{\bar{L}S}\rangle$ deterministically
infers the cause $|\bar{t}_{\bar{L}}\rangle|\downarrow_S\rangle$ in argument (A3). -/
theorem fr_isClassicalDeterministicInference :
    IsClassicalDeterministicInference
      (bornProb (vecTensor ket1 ket1) (frStage2V1 *ᵥ vecTensor ket1 ket0))
      (bornProb (vecTensor ket1 ket0) (frStage1V1 *ᵥ frInitR))
      (bornProb (vecTensor ket1 ket1) frStateLS) := by
  rw [isClassicalDeterministicInference_iff]
  refine ⟨?_, fr_classicalBayesRetrodiction⟩
  rw [fr_arg_A2.2]
  norm_num

/-- Stage-1 deterministic inference $(V_1^{(1)})^\dagger(|\bar{t}_{\bar{L}}\rangle
|\downarrow_S\rangle) = |t_R\rangle$ attributing $|\bar{t}_{\bar{L}}\rangle$ to $|t_R\rangle$ in
$R$. -/
theorem frStage1V1_conjTranspose_mulVec_ket1_ket0 :
    frStage1V1ᴴ *ᵥ vecTensor ket1 ket0 = ket1 := by
  ext i
  fin_cases i <;>
    simp [frStage1V1, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.zero_eta, Fin.mk_one]

/-- Arguments (A4) and (A5): the cause $|t_R\rangle$ evolves under $V_1$ to
$|\bar{t}_{\bar{L}}\rangle|\rightarrow_S\rangle$, and $|\rightarrow_S\rangle$ evolves under $V_2$
to $|f_L\rangle$. -/
theorem fr_args_A4_A5 :
    frIsometryV1 *ᵥ ket1 = vecTensor ket1 ketPlus ∧ frUnitaryV2 *ᵥ ketPlus = ket0 :=
  ⟨frIsometryV1_mulVec_ket1, hadamardU_mulVec_ketPlus⟩

/-- Argument (A6): in the final state $|\psi_{\bar{L}L}\rangle$, the joint outcome
$|\bar{o}_{\bar{L}}\rangle|o_L\rangle$ has Born probability $1/12 \neq 0$. -/
theorem fr_arg_A6 :
    bornProb (vecTensor ketMinus ket1) frStateLL = 1 / 12 := by
  have hamp : innerAmp (vecTensor ketMinus ket1) frStateLL = ((1 / √12 : ℝ) : ℂ) := by
    rw [frStateLL_eq_s2]
    set c12 : ℂ := ((1 / √12 : ℝ) : ℂ)
    have hmm1 : innerAmp (vecTensor ketMinus ket1) (vecTensor ketMinus ket1) = 1 := by
      rw [innerAmp_vecTensor, innerAmp_ketMinus_ketMinus, innerAmp_ket1_ket1, mul_one]
    have hmm0 : innerAmp (vecTensor ketMinus ket1) (vecTensor ketMinus ket0) = 0 := by
      rw [innerAmp_vecTensor, innerAmp_ket0_ket1.symm]
      simp [innerAmp_def, dotProduct, Fin.sum_univ_two]
    have hmp1 : innerAmp (vecTensor ketMinus ket1) (vecTensor ketPlus ket1) = 0 := by
      rw [innerAmp_vecTensor, innerAmp_ketMinus_ketPlus, zero_mul]
    have hmp0 : innerAmp (vecTensor ketMinus ket1) (vecTensor ketPlus ket0) = 0 := by
      rw [innerAmp_vecTensor, innerAmp_ketMinus_ketPlus, zero_mul]
    simp only [innerAmp_def, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
      vecTensor_apply] at hmm1 hmm0 hmp1 hmp0
    simp only [innerAmp_def, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecTensor_apply]
    linear_combination c12 * (hmm1 - hmm0 + hmp1 + (3 : ℂ) * hmp0)
  rw [bornProb_def, hamp, Complex.normSq_ofReal, one_div_mul_one_div,
    Real.mul_self_sqrt (by norm_num)]

/-- Backward action $(V_1^{(2)})^\dagger(|\bar{t}_{\bar{L}}\rangle|\uparrow_S\rangle) =
|\bar{t}_{\bar{L}}\rangle|\leftarrow_S\rangle$ under QCR. -/
theorem frStage2V1_conjTranspose_mulVec_ket1_ket1 :
    frStage2V1ᴴ *ᵥ vecTensor ket1 ket1 = vecTensor ket1 ketMinus :=
  ex1Unitary_conjTranspose_mulVec_ket1_ket1

/-- Non-equality $(V_1^{(2)})^\dagger(|\bar{t}_{\bar{L}}\rangle|\uparrow_S\rangle) \neq
|\bar{t}_{\bar{L}}\rangle|\downarrow_S\rangle$ under QCR. -/
theorem frStage2V1_conjTranspose_mulVec_ket1_ket1_ne :
    frStage2V1ᴴ *ᵥ vecTensor ket1 ket1 ≠ vecTensor ket1 ket0 :=
  ex1Unitary_conjTranspose_mulVec_ket1_ket1_ne

/-- Quantum Bayes' rule refutation of argument (A3):
$\mathrm{Tr}_{\bar{L}S}[\mathcal{P}_{\bar{L}S|\bar{L}S}^{(V_1^{(2)})^\dagger} \star
(|\bar{t}_{\bar{L}}\rangle\langle\bar{t}_{\bar{L}}| \otimes |\uparrow_S\rangle\langle\uparrow_S|)]
\neq |\bar{t}_{\bar{L}}\rangle\langle\bar{t}_{\bar{L}}| \otimes
|\downarrow_S\rangle\langle\downarrow_S|$. -/
theorem fr_partialTraceRight_condStateBwd_ne :
    Matrix.partialTraceRight
      (starProdRight (condStateBwd (isoChannel frStage2V1ᴴ))
        (pureProj (vecTensor ket1 ket1))) ≠
      pureProj (vecTensor ket1 ket0) :=
  ex1_partialTraceRight_condStateBwd_ne

/-- Under QCR, observing $|\bar{t}_{\bar{L}}\rangle|\uparrow_S\rangle$ does not deterministically
infer the cause $|\bar{t}_{\bar{L}}\rangle|\downarrow_S\rangle$. -/
theorem fr_not_infersDeterministically :
    ¬ InfersDeterministically (isoChannel frStage2V1ᴴ)
      (pureProj (vecTensor ket1 ket1)) (pureProj (vecTensor ket1 ket0)) :=
  ex1_not_infersDeterministically.1

/-- The QCR-retrodicted global cause $|\bar{t}_{\bar{L}}\rangle|\leftarrow_S\rangle$ contains
$|\bar{t}_{\bar{L}}\rangle|\downarrow_S\rangle$ with probability $1/2$. -/
theorem fr_bornProb_bwd_ket1_ket0 :
    bornProb (vecTensor ket1 ket0) (frStage2V1ᴴ *ᵥ vecTensor ket1 ket1) = 1 / 2 :=
  ex1_bornProb_bwd_ket1_ket0

/-- Under the step-(F2) evolution $I_{\bar{L}} \otimes V_2$, the QCR-retrodicted global cause
$|\bar{t}_{\bar{L}}\rangle|\leftarrow_S\rangle$ maps to $|\bar{t}_{\bar{L}}\rangle|o_L\rangle$. -/
theorem frGlobalV2_mulVec_ket1_ketMinus :
    frGlobalV2 *ᵥ vecTensor ket1 ketMinus = vecTensor ket1 ket1 := by
  rw [frGlobalV2_mulVec_vecTensor, frUnitaryV2_def, hadamardU_mulVec_ketMinus]

/-- Decomposition $|\bar{t}_{\bar{L}}\rangle|o_L\rangle =
\frac{1}{\sqrt{2}}(|\bar{f}_{\bar{L}}\rangle|o_L\rangle - |\bar{o}_{\bar{L}}\rangle|o_L\rangle)$,
which yields $|\bar{o}_{\bar{L}}\rangle|o_L\rangle$ with nonzero Born probability $1/2$. -/
theorem fr_vecTensor_ket1_ket1_eq_superposition :
    vecTensor ket1 ket1 =
      ((1 / √2 : ℝ) : ℂ) • (vecTensor ketPlus ket1 - vecTensor ketMinus ket1) ∧
    bornProb (vecTensor ketMinus ket1) (frGlobalV2 *ᵥ vecTensor ket1 ketMinus) = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, Pi.sub_apply, vecTensor_apply,
        ket1_zero, ket1_one, ketPlus_zero, ketPlus_one, ketMinus_zero, ketMinus_one,
        smul_eq_mul, mul_one, mul_zero, sub_self, sub_neg_eq_add]
    · linear_combination -2 * inv_sqrt_two_sq_complex
  · rw [frGlobalV2_mulVec_ket1_ketMinus, bornProb_vecTensor, bornProb_def, bornProb_def,
      innerAmp_ket1_ket1, Complex.normSq_one, mul_one]
    have hamp : innerAmp ketMinus ket1 = -((1 / √2 : ℝ) : ℂ) := by
      simp [innerAmp_def, dotProduct, Fin.sum_univ_two]
    rw [hamp, Complex.normSq_neg, Complex.normSq_ofReal, inv_sqrt_two_sq_real]

/-- Coherent superposition resolution of Frauchiger–Renner's paradox under QCR: inverting
$V_1^{(2)}$ on the full superposition $|\psi_{\bar{L}S}\rangle$ recovers the stage-1 cause
$V_1^{(1)}|\psi_R\rangle = |\bar{\psi}_{\bar{L}}\rangle|\downarrow_S\rangle$, and evolving that
cause forward through $(I_{\bar{L}} \otimes V_2) \circ V_1^{(2)}$ recovers
$|\psi_{\bar{L}L}\rangle$ with Born probability $P(\bar{o}_{\bar{L}} o_L) = 1/12$, agreeing with
argument (A6). -/
theorem fr_coherent_superposition_recovery :
    frStage2V1ᴴ *ᵥ frStateLS = frStage1V1 *ᵥ frInitR ∧
      (frGlobalV2 * frStage2V1 * frStage2V1ᴴ) *ᵥ frStateLS = frStateLL ∧
      bornProb (vecTensor ketMinus ket1)
        ((frGlobalV2 * frStage2V1 * frStage2V1ᴴ) *ᵥ frStateLS) = 1 / 12 := by
  have hbwd : frStage2V1ᴴ *ᵥ frStateLS = frStage1V1 *ᵥ frInitR := by
    rw [frStateLS_eq_stage2_mulVec, Matrix.mulVec_mulVec, frStage2V1_def,
      ex1Unitary_conjTranspose_mul_self, Matrix.one_mulVec]
  have hfwd : (frGlobalV2 * frStage2V1 * frStage2V1ᴴ) *ᵥ frStateLS = frStateLL := by
    have hmul1 : frStage2V1 * frStage2V1ᴴ = 1 := by
      rw [frStage2V1_def, ex1Unitary_conjTranspose, ex1Unitary_mul_self]
    rw [Matrix.mul_assoc, hmul1, Matrix.mul_one, frStateLL_def]
  exact ⟨hbwd, hfwd, hfwd.symm ▸ fr_arg_A6⟩

end Papers.arxiv_2207_08623
