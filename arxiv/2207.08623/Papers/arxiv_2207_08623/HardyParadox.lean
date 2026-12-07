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

public import Papers.arxiv_2207_08623.HardySetup

/-!
# Hardy's Nonlocal Paradox Resolution via Quantum Causal Relations (`arXiv:2207.08623v1`)

This module formalizes statements (H0)–(H5), the classical Bayes' retrodiction chain, and the
quantum Bayes' rule resolution of Hardy's nonlocal setup in Section 5 (lines 358–381) of Mohit Lal
Bera and Manabendra Nath Bera, *Quantum Bayes' Rule Affirms Consistency in Measurement Inferences
in Quantum Mechanics* (`arXiv:2207.08623v1`), proved under standard Lean axioms:

1. Statements (H0)–(H5), including zero $|u_M\rangle|u_N\rangle$ Born probability (`hardy_arg_H0`),
   strictly positive $|d_R\rangle|d_S\rangle$ Born probability (`hardy_bornProb_dR_dS`), local
   marginal invariance for (H3) and (H5) (`hardy_local_marginal_N_eq`, `hardy_local_marginal_M_eq`),
   and classical Bayes' retrodictions $P(d_R u_N \mid d_R d_S) = 1$
   (`hardy_classicalBayesRetrodiction`, `hardy_isClassicalDeterministicInference`) and
   $P(u_M d_S \mid d_R d_S) = 1$ (`hardy_classicalBayesRetrodiction_H4`).
2. Quantum Bayes' rule refutations of (H2) and (H4) (`hardy_bwd_N_dR_dS`,
   `hardy_partialTraceRight_condStateBwd_ne`, `hardy_not_infersDeterministically`,
   `hardy_not_infersDeterministically_H4`), global inverse action and $|b|^4$ overlap
   (`hardy_bwd_MN_dR_dS`, `hardy_bornProb_bwd_uM_uN`), full coherent superposition recovery
   (`hardy_full_superposition_recovery`), and a concrete non-degenerate witness
   (`hardy_intended_domain_witness`).

## Main declarations

* `Papers.arxiv_2207_08623.hardy_arg_H0`, `Papers.arxiv_2207_08623.hardy_bornProb_dR_dS`,
  `Papers.arxiv_2207_08623.hardy_local_marginal_N_eq`,
  `Papers.arxiv_2207_08623.hardy_local_marginal_M_eq`,
  `Papers.arxiv_2207_08623.hardy_classicalBayesRetrodiction`,
  `Papers.arxiv_2207_08623.hardy_classicalBayesRetrodiction_H4`: statements (H0)–(H5).
* `Papers.arxiv_2207_08623.hardy_not_infersDeterministically`,
  `Papers.arxiv_2207_08623.hardy_not_infersDeterministically_H4`,
  `Papers.arxiv_2207_08623.hardy_bwd_MN_dR_dS`,
  `Papers.arxiv_2207_08623.hardy_bornProb_bwd_uM_uN`,
  `Papers.arxiv_2207_08623.hardy_full_superposition_recovery`,
  `Papers.arxiv_2207_08623.hardy_intended_domain_witness`: QCR resolution and domain witness.

## Source correspondence

* `QuantumBayesTheorem_arXiv_V24.tex`, Section 5, statements (H0)–(H5), Eq. (34), and QCR
  resolution (lines 358–381): `hardy_arg_H0`, `hardy_bornProb_dR_dS`,
  `hardy_local_marginal_N_eq`, `hardy_local_marginal_M_eq`, `hardy_bornProb_dR_uN`,
  `hardy_bornProb_transition_dR_uN_to_dR_dS`, `hardy_classicalBayesRetrodiction`,
  `hardy_isClassicalDeterministicInference`, `hardy_classicalBayesRetrodiction_H4`,
  `hardy_bwd_N_dR_dS`, `hardy_partialTraceRight_condStateBwd_ne`,
  `hardy_not_infersDeterministically`, `hardy_not_infersDeterministically_H4`,
  `hardy_bwd_MN_dR_dS`, `hardy_bornProb_bwd_uM_uN`, `hardy_full_superposition_recovery`.

## Formalization Notes

* In Section 5 (H1) (line 358 of `arXiv:2207.08623v1`), the probability of observing
  $|d_R\rangle|d_S\rangle$ is printed as $|na^2b^2|$ rather than $|na^2b^2|^2$ (as printed on line
  362; proved in `hardy_bornProb_dR_dS`, counterexample in `Errata.lean` and
  `README.md#formalization-notes`).
* In Section 5 (line 337 of `arXiv:2207.08623v1`), the setup assumes $\alpha, \beta \in
  \mathbb{R}$, $|\alpha| \neq |\beta|$, and $|\alpha|^2 + |\beta|^2 = 1$, leaving the
  non-degeneracy conditions $\alpha \neq 0$ and $\beta \neq 0$ implicit. When $\alpha = 0$ or
  $\beta = 0$, $a = 0$ and $P(d_R d_S) = 0$ (violating (H1), causing division by zero in Eq.
  (34), and collapsing the QCR refutations of (H2) and (H4); see
  `hardy_degenerate_zero_prob_counterexample` in `Errata.lean` and `README.md#formalization-notes`).
-/

public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2207_08623

/-- Statement (H0): the state $|u_M\rangle|u_N\rangle$ has zero Born probability in
$|\psi_{MN}\rangle$. -/
theorem hardy_arg_H0 (α β : ℝ) :
    bornProb (vecTensor ket0 ket0) (hardyStateMN α β) = 0 := by
  rw [bornProb_eq_zero_iff]
  simp [hardyStateMN_def, innerAmp_def, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Statement (H1): the Born probability $P(d_R d_S)$ of observing $|d_R\rangle|d_S\rangle$ in
$|\psi_{RS}\rangle$ equals $(n a^2 b^2)^2$ and is strictly positive under the standing Hardy
assumptions. -/
theorem hardy_bornProb_dR_dS {α β : ℝ} (hα0 : α ≠ 0) (hβ0 : β ≠ 0)
    (hne : |α| ≠ |β|) (hnorm : α ^ 2 + β ^ 2 = 1) :
    bornProb (vecTensor ket1 ket1) (hardyStateRS α β) =
        (hardyNormN α β * hardyParamA α β ^ 2 * hardyParamB α β ^ 2) ^ 2 ∧
      0 < bornProb (vecTensor ket1 ket1) (hardyStateRS α β) := by
  have hamp :
      innerAmp (vecTensor ket1 ket1) (hardyStateRS α β) =
        -((hardyNormN α β * hardyParamA α β ^ 2 * hardyParamB α β ^ 2 : ℝ) : ℂ) := by
    rw [hardyStateRS_eq hne hnorm]
    simp only [innerAmp_def, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
      vecTensor_apply, Pi.smul_apply, Pi.sub_apply, ket1_zero, ket1_one, ket0_zero, ket0_one,
      mul_zero, mul_one, star_zero, star_one, zero_mul, one_mul, smul_eq_mul, zero_add, sub_zero]
    push_cast; ring
  have hprob :
      bornProb (vecTensor ket1 ket1) (hardyStateRS α β) =
        (hardyNormN α β * hardyParamA α β ^ 2 * hardyParamB α β ^ 2) ^ 2 := by
    rw [bornProb_def, hamp, Complex.normSq_neg, Complex.normSq_ofReal, sq]; ring
  refine ⟨hprob, ?_⟩
  rw [hprob]
  obtain ⟨ha, hb, hn⟩ := hardy_params_ne_zero hα0 hβ0 hne hnorm
  exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hn (pow_ne_zero 2 ha)) (pow_ne_zero 2 hb))

/-- Statement (H3) local-marginal invariance: because $U_M \otimes I_N$ acts locally on $M$ without
altering $N$, the reduced density operator of $N$ in $|\psi_{RN}\rangle$ equals that of $N$ in
$|\psi_{MN}\rangle$. -/
theorem hardy_local_marginal_N_eq {α β : ℝ} (hnorm : α ^ 2 + β ^ 2 = 1) :
    Matrix.partialTraceLeft (pureProj (hardyStateRN α β)) =
      Matrix.partialTraceLeft (pureProj (hardyStateMN α β)) := by
  have hU := (hardyLocalU_unitary (hardyParamA_sq_add_hardyParamB_sq hnorm)).1
  rw [hardyStateRN_def, ← isoChannel_pureProj, isoChannel_apply, kronecker_conjTranspose,
    conjTranspose_one, partialTraceLeft_mul_kronecker_one, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, hU, Matrix.mul_one, Matrix.one_kronecker_one, Matrix.one_mul]

/-- Statement (H5) local-marginal invariance: because $I_M \otimes U_N$ acts locally on $N$ without
altering $M$, the reduced density operator of $M$ in $|\psi_{MS}\rangle$ equals that of $M$ in
$|\psi_{MN}\rangle$. -/
theorem hardy_local_marginal_M_eq {α β : ℝ} (hnorm : α ^ 2 + β ^ 2 = 1) :
    Matrix.partialTraceRight (pureProj (hardyStateMS α β)) =
      Matrix.partialTraceRight (pureProj (hardyStateMN α β)) := by
  have hU := (hardyLocalU_unitary (hardyParamA_sq_add_hardyParamB_sq hnorm)).1
  rw [hardyStateMS_def, ← isoChannel_pureProj, isoChannel_apply, kronecker_conjTranspose,
    conjTranspose_one, partialTraceRight_mul_one_kronecker, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, hU, Matrix.one_kronecker_one, Matrix.one_mul]

/-- The Born probability $P(d_R u_N)$ of observing $|d_R\rangle|u_N\rangle$ in $|\psi_{RN}\rangle$
equals $(n a^2 b)^2$. -/
theorem hardy_bornProb_dR_uN {α β : ℝ} (hne : |α| ≠ |β|) (hnorm : α ^ 2 + β ^ 2 = 1) :
    bornProb (vecTensor ket1 ket0) (hardyStateRN α β) =
      (hardyNormN α β * hardyParamA α β ^ 2 * hardyParamB α β) ^ 2 := by
  have hamp :
      innerAmp (vecTensor ket1 ket0) (hardyStateRN α β) =
        ((hardyNormN α β * hardyParamA α β ^ 2 * hardyParamB α β : ℝ) : ℂ) := by
    rw [hardyStateRN_eq hne hnorm]
    simp only [innerAmp_def, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
      vecTensor_apply, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, ket1_zero, ket1_one, ket0_zero,
      ket0_one, mul_zero, mul_one, star_zero, star_one, zero_mul, one_mul, smul_eq_mul, zero_add,
      add_zero, sub_zero]
    push_cast
    ring
  rw [bornProb_def, hamp, Complex.normSq_ofReal, sq]
  ring

/-- The classical transition probability $P(d_R d_S \mid d_R u_N)$ for
$|d_R\rangle|u_N\rangle \xrightarrow{I_R \otimes U_N} |d_R\rangle|d_S\rangle$ equals $b^2$. -/
theorem hardy_bornProb_transition_dR_uN_to_dR_dS (α β : ℝ) :
    bornProb (vecTensor ket1 ket1)
      (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
        hardyLocalU (hardyParamA α β) (hardyParamB α β)) *ᵥ vecTensor ket1 ket0) =
      hardyParamB α β ^ 2 := by
  rw [kroneckerMap_mulVec_vecTensor, Matrix.one_mulVec, hardyLocalU_mulVec_ket0,
    bornProb_vecTensor, bornProb_def, bornProb_def, innerAmp_ket1_ket1, Complex.normSq_one,
    one_mul]
  have hamp :
      innerAmp ket1 ((hardyParamA α β : ℂ) • ket0 - (hardyParamB α β : ℂ) • ket1) =
        -((hardyParamB α β : ℝ) : ℂ) := by
    simp [innerAmp_def, dotProduct, Fin.sum_univ_two]
  rw [hamp, Complex.normSq_neg, Complex.normSq_ofReal, sq]

/-- Classical Bayes' retrodiction for statement (H2):
$P(d_R u_N \mid d_R d_S) = P(d_R d_S \mid d_R u_N)\,P(d_R u_N) / P(d_R d_S) = 1$. -/
theorem hardy_classicalBayesRetrodiction {α β : ℝ} (hα0 : α ≠ 0) (hβ0 : β ≠ 0)
    (hne : |α| ≠ |β|) (hnorm : α ^ 2 + β ^ 2 = 1) :
    classicalBayesRetrodiction
      (bornProb (vecTensor ket1 ket1)
        (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          hardyLocalU (hardyParamA α β) (hardyParamB α β)) *ᵥ vecTensor ket1 ket0))
      (bornProb (vecTensor ket1 ket0) (hardyStateRN α β))
      (bornProb (vecTensor ket1 ket1) (hardyStateRS α β)) = 1 := by
  rw [hardy_bornProb_transition_dR_uN_to_dR_dS, hardy_bornProb_dR_uN hne hnorm,
    (hardy_bornProb_dR_dS hα0 hβ0 hne hnorm).1, classicalBayesRetrodiction_apply]
  obtain ⟨ha, hb, hn⟩ := hardy_params_ne_zero hα0 hβ0 hne hnorm
  have hden : (hardyNormN α β * hardyParamA α β ^ 2 * hardyParamB α β ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hn (pow_ne_zero 2 ha)) (pow_ne_zero 2 hb))
  rw [show hardyParamB α β ^ 2 * (hardyNormN α β * hardyParamA α β ^ 2 * hardyParamB α β) ^ 2 =
      (hardyNormN α β * hardyParamA α β ^ 2 * hardyParamB α β ^ 2) ^ 2 by ring,
    div_self hden]

/-- Under CCR, observing $|d_R\rangle|d_S\rangle$ in $|\psi_{RS}\rangle$ deterministically infers
the cause $|d_R\rangle|u_N\rangle$ in $|\psi_{RN}\rangle$ (statement (H2)). -/
theorem hardy_isClassicalDeterministicInference {α β : ℝ} (hα0 : α ≠ 0) (hβ0 : β ≠ 0)
    (hne : |α| ≠ |β|) (hnorm : α ^ 2 + β ^ 2 = 1) :
    IsClassicalDeterministicInference
      (bornProb (vecTensor ket1 ket1)
        (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          hardyLocalU (hardyParamA α β) (hardyParamB α β)) *ᵥ vecTensor ket1 ket0))
      (bornProb (vecTensor ket1 ket0) (hardyStateRN α β))
      (bornProb (vecTensor ket1 ket1) (hardyStateRS α β)) := by
  rw [isClassicalDeterministicInference_iff]
  exact ⟨(hardy_bornProb_dR_dS hα0 hβ0 hne hnorm).2,
    hardy_classicalBayesRetrodiction hα0 hβ0 hne hnorm⟩

/-- Symmetric CCR retrodiction for statement (H4):
$P(u_M d_S \mid d_R d_S) = P(d_R d_S \mid u_M d_S)\,P(u_M d_S) / P(d_R d_S) = 1$. -/
theorem hardy_classicalBayesRetrodiction_H4 {α β : ℝ} (hα0 : α ≠ 0) (hβ0 : β ≠ 0)
    (hne : |α| ≠ |β|) (hnorm : α ^ 2 + β ^ 2 = 1) :
    IsClassicalDeterministicInference
      (bornProb (vecTensor ket1 ket1)
        ((hardyLocalU (hardyParamA α β) (hardyParamB α β) ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ vecTensor ket0 ket1))
      (bornProb (vecTensor ket0 ket1) (hardyStateMS α β))
      (bornProb (vecTensor ket1 ket1) (hardyStateRS α β)) := by
  have htr :
      bornProb (vecTensor ket1 ket1)
        ((hardyLocalU (hardyParamA α β) (hardyParamB α β) ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ vecTensor ket0 ket1) =
        hardyParamB α β ^ 2 := by
    rw [kroneckerMap_mulVec_vecTensor, Matrix.one_mulVec, hardyLocalU_mulVec_ket0,
      bornProb_vecTensor, bornProb_def (φ := ket1) (ψ := ket1), innerAmp_ket1_ket1,
      Complex.normSq_one, mul_one]
    have hamp :
        innerAmp ket1 ((hardyParamA α β : ℂ) • ket0 - (hardyParamB α β : ℂ) • ket1) =
          -((hardyParamB α β : ℝ) : ℂ) := by
      simp [innerAmp_def, dotProduct, Fin.sum_univ_two]
    rw [bornProb_def, hamp, Complex.normSq_neg, Complex.normSq_ofReal, sq]
  have hprior :
      bornProb (vecTensor ket0 ket1) (hardyStateMS α β) =
        (hardyNormN α β * hardyParamA α β ^ 2 * hardyParamB α β) ^ 2 := by
    have hamp :
        innerAmp (vecTensor ket0 ket1) (hardyStateMS α β) =
          ((hardyNormN α β * hardyParamA α β ^ 2 * hardyParamB α β : ℝ) : ℂ) := by
      rw [hardyStateMS_eq hne hnorm]
      simp only [innerAmp_def, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
        vecTensor_apply, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, ket1_zero, ket1_one, ket0_zero,
        ket0_one, mul_zero, mul_one, star_zero, star_one, zero_mul, one_mul, smul_eq_mul, zero_add,
        add_zero, sub_zero]
      push_cast; ring
    rw [bornProb_def, hamp, Complex.normSq_ofReal, sq]; ring
  rw [isClassicalDeterministicInference_iff, classicalBayesRetrodiction_apply, htr, hprior,
    (hardy_bornProb_dR_dS hα0 hβ0 hne hnorm).1]
  obtain ⟨ha, hb, hn⟩ := hardy_params_ne_zero hα0 hβ0 hne hnorm
  have hden : (hardyNormN α β * hardyParamA α β ^ 2 * hardyParamB α β ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hn (pow_ne_zero 2 ha)) (pow_ne_zero 2 hb))
  refine ⟨sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hn (pow_ne_zero 2 ha)) (pow_ne_zero 2 hb)),
    ?_⟩
  rw [show hardyParamB α β ^ 2 * (hardyNormN α β * hardyParamA α β ^ 2 * hardyParamB α β) ^ 2 =
      (hardyNormN α β * hardyParamA α β ^ 2 * hardyParamB α β ^ 2) ^ 2 by ring,
    div_self hden]

/-- Backward action of $I_R \otimes U_N^\dagger$ on $|d_R\rangle|d_S\rangle$ under QCR:
$(I_R \otimes U_N^\dagger)(|d_R\rangle|d_S\rangle) =
|d_R\rangle(-b^*|u_N\rangle + a^*|v_N\rangle) \neq |d_R\rangle|u_N\rangle$. -/
theorem hardy_bwd_N_dR_dS {α β : ℝ} (hα0 : α ≠ 0) (hβ0 : β ≠ 0)
    (hne : |α| ≠ |β|) (hnorm : α ^ 2 + β ^ 2 = 1) :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
        hardyLocalU (hardyParamA α β) (hardyParamB α β))ᴴ *ᵥ vecTensor ket1 ket1 =
      vecTensor ket1 (-(hardyParamB α β : ℂ) • ket0 + (hardyParamA α β : ℂ) • ket1) ∧
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
        hardyLocalU (hardyParamA α β) (hardyParamB α β))ᴴ *ᵥ vecTensor ket1 ket1 ≠
      vecTensor ket1 ket0 := by
  have hvec :
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          hardyLocalU (hardyParamA α β) (hardyParamB α β))ᴴ *ᵥ vecTensor ket1 ket1 =
        vecTensor ket1 (-(hardyParamB α β : ℂ) • ket0 + (hardyParamA α β : ℂ) • ket1) := by
    rw [kronecker_conjTranspose, conjTranspose_one, kroneckerMap_mulVec_vecTensor,
      Matrix.one_mulVec, hardyLocalU_conjTranspose_mulVec_ket1]
  refine ⟨hvec, ?_⟩
  rw [hvec]
  intro h
  have h11 := congrFun h (1, 1)
  simp only [vecTensor_apply, ket1_one, Pi.add_apply, Pi.smul_apply, ket0_one,
    smul_eq_mul, mul_zero, mul_one, zero_add, one_mul] at h11
  have ha : hardyParamA α β ≠ 0 := (hardy_params_ne_zero hα0 hβ0 hne hnorm).1
  exact ha (by exact_mod_cast h11)

/-- Quantum Bayes' rule refutation of statement (H2):
$\mathrm{Tr}_{RS}[\mathcal{P}_{RN|RS}^{(I_R \otimes U_N)^\dagger} \star
(|d_R\rangle\langle d_R| \otimes |d_S\rangle\langle d_S|)] \neq
|d_R\rangle\langle d_R| \otimes |u_N\rangle\langle u_N|$. -/
theorem hardy_partialTraceRight_condStateBwd_ne {α β : ℝ} (hα0 : α ≠ 0) (hβ0 : β ≠ 0)
    (hne : |α| ≠ |β|) (hnorm : α ^ 2 + β ^ 2 = 1) :
    Matrix.partialTraceRight
      (starProdRight
        (condStateBwd (isoChannel
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            hardyLocalU (hardyParamA α β) (hardyParamB α β))ᴴ))
        (pureProj (vecTensor ket1 ket1))) ≠
      pureProj (vecTensor ket1 ket0) := by
  rw [partialTraceRight_starProdRight_condStateBwd_pureProj,
    (hardy_bwd_N_dR_dS hα0 hβ0 hne hnorm).1]
  refine pureProj_ne_of_apply_eq_zero (i := (1, 1)) ?_ (by simp)
  simp only [vecTensor_apply, ket1_one, Pi.add_apply, Pi.smul_apply, ket0_one,
    smul_eq_mul, mul_zero, mul_one, zero_add, one_mul]
  exact_mod_cast (hardy_params_ne_zero hα0 hβ0 hne hnorm).1

/-- Under QCR, observing $|d_R\rangle|d_S\rangle$ does not deterministically infer the cause
$|d_R\rangle|u_N\rangle$ (refuting (H2)). -/
theorem hardy_not_infersDeterministically {α β : ℝ} (hα0 : α ≠ 0) (hβ0 : β ≠ 0)
    (hne : |α| ≠ |β|) (hnorm : α ^ 2 + β ^ 2 = 1) :
    ¬ InfersDeterministically
      (isoChannel
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          hardyLocalU (hardyParamA α β) (hardyParamB α β))ᴴ)
      (pureProj (vecTensor ket1 ket1)) (pureProj (vecTensor ket1 ket0)) := by
  intro h
  rw [infersDeterministically_iff] at h
  exact hardy_partialTraceRight_condStateBwd_ne hα0 hβ0 hne hnorm h.symm

/-- Symmetric QCR refutation of statement (H4): observing $|d_R\rangle|d_S\rangle$ does not
deterministically infer the cause $|u_M\rangle|d_S\rangle$ under $(U_M \otimes I_S)^\dagger$. -/
theorem hardy_not_infersDeterministically_H4 {α β : ℝ} (hα0 : α ≠ 0) (hβ0 : β ≠ 0)
    (hne : |α| ≠ |β|) (hnorm : α ^ 2 + β ^ 2 = 1) :
    ¬ InfersDeterministically
      (isoChannel
        (hardyLocalU (hardyParamA α β) (hardyParamB α β) ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ)
      (pureProj (vecTensor ket1 ket1)) (pureProj (vecTensor ket0 ket1)) := by
  rw [infersDeterministically_iff, partialTraceRight_starProdRight_condStateBwd_pureProj,
    kronecker_conjTranspose, conjTranspose_one, kroneckerMap_mulVec_vecTensor, Matrix.one_mulVec,
    hardyLocalU_conjTranspose_mulVec_ket1]
  intro h
  refine pureProj_ne_of_apply_eq_zero (i := (1, 1)) ?_ (by simp) h.symm
  simp only [vecTensor_apply, ket1_one, Pi.add_apply, Pi.smul_apply, ket0_one,
    smul_eq_mul, mul_zero, mul_one, zero_add]
  exact_mod_cast (hardy_params_ne_zero hα0 hβ0 hne hnorm).1

/-- Global inverse evolution $(U_M^\dagger \otimes U_N^\dagger)(|d_R\rangle|d_S\rangle) =
(-b^*|u_M\rangle + a^*|v_M\rangle)(-b^*|u_N\rangle + a^*|v_N\rangle)$. -/
theorem hardy_bwd_MN_dR_dS (α β : ℝ) :
    (hardyLocalU (hardyParamA α β) (hardyParamB α β) ⊗ₖ
        hardyLocalU (hardyParamA α β) (hardyParamB α β))ᴴ *ᵥ vecTensor ket1 ket1 =
      vecTensor
        (-(hardyParamB α β : ℂ) • ket0 + (hardyParamA α β : ℂ) • ket1)
        (-(hardyParamB α β : ℂ) • ket0 + (hardyParamA α β : ℂ) • ket1) := by
  rw [kronecker_conjTranspose, kroneckerMap_mulVec_vecTensor,
    hardyLocalU_conjTranspose_mulVec_ket1]

/-- According to QCR, the isolated effect $|d_R\rangle|d_S\rangle$ contains the cause
$|u_M\rangle|u_N\rangle$ with probability $b^4$. -/
theorem hardy_bornProb_bwd_uM_uN (α β : ℝ) :
    bornProb (vecTensor ket0 ket0)
      ((hardyLocalU (hardyParamA α β) (hardyParamB α β) ⊗ₖ
        hardyLocalU (hardyParamA α β) (hardyParamB α β))ᴴ *ᵥ vecTensor ket1 ket1) =
      hardyParamB α β ^ 4 := by
  rw [hardy_bwd_MN_dR_dS, bornProb_vecTensor]
  have hsub :
      bornProb ket0 (-(hardyParamB α β : ℂ) • ket0 + (hardyParamA α β : ℂ) • ket1) =
        hardyParamB α β ^ 2 := by
    have hamp :
        innerAmp ket0 (-(hardyParamB α β : ℂ) • ket0 + (hardyParamA α β : ℂ) • ket1) =
          -((hardyParamB α β : ℝ) : ℂ) := by
      simp [innerAmp_def, dotProduct, Fin.sum_univ_two]
    rw [bornProb_def, hamp, Complex.normSq_neg, Complex.normSq_ofReal, sq]
  rw [hsub]
  ring

/-- Coherent superposition resolution of Hardy's paradox under QCR: when all effects present in
$|\psi_{RS}\rangle$ are considered in coherent superposition, applying $(U_M \otimes U_N)^\dagger$
recovers the full initial state $|\psi_{MN}\rangle$, in which $|u_M\rangle|u_N\rangle$ has zero
Born probability. -/
theorem hardy_full_superposition_recovery {α β : ℝ} (hnorm : α ^ 2 + β ^ 2 = 1) :
    (hardyLocalU (hardyParamA α β) (hardyParamB α β) ⊗ₖ
        hardyLocalU (hardyParamA α β) (hardyParamB α β))ᴴ *ᵥ hardyStateRS α β =
      hardyStateMN α β ∧
    bornProb (vecTensor ket0 ket0)
      ((hardyLocalU (hardyParamA α β) (hardyParamB α β) ⊗ₖ
        hardyLocalU (hardyParamA α β) (hardyParamB α β))ᴴ *ᵥ hardyStateRS α β) = 0 := by
  have hU := (hardyLocalU_unitary (hardyParamA_sq_add_hardyParamB_sq hnorm)).1
  have hrec :
      (hardyLocalU (hardyParamA α β) (hardyParamB α β) ⊗ₖ
          hardyLocalU (hardyParamA α β) (hardyParamB α β))ᴴ *ᵥ hardyStateRS α β =
        hardyStateMN α β := by
    rw [hardyStateRS_def, Matrix.mulVec_mulVec, kronecker_conjTranspose,
      ← Matrix.mul_kronecker_mul, hU, Matrix.one_kronecker_one, Matrix.one_mulVec]
  exact ⟨hrec, hrec.symm ▸ hardy_arg_H0 α β⟩

/-- Concrete non-degenerate intended-domain witness $(\alpha, \beta) = (3/5, -4/5)$ jointly
satisfying all hypotheses of Hardy's nonlocal setup. -/
theorem hardy_intended_domain_witness :
    (3 / 5 : ℝ) ≠ 0 ∧ (-4 / 5 : ℝ) ≠ 0 ∧
      |(3 / 5 : ℝ)| ≠ |(-4 / 5 : ℝ)| ∧
      (3 / 5 : ℝ) ^ 2 + (-4 / 5 : ℝ) ^ 2 = 1 ∧
      0 < |(3 / 5 : ℝ)| + |(-4 / 5 : ℝ)| := by
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5), abs_of_neg (by norm_num : (-4 / 5 : ℝ) < 0)]
  norm_num

end Papers.arxiv_2207_08623
