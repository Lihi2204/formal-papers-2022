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

public import Papers.arxiv_2207_08623.FrauchigerRenner
public import Papers.arxiv_2207_08623.HardyParadox

/-!
# Counterexamples for Compiled-Source Discrepancies (`arXiv:2207.08623v1`)

This module provides compiling genuine-carrier counterexamples under all standing paper assumptions
for the four mathematical discrepancies and one implicit non-degeneracy boundary case in
`QuantumBayesTheorem_arXiv_V24.tex` (`arXiv:2207.08623v1`) documented in
`README.md#formalization-notes`, proved under standard Lean axioms:

1. **Section 2, line 150 (`pauliX_partialTraceLeft_bayesCondState_ne`)**: Following Eq. (2), the
   prior-recovery identity is printed with $\mathrm{tr}_S$ instead of $\mathrm{tr}_R$. For the
   Pauli-$X$ channel (`pauliX`), tracing out $S$ (`Matrix.partialTraceLeft`) on
   $\mathcal{P}_{S|R}^{\sigma_x^\dagger} \star |1\rangle\langle 1|$ yields $|1\rangle\langle 1| \neq
   |0\rangle\langle 0|$, whereas tracing out $R$ (`Matrix.partialTraceRight`) recovers
   $|0\rangle\langle 0|$.
2. **Section 4, line 330 (`fr_literal_V2_comp_V1dag_prob_ne_one_twelfth`)**: Applying the literal
   product $(I_{\bar{L}} \otimes V_2)\,(V_1^{(2)})^\dagger$ (omitting the forward re-evolution
   $V_1^{(2)}$) to $|\psi_{\bar{L}S}\rangle$ yields $|\bar{o}_{\bar{L}}\rangle|o_L\rangle$ with
   Born probability $(\sqrt{2} - 1)^2 / 12 \neq 1/12$, whereas $(I_{\bar{L}} \otimes V_2) \circ
   V_1^{(2)} \circ (V_1^{(2)})^\dagger$ yields $1/12$ (`fr_coherent_superposition_recovery`).
3. **Section 5, lines 335–341 (`hardy_literal_plus_sign_counterexample`)**: For positive real
   coefficients $(\alpha, \beta) = (3/5, 4/5)$ satisfying $\alpha, \beta \in \mathbb{R}$,
   $|\alpha| \neq |\beta|$, and $\alpha^2 + \beta^2 = 1$, the $|u_M\rangle|u_N\rangle$ coordinate of
   $\alpha|0_M\rangle|0_N\rangle + \beta|1_M\rangle|1_N\rangle$ is $-24/35 \neq 0$, whereas the
   target state $|\psi_{MN}\rangle$ in Eq. (33) has zero $|u_M\rangle|u_N\rangle$ coordinate (and
   opposite signs $\alpha > 0 > \beta$ satisfy `hardy_repaired_basis_expansion`).
4. **Section 5, line 358 (`hardy_H1_abs_amplitude_ne_bornProb`)**: At the non-degenerate witness
   $(\alpha, \beta) = (3/5, -4/5)$, the amplitude modulus $|na^2b^2|$ printed in statement (H1)
   equals $12/65$, whereas the Born probability $P(d_R d_S) = |na^2b^2|^2$ (as printed on line 362)
   equals $144/4225 \neq 12/65$.
5. **Section 5, line 337 (`hardy_degenerate_zero_prob_counterexample`)**: At the degenerate boundary
   $(\alpha, \beta) = (0, 1)$ (satisfying $\alpha, \beta \in \mathbb{R}$, $|\alpha| \neq |\beta|$,
   and $\alpha^2 + \beta^2 = 1$), $a = 0$, $P(d_R d_S) = 0$ (violating (H1) and making Eq. (34)
   divide by zero), and $(I_R \otimes U_N^\dagger)|d_R\rangle|d_S\rangle = |d_R\rangle|u_N\rangle$,
   so QCR deterministic inference in (H2) holds trivially unless $\alpha \neq 0$ and
   $\beta \neq 0$ are assumed.

## Main declarations

* `Papers.arxiv_2207_08623.pauliX_partialTraceLeft_bayesCondState_ne`
* `Papers.arxiv_2207_08623.fr_literal_V2_comp_V1dag_prob_ne_one_twelfth`
* `Papers.arxiv_2207_08623.hardy_literal_plus_sign_counterexample`
* `Papers.arxiv_2207_08623.hardy_H1_abs_amplitude_ne_bornProb`
* `Papers.arxiv_2207_08623.hardy_degenerate_zero_prob_counterexample`

## Source correspondence

* `QuantumBayesTheorem_arXiv_V24.tex`, Section 2 (line 150), Section 4 (line 330), and Section 5
  (lines 335–341, 337, 358); see `README.md#formalization-notes`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2207_08623

private lemma inv_sqrt_two_sq_real : (1 / √2 : ℝ) * (1 / √2 : ℝ) = 1 / 2 := by
  rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]

/-- For the Pauli-$X$ unitary evolution $\Lambda_{\sigma_x}(X) = \sigma_x X \sigma_x^\dagger$, the
pure state $\tau_S = |0\rangle\langle 0|$ evolves to $\tau_R = |1\rangle\langle 1|$; tracing out $R$
(`Matrix.partialTraceRight`) on the backward conditional state recovers $\tau_S =
|0\rangle\langle 0|$, whereas tracing out $S$ (`Matrix.partialTraceLeft`) yields
$|1\rangle\langle 1| \neq \tau_S$. -/
theorem pauliX_partialTraceLeft_bayesCondState_ne :
    Matrix.partialTraceRight
        (starProdRight (condStateBwd (isoChannel pauliXᴴ)) (pureProj ket1)) =
      pureProj ket0 ∧
    Matrix.partialTraceLeft
        (starProdRight (condStateBwd (isoChannel pauliXᴴ)) (pureProj ket1)) ≠
      pureProj ket0 := by
  have hmul : pauliXᴴ *ᵥ ket1 = ket0 := by
    ext i
    fin_cases i <;>
      simp [pauliX_eq_ketBra, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one]
  refine ⟨?_, ?_⟩
  · rw [partialTraceRight_starProdRight_condStateBwd_pureProj, hmul]
  · have hsqrt : CFC.sqrt (pureProj ket1) = pureProj ket1 := by
      refine (CFC.sqrt_eq_iff (pureProj ket1) (pureProj ket1) (posSemidef_pureProj ket1).nonneg
        (posSemidef_pureProj ket1).nonneg).mpr ?_
      rw [← sq, sq, pureProj_idempotent (by rw [← innerAmp_def, innerAmp_ket1_ket1])]
    have hpt :
        Matrix.partialTraceLeft
            (starProdRight (condStateBwd (isoChannel pauliXᴴ)) (pureProj ket1)) =
          pureProj ket1 := by
      ext i j
      rw [starProdRight_def, hsqrt, partialTraceLeft_apply]
      have h10 : pauliX (1 : Fin 2) (0 : Fin 2) = 1 := by simp [pauliX_eq_ketBra, ketBra_apply]
      have h01 : pauliX (0 : Fin 2) (1 : Fin 2) = 1 := by simp [pauliX_eq_ketBra, ketBra_apply]
      have h11 : pauliX (1 : Fin 2) (1 : Fin 2) = 0 := by simp [pauliX_eq_ketBra, ketBra_apply]
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_two, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
          Matrix.one_apply, pureProj_apply, condStateBwd_apply, pauliX_conjTranspose,
          isoChannel_apply, h01, h10, h11]
    rw [hpt]
    exact pureProj_ne_of_apply_eq_zero (i := 1) (by simp) (by simp)

/-- Applying the literal operator product $(I_{\bar{L}} \otimes V_2)\,(V_1^{(2)})^\dagger$ to
$|\psi_{\bar{L}S}\rangle$ without re-applying the forward stage-2 unitary $V_1^{(2)}$ yields Born
probability $(\sqrt{2} - 1)^2 / 12 \neq 1/12$ for $|\bar{o}_{\bar{L}}\rangle|o_L\rangle$. -/
theorem fr_literal_V2_comp_V1dag_prob_ne_one_twelfth :
    bornProb (vecTensor ketMinus ket1) ((frGlobalV2 * frStage2V1ᴴ) *ᵥ frStateLS) =
        (√2 - 1) ^ 2 / 12 ∧
      bornProb (vecTensor ketMinus ket1) ((frGlobalV2 * frStage2V1ᴴ) *ᵥ frStateLS) ≠ 1 / 12 := by
  have hvec : (frGlobalV2 * frStage2V1ᴴ) *ᵥ frStateLS = vecTensor frInitR ketPlus := by
    rw [← Matrix.mulVec_mulVec, (fr_coherent_superposition_recovery).1, frStage1V1_mulVec,
      frGlobalV2_mulVec_vecTensor, frUnitaryV2_def, hadamardU_mulVec_ket0]
  have hamp1 : innerAmp ketMinus frInitR = ((1 / √6 - 1 / √3 : ℝ) : ℂ) := by
    simp only [innerAmp_def, dotProduct, Fin.sum_univ_two, Pi.star_apply, ketMinus_zero,
      ketMinus_one, frInitR_zero, frInitR_one, Complex.star_def, map_neg, Complex.conj_ofReal]
    have h1 : (1 / √2 : ℝ) * (1 / √3 : ℝ) = 1 / √6 := by
      rw [one_div_mul_one_div, ← Real.sqrt_mul (by norm_num)]; norm_num
    have h2 : (1 / √2 : ℝ) * √(2 / 3) = 1 / √3 := by
      have hsq : ((1 / √2 : ℝ) * √(2 / 3)) ^ 2 = (1 / √3) ^ 2 := by
        calc
          ((1 / √2 : ℝ) * √(2 / 3)) ^ 2 = (2 / 3) / (√2 * √2) := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
          _ = 1 / (√3 * √3) := by
            rw [Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt (by norm_num)]; norm_num
          _ = (1 / √3) ^ 2 := by ring
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
    push_cast
    exact_mod_cast (by linarith : (1 / √2 : ℝ) * (1 / √3) + -(1 / √2) * √(2 / 3) = 1 / √6 - 1 / √3)
  have hamp2 : innerAmp ket1 ketPlus = ((1 / √2 : ℝ) : ℂ) := innerAmp_ket1_ketPlus
  have hprob :
      bornProb (vecTensor ketMinus ket1) ((frGlobalV2 * frStage2V1ᴴ) *ᵥ frStateLS) =
        (√2 - 1) ^ 2 / 12 := by
    rw [hvec, bornProb_vecTensor, bornProb_def, bornProb_def, hamp1, hamp2, Complex.normSq_ofReal,
      Complex.normSq_ofReal, inv_sqrt_two_sq_real]
    have hdiff : (1 / √6 - 1 / √3) * (1 / √6 - 1 / √3) = (√2 - 1) ^ 2 / 6 := by
      have hs6 : √6 = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
      have hne2 : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      have hne3 : √3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      have hsub : 1 / √6 - 1 / √3 = (1 - √2) / (√2 * √3) := by
        rw [hs6]; field_simp
      rw [hsub, div_mul_div_comm]
      have hden : (√2 * √3) * (√2 * √3) = 6 := by
        calc
          (√2 * √3) * (√2 * √3) = (√2 * √2) * (√3 * √3) := by ring
          _ = 6 := by
            rw [Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt (by norm_num)]; norm_num
      rw [hden]; ring
    rw [hdiff]; ring
  refine ⟨hprob, ?_⟩
  rw [hprob]
  intro heq
  have hsq1 : (√2 - 1) ^ 2 = 1 := by linarith
  have hgt : √2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < √2 - 1 := by
    have h1 : (1 : ℝ) < √2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hlt1 : (√2 - 1) ^ 2 < 1 := by nlinarith
  linarith

/-- For positive real coefficients $\alpha = 3/5$ and $\beta = 4/5$ (satisfying
$\alpha, \beta \in \mathbb{R}$, $|\alpha| \neq |\beta|$, and $\alpha^2 + \beta^2 = 1$), the
$|u_M\rangle|u_N\rangle$ coordinate of $\alpha|0_M\rangle|0_N\rangle +
\beta|1_M\rangle|1_N\rangle$ is $-24/35 \neq 0$, whereas the $|u_M\rangle|u_N\rangle$ coordinate of
`hardyStateMN` is $0$. -/
theorem hardy_literal_plus_sign_counterexample :
    (((3 / 5 : ℝ) : ℂ) •
        vecTensor (hardyKet0 (3 / 5) (4 / 5)) (hardyKet0 (3 / 5) (4 / 5)) +
      ((4 / 5 : ℝ) : ℂ) •
        vecTensor (hardyKet1 (3 / 5) (4 / 5)) (hardyKet1 (3 / 5) (4 / 5))) (0, 0) =
      (-24 / 35 : ℂ) ∧
    (hardyStateMN (3 / 5) (4 / 5)) (0, 0) = 0 := by
  have habs3 : |(3 / 5 : ℝ)| = 3 / 5 := abs_of_pos (by norm_num)
  have habs4 : |(4 / 5 : ℝ)| = 4 / 5 := abs_of_pos (by norm_num)
  have hsum : |(3 / 5 : ℝ)| + |(4 / 5 : ℝ)| = 7 / 5 := by rw [habs3, habs4]; norm_num
  set aR : ℂ := ((√|(3 / 5 : ℝ)| / √(|(3 / 5 : ℝ)| + |(4 / 5 : ℝ)|) : ℝ) : ℂ)
  set bR : ℂ := ((√|(4 / 5 : ℝ)| / √(|(3 / 5 : ℝ)| + |(4 / 5 : ℝ)|) : ℝ) : ℂ)
  have hsq3 : aR * aR = (3 / 7 : ℂ) := by
    have h :
        (√|(3 / 5 : ℝ)| / √(|(3 / 5 : ℝ)| + |(4 / 5 : ℝ)|)) *
          (√|(3 / 5 : ℝ)| / √(|(3 / 5 : ℝ)| + |(4 / 5 : ℝ)|)) = 3 / 7 := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (abs_nonneg _), hsum, habs3,
        Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hC := congrArg ((↑) : ℝ → ℂ) h
    rw [Complex.ofReal_mul] at hC
    exact hC.trans (by norm_num)
  have hsq4 : bR * bR = (4 / 7 : ℂ) := by
    have h :
        (√|(4 / 5 : ℝ)| / √(|(3 / 5 : ℝ)| + |(4 / 5 : ℝ)|)) *
          (√|(4 / 5 : ℝ)| / √(|(3 / 5 : ℝ)| + |(4 / 5 : ℝ)|)) = 4 / 7 := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (abs_nonneg _), hsum, habs4,
        Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hC := congrArg ((↑) : ℝ → ℂ) h
    rw [Complex.ofReal_mul] at hC
    exact hC.trans (by norm_num)
  refine ⟨?_, ?_⟩
  · have hk0 : hardyKet0 (3 / 5) (4 / 5) 0 = Complex.I * bR := by
      simp [hardyKet0_def, hardyCoeffB_def, bR]
    have hk1 : hardyKet1 (3 / 5) (4 / 5) 0 = Complex.I * aR := by
      simp [hardyKet1_def, hardyCoeffA_def, aR]
    have hcoord :
        (((3 / 5 : ℝ) : ℂ) •
            vecTensor (hardyKet0 (3 / 5) (4 / 5)) (hardyKet0 (3 / 5) (4 / 5)) +
          ((4 / 5 : ℝ) : ℂ) •
            vecTensor (hardyKet1 (3 / 5) (4 / 5)) (hardyKet1 (3 / 5) (4 / 5))) (0, 0) =
          (3 / 5 : ℂ) * ((Complex.I * bR) * (Complex.I * bR)) +
            (4 / 5 : ℂ) * ((Complex.I * aR) * (Complex.I * aR)) := by
      simp only [Pi.add_apply, Pi.smul_apply, vecTensor_apply, hk0, hk1, smul_eq_mul]
      push_cast; rfl
    rw [hcoord]
    linear_combination (3 / 5 : ℂ) * (bR ^ 2 * Complex.I_mul_I - hsq4) +
      (4 / 5 : ℂ) * (aR ^ 2 * Complex.I_mul_I - hsq3)
  · simp [hardyStateMN_def]

/-- At the non-degenerate Hardy witness $(\alpha, \beta) = (3/5, -4/5)$, the amplitude modulus
$|n a^2 b^2|$ equals $12/65$, whereas the Born probability $P(d_R d_S) = (n a^2 b^2)^2$ equals
$144/4225 \neq 12/65$. -/
theorem hardy_H1_abs_amplitude_ne_bornProb :
    |hardyNormN (3 / 5) (-4 / 5) * hardyParamA (3 / 5) (-4 / 5) ^ 2 *
        hardyParamB (3 / 5) (-4 / 5) ^ 2| = 12 / 65 ∧
      bornProb (vecTensor ket1 ket1) (hardyStateRS (3 / 5) (-4 / 5)) = 144 / 4225 ∧
      bornProb (vecTensor ket1 ket1) (hardyStateRS (3 / 5) (-4 / 5)) ≠
        |hardyNormN (3 / 5) (-4 / 5) * hardyParamA (3 / 5) (-4 / 5) ^ 2 *
          hardyParamB (3 / 5) (-4 / 5) ^ 2| := by
  have hsub : |(3 / 5 : ℝ)| - |(-4 / 5 : ℝ)| = -1 / 5 := by norm_num
  have h1sub : 1 - |(3 / 5 : ℝ) * (-4 / 5 : ℝ)| = 13 / 25 := by norm_num
  have hne : |(3 / 5 : ℝ)| ≠ |(-4 / 5 : ℝ)| := (by norm_num : |(3 / 5 : ℝ)| < |(-4 / 5 : ℝ)|).ne
  have hnorm : (3 / 5 : ℝ) ^ 2 + (-4 / 5 : ℝ) ^ 2 = 1 := by norm_num
  have hA2 : hardyParamA (3 / 5) (-4 / 5) ^ 2 = 12 / 13 := by
    rw [hardyParamA_def, div_pow, Real.sq_sqrt (abs_nonneg _), h1sub, Real.sq_sqrt (by norm_num)]
    norm_num
  have hB2 : hardyParamB (3 / 5) (-4 / 5) ^ 2 = 1 / 13 := by
    rw [hardyParamB_def, div_pow, hsub, h1sub, Real.sq_sqrt (by norm_num)]
    norm_num
  have hN : hardyNormN (3 / 5) (-4 / 5) = -13 / 5 := by
    rw [hardyNormN_def, h1sub, hsub]
    norm_num
  have hprod :
      hardyNormN (3 / 5) (-4 / 5) * hardyParamA (3 / 5) (-4 / 5) ^ 2 *
          hardyParamB (3 / 5) (-4 / 5) ^ 2 = -12 / 65 := by
    rw [hN, hA2, hB2]; norm_num
  have hprob : bornProb (vecTensor ket1 ket1) (hardyStateRS (3 / 5) (-4 / 5)) = 144 / 4225 := by
    rw [(hardy_bornProb_dR_dS (by norm_num : (0 : ℝ) < 3 / 5).ne'
      (by norm_num : (-4 / 5 : ℝ) < 0).ne hne hnorm).1, hprod]
    norm_num
  have habs :
      |hardyNormN (3 / 5) (-4 / 5) * hardyParamA (3 / 5) (-4 / 5) ^ 2 *
          hardyParamB (3 / 5) (-4 / 5) ^ 2| = 12 / 65 := by
    rw [hprod]; norm_num
  exact ⟨habs, hprob, by rw [hprob, habs]; exact (by norm_num : (144 / 4225 : ℝ) < 12 / 65).ne⟩

/-- At the degenerate boundary $(\alpha, \beta) = (0, 1)$ (which satisfies
$\alpha, \beta \in \mathbb{R}$, $|\alpha| \neq |\beta|$, and $\alpha^2 + \beta^2 = 1$, but
violates $\alpha \neq 0$), we have $a = 0$, $P(d_R d_S) = 0$ (contradicting (H1) and making
Eq. (34) divide by zero), and QCR deterministic inference of $|d_R\rangle|u_N\rangle$ from
$|d_R\rangle|d_S\rangle$ holds trivially. -/
theorem hardy_degenerate_zero_prob_counterexample :
    |(0 : ℝ)| ≠ |(1 : ℝ)| ∧
      (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 1 ∧
      hardyParamA 0 1 = 0 ∧
      bornProb (vecTensor ket1 ket1) (hardyStateRS 0 1) = 0 ∧
      InfersDeterministically
        (isoChannel
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            hardyLocalU (hardyParamA 0 1) (hardyParamB 0 1))ᴴ)
        (pureProj (vecTensor ket1 ket1)) (pureProj (vecTensor ket1 ket0)) := by
  have hne : |(0 : ℝ)| ≠ |(1 : ℝ)| := by norm_num
  have hnorm : (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 1 := by norm_num
  have hA : hardyParamA 0 1 = 0 := by simp [hardyParamA_def]
  have hB : hardyParamB 0 1 = -1 := by simp [hardyParamB_def]
  have hprob : bornProb (vecTensor ket1 ket1) (hardyStateRS 0 1) = 0 := by
    rw [hardyStateRS_eq hne hnorm, hA, bornProb_eq_zero_iff]
    simp [innerAmp_def, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hinf :
      InfersDeterministically
        (isoChannel
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            hardyLocalU (hardyParamA 0 1) (hardyParamB 0 1))ᴴ)
        (pureProj (vecTensor ket1 ket1)) (pureProj (vecTensor ket1 ket0)) := by
    rw [infersDeterministically_iff, partialTraceRight_starProdRight_condStateBwd_pureProj,
      kronecker_conjTranspose, conjTranspose_one, kroneckerMap_mulVec_vecTensor, Matrix.one_mulVec,
      hardyLocalU_conjTranspose_mulVec_ket1, hA, hB]
    simp
  exact ⟨hne, hnorm, hA, hprob, hinf⟩

end Papers.arxiv_2207_08623
