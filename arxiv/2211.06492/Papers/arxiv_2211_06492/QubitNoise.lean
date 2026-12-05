module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonghoon Lee, Doga Murat Kurkcuoglu,
   Gabriel Nathan Perdue, "Some aspects of noise in binary classification with quantum
   circuits", arXiv:2211.06492, https://arxiv.org/abs/2211.06492. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06492.Defs

import Mathlib.Tactic.FinCases

/-!
# Single-Qubit Noise Invariance of First-Qubit Measurements (`arXiv:2211.06492`, Theorem 1)

This module formalizes Theorem 1 and Remark 1 of Lee, Kurkcuoglu, and
Perdue (`arXiv:2211.06492`, Section 2.2 and Appendix A):

1. When there is no encoder noise ($V = I_{2^{n+1}}$), the probability of measuring $|1\rangle$ on
   the first qubit of $U W |\Phi(x)\rangle$ under a noise operator $U = U_1 \otimes U_{2:(n+1)}$
   with unitary $U_{2:(n+1)}$ equals the probability under $U' = U_1 \otimes I_{2^n}$, even when
   $W$ contains arbitrary entangling gates.
2. When the circuit $W = W_1 \otimes W_{2:(n+1)}$ has no entangling gates between qubit 1 and the
   remaining qubits (in particular $W = W_1 \otimes \cdots \otimes W_{n+1}$), and encoder noise
   $V = V_1 \otimes V_{2:(n+1)}$ has unitary $V_{2:(n+1)}$, the first-qubit measurement probability
   under $U W V |\Phi(x)\rangle$ equals that under $U' W V' |\Phi(x)\rangle$ (and is also
   independent of $W_{2:(n+1)}$).

## Main results

* `Papers.arxiv_2211_06492.measProb_firstQubitKronecker_eq`,
  `Papers.arxiv_2211_06492.measProb_product_circuit_eq`: deterministic invariance identities.
* `Papers.arxiv_2211_06492.remark_qubit_noise_part1`,
  `Papers.arxiv_2211_06492.remark_qubit_noise_part2`: Remark 1 (arbitrary `n`-qubit unitaries
  $U_{2:(n+1)}, V_{2:(n+1)}$ on the unmeasured qubits).
* `Papers.arxiv_2211_06492.thm_qubit_noise_part1`,
  `Papers.arxiv_2211_06492.thm_qubit_noise_part2`: Theorem 1 for
  iterated single-qubit tensor products `Matrix.qubitTensor`.
* `Papers.arxiv_2211_06492.thm_qubit_noise_witness`: non-degenerate 2-qubit CNOT witness.
-/

public section

namespace Papers.arxiv_2211_06492

section DeterministicInvariance

/-- Pointwise invariance of first-qubit measurement probability under arbitrary unitary noise
`U_rest` on the unmeasured qubits (`arXiv:2211.06492`, Appendix A). -/
theorem measProb_firstQubitKronecker_eq {n : ℕ} (U₁ : Matrix (Fin 2) (Fin 2) ℂ)
    {U_rest : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hU_rest : U_rest ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) :
    measProb (applyMat (firstQubitKronecker U₁ U_rest) ψ) =
      measProb (applyMat (firstQubitOnly U₁) ψ) := by
  rw [measProb_eq_norm_sq_botBlock, measProb_eq_norm_sq_botBlock,
    botBlock_applyMat_firstQubitKronecker, botBlock_applyMat_firstQubitOnly]
  have hfactor :
      U₁ 1 0 • applyMat U_rest (topBlock ψ) + U₁ 1 1 • applyMat U_rest (botBlock ψ) =
        applyMat U_rest (U₁ 1 0 • topBlock ψ + U₁ 1 1 • botBlock ψ) := by
    rw [applyMat_add, applyMat_smul, applyMat_smul]
  rw [hfactor, norm_applyMat_of_mem_unitaryGroup hU_rest]

/-- For a circuit and noise factoring between the first qubit and the remaining `n` qubits, the
first-qubit measurement probability depends only on the first-qubit gates `U₁`, `W₁`, `V₁`. -/
theorem measProb_product_circuit_eq_firstQubitOnly {n : ℕ}
    (U₁ W₁ V₁ : Matrix (Fin 2) (Fin 2) ℂ)
    {U_rest W_rest V_rest : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hU_rest : U_rest ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hW_rest : W_rest ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hV_rest : V_rest ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) :
    measProb
        (applyMat
          (firstQubitKronecker U₁ U_rest * firstQubitKronecker W₁ W_rest *
            firstQubitKronecker V₁ V_rest)
          ψ) =
      measProb (applyMat (firstQubitOnly U₁ * firstQubitOnly W₁ * firstQubitOnly V₁) ψ) := by
  rw [← firstQubitKronecker_mul, ← firstQubitKronecker_mul, ← firstQubitOnly_mul,
    ← firstQubitOnly_mul]
  exact measProb_firstQubitKronecker_eq (U₁ * W₁ * V₁)
    (Submonoid.mul_mem _ (Submonoid.mul_mem _ hU_rest hW_rest) hV_rest) ψ

/-- Pointwise invariance of first-qubit measurement probability for a non-entangling circuit
$W = W_1 \otimes W_{2:(n+1)}$ under both circuit noise $U = U_1 \otimes U_{2:(n+1)}$ and encoder
noise $V = V_1 \otimes V_{2:(n+1)}$ (`arXiv:2211.06492`, Appendix A). -/
theorem measProb_product_circuit_eq {n : ℕ}
    (U₁ W₁ V₁ : Matrix (Fin 2) (Fin 2) ℂ)
    {U_rest W_rest V_rest : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hU_rest : U_rest ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hW_rest : W_rest ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hV_rest : V_rest ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) :
    measProb
        (applyMat
          (firstQubitKronecker U₁ U_rest * firstQubitKronecker W₁ W_rest *
            firstQubitKronecker V₁ V_rest)
          ψ) =
      measProb
        (applyMat
          (firstQubitOnly U₁ * firstQubitKronecker W₁ W_rest * firstQubitOnly V₁) ψ) := by
  rw [measProb_product_circuit_eq_firstQubitOnly U₁ W₁ V₁ hU_rest hW_rest hV_rest ψ]
  conv_rhs =>
    rw [firstQubitOnly_eq_firstQubitKronecker U₁, firstQubitOnly_eq_firstQubitKronecker V₁]
  exact (measProb_product_circuit_eq_firstQubitOnly U₁ W₁ V₁
    (Submonoid.one_mem _) hW_rest (Submonoid.one_mem _) ψ).symm

end DeterministicInvariance

section RemarkAndTheorem1

/-- **Remark 1, Part (1)** (`arXiv:2211.06492`, Section 2.2): for arbitrary random noise
$U(\omega) = U_1(\omega) \otimes U_{2:(n+1)}(\omega)$ where $U_{2:(n+1)}(\omega)$ is any
`n`-qubit unitary (possibly entangling among qubits $2, \dots, n+1$) and any circuit $W$,
$\mathbb{P}_{UW\Phi(x)}\{m^1 = 1\} = \mathbb{P}_{U'W\Phi(x)}\{m^1 = 1\}$. -/
theorem remark_qubit_noise_part1 {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    {n : ℕ} (W : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ)
    (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1))))
    (U₁ : Ω → Matrix (Fin 2) (Fin 2) ℂ)
    (U_rest : Ω → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hU_rest : ∀ ω, U_rest ω ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    expectedMeasProb P (fun ω ↦ applyMat (firstQubitKronecker (U₁ ω) (U_rest ω) * W) ψ) =
      expectedMeasProb P (fun ω ↦ applyMat (firstQubitOnly (U₁ ω) * W) ψ) := by
  rw [expectedMeasProb_eq_integral, expectedMeasProb_eq_integral]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [applyMat_mul, applyMat_mul]
  exact measProb_firstQubitKronecker_eq (U₁ ω) (hU_rest ω) (applyMat W ψ)

/-- **Remark 1, Part (2)** (`arXiv:2211.06492`, Section 2.2): for a circuit
$W = W_1 \otimes W_{2:(n+1)}$ with unitary $W_{2:(n+1)}$ and arbitrary random noise
$U = U_1 \otimes U_{2:(n+1)}$, $V = V_1 \otimes V_{2:(n+1)}$ with unitary
$U_{2:(n+1)}, V_{2:(n+1)}$,
$\mathbb{P}_{UWV\Phi(x)}\{m^1 = 1\} = \mathbb{P}_{U'WV'\Phi(x)}\{m^1 = 1\}$. -/
theorem remark_qubit_noise_part2 {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    {n : ℕ} (W₁ : Matrix (Fin 2) (Fin 2) ℂ)
    (W_rest : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hW_rest : W_rest ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1))))
    (U₁ V₁ : Ω → Matrix (Fin 2) (Fin 2) ℂ)
    (U_rest V_rest : Ω → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hU_rest : ∀ ω, U_rest ω ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hV_rest : ∀ ω, V_rest ω ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    expectedMeasProb P
        (fun ω ↦
          applyMat
            (firstQubitKronecker (U₁ ω) (U_rest ω) * firstQubitKronecker W₁ W_rest *
              firstQubitKronecker (V₁ ω) (V_rest ω))
            ψ) =
      expectedMeasProb P
        (fun ω ↦
          applyMat
            (firstQubitOnly (U₁ ω) * firstQubitKronecker W₁ W_rest * firstQubitOnly (V₁ ω)) ψ) := by
  rw [expectedMeasProb_eq_integral, expectedMeasProb_eq_integral]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact measProb_product_circuit_eq (U₁ ω) W₁ (V₁ ω) (hU_rest ω) hW_rest (hV_rest ω) ψ

/-- **Theorem 1, Part (1)** (`\label{thm:qubit_noise}`, `arXiv:2211.06492`, Section 2.2):
Under single-qubit circuit noise $U = U_1 \otimes U_2 \otimes \cdots \otimes U_{n+1}$ with no
encoder noise ($V = I$), the first-qubit measurement probability $\mathbb{P}_{UW\Phi(x)}\{m^1 = 1\}$
does not depend on the random unitaries $U_2, \dots, U_{n+1}$, even when $W$ is entangling:
$\mathbb{P}_{UW\Phi(x)}\{m^1 = 1\} = \mathbb{P}_{U'W\Phi(x)}\{m^1 = 1\}$ where
$U' = U_1 \otimes I_2 \otimes \cdots \otimes I_2$. -/
theorem thm_qubit_noise_part1 {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    {n : ℕ} (W : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ)
    (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1))))
    (U : Ω → Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (hU : ∀ ω (j : Fin n), U ω j.succ ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    expectedMeasProb P (fun ω ↦ applyMat (Matrix.qubitTensor (n + 1) (U ω) * W) ψ) =
      expectedMeasProb P (fun ω ↦ applyMat (firstQubitOnly (U ω 0) * W) ψ) := by
  have hsplit : ∀ ω, Matrix.qubitTensor (n + 1) (U ω) =
      firstQubitKronecker (U ω 0) (Matrix.qubitTensor n (fun j ↦ U ω j.succ)) := fun ω ↦
    qubitTensor_succ_eq_firstQubitKronecker n (U ω)
  simp_rw [hsplit]
  exact remark_qubit_noise_part1 P W ψ (fun ω ↦ U ω 0)
    (fun ω ↦ Matrix.qubitTensor n (fun j ↦ U ω j.succ))
    (fun ω ↦ qubitTensor_mem_unitaryGroup (hU ω))

/-- **Theorem 1, Part (2)** (`\label{thm:qubit_noise}`, `arXiv:2211.06492`, Section 2.2):
If $W = W_1 \otimes W_2 \otimes \cdots \otimes W_{n+1}$ has no entangling gates, then under
single-qubit circuit noise $U = U_1 \otimes \cdots \otimes U_{n+1}$ and encoder noise
$V = V_1 \otimes \cdots \otimes V_{n+1}$,
$\mathbb{P}_{UWV\Phi(x)}\{m^1 = 1\} = \mathbb{P}_{U'WV'\Phi(x)}\{m^1 = 1\}$ where
$U' = U_1 \otimes I_2 \otimes \cdots \otimes I_2$ and
$V' = V_1 \otimes I_2 \otimes \cdots \otimes I_2$. -/
theorem thm_qubit_noise_part2 {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    {n : ℕ} (W : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : ∀ j : Fin n, W j.succ ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1))))
    (U V : Ω → Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (hU : ∀ ω (j : Fin n), U ω j.succ ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hV : ∀ ω (j : Fin n), V ω j.succ ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    expectedMeasProb P
        (fun ω ↦
          applyMat
            (Matrix.qubitTensor (n + 1) (U ω) * Matrix.qubitTensor (n + 1) W *
              Matrix.qubitTensor (n + 1) (V ω))
            ψ) =
      expectedMeasProb P
        (fun ω ↦
          applyMat
            (firstQubitOnly (U ω 0) * Matrix.qubitTensor (n + 1) W *
              firstQubitOnly (V ω 0))
            ψ) := by
  have hsplitU : ∀ ω, Matrix.qubitTensor (n + 1) (U ω) =
      firstQubitKronecker (U ω 0) (Matrix.qubitTensor n (fun j ↦ U ω j.succ)) := fun ω ↦
    qubitTensor_succ_eq_firstQubitKronecker n (U ω)
  have hsplitV : ∀ ω, Matrix.qubitTensor (n + 1) (V ω) =
      firstQubitKronecker (V ω 0) (Matrix.qubitTensor n (fun j ↦ V ω j.succ)) := fun ω ↦
    qubitTensor_succ_eq_firstQubitKronecker n (V ω)
  have hsplitW : Matrix.qubitTensor (n + 1) W =
      firstQubitKronecker (W 0) (Matrix.qubitTensor n (fun j ↦ W j.succ)) :=
    qubitTensor_succ_eq_firstQubitKronecker n W
  simp_rw [hsplitU, hsplitV, hsplitW]
  exact remark_qubit_noise_part2 P (W 0) (Matrix.qubitTensor n (fun j ↦ W j.succ))
    (qubitTensor_mem_unitaryGroup hW) ψ (fun ω ↦ U ω 0) (fun ω ↦ V ω 0)
    (fun ω ↦ Matrix.qubitTensor n (fun j ↦ U ω j.succ))
    (fun ω ↦ Matrix.qubitTensor n (fun j ↦ V ω j.succ))
    (fun ω ↦ qubitTensor_mem_unitaryGroup (hU ω))
    (fun ω ↦ qubitTensor_mem_unitaryGroup (hV ω))

/-- Non-degenerate 2-qubit witness for Theorem 1 with an entangling CNOT circuit `W`, non-trivial
single-qubit unitaries on both qubits, and a non-zero first-qubit measurement probability. -/
theorem thm_qubit_noise_witness :
    let W : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
      Matrix.of fun i j ↦
        if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0
    let U : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![pauliMat 1, pauliMat 2]
    let ψ : EuclideanSpace ℂ (Fin (2 ^ 2)) :=
      WithLp.toLp 2 ![1, 0, 0, 0]
    W ∈ Matrix.unitaryGroup (Fin (2 ^ 2)) ℂ ∧
      (∀ j : Fin 1, U j.succ ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      ‖ψ‖ = 1 ∧
      measProb (applyMat (Matrix.qubitTensor 2 U * W) ψ) =
        measProb (applyMat (firstQubitOnly (U 0) * W) ψ) ∧
      measProb (applyMat (Matrix.qubitTensor 2 U * W) ψ) = 1 := by
  intro W U ψ
  have hW : W ∈ Matrix.unitaryGroup (Fin (2 ^ 2)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, Matrix.mul_apply]
  have hU : ∀ j : Fin 1, U j.succ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    intro j
    fin_cases j
    exact pauliMat_mem_unitaryGroup 2
  have hψ : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      simp [ψ, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    nlinarith [norm_nonneg ψ]
  have heq : measProb (applyMat (Matrix.qubitTensor 2 U * W) ψ) =
      measProb (applyMat (firstQubitOnly (U 0) * W) ψ) := by
    have h1 := thm_qubit_noise_part1 (MeasureTheory.Measure.dirac ()) W ψ (fun _ ↦ U) (fun _ ↦ hU)
    rw [expectedMeasProb_eq_integral, expectedMeasProb_eq_integral] at h1
    simpa [MeasureTheory.integral_dirac] using h1
  have hval : measProb (applyMat (firstQubitOnly (U 0) * W) ψ) = 1 := by
    rw [measProb_eq_norm_sq_botBlock, applyMat_mul, botBlock_applyMat_firstQubitOnly]
    have h00 : firstQubitEquiv 1 (0, 0) = 0 := Fin.ext (by rw [firstQubitEquiv_val]; norm_num)
    have h01 : firstQubitEquiv 1 (0, 1) = 1 := Fin.ext (by rw [firstQubitEquiv_val]; norm_num)
    have h10 : firstQubitEquiv 1 (1, 0) = 2 := Fin.ext (by rw [firstQubitEquiv_val]; norm_num)
    have h11 : firstQubitEquiv 1 (1, 1) = 3 := Fin.ext (by rw [firstQubitEquiv_val]; norm_num)
    have htopW : topBlock (applyMat W ψ) = WithLp.toLp 2 ![1, 0] := by
      ext k
      fin_cases k
      · simp [W, ψ, topBlock_apply, h00, Matrix.mulVec, dotProduct]
      · simp [W, ψ, topBlock_apply, h01, Matrix.mulVec, dotProduct]
    have hbotW : botBlock (applyMat W ψ) = 0 := by
      ext k
      fin_cases k
      · simp [W, ψ, botBlock_apply, h10, Matrix.mulVec, dotProduct]
      · simp [W, ψ, botBlock_apply, h11, Matrix.mulVec, dotProduct]
    rw [htopW, hbotW]
    simp [U, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  exact ⟨hW, hU, hψ, heq, heq.trans hval⟩

end RemarkAndTheorem1

end Papers.arxiv_2211_06492
