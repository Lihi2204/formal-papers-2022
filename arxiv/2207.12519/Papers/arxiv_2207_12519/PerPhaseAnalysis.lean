module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven H. Low,
   "A Three-phase Power Flow Model and Balanced Network Analysis",
   arXiv:2207.12519 (v1), https://arxiv.org/abs/2207.12519.
   Original paper copyright (c) 2022 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2207_12519.PerPhaseNetwork

/-!
# Per-Phase Analysis of Balanced Three-Phase Networks (`arXiv:2207.12519v1`, Sections 4.3–4.5)

This module formalizes the per-phase analysis equivalence theorems and balanced internal-variable
recovery formulas of Steven H. Low's *A Three-phase Power Flow Model and Balanced Network Analysis*
(`arXiv:2207.12519v1`, Sections 4.3, 4.4, and 4.5):

- **Zero-sequence extraction and Lemma 4 (`lemma:balanced.1`)**:
  For every balanced three-phase solution `(V, I)`, its bus-wise zero-sequence averages
  `(γ̂, β̂)` solve the per-phase zero-sequence network
  (`balancedSolution_zeroSeq_isZeroSeqSolution`).
  When `A_{22}^0 := A_{22} + diag (ε_j · 1_{j ∈ N_i^Y})` is invertible and assumptions C1–C2 hold,
  all zero-sequence voltages vanish (`lemma4_part1_repaired`), and the non-voltage terminal
  voltages satisfy `(A_{22}' ⊗ₖ 1) *ᵥ V_{-v} = b ⊗ α₊` (`lemma4_part2_repaired`). When
  `N_i^Y = ∅`, `A_{22}^0 = A_{22}`, yielding the unamended corollaries
  `lemma4_part1_of_no_impedanceY` and `lemma4_part2_of_no_impedanceY`.
- **Per-phase analysis under C1 and C2 (Theorem 2, `thm:1phiNk.C1C2`, Section 4.3)**:
  `theorem2_perPhaseAnalysis_repaired` proves that under invertibility of `A_{22}^0` and `A_{22}'`
  and assumptions C1–C2, `(V, I)` is the unique balanced three-phase solution iff
  `V = v ⊗ α₊` and `I = i ⊗ α₊` (where `(v, i)` is the unique positive-sequence solution), with
  unamended corollary `theorem2_perPhaseAnalysis_of_no_impedanceY` when `N_i^Y = ∅`.
  Steps 2 and 3 recover internal `(V_j^{Y/Δ}, I_j^{Y/Δ}, s_j^{Y/Δ})` in
  `step2_balanced_yInternal_C1C2`, `step3_balanced_deltaInternal_C1C2`, and
  `step3_balanced_deltaInternal_C1C2_zeroBeta`.
- **General extension without C1 and C2 (Theorem 3, `thm:1phiNk`, Section 4.4)**:
  `theorem3_perPhaseAnalysis_repaired` proves that under invertibility of `A_{22}^0` and `A_{22}'`
  (without C1–C2), `(V, I)` is the unique balanced three-phase solution iff
  `V = v ⊗ α₊ + γ̃ ⊗ 1` and `I = i ⊗ α₊ + β̃ ⊗ 1`, where `(v, i)` is the unique positive-sequence
  solution and `(γ̃, β̃)` is the unique zero-sequence solution (`theorem3_forward_exists` gives the
  existential forward direction, and `theorem3_perPhaseAnalysis_of_no_impedanceY` gives the
  `N_i^Y = ∅` corollary). Modified Steps 2 and 3 are verified in `step2_balanced_yInternal_general`
  and `step3_balanced_deltaInternal_general`.

## Main declarations

- `kronecker_one_mulVec_eq_iff`, `zeroSeqAvg`, `balancedSolution_zeroSeq_isZeroSeqSolution`,
  `balancedSolution_residual_eq`: Kronecker inversion and zero/positive-sequence decomposition.
- `lemma4_part1_repaired`, `lemma4_part1_of_no_impedanceY`, `lemma4_part2_repaired`,
  `lemma4_part2_of_no_impedanceY`: Lemma 4 (`lemma:balanced.1`), repaired and `N_i^Y = ∅`
  specialization.
- `isBalancedThreePhaseSolution_of_perPhase_and_zeroSeq`, `theorem2_perPhaseAnalysis_repaired`,
  `theorem2_perPhaseAnalysis_of_no_impedanceY`, `theorem2_solution_kcl`,
  `step2_balanced_yInternal_C1C2`, `step3_balanced_deltaInternal_C1C2`,
  `step3_balanced_deltaInternal_C1C2_zeroBeta`:
  Theorem 2 (`thm:1phiNk.C1C2`) and Section 4.3 Steps 2–3.
- `theorem3_perPhaseAnalysis_repaired`, `theorem3_forward_exists`,
  `theorem3_perPhaseAnalysis_of_no_impedanceY`, `step2_balanced_yInternal_general`,
  `step3_balanced_deltaInternal_general`:
  Theorem 3 (`thm:1phiNk`) and Section 4.4 modified Steps 2–3.

## Source correspondence

- `BalancedNk.tex`:
  - Section 4.3 (`\label{...subsec:1pAnalysis}`, lines 431–496, `thm:1phiNk.C1C2`):
    `theorem2_perPhaseAnalysis_repaired`, `theorem2_perPhaseAnalysis_of_no_impedanceY`,
    `step2_balanced_yInternal_C1C2`, `step3_balanced_deltaInternal_C1C2`.
  - Section 4.4 (`\label{...subsec:extension}`, lines 498–583, `thm:1phiNk`):
    `theorem3_perPhaseAnalysis_repaired`, `theorem3_forward_exists`,
    `theorem3_perPhaseAnalysis_of_no_impedanceY`, `step2_balanced_yInternal_general`,
    `step3_balanced_deltaInternal_general`.
  - Section 4.5 (`\label{...subsec:equivalence}`, lines 589–824, `lemma:balanced.1`):
    `balancedSolution_zeroSeq_isZeroSeqSolution`, `lemma4_part1_repaired`,
    `lemma4_part1_of_no_impedanceY`, `lemma4_part2_repaired`,
    `lemma4_part2_of_no_impedanceY`.

## Formalization Notes

See `BalancedExamples.lean` and `README.md#formalization-notes` for standing-assumption-compliant
counterexamples to
the three Section 4 statement discrepancies in `arXiv:2207.12519v1` (`A_{22}` vs `A_{22}^0` in
Lemma 4 and Theorem 2, the unconstrained existential converse in Theorem 3, and the `+ β̃_j • 1`
sign in Section 4.4 Step 2).
-/

@[expose] public section

namespace Papers.arxiv_2207_12519

open Complex Matrix
open scoped BigOperators Kronecker

/-! ### 1. Kronecker invertibility and zero-sequence extraction -/

/-- If `A` is a unit matrix over `ℂ`, then `A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)` is a unit matrix
with explicit inverse `A⁻¹ ⊗ₖ 1`. -/
theorem kronecker_one_mulVec_eq_iff {N : Type*} [Fintype N] [DecidableEq N]
    {A : Matrix N N ℂ} (hA : IsUnit A) (X Y : N × Fin 3 → ℂ) :
    (A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ X = Y ↔
      X = (A⁻¹ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ Y := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hL : (A⁻¹ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
      (A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul A hdet, Matrix.mul_one,
      Matrix.one_kronecker_one]
  have hR : (A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
      (A⁻¹ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv A hdet, Matrix.mul_one,
      Matrix.one_kronecker_one]
  constructor
  · intro h
    calc
      X = ((A⁻¹ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
            (A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ))) *ᵥ X := by rw [hL, one_mulVec]
      _ = (A⁻¹ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ
            ((A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ X) := by rw [← mulVec_mulVec]
      _ = (A⁻¹ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ Y := by rw [h]
  · intro h
    calc
      (A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ X
        = (A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ
            ((A⁻¹ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ Y) := by rw [h]
      _ = ((A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
            (A⁻¹ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ))) *ᵥ Y := by rw [mulVec_mulVec]
      _ = Y := by rw [hR, one_mulVec]

/-- Bus-wise zero-sequence voltage average `γ̂_j := (1 / 3) * (1 ⬝ᵥ V_j)`. -/
noncomputable def zeroSeqAvg {N : Type*} (V : N × Fin 3 → ℂ) (j : N) : ℂ :=
  (1 / 3 : ℂ) * (onesThree ⬝ᵥ busSlice V j)

@[simp, grind =]
theorem zeroSeqAvg_apply {N : Type*} (V : N × Fin 3 → ℂ) (j : N) :
    zeroSeqAvg V j = (1 / 3 : ℂ) * (onesThree ⬝ᵥ busSlice V j) := rfl

/-- Zero-sequence extraction: for any balanced three-phase solution `(V, I)`, the bus-wise
zero-sequence averages `(γ̂, β̂) := (zeroSeqAvg V, zeroSeqAvg I)` satisfy `IsZeroSeqSolution`. -/
theorem balancedSolution_zeroSeq_isZeroSeqSolution {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    {V I : N × Fin 3 → ℂ} (hsol : IsBalancedThreePhaseSolution prob V I) :
    IsZeroSeqSolution prob (zeroSeqAvg V) (zeroSeqAvg I) := by
  rcases hsol with ⟨hIY, hdev⟩
  rw [isZeroSeqSolution_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext j
    rw [zeroSeqAvg_apply, hIY]
    exact zeroSeq_kronecker_one_mulVec (perPhaseAdmittanceMatrix prob.network) V j
  · intro j hvj
    have hj := hdev j
    cases hd : prob.device j with
    | voltageY lam γ =>
      rw [hd, BalancedDeviceSpec.balancedExternalVI_voltageY] at hj
      rw [zeroSeqAvg_apply, hj, dotProduct_add, dotProduct_smul, dotProduct_smul,
        onesThree_dotProduct_alphaPos, onesThree_dotProduct_onesThree, smul_zero, zero_add,
        smul_eq_mul, BalancedDeviceSpec.specGamma_voltageY]
      ring
    | voltageDelta lam γ β =>
      rw [hd, BalancedDeviceSpec.balancedExternalVI_voltageDelta] at hj
      rw [zeroSeqAvg_apply, hj, dotProduct_add, dotProduct_smul, dotProduct_smul,
        onesThree_dotProduct_alphaPos, onesThree_dotProduct_onesThree, smul_zero, zero_add,
        smul_eq_mul, BalancedDeviceSpec.specGamma_voltageDelta]
      ring
    | currentY _ _ | currentDelta _ | impedanceY _ _ | impedanceDelta _ _ =>
      rw [BalancedAnalysisProblem.isVoltageBus_iff, hd] at hvj
      simp at hvj
  · intro j hnvj
    have hj := hdev j
    cases hd : prob.device j with
    | voltageY _ _ | voltageDelta _ _ _ =>
      rw [BalancedAnalysisProblem.isNonVoltageBus_iff, hd] at hnvj
      simp at hnvj
    | currentY mu γ =>
      rw [hd, BalancedDeviceSpec.balancedExternalVI_currentY] at hj
      rw [zeroSeqAvg_apply, hj, dotProduct_neg, dotProduct_smul, onesThree_dotProduct_alphaPos,
        smul_zero, neg_zero, mul_zero, BalancedDeviceSpec.zeroSeqAdmittance_currentY, neg_zero,
        zero_mul]
    | currentDelta mu =>
      rw [hd, BalancedDeviceSpec.balancedExternalVI_currentDelta] at hj
      rw [zeroSeqAvg_apply, hj, dotProduct_neg, dotProduct_smul, onesThree_dotProduct_alphaPos,
        smul_zero, neg_zero, mul_zero, BalancedDeviceSpec.zeroSeqAdmittance_currentDelta, neg_zero,
        zero_mul]
    | impedanceY eps γ =>
      rw [hd, BalancedDeviceSpec.balancedExternalVI_impedanceY] at hj
      rw [zeroSeqAvg_apply, hj, dotProduct_neg, dotProduct_smul, dotProduct_sub, dotProduct_smul,
        onesThree_dotProduct_onesThree, smul_eq_mul, smul_eq_mul,
        BalancedDeviceSpec.zeroSeqAdmittance_impedanceY, BalancedDeviceSpec.specGamma_impedanceY,
        zeroSeqAvg_apply]
      ring
    | impedanceDelta eps β =>
      rw [hd, BalancedDeviceSpec.balancedExternalVI_impedanceDelta] at hj
      rw [zeroSeqAvg_apply, hj, dotProduct_neg, dotProduct_smul, dotProduct_sub, dotProduct_smul,
        onesThree_dotProduct_onesThree, smul_eq_mul, smul_eq_mul,
        BalancedDeviceSpec.zeroSeqAdmittance_impedanceDelta]
      ring

/-! ### 2. Positive-sequence residual equation and Lemma 4 (`lemma:balanced.1`) -/

/-- Positive-sequence residual equation: for any balanced three-phase solution `(V, I)`, letting
`W := V - kronVec (zeroSeqAvg V) onesThree`, the non-voltage restriction `W_{-v}` satisfies
`(A_{22}' ⊗ₖ 1) *ᵥ W_{-v} = kronVec (perPhaseRHS prob) alphaPos`. -/
theorem balancedSolution_residual_eq {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    {V I : N × Fin 3 → ℂ} (hsol : IsBalancedThreePhaseSolution prob V I) :
    (submatA22Prime prob ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ
        (fun jp : {j : N // prob.IsNonVoltageBus j} × Fin 3 ↦
          V (jp.1.val, jp.2) - zeroSeqAvg V jp.1.val) =
      kronVec (perPhaseRHS prob) alphaPos := by
  have hzero := balancedSolution_zeroSeq_isZeroSeqSolution prob hsol
  rcases hsol with ⟨hIY, hdev⟩
  rcases hzero with ⟨hβY, hγv, hβnv⟩
  let W : N × Fin 3 → ℂ := fun jp ↦ V jp - zeroSeqAvg V jp.1
  let J : N × Fin 3 → ℂ := fun jp ↦ I jp - zeroSeqAvg I jp.1
  have hW_v : ∀ (k : N), prob.IsVoltageBus k → ∀ p : Fin 3,
      W (k, p) = (prob.device k).perPhaseVoltage * alphaPos p := by
    intro k hvk p
    have hk := hdev k
    cases hd : prob.device k with
    | voltageY lam γ =>
      rw [hd, BalancedDeviceSpec.balancedExternalVI_voltageY] at hk
      have hkp := congr_fun hk p
      simp only [busSlice_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul,
        onesThree_apply, mul_one] at hkp
      have hγk : zeroSeqAvg V k = γ := by
        simpa [hd] using hγv k hvk
      simp only [W, hkp, hγk, BalancedDeviceSpec.perPhaseVoltage_voltageY]
      ring
    | voltageDelta lam γ β =>
      rw [hd, BalancedDeviceSpec.balancedExternalVI_voltageDelta] at hk
      have hkp := congr_fun hk p
      simp only [busSlice_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        onesThree_apply, mul_one] at hkp
      have hγk : zeroSeqAvg V k = γ := by
        simpa [hd] using hγv k hvk
      simp only [W, hkp, hγk, BalancedDeviceSpec.perPhaseVoltage_voltageDelta]
      ring
    | currentY _ _ | currentDelta _ | impedanceY _ _ | impedanceDelta _ _ =>
      rw [BalancedAnalysisProblem.isVoltageBus_iff, hd] at hvk
      simp at hvk
  have hJY : ∀ (j : N) (p : Fin 3),
      J (j, p) = ∑ k : N, perPhaseAdmittanceMatrix prob.network j k * W (k, p) := by
    intro j p
    have hIp := congr_fun hIY (j, p)
    rw [kronecker_one_mulVec_apply] at hIp
    have hβp : zeroSeqAvg I j =
        ∑ k : N, perPhaseAdmittanceMatrix prob.network j k * zeroSeqAvg V k :=
      congr_fun hβY j
    simp only [J, W, hIp, hβp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hJ_nv : ∀ (j : N), prob.IsNonVoltageBus j → ∀ p : Fin 3,
      J (j, p) + (prob.device j).perPhaseAdmittance * W (j, p) =
        (prob.device j).perPhaseCurrent * alphaPos p := by
    intro j hnvj p
    have hj := hdev j
    have hβj := hβnv j hnvj
    cases hd : prob.device j with
    | voltageY _ _ | voltageDelta _ _ _ =>
      rw [BalancedAnalysisProblem.isNonVoltageBus_iff, hd] at hnvj
      simp at hnvj
    | currentY mu γ =>
      rw [hd, BalancedDeviceSpec.balancedExternalVI_currentY] at hj
      have hjp := congr_fun hj p
      simp only [busSlice_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, one_mul] at hjp
      simp only [hd, BalancedDeviceSpec.zeroSeqAdmittance_currentY, neg_zero, zero_mul] at hβj
      simp only [J, hjp, hβj, BalancedDeviceSpec.perPhaseAdmittance_currentY,
        BalancedDeviceSpec.perPhaseCurrent_currentY, zero_mul, sub_zero, add_zero, neg_mul]
    | currentDelta mu =>
      rw [hd, BalancedDeviceSpec.balancedExternalVI_currentDelta] at hj
      have hjp := congr_fun hj p
      simp only [busSlice_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hjp
      simp only [hd, BalancedDeviceSpec.zeroSeqAdmittance_currentDelta, neg_zero, zero_mul] at hβj
      simp only [J, hjp, hβj, BalancedDeviceSpec.perPhaseAdmittance_currentDelta,
        BalancedDeviceSpec.perPhaseCurrent_currentDelta, zero_mul, sub_zero, add_zero, neg_mul]
    | impedanceY eps γ =>
      rw [hd, BalancedDeviceSpec.balancedExternalVI_impedanceY] at hj
      have hjp := congr_fun hj p
      simp only [busSlice_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, one_mul,
        onesThree_apply, mul_one] at hjp
      simp only [hd, BalancedDeviceSpec.zeroSeqAdmittance_impedanceY,
        BalancedDeviceSpec.specGamma_impedanceY] at hβj
      simp only [J, W, hjp, hβj, BalancedDeviceSpec.perPhaseAdmittance_impedanceY,
        BalancedDeviceSpec.perPhaseCurrent_impedanceY, zero_mul]
      ring
    | impedanceDelta eps β =>
      rw [hd, BalancedDeviceSpec.balancedExternalVI_impedanceDelta] at hj
      have hjp := congr_fun hj p
      simp only [busSlice_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        onesThree_apply, mul_one] at hjp
      simp only [hd, BalancedDeviceSpec.zeroSeqAdmittance_impedanceDelta, neg_zero, zero_mul] at hβj
      simp only [J, W, hjp, hβj, BalancedDeviceSpec.perPhaseAdmittance_impedanceDelta,
        BalancedDeviceSpec.perPhaseCurrent_impedanceDelta, zero_mul]
      rw [zeroSeqAvg_apply]
      ring
  ext ⟨⟨j, hj⟩, p⟩
  rw [kronecker_one_mulVec_apply, kronVec_apply, perPhaseRHS_def, Pi.sub_apply,
    perPhaseCurrentSpecNonV_apply]
  have hA22' : ∑ k : {k : N // prob.IsNonVoltageBus k},
        submatA22Prime prob ⟨j, hj⟩ k * W (k.val, p) =
      (∑ k : {k : N // prob.IsNonVoltageBus k},
          perPhaseAdmittanceMatrix prob.network j k.val * W (k.val, p)) +
        (prob.device j).perPhaseAdmittance * W (j, p) := by
    simp only [submatA22Prime_def, Matrix.add_apply, submatA22_apply, Matrix.diagonal_apply,
      add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single (⟨j, hj⟩ : {k : N // prob.IsNonVoltageBus k})]
    · simp
    · intro k _ hkj
      rw [ite_eq_right hkj.symm, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ (⟨j, hj⟩ : {k : N // prob.IsNonVoltageBus k})) hmem
  have hA21 : (submatA21 prob *ᵥ perPhaseVoltageSpec prob) ⟨j, hj⟩ * alphaPos p =
      ∑ k : {k : N // prob.IsVoltageBus k},
        perPhaseAdmittanceMatrix prob.network j k.val * W (k.val, p) := by
    simp only [mulVec, dotProduct, submatA21_apply, perPhaseVoltageSpec_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hW_v k.val k.property p, mul_assoc]
  have hsum : (∑ k : {k : N // prob.IsVoltageBus k},
        perPhaseAdmittanceMatrix prob.network j k.val * W (k.val, p)) +
      (∑ k : {k : N // prob.IsNonVoltageBus k},
        perPhaseAdmittanceMatrix prob.network j k.val * W (k.val, p)) = J (j, p) := by
    rw [hJY j p]
    exact sum_voltage_add_nonVoltage prob
      (fun k ↦ perPhaseAdmittanceMatrix prob.network j k * W (k, p))
  have hbus := hJ_nv j hj p
  change ∑ k : {k : N // prob.IsNonVoltageBus k},
    submatA22Prime prob ⟨j, hj⟩ k * W (k.val, p) = _
  rw [hA22', sub_mul, hA21]
  linear_combination hsum + hbus

/-- Repaired Part 1 of the balanced-voltage lemma: under assumptions C1 and C2, if the exact
zero-sequence matrix `A_{22}^0 := A_{22} + diag (ε_j · 1_{j ∈ N_i^Y})` is invertible, then every
balanced three-phase solution `(V, I)` has zero zero-sequence voltage `γ̂_j = 0` and zero
zero-sequence current `β̂_j = 0` at every bus `j ∈ N` (in particular `γ_j = 0` for all
$j \in N_c^\Delta \cup N_i^\Delta$). -/
theorem lemma4_part1_repaired {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (hA220 : IsUnit (submatA22Zero prob)) (hC1 : prob.AssumesC1) (hC2 : prob.AssumesC2)
    {V I : N × Fin 3 → ℂ} (hsol : IsBalancedThreePhaseSolution prob V I) :
    zeroSeqAvg V = 0 ∧ zeroSeqAvg I = 0 := by
  have huniq := (zeroSeqSolution_existsUnique prob hA220).2
  have h0 := huniq 0 0 (zeroSeqSolution_zero_of_C1_C2 prob hC1 hC2)
  have hsol0 := huniq (zeroSeqAvg V) (zeroSeqAvg I)
    (balancedSolution_zeroSeq_isZeroSeqSolution prob hsol)
  exact ⟨hsol0.1.trans h0.1.symm, hsol0.2.trans h0.2.symm⟩

/-- Unamended Part 1 of the balanced-voltage lemma when no bus hosts a $Y$-configured impedance
($N_i^Y = \emptyset$): invertibility of `A_{22}` alone implies `γ̂ = 0` and `β̂ = 0`. -/
theorem lemma4_part1_of_no_impedanceY {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (hno : ∀ j : N, (prob.device j).kind ≠ .impedanceY)
    (hA22 : IsUnit (submatA22 prob)) (hC1 : prob.AssumesC1) (hC2 : prob.AssumesC2)
    {V I : N × Fin 3 → ℂ} (hsol : IsBalancedThreePhaseSolution prob V I) :
    zeroSeqAvg V = 0 ∧ zeroSeqAvg I = 0 := by
  have hA220 : IsUnit (submatA22Zero prob) := by
    rwa [submatA22Zero_eq_submatA22_of_no_impedanceY prob hno]
  exact lemma4_part1_repaired prob hA220 hC1 hC2 hsol

/-- Repaired Part 2 of the balanced-voltage lemma: under assumptions C1 and C2 and invertibility
of `A_{22}^0`, the non-voltage terminal voltage `V_{-v}` satisfies
`(A_{22}' ⊗ₖ 1) *ᵥ V_{-v} = b ⊗ α₊`; if moreover `A_{22}'` is invertible, then
`V_{-v} = (A_{22}'⁻¹ *ᵥ b) ⊗ α₊`. -/
theorem lemma4_part2_repaired {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (hA220 : IsUnit (submatA22Zero prob)) (hC1 : prob.AssumesC1) (hC2 : prob.AssumesC2)
    {V I : N × Fin 3 → ℂ} (hsol : IsBalancedThreePhaseSolution prob V I) :
    (submatA22Prime prob ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ
        restrictThreePhase prob.IsNonVoltageBus V =
      kronVec (perPhaseRHS prob) alphaPos ∧
      (IsUnit (submatA22Prime prob) →
        restrictThreePhase prob.IsNonVoltageBus V =
          kronVec ((submatA22Prime prob)⁻¹ *ᵥ perPhaseRHS prob) alphaPos) := by
  have hγ0 := (lemma4_part1_repaired prob hA220 hC1 hC2 hsol).1
  have hres := balancedSolution_residual_eq prob hsol
  have hEq : (fun jp : {j : N // prob.IsNonVoltageBus j} × Fin 3 ↦
        V (jp.1.val, jp.2) - zeroSeqAvg V jp.1.val) =
      restrictThreePhase prob.IsNonVoltageBus V := by
    ext ⟨⟨j, hj⟩, p⟩
    have hγj : zeroSeqAvg V j = 0 := congr_fun hγ0 j
    simp only [hγj, sub_zero, restrictThreePhase_apply]
  rw [hEq] at hres
  refine ⟨hres, fun hA22' ↦ ?_⟩
  rw [kronecker_one_mulVec_eq_iff hA22'] at hres
  rw [hres, kronecker_one_mulVec_kronVec]

/-- Unamended Part 2 of the balanced-voltage lemma when $N_i^Y = \emptyset$. -/
theorem lemma4_part2_of_no_impedanceY {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (hno : ∀ j : N, (prob.device j).kind ≠ .impedanceY)
    (hA22 : IsUnit (submatA22 prob)) (hC1 : prob.AssumesC1) (hC2 : prob.AssumesC2)
    {V I : N × Fin 3 → ℂ} (hsol : IsBalancedThreePhaseSolution prob V I) :
    (submatA22Prime prob ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ
        restrictThreePhase prob.IsNonVoltageBus V =
      kronVec (perPhaseRHS prob) alphaPos ∧
      (IsUnit (submatA22Prime prob) →
        restrictThreePhase prob.IsNonVoltageBus V =
          kronVec ((submatA22Prime prob)⁻¹ *ᵥ perPhaseRHS prob) alphaPos) := by
  have hA220 : IsUnit (submatA22Zero prob) := by
    rwa [submatA22Zero_eq_submatA22_of_no_impedanceY prob hno]
  exact lemma4_part2_repaired prob hA220 hC1 hC2 hsol

/-! ### 3. General per-phase analysis (`thm:1phiNk`) and C1–C2 theorem (`thm:1phiNk.C1C2`) -/

/-- Superposition construction: combining any per-phase positive-sequence solution `(v, i)` with
any per-phase zero-sequence solution `(γ̃, β̃)` produces a balanced three-phase solution
`V = v ⊗ α₊ + γ̃ ⊗ 1`, `I = i ⊗ α₊ + β̃ ⊗ 1`. -/
theorem isBalancedThreePhaseSolution_of_perPhase_and_zeroSeq {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    {v i γt βt : N → ℂ}
    (hpos : IsPerPhaseSolution prob v i) (hzero : IsZeroSeqSolution prob γt βt) :
    IsBalancedThreePhaseSolution prob
      (kronVec v alphaPos + kronVec γt onesThree)
      (kronVec i alphaPos + kronVec βt onesThree) := by
  rcases hpos with ⟨hiY, hv, hc, himp⟩
  rcases hzero with ⟨hβY, hγv, hβnv⟩
  rw [isBalancedThreePhaseSolution_iff]
  refine ⟨?_, ?_⟩
  · rw [mulVec_add, kronecker_one_mulVec_kronVec, kronecker_one_mulVec_kronVec, ← hiY, ← hβY]
  · intro j
    have hVslice : busSlice (kronVec v alphaPos + kronVec γt onesThree) j =
        v j • alphaPos + γt j • onesThree := by
      ext p
      simp [busSlice_apply, kronVec_apply]
    have hIslice : busSlice (kronVec i alphaPos + kronVec βt onesThree) j =
        i j • alphaPos + βt j • onesThree := by
      ext p
      simp [busSlice_apply, kronVec_apply]
    rw [hVslice, hIslice]
    cases hd : prob.device j with
    | voltageY lam γ =>
      have hvj : v j = lam := by
        simpa [hd] using hv j (by rw [BalancedAnalysisProblem.isVoltageBus_iff, hd]; simp)
      have hγj : γt j = γ := by
        simpa [hd] using hγv j (by rw [BalancedAnalysisProblem.isVoltageBus_iff, hd]; simp)
      rw [BalancedDeviceSpec.balancedExternalVI_voltageY, hvj, hγj, one_mul]
    | voltageDelta lam γ β =>
      have hvj : v j = ((1 - alpha ^ 2) / 3) * lam := by
        simpa [hd] using hv j (by rw [BalancedAnalysisProblem.isVoltageBus_iff, hd]; simp)
      have hγj : γt j = γ := by
        simpa [hd] using hγv j (by rw [BalancedAnalysisProblem.isVoltageBus_iff, hd]; simp)
      rw [BalancedDeviceSpec.balancedExternalVI_voltageDelta, hvj, hγj]
    | currentY mu γ =>
      have hcj : i j = -mu := by
        simpa [hd] using hc j (by rw [BalancedAnalysisProblem.isCurrentBus_iff, hd]; simp)
      have hβj : βt j = 0 := by
        simpa [hd] using hβnv j (by rw [BalancedAnalysisProblem.isNonVoltageBus_iff, hd]; simp)
      rw [BalancedDeviceSpec.balancedExternalVI_currentY, hcj, hβj, zero_smul, add_zero, one_mul,
        neg_smul]
    | currentDelta mu =>
      have hcj : i j = -((1 - alpha ^ 2) * mu) := by
        simpa [hd] using hc j (by rw [BalancedAnalysisProblem.isCurrentBus_iff, hd]; simp)
      have hβj : βt j = 0 := by
        simpa [hd] using hβnv j (by rw [BalancedAnalysisProblem.isNonVoltageBus_iff, hd]; simp)
      rw [BalancedDeviceSpec.balancedExternalVI_currentDelta, hcj, hβj, zero_smul, add_zero,
        neg_smul]
    | impedanceY eps γ =>
      have hij : i j = -eps * v j := by
        simpa [hd] using himp j (by rw [BalancedAnalysisProblem.isImpedanceBus_iff, hd]; simp)
      have hβj : βt j = -eps * (γt j - γ) := by
        simpa [hd] using hβnv j (by rw [BalancedAnalysisProblem.isNonVoltageBus_iff, hd]; simp)
      rw [BalancedDeviceSpec.balancedExternalVI_impedanceY, hij, hβj]
      ext p
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        onesThree_apply, mul_one, one_mul]
      ring
    | impedanceDelta eps β =>
      have hij : i j = -(3 * eps) * v j := by
        simpa [hd] using himp j (by rw [BalancedAnalysisProblem.isImpedanceBus_iff, hd]; simp)
      have hβj : βt j = 0 := by
        simpa [hd] using hβnv j (by rw [BalancedAnalysisProblem.isNonVoltageBus_iff, hd]; simp)
      have hdot : (1 / 3 : ℂ) * (onesThree ⬝ᵥ (v j • alphaPos + γt j • onesThree)) = γt j := by
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, onesThree_dotProduct_alphaPos,
          onesThree_dotProduct_onesThree, smul_zero, zero_add, smul_eq_mul]
        ring
      rw [BalancedDeviceSpec.balancedExternalVI_impedanceDelta, hij, hβj, hdot]
      ext p
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        onesThree_apply, mul_one, add_zero]
      ring

/-- Sharp repaired general per-phase analysis theorem (without assumptions C1 and C2):
whenever both `A_{22}^0` and `A_{22}'` are invertible, `(V, I)` is a balanced three-phase solution
(in particular, the unique solution) if and only if
`V = v ⊗ α₊ + γ̃ ⊗ 1` and `I = i ⊗ α₊ + β̃ ⊗ 1`, where `(v, i)` is the unique positive-sequence
per-phase solution and `(γ̃, β̃)` is the unique zero-sequence per-phase solution. -/
theorem theorem3_perPhaseAnalysis_repaired {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (hA220 : IsUnit (submatA22Zero prob)) (hA22' : IsUnit (submatA22Prime prob))
    (V I : N × Fin 3 → ℂ) :
    IsBalancedThreePhaseSolution prob V I ↔
      V = kronVec (perPhaseSolutionV prob) alphaPos +
          kronVec (zeroSeqSolutionGamma prob) onesThree ∧
        I = kronVec (perPhaseSolutionI prob) alphaPos +
          kronVec (zeroSeqSolutionBeta prob) onesThree := by
  have hpos := (perPhaseSolution_existsUnique prob hA22').1
  have hzero := (zeroSeqSolution_existsUnique prob hA220).1
  constructor
  · intro hsol
    have hgb := (zeroSeqSolution_existsUnique prob hA220).2 (zeroSeqAvg V) (zeroSeqAvg I)
      (balancedSolution_zeroSeq_isZeroSeqSolution prob hsol)
    have hres := balancedSolution_residual_eq prob hsol
    rw [kronecker_one_mulVec_eq_iff hA22', kronecker_one_mulVec_kronVec] at hres
    have hVeq : V = kronVec (perPhaseSolutionV prob) alphaPos +
        kronVec (zeroSeqSolutionGamma prob) onesThree := by
      ext ⟨j, p⟩
      simp only [Pi.add_apply, kronVec_apply, onesThree_apply, mul_one]
      by_cases hvj : prob.IsVoltageBus j
      · have hdev := hsol.2 j
        cases hd : prob.device j with
        | voltageY lam γ =>
          rw [hd, BalancedDeviceSpec.balancedExternalVI_voltageY] at hdev
          have hp := congr_fun hdev p
          simp only [busSlice_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul,
            onesThree_apply, mul_one] at hp
          have hγj : zeroSeqSolutionGamma prob j = γ := by
            simpa [hd] using zeroSeqSolutionGamma_of_isVoltageBus prob hvj
          have hvj' : perPhaseSolutionV prob j = lam := by
            simpa [hd] using perPhaseSolutionV_of_isVoltageBus prob hvj
          rw [hp, hvj', hγj]
        | voltageDelta lam γ β =>
          rw [hd, BalancedDeviceSpec.balancedExternalVI_voltageDelta] at hdev
          have hp := congr_fun hdev p
          simp only [busSlice_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            onesThree_apply, mul_one] at hp
          have hγj : zeroSeqSolutionGamma prob j = γ := by
            simpa [hd] using zeroSeqSolutionGamma_of_isVoltageBus prob hvj
          have hvj' : perPhaseSolutionV prob j = ((1 - alpha ^ 2) / 3) * lam := by
            simpa [hd] using perPhaseSolutionV_of_isVoltageBus prob hvj
          rw [hp, hvj', hγj]
        | currentY _ _ | currentDelta _ | impedanceY _ _ | impedanceDelta _ _ =>
          rw [BalancedAnalysisProblem.isVoltageBus_iff, hd] at hvj
          simp at hvj
      · have hnvj : prob.IsNonVoltageBus j := by
          rw [BalancedAnalysisProblem.isNonVoltageBus_iff]
          rw [BalancedAnalysisProblem.isVoltageBus_iff] at hvj
          cases hkind : (prob.device j).kind.isVoltage <;> simp_all
        have hjp := congr_fun hres (⟨j, hnvj⟩, p)
        simp only [kronVec_apply] at hjp
        have hvnv := perPhaseSolutionV_of_isNonVoltageBus prob ⟨j, hnvj⟩
        have hγj : zeroSeqAvg V j = zeroSeqSolutionGamma prob j := congr_fun hgb.1 j
        rw [hvnv, ← hγj]
        linear_combination hjp
    refine ⟨hVeq, ?_⟩
    rw [hsol.1, hVeq, mulVec_add, kronecker_one_mulVec_kronVec, kronecker_one_mulVec_kronVec,
      perPhaseSolutionI_def, zeroSeqSolutionBeta_def]
  · rintro ⟨rfl, rfl⟩
    exact isBalancedThreePhaseSolution_of_perPhase_and_zeroSeq prob hpos hzero

/-- Forward existential form of the general per-phase analysis theorem: under invertibility of
`A_{22}^0` and `A_{22}'`, the unique balanced three-phase solution `(V, I)` has the form
`V = v ⊗ α₊ + γ̃ ⊗ 1` and `I = i ⊗ α₊ + β̃ ⊗ 1` for some `(γ̃, β̃)`. -/
theorem theorem3_forward_exists {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (hA220 : IsUnit (submatA22Zero prob)) (hA22' : IsUnit (submatA22Prime prob))
    {V I : N × Fin 3 → ℂ} (hsol : IsBalancedThreePhaseSolution prob V I) :
    ∃ γt βt : N → ℂ,
      V = kronVec (perPhaseSolutionV prob) alphaPos + kronVec γt onesThree ∧
        I = kronVec (perPhaseSolutionI prob) alphaPos + kronVec βt onesThree :=
  ⟨zeroSeqSolutionGamma prob, zeroSeqSolutionBeta prob,
    (theorem3_perPhaseAnalysis_repaired prob hA220 hA22' V I).mp hsol⟩

/-- Corollary of the general per-phase analysis theorem when $N_i^Y = \emptyset$:
invertibility of `A_{22}` and `A_{22}'` suffices. -/
theorem theorem3_perPhaseAnalysis_of_no_impedanceY {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (hno : ∀ j : N, (prob.device j).kind ≠ .impedanceY)
    (hA22 : IsUnit (submatA22 prob)) (hA22' : IsUnit (submatA22Prime prob))
    (V I : N × Fin 3 → ℂ) :
    IsBalancedThreePhaseSolution prob V I ↔
      V = kronVec (perPhaseSolutionV prob) alphaPos +
          kronVec (zeroSeqSolutionGamma prob) onesThree ∧
        I = kronVec (perPhaseSolutionI prob) alphaPos +
          kronVec (zeroSeqSolutionBeta prob) onesThree := by
  have hA220 : IsUnit (submatA22Zero prob) := by
    rwa [submatA22Zero_eq_submatA22_of_no_impedanceY prob hno]
  exact theorem3_perPhaseAnalysis_repaired prob hA220 hA22' V I

/-- Sharp repaired per-phase analysis theorem under assumptions C1 and C2:
whenever `A_{22}^0` and `A_{22}'` are invertible and C1–C2 hold, `(V, I)` is the unique balanced
three-phase solution if and only if `V = v ⊗ α₊` and `I = i ⊗ α₊`, where `(v, i)` is the unique
positive-sequence per-phase solution (and consequently `1 ⬝ᵥ I_j = 0` at every bus `j`). -/
theorem theorem2_perPhaseAnalysis_repaired {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (hA220 : IsUnit (submatA22Zero prob)) (hA22' : IsUnit (submatA22Prime prob))
    (hC1 : prob.AssumesC1) (hC2 : prob.AssumesC2)
    (V I : N × Fin 3 → ℂ) :
    IsBalancedThreePhaseSolution prob V I ↔
      V = kronVec (perPhaseSolutionV prob) alphaPos ∧
        I = kronVec (perPhaseSolutionI prob) alphaPos := by
  have h0 := (zeroSeqSolution_existsUnique prob hA220).2 0 0
    (zeroSeqSolution_zero_of_C1_C2 prob hC1 hC2)
  have hkron0 : kronVec (0 : N → ℂ) onesThree = 0 := by
    ext ⟨j, p⟩
    simp [kronVec_apply]
  rw [theorem3_perPhaseAnalysis_repaired prob hA220 hA22' V I, ← h0.1, ← h0.2, hkron0, add_zero,
    add_zero]

/-- Unamended per-phase analysis theorem under assumptions C1 and C2 when $N_i^Y = \emptyset$:
invertibility of `A_{22}` and `A_{22}'` suffices. -/
theorem theorem2_perPhaseAnalysis_of_no_impedanceY {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (hno : ∀ j : N, (prob.device j).kind ≠ .impedanceY)
    (hA22 : IsUnit (submatA22 prob)) (hA22' : IsUnit (submatA22Prime prob))
    (hC1 : prob.AssumesC1) (hC2 : prob.AssumesC2)
    (V I : N × Fin 3 → ℂ) :
    IsBalancedThreePhaseSolution prob V I ↔
      V = kronVec (perPhaseSolutionV prob) alphaPos ∧
        I = kronVec (perPhaseSolutionI prob) alphaPos := by
  have hA220 : IsUnit (submatA22Zero prob) := by
    rwa [submatA22Zero_eq_submatA22_of_no_impedanceY prob hno]
  exact theorem2_perPhaseAnalysis_repaired prob hA220 hA22' hC1 hC2 V I

/-- Under assumptions C1 and C2, the unique balanced three-phase solution automatically satisfies
`1 ⬝ᵥ I_j = 0` at every bus `j` (including $\Delta$-configured voltage sources, so it also
satisfies the full external device models with KCL). -/
theorem theorem2_solution_kcl {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (hA220 : IsUnit (submatA22Zero prob)) (hA22' : IsUnit (submatA22Prime prob))
    (hC1 : prob.AssumesC1) (hC2 : prob.AssumesC2)
    {V I : N × Fin 3 → ℂ} (hsol : IsBalancedThreePhaseSolution prob V I) (j : N) :
    onesThree ⬝ᵥ busSlice I j = 0 := by
  have hI := ((theorem2_perPhaseAnalysis_repaired prob hA220 hA22' hC1 hC2 V I).mp hsol).2
  rw [hI, busSlice_kronVec, dotProduct_smul, onesThree_dotProduct_alphaPos, smul_zero]

/-! ### 4. Steps 2 and 3 internal variable recovery (Sections 4.3 and 4.4) -/

/-- General modified Step 2 recovery for a $Y$-configured device with terminal
`V_j = v_j • α₊ + γ̃_j • 1`, `I_j = i_j • α₊ + β̃_j • 1`, and neutral voltage `γ_j`:
- `V_j^Y = v_j • α₊ - (γ_j - γ̃_j) • 1`,
- `I_j^Y = -i_j • α₊ - β̃_j • 1`,
- `s_j^Y = (-v_j * star i_j + (γ_j - γ̃_j) * star β̃_j) • 1 - (v_j * star β̃_j) • α₊ +
    ((γ_j - γ̃_j) * star i_j) • α₋`. -/
theorem step2_balanced_yInternal_general (v i γ γt βt : ℂ) :
    let V : Fin 3 → ℂ := v • alphaPos + γt • onesThree
    let I : Fin 3 → ℂ := i • alphaPos + βt • onesThree
    let internal := recoverYInternal γ V I
    internal.voltage = v • alphaPos - (γ - γt) • onesThree ∧
      internal.current = -(i • alphaPos) - βt • onesThree ∧
      internal.power =
        (-(v * star i) + (γ - γt) * star βt) • onesThree -
          (v * star βt) • alphaPos +
          ((γ - γt) * star i) • alphaNeg := by
  intro V I internal
  refine ⟨?_, ?_, ?_⟩
  · ext p
    simp only [internal, recoverYInternal_voltage, V, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, onesThree_apply, mul_one]
    ring
  · ext p
    simp only [internal, recoverYInternal_current, I, Pi.neg_apply, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, onesThree_apply, mul_one]
    ring
  · ext p
    have hstar : star (alphaPos p) = alphaNeg p := congr_fun star_alphaPos p
    have hmul : alphaPos p * alphaNeg p = 1 := by
      have h := alphaPos_mul_star_alphaPos p
      rwa [hstar] at h
    simp only [internal, recoverYInternal_power, V, I, Pi.neg_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, threePhasePower_apply, smul_eq_mul, onesThree_apply, mul_one, star_add,
      star_mul', hstar]
    linear_combination -(v * star i) * hmul

/-- Step 2 recovery for a $Y$-configured device under C1–C2 (`γ = γ̃ = β̃ = 0`):
`V_j^Y = v_j • α₊`, `I_j^Y = -i_j • α₊`, and `s_j^Y = -(v_j * star i_j) • 1`. -/
theorem step2_balanced_yInternal_C1C2 (v i : ℂ) :
    let internal := recoverYInternal 0 (v • alphaPos) (i • alphaPos)
    internal.voltage = v • alphaPos ∧
      internal.current = -(i • alphaPos) ∧
      internal.power = -(v * star i) • onesThree := by
  have h := step2_balanced_yInternal_general v i 0 0 0
  simpa using h

/-- General modified Step 3 recovery for a $\Delta$-configured device with terminal
`V_j = v_j • α₊ + γ̃_j • 1`, `I_j = i_j • α₊ + β̃_j • 1`, and loop current `β_j`:
- `V_j^Δ = ((1 - α) * v_j) • α₊`,
- `I_j^Δ = -(((1 - α) / 3) * i_j) • α₊ + β_j • 1`,
- `s_j^Δ = -(v_j * star i_j) • 1 + ((1 - α) * v_j * star β_j) • α₊`. -/
theorem step3_balanced_deltaInternal_general (v i γt βt β : ℂ) :
    let V : Fin 3 → ℂ := v • alphaPos + γt • onesThree
    let I : Fin 3 → ℂ := i • alphaPos + βt • onesThree
    let internal := recoverDeltaInternal β V I
    internal.voltage = ((1 - alpha) * v) • alphaPos ∧
      internal.current = -(((1 - alpha) / 3) * i) • alphaPos + β • onesThree ∧
      internal.power = -(v * star i) • onesThree + ((1 - alpha) * v * star β) • alphaPos := by
  intro V I internal
  have hVD : internal.voltage = ((1 - alpha) * v) • alphaPos := by
    simp only [internal, recoverDeltaInternal_voltage, V]
    rw [mulVec_add, mulVec_smul, mulVec_smul, gammaMat_mulVec_alphaPos, gammaMat_mulVec_ones,
      smul_zero, add_zero, smul_smul]
    congr 1
    ring
  have hID : internal.current = -(((1 - alpha) / 3) * i) • alphaPos + β • onesThree := by
    simp only [internal, recoverDeltaInternal_current, I]
    rw [gammaTPinv_eq_third_mul, smul_mulVec, mulVec_add, mulVec_smul, mulVec_smul,
      gammaMat_mulVec_alphaPos, gammaMat_mulVec_ones, smul_zero, add_zero, smul_smul, smul_smul,
      ← neg_smul]
    congr 2
    ring
  refine ⟨hVD, hID, ?_⟩
  rw [show internal.power = threePhasePower internal.voltage internal.current by
    simp only [internal, recoverDeltaInternal_power, recoverDeltaInternal_voltage,
      recoverDeltaInternal_current], hVD, hID]
  ext p
  have hmul : alphaPos p * star (alphaPos p) = 1 := alphaPos_mul_star_alphaPos p
  have h3 : (1 - alpha) * (1 - alpha ^ 2) = 3 := one_sub_alpha_mul_one_sub_alpha_sq
  have hstar_fac : star ((1 - alpha) / 3 : ℂ) = (1 - alpha ^ 2) / 3 := by
    rw [star_div₀, star_sub, star_one, star_alpha, show star (3 : ℂ) = 3 by simp]
  simp only [threePhasePower_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    onesThree_apply, mul_one, star_add, star_neg, star_mul', hstar_fac]
  calc
    (1 - alpha) * v * alphaPos p *
        (-((1 - alpha ^ 2) / 3 * star i) * star (alphaPos p) + star β)
      = -((1 - alpha) * (1 - alpha ^ 2) / 3 * (v * star i) * (alphaPos p * star (alphaPos p))) +
          (1 - alpha) * v * star β * alphaPos p := by ring
    _ = -(v * star i) + (1 - alpha) * v * star β * alphaPos p := by
        rw [h3, hmul]
        ring

/-- Step 3 recovery for a $\Delta$-configured device under C1–C2 (`γ̃ = β̃ = 0`), with general
circulating loop current `β_j`. -/
theorem step3_balanced_deltaInternal_C1C2 (v i β : ℂ) :
    let internal := recoverDeltaInternal β (v • alphaPos) (i • alphaPos)
    internal.voltage = ((1 - alpha) * v) • alphaPos ∧
      internal.current = -(((1 - alpha) / 3) * i) • alphaPos + β • onesThree ∧
      internal.power = -(v * star i) • onesThree + ((1 - alpha) * v * star β) • alphaPos := by
  have h := step3_balanced_deltaInternal_general v i 0 0 β
  simpa using h

/-- Step 3 recovery for a $\Delta$-configured device under C1–C2 with zero circulating loop
current (`β_j = 0`): `I_j^Δ = -(((1 - α) / 3) * i_j) • α₊` and `s_j^Δ = -(v_j * star i_j) • 1`. -/
theorem step3_balanced_deltaInternal_C1C2_zeroBeta (v i : ℂ) :
    let internal := recoverDeltaInternal 0 (v • alphaPos) (i • alphaPos)
    internal.voltage = ((1 - alpha) * v) • alphaPos ∧
      internal.current = -(((1 - alpha) / 3) * i) • alphaPos ∧
      internal.power = -(v * star i) • onesThree := by
  have h := step3_balanced_deltaInternal_C1C2 v i 0
  simpa using h

end Papers.arxiv_2207_12519
