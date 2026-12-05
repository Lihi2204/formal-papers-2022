module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Dun, Mirian Hipolito, Chris Jermaine,
   Dimitrios Dimitriadis, Anastasios Kyrillidis, "Efficient and Light-Weight Federated Learning
   via Asynchronous Distributed Dropout", arXiv:2210.16105 (v1),
   https://arxiv.org/abs/2210.16105. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16105.ErrataMaskAndKernel

import PaperLib.Analysis.Matrix.RayleighBound
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Verified Source Discrepancies on Convergence Decomposition, Contraction, and Staleness
(`AsyncDrop`)

This module provides Lean-verified counterexamples on genuine intended-domain objects for the
mathematical discrepancies in Theorem 4.1 / D.1 and Appendix D.5 of
arXiv:2210.16105 (v1):

* `Papers.arxiv_2210_16105.erratum_stepI1_missing_xi`: Appendix D.5 (lines 1340–1341, 1377,
  1387).
* `Papers.arxiv_2210_16105.erratum_theorem4_1_contraction_rate` and
  `Papers.arxiv_2210_16105.erratum_theorem4_1_contraction_rate_bigO`: Theorem 4.1 / D.1
  (lines 422, 1068, 1507, 1515).
* `Papers.arxiv_2210_16105.erratum_expected_max_stepI2`: Appendix D.5 (line 1354).
* `Papers.arxiv_2210_16105.erratum_as_residual_monotonicity`: Appendix D.5 (lines 1359, 1490).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set WithLp Finset TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace BigOperators unitInterval

namespace Papers.arxiv_2210_16105

noncomputable section

/-- **Erratum 5a (`AsyncDrop.tex` Appendix D.5 lines 1340–1341, 1377, 1387)**:
omitting the scaling factor $\xi$ from $\mathbf{I}_{1,t}, \mathbf{I}_{2,t}$ and
$\mathbb{E}_{\mathbf{M}_t}[\mathbf{I}_{1,t}]$ invalidates both the step decomposition
$\mathbf{u}_t - \mathbf{u}_{t+1} = \mathbf{I}_{1,t} + \mathbf{I}_{2,t}$ and the NTK expectation
formula when $\xi = 1/2$. -/
theorem erratum_stepI1_missing_xi :
    let ξ : I := ⟨1 / 2, by constructor <;> norm_num⟩
    let X : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ toLp 2 ![1]
    let y : EuclideanSpace ℝ (Fin 1) := 0
    let a := canonicalSecondLayerWeight 1 1
    let W₀ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ toLp 2 ![1]
    let W₁ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ toLp 2 ![7 / 8]
    predVec (ξ : ℝ) a X W₀ - predVec (ξ : ℝ) a X W₁ ≠
      stepI1 1 a X (1 / 4) W₀ W₀ W₁ + stepI2 1 a X (1 / 4) W₀ W₀ W₁ ∧
    ∫ M, stepI1 (ξ : ℝ) a X (1 / 4) W₀ W₀ (asyncDropStep (1 / 8) M a X y W₀ W₀)
        ∂(stepMaskMeasure 1 1 ξ) ≠
      ((1 : ℝ) * activeProb (ξ : ℝ) 1 * (1 / 8)) •
          ((ntkMatrix a X W₀ - ntkFlipMatrix a X W₀ W₀ (1 / 4)).toEuclideanLin
            (predVec (ξ : ℝ) a X W₀ - y)) +
        gamma1 (ξ : ℝ) 1 (1 / 8) a X (1 / 4) W₀ W₀ +
        gamma2 (ξ : ℝ) 1 (1 / 8) a X y (1 / 4) W₀ W₀ W₀ +
        gamma3 (ξ : ℝ) 1 (1 / 8) a X (1 / 4) W₀ W₀ W₀ := by
  dsimp only
  set ξ : I := ⟨1 / 2, by constructor <;> norm_num⟩
  let X : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ toLp 2 ![1]
  let y : EuclideanSpace ℝ (Fin 1) := 0
  let a := canonicalSecondLayerWeight 1 1
  let W₀ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ toLp 2 ![1]
  let W₁ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ toLp 2 ![7 / 8]
  have ha0 : a 0 0 = 1 := by simp [a, canonicalSecondLayerWeight_apply]
  have hin0 : ⟪X 0 0, W₀ 0⟫ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [X, W₀]
  have hin1 : ⟪X 0 0, W₁ 0⟫ = 7 / 8 := by rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [X, W₁]
  have hnot_ch : ¬ actChangeEvent (X 0 0) (1 / 4) (W₀ 0) := by
    rw [actChangeEvent_iff]
    rintro ⟨_, _, ⟨_, hlt⟩ | ⟨hlt, _⟩⟩
    · have hn : ‖X 0 0‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [X]
      rw [hin0, hn] at hlt; linarith
    · linarith [hin0]
  have hstab : actStableSet (X 0 0) (1 / 4) W₀ = Finset.univ := by
    ext r; fin_cases r
    rw [mem_actStableSet]
    exact iff_of_true hnot_ch (Finset.mem_univ _)
  have hflip : actFlipSet (X 0 0) (1 / 4) W₀ = ∅ := by
    ext r; fin_cases r
    rw [mem_actFlipSet]
    exact iff_of_false hnot_ch (by simp)
  constructor
  · intro heq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    have hp0 : predVec (ξ : ℝ) a X W₀ 0 = 1 / 2 := by
      rw [predVec_apply, scaledCnnOutput_def, cnnOutput_def, Fin.sum_univ_one, Fin.sum_univ_one,
        ha0, hin0, relu_of_nonneg zero_le_one]
      dsimp only [ξ]; norm_num
    have hp1 : predVec (ξ : ℝ) a X W₁ 0 = 7 / 16 := by
      rw [predVec_apply, scaledCnnOutput_def, cnnOutput_def, Fin.sum_univ_one, Fin.sum_univ_one,
        ha0, hin1, relu_of_nonneg (by norm_num)]
      dsimp only [ξ]; norm_num
    have hi1 : stepI1 1 a X (1 / 4) W₀ W₀ W₁ 0 = 1 / 8 := by
      rw [stepI1_apply, Fin.sum_univ_one, hstab, Fin.sum_univ_one, ha0, hin0, hin1,
        relu_of_nonneg zero_le_one, relu_of_nonneg (by norm_num)]
      norm_num
    have hi2 : stepI2 1 a X (1 / 4) W₀ W₀ W₁ 0 = 0 := by
      rw [stepI2_apply, Fin.sum_univ_one, hflip, Finset.sum_empty, mul_zero]
    rw [PiLp.sub_apply, PiLp.add_apply, hp0, hp1, hi1, hi2] at h0
    norm_num at h0
  · have hW_curr : ∀ r : Fin 1, ‖W₀ r - W₀ r‖ ≤ (1 / 4 : ℝ) := fun r ↦ by
      rw [sub_self, norm_zero]; norm_num
    have hX1 : ‖X 0 0‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [X]
    have hnext : ∀ M : Fin 1 → Fin 1 → ℝ, IsBinaryMask M →
        ∀ r : Fin 1, ‖asyncDropStep (1 / 8) M a X y W₀ W₀ r - W₀ r‖ ≤ (1 / 4 : ℝ) := by
      intro M hM r
      have hr : r = 0 := Subsingleton.elim r 0
      subst hr
      have hact : actInd (X 0 0) (W₀ 0) = 1 := actInd_of_nonneg (by linarith [hin0])
      rw [asyncDropStep_def, show W₀ 0 - (1 / 8 : ℝ) • aggSurrogateGrad M a X y W₀ 0 - W₀ 0 =
        -((1 / 8 : ℝ) • aggSurrogateGrad M a X y W₀ 0) from by abel, norm_neg, norm_smul,
        Real.norm_of_nonneg (by norm_num)]
      have hM0 : M 0 0 = 0 ∨ M 0 0 = 1 := hM 0 0
      rcases hM0 with h0 | h1
      · have hg0 : aggSurrogateGrad M a X y W₀ 0 = 0 :=
          aggSurrogateGrad_eq_zero_of_filterActiveInd_eq_zero M a X y W₀
            (by simp [filterActiveInd_def, filterCount_def, h0])
        rw [hg0, norm_zero]; norm_num
      · have hg1 : aggSurrogateGrad M a X y W₀ 0 = (1 : ℝ) • X 0 0 := by
          rw [aggSurrogateGrad_def]
          have hfi : filterActiveInd M 0 = 1 := by simp [filterActiveInd_def, filterCount_def, h1]
          have hfn : filterNormalizer M 0 = 1 := by simp [filterNormalizer_def, filterCount_def, h1]
          rw [hfi, hfn, div_one, one_smul, Fin.sum_univ_one, subnetGrad_def, h1, one_smul,
            Fin.sum_univ_one, Fin.sum_univ_one, subnetOutput_def]
          simp [h1, ha0, hin0, relu_def, y, hact]
        rw [hg1, norm_smul, norm_one, one_mul, hX1]
        norm_num
    have hexact := integral_stepI1_eq (S := 1) ξ (1 / 8) a X y W₀ W₀ W₀ hW_curr hnext
    intro heq
    rw [hexact] at heq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    have hntk0 : ntkMatrix a X W₀ 0 0 = 1 := by
      have hnn : ⟪X 0 0, X 0 0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hX1, one_pow]
      rw [ntkMatrix_apply, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, ha0, hnn,
        actInd_of_nonneg (by linarith [hin0])]
      norm_num
    have hflip0 : ntkFlipMatrix a X W₀ W₀ (1 / 4) 0 0 = 0 := by
      rw [ntkFlipMatrix_apply, Fin.sum_univ_one, Fin.sum_univ_one, hflip, Finset.sum_empty]
    have hpred0 : predVec (ξ : ℝ) a X W₀ 0 = 1 / 2 := by
      rw [predVec_apply, scaledCnnOutput_def, cnnOutput_def, Fin.sum_univ_one, Fin.sum_univ_one,
        ha0, hin0, relu_of_nonneg zero_le_one]
      dsimp only [ξ]; norm_num
    have hlin0 : ((ntkMatrix a X W₀ - ntkFlipMatrix a X W₀ W₀ (1 / 4)).toEuclideanLin
        (predVec (ξ : ℝ) a X W₀ - y)) 0 = 1 / 2 := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_one, Matrix.sub_apply, hntk0, hflip0, PiLp.sub_apply,
        show y 0 = 0 by rfl, hpred0]
      norm_num
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
    rw [hlin0, activeProb_one_client] at h0
    dsimp only [ξ] at h0
    linarith [h0]

private theorem theorem4_1_contraction_aux (C : ℝ) (hC_ge : 10 ^ 8 ≤ C) (η : ℝ)
    (hη_pos : 0 < η) (hη_ub : η ≤ 1 / (8 * C)) :
    let ξ : I := ⟨1 / 32, by constructor <;> norm_num⟩
    let X : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ toLp 2 ![1]
    let y : EuclideanSpace ℝ (Fin 1) := toLp 2 ![-C]
    let a := canonicalSecondLayerWeight 2 1
    let W₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![toLp 2 ![1], toLp 2 ![-1]]
    let δ : ℕ → ℕ := fun _ ↦ 0
    let R : ℝ := 1 / 4
    let κ : ℝ := 2
    let Brow : ℝ := 1
    let lam0 : ℝ := 1 / 2
    IsSecondLayerWeight a ∧ (∀ i j, ‖X i j‖ ≤ 1) ∧ 0 ≤ C ∧ (∀ i, |y i| ≤ C) ∧
      (0 : ℝ) ≤ κ ∧ (0 : ℝ) ≤ R ∧ (0 : ℝ) ≤ Brow ∧ (0 : ℝ) ≤ (0 : ℝ) ∧ 0 ≤ η ∧ 0 < lam0 ∧
      lam0 ≤ (infNtkMatrix_isHermitian X).eigenvalues₀ ⟨0, by decide⟩ ∧
      IsBoundedDelaySchedule 0 δ ∧
      6 * (1 : ℝ) * Real.sqrt 1 * ((0 : ℝ) / 2) ≤ lam0 / 8 ∧
      72 * ((0 : ℝ) + 1) * (1 : ℝ) ^ 2 * η ≤ lam0 ∧
      η * (2 * (1 : ℝ) * κ + (1 : ℝ) / Real.sqrt 2 * C) ≤ R / 2 ∧
      weightsFrobNorm W₀ ≤ κ * Real.sqrt (2 * 2 * 1) - Real.sqrt 2 * R ∧
      (∑ r : Fin 2, ∑ i : Fin 1, ∑ j : Fin 1, ⟪X i j, W₀ r⟫ ^ 2 ≤
        2 * 2 * 1 * 1 * κ ^ 2 - 2 * 1 * 1 * R ^ 2) ∧
      (∀ r : Fin 2, ‖W₀ r‖ ^ 2 ≤ Brow) ∧
      (∀ i j, ((actFlipSet (X i j) R W₀).card : ℝ) ≤ (0 : ℝ)) ∧
      (∀ W : Fin 2 → EuclideanSpace ℝ (Fin 1), (∀ r : Fin 2, ‖W r - W₀ r‖ ≤ R) →
        lam0 / 2 ≤ (ntkMatrix_isHermitian a X W).eigenvalues₀ ⟨0, by decide⟩) ∧
      (1 - activeProb (ξ : ℝ) 1 * η * lam0 / 4) ^ 1 * mseLoss (ξ : ℝ) a X y W₀ +
          ((3 / 1024 : ℝ) * η * C ^ 2 - 1) ≤
        ∫ Ms, (trajBallEvent 1 1 η a X y W₀ δ R 1).indicator
          (fun Ms ↦ mseLoss (ξ : ℝ) a X y
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ 1)) Ms
          ∂(maskSeqMeasure 1 1 2 ξ) := by
  dsimp only
  set ξ : I := ⟨1 / 32, by constructor <;> norm_num⟩
  let X : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ toLp 2 ![1]
  let y : EuclideanSpace ℝ (Fin 1) := toLp 2 ![-C]
  let a := canonicalSecondLayerWeight 2 1
  let W₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![toLp 2 ![1], toLp 2 ![-1]]
  let δ : ℕ → ℕ := fun _ ↦ 0
  have hC0 : 0 ≤ C := by linarith
  have ha := isSecondLayerWeight_canonicalSecondLayerWeight 2 1
  have ha_val : ∀ r : Fin 2, a r 0 = 1 / Real.sqrt 2 := fun r ↦ by
    simp [a, canonicalSecondLayerWeight_apply]
  have hX00 : X 0 0 = toLp 2 ![1] := rfl
  have hXn : ∀ i j, ‖X i j‖ ≤ 1 := fun i j ↦ by
    rw [EuclideanSpace.norm_eq]; simp [X]
  have hX1 : ‖X 0 0‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [X]
  have hin0 : ⟪X 0 0, W₀ 0⟫ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [X, W₀]
  have hin1 : ⟪X 0 0, W₀ 1⟫ = -1 := by rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [X, W₀]
  have hinf_eq : infNtkMatrix X = Matrix.diagonal (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) := by
    ext i i'
    fin_cases i; fin_cases i'
    rw [infNtkMatrix_apply, Matrix.diagonal_apply_eq, Fin.sum_univ_one]
    have hnn : ⟪X 0 0, X 0 0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hX1, one_pow]
    have hae : (fun w ↦ actInd (X 0 0) w * actInd (X 0 0) w) = fun w ↦ actInd (X 0 0) w := by
      funext w; rcases actInd_eq_zero_or_one (X 0 0) w with h | h <;> simp [h]
    rw [hnn, one_mul, hae, integral_actInd_stdGaussian_of_norm_eq_one hX1]
    norm_num
  have hinf : (1 / 2 : ℝ) ≤ (infNtkMatrix_isHermitian X).eigenvalues₀ ⟨0, by decide⟩ := by
    have hdiag := Matrix.le_eigenvalues₀_last_diagonal (d := fun _ : Fin 1 ↦ (1 / 2 : ℝ))
      (c := 1 / 2) (fun _ ↦ le_rfl)
    simp only [Fintype.card_fin] at hdiag
    rwa [eigenvalues₀_congr (infNtkMatrix_isHermitian X) (Matrix.isHermitian_diagonal _) hinf_eq]
  have hs2_ge : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2_le : Real.sqrt 2 ≤ 1.5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs2_34 : 4 ≤ 3 * Real.sqrt 2 := by
    have hsq : (4 : ℝ) ^ 2 ≤ (3 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      norm_num
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hs4 : Real.sqrt (2 * 2 * 1) = 2 := by
    rw [show (2 * 2 * 1 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hηC : η * C ≤ 1 / 8 := by
    calc η * C ≤ (1 / (8 * C)) * C := mul_le_mul_of_nonneg_right hη_ub hC0
      _ = 1 / 8 := by field_simp [show C ≠ 0 by linarith]
  have hη_le : η ≤ 1 / (8 * 10 ^ 8) := hη_ub.trans (one_div_le_one_div_of_le (by positivity)
    (by linarith))
  have hstep_eta : 72 * ((0 : ℝ) + 1) * (1 : ℝ) ^ 2 * η ≤ 1 / 2 := by linarith [hη_le]
  have hball_eta : η * (2 * (1 : ℝ) * 2 + (1 : ℝ) / Real.sqrt 2 * C) ≤ (1 / 4 : ℝ) / 2 := by
    have h1 : (1 : ℝ) / Real.sqrt 2 ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two) (by norm_num)]
      linarith [hs2_34]
    have h2 : η * ((1 : ℝ) / Real.sqrt 2 * C) ≤ (3 / 4 : ℝ) * (η * C) := by
      calc η * ((1 : ℝ) / Real.sqrt 2 * C) = (1 / Real.sqrt 2) * (η * C) := by ring
        _ ≤ (3 / 4 : ℝ) * (η * C) := mul_le_mul_of_nonneg_right h1 (mul_nonneg hη_pos.le hC0)
    nlinarith [hη_le, hηC, h2]
  have hflip : ∀ i j, ((actFlipSet (X i j) (1 / 4) W₀).card : ℝ) ≤ (0 : ℝ) := by
    intro i j; fin_cases i; fin_cases j
    have he : actFlipSet (X 0 0) (1 / 4) W₀ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro r hr; rw [mem_actFlipSet, actChangeEvent_iff] at hr
      rcases hr with ⟨_, _, ⟨hle, hlt⟩ | ⟨hlt, hle⟩⟩ <;> fin_cases r <;> dsimp at *
      · rw [hin0, hX1] at hlt; linarith
      · rw [hin1] at hle; linarith
      · rw [hin0] at hlt; linarith
      · rw [hin1, hX1] at hle; linarith
    rw [he]; simp
  have hntk : ∀ W : Fin 2 → EuclideanSpace ℝ (Fin 1), (∀ r : Fin 2, ‖W r - W₀ r‖ ≤ 1 / 4) →
      (1 / 2 : ℝ) / 2 ≤ (ntkMatrix_isHermitian a X W).eigenvalues₀ ⟨0, by decide⟩ := by
    intro W hW
    have hb0 : |⟪X 0 0, W 0 - W₀ 0⟫| ≤ 1 / 4 := by
      simpa [hX1] using (abs_real_inner_le_norm (X 0 0) (W 0 - W₀ 0)).trans
        (mul_le_mul_of_nonneg_left (hW 0) (norm_nonneg _))
    have hb1 : |⟪X 0 0, W 1 - W₀ 1⟫| ≤ 1 / 4 := by
      simpa [hX1] using (abs_real_inner_le_norm (X 0 0) (W 1 - W₀ 1)).trans
        (mul_le_mul_of_nonneg_left (hW 1) (norm_nonneg _))
    have ha0_act : actInd (X 0 0) (W 0) = 1 := actInd_of_nonneg (by
      rw [show ⟪X 0 0, W 0⟫ = ⟪X 0 0, W₀ 0⟫ + ⟪X 0 0, W 0 - W₀ 0⟫ from by
        rw [inner_sub_right]; ring]
      linarith [hin0, (abs_le.mp hb0).1])
    have ha1_act : actInd (X 0 0) (W 1) = 0 := actInd_of_neg (by
      rw [show ⟪X 0 0, W 1⟫ = ⟪X 0 0, W₀ 1⟫ + ⟪X 0 0, W 1 - W₀ 1⟫ from by
        rw [inner_sub_right]; ring]
      linarith [hin1, (abs_le.mp hb1).2])
    have hmat : ntkMatrix a X W = Matrix.diagonal (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) := by
      ext i i'; fin_cases i; fin_cases i'
      have hnn : ⟪X 0 0, X 0 0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hX1, one_pow]
      change ntkMatrix a X W 0 0 = Matrix.diagonal (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) 0 0
      simp only [ntkMatrix_apply, Matrix.diagonal_apply_eq, Fin.sum_univ_two, Fin.sum_univ_one,
        ha_val, hnn, ha0_act, ha1_act]
      rw [show (1 / Real.sqrt 2 * (1 / Real.sqrt 2) * 1 * 1 * 1 +
          1 / Real.sqrt 2 * (1 / Real.sqrt 2) * 1 * 0 * 0 : ℝ) =
          1 / (Real.sqrt 2) ^ 2 by ring, Real.sq_sqrt zero_le_two]
    have hdiag := Matrix.le_eigenvalues₀_last_diagonal (d := fun _ : Fin 1 ↦ (1 / 2 : ℝ))
      (c := 1 / 2) (fun _ ↦ le_rfl)
    simp only [Fintype.card_fin] at hdiag
    have hev := eigenvalues₀_congr (ntkMatrix_isHermitian a X W)
      (Matrix.isHermitian_diagonal _) hmat ⟨0, by decide⟩
    linarith [hdiag, hev]
  have hfrob : weightsFrobNorm W₀ ≤ 2 * Real.sqrt (2 * 2 * 1) - Real.sqrt 2 * (1 / 4) := by
    rw [weightsFrobNorm_def, Fin.sum_univ_two, hs4,
      show ‖W₀ 0‖ ^ 2 = 1 from by rw [EuclideanSpace.norm_sq_eq]; simp [W₀],
      show ‖W₀ 1‖ ^ 2 = 1 from by rw [EuclideanSpace.norm_sq_eq]; simp [W₀],
      show (1 + 1 : ℝ) = 2 by norm_num]
    linarith [hs2_le]
  have hinner : ∑ r : Fin 2, ∑ i : Fin 1, ∑ j : Fin 1, ⟪X i j, W₀ r⟫ ^ 2 ≤
      2 * 2 * 1 * 1 * (2 : ℝ) ^ 2 - 2 * 1 * 1 * (1 / 4 : ℝ) ^ 2 := by
    simp [Fin.sum_univ_two, hin0, hin1]; norm_num
  have hrow : ∀ r : Fin 2, ‖W₀ r‖ ^ 2 ≤ 1 := fun r ↦ by
    fin_cases r <;> (rw [EuclideanSpace.norm_sq_eq]; simp [W₀])
  refine ⟨ha, hXn, hC0, fun i ↦ by fin_cases i; simp [abs_of_nonneg hC0], by norm_num,
    by norm_num, by norm_num, le_rfl, hη_pos.le, by norm_num, hinf, isBoundedDelaySchedule_zero 0,
    by norm_num, hstep_eta, hball_eta, hfrob, hinner, hrow, hflip, hntk, ?_⟩
  have hev_univ : (trajBallEvent 1 1 η a X y W₀ δ (1 / 4) 1)ᶜ ∩
      {Ms : Fin 1 → Fin 1 → Fin 2 → ℝ | IsBinaryMask (Ms 0)} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro Ms hMs
    rcases hMs with ⟨hnot, hbin⟩
    apply hnot
    rw [mem_trajBallEvent_iff]
    intro s hs r
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
    · rw [asyncDropFreshTrajectory_zero, sub_self, norm_zero]; norm_num
    · rw [asyncDropFreshTrajectory_succ _ _ _ _ _ _ _ 0 (Nat.zero_le 0), Nat.sub_zero,
        extendMasks_of_lt Ms (by decide : 0 < 1),
        show (⟨0, by decide⟩ : Fin 1) = 0 from rfl, asyncDropFreshTrajectory_zero,
        asyncDropStep_def, show W₀ r - η • aggSurrogateGrad (Ms 0) a X y W₀ r - W₀ r =
          -(η • aggSurrogateGrad (Ms 0) a X y W₀ r) from by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le]
      have hg_bd := norm_aggSurrogateGrad_det_le_of_isBinaryMask (κ := 2) (R := 1 / 4)
        (W₀ := W₀) (W := W₀) hbin ha hXn hC0
        (fun i ↦ by fin_cases i; change |y 0| ≤ C; rw [show y 0 = -C by rfl, abs_neg,
          abs_of_nonneg hC0])
        (by norm_num) (fun r' ↦ by rw [sub_self, norm_zero]; norm_num)
        (by simpa using hinner) r
      exact (mul_le_mul_of_nonneg_left hg_bd hη_pos.le).trans (by
        simpa [Nat.cast_one, Nat.cast_ofNat] using hball_eta)
  have hae_ind : (fun Ms : Fin 1 → Fin 1 → Fin 2 → ℝ ↦
        (trajBallEvent 1 1 η a X y W₀ δ (1 / 4) 1).indicator
          (fun Ms ↦ mseLoss (ξ : ℝ) a X y
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ 1)) Ms) =ᵐ[
          maskSeqMeasure 1 1 2 ξ]
      fun Ms ↦ mseLoss (ξ : ℝ) a X y
        (asyncDropStep η (Ms 0) a X y W₀ W₀) := by
    filter_upwards [ae_isBinaryMask_maskSeqMeasure 1 1 2 ξ] with Ms hbin
    have hmem : Ms ∈ trajBallEvent 1 1 η a X y W₀ δ (1 / 4) 1 := by
      by_contra hc
      exact (Set.eq_empty_iff_forall_notMem.mp hev_univ) Ms ⟨hc, hbin ⟨0, by decide⟩⟩
    rw [Set.indicator_of_mem hmem,
      asyncDropFreshTrajectory_succ _ _ _ _ _ _ _ 0 (Nat.zero_le 0), Nat.sub_zero,
      extendMasks_of_lt Ms (by decide : 0 < 1),
      show (⟨0, by decide⟩ : Fin 1) = 0 from rfl, asyncDropFreshTrajectory_zero]
  let e : (Fin 1 → Fin 1 → Fin 2 → ℝ) ≃ᵐ (Fin 1 → Fin 2 → ℝ) :=
    MeasurableEquiv.funUnique (Fin 1) (Fin 1 → Fin 2 → ℝ)
  have hmp : MeasurePreserving e (maskSeqMeasure 1 1 2 ξ) (stepMaskMeasure 1 2 ξ) :=
    measurePreserving_eval (fun _ : Fin 1 ↦ stepMaskMeasure 1 2 ξ) 0
  rw [integral_congr_ae hae_ind]
  change _ ≤ ∫ Ms, mseLoss (ξ : ℝ) a X y (asyncDropStep η (e Ms) a X y W₀ W₀)
    ∂(maskSeqMeasure 1 1 2 ξ)
  rw [hmp.integral_comp' (fun M ↦ mseLoss (ξ : ℝ) a X y (asyncDropStep η M a X y W₀ W₀)),
    integral_stepMaskMeasure_one_two]
  have hm0 : ∀ b₁ : ℝ, b₁ = 0 ∨ b₁ = 1 →
      mseLoss (ξ : ℝ) a X y (asyncDropStep η (mask12 0 b₁) a X y W₀ W₀) =
        mseLoss (ξ : ℝ) a X y W₀ := fun b₁ _ ↦ by
    have hg0 : aggSurrogateGrad (mask12 0 b₁) a X y W₀ 0 = 0 :=
      aggSurrogateGrad_eq_zero_of_filterActiveInd_eq_zero _ a X y W₀
        (by simp [filterActiveInd_def, filterCount_def, mask12_apply])
    have hg1 : aggSurrogateGrad (mask12 0 b₁) a X y W₀ 1 = 0 := by
      rw [aggSurrogateGrad_def, Fin.sum_univ_one, subnetGrad_def, Fin.sum_univ_one,
        Fin.sum_univ_one]
      simp [actInd_of_neg (by linarith [hin1])]
    have hWeq : asyncDropStep η (mask12 0 b₁) a X y W₀ W₀ = W₀ := by
      ext r k; fin_cases r <;> [simp [asyncDropStep_def, hg0]; simp [asyncDropStep_def, hg1]]
    rw [hWeq]
  have hm1 : ∀ b₁ : ℝ, b₁ = 0 ∨ b₁ = 1 →
      mseLoss (ξ : ℝ) a X y (asyncDropStep η (mask12 1 b₁) a X y W₀ W₀) =
        (1 / (32 * Real.sqrt 2) - η / 64 * (1 / Real.sqrt 2 + C) + C) ^ 2 := fun b₁ _ ↦ by
    have hg0 : aggSurrogateGrad (mask12 1 b₁) a X y W₀ 0 =
        (1 / 2 + C / Real.sqrt 2) • toLp 2 ![1] := by
      rw [aggSurrogateGrad_def]
      have hfi : filterActiveInd (mask12 1 b₁) 0 = 1 := by
        simp [filterActiveInd_def, filterCount_def, mask12_apply]
      have hfn : filterNormalizer (mask12 1 b₁) 0 = 1 := by
        simp [filterNormalizer_def, filterCount_def, mask12_apply]
      have hsub : subnetOutput (mask12 1 b₁ 0) a W₀ (X 0) = 1 / Real.sqrt 2 := by
        rw [subnetOutput_def, Fin.sum_univ_two]
        simp [mask12_apply, ha_val, hin0, hin1, relu_def]
      rw [hfi, hfn, div_one, one_smul, Fin.sum_univ_one, subnetGrad_def, Fin.sum_univ_one,
        Fin.sum_univ_one, show mask12 1 b₁ 0 0 = 1 by simp [mask12_apply], one_smul, hsub,
        show y 0 = -C by simp [y], ha_val 0, actInd_of_nonneg (by linarith [hin0]), hX00]
      congr 1
      have h2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
        rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]
      ring_nf
      rw [h2]
      ring
    have hg1 : aggSurrogateGrad (mask12 1 b₁) a X y W₀ 1 = 0 := by
      rw [aggSurrogateGrad_def, Fin.sum_univ_one, subnetGrad_def, Fin.sum_univ_one,
        Fin.sum_univ_one]
      simp [actInd_of_neg (by linarith [hin1])]
    let W₁ := asyncDropStep η (mask12 1 b₁) a X y W₀ W₀
    have hW1_0 : ⟪X 0 0, W₁ 0⟫ = 1 - η * (1 / 2 + C / Real.sqrt 2) := by
      rw [show W₁ 0 = W₀ 0 - η • ((1 / 2 + C / Real.sqrt 2) • toLp 2 ![1]) from by
        simp only [W₁, asyncDropStep_def, hg0]]
      rw [PiLp.inner_apply, Fin.sum_univ_one]
      simp [X, W₀]
    have hW1_1 : ⟪X 0 0, W₁ 1⟫ = -1 := by
      rw [show W₁ 1 = W₀ 1 from by simp [W₁, asyncDropStep_def, hg1]]
      exact hin1
    have hpos0 : 0 ≤ 1 - η * (1 / 2 + C / Real.sqrt 2) := by
      have h1 : η * (C / Real.sqrt 2) ≤ η * C := by
        rw [← mul_div_assoc]
        exact div_le_self (mul_nonneg hη_pos.le hC0) hs2_ge
      nlinarith [hη_le, hηC, h1]
    rw [mseLoss_eq_sum_sq, Fin.sum_univ_one, predVec_apply, scaledCnnOutput_def, cnnOutput_def,
      Fin.sum_univ_two]
    change ((ξ : ℝ) * (∑ j, a 0 j * relu ⟪X 0 j, W₁ 0⟫ +
      ∑ j, a 1 j * relu ⟪X 0 j, W₁ 1⟫) - y 0) ^ 2 = _
    rw [Fin.sum_univ_one, Fin.sum_univ_one, ha_val 0, ha_val 1, hW1_0, hW1_1,
      relu_of_nonneg hpos0, relu_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0), mul_zero, add_zero,
      show y 0 = -C by simp [y], sub_neg_eq_add]
    dsimp only [ξ]
    have h2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]
    congr 1
    ring_nf
    rw [h2]
    ring
  have hM0_val : mseLoss (ξ : ℝ) a X y W₀ = (1 / (32 * Real.sqrt 2) + C) ^ 2 := by
    rw [mseLoss_eq_sum_sq, Fin.sum_univ_one, predVec_apply, scaledCnnOutput_def, cnnOutput_def,
      Fin.sum_univ_two]
    simp only [Fin.sum_univ_one, ha_val, hin0, hin1, relu_of_nonneg zero_le_one,
      relu_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0), mul_one, mul_zero, add_zero,
      show y 0 = -C by simp [y], sub_neg_eq_add]
    dsimp only [ξ]
    congr 1; ring
  rw [hm0 0 (Or.inl rfl), hm0 1 (Or.inr rfl), hm1 0 (Or.inl rfl), hm1 1 (Or.inr rfl), hM0_val,
    activeProb_one_client]
  set u0y : ℝ := 1 / (32 * Real.sqrt 2) + C
  set Δ : ℝ := η / 64 * (1 / Real.sqrt 2 + C)
  have hsimp_int :
      (1 - (ξ : ℝ)) ^ 2 * u0y ^ 2 + (1 - (ξ : ℝ)) * (ξ : ℝ) * u0y ^ 2 +
        (ξ : ℝ) * (1 - (ξ : ℝ)) * (u0y - Δ) ^ 2 + (ξ : ℝ) ^ 2 * (u0y - Δ) ^ 2 =
      u0y ^ 2 - (1 / 16 : ℝ) * u0y * Δ + (1 / 32 : ℝ) * Δ ^ 2 := by
    dsimp only [ξ]; ring
  have hsq_eq : 1 / (32 * Real.sqrt 2) - Δ + C = u0y - Δ := by
    dsimp only [u0y]; ring
  rw [hsq_eq, hsimp_int]
  have hΔ_bd : u0y * Δ ≤ (1 / 64 : ℝ) * η * C ^ 2 + 1 / 16 := by
    have h_u : u0y ≤ C + 1 := by
      have h1 : 1 / (32 * Real.sqrt 2) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [hs2_ge]) (by positivity)
      dsimp only [u0y]; linarith
    have h_d : Δ ≤ η / 64 * (C + 1) := by
      have h1 : 1 / Real.sqrt 2 ≤ 1 := div_le_one_of_le₀ hs2_ge (by positivity)
      have h2 : 1 / Real.sqrt 2 + C ≤ C + 1 := by linarith
      dsimp only [Δ]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have hu0 : 0 ≤ u0y := by dsimp only [u0y]; positivity
    have hd0 : 0 ≤ Δ := by dsimp only [Δ]; positivity
    calc
      u0y * Δ ≤ (C + 1) * (η / 64 * (C + 1)) := mul_le_mul h_u h_d hd0 (by positivity)
      _ = η / 64 * C ^ 2 + η / 32 * C + η / 64 := by ring
      _ ≤ (1 / 64 : ℝ) * η * C ^ 2 + 1 / 16 := by nlinarith [hη_le, hηC]
  have h16 : (1 / 16 : ℝ) * (u0y * Δ) ≤ (1 / 1024 : ℝ) * η * C ^ 2 + 1 / 256 := by
    linarith [hΔ_bd]
  have h_fac : (1 - (ξ : ℝ) * η * (1 / 2 : ℝ) / 4) ^ 1 * u0y ^ 2 =
      u0y ^ 2 - (1 / 256 : ℝ) * η * u0y ^ 2 := by
    dsimp only [ξ]; ring
  rw [h_fac]
  have hCu : C ^ 2 ≤ u0y ^ 2 := by
    have h1 : C ≤ u0y := by
      dsimp only [u0y]; linarith [show (0 : ℝ) ≤ 1 / (32 * Real.sqrt 2) by positivity]
    exact pow_le_pow_left₀ hC0 h1 2
  have h_drop : (1 / 256 : ℝ) * η * C ^ 2 ≤ (1 / 256 : ℝ) * η * u0y ^ 2 :=
    mul_le_mul_of_nonneg_left hCu (by positivity)
  linarith [h16, h_drop, sq_nonneg Δ]

/-- **Erratum 5b (`AsyncDrop.tex` Theorem 4.1 / D.1 lines 422, 1068, 1507, 1515)**:
omitting the scaling factor $\xi$ from $(1 - \frac{1}{4}\xi\theta\eta\lambda_0)$
falsifies Theorem 4.1 / D.1 on the concrete fixed-parameter convergence bound. -/
theorem erratum_theorem4_1_contraction_rate :
    let ξ : I := ⟨1 / 32, by constructor <;> norm_num⟩
    let X : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ toLp 2 ![1]
    let y : EuclideanSpace ℝ (Fin 1) := toLp 2 ![-10 ^ 8]
    let a := canonicalSecondLayerWeight 2 1
    let W₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![toLp 2 ![1], toLp 2 ![-1]]
    let δ : ℕ → ℕ := fun _ ↦ 0
    (1 - activeProb (ξ : ℝ) 1 * (1 / 10 ^ 9) * (1 / 2 : ℝ) / 4) ^ 1 *
        mseLoss (ξ : ℝ) a X y W₀ +
        asyncDropNeighborhood 2 1 1 1 0 (ξ : ℝ) (1 / 10 ^ 9) 2 (1 / 4) 1 (1 / 2) <
      ∫ Ms, (trajBallEvent 1 1 (1 / 10 ^ 9) a X y W₀ δ (1 / 4) 1).indicator
        (fun Ms ↦ mseLoss (ξ : ℝ) a X y
          (asyncDropFreshTrajectory (1 / 10 ^ 9) a X y W₀ (extendMasks Ms) δ 1)) Ms
        ∂(maskSeqMeasure 1 1 2 ξ) := by
  dsimp only
  have haux := theorem4_1_contraction_aux (10 ^ 8) le_rfl (1 / 10 ^ 9) (by norm_num) (by norm_num)
  have hN_le : asyncDropNeighborhood 2 1 1 1 0 (1 / 32 : ℝ) (1 / 10 ^ 9) 2 (1 / 4) 1 (1 / 2) ≤
      12000 := by
    have hnb := asyncDropNeighborhood_le_of_pos (m := 2) (n := 1) (d := 1) (E := 0)
      (S := 1) (ξ := (1 / 32 : ℝ)) (η := 1 / 10 ^ 9) (κ := 2) (R := 1 / 4) (Brow := 1)
      (lam0 := 1 / 2) (by decide : 0 < 1) (by norm_num) (by norm_num)
      zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact hnb.trans (by norm_num)
  have hgap : (12000 : ℝ) < (3 / 1024 : ℝ) * (1 / 10 ^ 9) * (10 ^ 8 : ℝ) ^ 2 - 1 := by norm_num
  linarith [haux.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hN_le, hgap]

/-- Universal Big-O falsification of the missing-$\xi$ contraction factor
$(1 - \frac{1}{4}\theta\eta\lambda_0)$ in Theorem 4.1 (`AsyncDrop.tex` lines 422–424,
1068–1070, 1507, 1515): for every constant $K_O \in \mathbb{R}$, scaling $C$ and $\eta = (8C)^{-1}$
violates $(1 - \frac{1}{4}\theta\eta\lambda_0)^1 \|\mathbf{u}_0 - \mathbf{y}\|_2^2 + K_O \cdot
\mathrm{BigOSum}$ while satisfying every hypothesis of `asyncDrop_convergence_of_goodInit`. -/
theorem erratum_theorem4_1_contraction_rate_bigO :
    ∀ K_O : ℝ, ∃ (C η : ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      10 ^ 8 ≤ C ∧ 0 < η ∧ η ≤ 1 / (8 * C) ∧
      let ξ : I := ⟨1 / 32, by constructor <;> norm_num⟩
      let X : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ toLp 2 ![1]
      let a := canonicalSecondLayerWeight 2 1
      let W₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![toLp 2 ![1], toLp 2 ![-1]]
      let δ : ℕ → ℕ := fun _ ↦ 0
      let θ := activeProb (ξ : ℝ) 1
      let κ : ℝ := 2
      let lam0 : ℝ := 1 / 2
      let bigOSum : ℝ :=
        θ * η * lam0 ^ 3 * (ξ : ℝ) ^ 2 * κ ^ 2 * (0 : ℝ) ^ 2 / 1 ^ 2 +
        (ξ : ℝ) ^ 2 * (1 - (ξ : ℝ)) ^ 2 * θ * η * 1 ^ 3 * κ ^ 2 * 1 / (2 * lam0) +
        η ^ 2 * θ ^ 2 * 1 * κ ^ 2 * lam0 * (ξ : ℝ) ^ 4 * (0 : ℝ) ^ 2 / 2 ^ 4 +
        (ξ : ℝ) ^ 2 * (1 - (ξ : ℝ)) ^ 2 * θ ^ 2 * η ^ 2 * 1 ^ 2 * κ ^ 2 * 1 / (2 ^ 3 * lam0) +
        (ξ : ℝ) ^ 2 * (1 - (ξ : ℝ)) ^ 2 * θ ^ 2 * η ^ 2 * κ ^ 2 * lam0 * (0 : ℝ) ^ 2 / 2 ^ 3 +
        (ξ : ℝ) ^ 2 * (1 - (ξ : ℝ)) ^ 2 * θ ^ 2 * η ^ 2 * 1 ^ 2 * κ ^ 2 * 1 / (2 ^ 2 * lam0) +
        1 * κ ^ 2 * (θ - (ξ : ℝ) ^ 2) / 1
      (1 - θ * η * lam0 / 4) ^ 1 * mseLoss (ξ : ℝ) a X y W₀ + K_O * bigOSum <
        ∫ Ms, (trajBallEvent 1 1 η a X y W₀ δ (1 / 4) 1).indicator
          (fun Ms ↦ mseLoss (ξ : ℝ) a X y
            (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ 1)) Ms
          ∂(maskSeqMeasure 1 1 2 ξ) := by
  intro K_O
  let C : ℝ := max (10 ^ 8) (10 ^ 5 * (|K_O| + 1))
  let η : ℝ := 1 / (8 * C)
  let y : EuclideanSpace ℝ (Fin 1) := toLp 2 ![-C]
  have hC_ge : 10 ^ 8 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := by linarith
  have hη_pos : 0 < η := by positivity
  refine ⟨C, η, y, hC_ge, hη_pos, le_rfl, ?_⟩
  dsimp only
  have haux := theorem4_1_contraction_aux C hC_ge η hη_pos le_rfl
  have hC_big : 10 ^ 5 * (|K_O| + 1) ≤ C := le_max_right _ _
  have hη_le1 : η ≤ 1 := by
    dsimp only [η]; rw [div_le_one (by positivity)]; linarith
  set bigOSum : ℝ :=
    (activeProb (1 / 32 : ℝ) 1) * η * (1 / 2 : ℝ) ^ 3 *
        (1 / 32 : ℝ) ^ 2 * 2 ^ 2 * (0 : ℝ) ^ 2 / 1 ^ 2 +
      (1 / 32 : ℝ) ^ 2 * (1 - (1 / 32 : ℝ)) ^ 2 *
        (activeProb (1 / 32 : ℝ) 1) * η * 1 ^ 3 *
        2 ^ 2 * 1 / (2 * (1 / 2)) +
      η ^ 2 * (activeProb (1 / 32 : ℝ) 1) ^ 2 * 1 *
        2 ^ 2 * (1 / 2) * (1 / 32 : ℝ) ^ 4 * (0 : ℝ) ^ 2 / 2 ^ 4 +
      (1 / 32 : ℝ) ^ 2 * (1 - (1 / 32 : ℝ)) ^ 2 *
        (activeProb (1 / 32 : ℝ) 1) ^ 2 * η ^ 2 * 1 ^ 2 *
        2 ^ 2 * 1 / (2 ^ 3 * (1 / 2)) +
      (1 / 32 : ℝ) ^ 2 * (1 - (1 / 32 : ℝ)) ^ 2 *
        (activeProb (1 / 32 : ℝ) 1) ^ 2 * η ^ 2 * 2 ^ 2 *
        (1 / 2) * (0 : ℝ) ^ 2 / 2 ^ 3 +
      (1 / 32 : ℝ) ^ 2 * (1 - (1 / 32 : ℝ)) ^ 2 *
        (activeProb (1 / 32 : ℝ) 1) ^ 2 * η ^ 2 * 1 ^ 2 *
        2 ^ 2 * 1 / (2 ^ 2 * (1 / 2)) +
      1 * 2 ^ 2 *
        (activeProb (1 / 32 : ℝ) 1 - (1 / 32 : ℝ) ^ 2) / 1
  have hbt : 0 ≤ bigOSum ∧ bigOSum ≤ 10 := by
    dsimp only [bigOSum]
    rw [activeProb_one_client]
    have hη2 : η ^ 2 ≤ 1 := pow_le_one₀ hη_pos.le hη_le1
    constructor <;> nlinarith [hη_pos.le, hη_le1, hη2]
  have hKO_le : K_O * bigOSum ≤ 10 * |K_O| := by
    calc K_O * bigOSum ≤ |K_O| * 10 := by
          exact (le_abs_self _).trans (by
            rw [abs_mul, abs_of_nonneg hbt.1]
            exact mul_le_mul_of_nonneg_left hbt.2 (abs_nonneg _))
      _ = 10 * |K_O| := by ring
  have hηC2 : η * C ^ 2 = C / 8 := by
    dsimp only [η]; field_simp [hC_pos.ne']
  have hgap : 10 * |K_O| < (3 / 1024 : ℝ) * η * C ^ 2 - 1 := by
    rw [mul_assoc, hηC2]; linarith [hC_big, hC_ge]
  linarith [haux.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hKO_le, hgap]

/-- **Erratum 5c (`AsyncDrop.tex` Appendix D.5 line 1354)**:
the inequality $\mathbb{E}[\max_i Z_i] \le \max_i \mathbb{E}[Z_i]$ fails both for scalar Bernoulli
variables ($\mathbb{E}[\max(M, 1 - M)] = 1 > 1/2$) and directly for $\mathbf{I}_{2,t}$ on a
2-sample orthogonal CNN (`n = 2, p = 1, d = 2, S = 1, m = 2`). -/
theorem erratum_expected_max_stepI2 :
    (let ξ : I := ⟨1 / 2, by constructor <;> norm_num⟩
     max (∫ M, M 0 0 ∂(stepMaskMeasure 1 1 ξ)) (∫ M, 1 - M 0 0 ∂(stepMaskMeasure 1 1 ξ)) <
       ∫ M, max (M 0 0) (1 - M 0 0) ∂(stepMaskMeasure 1 1 ξ)) ∧
    (let ξ : I := ⟨1 / 2, by constructor <;> norm_num⟩
     let X : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2) :=
       ![fun _ ↦ toLp 2 ![1, 0], fun _ ↦ toLp 2 ![0, 1]]
     let y : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, 1]
     let a := canonicalSecondLayerWeight 2 1
     let W₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![toLp 2 ![0, -1], toLp 2 ![-1, 0]]
     let I2 := fun M (i : Fin 2) ↦
       stepI2 (ξ : ℝ) a X (1 / 2) W₀ W₀ (asyncDropStep (1 / 2) M a X y W₀ W₀) i
     Real.sqrt 2 * max (∫ M, |I2 M 0| ∂(stepMaskMeasure 1 2 ξ))
         (∫ M, |I2 M 1| ∂(stepMaskMeasure 1 2 ξ)) <
       ∫ M, Real.sqrt 2 * max |I2 M 0| |I2 M 1| ∂(stepMaskMeasure 1 2 ξ)) := by
  constructor
  · dsimp only
    set ξ : I := ⟨1 / 2, by constructor <;> norm_num⟩
    have h1 : ∫ M, M 0 0 ∂(stepMaskMeasure 1 1 ξ) = 1 / 2 := by
      rw [integral_stepMaskMeasure_one_one]; dsimp only [ξ]; norm_num
    have h2 : ∫ M, 1 - M 0 0 ∂(stepMaskMeasure 1 1 ξ) = 1 / 2 := by
      rw [integral_stepMaskMeasure_one_one]; dsimp only [ξ]; norm_num
    have h3 : ∫ M, max (M 0 0) (1 - M 0 0) ∂(stepMaskMeasure 1 1 ξ) = 1 := by
      rw [integral_stepMaskMeasure_one_one]; dsimp only [ξ]; norm_num
    rw [h1, h2, h3]; norm_num
  · dsimp only
    set ξ : I := ⟨1 / 2, by constructor <;> norm_num⟩
    let X : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2) :=
      ![fun _ ↦ toLp 2 ![1, 0], fun _ ↦ toLp 2 ![0, 1]]
    let y : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, 1]
    let a := canonicalSecondLayerWeight 2 1
    let W₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![toLp 2 ![0, -1], toLp 2 ![-1, 0]]
    have ha_val : ∀ r : Fin 2, a r 0 = 1 / Real.sqrt 2 := fun r ↦ by
      simp [a, canonicalSecondLayerWeight_apply]
    have hin00 : ⟪X 0 0, W₀ 0⟫ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [X, W₀]
    have hin01 : ⟪X 0 0, W₀ 1⟫ = -1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [X, W₀]
    have hin10 : ⟪X 1 0, W₀ 0⟫ = -1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [X, W₀]
    have hin11 : ⟪X 1 0, W₀ 1⟫ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [X, W₀]
    have hX0_norm : ‖X 0 0‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [X, Fin.sum_univ_two]
    have hX1_norm : ‖X 1 0‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [X, Fin.sum_univ_two]
    have hflip0 : actFlipSet (X 0 0) (1 / 2) W₀ = {0} := by
      ext r; fin_cases r
      · simp only [mem_actFlipSet, actChangeEvent_iff, Finset.mem_singleton]
        refine iff_of_true ⟨by norm_num, fun h ↦ by simp [h] at hX0_norm,
          Or.inl ⟨by change 0 ≤ ⟪X 0 0, W₀ 0⟫; linarith [hin00],
            by change ⟪X 0 0, W₀ 0⟫ < 1 / 2 * ‖X 0 0‖; rw [hin00, hX0_norm]; norm_num⟩⟩ rfl
      · simp only [mem_actFlipSet, actChangeEvent_iff, Finset.mem_singleton]
        refine iff_of_false (fun h ↦ ?_) (by decide)
        rcases h with ⟨_, _, ⟨hle, _⟩ | ⟨_, hle⟩⟩
        · change 0 ≤ ⟪X 0 0, W₀ 1⟫ at hle; linarith [hin01]
        · change -(1 / 2 * ‖X 0 0‖) ≤ ⟪X 0 0, W₀ 1⟫ at hle
          rw [hin01, hX0_norm] at hle; linarith
    have hflip1 : actFlipSet (X 1 0) (1 / 2) W₀ = {1} := by
      ext r; fin_cases r
      · simp only [mem_actFlipSet, actChangeEvent_iff, Finset.mem_singleton]
        refine iff_of_false (fun h ↦ ?_) (by decide)
        rcases h with ⟨_, _, ⟨hle, _⟩ | ⟨_, hle⟩⟩
        · change 0 ≤ ⟪X 1 0, W₀ 0⟫ at hle; linarith [hin10]
        · change -(1 / 2 * ‖X 1 0‖) ≤ ⟪X 1 0, W₀ 0⟫ at hle
          rw [hin10, hX1_norm] at hle; linarith
      · simp only [mem_actFlipSet, actChangeEvent_iff, Finset.mem_singleton]
        refine iff_of_true ⟨by norm_num, fun h ↦ by simp [h] at hX1_norm,
          Or.inl ⟨by change 0 ≤ ⟪X 1 0, W₀ 1⟫; linarith [hin11],
            by change ⟪X 1 0, W₀ 1⟫ < 1 / 2 * ‖X 1 0‖; rw [hin11, hX1_norm]; norm_num⟩⟩ rfl
    have hI2_eval : ∀ (b₀ b₁ : ℝ), (b₀ = 0 ∨ b₀ = 1) → (b₁ = 0 ∨ b₁ = 1) →
        |stepI2 (ξ : ℝ) a X (1 / 2) W₀ W₀
            (asyncDropStep (1 / 2) (mask12 b₀ b₁) a X y W₀ W₀) 0| = b₀ / 8 ∧
        |stepI2 (ξ : ℝ) a X (1 / 2) W₀ W₀
            (asyncDropStep (1 / 2) (mask12 b₀ b₁) a X y W₀ W₀) 1| = b₁ / 8 := by
      intro b₀ b₁ hb₀ hb₁
      have hbin : IsBinaryMask (mask12 b₀ b₁) := fun s r ↦ by
        fin_cases s; fin_cases r <;> simp [mask12_apply, hb₀, hb₁]
      have hsub0 : subnetOutput (mask12 b₀ b₁ 0) a W₀ (X 0) = 0 := by
        simp [subnetOutput_def, Fin.sum_univ_two, hin00, hin01, relu_def]
      have hsub1 : subnetOutput (mask12 b₀ b₁ 0) a W₀ (X 1) = 0 := by
        simp [subnetOutput_def, Fin.sum_univ_two, hin10, hin11, relu_def]
      have ha00 : actInd (X 0 0) (W₀ 0) = 1 := actInd_of_nonneg (by linarith [hin00])
      have ha10 : actInd (X 1 0) (W₀ 0) = 0 := actInd_of_neg (by linarith [hin10])
      have ha01 : actInd (X 0 0) (W₀ 1) = 0 := actInd_of_neg (by linarith [hin01])
      have ha11 : actInd (X 1 0) (W₀ 1) = 1 := actInd_of_nonneg (by linarith [hin11])
      have hy0 : y 0 = 1 := by simp [y]
      have hy1 : y 1 = 1 := by simp [y]
      have hg0 : aggSurrogateGrad (mask12 b₀ b₁) a X y W₀ 0 =
          -(b₀ / Real.sqrt 2) • X 0 0 := by
        rcases hb₀ with rfl | rfl
        · rw [aggSurrogateGrad_eq_zero_of_filterActiveInd_eq_zero _ a X y W₀
            (by simp [filterActiveInd_def, filterCount_def, mask12_apply])]
          simp
        · rw [aggSurrogateGrad_def]
          have hfi : filterActiveInd (mask12 1 b₁) 0 = 1 := by
            simp [filterActiveInd_def, filterCount_def, mask12_apply]
          have hfn : filterNormalizer (mask12 1 b₁) 0 = 1 := by
            simp [filterNormalizer_def, filterCount_def, mask12_apply]
          rw [hfi, hfn, div_one, one_smul, Fin.sum_univ_one, subnetGrad_def,
            show mask12 1 b₁ 0 0 = 1 by simp [mask12_apply], one_smul, Fin.sum_univ_two,
            Fin.sum_univ_one, Fin.sum_univ_one, hsub0, hsub1, hy0, hy1, ha_val 0, ha00, ha10]
          simp
      have hg1 : aggSurrogateGrad (mask12 b₀ b₁) a X y W₀ 1 =
          -(b₁ / Real.sqrt 2) • X 1 0 := by
        rcases hb₁ with rfl | rfl
        · rw [aggSurrogateGrad_eq_zero_of_filterActiveInd_eq_zero _ a X y W₀
            (by simp [filterActiveInd_def, filterCount_def, mask12_apply])]
          simp
        · rw [aggSurrogateGrad_def]
          have hfi : filterActiveInd (mask12 b₀ 1) 1 = 1 := by
            simp [filterActiveInd_def, filterCount_def, mask12_apply]
          have hfn : filterNormalizer (mask12 b₀ 1) 1 = 1 := by
            simp [filterNormalizer_def, filterCount_def, mask12_apply]
          rw [hfi, hfn, div_one, one_smul, Fin.sum_univ_one, subnetGrad_def,
            show mask12 b₀ 1 0 1 = 1 by simp [mask12_apply], one_smul, Fin.sum_univ_two,
            Fin.sum_univ_one, Fin.sum_univ_one, hsub0, hsub1, hy0, hy1, ha_val 1, ha01, ha11]
          simp
      have hw0 : ⟪X 0 0, asyncDropStep (1 / 2) (mask12 b₀ b₁) a X y W₀ W₀ 0⟫ =
          b₀ / (2 * Real.sqrt 2) := by
        rw [asyncDropStep_def, hg0, inner_sub_right, hin00, zero_sub, inner_smul_right,
          inner_smul_right, real_inner_self_eq_norm_sq, hX0_norm, one_pow, mul_one]
        ring
      have hw1 : ⟪X 1 0, asyncDropStep (1 / 2) (mask12 b₀ b₁) a X y W₀ W₀ 1⟫ =
          b₁ / (2 * Real.sqrt 2) := by
        rw [asyncDropStep_def, hg1, inner_sub_right, hin11, zero_sub, inner_smul_right,
          inner_smul_right, real_inner_self_eq_norm_sq, hX1_norm, one_pow, mul_one]
        ring
      have h2_sq : 1 / Real.sqrt 2 * (b₀ / (2 * Real.sqrt 2)) = b₀ / 4 := by
        calc 1 / Real.sqrt 2 * (b₀ / (2 * Real.sqrt 2)) =
              b₀ / (2 * Real.sqrt 2 ^ 2) := by ring
          _ = b₀ / 4 := by rw [Real.sq_sqrt zero_le_two]; ring
      have h2_sq1 : 1 / Real.sqrt 2 * (b₁ / (2 * Real.sqrt 2)) = b₁ / 4 := by
        calc 1 / Real.sqrt 2 * (b₁ / (2 * Real.sqrt 2)) =
              b₁ / (2 * Real.sqrt 2 ^ 2) := by ring
          _ = b₁ / 4 := by rw [Real.sq_sqrt zero_le_two]; ring
      have hb₀_nn : 0 ≤ b₀ := by rcases hb₀ with rfl | rfl <;> norm_num
      have hb₁_nn : 0 ≤ b₁ := by rcases hb₁ with rfl | rfl <;> norm_num
      constructor
      · rw [stepI2_apply, Fin.sum_univ_one, hflip0, Finset.sum_singleton, ha_val, hin00, hw0,
          relu_of_nonneg (div_nonneg hb₀_nn (by positivity)), relu_of_nonneg (by norm_num),
          zero_sub, mul_neg, abs_mul, abs_neg, h2_sq,
          abs_of_nonneg (div_nonneg hb₀_nn (by norm_num)),
          abs_of_nonneg (by dsimp only [ξ]; norm_num)]
        dsimp only [ξ]; ring
      · rw [stepI2_apply, Fin.sum_univ_one, hflip1, Finset.sum_singleton, ha_val, hin11, hw1,
          relu_of_nonneg (div_nonneg hb₁_nn (by positivity)), relu_of_nonneg (by norm_num),
          zero_sub, mul_neg, abs_mul, abs_neg, h2_sq1,
          abs_of_nonneg (div_nonneg hb₁_nn (by norm_num)),
          abs_of_nonneg (by dsimp only [ξ]; norm_num)]
        dsimp only [ξ]; ring
    have hi0 : ∫ M, |stepI2 (ξ : ℝ) a X (1 / 2) W₀ W₀
        (asyncDropStep (1 / 2) M a X y W₀ W₀) 0| ∂(stepMaskMeasure 1 2 ξ) = 1 / 16 := by
      rw [integral_stepMaskMeasure_one_two,
        (hI2_eval 0 0 (Or.inl rfl) (Or.inl rfl)).1, (hI2_eval 0 1 (Or.inl rfl) (Or.inr rfl)).1,
        (hI2_eval 1 0 (Or.inr rfl) (Or.inl rfl)).1, (hI2_eval 1 1 (Or.inr rfl) (Or.inr rfl)).1]
      dsimp only [ξ]; norm_num
    have hi1 : ∫ M, |stepI2 (ξ : ℝ) a X (1 / 2) W₀ W₀
        (asyncDropStep (1 / 2) M a X y W₀ W₀) 1| ∂(stepMaskMeasure 1 2 ξ) = 1 / 16 := by
      rw [integral_stepMaskMeasure_one_two,
        (hI2_eval 0 0 (Or.inl rfl) (Or.inl rfl)).2, (hI2_eval 0 1 (Or.inl rfl) (Or.inr rfl)).2,
        (hI2_eval 1 0 (Or.inr rfl) (Or.inl rfl)).2, (hI2_eval 1 1 (Or.inr rfl) (Or.inr rfl)).2]
      dsimp only [ξ]; norm_num
    have hmax : ∫ M, Real.sqrt 2 * max
        |stepI2 (ξ : ℝ) a X (1 / 2) W₀ W₀ (asyncDropStep (1 / 2) M a X y W₀ W₀) 0|
        |stepI2 (ξ : ℝ) a X (1 / 2) W₀ W₀ (asyncDropStep (1 / 2) M a X y W₀ W₀) 1|
        ∂(stepMaskMeasure 1 2 ξ) = Real.sqrt 2 * (3 / 32) := by
      rw [integral_stepMaskMeasure_one_two,
        (hI2_eval 0 0 (Or.inl rfl) (Or.inl rfl)).1, (hI2_eval 0 0 (Or.inl rfl) (Or.inl rfl)).2,
        (hI2_eval 0 1 (Or.inl rfl) (Or.inr rfl)).1, (hI2_eval 0 1 (Or.inl rfl) (Or.inr rfl)).2,
        (hI2_eval 1 0 (Or.inr rfl) (Or.inl rfl)).1, (hI2_eval 1 0 (Or.inr rfl) (Or.inl rfl)).2,
        (hI2_eval 1 1 (Or.inr rfl) (Or.inr rfl)).1, (hI2_eval 1 1 (Or.inr rfl) (Or.inr rfl)).2]
      dsimp only [ξ]; norm_num; ring
    rw [hi0, hi1, hmax, max_self]
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    nlinarith [hs2_pos]

/-- **Erratum 5d (`AsyncDrop.tex` Appendix D.5 lines 1359 & 1490)**:
on a genuine intended-domain witness with zero initial residual
($\mathbf{u}_0 = \mathbf{y}$), the delayed/asynchronous trajectory violates both
$\|\mathbf{u}_t - \mathbf{y}\|_2 \le \|\mathbf{u}_{t-\delta_t} - \mathbf{y}\|_2$ (line 1359)
and $\|\mathbf{u}_{t-\delta_t} - \mathbf{y}\|_2^2 \le \|\mathbf{u}_{t-E} - \mathbf{y}\|_2^2$
(line 1490) on an event of probability $1/4 > 0$. -/
theorem erratum_as_residual_monotonicity :
    let ξ : I := ⟨1 / 2, by constructor <;> norm_num⟩
    let X_raw : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![1]
    let X := fun i ↦ (PatchingOperator.unitFilter 1 1).patch (X_raw i)
    let y : EuclideanSpace ℝ (Fin 1) := 0
    let a : Fin 2 → Fin 1 → ℝ := fun r _ ↦ if r = 0 then 1 / Real.sqrt 2 else -(1 / Real.sqrt 2)
    let W₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ toLp 2 ![1]
    let η : ℝ := 1 / 1000
    let δ₁ : ℕ → ℕ := fun t ↦ if t = 1 then 1 else 0
    let δ₀ : ℕ → ℕ := fun _ ↦ 0
    RawTrainingDataAssump 1 1 X_raw y ∧ IsSecondLayerWeight a ∧
      mseLoss (ξ : ℝ) a X y W₀ = 0 ∧
      IsBoundedDelaySchedule 1 δ₁ ∧ IsBoundedDelaySchedule 1 δ₀ ∧
      (1 / 4 : ℝ) ≤ (maskSeqMeasure 1 1 2 ξ).real
        {Ms | ‖predVec (ξ : ℝ) a X (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ₁ 0) -
              y‖ <
            ‖predVec (ξ : ℝ) a X (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ₁ 1) -
              y‖ ∧
          mseLoss (ξ : ℝ) a X y (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ₀ (1 - 1)) <
            mseLoss (ξ : ℝ) a X y
              (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ₀ (1 - δ₀ 1))} := by
  dsimp only
  set ξ : I := ⟨1 / 2, by constructor <;> norm_num⟩
  let X_raw : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![1]
  let X := fun i ↦ (PatchingOperator.unitFilter 1 1).patch (X_raw i)
  let y : EuclideanSpace ℝ (Fin 1) := 0
  let a : Fin 2 → Fin 1 → ℝ := fun r _ ↦ if r = 0 then 1 / Real.sqrt 2 else -(1 / Real.sqrt 2)
  let W₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ toLp 2 ![1]
  let η : ℝ := 1 / 1000
  let δ₁ : ℕ → ℕ := fun t ↦ if t = 1 then 1 else 0
  let δ₀ : ℕ → ℕ := fun _ ↦ 0
  have hRaw : RawTrainingDataAssump 1 1 X_raw y := by
    refine ⟨one_pos, zero_le_one, ?_, ?_, ?_⟩
    · intro i; fin_cases i; simp [sampleFrobNormSq_def, X_raw]
    · intro i; simp [y]
    · intro i₁ i₂ _; fin_cases i₁; fin_cases i₂; rfl
  have ha : IsSecondLayerWeight a := by
    intro r j; fin_cases j; fin_cases r <;> [left; right] <;> simp [a]
  have hX00 : X 0 0 = toLp 2 ![1] := by ext c; fin_cases c; simp [X, X_raw]
  have hin : ∀ r : Fin 2, ⟪X 0 0, W₀ r⟫ = 1 := fun r ↦ by
    rw [hX00, PiLp.inner_apply, Fin.sum_univ_one]; simp [W₀]
  have hmse0 : mseLoss (ξ : ℝ) a X y W₀ = 0 := by
    rw [mseLoss_eq_sum_sq, Fin.sum_univ_one, predVec_apply, scaledCnnOutput_def, cnnOutput_def,
      Fin.sum_univ_two]
    simp [a, hin, relu_def, y]
  have hδ1 : IsBoundedDelaySchedule 1 δ₁ := fun t ↦ by
    by_cases ht : t = 1 <;> [(subst ht; simp [δ₁]); simp [δ₁, ht]]
  refine ⟨hRaw, ha, hmse0, hδ1, isBoundedDelaySchedule_zero 1, ?_⟩
  let E_good : Set (Fin 1 → Fin 1 → Fin 2 → ℝ) := {Ms | Ms 0 0 0 = 1 ∧ Ms 0 0 1 = 0}
  let E_bad : Set (Fin 1 → Fin 1 → Fin 2 → ℝ) :=
    {Ms | ‖predVec (ξ : ℝ) a X (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ₁ 0) - y‖ <
        ‖predVec (ξ : ℝ) a X (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ₁ 1) - y‖ ∧
      mseLoss (ξ : ℝ) a X y (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ₀ (1 - 1)) <
        mseLoss (ξ : ℝ) a X y
          (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ₀ (1 - δ₀ 1))}
  have hsub : E_good ⊆ E_bad := by
    intro Ms hMs
    rcases Set.mem_ofPred_eq.mp hMs with ⟨hm0, hm1⟩
    have hM_eq : extendMasks Ms 0 = mask12 1 0 := by
      rw [extendMasks_of_lt Ms (by decide : 0 < 1)]
      ext s r; fin_cases s; fin_cases r <;> simp [mask12_apply, hm0, hm1]
    have hg0 : aggSurrogateGrad (mask12 1 0) a X y W₀ 0 = (1 / 2 : ℝ) • X 0 0 := by
      rw [aggSurrogateGrad_def]
      have hfi : filterActiveInd (mask12 1 0) 0 = 1 := by
        simp [filterActiveInd_def, filterCount_def, mask12_apply]
      have hfn : filterNormalizer (mask12 1 0) 0 = 1 := by
        simp [filterNormalizer_def, filterCount_def, mask12_apply]
      have hsub_out : subnetOutput (mask12 1 0 0) a W₀ (X 0) = 1 / Real.sqrt 2 := by
        rw [subnetOutput_def, Fin.sum_univ_two]
        simp [mask12_apply, a, hin, relu_def]
      rw [hfi, hfn, div_one, one_smul, Fin.sum_univ_one, subnetGrad_def,
        show mask12 1 0 0 0 = 1 by simp [mask12_apply], one_smul, Fin.sum_univ_one,
        Fin.sum_univ_one, hsub_out, show y 0 = 0 by rfl, sub_zero,
        show a 0 0 = 1 / Real.sqrt 2 by simp [a],
        actInd_of_nonneg (by linarith [hin 0]), mul_one]
      congr 1
      rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt zero_le_two]
    have hg1 : aggSurrogateGrad (mask12 1 0) a X y W₀ 1 = 0 :=
      aggSurrogateGrad_eq_zero_of_filterActiveInd_eq_zero _ a X y W₀
        (by simp [filterActiveInd_def, filterCount_def, mask12_apply])
    have hstep1 : asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ₁ 1 =
        asyncDropStep η (mask12 1 0) a X y W₀ W₀ := by
      rw [asyncDropFreshTrajectory_succ_min, hM_eq,
        show 0 - min (δ₁ 0) 0 = 0 by simp, asyncDropFreshTrajectory_zero]
    have hstep0 : asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ₀ 1 =
        asyncDropStep η (mask12 1 0) a X y W₀ W₀ := by
      rw [asyncDropFreshTrajectory_succ_min, hM_eq,
        show 0 - min (δ₀ 0) 0 = 0 by simp, asyncDropFreshTrajectory_zero]
    have hin_next0 : ⟪X 0 0, asyncDropStep η (mask12 1 0) a X y W₀ W₀ 0⟫ = 1 - η / 2 := by
      rw [asyncDropStep_def, hg0, inner_sub_right, hin 0, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, show ‖X 0 0‖ = 1 by rw [hX00, EuclideanSpace.norm_eq]; simp]
      ring
    have hin_next1 : ⟪X 0 0, asyncDropStep η (mask12 1 0) a X y W₀ W₀ 1⟫ = 1 := by
      rw [asyncDropStep_def, hg1, smul_zero, sub_zero]; exact hin 1
    have hpred1 : predVec (ξ : ℝ) a X (asyncDropStep η (mask12 1 0) a X y W₀ W₀) 0 =
        -(η / (4 * Real.sqrt 2)) := by
      have hpos : 0 ≤ 1 - η / 2 := by dsimp only [η]; norm_num
      have ha0' : a 0 0 = 1 / Real.sqrt 2 := by simp [a]
      have ha1' : a 1 0 = -(1 / Real.sqrt 2) := by simp [a]
      rw [predVec_apply, scaledCnnOutput_def, cnnOutput_def, Fin.sum_univ_two, Fin.sum_univ_one,
        Fin.sum_univ_one, hin_next0, hin_next1, relu_of_nonneg hpos, relu_of_nonneg zero_le_one,
        ha0', ha1']
      dsimp only [ξ]
      ring
    have hnorm1_pos :
        0 < ‖predVec (ξ : ℝ) a X (asyncDropStep η (mask12 1 0) a X y W₀ W₀) - y‖ := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_one, PiLp.sub_apply, hpred1, show y 0 = 0 by rfl, sub_zero,
        Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < η / (4 * Real.sqrt 2))]
      rw [Real.sqrt_sq (by positivity)]
      positivity
    have hnorm0_zero :
        ‖predVec (ξ : ℝ) a X (asyncDropFreshTrajectory η a X y W₀ (extendMasks Ms) δ₁ 0) - y‖ =
          0 := by
      have := hmse0
      rw [mseLoss_def, sq_eq_zero_iff] at this
      simpa [asyncDropFreshTrajectory_zero] using this
    have hmse1_pos : 0 < mseLoss (ξ : ℝ) a X y (asyncDropStep η (mask12 1 0) a X y W₀ W₀) := by
      rw [mseLoss_def]; exact sq_pos_of_pos hnorm1_pos
    refine Set.mem_ofPred_eq.mpr ⟨?_, ?_⟩
    · rw [hnorm0_zero, hstep1]; exact hnorm1_pos
    · simp only [Nat.sub_self, show δ₀ 1 = 0 by rfl, Nat.sub_zero, asyncDropFreshTrajectory_zero,
        hmse0, hstep0]
      exact hmse1_pos
  have hmp : MeasurePreserving (fun Ms : Fin 1 → Fin 1 → Fin 2 → ℝ ↦ Ms 0)
      (maskSeqMeasure 1 1 2 ξ) (stepMaskMeasure 1 2 ξ) :=
    measurePreserving_eval (fun _ : Fin 1 ↦ stepMaskMeasure 1 2 ξ) 0
  let S₀ : Set (Fin 1 → Fin 2 → ℝ) := {M | M 0 0 = 1 ∧ M 0 1 = 0}
  have hmS₀ : MeasurableSet S₀ :=
    ((measurableSet_singleton 1).preimage (measurable_maskEntry 0 0)).inter
      ((measurableSet_singleton 0).preimage (measurable_maskEntry 0 1))
  have hpre : E_good = (fun Ms : Fin 1 → Fin 1 → Fin 2 → ℝ ↦ Ms 0) ⁻¹' S₀ := rfl
  have hE_real : (maskSeqMeasure 1 1 2 ξ).real E_good = 1 / 4 := by
    rw [Measure.real, hpre, hmp.measure_preimage hmS₀.nullMeasurableSet]
    change (stepMaskMeasure 1 2 ξ).real S₀ = 1 / 4
    have hae_ind : S₀.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[stepMaskMeasure 1 2 ξ]
        fun M ↦ M 0 0 * (1 - M 0 1) := by
      filter_upwards [ae_isBinaryMask_stepMaskMeasure 1 2 ξ] with M hM
      rcases hM 0 0 with h0 | h1 <;> rcases hM 0 1 with h0' | h1'
      · simp [S₀, h0, h0']
      · simp [S₀, h0, h1']
      · simp [S₀, h1, h0']
      · simp [S₀, h1, h1']
    rw [show (stepMaskMeasure 1 2 ξ).real S₀ =
        ∫ M, S₀.indicator (fun _ ↦ (1 : ℝ)) M ∂(stepMaskMeasure 1 2 ξ) from by
      simp [integral_indicator hmS₀, smul_eq_mul], integral_congr_ae hae_ind,
      integral_stepMaskMeasure_one_two]
    dsimp only [ξ]; simp only [mask12_apply]; norm_num
  exact hE_real.symm.le.trans (measureReal_mono hsub)

/-- **Erratum 6 (`AsyncDrop.tex` Appendix C lines 1038, 1046 vs. Appendix D.5 lines 1373–1380 &
1507)**: under nonzero delay ($\delta_1 = 1 \le E = 1$), `asyncDropTrajectory` reuses the stale
past mask $\mathbf{M}_{1-\delta_1} = \mathbf{M}_0$ rather than the fresh step mask $\mathbf{M}_1$.
On the positive-probability event $A_0 = \{\mathbf{M}_0 = 0\}$ ($\mathbb{P}(A_0) = 1/4 > 0$),
every step-$1$ draw $\mathbf{M}_1$ leaves the trajectory fixed inside the $R/2$-ball while
falsifying both the step-$1$ conditional expectation formula (lines 1373–1380) and the one-step
conditional MSE contraction inequality (line 1507). -/
theorem erratum_stale_mask_cond_expectation :
    let ξ : I := ⟨1 / 2, by constructor <;> norm_num⟩
    let C : ℝ := 10 ^ 8
    let η : ℝ := 1 / 10 ^ 9
    let X_raw : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![1]
    let X := fun i ↦ (PatchingOperator.unitFilter 1 1).patch (X_raw i)
    let y : EuclideanSpace ℝ (Fin 1) := toLp 2 ![-C]
    let a := canonicalSecondLayerWeight 2 1
    let W₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![toLp 2 ![1], toLp 2 ![-1]]
    let δ : ℕ → ℕ := fun t ↦ if t = 1 then 1 else 0
    let A₀ : Set (Fin 1 → Fin 2 → ℝ) := {M₀ | M₀ 0 0 = 0 ∧ M₀ 0 1 = 0}
    RawTrainingDataAssump 1 C X_raw y ∧ IsSecondLayerWeight a ∧ IsBoundedDelaySchedule 1 δ ∧
      (1 / 2 : ℝ) ≤ (infNtkMatrix_isHermitian X).eigenvalues₀ ⟨0, by decide⟩ ∧
      72 * ((1 : ℝ) + 1) * (1 : ℝ) ^ 2 * η ≤ 1 / 2 ∧
      η * (2 * (1 : ℝ) * 2 + (1 : ℝ) / Real.sqrt 2 * C) ≤ (1 / 4 : ℝ) / 2 ∧
      weightsFrobNorm W₀ ≤ 2 * Real.sqrt (2 * 2 * 1) - Real.sqrt 2 * (1 / 4) ∧
      (∑ r : Fin 2, ∑ i : Fin 1, ∑ j : Fin 1, ⟪X i j, W₀ r⟫ ^ 2 ≤
        2 * 2 * 1 * 1 * (2 : ℝ) ^ 2 - 2 * 1 * 1 * (1 / 4 : ℝ) ^ 2) ∧
      (∀ r : Fin 2, ‖W₀ r‖ ^ 2 ≤ 1) ∧
      (∀ i j, ((actFlipSet (X i j) (1 / 4) W₀).card : ℝ) ≤ (0 : ℝ)) ∧
      (∀ W : Fin 2 → EuclideanSpace ℝ (Fin 1), (∀ r : Fin 2, ‖W r - W₀ r‖ ≤ 1 / 4) →
        (1 / 2 : ℝ) / 2 ≤ (ntkMatrix_isHermitian a X W).eigenvalues₀ ⟨0, by decide⟩) ∧
      (stepMaskMeasure 1 2 ξ).real A₀ = 1 / 4 ∧
      ∀ M₀ ∈ A₀,
        let traj := fun M₁ : Fin 1 → Fin 2 → ℝ ↦
          asyncDropTrajectory η a X y W₀ (extendMasks ![M₀, M₁]) δ
        (∀ M₁ s, s ≤ 2 → ∀ r : Fin 2, ‖traj M₁ s r - W₀ r‖ ≤ (1 / 4 : ℝ) / 2) ∧
          (∫ M₁, (traj M₁ 1 0 - traj M₁ 2 0) ∂(stepMaskMeasure 1 2 ξ)) = 0 ∧
          η • ((ξ : ℝ)⁻¹ • (activeProb (ξ : ℝ) 1 • fullGrad (ξ : ℝ) a X y (traj M₀ 0) 0) +
              ((1 - (ξ : ℝ)) * activeProb (ξ : ℝ) 1) • epsVec a X (traj M₀ 0) 0) ≠ 0 ∧
          (1 - (ξ : ℝ) * activeProb (ξ : ℝ) 1 * η * (1 / 2) / 4) *
              mseLoss (ξ : ℝ) a X y (traj M₀ 1) +
            asyncDropNeighborhood 2 1 1 1 1 (ξ : ℝ) η 2 (1 / 4) 1 (1 / 2) <
            ∫ M₁, mseLoss (ξ : ℝ) a X y (traj M₁ 2) ∂(stepMaskMeasure 1 2 ξ) := by
  set ξ : I := ⟨1 / 2, by constructor <;> norm_num⟩
  set C : ℝ := 10 ^ 8
  set η : ℝ := 1 / 10 ^ 9
  set X_raw : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![1]
  set X := fun i ↦ (PatchingOperator.unitFilter 1 1).patch (X_raw i)
  set y : EuclideanSpace ℝ (Fin 1) := toLp 2 ![-C]
  set a := canonicalSecondLayerWeight 2 1
  set W₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![toLp 2 ![1], toLp 2 ![-1]]
  set δ : ℕ → ℕ := fun t ↦ if t = 1 then 1 else 0
  set A₀ : Set (Fin 1 → Fin 2 → ℝ) := {M₀ | M₀ 0 0 = 0 ∧ M₀ 0 1 = 0}
  have hX_eq : X = (fun _ _ ↦ toLp 2 ![1]) := by
    ext i j c; fin_cases i; fin_cases j; fin_cases c; simp [X, X_raw]
  have haux := theorem4_1_contraction_aux C le_rfl η (by norm_num) (by norm_num)
  have hRaw : RawTrainingDataAssump 1 C X_raw y := by
    refine ⟨one_pos, by norm_num, ?_, ?_, ?_⟩
    · intro i; fin_cases i; simp [sampleFrobNormSq_def, X_raw]
    · intro i; fin_cases i; simp [y, C]
    · intro i₁ i₂ _; fin_cases i₁; fin_cases i₂; rfl
  have hδ : IsBoundedDelaySchedule 1 δ := fun t ↦ by
    by_cases ht : t = 1 <;> [(subst ht; simp [δ]); simp [δ, ht]]
  have hmA₀ : MeasurableSet A₀ :=
    ((measurableSet_singleton 0).preimage (measurable_maskEntry 0 0)).inter
      ((measurableSet_singleton 0).preimage (measurable_maskEntry 0 1))
  have hA₀_prob : (stepMaskMeasure 1 2 ξ).real A₀ = 1 / 4 := by
    have hae_ind : A₀.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[stepMaskMeasure 1 2 ξ]
        fun M ↦ (1 - M 0 0) * (1 - M 0 1) := by
      filter_upwards [ae_isBinaryMask_stepMaskMeasure 1 2 ξ] with M hM
      rcases hM 0 0 with h0 | h1 <;> rcases hM 0 1 with h0' | h1'
      · simp [A₀, h0, h0']
      · simp [A₀, h0, h1']
      · simp [A₀, h1, h0']
      · simp [A₀, h1, h1']
    rw [show (stepMaskMeasure 1 2 ξ).real A₀ =
        ∫ M, A₀.indicator (fun _ ↦ (1 : ℝ)) M ∂(stepMaskMeasure 1 2 ξ) from by
      simp [integral_indicator hmA₀, smul_eq_mul], integral_congr_ae hae_ind,
      integral_stepMaskMeasure_one_two]
    dsimp only [ξ]; simp only [mask12_apply]; norm_num
  have hpatch_eq :
      (fun i : Fin 1 ↦ (PatchingOperator.unitFilter 1 1).patch (X_raw i)) =
        (fun _ _ ↦ toLp 2 ![1]) := hX_eq
  have hpatch_ij : ∀ (i j : Fin 1),
      (PatchingOperator.unitFilter 1 1).patch (X_raw i) j = toLp 2 ![1] := fun i j ↦ by
    ext c; fin_cases i; fin_cases j; fin_cases c; simp [X_raw]
  refine ⟨hRaw, haux.1, hδ,
    by rw [eigenvalues₀_congr _ _ (congrArg infNtkMatrix hpatch_eq)]
       exact haux.2.2.2.2.2.2.2.2.2.2.1,
    by dsimp only [η]; norm_num,
    haux.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, haux.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by simp_rw [hpatch_ij]; exact haux.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    haux.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun i j ↦ by
      dsimp only; rw [hpatch_ij i j]
      exact haux.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j,
    fun W hW ↦ by
      rw [eigenvalues₀_congr _ _ (congrArg (fun Z ↦ ntkMatrix a Z W) hpatch_eq)]
      exact haux.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W hW,
    hA₀_prob, ?_⟩
  intro M₀ hM₀
  rcases Set.mem_ofPred_eq.mp hM₀ with ⟨hm0, hm1⟩
  have hM₀_eq : M₀ = mask12 0 0 := by
    ext s r; fin_cases s; fin_cases r <;> simp [mask12_apply, hm0, hm1]
  have hfi0 : ∀ r : Fin 2, filterActiveInd M₀ r = 0 := fun r ↦ by
    rw [hM₀_eq]; fin_cases r <;> simp [filterActiveInd_def, filterCount_def, mask12_apply]
  have hstep_W₀ : asyncDropStep η M₀ a X y W₀ W₀ = W₀ := by
    ext r k
    rw [asyncDropStep_eq_curr_of_filterActiveInd_eq_zero η M₀ a X y W₀ W₀ (hfi0 r)]
  have htraj_eq : ∀ (M₁ : Fin 1 → Fin 2 → ℝ) (s : ℕ), s ≤ 2 →
      asyncDropTrajectory η a X y W₀ (extendMasks ![M₀, M₁]) δ s = W₀ := by
    intro M₁ s hs
    have hext0 : extendMasks ![M₀, M₁] 0 = M₀ := by
      rw [extendMasks_of_lt _ (by decide : 0 < 2)]; rfl
    have ht1 : asyncDropTrajectory η a X y W₀ (extendMasks ![M₀, M₁]) δ 1 = W₀ := by
      rw [asyncDropTrajectory_succ _ _ _ _ _ _ _ 0 (Nat.zero_le 0),
        show 0 - δ 0 = 0 by simp [δ], asyncDropTrajectory_zero, hext0, hstep_W₀]
    have ht2 : asyncDropTrajectory η a X y W₀ (extendMasks ![M₀, M₁]) δ 2 = W₀ := by
      rw [asyncDropTrajectory_succ _ _ _ _ _ _ _ 1 (by simp [δ]),
        show 1 - δ 1 = 0 by simp [δ], ht1, asyncDropTrajectory_zero, hext0, hstep_W₀]
    interval_cases s
    · exact asyncDropTrajectory_zero _ _ _ _ _ _ _
    · exact ht1
    · exact ht2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M₁ s hs r
    change ‖asyncDropTrajectory η a X y W₀ (extendMasks ![M₀, M₁]) δ s r - W₀ r‖ ≤ _
    rw [htraj_eq M₁ s hs, sub_self, norm_zero]; norm_num
  · change (∫ M₁, (asyncDropTrajectory η a X y W₀ (extendMasks ![M₀, M₁]) δ 1 0 -
        asyncDropTrajectory η a X y W₀ (extendMasks ![M₀, M₁]) δ 2 0) ∂(stepMaskMeasure 1 2 ξ)) = 0
    have hzero : (fun M₁ : Fin 1 → Fin 2 → ℝ ↦
        asyncDropTrajectory η a X y W₀ (extendMasks ![M₀, M₁]) δ 1 0 -
          asyncDropTrajectory η a X y W₀ (extendMasks ![M₀, M₁]) δ 2 0) = fun _ ↦ 0 := by
      funext M₁; rw [htraj_eq M₁ 1 (by decide), htraj_eq M₁ 2 le_rfl, sub_self]
    rw [hzero, integral_zero]
  · intro hzero
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hzero
    change (η • ((ξ : ℝ)⁻¹ • (activeProb (ξ : ℝ) 1 •
        fullGrad (ξ : ℝ) a X y (asyncDropTrajectory η a X y W₀ (extendMasks ![M₀, M₀]) δ 0) 0) +
      ((1 - (ξ : ℝ)) * activeProb (ξ : ℝ) 1) •
        epsVec a X (asyncDropTrajectory η a X y W₀ (extendMasks ![M₀, M₀]) δ 0) 0)) 0 =
      (0 : EuclideanSpace ℝ (Fin 1)) 0 at h0
    rw [htraj_eq M₀ 0 (Nat.zero_le 2), hX_eq] at h0
    have hin0 : ⟪(toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)), W₀ 0⟫ = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [W₀]
    have hin1 : ⟪(toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)), W₀ 1⟫ = -1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [W₀]
    have ha_val : ∀ r : Fin 2, a r 0 = 1 / Real.sqrt 2 := fun r ↦ by
      simp [a, canonicalSecondLayerWeight_apply]
    have hp0 : 0 ≤ predVec (ξ : ℝ) a (fun _ _ : Fin 1 ↦ toLp 2 ![1]) W₀ 0 := by
      rw [predVec_apply, scaledCnnOutput_def, cnnOutput_def, Fin.sum_univ_two, Fin.sum_univ_one,
        Fin.sum_univ_one, hin0, hin1, relu_of_nonneg zero_le_one,
        relu_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0), ha_val 0, ha_val 1]
      dsimp only [ξ]; positivity
    have hact0 : actInd (toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) (W₀ 0) = 1 :=
      actInd_of_nonneg (by linarith [hin0])
    have hv1 : (toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) 0 = 1 := rfl
    have hfg : 0 < fullGrad (ξ : ℝ) a (fun _ _ : Fin 1 ↦ toLp 2 ![1]) y W₀ 0 0 := by
      rw [fullGrad_def, PiLp.smul_apply, Fin.sum_univ_one, Fin.sum_univ_one, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, ha_val 0, hact0, show y 0 = -C by simp [y], sub_neg_eq_add, hv1]
      dsimp only [ξ, C]
      dsimp only [ξ] at hp0
      positivity
    have heps : 0 ≤ epsVec a (fun _ _ : Fin 1 ↦ toLp 2 ![1]) W₀ 0 0 := by
      rw [epsVec_def]
      dsimp only
      rw [Fin.sum_univ_one, Fin.sum_univ_one, PiLp.smul_apply, smul_eq_mul, epsHat_def,
        Fin.sum_univ_one, ha_val 0, hin0, relu_of_nonneg zero_le_one, hact0, hv1]
      positivity
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply, activeProb_one_client,
      smul_eq_mul] at h0
    dsimp only [ξ, η] at h0
    nlinarith [h0, hfg, heps]
  · change (1 - (ξ : ℝ) * activeProb (ξ : ℝ) 1 * η * (1 / 2) / 4) *
        mseLoss (ξ : ℝ) a X y (asyncDropTrajectory η a X y W₀ (extendMasks ![M₀, M₀]) δ 1) +
      asyncDropNeighborhood 2 1 1 1 1 (ξ : ℝ) η 2 (1 / 4) 1 (1 / 2) <
      ∫ M₁, mseLoss (ξ : ℝ) a X y (asyncDropTrajectory η a X y W₀ (extendMasks ![M₀, M₁]) δ 2)
        ∂(stepMaskMeasure 1 2 ξ)
    have hconst : (fun M₁ : Fin 1 → Fin 2 → ℝ ↦
        mseLoss (ξ : ℝ) a X y (asyncDropTrajectory η a X y W₀ (extendMasks ![M₀, M₁]) δ 2)) =
        fun _ ↦ mseLoss (ξ : ℝ) a X y W₀ := by
      funext M₁; rw [htraj_eq M₁ 2 le_rfl]
    rw [htraj_eq M₀ 1 (by decide), hconst, integral_const, smul_eq_mul, probReal_univ, one_mul,
      activeProb_one_client]
    have hM0_ge : C ^ 2 ≤ mseLoss (ξ : ℝ) a X y W₀ := by
      rw [mseLoss_eq_sum_sq, Fin.sum_univ_one, predVec_apply, scaledCnnOutput_def, cnnOutput_def,
        Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one, hX_eq]
      have hin0 : ⟪(toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)), W₀ 0⟫ = 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [W₀]
      have hin1 : ⟪(toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)), W₀ 1⟫ = -1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [W₀]
      have ha_val : ∀ r : Fin 2, a r 0 = 1 / Real.sqrt 2 := fun r ↦ by
        simp [a, canonicalSecondLayerWeight_apply]
      rw [hin0, hin1, relu_of_nonneg zero_le_one, relu_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0),
        ha_val 0, ha_val 1, show y 0 = -C by simp [y], sub_neg_eq_add]
      have hnn : 0 ≤ (ξ : ℝ) * (1 / Real.sqrt 2 * 1 + 1 / Real.sqrt 2 * 0) := by
        dsimp only [ξ]; positivity
      exact pow_le_pow_left₀ (by dsimp only [C]; positivity) (by linarith) 2
    have hN_le : asyncDropNeighborhood 2 1 1 1 1 (1 / 2 : ℝ) η 2 (1 / 4) 1 (1 / 2) ≤ 2000 := by
      have hnb := asyncDropNeighborhood_le_of_pos (m := 2) (n := 1) (d := 1) (E := 1)
        (S := 1) (ξ := (1 / 2 : ℝ)) (η := η) (κ := 2) (R := 1 / 4) (Brow := 1)
        (lam0 := 1 / 2) (by decide : 0 < 1) (by norm_num) (by norm_num)
        zero_le_one (by dsimp only [η]; norm_num) (by norm_num) (by norm_num)
        (by dsimp only [η]; norm_num)
      exact hnb.trans (by norm_num)
    set L₀ := mseLoss (ξ : ℝ) a X y W₀
    dsimp only [C] at hM0_ge
    dsimp only [η] at hN_le
    dsimp only [ξ, η]
    nlinarith [hM0_ge, hN_le]

end

end Papers.arxiv_2210_16105
