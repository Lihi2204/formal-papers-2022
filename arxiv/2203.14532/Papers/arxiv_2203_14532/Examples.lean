module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Hua, Qingqing Wu, Chong He, Shaodan
   Ma, Wen Chen, "Joint Active and Passive Beamforming Design for IRS-Aided
   Radar-Communication", arXiv:2203.14532 (v1), https://arxiv.org/abs/2203.14532. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14532.CaseIPenalty
public import Papers.arxiv_2203_14532.CaseIITheorem3Repair
public import Papers.arxiv_2203_14532.CaseIITheorems

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Joint Intended-Domain Non-Vacuity Witnesses and Sanity Checks

Constructs a non-degenerate multi-user, multi-target, multi-element ULA IRS-aided Radcom system
(`K = 2, L = 2, M = 2, Nt = 2, Nr = 2`, `G_t ≠ 0, G_r ≠ 0, h_{r,k} ≠ 0, β_l ≠ 0`, genuinely
indefinite `caseIIRadarLinMat`) via `IrsRadcomChannels.ofULA`, jointly inhabiting the main theorems
of Sections II–IV (`caseI_theorem1_joint_unique`, `caseII_theorem3_trace_relaxed_unique`,
`caseII_theorem2_reconstruction`, `caseII_theorem4_lift`, `algorithm2_iterate_monotone`, and
`alg1_inner_monotone_descent`) alongside positive and negative sanity checks.
-/

public section

namespace Papers.arxiv_2203_14532

open scoped ComplexConjugate ComplexOrder Matrix

/-! ### Non-Degenerate Two-User, Two-Target, Two-Element ULA Channel Setup -/

/-- Direct BS-to-user channels `[ (2, 0), (0, 2) ]` for `K = 2, Nt = 2`. -/
noncomputable def exDirect : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
  fun k ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = k then (2 : ℂ) else 0)

lemma exDirect_def :
    exDirect = fun k ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = k then (2 : ℂ) else 0) := by rfl

/-- IRS-to-user reflected channels `[ (1, 0), (0, 1) ]` for `K = 2, M = 2`. -/
noncomputable def exIrsUser : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
  fun k ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = k then (1 : ℂ) else 0)

lemma exIrsUser_def :
    exIrsUser = fun k ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = k then (1 : ℂ) else 0) := by rfl

/-- Nonzero IRS-to-BS receive interference channel `G_r = [[3, -3], [-3, 3]]`. -/
def exGr : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (3 : ℂ) else (-3 : ℂ)

lemma exGr_def :
    exGr = Matrix.of fun i j : Fin 2 ↦ if i = j then (3 : ℂ) else (-3 : ℂ) := by rfl

/-- Target reflection amplitudes `[6, 3]` for `L = 2`. -/
def exBeta : Fin 2 → ℂ := fun l : Fin 2 ↦ if l = 0 then (6 : ℂ) else (3 : ℂ)

lemma exBeta_def : exBeta = fun l : Fin 2 ↦ if l = 0 then (6 : ℂ) else (3 : ℂ) := by rfl

/-- Target arrival/departure angles `[0, π / 2]` for `L = 2`. -/
noncomputable def exTheta : Fin 2 → ℝ := fun l : Fin 2 ↦ if l = 0 then (0 : ℝ) else Real.pi / 2

lemma exTheta_def : exTheta = fun l : Fin 2 ↦ if l = 0 then (0 : ℝ) else Real.pi / 2 := by rfl

/-- Non-degenerate `K = 2, L = 2, M = 2, Nt = 2, Nr = 2` ULA IRS-aided Radcom channel built via
`IrsRadcomChannels.ofULA` with `d = λ / 2`, `σ² = 1`, `r_{k,th} = 1`, `r_{r,th} = 2`, and
`ϵ_{th} = 0`. -/
noncomputable def exUlaChannel : IrsRadcomChannels 2 2 2 2 2 :=
  IrsRadcomChannels.ofULA exDirect exIrsUser 1 exGr exBeta exTheta
    (1 / 2) 1 1 (fun _ ↦ 1) 2 0

lemma exUlaChannel_def :
    exUlaChannel = IrsRadcomChannels.ofULA exDirect exIrsUser 1 exGr exBeta exTheta
      (1 / 2) 1 1 (fun _ ↦ 1) 2 0 := by
  rfl

private lemma ex_noiseVar : exUlaChannel.noiseVar = 1 := by
  rw [exUlaChannel_def, IrsRadcomChannels.ofULA_noiseVar]

private lemma ex_commSinrMin (k : Fin 2) : exUlaChannel.commSinrMin k = 1 := by
  rw [exUlaChannel_def, IrsRadcomChannels.ofULA_commSinrMin]

private lemma ex_radarSinrMin : exUlaChannel.radarSinrMin = 2 := by
  rw [exUlaChannel_def, IrsRadcomChannels.ofULA_radarSinrMin]

/-- Unit-modulus IRS phase vector `v = (1, 1)`. -/
def exUnitPhase : Fin 2 → ℂ := fun _ ↦ 1

lemma exUnitPhase_def : exUnitPhase = fun _ ↦ (1 : ℂ) := by rfl

/-- Optimal zero-radar communication beamformers `[ (1/3, 0), (0, 1/3) ]`. -/
noncomputable def exOptWc : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
  fun k ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = k then (1 / 3 : ℂ) else 0)

lemma exOptWc_def :
    exOptWc = fun k ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = k then (1 / 3 : ℂ) else 0) := by rfl

/-- Optimal rank-one zero-radar SDR matrices `[ diag(1/9, 0), diag(0, 1/9) ]`. -/
noncomputable def exWOpt : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun k ↦ Matrix.diagonal fun i : Fin 2 ↦ if i = k then (1 / 9 : ℂ) else 0

lemma exWOpt_def :
    exWOpt = fun k ↦ Matrix.diagonal fun i : Fin 2 ↦ if i = k then (1 / 9 : ℂ) else 0 := by rfl

/-- Full-rank (rank-2) feasible SDR communication matrices `[ diag(1, 1/2), diag(1/2, 1) ]`. -/
noncomputable def exWInit : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun k ↦ Matrix.diagonal fun i : Fin 2 ↦ if i = k then (1 : ℂ) else 1 / 2

lemma exWInit_def :
    exWInit = fun k ↦ Matrix.diagonal fun i : Fin 2 ↦ if i = k then (1 : ℂ) else 1 / 2 := by rfl

/-- Nonzero PSD radar covariance `Z_init = diag(1/4, 1/4)`. -/
noncomputable def exZInit : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun _ : Fin 2 ↦ (1 / 4 : ℂ)

lemma exZInit_def : exZInit = Matrix.diagonal fun _ : Fin 2 ↦ (1 / 4 : ℂ) := by rfl

private lemma ex_steer_zero :
    ulaSteeringVec 2 (1 / 2) 1 0 = WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℂ)) := by
  refine PiLp.ext fun i ↦ ?_
  simp [ulaSteeringVec_apply]

private lemma ex_steer_pi_div_two :
    ulaSteeringVec 2 (1 / 2) 1 (Real.pi / 2) =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else -1) := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · simp [ulaSteeringVec_apply]
  · simp only [ulaSteeringVec_apply, Fin.reduceFinMk, Fin.isValue, Fin.val_one, Nat.cast_one,
      Real.sin_pi_div_two, one_ne_zero, ↓reduceIte]
    rw [show (2 * Real.pi * (1 / 2 : ℝ) * 1 * 1 / 1 : ℝ) = Real.pi by ring,
      mul_comm Complex.I _, Complex.exp_pi_mul_I]

private lemma ex_targetMatrix_eq :
    exUlaChannel.targetMatrix = Matrix.of fun i j : Fin 2 ↦ if i = j then (9 : ℂ) else 3 := by
  rw [exUlaChannel_def, IrsRadcomChannels.ofULA_targetMatrix, targetResponseMatrix_def]
  ext i j
  rw [Matrix.sum_apply, Fin.sum_univ_two]
  simp only [exBeta_def, exTheta_def, ↓reduceIte, one_ne_zero,
    ex_steer_zero, ex_steer_pi_div_two, Matrix.smul_apply, Matrix.vecMulVec_apply,
    WithLp.ofLp_toLp, Pi.star_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

private lemma ex_AA_eq :
    exUlaChannel.targetMatrixᴴ * exUlaChannel.targetMatrix =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (90 : ℂ) else 54 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Matrix.conjTranspose_apply, ex_targetMatrix_eq]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

private lemma ex_B_eq :
    irsInterferenceMatrix exUlaChannel exUnitPhase = exGr := by
  rw [irsInterferenceMatrix_def, exUlaChannel_def, IrsRadcomChannels.ofULA_irsBsRxChannel,
    IrsRadcomChannels.ofULA_bsIrsTxChannel,
    show irsMatrix exUnitPhase = (1 : Matrix (Fin 2) (Fin 2) ℂ) by
      ext i j; simp [irsMatrix_apply, exUnitPhase_def, Matrix.one_apply],
    Matrix.mul_one, Matrix.mul_one]

private lemma ex_Mrad_eq :
    caseIIRadarLinMat exUlaChannel exUnitPhase =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (54 : ℂ) else 90 := by
  rw [caseIIRadarLinMat_def, ex_AA_eq, ex_B_eq, exGr_def, exUlaChannel_def,
    IrsRadcomChannels.ofULA_radarSinrMin]
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, Complex.real_smul]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

private lemma ex_eff_any (v : Fin 2 → ℂ) (k i : Fin 2) :
    effUserChannel exUlaChannel v k i =
      if i = k then 2 + star (v k) else 0 := by
  rw [effUserChannel_apply, exUlaChannel_def, IrsRadcomChannels.ofULA_directUserChannel,
    IrsRadcomChannels.ofULA_bsIrsTxChannel, IrsRadcomChannels.ofULA_irsUserChannel]
  simp only [exDirect_def, exIrsUser_def, Matrix.one_apply]
  fin_cases k <;> fin_cases i <;> simp

private lemma ex_eff_unit (k : Fin 2) :
    effUserChannel exUlaChannel exUnitPhase k =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = k then (3 : ℂ) else 0) := by
  refine PiLp.ext fun i ↦ ?_
  rw [ex_eff_any]
  fin_cases k <;> fin_cases i <;> simp [exUnitPhase_def] <;> norm_num

private lemma ex_AA_simple :
    HasSimplePosEigenvalues (exUlaChannel.targetMatrixᴴ * exUlaChannel.targetMatrix)
      (Matrix.isHermitian_conjTranspose_mul_self exUlaChannel.targetMatrix) := by
  rw [hasSimplePosEigenvalues_iff]
  let hM := Matrix.isHermitian_conjTranspose_mul_self exUlaChannel.targetMatrix
  intro i j _ hij
  by_contra hne
  have h01 : hM.eigenvalues 0 = hM.eigenvalues 1 := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | exact hij | exact hij.symm
  have hcp : (exUlaChannel.targetMatrixᴴ * exUlaChannel.targetMatrix).charpoly =
      (Polynomial.X - Polynomial.C (144 : ℂ)) * (Polynomial.X - Polynomial.C (36 : ℂ)) := by
    rw [Matrix.charpoly, Matrix.det_fin_two, ex_AA_eq]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), Matrix.of_apply,
      ↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one, map_ofNat]
    ring
  have hroots : Multiset.map (RCLike.ofReal ∘ hM.eigenvalues) Finset.univ.val =
      {(144 : ℂ), 36} := by
    rw [← hM.roots_charpoly_eq_eigenvalues, hcp, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  rw [show (Finset.univ : Finset (Fin 2)).val = {0, 1} by decide, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.map_singleton, Function.comp_apply, Function.comp_apply,
    h01] at hroots
  have hnd : Multiset.Nodup ({(144 : ℂ), 36} : Multiset ℂ) := by simp [Multiset.insert_eq_cons]
  rw [← hroots, Multiset.nodup_cons] at hnd
  exact hnd.1 (Multiset.mem_singleton_self _)

private lemma ex_Mrad_simple :
    HasSimplePosEigenvalues (caseIIRadarLinMat exUlaChannel exUnitPhase)
      (caseIIRadarLinMat_isHermitian exUlaChannel exUnitPhase) := by
  rw [hasSimplePosEigenvalues_iff]
  let hM := caseIIRadarLinMat_isHermitian exUlaChannel exUnitPhase
  intro i j _ hij
  by_contra hne
  have h01 : hM.eigenvalues 0 = hM.eigenvalues 1 := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | exact hij | exact hij.symm
  have hcp : (caseIIRadarLinMat exUlaChannel exUnitPhase).charpoly =
      (Polynomial.X - Polynomial.C (144 : ℂ)) * (Polynomial.X - Polynomial.C (-36 : ℂ)) := by
    rw [Matrix.charpoly, Matrix.det_fin_two, ex_Mrad_eq]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), Matrix.of_apply,
      ↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one, map_neg, map_ofNat]
    ring
  have hroots : Multiset.map (RCLike.ofReal ∘ hM.eigenvalues) Finset.univ.val =
      {(144 : ℂ), -36} := by
    rw [← hM.roots_charpoly_eq_eigenvalues, hcp, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  rw [show (Finset.univ : Finset (Fin 2)).val = {0, 1} by decide, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.map_singleton, Function.comp_apply, Function.comp_apply,
    h01] at hroots
  have hnd : Multiset.Nodup ({(144 : ℂ), -36} : Multiset ℂ) := by
    simp [Multiset.insert_eq_cons]; norm_num
  rw [← hroots, Multiset.nodup_cons] at hnd
  exact hnd.1 (Multiset.mem_singleton_self _)

private lemma ex_nonOrthogonal_AA :
    NonOrthogonalToPosEigenvectors exUlaChannel exUnitPhase := by
  rw [nonOrthogonalToPosEigenvectors_iff]
  intro k e he ⟨π, _, hAe⟩
  have hAe0 : (90 : ℂ) * e 0 + 54 * e 1 = (π : ℂ) * e 0 := by
    simpa [ex_AA_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hAe 0
  have hAe1 : (54 : ℂ) * e 0 + 90 * e 1 = (π : ℂ) * e 1 := by
    simpa [ex_AA_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hAe 1
  rw [ex_eff_unit, PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases k
  · intro h30
    have he0 : e 0 = 0 := by
      have h' : (3 : ℂ) * e 0 = 0 := by simpa [RCLike.inner_apply] using h30
      simpa using h'
    rw [he0, mul_zero, mul_zero, zero_add] at hAe0
    have he1 : e 1 = 0 := by simpa using hAe0
    exact he (PiLp.ext fun i ↦ by fin_cases i <;> simp [he0, he1])
  · intro h31
    have he1 : e 1 = 0 := by
      have h' : (3 : ℂ) * e 1 = 0 := by simpa [RCLike.inner_apply] using h31
      simpa using h'
    rw [he1, mul_zero, mul_zero, add_zero] at hAe1
    have he0 : e 0 = 0 := by simpa using hAe1
    exact he (PiLp.ext fun i ↦ by fin_cases i <;> simp [he0, he1])

private lemma ex_nonOrthogonal_Mrad :
    NonOrthogonalToPosEigenvectorsHerm exUlaChannel exUnitPhase
      (caseIIRadarLinMat exUlaChannel exUnitPhase) := by
  rw [nonOrthogonalToPosEigenvectorsHerm_iff]
  intro k e he ⟨π, _, hMe⟩
  have hMe0 : (54 : ℂ) * e 0 + 90 * e 1 = (π : ℂ) * e 0 := by
    simpa [ex_Mrad_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hMe 0
  have hMe1 : (90 : ℂ) * e 0 + 54 * e 1 = (π : ℂ) * e 1 := by
    simpa [ex_Mrad_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hMe 1
  rw [ex_eff_unit, PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases k
  · intro h30
    have he0 : e 0 = 0 := by
      have h' : (3 : ℂ) * e 0 = 0 := by simpa [RCLike.inner_apply] using h30
      simpa using h'
    rw [he0, mul_zero, mul_zero, zero_add] at hMe0
    have he1 : e 1 = 0 := by simpa using hMe0
    exact he (PiLp.ext fun i ↦ by fin_cases i <;> simp [he0, he1])
  · intro h31
    have he1 : e 1 = 0 := by
      have h' : (3 : ℂ) * e 1 = 0 := by simpa [RCLike.inner_apply] using h31
      simpa using h'
    rw [he1, mul_zero, mul_zero, add_zero] at hMe1
    have he0 : e 0 = 0 := by simpa using hMe1
    exact he (PiLp.ext fun i ↦ by fin_cases i <;> simp [he0, he1])

private lemma ex_commSinr_lower_bound {v' : Fin 2 → ℂ} (hv' : isUnitModulus v')
    {wc' : Fin 2 → EuclideanSpace ℂ (Fin 2)} {wr' : Fin 2 → EuclideanSpace ℂ (Fin 2)}
    (hcomm : ∀ k : Fin 2, exUlaChannel.commSinrMin k ≤ commSinr exUlaChannel v' wc' wr' k) :
    2 / 9 ≤ totalTxPower wc' wr' := by
  have hk_bd (k : Fin 2) : 1 / 9 ≤ ‖wc' k‖ ^ 2 := by
    have hk := hcomm k
    rw [commSinr_def, ex_commSinrMin, ex_noiseVar] at hk
    have hden : 0 < (∑ i ∈ Finset.univ.erase k, ‖inner ℂ (effUserChannel exUlaChannel v' k)
        (wc' i)‖ ^ 2) + (∑ j : Fin 2, ‖inner ℂ (effUserChannel exUlaChannel v' k)
        (wr' j)‖ ^ 2) + 1 := by positivity
    have h1 : 1 ≤ ‖inner ℂ (effUserChannel exUlaChannel v' k) (wc' k)‖ ^ 2 := by
      have hm := (le_div_iff₀ hden).mp hk
      have hsub : 0 ≤ (∑ i ∈ Finset.univ.erase k, ‖inner ℂ (effUserChannel exUlaChannel v' k)
          (wc' i)‖ ^ 2) + ∑ j : Fin 2, ‖inner ℂ (effUserChannel exUlaChannel v' k)
          (wr' j)‖ ^ 2 := by positivity
      linarith
    have hnorm_h : ‖effUserChannel exUlaChannel v' k‖ ≤ 3 := by
      have h2 : ‖effUserChannel exUlaChannel v' k‖ ^ 2 = ‖2 + star (v' k)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ex_eff_any, ex_eff_any]
        fin_cases k <;> simp
      have hn : ‖2 + star (v' k)‖ ≤ 3 := by
        calc ‖(2 : ℂ) + star (v' k)‖ ≤ ‖(2 : ℂ)‖ + ‖star (v' k)‖ := norm_add_le _ _
          _ = 2 + ‖v' k‖ := by simp
          _ = 3 := by rw [isUnitModulus_iff.mp hv' k]; norm_num
      have hsq : ‖effUserChannel exUlaChannel v' k‖ ^ 2 ≤ 3 ^ 2 := by
        rw [h2]; exact sq_le_sq' (by linarith [norm_nonneg (2 + star (v' k))]) hn
      nlinarith [norm_nonneg (effUserChannel exUlaChannel v' k)]
    have hcs : ‖inner ℂ (effUserChannel exUlaChannel v' k) (wc' k)‖ ≤ 3 * ‖wc' k‖ :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm_h (norm_nonneg _))
    have hcs_sq : ‖inner ℂ (effUserChannel exUlaChannel v' k) (wc' k)‖ ^ 2 ≤ 9 * ‖wc' k‖ ^ 2 := by
      calc ‖inner ℂ (effUserChannel exUlaChannel v' k) (wc' k)‖ ^ 2
          ≤ (3 * ‖wc' k‖) ^ 2 := sq_le_sq' (by linarith [norm_nonneg (inner ℂ
            (effUserChannel exUlaChannel v' k) (wc' k))]) hcs
        _ = 9 * ‖wc' k‖ ^ 2 := by ring
    linarith
  rw [totalTxPower_def, Fin.sum_univ_two]
  have hwr_nn : 0 ≤ ∑ i : Fin 2, ‖wr' i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [hk_bd 0, hk_bd 1]

private lemma ex_optWc_txCov :
    txCovariance exOptWc 0 = ((1 / 9 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  rw [txCovariance_def, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [exOptWc_def, outerVec_apply, Matrix.smul_apply] <;> norm_num

private lemma ex_optWc_power : totalTxPower exOptWc 0 = 2 / 9 := by
  rw [totalTxPower_eq_trace_txCovariance, ex_optWc_txCov, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin]
  norm_num

private lemma ex_optWc_comm (k : Fin 2) :
    exUlaChannel.commSinrMin k ≤ commSinr exUlaChannel exUnitPhase exOptWc 0 k := by
  rw [commSinr_def, ex_commSinrMin, ex_noiseVar, ex_eff_unit]
  fin_cases k <;>
    simp [Finset.sum_erase_eq_sub, exOptWc_def, PiLp.inner_apply, RCLike.inner_apply]

private lemma ex_radar_trace_lin_of_smul {c : ℝ} (hc : 1 / 27 ≤ c)
    {R : Matrix (Fin 2) (Fin 2) ℂ}
    (hR : R = (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    exUlaChannel.radarSinrMin * ((irsInterferenceMatrix exUlaChannel exUnitPhase * R *
        (irsInterferenceMatrix exUlaChannel exUnitPhase)ᴴ).trace.re +
        exUlaChannel.noiseVar * (2 : ℝ)) ≤
      (exUlaChannel.targetMatrix * R * exUlaChannel.targetMatrixᴴ).trace.re := by
  rw [hR, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have htrAA : (exUlaChannel.targetMatrix * exUlaChannel.targetMatrixᴴ).trace.re = 180 := by
    rw [Matrix.trace_mul_comm, ex_AA_eq]
    simp [Matrix.trace]
    norm_num
  have htrBB : (irsInterferenceMatrix exUlaChannel exUnitPhase *
      (irsInterferenceMatrix exUlaChannel exUnitPhase)ᴴ).trace.re = 36 := by
    rw [ex_B_eq, exGr_def]
    simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    norm_num
  rw [htrAA, htrBB, exUlaChannel_def, IrsRadcomChannels.ofULA_radarSinrMin,
    IrsRadcomChannels.ofULA_noiseVar]
  linarith

/-! ### Non-Degeneracy and Joint Intended-Domain Theorem Witnesses -/

/-- The ULA channel `exUlaChannel` is well-posed, has strictly nonzero physical channel matrices
(`B ≠ 0`, `G_t ≠ 0`, `G_r ≠ 0`, `h_{r,k} ≠ 0`, `A ≠ 0`), and produces a genuinely indefinite
effective trace-linearized radar matrix `caseIIRadarLinMat` (`¬ M_rad.PosSemidef`). -/
theorem exUlaChannel_isWellPosed_and_nondegenerate :
    exUlaChannel.IsWellPosed ∧
      exUlaChannel.bsIrsTxChannel ≠ 0 ∧
      exUlaChannel.irsBsRxChannel ≠ 0 ∧
      (∀ k : Fin 2, exUlaChannel.irsUserChannel k ≠ 0) ∧
      (∀ k : Fin 2, exUlaChannel.directUserChannel k ≠ 0) ∧
      exUlaChannel.targetMatrix ≠ 0 ∧
      irsInterferenceMatrix exUlaChannel exUnitPhase ≠ 0 ∧
      ¬ (caseIIRadarLinMat exUlaChannel exUnitPhase).PosSemidef := by
  have hwp : exUlaChannel.IsWellPosed := by
    rw [IrsRadcomChannels.isWellPosed_iff, exUlaChannel_def]
    simp only [IrsRadcomChannels.ofULA_noiseVar, IrsRadcomChannels.ofULA_commSinrMin,
      IrsRadcomChannels.ofULA_radarSinrMin, IrsRadcomChannels.ofULA_crossCorrBound]
    norm_num
  refine ⟨hwp, ?_, ?_, fun k ↦ ?_, fun k ↦ ?_, ?_, ?_, ?_⟩
  · intro h0
    have h := congrFun (congrFun h0 0) 0
    rw [exUlaChannel_def, IrsRadcomChannels.ofULA_bsIrsTxChannel] at h
    simp at h
  · intro h0
    have h := congrFun (congrFun h0 0) 0
    rw [exUlaChannel_def, IrsRadcomChannels.ofULA_irsBsRxChannel, exGr_def] at h
    simp at h
  · intro h0
    have h := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u k) h0
    rw [exUlaChannel_def, IrsRadcomChannels.ofULA_irsUserChannel, exIrsUser_def] at h
    simp at h
  · intro h0
    have h := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u k) h0
    rw [exUlaChannel_def, IrsRadcomChannels.ofULA_directUserChannel, exDirect_def] at h
    simp at h
  · intro h0
    have h := congrFun (congrFun h0 0) 0
    rw [ex_targetMatrix_eq] at h
    simp at h
  · intro h0
    have h := congrFun (congrFun h0 0) 0
    rw [ex_B_eq, exGr_def] at h
    simp at h
  · intro hpsd
    let x : Fin 2 → ℂ := fun i ↦ if i = 0 then (1 : ℂ) else -1
    have hx := hpsd.re_dotProduct_nonneg x
    rw [ex_Mrad_eq] at hx
    simp [x, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hx
    norm_num at hx

/-- Joint non-vacuity witness for `caseI_theorem1_joint_existence` and
`caseI_theorem1_joint_unique` on `exUlaChannel` (`K = 2, L = 2, M = 2, Nt = 2, Nr = 2`). -/
theorem exCaseI_theorem1_joint_witness :
    exUlaChannel.IsWellPosed ∧
      HasSimplePosEigenvalues (exUlaChannel.targetMatrixᴴ * exUlaChannel.targetMatrix)
        (Matrix.isHermitian_conjTranspose_mul_self exUlaChannel.targetMatrix) ∧
      NonOrthogonalToPosEigenvectors exUlaChannel exUnitPhase ∧
      (1 ≤ ∑ k : Fin 2, exUlaChannel.commSinrMin k / (1 + exUlaChannel.commSinrMin k)) ∧
      IsCaseIFeasible exUlaChannel exUnitPhase exOptWc 0 ∧
      (∀ v' wc' wr', IsCaseIFeasible exUlaChannel v' wc' wr' →
        totalTxPower exOptWc 0 ≤ totalTxPower wc' wr') ∧
      (∀ i : Fin 2, (0 : Fin 2 → EuclideanSpace ℂ (Fin 2)) i = 0) := by
  have hv : isUnitModulus exUnitPhase := isUnitModulus_iff.mpr fun _ ↦ by simp [exUnitPhase_def]
  have hrad : exUlaChannel.radarSinrMin * exUlaChannel.noiseVar ≤
      (exUlaChannel.targetMatrix * txCovariance exOptWc 0 *
        exUlaChannel.targetMatrixᴴ).trace.re := by
    rw [ex_optWc_txCov, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul, Complex.re_ofReal_mul]
    have htrAA : (exUlaChannel.targetMatrix * exUlaChannel.targetMatrixᴴ).trace.re = 180 := by
      rw [Matrix.trace_mul_comm, ex_AA_eq]
      simp [Matrix.trace]
      norm_num
    rw [htrAA, exUlaChannel_def, IrsRadcomChannels.ofULA_radarSinrMin,
      IrsRadcomChannels.ofULA_noiseVar]
    norm_num
  have hfeas : IsCaseIFeasible exUlaChannel exUnitPhase exOptWc 0 :=
    isCaseIFeasible_iff.mpr ⟨hv, ex_optWc_comm, hrad⟩
  have hopt : ∀ v' wc' wr', IsCaseIFeasible exUlaChannel v' wc' wr' →
      totalTxPower exOptWc 0 ≤ totalTxPower wc' wr' := fun v' wc' wr' h' ↦ by
    rcases isCaseIFeasible_iff.mp h' with ⟨hv', hcomm', _⟩
    rw [ex_optWc_power]
    exact ex_commSinr_lower_bound hv' hcomm'
  have hwp := exUlaChannel_isWellPosed_and_nondegenerate.1
  have hsum : 1 ≤ ∑ k : Fin 2, exUlaChannel.commSinrMin k / (1 + exUlaChannel.commSinrMin k) := by
    rw [exUlaChannel_def, IrsRadcomChannels.ofULA_commSinrMin, Fin.sum_univ_two]
    norm_num
  have huniq := caseI_theorem1_joint_unique exUlaChannel hwp ex_AA_simple ex_nonOrthogonal_AA
    hsum ⟨hfeas, hopt⟩
  exact ⟨hwp, ex_AA_simple, ex_nonOrthogonal_AA, hsum, hfeas, hopt, huniq⟩

/-- Joint non-vacuity witness for `caseII_theorem3_trace_relaxed_existence` and
`caseII_theorem3_trace_relaxed_unique` on `exUlaChannel` (`K = 2, L = 2, M = 2, Nt = 2, Nr = 2`),
with nonzero IRS interference `B ≠ 0` and indefinite Hermitian `caseIIRadarLinMat`. -/
theorem exCaseII_theorem3_trace_relaxed_witness :
    exUlaChannel.IsWellPosed ∧
      HasSimplePosEigenvalues (caseIIRadarLinMat exUlaChannel exUnitPhase)
        (caseIIRadarLinMat_isHermitian exUlaChannel exUnitPhase) ∧
      NonOrthogonalToPosEigenvectorsHerm exUlaChannel exUnitPhase
        (caseIIRadarLinMat exUlaChannel exUnitPhase) ∧
      (1 ≤ ∑ k : Fin 2, exUlaChannel.commSinrMin k / (1 + exUlaChannel.commSinrMin k)) ∧
      IsCaseIITraceLinNoCrossCorrFeasible exUlaChannel exUnitPhase exOptWc 0 ∧
      (∀ wc' wr', IsCaseIITraceLinNoCrossCorrFeasible exUlaChannel exUnitPhase wc' wr' →
        totalTxPower exOptWc 0 ≤ totalTxPower wc' wr') ∧
      (∀ i : Fin 2, (0 : Fin 2 → EuclideanSpace ℂ (Fin 2)) i = 0) := by
  have hv : isUnitModulus exUnitPhase := isUnitModulus_iff.mpr fun _ ↦ by simp [exUnitPhase_def]
  have hrad : exUlaChannel.radarSinrMin * ((irsInterferenceMatrix exUlaChannel exUnitPhase *
        txCovariance exOptWc 0 * (irsInterferenceMatrix exUlaChannel exUnitPhase)ᴴ).trace.re +
        exUlaChannel.noiseVar * (2 : ℝ)) ≤
      (exUlaChannel.targetMatrix * txCovariance exOptWc 0 *
        exUlaChannel.targetMatrixᴴ).trace.re :=
    ex_radar_trace_lin_of_smul (by norm_num) ex_optWc_txCov
  have hfeas : IsCaseIITraceLinNoCrossCorrFeasible exUlaChannel exUnitPhase exOptWc 0 :=
    isCaseIITraceLinNoCrossCorrFeasible_iff.mpr ⟨hv, ex_optWc_comm, hrad⟩
  have hopt : ∀ wc' wr', IsCaseIITraceLinNoCrossCorrFeasible exUlaChannel exUnitPhase wc' wr' →
      totalTxPower exOptWc 0 ≤ totalTxPower wc' wr' := fun wc' wr' h' ↦ by
    rcases isCaseIITraceLinNoCrossCorrFeasible_iff.mp h' with ⟨hv', hcomm', _⟩
    rw [ex_optWc_power]
    exact ex_commSinr_lower_bound hv' hcomm'
  have hwp := exUlaChannel_isWellPosed_and_nondegenerate.1
  have hsum : 1 ≤ ∑ k : Fin 2, exUlaChannel.commSinrMin k / (1 + exUlaChannel.commSinrMin k) := by
    rw [exUlaChannel_def, IrsRadcomChannels.ofULA_commSinrMin, Fin.sum_univ_two]
    norm_num
  have huniq := caseII_theorem3_trace_relaxed_unique exUlaChannel hwp ex_Mrad_simple
    ex_nonOrthogonal_Mrad hsum ⟨hfeas, hopt⟩
  exact ⟨hwp, ex_Mrad_simple, ex_nonOrthogonal_Mrad, hsum, hfeas, hopt, huniq⟩

private lemma exInit_sdrCov_eq :
    sdrCovariance exWInit exZInit = ((7 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  rw [sdrCovariance_def, Matrix.add_apply, Matrix.sum_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [exWInit_def, exZInit_def, Matrix.smul_apply] <;>
    norm_num

private lemma exInit_trace_relaxed_feasible :
    IsCaseIISDRTraceRelaxedFeasible exUlaChannel exUnitPhase exWInit exZInit := by
  rw [isCaseIISDRTraceRelaxedFeasible_iff]
  have hW : ∀ k : Fin 2, (exWInit k).PosSemidef := fun k ↦ by
    rw [exWInit_def]
    exact Matrix.PosSemidef.diagonal fun i ↦
      RCLike.nonneg_iff.mpr ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩
  have hZ : exZInit.PosSemidef := by
    rw [exZInit_def]
    exact Matrix.PosSemidef.diagonal fun _ ↦ RCLike.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
  have hv : isSubUnitModulus exUnitPhase :=
    (isUnitModulus_iff.mpr fun _ ↦ by simp [exUnitPhase_def]).isSubUnitModulus
  have hcomm (k : Fin 2) : (star (effUserChannel exUlaChannel exUnitPhase k).ofLp ⬝ᵥ
        sdrCovariance exWInit exZInit *ᵥ (effUserChannel exUlaChannel exUnitPhase k).ofLp).re +
        exUlaChannel.noiseVar ≤ (1 / exUlaChannel.commSinrMin k + 1) *
      (star (effUserChannel exUlaChannel exUnitPhase k).ofLp ⬝ᵥ exWInit k *ᵥ
        (effUserChannel exUlaChannel exUnitPhase k).ofLp).re := by
    rw [exInit_sdrCov_eq, ex_noiseVar, ex_commSinrMin, ex_eff_unit]
    fin_cases k <;>
      · simp [exWInit_def, dotProduct, Matrix.mulVec, Complex.mul_re]
        norm_num
  have hrad : exUlaChannel.radarSinrMin * ((irsInterferenceMatrix exUlaChannel exUnitPhase *
        sdrCovariance exWInit exZInit *
          (irsInterferenceMatrix exUlaChannel exUnitPhase)ᴴ).trace.re +
        exUlaChannel.noiseVar * (2 : ℝ)) ≤
      (exUlaChannel.targetMatrix * sdrCovariance exWInit exZInit *
        exUlaChannel.targetMatrixᴴ).trace.re :=
    ex_radar_trace_lin_of_smul (by norm_num) exInit_sdrCov_eq
  have hcc : crossCorrPenalty exUlaChannel (sdrCovariance exWInit exZInit) ≤
      exUlaChannel.crossCorrBound := by
    rw [exInit_sdrCov_eq, crossCorrPenalty_def, exUlaChannel_def,
      IrsRadcomChannels.ofULA_crossCorrBound, IrsRadcomChannels.ofULA_targetSteer]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, lt_self_iff_false, ↓reduceIte,
      zero_lt_one, not_lt_of_gt, add_zero, zero_add, one_ne_zero, exTheta_def, ex_steer_zero,
      ex_steer_pi_div_two]
    simp [dotProduct, Matrix.mulVec]
  exact ⟨hW, hZ, hv, hcomm, hrad, hcc⟩

/-- Joint witness for `caseII_theorem2_reconstruction` on `exUlaChannel` starting from genuine
full-rank (rank-2) communication matrices `exWInit` and nonzero radar covariance `exZInit ≠ 0`. -/
theorem exCaseII_theorem2_rankTwo_reconstruction :
    (∀ k : Fin 2, (exWInit k).rank = 2) ∧
      exZInit ≠ 0 ∧
      IsCaseIISDRFeasible exUlaChannel exUnitPhase exWInit exZInit ∧
      IsCaseIISDRFeasible exUlaChannel exUnitPhase
        (reconstructedCommMat exUlaChannel exUnitPhase exWInit)
        (reconstructedRadarMat exUlaChannel exUnitPhase exWInit exZInit) ∧
      (∀ k : Fin 2, (reconstructedCommMat exUlaChannel exUnitPhase exWInit k).rank = 1) ∧
      (∃ wc wr, IsCaseIIFeasible exUlaChannel exUnitPhase wc wr ∧
        totalTxPower wc wr = caseIISDRObjective exWInit exZInit) := by
  have hwp := exUlaChannel_isWellPosed_and_nondegenerate.1
  have hv : isUnitModulus exUnitPhase := isUnitModulus_iff.mpr fun _ ↦ by simp [exUnitPhase_def]
  have hsdr := exInit_trace_relaxed_feasible.isCaseIISDRFeasible hv hwp (by norm_num)
  obtain ⟨hrec, hr1, _, wc, wr, hII, hpow⟩ := caseII_theorem2_reconstruction exUlaChannel hwp hsdr
  have hrank2 (k : Fin 2) : (exWInit k).rank = 2 := by
    have hpd : (exWInit k).PosDef := by
      rw [exWInit_def]
      exact Matrix.PosDef.diagonal fun i ↦ by split_ifs <;> norm_num
    simpa using Matrix.rank_of_isUnit _ hpd.isUnit
  have hZne : exZInit ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrFun h0 0) 0
    rw [exZInit_def] at h
    simp at h
  exact ⟨hrank2, hZne, hsdr, hrec, hr1, wc, wr, hII, hpow⟩

/-- Joint witness for `caseII_theorem4_lift` and `caseII_theorem4_equivalence` with nonzero
radar covariance `exZInit ≠ 0` and non-degenerate weights `α = ![1/3, 2/3]`. -/
theorem exCaseII_theorem4_lift_witness :
    let α : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 / 3 else 2 / 3
    let What := fun k : Fin 2 ↦ exWInit k + α k • exZInit
    IsCaseIISDRNoRadarFeasible exUlaChannel exUnitPhase What ∧
      sdrCovariance What 0 = sdrCovariance exWInit exZInit ∧
      caseIISDRObjective What 0 = caseIISDRObjective exWInit exZInit := by
  have hwp := exUlaChannel_isWellPosed_and_nondegenerate.1
  have hv : isUnitModulus exUnitPhase := isUnitModulus_iff.mpr fun _ ↦ by simp [exUnitPhase_def]
  have hsdr := exInit_trace_relaxed_feasible.isCaseIISDRFeasible hv hwp (by norm_num)
  exact caseII_theorem4_lift exUlaChannel hwp hsdr
    (fun k ↦ if k = 0 then 1 / 3 else 2 / 3)
    (fun k ↦ by split_ifs <;> norm_num) (by rw [Fin.sum_univ_two]; norm_num)

private lemma exWOpt_isP31Feasible :
    IsP31Feasible exUlaChannel exUnitPhase exWOpt 0 := by
  rw [isP31Feasible_iff]
  have hW : ∀ k : Fin 2, (exWOpt k).PosSemidef := fun k ↦ by
    rw [exWOpt_def]
    exact Matrix.PosSemidef.diagonal fun i ↦
      RCLike.nonneg_iff.mpr ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩
  have hcov : sdrCovariance exWOpt 0 = ((1 / 9 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    rw [sdrCovariance_def, Matrix.add_apply, Matrix.sum_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [exWOpt_def, Matrix.smul_apply]
  have hcomm (k : Fin 2) : (star (effUserChannel exUlaChannel exUnitPhase k).ofLp ⬝ᵥ
        sdrCovariance exWOpt 0 *ᵥ (effUserChannel exUlaChannel exUnitPhase k).ofLp).re +
        exUlaChannel.noiseVar ≤ (1 / exUlaChannel.commSinrMin k + 1) *
      (star (effUserChannel exUlaChannel exUnitPhase k).ofLp ⬝ᵥ exWOpt k *ᵥ
        (effUserChannel exUlaChannel exUnitPhase k).ofLp).re := by
    rw [hcov, ex_noiseVar, ex_commSinrMin, ex_eff_unit]
    fin_cases k <;>
      · simp [exWOpt_def, dotProduct, Matrix.mulVec, Complex.mul_re]
        norm_num
  have hcc : crossCorrPenalty exUlaChannel (sdrCovariance exWOpt 0) ≤
      exUlaChannel.crossCorrBound := by
    rw [hcov, crossCorrPenalty_def, exUlaChannel_def, IrsRadcomChannels.ofULA_crossCorrBound,
      IrsRadcomChannels.ofULA_targetSteer]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, lt_self_iff_false, ↓reduceIte,
      zero_lt_one, not_lt_of_gt, add_zero, zero_add, one_ne_zero, exTheta_def, ex_steer_zero,
      ex_steer_pi_div_two]
    simp [dotProduct, Matrix.mulVec]
  have hrad : exUlaChannel.radarSinrMin * ((irsInterferenceMatrix exUlaChannel exUnitPhase *
        sdrCovariance exWOpt 0 * (irsInterferenceMatrix exUlaChannel exUnitPhase)ᴴ).trace.re +
        exUlaChannel.noiseVar * (2 : ℝ)) ≤
      (exUlaChannel.targetMatrix * sdrCovariance exWOpt 0 *
        exUlaChannel.targetMatrixᴴ).trace.re :=
    ex_radar_trace_lin_of_smul (by norm_num) hcov
  exact ⟨hW, Matrix.PosSemidef.zero, hcomm, hcc, hrad⟩

private lemma exWOpt_p31_optimal (W' : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (Z' : Matrix (Fin 2) (Fin 2) ℂ) (h' : IsP31Feasible exUlaChannel exUnitPhase W' Z') :
    caseIISDRObjective exWOpt 0 ≤ caseIISDRObjective W' Z' := by
  rcases isP31Feasible_iff.mp h' with ⟨hW', hZ', hcomm', _, _⟩
  have hobj_opt : caseIISDRObjective exWOpt 0 = 2 / 9 := by
    rw [caseIISDRObjective_def, exWOpt_def]
    simp [Matrix.trace]
    norm_num
  have hk_lb (k : Fin 2) : 1 / 9 ≤ (W' k k k).re := by
    have hk := hcomm' k
    rw [ex_noiseVar, ex_commSinrMin, ex_eff_unit] at hk
    have hcov_re (A : Matrix (Fin 2) (Fin 2) ℂ) :
        (star (WithLp.toLp 2 fun i : Fin 2 ↦ if i = k then (3 : ℂ) else 0).ofLp ⬝ᵥ
          A *ᵥ (WithLp.toLp 2 fun i : Fin 2 ↦ if i = k then (3 : ℂ) else 0).ofLp).re =
        9 * (A k k).re := by
      fin_cases k <;>
        · simp [Matrix.mulVec, dotProduct, Complex.mul_re]
          ring
    rw [hcov_re, hcov_re, sdrCovariance_def, Matrix.add_apply, Matrix.sum_apply, Fin.sum_univ_two,
      Complex.add_re, Complex.add_re] at hk
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · have h10 : 0 ≤ (W' 1 0 0).re := (RCLike.nonneg_iff.mp ((hW' 1).diag_nonneg (i := 0))).1
      have hZ0 : 0 ≤ (Z' 0 0).re := (RCLike.nonneg_iff.mp (hZ'.diag_nonneg (i := 0))).1
      linarith
    · have h01 : 0 ≤ (W' 0 1 1).re := (RCLike.nonneg_iff.mp ((hW' 0).diag_nonneg (i := 1))).1
      have hZ1 : 0 ≤ (Z' 1 1).re := (RCLike.nonneg_iff.mp (hZ'.diag_nonneg (i := 1))).1
      linarith
  have h01 : 0 ≤ (W' 0 1 1).re := (RCLike.nonneg_iff.mp ((hW' 0).diag_nonneg (i := 1))).1
  have h10 : 0 ≤ (W' 1 0 0).re := (RCLike.nonneg_iff.mp ((hW' 1).diag_nonneg (i := 0))).1
  have hZ0 : 0 ≤ (Z' 0 0).re := (RCLike.nonneg_iff.mp (hZ'.diag_nonneg (i := 0))).1
  have hZ1 : 0 ≤ (Z' 1 1).re := (RCLike.nonneg_iff.mp (hZ'.diag_nonneg (i := 1))).1
  rw [hobj_opt, caseIISDRObjective_def, Fin.sum_univ_two]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Complex.add_re]
  linarith [hk_lb 0, hk_lb 1]

/-- Joint witness for `algorithm2_iterate_monotone` on `exUlaChannel` exhibiting strict descent from
`caseIISDRObjective exWInit exZInit = 7 / 2` to `caseIISDRObjective exWOpt 0 = 2 / 9`. -/
theorem exCaseII_alg2_strict_descent_witness :
    let v : ℕ → Fin 2 → ℂ := fun _ ↦ exUnitPhase
    let W : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ if t = 0 then exWInit else exWOpt
    let Z : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ if t = 0 then exZInit else 0
    (∀ t : ℕ, IsCaseIISDRTraceRelaxedFeasible exUlaChannel (v t) (W t) (Z t)) ∧
      (∀ t : ℕ, 0 ≤ caseIISDRObjective (W t) (Z t)) ∧
      Antitone (fun t : ℕ ↦ caseIISDRObjective (W t) (Z t)) ∧
      caseIISDRObjective (W 1) (Z 1) < caseIISDRObjective (W 0) (Z 0) := by
  intro v W Z
  have hcomm : ∀ k : Fin 2, 0 < exUlaChannel.commSinrMin k :=
    (IrsRadcomChannels.isWellPosed_iff.mp exUlaChannel_isWellPosed_and_nondegenerate.1).2.1
  have hsub : isSubUnitModulus exUnitPhase :=
    (isUnitModulus_iff.mpr fun _ ↦ by simp [exUnitPhase_def]).isSubUnitModulus
  have hm := algorithm2_iterate_monotone hcomm v W Z exInit_trace_relaxed_feasible
    (fun _ ↦ exWOpt_isP31Feasible) (fun _ ↦ exWOpt_p31_optimal)
    (fun _ ↦ ⟨0, 0, isP43Feasible_self_of_isP31Feasible exWOpt_isP31Feasible hsub⟩)
  have h0_val : caseIISDRObjective (W 0) (Z 0) = 7 / 2 := by
    simp [W, Z, caseIISDRObjective_def, exWInit_def, exZInit_def, Matrix.trace]
    norm_num
  have h1_val : caseIISDRObjective (W 1) (Z 1) = 2 / 9 := by
    simp [W, Z, caseIISDRObjective_def, exWOpt_def, Matrix.trace]
    norm_num
  exact ⟨hm.1, hm.2.1, hm.2.2, by linarith⟩

/-- Joint witness for `alg1_inner_monotone_descent` on `exUlaChannel` (`K = 2, L = 2, M = 2,
Nt = 2, Nr = 2`), establishing inner-layer feasibility preservation and strict descent when starting
from zero beamformers `wc = 0`. -/
theorem exCaseI_alg1_inner_descent_witness :
    let x : Fin 2 → Fin 2 → ℂ := fun k i ↦ if i = k then 1 else 0
    let y : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      fun i ↦ WithLp.toLp 2 (fun r : Fin 2 ↦ if r = i then (1 : ℂ) else 0)
    let wc' := optBeamformer exUlaChannel 1 exUnitPhase x y
    let v' := phaseUpdateSweep exUlaChannel exUnitPhase wc' x
    let x' := optAuxXBlock exUlaChannel exUlaChannel_isWellPosed_and_nondegenerate.1 v' wc'
    let y' := optAuxYSol exUlaChannel wc'
    IsP2PenaltyFeasible exUlaChannel exUnitPhase x y ∧
      IsP2PenaltyFeasible exUlaChannel v' x' y' ∧
      penaltyObj exUlaChannel 1 v' wc' x' y' ≤ penaltyObj exUlaChannel 1 exUnitPhase 0 x y ∧
      penaltyObj exUlaChannel 1 exUnitPhase wc' x y <
        penaltyObj exUlaChannel 1 exUnitPhase 0 x y := by
  intro x y wc' v' x' y'
  have hwp := exUlaChannel_isWellPosed_and_nondegenerate.1
  have hv : isUnitModulus exUnitPhase := isUnitModulus_iff.mpr fun _ ↦ by simp [exUnitPhase_def]
  have hx : ∀ k : Fin 2, IsP2UserSinrFeasible exUlaChannel k (x k) := fun k ↦ by
    rw [isP2UserSinrFeasible_iff, exUlaChannel_def, IrsRadcomChannels.ofULA_commSinrMin,
      IrsRadcomChannels.ofULA_noiseVar]
    fin_cases k <;> simp [x, Finset.sum_erase_eq_sub]
  have hy : IsP2RadarFeasible exUlaChannel y := by
    rw [isP2RadarFeasible_iff, exUlaChannel_def, IrsRadcomChannels.ofULA_radarSinrMin,
      IrsRadcomChannels.ofULA_noiseVar]
    simp [y, EuclideanSpace.norm_sq_eq]
    norm_num
  have hfeas : IsP2PenaltyFeasible exUlaChannel exUnitPhase x y :=
    isP2PenaltyFeasible_iff.mpr ⟨hv, hx, hy⟩
  have hdesc := alg1_inner_monotone_descent exUlaChannel hwp zero_lt_one exUnitPhase 0 x y hfeas
  have hstrict : penaltyObj exUlaChannel 1 exUnitPhase wc' x y <
      penaltyObj exUlaChannel 1 exUnitPhase 0 x y := by
    have hle := hdesc.2.2.2.2.1
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have h0eq : (0 : Fin 2 → EuclideanSpace ℂ (Fin 2)) = wc' :=
      eq_optBeamformer_of_penaltyObj_le exUlaChannel zero_lt_one exUnitPhase heq.symm.le
    let wcTest : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      fun k ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = k then (1 / 9 : ℂ) else 0)
    have hzero_le : penaltyObj exUlaChannel 1 exUnitPhase (fun _ ↦ 0) x y ≤
        penaltyObj exUlaChannel 1 exUnitPhase wcTest x y := by
      have hcmp := penaltyObj_optBeamformer_le exUlaChannel zero_lt_one exUnitPhase wcTest x y
      rw [show optBeamformer exUlaChannel 1 exUnitPhase x y = wc' from rfl, ← h0eq] at hcmp
      exact hcmp
    have h0val : penaltyObj exUlaChannel 1 exUnitPhase (fun _ ↦ 0) x y = 2 := by
      rw [penaltyObj_def]
      simp [x, y, EuclideanSpace.norm_sq_eq]
      norm_num
    have hexval : penaltyObj exUlaChannel 1 exUnitPhase wcTest x y = 47 / 81 := by
      rw [penaltyObj_def]
      have h0 : ∑ k : Fin 2, ‖wcTest k‖ ^ 2 = 2 / 81 := by
        simp [wcTest, EuclideanSpace.norm_sq_eq]
        norm_num
      have h1 : ∑ k : Fin 2, ∑ i : Fin 2,
          ‖inner ℂ (effUserChannel exUlaChannel exUnitPhase k) (wcTest i) - x k i‖ ^ 2 = 8 / 9 := by
        simp [ex_eff_unit, PiLp.inner_apply, RCLike.inner_apply, wcTest, x,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        norm_num
      have h2 : ∑ i : Fin 2, ‖WithLp.toLp 2 (exUlaChannel.targetMatrix *ᵥ (wcTest i).ofLp) -
          y i‖ ^ 2 = 2 / 9 := by
        simp only [Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, ex_targetMatrix_eq, wcTest, y,
          PiLp.sub_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp
        norm_num
      rw [h0, h1, h2]
      norm_num
    linarith
  exact ⟨hfeas, hdesc.1, hdesc.2.2.2.2.2, hstrict⟩

/-! ### Positive and Negative Sanity Checks -/

/-- Positive and negative benchmark sanity checks covering exact ULA steering phase signs,
strict failure of `IsCaseIIFeasible` when `isUnitModulus` fails (`|v_0| = 1/2`), strict failure
of `IsCaseIIFeasible` when `crossCorrPenalty = 9 > 0` while `IsCaseIINoCrossCorrFeasible` holds,
and totalized-guard behavior of `normalizedIrsPhase`. -/
theorem exSanityChecks :
    ulaSteeringVec 2 (1 / 2) 1 (Real.pi / 2) =
        WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else -1) ∧
      ‖ulaSteeringVec 2 (1 / 2) 1 (Real.pi / 2)‖ ^ 2 = 2 ∧
      (let vSub : Fin 2 → ℂ := fun m ↦ if m = 0 then 1 / 2 else 1
       isSubUnitModulus vSub ∧ ¬ isUnitModulus vSub ∧
         ¬ IsCaseIIFeasible exUlaChannel vSub exOptWc 0) ∧
      (let wcAligned : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
         fun k ↦ WithLp.toLp 2 (fun i : Fin 2 ↦
           if i = k then (if k = 0 then (2 : ℂ) else 1) else 0)
       IsCaseIINoCrossCorrFeasible exUlaChannel exUnitPhase wcAligned 0 ∧
         crossCorrPenalty exUlaChannel (txCovariance wcAligned 0) = 9 ∧
         ¬ IsCaseIIFeasible exUlaChannel exUnitPhase wcAligned 0) ∧
      (let vMix : Fin 2 → ℂ := fun m ↦ if m = 0 then 0 else (3 : ℂ) + 4 * Complex.I
       isUnitModulus (normalizedIrsPhase vMix) ∧
         normalizedIrsPhase vMix 0 = 1 ∧
         normalizedIrsPhase vMix 1 = ((3 : ℂ) + 4 * Complex.I) / 5) := by
  refine ⟨ex_steer_pi_div_two, norm_sq_ulaSteeringVec 2 (1 / 2) 1 (Real.pi / 2), ?_, ?_, ?_⟩
  · dsimp only
    have hsub : isSubUnitModulus (fun m : Fin 2 ↦ if m = 0 then (1 / 2 : ℂ) else 1) := by
      rw [isSubUnitModulus_iff]
      intro m
      fin_cases m <;> norm_num
    have hnunit : ¬ isUnitModulus (fun m : Fin 2 ↦ if m = 0 then (1 / 2 : ℂ) else 1) := by
      intro h
      have h0 := isUnitModulus_iff.mp h 0
      norm_num at h0
    exact ⟨hsub, hnunit, fun hf ↦ hnunit (isCaseIIFeasible_iff.mp hf).1⟩
  · dsimp only
    let wcA : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      fun k ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = k then (if k = 0 then (2 : ℂ) else 1) else 0)
    have hv : isUnitModulus exUnitPhase := isUnitModulus_iff.mpr fun _ ↦ by simp [exUnitPhase_def]
    have hcomm (k : Fin 2) : exUlaChannel.commSinrMin k ≤
        commSinr exUlaChannel exUnitPhase wcA 0 k := by
      rw [commSinr_def, ex_commSinrMin, ex_noiseVar, ex_eff_unit]
      fin_cases k <;> simp [wcA, PiLp.inner_apply, RCLike.inner_apply, Finset.sum_erase_eq_sub]
      norm_num
    have hcov : txCovariance wcA 0 =
        Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (4 : ℂ) else 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [txCovariance_def, wcA]
      norm_num
    have hwp := exUlaChannel_isWellPosed_and_nondegenerate.1
    have hR : (txCovariance wcA 0).PosSemidef := txCovariance_posSemidef _ _
    have hrad : exUlaChannel.radarSinrMin ≤
        radarSinr exUlaChannel exUnitPhase (txCovariance wcA 0) := by
      have hlb := radarSinr_ge_trace_div exUlaChannel
        (IrsRadcomChannels.isWellPosed_iff.mp hwp).1 exUnitPhase hR
      have hnum : (exUlaChannel.targetMatrix * txCovariance wcA 0 *
          exUlaChannel.targetMatrixᴴ).trace.re = 450 := by
        rw [hcov, ex_targetMatrix_eq]
        simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
        norm_num
      have hden : (irsInterferenceMatrix exUlaChannel exUnitPhase * txCovariance wcA 0 *
          (irsInterferenceMatrix exUlaChannel exUnitPhase)ᴴ).trace.re +
          exUlaChannel.noiseVar * ((2 : ℕ) : ℝ) = 92 := by
        rw [hcov, ex_B_eq, exGr_def, exUlaChannel_def, IrsRadcomChannels.ofULA_noiseVar]
        simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
        norm_num
      rw [hnum, hden] at hlb
      rw [ex_radarSinrMin]
      linarith
    have hcc : crossCorrPenalty exUlaChannel (txCovariance wcA 0) = 9 := by
      rw [hcov, crossCorrPenalty_def, exUlaChannel_def, IrsRadcomChannels.ofULA_targetSteer]
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, lt_self_iff_false, ↓reduceIte,
        zero_lt_one, not_lt_of_gt, add_zero, zero_add, one_ne_zero, exTheta_def, ex_steer_zero,
        ex_steer_pi_div_two]
      simp [dotProduct, Matrix.mulVec]
      norm_num
    refine ⟨isCaseIINoCrossCorrFeasible_iff.mpr ⟨hv, hcomm, hrad⟩, hcc, fun hf ↦ ?_⟩
    have hle := (isCaseIIFeasible_iff.mp hf).2.2.2
    rw [hcc, exUlaChannel_def, IrsRadcomChannels.ofULA_crossCorrBound] at hle
    norm_num at hle
  · dsimp only
    let vMix : Fin 2 → ℂ := fun m ↦ if m = 0 then 0 else (3 : ℂ) + 4 * Complex.I
    have hv1 : vMix 1 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp [vMix] at hre
    have hnorm : ‖vMix 1‖ = 5 := by
      have hsq : ‖vMix 1‖ ^ 2 = 25 := by
        rw [← Complex.normSq_eq_norm_sq]
        simp [vMix, Complex.normSq_apply]
        norm_num
      nlinarith [norm_nonneg (vMix 1)]
    refine ⟨isUnitModulus_normalizedIrsPhase vMix, ?_, ?_⟩
    · simp [normalizedIrsPhase_apply]
    · rw [normalizedIrsPhase_of_ne_zero hv1, hnorm]
      simp [vMix]

end Papers.arxiv_2203_14532
