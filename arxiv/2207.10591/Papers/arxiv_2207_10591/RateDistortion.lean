module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Barzegar Khalilsarai, Yi Song, Tianyu
   Yang, Giuseppe Caire, "FDD Massive MIMO Channel Training Optimal Rate Distortion Bounds and
   the Efficiency of one-shot Schemes", arXiv:2207.10591 (v1), https://arxiv.org/abs/2207.10591.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.RateDistortion.ComplexGaussian
public import Papers.arxiv_2207_10591.AnalogFeedback

import PaperLib.InformationTheory.RateDistortion.BasicExt
import PaperLib.InformationTheory.RateDistortion.ConverseExt
import PaperLib.InformationTheory.RateDistortion.Gaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Remote Rate-Distortion Lower Bounds and MMSE Eigenvalue Distortion-Rate Bounds

This module formalizes Lemma 1 of Section 3
and the reverse water-filling eigenvalue bounds of Part II of Appendix A of
`arXiv:2207.10591v1`, proving under standard Lean axioms:

* **Remote rate-distortion & distortion-rate identities (`lem:rate_distortion`)**:
  `channelPilotJointMeasure`, `channelPilotJointMeasure_eq_map_mmseEstimate`,
  `lem_remoteInfoRateDistortion_eq`, and
  `lem_remoteInfoDistortionRate_eq`.
* **Operational finite-rate feedback converse**: `uplinkBitBudget` and
  `remote_op_distortion_lower_bound`.
* **Gaussian distortion-rate bounds on the MMSE covariance**:
  `gaussianDistortionRate_mmseCovariance_le`,
  `gaussianDistortionRate_mmseCovariance_ge_of_posDef`, and `rdQSE`.

Theorem 1 (`\label{thm:rate_asymp}`, including operational block-coding achievability) is proved in
`Papers/arxiv_2207_10591/OperationalAchievability.lean`.

## Source correspondence

Formalizes Section `\label{sec:RD_LB}` (equations `\label{eq:rrd_expression}`–
`\label{eq:rdr_expression}` and Lemma `\label{lem:rate_distortion}`) and Appendix A
(`\label{app:rate_asymp_thm_proof}`, Part II, equations `\label{eq:R_formula}`–
`\label{eq:my_eq_2}`) in `main-one-col.tex`
(`arXiv:2207.10591v1`).

## Formalization Notes

See `README.md#formalization-notes` for verified base-2 vs natural logarithm normalization,
boundary `D = D_mmse`, and strict/non-strict inequality details in lines 360–380 and 878–886 of
`main-one-col.tex`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder MatrixOrder ENNReal

namespace Papers.arxiv_2207_10591

/-! ### 1. Joint channel-observation law and remote rate-distortion reduction -/

/-- Joint probability law of the channel vector `h ~ CN(μ, SigmaH)` and the received downlink
pilot observation `y = Xtrᴴ *ᵥ h + z` (`z ~ CN(0, 1)` independent of `h`). -/
@[expose]
def channelPilotJointMeasure {n p : ℕ} (μ : Fin n → ℂ) (SigmaH : Matrix (Fin n) (Fin n) ℂ)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) : Measure ((Fin n → ℂ) × (Fin p → ℂ)) :=
  ((TauCeti.Probability.properComplexGaussianMeasure μ SigmaH).prod
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin p → ℂ) 1)).map
    (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ (q.1, Xtrᴴ *ᵥ q.1 + q.2))

/-- Definitional expansion of `channelPilotJointMeasure`. -/
theorem channelPilotJointMeasure_def {n p : ℕ} (μ : Fin n → ℂ)
    (SigmaH : Matrix (Fin n) (Fin n) ℂ) (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    channelPilotJointMeasure μ SigmaH Xtr =
      ((TauCeti.Probability.properComplexGaussianMeasure μ SigmaH).prod
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin p → ℂ) 1)).map
        (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ (q.1, Xtrᴴ *ᵥ q.1 + q.2)) := rfl

private lemma posSemidef_fromBlocks_diag' {ι κ : Type*} [Finite ι] [Finite κ]
    {Sigma1 : Matrix ι ι ℂ} (hSigma1 : Sigma1.PosSemidef)
    {Sigma2 : Matrix κ κ ℂ} (hSigma2 : Sigma2.PosSemidef) :
    (Matrix.fromBlocks Sigma1 0 0 Sigma2).PosSemidef := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  let L₁ : Matrix (ι ⊕ κ) ι ℂ := Matrix.fromRows (1 : Matrix ι ι ℂ) (0 : Matrix κ ι ℂ)
  let L₂ : Matrix (ι ⊕ κ) κ ℂ := Matrix.fromRows (0 : Matrix ι κ ℂ) (1 : Matrix κ κ ℂ)
  have h₁ : Matrix.fromBlocks Sigma1 (0 : Matrix ι κ ℂ) 0 0 = L₁ * Sigma1 * L₁ᴴ := by
    ext (i | i) (j | j) <;>
      simp [L₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  have h₂ : Matrix.fromBlocks (0 : Matrix ι ι ℂ) (0 : Matrix ι κ ℂ) 0 Sigma2 =
      L₂ * Sigma2 * L₂ᴴ := by
    ext (i | i) (j | j) <;>
      simp [L₂, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  have hblk : Matrix.fromBlocks Sigma1 0 0 Sigma2 = L₁ * Sigma1 * L₁ᴴ + L₂ * Sigma2 * L₂ᴴ := by
    rw [← h₁, ← h₂, Matrix.fromBlocks_add]
    simp
  rw [hblk]
  exact (hSigma1.mul_mul_conjTranspose_same L₁).add (hSigma2.mul_mul_conjTranspose_same L₂)

private lemma measurable_mulVec' {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    Measurable (fun v : Fin n → ℂ ↦ A *ᵥ v) :=
  Measurable.of_eval fun i ↦ by
    change Measurable fun v : Fin n → ℂ ↦ ∑ j : Fin n, A i j * v j
    exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)

/-- Orthogonal MMSE decomposition of `channelPilotJointMeasure`: the joint law of `(h, y)` equals
the pushforward of `(e, y) ~ CN(0, SigmaH - mmseCovariance SigmaH Xtr) × CN(Xtrᴴ *ᵥ μ,
Xtrᴴ * SigmaH * Xtr + 1)` under `(e, y) ↦ (mmseEstimate μ SigmaH Xtr y + e, y)`. -/
theorem channelPilotJointMeasure_eq_map_mmseEstimate {n p : ℕ} (μ : Fin n → ℂ)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ} (hSigma : SigmaH.PosSemidef)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    channelPilotJointMeasure μ SigmaH Xtr =
      ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n → ℂ)
          (SigmaH - mmseCovariance SigmaH Xtr)).prod
        (TauCeti.Probability.properComplexGaussianMeasure (Xtrᴴ *ᵥ μ)
          (Xtrᴴ * SigmaH * Xtr + 1))).map
        (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ (mmseEstimate μ SigmaH Xtr q.2 + q.1, q.2)) := by
  have hErr_psd : (SigmaH - mmseCovariance SigmaH Xtr).PosSemidef := mmseCovariance_le hSigma Xtr
  have hY_pos : (Xtrᴴ * SigmaH * Xtr + 1).PosDef := posDef_conjTranspose_mul_add_one hSigma Xtr
  have hY_psd : (Xtrᴴ * SigmaH * Xtr + 1).PosSemidef := hY_pos.posSemidef
  have hprod_lhs := prod_properComplexGaussianMeasure_eq_map μ hSigma (0 : Fin p → ℂ)
    (Matrix.PosSemidef.one (n := Fin p) (R := ℂ))
  have hprod_rhs := prod_properComplexGaussianMeasure_eq_map (0 : Fin n → ℂ) hErr_psd
    (Xtrᴴ *ᵥ μ) hY_psd
  have hSigmaJ : (Matrix.fromBlocks (SigmaH - mmseCovariance SigmaH Xtr)
      (0 : Matrix (Fin n) (Fin p) ℂ) 0 (Xtrᴴ * SigmaH * Xtr + 1)).PosSemidef :=
    posSemidef_fromBlocks_diag' hErr_psd hY_psd
  let K := mmseGain SigmaH Xtr
  let A : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℂ :=
    Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) K 0 1
  let b : Fin n ⊕ Fin p → ℂ := Sum.elim (μ - K *ᵥ (Xtrᴴ *ᵥ μ)) (0 : Fin p → ℂ)
  have hmean :
      A *ᵥ Sum.elim (0 : Fin n → ℂ) (Xtrᴴ *ᵥ μ) + b = Sum.elim μ (Xtrᴴ *ᵥ μ) := by
    ext (i | i)
    · simp only [A, b, Matrix.fromBlocks_mulVec, Sum.elim_inl, Sum.elim_comp_inl,
        Sum.elim_comp_inr, Matrix.one_mulVec, zero_add, Pi.add_apply, Pi.sub_apply]
      ring
    · simp [A, b, Matrix.fromBlocks_mulVec]
  have hAconj : Aᴴ = Matrix.fromBlocks 1 0 Kᴴ 1 := by
    ext (i | i) (j | j) <;> simp [A, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
  have hKgain : K * (Xtrᴴ * SigmaH * Xtr + 1) = SigmaH * Xtr := by
    have hdet : IsUnit (Xtrᴴ * SigmaH * Xtr + 1).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hY_pos.isUnit
    dsimp only [K]
    rw [mmseGain_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  have hKquad : K * (Xtrᴴ * SigmaH * Xtr + 1) * Kᴴ = mmseCovariance SigmaH Xtr := by
    have hAinvH : ((Xtrᴴ * SigmaH * Xtr + 1)⁻¹)ᴴ = (Xtrᴴ * SigmaH * Xtr + 1)⁻¹ :=
      hY_pos.inv.isHermitian.eq
    rw [hKgain]
    dsimp only [K]
    rw [mmseGain_def, mmseCovariance_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hAinvH, hSigma.isHermitian.eq]
    simp only [Matrix.mul_assoc]
  have hcov :
      A * Matrix.fromBlocks (SigmaH - mmseCovariance SigmaH Xtr) 0 0
        (Xtrᴴ * SigmaH * Xtr + 1) * Aᴴ =
        Matrix.fromBlocks SigmaH (SigmaH * Xtr) (Xtrᴴ * SigmaH)
          (Xtrᴴ * SigmaH * Xtr + 1) := by
    rw [hAconj, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul,
      hKgain]
    have h11 : SigmaH - mmseCovariance SigmaH Xtr + SigmaH * Xtr * Kᴴ = SigmaH := by
      have htmp := hKquad
      rw [hKgain] at htmp
      rw [htmp, sub_add_cancel]
    have h21 : (Xtrᴴ * SigmaH * Xtr + 1) * Kᴴ = Xtrᴴ * SigmaH := by
      calc
        (Xtrᴴ * SigmaH * Xtr + 1) * Kᴴ = (K * (Xtrᴴ * SigmaH * Xtr + 1))ᴴ := by
          rw [Matrix.conjTranspose_mul, hY_pos.isHermitian.eq]
        _ = (SigmaH * Xtr)ᴴ := by rw [hKgain]
        _ = Xtrᴴ * SigmaH := by
          rw [Matrix.conjTranspose_mul, hSigma.isHermitian.eq]
    rw [h11, h21]
  have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (Sum.elim (0 : Fin n → ℂ) (Xtrᴴ *ᵥ μ)) hSigmaJ A b
  rw [hmean, hcov] at haff
  have hSigma_in : (Matrix.fromBlocks SigmaH (0 : Matrix (Fin n) (Fin p) ℂ) 0 1).PosSemidef :=
    posSemidef_fromBlocks_diag' hSigma (Matrix.PosSemidef.one (n := Fin p) (R := ℂ))
  let B : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℂ :=
    Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 Xtrᴴ 1
  have hmean_in : B *ᵥ Sum.elim μ (0 : Fin p → ℂ) + 0 = Sum.elim μ (Xtrᴴ *ᵥ μ) := by
    ext (i | i) <;> simp [B, Matrix.fromBlocks_mulVec]
  have hBconj : Bᴴ = Matrix.fromBlocks 1 Xtr 0 1 := by
    ext (i | i) (j | j) <;> simp [B, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
  have hcov_in :
      B * Matrix.fromBlocks SigmaH (0 : Matrix (Fin n) (Fin p) ℂ) 0 1 * Bᴴ =
        Matrix.fromBlocks SigmaH (SigmaH * Xtr) (Xtrᴴ * SigmaH)
          (Xtrᴴ * SigmaH * Xtr + 1) := by
    rw [hBconj, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul]
  have haff_in := TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (Sum.elim μ (0 : Fin p → ℂ)) hSigma_in B 0
  rw [hmean_in, hcov_in] at haff_in
  let proj : (Fin n ⊕ Fin p → ℂ) → (Fin n → ℂ) × (Fin p → ℂ) :=
    fun w ↦ (w ∘ Sum.inl, w ∘ Sum.inr)
  have hproj_meas : Measurable proj :=
    Measurable.prodMk (Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inl i))
      (Measurable.of_eval fun j ↦ measurable_pi_apply (Sum.inr j))
  have hmeas_lhs :
      Measurable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ (q.1, Xtrᴴ *ᵥ q.1 + q.2)) :=
    measurable_fst.prodMk ((measurable_mulVec' Xtrᴴ).comp measurable_fst |>.add measurable_snd)
  have hmeas_est : Measurable (mmseEstimate μ SigmaH Xtr) :=
    measurable_const.add
      ((measurable_mulVec' (mmseGain SigmaH Xtr)).comp (measurable_id.sub measurable_const))
  have hmeas_rhs :
      Measurable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦
        (mmseEstimate μ SigmaH Xtr q.2 + q.1, q.2)) :=
    ((hmeas_est.comp measurable_snd).add measurable_fst).prodMk measurable_snd
  have hcomp_lhs :
      (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ (q.1, Xtrᴴ *ᵥ q.1 + q.2)) ∘ proj =
        proj ∘ (fun w ↦ B *ᵥ w + 0) := by
    funext w; ext i
    · simp [proj, B, Matrix.fromBlocks_mulVec]
    · simp [proj, B, Matrix.fromBlocks_mulVec, add_comm]
  have hcomp_rhs :
      (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ (mmseEstimate μ SigmaH Xtr q.2 + q.1, q.2)) ∘ proj =
        proj ∘ (fun w ↦ A *ᵥ w + b) := by
    funext w; ext i
    · simp only [Function.comp_apply, proj, mmseEstimate_def, K, A, b, Matrix.fromBlocks_mulVec,
        Sum.elim_inl, Matrix.one_mulVec, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]
      ring
    · simp [proj, A, b, Matrix.fromBlocks_mulVec]
  rw [channelPilotJointMeasure_def, hprod_lhs, hprod_rhs,
    Measure.map_map hmeas_lhs hproj_meas, Measure.map_map hmeas_rhs hproj_meas,
    hcomp_lhs, hcomp_rhs, ← Measure.map_map hproj_meas (by fun_prop),
    ← Measure.map_map hproj_meas (by fun_prop), haff_in, haff]

/-- `channelPilotJointMeasure` is a probability measure. -/
instance isProbabilityMeasure_channelPilotJointMeasure {n p : ℕ} (μ : Fin n → ℂ)
    (SigmaH : Matrix (Fin n) (Fin n) ℂ) (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    IsProbabilityMeasure (channelPilotJointMeasure μ SigmaH Xtr) := by
  rw [channelPilotJointMeasure_def]
  have hmeas : Measurable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ (q.1, Xtrᴴ *ᵥ q.1 + q.2)) :=
    measurable_fst.prodMk ((measurable_mulVec' Xtrᴴ).comp measurable_fst |>.add measurable_snd)
  exact ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Expected squared Euclidean norm of the MMSE error vector under
`properComplexGaussianMeasure 0 (SigmaH - mmseCovariance SigmaH Xtr)` equals `mmseDistortion`. -/
theorem integral_sqNorm_mmseError_eq {n p : ℕ} {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    ∫ e : Fin n → ℂ, ∑ i : Fin n, ‖e i‖ ^ 2
      ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n → ℂ)
        (SigmaH - mmseCovariance SigmaH Xtr) =
      mmseDistortion SigmaH Xtr := by
  let μerr := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n → ℂ)
    (SigmaH - mmseCovariance SigmaH Xtr)
  have hint : ∀ i : Fin n, Integrable (fun e : Fin n → ℂ ↦ ‖e i‖ ^ 2) μerr := fun i ↦ by
    simpa using TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin n → ℂ) (SigmaH - mmseCovariance SigmaH Xtr) i
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint i, mmseDistortion_def,
    Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [Pi.zero_apply, sub_zero] using
    TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin n → ℂ) (mmseCovariance_le hSigma Xtr) i

private lemma map_obs_eq_properComplexGaussian {n p : ℕ} (μ : Fin n → ℂ)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ} (hSigma : SigmaH.PosSemidef)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    ((TauCeti.Probability.properComplexGaussianMeasure μ SigmaH).prod
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin p → ℂ) 1)).map
        (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ Xtrᴴ *ᵥ q.1 + q.2) =
      TauCeti.Probability.properComplexGaussianMeasure (Xtrᴴ *ᵥ μ)
        (Xtrᴴ * SigmaH * Xtr + 1) := by
  have h2 := congrArg (Measure.map Prod.snd)
    (channelPilotJointMeasure_eq_map_mmseEstimate μ hSigma Xtr)
  have hmeas1 : Measurable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ (q.1, Xtrᴴ *ᵥ q.1 + q.2)) :=
    measurable_fst.prodMk ((measurable_mulVec' Xtrᴴ).comp measurable_fst |>.add measurable_snd)
  have hmeas_est : Measurable (mmseEstimate μ SigmaH Xtr) :=
    measurable_const.add
      ((measurable_mulVec' (mmseGain SigmaH Xtr)).comp (measurable_id.sub measurable_const))
  have hmeas2 : Measurable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦
      (mmseEstimate μ SigmaH Xtr q.2 + q.1, q.2)) :=
    ((hmeas_est.comp measurable_snd).add measurable_fst).prodMk measurable_snd
  rw [channelPilotJointMeasure_def, Measure.map_map measurable_snd hmeas1,
    Measure.map_map measurable_snd hmeas2] at h2
  simpa only [Function.comp_def, Measure.map_snd_prod, probReal_univ, one_smul, smul_one_smul,
    measure_univ] using h2

private lemma map_mmseEstimate_obs_law {n p : ℕ} (μ : Fin n → ℂ)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ} (hSigma : SigmaH.PosSemidef)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    (TauCeti.Probability.properComplexGaussianMeasure (Xtrᴴ *ᵥ μ)
        (Xtrᴴ * SigmaH * Xtr + 1)).map (mmseEstimate μ SigmaH Xtr) =
      TauCeti.Probability.properComplexGaussianMeasure μ (mmseCovariance SigmaH Xtr) := by
  have hmeas_est : Measurable (mmseEstimate μ SigmaH Xtr) :=
    measurable_const.add
      ((measurable_mulVec' (mmseGain SigmaH Xtr)).comp (measurable_id.sub measurable_const))
  have hmeas_obs : Measurable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ Xtrᴴ *ᵥ q.1 + q.2) :=
    (measurable_mulVec' Xtrᴴ).comp measurable_fst |>.add measurable_snd
  rw [← map_obs_eq_properComplexGaussian μ hSigma Xtr, Measure.map_map hmeas_est hmeas_obs]
  exact law_mmseEstimate μ hSigma Xtr

private lemma remoteInfoRateDistortion_eq_infoRateDistortion_mmse {n p : ℕ} (μ : Fin n → ℂ)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ} (hSigma : SigmaH.PosSemidef)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) (D : ℝ) :
    InformationTheory.remoteInfoRateDistortion (channelPilotJointMeasure μ SigmaH Xtr)
        (InformationTheory.sqEuclideanDist n) D =
      InformationTheory.infoRateDistortion
        (TauCeti.Probability.properComplexGaussianMeasure μ (mmseCovariance SigmaH Xtr))
        (InformationTheory.sqEuclideanDist n) (D - mmseDistortion SigmaH Xtr) := by
  let P_Y := TauCeti.Probability.properComplexGaussianMeasure (Xtrᴴ *ᵥ μ)
    (Xtrᴴ * SigmaH * Xtr + 1)
  let μ_err := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n → ℂ)
    (SigmaH - mmseCovariance SigmaH Xtr)
  have hmeas_est : Measurable (mmseEstimate μ SigmaH Xtr) :=
    measurable_const.add
      ((measurable_mulVec' (mmseGain SigmaH Xtr)).comp (measurable_id.sub measurable_const))
  have herr_lp : ∀ i : Fin n, MemLp (fun e : Fin n → ℂ ↦ e i) 2 μ_err := fun i ↦
    TauCeti.Probability.memLp_apply_properComplexGaussianMeasure _ _ i 2 (by simp)
  have herr_mean : ∀ i : Fin n, ∫ e : Fin n → ℂ, e i ∂μ_err = 0 := fun i ↦ by
    let L : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    change ∫ e, L e ∂μ_err = 0
    rw [L.integral_comp_id_comm IsGaussian.integrable_id,
      TauCeti.Probability.integral_id_properComplexGaussianMeasure]
    simp [L]
  rw [channelPilotJointMeasure_eq_map_mmseEstimate μ hSigma Xtr,
    InformationTheory.remoteInfoRateDistortion_eq_infoRateDistortion_add_indep
      P_Y hmeas_est μ_err herr_lp herr_mean D,
    integral_sqNorm_mmseError_eq hSigma Xtr, map_mmseEstimate_obs_law μ hSigma Xtr]

/-- **Lemma 1 (`\label{lem:rate_distortion}`, `\label{eq:rrd_expression}` — Remote Information
Rate-Distortion Function)**: for `h ~ CN(μ, SigmaH)` with `SigmaH.PosSemidef`, received pilot
`y = Xtrᴴ *ᵥ h + z`, and `D > mmseDistortion SigmaH Xtr`,
`R_h^r(D) = R_{h_hat}(D - D_mmse)` in nats. -/
theorem lem_remoteInfoRateDistortion_eq {n p : ℕ} (μ : Fin n → ℂ)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ} (hSigma : SigmaH.PosSemidef)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) {D : ℝ} (hD : mmseDistortion SigmaH Xtr < D) :
    InformationTheory.remoteInfoRateDistortion (channelPilotJointMeasure μ SigmaH Xtr)
        (InformationTheory.sqEuclideanDist n) D =
      ENNReal.ofReal
        (InformationTheory.gaussianRateDistortion
          (mmseCovariance_posSemidef hSigma Xtr).isHermitian.eigenvalues
          (D - mmseDistortion SigmaH Xtr) * Real.log 2) := by
  rw [remoteInfoRateDistortion_eq_infoRateDistortion_mmse μ hSigma Xtr D]
  exact InformationTheory.infoRateDistortion_properComplexGaussianMeasure μ
    (mmseCovariance_posSemidef hSigma Xtr) (sub_pos.mpr hD)

/-- **Counterexample to Lemma 1 Endpoint `D = D_mmse` (`\label{lem:rate_distortion}`, L361)**:
whenever `mmseCovariance SigmaH Xtr ≠ 0`, the remote
information rate-distortion function at `D = mmseDistortion SigmaH Xtr` diverges to `⊤`,
refuting finite-rate applicability at the `D = D_mmse` endpoint. -/
theorem lem_remoteInfoRateDistortion_eq_top_at_mmse {n p : ℕ} (μ : Fin n → ℂ)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ} (hSigma : SigmaH.PosSemidef)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) (hCov : mmseCovariance SigmaH Xtr ≠ 0) :
    InformationTheory.remoteInfoRateDistortion (channelPilotJointMeasure μ SigmaH Xtr)
        (InformationTheory.sqEuclideanDist n) (mmseDistortion SigmaH Xtr) = ⊤ := by
  let Chat := mmseCovariance SigmaH Xtr
  have hChat_psd : Chat.PosSemidef := mmseCovariance_posSemidef hSigma Xtr
  let lam := hChat_psd.isHermitian.eigenvalues
  let ιPos := { i : Fin n // 0 < lam i }
  have hNE : Nonempty ιPos := by
    by_contra! hempty
    have hzero : ∀ i : Fin n, lam i = 0 := fun i ↦
      le_antisymm (not_lt.mp fun hlt ↦ hempty.false ⟨i, hlt⟩) (hChat_psd.eigenvalues_nonneg i)
    have hspec : Chat = (hChat_psd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i ↦ (lam i : ℂ)) *
        (hChat_psd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ :=
      hChat_psd.isHermitian.spectral_theorem
    apply hCov
    change Chat = 0
    rw [hspec]
    simp [hzero]
  obtain ⟨i₀⟩ := hNE
  let _ : Nonempty ιPos := ⟨i₀⟩
  let lamPos : ιPos → ℝ := fun i ↦ lam i.1
  have hlamPos : ∀ i : ιPos, 0 < lamPos i := fun i ↦ i.2
  let lamMin : ℝ := Finset.univ.inf' Finset.univ_nonempty lamPos
  have hlamMin_pos : 0 < lamMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hlamPos i
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  by_contra hne
  let R0 : ℝ :=
    max (InformationTheory.remoteInfoRateDistortion (channelPilotJointMeasure μ SigmaH Xtr)
      (InformationTheory.sqEuclideanDist n) (mmseDistortion SigmaH Xtr)).toReal 0
  let B : ℝ := R0 + 1
  have hB_pos : 0 < B := by positivity
  let k : ℝ := (Fintype.card ιPos : ℝ)
  have hk_ge1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr Fintype.card_pos
  let Dq : ℝ := min lamMin (lamMin * (2 : ℝ) ^ (-(B / Real.log 2 + 1)))
  have hDq_pos : 0 < Dq := lt_min hlamMin_pos (mul_pos hlamMin_pos (by positivity))
  have hDq_le_lamMin : Dq ≤ lamMin := min_le_left _ _
  have hDq_le_card : Dq ≤ k * lamMin :=
    hDq_le_lamMin.trans (le_mul_of_one_le_left hlamMin_pos.le hk_ge1)
  have hDq_le_exp : Dq ≤ lamMin * (2 : ℝ) ^ (-(B / Real.log 2 + 1)) := min_le_right _ _
  have hgrd_eq : InformationTheory.gaussianRateDistortion lam Dq =
      ∑ i : ιPos, Real.logb 2 (k * lamPos i / Dq) := by
    rw [← InformationTheory.gaussianRateDistortion_subtype_pos hChat_psd.eigenvalues_nonneg Dq]
    exact InformationTheory.gaussianRateDistortion_of_le_card_mul_inf' hDq_pos hDq_le_card
  have hterm_nn : ∀ i : ιPos, 0 ≤ Real.logb 2 (k * lamPos i / Dq) := fun i ↦ by
    apply Real.logb_nonneg one_lt_two
    rw [one_le_div hDq_pos]
    exact hDq_le_lamMin.trans ((Finset.inf'_le lamPos (Finset.mem_univ i)).trans
      (le_mul_of_one_le_left (hlamPos i).le hk_ge1))
  have hi₀_ge : B / Real.log 2 + 1 ≤ Real.logb 2 (k * lamPos i₀ / Dq) := by
    have hpow_ge : (2 : ℝ) ^ (B / Real.log 2 + 1) ≤ k * lamPos i₀ / Dq := by
      have hmul : Dq * (2 : ℝ) ^ (B / Real.log 2 + 1) ≤ lamMin := by
        calc
          Dq * (2 : ℝ) ^ (B / Real.log 2 + 1)
              ≤ (lamMin * (2 : ℝ) ^ (-(B / Real.log 2 + 1))) *
                  (2 : ℝ) ^ (B / Real.log 2 + 1) :=
                mul_le_mul_of_nonneg_right hDq_le_exp (by positivity)
          _ = lamMin *
                ((2 : ℝ) ^ (-(B / Real.log 2 + 1)) * (2 : ℝ) ^ (B / Real.log 2 + 1)) := by
                ring
          _ = lamMin := by
                rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero, mul_one]
      have hlam_le : lamMin ≤ k * lamPos i₀ :=
        (Finset.inf'_le lamPos (Finset.mem_univ i₀)).trans
          (le_mul_of_one_le_left (hlamPos i₀).le hk_ge1)
      exact (le_div_iff₀ hDq_pos).mpr (by linarith)
    calc
      B / Real.log 2 + 1
          = Real.logb 2 ((2 : ℝ) ^ (B / Real.log 2 + 1)) :=
            (Real.logb_rpow zero_lt_two (by norm_num)).symm
      _ ≤ Real.logb 2 (k * lamPos i₀ / Dq) :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) hpow_ge
  have hgrd_ge : B / Real.log 2 + 1 ≤ InformationTheory.gaussianRateDistortion lam Dq := by
    rw [hgrd_eq]
    exact hi₀_ge.trans (Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ i₀))
  have hmul_ge : B + Real.log 2 ≤ InformationTheory.gaussianRateDistortion lam Dq * Real.log 2 := by
    calc
      B + Real.log 2 = (B / Real.log 2 + 1) * Real.log 2 := by field_simp [hlog2.ne']
      _ ≤ InformationTheory.gaussianRateDistortion lam Dq * Real.log 2 :=
        mul_le_mul_of_nonneg_right hgrd_ge hlog2.le
  have hanti :
      InformationTheory.remoteInfoRateDistortion (channelPilotJointMeasure μ SigmaH Xtr)
          (InformationTheory.sqEuclideanDist n) (mmseDistortion SigmaH Xtr + Dq) ≤
        InformationTheory.remoteInfoRateDistortion (channelPilotJointMeasure μ SigmaH Xtr)
          (InformationTheory.sqEuclideanDist n) (mmseDistortion SigmaH Xtr) :=
    InformationTheory.remoteInfoRateDistortion_anti _ _ (le_add_of_nonneg_right hDq_pos.le)
  rw [lem_remoteInfoRateDistortion_eq μ hSigma Xtr (lt_add_of_pos_right _ hDq_pos),
    add_sub_cancel_left] at hanti
  have hle_ofReal :
      ENNReal.ofReal (B + Real.log 2) ≤
        InformationTheory.remoteInfoRateDistortion (channelPilotJointMeasure μ SigmaH Xtr)
          (InformationTheory.sqEuclideanDist n) (mmseDistortion SigmaH Xtr) :=
    (ENNReal.ofReal_le_ofReal hmul_ge).trans hanti
  have hlt : B < (InformationTheory.remoteInfoRateDistortion (channelPilotJointMeasure μ SigmaH Xtr)
      (InformationTheory.sqEuclideanDist n) (mmseDistortion SigmaH Xtr)).toReal := by
    have h1 := ENNReal.toReal_mono hne hle_ofReal
    rw [ENNReal.toReal_ofReal (by positivity)] at h1
    linarith
  have hle_R0 : B ≤ R0 := hlt.le.trans (le_max_left _ _)
  linarith [show R0 < B by dsimp [B]; linarith]

/-- Concrete intended-domain witness for `lem_remoteInfoRateDistortion_eq_top_at_mmse` at
`n = 1, p = 1, μ = 0, SigmaH = 1, Xtr = 1`: `mmseCovariance 1 1 ≠ 0` and the remote information
rate-distortion function at `D = mmseDistortion 1 1` equals `⊤`. -/
theorem lem_remoteInfoRateDistortion_at_mmse_counterexample :
    mmseCovariance (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) ≠ 0 ∧
      InformationTheory.remoteInfoRateDistortion
          (channelPilotJointMeasure (0 : Fin 1 → ℂ)
            (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ))
          (InformationTheory.sqEuclideanDist 1)
          (mmseDistortion (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)) = ⊤ := by
  have hCov :
      mmseCovariance (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    have hinv :
        ((1 : Matrix (Fin 1) (Fin 1) ℂ) + 1)⁻¹ =
          ((2⁻¹ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i; fin_cases j
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul]
      norm_num
    rw [mmseCovariance_def] at h00
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hinv] at h00
    norm_num at h00
  exact ⟨hCov, lem_remoteInfoRateDistortion_eq_top_at_mmse 0 Matrix.PosSemidef.one 1 hCov⟩

/-- **Lemma 1 (`\label{lem:rate_distortion}`, `\label{eq:rdr_expression}` — Remote Information
Distortion-Rate Function)**: for `h ~ CN(μ, SigmaH)` with `SigmaH.PosSemidef`, received pilot
`y = Xtrᴴ *ᵥ h + z`, and rate `R ≥ 0` (in nats),
`D_h^r(R) = D_mmse + D_{h_hat}(R)`. -/
theorem lem_remoteInfoDistortionRate_eq {n p : ℕ} (μ : Fin n → ℂ)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ} (hSigma : SigmaH.PosSemidef)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) {R : ℝ} (hR : 0 ≤ R) :
    InformationTheory.remoteInfoDistortionRate (channelPilotJointMeasure μ SigmaH Xtr)
        (InformationTheory.sqEuclideanDist n) R =
      mmseDistortion SigmaH Xtr +
        InformationTheory.gaussianDistortionRate
          (mmseCovariance_posSemidef hSigma Xtr).isHermitian.eigenvalues (R / Real.log 2) := by
  let P_Y := TauCeti.Probability.properComplexGaussianMeasure (Xtrᴴ *ᵥ μ)
    (Xtrᴴ * SigmaH * Xtr + 1)
  let μ_err := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n → ℂ)
    (SigmaH - mmseCovariance SigmaH Xtr)
  have hmeas_est : Measurable (mmseEstimate μ SigmaH Xtr) :=
    measurable_const.add
      ((measurable_mulVec' (mmseGain SigmaH Xtr)).comp (measurable_id.sub measurable_const))
  have hlaw := map_mmseEstimate_obs_law μ hSigma Xtr
  have hg_lp : ∀ i : Fin n, MemLp (fun y : Fin p → ℂ ↦ mmseEstimate μ SigmaH Xtr y i) 2 P_Y := by
    intro i
    have h1 : MemLp (fun x : Fin n → ℂ ↦ x i) 2 (P_Y.map (mmseEstimate μ SigmaH Xtr)) := by
      rw [hlaw]
      exact TauCeti.Probability.memLp_apply_properComplexGaussianMeasure _ _ i 2 (by simp)
    exact (memLp_map_measure_iff h1.aestronglyMeasurable hmeas_est.aemeasurable).mp h1
  have herr_lp : ∀ i : Fin n, MemLp (fun e : Fin n → ℂ ↦ e i) 2 μ_err := fun i ↦
    TauCeti.Probability.memLp_apply_properComplexGaussianMeasure _ _ i 2 (by simp)
  have herr_mean : ∀ i : Fin n, ∫ e : Fin n → ℂ, e i ∂μ_err = 0 := fun i ↦ by
    let L : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    change ∫ e, L e ∂μ_err = 0
    rw [L.integral_comp_id_comm IsGaussian.integrable_id,
      TauCeti.Probability.integral_id_properComplexGaussianMeasure]
    simp [L]
  rw [channelPilotJointMeasure_eq_map_mmseEstimate μ hSigma Xtr,
    InformationTheory.remoteInfoDistortionRate_eq_infoDistortionRate_add_indep
      P_Y hmeas_est hg_lp μ_err herr_lp herr_mean R,
    integral_sqNorm_mmseError_eq hSigma Xtr, hlaw]
  exact congrArg (mmseDistortion SigmaH Xtr + ·)
    (InformationTheory.infoDistortionRate_properComplexGaussianMeasure μ
      (mmseCovariance_posSemidef hSigma Xtr) hR)

/-! ### 2. Operational source-channel separation converse for finite-rate digital feedback -/

/-- Total uplink feedback bit budget `(β_fb : ℝ) * uplinkCapacity M κ snrDL` (in bits) over
`β_fb` uplink channel uses at downlink SNR `snrDL`. -/
@[expose]
def uplinkBitBudget (M : ℕ) (κ : ℝ) (β_fb : ℕ) (snrDL : ℝ) : ℝ :=
  (β_fb : ℝ) * uplinkCapacity M κ snrDL

/-- Definitional expansion of `uplinkBitBudget`. -/
theorem uplinkBitBudget_def (M : ℕ) (κ : ℝ) (β_fb : ℕ) (snrDL : ℝ) :
    uplinkBitBudget M κ β_fb snrDL = (β_fb : ℝ) * uplinkCapacity M κ snrDL := rfl

private lemma gaussianDistortionRate_anti_nonneg {ι : Type*} [Fintype ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) :
    InformationTheory.gaussianDistortionRate lam R₂ ≤
      InformationTheory.gaussianDistortionRate lam R₁ := by
  let ιPos := { i : ι // 0 < lam i }
  rw [← InformationTheory.gaussianDistortionRate_subtype_pos hlam R₂,
    ← InformationTheory.gaussianDistortionRate_subtype_pos hlam R₁]
  rcases isEmpty_or_nonempty ιPos with hempty | hne
  · simp [InformationTheory.gaussianDistortionRate_of_isEmpty]
  · let lamPos : ιPos → ℝ := fun i ↦ lam i.1
    have hlamPos : ∀ i : ιPos, 0 < lamPos i := fun i ↦ i.2
    rcases eq_or_lt_of_le hR₁ with rfl | hR₁_pos
    · rw [InformationTheory.gaussianDistortionRate_nonpos lamPos le_rfl,
        InformationTheory.gaussianDistortionRate_def]
      split_ifs with hR₂
      · exact le_rfl
      · refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [max_eq_right (hlamPos i).le]
        exact min_le_right _ _
    · have hR₂_pos : 0 < R₂ := lt_of_lt_of_le hR₁_pos hR
      rw [InformationTheory.gaussianDistortionRate_def,
        InformationTheory.gaussianDistortionRate_def,
        ite_eq_right (not_le.mpr hR₂_pos), ite_eq_right (not_le.mpr hR₁_pos)]
      refine InformationTheory.reverseWaterfillDist_mono lamPos
        (csInf_le_csInf ⟨0, fun _ h ↦ h.1.le⟩ ?_ ?_)
      · obtain ⟨γ₁, ⟨hγ₁, hγ₁_eq⟩, _⟩ :=
          InformationTheory.existsUnique_reverseWaterfillRate_eq hlamPos hR₁_pos
        exact ⟨γ₁, hγ₁, hγ₁_eq.le⟩
      · exact fun γ ⟨hγ0, hγle⟩ ↦ ⟨hγ0, hγle.trans hR⟩

private lemma gaussianDistortionRate_gaussianRateDistortion_nonneg {ι : Type*} [Fintype ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {Dq : ℝ} (hDq0 : 0 < Dq) (hDq : Dq ≤ ∑ i, lam i) :
    InformationTheory.gaussianDistortionRate lam
      (InformationTheory.gaussianRateDistortion lam Dq) = Dq := by
  let ιPos := { i : ι // 0 < lam i }
  rw [← InformationTheory.gaussianDistortionRate_subtype_pos hlam,
    ← InformationTheory.gaussianRateDistortion_subtype_pos hlam]
  rcases isEmpty_or_nonempty ιPos with hempty | hne
  · have hzero : ∀ i, lam i = 0 := fun i ↦
      le_antisymm (not_lt.mp fun hlt ↦ hempty.elim ⟨i, hlt⟩) (hlam i)
    simp [hzero] at hDq
    linarith
  · have hsum : (∑ i : ιPos, lam i.1) = ∑ i : ι, lam i := by
      classical
      rw [← Finset.sum_subtype (Finset.univ.filter fun i ↦ 0 < lam i)
        (fun i ↦ by simp) (fun i ↦ lam i), Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · rfl
      · exact (le_antisymm (not_lt.mp hi) (hlam i)).symm
    exact InformationTheory.gaussianDistortionRate_gaussianRateDistortion
      (fun i : ιPos ↦ i.2) hDq0 (hsum ▸ hDq)

/-- **Operational Rate-Distortion Separation Converse**: any operationally achievable remote
rate-distortion pair `(R, D)` with `R ≤ uplinkBitBudget M κ β_fb snrDL` satisfies
`mmseDistortion SigmaH Xtr + gaussianDistortionRate lam_hat (uplinkBitBudget M κ β_fb snrDL) ≤ D`.
-/
theorem remote_op_distortion_lower_bound {M n p β_fb : ℕ} {κ snrDL : ℝ}
    (hBud : 0 ≤ uplinkBitBudget M κ β_fb snrDL) (μ : Fin n → ℂ)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ} (hSigma : SigmaH.PosSemidef)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) {R D : ℝ}
    (hach : InformationTheory.IsAchievableRemoteRD (channelPilotJointMeasure μ SigmaH Xtr)
      (InformationTheory.sqEuclideanDist n) R D)
    (hR : R ≤ uplinkBitBudget M κ β_fb snrDL) :
    mmseDistortion SigmaH Xtr +
      InformationTheory.gaussianDistortionRate
        (mmseCovariance_posSemidef hSigma Xtr).isHermitian.eigenvalues
        (uplinkBitBudget M κ β_fb snrDL) ≤ D := by
  let P := channelPilotJointMeasure μ SigmaH Xtr
  have : IsProbabilityMeasure P := isProbabilityMeasure_channelPilotJointMeasure μ SigmaH Xtr
  let lam_hat := (mmseCovariance_posSemidef hSigma Xtr).isHermitian.eigenvalues
  have hlam_hat : ∀ i, 0 ≤ lam_hat i := (mmseCovariance_posSemidef hSigma Xtr).eigenvalues_nonneg
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hD_nn : 0 ≤ D := by
    by_contra! hneg
    obtain ⟨_, _, C_code, _, h_ev_fn⟩ := hach
    obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (h_ev_fn ((-D) / 2) (by linarith))
    have hnonneg : 0 ≤ InformationTheory.remoteAvgBlockDistortion P
        (InformationTheory.sqEuclideanDist n) (C_code S) := by
      rw [InformationTheory.remoteAvgBlockDistortion_def]
      exact integral_nonneg fun z ↦ div_nonneg
        (Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Nat.cast_nonneg S)
    have hle := hS S le_rfl
    linarith
  have hd_int : ∀ z : Fin n → ℂ,
      Integrable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦
        InformationTheory.sqEuclideanDist n q.1 z) P := by
    intro z
    have hfst_eq : P.fst = TauCeti.Probability.properComplexGaussianMeasure μ SigmaH := by
      dsimp only [P]
      have hmap_meas : Measurable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦
          (q.1, Xtrᴴ *ᵥ q.1 + q.2)) :=
        measurable_fst.prodMk ((measurable_mulVec' Xtrᴴ).comp measurable_fst |>.add measurable_snd)
      rw [Measure.fst, channelPilotJointMeasure_def, Measure.map_map measurable_fst hmap_meas]
      change ((TauCeti.Probability.properComplexGaussianMeasure μ SigmaH).prod
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin p → ℂ) 1)).map Prod.fst = _
      simp
    have hmem_fst : ∀ i : Fin n, MemLp (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ q.1 i) 2 P := by
      intro i
      have h1 : MemLp (fun x : Fin n → ℂ ↦ x i) 2 P.fst := by
        rw [hfst_eq]
        exact TauCeti.Probability.memLp_apply_properComplexGaussianMeasure μ SigmaH i 2 (by simp)
      exact (memLp_map_measure_iff h1.aestronglyMeasurable measurable_fst.aemeasurable).mp h1
    have hterm : ∀ i : Fin n,
        Integrable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ ‖q.1 i - z i‖ ^ 2) P := fun i ↦ by
      have hsub : MemLp (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ q.1 i - z i) 2 P :=
        (hmem_fst i).sub (memLp_const (z i))
      exact (hsub.integrable_norm_rpow (by norm_num) (by norm_num)).congr
        (ae_of_all _ fun q ↦ by simp)
    simpa only [InformationTheory.sqEuclideanDist_apply, Finset.sum_apply] using
      integrable_finsetSum Finset.univ fun i _ ↦ hterm i
  have hD_ge_mmse : mmseDistortion SigmaH Xtr ≤ D := by
    by_contra! hlt
    let D_mid : ℝ := (D + mmseDistortion SigmaH Xtr) / 2
    have hconv := InformationTheory.remoteInfoRateDistortion_le_mul_log_two_of_lt
      (InformationTheory.measurable_sqEuclideanDist n)
      (fun x z ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hd_int hach
      (show D < D_mid by dsimp only [D_mid]; linarith)
    rw [remoteInfoRateDistortion_eq_infoRateDistortion_mmse μ hSigma Xtr D_mid] at hconv
    have htop : InformationTheory.infoRateDistortion
        (TauCeti.Probability.properComplexGaussianMeasure μ (mmseCovariance SigmaH Xtr))
        (InformationTheory.sqEuclideanDist n) (D_mid - mmseDistortion SigmaH Xtr) = ⊤ :=
      InformationTheory.infoRateDistortion_properComplexGaussianMeasure_of_neg μ
        (mmseCovariance SigmaH Xtr) (sub_neg.mpr (by dsimp only [D_mid]; linarith))
    rw [htop] at hconv
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hconv)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let D' : ℝ := D + ε
  have hDD' : D < D' := by dsimp only [D']; linarith
  have hDmmse_lt : mmseDistortion SigmaH Xtr < D' := lt_of_le_of_lt hD_ge_mmse hDD'
  have hconv := InformationTheory.remoteInfoRateDistortion_le_mul_log_two_of_lt
    (InformationTheory.measurable_sqEuclideanDist n)
    (fun x z ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hd_int hach hDD'
  rw [lem_remoteInfoRateDistortion_eq μ hSigma Xtr hDmmse_lt] at hconv
  have hgrd_nn : 0 ≤ InformationTheory.gaussianRateDistortion lam_hat
      (D' - mmseDistortion SigmaH Xtr) := by
    rw [InformationTheory.gaussianRateDistortion_def, InformationTheory.reverseWaterfillRate_def]
    exact Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
  have hrate_le :
      InformationTheory.gaussianRateDistortion lam_hat (D' - mmseDistortion SigmaH Xtr) ≤
        uplinkBitBudget M κ β_fb snrDL := by
    have hmul_le :
        InformationTheory.gaussianRateDistortion lam_hat (D' - mmseDistortion SigmaH Xtr) *
          Real.log 2 ≤ R * Real.log 2 :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hach.1 hlog2.le)).mp hconv
    exact ((mul_le_mul_iff_of_pos_right hlog2).mp hmul_le).trans hR
  have hanti := gaussianDistortionRate_anti_nonneg hlam_hat hgrd_nn hrate_le
  rcases le_or_gt (D' - mmseDistortion SigmaH Xtr) (∑ i, lam_hat i) with hle_sum | hgt_sum
  · rw [gaussianDistortionRate_gaussianRateDistortion_nonneg hlam_hat
      (sub_pos.mpr hDmmse_lt) hle_sum] at hanti
    dsimp only [D', lam_hat] at hanti
    linarith
  · have hgrd0 : InformationTheory.gaussianDistortionRate lam_hat
        (uplinkBitBudget M κ β_fb snrDL) ≤ ∑ i, lam_hat i := by
      refine (gaussianDistortionRate_anti_nonneg hlam_hat le_rfl hBud).trans ?_
      rw [InformationTheory.gaussianDistortionRate_nonpos lam_hat le_rfl]
      exact Finset.sum_le_sum fun i _ ↦ max_le (hlam_hat i) le_rfl
    dsimp only [D', lam_hat] at hgrd0 hgt_sum
    linarith

/-! ### 3. Gaussian distortion-rate bounds on the MMSE covariance -/

private lemma sum_eigenvalues_eq_trace_re {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ}
    (hC : C.PosSemidef) :
    ∑ i : Fin n, hC.isHermitian.eigenvalues i = C.trace.re := by
  let U : Matrix (Fin n) (Fin n) ℂ :=
    (hC.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hU_left : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hC.isHermitian.eigenvectorUnitary.2
  have hspec : C = U * Matrix.diagonal (fun i ↦ (hC.isHermitian.eigenvalues i : ℂ)) * Uᴴ :=
    hC.isHermitian.spectral_theorem
  have htr : C.trace =
      (Matrix.diagonal (fun i ↦ (hC.isHermitian.eigenvalues i : ℂ))).trace := by
    calc
      C.trace = (U * Matrix.diagonal (fun i ↦ (hC.isHermitian.eigenvalues i : ℂ)) * Uᴴ).trace := by
        rw [← hspec]
      _ = (Uᴴ * (U * Matrix.diagonal (fun i ↦ (hC.isHermitian.eigenvalues i : ℂ)))).trace :=
        Matrix.trace_mul_comm _ Uᴴ
      _ = ((Uᴴ * U) * Matrix.diagonal (fun i ↦ (hC.isHermitian.eigenvalues i : ℂ))).trace := by
        simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i ↦ (hC.isHermitian.eigenvalues i : ℂ))).trace := by
        rw [hU_left, Matrix.one_mul]
  rw [htr, Matrix.trace_diagonal, Complex.re_sum]
  simp

private lemma card_pos_eigenvalues_eq_rank {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ}
    (hC : C.PosSemidef) :
    Fintype.card { i : Fin n // 0 < hC.isHermitian.eigenvalues i } = C.rank := by
  classical
  let d : Fin n → ℝ := hC.isHermitian.eigenvalues
  let U : Matrix (Fin n) (Fin n) ℂ :=
    (hC.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hU_right : U * Uᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hC.isHermitian.eigenvectorUnitary.2
  have hU_left : Uᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hC.isHermitian.eigenvectorUnitary.2
  have hU_unit : IsUnit U := ⟨⟨U, Uᴴ, hU_right, hU_left⟩, rfl⟩
  have hUh_unit : IsUnit Uᴴ := ⟨⟨Uᴴ, U, hU_left, hU_right⟩, rfl⟩
  have hspec : C = U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ :=
    hC.isHermitian.spectral_theorem
  have hrank_diag : (Matrix.diagonal (fun i ↦ (d i : ℂ))).rank =
      Fintype.card { i : Fin n // (d i : ℂ) ≠ 0 } :=
    Matrix.rank_diagonal (fun i ↦ (d i : ℂ))
  have hrank_C : C.rank = (Matrix.diagonal (fun i ↦ (d i : ℂ))).rank := by
    rw [hspec,
      Matrix.rank_mul_eq_left_of_isUnit_det Uᴴ _ ((Matrix.isUnit_iff_isUnit_det Uᴴ).mp hUh_unit),
      Matrix.rank_mul_eq_right_of_isUnit_det U _ ((Matrix.isUnit_iff_isUnit_det U).mp hU_unit)]
  rw [hrank_C, hrank_diag]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
  simp only [ne_eq, Complex.ofReal_eq_zero]
  exact ⟨fun hpos heq ↦ hpos.ne' heq,
    fun hne ↦ lt_of_le_of_ne (hC.eigenvalues_nonneg i) (Ne.symm hne)⟩

/-- Positive semidefiniteness of a spectral covariance matrix `Uh * diagonal lam * Uhᴴ` when
`∀ i, 0 < lam i`. -/
lemma posSemidef_spectral_cov {n r : ℕ} {lam : Fin r → ℝ}
    {Uh : Matrix (Fin n) (Fin r) ℂ} (hlam : ∀ i, 0 < lam i)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH = Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ) :
    SigmaH.PosSemidef := by
  let Dsqrt : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ)
  have hDsqrt_sq : Dsqrt * Dsqrt = Matrix.diagonal fun i ↦ (lam i : ℂ) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam i).le]
  have hDconj : Dsqrtᴴ = Dsqrt := by
    rw [Matrix.diagonal_conjTranspose]; congr 1; funext i; exact Complex.conj_ofReal _
  rw [hSigma, ← hDsqrt_sq]
  simpa only [Matrix.conjTranspose_mul, hDconj, Matrix.mul_assoc] using
    Matrix.posSemidef_self_mul_conjTranspose (Uh * Dsqrt)

private lemma mmseCovariance_rank_le_of_spectral {n r p : ℕ} {lam : Fin r → ℝ}
    {Uh : Matrix (Fin n) (Fin r) ℂ}
    {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH = Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    (mmseCovariance SigmaH Xtr).rank ≤ r := by
  let Dlam : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (lam i : ℂ)
  have hfac : mmseCovariance SigmaH Xtr =
      Uh * (Dlam * Uhᴴ * Xtr * (Xtrᴴ * SigmaH * Xtr + 1)⁻¹ * Xtrᴴ * Uh * Dlam) * Uhᴴ := by
    rw [mmseCovariance_def]
    conv_lhs => enter [1, 1, 1]; rw [hSigma]
    conv_lhs => enter [2]; rw [hSigma]
    simp only [Dlam, Matrix.mul_assoc]
  rw [hfac]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width Uh))

/-- **High-rate Gaussian distortion-rate upper bound on the MMSE covariance**:
for a rank-`r` channel covariance `SigmaH = Uh * diagonal lam * Uhᴴ` with `0 < r`,
`∀ i, 0 < lam i`, and any rate `R_bits ≥ 0`,
`gaussianDistortionRate (mmseCovariance_posSemidef ...).isHermitian.eigenvalues R_bits ≤
(r : ℝ) * SigmaH.trace.re * (2 : ℝ) ^ (-R_bits / (r : ℝ))`. -/
theorem gaussianDistortionRate_mmseCovariance_le {n r p : ℕ} (hr : 0 < r) {lam : Fin r → ℝ}
    {Uh : Matrix (Fin n) (Fin r) ℂ} (hlam : ∀ i, 0 < lam i)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH = Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) {R_bits : ℝ} (hR : 0 ≤ R_bits) :
    InformationTheory.gaussianDistortionRate
        (mmseCovariance_posSemidef (posSemidef_spectral_cov hlam hSigma)
          Xtr).isHermitian.eigenvalues R_bits ≤
      (r : ℝ) * SigmaH.trace.re * (2 : ℝ) ^ (-R_bits / (r : ℝ)) := by
  have hSigma_psd : SigmaH.PosSemidef := posSemidef_spectral_cov hlam hSigma
  let Chat := mmseCovariance SigmaH Xtr
  have hChat_psd : Chat.PosSemidef := mmseCovariance_posSemidef hSigma_psd Xtr
  let μ_hat := hChat_psd.isHermitian.eigenvalues
  let ιPos := { i : Fin n // 0 < μ_hat i }
  rw [← InformationTheory.gaussianDistortionRate_subtype_pos hChat_psd.eigenvalues_nonneg R_bits]
  rcases isEmpty_or_nonempty ιPos with hempty | hne
  · rw [InformationTheory.gaussianDistortionRate_of_isEmpty]
    have htr_nn : 0 ≤ SigmaH.trace.re := (Complex.nonneg_iff.mp hSigma_psd.trace_nonneg).1
    positivity
  · have htr_pos : 0 < SigmaH.trace.re := by
      obtain ⟨i₀⟩ := hne
      have hi₀_le : μ_hat i₀.1 ≤ Chat.trace.re := by
        rw [← sum_eigenvalues_eq_trace_re hChat_psd]
        exact Finset.single_le_sum (fun j _ ↦ hChat_psd.eigenvalues_nonneg j) (Finset.mem_univ i₀.1)
      have hChat_le_Sigma : Chat.trace.re ≤ SigmaH.trace.re := by
        have hsub_nn : 0 ≤ (SigmaH - Chat).trace.re :=
          (Complex.nonneg_iff.mp (mmseCovariance_le hSigma_psd Xtr).trace_nonneg).1
        rw [Matrix.trace_sub, Complex.sub_re] at hsub_nn
        linarith
      exact lt_of_lt_of_le i₀.2 (hi₀_le.trans hChat_le_Sigma)
    have hcard_le : (Fintype.card ιPos : ℝ) ≤ (r : ℝ) := by
      have hnat : Fintype.card ιPos ≤ r :=
        (card_pos_eigenvalues_eq_rank hChat_psd).trans_le
          (mmseCovariance_rank_le_of_spectral hSigma Xtr)
      exact Nat.cast_le.mpr hnat
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    let γ_test : ℝ := SigmaH.trace.re * (2 : ℝ) ^ (-R_bits / (r : ℝ))
    have hγ_pos : 0 < γ_test := mul_pos htr_pos (by positivity)
    have hrate_le :
        InformationTheory.reverseWaterfillRate (fun i : ιPos ↦ μ_hat i.1) γ_test ≤ R_bits := by
      rw [InformationTheory.reverseWaterfillRate_def]
      have hterm : ∀ i : ιPos, max 0 (Real.logb 2 (μ_hat i.1 / γ_test)) ≤ R_bits / (r : ℝ) := by
        intro i
        have hi_le : μ_hat i.1 ≤ SigmaH.trace.re := by
          have h1 : μ_hat i.1 ≤ Chat.trace.re := by
            rw [← sum_eigenvalues_eq_trace_re hChat_psd]
            exact Finset.single_le_sum (fun j _ ↦ hChat_psd.eigenvalues_nonneg j)
              (Finset.mem_univ i.1)
          have h2 : 0 ≤ (SigmaH - Chat).trace.re :=
            (Complex.nonneg_iff.mp (mmseCovariance_le hSigma_psd Xtr).trace_nonneg).1
          rw [Matrix.trace_sub, Complex.sub_re] at h2
          linarith
        have hdiv_le : μ_hat i.1 / γ_test ≤ (2 : ℝ) ^ (R_bits / (r : ℝ)) := by
          dsimp only [γ_test]
          rw [div_le_iff₀ (mul_pos htr_pos (by positivity)), ← mul_assoc,
            mul_comm _ SigmaH.trace.re, mul_assoc, ← Real.rpow_add zero_lt_two]
          have hexp0 : R_bits / (r : ℝ) + -R_bits / (r : ℝ) = 0 := by ring
          rw [hexp0, Real.rpow_zero, mul_one]
          exact hi_le
        have hlog_le : Real.logb 2 (μ_hat i.1 / γ_test) ≤ R_bits / (r : ℝ) := by
          calc
            Real.logb 2 (μ_hat i.1 / γ_test)
                ≤ Real.logb 2 ((2 : ℝ) ^ (R_bits / (r : ℝ))) :=
                  Real.logb_le_logb_of_le one_lt_two (div_pos i.2 hγ_pos) hdiv_le
            _ = R_bits / (r : ℝ) := Real.logb_rpow zero_lt_two (by norm_num)
        exact max_le (div_nonneg hR hr_pos.le) hlog_le
      calc
        ∑ i : ιPos, max 0 (Real.logb 2 (μ_hat i.1 / γ_test))
            ≤ ∑ _ : ιPos, R_bits / (r : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (Fintype.card ιPos : ℝ) * (R_bits / (r : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (r : ℝ) * (R_bits / (r : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_le (div_nonneg hR hr_pos.le)
        _ = R_bits := mul_div_cancel₀ _ hr_pos.ne'
    rcases eq_or_lt_of_le hR with rfl | hR_pos
    · rw [InformationTheory.gaussianDistortionRate_nonpos _ le_rfl]
      have hsum_eq : (∑ i : ιPos, max 0 (μ_hat i.1)) ≤ SigmaH.trace.re := by
        have h1 : (∑ i : ιPos, max 0 (μ_hat i.1)) = ∑ i : ιPos, μ_hat i.1 :=
          Finset.sum_congr rfl fun i _ ↦ max_eq_right i.2.le
        rw [h1]
        have hsub : (∑ i : ιPos, μ_hat i.1) ≤ ∑ i : Fin n, μ_hat i := by
          classical
          rw [← Finset.sum_subtype (Finset.univ.filter fun i ↦ 0 < μ_hat i)
            (fun i ↦ by simp) μ_hat]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun j _ _ ↦ hChat_psd.eigenvalues_nonneg j
        have h2 : 0 ≤ (SigmaH - Chat).trace.re :=
          (Complex.nonneg_iff.mp (mmseCovariance_le hSigma_psd Xtr).trace_nonneg).1
        rw [Matrix.trace_sub, Complex.sub_re] at h2
        rw [sum_eigenvalues_eq_trace_re hChat_psd] at hsub
        linarith
      have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
      simp only [neg_zero, zero_div, Real.rpow_zero, mul_one]
      nlinarith
    · rw [InformationTheory.gaussianDistortionRate_def, ite_eq_right (not_le.mpr hR_pos)]
      have hbdd : BddBelow { γ : ℝ | 0 < γ ∧
          InformationTheory.reverseWaterfillRate (fun i : ιPos ↦ μ_hat i.1) γ ≤ R_bits } :=
        ⟨0, fun _ h ↦ h.1.le⟩
      have hinf_le : sInf { γ : ℝ | 0 < γ ∧
          InformationTheory.reverseWaterfillRate (fun i : ιPos ↦ μ_hat i.1) γ ≤ R_bits } ≤ γ_test :=
        csInf_le hbdd ⟨hγ_pos, hrate_le⟩
      calc
        InformationTheory.reverseWaterfillDist (fun i : ιPos ↦ μ_hat i.1)
            (sInf { γ : ℝ | 0 < γ ∧
              InformationTheory.reverseWaterfillRate (fun i : ιPos ↦ μ_hat i.1) γ ≤ R_bits })
            ≤ InformationTheory.reverseWaterfillDist (fun i : ιPos ↦ μ_hat i.1) γ_test :=
              InformationTheory.reverseWaterfillDist_mono _ hinf_le
        _ ≤ ∑ _ : ιPos, γ_test :=
              Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
        _ = (Fintype.card ιPos : ℝ) * γ_test := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (r : ℝ) * γ_test := mul_le_mul_of_nonneg_right hcard_le hγ_pos.le
        _ = (r : ℝ) * SigmaH.trace.re * (2 : ℝ) ^ (-R_bits / (r : ℝ)) := by
              dsimp only [γ_test]; ring

/-- **Full-rank lower bound on `gaussianDistortionRate` of `mmseCovariance`**: when
`SigmaH = Uh * diagonal lam * Uhᴴ` with `Uhᴴ * Uh = 1`, `∀ i, 0 < lam i`, and
`((Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ).PosDef`, there exists `c₀ > 0` such that for all `snrDL ≥ 1` and all
`R_bits ≥ 0`,
`(r : ℝ) * c₀ * (2 : ℝ) ^ (-R_bits / (r : ℝ)) ≤
gaussianDistortionRate (mmseCovariance_posSemidef ...).isHermitian.eigenvalues R_bits`. -/
theorem gaussianDistortionRate_mmseCovariance_ge_of_posDef {n r p : ℕ} (hr : 0 < r)
    {lam : Fin r → ℝ} {Uh : Matrix (Fin n) (Fin r) ℂ} (hUh : Uhᴴ * Uh = 1)
    (hlam : ∀ i, 0 < lam i) {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH = Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ)
    (X₀ : Matrix (Fin n) (Fin p) ℂ) (hfull : ((Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ).PosDef) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ snrDL ≥ (1 : ℝ), ∀ R_bits ≥ (0 : ℝ),
      (r : ℝ) * c₀ * (2 : ℝ) ^ (-R_bits / (r : ℝ)) ≤
        InformationTheory.gaussianDistortionRate
          (mmseCovariance_posSemidef (posSemidef_spectral_cov hlam hSigma)
            ((Real.sqrt snrDL : ℂ) • X₀)).isHermitian.eigenvalues R_bits := by
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let lamMin : ℝ := Finset.univ.inf' Finset.univ_nonempty lam
  have hlamMin_pos : 0 < lamMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hlam i
  let Dsqrt : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ)
  have hDsqrt_conj : Dsqrtᴴ = Dsqrt := by
    rw [Matrix.diagonal_conjTranspose]; congr 1; funext i; exact Complex.conj_ofReal _
  have hDsqrt_sq : Dsqrt * Dsqrt = Matrix.diagonal fun i ↦ (lam i : ℂ) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam i).le]
  have hSigma_psd : SigmaH.PosSemidef := posSemidef_spectral_cov hlam hSigma
  let Dinv : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ ((Real.sqrt (lam i))⁻¹ : ℂ)
  have hDinv_conj : Dinvᴴ = Dinv := by
    simp [Dinv]
  have hDinv_mul : Dinv * Dsqrt = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact_mod_cast inv_mul_cancel₀ (Real.sqrt_pos.mpr (hlam i)).ne'
  have hDsqrt_mul : Dsqrt * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlam i)).ne'
  let G₀ := mmseGramMatrix lam Uh X₀
  have hG₀_eq : G₀ = Dsqrt * ((Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ) * Dsqrtᴴ := by
    dsimp only [G₀]
    rw [mmseGramMatrix_def, hDsqrt_conj]
    simp only [Dsqrt, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hG₀_pos : G₀.PosDef := by
    rw [hG₀_eq, hDsqrt_conj]
    have hD_inj : Function.Injective Dsqrt.mulVec := fun x y hxy ↦ by
      have h := congrArg (Dinv *ᵥ ·) hxy
      simpa only [Matrix.mulVec_mulVec, hDinv_mul, Matrix.one_mulVec] using h
    simpa only [hDsqrt_conj] using hfull.conjTranspose_mul_mul_same hD_inj
  let μ_G := hG₀_pos.isHermitian.eigenvalues
  let μMin : ℝ := Finset.univ.inf' Finset.univ_nonempty μ_G
  have hμMin_pos : 0 < μMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hG₀_pos.eigenvalues_pos i
  let c₀ : ℝ := lamMin * (μMin / (1 + μMin))
  refine ⟨c₀, by positivity, fun snrDL hsnr R_bits hR ↦ ?_⟩
  let Xtr := (Real.sqrt snrDL : ℂ) • X₀
  let Chat := mmseCovariance SigmaH Xtr
  have hChat_psd : Chat.PosSemidef := mmseCovariance_posSemidef hSigma_psd Xtr
  let μ_hat := hChat_psd.isHermitian.eigenvalues
  let G := mmseGramMatrix lam Uh Xtr
  have hG_eq : G = (snrDL : ℂ) • G₀ := mmseGramMatrix_smul_sqrt lam Uh X₀ (by linarith)
  have hG_psd : G.PosSemidef := mmseGramMatrix_posSemidef lam Uh Xtr
  have h1G_pos : ((1 : Matrix (Fin r) (Fin r) ℂ) + G).PosDef :=
    (Matrix.PosDef.one (n := Fin r) (R := ℂ)).add_posSemidef hG_psd
  have hChat_fac : Chat = Uh * (Dsqrt * (G * (1 + G)⁻¹) * Dsqrt) * Uhᴴ := by
    let Ufull : Matrix (Fin n) (Fin r) ℂ := Uh * Dsqrt
    let W : Matrix (Fin p) (Fin r) ℂ := Xtrᴴ * Ufull
    have hWW : Wᴴ * W = G := by
      simp only [W, G, mmseGramMatrix_def, Ufull, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hDsqrt_conj, Dsqrt, Matrix.mul_assoc]
    have h1WW_pos : ((1 : Matrix (Fin p) (Fin p) ℂ) + W * Wᴴ).PosDef :=
      (Matrix.PosDef.one (n := Fin p) (R := ℂ)).add_posSemidef
        (Matrix.posSemidef_self_mul_conjTranspose W)
    have hpush : (1 + W * Wᴴ)⁻¹ * W = W * (1 + G)⁻¹ := by
      rw [← hWW]
      exact Matrix.one_add_mul_inv_mul_eq h1WW_pos.isUnit
    have hSigma_U : SigmaH = Ufull * Ufullᴴ := by
      rw [hSigma, ← hDsqrt_sq]
      simp only [Ufull, Matrix.conjTranspose_mul, hDsqrt_conj, Matrix.mul_assoc]
    have hXSX : Xtrᴴ * SigmaH * Xtr + 1 = 1 + W * Wᴴ := by
      rw [hSigma_U, add_comm]
      simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hSX : SigmaH * Xtr = Ufull * Wᴴ := by
      rw [hSigma_U]; simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    have hXS : Xtrᴴ * SigmaH = W * Ufullᴴ := by
      rw [hSigma_U]; simp only [W, Matrix.mul_assoc]
    calc
      Chat = (SigmaH * Xtr) * (Xtrᴴ * SigmaH * Xtr + 1)⁻¹ * (Xtrᴴ * SigmaH) := by
        dsimp only [Chat]
        rw [mmseCovariance_def]; simp only [Matrix.mul_assoc]
      _ = (Ufull * Wᴴ) * (1 + W * Wᴴ)⁻¹ * (W * Ufullᴴ) := by rw [hSX, hXSX, hXS]
      _ = Ufull * (Wᴴ * ((1 + W * Wᴴ)⁻¹ * W)) * Ufullᴴ := by simp only [Matrix.mul_assoc]
      _ = Ufull * (G * (1 + G)⁻¹) * Ufullᴴ := by rw [hpush, ← Matrix.mul_assoc Wᴴ W _, hWW]
      _ = Uh * (Dsqrt * (G * (1 + G)⁻¹) * Dsqrt) * Uhᴴ := by
        simp only [Ufull, Matrix.conjTranspose_mul, hDsqrt_conj, Matrix.mul_assoc]
  -- Every vector `Uh *ᵥ y` (`y ≠ 0`) has `star (Uh *ᵥ y) ⬝ᵥ Chat *ᵥ (Uh *ᵥ y) ≥ c₀ * ∑ i, ‖y i‖^2`.
  have hloewner_subspace : ∀ y : Fin r → ℂ,
      c₀ * (∑ i : Fin r, ‖y i‖ ^ 2) ≤ (star (Uh *ᵥ y) ⬝ᵥ Chat *ᵥ (Uh *ᵥ y)).re := by
    intro y
    let V : Matrix.unitaryGroup (Fin r) ℂ := hG₀_pos.isHermitian.eigenvectorUnitary
    have hV_spec : G₀ = (V : Matrix (Fin r) (Fin r) ℂ) *
        Matrix.diagonal (fun i ↦ (μ_G i : ℂ)) * (V : Matrix (Fin r) (Fin r) ℂ)ᴴ :=
      hG₀_pos.isHermitian.spectral_theorem
    have hV_right : (V : Matrix (Fin r) (Fin r) ℂ) * (V : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp V.property
    have hV_left : (V : Matrix (Fin r) (Fin r) ℂ)ᴴ * (V : Matrix (Fin r) (Fin r) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp V.property
    have hG_spec : G = (V : Matrix (Fin r) (Fin r) ℂ) *
        Matrix.diagonal (fun i ↦ ((snrDL * μ_G i : ℝ) : ℂ)) * (V : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
      rw [hG_eq, hV_spec, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
      simp only [Complex.ofReal_mul]; rfl
    have h1G_spec : 1 + G = (V : Matrix (Fin r) (Fin r) ℂ) *
        Matrix.diagonal (fun i ↦ ((1 + snrDL * μ_G i : ℝ) : ℂ)) *
        (V : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
      calc
        1 + G = (V : Matrix (Fin r) (Fin r) ℂ) * 1 * (V : Matrix (Fin r) (Fin r) ℂ)ᴴ + G := by
          rw [Matrix.mul_one, hV_right]
        _ = (V : Matrix (Fin r) (Fin r) ℂ) *
              (1 + Matrix.diagonal (fun i ↦ ((snrDL * μ_G i : ℝ) : ℂ))) *
              (V : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
          rw [hG_spec, Matrix.mul_add, Matrix.add_mul]
        _ = (V : Matrix (Fin r) (Fin r) ℂ) *
              Matrix.diagonal (fun i ↦ ((1 + snrDL * μ_G i : ℝ) : ℂ)) *
              (V : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
          congr 2; ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]; split_ifs <;> simp
    have h1G_inv : (1 + G)⁻¹ = (V : Matrix (Fin r) (Fin r) ℂ) *
        Matrix.diagonal (fun i ↦ (((1 + snrDL * μ_G i)⁻¹ : ℝ) : ℂ)) *
        (V : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [h1G_spec]
      calc
        ((V : Matrix (Fin r) (Fin r) ℂ) *
            Matrix.diagonal (fun i ↦ ((1 + snrDL * μ_G i : ℝ) : ℂ)) *
            (V : Matrix (Fin r) (Fin r) ℂ)ᴴ) *
          ((V : Matrix (Fin r) (Fin r) ℂ) *
            Matrix.diagonal (fun i ↦ (((1 + snrDL * μ_G i)⁻¹ : ℝ) : ℂ)) *
            (V : Matrix (Fin r) (Fin r) ℂ)ᴴ)
            = (V : Matrix (Fin r) (Fin r) ℂ) *
                (Matrix.diagonal (fun i ↦ ((1 + snrDL * μ_G i : ℝ) : ℂ)) *
                  Matrix.diagonal (fun i ↦ (((1 + snrDL * μ_G i)⁻¹ : ℝ) : ℂ))) *
                (V : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
              simp only [Matrix.mul_assoc]
              congr 2
              rw [← Matrix.mul_assoc (V : Matrix (Fin r) (Fin r) ℂ)ᴴ, hV_left, Matrix.one_mul]
        _ = 1 := by
              rw [Matrix.diagonal_mul_diagonal]
              have hdiag1 : (Matrix.diagonal fun i : Fin r ↦
                  ((1 + snrDL * μ_G i : ℝ) : ℂ) * (((1 + snrDL * μ_G i)⁻¹ : ℝ) : ℂ)) = 1 := by
                rw [← Matrix.diagonal_one]; congr 1; funext i
                have hp : 0 < 1 + snrDL * μ_G i := by
                  have := mul_pos (by linarith : 0 < snrDL) (hG₀_pos.eigenvalues_pos i)
                  linarith
                exact_mod_cast mul_inv_cancel₀ hp.ne'
              rw [hdiag1, Matrix.mul_one, hV_right]
    have hGG : G * (1 + G)⁻¹ = (V : Matrix (Fin r) (Fin r) ℂ) *
        Matrix.diagonal (fun i ↦ (((snrDL * μ_G i) * (1 + snrDL * μ_G i)⁻¹ : ℝ) : ℂ)) *
        (V : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
      rw [h1G_inv, hG_spec]
      calc
        ((V : Matrix (Fin r) (Fin r) ℂ) *
            Matrix.diagonal (fun i ↦ ((snrDL * μ_G i : ℝ) : ℂ)) *
            (V : Matrix (Fin r) (Fin r) ℂ)ᴴ) *
          ((V : Matrix (Fin r) (Fin r) ℂ) *
            Matrix.diagonal (fun i ↦ (((1 + snrDL * μ_G i)⁻¹ : ℝ) : ℂ)) *
            (V : Matrix (Fin r) (Fin r) ℂ)ᴴ)
            = (V : Matrix (Fin r) (Fin r) ℂ) *
                (Matrix.diagonal (fun i ↦ ((snrDL * μ_G i : ℝ) : ℂ)) *
                  Matrix.diagonal (fun i ↦ (((1 + snrDL * μ_G i)⁻¹ : ℝ) : ℂ))) *
                (V : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
              simp only [Matrix.mul_assoc]
              congr 2
              rw [← Matrix.mul_assoc (V : Matrix (Fin r) (Fin r) ℂ)ᴴ, hV_left, Matrix.one_mul]
        _ = (V : Matrix (Fin r) (Fin r) ℂ) *
              Matrix.diagonal (fun i ↦ (((snrDL * μ_G i) * (1 + snrDL * μ_G i)⁻¹ : ℝ) : ℂ)) *
              (V : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
              simp only [Complex.ofReal_mul]
    let z : Fin r → ℂ := (V : Matrix (Fin r) (Fin r) ℂ)ᴴ *ᵥ (Dsqrt *ᵥ y)
    have hquad_eq :
        star (Uh *ᵥ y) ⬝ᵥ Chat *ᵥ (Uh *ᵥ y) =
          star z ⬝ᵥ (Matrix.diagonal (fun i ↦
            (((snrDL * μ_G i) * (1 + snrDL * μ_G i)⁻¹ : ℝ) : ℂ))) *ᵥ z := by
      rw [hChat_fac]
      calc
        star (Uh *ᵥ y) ⬝ᵥ (Uh * (Dsqrt * (G * (1 + G)⁻¹) * Dsqrt) * Uhᴴ) *ᵥ (Uh *ᵥ y)
            = star (Uhᴴ *ᵥ (Uh *ᵥ y)) ⬝ᵥ
                (Dsqrt * (G * (1 + G)⁻¹) * Dsqrt) *ᵥ (Uhᴴ *ᵥ (Uh *ᵥ y)) := by
              simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
                Matrix.conjTranspose_conjTranspose]
        _ = star y ⬝ᵥ (Dsqrt * (G * (1 + G)⁻¹) * Dsqrt) *ᵥ y := by
              rw [Matrix.mulVec_mulVec, hUh, Matrix.one_mulVec]
        _ = star (Dsqrt *ᵥ y) ⬝ᵥ (G * (1 + G)⁻¹) *ᵥ (Dsqrt *ᵥ y) := by
              simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
                hDsqrt_conj]
        _ = star z ⬝ᵥ (Matrix.diagonal (fun i ↦
              (((snrDL * μ_G i) * (1 + snrDL * μ_G i)⁻¹ : ℝ) : ℂ))) *ᵥ z := by
              rw [hGG]
              simp only [z, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
                Matrix.conjTranspose_conjTranspose]
    have hz_norm : ∑ i : Fin r, ‖z i‖ ^ 2 = ∑ i : Fin r, ‖(Dsqrt *ᵥ y) i‖ ^ 2 := by
      have hdot : (star z ⬝ᵥ z).re = (star (Dsqrt *ᵥ y) ⬝ᵥ (Dsqrt *ᵥ y)).re := by
        congr 1
        dsimp only [z]
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
          Matrix.vecMul_vecMul, hV_right, Matrix.vecMul_one]
      simpa only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re, Complex.normSq_eq_norm_sq] using hdot
    have hDy_norm : lamMin * (∑ i : Fin r, ‖y i‖ ^ 2) ≤ ∑ i : Fin r, ‖(Dsqrt *ᵥ y) i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 : (Dsqrt *ᵥ y) i = (Real.sqrt (lam i) : ℂ) * y i := by
        simp [Dsqrt, Matrix.mulVec_diagonal]
      rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (hlam i).le]
      exact mul_le_mul_of_nonneg_right (Finset.inf'_le lam (Finset.mem_univ i)) (sq_nonneg _)
    have heig_ge : ∀ i : Fin r,
        μMin / (1 + μMin) ≤ (snrDL * μ_G i) * (1 + snrDL * μ_G i)⁻¹ := fun i ↦ by
      have hμi : μMin ≤ μ_G i := Finset.inf'_le μ_G (Finset.mem_univ i)
      have hp1 : 0 < 1 + μMin := by linarith
      have hp2 : 0 < 1 + snrDL * μ_G i := by
        have := mul_pos (by linarith : 0 < snrDL) (hG₀_pos.eigenvalues_pos i); linarith
      rw [div_le_iff₀ hp1, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ hp2]
      nlinarith
    rw [hquad_eq]
    have hre_diag :
        (star z ⬝ᵥ (Matrix.diagonal (fun i ↦
          (((snrDL * μ_G i) * (1 + snrDL * μ_G i)⁻¹ : ℝ) : ℂ))) *ᵥ z).re =
          ∑ i : Fin r, ((snrDL * μ_G i) * (1 + snrDL * μ_G i)⁻¹) * ‖z i‖ ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Complex.re_sum, Pi.star_apply,
        Complex.star_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : starRingEnd ℂ (z i) * (((snrDL * μ_G i * (1 + snrDL * μ_G i)⁻¹ : ℝ) : ℂ) * z i) =
          ((snrDL * μ_G i * (1 + snrDL * μ_G i)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ (z i) * z i) := by
        ring
      rw [h1, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre_diag]
    calc
      c₀ * (∑ i : Fin r, ‖y i‖ ^ 2)
          = (μMin / (1 + μMin)) * (lamMin * (∑ i : Fin r, ‖y i‖ ^ 2)) := by
              dsimp only [c₀]; ring
      _ ≤ (μMin / (1 + μMin)) * (∑ i : Fin r, ‖z i‖ ^ 2) := by
              rw [hz_norm]
              exact mul_le_mul_of_nonneg_left hDy_norm (by positivity)
      _ = ∑ i : Fin r, (μMin / (1 + μMin)) * ‖z i‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin r, ((snrDL * μ_G i) * (1 + snrDL * μ_G i)⁻¹) * ‖z i‖ ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (heig_ge i) (sq_nonneg _)
  let ιPos := { i : Fin n // 0 < μ_hat i }
  have hcard_le : Fintype.card ιPos ≤ r :=
    (card_pos_eigenvalues_eq_rank hChat_psd).trans_le
      (mmseCovariance_rank_le_of_spectral hSigma Xtr)
  let Uhat : Matrix (Fin n) (Fin n) ℂ :=
    (hChat_psd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hUhat_right : Uhat * Uhatᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hChat_psd.isHermitian.eigenvectorUnitary.2
  have hChat_spec : Chat = Uhat * Matrix.diagonal (fun i ↦ (μ_hat i : ℂ)) * Uhatᴴ :=
    hChat_psd.isHermitian.spectral_theorem
  let S_large : Finset (Fin n) := Finset.univ.filter fun j ↦ c₀ ≤ μ_hat j
  have hSlarge_ge_r : ¬ S_large.card < r := by
    intro hlt
    let L : (Fin r → ℂ) →ₗ[ℂ] (↥S_large → ℂ) :=
      { toFun := fun y j ↦ (Uhatᴴ *ᵥ (Uh *ᵥ y)) j.1
        map_add' := fun y₁ y₂ ↦ by ext j; simp [Matrix.mulVec_add]
        map_smul' := fun a y ↦ by ext j; simp [Matrix.mulVec_smul] }
    have hfinrank : Module.finrank ℂ (↥S_large → ℂ) < Module.finrank ℂ (Fin r → ℂ) := by
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe, Fintype.card_fin]
      exact hlt
    have hker : LinearMap.ker L ≠ ⊥ := fun hbot ↦ by
      have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
      omega
    obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    rw [LinearMap.mem_ker] at hy_mem
    let w : Fin n → ℂ := Uhatᴴ *ᵥ (Uh *ᵥ y)
    have hw_zero : ∀ j ∈ S_large, w j = 0 := fun j hj ↦ congrFun hy_mem ⟨j, hj⟩
    have hy_norm_pos : 0 < ∑ k : Fin r, ‖y k‖ ^ 2 := by
      obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hy_ne
      exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hk₀))
        (Finset.single_le_sum (f := fun k : Fin r ↦ ‖y k‖ ^ 2)
          (fun k _ ↦ sq_nonneg _) (Finset.mem_univ k₀))
    have hw_norm_eq : ∑ j : Fin n, ‖w j‖ ^ 2 = ∑ k : Fin r, ‖y k‖ ^ 2 := by
      have h1 : (star w ⬝ᵥ w).re = (star (Uh *ᵥ y) ⬝ᵥ (Uh *ᵥ y)).re := by
        congr 1
        dsimp only [w]
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
          Matrix.vecMul_vecMul, hUhat_right, Matrix.vecMul_one]
      have h2 : (star (Uh *ᵥ y) ⬝ᵥ (Uh *ᵥ y)).re = (star y ⬝ᵥ y).re := by
        congr 1
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUh,
          Matrix.vecMul_one]
      rw [h2] at h1
      simpa only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re, Complex.normSq_eq_norm_sq] using h1
    have hquad_w :
        (star (Uh *ᵥ y) ⬝ᵥ Chat *ᵥ (Uh *ᵥ y)).re = ∑ j : Fin n, μ_hat j * ‖w j‖ ^ 2 := by
      rw [hChat_spec]
      have h1 : star (Uh *ᵥ y) ⬝ᵥ (Uhat * Matrix.diagonal (fun j ↦ (μ_hat j : ℂ)) * Uhatᴴ) *ᵥ
          (Uh *ᵥ y) = star w ⬝ᵥ Matrix.diagonal (fun j ↦ (μ_hat j : ℂ)) *ᵥ w := by
        simp only [w, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
          Matrix.conjTranspose_conjTranspose]
      rw [h1]
      simp only [dotProduct, Matrix.mulVec_diagonal, Complex.re_sum, Pi.star_apply,
        Complex.star_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h2 : starRingEnd ℂ (w j) * ((μ_hat j : ℂ) * w j) =
          (μ_hat j : ℂ) * (starRingEnd ℂ (w j) * w j) := by ring
      rw [h2, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hupper : (star (Uh *ᵥ y) ⬝ᵥ Chat *ᵥ (Uh *ᵥ y)).re < c₀ * ∑ k : Fin r, ‖y k‖ ^ 2 := by
      rw [hquad_w, ← hw_norm_eq, Finset.mul_sum]
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ?_
      · by_cases hj : j ∈ S_large
        · simp [hw_zero j hj]
        · simp only [S_large, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
          exact mul_le_mul_of_nonneg_right hj.le (sq_nonneg _)
      · have hpos_w : 0 < ∑ j : Fin n, ‖w j‖ ^ 2 := hw_norm_eq ▸ hy_norm_pos
        have hex_w : ∃ j₀ : Fin n, 0 < ‖w j₀‖ ^ 2 := by
          by_contra! hall
          have h0 : ∑ j : Fin n, ‖w j‖ ^ 2 = 0 :=
            Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall j) (sq_nonneg _)
          linarith
        obtain ⟨j₀, hj₀⟩ := hex_w
        have hj₀_not : j₀ ∉ S_large := fun hmem ↦ by
          have := hw_zero j₀ hmem; simp [this] at hj₀
        simp only [S_large, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj₀_not
        exact ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_right hj₀_not hj₀⟩
    linarith [hloewner_subspace y]
  have hall_ge_c₀ : ∀ i : ιPos, c₀ ≤ μ_hat i.1 := by
    intro i₀
    by_contra! hlt
    have hc₀_pos : 0 < c₀ := by positivity
    have hSlarge_sub : S_large ⊆ Finset.univ.filter fun j ↦ 0 < μ_hat j :=
      fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        lt_of_lt_of_le hc₀_pos (Finset.mem_filter.mp hj).2⟩
    have hsub_ssub : S_large ⊂ Finset.univ.filter fun j ↦ 0 < μ_hat j := by
      refine ⟨hSlarge_sub, fun hrev ↦ ?_⟩
      have hmem := Finset.mem_filter.mp (hrev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₀.2⟩))
      linarith
    have hcard_lt : S_large.card < (Finset.univ.filter fun j ↦ 0 < μ_hat j).card :=
      Finset.card_lt_card hsub_ssub
    have hpos_card : (Finset.univ.filter fun j ↦ 0 < μ_hat j).card = Fintype.card ιPos :=
      (Fintype.card_subtype _).symm
    exact hSlarge_ge_r (by omega)
  have hcard_eq : Fintype.card ιPos = r := by
    refine le_antisymm hcard_le ?_
    classical
    have hsub_eq : (Finset.univ.filter fun j ↦ 0 < μ_hat j) = S_large := by
      ext j
      simp only [S_large, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hpos ↦ hall_ge_c₀ ⟨j, hpos⟩, fun hge ↦ lt_of_lt_of_le (by positivity) hge⟩
    rw [Fintype.card_subtype, hsub_eq]
    exact Nat.le_of_not_lt hSlarge_ge_r
  let e : Fin r ≃ ιPos := Fintype.equivOfCardEq (by simp [hcard_eq])
  let _ : Nonempty ιPos := ⟨e ⟨0, hr⟩⟩
  rw [← InformationTheory.gaussianDistortionRate_subtype_pos hChat_psd.eigenvalues_nonneg R_bits]
  have hconst_eval :
      InformationTheory.gaussianDistortionRate (fun _ : Fin r ↦ c₀) R_bits =
        (r : ℝ) * c₀ * (2 : ℝ) ^ (-R_bits / (r : ℝ)) := by
    have hthresh :
        ∑ i : Fin r, Real.logb 2 (c₀ / Finset.univ.inf' Finset.univ_nonempty (fun _ : Fin r ↦ c₀)) ≤
          R_bits := by
      have hinf : Finset.univ.inf' Finset.univ_nonempty (fun _ : Fin r ↦ c₀) = c₀ :=
        Finset.inf'_const _ _
      simp [hinf, div_self (by positivity : c₀ ≠ 0), Real.logb_one, hR]
    rw [InformationTheory.gaussianDistortionRate_of_sum_logb_le (fun _ ↦ by positivity) hthresh]
    simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hr.ne'), Real.rpow_one]
  rw [← hconst_eval]
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · rw [InformationTheory.gaussianDistortionRate_nonpos _ le_rfl,
      InformationTheory.gaussianDistortionRate_nonpos _ le_rfl]
    calc
      ∑ _ : Fin r, max 0 c₀ = ∑ i : ιPos, max 0 c₀ :=
        (Fintype.sum_equiv e _ _ fun _ ↦ rfl)
      _ ≤ ∑ i : ιPos, max 0 (μ_hat i.1) :=
        Finset.sum_le_sum fun i _ ↦ max_le_max_left 0 (hall_ge_c₀ i)
  · rw [InformationTheory.gaussianDistortionRate_def, InformationTheory.gaussianDistortionRate_def,
      ite_eq_right (not_le.mpr hR_pos), ite_eq_right (not_le.mpr hR_pos)]
    let S_c := { γ : ℝ | 0 < γ ∧
      InformationTheory.reverseWaterfillRate (fun _ : Fin r ↦ c₀) γ ≤ R_bits }
    let S_μ := { γ : ℝ | 0 < γ ∧
      InformationTheory.reverseWaterfillRate (fun i : ιPos ↦ μ_hat i.1) γ ≤ R_bits }
    have hS_sub : S_μ ⊆ S_c := by
      intro γ ⟨hγ0, hγle⟩
      refine ⟨hγ0, ?_⟩
      have h1 : InformationTheory.reverseWaterfillRate (fun _ : Fin r ↦ c₀) γ =
          InformationTheory.reverseWaterfillRate (fun _ : ιPos ↦ c₀) γ := by
        rw [InformationTheory.reverseWaterfillRate_def, InformationTheory.reverseWaterfillRate_def]
        exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
      rw [h1]
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hγle
      exact max_le_max_left 0 (Real.logb_le_logb_of_le one_lt_two (div_pos (by positivity) hγ0)
        (div_le_div_of_nonneg_right (hall_ge_c₀ i) hγ0.le))
    have hne_μ : S_μ.Nonempty := by
      obtain ⟨γ', ⟨hγ'0, hγ'eq⟩, _⟩ :=
        InformationTheory.existsUnique_reverseWaterfillRate_eq (fun i : ιPos ↦ i.2) hR_pos
      exact ⟨γ', hγ'0, hγ'eq.le⟩
    have hinf_le : sInf S_c ≤ sInf S_μ := csInf_le_csInf ⟨0, fun _ h ↦ h.1.le⟩ hne_μ hS_sub
    calc
      InformationTheory.reverseWaterfillDist (fun _ : Fin r ↦ c₀) (sInf S_c)
          ≤ InformationTheory.reverseWaterfillDist (fun _ : Fin r ↦ c₀) (sInf S_μ) :=
            InformationTheory.reverseWaterfillDist_mono _ hinf_le
      _ = ∑ i : ιPos, min (sInf S_μ) c₀ := by
            rw [InformationTheory.reverseWaterfillDist_def]
            exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
      _ ≤ ∑ i : ιPos, min (sInf S_μ) (μ_hat i.1) :=
            Finset.sum_le_sum fun i _ ↦ min_le_min_left _ (hall_ge_c₀ i)

/-! ### 4. Optimal rate-distortion Quality Scaling Exponent (`thm:rate_asymp`) -/

/-- Information-theoretic optimal high-SNR quality scaling exponent (QSE) of FDD massive MIMO
channel estimation with rank-`r` covariance, `β_tr` training pilots, and `β_fb` uplink feedback
channel uses:
`α_rd = min(1, β_fb / r)` if `β_tr ≥ r`, and `α_rd = 0` if `β_tr < r`. -/
@[expose]
def rdQSE (r β_tr β_fb : ℕ) : ℝ :=
  if r ≤ β_tr then min 1 ((β_fb : ℝ) / (r : ℝ)) else 0

/-- Definitional expansion of `rdQSE`. -/
theorem rdQSE_def (r β_tr β_fb : ℕ) :
    rdQSE r β_tr β_fb = if r ≤ β_tr then min 1 ((β_fb : ℝ) / (r : ℝ)) else 0 := rfl

end Papers.arxiv_2207_10591

end
